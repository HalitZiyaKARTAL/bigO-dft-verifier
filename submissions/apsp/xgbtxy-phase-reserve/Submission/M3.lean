import Lean

set_option autoImplicit true
set_option maxHeartbeats 800000

section
/-!
# `cse%`: depth-sharing compression of proof terms

In de Bruijn representation a subterm mentioning outer variables is re-encoded at every binder
depth where it occurs, so long `have`/`obtain`/`cases` chains duplicate state, frame and program
terms many times (45–63% of the main-body bytes of large native-program proofs). `cse% t`
elaborates `t`, then lifts every large subterm that occurs at two or more binder depths into an
auxiliary constant over its free variables (theorem for proofs, `abbrev`-hinted def otherwise)
and replaces the occurrences by applications. The result is definitionally equal (by delta) to
the original term, and only the compressed term is kernel-checked as the declaration's value.

Deployment: `set_option cse true` in a file wraps the body of every `theorem` in `cse%`.

Closed form (`cse.closed`): the proof is compressed after abstracting the declaration's variables,
as the final declaration (and the export) will have them; subterms that mention a parameter are then
depth-dependent too, and the size comparison sees the real cost.

Kernel safety (`cse.kernelTrial`): `let` telescopes are checked iteratively by the kernel, so their
length is not limited (`cse.maxLetDepth`); `let`s nested inside `let` values are capped
(`cse.maxLetNest`). Some compressed proofs are much slower to check than the original (the kernel
unfolds a `let`-bound term where the original was syntactically equal). So the compressed proof is
added as an auxiliary theorem `<decl>._cse_N`, kernel-checked synchronously with a deterministic
heartbeat budget (`cse.kernelBudget`), and the declaration's value becomes its application; on any
kernel error the environment is restored and the original proof is kept. Each proof is thus
kernel-checked once (twice only on fallback).

Termination and determinism: every phase (cast dropping, aux inlining, scan, plan, rebuild, close)
is bounded by one deterministic work budget per declaration, `cse.fuel` (node visits); when it runs
out, or the separate heartbeat cap is hit, the original proof is kept. No phase depends on
wall-clock time, so the produced term does not depend on machine speed. `CSE_LOG` only logs.
-/
open Lean Meta Elab Term Command

namespace CSE

register_option cse : Bool := { defValue := false, descr := "compress theorem proofs (cse%)" }
register_option cse.inlineAux : Bool := {
  defValue := true
  descr := "inline the declaration's own auxiliary proofs (`<decl>._proof_N`, e.g. omega's) before compressing; the originals become unreachable and drop out of the export" }
register_option cse.inlineBeta : Bool := { defValue := true, descr := "beta-reduce inlined aux used once" }
register_option cse.minTerm : Nat := {
  defValue := 500
  descr := "only compress proofs with at least this many distinct nodes" }
register_option cse.mpr : Bool := {
  defValue := false
  descr := "drop `Eq.mpr`/`Eq.mp` casts between reducibly-defeq types and `id` ascriptions" }
register_option cse.maxLetDepth : Nat := {
  defValue := 100000
  descr := "keep the original proof if the compressed one has a `let` telescope longer than this (telescopes are \
    checked iteratively by the kernel; the binding limit is `cse.maxLetNest`)" }
register_option cse.maxLetNest : Nat := {
  defValue := 32
  descr := "keep the original proof if the compressed one nests `let`s inside `let` values/types deeper than this" }
register_option cse.kernelBudget : Nat := {
  defValue := 20000
  descr := "heartbeat budget (in thousands, like `maxHeartbeats`) of the kernel check of the compressed proof; \
    beyond it the original proof is kept. Deterministic: kernel heartbeats count work, not time" }
register_option cse.closed : Bool := {
  defValue := true
  descr := "compress the proof abstracted over its free variables (the declaration's parameters), as the kernel and \
    the export see it; parameter-dependent subterms then count, and are shared, at every binder depth" }
register_option cse.kernelTrial : Bool := {
  defValue := true
  descr := "add the compressed proof as a synchronously kernel-checked auxiliary theorem `<decl>._cse_N`; on any \
    kernel error (timeout, deep recursion, type error) the original proof is kept" }
register_option cse.minSize : Nat := { defValue := 24, descr := "minimal subterm size (nodes) to lift" }
register_option cse.fuel : Nat := {
  defValue := 20000000
  descr := "deterministic work budget (node visits, summed over all phases) per declaration; when it is \
    exhausted the original proof is kept. Independent of machine speed." }

/-- work counter shared by the phases of one declaration (deterministic: counts node visits). -/
structure Fuel where
  used : Nat := 0
  limit : Nat
  deriving Inhabited

def Fuel.out (f : Fuel) : Bool := f.used ≥ f.limit

structure BInfo where
  fvar : FVarId
  name : Name
  type : Expr
  bi : BinderInfo
  val? : Option Expr
  /-- the instantiated body, shared with the rebuild pass (pointer-equal keys are cheap) -/
  body : Expr

structure Scan where
  seen : Std.HashMap Expr (Array Nat) := {}
  binders : Std.HashMap Expr BInfo := {}
  next : Nat := 0
  /-- visits (every node visit, including those cut short by `seen`) -/
  work : Nat := 0
  limit : Nat := 0

/-- locally-nameless walk recording, for every subterm with free variables, the binder depths
at which it occurs. -/
partial def scan (e : Expr) (d : Nat) : StateM Scan Unit := do
  -- closed subterms are depth-invariant, but they can contain binders whose bodies duplicate
  -- open subterms internally, so we descend into them as well
  match e with
  | .const .. | .sort _ | .lit _ | .fvar _ | .bvar _ => return
  | _ => pure ()
  -- fuel: every visit costs one unit (the nodes rebuilt by `instantiate1` in `binder` are all new
  -- and reachable, so they are visited too: the count also bounds the instantiation work)
  let s ← get
  if s.work ≥ s.limit then return
  set { s with work := s.work + 1 }
  match (← get).seen.get? e with
  | some ds =>
    if !ds.contains d && ds.size < 8 then
      modify fun s => { s with seen := s.seen.insert e (ds.push d) }
    return
  | none => modify fun s => { s with seen := s.seen.insert e #[d] }
  match e with
  | .app f a => scan f d; scan a d
  | .lam n t b bi | .forallE n t b bi =>
    scan t d
    scan (← binder e n t b bi none) (d + 1)
  | .letE n t v b _ =>
    scan t d; scan v d
    scan (← binder e n t b .default (some v)) (d + 1)
  | .mdata _ b => scan b d
  | .proj _ _ b => scan b d
  | _ => pure ()
where
  binder (e : Expr) (n : Name) (t b : Expr) (bi : BinderInfo) (v : Option Expr) :
      StateM Scan Expr := do
    let s ← get
    let x : FVarId := ⟨.num `_cse_fv s.next⟩
    let body := b.instantiate1 (.fvar x)
    set { s with next := s.next + 1, binders := s.binders.insert e ⟨x, n, t, bi, v, body⟩ }
    return body

/-- number of distinct nodes of `e`. -/
partial def dagSize (e : Expr) (cap : Nat := 100000) : Nat := dagSizeMany #[e] cap
where
  dagSizeMany (es : Array Expr) (cap : Nat) : Nat := Id.run do
  let mut seen : Std.HashSet Expr := {}
  let mut st := es
  let mut n := 0
  while h : st.size > 0 do
    let x := st.back; st := st.pop
    if seen.contains x then continue
    seen := seen.insert x; n := n + 1
    if n ≥ cap then return n
    match x with
    | .app f a => st := st.push f |>.push a
    | .lam _ t b _ | .forallE _ t b _ => st := st.push t |>.push b
    | .letE _ t v b _ => st := st.push t |>.push v |>.push b
    | .mdata _ b | .proj _ _ b => st := st.push b
    | _ => pure ()
  return n

structure RState where
  memo : Std.HashMap Expr Expr := {}
  repl : Std.HashMap Expr Expr := {}
  nLet : Nat := 0
  saved : Nat := 0
  work : Nat := 0
  limit : Nat := 0

/-- thrown when a phase runs out of fuel -/
def outOfFuelMsg : String := "cse: out of fuel"

/-- charge `n` units; out of fuel → throw (caught by `cse%`, which keeps the original proof).
Also polls the heartbeat limit every 4096 units, so that MetaM work in between is bounded too. -/
def RState.charge (n : Nat) : StateRefT RState MetaM Unit := do
  let s ← get
  let w := s.work + n
  if w ≥ s.limit then throwError outOfFuelMsg
  modify fun s => { s with work := w }
  if w / 4096 != s.work / 4096 then checkSystem "cse"

abbrev RM := StateRefT RState MetaM


def addDecl' (b : BInfo) (lctx : LocalContext) : LocalContext :=
  match b.val? with
  | some v => lctx.mkLetDecl b.fvar b.name b.type v
  | none => lctx.mkLocalDecl b.fvar b.name b.type b.bi

/-- chosen subterms grouped by their home binder (the binder of their deepest free variable;
`none` = the outermost context), smallest first. -/
structure Plan where
  home : Std.HashMap (Option FVarId) (Array (Expr × Nat × Nat)) := {}

def mkPlan (sc : Scan) (depthOf : Std.HashMap FVarId Nat) (minSize : Nat) (fuel : Nat) :
    Option (Plan × Nat) := Id.run do
  let mut home : Std.HashMap (Option FVarId) (Array (Expr × Nat × Nat)) := {}
  let mut work := 0
  for (e, ds) in sc.seen.toList do
    work := work + 1
    if work ≥ fuel then return none
    -- closed subterms are already shared by hash-consing
    if ds.size < 2 || !e.hasFVar || e.approxDepth.toNat < 3 then continue
    match e with
    | .fvar _ | .bvar _ | .const .. | .sort _ | .lit _ => continue
    | _ => pure ()
    let size := dagSize e 3000
    work := work + size
    if size < minSize then continue
    let mut h : Option FVarId := none
    let mut hd := 0
    let xs := (collectFVars {} e).fvarIds
    work := work + size + xs.size
    for x in xs do
      let d := depthOf.getD x 0
      if d > hd then hd := d; h := some x
    home := home.insert h ((home.getD h #[]).push (e, size, ds.size))
  if work ≥ fuel then return none
  let sorted := home.fold (fun m k v => m.insert k (v.qsort (fun a b => a.2.1 < b.2.1))) {}
  return some (⟨sorted⟩, work)

mutual
partial def rebuild (sc : Scan) (plan : Plan) (e : Expr) : RM Expr := do
  match e with
  | .const .. | .sort _ | .lit _ | .fvar _ | .bvar _ => return e
  | _ => pure ()
  RState.charge 1
  if let some y := (← get).repl.get? e then return y
  if let some r := (← get).memo.get? e then return r
  let r ← rebuildChildren sc plan e
  modify fun s => { s with memo := s.memo.insert e r }
  return r

partial def rebuildChildren (sc : Scan) (plan : Plan) (e : Expr) : RM Expr := do
  match e with
  | .app f a => return e.updateApp! (← rebuild sc plan f) (← rebuild sc plan a)
  | .lam _ t b _ | .forallE _ t b _ =>
    let t' ← rebuild sc plan t
    let some bi := sc.binders.get? e | return e
    let b' ← withLCtx (addDecl' bi (← getLCtx)) (← getLocalInstances) do
      withLets sc plan (some bi.fvar) (rebuild sc plan bi.body)
    return (if e.isLambda then .lam (.str bi.fvar.name "") t' b' e.binderInfo
            else .forallE (.str bi.fvar.name "") t' b' e.binderInfo)
  | .letE _ t v b _ =>
    let t' ← rebuild sc plan t
    let v' ← rebuild sc plan v
    let some bi := sc.binders.get? e | return e
    let b' ← withLCtx (addDecl' bi (← getLCtx)) (← getLocalInstances) do
      withLets sc plan (some bi.fvar) (rebuild sc plan bi.body)
    return .letE (.str bi.fvar.name "") t' v' b' e.letNondep!
  | .mdata _ b => return e.updateMData! (← rebuild sc plan b)
  | .proj _ _ b => return e.updateProj! (← rebuild sc plan b)
  | _ => return e

/-- introduce `let`s for the chosen subterms homed at binder `h`, then run `k` and wrap. -/
partial def withLets (sc : Scan) (plan : Plan) (h : Option FVarId) (k : RM Expr) : RM Expr := do
  let cs := plan.home.getD h #[]
  if cs.isEmpty then return ← k
  go cs.toList
where
  go : List (Expr × Nat × Nat) → RM Expr
    | [] => k
    | (s, size, cnt) :: rest => do
      let ty? ← try some <$> inferType s catch _ => pure none
      let some ty := ty? | go rest
      let tySize := dagSize ty 3000
      RState.charge (tySize + 1)
      if size * (cnt - 1) ≤ tySize + 4 then return ← go rest
      let ty' ← rebuild sc plan ty
      let v' ← rebuildChildren sc plan s
      let n := (← get).nLet
      let y : FVarId := ⟨.num `_cse_let n⟩
      modify fun st => { st with nLet := n + 1 }
      modify fun st => { st with saved := st.saved + size * (cnt - 1) }
      modify fun st => { st with repl := st.repl.insert s (Expr.fvar y) }
      let body ← withLCtx ((← getLCtx).mkLetDecl y `cse ty' v') (← getLocalInstances) (go rest)
      return .letE (.str y.name "") ty' v' body false
end

/-- convert the open output (binders named `<fvar>.""` with their variable free in the body)
back to de Bruijn form. -/
structure CState where
  /-- results that are closed under the binder context, by input -/
  closed : Std.HashMap Expr Expr := {}
  /-- other results, by input and binder-stack id -/
  cache : Std.HashMap (Expr × Nat) Expr := {}
  /-- binder stacks, hash-consed: (parent id, binder) ↦ id -/
  stacks : Std.HashMap (Nat × Name) Nat := {}
  work : Nat := 0
  limit : Nat := 0

def CState.push (sid : Nat) (x : Name) : StateM CState Nat := do
  let s ← get
  match s.stacks.get? (sid, x) with
  | some i => return i
  | none =>
    let i := s.stacks.size + 1
    set { s with stacks := s.stacks.insert (sid, x) i }
    return i

/-- convert the open output (binders named `<fvar>.""` with their variable free in the body)
back to de Bruijn form. The binder stack (`sid`) determines `depth` and `lvl`, so
`(e, sid)` is a sound cache key. -/
partial def close (names : Std.HashMap Name Name) (e : Expr) (sid depth : Nat)
    (lvl : PersistentHashMap Name Nat) : StateM CState Expr := do
  if !e.hasFVar then return e
  let s ← get
  -- fuel: out of fuel, return garbage quickly (the caller checks `work ≥ limit` and gives up)
  if s.work ≥ s.limit then return e
  set { s with work := s.work + 1 }
  if let some r := (← get).closed.get? e then return r
  if let some r := (← get).cache.get? (e, sid) then return r
  let r ← match e with
    | .fvar x => pure (match lvl.find? x.name with | some l => .bvar (depth - l - 1) | none => e)
    | .app f a => do
      let f' ← close names f sid depth lvl
      let a' ← close names a sid depth lvl
      pure (e.updateApp! f' a')
    | .lam n t b bi | .forallE n t b bi => do
      let t' ← close names t sid depth lvl
      let (n', b') ← match n with
        | .str x "" => do
          let sid' ← CState.push sid x
          pure (names.getD x `x, ← close names b sid' (depth + 1) (lvl.insert x depth))
        | _ => do
          let sid' ← CState.push sid .anonymous
          pure (n, ← close names b sid' (depth + 1) lvl)
      pure (if e.isLambda then .lam n' t' b' bi else .forallE n' t' b' bi)
    | .letE n t v b nd => do
      let t' ← close names t sid depth lvl
      let v' ← close names v sid depth lvl
      let (n', b') ← match n with
        | .str x "" => do
          let sid' ← CState.push sid x
          pure (names.getD x `x, ← close names b sid' (depth + 1) (lvl.insert x depth))
        | _ => do
          let sid' ← CState.push sid .anonymous
          pure (n, ← close names b sid' (depth + 1) lvl)
      pure (.letE n' t' v' b' nd)
    | .mdata _ b => do pure (e.updateMData! (← close names b sid depth lvl))
    | .proj _ _ b => do pure (e.updateProj! (← close names b sid depth lvl))
    | _ => pure e
  if !r.hasLooseBVars then modify fun s => { s with closed := s.closed.insert e r }
  else modify fun s => { s with cache := s.cache.insert (e, sid) r }
  return r

/-- compress a term (free variables = the declaration's parameters), spending at most
`fuel.limit - fuel.used` units of work; `none` when the fuel runs out. -/
def compress (e : Expr) (fuel : Fuel) : MetaM (Option (Expr × Nat × Nat × Fuel)) := do
  let minSize := cse.minSize.get (← getOptions)
  let t0 ← IO.monoMsNow
  let mut fuel := fuel
  let ((), sc) := (scan e 0).run { limit := fuel.limit - fuel.used }
  fuel := { fuel with used := fuel.used + sc.work }
  if fuel.out then return none
  let t1 ← IO.monoMsNow
  let mut depthOf : Std.HashMap FVarId Nat := {}
  -- binder depths: recompute by a walk over the binder map is not possible; use creation order
  for (_, b) in sc.binders.toList do
    match b.fvar.name with
    | .num _ i => depthOf := depthOf.insert b.fvar (i + 1)
    | _ => pure ()
  fuel := { fuel with used := fuel.used + sc.binders.size }
  let some (plan, wP) := mkPlan sc depthOf minSize (fuel.limit - fuel.used) | return none
  fuel := { fuel with used := fuel.used + wP }
  if fuel.out then return none
  let t2 ← IO.monoMsNow
  let (r, st) ← (withLets sc plan none (rebuild sc plan e)).run { limit := fuel.limit - fuel.used }
  fuel := { fuel with used := fuel.used + st.work }
  let mut names : Std.HashMap Name Name := {}
  for (_, b) in sc.binders.toList do names := names.insert b.fvar.name b.name
  for i in [0:st.nLet] do names := names.insert (.num `_cse_let i) `cse
  let tC ← IO.monoMsNow
  let (r, cs) := (close names r 0 0 {}).run { limit := fuel.limit - fuel.used }
  fuel := { fuel with used := fuel.used + cs.work }
  if fuel.out then return none
  let tD ← IO.monoMsNow
  let t3 ← IO.monoMsNow
  if let some p ← IO.getEnv "CSE_LOG" then
    let h ← IO.FS.Handle.mk p .append
    h.putStrLn s!"  scan {t1-t0} plan {t2-t1} rebuild {tC-t2} close {tD-tC} ms; seen {sc.seen.size}; work scan {sc.work} plan {wP} rebuild {st.work} close {cs.work}"
  return some (r, st.nLet, st.saved, fuel)


/-- state of `substAux`: memo (by subterm) and work counter -/
structure SubstSt where
  memo : Std.HashMap Expr Expr := {}
  work : Nat := 0

/-- substitute aux constants by (level-instantiated, beta-reduced) values. Every visit costs one
unit of work, every substituted value its size; out of fuel (`work ≥ limit`) it returns quickly
and the caller gives up. -/
partial def substAux (m : Std.HashMap Name (List Name × Expr × Nat)) (multi : NameSet) (beta : Bool)
    (limit : Nat) (e : Expr) : StateM SubstSt Expr := do
  match e with
  | .const .. | .sort _ | .lit _ | .fvar _ | .bvar _ =>
    -- a bare constant is also an application spine (with no arguments)
    if let .const n us := e then
      if let some (ps, v, sz) := m.get? n then
        modify fun s => { s with work := s.work + sz }
        return (if ps.isEmpty then v else v.instantiateLevelParams ps us)
    return e
  | _ => pure ()
  let s ← get
  if s.work ≥ limit then return e
  set { s with work := s.work + 1 }
  if let some r := s.memo.get? e then return r
  let r ← match e.getAppFn with
    | .const n us =>
      match m.get? n with
      | some (ps, v, sz) =>
        modify fun s => { s with work := s.work + sz }
        let v := if ps.isEmpty then v else v.instantiateLevelParams ps us
        -- an aux used at several sites stays a shared closed lambda; otherwise beta-reduce so
        -- that its hypotheses' types are shared with the main body
        -- (beta only when the arguments are variables or closed: substituting an open compound
        -- argument under the proof's binders would re-create the depth duplication)
        let args := e.getAppArgs
        let simple := args.all fun a => a.isBVar || a.isFVar || !a.hasLooseBVars
        pure (if !beta || multi.contains n || !simple then mkAppN v args else v.beta args)
      | none => children
    | _ => children
  modify fun s => { s with memo := s.memo.insert e r }
  return r
where
  children : StateM SubstSt Expr := do
    let go := substAux m multi beta limit
    match e with
    | .app f a => return e.updateApp! (← go f) (← go a)
    | .lam _ t b _ => return e.updateLambdaE! (← go t) (← go b)
    | .forallE _ t b _ => return e.updateForallE! (← go t) (← go b)
    | .letE _ t v b _ => return e.updateLetE! (← go t) (← go v) (← go b)
    | .mdata _ b => return e.updateMData! (← go b)
    | .proj _ _ b => return e.updateProj! (← go b)
    | _ => return e

/-- aux constants (satisfying `p`) occurring at more than one site of the DAG `e`, and the number
of nodes visited. -/
partial def multiUse (p : Name → Bool) (e : Expr) : NameSet × Nat := Id.run do
  let mut once : NameSet := {}
  let mut multi : NameSet := {}
  let mut todo : Array Expr := #[e]
  let mut visited : Std.HashSet Expr := {}
  let mut work := 0
  while h : todo.size > 0 do
    let x := todo.back
    todo := todo.pop
    if visited.contains x then continue
    visited := visited.insert x
    work := work + 1
    match x.getAppFn with
    | .const n _ =>
      if p n then
        if once.contains n then multi := multi.insert n else once := once.insert n
      for a in x.getAppArgs do todo := todo.push a
      continue
    | _ => pure ()
    match x with
    | .app f a => todo := (todo.push f).push a
    | .lam _ t b _ | .forallE _ t b _ => todo := (todo.push t).push b
    | .letE _ t v b _ => todo := ((todo.push t).push v).push b
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return (multi, work)

/-- replace the declaration's own auxiliary theorems (`<decl>._proof_N`, e.g. omega's) by their
values; `none` when the fuel runs out. -/
partial def inlineAux (declName : Name) (e : Expr) (fuel : Fuel) :
    MetaM (Option (Expr × Array Name × Fuel)) := do
  let env ← getEnv
  let isOwn (n : Name) := declName.isPrefixOf n && n != declName && (env.getModuleIdxFor? n).isNone &&
    (match env.find? n with | some (.thmInfo _) => true | _ => false)
  let used := e.getUsedConstants.filter isOwn
  if used.isEmpty then return some (e, #[], fuel)
  let work ← IO.mkRef fuel.used
  let limit := fuel.limit
  -- one `substAux` run: charge its work; `none` once out of fuel
  let run (m : Std.HashMap Name (List Name × Expr × Nat)) (beta : Bool) (v : Expr) :
      IO (Option Expr) := do
    let (multi, wM) := multiUse isOwn v
    work.modify (· + wM)
    let w ← work.get
    if w ≥ limit then return none
    let (r, st) := (substAux m multi beta limit v).run { work := w }
    work.set st.work
    return if st.work ≥ limit then none else some r
  -- fully inlined values (with their DAG size), computed once per aux constant (aux values may
  -- mention other aux)
  let vals ← IO.mkRef ({} : Std.HashMap Name (List Name × Expr × Nat))
  let rec val (n : Name) (depth : Nat) : IO (Option (List Name × Expr × Nat)) := do
    if let some v := (← vals.get).get? n then return some v
    let some (.thmInfo ti) := env.find? n | return some ([], .const n [], 1)
    let mut v := ti.value
    let sub := v.getUsedConstants.filter isOwn
    if depth > 0 && !sub.isEmpty then
      let mut m : Std.HashMap Name (List Name × Expr × Nat) := {}
      for k in sub do
        let some x ← val k (depth - 1) | return none
        m := m.insert k x
      let some v' ← run m true v | return none
      v := v'
    let sz := dagSize v (limit + 1)
    work.modify (· + sz)
    if (← work.get) ≥ limit then return none
    vals.modify (·.insert n (ti.levelParams, v, sz))
    return some (ti.levelParams, v, sz)
  let mut m : Std.HashMap Name (List Name × Expr × Nat) := {}
  for k in used do
    let some x ← val k 8 | return none
    m := m.insert k x
  let some r ← run m (cse.inlineBeta.get (← getOptions)) e | return none
  return some (r, (← vals.get).toArray.map (·.1), { fuel with used := ← work.get })

/-- remove casts that the kernel can see through cheaply: `Eq.mpr (h : α = β) p ↦ p` and
`Eq.mp (h : α = β) p ↦ p` when `α` and `β` are defeq at reducible transparency, `id p ↦ p`.
Each visited node costs one unit of fuel; out of fuel it stops descending (the caller then gives up). -/
def dropCasts (e : Expr) (fuel : Fuel) : MetaM (Expr × Nat × Fuel) := do
  let cnt ← IO.mkRef 0
  let work ← IO.mkRef fuel.used
  let r ← withTheReader Core.Context (fun c => { c with maxRecDepth := 1000000 }) <|
    withReducible <| Meta.transform e
      (pre := fun x => do
        work.modify (· + 1)
        if (← work.get) ≥ fuel.limit then return .done x
        return .continue)
      (post := fun x => do
      if (x.isAppOfArity ``Eq.mpr 4 || x.isAppOfArity ``Eq.mp 4) then
        let args := x.getAppArgs
        let ok ← try isDefEq args[0]! args[1]! catch _ => pure false
        if ok then
          cnt.modify (· + 1)
          return .done args[3]!
      else if x.isAppOfArity ``id 2 then
        cnt.modify (· + 1)
        return .done x.appArg!
      return .continue)
  return (r, ← cnt.get, { fuel with used := ← work.get })

/-- maximal nesting depth of `let`s (a chain of nested lets is what the kernel recurses through),
memoised per subterm, so linear in the DAG size of `e`.
(The arms must not use `return`: inside `let d ← match …` it would exit `go` and skip the memo,
which made the walk exponential on shared proof terms.) -/
partial def letDepth (e : Expr) : Nat :=
  (go e).run' {}
where
  go (e : Expr) : StateM (Std.HashMap Expr Nat) Nat := do
    if let some d := (← get).get? e then return d
    let d ← match e with
      | .letE _ t v b _ => do
        let a ← go t; let c ← go v; let d ← go b
        pure (1 + max a (max c d))
      | .app f a => do
        let x ← go f; let y ← go a
        pure (max x y)
      | .lam _ t b _ | .forallE _ t b _ => do
        let x ← go t; let y ← go b
        pure (max x y)
      | .mdata _ b | .proj _ _ b => go b
      | _ => pure 0
    modify (·.insert e d)
    pure d

/-- maximal nesting of `let`s entered through the value or type of another `let` (telescope bodies
do not count: the kernel checks a telescope iteratively); memoised, linear in the DAG size. -/
partial def letNest (e : Expr) : Nat :=
  (go e).run' {}
where
  go (e : Expr) : StateM (Std.HashMap Expr Nat) Nat := do
    if let some d := (← get).get? e then return d
    let d ← match e with
      | .letE _ t v b _ => do
        let a ← go t; let c ← go v; let d ← go b
        pure (max (if a > 0 then a + 1 else 0) (max (if c > 0 then c + 1 else 0) (max d 1)))
      | .app f a => do
        let x ← go f; let y ← go a
        pure (max x y)
      | .lam _ t b _ | .forallE _ t b _ => do
        let x ← go t; let y ← go b
        pure (max x y)
      | .mdata _ b | .proj _ _ b => go b
      | _ => pure 0
    modify (·.insert e d)
    pure d

/-- `rc` is `fun x₁ … xₖ => b` with `let`s possibly interleaved between the binders (CSE homes a
`let` at the binder of its deepest variable). Instantiate the `k` binders with `xs` and move the
interleaved `let`s below the last binder (they only depend on earlier binders), giving a term in
the context of `xs`. `none` if `rc` does not have that shape. -/
partial def openParams (rc : Expr) (xs : Array Expr) : MetaM (Option Expr) :=
  go rc 0 #[] #[]
where
  go (e : Expr) (i : Nat) (subst : Array Expr) (lets : Array Expr) : MetaM (Option Expr) := do
    match e with
    | .letE n t v b _ =>
      let t := t.instantiateRev subst
      let v := v.instantiateRev subst
      withLetDecl n t v fun y => go b i (subst.push y) (lets.push y)
    | .lam _ _ b _ =>
      if h : i < xs.size then go b (i + 1) (subst.push xs[i]) lets else
        if i == xs.size then finish e subst lets else return none
    | _ => if i == xs.size then finish e subst lets else return none
  finish (e : Expr) (subst : Array Expr) (lets : Array Expr) : MetaM (Option Expr) := do
    let body := e.instantiateRev subst
    return some (← mkLetFVars (usedLetOnly := false) lets body)

elab "cse% " t:term : term <= expectedType => do
  -- `elabCseDecl` wraps us in `no_implicit_lambda%`; drop its annotation so that the body
  -- itself gets the usual implicit-lambda treatment.
  let expectedType := expectedType.consumeMData
  let e ← elabTermEnsuringType t expectedType
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar then return e
  if e.hasSorry then return e
  let some declName ← getDeclName? | return e
  let e0 := e
  -- CSE's own work must not eat the declaration's heartbeat budget: run it under its own cap, give the
  -- heartbeats back afterwards, and keep the original proof if it runs out.
  -- Besides that cap, every phase is bounded by the deterministic work budget `cse.fuel` (node visits).
  let hb0 ← IO.getNumHeartbeats
  let cap := if (← readThe Core.Context).maxHeartbeats == 0 then 0 else 300000000
  let work : TermElabM Expr := do
      let t0 ← IO.monoMsNow
      let e0 := e
      let opts ← getOptions
      let mut fuel : Fuel := { limit := cse.fuel.get opts }
      let (e, nCast, fuel') ← if cse.mpr.get opts then
          try dropCasts e fuel catch _ => pure (e, 0, { fuel with used := fuel.limit })
        else pure (e, 0, fuel)
      fuel := fuel'
      if fuel.out then return e0
      let (e, inl, fuel') ← if cse.inlineAux.get opts then
          match ← inlineAux declName e fuel with
          | some x => pure x
          | none => return e0
        else pure (e, #[], fuel)
      fuel := fuel'
      let nInl := inl.size
      let minTerm := cse.minTerm.get opts
      if dagSize e minTerm < minTerm then return e0
      let tI ← IO.monoMsNow
      -- closed form: abstract the free variables (the declaration's parameters), as the final
      -- declaration will; subterms mentioning them are then depth-dependent, as in the export
      let closed := cse.closed.get opts
      -- all variables of the declaration's context (parameters and section variables), in order
      let all := (← getLCtx).foldl (init := #[]) fun acc d =>
        if d.isImplementationDetail then acc else acc.push d
      let xs : Option (Array Expr) :=
        if closed && !all.any (·.isLet) then some (all.map (·.toExpr)) else none
      let ec ← match xs with
        | some xs => mkLambdaFVars xs e
        | none => pure e
      let some (r, n, saved, fuel') ← (try compress ec fuel catch _ => pure none) | return e0
      fuel := fuel'
      -- never make things worse: compare with the original proof plus the aux it used
      let env ← getEnv
      let auxVals := inl.filterMap fun a => (env.find? a).bind (·.value? (allowOpaque := true))
      let e0c ← match xs with
        | some xs => mkLambdaFVars xs e0
        | none => pure e0
      let before := dagSize.dagSizeMany (#[e0c] ++ auxVals) 100000000
      let after := dagSize r 100000000
      let ld := letDepth r
      let ln := letNest r
      fuel := { fuel with used := fuel.used + before + 4 * after }
      let mut why := "ok"
      if !(after * 10 < before * 9) then why := "nogain"
      else if ld > cse.maxLetDepth.get opts then why := "letdepth"
      else if ln > cse.maxLetNest.get opts then why := "letnest"
      -- back to the parameters' context
      let mut rOpen := r
      if why == "ok" then
        if let some xs := xs then
          match ← openParams r xs with
          | some r' => rOpen := r'
          | none => why := "shape"
      -- kernel-check the compressed proof exactly once, as an auxiliary theorem added synchronously
      -- (`<decl>._cse_N`, over the variables it uses); the declaration's value becomes its
      -- application. On any kernel error (deterministic timeout, deep recursion, type error) the
      -- environment is restored and the original proof is kept (and checked as usual).
      if why == "ok" && cse.kernelTrial.get opts then
        let ty ← instantiateMVars expectedType
        if ty.hasMVar || rOpen.hasMVar then why := "mvar"
        else
          let env0 ← getEnv
          let res ← tryCatchRuntimeEx
            (do
              let hb := maxHeartbeats.get opts
              let kb := cse.kernelBudget.get opts
              let a ← withOptions (fun o => (Elab.async.set o false) |>
                  fun o => if hb == 0 || kb == 0 then o else maxHeartbeats.set o (min hb kb)) <|
                mkAuxTheorem (kind? := `_cse) (cache := false) ty rOpen
              pure (some a))
            (fun ex => do
              if let some p ← IO.getEnv "CSE_LOG" then
                let h ← IO.FS.Handle.mk p .append
                h.putStrLn s!"KERNEL {declName}: {(← ex.toMessageData.toString).take 300}"
              setEnv env0
              pure none)
          match res with
          | some a => rOpen := a
          | none => why := "kernel"
      let r := if why == "ok" then rOpen else e0
      let t1 ← IO.monoMsNow
      if let some p ← IO.getEnv "CSE_LOG" then
        let h ← IO.FS.Handle.mk p .append
        h.putStrLn s!"{declName}\t{n} lets {nInl} inlined {nCast} casts\t~{saved} nodes saved\t{t1 - t0} ms (inline {tI - t0}) nodes {before} -> {after} letdepth {ld} letnest {ln} {why} fuel {fuel.used}"
      return r
  let r ← tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with initHeartbeats := hb0, maxHeartbeats := cap }) work)
    (fun _ => pure e0)
  IO.setNumHeartbeats hb0
  return r

/-- with `set_option cse true`, wrap every `theorem` body in `cse%`. -/
@[command_elab Lean.Parser.Command.declaration]
def elabCseDecl : CommandElab := fun stx => do
  if !(cse.get (← getOptions)) then throwUnsupportedSyntax
  let decl := stx[1]
  unless decl.getKind == ``Lean.Parser.Command.theorem do throwUnsupportedSyntax
  let val := decl[3]
  unless val.getKind == ``Lean.Parser.Command.declValSimple do throwUnsupportedSyntax
  let body := val[1]
  -- `termination_by` / `decreasing_by`: the goals are elaborated in the body's context; leave them alone
  unless val[2].getArgs.all (fun a => a.getNumArgs == 0) do throwUnsupportedSyntax
  -- already wrapped (we re-enter `elabCommand` below)
  if body.getKind == ``Lean.Parser.Term.noImplicitLambda then throwUnsupportedSyntax
  let body' ← `(no_implicit_lambda% (cse% $(⟨body⟩)))
  let stx' := stx.setArg 1 (decl.setArg 3 (val.setArg 1 body'))
  withRef stx <| elabCommand stx'

end CSE

end
