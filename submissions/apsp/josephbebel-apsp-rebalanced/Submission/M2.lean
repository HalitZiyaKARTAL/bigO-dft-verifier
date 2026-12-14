import Mathlib.Tactic.Linarith.Oracle.SimplexAlgorithm
import Mathlib.Tactic.Ring.Basic
import Lean.Elab.Tactic.FalseOrByContra
import Lean.Elab.Tactic.Omega
import Submission.M1

set_option autoImplicit true
set_option maxHeartbeats 800000

section
/-!
# `omega` override: reflective linear certificates first, stock `omega` as fallback

`omega` goals are first tried by `lincert`: hypotheses (and the negated goal) that are linear
(in)equalities over ℕ/ℤ are reified into `LinCert.C` data, Mathlib's simplex oracle finds Farkas
multipliers, and the proof is one `LinCert.unsat` application over only the facts the certificate
uses, closed by `Eq.refl true`. Conjunctive goals are split first. Anything else (or failure)
goes to the stock `omega`.

With `lincert` on, `ring1` (hence `ring`, and `linarith`'s discharger) also first tries the goal with
the context's `let` variables as opaque atoms (`lincert.ringAtoms`), falling back to stock `ring1`.

Enabled per file with `set_option lincert true` (default off).
The `LINCERT_LOG` environment variable, if set, names a file that receives per-call statistics
(`LINCERT_KT` additionally times the kernel on each certificate); neither changes the produced term.

Determinism: the produced term depends only on the source (and the options below), never on
machine speed or on other declarations elaborated in parallel. All work limits are heartbeat
budgets or explicit counters (no wall-clock deadlines), and all state that influences the result
(the canonicaliser of atoms) is local to one `omega` leaf; the remaining global caches only memoise
pure functions of a hypothesis' type.
-/
open Lean Elab Tactic Meta

namespace LinCertTac
open LinCert

initialize registerTraceClass `lincert

register_option lincert : Bool := { defValue := false, descr := "try reflective certificates before omega" }
register_option lincert.verify : Bool := { defValue := false, descr := "Meta.check the produced term" }
register_option lincert.gen : Bool := {
  defValue := true
  descr := "generalise the atoms of a certificate (debugging: false keeps the plain term)" }
register_option lincert.pre : Nat := {
  defValue := 0
  descr := "debugging: case-split search budget tried before omega (0 = off)" }

def relevanceHb : Nat := 10000000
/-- the case-split search budget per millisecond of the former time budget (~30k heartbeats/ms) -/
def searchHbPerMs : Nat := 30000

structure RS where
  z : Array Expr := #[]
  n : Array Expr := #[]
  zm : Std.HashMap Expr Nat := {}
  nm : Std.HashMap Expr Nat := {}
  touched : Std.HashSet Nat := {}
  /-- the canonicaliser of the current leaf; `none`: raw atoms (for the per-hypothesis cache) -/
  canon? : Option (IO.Ref Lean.Meta.Canonicalizer.State) := none

abbrev RM := StateT RS MetaM

/-- canonical representative of an atom (modulo instances, like `omega`). The canonicaliser's state
belongs to one leaf (`RS.canon?`): a global one would make the representative, hence the proof
term, depend on what other declarations (possibly elaborated in parallel) saw first. -/
def canonE (e : Expr) : RM Expr := do
  let some cref := (← get).canon? | return e
  let e ← instantiateMVars e
  if e.hasMVar then return e
  let cs ← cref.get
  let (e', cs) ← (Lean.Meta.Canonicalizer.canon e).run (s := cs)
  cref.set cs
  return e'

def atomZ (e : Expr) : RM Nat := do
  let e ← canonE e
  let s ← get
  match s.zm.get? e with
  | some i => set { s with touched := s.touched.insert (2 * i) }; return i
  | none => set { s with z := s.z.push e, zm := s.zm.insert e s.z.size, touched := s.touched.insert (2 * s.z.size) }; return s.z.size

def atomN (e : Expr) : RM Nat := do
  let e ← canonE e
  let s ← get
  match s.nm.get? e with
  | some i => set { s with touched := s.touched.insert (2 * i + 1) }; return i
  | none => set { s with n := s.n.push e, nm := s.nm.insert e s.n.size, touched := s.touched.insert (2 * s.n.size + 1) }; return s.n.size

def isNat (α : Expr) : Bool := α.isConstOf ``Nat
def isInt (α : Expr) : Bool := α.isConstOf ``Int

/-- let-bound variables are unfolded, as `omega` does -/
def zetaFVar (e : Expr) : MetaM Expr := do
  let mut e := e
  for _ in [0:8] do
    if e.isFVar then
      if let some v ← e.fvarId!.getValue? then e := v; continue
    break
  return e

/-- unfold every `let` variable of the local context occurring in `e` (repeatedly) -/
def zetaDeltaAll (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if !e.hasFVar then return e
  Meta.transform e (pre := fun x => do
    if let .fvar f := x then
      if let some v ← f.getValue? then return .visit v
    return .continue)

/-- closed ℕ arithmetic (omega evaluates such terms too) -/
partial def constNat? (e : Expr) : Option Nat :=
  if let some k := e.nat? then some k else
  match_expr e with
  | HAdd.hAdd α _ _ _ a b => if isNat α then do pure ((← constNat? a) + (← constNat? b)) else none
  | HMul.hMul α _ _ _ a b => if isNat α then do pure ((← constNat? a) * (← constNat? b)) else none
  | HSub.hSub α _ _ _ a b => if isNat α then do pure ((← constNat? a) - (← constNat? b)) else none
  | HDiv.hDiv α _ _ _ a b =>
    if isNat α then do let y ← constNat? b; if y == 0 then none else pure ((← constNat? a) / y) else none
  | HMod.hMod α _ _ _ a b =>
    if isNat α then do let y ← constNat? b; if y == 0 then none else pure ((← constNat? a) % y) else none
  | HPow.hPow α β _ _ a b =>
    if isNat α && isNat β then do
      let y ← constNat? b
      if y > 1024 then none else pure ((← constNat? a) ^ y)
    else none
  | _ => none

partial def constInt? (e : Expr) : Option Int :=
  if let some k := e.int? then some k else
  match_expr e with
  | HAdd.hAdd α _ _ _ a b => if isInt α then do pure ((← constInt? a) + (← constInt? b)) else none
  | HMul.hMul α _ _ _ a b => if isInt α then do pure ((← constInt? a) * (← constInt? b)) else none
  | HSub.hSub α _ _ _ a b => if isInt α then do pure ((← constInt? a) - (← constInt? b)) else none
  | Neg.neg α _ a => if isInt α then do pure (- (← constInt? a)) else none
  | HPow.hPow α β _ _ a b =>
    if isInt α && isNat β then do
      let y ← constNat? b
      if y > 1024 then none else pure ((← constInt? a) ^ y)
    else none
  | Nat.cast α _ a => if isInt α then do pure (((← constNat? a : Nat) : Int)) else none
  | _ => none

partial def reifyN (e : Expr) : RM (N × Expr) := do
  let e ← zetaFVar e
  if let some k := constNat? e then return (.lit k, mkApp (mkConst ``N.lit) e)
  match_expr e with
  | HAdd.hAdd α _ _ _ a b =>
    if isNat α then
      let (x, xe) ← reifyN a; let (y, ye) ← reifyN b
      return (.add x y, mkApp2 (mkConst ``N.add) xe ye)
  | HMul.hMul α _ _ _ a b =>
    if isNat α then
      if let some k := constNat? a then
        let (y, ye) ← reifyN b; return (.mul k y, mkApp2 (mkConst ``N.mul) a ye)
      if let some k := constNat? b then
        let (x, xe) ← reifyN a; return (.mulR x k, mkApp2 (mkConst ``N.mulR) xe b)
  | _ => pure ()
  let i ← atomN e
  return (.atom i, mkApp (mkConst ``N.atom) (mkRawNatLit i))

/-- `e : ℤ` is a product of casts `↑x * ↑y * …`: the ℕ product (whose cast is defeq to `e`) -/
partial def castOf? (e : Expr) : RM (Option Expr) := do
  match_expr e with
  | Nat.cast α _ x => if isInt α then return some x else return none
  | HMul.hMul α _ _ _ a b =>
    if isInt α then
      let some x ← castOf? a | return none
      let some y ← castOf? b | return none
      return some (← mkAppM ``HMul.hMul #[x, y])
    else return none
  | _ => return none

partial def reifyZ (e : Expr) : RM (Z × Expr) := do
  let e ← zetaFVar e
  if let some k := constInt? e then return (.lit k, mkApp (mkConst ``Z.lit) e)
  match_expr e with
  | HAdd.hAdd α _ _ _ a b =>
    if isInt α then
      let (x, xe) ← reifyZ a; let (y, ye) ← reifyZ b
      return (.add x y, mkApp2 (mkConst ``Z.add) xe ye)
  | HSub.hSub α _ _ _ a b =>
    if isInt α then
      let (x, xe) ← reifyZ a; let (y, ye) ← reifyZ b
      return (.sub x y, mkApp2 (mkConst ``Z.sub) xe ye)
  | Neg.neg α _ a =>
    if isInt α then
      let (x, xe) ← reifyZ a; return (.neg x, mkApp (mkConst ``Z.neg) xe)
  | HMul.hMul α _ _ _ a b =>
    if isInt α then
      if let some k := constInt? a then
        let (y, ye) ← reifyZ b; return (.mul k y, mkApp2 (mkConst ``Z.mul) a ye)
      if let some k := constInt? b then
        let (x, xe) ← reifyZ a; return (.mulR x k, mkApp2 (mkConst ``Z.mulR) xe b)
      -- a product of casts is definitionally the cast of the product
      if let some xy ← castOf? e then
        let (x, xe) ← reifyN xy
        return (.cast x, mkApp (mkConst ``Z.cast) xe)
  | Nat.cast α _ a =>
    if isInt α then
      let (x, xe) ← reifyN a; return (.cast x, mkApp (mkConst ``Z.cast) xe)
  | _ => pure ()
  let i ← atomZ e
  return (.atom i, mkApp (mkConst ``Z.atom) (mkRawNatLit i))

/-- a fact: its reified constraint, the data term, and its proof. -/
structure Fact where
  c : C
  data : Expr
  prf : Expr
  ty : Expr

instance : Inhabited Fact := ⟨⟨.zle (.lit 0) (.lit 0), default, default, default⟩⟩

def mkC (nm : Name) (a b : Expr) : Expr := mkApp2 (mkConst nm) a b

/-- parse a comparison `t` (possibly negated) into a constraint. -/
def parseCmp (neg : Bool) (t : Expr) : RM (Option (C × Expr)) := do
  let t ← whnfR t
  match_expr t with
  | LE.le α _ a b =>
    if isNat α then
      let (x, xe) ← reifyN a; let (y, ye) ← reifyN b
      return some (if neg then (.nnle x y, mkC ``C.nnle xe ye) else (.nle x y, mkC ``C.nle xe ye))
    if isInt α then
      let (x, xe) ← reifyZ a; let (y, ye) ← reifyZ b
      return some (if neg then (.znle x y, mkC ``C.znle xe ye) else (.zle x y, mkC ``C.zle xe ye))
    return none
  | LT.lt α _ a b =>
    if isNat α then
      let (x, xe) ← reifyN a; let (y, ye) ← reifyN b
      return some (if neg then (.nnlt x y, mkC ``C.nnlt xe ye) else (.nlt x y, mkC ``C.nlt xe ye))
    if isInt α then
      let (x, xe) ← reifyZ a; let (y, ye) ← reifyZ b
      return some (if neg then (.znlt x y, mkC ``C.znlt xe ye) else (.zlt x y, mkC ``C.zlt xe ye))
    return none
  | Eq α a b =>
    if neg then return none
    if isNat α then
      let (x, xe) ← reifyN a; let (y, ye) ← reifyN b
      return some (.neq x y, mkC ``C.neq xe ye)
    if isInt α then
      let (x, xe) ← reifyZ a; let (y, ye) ← reifyZ b
      return some (.zeq x y, mkC ``C.zeq xe ye)
    return none
  | _ => return none

/-- facts from a hypothesis proof `h : t` (splitting conjunctions). -/
partial def factsOf (t h : Expr) (depth : Nat := 0) : RM (Array Fact) := do
  let t ← instantiateMVars t
  let t ← if t.isAppOf ``Not then pure t else whnfR t
  let t := match t with
    | .forallE _ p (.const ``False _) _ => mkNot p
    | _ => t
  match_expr t with
  | And a b =>
    if depth > 8 then return #[]
    let l ← factsOf a (mkApp3 (mkConst ``And.left) a b h) (depth + 1)
    let r ← factsOf b (mkApp3 (mkConst ``And.right) a b h) (depth + 1)
    return l ++ r
  | Not p =>
    let p' ← whnfR p
    if p'.isAppOfArity ``Or 2 && depth ≤ 8 then
      let a := p'.appFn!.appArg!; let b := p'.appArg!
      let na := mkLambda `x .default a (mkApp h (mkApp3 (mkConst ``Or.inl) a b (.bvar 0)))
      let nb := mkLambda `x .default b (mkApp h (mkApp3 (mkConst ``Or.inr) a b (.bvar 0)))
      return (← factsOf (mkNot a) na (depth + 1)) ++ (← factsOf (mkNot b) nb (depth + 1))
    match ← parseCmp true p with
    | some (c, d) => return #[⟨c, d, h, t⟩]
    | none => return #[]
  | _ =>
    match ← parseCmp false t with
    | some (c, d) => return #[⟨c, d, h, t⟩]
    | none => return #[]


def _root_.LinCert.N.remap (fn : Nat → Nat) : N → N
  | .atom i => .atom (fn i) | .lit k => .lit k | .add a b => .add (a.remap fn) (b.remap fn)
  | .mul k a => .mul k (a.remap fn) | .mulR a k => .mulR (a.remap fn) k
def _root_.LinCert.Z.remap (fz fn : Nat → Nat) : Z → Z
  | .atom i => .atom (fz i) | .lit k => .lit k | .add a b => .add (a.remap fz fn) (b.remap fz fn)
  | .sub a b => .sub (a.remap fz fn) (b.remap fz fn) | .neg a => .neg (a.remap fz fn)
  | .mul k a => .mul k (a.remap fz fn) | .mulR a k => .mulR (a.remap fz fn) k | .cast a => .cast (a.remap fn)
def _root_.LinCert.C.remap (fz fn : Nat → Nat) : C → C
  | .zle a b => .zle (a.remap fz fn) (b.remap fz fn) | .zlt a b => .zlt (a.remap fz fn) (b.remap fz fn)
  | .zeq a b => .zeq (a.remap fz fn) (b.remap fz fn) | .znle a b => .znle (a.remap fz fn) (b.remap fz fn)
  | .znlt a b => .znlt (a.remap fz fn) (b.remap fz fn)
  | .nle a b => .nle (a.remap fn) (b.remap fn) | .nlt a b => .nlt (a.remap fn) (b.remap fn)
  | .neq a b => .neq (a.remap fn) (b.remap fn) | .nnle a b => .nnle (a.remap fn) (b.remap fn)
  | .nnlt a b => .nnlt (a.remap fn) (b.remap fn)

initialize propRef : IO.Ref (Std.HashMap FVarId (Expr × Bool)) ← IO.mkRef {}

/-- `isProp d.type`, cached per fvar. -/
def isPropDecl (d : LocalDecl) : MetaM Bool := do
  if let some (t, b) := (← propRef.get).get? d.fvarId then
    if t == d.type then return b
  let b ← isProp d.type
  propRef.modify (·.insert d.fvarId (d.type, b))
  return b

structure CEntry where
  type : Expr
  facts : Array Fact
  z : Array Expr
  n : Array Expr

initialize cacheRef : IO.Ref (Std.HashMap FVarId CEntry) ← IO.mkRef {}

/-- facts of a local hypothesis, cached per fvar, renumbered into `st`. The cache holds raw
(uncanonicalised) atoms, a pure function of the hypothesis' type, so that a cache hit and a miss
give the same result; the atoms are canonicalised by `atomZ`/`atomN` here. -/
def factsOfDecl (d : LocalDecl) : RM (Array Fact) := do
  let cache ← cacheRef.get
  let ent ← match cache.get? d.fvarId with
    | some e => if e.type == d.type then pure e else fresh
    | none => fresh
  if ent.facts.isEmpty then return #[]
  let zs ← ent.z.mapM atomZ
  let ns ← ent.n.mapM atomN
  return ent.facts.map fun f => { f with c := f.c.remap (fun i => zs[i]!) (fun i => ns[i]!) }
where
  fresh : RM CEntry := do
    let (fs, st) ← (factsOf d.type d.toExpr).run {}   -- `canon? := none`: raw atoms
    let e : CEntry := ⟨d.type, fs, st.z, st.n⟩
    cacheRef.modify (·.insert d.fvarId e)
    return e

/-- the variables (`1 + i` for ℤ atoms, `1 + nz + i` for ℕ atoms) occurring in a constraint -/
def varsC (nz : Nat) (c : C) : Array Nat :=
  let rec goN : N → Array Nat → Array Nat
    | .atom i, acc => acc.push (1 + nz + i)
    | .lit _, acc => acc
    | .add a b, acc => goN b (goN a acc)
    | .mul _ a, acc => goN a acc
    | .mulR a _, acc => goN a acc
  let rec goZ : Z → Array Nat → Array Nat
    | .atom i, acc => acc.push (1 + i)
    | .lit _, acc => acc
    | .add a b, acc => goZ b (goZ a acc)
    | .sub a b, acc => goZ b (goZ a acc)
    | .neg a, acc => goZ a acc
    | .mul _ a, acc => goZ a acc
    | .mulR a _, acc => goZ a acc
    | .cast a, acc => goN a acc
  let raw := match c with
    | .zle a b | .zlt a b | .zeq a b | .znle a b | .znlt a b => goZ b (goZ a #[])
    | .nle a b | .nlt a b | .neq a b | .nnle a b | .nnlt a b => goN b (goN a #[])
  (raw.foldl (fun (s : Std.HashSet Nat) v => s.insert v) {}).toArray

/-- linexp of an inequality `l ≤ r` (i.e. `l - r ≤ 0`) for the oracle: var 0 = constant, then ℤ atoms,
then ℕ atoms. -/
def linexp (nz : Nat) (q : I) : Mathlib.Tactic.Linarith.Linexp := Id.run do
  let mut l : List (Nat × Int) := []
  let c : Int := (q.l.c : Int) - q.r.c
  if c != 0 then l := (0, c) :: l
  let mut i := 0
  let mut xs := q.l.z; let mut ys := q.r.z
  while !xs.isEmpty || !ys.isEmpty do
    let a : Int := (xs.headD 0 : Int) - ys.headD 0
    if a != 0 then l := (1 + i, a) :: l
    i := i + 1; xs := xs.tail; ys := ys.tail
  i := 0; xs := q.l.n; ys := q.r.n
  while !xs.isEmpty || !ys.isEmpty do
    let a : Int := (xs.headD 0 : Int) - ys.headD 0
    if a != 0 then l := (1 + nz + i, a) :: l
    i := i + 1; xs := xs.tail; ys := ys.tail
  -- decreasing keys (distinct indices); `l` is already in decreasing order
  return l

def mkListLit (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) ty x acc) (mkApp (mkConst ``List.nil [0]) ty)

def logLine (s : String) : IO Unit := do
  if let some p ← IO.getEnv "LINCERT_LOG" then
    let h ← IO.FS.Handle.mk p .append
    h.putStrLn s

/-- try to close `g : False` by a reflective certificate. -/
initialize oracleRef : IO.Ref Nat ← IO.mkRef 0
initialize kernelRef : IO.Ref (Nat × Nat) ← IO.mkRef (0, 0)
initialize profRef : IO.Ref (Array Nat) ← IO.mkRef (Array.replicate 12 0)
def prof (i : Nat) (t0 : Nat) : IO Unit := do
  let t1 ← IO.monoNanosNow
  profRef.modify fun a => a.modify i (· + (t1 - t0))
initialize loopRef : IO.Ref (Nat × Nat × Nat) ← IO.mkRef (0, 0, 0)

/-- the linear facts of all (non-denied) hypotheses, with their atom table, and the index of the first
fact of the last hypothesis that has facts -/
def collectFacts (cref : IO.Ref Lean.Meta.Canonicalizer.State) (deny : Std.HashSet FVarId) :
    MetaM (Array Fact × RS × Nat) := do
  let mut facts : Array Fact := #[]
  let mut st : RS := { canon? := some cref }
  let mut lastStart := 0
  let tS ← IO.monoNanosNow
  for d in ← getLCtx do
    if d.isImplementationDetail || deny.contains d.fvarId then continue
    if !(← isPropDecl d) then continue
    let (fs, st') ← (factsOfDecl d).run st
    if !fs.isEmpty then lastStart := facts.size
    st := st'; facts := facts ++ fs
  let tL ← IO.monoNanosNow
  loopRef.modify fun (a, b, c) => (a + (tL - tS), b + facts.size, c + 1)
  return (facts, st, lastStart)

/-- the certificate; `bfsDone` (a local ref of the caller) records whether the relevance BFS
(bounded by `depth` rounds) was exhaustive -/
def certFrom (facts0 : Array Fact) (st : RS) (lastStart : Nat) (depth : Nat)
    (bfsDone : Option (IO.Ref Bool) := none) : MetaM (Option Expr) := do
  let mut facts := facts0
  if facts.isEmpty then return none
  let nz := st.z.size; let nn := st.n.size
  let tL ← IO.monoNanosNow
  -- relevance: facts connected (through shared atoms) to the last hypothesis (the negated goal)
  let fv : Array (Array Nat) := facts.map fun f => varsC nz f.c
  let mut adj : Std.HashMap Nat (Array Nat) := {}
  for i in [0:facts.size] do
    for v in fv[i]! do adj := adj.insert v ((adj.getD v #[]).push i)
  let mut inc := Array.replicate facts.size false
  let mut seen : Std.HashSet Nat := {}
  let mut frontier : Array Nat := #[]
  for i in [lastStart:facts.size] do
    inc := inc.set! i true
    for v in fv[i]! do
      if !seen.contains v then seen := seen.insert v; frontier := frontier.push v
  let mut round := 0
  while !frontier.isEmpty && round < depth do
    round := round + 1
    let mut next : Array Nat := #[]
    for v in frontier do
      for i in adj.getD v #[] do
        if !inc[i]! then
          inc := inc.set! i true
          for w in fv[i]! do
            if !seen.contains w then seen := seen.insert w; next := next.push w
    frontier := next
  if let some r := bfsDone then r.set frontier.isEmpty
  let keep := (List.range facts.size).filter (inc[·]!)
  let relV := seen
  facts := keep.toArray.map (facts[·]!)
  let lexK := facts.map fun f => f.c.ineqs.map (linexp nz)
  let tA ← IO.monoNanosNow
  prof 3 tL
  -- 2. oracle
  let mut comps : Array Mathlib.Tactic.Linarith.Comp := #[]
  let mut owner : Array Nat := #[]
  for i in [0:facts.size] do
    for l in lexK[i]! do
      comps := comps.push ⟨.le, l⟩; owner := owner.push i
  let nPolys := comps.size
  for i in [0:nn] do
    if relV.contains (1 + nz + i) then comps := comps.push ⟨.le, [(1 + nz + i, -1)]⟩
  comps := comps.push ⟨.lt, [(0, -1)]⟩
  trace[lincert] "comps {comps.toList.map fun c => (repr c.str, c.coeffs)}"
  let orc := if comps.size ≤ 40 then Mathlib.Tactic.Linarith.CertificateOracle.simplexAlgorithmDense else Mathlib.Tactic.Linarith.CertificateOracle.simplexAlgorithmSparse
  let some cert ← (try some <$> orc.produceCertificate comps.toList (nz + nn)
    catch _ => pure none) | return none
  let tB ← IO.monoNanosNow
  prof 8 tA
  oracleRef.modify (· + (tB - tA))
  if (← IO.getEnv "LINCERT_LOG").isSome then
    logLine s!"ORC\t{(tB - tA) / 1000000}\t{comps.size}\t{nz + nn}\t{cert.getD comps.size.pred 0 != 0}"
  trace[lincert] "cert {cert.toList}"
  if cert.getD comps.size.pred 0 == 0 then return none
  let tP0 ← IO.monoNanosNow
  -- 3. keep only the used facts, re-reify them compactly
  let mut used : Array Nat := #[]
  for j in [0:nPolys] do
    if cert.getD j 0 != 0 && !used.contains owner[j]! then used := used.push owner[j]!
  let mut st2 : RS := { canon? := st.canon? }
  let mut cs : Array C := #[]
  let mut datas : Array Expr := #[]
  let mut prfs : Array Expr := #[]
  let mut tys : Array Expr := #[]
  let mut mults : Array Nat := #[]
  for i in used do
    let f := facts[i]!
    let (fs, st') ← (factsOf f.ty f.prf 100).run st2   -- depth 100: no further splitting
    let some f' := fs[0]? | return none
    st2 := st'
    cs := cs.push f'.c; datas := datas.push f'.data; prfs := prfs.push f'.prf; tys := tys.push f'.ty
  -- multipliers in the order of polysOf cs (owner order is fact order; `used` may be unordered)
  let mut starts : Array Nat := Array.mkEmpty facts.size
  let mut acc := 0
  for f in facts do
    starts := starts.push acc
    acc := acc + (match f.c with | .zeq .. | .neq .. => 2 | _ => 1)
  for i in used do
    let n := match facts[i]!.c with | .zeq .. | .neq .. => 2 | _ => 1
    for k in [0:n] do mults := mults.push (cert.getD (starts[i]! + k) 0)
  trace[lincert] "used {used} mults {mults}"
  let tP1 ← IO.monoNanosNow
  prof 5 tP0
  let chk := check cs.toList mults.toList
  if !chk then return none
  prof 6 tP1
  -- 4. build the term
  let σ := mkListLit (mkConst ``Int) st2.z.toList
  let ρ := mkListLit (mkConst ``Nat) st2.n.toList
  let csE := mkListLit (mkConst ``C) datas.toList
  let certE := mkListLit (mkConst ``Nat) (mults.toList.map mkRawNatLit)
  -- fix the `And.intro` type arguments by elaborating against the expected type
  let allTy := mkApp3 (mkConst ``All) σ ρ csE
  let all ← mkAllProof σ ρ datas.toList prfs.toList
  let hc := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let prf := mkApp6 (mkConst ``unsat) σ ρ csE certE all hc
  -- generalise the atoms: the kernel then never compares `ρ.getD i 0` with an atom that it could
  -- unfold (lazy delta reduction may unfold the atom's definition instead of the list lookup)
  let some prf ← (do
    if !lincert.gen.get (← getOptions) then return some prf
    let atZ := st2.z; let atN := st2.n
    let now ← IO.getNumHeartbeats
    -- a small hard budget; on any failure there is no certificate (the leaf falls back to omega)
    tryCatchRuntimeEx (withTheReader Core.Context (fun c => { c with initHeartbeats := now, maxHeartbeats := 3000000 }) do
      withLocalDeclsD (atZ.map fun _ => (`a, fun _ => pure (mkConst ``Int))) fun zv =>
      withLocalDeclsD (atN.map fun _ => (`b, fun _ => pure (mkConst ``Nat))) fun nv => do
        -- atoms were reified after unfolding `let` variables (`zetaFVar`); unfold them in the atoms
        -- and in the fact types alike, so that `kabstract` finds every occurrence (the certificate
        -- ends up in `mkAuxTheorem (zetaDelta := true)`, which unfolds them in the final term anyway)
        let mut pairs : Array (Expr × Expr) := #[]
        for i in [0:atZ.size] do pairs := pairs.push (← zetaDeltaAll atZ[i]!, zv[i]!)
        for i in [0:atN.size] do pairs := pairs.push (← zetaDeltaAll atN[i]!, nv[i]!)
        pairs := pairs.qsort fun a b => a.1.approxDepth > b.1.approxDepth
        let mut tys' : Array Expr := #[]
        for t in tys do
          let mut t ← zetaDeltaAll t
          for (a, v) in pairs do
            let t' ← withReducible <| kabstract t a
            if t'.hasLooseBVars then t := t'.instantiate1 v
          -- abstracting an atom inside a dependent type (`Fin m`, …) can be ill-typed: reject
          Meta.check t
          tys' := tys'.push t
        let σ' := mkListLit (mkConst ``Int) zv.toList
        let ρ' := mkListLit (mkConst ``Nat) nv.toList
        withLocalDeclsD (tys'.map fun t => (`h, fun _ => pure t)) fun hv => do
          for i in [0:datas.size] do
            let dn := mkApp3 (mkConst ``C.denote) σ' ρ' datas[i]!
            unless ← isDefEq tys'[i]! dn do throwError "gen"
          let all' ← mkAllProof σ' ρ' datas.toList hv.toList
          let body := mkApp6 (mkConst ``unsat) σ' ρ' csE certE all' hc
          let lam ← mkLambdaFVars (zv ++ nv ++ hv) body
          return some (mkAppN lam (atZ ++ atN ++ prfs))) (fun ex => do
            if (← IO.getEnv "LINCERT_LOG").isSome then
              logLine s!"GENFAIL {(← ex.toMessageData.toString).take 200}"
            return none) : MetaM (Option Expr)) | return none
  if (← IO.getEnv "LINCERT_KT").isSome then
    let tk0 ← IO.monoNanosNow
    let kr := Lean.Kernel.isDefEq (← getEnv) (← getLCtx) (mkApp2 (mkConst ``LinCert.check) csE certE) (mkConst ``Bool.true)
    let ok := match kr with | .ok b => b | .error _ => false
    let tk1 ← IO.monoNanosNow
    kernelRef.modify fun (a, b) => (a + (tk1 - tk0), b + (if ok then 1 else 0))
    logLine s!"KT\t{tk1 - tk0}\t{cs.size}\t{st2.z.size}\t{st2.n.size}\t{ok}"
  if lincert.verify.get (← getOptions) then
    unless ← isDefEq (← inferType all) allTy do return none
    try Meta.check prf catch _ => return none
  prof 9 tB
  return some prf
where
  mkAllProof (σ ρ : Expr) : List Expr → List Expr → MetaM Expr
    | d :: ds, h :: hs => do
      let rest ← mkAllProof σ ρ ds hs
      let a := mkApp3 (mkConst ``C.denote) σ ρ d
      let b := mkApp3 (mkConst ``All) σ ρ (mkListLit (mkConst ``C) ds)
      return mkApp4 (mkConst ``And.intro) a b h rest
    | _, _ => return mkConst ``True.intro

def certTerm (cref : IO.Ref Lean.Meta.Canonicalizer.State) (deny : Std.HashSet FVarId := {})
    (depth : Nat := 1000) : MetaM (Option Expr) := do
  let tTot ← IO.monoNanosNow
  let (facts, st, lastStart) ← collectFacts cref deny
  let r ← certFrom facts st lastStart depth
  prof 7 tTot
  return r

/-- disjunctions available in the context: `A ∨ B`, `¬(a = b)` / `a ≠ b` on ℕ/ℤ, `¬(A ∧ B)`. -/
def disjOf (t h : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let t ← instantiateMVars t
  let t ← match t with
    | .forallE _ p (.const ``False _) _ => pure (mkNot p)
    | _ => if t.isAppOf ``Ne then pure t else pure t
  if t.isAppOfArity ``Ne 3 then
    let α := t.appFn!.appFn!.appArg!; let a := t.appFn!.appArg!; let b := t.appArg!
    if isNat α then
      return some (← mkAppM ``LT.lt #[a, b], ← mkAppM ``LT.lt #[b, a], mkApp3 (mkConst ``Nat.lt_or_gt_of_ne) a b h)
    if isInt α then
      return some (← mkAppM ``LT.lt #[a, b], ← mkAppM ``LT.lt #[b, a], mkApp3 (mkConst ``Int.lt_or_gt_of_ne) a b h)
    return none
  if t.isAppOfArity ``Not 1 then
    let p ← whnfR t.appArg!
    match_expr p with
    | Eq α a b =>
      if isNat α then
        return some (← mkAppM ``LT.lt #[a, b], ← mkAppM ``LT.lt #[b, a], mkApp3 (mkConst ``Nat.lt_or_gt_of_ne) a b h)
      if isInt α then
        return some (← mkAppM ``LT.lt #[a, b], ← mkAppM ``LT.lt #[b, a], mkApp3 (mkConst ``Int.lt_or_gt_of_ne) a b h)
      return none
    | And a b => return some (mkNot a, mkNot b,
        mkApp4 (mkConst ``Iff.mp) (mkNot (mkAnd a b)) (mkOr (mkNot a) (mkNot b)) (mkApp2 (mkConst ``Classical.not_and_iff_not_or_not) a b) h)
    | _ => return none
  let t ← whnfR t
  if t.isAppOfArity ``Or 2 then return some (t.appFn!.appArg!, t.appArg!, h)
  return none

/-- register the atoms of every comparison inside a proposition (through `∧ ∨ ¬ ≠ → False`, also
negated equalities, which are not linear facts but are split later). -/
partial def scanAtoms (t : Expr) (depth : Nat := 0) : RM Unit := do
  let t ← instantiateMVars t
  let t ← if t.isAppOf ``Not || t.isAppOf ``Ne then pure t else whnfR t
  if let .forallE _ p (.const ``False _) _ := t then
    if depth ≤ 8 then scanAtoms p (depth + 1)
    return
  let cmp (α a b : Expr) : RM Unit := do
    if isNat α then do let _ ← reifyN a; let _ ← reifyN b
    else if isInt α then do let _ ← reifyZ a; let _ ← reifyZ b
  match_expr t with
  | And a b => if depth ≤ 8 then do scanAtoms a (depth + 1); scanAtoms b (depth + 1)
  | Or a b => if depth ≤ 8 then do scanAtoms a (depth + 1); scanAtoms b (depth + 1)
  | Not p => if depth ≤ 8 then scanAtoms p (depth + 1)
  | Ne α a b => cmp α a b
  | Eq α a b => cmp α a b
  | LE.le α _ a b => cmp α a b
  | LT.lt α _ a b => cmp α a b
  | _ => pure ()

def posLit (k : Expr) : Option Nat := match constNat? k with | some n => if n > 0 then some n else none | none => none
def posLitZ (k : Expr) : Option Int := match constInt? k with | some n => if n > 0 then some n else none | none => none

/-- side facts (proofs) for a non-linear ℕ atom `a - b`, `x / k`, `x % k`, `min`, `max`, `toNat`. -/
def sideFactsN (a : Expr) : MetaM (Array (Name × Expr)) := do
  let mut out : Array (Name × Expr) := #[]
  let add (n : Name) (e : Expr) (acc : Array (Name × Expr)) := acc.push (n, e)
  match_expr a with
  | HSub.hSub α _ _ _ x y =>
    if isNat α then
      out := add `hside (mkApp2 (mkConst ``sub_ge) x y) out
      out := add `hside (mkApp2 (mkConst ``sub_le) x y) out
      out := add (if (constNat? y).isSome then `hsubc else `hsubn) (mkApp2 (mkConst ``sub_cases) x y) out
  | HDiv.hDiv α _ _ _ x k =>
    if isNat α && (posLit k).isSome then
      let hk ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, k])
      out := add `hside (mkApp2 (mkConst ``div_lb) x k) out
      out := add `hside (mkApp3 (mkConst ``div_ub) x k hk) out
  | HMod.hMod α _ _ _ x k =>
    if isNat α && (posLit k).isSome then
      let hk ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, k])
      out := add `hside (mkApp2 (mkConst ``mod_eq) x k) out
      out := add `hside (mkApp3 (mkConst ``mod_lt) x k hk) out
      out := add `hside (mkApp2 (mkConst ``div_lb) x k) out
      out := add `hside (mkApp3 (mkConst ``div_ub) x k hk) out
  | Min.min α _ x y =>
    if isNat α then
      out := add `hside (mkApp2 (mkConst ``Nat.min_le_left) x y) out
      out := add `hside (mkApp2 (mkConst ``Nat.min_le_right) x y) out
      out := add `hsubn (mkApp2 (mkConst ``LinCert.min_cases) x y) out
  | Max.max α _ x y =>
    if isNat α then
      out := add `hside (mkApp2 (mkConst ``Nat.le_max_left) x y) out
      out := add `hside (mkApp2 (mkConst ``Nat.le_max_right) x y) out
      out := add `hsubn (mkApp2 (mkConst ``LinCert.max_cases) x y) out
  | Int.toNat x =>
    out := add `hside (mkApp (mkConst ``toNat_ge) x) out
    out := add `hsubn (mkApp (mkConst ``toNat_cases) x) out
  | _ => pure ()
  return out

def sideFactsZ (a : Expr) : MetaM (Array (Name × Expr)) := do
  let mut out : Array (Name × Expr) := #[]
  match_expr a with
  | HMod.hMod α _ _ _ x k =>
    if isInt α && (posLitZ k).isSome then
      let hk ← mkDecideProof (← mkAppM ``LT.lt #[(← mkAppM ``OfNat.ofNat #[mkConst ``Int, mkRawNatLit 0]), k])
      out := out.push (`hside, mkApp2 (mkConst ``emod_eq) x k)
      out := out.push (`hside, mkApp3 (mkConst ``emod_nonneg) x k hk)
      out := out.push (`hside, mkApp3 (mkConst ``emod_lt) x k hk)
  | Min.min α _ x y => if isInt α then out := out.push (`hsubn, mkApp2 (mkConst ``zmin_cases) x y)
  | Max.max α _ x y => if isInt α then out := out.push (`hsubn, mkApp2 (mkConst ``zmax_cases) x y)
  | _ => pure ()
  return out

structure Seen where
  n : Std.HashSet Expr := {}
  z : Std.HashSet Expr := {}

/-- relevant hypotheses (those connected, through shared atoms, to the last hypothesis with atoms)
and the side facts of the atoms reached. Returns the denied (irrelevant) fvars and side proofs. -/
def relevance (cref : IO.Ref Lean.Meta.Canonicalizer.State) (deny : Std.HashSet FVarId) (hbDl : Nat) :
    MetaM (Option (Std.HashSet FVarId × Array (Name × Expr))) := do
  let mut st : RS := { canon? := some cref }
  let mut info : Array (FVarId × Array Nat) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || deny.contains d.fvarId then continue
    if !(← isPropDecl d) then continue
    st := { st with touched := {} }
    let ((), st') ← (scanAtoms d.type).run st
    st := st'
    if !st.touched.isEmpty then info := info.push (d.fvarId, st.touched.toArray)
  let some (_, seed) := info.back? | return some (deny, #[])
  let mut S : Std.HashSet Nat := {}
  for v in seed do S := S.insert v
  let mut sf : Array (Name × Expr) := #[]
  let mut seen : Seen := {}
  let mut changed := true
  let mut rounds := 0
  while changed && rounds < 120 do
    changed := false; rounds := rounds + 1
    if (← IO.getNumHeartbeats) > hbDl || sf.size > 150 || S.size > 600 then return none
    for (_, as) in info do
      if as.any S.contains then
        for v in as do
          if !S.contains v then S := S.insert v; changed := true
    -- side facts of the atoms reached
    for v in S.toArray do
      if v % 2 == 1 then
        let e := st.n[v / 2]!
        if seen.n.contains e then continue
        seen := { seen with n := seen.n.insert e }
        let fs ← sideFactsN e
        for (nm, f) in fs do
          sf := sf.push (nm, f)
          st := { st with touched := {} }
          let ((), st') ← (scanAtoms (← inferType f)).run st
          st := st'
          for w in st.touched do if !S.contains w then S := S.insert w; changed := true
      else
        let e := st.z[v / 2]!
        if seen.z.contains e then continue
        seen := { seen with z := seen.z.insert e }
        let fs ← sideFactsZ e
        for (nm, f) in fs do
          sf := sf.push (nm, f)
          st := { st with touched := {} }
          let ((), st') ← (scanAtoms (← inferType f)).run st
          st := st'
          for w in st.touched do if !S.contains w then S := S.insert w; changed := true
  let mut deny' := deny
  for (fv, as) in info do
    if !as.any S.contains then deny' := deny'.insert fv
  return some (deny', sf)

/-- case-split search for `False`: certificate, else split one available disjunction and prove both
branches (backtracking over the choice), within `budget` certificate attempts. -/
partial def search (cref : IO.Ref Lean.Meta.Canonicalizer.State) (deny : Std.HashSet FVarId)
    (budget : IO.Ref Nat) (hbCap : Nat) (fuel : Nat)
    (done : Std.HashSet FVarId) : MetaM (Option Expr) := do
  if (← budget.get) == 0 || (← IO.getNumHeartbeats) > hbCap then return none
  budget.modify (· - 1)
  let tc0 ← IO.monoNanosNow
  let r ← certTerm cref deny
  prof 1 tc0
  profRef.modify fun a => a.modify 2 (· + 1)
  if let some p := r then return some p
  if fuel == 0 then return none
  let mut cands : Array (Nat × Nat × LocalDecl × Expr × Expr × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || deny.contains d.fvarId || done.contains d.fvarId then continue
    if !(← isPropDecl d) then continue
    let some (a, b, h) ← disjOf d.type d.toExpr | continue
    let prio := if d.userName == `hsubn then 0 else if d.userName == `hsubc then 3 else if d.userName == `hside then 2 else 1
    cands := cands.push (prio, cands.size, d, a, b, h)
  cands := cands.qsort fun x y => x.1 < y.1 || (x.1 == y.1 && x.2.1 < y.2.1)
  for (_, _, d, a, b, h) in cands do
    let done' := done.insert d.fvarId
    let some pa ← withLocalDeclD `ha a fun ha => do
        let some p ← search cref deny budget hbCap (fuel - 1) done' | return none
        return some (← mkLambdaFVars #[ha] p) | continue
    let some pb ← withLocalDeclD `hb b fun hb => do
        let some p ← search cref deny budget hbCap (fuel - 1) done' | return none
        return some (← mkLambdaFVars #[hb] p) | continue
    return some (mkApp6 (mkConst ``Or.elim) a b (mkConst ``False) h pa pb)
  return none

/-- prove `False`: relevance filter, side facts of the reached atoms, then `search`. -/
def proveFalseTerm (cref : IO.Ref Lean.Meta.Canonicalizer.State) (deny : Std.HashSet FVarId)
    (budgetN : Nat) (fuel : Nat) (ms : Nat := 300) (hbBudget : Nat := 1000000000000) :
    MetaM (Option Expr) := do
  let tr0 ← IO.monoNanosNow
  let hr0 ← IO.getNumHeartbeats
  let rel ← relevance cref deny (hr0 + relevanceHb)
  let hr1 ← IO.getNumHeartbeats
  prof 0 tr0
  if (← IO.getEnv "LINCERT_LOG").isSome then
    logLine s!"REL\t{rel.isSome}\t{((← IO.monoNanosNow) - tr0) / 1000000}\t{hr1 - hr0}"
  let some (deny', sf) := rel | return none
  let nd := (sf.filter fun (nm, _) => nm != `hside).size
  let budgetN := min 200 (budgetN + 3 * nd)
  let ms := min 1500 (ms + 25 * nd)
  let budget ← IO.mkRef budgetN
  let ts0 ← IO.monoNanosNow
  let cctx ← readThe Core.Context
  let now ← IO.getNumHeartbeats
  let remaining := (cctx.initHeartbeats + cctx.maxHeartbeats) - min now (cctx.initHeartbeats + cctx.maxHeartbeats)
  -- the former `ms` time budget, as heartbeats
  let hbCap := now + (min (ms * searchHbPerMs)
    (min hbBudget (if cctx.maxHeartbeats == 0 then 1000000000000 else remaining / 5)))
  let r ← (do
    if sf.isEmpty then return ← search cref deny' budget hbCap fuel {}
    let tys ← sf.mapM fun (_, f) => inferType f
    withLocalDeclsDND ((sf.zip tys).map fun ((nm, _), t) => (nm, t)) fun hs => do
      let some p ← search cref deny' budget hbCap fuel {} | return none
      return some (mkAppN (← mkLambdaFVars hs p) (sf.map (·.2))))
  let ts1 ← IO.monoNanosNow
  if (← IO.getEnv "LINCERT_LOG").isSome then
    logLine s!"SEARCH\t{r.isSome}\t{budgetN - (← budget.get)}\t{(ts1 - ts0) / 1000000}\t{sf.size}\t{deny'.size}\thb {(← IO.getNumHeartbeats) - now} cap {hbCap - now} ms {ms}"
  return r

initialize statsRef : IO.Ref (Nat × Nat × Nat) ← IO.mkRef (0, 0, 0)
initialize timeRef : IO.Ref (Nat × Nat × Nat) ← IO.mkRef (0, 0, 0)

/-- run lincert's own work under a separate heartbeat cap and give the heartbeats back afterwards, so
that it never counts against (nor exhausts) the enclosing declaration's budget; on a runtime
exception (timeout) return `dflt`. -/
def uncounted {α} (cap : Nat) (dflt : MetaM α) (x : MetaM α) : MetaM α := do
  let hb0 ← IO.getNumHeartbeats
  let cap' := if (← readThe Core.Context).maxHeartbeats == 0 then 0 else cap
  let r ← tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with initHeartbeats := hb0, maxHeartbeats := cap' }) x)
    (fun _ => dflt)
  IO.setNumHeartbeats hb0
  return r

/-- close a `False` goal: (1) certificate from all facts; (2) otherwise run omega, and retry the
certificate (with side facts and case splits) on only the hypotheses omega's proof mentions;
(3) otherwise keep omega's proof (as an auxiliary theorem, like stock omega). -/
def leaf (g : MVarId) (cfg : Omega.OmegaConfig) : MetaM Unit := g.withContext do
  let t0 ← IO.monoNanosNow
  let s0 ← saveState
  -- the canonicaliser of this leaf (see `canonE`)
  let cref ← IO.mkRef ({} : Lean.Meta.Canonicalizer.State)
  let bfsDone ← IO.mkRef true
  let r ← uncounted 60000000 (pure none) (try
      let (facts, st, lastStart) ← collectFacts cref {}
      match ← certFrom facts st lastStart 2 bfsDone with
      | some p => pure (some p)
      | none => if (← bfsDone.get) then pure none else certFrom facts st lastStart 1000
    catch _ => s0.restore; pure none)
  let t1 ← IO.monoNanosNow
  timeRef.modify fun (a, b, c) => (a + (t1 - t0), b, c)
  if let some p := r then
    g.assign p; statsRef.modify fun (a, b, c) => (a + 1, b, c); return
  let t1' ← IO.monoNanosNow
  let preB := lincert.pre.get (← getOptions)
  let r0 ← (if preB == 0 then pure none else try proveFalseTerm cref {} preB 24 catch _ => pure none)
  let t1'' ← IO.monoNanosNow
  timeRef.modify fun (a, b, c) => (a, b + (t1'' - t1'), c)
  if let some p := r0 then
    g.assign p; statsRef.modify fun (a, b, c) => (a, b + 1, c); return
  s0.restore
  let type ← g.getType
  let g' ← mkFreshExprSyntheticOpaqueMVar type
  let to0 ← IO.monoNanosNow
  let hbO0 ← IO.getNumHeartbeats
  Lean.Elab.Tactic.Omega.omega (← getLocalHyps).toList g'.mvarId! cfg
  let hbOmega := (← IO.getNumHeartbeats) - hbO0
  prof 4 to0
  let prf ← instantiateMVars g'
  let used := (collectFVars {} prf).fvarSet
  let mut deny : Std.HashSet FVarId := {}
  for d in ← getLCtx do
    if !used.contains d.fvarId then deny := deny.insert d.fvarId
  let t2 ← IO.monoNanosNow
  timeRef.modify fun (a, b, c) => (a, b + (t2 - t1), c)
  if (← IO.getEnv "LINCERT_LOG").isSome then
    let mut ls : Array String := #[]
    for d in ← getLCtx do
      if used.contains d.fvarId && (← isProp d.type) then ls := ls.push s!"  {← ppExpr d.type}"
    logLine s!"PREFAIL\n{String.intercalate "\n" ls.toList}"
  let s ← saveState
  let r ← uncounted 60000000 (pure none) (proveFalseTerm cref deny 40 24 300 (2 * hbOmega + 2000000))
  let t3 ← IO.monoNanosNow
  timeRef.modify fun (a, b, c) => (a, b, c + (t3 - t2))
  if let some p := r then
    g.assign (← mkAuxTheorem (← g.getType) p (zetaDelta := true)); statsRef.modify fun (a, b, c) => (a, b + 1, c); return
  s.restore
  if (← IO.getEnv "LINCERT_LOG").isSome then
    let mut ls : Array String := #[]
    for d in ← getLCtx do
      if used.contains d.fvarId && (← isProp d.type) then ls := ls.push s!"  {← ppExpr d.type}"
    logLine s!"KEPT\n{String.intercalate "\n" ls.toList}"
  -- re-run omega on only the hypotheses its first proof references: shorter coefficient lists
  let prf0 := prf
  let usedO := (collectFVars {} (← instantiateMVars prf)).fvarSet
  let sK ← saveState
  let prf ← uncounted 60000000 (do sK.restore; pure prf0) (do
    let mut hyps2 : List Expr := []
    for h in ← getLocalHyps do
      if usedO.contains h.fvarId! || !(← isProp (← inferType h)) then hyps2 := hyps2 ++ [h]
    let g2 ← mkFreshExprSyntheticOpaqueMVar type
    let now ← IO.getNumHeartbeats
    let cap := 2 * hbOmega + 2000000
    withTheReader Core.Context (fun c => { c with initHeartbeats := now, maxHeartbeats := cap }) do
      Lean.Elab.Tactic.Omega.omega hyps2 g2.mvarId! cfg
    let p2 ← instantiateMVars g2
    pure p2)
  g.assign (← mkAuxTheorem type prf (zetaDelta := true))
  statsRef.modify fun (a, b, c) => (a, b, c + 1)

/-- split `∧` goals, then `falseOrByContra`, then `leaf`. -/
partial def lincertCore (g : MVarId) (cfg : Omega.OmegaConfig) : MetaM Unit := do
  let t ← whnfR (← instantiateMVars (← g.getType))
  if t.isAppOfArity ``And 2 then
    let a := t.appFn!.appArg!; let b := t.appArg!
    let ga ← mkFreshExprSyntheticOpaqueMVar a
    let gb ← mkFreshExprSyntheticOpaqueMVar b
    g.assign (mkApp4 (mkConst ``And.intro) a b ga gb)
    lincertCore ga.mvarId! cfg; lincertCore gb.mvarId! cfg
    return
  let some g' ← g.falseOrByContra | return
  leaf g' cfg

@[tactic Lean.Parser.Tactic.omega]
def evalOmegaLinCert : Tactic
  | `(tactic| omega%$tk $cfg:optConfig) => do
    if !(lincert.get (← getOptions)) then throwUnsupportedSyntax
    Meta.withReducibleAndInstances (evalAssumption tk) <|> do
    let cfg ← Lean.Elab.Tactic.Omega.elabOmegaConfig cfg
    recordExtraModUse (isMeta := false) `Init.Omega
    let g ← getMainGoal
    let (a0, b0, c0) ← statsRef.get
    g.withContext (lincertCore g cfg)
    replaceMainGoal []
    let (a1, b1, c1) ← statsRef.get
    let (x, y, z) ← timeRef.get
    let o ← oracleRef.get
    let (la, lb, lc) ← loopRef.get
    logLine s!"kernel\t{(← kernelRef.get).1/1000}\t{(← kernelRef.get).2}"
    logLine s!"prof relevance {(← profRef.get)[0]!/1000000}ms cert {(← profRef.get)[1]!/1000000}ms nodes {(← profRef.get)[2]!} prep {(← profRef.get)[3]!/1000000}ms reify {(← profRef.get)[5]!/1000000}ms check {(← profRef.get)[6]!/1000000}ms omega {(← profRef.get)[4]!/1000000}ms certTotal {(← profRef.get)[7]!/1000000}ms oracleSeg {(← profRef.get)[8]!/1000000}ms postSeg {(← profRef.get)[9]!/1000000}ms"
    logLine s!"loop {la/1000000}ms facts {lb} calls {lc}"
    logLine s!"leaves\t{o/1000000}\t{a1 - a0}\t{b1 - b0}\t{c1 - c0}\t{x/1000000}\t{y/1000000}\t{z/1000000}"
  | _ => throwUnsupportedSyntax

register_option lincert.ringAtoms : Bool := {
  defValue := true
  descr := "with `lincert`: `ring1` (hence `ring`) first runs with the context's `let` variables as \
    opaque atoms (stock `ring` unfolds them and normalises the expanded polynomial, which can make \
    its proof 10× larger); if that fails, stock `ring1` runs as usual" }

/-- `ring1` on a copy of the goal whose `let` variables have no value: the identity is proved with
them as atoms. Any proof found is valid in the original context. Falls back to stock `ring1`. -/
@[tactic Mathlib.Tactic.Ring.ring1]
def evalRing1Atoms : Tactic := fun stx => do
  unless lincert.get (← getOptions) && lincert.ringAtoms.get (← getOptions) do throwUnsupportedSyntax
  let g ← getMainGoal
  let decl ← g.getDecl
  let lctx := decl.lctx
  unless lctx.any (fun d => d.isLet && !d.isImplementationDetail) do throwUnsupportedSyntax
  let lctx' := lctx.foldl (init := lctx) fun l d =>
    if d.isLet && !d.isImplementationDetail then
      l.modifyLocalDecl d.fvarId fun _ => .cdecl d.index d.fvarId d.userName d.type .default d.kind
    else l
  let g' ← mkFreshExprMVarAt lctx' decl.localInstances (← g.getType) .syntheticOpaque
  let s ← saveState
  try
    setGoals [g'.mvarId!]
    evalTactic stx
    unless (← getGoals).isEmpty do throwError "ring1: goals remain"
    g.assign g'
    setGoals []
  catch _ =>
    s.restore
    throwUnsupportedSyntax

end LinCertTac

end
