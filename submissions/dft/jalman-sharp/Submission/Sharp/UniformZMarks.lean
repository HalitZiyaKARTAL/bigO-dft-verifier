import Submission.Sharp.UniformZSolve

set_option autoImplicit false

set_option maxRecDepth 7800

/-! # Bounding live row references when instruction arrays are generated recursively -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 180000

namespace Ref
variable {X : Type} {k r : ℕ}

def crop (r : ℕ) : Ref X → Ref X
  | .out i j => if j < r then .out i j else .blank
  | x => x

theorem crop_live {x : Ref X} (a : x.live k) : (x.crop r).live k := by
  cases x with
  | out i j => rw [crop]; split <;> first | exact a | trivial
  | _ => exact a

theorem crop_mark {n : ℕ} (x : Ref (Fin n)) (r : ℕ) :
    (x.crop r).mark Fin.val ≤ n + r := by
  cases x with
  | out i j => rw [crop]; split <;> simp only [mark] <;> omega
  | input i => exact i.isLt.le.trans (Nat.le_add_right _ _)
  | blank => exact Nat.zero_le _
end Ref

namespace Plan
variable {X Y : Type} (q : Plan X Y) (r : ℕ)

def tidy : Plan X Y where
  length := q.length
  box := fun t => ⟨(q.box t).head,fun j => ((q.box t).src j).crop r⟩
  read := fun y => (q.read y).crop r
  edges := fun t h j => Ref.crop_live (q.edges t h j)
  ends := fun y => Ref.crop_live (q.ends y)

theorem tidy_read (pay : q.price ≤ r) (v : X → ℂ) (k : ℕ) (h : k ≤ q.length)
    (x : Ref X) (live : x.live k) :
    (q.tidy r).value v k (x.crop r) = q.value v k x := by
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    cases x with
    | blank => simp [Ref.crop]
    | input i => simp [Ref.crop]
    | out i j =>
      change i < k at live
      have valid := live.trans_le h
      have same : (q.tidy r).box i = ⟨(q.box i).head,fun j => ((q.box i).src j).crop r⟩ :=
        rfl
      rw [q.result v live,Ref.crop]
      by_cases a : j < r
      · rw [ite_eq_left a,(q.tidy r).result v live,same,Box.eval,Box.eval]
        simp only
        split
        · exact Head.act_congr _ (fun u _ => ih i live valid.le _ (q.edges i valid u)) (by assumption)
        · rfl
      · have e := (q.box i).head.outputs_le.trans ((q.fee valid).trans pay)
        rw [ite_eq_right a,blank,Box.eval,ite_eq_right (by omega)]

theorem tidy_eval (pay : q.price ≤ r) : (q.tidy r).eval = q.eval := by
  funext v y
  exact q.tidy_read r pay v _ le_rfl _ (q.ends y)
end Plan
end
end Sharp.Uniform

/-! # A compactness condition for RAM-generated arrays -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 180000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {R : ι → ℕ}

structure Sane {n l : ℕ} (q : Plan (Fin n) (Fin l)) (r : ℕ) : Prop where
  pay : q.price ≤ r
  src : ∀ t, t < q.length → ∀ j, j < (q.box t).head.inputs →
    ((q.box t).src j).mark Fin.val ≤ n+r
  out : ∀ y, (q.read y).mark Fin.val ≤ n+r

theorem tidy_sane {n l r : ℕ} {q : Plan (Fin n) (Fin l)} (h : q.price ≤ r) :
    Sane (q.tidy r) r :=
  ⟨h,fun _ _ _ _ => Ref.crop_mark _ _,fun _ => Ref.crop_mark _ _⟩

theorem Mark.crop {X : ι → Type} {x : Rank X} {v : ∀ i, Ref (X i)}
    (h : Mark b x v) (r : b.PolyWord R) : Mark b x fun i => (v i).crop (R i) := by
  have d := (Decides.le (WordIn.wc 2) h.tag).both (Decides.le r h.line)
  refine Mark.cases d (Mark.blank.congr ?_) ((h.via (restricted b _)).congr ?_)
  · intro i
    have p : 2 ≤ (v i.val).tag ∧ R i.val ≤ (v i.val).mark (x i.val) := i.property
    cases e : v i.val <;> simp_all [Ref.tag,Ref.mark,Ref.crop]
  · intro i
    have p : ¬ (2 ≤ (v i.val).tag ∧ R i.val ≤ (v i.val).mark (x i.val)) := i.property
    cases e : v i.val <;> simp_all [Ref.tag,Ref.mark,Ref.crop]

theorem Gen.tidy {X Y : ι → Type} {x : Rank X} {y : Rank Y} {q : ∀ i, Plan (X i) (Y i)}
    (g : Gen b x y q) (r : b.PolyWord R) : Gen b x y fun i => (q i).tidy (R i) := by
  refine ⟨g.len,?_,fun e u v => (g.read e u v).crop (draw e r)⟩
  intro κ c f e j h le
  have z := g.box e j h le
  exact ⟨z.head,fun p m v w => (z.src p m v w).crop (draw (p.next e) r)⟩
end
end Sharp.Uniform

/-! # Recovering generated syntax from an encoded instruction tape -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 180000
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {M N R K : ι → ℕ}

theorem table_length {t : Ty} {u : ι → ℕ → t.Cell} (h : b.Computes (a t)
    fun i => Tape.tab (N i) (u i)) (v : Small b.size N) :
    b.PolyWord N := by
  obtain ⟨d,h⟩ := h
  have z : b.Moves (fun i => (b.size i+2)^d) (a t) (fun i => Tape.tab (N i) (u i)) := h
  exact ⟨⟨d,z.len v⟩,v⟩

theorem table_read {t : Ty} {u : ι → ℕ → t.Cell} (h : b.Computes (a t)
    fun i => Tape.tab (N i) (u i)) (v : b.PolyWord K) (e : ∀ i, K i < N i) :
    b.Computes t (fun i => u i (K i)) := by
  exact (PolyCan.lift2 h v.dry Can.look).congr fun i =>
    (Tape.look_tab _ _ _ _).trans (ite_eq_left (e i))

theorem from_address {x : ∀ i, Ref (Fin (N i))} (n : b.PolyWord N)
    (m : b.PolyWord M) (r : b.PolyWord R) (h : b.Computes addressTy fun i => (x i).address)
    (live : ∀ i, (x i).live (M i)) (safe : ∀ i, (x i).mark Fin.val ≤ N i + R i) :
    Mark b (finRank N) x := by
  have p : b.PolyWord fun i => (x i).address.1 :=
    ⟨h.fst,m.small.mono fun i => by
      have a := live i
      cases e : x i <;> simp_all [Ref.address,Ref.live]⟩
  have q : b.PolyWord fun i => (x i).address.2 :=
    ⟨h.snd,(n.small.add r.small).mono fun i => by
      have a := safe i
      cases e : x i <;> simp_all [Ref.address,Ref.mark]⟩
  have eq := (Decides.eq p (.wc 0)).both (Decides.eq q n)
  refine ⟨(iteN eq (.wc 0) (p.add (.wc 1))).congr ?_,(iteN eq (.wc 0) q).congr ?_⟩
  all_goals
    intro i
    cases x i <;> simp [Ref.address, Ref.mark, Ref.tag, finRank]
    omega
end
end Sharp.Uniform

/-! # Passing a compact instruction array to another generator -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 180000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {M N R : ι → ℕ}

theorem Gen.decode {q : ∀ i, Plan (Fin (N i)) (Fin (M i))}
    (n : b.PolyWord N) (r : b.PolyWord R)
    (h : b.Computes codeTy fun i => (q i).code) (s : ∀ i, Sane (q i) (R i)) :
    Gen b (finRank N) (finRank M) q := by
  have l : b.PolyWord fun i => (q i).length :=
    table_length (t:=boxTy) (u:=fun i t => ((q i).box t).code)
      h.fst (r.small.mono fun i => (q i).count.trans (s i).pay)
  refine ⟨l,?_,?_⟩
  · intro κ c f e j u v
    have a : c.Computes boxTy fun t => ((q (f t)).box (j t)).code :=
      table_read (t:=boxTy) (u:=fun t w => ((q (f t)).box w).code) (pull e h.fst) u v
    have w : c.PolyWord fun t => ((q (f t)).box (j t)).head.inputs := by
      refine table_length (t:=addressTy)
        (u:=fun t k => (((q (f t)).box (j t)).src k).address) a.snd
        (((Small.const _ 2).mul (draw e r).small).mono ?_)
      intro t
      exact (Head.inputs_le _).trans (Nat.mul_le_mul_left _
        (((q _).fee (v t)).trans (s _).pay))
    refine ⟨⟨a.fst,w⟩,?_⟩
    intro μ d g p k y z
    refine from_address (draw (p.next e) n) (draw p u) (draw (p.next e) r) ?_
      (fun t => (q _).edges _ (v _) _) (fun t => (s _).src _ (v _) _ (z t))
    exact table_read (t:=addressTy)
      (u:=fun t a => (((q (f (g t))).box (j (g t))).src a).address) (pull p a.snd) y z
  · intro κ c f e t w
    refine from_address (draw e n) (draw e l) (draw e r) ?_
      (fun t => (q _).ends _) (fun t => (s _).out _)
    exact (table_read (t:=addressTy) (u:=fun y => (q (f y)).outputRefs)
      (pull e h.snd) w (fun y => (t y).isLt)).congr fun y => by
        simp only [Plan.outputRefs,finRank,dite_eq_left (t y).isLt]
end
end Sharp.Uniform

/-! # The state of a recursive circuit generator -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 180000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}

structure Driver (b : Bench mode ι) where
  steps : ι → ℕ
  count : b.PolyWord steps
  budget : ι → ℕ
  word : b.PolyWord budget
  length : ι → ℕ → ℕ
  size : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
      ∀ j : κ → ℕ, c.PolyWord j → (∀ k, j k ≤ steps (f k)) →
      c.PolyWord fun k => length (f k) (j k)
  goal : ∀ i j, Transfer (Fin (length i j)) (Fin (length i j))
  tariff : ι → ℕ → ℕ
  cap : ∀ i j, j ≤ steps i → tariff i j ≤ budget i
  width : ι → ℕ

namespace Driver
variable (D : Driver b)

def State (i : ι) (j : ℕ) :=
  { q : Plan (Fin (D.length i j)) (Fin (D.length i j)) //
    Sane q (D.budget i) ∧ q.eval = D.goal i j ∧ q.Within (D.width i) ∧ q.price ≤ D.tariff i j }

abbrev Job := Σ z : During D.steps, D.State z.i z.j

def station : Bench mode D.Job :=
  ((b.scan D.steps).along Sigma.fst).extend codeTy (fun i => i.2.val.code)

def index (i : D.Job) := i.1.i
def level (i : D.Job) := i.1.j

theorem base : D.station.PolyReads b D.index :=
  ⟨Can.first.fst,Small.self _⟩

theorem stage : D.station.PolyWord D.level :=
  ⟨Can.first.snd, (D.count.small.reindex D.index).mono fun i => i.1.hj.le⟩

theorem sizeHere : D.station.PolyWord fun i => D.length (D.index i) (D.level i) :=
  D.size D.base _ D.stage (fun i => i.1.hj.le)

theorem sizeNext : D.station.PolyWord fun i => D.length (D.index i) (D.level i+1) :=
  D.size D.base _ (D.stage.add (.wc 1)) (fun i => i.1.hj)

theorem current :
    Does (Space.fin D.sizeHere) (Space.fin D.sizeHere) (D.width ∘ D.index)
      (fun i => D.goal (D.index i) (D.level i))
      (fun i => D.tariff (D.index i) (D.level i)) := by
  exact ⟨fun i => i.2.val,Gen.decode D.sizeHere (draw D.base D.word)
    Can.second (fun i => i.2.property.1),fun i => i.2.property.2⟩
end Driver
end
end Sharp.Uniform

/-! # A variable number of nested, fully billed program generations -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 180000
variable {ι : Type} {mode : Bool} {b : Bench mode ι}

namespace Driver
variable (D : Driver b)

theorem initialSize : b.PolyWord fun i => D.length i 0 :=
  D.size (PolyReads.along b id) _ (.wc 0) (fun _ => Nat.zero_le _)

theorem finalSize : b.PolyWord fun i => D.length i (D.steps i) :=
  D.size (PolyReads.along b id) _ D.count (fun _ => le_rfl)

def Begin :=
  Does (Space.fin D.initialSize) (Space.fin D.initialSize) D.width
    (fun i => D.goal i 0) (fun i => D.tariff i 0)

def Step :=
  Does (Space.fin D.sizeNext) (Space.fin D.sizeNext) (D.width ∘ D.index)
    (fun i => D.goal (D.index i) (D.level i+1))
    (fun i => D.tariff (D.index i) (D.level i+1))

def Done :=
  Does (Space.fin D.finalSize) (Space.fin D.finalSize) D.width
    (fun i => D.goal i (D.steps i)) (fun i => D.tariff i (D.steps i))

theorem seed (h : D.Begin) :
    ∃ s : ∀ i, D.State i 0, b.Computes codeTy fun i => (s i).val.code := by
  obtain ⟨q,g,a⟩ := h
  refine ⟨fun i => ⟨(q i).tidy (D.budget i),?_⟩,?_⟩
  · have v := (a i).2.2.trans (D.cap i 0 (Nat.zero_le _))
    exact ⟨tidy_sane v,((q i).tidy_eval _ v).trans (a i).1,(a i).2⟩
  · exact Gen.code (g.tidy D.word) D.initialSize D.initialSize

theorem successor (h : D.Step) :
    ∃ s : ∀ i : D.Job, D.State (D.index i) (D.level i+1),
    D.station.Computes codeTy fun i => (s i).val.code := by
  obtain ⟨q,g,a⟩ := h
  refine ⟨fun i => ⟨(q i).tidy (D.budget (D.index i)),?_⟩,?_⟩
  · have v := (a i).2.2.trans (D.cap _ _ i.1.hj)
    exact ⟨tidy_sane v,((q i).tidy_eval _ v).trans (a i).1,(a i).2⟩
  · exact Gen.code (g.tidy (draw D.base D.word)) D.sizeNext D.sizeNext

def iterate (init : ∀ i, D.State i 0)
    (step : ∀ i : D.Job, D.State (D.index i) (D.level i+1))
    (i : ι) : ∀ j, j ≤ D.steps i → D.State i j
  | 0,_ => init i
  | j+1,hp => step ⟨⟨i,j,hp⟩,iterate init step i j (Nat.le_of_succ_le hp)⟩
end Driver
end
end Sharp.Uniform

/-! # Compiling recursive generators by a single setup loop -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 180000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {f : κ → ι}

namespace Driver
variable (D : Driver b)

theorem execute (base : D.Begin) (next : D.Step) : D.Done := by
  obtain ⟨init,g⟩ := D.seed base
  obtain ⟨step,h⟩ := D.successor next
  let s := D.iterate init step
  let final (i : ι) := s i (D.steps i) le_rfl
  let tape (i : ι) (j : ℕ) :=
    if p : j ≤ D.steps i then (s i j p).val.code else (init i).val.code
  have generated : b.Computes codeTy fun i => tape i (D.steps i) := by
    refine loop (t:=codeTy) D.count tape (g.congr fun i => ?_) ?_
    · rw [show tape i 0 = _ from dite_eq_left (Nat.zero_le _)]
      rfl
    · let d := b.climbs D.steps codeTy tape
      let f : During D.steps → D.Job := fun i => ⟨i,s i.i i.j i.hj.le⟩
      have z : d.Now codeTy (fun i => tape i.i i.j) := Can.second.snd
      have vis : d.Now codeTy (fun i => (f i).2.val.code) :=
        z.congr fun i => dite_eq_left i.hj.le
      have arg : d.Now D.station.tray (fun i => D.station.env (f i)) :=
        (Can.first.pair Can.second.fst).pair vis
      have e : d.PolyReads D.station f := ⟨arg.toPoly _,Small.self _⟩
      exact (pull e h).congr fun i => by
        rw [show tape i.i (i.j+1) = _ from dite_eq_left i.hj]
        rfl
  have v : b.Computes codeTy fun i => (final i).val.code :=
    generated.congr fun i => dite_eq_left (le_refl _)
  exact ⟨fun i => (final i).val,Gen.decode D.finalSize D.word v
    (fun i => (final i).property.1),fun i => (final i).property.2⟩
end Driver
end
end Sharp.Uniform

/-! # Recursing through a variable number of simultaneous transforms -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 180000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {N : ι → ℕ}

set_option synthInstance.maxSize 2600
variable {X T : ι → Type} {x : Space b X} {t : Space b T} [∀ i, Fintype (X i)] {d W : ι → ℕ}
    {A : Mat X X}

def number (x : Space b X) (i : ι) (n : ℕ) : (Fin n × X i) ≃ Fin (n*x.n i) :=
  ((Equiv.refl _).prodCongr (x.id i)).trans finProdFinEquiv

def recorded (x : Space b X) (i : ι) (n : ℕ) (a : Matrix (X i) (X i) ℂ) :
    Transfer (Fin (n*x.n i)) (Fin (n*x.n i)) :=
  act (Matrix.reindex (number x i n) (number x i n)
    ((1:Matrix (Fin n) (Fin n) ℂ) ⊗ₖ a))

theorem recorded_iff {h : b.PolyWord N} {m : b.PolyWord fun i => N i*x.n i} :
    Does (Space.fin m) (Space.fin m) d (fun i => recorded x i (N i) (A i))
      (fun i => W i * (N i*x.n i)) ↔ Copies x (Space.fin h) d A W := by
  have v : Func ((Space.fin h).prod x) (Space.fin m) (fun i => number x i (N i)) :=
    ⟨fun _ _ v => v⟩
  constructor
  · intro u
    have q : Per (Space.fin m) d
        (fun i => Matrix.reindex (number x i (N i)) (number x i (N i))
          ((1:Matrix (Fin (N i)) (Fin (N i)) ℂ) ⊗ₖ A i)) W := u
    refine (q.perm v v).congr fun i => ?_
    ext
    simp [Matrix.reindex_apply]
  · intro u
    exact u.run.reindex v v

structure Iteration (x : Space b X) where
  steps : ι → ℕ
  count : b.PolyWord steps
  n : ι → ℕ → ℕ
  size : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
      ∀ l : κ → ℕ, c.PolyWord l → (∀ i, l i ≤ steps (f i)) →
      c.PolyWord fun i => n (f i) (l i)
  matrix : ∀ i, ℕ → Matrix (X i) (X i) ℂ
  price : ι → ℕ → ℕ
  limit : ι → ℕ
  small : b.PolyWord limit
  cap : ∀ i l, l ≤ steps i → price i l * n i l ≤ limit i

namespace Iteration
variable (p : Iteration x)

def driver (d : ι → ℕ) : Driver b where
  steps := p.steps
  count := p.count
  budget i := p.limit i * x.n i
  word := p.small.mul x.size
  length i l := p.n i l * x.n i
  size e l v u := (p.size e l v u).mul (draw e x.size)
  goal i l := recorded x i (p.n i l) (p.matrix i l)
  tariff i l := p.price i l * (p.n i l * x.n i)
  cap i l h := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (p.cap i l h)
  width := d
omit [(i : ι) → Fintype (X i)] in
theorem first : b.PolyWord fun i => p.n i 0 :=
  p.size (PolyReads.along b id) _ (.wc 0) (fun _ => Nat.zero_le _)
omit [(i : ι) → Fintype (X i)] in
theorem last : b.PolyWord fun i => p.n i (p.steps i) :=
  p.size (PolyReads.along b id) _ p.count (fun _ => le_rfl)

def Seed (d : ι → ℕ) :=
  Copies x (Space.fin p.first) d (fun i => p.matrix i 0) (fun i => p.price i 0)

def Raise (d : ι → ℕ) :=
  ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, ∀ e : c.PolyReads b f,
    ∀ l : κ → ℕ, c.PolyWord l → (∀ i, l i < p.steps (f i)) →
    ∀ (h : c.PolyWord fun i => p.n (f i) (l i))
      (g : c.PolyWord fun i => p.n (f i) (l i+1)),
    Copies (x.via e) (Space.fin h) (d ∘ f)
      (fun i => p.matrix (f i) (l i)) (fun i => p.price (f i) (l i)) →
    Copies (x.via e) (Space.fin g) (d ∘ f)
      (fun i => p.matrix (f i) (l i+1)) (fun i => p.price (f i) (l i+1))

theorem finish (v : p.Seed d) (g : p.Raise d) :
    Copies x (Space.fin p.last) d (fun i => p.matrix i (p.steps i))
      (fun i => p.price i (p.steps i)) := by
  let D := p.driver d
  have start : D.Begin :=
    (recorded_iff (x:=x) (N:=fun i => p.n i 0) (m:=D.initialSize)
      (h:=p.first) (W:=fun i => p.price i 0) (A:=fun i => p.matrix i 0)).mpr v
  have step : D.Step := by
    have l (i : D.Job) : D.level i < p.steps (D.index i) := i.1.hj
    have a := p.size D.base D.level D.stage (fun i => (l i).le)
    have u := p.size D.base _ (D.stage.add (.wc 1)) l
    have w := (recorded_iff (x:=x.via D.base) (m:=D.sizeHere) (h:=a)
      (d:=d ∘ D.index) (W:=fun i => p.price (D.index i) (D.level i))
      (A:=fun i => p.matrix (D.index i) (D.level i))).mp D.current
    exact (recorded_iff (x:=x.via D.base) (m:=D.sizeNext) (h:=u)
      (d:=d ∘ D.index) (W:=fun i => p.price (D.index i) (D.level i+1))
      (A:=fun i => p.matrix (D.index i) (D.level i+1))).mpr
        (g D.base D.level D.stage l a u w)
  exact (recorded_iff (x:=x) (m:=D.finalSize) (h:=p.last)).mp (D.execute start step)
end Iteration
end
end Sharp.Uniform.Zed

/-! # Canonical finite-row registers for a variable-height hierarchy -/
namespace Sharp.Uniform.Zed.Share
open OAI.PowerSaving RAM Ty Bench
open Finset
open Abel.Shared

noncomputable section
set_option maxHeartbeats 340000
set_option synthInstance.maxSize 2600

attribute [local irreducible] digit rounds count budget dense Branch.tags
  tower Zed.calls Zed.fee load
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {C h A : ℕ} {ι κ : Type} {b : Bench false ι} {c : Bench false κ} {f : κ → ι}
  {q B t n u l : ι → ℕ}

variable {D T X J : ι → Type} [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)] [∀ i, Fintype (J i)]
    {s : Space b D} {G : ∀ i, Abel.Tone (D i)} {v : Space b T} {x : Space b X}
    {S : ∀ i, Abel.Spectrum (X i)} {j : Space b J}

variable {goal : ∀ i, J i → X i → ℂ}

namespace Equipment
variable (p : Equipment α β h C A q B s G v)
  (d : Series p.pack.words x s j S G goal)

include p d

def mark (p : Equipment α β h C A q B s G v)
    (d : Series p.pack.words x s j S G goal) (i : ι) (l : ℕ) :
    Fin (d.n i l) → Abel.Sq (Album (budget α (q i))) :=
  signs (Fin.castLEEmb ((d.fits i l).trans budget_labels)) (none : Option Empty)
omit [DecidableEq α]
    [DecidableEq β]
    [∀ (i : ι), Nonempty (T i)]
    [∀ (i : ι), Nonempty (X i)]
    [(i : ι) → Fintype (J i)] in
theorem tags (i : ι) (l : ℕ) : Abel.Shared.Tags (p.mark d i l) :=
  signs_ok _ _
omit [∀ (i : ι), Nonempty (X i)] [(i : ι) → Fintype (J i)] in
omit [DecidableEq α] [DecidableEq β] [∀ i, Nonempty (T i)] in
theorem labels (e : c.PolyReads b f) (r : κ → ℕ)
    (w : c.PolyWord (fun i => d.n (f i) (r i))) :
    Lines (Space.fin w) (p.via e).album (fun i => p.mark d (f i) (r i)) :=
  Lines.tags (l:=Space.fin w) Empty (p.via e).pack.keyWord
    (p.via e).pack.key ((p.via e).pack.key.pow _)
    (fun i => (d.fits (f i) (r i)).trans budget_labels) none

def signal (p : Equipment α β h C A q B s G v)
    (d : Series p.pack.words x s j S G goal) (i : ι) (l : ℕ) :=
  sumOf (p.mark d i l) (d.value i l)

def loop (p : Equipment α β h C A q B s G v)
    (d : Series p.pack.words x s j S G goal) : Iteration (p.album.prod x) where
  steps i := rounds (q i)
  count := p.pack.steps
  n i := slots α h (q i) (B i) (v.n i)
  size e l w u := (p.pack.via e).slotsWord w (fun i => Nat.le_succ_of_le (u i))
  matrix i n := (S i).lift (p.signal d i (rounds (q i)+1-n))
  price i := Share.price α (q i) (B i) A
  limit i := C*A*((Abel.Shared.width (q i) (B i) 0).sqrt+1) *
    slots α h (q i) (B i) (v.n i) (rounds (q i)+1)
  small := (p.pack.priceWord (C:=C) (A:=A)).mul p.pack.totalWord
  cap i l bound := Nat.mul_le_mul ((price_le (Nat.le_succ_of_le bound) p.work).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
      (final (p.pack.good i) (p.unit i) p.rate))) (slots_mono (Nat.le_succ_of_le bound))
omit [∀ i, Fintype (J i)] in
theorem seed : (p.loop d).Seed (fun _ => 0) := by
  have word := d.word (PolyReads.along b id) _ (p.pack.steps.add (.wc 1)) (fun _ => le_rfl)
  have lines := (p.labels d (PolyReads.along b id) _ word).kron (Lines.one (x:=x))
  have a : Stock (Space.fin (p.loop d).first) (fun _ => 0) (fun _ => 1)
      (p.album.prod x).n (fun _ => 2) :=
    Stock.direct (fun _ => by decide)
  refine (Zed.lines a lines (fun i => (d.last i).le) (p.album.prod x).positive
      (fun _ => Nat.lt_two_pow_self.le)).agrees ?_
  intro i
  change _ = (S i).lift (sumOf (p.mark d i (rounds (q i)+1)) (d.value i (rounds (q i)+1)))
  rw [show sumOf (p.mark d i (rounds (q i)+1)) (d.value i (rounds (q i)+1)) =
    (fun _ => ∑ t, p.mark d i (rounds (q i)+1) t) from by
      funext ξ
      simp only [sumOf,d.trivial,one_smul]]
  rw [Abel.Spectrum.lift_sum (A:=fun t _ => p.mark d i (rounds (q i)+1) t)]
  exact sum_congr rfl fun t _ => ((S i).lift_const _).symm
end Equipment
end
end Sharp.Uniform.Zed.Share
