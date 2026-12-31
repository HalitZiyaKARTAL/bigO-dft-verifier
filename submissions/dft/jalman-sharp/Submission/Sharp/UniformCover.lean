import Submission.Sharp.UniformScalars
import Submission.Sharp.UniformSubtype

set_option autoImplicit false

/-! # A uniform dot product over any finite set of summands -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 6000

namespace Plan
variable {X I : Type} {n w : ℕ} (e : I ≃ Fin n) (l : I → X) (a : I → ℂ)

def lastRef (X : Type) (j : ℕ) : Ref X :=
  if j = 0 then .blank else .out (j-1) 0

theorem lastRef_live (X : Type) (j : ℕ) : (lastRef X j).live j := by
  unfold lastRef
  split
  next => trivial
  next => exact (show j-1 < j by omega)

def dotBox (j : ℕ) : Box X :=
  if h : j < n then
    let i := e.symm ⟨j,h⟩
    ⟨.linear 1 (a i), fun r => if r = 0 then lastRef X j else .input (l i)⟩
  else padBox X

def dot : Plan X Unit where
  length := n
  box := dotBox e l a
  read := fun _ => lastRef X n
  edges := by
    intro j h r
    simp only [dotBox,dite_eq_left h]
    split
    · exact lastRef_live ..
    · trivial
  ends := fun _ => lastRef_live X n

@[simp] theorem dot_price : (dot e l a).price = n := by
  rw [price]
  refine Eq.trans (b:=∑ _ ∈ range n, 1) ?_ (by simp)
  exact sum_congr rfl fun i h => by
    simp only [dot,dotBox,dite_eq_left (mem_range.mp h)]; rfl

theorem dot_within : (dot e l a).Within w := by
  intro i hi
  change i < n at hi
  simp only [dot,dotBox,dite_eq_left hi]
  trivial

@[simp] theorem dot_eval [Fintype I] (v : X → ℂ) (r : Unit) :
    (dot e l a).eval v r = ∑ i, a i * v (l i) := by
  let f (j : ℕ) := if h : j < n then
    a (e.symm ⟨j,h⟩) * v (l (e.symm ⟨j,h⟩)) else 0
  have get (j : ℕ) (hj : j ≤ n) :
      (dot e l a).value v j (lastRef X j) = ∑ i ∈ range j, f i := by
    induction j with
    | zero => simp [lastRef]
    | succ j ih =>
      have p : j < n := hj
      have ref : lastRef X (j+1) = .out j 0 := by simp [lastRef]
      rw [ref,result _ _ (Nat.lt_succ_self _),sum_range_succ,Box.eval]
      simp [dot,dotBox,p,Head.outputs,Head.act,f]
      exact ih (Nat.le_of_succ_le hj)
  refine (get n le_rfl).trans ?_
  rw [← Fin.sum_univ_eq_sum_range,← Equiv.sum_comp e.symm (fun i => a i * v (l i))]
  exact sum_congr rfl fun i _ => dite_eq_left i.isLt
end Plan

variable {ι : Type} {mode : Bool} {b : Bench mode ι} {X I : ι → Type}
    {x : Space b X} {g : Space b I} {j d : ι → ℕ}

theorem Mark.lastRef {x : Rank X} (v : b.PolyWord j) :
    Mark b x (fun i => Plan.lastRef _ (j i)) := by
  refine Mark.cases (Decides.eq v (.wc 0)) ?_ ?_
  · exact Mark.blank.congr fun i => by simp [Plan.lastRef,i.property]
  · exact (Mark.out ((draw (restricted b _) v).sub (.wc 1)) (.wc 0)).congr
      fun i => by simp [Plan.lastRef,i.property]

theorem Does.dot [∀ i, Fintype (I i)] {l : ∀ i, I i → X i} {a : ∀ i, I i → ℂ}
    (t : Func g x l) (h : g.scan.Computes sc fun j => a j.1 j.2) :
    Does x Space.unit d (fun i v _ => ∑ k, a i k * v (l i k)) g.n := by
  let q i := Plan.dot (g.id i) (l i) (a i)
  refine ⟨q,⟨g.size,?_,fun e _ _ => Mark.lastRef (draw e g.size)⟩,
    fun i => ⟨?_,Plan.dot_within _ _ _,(Plan.dot_price ..).le⟩⟩
  · intro κ c f e j v p
    let u k := (g.id (f k)).symm ⟨j k,p k⟩
    have hu : c.PolyWord (fun k => g.rank (f k) (u k)) :=
      v.congr fun k => by simp [u,Space.rank]
    let r := g.select e u hu
    let boxes k : Box (X (f k)) :=
      ⟨.linear 1 (a (f k) (u k)),fun i => if i = 0 then Plan.lastRef _ (j k) else .input (l (f k) (u k))⟩
    have gen : GenBox c (Rank.via x.rank f) boxes := by
      refine ⟨GenHead.linear Can.one (pull r h),?_⟩
      intro μ a' k s i w _
      refine Mark.cases (Decides.eq w (.wc 0)) ?_ ?_
      · exact (Mark.lastRef (draw ((restricted _ _).next s) v)).congr
          fun y => by simp [boxes,y.property]
      · exact (Mark.input (x:=Rank.via x.rank (fun y : {a // ¬i a = 0} => f (k y.val)))
          (u:=fun y => l (f (k y.val)) (u (k y.val)))
          (draw ((restricted _ _).next s) (t.get e u hu))).congr
          fun y => by simp [boxes,y.property]
    exact gen.congr fun k => by
      have size : j k < g.n (f k) := p k
      simp only [q,Plan.dot,Plan.dotBox,dite_eq_left size]
      rfl
  · funext v k
    exact Plan.dot_eval ..
end
end Sharp.Uniform

/-! # Direct uniform realization from row sparsity

For each output, enumerate its nonzero columns in induced order. This
step uses the polynomial setup budget. An input wired to multiple rows
does not entail extra setup on individual copies. -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 6500
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
    {X Y : ι → Type} {x : Space b X} {y : Space b Y} {d k : ι → ℕ}
    {A : Mat X Y} [∀ i, Fintype (Y i)]

theorem sparse_sum {Y : Type} [Fintype Y] (a : Y → ℚ) (v : Y → ℂ) :
    (∑ j : {u // a u ≠ 0}, (a j.val:ℂ)*v j.val) = ∑ j, (a j:ℂ)*v j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun u => a u ≠ 0) (fun j => (a j:ℂ)*v j)]
  refine (add_zero _).symm.trans (congrArg _ ?_)
  symm
  exact sum_eq_zero fun i _ => by simp [not_ne_iff.mp i.property]

theorem sparse_line {a : ∀ i, Y i → ℚ}
    (h : Weight y.scan (fun j => a j.1 j.2)) :
    Does y Space.unit d (fun i v _ => ∑ j, (a i j:ℂ)*v j)
      (fun i => (univ.filter fun j => a i j ≠ 0).card) := by
  have p : Pred y (fun i j => a i j ≠ 0) := Pred.ofScan h.isZero.neg
  let g := p.sub
  let e := g.base
  let c := fun (i : ι) (u : {j // a i j ≠ 0}) => (a i u.val:ℂ)
  have w : g.scan.Computes sc (fun j => c j.1 j.2) :=
    pull (y.select e (fun j => j.2.val) (p.forget.get e _ g.token)) h.scalar
  exact (Does.dot (a:=c) p.forget w).congr fun i =>
    funext fun v => funext fun _ => sparse_sum (a i) v
variable [∀ i, Fintype (X i)]

theorem Work.thin (h : Entry x y A)
    (s : ∀ i j, (univ.filter fun r => A i j r ≠ 0).card ≤ k i) :
    Work x y d A (fun i => k i * x.n i) := by
  let w i j := (univ.filter fun r => A i j r ≠ 0).card
  refine (Does.collect (x:=y) (g:=x) (d:=d) (W:=w) (T:=fun i => act (A i)) ?_).mono ?_
  · let t := (y.via x.base).base
    exact sparse_line (y:=y.via x.base) (a:=fun j => A j.1 j.2)
      (h.get (t.next x.base) _ _ (draw t x.token) (y.via x.base).token)
  · intro i
    calc
      _ ≤ ∑ _ : X i, k i := sum_le_sum fun j _ => s i j
      _ = k i*x.n i := by simp [x.card i,Nat.mul_comm]

theorem Work.sparse (h : Entry x y A) (s : ∀ i, Sparse (A i) (k i)) :
    Work x y d A (fun i => k i * x.n i) :=
  Work.thin h fun i => (s i).1

theorem Work.single (h : Entry x y A) (s : ∀ i, Sparse (A i) 1) :
    Work x y d A x.n :=
  (Work.sparse (k:=fun _ => 1) h s).mono fun _i => (Nat.one_mul _).le
end
end Sharp.Uniform

/-! # Rectangular extraction and independent copies

Insertion along an injection uses only wiring. Missing coordinates are
supplied by the blank reference, even when the source set is empty.
-/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open scoped Kronecker
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
section
open Classical
variable {X Y : Type} (F : X → Y)

def source (y : Y) : Option X :=
  if h : ∃ x, F x = y then some h.choose else none

theorem source_at (inj : Function.Injective F) (x : X) :
    source F (F x) = some x := by
  have h : ∃ z, F z = F x := ⟨x,rfl⟩
  rw [source,dite_eq_left h,inj h.choose_spec]

theorem source_term [Fintype X] [Fintype Y] {Z I : Type}
    (M : Matrix Z Y ℚ) (r : I → Z) (inj : Function.Injective F) (v : X → ℂ) (i : I) :
    act M (fun y => (source F y).elim 0 v) (r i) =
      act (M.submatrix r F) v i := by
  symm
  refine Fintype.sum_of_injective F inj _ _ ?_ ?_
  · intro y hy
    change (M (r i) y:ℂ) * (source F y).elim 0 v = 0
    change ¬∃ x, F x = y at hy
    rw [source,dite_eq_right hy]
    simp
  · intro x
    simp [source_at F inj]
end

variable {ι : Type} {mode : Bool} {b : Bench mode ι}
    {X Y Z I : ι → Type} {x : Space b X} {y : Space b Y} {z : Space b Z} {t : Space b I}
    {d W : ι → ℕ} {A : Mat X Y}

theorem Func.source {F : ∀ i, X i → Y i} (h : Func x y F)
    (inj : ∀ i, Function.Injective (F i)) :
    Gen b x.rank y.rank (fun i => Plan.route (Uniform.source (F i))) := by
  classical
  refine Gen.route _ ?_
  intro κ c f e v hv
  let test j u := F (f j) u = v j
  let P j := ∃ u, test j u
  have p : Pred (x.via e) test := by
    constructor
    intro μ d g t u a
    exact Space.eq (x:=(y.via e).via t) (u:=fun j => F (f (g j)) (u j))
      (u':=fun j => v (g j)) (h.get (t.next e) u a) (draw t hv)
  refine Mark.cases p.some ?_ ?_
  · let a := restricted c P
    let u (j : {j // P j}) := j.property.choose
    have eq (j : {j // P j}) : test j.val (u j) := j.property.choose_spec
    have hu := (p.via a).find eq (fun j t ht => inj _ (ht.trans (eq j).symm))
    refine (Mark.input (x:=(x.via (a.next e)).rank) (u:=u) hu).congr ?_
    intro j
    have eq' : F (f j.val) (u j) = v j.val := eq j
    rw [← eq',source_at _ (inj _)]
    rfl
  · refine Mark.blank.congr ?_
    intro j
    rw [Uniform.source,dite_eq_right j.property]
    rfl

theorem Work.extract [∀ i, Fintype (Y i)] [∀ i, Fintype (I i)]
    {r : ∀ i, Z i → X i} {s : ∀ i, I i → Y i}
    (h : Work x y d A W) (hr : Func z x r) (hs : Func t y s)
    (inj : ∀ i, Function.Injective (s i)) :
    Work z t d (fun i => (A i).submatrix (r i) (s i)) W := by
  have wire : Does t y d (fun i v j => (source (s i) j).elim 0 v) (fun _ => 0) :=
    ⟨_,hs.source inj,fun i => ⟨funext fun v => funext fun j => Plan.route_eval ..,
      Plan.route_within _ _,(Plan.route_price _).le⟩⟩
  exact (((wire.seq h).post hr).congr (fun i =>
    funext fun v => funext fun j => source_term (s i) (A i) (r i) (inj i) v j)).mono
    fun _ => (Nat.zero_add _).le

theorem Func.swap (x : Space b X) (y : Space b Y) :
    Func (x.prod y) (y.prod x) (fun _ => Prod.swap) :=
  (Func.snd x y).pair (Func.fst x y)
variable [∀ i, Fintype (Y i)] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

theorem Work.copy (h : Work x y d A W) (t : Space b I) :
    Work (t.prod x) (t.prod y) d (fun i => (1 : Matrix (I i) (I i) ℚ) ⊗ₖ A i)
      (fun i => t.n i * W i) := by
  let q := t.base
  let r : ∀ j : Σ i, I i, Y j.1 → I j.1 × Y j.1 := fun j u => (j.2,u)
  have f : Func (y.via q) ((t.prod y).via q) r :=
    Func.pair (x:=y.via q) (y:=t.via q) (z:=y.via q) (F:=fun j _ => j.2)
      ⟨fun e _ _ => draw e t.token⟩ (Func.id _)
  have run := Does.pre (Work.via h q) f
  refine ((Does.stack (x:=t.prod y) (g:=t) (y:=x) (d:=d) (L:=fun i _ => W i)
    (A:=fun i j v => act (A i) (fun u => v (j,u))) run).mono ?_).congr ?_
  · intro i; simp [t.card i]
  · intro i; exact (act_kron _).symm

theorem Work.right (h : Work x y d A W) (t : Space b I) :
    Work (x.prod t) (y.prod t) d (fun i => A i ⊗ₖ (1 : Matrix (I i) (I i) ℚ))
      (fun i => t.n i * W i) := by
  refine ((h.copy t).perm (s:=fun _ => Equiv.prodComm _ _) (Func.swap x t) (Func.swap y t)).congr ?_
  intro i; ext u v; simp [mul_comm]; exact Or.inl rfl
end
end Sharp.Uniform

/-! # Uniform price per entry for square matrices -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 6500
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {X Y : ι → Type} {x : Space b X}
    {y : Space b Y} {d W V : ι → ℕ} {A B : Mat X X} [∀ i, Fintype (X i)]

def Per (x : Space b X) (d : ι → ℕ) (A : Mat X X) (W : ι → ℕ) : Prop :=
  Work x x d A (fun i => W i * x.n i)

namespace Per

theorem work (h : Per x d A W) : Work x x d A (fun i => W i * x.n i) := h

theorem congr (h : Per x d A W) (eq : ∀ i, A i = B i) :
    Per x d B W := h.work.congr eq

theorem mono (h : Per x d A W) (le : ∀ i, W i ≤ V i) : Per x d A V :=
  h.work.mono fun _ => Nat.mul_le_mul_right _ (le _)

theorem mul (h : Per x d A W) (g : Per x d B V) :
    Per x d (fun i => A i*B i) (fun i => W i+V i) :=
  (h.work.mul g.work).mono fun _ => (Nat.add_mul ..).ge

theorem add (h : Per x d A W) (g : Per x d B V) :
    Per x d (fun i => A i+B i) (fun i => W i+V i+1) :=
  (h.work.add g.work).mono fun _ => by rw [Nat.succ_mul,Nat.add_mul]

theorem sub (h : Per x d A W) (g : Per x d B V) :
    Per x d (fun i => A i-B i) (fun i => W i+V i+1) :=
  (h.work.sub g.work).mono fun _ => by rw [Nat.succ_mul,Nat.add_mul]

theorem smul (h : Per x d A W) {a : ι → ℚ} (t : Weight b a) :
    Per x d (fun i => a i • A i) (fun i => W i+1) :=
  (h.work.smul t).mono fun _ => by rw [Nat.succ_mul]

theorem diag [∀ i, DecidableEq (X i)] {v : ∀ i, X i → ℚ}
    (h : x.scan.Computes sc fun j => (v j.1 j.2:ℂ)) :
    Per x d (fun i => Matrix.diagonal (v i)) (fun _ => 1) :=
  (Work.diag (v:=v) h).mono fun _ => (Nat.one_mul _).ge

theorem sparse (h : Entry x x A) (s : ∀ i, Sparse (A i) (W i)) : Per x d A W :=
  Work.sparse h s
variable [∀ i, Fintype (Y i)]

theorem extract {r s : ∀ i, Y i → X i} (h : Per x d A W)
    (hr : Func y x r) (hs : Func y x s) (inj : ∀ i, Function.Injective (s i))
    {C : ℕ} (size : ∀ i, x.n i ≤ C * y.n i) :
    Per y d (fun i => (A i).submatrix (r i) (s i)) (fun i => C * W i) :=
  (h.work.extract hr hs inj).mono fun i =>
    (Nat.mul_le_mul_left _ (size i)).trans_eq (by dsimp only; ac_rfl)

theorem perm {r s : ∀ i, Y i ≃ X i} (h : Per x d A W)
    (hr : Func y x (fun i => r i)) (hs : Func y x (fun i => s i)) :
    Per y d (fun i => (A i).submatrix (r i) (s i)) W :=
  (h.work.perm (s:=s) hr hs).mono fun i =>
    Nat.mul_le_mul_left _ (by rw [← x.card,← y.card,Fintype.card_congr (r i)])

theorem reindex {r s : ∀ i, X i ≃ Y i} (h : Per x d A W)
    (hr : Func x y (fun i => r i)) (hs : Func x y (fun i => s i)) :
    Per y d (fun i => Matrix.reindex (r i) (s i) (A i)) W :=
  h.perm (r:=fun i => (r i).symm) (s:=fun i => (s i).symm) hr.inv hs.inv
variable [∀ i, DecidableEq (Y i)]

theorem copy (h : Per x d A W) (y : Space b Y) :
    Per (y.prod x) d (fun i => (1 : Matrix (Y i) (Y i) ℚ) ⊗ₖ A i) W :=
  (h.work.copy y).mono fun i => Nat.le_of_eq (by
    change y.n i*(W i*x.n i) = W i*(y.n i*x.n i); ac_rfl)

theorem right (h : Per x d A W) (y : Space b Y) :
    Per (x.prod y) d (fun i => A i ⊗ₖ (1 : Matrix (Y i) (Y i) ℚ)) W :=
  (h.work.right y).mono fun i => Nat.le_of_eq (by
    change y.n i*(W i*x.n i) = W i*(x.n i*y.n i); ac_rfl)
end Per
end
end Sharp.Uniform

/-! # Enlarging the supply of copies

Unused complete copies can be discarded by extraction. Rounding up the
required number of batches costs at most a factor two once the target
has at least the original number of copies. -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 7000
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
    {X Y I : ι → Type} {x : Space b X} {y : Space b Y} {g : Space b I}
    {d W : ι → ℕ} {A : Mat X X}

namespace Space

def embed (x : Space b X) (y : Space b Y) (h : ∀ i, x.n i ≤ y.n i) (i : ι) (t : X i) :=
  (y.id i).symm ⟨x.rank i t,(x.id _ _).isLt.trans_le (h i)⟩

theorem embed_inj (h : ∀ i, x.n i ≤ y.n i) (i : ι) :
    Function.Injective (x.embed y h i) := by
  intro a b e
  have t := (y.id i).symm.injective e
  exact (x.id i).injective (Fin.ext (congrArg (@Fin.val (y.n i)) t))

theorem embed_func (h : ∀ i, x.n i ≤ y.n i) : Func x y (x.embed y h) :=
  ⟨fun _ _ t => t.congr fun j => by simp [rank,embed]⟩
end Space

theorem Func.prod {F : ∀ i, X i → Y i} {Z : ι → Type} {z : Space b Z}
    {L : ∀ i, Z i → I i} (h : Func x y F) (u : Func z g L) :
    Func (x.prod z) (y.prod g) (fun i => Prod.map (F i) (L i)) :=
  ((Func.fst x z).comp h).pair ((Func.snd x z).comp u)
variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (I i)]
  [∀ i, DecidableEq (Y i)] [∀ i, DecidableEq (I i)]

def Copies (x : Space b X) (y : Space b Y) (d : ι → ℕ) (A : Mat X X) (W : ι → ℕ) :=
  Per (y.prod x) d (fun i => (1 : Matrix (Y i) (Y i) ℚ) ⊗ₖ A i) W

namespace Copies

theorem run (h : Copies x y d A W) :
    Per (y.prod x) d (fun i => (1 : Matrix (Y i) (Y i) ℚ) ⊗ₖ A i) W := h

theorem mono (h : Copies x y d A W) {V} (le : ∀ i, W i ≤ V i) : Copies x y d A V :=
  h.run.mono le

theorem replicate (h : Copies x y d A W) (g : Space b I) :
    Copies x (g.prod y) d A W := by
  let ρ (i : ι) := Equiv.prodAssoc (I i) (Y i) (X i)
  let t := (g.prod y).prod x
  have s : Func t (g.prod (y.prod x)) (fun i => ρ i) :=
    ((Func.fst (g.prod y) x).comp (Func.fst g y)).pair
      (((Func.fst (g.prod y) x).comp (Func.snd g y)).pair (Func.snd (g.prod y) x))
  refine ((h.run.copy g).perm (r:=ρ) (s:=ρ) s s).congr ?_
  intro i
  ext ⟨⟨u,v⟩,w⟩ ⟨⟨a,b⟩,c⟩
  by_cases l : u=a <;> by_cases r : v=b <;> simp [ρ,l,r]

theorem shrink {C : ℕ} (h : Copies x y d A W) (g : Space b I)
    (low : ∀ i, g.n i ≤ y.n i) (high : ∀ i, y.n i ≤ C*g.n i) :
    Copies x g d A (fun i => C * W i) := by
  let f := g.embed y low
  have p := (Space.embed_func low).prod (Func.id x)
  have inj (i : ι) : Function.Injective (Prod.map (f i) (id : X i → X i)) :=
    Function.Injective.prodMap (Space.embed_inj low i) Function.injective_id
  refine (h.run.extract p p inj (C:=C) ?_).congr ?_
  · intro i
    exact (Nat.mul_le_mul_right (x.n i) (high i)).trans_eq (Nat.mul_assoc ..)
  · intro i
    ext ⟨u,v⟩ ⟨a,b⟩
    simp [Matrix.one_apply,(Space.embed_inj low i).eq_iff]

theorem cover (h : Copies x y d A W) (g : Space b I)
    (pos : ∀ i, 0 < y.n i) (need : ∀ i, y.n i ≤ g.n i) :
    Copies x g d A (fun i => 2 * W i) := by
  let a := Space.fin ((g.size.div y.size).add (.wc 1))
  refine (h.replicate a).shrink g ?_ ?_
  · intro i
    change g.n i ≤ (g.n i / y.n i + 1)*y.n i
    exact (Nat.div_lt_iff_lt_mul (pos _)).mp (Nat.lt_succ_self _) |>.le
  · intro i
    change (g.n i / y.n i + 1)*y.n i ≤ 2*g.n i
    rw [Nat.succ_mul, two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (need _)
end Copies
end
end Sharp.Uniform
