import Submission.Sharp.UniformTrial

set_option autoImplicit false

set_option maxHeartbeats 650000

/-! # Embedding a consecutive block of instructions -/
namespace Sharp.Uniform
noncomputable section
variable {X Y Z W : Type}

def Ref.place (a : ℕ) (x : Y → Ref X) : Ref Y → Ref X
  | .blank => .blank
  | .input y => x y
  | .out i r => .out (a+i) r

theorem Ref.place_live {a n : ℕ} {x : Y → Ref X} (h : ∀ y, (x y).live a)
    {u : Ref Y} (hu : u.live n) : (u.place a x).live (a+n) := by
  cases u with
  | blank => trivial
  | input y => exact Ref.mono (h y) (Nat.le_add_right ..)
  | out i r => exact Nat.add_lt_add_left hu _

def Box.place (a : ℕ) (x : Y → Ref X) (z : Box Y) : Box X :=
  ⟨z.head,fun i => (z.src i).place a x⟩

namespace Plan
variable (q : Plan X Z) (r : Plan Y W)

structure At (a : ℕ) (x : Y → Ref X) : Prop where
  valid : ∀ y, (x y).live a
  eq : ∀ i, i < r.length → q.box (a+i) = (r.box i).place a x
  room : a + r.length ≤ q.length
variable {q r} {a : ℕ} {x : Y → Ref X}

theorem At.agree (j : q.At r a x) (v : X → ℂ) {i : ℕ} (hi : i ≤ r.length)
    (u : Ref Y) (hu : u.live i) :
    q.value v (a+i) (u.place a x) =
      r.value (q.value v a ∘ x) i u := by
  induction i generalizing u with
  | zero =>
    cases u with
    | blank => simp [Ref.place]
    | input y => rfl
    | out n _ => exact absurd hu (Nat.not_lt_zero n)
  | succ i ih =>
    cases u with
    | blank => simp [Ref.place]
    | input y =>
      rw [Ref.place,q.keep v (Nat.le_add_right ..) (j.valid y),r.initial]
      rfl
    | out n b =>
      change n < i+1 at hu
      by_cases e : n = i
      · subst n
        rw [Ref.place, Nat.add_succ, q.result v (Nat.lt_succ_self _),
          r.result _ (Nat.lt_succ_self _),j.eq i hi]
        have eq : q.value v (a+i) ∘ ((r.box i).place a x).src =
            r.value (q.value v a ∘ x) i ∘ (r.box i).src :=
          funext fun l => ih (Nat.le_of_succ_le hi) _ (r.edges i hi l)
        rw [Box.eval,Box.eval,eq]
        rfl
      · have h : Ref.live (X:=Y) i (.out n b) := show n < i by omega
        rw [Nat.add_succ, q.keep v (Nat.le_succ (a+i)) (Ref.place_live j.valid h),
          r.keep _ (Nat.le_succ i) h]
        exact ih (Nat.le_of_succ_le hi) _ h

theorem At.output (j : q.At r a x) (v : X → ℂ) (w : W) :
    q.value v q.length ((r.read w).place a x) =
      r.eval (q.value v a ∘ x) w := by
  rw [q.keep v j.room (Ref.place_live j.valid (r.ends w))]
  exact j.agree v le_rfl _ (r.ends w)
variable (q : Plan X Y) (r : Plan Y Z)

def chain : Plan X Z where
  length := q.length + r.length
  box := fun i => if i < q.length then q.box i else (r.box (i-q.length)).place q.length q.read
  read := fun z => (r.read z).place q.length q.read
  edges := by
    intro i hi j
    split
    next h => exact q.edges _ h _
    next h =>
      have l := Ref.place_live q.ends
        (r.edges (i-q.length) (by omega) j)
      rwa [Nat.add_sub_of_le (by omega : q.length ≤ i)] at l
  ends := fun z => Ref.place_live q.ends (r.ends z)

theorem chain_end : (q.chain r).At r q.length q.read := by
  refine ⟨q.ends,?_,le_rfl⟩
  intro i _
  simp [chain]

theorem chain_start (v : X → ℂ) (i : ℕ) (h : i ≤ q.length) :
    (q.chain r).value v i = q.value v i := by
  induction i with
  | zero => funext x; cases x <;> rfl
  | succ i ih =>
    funext x
    rw [value,value,ih (Nat.le_of_succ_le h)]
    simp [chain,show i < q.length from h]

@[simp] theorem chain_eval (v : X → ℂ) :
    (q.chain r).eval v = r.eval (q.eval v) := by
  funext z
  have e := (q.chain_end r).output v z
  rw [chain_start q r v q.length le_rfl] at e
  exact e

@[simp] theorem chain_price : (q.chain r).price = q.price + r.price := by
  rw [price, show (q.chain r).length = q.length + r.length from rfl,Finset.sum_range_add]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by simp [chain,Finset.mem_range.mp hi]
  · exact Finset.sum_congr rfl fun i hi => by rw [(q.chain_end r).eq i (Finset.mem_range.mp hi)]; rfl
variable {q r}

theorem Within.chain {k : ℕ} (hq : q.Within k) (hr : r.Within k) :
    (q.chain r).Within k := by
  intro i hi
  change i < q.length + r.length at hi
  unfold Plan.chain
  dsimp only
  split
  next h => exact hq i h
  next h => exact hr _ (by omega)
end Plan
end
end Sharp.Uniform

/-! # Consecutive finite blocks of variable length -/
namespace Sharp.Uniform
open Finset
noncomputable section
variable {n : ℕ}

abbrev Sizes (n : ℕ) := Fin n → ℕ

namespace Sizes
variable (a : Sizes n)

def width (i : ℕ) : ℕ := if h : i < n then a ⟨i,h⟩ else 0
def offset (i : ℕ) := ∑ j ∈ range i, a.width j
def size := a.offset n

theorem total : a.size = ∑ i, a i := by
  rw [size,offset,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => dite_eq_left i.isLt

@[simp] theorem start : a.offset 0 = 0 := by simp [offset]

@[simp] theorem step (i : Fin n) : a.offset (i.val+1) = a.offset i + a i := by
  rw [offset, sum_range_succ, width,dite_eq_left i.isLt]; rfl

theorem mono {i j : ℕ} (e : i ≤ j) : a.offset i ≤ a.offset j :=
  sum_le_sum_of_subset (range_mono e)

theorem end_le (i : Fin n) : a.offset i + a i ≤ a.size :=
  (a.step i).ge.trans (a.mono i.isLt)

theorem before {i j : Fin n} (lt : i < j) : a.offset i + a i ≤ a.offset j :=
  (a.step i).ge.trans (a.mono lt)

def valid (t : ℕ) (i : Fin n) : Prop :=
  a.offset i ≤ t ∧ t < a.offset i + a i

theorem unique {t : ℕ} (i j : Fin n) (h : a.valid t i) (g : a.valid t j) : i = j := by
  rcases lt_trichotomy i j with lt|eq|gt
  · exact absurd (g.1.trans_lt h.2) (not_lt.mpr (a.before lt))
  · exact eq
  · exact absurd (h.1.trans_lt g.2) (not_lt.mpr (a.before gt))

theorem exists_at {t : ℕ} (ht : t < a.size) : ∃ i, a.valid t i := by
  suffices ∀ b, b ≤ n → t < a.offset b → ∃ i, a.valid t i from this n le_rfl ht
  intro b
  induction b with
  | zero => simp
  | succ i ih =>
    intro hi h
    by_cases left : t < a.offset i
    · exact ih (Nat.le_of_succ_le hi) left
    let j : Fin n := ⟨i,hi⟩
    refine ⟨j,Nat.le_of_not_lt left,?_⟩
    rw [← a.step]
    exact h

def index (t : Fin a.size) := (a.exists_at t.isLt).choose

theorem index_ok (t : Fin a.size) : a.valid t (a.index t) := (a.exists_at t.isLt).choose_spec
variable {D : Type} (pick : Fin n → ℕ → D) (pad : D)

def flat (t : ℕ) : D :=
  if h : t < a.size then
    let i := a.index ⟨t,h⟩
    pick i (t-a.offset i)
  else pad

theorem at_block (i : Fin n) {j : ℕ} (h : j < a i) :
    a.flat pick pad (a.offset i + j) = pick i j := by
  have b : a.valid (a.offset i+j) i := ⟨Nat.le_add_right .., Nat.add_lt_add_left h _⟩
  have l := b.2.trans_le (a.end_le i)
  rw [flat,dite_eq_left l]
  dsimp only
  rw [a.unique _ _ (a.index_ok _) b,Nat.add_sub_cancel_left]

theorem flat_all {P : ℕ → D → Prop}
    (h : ∀ i : Fin n, ∀ j < a i, P (a.offset i+j) (pick i j)) :
    ∀ t < a.size, P t (a.flat pick pad t) := by
  intro t ht
  let i := a.index ⟨t,ht⟩
  have hi : a.valid t i := a.index_ok _
  have l : t - a.offset i < a i := by unfold valid at hi; omega
  have s := h i _ l
  rw [Nat.add_sub_of_le hi.1] at s
  rw [flat,dite_eq_left ht]
  exact s

theorem split_sum (f : ℕ → ℕ) :
    ∑ t ∈ range a.size, f t =
      ∑ i : Fin n, ∑ j ∈ range (a i), f (a.offset i+j) := by
  let b i := ∑ j ∈ range (a.width i), f (a.offset i+j)
  have go (k : ℕ) :
      ∑ t ∈ range (a.offset k), f t = ∑ i ∈ range k, b i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have s : a.offset (k+1) = a.offset k + a.width k := sum_range_succ _ _
      rw [s,sum_range_add,ih,sum_range_succ]
  rw [size,go,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  simp [b,width,i.isLt]
end Sizes
end
end Sharp.Uniform

/-! # Fan-out, wiring and primitive calls -/
namespace Sharp.Uniform.Plan
open Finset
noncomputable section
variable {n : ℕ} {X Y Z : Type} {A : Fin n → Type}

def padBox (X : Type) : Box X := ⟨Head.linear 0 0, fun _ => .blank⟩
def lengths (q : ∀ i, Plan X (A i)) : Sizes n := fun i => (q i).length
variable (q : ∀ i, Plan X (A i))

def blockBox (i : Fin n) (j : ℕ) := ((q i).box j).place
    ((lengths q).offset i) Ref.input

def fan : Plan X (Σ i, A i) where
  length := (lengths q).size
  box := (lengths q).flat (blockBox q) (padBox X)
  read := fun z => ((q z.1).read z.2).place ((lengths q).offset z.1) Ref.input
  edges := by
    refine (lengths q).flat_all (blockBox q) (padBox X) (P:=fun i z => ∀ r, (z.src r).live i) ?_
    exact fun i j hj r => Ref.place_live (x:=Ref.input (X:=X)) (fun _ => trivial) ((q i).edges j hj r)
  ends := fun z => Ref.mono (Ref.place_live (x:=Ref.input (X:=X)) (fun _ => trivial) ((q z.1).ends z.2))
    ((lengths q).end_le z.1)

theorem fan_at (i : Fin n) : (fan q).At (q i) ((lengths q).offset i) Ref.input :=
  ⟨fun _ => trivial, fun j h => (lengths q).at_block (blockBox q) (padBox X) i (j:=j) h, (lengths q).end_le i⟩

@[simp] theorem fan_eval (v : X → ℂ) (i : Fin n) (y : A i) :
    (fan q).eval v ⟨i,y⟩ = (q i).eval v y := by
  have e := (fan_at q i).output v y
  have f : (fan q).value v ((lengths q).offset i) ∘ Ref.input = v :=
    funext fun _ => (fan q).initial ..
  rw [f] at e
  exact e

@[simp] theorem fan_price : (fan q).price = ∑ i, (q i).price := by
  rw [price,show (fan q).length = (lengths q).size from rfl,Sizes.split_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  rw [(fan_at q i).eq j (mem_range.mp hj)]
  rfl
variable {q}

theorem Within.fan {k : ℕ} (h : ∀ i, (q i).Within k) : (fan q).Within k := by
  refine (lengths q).flat_all (blockBox q) (padBox X) (P:=fun _ b => b.head.Within k) ?_
  exact fun i j hj => h i j hj

def route (f : Y → Option X) : Plan X Y where
  length := 0
  box := fun _ => padBox X
  read := fun y => (f y).elim .blank Ref.input
  edges := by simp
  ends := fun y => by cases f y <;> trivial

@[simp] theorem route_eval (f : Y → Option X) (v : X → ℂ) (y : Y) :
    (route f).eval v y = (f y).elim 0 v := by
  simp only [eval,route]
  cases f y <;> rfl

@[simp] theorem route_price (f : Y → Option X) : (route f).price = 0 := by
  simp [price,route]

theorem route_within (f : Y → Option X) (k : ℕ) : (route f).Within k := by
  intro i h
  exact False.elim (Nat.not_lt_zero _ h)

def post (p : Plan X Y) (f : Z → Y) : Plan X Z := p.chain (route (some ∘ f))
def pre (p : Plan Y Z) (f : Y → X) : Plan X Z := (route (some ∘ f)).chain p

@[simp] theorem post_eval (p : Plan X Y) (f : Z → Y) (v : X → ℂ) (z : Z) :
    (p.post f).eval v z = p.eval v (f z) := by
  simp [post]

@[simp] theorem pre_eval (p : Plan Y Z) (f : Y → X) (v : X → ℂ) :
    (p.pre f).eval v = p.eval (v ∘ f) := by
  rw [pre, chain_eval]
  exact congrArg p.eval (funext fun y => by simp)

@[simp] theorem post_price (p : Plan X Y) (f : Z → Y) :
    (p.post f).price = p.price := by simp [post]

@[simp] theorem pre_price (p : Plan Y Z) (f : Y → X) :
    (p.pre f).price = p.price := by simp [pre]

theorem Within.post {k : ℕ} {p : Plan X Y} (h : p.Within k) (f : Z → Y) :
    (p.post f).Within k := h.chain (route_within (some ∘ f) k)

theorem Within.pre {k : ℕ} {p : Plan Y Z} (h : p.Within k) (f : Y → X) :
    (p.pre f).Within k := (route_within (some ∘ f) k).chain h

def call (h : Head) (f : ℕ → Option X) : Plan X (Fin h.outputs) where
  length := 1
  box := fun _ => ⟨h, fun i => (f i).elim Ref.blank Ref.input⟩
  read := fun y => .out 0 y
  edges := fun _ _ r => by dsimp only; cases f r <;> trivial
  ends := fun _ => Nat.lt_succ_self _

@[simp] theorem call_eval (h : Head) (f : ℕ → Option X) (v : X → ℂ) (y : Fin h.outputs) :
    (call h f).eval v y = h.act (fun i => (f i).elim 0 v) y := by
  unfold eval
  change (call h f).value v 1 (.out 0 y) = _
  rw [result _ _ (by decide : 0 < 1),Box.eval]
  have e : (call h f).value v 0 ∘ ((call h f).box 0).src =
      fun i => (f i).elim 0 v := by
    funext i
    simp only [Function.comp_apply,call]
    cases f i <;> rfl
  rw [e]
  exact ite_eq_left y.isLt

@[simp] theorem call_price (h : Head) (f : ℕ → Option X) : (call h f).price = h.price := by
  simp [price,call]

theorem call_within {k : ℕ} {h : Head} (e : h.Within k) (f : ℕ → Option X) :
    (call h f).Within k := fun _ _ => e
end
end Sharp.Uniform.Plan
