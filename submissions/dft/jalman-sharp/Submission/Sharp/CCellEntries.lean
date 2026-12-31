import Submission.Sharp.CCellGrid

set_option autoImplicit false

set_option maxHeartbeats 1300000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 2048

/-! # Erase one digit by a low-rank factorization -/
namespace Sharp.Abel.Cell
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {Y : Type} {k : ℕ}
variable {D R : Type} [AddCommGroup D] [Fintype D] [DecidableEq D]
  [Fintype Y] [DecidableEq Y] [Fintype R] [DecidableEq R]

/-- A block from one digit to another is a scalar times one cell direction. -/
structure Block (Y : Type) where
  weight : ℂ
  route : Kind Y

namespace Block

def stop (Y : Type) : Block Y := ⟨0,none,none⟩

def wire (i j : Y) : Block Y :=
  ⟨if i=j then 1 else 0,none,none⟩
variable (V : Digit.Device Y R)

def forward (i : R) (j : Y) : Block Y := ⟨V.V i j,none,some j⟩

def back (i : Y) (j : R) : Block Y := ⟨V.U i j,some i,none⟩

def keep (i j : Y) : Block Y :=
  ⟨if i = j then 0 else -(V.U * V.V) i j,some i,some j⟩
variable (G : Tone D) (x y : D)

def apply (c : Block Y) := c.weight • move V G c.route.1 c.route.2 x y

def lost (i j : Y) :=
  ∑ r, apply V G x y (back V i r) * apply V G x y (forward V r j)

@[simp] theorem apply_stop : apply V G x y (stop Y) = 0 := by simp [apply,stop]
@[simp] theorem apply_wire (i j : Y) :
    apply V G x y (wire i j) = if i=j then 1 else 0 := by
  by_cases h : i=j <;> simp [apply,wire,h]

theorem lost_pair (i j : Y) :
    lost V G x y i j = (V.U * V.V) i j •
      (move V G (some i) none x y * move V G none (some j) x y) := by
  simp only [lost,apply,forward,back,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Matrix.mul_apply,sum_smul]
  exact sum_congr rfl fun i _ => by rw [mul_comm (V.V i j)]

theorem keep_eq (i j : Y) :
    apply V G x y (keep V i j) =
      G.χ x y • (apply V G x y (wire i j) - lost V G x y i j) := by
  rw [lost_pair,apply_wire]
  by_cases h : i = j
  · subst i
    simp [apply,keep,V.diag,move_reverse]
  by_cases e : (V.U*V.V) i j = 0
  · simp [apply,keep,h,e]
  simp only [apply,keep,ite_eq_right h,zero_sub,neg_smul,smul_neg]
  rw [smul_comm (G.χ x y),move_pair V G i j (V.orient i j h e)]

theorem keep_bound (ζ : ℂ) (i j : Y) :
    CWeak ζ (Fintype.card R * (1+1+1)) (keep V i j).weight := by
  simp only [keep]
  split
  · exact CWeak.zero
  · exact (((V.u ζ).mul (V.v ζ)) i j).neg
end Block
end
end Sharp.Abel.Cell

/-! # Assign the slots injectively to marked rows -/
namespace Sharp.Abel.Cell
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X I : Type} {q b : ℕ}

abbrev Seat (I : Type) (q : ℕ) := Fin q ↪ I
variable (t : Seat I q) [Fintype I] [DecidableEq I]

def area := univ.image t
omit [Fintype I] in
@[simp] theorem in_area (i : Fin q) : t i ∈ area t := mem_image_of_mem _ (mem_univ i)

def scatter (a : Fin q → X) (b : I → X) (i : I) :=
  if h : ∃ j, t j = i then a h.choose else b i
omit [Fintype I] in
@[simp] theorem scatter_at (a : Fin q → X) (b : I → X) (i : Fin q) :
    scatter t a b (t i) = a i := by
  have h : ∃ j, t j = t i := ⟨i,rfl⟩
  rw [scatter,dite_eq_left h,t.injective h.choose_spec]
omit [Fintype I] in
@[simp] theorem scatter_out (a : Fin q → X) (b : I → X) {i : I} (h : i ∉ area t) :
    scatter t a b i = b i := by
  have e : ¬ ∃ j, t j = i := fun ⟨j,w⟩ => h (w ▸ in_area t j)
  exact dite_eq_right e
omit [Fintype I] in
theorem all_seats {P : I → Prop} (a : ∀ i, P (t i)) (b : ∀ i, i ∉ area t → P i) :
    ∀ i, P i := by
  intro i
  by_cases h : i ∈ area t
  · obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact a j
  · exact b _ h

theorem prod_area [CommMonoid X] (a : I → X) :
    (∏ i, a i) = (∏ i, a (t i)) * ∏ i ∈ univ \ area t, a i := by
  rw [← prod_image (f:=a) (g:=t) t.injective.injOn,mul_comm]
  exact (prod_sdiff (subset_univ (area t))).symm

theorem prod_scatter [CommMonoid X] (a : Fin q → X) :
    (∏ i, scatter t a (fun _ => 1) i) = ∏ i, a i := by
  rw [prod_area t]
  have r : (∏ i ∈ univ \ area t, scatter t a (fun _ => 1) i) = 1 :=
    prod_eq_one fun _ hi => scatter_out _ _ _ (mem_sdiff.mp hi).2
  simp [r]
end
end Sharp.Abel.Cell

/-! # A digit per slot and a cell register per marked row -/
namespace Sharp.Abel.Cell
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y Z I J : Type} {q b d : ℕ}
variable {D R : Type} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
    [Fintype D] [DecidableEq D] (t : Seat I q)

abbrev Lane (q : ℕ) (Y D A B : Type) := Fin q → A → B → Sq (Bank Y D)

def batch (H : Lane q Y D X Z) (a : Fin q → X) (b : Fin q → Z) : Sq (Grid I Y D) :=
  tensor (scatter t (fun i => H i (a i) (b i)) (fun _ => 1))

def idle (z w : Grid I Y D) :=
  ∏ i ∈ univ \ area t, (1 : Sq (Bank Y D)) (z i) (w i)
omit [DecidableEq Y] [Fintype D] in
theorem batch_apply (H : Lane q Y D X Z) (a : Fin q → X) (b : Fin q → Z)
    (z w : Grid I Y D) :
    batch t H a b z w =
      (∏ i, H i (a i) (b i) (z (t i)) (w (t i))) * idle t z w := by
  rw [batch,tensor_apply,prod_area t]
  simp only [scatter_at]
  exact congrArg _ (prod_congr rfl fun i hi => by
    rw [scatter_out t _ _ (mem_sdiff.mp hi).2])

theorem batch_comp [Fintype R] (H : Lane q Y D X R) (M : Lane q Y D R Z)
    (a : Fin q → X) (b : Fin q → Z) :
    ∑ r, batch t H a r * batch t M r b =
      batch t (fun i x z => ∑ y, H i x y * M i y z) a b := by
  have e (r : Fin q → R) : batch t H a r * batch t M r b =
      batch t (fun i x z => H i x (r i) * M i (r i) z) a b := by
    rw [batch,batch,batch,tensor_mul]
    apply congrArg tensor
    funext i
    revert i
    refine all_seats t ?_ ?_
    · simp
    · intro i h
      simp [scatter_out t _ _ h]
  ext z w
  simp only [Matrix.sum_apply,e,batch_apply,←sum_mul]
  rw [Fintype.prod_sum (κ:=fun _ : Fin q => R)]
omit [DecidableEq Y] [Fintype D] in
theorem batch_kill (H : Lane q Y D X Z) (a : Fin q → X) (b : Fin q → Z)
    {i : Fin q} (h : H i (a i) (b i) = 0) : batch t H a b = 0 := by
  ext z w
  rw [batch_apply,prod_eq_zero (mem_univ i) (by simp [h]),zero_mul,Matrix.zero_apply]
omit [DecidableEq Y] [Fintype D] in
theorem batch_wire [DecidableEq X] (a b : Fin q → X) :
    batch t (fun _ x z => if x=z then 1 else 0) a b =
      if a=b then (1:Sq (Grid I Y D)) else 0 := by
  by_cases e : a=b
  · subst a
    simp only [batch]
    refine Eq.trans ?_ (tensor_one (I:=I))
    apply congrArg tensor
    ext1 i
    rw [scatter]
    split <;> rfl
  · rw [ite_eq_right e]
    obtain ⟨i,ne⟩ := Function.ne_iff.mp e
    exact batch_kill t _ _ _ (i:=i) (ite_eq_right ne)
variable [AddCommGroup D] [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X]
    {G : Tone D} {S : Spectrum X} (V : Digit.Device Y R)

theorem batch_move (a : Fin q → Shared.Pair S G) (ξ : X)
    (H : Fin q → Z → J → Block Y) (d : Fin q → Z) (e : Fin q → J) :
    batch t (fun i x y => Block.apply V G ((a i).x ξ) ((a i).y ξ) (H i x y)) d e =
      (∏ i, (H i (d i) (e i)).weight) •
      moves V (scatter t (fun i => (H i (d i) (e i)).route) (fun _ => (none,none)))
        (scatter t a (fun _ => .blank S G)) ξ := by
  rw [batch,moves,←prod_scatter t,←tensor_smul]
  apply congrArg tensor
  funext i
  revert i
  refine all_seats t ?_ ?_
  · intro i
    simp only [scatter_at,Block.apply]
  · intro i h
    simp [scatter_out t _ _ h]
end
end Sharp.Abel.Cell

/-! # Packing middle digits by the erasure count -/
namespace Sharp.Abel.Cell
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {Y J : Type} {n q : ℕ}
variable {R : Type}

def fits (e : Finset (Fin q)) (r : Fin q → Y ⊕ R) :=
  ∀ i, (r i).isRight = decide (i ∈ e)

abbrev Mid (Y R : Type) (e : Finset (Fin q)) := {r : Fin q → Y ⊕ R // fits e r}

def codec (e : Finset (Fin q)) :
    Mid Y R e ≃ ({i : Fin q // i ∉ e} → Y) × ({i : Fin q // i ∈ e} → R) where
  toFun r := (fun i => (r.val i.val).getLeft (by
    rw [←Sum.isRight_eq_false,r.property]
    simp [i.property]), fun i => (r.val i.val).getRight (by
    rw [r.property]; simp [i.property]))
  invFun xy := ⟨fun i => if h : i ∈ e then .inr (xy.2 ⟨i,h⟩)
    else .inl (xy.1 ⟨i,h⟩), by
    intro i
    by_cases h : i ∈ e <;> simp [h]⟩
  left_inv := by
    intro r
    apply Subtype.ext
    funext i
    dsimp
    split
    · exact Sum.inr_getRight _ _
    · exact Sum.inl_getLeft _ _
  right_inv := by
    rintro ⟨y,z⟩
    apply Prod.ext <;> funext i <;> simp [i.property]
variable [Fintype Y] [Fintype R]

theorem card_mid (e : Finset (Fin q)) :
    Fintype.card (Mid Y R e) =
      Fintype.card Y ^ (q - e.card) * Fintype.card R ^ e.card := by
  rw [Fintype.card_congr (codec e),Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fun,Fintype.card_subtype_compl]
  simp

theorem erased_bound {c : ℕ} {e : Finset (Fin q)}
    (high : q / Shared.digit < e.card)
    (small : 2^(c*Shared.digit) * Fintype.card R ≤ Fintype.card Y) :
    2^(c*q) * Fintype.card (Mid Y R e) ≤ Fintype.card (Fin q → Y) := by
  have h : q ≤ Shared.digit * e.card := by
    rw [Nat.mul_comm]
    exact ((Nat.div_lt_iff_lt_mul (by decide : 0<Shared.digit)).mp high).le
  have u : e.card ≤ q := by simpa using card_le_univ e
  rw [card_mid,Fintype.card_fun,Fintype.card_fin]
  calc
    _ ≤ 2^(c*(Shared.digit*e.card)) * (Fintype.card Y ^ (q-e.card) * Fintype.card R ^ e.card) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h))
    _ = Fintype.card Y ^ (q-e.card) * (2^(c*Shared.digit)*Fintype.card R)^e.card := by
      rw [mul_pow,←pow_mul,Nat.mul_assoc,mul_left_comm]
    _ ≤ Fintype.card Y ^ (q-e.card) * Fintype.card Y ^ e.card :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _)
    _ = _ := by rw [←pow_add,Nat.sub_add_cancel u]

theorem packed [Fintype J] {c : ℕ} {e : J → Finset (Fin q)}
    (few : Fintype.card J ≤ 2^(c*q))
    (high : ∀ j, q / Shared.digit < (e j).card)
    (small : 2^(c*Shared.digit) * Fintype.card R ≤ Fintype.card Y) :
    Nonempty ((Σ j, Mid Y R (e j)) ↪ (Fin q → Y)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_sigma]
  apply Nat.le_of_mul_le_mul_left _ (by exact Nat.pow_pos (by decide : 0<2) (n:=c*q))
  rw [mul_sum]
  calc
    _ ≤ ∑ _ : J, Fintype.card (Fin q → Y) := sum_le_sum fun j _ => erased_bound (high j) small
    _ ≤ _ := by simp only [sum_const,card_univ,smul_eq_mul]; exact Nat.mul_le_mul_right _ few
end
end Sharp.Abel.Cell

/-! # Routes in the two halves of a packed computation -/
namespace Sharp.Abel.Cell
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {Y : Type} {q b : ℕ}
variable {D R : Type} [AddCommGroup D] [Fintype D] [DecidableEq D]
  [Fintype Y] [DecidableEq Y] [Fintype R] [DecidableEq R]

namespace Block
variable (V : Digit.Device Y R)

def normal (c : Finset (Fin q)) (i : Fin q) (x y : Y) : Block Y :=
  if i ∈ c then keep V x y else wire x y

def left (e : Finset (Fin q)) (i : Fin q) (x : Y) : Y ⊕ R → Block Y
  | .inl y => if i ∈ e then stop Y else wire x y
  | .inr r => if i ∈ e then back V x r else stop Y

def right (e c : Finset (Fin q)) (i : Fin q) (r : Y ⊕ R) (y : Y) : Block Y :=
  match r with
  | .inl x => if i ∈ e then stop Y else normal V c i x y
  | .inr r => if i ∈ e then forward V r y else stop Y
variable (G : Tone D) (x y : D)

def op (e c : Finset (Fin q)) (i : Fin q) (u v : Y) : Sq (Bank Y D) :=
  if i ∈ e then lost V G x y u v else apply V G x y (normal V c i u v)

theorem op_eq (e c : Finset (Fin q)) (i : Fin q) (u v : Y) :
    ∑ r, apply V G x y (left V e i u r) * apply V G x y (right V e c i r v) =
      op V G x y e c i u v := by
  rw [Fintype.sum_sum_type]
  by_cases h : i∈e <;> simp [op,left,right,h,lost,ite_mul]

theorem miss {e : Finset (Fin q)} {r : Fin q → Y ⊕ R} (h : ¬fits e r) :
    ∃ i, ∀ u, left V e i u (r i) = stop Y := by
  rw [fits] at h
  obtain ⟨i,h⟩ := not_forall.mp h
  refine ⟨i,?_⟩
  cases h' : r i <;> by_cases b : i ∈ e <;> simp [left,h',b] at h ⊢

def price (R : Type) [Fintype R] := Fintype.card R * 3 + 1
variable (ζ : ℂ)

theorem normal_bound (c : Finset (Fin q)) (i : Fin q) (u v : Y) :
    CWeak ζ (price R) (normal V c i u v).weight := by
  rw [normal]
  split
  · exact (keep_bound V ζ _ _).mono (Nat.le_succ _)
  · simp only [wire]
    split
    · exact .one
    · exact .zero

theorem left_bound (e : Finset (Fin q)) (i : Fin q) (u : Y) (r : Y ⊕ R) :
    CWeak ζ (price R) (left V e i u r).weight := by
  cases r <;> rw [left] <;> split
  · exact .zero
  · simp only [wire]
    split
    · exact .one
    · exact .zero
  · exact ((V.u ζ) _ _).mono (Nat.le_add_left _ _)
  · exact .zero

theorem right_bound (e c : Finset (Fin q)) (i : Fin q) (r : Y ⊕ R) (v : Y) :
    CWeak ζ (price R) (right V e c i r v).weight := by
  cases r <;> rw [right] <;> split
  · exact .zero
  · exact normal_bound V ζ _ _ _ _
  · exact ((V.v ζ) _ _).mono (Nat.le_add_left _ _)
  · exact .zero
end Block
end
end Sharp.Abel.Cell

/-! # Entries after decoding the packed middle labels -/
namespace Sharp.Abel.Cell
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y Z I J : Type} {q b : ℕ}
variable {D R : Type} [AddCommGroup D] [Fintype D] [DecidableEq D]
  [Fintype Y] [DecidableEq Y] [Fintype R] [DecidableEq R]
  {G : Tone D}
variable [Fintype X] [DecidableEq X] {S : Spectrum X}
    [Fintype I] [DecidableEq I] (t : Seat I q) (V : Digit.Device Y R)
    (a : Fin q → Shared.Pair S G) (ξ : X)

abbrev Digits (Y : Type) (q : ℕ) := Fin q → Y

def packet (e c : Finset (Fin q)) :=
  batch t (fun i x y => Block.op V G ((a i).x ξ) ((a i).y ξ) e c i x y)

def route (H : Fin q → Z → J → Block Y) :=
  batch t (fun i x y => Block.apply V G ((a i).x ξ) ((a i).y ξ) (H i x y))

theorem packet_plain (c : Finset (Fin q)) :
    packet t V a ξ ∅ c = route t V a ξ (Block.normal V c) := by
  simp [packet,Block.op,route]

theorem miss_left {e : Finset (Fin q)} {r : Fin q → Y ⊕ R} (h : ¬fits e r)
    (u : Digits Y q) : route t V a ξ (Block.left V e) u r = 0 := by
  obtain ⟨i,hi⟩ := Block.miss V h
  exact batch_kill t _ _ _ (i:=i) (by rw [hi,Block.apply_stop])

theorem packed_packet (e c : Finset (Fin q)) (u v : Digits Y q) :
    ∑ r : Mid Y R e, route t V a ξ (Block.left V e) u r.val *
      route t V a ξ (Block.right V e c) r.val v = packet t V a ξ e c u v := by
  let f (r : Fin q → Y ⊕ R) := route t V a ξ (Block.left V e) u r *
      route t V a ξ (Block.right V e c) r v
  have h : (∑ r : Mid Y R e, f r.val) = ∑ r, f r := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fits e) f]
    have z : (∑ r : {r : Fin q → Y ⊕ R // ¬fits e r}, f r.val) = 0 := by
      refine sum_eq_zero fun r _ => ?_
      dsimp only [f]
      rw [miss_left t V a ξ r.property,zero_mul]
    rw [z,add_zero]
  change (∑ r : Mid Y R e, f r.val) = _
  rw [h]
  dsimp only [f,route,packet]
  rw [batch_comp]
  simp only [Block.op_eq]
end
end Sharp.Abel.Cell

/-! # From slot polynomials to the complete digit blocks -/
namespace Sharp.Abel.Cell
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y Z I J : Type} {p q : ℕ}
variable {D R : Type} [AddCommGroup D] [Fintype D] [DecidableEq D]
  [Fintype Y] [DecidableEq Y] [Fintype R] [DecidableEq R]
  {G : Tone D}
variable [Fintype X] [DecidableEq X] {S : Spectrum X}
    [Fintype I] [DecidableEq I] (t : Seat I q) (V : Digit.Device Y R)
    (a : Fin q → Shared.Pair S G) (ξ : X)

def atSlot (u v : Digits Y q) (z w : Grid I Y D)
    (H : Lane q Y D Y Y) (i : Fin q) := H i (u i) (v i) (z (t i)) (w (t i))

def wires := fun (_ : Fin q) (x y : Y) =>
  if x=y then (1 : Sq (Bank Y D)) else 0

def errors := fun i => Block.lost V G ((a i).x ξ) ((a i).y ξ)

def mains := fun i u v => Block.apply V G ((a i).x ξ) ((a i).y ξ) (Block.keep V u v)
omit [Fintype I] [DecidableEq I] in
theorem atSlot_main (u v : Digits Y q) (z w : Grid I Y D) (i : Fin q) :
    atSlot t u v z w (mains V a ξ) i = (a i).value ξ *
      (atSlot t u v z w (wires (q:=q)) i - atSlot t u v z w (errors V a ξ) i) := by
  simp only [atSlot,mains,Block.keep_eq,Block.apply_wire,Matrix.smul_apply,
    Matrix.sub_apply,smul_eq_mul,Shared.Pair.value,wires,errors]

theorem packet_apply (e c : Finset (Fin q)) (u v : Digits Y q) (z w : Grid I Y D) :
    packet t V a ξ e c u v z w =
      Shared.piece (atSlot t u v z w wires) (atSlot t u v z w (errors V a ξ))
        (atSlot t u v z w (mains V a ξ)) e c * idle t z w := by
  rw [packet,batch_apply,Shared.piece]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ e <;> by_cases g : i ∈ c <;>
    simp [atSlot,errors,mains,wires,Block.op,Block.normal,h,g]
variable {ζ : ℂ} {goal : J → X → ℂ} {child : Z → X → ℂ}

theorem packets (p : Shared.Program q ζ S G goal child) (j : J) (u v : Digits Y q) :
    (∑ l, (p.alpha l * (child (p.first j l) ξ * child (p.second j l) ξ)) •
      packet t V (p.line j) ξ ∅ (p.keep l) u v) +
    (∑ e, (p.beta e * Shared.Line.value (p.phases j e) ξ) •
      packet t V (p.line j) ξ e.val (p.extra e) u v) =
    goal j ξ • (if u=v then 1 else 0) := by
  ext z w
  simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,packet_apply,
    ←mul_assoc _ _ (idle t z w),←sum_mul,←add_mul]
  rw [p.eq j ξ _ _ _ (atSlot_main t V (p.line j) ξ u v z w),mul_assoc,←batch_wire t u v,
    batch_apply]
  rfl
end
end Sharp.Abel.Cell
