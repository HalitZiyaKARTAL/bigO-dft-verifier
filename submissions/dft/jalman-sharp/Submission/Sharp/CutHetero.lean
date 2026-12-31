import Submission.Sharp.CutAdjacent

set_option autoImplicit false

set_option maxHeartbeats 1300000
set_option maxRecDepth 7200

/-! # Swapping through the work register -/
namespace Sharp.Abel.Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y L W : Type} {K : Type} {p b k d : ℕ}
variable [DecidableEq X]

def jump (f : X → X) : Square X := Matrix.of fun i j => if i = f j then 1 else 0

theorem jump_height {ζ : ℂ} (f : X → X) : CBound ζ (jump f) p := by
  intro i j
  rw [jump,Matrix.of_apply]
  split
  · exact CWeak.one
  · exact CWeak.zero

theorem jump_right [Fintype X] (A : Matrix Y X ℂ) (f : X → X) (x y) :
    (A * jump f) x y = A x (f y) := by
  simp [Matrix.mul_apply,jump,mul_ite]

theorem jump_left [Fintype X] (A : Matrix X Y ℂ) {f : X → X} (h : Function.Involutive f) (x y) :
    (jump f * A) x y = A (f x) y := by
  have a (z) : x = f z ↔ f x = z := by rw [← h.injective.eq_iff (a:=x),h z]
  simp [Matrix.mul_apply,jump,a,ite_mul]

theorem jump_mul [Fintype X] (f g : X → X) : jump f * jump g = jump (f ∘ g) := by
  ext
  rw [jump_right]
  rfl

def slide (x : Plane L k) : Plane L k := (x.1,x.2+x.1.2)
def back (x : Plane L k) : Plane L k := ((x.1.1,x.1.2+x.2),x.2)
def exchange (x : Plane L k) : Plane L k := ((x.1.1,x.2),x.1.2)

theorem two_slides : @slide L k ∘ back ∘ slide = exchange := by
  funext ⟨⟨l,x⟩,w⟩
  simp [Function.comp_def,slide,back,exchange,add_comm w x,Binary.cancel_left,Binary.cancel_right]
variable [DecidableEq L]

theorem thin_slide : Thin (jump (@slide L k)) 1 := by
  apply Thin.localMap
  intro i j u v h
  exact (congrArg Prod.fst
      (show (i,u) = slide (j,v) from of_not_not (fun w => h (ite_eq_right w))))

theorem thin_work (A : Square W) : Thin ((1 : Square X) ⊗ₖ A) 1 := by
  apply Thin.localMap
  intro i j u v h
  exact of_not_not fun e => h (by simp [Matrix.one_apply_ne e])

theorem transfer_shift :
    transfer ((1 : Clock.Mat L) ⊗ₖ shift (@id (Cube k))) = jump (@back L k) := by
  ext ⟨⟨i,x⟩,w⟩ ⟨⟨j,y⟩,v⟩
  simp [transfer,Matrix.one_apply,shift,jump,back,←ite_and,and_comm,and_left_comm,apply_ite]
variable [Fintype L]

theorem exchange_work (A : Square (Cube k)) :
    jump (@exchange L k) * ((1 : Square (L × Cube k)) ⊗ₖ A) * jump exchange =
      ((1 : Square L) ⊗ₖ A) ⊗ₖ (1 : Square (Cube k)) := by
  ext ⟨⟨i,x⟩,w⟩ ⟨⟨j,y⟩,v⟩
  rw [jump_right,jump_left _ (show Function.Involutive (@exchange L k) from fun _ => rfl)]
  simp [exchange,Matrix.one_apply,mul_ite,ite_mul,←ite_and,and_comm]

def transform [Fintype X] (H K D : Square X) : Square X := (H * (D * H)) * K * (H * (D * H))

namespace Engine
variable (F : Engine (@flipBit k) b)

def sheet (A : Square (Cube k)) (d : ℕ) :=
  transform (jump slide) (1 ⊗ₖ A) (F.layer d)

theorem sheet_full (A : Square (Cube k)) :
    F.sheet A (levels b) = ((1 : Square (Extra b)) ⊗ₖ A) ⊗ₖ (1 : Square (Cube k)) := by
  rw [sheet,layer,direct,F.full,shift_id,transfer_shift,transform,jump_mul,jump_mul,
    two_slides,exchange_work]
end Engine
end
end Sharp.Abel.Cut

/-! # Bounds on sparse factorizations and coefficient heights -/
namespace Sharp.Abel.Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y Z I W : Type} {n p q m : ℕ}
variable {ζ : ℂ} {M : ℕ}

theorem cap_height (base : 3 ≤ M) (volume : n ≤ M) (p : ℕ) :
    n*(M^p+M^p+1) ≤ M^(p+2) := by
  have s : 1 ≤ M^p := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ',pow_succ']
  exact Nat.mul_le_mul volume (by nlinarith only [s,base])

theorem cap_mono (base : 3 ≤ M) (u : n ≤ p) : M^n ≤ M^p :=
  Nat.pow_le_pow_right (by omega) u

theorem cap_mul [Fintype Y] {A : Matrix X Y ℂ} {B : Matrix Y Z ℂ}
    (a : CBound ζ A (M^p)) (c : CBound ζ B (M^q))
    (base : 3 ≤ M) (vol : Fintype.card Y ≤ M) :
    CBound ζ (A*B) (M^(max p q + 2)) :=
  ((a.grow (cap_mono base (le_max_left p q))).mul
    (c.grow (cap_mono base (le_max_right p q)))).grow (cap_height base vol _)

theorem cap_sum [Fintype I] {A : I → Matrix X Y ℂ}
    (a : ∀ i, CBound ζ (A i) (M^p)) (base : 3 ≤ M) (num : Fintype.card I ≤ M) :
    CBound ζ (∑ i, A i) (M^(p+2)) :=
  (CBound.all a).grow ((Nat.mul_le_mul_left _ (by omega : M^p+1 ≤ M^p+M^p+1)).trans
    (cap_height base num _))

structure Cap (ζ : ℂ) (M : ℕ) (A : Matrix (X × W) (Y × W) ℂ) (n p : ℕ) : Prop where
  thin : Thin A n
  height : CBound ζ A (M^p)

namespace Cap
variable {A : Matrix (X × W) (Y × W) ℂ} {B : Matrix (Y × W) (Z × W) ℂ}

theorem mono (h : Cap ζ M A n p) (base : 3 ≤ M) (hn : n ≤ m) (hp : p ≤ q) :
    Cap ζ M A m q := ⟨h.thin.mono hn,h.height.grow (cap_mono base hp)⟩

theorem mul [Fintype Y] [Fintype W] (a : Cap ζ M A n p) (c : Cap ζ M B m q)
    (base : 3 ≤ M) (vol : Fintype.card (Y × W) ≤ M) :
    Cap ζ M (A*B) (n*m) (max p q + 2) := ⟨a.thin.mul c.thin,cap_mul a.height c.height base vol⟩
section
variable [Fintype X] [Fintype W]
  {H D T : Square (X × W)} {a : Link X W}

theorem sandwich (h : Link.Good ζ a n (M^p)) (left : Cap ζ M H m q)
    (right : Cap ζ M D m q) (base : 3 ≤ M) (vol : Fintype.card (X × W) ≤ M) :
    Link.Good ζ (a.sandwich H D) (m*n) (M^(max p q+2)) := by
  refine ⟨left.thin.mul h.first,
    (h.second.mul right.thin).mono (Nat.mul_comm _ _).le,?_,?_⟩
  · rw [max_comm]
    exact cap_mul left.height h.upper base vol
  · exact cap_mul h.lower right.height base vol

theorem transform (h : Cap ζ M H 1 1) (t : Cap ζ M T 1 1) (u : Cap ζ M D n 1)
    (base : 3 ≤ M) (vol : Fintype.card (X × W) ≤ M) :
    Cap ζ M (Cut.transform H T D) (n*n) 9 := by
  have l := h.mul (u.mul h base vol) base vol
  simpa [Cut.transform] using (l.mul t base vol).mul l base vol
end
end Cap

variable [Fintype X] [Fintype W]
  {H T D E : Square (X × W)} {a : Link X W}

def turn (a : Link X W) (H T D E : Square (X × W)) :=
  (a.sandwich H (H * T * (H * (E * H)))).join
    (a.sandwich (H * (D * H) * T * H) H)

theorem size_turn : (turn a H T D E).size = 2*a.size := by rw [turn,Link.size_join,two_mul]; rfl

theorem val_turn (u : a.val = D - E) :
    (turn a H T D E).val = transform H T D - transform H T E := by
  rw [turn,Link.val_join,Link.val_sandwich,Link.val_sandwich,u,transform,transform]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  abel

theorem good_turn (u : a.Good ζ m (M^1)) (h : Cap ζ M H 1 1) (t : Cap ζ M T 1 1)
    (v : Cap ζ M D n 1) (w : Cap ζ M E n 1)
    (base : 3 ≤ M) (vol : Fintype.card (X × W) ≤ M) (pos : 1 ≤ n) :
    (turn a H T D E).Good ζ (2*(n*m)) (M^11) := by
  have hh := h.mono base pos (show 1 ≤ 9 by decide)
  have l : Cap ζ M (H * (D * H) * T * H) n 9 := by
    simpa using ((h.mul (v.mul h base vol) base vol).mul t base vol).mul h base vol
  have r : Cap ζ M (H * T * (H * (E * H))) n 7 := by
    simpa using (h.mul t base vol).mul (h.mul (w.mul h base vol) base vol) base vol
  exact (Cap.sandwich u hh (r.mono base le_rfl (by decide : 7 ≤ 9)) base vol).join
    (Cap.sandwich u l hh base vol)
end
end Sharp.Abel.Cut

/-! # A one-cut expansion on power-of-two dimensions -/
namespace Sharp.Abel.Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {p b k d : ℕ}

def strength : ℕ := 5000000000000

def degree (b h : ℕ) := 2^(strength*(b.sqrt+1)*(h+1))

theorem degree_bound (b h : ℕ) :
    2*(2^(2*radius b h)*(ports b*2^(2*radius b h))) ≤ degree b h := by
  unfold degree ports strength radius
  rw [← pow_add,← pow_add,← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  ring_nf
  omega

theorem degree_initial (b : ℕ) : 2^(2*radius b 0)*2^(2*radius b 0) ≤ degree b 0 := by
  unfold degree strength radius
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  ring_nf
  omega

structure Room (b M : ℕ) : Prop where
  base : 3 ≤ M
  radius : 2^(Cut.radius b (levels b)) ≤ M
  volume : 2^levels b * 2^b * 2^b ≤ M
variable {ζ : ℂ} {M : ℕ}

theorem Room.vol (room : Room b M) (le : k ≤ b) :
    Fintype.card (Plane (Extra b) k) ≤ M := by
  unfold Plane
  rw [Fintype.card_prod,Fintype.card_prod,extra_card,Binary.card]
  have a := Nat.pow_le_pow_right (show 0 < 2 by decide) le
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ a) a).trans room.volume

namespace Engine
variable (F : Engine (@flipBit k) b) {A : Square (Cube k)}

theorem cap (room : Room b M) (i : ℕ) (e : i ≤ d) (u : d ≤ levels b) :
    Cap ζ M (F.layer i) (2^(2*radius b d)) 1 := by
  obtain ⟨v,h⟩ := F.small i ζ
  exact ⟨v.mono (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (radius_mono b e))),
    h.grow (by rw [pow_one]; exact (Nat.pow_le_pow_right (by decide)
      (radius_mono b (e.trans u))).trans room.radius)⟩

def piece (A : Square (Cube k)) : ℕ → Square (Plane (Extra b) k)
  | 0 => F.sheet A 0
  | d+1 => F.sheet A (d+1) - F.sheet A d

theorem sum_piece (A : Square (Cube k)) :
    ∑ i : Fin (levels b + 1), F.piece A i =
      ((1 : Square (Extra b)) ⊗ₖ A) ⊗ₖ (1 : Square (Cube k)) := by
  rw [Fin.sum_univ_succ]
  change F.sheet A 0 + (∑ i : Fin (levels b), (F.sheet A (i.val+1) - F.sheet A i.val)) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => F.sheet A (i+1) - F.sheet A i),
    sum_range_sub,add_sub_cancel,F.sheet_full]

theorem term (le : k ≤ b) (room : Room b M) (hA : CBound ζ A M)
    (d : ℕ) (u : d ≤ levels b) :
    ∃ a : Link (Extra b × Cube k) (Cube k), a.val = F.piece A d ∧
      a.size*2^(8*d) ≤ 2^9*Fintype.card (Extra b × Cube k) ∧
      a.Good ζ (degree b d) (M^11) := by
  have h : Cap ζ M (jump (@slide (Extra b) k)) 1 1 :=
    ⟨thin_slide,jump_height _⟩
  have t : Cap ζ M ((1 : Square (Extra b × Cube k)) ⊗ₖ A) 1 1 :=
    ⟨thin_work _,by rw [pow_one,← zero_add M]; exact CBound.one.kron hA⟩
  have v := F.cap (ζ:=ζ) room d le_rfl u
  have base := room.base
  have vol := room.vol le
  cases d with
  | zero =>
    refine ⟨Link.single (F.sheet A 0),Link.val_single _,?_,?_⟩
    · rw [Link.size_single,mul_zero,pow_zero,mul_one]
      exact Nat.le_mul_of_pos_left _ (by decide)
    · have p := (Cap.transform h t v base vol).mono base (degree_initial b)
        (show 9 ≤ 11 by decide)
      exact Link.Good.single p.thin p.height (Nat.one_le_pow _ _ (by decide))
  | succ d =>
    obtain ⟨a,val,sz,g⟩ := F.adjacent d ζ
    have g' := g.mono le_rfl
      (show 2^radius b (d+1) ≤ M^1 by rw [pow_one]; exact
        (Nat.pow_le_pow_right (by decide) (radius_mono b u)).trans room.radius)
    have u' := F.cap (ζ:=ζ) room d (Nat.le_succ d) u
    refine ⟨_,val_turn val,?_,(good_turn g' h t v u' base vol (Nat.one_le_pow _ _ (by decide))).mono
      (degree_bound b _) le_rfl⟩
    rw [size_turn]
    have bound := Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show 8*(d+1) ≤ 8+10*d by omega)
    apply (Nat.mul_le_mul_left _ bound).trans
    rw [pow_add]
    rw [show 2*a.size*(2^8*2^(10*d)) = 2^9*(a.size*2^(10*d)) by ring]
    exact Nat.mul_le_mul_left _ sz
end Engine
end
end Sharp.Abel.Cut

/-! # Extending the work register without changing the external degree -/
namespace Sharp.Abel.Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y Z I L W U : Type} {n p : ℕ}
variable {ζ : ℂ}

def shuffle (X : Type) (e : U ≃ W × Z) : X × U ≃ (X × W) × Z :=
  (Equiv.prodCongr (Equiv.refl X) e).trans (Equiv.prodAssoc X W Z).symm
variable [DecidableEq Z] (e : U ≃ W × Z)

def inflate (A : Matrix (X × W) (Y × W) ℂ) : Matrix (X × U) (Y × U) ℂ :=
  (A ⊗ₖ (1 : Square Z)).submatrix (shuffle X e) (shuffle Y e)

theorem inflate_apply (A : Matrix (X × W) (Y × W) ℂ) (x : X × U) (y : Y × U) :
    inflate e A x y = A (x.1,(e x.2).1) (y.1,(e y.2).1) *
      (1 : Square Z) (e x.2).2 (e y.2).2 := rfl

theorem inflate_mul [Fintype Y] [Fintype W] [Fintype Z] [Fintype U]
    (A : Matrix (X × W) (Y × W) ℂ) (B : Matrix (Y × W) (L × W) ℂ) :
    inflate e (A * B) = inflate e A * inflate e B := by
  rw [inflate,inflate,inflate,Matrix.submatrix_mul_equiv,←Matrix.mul_kronecker_mul,
    Matrix.mul_one]

theorem inflate_sum [Fintype I] (A : I → Matrix (X × W) (Y × W) ℂ) :
    inflate e (∑ i, A i) = ∑ i, inflate e (A i) := by
  ext x y
  simp [inflate_apply,Matrix.sum_apply,sum_mul]

theorem inflate_kron [DecidableEq W] [DecidableEq U] (A : Matrix X Y ℂ) :
    inflate e (A ⊗ₖ (1 : Square W)) = A ⊗ₖ (1 : Square U) := by
  ext x y
  have i : (e x.2).1 = (e y.2).1 ∧ (e x.2).2 = (e y.2).2 ↔ x.2 = y.2 :=
    Prod.ext_iff.symm.trans e.injective.eq_iff
  simp [inflate_apply,Matrix.one_apply,mul_ite,←ite_and]
  simp only [and_comm.trans i]

theorem Thin.inflate {A : Matrix (X × W) (Y × W) ℂ} (h : Thin A n) :
    Thin (Cut.inflate e A) n := by
  refine h.subset ?_
  rintro x y ⟨w,v,a⟩
  rw [inflate_apply] at a
  exact ⟨_,_,left_ne_zero_of_mul a⟩

theorem bound_inflate {A : Matrix (X × W) (Y × W) ℂ} (h : CBound ζ A p) :
    CBound ζ (inflate e A) p :=
  (h.kron (CBound.one (t:=0))).submatrix _ _

namespace Link

def expand (a : Link X W) : Link X U where
  Core := a.Core
  U := inflate e a.U
  V := inflate e a.V

theorem val_expand [Fintype W] [Fintype Z] [Fintype U] (a : Link X W) :
    (expand e a).val = inflate e a.val := (inflate_mul e a.U a.V).symm

theorem Good.expand {a : Link X W} (h : a.Good ζ n p) : (Link.expand e a).Good ζ n p :=
  ⟨h.first.inflate e,h.second.inflate e,bound_inflate e h.upper,bound_inflate e h.lower⟩
end Link
end
end Sharp.Abel.Cut

/-! # One-cut expansion of an arbitrary axis operator -/
namespace Sharp.Abel.Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X : Type} {p b k : ℕ}

abbrev Height (b : ℕ) := Fin (levels b + 1)
variable [Fintype X] {ζ : ℂ} {M : ℕ}

structure Expansion (ζ : ℂ) (b M : ℕ) (A : Square X) where
  part : Height b → Link X (Cube b)
  exactSum : ∑ h, (part h).val = A ⊗ₖ (1 : Square (Cube b))
  small : ∀ h, (part h).size*2^(8*h.val) ≤ 2^10 * Fintype.card X
  good : ∀ h, (part h).Good ζ (degree b h.val) (M^11)

theorem pad [Nonempty X] (cap : Fintype.card X ≤ 2^b) :
    ∃ k ≤ b, Nonempty (X ↪ Cube k) ∧ Fintype.card (Cube k) ≤ 2 * Fintype.card X := by
  refine ⟨Nat.clog 2 (Fintype.card X),(Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr cap,
    Function.Embedding.nonempty_of_card_le ?_,?_⟩
  · rw [Binary.card]
    exact Nat.le_pow_clog (by decide) _
  rw [Binary.card]
  have p := Fintype.card_pos (α:=X)
  by_cases e : 1 < Fintype.card X
  · have u := Nat.pow_pred_clog_lt_self (show 1 < 2 by decide) e
    apply (Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show Nat.clog 2 (Fintype.card X) ≤ (Nat.clog 2 (Fintype.card X)).pred+1 by rw [Nat.pred_eq_sub_one]; omega)).trans
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ u.le
  · simp [show Fintype.card X = 1 by omega]

def extendWork (le : k ≤ b) : Cube b ≃ Cube k × Cube (b-k) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Binary.card,Binary.card,Binary.card,← pow_add,Nat.add_sub_of_le le])
omit [Fintype X] in
theorem expansion_sum {e : X ↪ Cube k} {g : Cube k → X}
    (inv : Function.LeftInverse g e) (le : k ≤ b)
    (P : Height b → Link (Extra b × Cube k) (Cube k)) (A : Square X)
    (h : ∑ i, (P i).val = ((1 : Square (Extra b)) ⊗ₖ A.submatrix g g) ⊗ₖ (1 : Square (Cube k))) :
    ∑ i, (Link.expand (extendWork le) ((P i).pull (Prod.map id e))).val =
      ((1 : Square (Extra b)) ⊗ₖ A) ⊗ₖ (1 : Square (Cube b)) := by
  simp only [Link.val_expand,Link.val_pull,← inflate_sum]
  rw [← inflate_kron (extendWork le)]
  congr 1
  ext ⟨⟨i,x⟩,u⟩ ⟨⟨j,y⟩,v⟩
  have eq := congrArg (fun B : Square (Plane (Extra b) k) => B ((i,e x),u) ((j,e y),v)) h
  simpa [Matrix.sum_apply,inv x,inv y] using eq

theorem one_cut [Nonempty X] {A : Square X}
    (room : Room b M) (dim : Fintype.card X ≤ 2^b) (hA : CBound ζ A M) :
    Nonempty (Expansion ζ b M ((1 : Square (Extra b)) ⊗ₖ A)) := by
  obtain ⟨k,le,⟨e⟩,size⟩ := pad dim
  let g := Function.invFun e
  obtain ⟨F⟩ := shift_engine le
  choose P val sz good using fun i : Height b =>
    F.term le room (hA.submatrix g g) i.val (Nat.le_of_lt_succ i.isLt)

  have eq : ∑ i, (P i).val =
      ((1 : Square (Extra b)) ⊗ₖ A.submatrix g g) ⊗ₖ (1 : Square (Cube k)) := by
    simp only [val]
    exact F.sum_piece _
  refine ⟨⟨fun i => Link.expand (extendWork le) ((P i).pull (Prod.map id e)),
    expansion_sum (Function.leftInverse_invFun e.injective) le P A eq,?_,?_⟩⟩
  · intro i
    apply (sz i).trans
    rw [Fintype.card_prod,Fintype.card_prod]
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size)).trans
    exact (show 2^9*(Fintype.card (Extra b)*(2*Fintype.card X)) =
      2^10*(Fintype.card (Extra b)*Fintype.card X) by ring).le
  · intro i
    exact ((good i).pull (Function.injective_id.prodMap e.injective)).expand _
end
end Sharp.Abel.Cut

/-! # Summing different degrees of cuts -/
namespace Sharp.Abel.Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y I W : Type} {K : Type} {p b d : ℕ}
variable {T : I → Type} [Fintype I] {d : I → ℕ}

theorem Cover.union {R : I → X → Y → Prop} (h : ∀ i, Cover (R i) (d i)) :
    Cover (fun x y => ∃ i, R i x y) (∑ i, d i) := by
  intro x
  choose G f c using fun i => h i x
  exact ⟨univ.biUnion G,card_biUnion_le.trans (sum_le_sum fun i _ => f i),
    by rintro y ⟨i,e⟩; exact mem_biUnion.mpr ⟨i,mem_univ _,c i y e⟩⟩

theorem Cover.gather {R : ∀ i, X → T i → Prop} (h : ∀ i, Cover (R i) (d i)) :
    Cover (fun x (y : Σ i, T i) => R y.1 x y.2) (∑ i, d i) := by
  intro x
  choose S b c using fun i => h i x
  exact ⟨univ.sigma S,by rw [card_sigma]; exact sum_le_sum fun i _ => b i,
    fun y w => mem_sigma.mpr ⟨mem_univ _,c _ _ w⟩⟩

theorem Cover.pick {R : ∀ i, T i → X → Prop} (h : ∀ i, Cover (R i) (d i)) :
    Cover (fun (y : Σ i, T i) x => R y.1 y.2 x) (∑ i, d i) := by
  intro y
  exact ((h y.1).le (single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) (mem_univ y.1))) y.2

theorem Thin.sum_le [Semiring K] {A : I → Matrix (X × W) (Y × W) K}
    (h : ∀ i, Thin (A i) (d i)) : Thin (∑ i, A i) (∑ i, d i) := by
  refine of_supported (Cover.union (fun i => (h i).left)) (Cover.union (fun i => (h i).right)) ?_
  intro x y w v a
  rw [Matrix.sum_apply] at a
  obtain ⟨i,_,e⟩ := exists_ne_zero_of_sum_ne_zero a
  exact ⟨i,w,v,e⟩

theorem Thin.stack_le [Zero K] {A : ∀ i, Matrix (T i × W) (X × W) K}
    (h : ∀ i, Thin (A i) (d i)) : Thin (Cut.stack A) (∑ i, d i) :=
  ⟨Cover.pick (fun i => (h i).left),Cover.gather (fun i => (h i).right)⟩

theorem Thin.panel_le [Zero K] {A : ∀ i, Matrix (X × W) (T i × W) K}
    (h : ∀ i, Thin (A i) (d i)) : Thin (Cut.panel A) (∑ i, d i) :=
  ⟨Cover.gather (fun i => (h i).left),Cover.pick (fun i => (h i).right)⟩

theorem Link.Good.total_le {ζ : ℂ} {A : I → Link X W} (h : ∀ i, (A i).Good ζ (d i) p) :
    (Link.total A).Good ζ (∑ i, d i) p :=
  ⟨Thin.panel_le (fun i => (h i).first),Thin.stack_le (fun i => (h i).second),
    fun x y => (h y.1.1).upper x (y.1.2,y.2),
    fun x y => (h x.1.1).lower (x.1.2,x.2) y⟩
end
end Sharp.Abel.Cut
