import Submission.Sharp.ClusterCoarseDecode

set_option autoImplicit false

set_option maxRecDepth 5000

/-! # A pair of diagonal differences assigns weights to selected toggles -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
namespace Cluster

namespace Coarse
open Walsh Lift Sites
variable {h : ℕ}
variable {I J W Y : Type} [DecidableEq I]

namespace Toggle
variable [Fintype J] (L : Toggle I W Y) (ι : J ↪ I)

def potential (w : W → J → ℚ) (x : W) :=
  ∑ j, (if (L.view x).1 (ι j) = 0 then 0 else 1) * w x j

def Frozen (w : W → J → ℚ) := ∀ j x, w (L.step (ι j) x) = w x
omit [Fintype J] in
theorem unit_frozen : L.Frozen ι (fun _ _ => 1) := fun _ _ => rfl

theorem gradient {w : W → J → ℚ} (fixed : L.Frozen ι w) (j : J) (x : W) :
    L.potential ι w (L.step (ι j) x) - L.potential ι w x =
      signBit ((L.view x).1 (ι j)) * w x j := by
  rw [potential,potential,← sum_sub_distrib,sum_eq_single_of_mem j (mem_univ _)]
  · rw [L.flips,fixed j x]
    rcases cases_bit ((L.view x).1 (ι j)) with e|e <;>
      simp [signBit,e,CharTwo.add_self_eq_zero]
  · intro k _ ne
    rw [L.flips,fixed j x]
    simp [ne]

theorem away {i : I} (h : ∀ j, ι j≠i) (x : W) :
    L.potential ι (fun _ _ => 1) (L.step i x) = L.potential ι (fun _ _ => 1) x := by
  simp [potential,L.flips,h]

theorem sign_square (x : ZMod 2) : signBit x * signBit x = 1 := by
  rw [← signBit_add,CharTwo.add_self_eq_zero]
  simp [signBit]
variable [Fintype W] [DecidableEq W]

def twiceDiag (w : W → J → ℚ) (M : Op W) :=
  bracket (Matrix.diagonal (L.potential ι (fun _ _ => 1))) (bracket (Matrix.diagonal (L.potential ι w)) M)

theorem twice_apply (w : W → J → ℚ) (M : Op W) (x y : W) :
    L.twiceDiag ι w M x y =
      (L.potential ι (fun _ _ => 1) x-L.potential ι (fun _ _ => 1) y) *
      (L.potential ι w x-L.potential ι w y) * M x y := by
  simp only [twiceDiag,bracket,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  ring

theorem selected {w : W → J → ℚ} (fixed : L.Frozen ι w) (j : J) :
    L.twiceDiag ι w (perm (L.step (ι j))) =
      perm (L.step (ι j)) * Matrix.diagonal (fun x => w x j) := by
  ext x y
  rw [twice_apply,Matrix.mul_diagonal,perm_apply]
  by_cases e : x=L.step (ι j) y
  · subst x
    rw [L.gradient ι (L.unit_frozen ι),L.gradient ι fixed,ite_eq_left rfl]
    simp only [mul_one,one_mul,← mul_assoc,sign_square]
  · simp [e]

theorem inactive {i : I} (h : ∀ j, ι j≠i) (w : W → J → ℚ) :
    L.twiceDiag ι w (perm (L.step i)) = 0 := by
  ext x y
  rw [twice_apply,perm_apply]
  by_cases e : x=L.step i y
  · rw [e,L.away ι h]
    simp
  · simp [e]

def weighted (w : W → J → ℚ) :=
  ∑ j, perm (L.step (ι j)) * Matrix.diagonal (fun x => w x j)

theorem weighted_eq [Fintype I] {w : W → J → ℚ} (fixed : L.Frozen ι w) :
    L.weighted ι w = L.twiceDiag ι w (∑ i, perm (L.step i)) := by
  unfold weighted
  simp_rw [← L.selected ι fixed]
  rw [twiceDiag,sum_bracket,sum_bracket]
  rw [← sum_image ι.injective.injOn (f:=fun i => L.twiceDiag ι w (perm (L.step i)))]
  refine sum_subset (subset_univ _) fun i _ no => L.inactive ι ?_ w
  exact fun j e => no (mem_image.mpr ⟨_,mem_univ _,e⟩)
end Toggle
end Coarse
end Cluster
end
end Sharp

/-! # Toggled sums with weights indexed by all active leaf labels -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
namespace Cluster

variable {X T : Type} {d : ℕ}

namespace Coarse
open Walsh Lift Sites
variable {a t : ℕ}
variable {I J W : Type} [Fintype I] [Fintype J] [Fintype W] [DecidableEq W] [Fintype X]
variable {Z Y : Type} [Fintype T] [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
    [DecidableEq X]

def pulses (P : T → Equiv.Perm X) (d : T → X → ℚ) (w : T → ℚ) :=
  ∑ i, w i • (perm (P i) * Matrix.diagonal (d i))

theorem pulses_const (P : T → Equiv.Perm X) (w : T → ℚ) :
    pulses P (fun _ _ => 1) w = ∑ i, w i • perm (P i) := by
  unfold pulses
  refine sum_congr rfl fun i _ => ?_
  change w i • (perm (P i) * 1) = _
  rw [mul_one]

namespace Switch
variable (S : Switch I J W) (P : I → T → Equiv.Perm X)
  (d : I → T → X → ℚ) (w : J → T → ℚ)
  (L : Toggle Z (W × X) Y) (ι : I × T ↪ Z)

def assign (x : W × X) (u : I × T) :=
  (∑ j, S.weight u.1 j x.1 * w j u.2) * d u.1 u.2 x.2
omit [Fintype I] [Fintype T] [Fintype Z] [Fintype Y] [DecidableEq Y]
  [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] in
theorem fixed
    (moves : ∀ i t v x, L.step (ι (i,t)) (v,x) = (v,P i t x))
    (freeze : ∀ i t j a x, d i t (P j a x) = d i t x) :
    L.Frozen ι (S.assign d w) := by
  rintro ⟨i,t⟩ ⟨v,x⟩
  funext u
  simp only [moves,assign,freeze]
omit [Fintype Z] [Fintype Y] [DecidableEq Y] in
theorem attached
    (moves : ∀ i t v x, L.step (ι (i,t)) (v,x) = (v,P i t x)) :
    S.attach (fun i j => pulses (P i) (d i) (w j)) = L.weighted ι (S.assign d w) := by
  ext ⟨u,x⟩ ⟨v,y⟩
  simp only [attach,Toggle.weighted,Fintype.sum_prod_type,Matrix.sum_apply,pulses,
    Matrix.kroneckerMap_apply,Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul,
    perm_apply,moves,lamp,Matrix.diagonal_apply,Prod.mk.injEq,assign]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  by_cases e : u=v
  · subst u
    by_cases hit : x=P i t y
    · simp only [hit,ite_true,true_and,one_mul,sum_mul]
      exact sum_congr rfl fun j _ => by ring
    · simp [hit]
  · simp [e]
end Switch
end Coarse
end Cluster
end
end Sharp

/-! # Letter flips and parity of the first letter block -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
namespace Cluster

namespace Coarse
open Walsh Lift Sites
variable {q p a h t : ℕ}
variable {S : Type} [DecidableEq S]
set_option synthInstance.maxSize 1024
variable [Fintype S]

abbrev Track (S : Type) (q : ℕ) := S × Column q

def punch (u : Track S q) (t : Fin 5) (a : Fin q) := addY (tick (u,t,a))

def parity (u : Track S q) (x : Frame S q) := signBit (∑ a : Fin q, x.1.1 (u,0,a))

def weight (u : Track S q) (t : Fin 5) (x : Frame S q) :=
  if t=0 then (1:ℚ) else parity u x
omit [Fintype S] in
theorem parity_punch (u v : Track S q) (t : Fin 5) (a : Fin q) (x : Frame S q) :
    parity u (punch v t a x) = if u=v ∧ t=0 then -(parity u x) else parity u x := by
  have e : (∑ b : Fin q, tick (v,t,a) (u,0,b)) =
      if u=v ∧ t=0 then 1 else 0 := by
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · simp [eq_comm]
    · intro b _ ne
      simp [ne]
  change signBit (∑ b : Fin q, (x.1.1 (u,0,b)+tick (v,t,a) (u,0,b))) = _
  rw [sum_add_distrib,e,signBit_add]
  split <;> simp [signBit,parity]
omit [Fintype S] in
theorem weight_freeze (u v : Track S q) (t : Fin 5) (a : Fin q) (x : Frame S q) :
    weight u t (punch v t a x) = weight u t x := by
  by_cases e : t=0 <;> simp [weight,e,parity_punch]

instance (p : Leaf q) (t : Fin 5) (a : Fin q) : Decidable (accepts p t a) := by
  unfold accepts
  infer_instance

def allowed (p : Leaf q) (t : Fin 5) (a : Fin q) : ℚ :=
  if accepts p t a then 1 else 0

def letter (u : Track S q) (p : Leaf q) (t : Fin 5) :=
  ∑ a, allowed p t a • perm (punch u t a)

def parityOp (u : Track S q) := Matrix.diagonal (parity u)

def factor (u : Track S q) (p : Leaf q) (t : Fin 5) :=
  letter u p t * Matrix.diagonal (weight u t)

theorem factor_pulses (u : Track S q) (p : Leaf q) (t : Fin 5) :
    factor u p t = pulses (punch u t) (fun _ => weight u t) (allowed p t) := by
  simp only [factor,letter,pulses,sum_mul,Matrix.smul_mul]

theorem factor_zero (u : Track S q) (p : Leaf q) : factor u p 0 = letter u p 0 := by
  rw [factor]
  change letter u p 0 * 1 = _
  rw [mul_one]

theorem factor_ne (u : Track S q) (p : Leaf q) {t : Fin 5} (e : t≠0) :
    factor u p t = letter u p t * parityOp u := by
  have h : weight u t = parity u := funext fun _ => ite_eq_right e
  rw [factor,h,parityOp]

theorem parity_square (u : Track S q) : parityOp u * parityOp u = 1 := by
  rw [parityOp,Matrix.diagonal_mul_diagonal]
  simp only [parity,Toggle.sign_square]
  rfl

theorem parity_letter (u v : Track S q) (p : Leaf q) (t : Fin 5) :
    parityOp u * letter v p t =
      if u=v ∧ t=0 then -(letter v p t * parityOp u) else letter v p t * parityOp u := by
  rw [letter,mul_sum,sum_mul]
  have e (a : Fin q) :
      parityOp u * perm (punch v t a) =
        (if u=v ∧ t=0 then -(perm (punch v t a) * parityOp u)
          else perm (punch v t a) * parityOp u) := by
    ext x y
    simp only [parityOp,Matrix.ite_apply,Matrix.neg_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
      perm_apply]
    by_cases h : x=punch v t a y
    · subst x
      rw [parity_punch]
      split <;> simp
    · simp [h]
  split
  next h => simp only [Matrix.mul_smul,e,ite_eq_left h,Matrix.smul_mul,smul_neg,sum_neg_distrib]
  next h => simp only [Matrix.mul_smul,e,ite_eq_right h,Matrix.smul_mul]
end Coarse
end Cluster
end
end Sharp

/-! # A fourfold commutator cancels the parity controls -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 180000
namespace Cluster

variable {X : Type}

namespace Coarse
open Walsh Lift Sites
variable {q p a h : ℕ}
variable {S : Type} [DecidableEq S]
set_option synthInstance.maxSize 1024
variable [Fintype X] {A B C : Op X}

def Anti (A B : Op X) := A*B=-(B*A)

theorem Anti.bracket (h : Anti A C) (g : Commute A B) : Anti A (bracket B C) := by
  unfold Anti at h ⊢
  unfold Sites.bracket
  rw [mul_sub,sub_mul,← mul_assoc,g.eq,mul_assoc,h,← mul_assoc A C B,h,
    mul_neg,neg_mul,← mul_assoc,mul_assoc C A B,g.eq]
  simp only [mul_assoc]
  abel

theorem Anti.double (h : Anti A B) : Sites.bracket A B = (2:ℚ) • (A*B) := by
  unfold Anti at h
  rw [Sites.bracket,h,two_smul]
  abel

def chain (F : Fin 5 → Op X) :=
  bracket (F 4) (bracket (F 3) (bracket (F 2) (bracket (F 1) (F 0))))

theorem sign_chain (F : Fin 5 → Op X) (h : ∀ i, i≠0 → Anti (F i) (F 0))
    (g : ∀ i j, i≠0 → j≠0 → Commute (F i) (F j)) :
    chain F = (16:ℚ) • ((F 4 * F 3) * (F 2 * F 1) * F 0) := by
  have a (i : Fin 5) (e : i≠0) := (h i e).bracket (g i 1 e (by decide))
  have b (i : Fin 5) (e : i≠0) := (a i e).bracket (g i 2 e (by decide))
  have c := (b 4 (by decide)).bracket (g 4 3 (by decide) (by decide))
  rw [chain,c.double,(b 3 (by decide)).double,(a 2 (by decide)).double,(h 1 (by decide)).double]
  simp only [Matrix.mul_smul,smul_smul,Matrix.mul_assoc]
  norm_num
variable [Fintype S] {i j : Fin 5}

theorem letter_comm (u v : Track S q) (p a : Leaf q) (i j : Fin 5) :
    Commute (letter u p i) (letter v a j) := by
  apply Commute.sum_left
  intro x _
  apply Commute.sum_right
  intro y _
  refine ((perm_comm ?_).smul_left _).smul_right _
  apply Equiv.ext
  intro z
  simp [punch,addY,add_right_comm]

theorem parity_comm (u v : Track S q) : Commute (parityOp u) (parityOp v) := by
  show _*_=_*_
  simp only [parityOp,Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun _ => mul_comm _ _)

theorem parity_plain (u v : Track S q) (p : Leaf q) (i : Fin 5)
    (h : ¬(u=v ∧ i=0)) : Commute (parityOp u) (letter v p i) :=
  (parity_letter u v p i).trans (ite_eq_right h)

theorem factor_comm (u v : Track S q) (p a : Leaf q) (i j : Fin 5)
    (h : u≠v ∨ (i≠0 ∧ j≠0)) : Commute (factor u p i) (factor v a j) := by
  have z := letter_comm u v p a i j
  have hi : ¬(v=u ∧ i=0) := by
    rintro ⟨rfl,rfl⟩; simp at h
  have hj : ¬(u=v ∧ j=0) := by
    rintro ⟨rfl,rfl⟩; simp at h
  by_cases e : i=0
  · subst i
    rw [factor_zero]
    by_cases b : j=0
    · subst j; rw [factor_zero]; exact z
    · rw [factor_ne _ _ b]
      exact z.mul_right (parity_plain v u p 0 hi).symm
  · rw [factor_ne _ _ e]
    have f := z.mul_left (parity_plain u v a j hj)
    by_cases b : j=0
    · subst j; rw [factor_zero]; exact f
    · rw [factor_ne _ _ b]
      exact f.mul_right (((parity_plain v u p i hi).symm).mul_left (parity_comm ..))

theorem factor_anti (u : Track S q) (p : Leaf q) (e : i≠0) :
    Anti (factor u p i) (factor u p 0) := by
  have z := parity_letter u u p 0
  rw [ite_eq_left ⟨rfl,rfl⟩] at z
  rw [Anti,factor_ne _ _ e,factor_zero,mul_assoc,z,mul_neg,← mul_assoc,
    (letter_comm u u p p i 0).eq,mul_assoc]

theorem factor_pair (u : Track S q) (p : Leaf q) (e : i≠0) (g : j≠0) :
    factor u p i * factor u p j = letter u p i * letter u p j := by
  rw [factor_ne _ _ e,factor_ne _ _ g,mul_assoc,← mul_assoc (parityOp u),
    (parity_plain u u p j (fun h => g h.2)).eq,mul_assoc (letter u p j),parity_square,mul_one]

theorem factors (u : Track S q) (p : Leaf q) :
    chain (factor u p) =
      (16:ℚ) • ((letter u p 4 * letter u p 3) * (letter u p 2 * letter u p 1) * letter u p 0) := by
  rw [sign_chain (factor u p) (fun i e => factor_anti (i:=i) u p e)
    (fun i j e h => factor_comm u u p p i j (.inr ⟨e,h⟩)),
    factor_pair (i:=4) (j:=3) u p (by decide) (by decide),
    factor_pair (i:=2) (j:=1) u p (by decide) (by decide),factor_zero]
end Coarse
end Cluster
end
end Sharp

/-! # A common exact rate for a chain of selected commutators -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
namespace Cluster

variable {X : Type}

namespace Coarse
open Walsh Lift Sites
variable {a h t : ℕ}
variable {I J W : Type} [Fintype I] [Fintype J] [Fintype W] [DecidableEq W] [Fintype X]

theorem Switch.chain_eq (B : Switch I J W) (F : I → J → Fin 5 → Op X)
    (h : ∀ i l, i≠l → ∀ j k t a, Commute (F i j t) (F l k a)) :
    chain (fun t => B.attach (fun i j => F i j t)) =
      B.attach (fun i j => chain (F i j)) := by
  have g (a : Fin 5) (i l : I) (ne : i≠l) (j k : J) :=
    bracket_comm (h i l ne j k a 1) (h i l ne j k a 0)
  have v (a : Fin 5) (i l : I) (ne : i≠l) (j k : J) :=
    bracket_comm (h i l ne j k a 2) (g a i l ne j k)
  have w (i l : I) (ne : i≠l) (j k : J) :=
    bracket_comm (h i l ne j k 4 3) (v 4 i l ne j k)
  rw [chain,Switch.bracket_eq B (M:=fun i j => F i j 1) (N:=fun i j => F i j 0)
    (fun i l ne j k => h i l ne j k 1 0)]
  rw [Switch.bracket_eq B (M:=fun i j => F i j 2) _,
    Switch.bracket_eq B (M:=fun i j => F i j 3) _,
    Switch.bracket_eq B (M:=fun i j => F i j 4) _]
  · rfl
  all_goals first | exact w | exact v 3 | exact g 2
end Coarse
end Cluster
end
end Sharp

/-! # The five selected letter sums are ordinary weighted toggles -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
namespace Cluster

variable {d : ℕ}

namespace Coarse
open Walsh Lift Sites
variable {q a h t : ℕ}
variable {S : Type} [DecidableEq S]
set_option synthInstance.maxSize 1024
variable [Fintype S]

def seeY (W S : Type) (q : ℕ) :
    W × Frame S q ≃ Bits (Pin S q) × W × Bits (Mark S q) × Bits (Entry q) where
  toFun z := (z.2.1.1,z.1,z.2.1.2,z.2.2)
  invFun z := (z.2.1,(z.1,z.2.2.1),z.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def columnToggle (W S : Type) [DecidableEq S] (q : ℕ) :
    Toggle (Pin S q) (W × Frame S q) (W × Bits (Mark S q) × Bits (Entry q)) where
  view := seeY W S q
  step i := (Equiv.refl W).prodCongr (addY (tick i))
  flips i z := by
    rcases z with ⟨v,⟨y,z⟩,x⟩
    change (y+tick i,v,z+0,x+0)=(y+tick i,v,z,x)
    simp

def pinBlock (S : Type) (q : ℕ) (t : Fin 5) : Track S q × Fin q ↪ Pin S q where
  toFun z := (z.1,t,z.2)
  inj' := by rintro ⟨a,b⟩ ⟨c,d⟩ h; simpa using h
end Coarse
end Cluster
end
end Sharp

/-! # A product of five sums enumerates one controlled column move -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 150000
namespace Cluster

variable {d : ℕ}

namespace Coarse
open Walsh Lift Sites
variable {q p a t : ℕ}
variable {S : Type} [DecidableEq S]
set_option synthInstance.maxSize 1024
variable [Fintype S]

abbrev Digits (q : ℕ) := Fin q × Fin q × Fin q × Fin q × Fin q

def word (q : ℕ) : Digits q ≃ Word q where
  toFun a := ![a.2.2.2.2,a.2.2.2.1,a.2.2.1,a.2.1,a.1]
  invFun l := (l 4,l 3,l 2,l 1,l 0)
  left_inv _ := rfl
  right_inv l := by funext t; fin_cases t <;> rfl

theorem word_weight (p : Leaf q) (l : Word q) :
    (allowed p 4 (l 4) * allowed p 3 (l 3)) *
      (allowed p 2 (l 2) * allowed p 1 (l 1)) * allowed p 0 (l 0) = indicator p l := by
  trans ∏ t, allowed p t (l t)
  · rw [Fin.prod_univ_five]
    ring
  · simp only [allowed,prod_boole,mem_univ,true_implies,indicator,indicator_iff]
omit [Fintype S] [DecidableEq S] in
theorem composeY (u v : Bits (Pin S q)) : addY u * addY v = addY (u+v) := by
  apply Equiv.ext
  rintro ⟨⟨y,z⟩,x⟩
  simp [addY,add_assoc,add_comm u]
omit [Fintype S] in
theorem punched (s : S) (j : Column q) (l : Word q) :
    (punch (s,j) 4 (l 4) * punch (s,j) 3 (l 3)) *
      (punch (s,j) 2 (l 2) * punch (s,j) 1 (l 1)) * punch (s,j) 0 (l 0) =
      column s (l,j) := by
  simp only [punch,composeY,column,code_split,Fin.sum_univ_five]
  congr 1
  abel

def slotLetter (u : Track S q) (p : Leaf q) (t : Fin 5) (a : Fin q) :=
  allowed p t a • perm (punch u t a)

theorem word_move (s : S) (j : Column q) (p : Leaf q) (l : Word q) :
    (slotLetter (s,j) p 4 (l 4) * slotLetter (s,j) p 3 (l 3)) *
      (slotLetter (s,j) p 2 (l 2) * slotLetter (s,j) p 1 (l 1)) *
      slotLetter (s,j) p 0 (l 0) = indicator p l • perm (column s (l,j)) := by
  simp only [slotLetter,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← perm_comp,punched,
    ← word_weight p l]
  congr 1
  ring

def clause (u : Track S q) (p : Leaf q) :=
  ∑ l, indicator p l • perm (column u.1 (l,u.2))

theorem expand {A : Type} [Fintype A] (M : Fin 5 → Fin q → Op A) :
    ((∑ x, M 4 x) * (∑ x, M 3 x)) * ((∑ x, M 2 x) * (∑ x, M 1 x)) * (∑ x, M 0 x) =
      ∑ l : Word q, (M 4 (l 4) * M 3 (l 3)) * (M 2 (l 2) * M 1 (l 1)) * M 0 (l 0) := by
  rw [← (word q).sum_comp]
  simp only [Fintype.sum_prod_type]
  rw [sum_mul,sum_mul,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  conv_lhs => lhs; lhs; rw [mul_sum]
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun b _ => ?_
  conv_lhs => lhs; rw [sum_mul,mul_sum]
  rw [sum_mul]
  refine sum_congr rfl fun c _ => ?_
  conv_lhs => lhs; rw [mul_sum,mul_sum]
  rw [sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rfl

theorem five_product (u : Track S q) (p : Leaf q) :
    (letter u p 4 * letter u p 3) * (letter u p 2 * letter u p 1) * letter u p 0 = clause u p := by
  rcases u with ⟨s,j⟩
  rw [clause]
  simp_rw [← word_move s j p]
  exact expand (slotLetter (s,j) p)

theorem all_columns (s : S) (p : Leaf q) :
    (∑ j : Column q, clause (s,j) p) = weigh (colOp s) (indicator p) := by
  simp only [weigh,colOp,clause,Finset.smul_sum]
  rw [sum_comm]
end Coarse
end Cluster
end
end Sharp

/-! # Row sums are weighted toggles of the private marker bits -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
namespace Cluster

namespace Coarse
open Walsh Lift Sites
variable {q : ℕ}
variable {S : Type} [DecidableEq S]
set_option synthInstance.maxSize 1024
variable [Fintype S]

def blend (y : Bits (Pin S q)) (z : Bits (Mark S q)) : Bits (Entry q) :=
  ∑ u : Mark S q, z u • stripe u.1 u.2 y

theorem blend_tick (s : S) (i : Word q) (y : Bits (Pin S q)) (z : Bits (Mark S q)) :
    blend y (z+tick (s,i)) = blend y z + stripe s i y := by
  simp [blend,add_smul,ite_smul,sum_add_distrib]

def expose (W S : Type) [Fintype S] (q : ℕ) :
    W × Frame S q ≃ Bits (Mark S q) × W × Bits (Pin S q) × Bits (Entry q) where
  toFun z := (z.2.1.2,z.1,z.2.1.1,z.2.2+blend z.2.1.1 z.2.1.2)
  invFun z := (z.2.1,(z.2.2.1,z.1),z.2.2.2-blend z.2.2.1 z.1)
  left_inv _ := by simp
  right_inv _ := by simp

def rowToggle (W S : Type) [Fintype S] [DecidableEq S] (q : ℕ) :
    Toggle (Mark S q) (W × Frame S q) (W × Bits (Pin S q) × Bits (Entry q)) where
  view := expose W S q
  step u := (Equiv.refl W).prodCongr (row u.1 u.2)
  flips u z := by
    rcases u with ⟨s,i⟩
    rcases z with ⟨v,⟨y,z⟩,x⟩
    simp only [expose,Equiv.coe_fn_mk,Equiv.prodCongr_apply,Prod.map_apply,row,blend_tick]
    rw [add_add_add_comm,clear_bits,add_zero]
    rfl
end Coarse
end Cluster
end
end Sharp

/-! # Cost of every active residue on the same data -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
namespace Cluster

namespace Coarse
open Walsh Lift Sites
variable {q p : ℕ}
variable {S : Type} [DecidableEq S]
set_option synthInstance.maxSize 1024
variable [Fintype S]

theorem chain_eval (u : Track S q) (p : Leaf q) :
    chain (factor u p) = (16:ℚ) • clause u p := by
  rw [factors,five_product]
end Coarse
end Cluster
end
end Sharp
