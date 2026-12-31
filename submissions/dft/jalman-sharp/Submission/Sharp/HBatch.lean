import Submission.Sharp.Batch
import Submission.Sharp.HCap

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 1024

-- Sharp.HWalsh
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X Y I J : Type} {n m : ℕ}

variable {τ σ : ℕ}
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {b r : ℕ}

open Marker
variable {K : Type} [Fintype K] [DecidableEq K] {f : Flag K} {p d t : ℕ}

namespace HRate
variable {A : Sq X} {B : Sq Y}

omit [DecidableEq X] in
theorem left (h : HRate f A n τ) (g : Flag J) : HRate (f.prod g) A n τ :=
  (h.proof.left g).rate (by rw [Fintype.card_prod];exact le_of_eq (by ring))
omit [DecidableEq X] in
theorem right (g : Flag J) (h : HRate f A n τ) : HRate (g.prod f) A n τ :=
  (h.proof.right g).rate (by rw [Fintype.card_prod];exact le_of_eq (by ring))

theorem kron (ha : HRate f A m τ) (hb : HRate f B n σ) : HRate f (A ⊗ₖ B) (m+n) (τ+σ) := by
  apply ((ha.copyRight Y).mul (hb.copies X)).of_eq
  rw [←Matrix.mul_kronecker_mul,mul_one,one_mul]
end HRate

namespace Walsh
omit [DecidableEq I] in
theorem hH (x y : Bits I) : Weak τ (H I x y) :=
  Weak.sign (mul_self_eq_one_iff.mp (same _ _))

theorem hcharge_twist (f : Flag K) (I : Type) [Fintype I] [DecidableEq I] :
    HRate f (twist I) 0 0 := HRate.diagonal _ (fun i => hH i.1 i.2)

theorem hmult_rate (h : HRate f (walsh n) m τ) (e : 2 * Fintype.card I = n) :
    HRate f (mult I) m (τ+Fintype.card I) := by
  have r : HRate f (H (I ⊕ I)) m τ := hrate h (by rw [Fintype.card_sum]; omega)
  have g : HRate f (crossed I) m τ := r.reindex (join I).symm (switch I).symm
  rw [mul_cross]
  exact (((((hcharge_twist _ _).mul g).mul (hcharge_twist _ _)).smul
    (Weak.two_pow _).inv).mono (by omega)).grow (by omega)

theorem hrate_walsh (h : HRate f (H I) m τ) (e : Fintype.card I = n) : HRate f (walsh n) m τ := by
  have v := h.reindex (Fintype.equivFinOfCardEq e |>.arrowCongr (Equiv.refl (ZMod 2)))
    (Fintype.equivFinOfCardEq e |>.arrowCongr (Equiv.refl (ZMod 2)))
  rw [relabel,mask_reindex] at v
  apply (v.reindex (maskEquiv n) (maskEquiv n)).of_eq
  ext
  simp [Matrix.reindex_apply]

theorem hrate_mult (h : HRate f (mult I) m τ) (e : 2*Fintype.card I = n) :
    HRate f (walsh n) m (τ+Fintype.card I) := by
  have v : HRate f (crossed I) m (τ+Fintype.card I) := by
    rw [cross_mul]
    exact (((((hcharge_twist _ _).mul h).mul (hcharge_twist _ _)).smul
      (Weak.two_pow _)).mono (by omega)).grow (by omega)
  apply hrate_walsh (I:=I ⊕ I) _ (by rw [Fintype.card_sum];omega)
  apply (v.reindex (join I) (switch I)).of_eq
  ext
  simp [crossed,Matrix.reindex_apply]

theorem happend (a : HRate f (walsh m) p τ) (b : HRate f (walsh n) d σ) :
    HRate f (walsh (m+n)) (p+d) (τ+σ) := by
  have v := (hrate a (Fintype.card_fin m)).kron (hrate b (Fintype.card_fin n))
  rw [←separate] at v
  apply hrate_walsh (I:=Fin m ⊕ Fin n) _ (by simp)
  let e := Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) (ZMod 2)
  apply (v.reindex e.symm e.symm).of_eq
  ext
  simp [e,Matrix.reindex_apply]

theorem hodd (a : HRate f (walsh (2*m)) p τ) (e : n % 2 < 2 := Nat.mod_lt _ (by decide))
    (h : n/2=m) : HRate f (walsh n) (p+2) τ := by
  have small : HRate f (walsh (n%2)) 2 0 := by
    apply (HCircuit.dense (HBound.walsh _)).rate
    rw [Fintype.card_finset,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide : 0<2)
      (show n%2 ≤ 1 from by omega)).trans (by decide))
  rw [show n = 2*m+n%2 from by omega]
  exact happend a small

theorem hsplit_rate (h : HRate f (walsh n) p τ) (e : Fintype.card I + 2*Fintype.card J = n) :
    HRate f (H I ⊗ₖ (H J ⊗ₖ H J)) p τ := by
  have v := hrate (I:=I ⊕ J ⊕ J) h (by simp only [Fintype.card_sum];omega)
  let s := Equiv.sumArrowEquivProdArrow I (J ⊕ J) (ZMod 2)
  let t := (Equiv.refl (Bits I)).prodCongr (Equiv.sumArrowEquivProdArrow J J (ZMod 2))
  have b := v.reindex s s
  unfold s at b
  rw [separate] at b
  rw [←separate J J]
  apply (b.reindex t t).of_eq
  ext x y
  rfl

theorem hsplit_chirp (h : HRate f (walsh n) p τ) (e : Fintype.card I + 2*Fintype.card J = n) :
    HRate f ((1 : Sq (Bits I)) ⊗ₖ mult J) (p+p) (τ+n+τ) := by
  let S := (spec I).pair (twin J)
  have u : HRate f S.U p τ := hsplit_rate h e
  have v : HRate f S.V p (τ+n) := by
    simp only [S,Spectrum.pair,twin,spec,Matrix.smul_kronecker,Matrix.kronecker_smul]
    exact ((((hsplit_rate h e).smul (Weak.two_pow _).inv).smul (Weak.two_pow _).inv).smul
      (Weak.two_pow _).inv).grow (by omega)
  have eq := (spec I).pair_mul (twin J) (fun _ => 1) (fun x => H J x.1 x.2)
  simp only [one_mul,Spectrum.scalar_one] at eq
  unfold mult
  rw [←eq]
  exact ((v.mul (HRate.diagonal f (fun x => hH (τ:=0) x.2.1 x.2.2))).mul u).mono (by omega)

theorem hsmaller_even (h : HRate f (walsh n) p τ) (hm : 2*m ≤ n)
    (le : 2^n ≤ Fintype.card J) :
    HRate (f.prod (Flag.flat J)) (walsh (2*m)) (4*p) (τ+n+τ+n) := by
  have v := hsplit_chirp (I:=Fin (n-2*m)) (J:=Fin m) h
    (by simp only [Fintype.card_fin];omega)
  apply HRate.grow (hrate_mult (I:=Fin m) (τ:=τ+n+τ) _ (by simp)) (by rw [Fintype.card_fin]; omega)
  apply (v.pad (J:=J) (by rw [card]; positivity) (by
    rw [card,Fintype.card_fin]
    exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)) le)).fold.mono
  omega

theorem hsmaller (h : HRate f (walsh n) p τ) (hm : m ≤ n)
    (le : 2^n ≤ Fintype.card J) :
    HRate (f.prod (Flag.flat J)) (walsh m) (4*p+2) (τ+n+τ+n) :=
  hodd (hsmaller_even h (show 2*(m/2) ≤ n from by omega) le) (by omega) rfl
end Walsh
end
end Sharp

-- Sharp.HBatch
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {I J : Type} {n m l : ℕ}

variable {τ σ : ℕ}
open Marker
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {f : Flag I}
    {p z H t q b a e u v s : ℕ}

def HBatch (m p z H τ : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (f : Flag I),
    0 < Fintype.card I ∧ Fintype.card I ≤ 2^z ∧ f.len ≤ H ∧ HRate f (walsh m) p τ

namespace HBatch

theorem mono (h : HBatch m p z H τ) (rate : p ≤ q) (card : z ≤ t) (len : H ≤ u) :
    HBatch m q t u τ := by
  obtain ⟨I,fi,di,f,i,w,l,r⟩ := h
  exact ⟨I,fi,di,f,i,w.trans (Nat.pow_le_pow_right (by decide) card),l.trans len,r.mono rate⟩

theorem grow (h : HBatch m p z H τ) (e : τ ≤ σ) : HBatch m p z H σ := by
  obtain ⟨I,fi,di,f,i,w,l,r⟩ := h
  exact ⟨I,fi,di,f,i,w,l,r.grow e⟩

theorem exact_rate (h : HRate f (walsh m) p τ) (pi : 0 < Fintype.card I) (fl : f.len ≤ 1) :
    HRate (Flag.flat I) (walsh m) p τ := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp pi
  have l : f.len = 1 := by have := f.lt i; omega
  obtain ⟨M,s,g⟩ := h
  have he := Taylor.error s
  rw [l,pow_one,sub_eq_zero] at he
  exact HFlagged.flat_iff.mpr (he.symm ▸ g : HCircuit ((1:Sq I) ⊗ₖ walsh m) _ τ)

theorem flat (h : HBatch m p z 1 τ) (fit : 2^z ≤ Fintype.card J) :
    HRate (Flag.flat J) (walsh m) (2*p) τ := by
  obtain ⟨I,fi,di,f,i,w,l,r⟩ := h
  exact (exact_rate r i l).pad_flat i (w.trans fit)

theorem of_exact (h : HCircuit (walsh m) (2^m*p) τ) (pos : 1 ≤ H) : HBatch m p z H τ := by
  refine ⟨Unit,inferInstance,inferInstance,Flag.flat Unit,Fintype.card_pos,?_,pos,h.rate _ ?_⟩
  · rw [Fintype.card_unit]; exact Nat.one_le_pow _ _ (by decide)
  · simp

theorem dense (h : 2^m ≤ p) (pos : 1 ≤ H) : HBatch m p z H τ := by
  apply of_exact _ pos
  apply (HCircuit.dense (HBound.walsh _)).mono
  rw [Fintype.card_finset,Fintype.card_fin]
  exact Nat.mul_le_mul_left _ h

theorem combine (a : HBatch m p z 1 τ) (b : HBatch n q t 1 σ)
    (fa : z ≤ n) (fb : t ≤ m) :
    HCircuit (walsh (m+n)) (2^(m+n)*(2*p+2*q)) (τ+σ) := by
  let e := Equiv.prodComm (Walsh.Bits (Fin n)) (Walsh.Bits (Fin m))
  have L : HRate (Flag.flat Unit) (Walsh.H (Fin m) ⊗ₖ (1:Sq (Walsh.Bits (Fin n)))) (2*p) τ := by
    have w := HRate.flat_iff.mp (Walsh.hrate (a.flat (J:=Walsh.Bits (Fin n))
      (by rw [Walsh.card,Fintype.card_fin];exact Nat.pow_le_pow_right (by decide) fa))
      (Fintype.card_fin m))
    apply (w.reindex e e).of_eq
    ext
    exact mul_comm _ _
  have R := HRate.flat_iff.mp (Walsh.hrate (b.flat (J:=Walsh.Bits (Fin m))
    (by rw [Walsh.card,Fintype.card_fin];exact Nat.pow_le_pow_right (by decide) fb))
    (Fintype.card_fin n))
  have v := L.mul R
  rw [←Matrix.mul_kronecker_mul,mul_one,one_mul,←Walsh.separate] at v
  let d := Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) (ZMod 2)
  have w : HRate (Flag.flat Unit) (Walsh.H (Fin m ⊕ Fin n)) (2*p+2*q) (τ+σ) := by
    apply (v.reindex d.symm d.symm).of_eq
    ext
    simp [d,Matrix.reindex_apply]
  have paid := HRate.asUnit.mp (Walsh.hrate_walsh (n:=m+n) w (by simp))
  simpa using paid
end HBatch
end
end Sharp
