import Submission.Sharp.CPairRates
import Submission.Sharp.CTaylorFlag

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 1024

-- Sharp.CJoin
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
open scoped Kronecker
variable {X I J : Type} {n l : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {τ : ℕ}
variable {ζ : ℂ}
variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] {e k a b d h : ℕ}

variable [Fintype J] [DecidableEq J] {f : Flag I} {g : Flag J} {A : Sq X}

def Flag.join (f : Flag I) (g : Flag J) : Flag (I × J) where
  U := (f.prod g).U
  V := (f.prod g).V
  uv := (f.prod g).uv
  vu := (f.prod g).vu
  rank p := f.rank p.1 + g.rank p.2
  len := f.len+g.len
  lt _ := Nat.add_lt_add (f.lt _) (g.lt _)
omit [DecidableEq X] in
theorem CRate.joinRight (f : Flag I) (h : CRate ζ g A n τ) :
    CRate ζ (f.join g) A n τ := by
  obtain ⟨M,hm,p⟩ := h.proof
  let N := (1 : Sq I) ⊗ₖ M
  refine ⟨unnest N,?_,?_⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩ le
    change f.rank i + g.rank j ≤ f.rank k + g.rank l at le
    change (f.prod g).change (unnest N) (i,j) (k,l) = _
    rw [Flag.change_prod,Flag.change_copy]
    by_cases e : i=k
    · subst k
      simp [hm j l (by omega)]
    · simp [e,Flag.change,block]
  · apply ((p.copies I).submatrix _ _ (Equiv.prodAssoc _ _ _).injective).mono
    rw [Fintype.card_prod]
    exact le_of_eq (by ring)

def swapBatch (I J X : Type) : (I × J) × X ≃ (J × I) × X :=
  (Equiv.prodComm I J).prodCongr (Equiv.refl X)
omit [Fintype X] [DecidableEq X] in
theorem Flag.join_reverse (M : Sq ((J × I) × X)) (i k : I) (j l : J) :
    (f.join g).change (M.submatrix (swapBatch I J X) (swapBatch I J X)) (i,j) (k,l) =
      (g.join f).change M (j,i) (l,k) := by
  ext x y
  simp only [Flag.change_apply,Flag.join,Flag.prod,Matrix.kronecker_apply,
    Fintype.sum_prod_type,Matrix.submatrix_apply,swapBatch,Equiv.prodCongr_apply,
    Prod.map,Prod.swap,Equiv.prodComm_apply,Equiv.refl_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring
omit [DecidableEq X] in
theorem CRate.joinSwap (h : CRate ζ (g.join f) A n τ) :
    CRate ζ (f.join g) A n τ := by
  obtain ⟨M,hm,p⟩ := h.proof
  let d := swapBatch I J X
  refine ⟨M.submatrix d d,?_,?_⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩ le
    have u : (g.join f).rank (j,i) ≤ (g.join f).rank (l,k) := by
      simp only [Flag.join] at le ⊢;omega
    rw [Flag.join_reverse,hm _ _ u]
    simp [and_comm]
  · apply (p.submatrix d d d.injective).mono
    rw [Fintype.card_prod,Fintype.card_prod,mul_comm (Fintype.card J)]
omit [DecidableEq X] in
theorem CRate.joinLeft (h : CRate ζ f A n τ) (g : Flag J) :
    CRate ζ (f.join g) A n τ := (h.joinRight g).joinSwap
end
end Sharp.Abel

-- Sharp.CBatch
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
open scoped Kronecker
variable {X Y I J : Type} {n l : ℕ}

variable {τ σ : ℕ}
variable {ζ : ℂ}
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I]
    {t e k a h : ℕ}

variable [Fintype J] [DecidableEq J] {f : Flag I} {g : Flag J} {A : Sq X} {B : Sq Y}
    {p z H q u : ℕ}

def CBatch (ζ : ℂ) {X : Type} [Fintype X] (A : Sq X) (p z H τ : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (f : Flag I),
    0 < Fintype.card I ∧ Fintype.card I ≤ 2^z ∧ f.len ≤ H ∧ CRate ζ f A p τ

namespace CBatch
omit [DecidableEq X] in
theorem mono (h : CBatch ζ A p z H τ) (rate : p ≤ q) (card : z ≤ t) (len : H ≤ u) :
    CBatch ζ A q t u τ := by
  obtain ⟨I,fi,di,f,i,w,l,r⟩ := h
  exact ⟨I,fi,di,f,i,w.trans (Nat.pow_le_pow_right (by decide) card),l.trans len,r.mono rate⟩
omit [DecidableEq X] in
theorem grow (h : CBatch ζ A p z H τ) (e : τ ≤ σ) : CBatch ζ A p z H σ := by
  obtain ⟨I,fi,di,f,i,w,l,r⟩ := h
  exact ⟨I,fi,di,f,i,w,l,r.grow e⟩

theorem exact_rate (h : CRate ζ f A p τ) (pi : 0 < Fintype.card I) (fl : f.len ≤ 1) :
    CRate ζ (Flag.flat I) A p τ := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp pi
  have l : f.len = 1 := by have := f.lt i; omega
  obtain ⟨M,s,g⟩ := h.proof
  have he := Taylor.error s
  rw [l,pow_one,sub_eq_zero] at he
  exact CFlagged.flat_iff.mpr (g.of_eq he.symm)

theorem flat (h : CBatch ζ A p z 1 τ) (fit : 2^z ≤ Fintype.card J) :
    CRate ζ (Flag.flat J) A (2*p) τ := by
  obtain ⟨I,fi,di,f,i,w,l,r⟩ := h
  exact (exact_rate r i l).pad_flat i (w.trans fit)
omit [DecidableEq X] in
theorem fold (h : CBatch ζ ((1 : Sq I) ⊗ₖ A) p z H τ)
    (pi : 0 < Fintype.card I) (le : Fintype.card I ≤ 2^u) :
    CBatch ζ A p (z+u) H τ := by
  obtain ⟨J,fj,dj,g,i,w,l,r⟩ := h
  refine ⟨J × I,_,_,_,?_,?_,?_,r.fold⟩
  · rw [Fintype.card_prod]; exact Nat.mul_pos i pi
  · rw [Fintype.card_prod,pow_add]; exact Nat.mul_le_mul w le
  · change g.len*1 ≤ _
    simpa using l

theorem plain_right (h : CBatch ζ A p z H τ) (v : Plain ζ B q σ) :
    CBatch ζ (A ⊗ₖ B) (p+q) z H (τ+σ) := by
  obtain ⟨I,fi,di,f,i,w,l,r⟩ := h
  exact ⟨I,fi,di,f,i,w,l,r.kron ((CRate.asUnit.mp v).rate f le_rfl)⟩

theorem combine (h : CBatch ζ A p z 1 τ) (v : CBatch ζ B q u 1 σ)
    (ha : 2^z ≤ Fintype.card Y) (hb : 2^u ≤ Fintype.card X) :
    Plain ζ (A ⊗ₖ B) (2*p+2*q) (τ+σ) :=
  (h.flat ha).both (v.flat hb)
omit [DecidableEq X] in
theorem price (h : CPrice ζ A p a τ) (ha : a ≤ 2^z) (hb : a ≤ H) : CBatch ζ A p z H τ := by
  obtain ⟨I,fi,di,f,n,i,w,l,r,g⟩ := h
  exact ⟨I,fi,di,f,i,w.trans ha,l.trans hb,r.rate g⟩
end CBatch

namespace Product
variable {M : ℕ} {v : Profile M}

abbrev Bill {M : ℕ} (v : Profile M) (p z H τ : ℕ) :=
    CBatch (OAI.PowerSaving.knot (order M)) (tone v).matrix p z H τ
omit [DecidableEq X] [DecidableEq Y] in
theorem Rep.batch (h : Rep A v) (k : Rep B v) (c : CBatch ζ A p z H τ) :
    CBatch ζ B p z H τ := by
  obtain ⟨I,fi,di,f,i,w,l,r⟩ := c
  exact ⟨I,fi,di,f,i,w,l,h.transport k r⟩
end Product
end
end Sharp.Abel
