import Submission.Sharp.HRate
import Submission.Sharp.HSharedFormula

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

-- Sharp.HPaid
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X Y I : Type} {n m : ℕ}
variable {τ σ : ℕ}

set_option synthInstance.maxSize 1024
open Marker
variable [Fintype I] [DecidableEq I] [Fintype X] {f : Flag I} {A B R : Sq X} [Fintype Y] {p : ℕ}

def HPaid (f : Flag I) (R A : Sq X) (p τ : ℕ) : Prop :=
  ∃ M, f.Spec M A ∧ HCircuit M (Fintype.card I * Fintype.card X * p) τ ∧
       Commute M ((1 : Sq I) ⊗ₖ R)

namespace HPaid

theorem mono (h : HPaid f R A n τ) (u : n ≤ m) : HPaid f R A m τ := by
  obtain ⟨M,s,c,e⟩ := h
  exact ⟨M,s,c.mono (Nat.mul_le_mul_left _ u),e⟩

theorem grow (h : HPaid f R A n τ) (le : τ ≤ σ) : HPaid f R A n σ := by
  obtain ⟨M,s,c,e⟩ := h
  exact ⟨M,s,c.grow le,e⟩

theorem mul (h : HPaid f R A n τ) (k : HPaid f R B m σ) : HPaid f R (A*B) (n+m) (τ+σ) := by
  obtain ⟨M,s,c,e⟩ := h
  obtain ⟨N,t,d,g⟩ := k
  exact ⟨_,s.mul t,by rw [mul_add]; exact c.mul d,e.mul_left g⟩

theorem add (h : HPaid f R A n τ) (k : HPaid f R B m σ) : HPaid f R (A+B) (n+m+1) (τ+σ) := by
  obtain ⟨M,s,c,e⟩ := h
  obtain ⟨N,t,d,g⟩ := k
  refine ⟨_,s.add t,(c.add d).mono ?_,e.add_left g⟩
  rw [Fintype.card_prod,mul_add,mul_add,mul_one]

theorem smul (h : HPaid f R A n τ) {r : ℚ} (w : Weak σ r) : HPaid f R (r • A) n (τ+σ) := by
  obtain ⟨M,s,c,e⟩ := h
  exact ⟨_,s.smul r,c.smul w,e.smul_left r⟩

theorem sub (h : HPaid f R A n τ) (k : HPaid f R B m σ) : HPaid f R (A-B) (n+m+1) (τ+σ) := by
  simpa only [neg_one_smul,sub_eq_add_neg,Nat.add_zero] using h.add (k.smul (Weak.one (t:=0)).neg)

theorem exact [DecidableEq X] (f : Flag I) (h : HCircuit A (Fintype.card X*n) τ) (e : Commute A R) :
    HPaid f R A n τ :=
  ⟨_,.copy f _,by rw [mul_assoc]; exact h.copies I,Shared.kron_comm (.refl _) e⟩

theorem reindex (h : HPaid f R A n τ) (e : X ≃ Y) :
    HPaid f (Matrix.reindex e e R) (Matrix.reindex e e A) n τ := by
  obtain ⟨M,s,c,u⟩ := h
  let α := (Equiv.refl I).prodCongr e
  have z : (1:Sq I) ⊗ₖ (Matrix.reindex e e R) =
      Matrix.reindex α α ((1:Sq I) ⊗ₖ R) := rfl
  refine ⟨Matrix.reindex α α M,s.submatrix e.symm e.symm,?_,?_⟩
  · rw [←Fintype.card_congr e]
    exact c.reindex α α
  · rw [z]
    change _*_=_*_
    rw [Matrix.reindex_apply,Matrix.reindex_apply,Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv,u.eq]
end HPaid
end
end Sharp

-- Sharp.HPaidCopies
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X Y I J : Type} {n m : ℕ}
variable {τ : ℕ}

set_option synthInstance.maxSize 1024
open Marker
variable [Fintype I] [DecidableEq I] [Fintype X] {f : Flag I} {A B R : Sq X}
  [Fintype J] [DecidableEq J] [Fintype Y] {a p : ℕ}
variable {K : Type} [Fintype K] [DecidableEq K]

namespace HPaid

theorem restrict {A : Sq J}
    (h : HPaid f ((1:Sq J) ⊗ₖ R) (A ⊗ₖ B) n τ)
    (r c : K → J) (hc : Function.Injective c)
    (eq : A.submatrix r c = (1 : Sq K))
    (size : Fintype.card J ≤ m * Fintype.card K) :
    HPaid f ((1:Sq K) ⊗ₖ R) ((1:Sq K) ⊗ₖ B) (m*n) τ := by
  obtain ⟨M,s,p,u⟩ := h
  let row := Prod.map r (id : X → X)
  let col := Prod.map c (id : X → X)
  have e : (A ⊗ₖ B).submatrix row col = (1:Sq K) ⊗ₖ B := by rw [←eq];rfl
  have g := s.submatrix row col
  rw [e] at g
  refine ⟨_,g,?_,?_⟩
  · apply (p.submatrix _ _ (Function.injective_id.prodMap (hc.prodMap Function.injective_id))).mono
    rw [Fintype.card_prod,Fintype.card_prod]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ size))).trans
      (le_of_eq (by ring))
  · rw [Paid.commute_three] at u ⊢
    intro i j a b x y
    exact u i j (r a) (c b) x y

theorem aux [DecidableEq Y] (h : HRate f A n τ) (R : Sq Y) [DecidableEq X] :
    HPaid f ((1 : Sq X) ⊗ₖ R) (A ⊗ₖ (1 : Sq Y)) n τ := by
  obtain ⟨M,s,p⟩ := h.proof
  let e := Equiv.prodAssoc I X Y
  refine ⟨Matrix.reindex e e (M ⊗ₖ (1 : Sq Y)),?_,?_,?_⟩
  · intro i j le
    ext ⟨x,y⟩ ⟨z,w⟩
    have a := congrArg (fun N : Sq X => N x z) (s i j le)
    by_cases yw : y = w
    · subst w
      by_cases ij : i = j <;>
        simpa [Flag.change_apply, Matrix.reindex_apply, e, Matrix.one_apply, ij] using a
    · by_cases ij : i = j <;>
        simp [Flag.change_apply, Matrix.reindex_apply, e, Matrix.one_apply, ij, yw]
  · apply ((p.copyRight Y).reindex e e).mono
    rw [Fintype.card_prod]
    exact le_of_eq (by ring)
  · rw [Paid.commute_three]
    intro i j a b x y
    simp [Matrix.reindex_apply,e,Matrix.one_apply,ite_mul,mul_ite,mul_comm]
end HPaid
end
end Sharp

-- Sharp.HSharedExtract
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X Y I J : Type} {n : ℕ}

set_option synthInstance.maxSize 1024
variable {τ : ℕ}

namespace Shared
open Marker Digit Cell Majority Walsh Binary
variable {C : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] {q h b : ℕ}

variable {S : Spectrum X} {Z₀ : X → Sq C}
variable {T : Type} [Fintype T] [DecidableEq T]
open Roster
variable (a : Request J S C b Z₀) (f : Family I (2*q))
    {g : Flag T}

omit [DecidableEq C] in
theorem hrate_out {n : ℕ} (h : HRate g (goal a f Y) n τ) :
    HRate g (tag (Sample f Y b) (a.target q)) (10000*n) τ := by
  have v := h.reindex (arrange C I Y q b X) (arrange C I Y q b X)
  rw [restore_goal] at v
  let r := Prod.map (port f Y b f.dst) (id : C × X → C × X)
  let c := Prod.map (port f Y b f.src) (id : C × X → C × X)
  have eq : (mark f Y b ⊗ₖ a.target q).submatrix r c = tag (Sample f Y b) (a.target q) := by
    rw [tag,←mark_eq]
    rfl
  apply ((v.proof.submatrix r c ((port f Y b f.src).injective.prodMap
    Function.injective_id)).of_eq eq).rate
  have u := Nat.mul_le_mul_right n (Nat.mul_le_mul_left (Fintype.card T)
    (Nat.mul_le_mul_right (Fintype.card (C × X)) (sample_cover (Y:=Y) (b:=b) f)))
  simp only [Fintype.card_prod] at u ⊢
  exact u.trans (le_of_eq (by ring))
omit [DecidableEq C] in
theorem hpaid_out (h : HPaid g (reference q b I Y S Z₀) (goal a f Y) n τ) :
    HPaid g (tag (Sample f Y b) (S.lift Z₀)) (tag (Sample f Y b) (a.target q)) (10000*n) τ := by
  have v := h.reindex (arrange C I Y q b X)
  rw [restore_goal,restore_ref] at v
  exact v.restrict (port f Y b f.dst) (port f Y b f.src) (port f Y b f.src).injective
    (mark_eq f) (sample_cover f)
omit [DecidableEq C] in
theorem hprice_out [Nonempty Y] {r : ℕ} (h : Cluster.HPrice (goal a f Y) n r τ) :
    Cluster.HPrice (a.target q) (10000*n) (r*Fintype.card (Sample f Y b)) τ := by
  have v := h.reindex (arrange C I Y q b X) (arrange C I Y q b X)
  rw [restore_goal] at v
  let row := Prod.map (port f Y b f.dst) (id : C × X → C × X)
  let col := Prod.map (port f Y b f.src) (id : C × X → C × X)
  have eq : (mark f Y b ⊗ₖ a.target q).submatrix row col =
      (1 : Sq (Sample f Y b)) ⊗ₖ (a.target q) := by
    rw [←mark_eq]
    rfl
  exact v.extract row col ((port f Y b f.src).injective.prodMap Function.injective_id)
    eq (sample_pos f) (by rw [Fintype.card_prod]; exact Nat.mul_le_mul_right _ (sample_cover f))
end Shared
end
end Sharp

-- Sharp.HFormulaPrice
namespace Sharp
open Finset
noncomputable section

variable {X I : Type} {n : ℕ}
variable {τ σ : ℕ}

set_option synthInstance.maxSize 1024
open Marker
variable [Fintype I] [DecidableEq I] [Fintype X] {f : Flag I} {A R : Sq X} {a p : ℕ}

namespace Shared.HFormula
open Cluster
variable {ok : Sq X → Prop}

theorem price (h : HFormula ok A n τ) (hp : 1 ≤ p) (ha : 1 ≤ a)
    (law : ∀ M, ok M → HPrice M p a σ) : HPrice A (n*p) (a^n) (n*σ+τ) := by
  induction h with
  | leaf e => simpa using law _ e
  | scale w _ ih => rw [← Nat.add_assoc]; exact ih.smul w
  | mul _ _ u v => simp only [add_mul,pow_add]; rw [add_add_add_comm]; exact u.mul v
  | add _ _ u v =>
    simp only [add_mul,one_mul,pow_succ,pow_add]
    exact ((u.add v).mono (by omega) (Nat.le_mul_of_pos_right _ ha)).grow (by omega)
  | sub _ _ u v =>
    simp only [add_mul,one_mul,pow_succ,pow_add]
    exact ((u.sub v).mono (by omega) (Nat.le_mul_of_pos_right _ ha)).grow (by omega)
  | mono _ le ih => exact (ih.mono (Nat.mul_le_mul_right _ le) (Nat.pow_le_pow_right ha le)).grow (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _)
  | grow _ le ih => exact ih.grow (Nat.add_le_add_left le _)

theorem rate (h : HFormula ok A n τ) (hp : 1 ≤ p)
    (law : ∀ M, ok M → HRate f M p σ) : HRate f A (n*p) (n*σ+τ) := by
  induction h with
  | leaf e => simpa using law _ e
  | scale w _ ih => rw [← Nat.add_assoc]; exact ih.smul w
  | mul _ _ u v => simp only [add_mul]; rw [add_add_add_comm]; exact u.mul v
  | add _ _ u v =>
    simp only [add_mul,one_mul]
    exact ((u.add v).mono (by omega)).grow (by omega)
  | sub _ _ u v =>
    simp only [add_mul,one_mul]
    exact ((u.sub v).mono (by omega)).grow (by omega)
  | mono _ le ih => exact (ih.mono (Nat.mul_le_mul_right _ le)).grow (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _)
  | grow _ le ih => exact ih.grow (Nat.add_le_add_left le _)

theorem paid (h : HFormula ok A n τ) (hp : 1 ≤ p)
    (law : ∀ M, ok M → HPaid f R M p σ) : HPaid f R A (n*p) (n*σ+τ) := by
  induction h with
  | leaf e => simpa using law _ e
  | scale w _ ih => rw [← Nat.add_assoc]; exact ih.smul w
  | mul _ _ u v => simp only [add_mul]; rw [add_add_add_comm]; exact u.mul v
  | add _ _ u v =>
    simp only [add_mul,one_mul]
    exact ((u.add v).mono (by omega)).grow (by omega)
  | sub _ _ u v =>
    simp only [add_mul,one_mul]
    exact ((u.sub v).mono (by omega)).grow (by omega)
  | mono _ le ih => exact (ih.mono (Nat.mul_le_mul_right _ le)).grow (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _)
  | grow _ le ih => exact ih.grow (Nat.add_le_add_left le _)
end Shared.HFormula
end
end Sharp

-- Sharp.HRatePad
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X I J : Type} {n m : ℕ}
variable {τ : ℕ}

variable {K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype X] {A : Matrix X X ℚ} {f : Flag K}

namespace HRate

theorem trim (h : HRate f ((1:Matrix I I ℚ) ⊗ₖ A) n τ) (e : J ↪ I)
    (le : Fintype.card I ≤ m*Fintype.card J) :
    HRate f ((1:Matrix J J ℚ) ⊗ₖ A) (m*n) τ := by
  let r := Prod.map e (id : X → X)
  have eq : ((1:Matrix I I ℚ) ⊗ₖ A).submatrix r r = (1:Matrix J J ℚ) ⊗ₖ A := by
    ext ⟨i,x⟩ ⟨j,y⟩
    simp [Matrix.one_apply,r]
  apply ((h.proof.submatrix r r (e.injective.prodMap Function.injective_id)).of_eq eq).rate
  have u := Nat.mul_le_mul_right n (Nat.mul_le_mul_left (Fintype.card K)
    (Nat.mul_le_mul_right (Fintype.card X) le))
  simp only [Fintype.card_prod]
  exact u.trans (le_of_eq (by ring))

theorem multiple (h : HRate f ((1:Matrix I I ℚ) ⊗ₖ A) n τ) (J : Type)
    [Fintype J] [DecidableEq J] :
    HRate f ((1:Matrix (J × I) (J × I) ℚ) ⊗ₖ A) n τ := by
  let e := (Equiv.prodAssoc J I X).symm
  apply ((h.copies J).reindex e e).of_eq
  ext ⟨⟨j,i⟩,x⟩ ⟨⟨j',i'⟩,y⟩
  by_cases u : j=j' <;> by_cases v : i=i' <;>
    simp [e,Matrix.reindex_apply,u,v]

theorem rounds {a b : ℕ} (pa : 0<a) (le : a≤b) :
    b ≤ (b/a+1)*a ∧ (b/a+1)*a ≤ 2*b := by
  have small := Nat.div_mul_le_self b a
  have exactsum := Nat.mod_add_div b a
  rw [mul_comm a] at exactsum
  have lt := Nat.mod_lt b pa
  rw [add_mul,one_mul]
  omega

theorem pad (h : HRate f ((1:Matrix I I ℚ) ⊗ₖ A) n τ)
    (pi : 0 < Fintype.card I) (le : Fintype.card I ≤ Fintype.card J) :
    HRate f ((1:Matrix J J ℚ) ⊗ₖ A) (2*n) τ := by
  let R := Fin (Fintype.card J / Fintype.card I + 1)
  have u : Fintype.card J ≤ Fintype.card (R × I) ∧ Fintype.card (R × I) ≤ 2*Fintype.card J := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact rounds pi le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le u.1
  exact (h.multiple R).trim e u.2

theorem asUnit : HRate (Flag.flat Unit) A n τ ↔ HCircuit A (Fintype.card X*n) τ := by
  constructor
  · intro h
    have g := HFlagged.flat_iff.mp h.proof
    simp only [Fintype.card_unit,one_mul] at g
    apply (g.submatrix (Prod.mk ()) (Prod.mk ()) (fun i j e => Prod.mk.inj e |>.2)).of_eq
    ext i j
    simp
  · exact fun h => h.rate _ le_rfl

theorem flat_iff : HRate (Flag.flat I) A n τ ↔
    HRate (Flag.flat Unit) ((1:Matrix I I ℚ) ⊗ₖ A) n τ := by
  rw [asUnit,Fintype.card_prod,HRate,HFlagged.flat_iff]

theorem pad_flat (h : HRate (Flag.flat I) A n τ)
    (pi : 0 < Fintype.card I) (le : Fintype.card I ≤ Fintype.card J) :
    HRate (Flag.flat J) A (2*n) τ :=
  flat_iff.mpr ((flat_iff.mp h).pad pi le)
end HRate
end
end Sharp

-- Sharp.HCellRate
namespace Sharp
open Finset
noncomputable section

variable {X Y I J : Type} {n m : ℕ}

set_option synthInstance.maxSize 1024
variable {τ : ℕ}

namespace Walsh
variable [Fintype I] [DecidableEq I]

theorem hrate {K : Type} [Fintype K] [DecidableEq K] {f : Flag K}
    (h : HRate f (walsh n) m τ) (e : Fintype.card I = n) : HRate f (H I) m τ := by
  let u : Fin n ≃ I := (Fintype.equivFinOfCardEq e).symm
  rw [← relabel u,mask_reindex]
  exact (h.reindex _ _).reindex _ _
end Walsh

namespace Cell
open Walsh Binary
variable {b q : ℕ} [Fintype Y] [DecidableEq Y] {u v : Y}
variable [Fintype I] [DecidableEq I]

theorem hcommon_rate [Fintype J] [DecidableEq J] {f : Flag J} (u v : Y)
    (h : HRate f (walsh (Fintype.card I*b)) n τ) :
    HRate f (common u v b I) n τ := by
  have q : HRate f (H (I × Fin b)) n τ := Walsh.hrate h (by simp)
  rw [common_eq]
  exact (q.copyRight _).reindex (splitAll u v b I).symm (splitAll u v b I).symm
end Cell

namespace Shared
open Marker Digit Cell Majority Walsh Binary
variable {C : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] {q h b : ℕ}

variable {S : Spectrum X} {Z₀ : X → Sq C}
variable {T : Type} [Fintype T] [DecidableEq T]

theorem hbasis_rate {f : Flag T} (k : Kind Y)
    (h : HRate f (walsh (Fintype.card I*b)) n τ) :
    HRate f (basis I q b k) n τ := by
  exact (((hcommon_rate (I:=I) k.1 k.2 h).copies (I → Y)).copies (Bits I)).copies _

theorem hchange_rate {f : Flag T} (k : Kind Y)
    (h : HRate f (walsh (Fintype.card I*b)) n τ) :
    HRate f (tag (Tag Y (length q)) (changeOp S C I b k)) n τ := by
  have u := ((hbasis_rate (q:=q) k h).copyRight (C × X)).reindex
    (arrange C I Y q b X).symm (arrange C I Y q b X).symm
  rw [←restore_change (S:=S),reindex_back] at u
  exact u

theorem hchange_paid {f : Flag T} (k : Kind Y)
    (h : HRate f (walsh (Fintype.card I*b)) n τ) :
    HPaid f (reference q b I Y S Z₀) (tag (Tag Y (length q)) (changeOp S C I b k)) n τ := by
  have u := (HPaid.aux (hbasis_rate (q:=q) k h) (S.lift Z₀)).reindex (arrange C I Y q b X).symm
  rw [←restore_change (S:=S),←restore_ref,reindex_back,reindex_back] at u
  exact u
end Shared
end
end Sharp

-- Sharp.HSharedMiddle
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X Y I J : Type} {n : ℕ}

set_option synthInstance.maxSize 1024
variable {τ σ : ℕ}

namespace Shared
open Marker Digit Cell Majority Walsh Binary
variable {C W : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] [Fintype W] [DecidableEq W]
    {q h b : ℕ}

variable {S : Spectrum X} {Z₀ : X → Sq C}
variable {T : Type} [Fintype T] [DecidableEq T]
variable {U : J → Finset I} (p : Packing U Y) {f : Flag T}

omit [DecidableEq W] in
theorem hrunAt (M : J → Sq W) (h : ∀ j, HRate f (M j) n τ) (d : I → Y) :
    HRate f (circuitAt p M d) n τ := by
  classical
  unfold circuitAt
  by_cases act : ∃ j, slice p j d d ≠ 0
  · obtain ⟨j,hj⟩ := act
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · exact (h j).smul (pair_height (p.slice j) (p.slice j) d d)
    · intro i _ ne
      rw [show slice p i d d = 0 from Classical.byContradiction (fun e => ne (unique_slice p e hj)),zero_smul]
  · push Not at act
    simp only [act,zero_smul,sum_const_zero]
    exact ((HRate.zero f).mono (Nat.zero_le _)).grow (Nat.zero_le _)
omit [DecidableEq W] in
theorem hpackedRate (M : J → Sq W) (h : ∀ j, HRate f (M j) n τ) :
    HRate f (∑ j, slice p j ⊗ₖ M j) n τ := by
  have v := HFlagged.bundle (circuitAt p M) _ (fun d => (hrunAt p M h d).proof)
  apply (v.of_eq _).rate
  · rw [sum_const,card_univ,smul_eq_mul,Fintype.card_prod]
    exact le_of_eq (by ring)
  · ext ⟨d,x⟩ ⟨c,y⟩
    by_cases eq : d=c
    · subst c
      simp [circuitAt,Matrix.sum_apply]
    · simp [Matrix.sum_apply,slice_off p _ _ _ eq,eq]

theorem hkron_rate {P : Sq W} {A : Sq X} (u : Sparse P 1) (w : HBound P σ) (h : HRate f A n τ) :
    HRate f (P ⊗ₖ A) n (σ+τ) := by
  have c : HRate f (P ⊗ₖ (1 : Sq X)) 0 σ :=
    ((u.kron Sparse.one).hcheap (w.kron (HBound.one (t:=0)))).rate _ (by simp)
  have r := c.mul (h.copies W)
  rw [←Matrix.mul_kronecker_mul,mul_one,one_mul,zero_add] at r
  exact r

namespace Roster
variable (r : Roster I q) (a : Request J S C b Z₀)
    (z : Packing (r.sites (J:=J)) Y)

theorem hbank_rate {f : Flag T} (w : ∀ u : r.Job J, HBound (r.weight u • a.P u.1) σ) (h : ∀ j, HRate f (a.K q j) n τ) :
    HRate f (S.lift (r.center a z)) n (σ+τ) := by
  let e := repack C (Bits I) (I → Y) (Mem I Y b) X
  have g (u : r.Job J) : HRate f (r.bank a u Y) n (σ+τ) :=
    hkron_rate ((scale_sparse (a.sparse _) _).kron ((flip_sparse _).kron Sparse.one))
      ((w u).kron ((flip_height _).kron (HBound.one (t:=0)))) (h u.1)
  have v := hpackedRate z _ g
  rw [←r.bank_eq a z] at v
  exact (v.reindex e.symm e.symm).of_eq (reindex_back e _)
end Roster
end Shared
end
end Sharp

-- Sharp.HSharedInterpret
namespace Sharp
open Finset
noncomputable section

variable {X Y I J : Type} {n : ℕ}

set_option synthInstance.maxSize 1024
variable {τ : ℕ}

namespace Shared
open Marker Digit Cell Majority Walsh Binary
variable {C : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] {q h b : ℕ}

variable {S : Spectrum X} {Z₀ : X → Sq C}
variable {T : Type} [Fintype T] [DecidableEq T]
open Roster Cluster
variable (a : Request J S C b Z₀) (f : Family I (2*q))
    (p : Packing ((negative f).sites (J:=J)) Y)

def leaf (q b x : ℕ) := length q*(allowance q b x+1)

def quota (q b x τ : ℕ) := (τ+1)*(leaf q b x+1)+allowance q b x+τ

def totalCap (c q b x τ : ℕ) := c*quota q b x τ + c*allowance q b x

theorem quota.left (q b x τ : ℕ) : (τ+1)*(leaf q b x+1) ≤ quota q b x τ := by
  unfold quota; omega
theorem quota.right (q b x τ : ℕ) : allowance q b x+τ ≤ quota q b x τ := by
  unfold quota; omega
theorem quota.extra (q b x τ : ℕ) : τ ≤ quota q b x τ := by unfold quota; omega

theorem hmiddle_rate {g : Flag T} (light : a.Light)
    (h : ∀ j, HRate g (a.K q j) n τ) :
    HRate g (middleOp a f p) n (quota q b (Fintype.card X) τ) :=
  (((negative f).hbank_rate a p (Roster.weight_bound f a light) h).copies _).grow (quota.right ..)
variable (pq : 1 ≤ q) (few : Fintype.card J ≤ 2^q) (size : Fintype.card Y = 2^32)
    (card : Fintype.card I = 4*q^2) (light : a.Light)

include p pq few size card light

theorem hbatch_rate {g : Flag T} (pn : 1 ≤ n)
    (sparse : ∀ M : Sq (Full C I Y q b X), Sparse M (length q) →
      HBound M (leaf q b (Fintype.card X)) → HRate g M n (quota q b (Fintype.card X) τ))
    (cell : HRate g (walsh (Fintype.card I*b)) n τ)
    (privateK : ∀ j, HRate g (a.K q j) n τ) :
    HRate g (goal a f Y) (parts Y * n) (totalCap (parts Y) q b (Fintype.card X) τ) := by
  have F := hformula a f p pq few size card light
    (ok:=fun M => HRate g M n (quota q b (Fintype.card X) τ))
    (fun M h w _ => sparse M h w) (fun k => (hchange_rate k cell).grow (quota.extra ..))
    (hmiddle_rate a f p light privateK)
  exact F.rate pn fun _ e => e

theorem hbatch_paid {g : Flag T} (pn : 1 ≤ n)
    (sparse : length q ≤ n) (cell : HRate g (walsh (Fintype.card I*b)) n τ)
    (privateK : ∀ j, HRate (Flag.flat Unit) (a.K q j) n τ) :
    HPaid g (reference q b I Y S Z₀) (goal a f Y) (parts Y * n)
      (totalCap (parts Y) q b (Fintype.card X) τ) := by
  classical
  let ok := fun M => HPaid g (reference q b I Y S Z₀) M n (quota q b (Fintype.card X) τ)
  have le : leaf q b (Fintype.card X) ≤ quota q b (Fintype.card X) τ :=
    (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos τ)).trans (quota.left ..))
  have sp : HSparseLaw ok (refOp S Z₀ I Y b) (length q) (allowance q b (Fintype.card X)) :=
    fun _ h w e => HPaid.exact g (((h.mono sparse).happlies w).grow le) e
  have mid : ok (middleOp a f p) :=
    HPaid.exact g (HRate.asUnit.mp (hmiddle_rate a f p light privateK)) (middle_comm a f p)
  have F := hformula a f p pq few size card light sp (fun k =>
    (hchange_paid k cell).grow (quota.extra ..)) mid
  exact F.paid pn fun _ e => e

theorem hbatch_price {r : ℕ} (pn : 1 ≤ n) (pr : 1 ≤ r)
    (sparse : ∀ M : Sq (Full C I Y q b X), Sparse M (length q) →
      HBound M (leaf q b (Fintype.card X)) → HPrice M n r (quota q b (Fintype.card X) τ))
    (cell : HRate (Flag.flat Unit) (walsh (Fintype.card I*b)) n τ)
    (privateK : ∀ j, HRate (Flag.flat Unit) (a.K q j) n τ) :
    HPrice (goal a f Y) (parts Y * n) (r^(parts Y)) (totalCap (parts Y) q b (Fintype.card X) τ) := by
  classical
  have exactCall : ∀ M : Sq (Full C I Y q b X),
      HRate (Flag.flat Unit) M n (quota q b (Fintype.card X) τ) →
      HPrice M n r (quota q b (Fintype.card X) τ) :=
    fun _ h => ((HRate.asUnit.mp h).price le_rfl).mono le_rfl pr
  have F := hformula a f p pq few size card light
    (ok:=fun M => HPrice M n r (quota q b (Fintype.card X) τ))
    (fun M h w _ => sparse M h w) (fun k => exactCall _ ((hchange_rate k cell).grow (quota.extra ..)))
    (exactCall _ (hmiddle_rate a f p light privateK))
  exact F.price pn pr fun _ e => e
end Shared
end
end Sharp

-- Sharp.HSharedSupply
namespace Sharp
open Finset
noncomputable section

variable {X Y J : Type} {n : ℕ}

set_option synthInstance.maxSize 1024
variable {τ σ : ℕ}

def Cluster.HSparseHyp (t u s a τ : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (A : Matrix X X ℚ),
    Fintype.card X ≤ u → Sparse A t →
    ∀ σ, HBound A σ → Cluster.HPrice A s a ((τ+1)*(σ+1))

namespace Shared
open Marker Digit Cell Majority Walsh Binary
variable {C W : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype J] [Fintype W] [DecidableEq W] {q b : ℕ}

variable {S : Spectrum X} {Z₀ : X → Sq C}
variable {T : Type} [Fintype T] [DecidableEq T]
variable {c r : ℕ}
open Roster

def HSupply (g : Flag T) (c q b d p τ : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (M : Sq W),
    Fintype.card W ≤ reserve c q b * d → Sparse M (2^(c*q)) →
    ∀ σ, HBound M σ → HRate g M p ((τ+1)*(σ+1))

structure HAccess (K : Type) [Fintype K] [DecidableEq K] (a : Request J S C b Z₀)
    (c q : ℕ) : Prop where
  rate : ∀ (T : Type) [Fintype T] [DecidableEq T] (g : Flag T) (n τ : ℕ), 1 ≤ n →
    HSupply g c q b (Fintype.card C * Fintype.card X) n τ →
    HRate g (walsh (width q b)) n τ →
    (∀ j, HRate g (a.K q j) n τ) → HRate g (tag K (a.target q)) (c*n) (totalCap c q b (Fintype.card X) τ)
  paid : ∀ (T : Type) [Fintype T] [DecidableEq T] (g : Flag T) (n τ : ℕ), 2^(c*q) ≤ n →
    HRate g (walsh (width q b)) n τ →
    (∀ j, HRate (Flag.flat Unit) (a.K q j) n τ) →
    HPaid g (tag K (S.lift Z₀)) (tag K (a.target q)) (c*n) (totalCap c q b (Fintype.card X) τ)
  price : ∀ (n r τ : ℕ), 1 ≤ n → 1 ≤ r →
    Cluster.HSparseHyp (2^(c*q)) (reserve c q b * (Fintype.card C * Fintype.card X)) n r τ →
    HRate (Flag.flat Unit) (walsh (width q b)) n τ →
    (∀ j, HRate (Flag.flat Unit) (a.K q j) n τ) →
    Cluster.HPrice (a.target q) (c*n) (reserve c q b * r^c) (totalCap c q b (Fintype.card X) τ)

def HSharing (c : ℕ) : Prop :=
  ∀ q b : ℕ, 1 ≤ q → 1 ≤ b →
  ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K),
    0 < Fintype.card K ∧ Fintype.card K ≤ reserve c q b ∧
    ∀ (C X J : Type) [Fintype C] [DecidableEq C] [Nonempty C] [Fintype X] [DecidableEq X]
      [Nonempty X] [Fintype J] (S : Spectrum X) (Z₀ : X → Sq C) (a : Request J S C b Z₀),
      Fintype.card J ≤ 2^q → a.Light → HAccess K a c q
omit [DecidableEq Y] in
theorem Enough.allow (e : Enough Y c) (q b x τ : ℕ) :
    totalCap (parts Y) q b x τ ≤ totalCap c q b x τ := by
  have := e.calls
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
end Shared
end
end Sharp

-- Sharp.HCap
namespace Sharp
open Finset
noncomputable section

variable {n m : ℕ}

set_option synthInstance.maxSize 1024
variable {τ σ : ℕ}

def capBits (e m τ : ℕ) := tower e m * (τ+1)

namespace capBits
variable {e d u v : ℕ}
attribute [local irreducible] tower

theorem le (i : d ≤ e) (j : m ≤ n) (k : τ ≤ σ) : capBits d m τ ≤ capBits e n σ :=
  Nat.mul_le_mul (tower.both i j) (Nat.succ_le_succ k)

theorem bigger (g : u ≤ tower e m) (τ : ℕ) : u ≤ capBits e m τ :=
  g.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem seed (m τ : ℕ) : τ ≤ capBits 1 m τ :=
  (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (tower.const 1 m))

theorem add (h : u ≤ capBits e m τ) (g : v ≤ capBits d m τ) :
    u+v ≤ capBits (max e d+1) m τ := by
  apply (Nat.add_le_add h g).trans
  rw [capBits,capBits,← add_mul]
  exact Nat.mul_le_mul_right _ (tower.add' le_rfl le_rfl)

theorem mul (h : u ≤ tower e m) (g : v ≤ capBits d m τ) :
    u*v ≤ capBits (max e d+2) m τ := by
  apply (Nat.mul_le_mul h g).trans
  rw [capBits,←mul_assoc]
  exact Nat.mul_le_mul_right _ (tower.mul' le_rfl le_rfl)

theorem mul' (g : v ≤ capBits d m τ) (h : u ≤ tower e m) :
    v*u ≤ capBits (max d e+2) m τ := by
  rw [mul_comm,max_comm]
  exact mul h g

theorem upper (g : u ≤ capBits d m τ) (h : d ≤ e) : u ≤ capBits e m τ :=
  g.trans (le h le_rfl le_rfl)

theorem apply (hu : u ≤ tower d m) (hv : v ≤ capBits e m τ) (k : ℕ) :
    capBits k u v ≤ capBits (max (d+k) (max e 1+1)+2) m τ :=
  mul (tower.apply hu k) (add hv (bigger (tower.const _ _) _))

theorem input (hu : u ≤ tower d m) (k τ : ℕ) :
    capBits k u τ ≤ capBits (d+k) m τ := Nat.mul_le_mul_right _ (tower.apply hu k)
end capBits

namespace Shared
attribute [local irreducible] tower
variable {x y q b c e : ℕ}

theorem totalCap.mono (i : x ≤ y) (j : τ ≤ σ) :
    totalCap c q b x τ ≤ totalCap c q b y σ := by
  simp only [totalCap,quota,leaf,allowance,spectra]
  gcongr

theorem totalCap.cap (hc : c ≤ tower e n) (hx : x ≤ tower e n)
    (hq : q ≤ tower e n) (hb : b ≤ tower e n) (ht : τ ≤ capBits e n σ) :
    totalCap c q b x τ ≤ capBits (e+180) n σ := by
  have a := tower.const 1 n
  have d := tower.const 2 n
  have u := tower.mul' hx (tower.add' (tower.add' (tower.add' hx
    ((Nat.zero_le 1).trans a)) hx) a)
  have w := tower.mul' (tower.mul' (tower.const 4 n) (tower.pow' hq d)) hb
  have r := tower.add' (tower.add' (tower.add'
    (tower.mul' hq (tower.add' (tower.mul' d hq) a)) a) w) u
  have g := tower.mul' (tower.pow' d (tower.mul' (tower.const 142 n) hq)) (tower.add' r a)
  have p := capBits.bigger a σ
  have z := capBits.bigger r σ
  have k := capBits.add (capBits.add (capBits.mul' (capBits.add ht p) (tower.add' g a)) z) ht
  exact capBits.upper (capBits.add (capBits.mul hc k) (capBits.mul hc z)) (by omega)
end Shared
end
end Sharp
