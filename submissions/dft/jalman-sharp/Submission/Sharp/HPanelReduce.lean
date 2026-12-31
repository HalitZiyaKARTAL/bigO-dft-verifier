import Submission.Sharp.HBatch
import Submission.Sharp.HRateSite
import Submission.Sharp.HAssemble
import Submission.Sharp.HClusterBundle
import Submission.Sharp.PanelReduce
import Submission.Sharp.HSweepBand

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 1024

-- Sharp.HRowSubset
namespace Sharp
open Finset
noncomputable section

variable {X I J : Type} {n : ℕ}

variable {τ : ℕ}
variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {b r : ℕ}

namespace RowBatch
open Marker Schedule
variable {g : ℕ} {f : Flag J}

omit [DecidableEq X] in
theorem hrate_power {A : Sq X} {L : Type} [Fintype L] [DecidableEq L]
    (h : HRate f (power (Fintype.card L) A) n τ) : HRate f (tensor fun _ : L => A) n τ := by
  let e := Fintype.equivFin L
  apply (h.reindex (e.symm.arrowCongr (Equiv.refl X)) (e.symm.arrowCongr (Equiv.refl X))).of_eq
  ext x y
  exact Fintype.prod_equiv e.symm _ _ fun _ => rfl

theorem hsubset (P : I → Prop) [DecidablePred P] {A : Sq X}
    (h : HRate f (tensor fun _ : Subtype P => A) n τ) :
    HRate f (tensor (fun i => if P i then A else 1)) n τ := by
  let e := Equiv.piEquivPiSubtypeProd P (fun _ => X)
  apply ((h.copyRight ({i // ¬P i} → X)).reindex e.symm e.symm).of_eq
  ext x y
  rw [Matrix.reindex_apply,Equiv.symm_symm,Matrix.submatrix_apply,Matrix.kronecker_apply,
    tensor_apply,Matrix.one_apply,tensor_apply,← Fintype.prod_subtype_mul_prod_subtype P]
  congr 1
  · apply prod_congr rfl
    intro i _
    rw [ite_eq_left i.property]
    rfl
  · have z (i : {i // ¬P i}) :
        (if P i then A else 1) (x i) (y i) = if x i = y i then 1 else 0 := by
      rw [ite_eq_right i.property,Matrix.one_apply]
    simp_rw [z]
    rw [prod_boole]
    simp [e,Equiv.piEquivPiSubtypeProd,funext_iff]

theorem hsubset_rate (P : I → Prop) [DecidablePred P] {A : Sq X}
    (h : HRate f (power (Fintype.card (Subtype P)) A) n τ) :
    HRate f (tensor (fun i => if P i then A else 1)) n τ :=
  hsubset P (hrate_power h)

theorem hstamp_rate (a : Finset I) {A : Sq X} (h : HRate f (power a.card A) n τ) :
    HRate f (stamped a A) n τ := by
  apply hsubset_rate (fun i => i ∈ a)
  rw [Fintype.card_subtype]
  rw [show (univ.filter (fun i => i ∈ a)) = a by ext;simp]
  exact h
open Walsh

theorem hfuse_twice (h : HRate f (power g (power r (mult (Fin b)))) n τ) :
    HRate f (walsh (2 * g * r * b)) n (τ+g*(r*b)) := by
  let e := (Equiv.arrowCongr (Equiv.refl (Fin g)) (fuse (Fin r) (Fin b))).trans
    (fuse (Fin g) (Fin r × Fin b))
  apply HRate.grow (hrate_mult (I:=Fin g × Fin r × Fin b) (τ:=τ) _ (by simp;ring)) (by simp)
  apply (h.reindex e e).of_eq
  ext x y
  obtain ⟨a,rfl⟩ := e.surjective x
  obtain ⟨c,rfl⟩ := e.surjective y
  rw [Matrix.reindex_apply,Matrix.submatrix_apply,e.symm_apply_apply,e.symm_apply_apply]
  simp only [e,Equiv.trans_apply,fused,tensor_apply,power,Equiv.arrowCongr_apply,
    Equiv.refl_symm,Equiv.refl_apply,Function.comp_apply]
end RowBatch
end
end Sharp

-- Sharp.HRowBook
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X I J : Type}

variable {τ : ℕ}
variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {b : ℕ}

namespace RowBatch
open Marker Schedule
variable {s : Step I X} {g p d u C : ℕ} {f : Flag J}

def HCases (f : Flag J) (s : Step I X) (g p u τ : ℕ) : Prop :=
  ∀ a : ℕ, 1 ≤ a → a ≤ g → HRate f (power a s.R) (a.sqrt*p+u) τ

theorem hprice (mono : Sparse s.mono 1) (bs : HBound s.mono 1) (h : HCases f s g p u τ) :
    HFlagged f (power g s.eval) (slices f s g p u) (g+τ) := by
  have pay : HFlagged f (power g s.inside) (slices f s g p u) τ := by
    rw [← slice_cases]
    refine HFlagged.assemble (S:=fun a : Finset (Fin g) => Fiber s a) (T:=fun a => Fiber s a) _ (fun _ => Subtype.val) (fun _ => Subtype.val)
      (fun x => ⟨mask s x,⟨x,rfl⟩,rfl⟩) (fun _ => Subtype.val_injective)
      (fun a x y ne => ⟨⟨y,(inward ne).symm.trans x.property⟩,rfl⟩)
      _ ?_
    intro a
    have ha : HRate f (power a.card s.R) (a.card.sqrt*p+u) τ := by
      by_cases e : a.card = 0
      · rw [e,power_null]
        exact ((HRate.one f).mono (Nat.zero_le _)).grow (Nat.zero_le _)
      exact h _ (by omega) (by simpa using card_le_univ a)
    rw [← Fintype.card_coe] at ha
    have hz := (hrate_power (L:=a) ha).copyRight (Off s a)
    have ht := ((hz.reindex (split s a).symm (split s a).symm).of_eq (restrict s a)).proof
    rw [Fintype.card_coe] at ht
    exact ht
  have zero : HCircuit (power g (s.mono ⊗ₖ (1 : Sq X))) 0 g := by
    apply (Sparse.tensor _ (fun _ => (mono.kron Sparse.one))).hcheap
    exact (HBound.tensor (fun _ => bs.kron (HBound.one (t:=0)))).grow (by simp)
  have hp := (zero.flag f).mul pay
  rw [mul_zero,zero_add] at hp
  exact hp.of_eq (tensor_mul _ _)

theorem hcost (L : List (Step I X)) (hi : 0 < Fintype.card I)
    (hs : mass L ≤ C * Real.sqrt (Fintype.card I)) (hl : L.length ≤ d)
    (h : ∀ s ∈ L, Sparse s.mono 1 ∧ HBound s.mono 1 ∧ HCases f s g p u τ) :
    HRate f (power g (L.map Step.eval).prod) (C*(g.sqrt+1)*p + d*u) (d*(g+τ)) := by
  suffices b : HFlagged f (power g (L.map Step.eval).prod) (gates f L g p u) (L.length*(g+τ)) from
    (b.rate (pay _ _ hi hs hl)).grow (Nat.mul_le_mul_right _ hl)
  clear hs hl
  induction L with
  | nil =>
    simp only [List.map_nil,List.prod_nil,power,tensor_one,gates,List.sum_nil,List.length_nil,zero_mul]
    exact (HCircuit.one.flag f).mono (by simp)
  | cons s L ih =>
    obtain ⟨mo,bs,ha⟩ := h _ (List.mem_cons_self ..)
    rw [List.map_cons,List.prod_cons,show gates f (s :: L) g p u =
      slices f s g p u + gates f L g p u by simp [gates],List.length_cons,Nat.succ_mul,add_comm (L.length*(g+τ))]
    exact ((hprice mo bs ha).mul (ih fun z e => h _ (List.mem_cons_of_mem _ e))).of_eq (tensor_mul _ _)

theorem hrepeat_cost (L : List (Step I X)) (A : Sq X) (hi : 0 < Fintype.card I)
    (hs : mass L ≤ C * Real.sqrt (Fintype.card I)) (hl : L.length ≤ d)
    (h : ∀ s ∈ L, Sparse s.mono 1 ∧ HBound s.mono 1 ∧ HCases f s g p u τ)
    (eq : (L.map Step.eval).prod = (1:Sq I) ⊗ₖ A) :
    HRate f ((1 : Sq (Fin g → I)) ⊗ₖ power g A) (C*(g.sqrt+1)*p + d*u) (d*(g+τ)) := by
  have v := hcost L hi hs hl h
  rw [eq] at v
  let e := Equiv.arrowProdEquivProdArrow (Fin g) (fun _ => I) (fun _ => X)
  apply (v.reindex e e).of_eq
  exact (tensor_kron (fun _ : Fin g => (1:Sq I)) (fun _ => A)).trans (by rw [tensor_one])
end RowBatch
end
end Sharp

-- Sharp.HTaylorWork
namespace Sharp
open Finset
noncomputable section

variable {X : Type}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {τ σ ρ : ℕ}

namespace Taylor
open Marker Schedule
variable [Fintype X] [DecidableEq X] {A B D : Sq X} {q b k h p d : ℕ}

variable {S : Set V} {v : X → V}

theorem hpowers (a : HCircuit A p τ) (v : X → V) (d : ℕ) :
    HMake (Set.range v) (pile A d v) (d*p) (d*τ) := by
  induction d with
  | zero =>
    rw [zero_mul,zero_mul]
    apply (HCircuit.one (X:=X) V v).output
    rintro _ ⟨k,h,g⟩
    simpa only [Nat.eq_zero_of_le_zero h,pow_zero] using g
  | succ d ih =>
    have b := a V (act (A^d) v)
    rw [←act_mul,←pow_succ'] at b
    have u := (b.input (U:=pile A d v) (fun _ h => ⟨d,le_rfl,h⟩)).keep
    rw [Nat.succ_mul,Nat.succ_mul]
    apply (ih.trans u).output
    rintro x ⟨k,h,g⟩
    rcases Nat.eq_or_lt_of_le h with e|e
    · subst k; exact .inr g
    · exact .inl ⟨k, Nat.le_of_lt_succ e, g⟩

theorem hmake_jet (A : Sq X) (v : X → V) (d : ℕ) (c : ℕ → ℚ) (hc : ∀ j ≤ d, Weak σ (c j)) (j : ℕ) :
    HMake (pile A d v) (Set.range (act (jet A d c j) v)) (Fintype.card X*(d+1)) (σ+d) := by
  have z : Fintype.card X*(d+1) = ∑ _ : X, (range (d+1)).card := by simp
  rw [z]
  apply HMake.collect
  intro i
  rw [jet,act_sum]
  apply HMake.sum
  intro k hk
  rw [act_smul,Pi.smul_apply]
  have t := mem_range.mp hk
  exact HWire.smul (t:=0) ((hc k (by omega)).mul (Weak.nat ((Nat.choose_le_two_pow k j).trans
    (Nat.pow_le_pow_right (by decide) (by omega))))) (.base ⟨k-j,by omega,i,rfl⟩)
omit [DecidableEq X] in
theorem hadd_outputs (u : HMake S (Set.range (act A v)) p τ)
    (w : HMake S (Set.range (act B v)) q σ) :
    HMake S (Set.range (act (A+B) v)) (p+q+Fintype.card X) (τ+σ) := by
  apply (u.merge w).trans (t:=0)
  rw [← show (∑ _ : X, (1:ℕ)) = Fintype.card X by simp]
  apply HMake.collect
  intro i
  rw [act_add]
  exact .add (.base (.inl ⟨i,rfl⟩)) (.base (.inr ⟨i,rfl⟩))

theorem hhorner (G : ℕ → Sq X) (u : HCircuit D p τ)
    (a : ∀ j, HMake S (Set.range (act (G j) v)) q σ) (h : ℕ) :
    HMake S (Set.range (act (eval D G h) v)) (h*(p+q+Fintype.card X)) (h*(τ+σ)) := by
  induction h generalizing G with
  | zero =>
    simp only [eval,range_zero,sum_empty,zero_mul]
    exact HMake.free (by rintro _ ⟨x,rfl⟩; left; simp [act])
  | succ h ih =>
    let F := fun j => G (j+1)
    have z := (ih F (fun j => a _)).trans (u V _)
    rw [←act_mul] at z
    rw [eval_succ,Nat.succ_mul,Nat.succ_mul,←add_assoc (h*(τ+σ))]
    exact (hadd_outputs z (a 0)).mono (by omega)

theorem hjet_price (a : HCircuit A p τ) (u : HCircuit D q σ) (d h : ℕ) (c : ℕ → ℚ)
    (hc : ∀ j ≤ d, Weak ρ (c j)) :
    HCircuit (eval D (jet A d c) h)
      (d*p + h*(q + Fintype.card X*(d+1) + Fintype.card X)) (d*τ + h*(σ+(ρ+d))) := by
  intro V _ _ v
  exact (hpowers a v d).trans (hhorner _ u (hmake_jet A v d c hc) h)
end Taylor
end
end Sharp

-- Sharp.HTaylor
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X I J : Type}

variable {τ σ ρ : ℕ}

namespace Taylor
open Marker Schedule
variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
    {f : Flag I} {M : Sq (I × X)} {A : Sq X} {q b h p d r : ℕ}

theorem hevaluate (ap : HPaid f A A p τ) (ex : HCircuit A (Fintype.card X*q) σ) (d : ℕ) (c : ℕ → ℚ) (hc : ∀ j ≤ d, Weak ρ (c j)) :
    HRate (Flag.flat I) (poly A d c) (cost d f.len p q) (d*τ + f.len*(σ+τ+(ρ+d))) := by
  obtain ⟨M,h,r,u⟩ := ap
  have exact_A := ex.copies I
  have z := error h
  have eq := shifted u.symm z d c
  rw [poly_tensor] at eq
  apply HFlagged.flat_iff.mpr
  rw [eq]
  apply (hjet_price r (exact_A.sub r) d f.len c hc).mono
  rw [Fintype.card_prod,cost]
  exact le_of_eq (by ring)

theorem hcopies (ap : HPaid f ((1:Sq J) ⊗ₖ A) ((1:Sq J) ⊗ₖ A) p τ)
    (ex : HRate (Flag.flat J) A q σ) (d : ℕ) (c : ℕ → ℚ) (hc : ∀ j ≤ d, Weak ρ (c j)) :
    HRate (Flag.flat (I × J)) (poly A d c) (cost d f.len p q) (d*τ + f.len*(σ+τ+(ρ+d))) := by
  have b := hevaluate ap (HRate.asUnit.mp (HRate.flat_iff.mp ex)) d c hc
  rw [poly_tensor] at b
  simpa only [Flag.prod_flat] using b.fold

theorem hraw (a : HRate f A p τ) (d : ℕ) (c : ℕ → ℚ) (hc : ∀ j ≤ d, Weak ρ (c j)) :
    HRate f (poly A d c) (d*(p+1)) (d*(τ+ρ)+ρ) := by
  induction d generalizing c with
  | zero =>
    rw [Schedule.poly,sum_range_succ,range_zero,sum_empty,zero_add,pow_zero,zero_mul]
    simpa using (HRate.one (X:=X) f).smul (hc 0 le_rfl)
  | succ d ih =>
    have eq : poly A (d+1) c = A * poly A d (fun j => c (j+1)) + c 0 • (1:Sq X) := by
      rw [Schedule.poly,sum_range_succ',pow_zero,Schedule.poly,mul_sum]
      simp_rw [Algebra.mul_smul_comm,pow_succ']
    rw [eq,Nat.succ_mul]
    have z := (a.mul (ih (fun j => c (j+1)) (fun j e => hc _ (by omega)))).add
      ((HRate.one _).smul (hc 0 (by omega)))
    rw [Nat.succ_mul]
    exact (z.mono (by omega)).grow (by omega)

theorem hraw_copies (a : HRate f ((1:Sq J) ⊗ₖ A) p τ) (d : ℕ) (c : ℕ → ℚ) (hc : ∀ j ≤ d, Weak ρ (c j)) :
    HRate f ((1:Sq J) ⊗ₖ poly A d c) (d*(p+1)) (d*(τ+ρ)+ρ) := by
  rw [←poly_tensor]
  exact hraw a d c hc
end Taylor
end
end Sharp

-- Sharp.HRowEngine
namespace Sharp
open Finset
noncomputable section

variable {X I J : Type} {n m : ℕ}

variable {τ σ ρ ξ : ℕ}
variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {q b r : ℕ}

namespace RowBatch
open Marker Schedule
variable {s : Step I X} {p d u : ℕ} {f : Flag J}
open Walsh Shared
variable {T K : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K] {c D : ℕ}

def HSmall (f : Flag J) (q b p τ : ℕ) : Prop :=
  ∀ a : ℕ, a ≤ q → HRate f (walsh (2*a*b)) p τ

theorem HSmall.mono (h : HSmall f q b p τ) (e : p ≤ n) : HSmall f q b n τ :=
  fun a ha => (h a ha).mono e

def polyH (τ σ d : ℕ) := (d+σ+1)*(τ+1) + d*σ

theorem polyH.mono {k : ℕ} (a : τ ≤ ρ) (b : σ ≤ ξ) (c : d ≤ k) :
    polyH τ σ d ≤ polyH ρ ξ k := by unfold polyH; gcongr

def HEngine (f : Flag J) (q b D p u τ : ℕ) : Prop :=
  ∀ (I X L : Type) [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X]
    [Nonempty X] [Fintype L] (S : Spectrum X) (Z₀ : X → Sq I) (a : Shared.Request L S I b Z₀),
    Fintype.card I * Fintype.card X ≤ D → Fintype.card L ≤ 2^q →
    a.Light → S.lift Z₀ = a.target q →
    (∀ (T : Type) [Fintype T] [DecidableEq T] (f : Flag T) (n τ : ℕ), HSmall f q b n τ →
      ∀ j, HRate f (a.K q j) n (τ+q*b)) →
    ∀ (d : ℕ) (w : ℕ → ℚ) (σ : ℕ), (∀ j ≤ d, Weak σ (w j)) → HRate f (poly (a.target q) d w) (d*p+u) (polyH τ σ d)

theorem hordinary (bc : Shared.HSharing c) (hq : 1 ≤ q) (hb : 1 ≤ b)
    (hn : 1 ≤ n) (s : Shared.HSupply f c q b D n τ)
    (hw : HRate f (walsh (Shared.width q b)) n τ) (sm : HSmall f q b n τ) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K),
    0 < Fintype.card K ∧ Fintype.card K ≤ reserve c q b ∧
    HEngine (f.prod (Flag.flat K)) q b D (c*n+1) 0 (totalCap c q b D (τ+q*b)) := by
  obtain ⟨K,fk,dk,pos,le,bk⟩ := bc q b hq hb
  refine ⟨K,fk,dk,pos,le,?_⟩
  intro I X L _ _ _ _ _ _ _ S Z₀ a bound card light _ priv d w σ h
  have z := bk I X L S Z₀ a card light
  have v := z.rate J f n (τ+q*b) hn (fun W _ _ A size sp r ha =>
    (s W A (size.trans (Nat.mul_le_mul_left _ bound)) sp r ha).grow
      (Nat.mul_le_mul_right _ (by omega))) (hw.grow (by omega)) (priv _ f n τ sm)
  rw [add_zero]
  apply (Taylor.hraw_copies v d w h).fold.grow
  have cap := totalCap.mono (c:=c) (q:=q) (b:=b)
    ((Nat.le_mul_of_pos_left _ (Fintype.card_pos (α:=I))).trans bound) (le_refl (τ+q*b))
  apply le_trans (Nat.add_le_add (Nat.mul_le_mul_left d (Nat.add_le_add_right cap σ)) le_rfl)
  unfold polyH
  ring_nf
  omega

theorem hdirect (f : Flag J) (D : ℕ) (hn : 2^(c*q) ≤ n) : Shared.HSupply f c q b D n τ :=
  fun _ _ _ _ _ s _ h => ((s.happlies h).rate _ (Nat.mul_le_mul_left _ hn)).grow
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

def adjustH (t h : ℕ) := t + h*(2*t+1)

theorem hcorrection (bc : Shared.HSharing c) (hq : 1 ≤ q) (hb : 1 ≤ b) (D : ℕ)
    (hn : 2^(c*q) ≤ n) (hn' : n ≤ m)
    (hw : HRate f (walsh (Shared.width q b)) n τ)
    (sm : HSmall (Flag.flat Unit) q b n τ)
    (ex : HRate (Flag.flat Unit) (walsh (Shared.width q b)) m τ) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K),
    0 < Fintype.card K ∧ Fintype.card K ≤ reserve c q b ∧
    HEngine (Flag.flat (J × K)) q b D (c*n+f.len) (f.len*(c*n+c*m+3))
      (adjustH (totalCap c q b D (τ+q*b)) f.len) := by
  obtain ⟨K,fk,dk,pos,le,bk⟩ := bc q b hq hb
  refine ⟨K,fk,dk,pos,le,?_⟩
  intro I X L _ _ _ _ _ _ _ S Z₀ a bound card light eq priv d w σ h
  have z := bk I X L S Z₀ a card light
  have v := z.paid J f n (τ+q*b) hn (hw.grow (by omega)) (priv _ _ n τ sm)
  rw [eq] at v
  have e := z.rate _ (Flag.flat Unit) m (τ+q*b)
    ((Nat.one_le_pow _ _ (by decide)).trans (hn.trans hn'))
    (hdirect _ _ (hn.trans hn')) (ex.grow (by omega)) (priv _ _ m τ (sm.mono hn'))
  have cap := totalCap.mono (c:=c) (q:=q) (b:=b)
    ((Nat.le_mul_of_pos_left _ (Fintype.card_pos (α:=I))).trans bound) (le_refl (τ+q*b))
  apply ((Taylor.hcopies (v.grow cap) ((HRate.flat_iff.mpr e).grow cap) d w h).mono
    (by unfold Taylor.cost;exact le_of_eq (by ring))).grow
  unfold polyH adjustH
  ring_nf
  omega
end RowBatch
end
end Sharp

-- Sharp.HRowRequest
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {I J : Type} {n l : ℕ}

variable {τ σ : ℕ}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {q b r : ℕ}

namespace RowBatch
open Marker Schedule
variable {g p d u : ℕ} {f : Flag J}
open Walsh Shared
variable {T : Type} [Fintype T] [DecidableEq T] {D : ℕ}

variable {L : Type} [Fintype L]
variable {P : L → Sq I} {sm : ∀ j, Sparse (P j) 1} {comm : ∀ l j, Commute (P l) (P j)}
  {i : L → Fin g} {a : L → Finset (Fin r)}

theorem job_light (bd : ∀ j, HBound (P j) 1) :
    (job P sm comm i a b).Light := by
  have left : HBound (spec (Fin b)).U 0 := hH
  have right : HBound (spec (Fin b)).V (Fintype.card (Fin b)) :=
    left.smul (Weak.two_pow _).inv
  refine ⟨bd,?_,?_⟩
  · apply (HBound.tensor (fun _ => HBound.tensor (fun _ => left.kron left))).grow
    simp
  · apply (HBound.tensor (fun _ => HBound.tensor (fun _ => right.kron right))).grow
    simp only [Fintype.card_fun,Fintype.card_prod,ZMod.card,Fintype.card_fin,
      ←pow_add,←pow_mul]
    rw [mul_comm g, mul_comm r]
    exact Nat.lt_two_pow_self.le

theorem hsmall_tone (hs : HSmall f q b n τ) (A : Finset (Fin r)) (e : A.card ≤ q) :
    HRate f (stamped A (mult (Fin b))) n (τ+q*b) := by
  apply hstamp_rate
  unfold power
  rw [←packed]
  apply ((hmult_rate (hs _ e) (by simp;ring)).reindex _ _).grow
  simp only [Fintype.card_prod,Fintype.card_fin]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ e) _

theorem hjob_cost [Nonempty I] (eng : HEngine f q b D p u τ)
    (P : L → Sq I) (sm : ∀ j, Sparse (P j) 1) (bound : ∀ j, HBound (P j) 1)
    (comm : ∀ l j, Commute (P l) (P j))
    (i : L → Fin g) (a : L → Finset (Fin r)) (ha : ∀ j, (a j).card ≤ q)
    (dim : Fintype.card I * Fintype.card (Tape g r b) ≤ D)
    (cnt : Fintype.card L ≤ 2^q) (d : ℕ) (w : ℕ → ℚ)
    (hw : ∀ k ≤ d, Weak σ (w k)) :
    HRate f (poly (∑ j, P j ⊗ₖ Sites.put (i j) (stamped (a j) (mult (Fin b)))) d w) (d*p+u) (polyH τ σ d) := by
  have z := eng I _ L (spect g r b) _ (job P sm comm i a b)
    dim cnt (job_light bound) (job_lift ha) (by
      intro T _ _ t n τ small j
      rw [job_matrix ha]
      exact (hsmall_tone small _ (ha j)).put _) d w σ hw
  unfold Shared.Request.target at z
  simp_rw [job_matrix ha] at z
  exact z
end RowBatch
end
end Sharp

-- Sharp.HRowCalls
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X Y I J : Type} {n l : ℕ}

variable {τ : ℕ}
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {q b r : ℕ}

namespace RowBatch
open Marker Schedule
variable {g p d u : ℕ} {f : Flag J}
open Walsh Shared
variable {c D : ℕ}

open Clock
open Schedule.Sweep
variable {t a h : ℕ}

theorem hprice_index (e : X ≃ Y) {A : Sq X} {B : Sq Y} (h : Matrix.reindex e e A = B)
    {c : ℕ → ℚ} (v : HRate f (poly B d c) n τ) : HRate f (poly A d c) n τ := by
  rw [←poly_index e h] at v
  apply (v.reindex e.symm e.symm).of_eq
  ext
  simp [Matrix.reindex_apply]

theorem hjoint (eng : HEngine f q b (space g t r b) p u τ) (ha : a ≤ g)
    (ht : Fintype.card I ≤ 2^t) (hq : h ≤ q) (cnt : g*2^h ≤ 2^q)
    (R : Sq (I × Row r b))
    (ex : ∃ (l : ℕ) (M : Fin l → Sq I) (w : Fin l → List (Fin r)),
      l ≤ 2^h ∧ (∀ j, Sparse (M j) 1) ∧ (∀ j, HBound (M j) 1) ∧ (∀ j, (w j).length ≤ h) ∧
      R = ∑ j, M j ⊗ₖ word (letters r b) (w j)) :
    HCalls f (fun i : Fin a => Sites.put i R) D (D*p+u) (polyH τ (top a).factorial D) := by
  intro W fw dw bound P sm bp cm zero d hd c hc
  apply HRate.grow (HRate.mono (n:=d*p+u) _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _))
    (polyH.mono le_rfl le_rfl hd)
  obtain ⟨l,M,w,cap,sparse,bm,words,e⟩ := ex
  choose A size eq using fun j => support (Walsh.mult_square (I:=Fin b)) (w j)
  have e' : R = ∑ j, M j ⊗ₖ stamped (A j) (mult (Fin b)) := by
    unfold letters at e
    simp_rw [eq] at e
    exact e
  apply hprice_index _ (expand P M _ e')
  cases isEmpty_or_nonempty (W × (Fin a → I)) with
  | inl emp =>
    exact (HRate.cheap _ (by intro x; exact isEmptyElim x.1) (by intro x; exact isEmptyElim x.1)).mono (Nat.zero_le _)
  | inr ne =>
    apply hjob_cost eng (control P M) (ctrl_small sm sparse)
      (fun j => ((bp _).kron ((bm _).put _)).grow (by omega)) (ctrl_comm M cm zero)
      Prod.fst (fun j => A j.2)
    · intro j
      exact (size _).trans ((words _).trans hq)
    · exact dimension ha bound ht
    · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
      exact (Nat.mul_le_mul ha cap).trans cnt
    · exact hc
end RowBatch
end
end Sharp

-- Sharp.HRowArray
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X I J : Type}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {τ : ℕ}
variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {q b r : ℕ}

namespace RowBatch
open Marker Schedule
variable {s : Step I X} {g p u C : ℕ} {f : Flag J}
open Walsh Shared
variable {D : ℕ}

open Clock
variable {B t h : ℕ}
open Schedule.Sweep

def HShortAt (C : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    ∀ (X : Type) [Fintype X] [DecidableEq X] (V : Fin (r*r) → Sq X),
    (∀ i, V i * V i = 1) → (∀ i j, V i * V j = V j * V i) →
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (s : List (Step I X)),
      0 < Fintype.card I ∧ Fintype.card I ≤ 2^(C*r*r) ∧
      s.length ≤ stages C r ∧ mass s ≤ C * Real.sqrt (Fintype.card I) ∧
      (∀ z ∈ s, z.ValidBounded V (C*r)) ∧
      (s.map Step.eval).prod = (1 : Sq I) ⊗ₖ word V (List.finRange (r*r))

theorem hschedules : ∃ C, 1 ≤ C ∧ HShortAt C := Schedule.shortBounded

def caseH (B g τ : ℕ) := sweepH g (polyH τ (top g).factorial (B*(g.sqrt+1)))

theorem caseH.le {a g : ℕ} (ag : a ≤ g) (B τ : ℕ) : caseH B a τ ≤ caseH B g τ := by
  have e := Nat.sqrt_le_sqrt ag
  have z : top a ≤ top g := by unfold top Schedule.Sweep.width; omega
  unfold caseH sweepH
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul (Nat.succ_le_succ z)
  exact Nat.mul_le_mul_left _ (polyH.mono le_rfl (Nat.factorial_le z)
    (Nat.mul_le_mul_left B (Nat.succ_le_succ e)))

theorem hcases_of (sw : HBand B) (eng : HEngine f q b (space g t r b) p u τ)
    (ht : Fintype.card I ≤ 2^t) (hq : h ≤ q) (cnt : g*2^h ≤ 2^q)
    {s : Step I (Row r b)} (val : s.ValidBounded (letters r b) h) :
    HCases (f.prod (Flag.flat (Finset (Fin g)))) s g (alpha B p) (beta B p u) (caseH B g τ) := by
  intro a ha ag
  have card : Fintype.card s.active ≤ 2^t := by
    rw [Fintype.card_coe]
    exact (card_le_univ _).trans ht
  have v := sw a ha _ (fun i => Sites.put i s.R) (square val.2.2.1) (commute s.R)
    J f _ _ (hjoint (D:=B*(a.sqrt+1)) eng ag card hq cnt s.R val.2.2.2)
  rw [all_sites] at v
  have vm := v.grow (caseH.le ag B τ)
  apply (vm.pad (J:=Finset (Fin g)) (by simp) (by
    simp only [Fintype.card_finset,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) ag)).fold.mono
  exact le_of_eq (by unfold alpha beta;ring)

def rectH (C B g r b τ : ℕ) := stages C r*(g+caseH B g τ) + g*((r*r)*b)

theorem hrectangle (sh : HShortAt C) (sw : HBand B) (hr : 1 ≤ r)
    (eng : HEngine f q b (space g (C*r*r) (r*r) b) p u τ)
    (hq : C*r ≤ q) (cnt : g*2^(C*r) ≤ 2^q) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I), 0 < Fintype.card I ∧
      Fintype.card I ≤ 2^(C*r*r*g) ∧
      HRate ((f.prod (Flag.flat (Finset (Fin g)))).prod (Flag.flat I))
        (walsh (2*g*(r*r)*b)) (priceAt C B g r p u) (rectH C B g r b τ) := by
  obtain ⟨L,fl,dl,S,pos,cap,len,mass,val,eq⟩ :=
    sh r hr _ (letters (r*r) b) (square mult_square) (commute _)
  refine ⟨Fin g → L,inferInstance,inferInstance,?_,?_,?_⟩
  · rw [Fintype.card_fun]
    exact pow_pos pos _
  · rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
    exact Nat.pow_le_pow_left cap _
  have v := hrepeat_cost S _ pos mass len
    (fun z hz => ⟨(val z hz).1,(val z hz).2.1,hcases_of sw eng cap hq cnt (val z hz)⟩) eq
  unfold letters at v
  rw [all_sites] at v
  exact hfuse_twice v.fold
end RowBatch
end
end Sharp

-- Sharp.HPanelReduce
namespace Sharp
open Finset
noncomputable section

variable {I : Type} {n m : ℕ}

variable {τ σ : ℕ}
open Marker
variable [Fintype I] [DecidableEq I] {f : Flag I} {p z H t e C u v : ℕ}

variable {B c : ℕ}
open RowBatch

structure HKit (C B c : ℕ) : Prop where
  sh : HShortAt C
  sw : Schedule.Sweep.HBand B
  bound : Shared.HSharing c
  hC : 1 ≤ C
  hB : 1 ≤ B
  hc : 1 ≤ c

theorem htoolkit : ∃ C B c, HKit C B c := by
  obtain ⟨C,hC,sh⟩ := hschedules
  obtain ⟨B,hB,sw⟩ := Schedule.Sweep.hband
  obtain ⟨c,hc,bc⟩ := Shared.hbound
  exact ⟨C,B,c,sh,sw,bc,hC,hB,hc⟩

namespace Panel
theorem hfinish (k : HKit C B c) (R : Panel C m)
    (eng : HEngine f R.q R.b R.dim p u τ) (hr : HRate f (walsh R.rest) n σ)
    (pos : 0 < Fintype.card I) (card : Fintype.card I ≤ 2^z * Shared.reserve c R.q R.b)
    (len : f.len ≤ H) : HBatch m (R.cost B p u + n) (z+R.bits c) H (rectH C B R.g R.r R.b τ+σ) := by
  obtain ⟨L,fl,dl,pl,cl,h⟩ := hrectangle k.sh k.sw R.hr eng R.qle R.cnt
  let F := Flag.flat (Finset (Fin R.g))
  let G := Flag.flat L
  refine ⟨(I × Finset (Fin R.g)) × L,inferInstance,inferInstance,(f.prod F).prod G,
    ?_,?_,?_,?_⟩
  · simp only [Fintype.card_prod,Fintype.card_finset]
    positivity
  · simp only [Fintype.card_prod,Fintype.card_finset,Fintype.card_fin]
    apply (Nat.mul_le_mul (Nat.mul_le_mul_right _ card) cl).trans
    unfold bits overhead w Shared.reserve
    simp only [←pow_add,add_assoc,le_refl]
  · change f.len*1*1 ≤ _
    simpa using len
  · have z := Walsh.happend h ((hr.left F).left G)
    rw [R.left_over] at z
    exact z

def commonH (R : Panel C m) (c τ : ℕ) :=
  Shared.totalCap c R.q R.b R.dim (τ+R.q*R.b)
def recurH (R : Panel C m) (B c τ : ℕ) :=
  rectH C B R.g R.r R.b (R.commonH c τ) + τ
def correctH (R : Panel C m) (B c H τ : ℕ) :=
  rectH C B R.g R.r R.b (adjustH (R.commonH c τ) H) + τ

theorem hreduce (k : HKit C B c) (R : Panel C m) (hn : 1 ≤ n)
    (pos : 0 < Fintype.card I) (card : Fintype.card I ≤ 2^z) (len : f.len ≤ H)
    (sp : Shared.HSupply f c R.q R.b R.dim n τ)
    (hw : HRate f (walsh R.w) n τ) (sm : HSmall f R.q R.b n τ)
    (hr : HRate f (walsh R.rest) n τ) :
    HBatch m (R.cost B (c*n+1) 0 + n) (z+R.bits c) H (R.recurH B c τ) := by
  obtain ⟨L,fl,dl,pl,cl,eng⟩ := hordinary k.bound R.hq R.hb hn sp hw sm
  refine hfinish k R eng (hr.left (Flag.flat L)) ?_ ?_ ?_
  · rw [Fintype.card_prod]
    exact Nat.mul_pos pos pl
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul card cl
  · change f.len*1 ≤ _
    simpa using len

theorem hcorrect (k : HKit C B c) (R : Panel C m) (hn : 2^(c*R.q) ≤ n)
    (hn' : n ≤ t) (hw : HBatch R.w n z H τ) (sm : HSmall (Flag.flat Unit) R.q R.b n τ)
    (ex : HRate (Flag.flat Unit) (walsh R.w) t τ)
    (hr : HRate (Flag.flat Unit) (walsh R.rest) t τ) :
    HBatch m (R.cost B (c*n+H) (H*(c*n+c*t+3)) + t) (z+R.bits c) 1 (R.correctH B c H τ) := by
  obtain ⟨I,fi,di,f,pos,card,len,v⟩ := hw
  obtain ⟨L,fl,dl,pl,cl,eng⟩ := hcorrection k.bound R.hq R.hb R.dim hn hn' v sm ex
  have e : HRate (Flag.flat (I × L)) (walsh R.rest) t τ :=
    (HRate.asUnit.mp hr).rate _ le_rfl
  apply ((hfinish k R eng e (by rw [Fintype.card_prod];exact Nat.mul_pos pos pl)
    (by rw [Fintype.card_prod];exact Nat.mul_le_mul card cl) (le_refl 1)).mono _ le_rfl le_rfl).grow
  · unfold correctH rectH caseH Schedule.Sweep.sweepH polyH adjustH commonH
    gcongr
  unfold cost priceAt alpha beta
  gcongr
end Panel
end
end Sharp
