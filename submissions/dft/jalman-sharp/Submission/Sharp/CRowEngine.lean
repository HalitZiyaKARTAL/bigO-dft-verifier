import Submission.Sharp.CTaylorFlag
import Submission.Sharp.CRatePad
import Mathlib.Data.Nat.Choose.Bounds
import Submission.Sharp.CSharing

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 1024

-- Sharp.CTaylorSeries
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
open scoped Kronecker
variable {X I : Type} {n : ℕ}

namespace Schedule
variable [Fintype X] [DecidableEq X]

def poly (A : Matrix X X ℂ) (d : ℕ) (c : ℕ → ℂ) : Matrix X X ℂ :=
  ∑ j ∈ range (d+1), c j • A^j
end Schedule

namespace Taylor
open Sharp.Abel.Schedule
variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] {A B D : Sq X} {k h p d s : ℕ}

def jet (A : Sq X) (d : ℕ) (c : ℕ → ℂ) (j : ℕ) : Sq X :=
  ∑ i ∈ range (d+1), (c i * ↑(i.choose j)) • (A^(i-j))

def eval (D : Sq X) (G : ℕ → Sq X) (h : ℕ) :=
  ∑ j ∈ range h, D^j * G j

theorem power (u : Commute D A) (z : D^h = 0) (k : ℕ) :
    (D+A)^k = ∑ j ∈ range h, (k.choose j : ℂ) • (D^j*A^(k-j)) := by
  rw [u.add_pow]
  have mult (s : Sq X) (n : ℕ) : s * (n:Sq X) = n • s :=
    (Nat.cast_commute n s).eq.symm.trans (nsmul_eq_mul n s).symm
  simp only [Nat.cast_smul_eq_nsmul,mult]
  by_cases e : k+1 ≤ h
  · apply sum_subset (range_mono e)
    intro j _ nj
    have lt : k<j := by simp at nj;omega
    rw [Nat.choose_eq_zero_of_lt lt,zero_smul]
  · symm
    apply sum_subset (range_mono (le_of_not_ge e))
    intro j _ nj
    have le : h≤j := by simpa using nj
    rw [pow_eq_zero_of_le le z,zero_mul,smul_zero]

theorem expansion (u : Commute D A) (z : D^h = 0) (d : ℕ) (c : ℕ → ℂ) :
    poly (D+A) d c = eval D (jet A d c) h := by
  unfold Schedule.poly eval jet
  simp_rw [power u z,smul_sum,mul_sum,smul_smul,Algebra.mul_smul_comm]
  rw [sum_comm]

theorem shifted (u : Commute B A) (z : (B-A)^h = 0) (d : ℕ) (c : ℕ → ℂ) :
    poly B d c = eval (B-A) (jet A d c) h := by
  simpa only [sub_add_cancel] using expansion (u.sub_left (.refl _)) z d c

theorem eval_succ (D : Sq X) (G : ℕ → Sq X) (h : ℕ) :
    eval D G (h+1) = D * eval D (fun j => G (j+1)) h + G 0 := by
  unfold eval
  rw [sum_range_succ',pow_zero,one_mul,mul_sum]
  simp_rw [pow_succ',mul_assoc]

theorem poly_tensor (A : Sq X) (d : ℕ) (c : ℕ → ℂ) (I : Type) [Fintype I] [DecidableEq I] :
    poly ((1:Sq I) ⊗ₖ A) d c = (1:Sq I) ⊗ₖ poly A d c := by
  have p (j : ℕ) : ((1:Sq I) ⊗ₖ A)^j = (1:Sq I) ⊗ₖ (A^j) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,ih,←Matrix.mul_kronecker_mul,one_mul,pow_succ]
  ext
  simp [Schedule.poly,p,Matrix.sum_apply,mul_sum,mul_left_comm]
end Taylor
end
end Sharp.Abel

-- Sharp.CTaylor
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
open scoped Kronecker
variable {X I J : Type}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {τ σ ρ : ℕ}
variable {ζ : ℂ}

namespace Taylor
open Sharp.Abel.Schedule
variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
    {f : Flag I} {M : Sq (I × X)} {A B D : Sq X} {q b k h p d r s : ℕ}
variable {S : Set V} {v : X → V}

def pile (A : Sq X) (d : ℕ) (v : X → V) : Set V :=
  {a | ∃ k ≤ d, a ∈ Set.range (act (A^k) v)}
omit [DecidableEq X] in
theorem act_sum (A : ℕ → Sq X) (s : Finset ℕ) (v : X → V) (x : X) :
    act (∑ i ∈ s, A i) v x = ∑ i ∈ s, act (A i) v x := by
  simp only [act,Matrix.sum_apply,sum_smul]
  rw [sum_comm]

theorem hpowers (a : CCircuit ζ A p τ) (v : X → V) (d : ℕ) :
    CMake ζ (Set.range v) (pile A d v) (d*p) (d*τ) := by
  induction d with
  | zero =>
    rw [zero_mul,zero_mul]
    apply (CCircuit.one (X:=X) (ζ:=ζ) V v).output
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

theorem hmake_jet (A : Sq X) (v : X → V) (d : ℕ) (c : ℕ → ℂ) (hc : ∀ j ≤ d, CWeak ζ σ (c j)) (j : ℕ) :
    CMake ζ (pile A d v) (Set.range (act (jet A d c j) v)) (Fintype.card X*(d+1)) (σ+d) := by
  have z : Fintype.card X*(d+1) = ∑ _ : X, (range (d+1)).card := by simp
  rw [z]
  apply CMake.collect
  intro i
  rw [jet,act_sum]
  apply CMake.sum
  intro k hk
  rw [act_smul,Pi.smul_apply]
  have t := mem_range.mp hk
  exact CWire.smul (t:=0) ((hc k (by omega)).mul (CWeak.nat ((Nat.choose_le_two_pow k j).trans
    (Nat.pow_le_pow_right (by decide) (by omega))))) (.base ⟨k-j,by omega,i,rfl⟩)
omit [DecidableEq X] in
theorem hadd_outputs (u : CMake ζ S (Set.range (act A v)) p τ)
    (w : CMake ζ S (Set.range (act B v)) q σ) :
    CMake ζ S (Set.range (act (A+B) v)) (p+q+Fintype.card X) (τ+σ) := by
  apply (u.merge w).trans (t:=0)
  rw [← show (∑ _ : X, (1:ℕ)) = Fintype.card X by simp]
  apply CMake.collect
  intro i
  rw [act_add]
  exact .add (.base (.inl ⟨i,rfl⟩)) (.base (.inr ⟨i,rfl⟩))

theorem hhorner (G : ℕ → Sq X) (u : CCircuit ζ D p τ)
    (a : ∀ j, CMake ζ S (Set.range (act (G j) v)) q σ) (h : ℕ) :
    CMake ζ S (Set.range (act (eval D G h) v)) (h*(p+q+Fintype.card X)) (h*(τ+σ)) := by
  induction h generalizing G with
  | zero =>
    simp only [eval,range_zero,sum_empty,zero_mul]
    exact CMake.free (by rintro _ ⟨x,rfl⟩; left; simp [act])
  | succ h ih =>
    let F := fun j => G (j+1)
    have z := (ih F (fun j => a _)).trans (u V _)
    rw [←act_mul] at z
    rw [eval_succ,Nat.succ_mul,Nat.succ_mul,←add_assoc (h*(τ+σ))]
    exact (hadd_outputs z (a 0)).mono (by omega)

theorem hjet_price (a : CCircuit ζ A p τ) (u : CCircuit ζ D q σ) (d h : ℕ) (c : ℕ → ℂ)
    (hc : ∀ j ≤ d, CWeak ζ ρ (c j)) :
    CCircuit ζ (eval D (jet A d c) h)
      (d*p + h*(q + Fintype.card X*(d+1) + Fintype.card X)) (d*τ + h*(σ+(ρ+d))) := by
  intro V _ _ v
  exact (hpowers a v d).trans (hhorner _ u (hmake_jet A v d c hc) h)

def cost (d h p q : ℕ) := d*p + h*(p + q + d + 3)

theorem hevaluate (ap : CPaid ζ f A A p τ) (ex : CCircuit ζ A (Fintype.card X*q) σ) (d : ℕ) (c : ℕ → ℂ) (hc : ∀ j ≤ d, CWeak ζ ρ (c j)) :
    CRate ζ (Flag.flat I) (poly A d c) (cost d f.len p q) (d*τ + f.len*(σ+τ+(ρ+d))) := by
  obtain ⟨M,h,r,u⟩ := ap
  have exact_A := ex.copies I
  have z := error h
  have eq := shifted u.symm z d c
  rw [poly_tensor] at eq
  apply CFlagged.flat_iff.mpr
  rw [eq]
  apply (hjet_price r (exact_A.sub r) d f.len c hc).mono
  rw [Fintype.card_prod,cost]
  exact le_of_eq (by ring)

theorem hcopies (ap : CPaid ζ f ((1:Sq J) ⊗ₖ A) ((1:Sq J) ⊗ₖ A) p τ)
    (ex : CRate ζ (Flag.flat J) A q σ) (d : ℕ) (c : ℕ → ℂ) (hc : ∀ j ≤ d, CWeak ζ ρ (c j)) :
    CRate ζ (Flag.flat (I × J)) (poly A d c) (cost d f.len p q) (d*τ + f.len*(σ+τ+(ρ+d))) := by
  have b := hevaluate ap (CRate.asUnit.mp (CRate.flat_iff.mp ex)) d c hc
  rw [poly_tensor] at b
  simpa only [Flag.prod_flat] using b.fold

theorem hraw (a : CRate ζ f A p τ) (d : ℕ) (c : ℕ → ℂ) (hc : ∀ j ≤ d, CWeak ζ ρ (c j)) :
    CRate ζ f (poly A d c) (d*(p+1)) (d*(τ+ρ)+ρ) := by
  induction d generalizing c with
  | zero =>
    rw [Schedule.poly,sum_range_succ,range_zero,sum_empty,zero_add,pow_zero,zero_mul]
    simpa using (CRate.one (X:=X) f).smul (hc 0 le_rfl)
  | succ d ih =>
    have eq : poly A (d+1) c = A * poly A d (fun j => c (j+1)) + c 0 • (1:Sq X) := by
      rw [Schedule.poly,sum_range_succ',pow_zero,Schedule.poly,mul_sum]
      simp_rw [Algebra.mul_smul_comm,pow_succ']
    rw [eq,Nat.succ_mul]
    have z := (a.mul (ih (fun j => c (j+1)) (fun j e => hc _ (by omega)))).add
      ((CRate.one _).smul (hc 0 (by omega)))
    rw [Nat.succ_mul]
    exact (z.mono (by omega)).grow (by omega)

theorem hraw_copies (a : CRate ζ f ((1:Sq J) ⊗ₖ A) p τ) (d : ℕ) (c : ℕ → ℂ) (hc : ∀ j ≤ d, CWeak ζ ρ (c j)) :
    CRate ζ f ((1:Sq J) ⊗ₖ poly A d c) (d*(p+1)) (d*(τ+ρ)+ρ) := by
  rw [←poly_tensor]
  exact hraw a d c hc
end Taylor
end
end Sharp.Abel

-- Sharp.CRowEngine
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section

variable {X I J : Type} {m : ℕ}

variable {τ σ ρ ξ : ℕ}
variable {ζ : ℂ}
variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {q b : ℕ}

namespace RowBatch
open Sharp.Abel.Schedule
variable {s : Step I X} {g p d u : ℕ} {f : Flag J}
open Sharp.Abel.Shared
variable {D : Type} [AddCommGroup D] [Fintype D] [DecidableEq D] {G : Tone D}
  {c L L' N A : ℕ}

def polyH (τ σ d : ℕ) := (d+σ+1)*(τ+1) + d*σ

theorem polyH.mono {k : ℕ} (a : τ ≤ ρ) (b : σ ≤ ξ) (c : d ≤ k) :
    polyH τ σ d ≤ polyH ρ ξ k := by unfold polyH; gcongr

def Engine (ζ : ℂ) (f : Flag J) (G : Tone D) (q N p u σ τ : ℕ) : Prop :=
  ∀ (I X L : Type) [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X]
    [Nonempty X] [Fintype L] (S : Spectrum X) (Z₀ : X → Sq I)
    (a : Shared.Request L S I (G.power (Fin (count q 0))) q Z₀),
    Fintype.card I * Fintype.card X ≤ N → Fintype.card L ≤ 2^q →
    (∀ j, CBound ζ (a.P j) 1) → CBound ζ S.U σ → CBound ζ S.V σ →
    S.lift Z₀ = a.target →
    ∀ (d : ℕ) (w : ℕ → ℂ) (ρ : ℕ), (∀ j ≤ d, CWeak ζ ρ (w j)) →
      CRate ζ f (poly a.target d w) (d*p+u) (polyH τ ρ d)
omit [DecidableEq X] [DecidableEq I] in
theorem cap_mono [Nonempty X] [Nonempty I] (e : Fintype.card I * Fintype.card X ≤ N) :
    ceiling c q b (Fintype.card X) (Fintype.card I) τ ≤ ceiling c q b N N τ := by
  have x := (Nat.le_mul_of_pos_left _ (Fintype.card_pos (α:=I))).trans e
  have i := (Nat.le_mul_of_pos_right _ (Fintype.card_pos (α:=X))).trans e
  apply tower.mono
  omega

theorem ordinary (bc : Bound c) (hq : c ≤ q) (hb : 1 ≤ b)
    (g : Fintype.card D ≤ 2^b) (hm : 2 ≤ m) (hm' : m ≤ 2^(q/4)) (val : G.Valid ζ m)
    (hn : 1 ≤ L) (s : Supply ζ f c q (reserve c q b * N) A τ)
    (hw : Calls ζ f G q b L τ) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K),
    0 < Fintype.card K ∧ Fintype.card K ≤ reserve c q b ∧
    Engine ζ (f.prod (Flag.flat K)) G q N (Shared.rate c q b L A+1) 0 τ
      (ceiling c q b N N τ) := by
  obtain ⟨K,fk,dk,pos,le,bk⟩ := bc q b hq hb _ G g
  refine ⟨K,fk,dk,pos,le,?_⟩
  intro I X J' _ _ _ _ _ _ _ S Z₀ a bound card light hU hV _ d w ρ h
  have z := bk ζ m hm hm' val _ _ _ S Z₀ a card light
  have v := z.rate J f L A τ hn hU hV (fun W _ _ M size sp =>
    s W M (size.trans (Nat.mul_le_mul le bound)) sp) hw
  rw [add_zero]
  apply (Taylor.hraw_copies (v.grow (cap_mono bound)) d w h).fold.grow
  unfold polyH
  ring_nf
  omega

theorem direct (f : Flag J) (N : ℕ) : Supply ζ f c q N (2^(c*q)) τ :=
  fun _ _ _ _ _ s _ h => ((s.happlies h).rate _ le_rfl).grow
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

def adjustH (t h : ℕ) := t + h*(2*t+1)

theorem correction (bc : Bound c) (hq : c ≤ q) (hb : 1 ≤ b)
    (g : Fintype.card D ≤ 2^b) (hm : 2 ≤ m) (hm' : m ≤ 2^(q/4)) (val : G.Valid ζ m)
    (N : ℕ) (hn : 1 ≤ L) (hn' : 1 ≤ L') (hw : Calls ζ f G q b L τ)
    (ex : Calls ζ (Flag.flat Unit) G q b L' τ) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K),
    0 < Fintype.card K ∧ Fintype.card K ≤ reserve c q b ∧
    Engine ζ (Flag.flat (J × K)) G q N
      (Shared.rate c q b L (2^(c*q)) + f.len)
      (f.len*(Shared.rate c q b L (2^(c*q)) + Shared.rate c q b L' (2^(c*q))+3))
      τ (adjustH (ceiling c q b N N τ) f.len) := by
  obtain ⟨K,fk,dk,pos,le,bk⟩ := bc q b hq hb _ G g
  refine ⟨K,fk,dk,pos,le,?_⟩
  intro I X J' _ _ _ _ _ _ _ S Z₀ a bound card light hU hV eq d w ρ h
  have z := bk ζ m hm hm' val _ _ _ S Z₀ a card light
  have v := z.paid J f L (2^(c*q)) τ hn hU hV le_rfl hw
  rw [eq] at v
  have e := z.rate Unit (Flag.flat Unit) L' (2^(c*q)) τ hn' hU hV (direct _ _) ex
  have cap := cap_mono (τ:=τ) (c:=c) (q:=q) (b:=b) bound
  apply ((Taylor.hcopies (v.grow cap) ((CRate.flat_iff.mpr e).grow cap) d w h).mono
    (by unfold Taylor.cost;exact le_of_eq (by ring))).grow
  unfold polyH adjustH
  ring_nf
  omega
end RowBatch
end
end Sharp.Abel
