import Submission.Sharp.HRate
import Submission.Sharp.SweepBand

set_option autoImplicit false

set_option maxHeartbeats 900000
set_option maxRecDepth 5500

-- Sharp.HSweepCalls
namespace Sharp.Schedule.Sweep
open Finset Clock
open scoped Matrix Kronecker
noncomputable section
variable {n h k j w : ℕ}
variable {X : Type} [Fintype X] [DecidableEq X] {V : Fin n → Mat X}
variable (sq : ∀ i, V i * V i = 1) (comm : ∀ i j, V i * V j = V j * V i)
variable {τ σ : ℕ}

def HCalls {I : Type} [Fintype I] [DecidableEq I] (f : Flag I) (V : Fin n → Mat X) (D p τ : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W], Fintype.card W ≤ 2^n →
    ∀ P : Fin n → Matrix W W ℚ,
    (∀ j, Sparse (P j) 1) → (∀ j, HBound (P j) 0) →
    (∀ i j, P i * P j = P j * P i) → (∀ i, P i * P i = 0) →
    ∀ d, d ≤ D → ∀ c : ℕ → ℚ, (∀ j ≤ d, Weak (top n).factorial (c j)) →
      HRate f (poly (∑ j, P j ⊗ₖ V j) d c) p τ

theorem hletter (b : Bool) (h : ℕ) (i : Fin n) : HBound (letter b h i) 0 := by
  intro x y
  cases b <;> simp [letter,atom] <;> split <;> first | exact Weak.one | exact Weak.zero
variable {a : ℕ}

theorem hconn_cheap (n h a : ℕ) (X : Type) [Fintype X] [DecidableEq X] :
    HCircuit (conn n h a X) 0 0 := by
  apply HCircuit.cheap (t:=0) (by intro x y; simp only [conn,Matrix.of_apply]; split <;> first | exact Weak.one | exact Weak.zero)
  intro p q r h k
  simp [conn] at h k
  exact Prod.ext (Subtype.ext (h.1.symm.trans k.1)) (h.2.symm.trans k.2)

theorem hexpand_cost {I : Type} [Fintype I] [DecidableEq I] {f : Flag I}
    {A : Mat (Low n a)} (c : HFlagged f (twist V A) k τ) (h : ℕ) :
    HFlagged f (twist V (expand h A)) k τ := by
  rw [twist_expand]
  have cost (a b : ℕ) : HFlagged f (conn n a b X) 0 0 := by
    simpa using (hconn_cheap n a b X).flag f
  simpa using (cost h a).mul (c.mul (cost a h))
variable {I : Type} [Fintype I] [DecidableEq I] {f : Flag I} {d p : ℕ}

include sq comm in
theorem hcall (supply : HCalls f V d p τ) (b : Bool) (h : ℕ) (le : k ≤ d) (c : ℕ → ℚ)
    (hc : ∀ j ≤ k, Weak (top n).factorial (c j)) :
    HRate f (twist V (poly (direction b n h) k c)) p τ := by
  rw [twist_poly sq comm,twist_direction sq comm]
  exact supply (Low n h) (low_card n h) _ (letter_sparse b h) (hletter b h) (letter_comm b h) (letter_sq b h) _ le _ hc
include sq comm in
theorem hchain_cost {A B : Mat (Low n h)} (b : Bool)
    (ha : HFlagged f (twist V A) k τ) (hb : HFlagged f (twist V B) j σ) :
    HFlagged f (twist V (chain b A B)) (k+j) (τ+σ) := by
  cases b
  · rw [chain,ite_eq_right (by decide),twist_mul sq comm,add_comm,add_comm τ]
    exact hb.mul ha
  · rw [chain,ite_eq_left rfl,twist_mul sq comm]
    exact ha.mul hb
include sq comm in
theorem hsweep_cost (supply : HCalls f V d p τ) (pw : 0<w) (le : w≤d) (b : Bool) (h : ℕ)
    (c : ℕ → ℚ) (hc : ∀ j ≤ h, Weak (top n).factorial (c j)) :
    HFlagged f (twist V (poly (direction b n h) h c))
      (Fintype.card I * (volume n w h * Fintype.card X) * (2*p+1)) ((h+1)*(2*τ)) := by
  induction h using Nat.strong_induction_on generalizing c with
  | h h ih =>
    by_cases z : h < w
    · apply ((hcall sq comm supply b h (z.le.trans le) c hc).proof.grow
        (show τ ≤ (h+1)*(2*τ) from (by rw [add_mul,one_mul];omega))).mono
      rw [volume_end z,Fintype.card_prod]
      exact Nat.mul_le_mul_left _ (by omega)
    have wh : w≤h := by omega
    have r := hexpand_cost (ih (h-w) (by omega) (fun i => c (w+i)) (fun j hj => hc _ (by omega))) h
    have q : HRate f (twist V ((direction b n h)^w)) p τ := by
      rw [as_poly]
      exact hcall sq comm supply b h le _ (by intro j _; split <;> first | exact Weak.one | exact Weak.zero)
    have a := hcall sq comm supply b h (show w-1 ≤ d by omega) c (fun j hj => hc _ (by omega))
    rw [blocked pw wh,twist_add]
    apply ((a.proof.add (hchain_cost sq comm b q.proof r)).grow (by
      have x := Nat.mul_le_mul_right (2*τ) (show h-w+1 ≤ h by omega)
      rw [add_mul h,one_mul]
      omega)).mono
    rw [volume_step pw wh,Fintype.card_prod]
    exact le_of_eq (by ring)
end
end Sharp.Schedule.Sweep

-- Sharp.HSweepBand
namespace Sharp.Schedule.Sweep
open Finset Clock
open scoped Matrix Kronecker
noncomputable section
variable {n h k j w : ℕ}
variable {X : Type} [Fintype X] [DecidableEq X] {V : Fin n → Mat X}
variable (sq : ∀ i, V i * V i = 1) (comm : ∀ i j, V i * V j = V j * V i)
variable {τ : ℕ}

def sweepH (n τ : ℕ) := 3*((top n+1)*(2*τ))

def HBand (B : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∀ (X : Type) [Fintype X] [DecidableEq X] (V : Fin n → Mat X),
    (∀ i, V i * V i = 1) → (∀ i j, V i * V j = V j * V i) →
    ∀ (I : Type) [Fintype I] [DecidableEq I] (f : Flag I) (p τ : ℕ),
    HCalls f V (B*(n.sqrt+1)) p τ →
    HRate f ((1 : Mat (Finset (Fin n))) ⊗ₖ word V (List.finRange n)) (B*(p+1)) (sweepH n τ)

theorem hsign (j : ℕ) : Weak 0 ((-1:ℚ)^j) :=
  (Weak.one (t:=0)).neg.pow j |>.mono (by simp)

theorem hfac (j : ℕ) (e : j ≤ top n) : Weak (top n).factorial ((j.factorial:ℚ)⁻¹) :=
  (Weak.cast j.factorial).inv.mono (Nat.factorial_le e)
variable {I : Type} [Fintype I] [DecidableEq I] {f : Flag I} {p d : ℕ}

include sq comm in
theorem hsweep_price (supply : HCalls f V d p τ) (le : width n ≤ d) :
    HFlagged f (sweep V (top n))
      (Fintype.card I * (2^n*Fintype.card X) * (24*(p+1))) (sweepH n τ) := by
  let cost := Fintype.card I * (volume n (width n) (top n) * Fintype.card X) * (2*p+1)
  have z : HFlagged f (twist V (below n (top n))) cost ((top n+1)*(2*τ)) := by
    rw [below_series]
    exact hsweep_cost sq comm supply (width_pos n) le true _ _ hfac
  have t : HFlagged f (twist V (below n (top n))ᵀ) cost ((top n+1)*(2*τ)) := by
    rw [below_series,← transpose_poly]
    exact hsweep_cost sq comm supply (width_pos n) le false _ _ hfac
  have r : HFlagged f (twist V (inverseBelow n (top n))) cost ((top n+1)*(2*τ)) := by
    rw [inverse_series]
    exact hsweep_cost sq comm supply (width_pos n) le true _ _ (fun j e =>
      ((hsign j).mul (hfac j e)).mono (by omega))
  have g : HFlagged f (twist V (signs n (top n))) 0 0 := by
    rw [sign_eq sq comm]
    exact HFlagged.diagonal _ (fun p => hsign _)
  apply ((((z.mul g).mul t).mul r).grow (by unfold sweepH; omega)).mono
  have a := Nat.mul_le_mul_left (Fintype.card I * Fintype.card X * (2*p+1)) (volume_bound n)
  have b := Nat.zero_le (Fintype.card I * 2^n * Fintype.card X)
  unfold cost
  linarith only [a,b]
omit [DecidableEq X] in
theorem hfill {A : Mat X} (h : HFlagged f ((1 : Mat (Core n)) ⊗ₖ A) k τ) :
    HFlagged f ((1 : Mat (Cube n)) ⊗ₖ A) (2*k) τ := by
  obtain ⟨e⟩ : Nonempty (Cube n ↪ (Fin 2 × Core n)) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa [Cube,Fintype.card_finset,Fintype.card_prod] using central_bound n
  let w := fun a : Cube n × X => ((e a.1).1,(e a.1).2,a.2)
  have inj : Function.Injective w := by
    intro a b h
    simp [w] at h
    exact Prod.ext (e.injective (Prod.ext h.1 h.2.1)) h.2.2
  have g := (h.copies (Fin 2)).submatrix w w inj
  rw [Fintype.card_fin] at g
  apply g.of_eq
  ext ⟨p,x⟩ ⟨q,y⟩
  by_cases eq : p=q
  · subst q
    simp [w]
  have e' : (e p).1 ≠ (e q).1 ∨ (e p).2 ≠ (e q).2 := by
    by_contra! bad
    exact eq (e.injective (Prod.ext bad.1 bad.2))
  rcases e' with ne|ne <;> simp [w,Matrix.one_apply,ne,eq]

theorem hband : ∃ B, 1 ≤ B ∧ HBand B := by
  refine ⟨48,by decide,?_⟩
  intro n hn X fx dx V sq comm I fi di f p τ supply
  have s := hsweep_price sq comm supply (show width n ≤ 48*(n.sqrt+1) by unfold width; omega)
  have r := s.submatrix coreOut coreIn coreIn_inj
  rw [central_product sq comm] at r
  apply (hfill r).rate
  simp only [Fintype.card_prod,Cube,Fintype.card_finset,Fintype.card_fin]
  exact le_of_eq (by ring)
end
end Sharp.Schedule.Sweep
