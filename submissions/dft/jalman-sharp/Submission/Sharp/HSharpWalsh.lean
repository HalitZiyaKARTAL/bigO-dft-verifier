import Submission.Sharp.HBatchLadder

set_option autoImplicit false

namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {n m l : ℕ}

set_option synthInstance.maxSize 1024
variable {τ : ℕ}
open Filter
variable {p t b e u v r : ℕ}

attribute [local irreducible] tower
theorem hfinish_odd (v : HBatch (m/2) p (m/2) 1 τ) :
    HCircuit (walsh m) (2^m*(2*p+2*p+2)) (τ+τ) := by
  have y := HBatch.combine v v le_rfl le_rfl
  rw [←two_mul] at y
  have r : HRate (Flag.flat Unit) (walsh (2*(m/2))) (2*p+2*p) (τ+τ) :=
    y.rate _ (by simp)
  have w := Walsh.hodd (n:=m) r (by omega) rfl
  simpa using HRate.asUnit.mp w

theorem hsquare_root : ∃ A e : ℕ, 1 ≤ A ∧ ∀ m : ℕ,
    HCircuit (walsh m) (2^m * m.sqrt * A) (tower e (m+2)) := by
  obtain ⟨b,e,p⟩ := hcheap_batch 8 (by decide)
  let t := 8*(b+1)
  have pos : 1 ≤ t := by unfold t;omega
  refine ⟨t,e+17,pos,?_⟩
  intro M
  let F := tower (e+2) (M+2)
  have bigF : 2 ≤ F := tower.elevate (tower.const 2 _) (by omega)
  have pf : 1 ≤ F := by omega
  suffices w : ∀ m ≤ M, HCircuit (walsh m) (2^m * m.sqrt * t) (fuel F m 0) by
    have u := fuel.upper (τ:=0) (le_refl (tower (e+2) (M+2)))
    rw [capBits,zero_add,mul_one] at u
    exact (w M le_rfl).grow u
  intro m bound
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases small : m < 2
    · by_cases e : m = 0
      · subst m
        exact (HCircuit.cheap (HBound.walsh _) (by intros;apply Subsingleton.elim)).mono (Nat.zero_le _)
      have e : m = 1 := by omega
      subst m
      apply (HCircuit.dense (HBound.walsh _)).mono
      simp only [Fintype.card_finset,Fintype.card_fin,Nat.sqrt_one,pow_one,mul_one]
      unfold t
      omega
    have h : HBefore (m/2) t (fuel F (m/2) 0) :=
      fun j e => (ih j (by omega) (by omega)).grow (fuel.mono pf (by omega))
    have v := hfinish_odd (m:=m) (p (m/2) t _ (by omega) pos h)
    rw [mul_assoc]
    apply (v.mono (Nat.mul_le_mul_left _ (half_price m b (by omega)))).grow
    have l : tower e (m/2+2) ≤ F := tower.both (by omega) (by omega)
    apply le_trans _ (fuel.next (τ:=0) pf (show m/2 < m by omega) bigF l)
    unfold capBits
    omega
end
end Sharp
