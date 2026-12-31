import Submission.Sharp.CBatch
import Submission.Sharp.CSharing
import Submission.Sharp.CProductFallback

set_option autoImplicit false

namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {I J : Type} {n l : ℕ}

set_option synthInstance.maxSize 1024
variable {τ : ℕ}
variable {ζ : ℂ}
open OAI.PowerSaving (knot)

variable [Fintype I] [DecidableEq I] {t e a b h M : ℕ}

namespace Product
variable {v : Profile M} {K : Type} [Fintype K] [DecidableEq K] {f : Flag K}

variable {z H q u L C : ℕ}
open Sharp.Abel.Shared

def child (v : Profile M) (q i : ℕ) := (q*q) • (count q i • v)

theorem child_bits (v : Profile M) (q i : ℕ) :
    bits (child v q i) = Shared.width q (bits v) i := by
  rw [child,bits_scale,bits_scale,Shared.width]

theorem child_rep (v : Profile M) (q i : ℕ) :
    Rep (cells (tone v) q i) (child v q i) := by
  have h := ((standard v).tensor (Fin (count q i))).tensor (Rows q)
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  exact h

theorem synchronize (U : ℕ → Type) [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    (D : ∀ i, Sq (U i)) (c : ℕ → ℕ) (N : ℕ)
    (r : ∀ i < N, CBatch ζ (D i) (c i) z H τ) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (f : Flag I),
      0 < Fintype.card I ∧ Fintype.card I ≤ 2^(N*z) ∧ f.len ≤ 1+N*H ∧
        ∀ i < N, CRate ζ f (D i) (c i) τ := by
  induction N with
  | zero =>
    refine ⟨Unit,_,_,Flag.flat Unit,Fintype.card_pos,by simp,by simp [Flag.flat],?_⟩
    intro i h;omega
  | succ n ih =>
    obtain ⟨I,fi,di,f,hf,sf,lf,rf⟩ := ih fun i h => r i (by omega)
    obtain ⟨J,fj,dj,g,hg,sg,lg,rg⟩ := r n (by omega)
    refine ⟨I × J,_,_,f.join g,?_,?_,?_,?_⟩
    · rw [Fintype.card_prod];exact Nat.mul_pos hf hg
    · rw [Fintype.card_prod,Nat.succ_mul,pow_add];exact Nat.mul_le_mul sf sg
    · rw [Nat.succ_mul,← add_assoc]
      exact Nat.add_le_add lf lg
    · intro i h
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|l
      · subst i;exact rg.joinRight f
      · exact (rf i l).joinLeft g

theorem children (h : bits v ≤ b)
    (r : ∀ i ≤ rounds q, Bill (child v q i) (L*((bits (child v q i)).sqrt+1)) z H τ) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (f : Flag I),
      0 < Fintype.card I ∧ Fintype.card I ≤ 2^((rounds q+1)*z) ∧ f.len ≤ 1+(rounds q+1)*H ∧
        Calls (knot (order M)) f (tone v) q b L τ := by
  obtain ⟨I,fi,di,f,hf,sf,lf,g⟩ := synchronize (fun i => Space (child v q i))
    (fun i => (tone (child v q i)).matrix)
    (fun i => L*((bits (child v q i)).sqrt+1)) (rounds q+1)
    (fun i e => r i (Nat.le_of_lt_succ e))
  refine ⟨I,fi,di,f,hf,sf,lf,?_⟩
  intro i hi
  apply ((child_rep _ _ _).toRate (g i (Nat.lt_succ_of_le hi))).mono
  rw [child_bits,Shared.width,Shared.width]
  gcongr

theorem slow_calls (s : Slow C) (h : bits v ≤ b)
    (a : ∀ i ≤ rounds q, Shared.width q b i ≤ n) (t : tower C (n+M+2) ≤ τ)
    (f : Flag I) :
    Calls (knot (order M)) f (tone v) q b (C*M^2) τ := by
  intro i hi
  have l : bits (child v q i) ≤ Shared.width q b i := by
    rw [child_bits,Shared.width,Shared.width]
    gcongr
  have u := (s M _ _ l).grow ((tower.mono C (by gcongr;exact a i hi)).trans t)
  exact (child_rep _ _ _).toRate ((CRate.asUnit.mp u).rate f le_rfl)
end Product
end
end Sharp.Abel
