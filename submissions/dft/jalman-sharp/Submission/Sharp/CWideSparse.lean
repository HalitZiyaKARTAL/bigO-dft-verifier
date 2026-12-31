import Submission.Sharp.CAdj
import Submission.Sharp.Wide
import Submission.Sharp.CShort

set_option autoImplicit false

namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {X : Type} {m : ℕ}

set_option synthInstance.maxSize 1024

variable {ζ : ℂ}

namespace Star
attribute [local irreducible] tower

theorem wide_sparse {c : ℕ} (hc : 1 ≤ c) (h : ℕ) :
    ∃ p H : ℕ, 1 ≤ p ∧ ∀ (ζ : ℂ) (m r b : ℕ), 1 ≤ b → b ≤ r → r*r ≤ m →
      SparseCall ζ c h m r b p H := by
  obtain ⟨K,e,hK,ha⟩ := adj_bound
  refine ⟨1120*K*c,c+h+e+110,Nat.one_le_iff_ne_zero.mpr (by positivity),?_⟩
  intro ζ m r b hb hbr hr X fi di A sz small bd
  rcases isEmpty_or_nonempty X with emp|ne
  · exact (((CCircuit.dense bd).price (by simp)).mono le_rfl
      (tower.elevate (tower.one _) (by omega))).grow (tower.depth _ (by omega))
  let q := c*r*(b.sqrt+1)
  have hq : 1 ≤ q := by have : 0 < r := by omega
                        exact Nat.one_le_iff_ne_zero.mpr (by unfold q; positivity)
  have w := reduce_price bd small (sz.trans Nat.lt_two_pow_self.le) (ha q hq)
    (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have R : r ≤ tower 0 (m+2) := (Nat.le_mul_of_pos_right r (by omega : 0 < r)).trans
    (hr.trans (tower.dim m))
  have Q : q ≤ tower (c+6) (m+2) := tower.elevate
    (tower.mul' (tower.mul' (tower.const c _) R)
      (tower.add' (Nat.sqrt_le_self b |>.trans (hbr.trans R)) (tower.one _))) (by omega)
  have B := tower.apply (tower.add' Q (tower.const 2 _)) e
  have D := tower.twicePow Q
  have E := (Stars.extra_bound (2^q) (tower h (m+2))).trans
    (tower.apply (tower.add' (tower.add' D le_rfl) (tower.const 2 _)) _)
  have q0 := c+h+e+10
  have U : h ≤ c+h+e+10 := by omega
  apply (w.mono (le_of_eq (by unfold q; ring))
    (tower.elevate (tower.mul' E B) (by omega))).grow
  exact tower.elevate (height.all (tower.elevate D (by omega : c+6+1 ≤ c+h+e+10))
    (tower.elevate sz U) (tower.elevate B (by omega)) (tower.depth _ U)) (by omega)
end Star

theorem wide_bound :
  ∃ d e : ℕ, 1 ≤ d ∧ ∀ (ζ : ℂ) (m r b : ℕ), 1 ≤ b → b ≤ r → r*r ≤ m →
    ∀ (X : Fin (r*r) → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
      (B : ∀ i, Matrix (X i) (X i) ℂ),
      Fintype.card (∀ i, X i) ≤ 2^m →
      (∀ i, Fintype.card (X i) ≤ 2^b) →
      (∀ i, CBound ζ (B i) m) → (∀ i, B i * B i = 1) →
      CPrice ζ (batchTensor B) (d*r*(b.sqrt+1)) (tower e (m+2)) (tower e (m+2)) := by
  obtain ⟨c,h,hc,y⟩ := wide Schedule.complexShort
  obtain ⟨p,H,hp,w⟩ := Star.wide_sparse hc h
  obtain ⟨d,e,hd,z⟩ := y p H hp
  exact ⟨d,e,hd,fun ζ m r b i j k => z ζ m r b i j k (w ζ m r b i j k)⟩
end
end Sharp.Abel
