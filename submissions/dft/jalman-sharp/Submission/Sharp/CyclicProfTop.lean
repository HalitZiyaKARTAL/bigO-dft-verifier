import Submission.Sharp.CyclicProfClose

set_option autoImplicit false

section
/-! # The homogeneous panel reduction gives the uniform mixed-radix chart -/
namespace Sharp.Uniform.Zed.Profile
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Sharp.Abel
open Finset Filter

noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 2600
variable {ι : Type} {b : Bench false ι} {M n : ι → ℕ} {j N₀ A : ℕ}

open Product.Plan (logsm)
variable {s : ι → Cyclic.Shape}

theorem room_columns (s : Cyclic.Shape) : 2^(2*s.N.log2) ≤ s.N*s.N := by
  have h := Nat.log2_self_le s.good.extent_pos.ne'
  rw [two_mul,pow_add]
  exact Nat.mul_le_mul h h

theorem column_price (A d : ℕ) :
    A*((2*d.log2).sqrt+1)*(d*(d*d)) ≤ d*(d.log2.sqrt+1)*(2*A)*(d*d) := by
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A (sqrt_double _))).trans
  exact le_of_eq (by ring)

theorem Achieves.chart (a : Achieves id) : ∃ j N₀, Cyclic.Chart j N₀ := by
  obtain ⟨A,j,N₀,_,e⟩ := a.unpack
  obtain ⟨K,p⟩ := eventually_atTop.mp (logTop.eventually (eventually_ge_atTop N₀))
  refine ⟨j,K,2*A,?_⟩
  intro ι b s g M word order knot low good large high
  have r : Radices b s M := ⟨g,word,good⟩
  let n i := 2*(s i).N.log2
  have width : b.PolyWord n := (WordIn.wc 2).mul (g.total.logarithm g.cap)
  have cap : Small b.size fun i => 2^n i :=
    (g.cap.mul g.cap).mono fun i => room_columns (s i)
  have l : ∀ i, (s i).N.log2 ≤ n i := fun _ => Nat.le_mul_of_pos_left _ (by decide)
  have z : Regime b r.block n j N₀ := ⟨r.data,width,cap,order,knot,low,r.good,
    fun i => (high i).trans (logsm j (l i)), fun i => (p _ (large i)).trans (l i),
    fun i => Nat.mul_le_mul_left 2 (r.size i)⟩
  let J i := (s i).N*(s i).N
  have y := g.total.mul g.total
  have live : ∀ i, 0 < J i :=
    fun i => Nat.mul_pos (s i).good.extent_pos (s i).good.extent_pos
  let _ : ∀ i, Nonempty (Fin (J i)) := fun i => ⟨⟨0,live i⟩⟩
  have h := e z (Space.fin y) fun i => room_columns (s i)
  exact ⟨J,y,live,(r.columns y h).mono (fun i => column_price _ _)⟩
end
end Sharp.Uniform.Zed.Profile

namespace Sharp.Cyclic
open Uniform.Zed

theorem chartOfPanel (h : ∃ C, 1 ≤ C ∧ Sharp.Uniform.Zed.Panel C) {j N₀ : ℕ} (s : Search j N₀) :
    ∃ j' N', Chart j' N' := by
  obtain ⟨_,_,panel⟩ := h
  exact (Sharp.Uniform.Zed.Profile.finish panel s).chart
end Sharp.Cyclic
end
