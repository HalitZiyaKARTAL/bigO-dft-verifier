import Submission.Sharp.MarkerPack

set_option autoImplicit false

/-! # A quantitative marker family for the recursive phase sum -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {m l : ℕ}

set_option synthInstance.maxSize 1024

open scoped Classical
namespace Cluster.Draw
variable {d : ℕ} {A : Type} [Fintype A] [Nonempty A]

theorem convert_tight {q m N kept lost starts : ℕ} (pos : 0 < q) (few : 128*(m-1) ≤ q)
    (many : q ≤ 128*m) (b : q^2 * lost ≤ m * ((m-1)*(64*N))) (e : q*starts=m*N)
    (h : starts ≤ kept + lost) : N ≤ 256*kept := by
  have low : 2*lost ≤ starts := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q^2 by positivity)
    rw [mul_left_comm,pow_two,mul_assoc q q starts,e]
    calc
      _ ≤ 2 * (m*((m-1)*(64*N))) := by rw [← pow_two]; exact Nat.mul_le_mul_left _ b
      _ = 128*(m-1) * (m*N) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ few
  have z : starts ≤ 2*kept := by omega
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ ≤ 128*m*N := Nat.mul_le_mul_right _ many
    _ = q*(128*starts) := by rw [mul_left_comm q, e,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem isolate_tight (T : Type) [Fintype T] [DecidableEq T] [Zero T] [One T]
    {F : A → Choice d} (h : Bounded (Fintype.card T) F) :
    ∃ p : Isolation d T, Fintype.card (Grid d T) ≤ 256*p.source.card := by
  let q := Fintype.card T^d
  let l := draws (Fintype.card T) d
  obtain ⟨g,b⟩ := choose_draws T h
  let U : Fin l → Choice d := F ∘ g
  have pos : 0 < q := pow_pos Fintype.card_pos _
  have few : 128*(l-1) ≤ q := by change 128*(q/128+1-1) ≤ q; omega
  have many : q ≤ 128*l := by change q ≤ 128*(q/128+1); omega
  have small : Fintype.card (Fin l) ≤ q := by rw [Fintype.card_fin]; omega
  have raw : q * (∑ i, (cylinder (0:T) (sites (U i))).card) =
      l * Fintype.card (Grid d T) := by
    have e (i : Fin l) : q * (cylinder (0:T) (sites (U i))).card =
        Fintype.card (Grid d T) := by
      simpa [q] using cylinder_count (0:T) (sites (U i))
    rw [mul_sum]
    simp only [e,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have den := convert_tight pos few many b raw (losses T U)
  let W := survivors T U
  have ok (x : W) := kept_move (valid_owner x)
  have u : (univ.image U).card ≤ Fintype.card T ^ d := card_image_le.trans (by rwa [card_univ])
  let active : W → (univ.image U) :=
    fun x => ⟨U (owner x), mem_image_of_mem U (mem_univ (owner x))⟩
  refine ⟨⟨univ.image U,W,⟨destination,inject⟩,active,ok,unique_edge,u,?_⟩,den⟩
  change Fintype.card (Grid d T) ≤ 10000 * (survivors T U).card
  omega
end Cluster.Draw

namespace Abel
open Cluster Marker Majority

theorem marker (q : ℕ) (h : 1 ≤ q) :
    ∃ f : Marker.Family (Slot q) q,
      Fintype.card (Walsh.Bits (Slot q)) ≤ 256*Fintype.card f.Source := by
  let _ : Nonempty (Choice q) := ⟨id⟩
  obtain ⟨p,b⟩ := Draw.isolate_tight (ZMod 2) ((Draw.independent_bound h).mono
    (show Fintype.card (ZMod 2) ≤ 4 by rw [ZMod.card]; decide))
  let f : Marker.Family (Slot q) q :=
    { Id := p.family, pick := fun j => Marker.pick h j.val,
      count := by simpa [ZMod.card] using p.count
      Source := p.source, src := Function.Embedding.subtype _, dst := p.target,
      bound := by simpa using p.bound
      isolate := Marker.exposed h p }
  exact ⟨f,by simpa [f] using b⟩
end Abel
end
end Sharp
