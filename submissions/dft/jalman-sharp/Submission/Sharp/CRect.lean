import Submission.Sharp.CRowArray

set_option autoImplicit false

namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {J : Type} {m : ℕ}

set_option synthInstance.maxSize 1024
variable {τ σ : ℕ}
variable {ζ : ℂ}
variable [Fintype J] [DecidableEq J] {q b r : ℕ}

namespace RowBatch
open Sharp.Abel.Schedule
variable {g p u C : ℕ} {f : Flag J}
open Sharp.Abel.Shared
variable {D : Type} [AddCommGroup D] [Fintype D] [DecidableEq D] {G : Tone D} {L : ℕ}

open Sharp.Abel.Schedule.Sweep

set_option synthInstance.maxSize 4096
variable {B z H : ℕ}

def rectH (C B g r τ : ℕ) := stages C r*(g+caseH B g τ)

theorem rectangle (sh : ShortAt ζ C) (sw : CBand ζ B) (hr : 1 ≤ r)
    (eng : Engine ζ f G q (2^window g (C*r*r) (r*r) b) p u σ τ)
    (ca : Fintype.card (GroupAt D q 0) ≤ 2^b)
    (cap : CBound ζ (mainTone G q).matrix m) (big : sizeH g (C*r*r) (r*r) b m ≤ σ)
    (hq : C*r ≤ q) (cnt : g*2^(2*(C*r)) ≤ 2^q)
    (pi : 0 < Fintype.card J) (ci : Fintype.card J ≤ 2^z) (li : f.len ≤ H) :
    CBatch ζ (tensor fun _ : Fin g × Fin (r*r) => Switch.W (mainTone G q))
      (priceAt C B g r p u) (z+g+C*r*r*g) H (rectH C B g r τ) := by
  obtain ⟨L,fl,dl,S,pos,sz,len,mass,val,eq⟩ :=
    sh r hr _ (letters G (r*r) q) (square (Switch.square _)) (commute _)
  have v := hrepeat_cost S _ pos mass len
    (fun z hz => ⟨(val z hz).1,(val z hz).2.1,cases_of sw eng ca cap big sz hq cnt (val z hz)⟩) eq
  unfold letters at v
  rw [all_sites] at v
  refine ⟨(J × Finset (Fin g)) × (Fin g → L),_,_,_,?_,?_,?_,v.fold.uncurry⟩
  · simp only [Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,Fintype.card_fun]
    exact Nat.mul_pos (Nat.mul_pos pi (Nat.two_pow_pos _)) (pow_pos pos _)
  · simp only [Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,Fintype.card_fun]
    rw [pow_add,pow_add,pow_mul _ (C*r*r)]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ ci) (Nat.pow_le_pow_left sz _)
  · change f.len*1*1 ≤ H
    simpa using li
end RowBatch
end
end Sharp.Abel
