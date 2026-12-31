import Submission.Sharp.CSeedWide

set_option autoImplicit false

namespace Sharp.Abel.Product.Plan
open scoped Classical
open Finset
open Sharp.Abel.Shared

noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4096
attribute [local irreducible] tower

variable {v w : ℕ} {M n m q r z s t : ℕ}
open tower
namespace Seed
variable {e d : ℕ} {U V W : Profile M}

theorem finish (hw : WideAt d e) (sl : Slow s) (k : M ≤ n) (hm : 2 ≤ M)
    (hv : bits V = n) (hr : 1 ≤ r) (he : 9*M^6 ≤ r) (h : n ≤ 4*r*r*M^6)
    (l : r*M^3 ≤ n.sqrt)
    (a : V = (2*(r*r)) • U + W)
    (w : bits W ≤ M*(2*(r*r)*(2*M))) :
    let T := tower (e+s+60) (n+2)
    Bill V ((4*d+3*s)*(n.sqrt+1)) T T T := by
  have v : 2*(r*r)*bits U + bits W = n := by rw [← hv,a,bits_add,bits_scale]
  have hp : r ≤ n.sqrt := (Nat.le_mul_of_pos_right _ (pow_pos (show 0<M by omega) _)).trans l
  have hq := (Nat.le_sqrt.mp hp)
  have hu := (Nat.le_mul_of_pos_left (bits U) (Nat.mul_pos (by decide : 0 < 2)
    (Nat.mul_pos hr hr))).trans (show 2*(r*r)*bits U ≤ n by omega)
  obtain ⟨hb,hb'⟩ := small_batch hm hr he h (show 2*(r*r)*bits U ≤ n by omega)
  have z := (batch hw k hu hq hb).plain_right (sl M W _ le_rfl)
  have r' := ((standard ((2*(r*r)) • U)).kron (standard W)).eq a.symm
  have q := hq.trans (dim n)
  have x := hu.trans (dim n)
  have y := k.trans (dim n)
  have m := fct (mul' (tower.const 2 _) y)
  have i : tagBits e n ≤ tower (17+e) (n+2) :=
    tower.apply (add' (le_refl (tower 16 (n+2))) (tower.const 2 _)) e
  have j := add' (add' (mul' q (add' (mul' (tower.const 2 _) x) m)) i) (mul' q m)
  have t := tower.apply (add' (add ((show bits W ≤ n by omega).trans (dim n)) y) (tower.const 2 _)) s
  exact ((r'.batch (standard V) z).mono (price hm hr hb' l w d s)
    (elevate (add' i q) (by omega)) (elevate i (by omega))).grow (elevate (add' j t) (by omega))
end Seed

theorem initial : Initial := by
  obtain ⟨d,e,hp,hw⟩ := Seed.wide_at
  obtain ⟨s,hs,sl⟩ := slow
  obtain ⟨n₀,cut⟩ := Seed.cutoff
  refine ⟨4*d+3*s,e+s+60,n₀,by omega,?_⟩
  intro M V hm hn h
  obtain ⟨r,hr,he,l,a⟩ := Seed.choose hm (cut _ hn M h)
  obtain ⟨U,W,eq,w⟩ := Product.split V (2*(r*r)) (Nat.mul_pos (by decide) (Nat.mul_pos hr hr))
  exact Seed.finish hw sl (h.trans (Nat.log2_le_self _)) hm rfl hr he a l eq w
end
end Sharp.Abel.Product.Plan
