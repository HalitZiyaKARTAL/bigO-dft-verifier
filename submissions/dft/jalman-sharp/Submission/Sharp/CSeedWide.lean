import Submission.Sharp.CClosureBase
import Submission.Sharp.CWideSparse
import Submission.Sharp.CStrip

set_option autoImplicit false

set_option maxHeartbeats 600000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4096

/-! # Choose the initial Fourier block size by balancing the unused axes -/
namespace Sharp.Abel.Product.Plan
open scoped Classical
open Finset
open Sharp.Abel.Shared

noncomputable section
attribute [local irreducible] tower
variable {X : Type} [Fintype X] [DecidableEq X]

variable [AddCommGroup X]
variable {w : ℕ} {M n r c s b t u : ℕ}
open Filter

namespace Seed
def width (k : ℕ) := 1+4*k

theorem cutoff :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ M ≤ n.log2, (9*M^6*M^3)^2 ≤ n := by
  have X := Poly.self Nat.log2
  obtain ⟨N,h⟩ := eventually_atTop.mp
    ((((Poly.const Nat.log2 9).mul (X.pow 6)).mul (X.pow 3)).pow 2).small
  exact ⟨N,fun n hn M hm => le_trans (show (9*M^6*M^3)^2 ≤ (9*n.log2^6*n.log2^3)^2
    by gcongr) (h n hn)⟩

theorem choose (hm : 2 ≤ M) (h : (9*M^6*M^3)^2 ≤ n) :
    ∃ r : ℕ, 1 ≤ r ∧ 9*M^6 ≤ r ∧ r*M^3 ≤ n.sqrt ∧ n ≤ 4*r*r*M^6 := by
  let r := n.sqrt/M^3
  have hp : 0 < M := by omega
  have hd : 0 < M^3 := pow_pos hp _
  have he : 9*M^6 ≤ r :=
    (Nat.le_div_iff_mul_le hd).mpr (Nat.le_sqrt.mpr (by rw [←pow_two];exact h))
  have hr : 1 ≤ r := le_trans (Nat.mul_pos (by decide) (pow_pos hp _)) he
  refine ⟨r,hr,he,Nat.div_mul_le_self _ _,?_⟩
  have a : n.sqrt + 1 ≤ (r+1)*M^3 := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self r)
  have b := a.trans (Nat.mul_le_mul_right _ (show r+1 ≤ 2*r by omega))
  exact (Nat.lt_succ_sqrt' n).le.trans ((Nat.pow_le_pow_left b 2).trans (le_of_eq (by ring)))

theorem small_batch (hm : 2 ≤ M) (hr : 1 ≤ r) (he : 9*M^6 ≤ r)
    (h : n ≤ 4*r*r*M^6) (l : 2*(r*r)*u ≤ n) :
    width u ≤ r ∧ (width u).sqrt+1 ≤ 4*M^3 := by
  have a : u ≤ 2*M^6 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*(r*r) by have : 0 < r := hr; positivity)
    exact (l.trans h).trans (le_of_eq (by ring))
  have hp : 0 < M := by omega
  have b := pow_pos hp 6
  have c : width u ≤ 9*M^6 := by unfold width;omega
  refine ⟨c.trans he,?_⟩
  have t := Nat.sqrt_le_sqrt (c.trans (le_of_eq (show 9*M^6=(3*M^3)^2 by ring)))
  rw [Nat.sqrt_eq'] at t
  have := pow_pos hp 3
  omega

theorem price (hm : 2 ≤ M) (hr : 1 ≤ r)
    (b : (width u).sqrt+1 ≤ 4*M^3) (l : r*M^3 ≤ n.sqrt)
    (a : w ≤ M*(2*(r*r)*(2*M))) (d s : ℕ) :
    d*r*((width u).sqrt+1)+s*M^2*(w.sqrt+1) ≤ (4*d+3*s)*(n.sqrt+1) := by
  have c := Nat.sqrt_le_sqrt (a.trans (le_of_eq (show M*(2*(r*r)*(2*M))=(2*M*r)^2 by ring)))
  rw [Nat.sqrt_eq'] at c
  have k : w.sqrt+1 ≤ 3*M*r := by have := Nat.mul_pos (show 0<M by omega) hr; nlinarith
  linarith only [Nat.mul_le_mul_left (d*r) b,Nat.mul_le_mul_left (s*M^2) k,
    Nat.mul_le_mul_left (4*d+3*s) (l.trans (Nat.le_succ _))]
end Seed
end
end Sharp.Abel.Product.Plan

-- Sharp.CSeedWide
namespace Sharp.Abel.Product.Plan
open scoped Classical
open Finset
open Sharp.Abel.Shared
open OAI.PowerSaving (knot)
noncomputable section
attribute [local irreducible] tower
variable {X : Type} [Fintype X] [DecidableEq X]

variable {ζ : ℂ} [AddCommGroup X]
variable {v w : ℕ} {M n m r z c b : ℕ}
open tower
namespace Seed
variable {e d : ℕ} {U : Profile M}

def WideAt (d e : ℕ) :=
  ∀ (ζ : ℂ) (m r b : ℕ), 1 ≤ b → b ≤ r → r*r ≤ m →
    ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
      (B : Sq X), Fintype.card X ≤ 2^b → b*(r*r) ≤ m →
      CBound ζ B m → B * B = 1 →
      CBatch ζ (tensor fun _ : Fin (r*r) => B)
        (d*r*(b.sqrt+1)) (tower e (m+2)) (tower e (m+2)) (tower e (m+2))

theorem wide_at : ∃ d e, 1 ≤ d ∧ WideAt d e := by
  obtain ⟨d,e,k,h⟩ := wide_bound
  refine ⟨d,e,k,?_⟩
  intro ζ m r b hb hbr hr X fx dx nx B cap dim bd sq
  have v : Fintype.card (Fin (r*r) → X) ≤ 2^m := by
    rw [Fintype.card_fun,Fintype.card_fin]
    apply (Nat.pow_le_pow_left cap _).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) dim
  have w := h ζ m r b hb hbr hr (fun _ => X) (fun _ => B) v
    (fun _ => cap) (fun _ => bd) (fun _ => sq)
  exact CBatch.price w Nat.lt_two_pow_self.le le_rfl

theorem card (U : Profile M) : Fintype.card (Switch.Wire (Space U)) ≤ 2^width (bits U) := by
  have h := size_upper U
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool]
  unfold width
  rw [show 4*bits U = 2*bits U + 2*bits U by omega,pow_add,pow_one,pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h h)

def tagBits (e n : ℕ) := tower e (tower 16 (n+2) + 2)
def weight (e n r a M : ℕ) := r*r*(2*a+order M) + tagBits e n + r*r*order M

theorem batch (hw : WideAt d e) (k : M ≤ n) (hU : bits U ≤ n)
    (hr : r*r ≤ n) (hb : width (bits U) ≤ r) :
    Bill ((2*(r*r)) • U) (d*r*((width (bits U)).sqrt+1))
      (tagBits e n + r*r) (tagBits e n) (weight e n r (bits U) M) := by
  have ma : CBound (knot (order M)) (tone U).matrix (order M) := (valid U).2
  have c := card U
  have l := hU.trans (dim n)
  have h := (Nat.le_mul_self r).trans (hr.trans (dim n))
  have m := fct (mul' (tower.const 2 _) (k.trans (dim n)))
  have uv : CBound (knot (order M)) (Switch.W (tone U)) (tower 16 (n+2)) :=
    (Switch.bound (tone U) ma (size_upper U)).grow
      (elevate (add' (mul' (tower.const 2 _) l) m) (by decide))
  have v := hw _ (tower 16 (n+2)) r (width (bits U)) (Nat.le_add_right ..) hb
    (elevate (hr.trans (dim n)) (by decide)) _ (Switch.W (tone U)) c
    (elevate (mul (hb.trans h) (hr.trans (dim n))) (by decide)) uv (Switch.square _)
  have z := Switch.strip_profile _ (size_upper U) ma (standard U) v
  change Bill ((2*Fintype.card (Fin (r*r))) • U) _ _ _ _ at z
  rw [Fintype.card_fin] at z
  exact z
end Seed
end
end Sharp.Abel.Product.Plan
