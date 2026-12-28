/- Charge Plan.total directly, using
   the same payment to bound the RAM word sizes and the finite prefix. -/
prelude
import Submission.CompactPrice
import Submission.FivePrograms

open Nat (le_trans le_of_lt le_of_eq le_refl le_mul_of_pos_left le_mul_of_pos_right
  mul_le_mul mul_le_mul_left mul_le_mul_right pow_le_pow_left pow_le_pow_right two_pow_pos)
open OAI.PowerSaving RAM Bench ReelKit Spectral Modulus
namespace Pro9.B10.Q64.Compact
set_option maxHeartbeats 1500000

def rate (n:Nat):=n*(lower (lg n)).sqrt*2^(69*star n)
def Within (W:Nat→Nat):Prop:=∃C:Nat,∀n,0<n→W n≤C*rate n

private theorem radical (x:Nat): 0<(lower x).sqrt ∧ lower x≤4*(lower x).sqrt^2:=by
  have h:=sq_h (lower x)
  have s:0<(lower x).sqrt:=by
    have p:=mass_pos x
    unfold mass at p
    apply Nat.pos_of_ne_zero
    intro e
    rw [e] at h
    have f:lower x=0:=by omega
    rw [f,Nat.mul_zero] at p
    omega
  refine ⟨s,le_trans (le_of_lt h) ?_⟩
  rw [show 4=2^2 by decide,←Nat.mul_pow]
  exact pow_le_pow_left (by omega) _

private theorem finite {W:Nat→Nat} {C:Nat}
    (h:Tail fun n=>W n≤C*rate n):Within W:=by
  obtain ⟨N,paid⟩:=h
  have cap (k:Nat):∃B:Nat,∀n<k,W n≤B:=by
    induction k with
    | zero=>exact ⟨0,by omega⟩
    | succ k ih=>
      obtain ⟨D,t⟩:=ih
      refine ⟨D+W k,fun n hn=>?_⟩
      by_cases a:n=k
      · subst n;exact Nat.le_add_left ..
      exact le_trans (t _ (by omega)) (Nat.le_add_right ..)
  obtain ⟨D,t⟩:=cap N
  refine ⟨C+D,fun n hn=>?_⟩
  by_cases a:N≤n
  · exact le_trans (paid a) (mul_le_mul_right _ (Nat.le_add_right ..))
  have pos:0<rate n:=Nat.mul_pos (Nat.mul_pos hn (radical _).1) (two_pow_pos _)
  exact le_trans (t _ (by omega)) (le_trans (Nat.le_add_left ..) (le_mul_of_pos_right _ pos))

theorem collect {W:Nat→Nat} {P:Nat}
    (h:Tail fun n=>W n≤P*n*(2^(13*star n)*budgetRoot n)):Within W:=by
  apply finite (C:=2*P)
  refine (h.and (far 2)).mono ?_
  rintro n ⟨paid,hn⟩
  have root:budgetRoot n≤2*2^(56*star n)*(lower (lg n)).sqrt:=by
    apply (Nat.pow_le_pow_iff_left (by decide:2≠0)).mp
    apply le_trans (sq_l _)
    rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm (2^2),Nat.mul_assoc]
    exact mul_le_mul (pow_le_pow_right (by decide) (by rw [star_step hn];omega))
      (radical _).2
  apply le_trans paid
  apply le_trans (mul_le_mul_left _ (mul_le_mul_left _ root))
  unfold rate
  rw [show 69*star n=13*star n+56*star n by omega,Nat.pow_add]
  exact le_of_eq (by ac0)

def Prices (d:Nat→Nat):Prop:=
  ∀{f:Nat→Nat}, (∀n,n≤f n ∧ f n≤2*n) → ∀a b:CostWitness, Within ((batchPlan d).total a b f)

private theorem dominated {n:Nat} (hn:0<n):rate n≤n*mass n:=by
  have s:(lower (lg n)).sqrt≤lower (lg n):=
    le_trans (Nat.le_self_pow (by decide:2≠0) _) (sq_l _)
  have u:lower (lg n)≤lower n:=by
    by_cases p:1<n
    · rw [lower_step p]
      exact le_mul_of_pos_left _ (by omega)
    rw [show n=1 by omega]
    unfold lower
    rw [prod,ite_eq_left (by decide : lg 1 ≤ 1),prod,ite_eq_left (by decide)]
    exact le_refl _
  unfold rate mass
  rw [Nat.mul_assoc,Nat.mul_comm _ (lower n)]
  exact mul_le_mul_left _ (mul_le_mul (le_trans s u)
    (pow_le_pow_right (by decide) (by omega)))

theorem prepare [E:Venue] [Venue.Char0] {d:Nat→Nat} (r:Prices d):
    (batchPlan d).Preparation where
  order {N} h g:=by
    have ord : (batchPlan d).modulus = batchWorkModulus := rfl
    rw [ord]
    exact (h.batchWorkModulus_moves g).mono fun _=>Nat.le_add_right ..
  small N hn:=by
    obtain ⟨C,c⟩:=r (f:=id) (by simp [id,Nat.two_mul]) 0 0
    obtain ⟨B,b⟩:=quadratic
    have s:=Small.self N
    refine ((Small.const _ C).mul (s.mul ((Small.const _ B).mul ((s.add (.const _ 1)).pow 2)))).mono ?_
    intro i
    have e:=c (N i) (hn i)
    simp only [Plan.total,Nat.zero_add,Nat.add_zero,Nat.one_mul,id] at e
    exact le_trans (Nat.le_succ _) (le_trans e (mul_le_mul_left _
      (le_trans (dominated (hn i)) (mul_le_mul_left _ (b _)))))
end Pro9.B10.Q64.Compact
