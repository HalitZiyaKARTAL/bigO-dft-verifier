prelude
import Submission.WorkModulus

/- The reserve of 26 lets each child fit one exact logarithm step. -/
open Nat (le_trans le_of_lt le_of_eq le_refl le_mul_of_pos_right mul_le_mul mul_le_mul_left
  mul_le_mul_right two_pow_pos pow_le_pow_left)
namespace Pro9.B10.Q64.Iterated
def lg (n:Nat):=if n≤1 then 0 else (n-1).log2+1
theorem lg_le {n a:Nat} : lg n≤a ↔ n≤2^a:=by
  unfold lg
  by_cases h:n≤1
  · rw [ite_eq_left h]
    exact ⟨fun _=>le_trans h (two_pow_pos _),fun _=>Nat.zero_le _⟩
  rw [ite_eq_right h]
  have u: n-1≠0:=by omega
  change (n-1).log2<a ↔ _
  rw [Nat.log2_lt u]
  omega

theorem sound (n:Nat):n≤2^lg n:=lg_le.mp (le_refl _)
theorem mono {m n:Nat} (h:m≤n):lg m≤lg n:=lg_le.mpr (le_trans h (sound n))
theorem descent {n:Nat} (h:1<n):lg n<n:=by
  have l:lg n≤n-1:=lg_le.mpr (by have:=Nat.lt_two_pow_self (n:=n-1);omega)
  omega
def star (n:Nat):Nat:=if n≤1 then 0 else star (lg n)+1
termination_by n
decreasing_by exact descent (by omega)
def prod (f:Nat→Nat) (n:Nat):Nat:=if n≤1 then 1 else f n*prod f (lg n)
termination_by n
decreasing_by exact descent (by omega)

def lower:=prod (fun n=>n-1)
theorem star_step {n:Nat} (h:1<n):star n=star (lg n)+1:=by
  rw [star,ite_eq_right (by omega)]
end Pro9.B10.Q64.Iterated
namespace Pro9.B10.Q64.Compact
set_option maxHeartbeats 1800000
export Pro9.B10.Q64.Iterated (lg lg_le sound mono descent star prod lower star_step)
theorem floor (x:Nat):x.log2≤lg x:=by
  have a:=lmono (sound x)
  rw [Nat.log2_two_pow] at a;exact a

theorem lower_step {x:Nat} (h:1<x):lower x=(x-1)*lower (lg x):=by
  unfold lower;rw [prod,ite_eq_right (by omega)]

-- The squared inner allowance uses 112 bits per level. Taking the square root
-- contributes 56, and the outer grid contributes the other 13.
def mass (x:Nat):=2^(112*star x)*lower x

theorem mass_step {x:Nat} (h:1<x):mass x=2^112*(x-1)*mass (lg x):=by
  rw [mass,star_step h,lower_step h,Nat.mul_succ,Nat.pow_add,mass]
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

private theorem bottom {x:Nat} (h:x≤1):mass x=1:=by
  unfold mass lower
  rw [star,prod,ite_eq_left h,ite_eq_left h]

theorem mass_pos (x:Nat):0<mass x:=by
  induction x using Nat.strongRecOn with
  | ind x ih=>
    by_cases h:1<x
    · rw [mass_step h]
      exact Nat.mul_pos (Nat.mul_pos (two_pow_pos _) (by omega)) (ih _ (descent h))
    rw [bottom (by omega)]
    decide

theorem mass_mono {x y:Nat} (h:x≤y):mass x≤mass y:=by
  induction y using Nat.strongRecOn generalizing x with
  | ind y ih=>
    by_cases p:1<x
    · have q:=Nat.lt_of_lt_of_le p h
      rw [mass_step p,mass_step q]
      exact mul_le_mul (mul_le_mul_left _ (Nat.sub_le_sub_right h 1)) (ih _ (descent q) (mono h))
    rw [bottom (by omega)]
    exact mass_pos _

theorem quadratic : ∃B:Nat,∀x,mass x≤B*(x+1)^2:=by
  obtain ⟨N,cap⟩:=(far 2).and (log_growth.lift (exponential (2^112*4) 2))
  refine ⟨mass N,fun x=>?_⟩
  induction x using Nat.strongRecOn with
  | ind x ih=>
    by_cases h:x≤N
    · exact le_trans (mass_mono h) (le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
    obtain ⟨p,b⟩:=cap (by omega:N≤x)
    have r:lg x≤x.log2+1:=lg_le.mpr (le_of_lt Nat.lt_log2_self)
    have a:2^112*(lg x+1)^2≤x:=by
      apply le_trans (mul_le_mul_left _ (pow_le_pow_left (by omega : lg x+1≤2*(x.log2+1)) 2))
      rw [Nat.mul_pow,←Nat.mul_assoc]
      exact le_trans b (Nat.log2_self_le (by omega))
    rw [mass_step p]
    apply le_trans (mul_le_mul_left _ (ih _ (descent p)))
    apply le_trans _ (le_trans (mul_le_mul_left (mass N*(x-1)) a) ?_)
    · exact le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm])
    rw [Nat.mul_assoc, Nat.pow_two]
    exact mul_le_mul_left _ (mul_le_mul (by omega) (by omega))

def density (k:Nat):=mass (Y (Y k)-26)
def invoice (k:Nat):=(k*Y k*density k).sqrt+1

theorem density_mono {i j:Nat} (h:i≤j):density i≤density j:=
  mass_mono (Nat.sub_le_sub_right (ymono (ymono h)) _)

theorem invoice_mono {i j:Nat} (h:i≤j):invoice i≤invoice j:=
  Nat.succ_le_succ (sqrt_mono (mul_le_mul (mul_le_mul h (ymono h)) (density_mono h)))

theorem density_small (D:Nat):Tail fun k=>D*density k≤Y k:=by
  obtain ⟨B,b⟩:=quadratic
  refine ((yg.next log_growth).lift (exponential (D*B) 2)).mono ?_
  intro k h
  have p:0<Y (Y k):=ypos _
  apply le_trans (mul_le_mul_left D (le_trans (b (Y (Y k)-26))
      (mul_le_mul_left B (pow_le_pow_left (by omega:Y (Y k)-26+1≤Y (Y k)) 2))))
  rw [←Nat.mul_assoc]
  exact le_trans h (Nat.log2_self_le (Nat.ne_of_gt (ypos _)))

theorem density_pos (k:Nat):0<density k:=mass_pos _

/-- Streamed panels with the reference dimension bound use a single
    child factor. The finite prefix matters only for the eventual fee. -/
theorem growth {A:Nat} (fee:A*226≤2^112*199):
    Tail fun k=>∀L,L≤2^(77*(8*Y (Y k)))→A*Y (Y k)*density L≤density k:=by
  refine ((yg.next yg) 226).mono ?_
  intro k p L h
  change 226≤Y (Y k) at p
  let x:=Y (Y k)-26
  have hi:200≤x:=by unfold x;omega
  have r:Y (Y k)=226+(x-200):=by unfold x;omega
  have child:Y (Y L)-26≤lg x:=by
    have e:=lmono h
    rw [Nat.log2_two_pow] at e
    have a:Y L≤2^18*x:=by change L.log2+1≤_;omega
    have b:=lmono (le_trans a (mul_le_mul_left _ (sound _)))
    rw [←Nat.pow_add,Nat.log2_two_pow] at b
    change (Y L).log2+1-26≤_
    omega
  change _≤mass x
  rw [mass_step (by omega:1<x)]
  apply mul_le_mul _ (mass_mono child)
  rw [r, show x-1=199+(x-200) by omega,Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add fee (mul_le_mul_right _ (by omega))


theorem invoice_one : invoice 1=2:=by
  unfold invoice density
  rw [bottom (by decide:Y (Y 1)-26≤1)];decide

/-- One common allowance covers both the Walsh input and the grid bookkeeping. -/
def budgetRoot (n:Nat) := (mass (lg n)).sqrt

theorem gridBudget {n:Nat} (h:1<n.log2) {x:Nat} (p:x^2≤2*n.log2) :
    x≤budgetRoot n:=by
  have a:=floor n
  have b:=mass_pos (lg (lg n))
  have c:2*n.log2≤mass (lg n):=by
    rw [mass_step (by omega:1<lg n)]
    exact le_trans (by omega) (le_mul_of_pos_right _ b)
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_left (by decide:2≠0)).mp
    (Nat.lt_of_le_of_lt (le_trans p c) (sq_h _)))

theorem invoiceBudget {k n:Nat} (h:1<n.log2.log2) (q:k≤n.log2) :
    invoice k≤budgetRoot n+1:=by
  have a:=floor n
  have b:=le_trans (floor n.log2) (mono a)
  have c:1<n.log2:=Nat.lt_of_lt_of_le h (Nat.log2_le_self _)
  have w:=le_trans (ymono q) (Nat.succ_le_succ b)
  have price:Y k*density k≤mass (lg (lg n)):=by
    rw [mass_step (by omega:1<lg (lg n))]
    apply mul_le_mul (by omega) (mass_mono _)
    have t:=lmono (show Y k ≤ 2*lg (lg n) by omega)
    rw [Nat.log2_two_mul (by omega)] at t
    have:=floor (lg (lg n))
    change (Y k).log2+1-26≤_
    omega
  apply Nat.succ_le_succ
  apply sqrt_mono
  rw [Nat.mul_assoc,mass_step (by omega:1<lg n)]
  exact mul_le_mul (by omega) price
end Pro9.B10.Q64.Compact
