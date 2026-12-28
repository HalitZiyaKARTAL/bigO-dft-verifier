prelude
import Submission.CompactOuterGrid
import Submission.CompactCost

section
open Nat (le_of_eq le_of_lt le_trans lt_of_le_of_lt lt_of_lt_of_le mul_le_mul mul_le_mul_left
  mul_le_mul_right mul_pos pow_le_pow_left pow_le_pow_right two_pow_pos)
open OAI.PowerSaving AxisTensor Modulus RAM Bench Parcel
open DigitArith ReelKit Ty Spectral SumRing Festival Venue PlainAxis Dual
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace Pro9.B10.Q64.Grid63.Chain
section
open Compact (star)
variable {n r K:Nat}

theorem steps (cut:∀p,K≤p→Ready p ∧ 1024≤Y p) {x:Nat}
    (p:1024≤level n) (u:level n≤2^5*x) (f:∀j<r,K≤last n j):r≤star x:=by
  induction r generalizing x n with
  | zero=>exact Nat.zero_le _
  | succ r ih=>
    have a:=cut (level n) (f 0 (Nat.succ_pos _))
    have b:1<x:=by omega
    rw [Compact.star_step b]
    apply Nat.succ_le_succ
    apply ih (n:=stepN n) (by rw [slide];omega) _ (fun j t=>f (j+1) (Nat.succ_lt_succ t))
    rw [slide]
    have cap:Compact.lg (level n)≤5+Compact.lg x:=by
      apply Compact.lg_le.mpr
      rw [Nat.pow_add]
      exact le_trans u (Nat.mul_le_mul_left _ (Compact.sound x))
    have live:0<Compact.lg x:=by unfold Compact.lg;rw [ite_eq_right (by omega)];omega
    have v:=Compact.floor (level n)
    unfold Y logK;omega

end

end Pro9.B10.Q64.Grid63.Chain

/- Charge the padded transform directly to the compact logarithm product. -/

open Pro9.B10.LineWalsh
set_option maxHeartbeats 2000000

namespace Pro9.B10.Q64.Grid63
section
variable {n N:Nat}
structure HighBudget (N:Nat):Prop where
  pos:0<N
  low:1024≤(axisBudget N).log2

theorem bits (h:HighBudget N):tail N*(axisBudget N).log2≤axisBudget N:=by
  have q:=Chain.odBits h.pos
  exact le_trans (mul_le_mul_right _ (Nat.sub_le ..)) (le_of_lt q)

end
end Pro9.B10.Q64.Grid63

namespace Pro9.B10.Q64.Grid63.Chain.Bill
section
open Compact (star budgetRoot gridBudget invoiceBudget)
variable {K n N:Nat}
def tree (K n:Nat):=Chain.cargo n (fuel K n)
def size (K n:Nat):=tail n*(tree K n).a
theorem raise (h:HighBudget N):1024≤level N:=by
  rw [level,step_budget];unfold Y logK;have:=h.low;omega

theorem widthCut (k:GoodCut K) (h:HighBudget N):size K N≤axisBudget N/3:=by
  have V:=valid k (raise h)
  have b:=fit_bits V
  have u:=(lengths N (fuel K N)).2
  rw [level,step_budget] at b
  have p:=h.low
  have v:3*(tree K N).a≤(axisBudget N).log2:=by
    change 3*width N (fuel K N)≤_;unfold Y logK at b;omega
  have a:=le_trans (mul_le_mul_left (tail N) v) (Grid63.bits h)
  rw [Nat.mul_left_comm] at a
  unfold size;omega
/-- The padded length contributes no extra recursive layer. -/
theorem time_bound (k:GoodCut K) (h:HighBudget N) (hi:N≤2*n):
    (tree K N).d≤groupDepth K*2^(13*star n):=by
  have b:=firstFuel k (raise h)
  have q:level N≤2^5*n:=by
    rw [level,step_budget];unfold Y logK
    have:=Nat.log2_le_self (axisBudget N);have:=axisBudget_le N h.pos;have:=h.pos;omega
  have c:=steps k (raise h) q b.2
  rw [Nat.mul_comm]
  exact le_trans (bound N (fuel K N)) (mul_le_mul
    (pow_le_pow_right (by decide) (mul_le_mul_left 13 c))
    (by have:=b.1;unfold groupDepth;omega))

def meter (K N:Nat):=2+groupDepth (reduced (batchOrder N))*Compact.invoice 1+
  2^(tree K N).g+(tree K N).d*(10+Pro9.B10.Sparse.height (tree K N).t+Compact.invoice (size K N))

theorem fareMeter (K N:Nat):(tree K N).fare Compact.invoice N=orders N*meter K N:=by
  unfold Cargo.fare meter size invoice
  dsimp only
  simp only [Nat.mul_add,Nat.mul_two,Nat.add_assoc]
  ac0

/-- A single binary budget controls both the grid and the dyadic roots. -/
theorem overhead (k:GoodCut K) (h:HighBudget N)
    (y:1024≤n.log2.log2) (clip:axisBudget N≤n.log2+3):
    10+Pro9.B10.Sparse.height (tree K N).t≤4*(n.log2.log2+1) ∧
    groupDepth (reduced (batchOrder N))≤37*n.log2.log2:=by
  have a:axisBudget N+2≤2^(n.log2.log2+2):=by
    rw [Nat.pow_succ]
    have:=Nat.lt_log2_self (n:=n.log2)
    have:=Nat.log2_le_self n.log2;omega
  have b:=lmono (pow_le_pow_left a 2)
  rw [←Nat.pow_mul,Nat.log2_two_pow] at b
  have c:(tree K N).t.log2≤((axisBudget N+2)^2).log2:=
    lmono (le_trans (volume (valid k (raise h)) h.low) (pow_le_pow_left (Nat.le_add_right _ 2) 2))
  unfold Pro9.B10.Sparse.height groupDepth reduced batchOrder largeAxisLogBound
  omega

/-- Compare every term of the actual fare against one allowance. -/
theorem meterBound (k:GoodCut K) (h:HighBudget N) (hi:N≤2*n)
    (y:1024≤n.log2.log2):
    meter K N≤128*groupDepth K*(2^(13*star n)*budgetRoot n):=by
  have z:1024≤n.log2:=le_trans y (Nat.log2_le_self _)
  have clip:axisBudget N≤n.log2+3:=by
    have v:=lmono hi
    unfold axisBudget
    rw [Nat.log2_two_mul (Nat.ne_of_gt h.pos)]
    rw [Nat.log2_two_mul (by have:=h.pos;omega)] at v
    omega
  obtain ⟨height,dep⟩:=overhead k h y clip
  have base:n.log2.log2+1≤budgetRoot n:=by
    apply gridBudget (by omega:1<n.log2)
    have q:1*(n.log2.log2+1)^2≤2^n.log2.log2:=power_volume (by omega)
    have:=Nat.log2_self_le (by omega:n.log2≠0);omega
  have mask:2^(tree K N).g≤budgetRoot n:=by
    apply gridBudget (by omega:1<n.log2)
    rw [←Nat.pow_mul]
    have r:4*(tree K N).g≤(axisBudget N).log2:=count_bits (valid k (raise h)) h.low
    exact le_trans (pow_le_pow_right (by decide) (by omega:_≤(axisBudget N).log2))
      (le_trans (Nat.log2_self_le (Nat.ne_of_gt (Nat.succ_pos _))) (by omega))
  have child:=invoiceBudget (k:=size K N) (by omega:1<n.log2.log2)
    (by have:=widthCut k h;omega)
  let D:=groupDepth K*2^(13*star n)
  have pay:=mul_le_mul (time_bound k h hi)
    (show 10+Pro9.B10.Sparse.height (tree K N).t+Compact.invoice (size K N)≤6*budgetRoot n by omega)
  have positive:0<D:=mul_pos (by unfold groupDepth;omega) (two_pow_pos _)
  have room:=Nat.le_mul_of_pos_left (budgetRoot n) positive
  rw [show 128*groupDepth K*(2^(13*star n)*budgetRoot n)=128*(D*budgetRoot n) by unfold D;ac0]
  rw [Nat.mul_left_comm] at pay
  change _≤6*(D*budgetRoot n) at pay
  unfold meter
  rw [Compact.invoice_one]
  omega

theorem terminalPrice (L:Nat) (f:Nat→Nat)(a b:CostWitness)
    (large:L≤axisBudget (f n)) (p:0<n) (lo:n≤f n) (hi:f n≤2*n):
    (Cargo.method L (tree K) Compact.invoice).total a b f n≤((a+1+b)*11)*(n*meter K (f n)):=by
  let N:=f n
  have u:=largeAxes_logSpec N (lt_of_lt_of_le p lo)
  have q:orders N≤8*n:=by have zz:orders N<4*N:=lt_of_le_of_lt (le_of_eq u.square.agrees.symm) u.upper;unfold N at *;omega
  have v:0<meter K N:=Nat.add_pos_left (Nat.add_pos_right _ (Nat.two_pow_pos _)) _
  have w:=Nat.le_mul_of_pos_right n v
  have x:=mul_le_mul_right (meter K N) q
  rw [Nat.mul_assoc 8] at x
  change (a+1+b)*(N+Cargo.traffic L (tree K) Compact.invoice N+1)≤_
  rw [Cargo.traffic,ite_eq_left large,fareMeter,Nat.mul_assoc]
  apply mul_le_mul_left
  change N+orders N*meter K N+1≤11*(n*meter K N)
  change N≤_ at hi
  omega

theorem capped (L:Nat) (k:GoodCut K) {f:Nat→Nat}
    (hf:∀n,n≤f n ∧ f n≤2*n) (a b:CostWitness):
    Compact.Within ((Cargo.method L (tree K) Compact.invoice).total a b f):=by
  apply Compact.collect (P:=(a+1+b)*11*(128*groupDepth K))
  refine (((far 1).and (log_growth L)).and
    ((log_growth.next log_growth) 1024)).mono ?_
  rintro n ⟨⟨e,p⟩,y⟩
  obtain ⟨lo,hi⟩:=hf n
  have v:n.log2≤axisBudget (f n):=le_trans (lmono (by omega:n≤2*f n)) (Nat.le_succ _)
  have z:HighBudget (f n):=⟨by omega,le_trans y (lmono v)⟩
  apply le_trans (terminalPrice (K:=K) L f a b (le_trans p v) e lo hi)
  apply le_trans (mul_le_mul_left _ (mul_le_mul_left _ (meterBound k z hi y)))
  exact le_of_eq (by ac0)
end
end Pro9.B10.Q64.Grid63.Chain.Bill
end

section
/- Install the recursively balanced
   grid on the compact Board and discharge its cost for either RAM mode. -/
open OAI.PowerSaving RAM Bench ReelKit Spectral Modulus
open Pro9.B10.LineWalsh
open Parcel (Cargo)
namespace Pro9.B10.Q64.Compact
open Grid63.Chain.Bill (tree)
variable [F:Venue] [Venue.Char0] [Quarter] [PhaseLaw] [Dual] [Reflect]

theorem outer (run:Runs (fun k=>2^k*invoice k)):
    ∃ d:Nat→Nat, (∀m:Bool, FourierKernel.{0} (batchPlan d) m) ∧ Prices d:=by
  obtain ⟨K,k⟩:=Grid63.Chain.cutoff
  obtain ⟨L,prod⟩:=Grid63.Chain.production k
  refine ⟨Cargo.traffic L (tree K) invoice, ?_, ?_⟩
  · intro m
    exact Cargo.kernel (rate:=invoice) (prod m) run (fun _=>Nat.succ_pos _)
      (fun _ _ a=>invoice_mono a)
  · intro f hf a b
    exact Grid63.Chain.Bill.capped L k hf a b
end Pro9.B10.Q64.Compact
end
