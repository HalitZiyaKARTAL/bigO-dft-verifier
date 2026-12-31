import Submission.Sharp.CyclicDispatch
import Submission.Sharp.CyclicCompare

set_option autoImplicit false

/-! # Exact DFT from the small-order engine, with constant overhead

The final packaging of the order and data programs uses the native RAM
interface from `Submission.Lift`, with the new work and root order.
-/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
open Finset
open Modulus Filter
open Nat (mul_le_mul pow_le_pow_left mul_le_mul_right)

theorem log16 {n : ℕ} (p : 0 < n) : (16*n).log2 ≤ n.log2+4 := by
  have q : 0 < 16*n := Nat.mul_pos (by decide) p
  apply Nat.le_of_lt_succ
  apply (Nat.log2_lt q.ne').mpr
  rw [show (n.log2+4).succ = 4+(n.log2+1) by omega,pow_add]
  exact Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by decide)

theorem sqrt16 {n : ℕ} (p : 0 < n) :
    (16*n).log2.sqrt+1 ≤ 4*(n.log2.sqrt+1) := by
  apply Nat.sqrt_lt.mpr
  have t := Nat.lt_succ_sqrt n.log2
  change n.log2 < (n.log2.sqrt+1)*(n.log2.sqrt+1) at t
  nlinarith [log16 p]

theorem work_price (u b n : ℕ) (p : 0 < n) :
    method.total u b id n ≤ (u+1+b)*66*n*(n.log2.sqrt+1) := by
  change (u+1+b)*(n+16*n*((16*n).log2.sqrt+1)+1) ≤ _
  rw [Nat.mul_assoc (u+1+b) 66,Nat.mul_assoc (u+1+b)]
  apply Nat.mul_le_mul_left
  have v := Nat.mul_le_mul_left (16*n) (sqrt16 p)
  nlinarith

theorem work_small (u b : ℕ) : Small Bench.entry (fun i => method.total u b id (Bench.entry i)) :=
  (((Small.const _ ((u+1+b)*66)).mul (Small.self _)).mul
    (((Small.self _).mono fun _ => (Nat.sqrt_le_self _).trans (Nat.log2_le_self _)).add
      (Small.const _ 1))).mono fun i => work_price u b _ i.property

theorem transfer (h : ∃ j N₀, Runs j N₀) :
    ∃ o s W, DFTProgram o s W ∧ RealWork W (fun _ => 1) := by
  obtain ⟨j,N₀,run⟩ := h
  obtain ⟨P⟩ := partition run
  obtain ⟨s,b,p,solve⟩ := Can.unfold_bound P.deliver
  obtain ⟨o,u,q,choose⟩ := Can.unfold_bound P.select
  let W := method.total u b id
  have est : RealWork W (fun _ => 1) := by
    refine compare_work (C:=(u+1+b)*66) ⟨1,fun n p => ?_⟩
    rw [Nat.mul_one]
    exact work_price _ _ n p
  have size := (work_small u b).add ((Small.const Bench.entry 10).mul
    ((Small.self Bench.entry).add (Small.const Bench.entry 2)))
  obtain ⟨degree,cap⟩ := ((size.max (.poly _ p)).max (.poly _ q)).max (.poly _ 6)
  refine ⟨o,s,W,(CheckedTransfer.dft_iff o s W).mp ⟨degree,fun n hn => ?_⟩,est⟩
  have bounds : max (max (max (W n+10*(n+2)) ((n+2)^p)) ((n+2)^q))
      ((n+2)^6) ≤ (n+2)^degree := cap ⟨n,hn⟩
  obtain ⟨z,hi⟩ := Nat.max_le.mp bounds
  obtain ⟨z,qb⟩ := Nat.max_le.mp z
  obtain ⟨wc,pb⟩ := Nat.max_le.mp z
  have v := choose ⟨n,hn⟩
  have val : (exec o n).val = P.rootOrder n := v.result
  obtain ⟨pos,sm⟩ := P.rootOrder_bound hn
  rw [← val] at pos sm
  have ord : (exec o n).val ≤ (n+2)^degree := by
    have f : 8*n^3 ≤ (n+2)^3*(n+2)^3 := mul_le_mul
      (pow_le_pow_left (by omega : 2 ≤ n+2) 3) (pow_le_pow_left (by omega) _)
    rw [← Nat.pow_add] at f
    exact le_trans (Nat.le_of_lt sm) (le_trans f hi)
  refine ⟨wc,le_trans v.bound qb,v.valid,pos,Nat.lt_of_lt_of_le sm
    (mul_le_mul_right _ (by decide : 8 ≤ (1024:Nat))),ord,fun x => ?_⟩
  have load : Tape.tab n (NativeTarget.atIndex x) = (⟨n,x⟩ : Tape ℂ) := by
    exact congrArg (fun y : Fin n → ℂ => (⟨n,y⟩ : Tape ℂ))
      (show (fun j : Fin n => NativeTarget.atIndex x j.val) = x from
        funext fun j => dite_eq_left j.isLt)
  have z := solve (⟨n,hn⟩,NativeTarget.atIndex x)
  have ev : (exec s (n,knot (P.rootOrder n),Tape.tab n (NativeTarget.atIndex x))).OK
      (Tape.tab n (freq n (knot n) (NativeTarget.atIndex x))) (b*(method.budget n+1)) ((n+2)^p) := z
  rw [load,← val] at ev
  refine ⟨ev.valid,le_trans ev.bound pb,?_,ev.result⟩
  have t := Nat.add_le_add (Nat.add_le_add_right v.time 1) ev.time
  apply le_trans t
  change u*(method.budget n+1)+1+b*(method.budget n+1) ≤ (u+1+b)*(method.budget n+1)
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  omega
end
end Sharp.Cyclic
