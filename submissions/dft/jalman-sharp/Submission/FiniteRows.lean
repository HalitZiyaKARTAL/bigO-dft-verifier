/-
Adapted from FiniteRows.lean by Halit Ziya KARTAL, Logception3 (PR 450), Apache-2.0.
This file retains the definitions and lemmas used in the exact DFT proof.
-/
prelude
import Submission.SparseWalsh

open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty
open Pro8 JointSelector MixedLifts Venue SumRing

namespace Pro9.B10.Q64.FiniteRows
noncomputable section
variable [σ:Venue] {mode : Bool} {cl : Paint} {n L : Nat}
universe u

theorem choose {ι : Type u} {r : Port} {bank : Bank r ι} {k W Z : ι → Nat} {s t : Ty}
    {x : ι → s.Cell} {y : ι → t.Cell}
    (index : Can mode bank.B s w x k 0) (cap : ∀ i, k i ≤ L)
    (atValue : ∀ j, (∃ i, k i = j) →
      Able mode (bank.comap (Subtype.val : {a // k a = j} → ι)) s t
        (fun i => x i.val) (fun i => y i.val) (fun i => W i.val) (fun i => Z i.val)) :
    Able mode bank s t x y W Z := by
  have use (j : Nat) :
      Able mode (bank.comap (Subtype.val : {a // k a = j} → ι)) s t
        (fun i => x i.val) (fun i => y i.val) (fun i => W i.val) (fun i => Z i.val) := by
    by_cases h : ∃ i, k i = j
    · exact atValue j h
    exact ⟨Code.inert s t,0,0,fun i => (h ⟨i.val,i.property⟩).elim⟩
  clear atValue
  induction L generalizing ι with
  | zero => exact (use 0).reindex fun i => ⟨i,Nat.eq_zero_of_le_zero (cap i)⟩
  | succ L ih =>
    let flag (i : ι) := if k i < L+1 then 1 else 0
    refine Able.mono (Able.ifz (W:=W) (Z:=Z) (Able.of_can (index.wlt (Can.wc (L+1)))) ?_ ?_)
      (fun _ => Nat.le_of_eq (Nat.zero_add _)) (fun _ => Nat.le_of_eq (Nat.zero_add _))
    · exact (use (L+1)).reindex fun i : {i // flag i = 0} => ⟨i.val,by
        have a := i.property
        have := cap i.val
        unfold flag at a
        split at a <;> omega⟩
    refine ih (bank:=bank.comap Subtype.val) (index.reindex Subtype.val) (fun i => ?_) ?_
    · have a := i.property
      split at a <;> omega
    exact fun j => (use j).reindex fun i : {a : {b // flag b ≠ 0} // k a.val = j} => ⟨i.val.val,i.property⟩

def Entry (mode : Bool) (cl : Paint) (n : Nat) (v : Line → σ.K) :=
  Can mode (fun _ => 0) (ary cl) (c cl) (Tape.tab n) v 0

theorem read {j : Nat} (h : j < n) : Entry mode cl n (fun x => x j) :=
  Can.pick (t:=c cl) id Can.id (Can.wc j) (fun _ => h)

theorem sum {d : Nat} {v : Line → Nat → σ.K}
    (h : ∀ j < d, Entry mode cl n (fun x => v x j)) :
    Entry mode cl n (fun x => S (v x) d) := by
  induction d with
  | zero => exact Can.zero
  | succ d ih => exact Can.add (ih fun j p => h j (Nat.lt_succ_of_lt p)) (h _ (Nat.lt_succ_self _))

theorem sign {v : Line → σ.K} (a : Nat) (h : Entry mode cl n v) :
    Entry mode cl n (fun x => (-1)^a * v x) := by
  induction a with
  | zero => simpa only [pow_zero,one_mul] using h
  | succ a ih => simp only [pow_succ,mul_neg,mul_one,neg_mul]; exact Can.neg ih

theorem chi {v : Line → σ.K} (f i j : Nat) (h : Entry mode cl n v) :
    Entry mode cl n (fun x => Shear.chi f i j * v x) := by
  simp only [Pro9.B10.Sparse.chi_common]
  exact sign _ h

theorem run {ι : Type u} {r : Port} {bank : Bank r ι} {k W : ι → Nat}
    (op : Nat → Line → Line) (cap : ∀ i, k i ≤ L)
    (make : ∀ i, ∀ j < 2^k i, Entry mode cl (2^k i) (fun x => op (k i) x j)) :
    Carries mode cl bank (fun i => 2^k i) (hdr:=w) k (fun i => op (k i)) W 0 := by
  apply Able.of_can
  apply Can.anyCost
  refine choose Can.first (fun i => cap i.1) ?_
  rintro _ ⟨⟨i,_⟩,rfl⟩
  let N := 2^k i
  let b : Bench mode Line := ⟨0,ary cl,Tape.tab N⟩
  have program : b.Now (ary cl) (fun x => Tape.tab N (op (k i) x)) := by
    refine (arrayNow (b:=b) (t:=c cl) (WordIn.wc N) (op (k i)) ?_).weaken
      ⟨N+1,fun _ => by simp⟩
    refine choose Can.second (fun d => Nat.le_of_lt d.hj) ?_
    rintro _ ⟨d,rfl⟩
    let D := During (fun _ : Line => N)
    refine Can.first.then_do ((Can.reindex (make i _ d.hj) fun a : {a : D // a.j = d.j} => a.val.i).congr ?_)
    intro a
    rw [a.property]
  refine Can.second.then_do ?_
  refine Can.ambient (Can.cong (Can.reindex program fun a => a.val.2) ?_ ?_) (Small.const _ 0)
  · intro a; have h : k a.val.1 = k i := a.property; dsimp; rw [h]
  · intro a; have h : k a.val.1 = k i := a.property; dsimp; rw [h]
end
end Pro9.B10.Q64.FiniteRows
