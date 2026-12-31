import Submission.Sharp.CyclicAmDrop

set_option autoImplicit false

section
/-! # Amortizing a uniform chart down to a single small-order transform -/
namespace Sharp.Cyclic.Pass
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Pro9.B10.Q64
open Walsh.BatchGates (tableTy wireTy)

open Sharp.Uniform
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {j N₀ n P : ℕ} {cl : Paint}

def single (x : Request j N₀) : Task 0 j N₀ where
  u := ⟨⟨x.l,x.r,fun i hi => (x.orders i hi).1⟩,x.M,x.lo,fun i hi => (x.orders i hi).2,
    x.large,x.hi,x.room⟩
  P := 1
  pos := Nat.zero_lt_one
  X := Ram.blocks x.N x.X
  fits := by simp

theorem unbatch (a : Handles 0 j N₀) : Cyclic.Runs j N₀ := by
  intro cl
  let I := Request j N₀
  let W (x : I) := x.N*(x.N.log2.sqrt+1)
  let b : Bench false I := ⟨Request.N,Cyclic.inputTy cl,fun x => x.input cl⟩
  have key : b.Now keyTy (fun x => (single x).u.key) :=
    Can.first.pair (Can.second.fst.pair (Can.second.snd.fst.pair Can.second.snd.snd.fst))
  have line : b.Now (wireTy cl) (fun x => Tape.tab x.N x.X) := Can.second.snd.snd.snd
  have sz : Small b.size Request.N := Small.self _
  have n : b.FreeWord Request.N := ⟨(line.len sz).toPoly _,sz⟩
  have w : Small b.size W := sz.mul ((sz.mono (fun x =>
    (Nat.sqrt_le_self _).trans (Nat.log2_le_self _))).add (.const _ 1))
  have g := Ram.pack n (.wc 1) (fun x => (Nat.mul_one x.N).symm) Request.X line
  have p : b.Moves (fun x => W x*2) (tray cl) (fun x => (single x).input cl) :=
    key.anyCost.pair ((Can.wc 1).pair (g.mono fun x => Nat.mul_le_mul_right 2
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))
  have q : b.Moves (fun x => W x*2) (tableTy cl) (fun x => (single x).output) :=
    p.then_do ((Can.reindex (a cl) single).ambient (w.mul (.const _ 2)))
  let y (x : I) := (single x).output
  let t := b.extend (tableTy cl) y
  have v := Ram.unpack (n.transfer (FreeReads.extend b (t:=tableTy cl) y)) (.wc 1)
    (fun _ => Nat.zero_lt_one) (n:=Request.N) (fun x => (Nat.mul_one x.N).symm)
    (fun x => transform (single x).u.s (single x).X)
    (newestMoves (t:=tableTy cl) b y)
  have done := q.bind (v.mono (W':=fun x => W x*2) fun x =>
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ (by decide)))
  apply (done.weaken (W':=W) ⟨2,fun x => by change W x * 2 + 1 ≤ 2*(W x+1);omega⟩).congr
  intro x
  simp only [transform,single,Ram.blocks,Request.output,Nat.div_one,Nat.mod_one,
    mul_zero,add_zero]
  rfl
end
end Sharp.Cyclic.Pass

namespace Sharp.Cyclic

/-- Reuse of each generated program across the independent spectator dimensions
pays for the entire setup and its padding. -/
theorem amortize {j N₀ : ℕ} (h : Chart j N₀) : ∃ j' N', Runs j' N' := by
  obtain ⟨d,x⟩ := Pass.funded h
  obtain ⟨j',N',a⟩ := Pass.remove x
  exact ⟨j',N',Pass.unbatch a⟩
end Sharp.Cyclic
end
