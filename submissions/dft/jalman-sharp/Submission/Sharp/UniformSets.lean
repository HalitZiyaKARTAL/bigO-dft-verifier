import Submission.Sharp.UniformSubtype

set_option autoImplicit false

set_option maxRecDepth 6000

/-! # Mixed-radix arrays

A function on a finite label type is represented by its radix
expansion in the chosen order. Whole arrays are used only where the
number of possible arrays is bounded by the polynomial setup budget.
-/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 750000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ}
    {X Y : ι → Type} {x : Space b X} {y : Space b Y} {f : κ → ι}

theorem powerPoly {n m : ι → ℕ} (hm : b.PolyWord m) (hn : b.PolyWord n)
    (cap : Small b.size fun i => m i ^ n i) :
    b.PolyWord fun i => m i ^ n i := by
  refine casesN (Decides.eq hm (.wc 0)) ?_ ?_
  · let e := restricted b (fun i => m i = 0)
    refine (iteN (Decides.eq (draw e hn) (.wc 0)) (.wc 1) (.wc 0)).congr ?_
    intro i
    rw [i.property]
    split
    next h => rw [h,pow_zero]
    next h => rw [zero_pow h]
  · let e := restricted b (fun i => m i ≠ 0)
    exact Ram.polyPow (draw e hm) (draw e hn) (fun i => Nat.pos_of_ne_zero i.property)
      (cap.reindex Subtype.val)

namespace Space

def arr (x : Space b X) (y : Space b Y) (cap : Small b.size fun i => y.n i ^ x.n i) :
    Space b (fun i => X i → Y i) :=
  ⟨_,fun i => ((x.id i).arrowCongr (y.id i)).trans finFunctionFinEquiv,
    powerPoly y.size x.size cap⟩
variable {cap : Small b.size fun i => y.n i ^ x.n i}
  {u : ∀ i, X i} {v : ∀ i, X i → Y i}

theorem radix (u : ∀ i, X i) (h : b.PolyWord fun i => x.rank i (u i))
    (cap : Small b.size fun i => y.n i ^ x.n i) :
    b.PolyWord fun i => y.n i ^ x.rank i (u i) := by
  refine powerPoly y.size h ?_
  refine (cap.add (.const _ 1)).mono ?_
  intro i
  by_cases e : y.n i = 0
  · rw [e]
    by_cases t : x.rank i (u i) = 0
    · rw [t,pow_zero]
      exact Nat.le_add_left _ _
    rw [zero_pow t]
    exact Nat.zero_le _
  exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero e) (x.id i (u i)).isLt.le).trans (Nat.le_succ _)

theorem read (a : b.PolyWord fun i => (x.arr y cap).rank i (v i))
    (h : b.PolyWord fun i => x.rank i (u i)) :
    b.PolyWord fun i => y.rank i (v i (u i)) := by
  refine ((a.div (radix (y:=y) u h cap)).residue y.size).congr ?_
  intro i
  let F := (x.id i).arrowCongr (y.id i)
  let k := x.id i (u i)
  change ((finFunctionFinEquiv.symm (finFunctionFinEquiv (F (v i)))) k).val = _
  rw [Equiv.symm_apply_apply]
  change (y.id i (v i ((x.id i).symm (x.id i (u i))))).val = _
  rw [Equiv.symm_apply_apply]

theorem write [∀ i, Fintype (X i)]
    (h : x.scan.PolyWord fun j => y.rank j.1 (v j.1 j.2)) :
    b.PolyWord fun i => (x.arr y cap).rank i (v i) := by
  have r := radix (x:=x.via x.base) (y:=y.via x.base) Sigma.snd x.token
    (cap.reindex Sigma.fst)
  refine (x.sum (v:=fun i j => y.rank i (v i j) * y.n i ^ x.rank i j) (h.mul r)).congr ?_
  intro i
  let f := fun j => y.rank i (v i j) * y.n i ^ x.rank i j
  rw [← Equiv.sum_comp (x.id i).symm f]
  change _ = ∑ j, y.rank i (v i ((x.id i).symm j)) * y.n i ^ j.val
  exact Finset.sum_congr rfl fun j _ => by simp [f,rank]

theorem build [∀ i, Fintype (X i)]
    (h : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
      ∀ u : ∀ j, X (f j), c.PolyWord (fun j => x.rank (f j) (u j)) →
        c.PolyWord fun j => y.rank (f j) (v (f j) (u j))) :
    b.PolyWord fun i => (x.arr y cap).rank i (v i) :=
  write (h x.base Sigma.snd x.token)
end Space
end
end Sharp.Uniform

/-! # Masks and their supports -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset
noncomputable section
set_option maxHeartbeats 800000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ}
    {X : ι → Type} {x : Space b X} {f : κ → ι}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

namespace Space

def bits (X : Type) [Fintype X] [DecidableEq X] : Finset X ≃ (X → Fin 2) where
  toFun S u := if u ∈ S then 1 else 0
  invFun v := univ.filter fun u => v u = 1
  left_inv S := by ext u; by_cases h : u ∈ S <;> simp [h]
  right_inv v := by
    funext u
    simp only [mem_filter,mem_univ,true_and]
    exact (show ∀ a : Fin 2, (if a = 1 then 1 else 0) = a by decide) (v u)

def bit : Space b (fun _ => Fin 2) := fin (.wc 2)

def sets (x : Space b X) (cap : Small b.size fun i => 2^x.n i) :
    Space b (fun i => Finset (X i)) :=
  (x.arr bit cap).rename (fun _ => bits _)
end Space

def Mask (x : Space b X) (S : ∀ i, Finset (X i)) : Prop :=
  Pred x (fun i u => u ∈ S i)

namespace Mask
open Space
variable {S T : ∀ i, Finset (X i)} {u : ∀ i, X i}
  {cap : Small b.size fun i => 2^x.n i}

omit [(i : ι) → Fintype (X i)] [(i : ι) → DecidableEq (X i)] in
theorem via (h : Mask x S) (e : c.PolyReads b f) : Mask (x.via e) (fun j => S (f j)) :=
  Pred.via h e

theorem fromRank (h : b.PolyWord fun i => (x.sets cap).rank i (S i)) : Mask x S := by
  constructor
  intro κ c f e u v
  have a := Space.read (x:=x.via e) (y:=Space.bit) (u:=u)
    (v:=fun j => bits _ (S (f j))) (cap:=(cap.reindex f).trans e.size) (draw e h) v
  exact (Decides.eq a (.wc 1)).of_iff fun j => by
    change u j ∈ S (f j) ↔ (if u j ∈ S (f j) then (1 : Fin 2) else 0).val = 1
    by_cases t : u j ∈ S (f j) <;> simp [t]

theorem rank (h : Mask x S) (cap : Small b.size fun i => 2^x.n i) :
    b.PolyWord fun i => (x.sets cap).rank i (S i) := by
  refine Space.write (x:=x) (y:=Space.bit) (v:=fun i => bits _ (S i)) (cap:=cap) ?_
  have p := Pred.scan h
  exact (iteN p (.wc 1) (.wc 0)).congr fun j => by
    change (if j.2 ∈ S j.1 then 1 else 0) =
      (if j.2 ∈ S j.1 then (1 : Fin 2) else 0).val
    split <;> rfl
omit [(i : ι) → Fintype (X i)] [(i : ι) → DecidableEq (X i)] in
theorem mem (h : Mask x S) (v : b.PolyWord fun i => x.rank i (u i)) :
    b.Decides fun i => u i ∈ S i := Pred.get h (PolyReads.along b id) _ v

theorem card (h : Mask x S) : b.PolyWord fun i => (S i).card :=
  (Pred.card h).congr fun _ => by simp
omit [(i : ι) → Fintype (X i)] [(i : ι) → DecidableEq (X i)] in
theorem congr (h : Mask x S) (e : ∀ i u, u ∈ T i ↔ u ∈ S i) : Mask x T := Pred.of_iff h e
omit [(i : ι) → Fintype (X i)] [(i : ι) → DecidableEq (X i)] in
theorem empty (x : Space b X) : Mask x (fun _ => ∅) :=
  ⟨fun _ _ _ => (Decides.eq (.wc 0) (.wc 1)).of_iff fun _ => by simp⟩
omit [(i : ι) → DecidableEq (X i)] in
theorem univ (x : Space b X) : Mask x (fun _ => Finset.univ) :=
  ⟨fun _ _ _ => (Decides.eq (.wc 0) (.wc 0)).of_iff fun _ => by simp⟩
omit [(i : ι) → Fintype (X i)] in
theorem union (h : Mask x S) (g : Mask x T) : Mask x (fun i => S i ∪ T i) :=
  (Pred.either h g).of_iff fun _ _ => mem_union
omit [(i : ι) → Fintype (X i)] in
theorem diff (h : Mask x S) (g : Mask x T) : Mask x (fun i => S i \ T i) :=
  (Pred.both h (Pred.neg g)).of_iff fun _ _ => mem_sdiff

theorem compl (h : Mask x S) : Mask x (fun i => (S i)ᶜ) :=
  (Pred.neg h).of_iff fun _ _ => mem_compl
omit [(i : ι) → Fintype (X i)] [(i : ι) → DecidableEq (X i)] in
theorem singleton (h : b.PolyWord fun i => x.rank i (u i)) :
    Mask x (fun i => {u i}) := by
  constructor
  intro κ c f e v w
  exact (Space.eq (x:=x.via e) (u:=v) (u':=fun j => u (f j)) w (draw e h)).of_iff
    fun _ => mem_singleton
omit [(i : ι) → Fintype (X i)] in
theorem erase (h : Mask x S) (v : b.PolyWord fun i => x.rank i (u i)) :
    Mask x (fun i => (S i).erase (u i)) :=
  (h.diff (singleton v)).congr fun _ _ => by simp [and_comm]
end Mask
end
end Sharp.Uniform
