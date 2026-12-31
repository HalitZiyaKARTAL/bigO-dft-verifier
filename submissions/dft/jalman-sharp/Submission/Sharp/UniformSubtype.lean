import Submission.Sharp.UniformPredicate

set_option autoImplicit false

/-! # Induced numberings on computable subsets -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ}
    {X Y : ι → Type} {x : Space b X} {y : Space b Y} {f : κ → ι}
    {P : ∀ i, X i → Prop} [∀ i, Fintype (X i)] [∀ i, DecidablePred (P i)]

namespace Pred
variable (x P)

def prior (i : ι) (u : X i) := univ.filter (fun v => P i v ∧ x.rank i v < x.rank i u)

def number (i : ι) (u : X i) := (prior x P i u).card

theorem strict {i : ι} {u v : X i} (hu : P i u) (lv : x.rank i u < x.rank i v) :
    number x P i u < number x P i v := by
  refine card_lt_card ⟨?_,?_⟩
  · intro a ha
    obtain ⟨_,p,l⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_univ _,p,l.trans lv⟩
  · intro h
    have := h (mem_filter.mpr ⟨mem_univ u,hu,lv⟩)
    exact Nat.lt_irrefl _ (mem_filter.mp this).2.2

def subcode (i : ι) : {u // P i u} → Fin (univ.filter (P i)).card := fun u =>
  ⟨number x P i u,card_lt_card ⟨fun _ h =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩,
    fun h => Nat.lt_irrefl _
      (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _,u.property⟩))).2.2⟩⟩

theorem one (i : ι) : Function.Bijective (subcode x P i) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · intro u v e
    have eq : number x P i u.val = number x P i v.val := congrArg Fin.val e
    rcases lt_trichotomy (x.rank i u.val) (x.rank i v.val) with lt|h|gt
    · exact (Nat.ne_of_lt (strict x P u.property lt) eq).elim
    · exact Subtype.ext ((x.id i).injective (Fin.ext h))
    · exact (Nat.ne_of_gt (strict x P v.property gt) eq).elim
  · rw [Fintype.card_fin,Fintype.card_subtype]
variable {x P} (h : Pred x P)

def sub : Space b (fun i => {u // P i u}) :=
  ⟨_,fun i => Equiv.ofBijective (subcode x P i) (one x P i), h.card⟩
include h in
theorem rank {u : ∀ i, X i} (a : b.PolyWord fun i => x.rank i (u i)) :
    b.PolyWord fun i => number x P i (u i) := by
  refine (h.both (Q:=fun i v => x.rank i v < x.rank i (u i)) ?_).card
  exact ⟨fun e _ v => Decides.lt v (draw e a)⟩

theorem lift {u : ∀ i, {v // P i v}}
    (a : b.PolyWord fun i => x.rank i (u i).val) :
    b.PolyWord fun i => h.sub.rank i (u i) := h.rank a

theorem forget : Func h.sub x (fun _ => Subtype.val) := by
  constructor
  intro κ c f e u a
  refine (x.via e).choice (fun j => (u j).val) ?_
  intro μ d g t v w
  have r := h.via (t.next e)
  have eq := Decides.eq (r.rank w) (draw t a)
  refine ((r.get (PolyReads.along d id) v w).both eq).of_iff ?_
  intro j
  constructor
  · intro l
    rw [l]
    exact ⟨(u _).property,rfl⟩
  · rintro ⟨p,l⟩
    exact congrArg Subtype.val ((h.sub.id (f (g j))).injective
      (a₁:=⟨v j,p⟩) (a₂:=u (g j)) (Fin.ext l))
end Pred

theorem Func.sub {F : ∀ i, Y i → X i} (a : Func y x F) (h : Pred x P)
    (p : ∀ i u, P i (F i u)) :
    Func y h.sub (fun i u => ⟨F i u,p i u⟩) :=
  ⟨fun e u v => (h.via e).rank (a.get e u v)⟩
end
end Sharp.Uniform
