import Submission.Sharp.UniformSetRoll

set_option autoImplicit false

/-! # Reassembling the separate programs for the control fibers -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 155000
set_option maxRecDepth 7800
open Marker Team
set_option synthInstance.maxSize 1700
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {d : ι → ℕ} {X Y L T : ι → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    {x : Space b X} {y : Space b Y} {l : Space b L} {t : Space b T} {F : ∀ i, Y i → L i}

namespace Func
variable (p : Func y l F)

include p in
omit [(i : ι) → Fintype (Y i)]
    [(i : ι) → DecidableEq (Y i)]
    [(i : ι) → Fintype (L i)]
    [(i : ι) → DecidableEq (L i)] in
theorem label : Pred (y.via l.base) (fun j u => F j.1 u = j.2) := by
  constructor
  intro κ c f e u h
  exact Space.eq (x:=l.via (e.next l.base)) (p.get (e.next l.base) _ h) (draw e l.token)

abbrev part := p.label.sub

abbrev block (x : Space b X) (t : Space b T) :=
  (t.via l.base).prod (p.part.prod (x.via l.base))

def assembly (x : Space b X) (t : Space b T) :
    Bundle l (fun i j => T i × {u // F i u = j} × X i) :=
  Bundle.ofScan l (p.block x t)
omit [(i : ι) → Fintype (X i)]
    [(i : ι) → DecidableEq (X i)]
    [(i : ι) → Fintype (T i)]
    [(i : ι) → DecidableEq (T i)] in
theorem loadBlock (x : Space b X) (t : Space b T) :
    Func (p.block x t) ((t.prod (y.prod x)).via l.base)
      (fun _ u => (u.1,u.2.1.val,u.2.2)) :=
  (Func.id _).prod (p.label.forget.prod (Func.id _))
omit [(i : ι) → Fintype (X i)]
    [(i : ι) → DecidableEq (X i)]
    [(i : ι) → Fintype (T i)]
    [(i : ι) → DecidableEq (T i)] in
theorem unloadBlock (x : Space b X) (t : Space b T) :
    Func (t.prod (y.prod x)) (p.assembly x t).sig
      (fun i u => ⟨F i u.2.1,u.1,⟨u.2.1,rfl⟩,u.2.2⟩) := by
  constructor
  intro κ c f e u v
  have g := (Func.fst t (y.prod x)).get e _ v
  have k := (Func.snd t (y.prod x)).get e _ v
  have h := (Func.fst y x).get e _ k
  have w := (Func.snd y x).get e _ k
  have j := p.get e _ h
  let z := l.select e _ j
  let U (i : κ) : {a // F (f i) a = F (f i) (u i).2.1} := ⟨(u i).2.1,rfl⟩
  have a := (p.label.via z).lift (u:=U) h
  exact Bundle.pair (d:=(p.assembly x t).via e) (u:=fun i => F (f i) (u i).2.1)
    (v:=fun i => ((u i).1,U i,(u i).2.2)) j
    (Space.pair (x:=t.via e) (y:=(p.part.via z).prod (x.via e))
      (u:=fun i => (u i).1) (v:=fun i => (U i,(u i).2.2)) g
      (Space.pair (x:=p.part.via z) (y:=x.via e) (u:=U) (v:=fun i => (u i).2.2) a w))
omit [(i : ι) → Fintype (X i)]
    [(i : ι) → DecidableEq (X i)]
    [(i : ι) → Fintype (T i)]
    [(i : ι) → DecidableEq (T i)] in
theorem blockTotal (x : Space b X) (t : Space b T) (R : ∀ i, L i → ℕ) (i : ι) :
    (∑ j, R i j * (p.block x t).n ⟨i,j⟩) =
      (∑ u, R i (F i u)) * t.n i * x.n i := by
  rw [← Fintype.sum_fiberwise (F i),sum_mul,sum_mul]
  apply sum_congr rfl
  intro j _
  have e (u : {a // F i a = j}) : F i u.val = j := u.property
  simp_rw [e]
  rw [sum_const,card_univ,smul_eq_mul]
  change R i j * (t.n i * (p.part.n ⟨i,j⟩ * x.n i)) = _
  rw [← p.part.card]
  dsimp only
  ac_rfl
end Func
end
end Sharp.Uniform
