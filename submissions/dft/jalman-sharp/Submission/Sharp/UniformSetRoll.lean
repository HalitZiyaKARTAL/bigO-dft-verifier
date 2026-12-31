import Submission.Sharp.UniformParity
import Submission.Sharp.UniformRecipe
import Submission.Sharp.UniformTravel

set_option autoImplicit false

set_option maxRecDepth 7800
set_option synthInstance.maxSize 1400

/-! # A padded alphabet for expanding one ordered word -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 125000
open Marker

open Sharp.Walsh
open Team

namespace Recipe
variable {I C J : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C] [Fintype J]
    {m K g k : ℕ} {r : Recipe m I C J}

def coeff (r : Recipe m I C J) (e : J ≃ Fin K) (u : ℕ) (x : Fin (K+1)) : Sq C :=
  if hu : u < m then
    if hx : x.val < K then r.P ⟨u,hu⟩ (e.symm ⟨x.val,hx⟩) else 0
  else if x.val = 0 then 1 else 0

def bits (r : Recipe m I C J) (e : J ≃ Fin K) (u : ℕ) (x : Fin (K+1)) : Finset I :=
  if hu : u < m then
    if hx : x.val < K then r.A ⟨u,hu⟩ (e.symm ⟨x.val,hx⟩) else ∅
  else ∅
omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem coeff_sparse (e : J ≃ Fin K) (u : ℕ) (x : Fin (K+1))
    (sp : ∀ i j, Sparse (r.P i j) 1) : Sparse (r.coeff e u x) 1 := by
  unfold coeff
  split_ifs <;> first | exact sp _ _ | exact Sparse.one | simp [Sparse]
omit [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C] [Fintype J] in
theorem bits_le (e : J ≃ Fin K) (u : ℕ) (x : Fin (K+1)) {b : ℕ}
    (le : ∀ i j, (r.A i j).card ≤ b) : (r.bits e u x).card ≤ b := by
  unfold bits
  split_ifs <;> first | exact le _ _ | simp

def address (m : ℕ) (i : Fin g) (l : List (Fin k)) (p : ℕ) :=
  if e : p < l.length then i.val*k + (l.get ⟨p,e⟩).val else m
end Recipe
end
end Sharp.Uniform

/-! # Expanding a product into sparse weighted subarrays -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 125000
open Marker

open Sharp.Walsh
open Team

namespace Recipe
variable {I C J : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C] [Fintype J]
    {m K d : ℕ} {r : Recipe m I C J}

abbrev Digits (d K : ℕ) := Fin d → Fin (K+1)

def mat (r : Recipe m I C J) (e : J ≃ Fin K) (a : Fin d → ℕ) (x : Digits d K) :=
  (List.ofFn fun u => r.coeff e (a u) (x u)).prod

def area (r : Recipe m I C J) (e : J ≃ Fin K) (a : Fin d → ℕ) (x : Digits d K) :=
  support (fun u => r.bits e (a u) (x u))
omit [DecidableEq I] [Fintype I] [Fintype J] in
theorem mat_sparse (e : J ≃ Fin K) (a : Fin d → ℕ) (x : Digits d K)
    (sp : ∀ i j, Sparse (r.P i j) 1) : Sparse (r.mat e a x) 1 := by
  induction d with
  | zero => simpa [mat] using (Sparse.one (X:=C))
  | succ d ih =>
    rw [mat,List.ofFn_succ,List.prod_cons]
    exact (coeff_sparse e _ _ sp).mul (ih (fun i => a i.succ) (fun i => x i.succ))
omit [DecidableEq C] [Fintype C] [Fintype J] in
theorem area_le (e : J ≃ Fin K) (a : Fin d → ℕ) (x : Digits d K) {b : ℕ}
    (le : ∀ i j, (r.A i j).card ≤ b) :
    (r.area e a x).card ≤ d*b :=
  support_le _ (fun _ => bits_le _ _ _ le)
end Recipe
end
end Sharp.Uniform

/-! # The next recipe on an active fiber -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 125000
open Marker

open Sharp.Walsh
open Team

namespace Recipe
variable {I C J : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C] [Fintype J]
    {m K g k d L : ℕ} {r : Recipe m I C J} {s : Slot k L} {f : Finset (Fin g)}

variable {t : ℕ}

def location (s : Slot k L) (m d : ℕ) (i : Fin g) (u : Fin s.n) (j : Fin d) :=
  address m i (s.w u) j.val

abbrev Menu (s : Slot k L) (d K : ℕ) := Fin s.n × Digits d K

def roll (r : Recipe m I C J) (e : J ≃ Fin K) (s : Slot k L) (d : ℕ)
    (f : Finset (Fin g)) (o : f ≃ Fin t) :
    Recipe t I (Fiber s f × C) (Menu s d K) where
  P i u := touch s (o.symm i) u.1 ⊗ₖ r.mat e (location s m d (o.symm i).val u.1) u.2
  A i u := r.area e (location s m d (o.symm i).val u.1) u.2
variable (e : J ≃ Fin K) (s : Slot k L) (d : ℕ) (f : Finset (Fin g)) (o : f ≃ Fin t)

omit [Fintype J] in
theorem roll_sparse (a : s.Valid d) (sp : ∀ i j, Sparse (r.P i j) 1) (i u) :
    Sparse ((r.roll e s d f o).P i u) 1 :=
  (touch_sparse (o.symm i) (a.sparse u.1)).kron (mat_sparse e _ u.2 sp)
omit [Fintype J] in
theorem roll_area {p : ℕ} (sz : ∀ i j, (r.A i j).card ≤ p) (i u) :
    ((r.roll e s d f o).A i u).card ≤ d*p :=
  area_le e _ _ sz
end Recipe
end
end Sharp.Uniform

/-! # Bounds on the control alphabet needed for the second stage -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 125000
open Marker

open Sharp.Walsh
open Team

namespace Recipe
variable {I C J : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C] [Fintype J]
    {m K g k d L : ℕ} {r : Recipe m I C J} {s : Slot k L} {f : Finset (Fin g)}

def Pure (r : Recipe m I C J) := ∀ i j, r.P i j = 1
def Inked (r : Recipe m I C J) := ∀ i j u v, Ink (r.P i j u v)
variable {e : J ≃ Fin K}

omit [Fintype I] [DecidableEq I] [Fintype C] [Fintype J] in
theorem Pure.inked (p : r.Pure) : r.Inked := by
  intro i j u v
  rw [p,Matrix.one_apply]
  split
  · exact Ink.one
  exact Ink.zero
omit [Fintype I] [DecidableEq I] [Fintype C] [Fintype J] in
theorem Inked.coeff (p : r.Inked) (a : ℕ) (x : Fin (K+1)) (u v : C) :
    Ink (r.coeff e a x u v) := by
  unfold Recipe.coeff
  split_ifs
  · exact p _ _ _ _
  · exact Ink.zero
  · rw [Matrix.one_apply]
    split
    · exact Ink.one
    exact Ink.zero
  exact Ink.zero
omit [Fintype I] [DecidableEq I] [Fintype C] [Fintype J] in
theorem Pure.coeff (p : r.Pure) (a : ℕ) (x : Fin (K+1)) :
    r.coeff e a x = 0 ∨ r.coeff e a x = 1 := by
  unfold Recipe.coeff
  split_ifs <;> first | exact Or.inr (p _ _) | simp
omit [DecidableEq I] [Fintype I] [Fintype J] in
theorem Pure.mat (p : r.Pure) (a : Fin d → ℕ) (x : Digits d K) :
    r.mat e a x = 0 ∨ r.mat e a x = 1 := by
  induction d with
  | zero => simp [Recipe.mat]
  | succ d ih =>
    rw [Recipe.mat,List.ofFn_succ,List.prod_cons]
    rcases p.coeff (e:=e) (a 0) (x 0) with h|h
    · simp [h]
    simp only [h,one_mul]
    exact ih _ _
omit [Fintype J] in
theorem Pure.roll {t : ℕ} (p : r.Pure) (a : s.Inked) (o : f ≃ Fin t) :
    (r.roll e s d f o).Inked := by
  rintro i ⟨j,x⟩ ⟨u,v⟩ ⟨y,z⟩
  have c : Ink (touch s (o.symm i) j u y) := by
    rw [touch,Matrix.of_apply]
    split
    · exact a.coeff _ _ _
    exact Ink.zero
  simp only [Recipe.roll,Matrix.kronecker_apply]
  rcases p.mat (e:=e) (location s m d (o.symm i).val j) x with h|h
  · rw [h,Matrix.zero_apply,mul_zero];exact Ink.zero
  rw [h,Matrix.one_apply]
  split
  · rw [mul_one];exact c
  rw [mul_zero];exact Ink.zero
end Recipe
end
end Sharp.Uniform

/-! # Reading padded coefficients and support masks -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 120000
open Marker Team
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {m w g : ι → ℕ} {I J C : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    [∀ i, Nonempty (C i)] {s : Space b I} {z : Space b C} {j : Space b J} {a : Bands.Frame b m}
    {r : ∀ i, Recipe (m i) (I i) (C i) (J i)}

theorem decideCases {P Q : ι → Prop} (a : b.Decides P)
    (h : (b.onlyWhere P).Decides fun i => Q i.val)
    (g : (b.onlyWhere fun i => ¬ P i).Decides fun i => Q i.val) : b.Decides Q := by
  classical
  refine ⟨fun i => if Q i then 1 else 0,casesN a ?_ ?_,?_⟩
  · exact iteN h (.wc 1) (.wc 0)
  · exact iteN g (.wc 1) (.wc 0)
  · intro i; by_cases v : Q i <;> simp [v]
omit [(i : ι) → Fintype (I i)] [(i : ι) → DecidableEq (I i)] in
theorem Mask.cases {P : ι → Prop} {A : ∀ i, Finset (I i)} (t : b.Decides P)
    (h : Mask (s.via (restricted b P)) (fun i => A i.val))
    (j : Mask (s.via (restricted b fun i => ¬P i)) (fun i => A i.val)) :
    Mask s A := by
  constructor
  intro κ c f e u p
  apply decideCases (decidesVia t e)
  · exact Pred.get h (restrictMap e P) (fun i => u i.val) (draw (restricted c _) p)
  · exact Pred.get j (restrictMap e (fun i => ¬P i)) (fun i => u i.val) (draw (restricted c _) p)

namespace Recipe.Known
variable (h : Known r a s z j) {u : ι → ℕ} {v : ∀ i, Fin (j.n i+1)}
    (p : b.PolyWord u) (t : b.PolyWord fun i => (v i).val)

omit [∀ i, DecidableEq (J i)] [∀ i, Fintype (J i)] in
theorem link {u : ∀ i, Fin (m i)} {v : ∀ i, Fin (j.n i)}
    (p : b.PolyWord fun i => (u i).val) (t : b.PolyWord fun i => (v i).val) :
    b.PolyReads (a.index.prod j).scan (fun i => ⟨i,u i,(j.id i).symm (v i)⟩) :=
  (a.index.prod j).select (PolyReads.along b id) _
    (Space.pair (x:=a.index) (y:=j) (u:=u) (v:=fun i => (j.id i).symm (v i)) p
      (Space.decode (s:=j) t))
omit [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)] [∀ i, Fintype (I i)]
    [∀ i, Fintype (J i)] [∀ i, Nonempty (C i)] in
include h p t in
theorem coeff : Entry z z (fun i => (r i).coeff (j.id i) (u i) (v i)) := by
  let R i := u i < m i ∧ (v i).val < j.n i
  apply Entry.cases ((Decides.lt p a.word).both (Decides.lt t j.size))
  · let e := restricted b R
    let g := link (a:=a.via e) (j:=j.via e)
      (u:=fun i => ⟨u i.val,i.property.1⟩) (v:=fun i => ⟨(v i.val).val,i.property.2⟩)
      (draw e p) (draw e t)
    refine ((h.via e).terms.coeff.via g).congr ?_
    intro i
    rw [Recipe.coeff,dite_eq_left i.property.1,dite_eq_left i.property.2]
    rfl
  · let e := restricted b (fun i => ¬ R i)
    refine (Entry.branch (((Decides.lt (draw e p) (draw e a.word)).neg).both
      (Decides.eq (draw e t) (.wc 0))) Entry.one Entry.zero).congr ?_
    intro i
    have w := i.property
    unfold R at w
    unfold Recipe.coeff
    split_ifs <;> first | rfl | tauto
omit [∀ i, DecidableEq (C i)] [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]
    [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] [∀ i, Nonempty (C i)] in
include h p t in
theorem bits : Mask s (fun i => (r i).bits (j.id i) (u i) (v i)) := by
  let R i := u i < m i ∧ (v i).val < j.n i
  apply Mask.cases ((Decides.lt p a.word).both (Decides.lt t j.size))
  · let e := restricted b R
    let g := link (a:=a.via e) (j:=j.via e)
      (u:=fun i => ⟨u i.val,i.property.1⟩) (v:=fun i => ⟨(v i.val).val,i.property.2⟩)
      (draw e p) (draw e t)
    refine ((h.via e).support.via g).congr ?_
    intro i x
    rw [Recipe.bits,dite_eq_left i.property.1,dite_eq_left i.property.2]
    rfl
  · refine (Mask.empty _).congr fun i x => ?_
    have w := i.property

    unfold Recipe.bits
    split_ifs <;> first | rfl | tauto
end Recipe.Known
end
end Sharp.Uniform

/-! # Indexing the simultaneous copies of a short stage -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 120000
open Marker Team
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {m w k L g : ι → ℕ} {I J C : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    [∀ i, Nonempty (C i)] {z : Space b C} {j : Space b J} {a : Bands.Frame b m}
    {r : ∀ i, Recipe (m i) (I i) (C i) (J i)} {o : ∀ i, Slot (k i) (L i)}

structure Press (b : Bench mode ι) (o : ∀ i, Slot (k i) (L i)) (g : ι → ℕ) : Prop where
  frame : Bands.Frame b g
  labels : b.PolyWord L
  width : b.PolyWord k
  size : Small b.size fun i => L i^g i
  known : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
    Slot.Known c (fun i => o (f i))

namespace Press
variable (p : Press b o g)

include p in
theorem via (e : c.PolyReads b f) :
    Press c (fun i => o (f i)) (fun i => g (f i)) :=
  ⟨p.frame.via e,draw e p.labels,draw e p.width,(p.size.reindex _).trans e.size,
    fun e' => p.known (e'.next e)⟩
include p in
theorem here : Slot.Known b o := p.known (PolyReads.along b id)

abbrev controls : Space b (fun i => Pad (g i) (L i)) :=
  p.frame.index.arr (Space.fin p.labels) p.size

theorem read {u : ∀ i, Pad (g i) (L i)} {v : ∀ i, Fin (g i)}
    (h : b.PolyWord fun i => p.controls.rank i (u i)) (q : b.PolyWord fun i => (v i).val) :
    b.PolyWord fun i => (u i (v i)).val :=
  Space.read (x:=p.frame.index) (y:=Space.fin p.labels) (cap:=p.size) (u:=v) (v:=u) h q

theorem masks : Func p.controls p.frame.all (fun i => mask (o i)) := by
  constructor
  intro κ c f e u h
  let q := p.via e
  refine Mask.rank (x:=q.frame.index) (S:=fun i => mask (o (f i)) (u i)) ?_ q.frame.cap
  constructor
  intro μ z t a v w
  have l := (q.via a).read (u:=fun i => u (t i)) (v:=v) (draw a h) w
  exact ((q.known a).active _ l).of_iff fun _ => mem_mask
variable {F : ∀ i, Finset (Fin (g i))} (M : Mask p.frame.index F)

include M in
theorem eqMask : Pred p.controls (fun i u => mask (o i) u = F i) := by
  constructor
  intro κ c f e u h
  exact Space.eq (x:=p.frame.all.via e) (p.masks.get e u h) (draw e (M.rank p.frame.cap))

abbrev slice := (p.eqMask M).sub

theorem diagonal (ink : ∀ i, (o i).Inked) :
    Entry p.controls p.controls (fun i => tensor fun _ : Fin (g i) => (o i).mono) := by
  constructor
  intro κ c f e u v l r
  let a := p.via e
  let y := a.frame.index
  let q := a.via y.base
  have h := q.read (u:=fun i => u i.1) (v:=Sigma.snd) (draw y.base l) y.token
  have t := q.read (u:=fun i => v i.1) (v:=Sigma.snd) (draw y.base r) y.token
  refine Weight.prodInk (u:=fun i j => (o (f i)).mono (u i j) (v i j))
    y ((a.known y.base).mono _ _ h t) (fun _ _ => (ink _).mono ..) ?_
  refine (a.frame.cap.mul a.frame.cap).mono ?_
  intro i
  change 4^g (f i) ≤ 2^g (f i) * 2^g (f i)
  rw [← mul_pow]
  exact Nat.le_refl _
end Press
end
end Sharp.Uniform

/-! # Reading active transitions and word addresses -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 120000
open Marker Team
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {m d w k L g : ι → ℕ} {I J C : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    [∀ i, Nonempty (C i)] {a : Bands.Frame b m} {r : ∀ i, Recipe (m i) (I i) (C i) (J i)}
    {o : ∀ i, Slot (k i) (L i)}

namespace Press
open Function Recipe
variable (p : Press b o g) {F : ∀ i, Finset (Fin (g i))} (M : Mask p.frame.index F)
    {l : ∀ i, Fin (g i)} {t : ∀ i, Fin (o i).n}
    (q : b.PolyWord fun i => (l i).val) (ht : b.PolyWord fun i => (t i).val)

include q in
theorem updateRank {u v : ∀ i, Pad (g i) (L i)}
    (x : b.PolyWord fun i => p.controls.rank i (u i))
    (y : b.PolyWord fun i => p.controls.rank i (v i)) :
    b.PolyWord fun i => p.controls.rank i (update (u i) (l i) (v i (l i))) := by
  refine Space.build (x:=p.frame.index) (y:=Space.fin p.labels)
    (v:=fun i => update (u i) (l i) (v i (l i))) (cap:=p.size) ?_
  intro κ c f e w r
  refine (iteN (Space.eq (x:=p.frame.index.via e) r (draw e q))
    (draw e (p.read (u:=v) (v:=l) y q))
    ((p.via e).read (u:=fun i => u (f i)) (v:=w) (draw e x) r)).congr ?_
  intro i
  by_cases h : w i = l (f i)
  · rw [ite_eq_left h,h,update_self]
    rfl
  · rw [ite_eq_right h,update_of_ne h]
    rfl
include ht in
theorem pressed {u : ∀ i, F i} (hu : b.PolyWord fun i => (u i).val.val) :
    Entry (p.slice M) (p.slice M) (fun i => touch (o i) (u i) (t i)) := by
  constructor
  intro κ c f e v w x y
  let a := p.via e
  have q := draw e hu
  have V := (p.eqMask M).forget.get e v x
  have W := (p.eqMask M).forget.get e w y
  have U := a.updateRank (l:=fun i => (u (f i)).val) q V W
  have h := (p.known e).P (fun i => t (f i)) (fun i => head (u (f i)) (v i))
    (fun i => head (u (f i)) (w i)) (draw e ht)
    (a.read (u:=fun i => (v i).val) (v:=fun i => (u (f i)).val) V q)
    (a.read (u:=fun i => (w i).val) (v:=fun i => (u (f i)).val) W q)
  exact Weight.branch (Space.eq (x:=a.controls) U W) h Weight.zero
include q ht p in
theorem locationWord (hm : b.PolyWord m) {x : ∀ i, Fin (d i)}
    (hx : b.PolyWord fun i => (x i).val) :
    b.PolyWord fun i => location (o i) (m i) (d i) (l i) (t i) (x i) := by
  let R i := (x i).val < ((o i).w (t i)).length
  apply casesN (Decides.lt hx (p.here.length t ht))
  · let e := restricted b R
    have L := (p.known e).letter (fun i => t i.val)
      (fun i => ⟨(x i.val).val,i.property⟩) (draw e ht) (draw e hx)
    refine ((draw e (q.mul p.width)).add L).congr fun i => ?_
    rw [location,address,dite_eq_left i.property]
  · let e := restricted b fun i => ¬R i
    refine (draw e hm).congr fun i => ?_
    rw [location,address,dite_eq_right i.property]
end Press
end
end Sharp.Uniform

/-! # Reading the coefficients on the old control and private coordinates -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 120000
open Marker Team
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {m d w k L g : ι → ℕ} {I J C : ι → Type}
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Nonempty (C i)]
    {s : Space b I} {z : Space b C} {j : Space b J} {a : Bands.Frame b m}
    {r : ∀ i, Recipe (m i) (I i) (C i) (J i)}
    {o : ∀ i, Slot (k i) (L i)}
open Recipe

structure Typeset (d : ι → ℕ) (z : Space b C) (j : Space b J) : Prop where
  word : b.PolyWord d
  radix : Small b.size fun i => 4^d i
  cap : Small b.size fun i => (j.n i+1)^d i
  paths : Small b.size fun i => z.n i^(d i+1)

namespace Typeset
variable (p : Typeset d z j)

include p in
omit [(i : ι) → Fintype (C i)]
    [(i : ι) → DecidableEq (C i)]
    [(i : ι) → Fintype (J i)]
    [(i : ι) → DecidableEq (J i)]
    [∀ (i : ι), Nonempty (C i)] in
theorem via (e : c.PolyReads b f) : Typeset (fun i => d (f i)) (z.via e) (j.via e) :=
  ⟨draw e p.word,(p.radix.reindex _).trans e.size,(p.cap.reindex _).trans e.size,
    (p.paths.reindex _).trans e.size⟩

abbrev digits := (Space.fin p.word).arr (Space.fin (j.size.add (.wc 1))) p.cap
abbrev menu (h : Press b o g) := (Space.fin h.here.n).prod p.digits
omit [(i : ι) → Fintype (C i)]
    [(i : ι) → DecidableEq (C i)]
    [(i : ι) → Fintype (J i)]
    [(i : ι) → DecidableEq (J i)]
    [∀ (i : ι), Nonempty (C i)] in
theorem read {u : ∀ i, Digits (d i) (j.n i)} {v : ∀ i, Fin (d i)}
    (h : b.PolyWord fun i => p.digits.rank i (u i)) (q : b.PolyWord fun i => (v i).val) :
    b.PolyWord fun i => (u i (v i)).val :=
  Space.read (x:=Space.fin p.word) (y:=Space.fin (j.size.add (.wc 1)))
    (cap:=p.cap) (v:=u) (u:=v) h q
variable (h : Press b o g) {u : ∀ i, Fin (g i)} {t : ∀ i, Fin (o i).n}
    {v : ∀ i, Digits (d i) (j.n i)}
    (l : b.PolyWord fun i => (u i).val) (ht : b.PolyWord fun i => (t i).val)
    (hv : b.PolyWord fun i => p.digits.rank i (v i)) (q : Recipe.Known r a s z j)

omit [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)] [∀ i, Fintype (I i)]
    [∀ i, Fintype (J i)] [∀ i, Nonempty (C i)] in
include h l ht hv q in
theorem matEntry (ink : ∀ i, (r i).Inked) :
    Entry z z (fun i => (r i).mat (j.id i)
      (location (o i) (m i) (d i) (u i) (t i)) (v i)) := by
  refine Walk.Valid.entry (x:=z) (n:=d)
    (A:=fun i w => (r i).coeff (j.id i) (location (o i) (m i) (d i) (u i) (t i) w) (v i w))
    ⟨p.word,p.radix,p.paths,fun i w x y => (ink i).coeff ..,?_⟩
  let y := Space.fin p.word
  have w := (h.via y.base).locationWord (l:=fun i => u i.1) (t:=fun i => t i.1)
    (draw y.base l) (draw y.base ht) (draw y.base a.word) (x:=Sigma.snd) y.token
  have x := (p.via y.base).read (u:=fun i => v i.1) (v:=Sigma.snd) (draw y.base hv) y.token
  exact (q.via y.base).coeff (v:=fun i => v i.1 i.2) w x
omit [∀ i, DecidableEq (C i)] [∀ i, DecidableEq (J i)] [∀ i, Fintype (J i)]
    [∀ i, Nonempty (C i)] in
include h l ht hv q in
theorem areaMask :
    Mask s (fun i => (r i).area (j.id i)
      (location (o i) (m i) (d i) (u i) (t i)) (v i)) := by
  constructor
  intro κ c f e x hx
  let y := Space.fin (draw e p.word)
  let z := y.base.next e
  have w := (h.via z).locationWord (l:=fun i => u (f i.1)) (t:=fun i => t (f i.1))
    (draw z l) (draw z ht) (draw z a.word) (x:=Sigma.snd) y.token
  have d' := (p.via z).read (u:=fun i => v (f i.1)) (v:=Sigma.snd) (draw z hv) y.token
  have A := (q.via z).bits (v:=fun i => v (f i.1) i.2) w d'
  let T i k := (r (f i)).bits (j.id (f i))
    (location (o (f i)) (m (f i)) (d (f i)) (u (f i)) (t (f i)) k) (v (f i) k)
  have D := A.mem (u:=fun i : Σ j : κ, Fin (d (f j)) => x i.1) (draw y.base hx)
  have S := y.sum (v:=fun i k => if x i ∈ T i k then 1 else 0) (iteN D (.wc 1) (.wc 0))
  refine (Decides.eq (S.residue (.wc 2)) (.wc 1)).of_iff fun i => ?_
  simp [area,Team.support,hits,T]
end Typeset
end
end Sharp.Uniform

/-! # Uniform extraction of the recipe for each group of active controls -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 120000
open Marker Team
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {m d k L g : ι → ℕ} {I J C : ι → Type}
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Nonempty (C i)] {s : Space b I}
    {z : Space b C} {j : Space b J} {a : Bands.Frame b m}
    {r : ∀ i, Recipe (m i) (I i) (C i) (J i)} {o : ∀ i, Slot (k i) (L i)}

open Recipe
variable {F : ∀ i, Finset (Fin (g i))}

theorem Mask.frame {a : Bands.Frame b g} (M : Mask a.index F) :
    Bands.Frame b M.points.n := by
  refine ⟨M.points.size,a.cap.mono fun i => Nat.pow_le_pow_right (by decide) ?_⟩
  rw [M.count]
  exact (card_le_univ _).trans (Fintype.card_fin _).le

namespace Typeset
variable (p : Typeset d z j) (h : Press b o g) (M : Mask h.frame.index F)

abbrev next (_p : Typeset d z j) (h : Press b o g) (M : Mask h.frame.index F)
    (r : ∀ i, Recipe (m i) (I i) (C i) (J i)) :=
  fun i => (r i).roll (j.id i) (o i) (d i) (F i) (M.points.id i)
omit [∀ i, DecidableEq (J i)] [∀ i, Fintype (J i)] [∀ i, Nonempty (C i)] in
theorem rollKnown (q : Recipe.Known r a s z j) (ink : ∀ i, (r i).Inked)
    (v : ∀ i, (o i).Valid (d i)) :
    Recipe.Known (p.next h M r) M.frame s ((h.slice M).prod z) (p.menu h) := by
  let y := M.frame.index.prod (p.menu h)
  let e := y.base
  let l (i : Σ t, Fin (M.points.n t) × Menu (o t) (d t) (j.n t)) :=
    (M.points.id i.1).symm i.2.1
  have L := (Func.fst M.frame.index (p.menu h)).get e _ y.token
  have B := (Func.snd M.frame.index (p.menu h)).get e _ y.token
  have T := (Func.fst (Space.fin h.here.n) p.digits).get e _ B
  have U := (Func.snd (Space.fin h.here.n) p.digits).get e _ B
  have A := Space.decode (s:=M.points.via e) (u:=fun i => i.2.1) L
  have K := (Pred.forget M).get e l A
  let h' := h.via e
  let p' := p.via e
  have mat := p'.matEntry h' (u:=fun i => (l i).val) (t:=fun i => i.2.2.1)
    (v:=fun i => i.2.2.2) K T U (q.via e) (fun _ => ink _)
  have area := p'.areaMask h' (u:=fun i => (l i).val) (t:=fun i => i.2.2.1)
    (v:=fun i => i.2.2.2) K T U (q.via e)
  have touch := h'.pressed (M.via e) (u:=l) (t:=fun i => i.2.2.1) T K
  refine ⟨⟨touch.kron mat,?_⟩,area⟩
  intro i u
  exact roll_sparse (j.id i) (o i) (d i) (F i) (M.points.id i) (v i)
    (fun t x => q.terms.sparse i (t,x)) u.1 u.2
end Typeset
end
end Sharp.Uniform
