import Submission.Sharp.UniformReadPair
import Submission.Sharp.UniformTrim

set_option autoImplicit false

set_option maxRecDepth 7800

/-! # Computing the signed directions in the low interval -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 100000
open Schedule.Sweep
set_option synthInstance.maxSize 1200

namespace Bands
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {n H k : ι → ℕ} {X : ι → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {x : Space b X}

namespace Frame
variable (a : Frame b n) (h : b.PolyWord H)
    {u : ∀ i, Fin (n i)} (w : b.PolyWord fun i => (u i).val)

include w in
theorem atom :
    Entry (a.low h) (a.low h) (fun i => Schedule.Sweep.atom (H i) (u i)) := by
  constructor
  intro κ c f e v t p q
  let y := a.via e
  let k := draw e h
  have hv := y.read k (u:=v) p
  have hu : c.PolyWord (fun j => y.index.rank j (u (f j))) := draw e w
  have er := hv.erase (u:=fun j => u (f j)) hu
  have eq := (y.limited k).lift (u:=fun j => Schedule.Sweep.drop (v j) (u (f j)))
    (er.rank y.cap)
  exact Weight.branch ((hv.mem hu).both
    (Space.eq (x:=y.low k) (u:=fun j => Schedule.Sweep.drop (v j) (u (f j))) (u':=t) eq q))
    Weight.one Weight.zero
include w in
theorem letter (l : Bool) :
    Entry (a.low h) (a.low h) (fun i => Schedule.Sweep.letter l (H i) (u i)) := by
  cases l
  · exact (a.atom h w).transpose
  · exact a.atom h w
end Frame
end Bands
end
end Sharp.Uniform

/-! # A uniform list of sparse controls and stamped subarrays for each letter -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 110000
open Sharp.Walsh Marker RowBatch
set_option synthInstance.maxSize 1400
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {v : ι → ℕ} {I T : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] {s : Space b I} {t : Space b T}

variable {G C J : ι → Type} [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)] [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (C i)] [∀ i, Nonempty (C i)] [∀ i, Fintype (J i)] {g : Space b G}
    {z : Space b C} {j : Space b J} {P : Matrices J C} {A : ∀ i, J i → Finset (I i)}

structure Recipe (m : ℕ) (I C J : Type) where
  P : Fin m → J → Sq C
  A : Fin m → J → Finset I

namespace Recipe
section
variable {m : ℕ} {I C J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype C] [DecidableEq C]
open Schedule.Sweep
def key (r : Recipe m I C J) (H : ℕ) (l : Bool) (u : Fin m × J) :=
  letter l H u.1 ⊗ₖ r.P u.1 u.2
end

variable {m H : ι → ℕ} {a : Bands.Frame b m} {r : ∀ i, Recipe (m i) (I i) (C i) (J i)}

structure Known (r : ∀ i, Recipe (m i) (I i) (C i) (J i))
    (a : Bands.Frame b m) (s : Space b I) (z : Space b C) (j : Space b J) : Prop where
  terms : Lines (a.index.prod j) z (fun i u => (r i).P u.1 u.2)
  support : Mask (s.via (a.index.prod j).base) (fun i => (r i.1).A i.2.1 i.2.2)

namespace Known
variable (p : Known r a s z j)

omit [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)] in
include p in
omit [(i : ι) → DecidableEq (C i)] [∀ (i : ι), Nonempty (C i)] [(i : ι) → Fintype (J i)] in
theorem via (e : c.PolyReads b f) :
    Known (fun i => r (f i)) (a.via e) (s.via e) (z.via e) (j.via e) := by
  let y := (a.via e).index.prod (j.via e)
  let g := (a.index.prod j).select (y.base.next e) Sigma.snd y.token
  exact ⟨⟨p.terms.coeff.via g,fun i => p.terms.sparse _⟩,p.support.via g⟩
include p in
omit [(i : ι) → Fintype (I i)]
    [(i : ι) → DecidableEq (I i)]
    [(i : ι) → DecidableEq (C i)]
    [∀ (i : ι), Nonempty (C i)]
    [(i : ι) → Fintype (J i)] in
theorem keys (u : b.PolyWord H) (l : Bool) :
    Lines (a.index.prod j) ((a.low u).prod z) (fun i => (r i).key (H i) l) := by
  let y := a.index.prod j
  have k : y.scan.PolyWord (fun i => i.2.1.val) :=
    (Func.fst a.index j).get y.base _ y.token
  have v := (a.via y.base).letter (draw y.base u) (u:=fun i => i.2.1) k l
  exact ⟨v.kron p.terms.coeff, fun i x =>
    (Schedule.Sweep.letter_sparse l (H i) x.1).kron (p.terms.sparse i x)⟩
end Known
end Recipe
end
end Sharp.Uniform
