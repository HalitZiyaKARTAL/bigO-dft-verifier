import Submission.Sharp.PDeck

set_option autoImplicit false

set_option maxHeartbeats 360000
set_option maxRecDepth 7800
set_option synthInstance.maxSize 2400

/-! # The inner reduction uses as many groups as its current fiber needs -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
open Sharp.Uniform.Zed.Team
open Sharp.Uniform.Team (fee)
open Sharp.Uniform.Panel (groups fits slope offset inner)
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {m g : ι → ℕ} {w : ι → Token} {I J C : ι → Type} [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Fintype (J i)]
    [∀ i, DecidableEq (J i)] [∀ i, Nonempty (C i)] {s : Space b I} {z : Space b C}
    {j : Space b J} {a : Bands.Frame b m} {r : ∀ i, Recipe (m i) (I i) (C i) (J i)}

open Sharp.Uniform.Recipe
variable {T : ι → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] {t : Space b T}
    {H : Sheet s w} {p u n h : ι → ℕ}

variable {R : ι → ℕ} {B : ℕ}
    {A : ∀ i, Tile (R i*R i)}

namespace Panel
open Sharp.Uniform.Zed.Team
variable {V : ι → ℕ}

namespace Deck
variable (l : Deck b A m B)

def Supported (l : Deck b A m B) (H : Sheet s w) (t : Space b T) (n V : ι → ℕ) :=
  Suite H t n m (fun i => l.round.pads.n i*l.round.pads.n i)
    (fun i => menuSize (B*R i) (menuSize (B*R i) 1))
    (fun i => B*R i*(B*R i)) False (fun i => fee (V i) (V i) 1)
variable (ok : l.Supported H t n V) (pos : ∀ i, 0 < t.n i)
    (rate : ∀ i, 1 ≤ V i)
variable {M : ι → ℕ} {a' : Bands.Frame b M}
    {r' : ∀ i, Recipe (M i) (I i) (C i) (J i)}

include ok pos rate in
theorem second (known : Known r' a' s z j) (good : ∀ i, (r' i).ZExact (w i))
    (dim : ∀ i, M i ≤ groups (R i) (m i)) (ctl : ∀ i, z.n i ≤ l.round.pads.n i)
    (terms : ∀ i, j.n i ≤ menuSize (B*R i) 1)
    (size : ∀ i u v, ((r' i).A u v).card ≤ B*R i)
    (ink : ∀ i, (r' i).Inked) :
    Copies (z.prod H.page) (t.prod l.round.pads) n (fun i => (r' i).zProduct (w i))
      (fun i => fee (slope B (V i)) (offset B (stages B (R i)) (R i) (V i)) (R i) (M i)) := by
  have le i := (dim i).trans (l.mid i)
  have g i := groups_mono (r:=R i) (le i)
  have cap i := Nat.pow_le_pow_right (l.round.valid i).pos (g i)
  have N := l.nextRound a' le
  have P := l.types (z:=z) (j:=j) ctl terms
  unfold Supported at ok
  refine N.pass P (H:=H) (n:=n) (t:=t) (p:=V) (u:=V) (h:=fun _ => 1)
    (needInk:=False) (Q:=fun i => B*R i) known good ink (fun bad => bad.elim) size ?_
    (fun i => fits (l.hr i) _) (t.prod l.round.pads) pos
    (fun i => Nat.mul_le_mul_left _ (cap i)) (fun _ => Nat.zero_lt_one)
    (fun i => inner l.big stages_pos (rate i) (l.hr i) _ (l.round.valid i).len)
  exact Suite.limit ok (fun i => (g i).trans (l.mid i)) (fun i => Nat.mul_le_mul (cap i) (ctl i))
    (fun i => menu_mono (terms i)) (fun _ => Nat.le_refl _) (fun _ _ _ => Nat.le_refl _)
include ok pos rate in
theorem middle :
    Suite H (t.prod l.round.pads) n (fun i => groups (R i) (m i)) l.round.pads.n
      (fun i => menuSize (B*R i) 1) (fun i => B*R i) True
      (fun i => fee (slope B (V i)) (offset B (stages B (R i)) (R i) (V i)) (R i)) := by
  constructor
  intro κ c f e C J _ _ _ _ _ M a z j r known good dim ctl terms size ink
  unfold Supported at ok
  exact (l.via e).second (H:=H.via e) (t:=t.via e) (n:=n ∘ f) (V:=V ∘ f)
    (Suite.via ok e) (fun _ => pos _) (fun _ => rate _)
    known good dim ctl terms size (ink trivial)
end Deck
end Panel
end
end Sharp.Uniform.Zed

/-! # Starting the schedule on the product of all private paired sites -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset
open scoped Kronecker
noncomputable section
open Sharp.Uniform.Zed.Team

variable {ι : Type} {mode : Bool} {b : Bench mode ι} {m : ι → ℕ} {w : ι → Token} {J : ι → Type}
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] {j : Space b J} {a : Bands.Frame b m}

open Sharp.Uniform.Recipe
variable {T U : ι → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Fintype (U i)]
    [∀ i, DecidableEq (U i)] {t : Space b T} {y : Space b U} {u n W : ι → ℕ}

namespace Panel

def base (m : ℕ) : Recipe m (Fin m) Unit Unit where
  P _ _ := 1
  A i _ := {i}

theorem base_letter (m : ℕ) (w : Token) (i : Fin m) :
    (base m).zValue w i = (1 : Abel.Sq Unit) ⊗ₖ Abel.Sites.put i w.A := by
  simp [base,Uniform.Recipe.zValue,Abel.RowBatch.stamped,Abel.tensor_point]

theorem base_exact (m : ℕ) (w : Token) : (base m).ZExact w := by
  constructor
  · intro i
    rw [base_letter,← Matrix.mul_kronecker_mul,one_mul,Abel.RowBatch.square w.square,
      Matrix.one_kronecker_one]
  · intro i j
    rw [base_letter,base_letter,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
      Abel.RowBatch.commute _ i j]

theorem base_total (m : ℕ) (w : Token) : (base m).zProduct w =
    (1 : Abel.Sq Unit) ⊗ₖ Abel.RowBatch.power m w.A := by
  rw [Uniform.Recipe.zProduct,Bands.full,funext (base_letter m w),word_kron,word_one,Abel.RowBatch.all_sites]

theorem base_known (a : Bands.Frame b m) :
    Known (fun i => base (m i)) a a.index Space.unit Space.unit := by
  refine ⟨⟨Uniform.Entry.one,fun _ _ => Sparse.one⟩,?_⟩
  let y := a.index.prod Space.unit
  exact Mask.singleton (x:=a.index.via y.base) (u:=fun i => i.2.1)
    ((Func.fst a.index Space.unit).get y.base _ y.token)

theorem no_unit {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {x : Space b X} {A : Mat X X}
    (q : Copies (Space.unit.prod x) t n (fun i => (1 : Abel.Sq Unit) ⊗ₖ A i) W) :
    Copies x t n A W := by
  let E i := (Equiv.punitProd (X i)).symm
  have e : Func x (Space.unit.prod x) (fun i => E i) :=
    Func.pair (F:=fun _ _ => ()) ⟨fun _ _ _ => .wc ((Fintype.equivFin Unit) ()).val⟩ (Func.id x)
  refine (q.perm e).congr fun i => ?_
  ext u v
  simp [E]
end Panel
end
end Sharp.Uniform.Zed

/-! # Running both rounds from the singleton-control problem -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
open Sharp.Uniform.Zed.Team
open Sharp.Uniform.Team (fee)
open Sharp.Uniform.Panel (groups fits slope offset outer)
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {m d : ι → ℕ} {w : ι → Token}
    {I J C : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (C i)] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Nonempty (C i)]
    {s : Space b I} {z : Space b C} {j : Space b J}

open Sharp.Uniform.Recipe
variable {T U : ι → Type}
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    {t : Space b T} {y : Space b U} {H : Sheet s w}
    {p u n W h : ι → ℕ}
variable {R : ι → ℕ} {B : ℕ}
    {A : ∀ i, Tile (R i*R i)}

namespace Panel
open Sharp.Uniform.Zed.Team
variable {q V : ι → ℕ}

namespace Deck
variable (l : Deck b A m B)
    {h' : Sheet l.root.index w}
    (ok : l.Supported h' t n V) (pos : ∀ i, 0 < t.n i)
    (rate : ∀ i, 1 ≤ V i)

include ok pos rate in
theorem first (budget : ∀ i, 36*B*B*(m i).sqrt*V i ≤ W i*(R i*R i)) :
    Copies h'.page ((t.prod l.round.pads).prod l.round.pads) n
      (fun i => Abel.RowBatch.power (m i) (w i).A) W := by
  have q := l.middle (H:=h') ok pos rate
  let y := t.prod l.round.pads
  let z : Space b (fun _ => Unit) := Space.unit
  have unit (i) : z.n i = 1 := Fintype.card_unit
  have P := l.types (z:=z) (j:=z) (fun i => (unit i).le.trans (l.round.pads_pos i))
    (fun i => (unit i).le.trans menu_pos)
  have known := base_known l.root
  have pure (i : ι) : (base (m i)).Pure := fun _ _ => rfl
  have size (i : ι) (v : Fin (m i)) (u : Unit) : ((base (m i)).A v u).card ≤ 1 := by
    simp [base]
  let p := fun i => slope B (V i)
  let d := fun i => offset B (stages B (R i)) (R i) (V i)
  have q' := q.limit (N':=fun i => groups (R i) (m i))
    (Z':=fun i => (A i).size^groups (R i) (m i) * z.n i)
    (K':=fun i => menuSize (B*R i) (z.n i)) (Q':=fun i => B*R i*1)
    (price':=fun i => fee (p i) (d i) (R i)) (fun _ => Nat.le_refl _)
    (fun i => by rw [unit,mul_one]; exact Nat.le_refl _)
    (fun i => menu_mono (unit i).le) (fun i => (Nat.mul_one _).le)
    (fun _ _ _ => Nat.le_refl _)
  have v := l.round.pass P (H:=h') (W:=W) (t:=y) (p:=p) (u:=d) (h:=R) (n:=n)
    known (fun i => base_exact _ _) (fun i => (pure i).inked) (fun _ => pure) size q'
    (fun i => fits (l.hr i) _) (y.prod l.round.pads)
    (fun i => Nat.mul_pos (pos i) (l.round.pads_pos i)) (fun _ => Nat.le_refl _) l.hr
    (fun i => outer l.big stages_pos (rate i) (l.hr i) (l.round.valid i).len
      (l.length i) (budget i))
  exact no_unit (v.congr (fun i => base_total (m i) (w i)))
end Deck
end Panel
end
end Sharp.Uniform.Zed
