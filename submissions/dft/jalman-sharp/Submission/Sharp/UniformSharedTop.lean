import Submission.Sharp.UniformZGrid
import Submission.Sharp.UniformTracks
import Submission.Sharp.UniformMarks
import Submission.Sharp.UniformZCollect
import Submission.Sharp.CShareSecond

set_option autoImplicit false

set_option maxRecDepth 7800
set_option synthInstance.maxSize 2600

/-! # Reindexing a full set of simultaneous cell changes -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 180000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {f : κ → ι}

open Abel (Tone)
open Abel.Cell (Kind)
variable {D I : ι → Type} [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    {Y : Type} [Fintype Y] [DecidableEq Y] {r : Space b I} {s : Space b D} {G : ∀ i, Tone (D i)}

namespace Board
variable (u : Board r s Y)

include u

theorem tileCap (v : Option Y) : Small b.size fun i => (u.spare v).n i ^ r.n i :=
  u.mem.size.small.mono fun i =>
    Nat.pow_le_pow_left (Nat.pow_le_pow_right (s.positive i) ((separate v).le i)) _

abbrev tiles (v : Option Y) := r.arr (u.spare v) (u.tileCap v)

theorem blockCap : Small b.size fun i => s.n i ^ r.n i :=
  u.mem.size.small.mono fun i =>
    Nat.pow_le_pow_left
      (Nat.le_self_pow (by simp [Fintype.card_option] : Fintype.card (Option Y) ≠ 0) _) _

abbrev blocks := r.arr s u.blockCap

theorem unpack (l v : Option Y) :
    Func u.mem (u.blocks.prod (u.tiles v))
      (fun i => Abel.Cell.regrid (fun _ => (l,v)) (D i)) := by
  have f := (u.cellAt v).collected (s:=r) (large:=u.mem.size.small) (cap:=u.blockCap)
  have w := (u.side l v).collected (s:=r) (large:=u.mem.size.small) (cap:=u.tileCap v)
  exact f.pair w
variable {T : ι → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    {t : Space b T} {ρ : Tariff ι} {n : ℕ}

theorem many {H : Mat D D}
    (a : Cost ρ u.blocks t (fun i => Abel.tensor (fun _ : I i => H i)) n) (k : Kind Y) :
    Cost ρ u.mem t (fun i => Abel.Cell.many (fun _ => k) (H i)) n := by
  let p := u.unpack k.1 k.2
  exact ((a.right (u.tiles k.2)).perm p p).congr fun _ => (Abel.Cell.many_eq _ _).symm

theorem reverse
    (a : Cost ρ u.blocks t (fun i => Abel.tensor (fun _ : I i => (G i).matrix)) n) :
    Cost ρ u.blocks t (fun i => Abel.tensor (fun _ : I i => (G i).reverse)) n := by
  let p : ∀ i, (I i → D i) ≃ (I i → D i) := fun _ => Equiv.neg _
  exact a.perm (p:=p) (q:=fun _ => Equiv.refl _) (u.group.power r u.blockCap).minus (Func.id _)
end Board
end
end Sharp.Uniform.Zed

/-! # Translation witnesses for simultaneous diagonalized cell moves -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 180000
variable {ι : Type} {mode : Bool} {b : Bench mode ι}

open Abel.Cell (Kind Grid)
variable {D I X : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    {x : Space b X} {r : Space b I} {s : Space b D}
    {S : ∀ i, Abel.Spectrum (X i)} {G : ∀ i, Abel.Tone (D i)}
open Abel.Cell (shade shades)
namespace Board
variable (u : Board r s Y) (V : Abel.Digit.Device Y U) (k : Kind Y)

include u

theorem shade_trace {a : ∀ i, Abel.Shared.Pair (S i) (G i)}
    (h : Trace x s a) {z : ∀ i, Abel.Cell.Bank Y (D i)}
    (w : b.PolyWord fun i => u.bank.rank i (z i)) :
    Carrier x S (fun i ξ => shade V (G i) k.1 k.2 ((a i).x ξ) ((a i).y ξ) (z i)) := by
  by_cases e : k.1 = k.2
  · simp only [shade,ite_eq_left e]
    exact Carrier.one
  simp only [shade,ite_eq_right e]
  let a₀ := PolyReads.along b id
  have p := h.left.get a₀ _ ((u.shift V k.1 k.2).get a₀ z w)
  have q := h.right.get a₀ _ ((u.cellAt k.2).get a₀ z w)
  exact p.mul q

theorem diagonal {a : ∀ i, I i → Abel.Shared.Pair (S i) (G i)}
    (h : Trace (x.via r.base) (s.via r.base) (fun i => a i.1 i.2))
    {z : ∀ i, Grid (I i) Y (D i)}
    (w : b.PolyWord fun i => u.mem.rank i (z i)) :
    Carrier x S (fun i ξ => shades V (fun _ => k) (a i) ξ (z i) (z i)) := by
  let v (i : ι) (t : I i) (ξ : X i) :=
    shade V (G i) k.1 k.2 ((a i t).x ξ) ((a i t).y ξ) (z i t)
  have row : r.scan.PolyWord (fun i => u.bank.rank i.1 (z i.1 i.2)) :=
    Space.read (x:=r.via r.base) (y:=u.bank.via r.base)
      (cap:=(u.mem.size.small.reindex _).trans r.base.size)
      (u:=Sigma.snd) (v:=fun j => z j.1) (draw r.base w) r.token
  refine (Carrier.prod (a:=v) r ((u.via r.base).shade_trace V k h
    (z:=fun i => z i.1 i.2) row)).congr ?_
  intro i ξ
  simp [v,shades,Abel.tensor]
end Board
end
end Sharp.Uniform.Zed

/-! # The generated sparse operator in the common cell basis -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 180000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}

open Abel.Cell (Kind Grid)
variable {D I X : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    {x : Space b X} {r : Space b I} {s : Space b D}
    {S : ∀ i, Abel.Spectrum (X i)} {G : ∀ i, Abel.Tone (D i)}
open Abel.Cell (shades)
variable {a : ∀ i, I i → Abel.Shared.Pair (S i) (G i)}

omit [(i : ι) → Fintype (I i)] [(i : ι) → DecidableEq (I i)] [∀ (i : ι), Nonempty (I i)] in
theorem Trace.scanVia
    (h : Trace (x.via r.base) (s.via r.base) (fun i => a i.1 i.2))
    (e : c.PolyReads b f) :
    Trace ((x.via e).via (r.via e).base) ((s.via e).via (r.via e).base)
      (fun j => a (f j.1) j.2) :=
  h.via (r.select ((r.via e).base.next e) Sigma.snd (r.via e).token)

namespace Board
variable (u : Board r s Y) (V : Abel.Digit.Device Y U) (k : Kind Y)

omit [(i : ι) → DecidableEq (I i)] [∀ (i : ι), Nonempty (I i)] in
theorem off (i : ι) (ξ : X i) {z w : Grid (I i) Y (D i)} (ne : z ≠ w) :
    shades V (fun _ => k) (a i) ξ z w = 0 := by
  obtain ⟨j,h⟩ : ∃ j, z j ≠ w j := not_forall.mp (mt funext ne)
  exact prod_eq_zero (mem_univ j)
    (by simp [h])

theorem seen
    (h : Trace (x.via r.base) (s.via r.base) (fun i => a i.1 i.2)) :
    Seen x u.mem S (fun i => shades V (fun _ => k) (a i)) := by
  constructor
  intro κ c f e v w l m
  have gen := Func.fst u.mem x
  have l' := gen.get e v l
  have m' := gen.get e w m
  let P i := (v i).1 = (w i).1
  apply Money.cases (Space.eq (x:=u.mem.via e) l' m')
  · let t := restricted c P
    let p := t.next e
    have y := ((u.via p).diagonal (x:=x.via p) (S:=fun i => S (f i.val))
      (G:=fun i => G (f i.val)) (a:=fun i => a (f i.val)) V k (Trace.scanVia (a:=a) h p)
      (z:=fun i => (v i.val).1) (draw t l')).entry
    have z := (Func.snd u.mem x).get e v l
    have z' := (Func.snd u.mem x).get e w m
    refine (y.get (PolyReads.along _ id) _ _ (draw t z) (draw t z')).congr fun i => ?_
    change _ = (S (f i.val)).scalar
      (fun ξ => shades V (fun _ => k) (a (f i.val)) ξ (v i.val).1 (w i.val).1)
      (v i.val).2 (w i.val).2
    rw [←show (v i.val).1=(w i.val).1 from i.property]
    rfl
  · refine Money.zero.congr fun i => ?_
    change 0 = (S (f i.val)).scalar
      (fun ξ => shades V (fun _ => k) (a (f i.val)) ξ (v i.val).1 (w i.val).1)
      (v i.val).2 (w i.val).2
    simp only [off V k (a:=a) _ _ i.property,Abel.Spectrum.scalar_zero,Matrix.zero_apply]
end Board
end
end Sharp.Uniform.Zed

/-! # Physical arrays for the two calculations on marked rows -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 180000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}

open Abel.Cell (Kind)
variable {D I X : ι → Type} [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {Y : Type} [Fintype Y] [DecidableEq Y]
    {x : Space b X} {r : Space b I} {s : Space b D} {S : ∀ i, Abel.Spectrum (X i)}

variable {C W T : ι → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (W i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] {z : Space b C}
    {w : Space b W} {t : Space b T} {k : ι → ℕ} {ρ : Tariff ι}

abbrev Tag (Y : Type) (n : ℕ) := Abel.Shared.Stack (Kind Y) n

abbrev Room (C X I W Y D : Type) := Abel.Shared.Store C I W Y D × X
abbrev Full (C X I W Y D : Type) (n : ℕ) := Tag Y n × Room C X I W Y D

structure Hall (r : Space b I) (s : Space b D) (Y : Type) [Fintype Y] [DecidableEq Y]
    (k : ι → ℕ) : Prop extends Board r s Y where
  word : b.PolyWord k
  cap : Small b.size fun i => 2^r.n i
  banked : Small b.size fun i => 2^k i

namespace Hall
variable (a : Hall r s Y k)

include a
omit [∀ i, DecidableEq (D i)] [∀ i, Nonempty (I i)] in
theorem via (e : c.PolyReads b f) :
    Hall (r.via e) (s.via e) Y (fun i => k (f i)) :=
  ⟨a.toBoard.via e,draw e a.word,(a.cap.reindex _).trans e.size,
    (a.banked.reindex _).trans e.size⟩

abbrev markers := r.arr Space.z2 a.cap
abbrev tags := stack (Kind Y) a.word a.banked (a.banked.pow _)

abbrev area (w : Space b W) := a.markers.prod (w.prod a.mem)
abbrev store (z : Space b C) (w : Space b W) := (a.area w).prod z
abbrev room (z : Space b C) (w : Space b W) (x : Space b X) := (a.store z w).prod x
abbrev full (z : Space b C) (w : Space b W) (x : Space b X) :=
  a.tags.prod (a.room z w x)

theorem inverse :
    b.Computes sc (fun i => (((Fintype.card (D i):ℂ)^Fintype.card (I i))⁻¹)) := by
  have n := a.blocks.size
  have v := (Weight.pair (.wc 1) (.wc 0) n (a.blocks.positive)).scalar
  refine v.congr ?_
  intro i
  simp [←a.blocks.card]

theorem wall {H : Mat D D}
    (h : Cost ρ a.blocks t (fun i => Abel.tensor (fun _ : I i => H i)) 1)
    (z : Space b C) (w : Space b W) (x : Space b X)
    (S : ∀ i, Abel.Spectrum (X i)) (v : Kind Y) :
    Cost ρ (a.full z w x) t (fun i => Abel.Shared.tag (Tag Y (k i))
      (Abel.Shared.wall (S i) (C i) (I i) (W i) v (H i))) 1 := by
  have p := a.toBoard.many h v
  refine ((((((p.copy w).copy a.markers).right z).right x).copy a.tags)).congr fun i => ?_
  rw [Abel.Shared.wall,Abel.Spectrum.lift_const]
  rfl
end Hall
end
end Sharp.Uniform.Zed

/-! # Effective metadata for the waves on marked Fourier cells -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 180000
variable {ι : Type} {mode : Bool} {b : Bench mode ι}

open Abel.Cell (Kind)
variable {D I X : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    {x : Space b X} {r : Space b I} {s : Space b D}
    {S : ∀ i, Abel.Spectrum (X i)} {G : ∀ i, Abel.Tone (D i)}
open Sharp.Walsh (Bits)
variable {C W J T : ι → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (W i)] [∀ i, Fintype (J i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    {z : Space b C} {w : Space b W} {j : Space b J} {t : Space b T} {k : ι → ℕ}
    {Z : ∀ i, X i → Abel.Sq (C i)}

variable {A : ∀ i, Abel.Shared.Term (S i) (Z i) (I i) (W i) Y (G i)}

structure TermData (r : Space b I) (s : Space b D) (z : Space b C)
    (w : Space b W) (x : Space b X)
    (A : ∀ i, Abel.Shared.Term (S i) (Z i) (I i) (W i) Y (G i)) : Prop where
  control : Entry z z (fun i => (A i).P)
  digit : Entry w w (fun i => (A i).d)
  selected : ∀ v, Mask r (fun i => (A i).selected {v})
  trace : Trace (x.via r.base) (s.via r.base)
    (S:=fun i => S i.1) (G:=fun i => G i.1) (fun i => (A i.1).a i.2)

namespace TermData
variable (d : TermData r s z w x A)

include d
omit [(i : ι) → Fintype (I i)]
    [∀ (i : ι), Nonempty (I i)]
    [Fintype Y]
    [(i : ι) → DecidableEq (C i)]
    [(i : ι) → DecidableEq (W i)] in
theorem mask (v : Kind Y) :
    Trace (x.via r.base) (s.via r.base)
      (S:=fun i => S i.1) (G:=fun i => G i.1) (fun i => (A i.1).mask v i.2) := by
  let P (i : Σ j, I j) := i.2 ∈ (A i.1).selected {v}
  apply Trace.cases (Pred.scan (d.selected v))
  · exact (d.trace.via (restricted r.scan P)).congr fun i =>
      (ite_eq_left (show P i.val from i.property)).symm
  · refine Trace.blank.congr fun i => ?_
    exact (ite_eq_right (show ¬P i.val from i.property)).symm
omit [(i : ι) → DecidableEq (C i)] [(i : ι) → DecidableEq (W i)] in
theorem head (H : Hall r s Y k) :
    Entry (H.room z w x) (H.room z w x) (fun i => (S i).lift fun _ => (A i).head) :=
  (Seen.const (x:=x) (S:=S)
    ((Entry.one.kron (d.digit.kron Entry.one)).kron d.control)).entry
end TermData
open Abel.Shared (Pair atom)
open Abel.Cell (shades)
variable {P : Mat C C} {E : Mat (fun i => Bits (I i)) (fun i => Bits (I i))}
    {Q : Mat W W}
    {a : ∀ i, I i → Pair (S i) (G i)}

omit [(i : ι) → Fintype (C i)]
    [(i : ι) → DecidableEq (C i)]
    [(i : ι) → Fintype (W i)]
    [(i : ι) → DecidableEq (W i)] in
theorem Hall.dye (H : Hall r s Y k) (V : Abel.Digit.Device Y U) (v : Kind Y)
    (p : Entry z z P) (e : Entry H.markers H.markers E) (d : Entry w w Q)
    (tr : Trace (x.via r.base) (s.via r.base)
      (S:=fun i => S i.1) (G:=fun i => G i.1) (fun i => a i.1 i.2)) :
    Entry (H.room z w x) (H.room z w x)
      (fun i => (S i).lift (fun ξ => atom (P i) (E i) (Q i)
        (shades V (fun _ => v) (a i) ξ))) := by
  have u := H.toBoard.seen (x:=x) (S:=S) (G:=G) (a:=a) V v tr
  exact (((u.left d).left e).right p).entry
end
end Sharp.Uniform.Zed

/-! # RAM cost of a common transform for each kind of marked cell -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 440000
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {M R : ι → ℕ}

open Abel.Cell (Kind)
variable {D I X : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    {x : Space b X} {r : Space b I} {s : Space b D}
    {S : ∀ i, Abel.Spectrum (X i)} {G : ∀ i, Abel.Tone (D i)}
open _root_.Sharp.Walsh (Bits)
variable {C W J T : ι → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (W i)] [∀ i, Fintype (J i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    {z : Space b C} {w : Space b W} {j : Space b J} {t : Space b T} {k : ι → ℕ} {ρ : Tariff ι}

open Abel.Shared (Pair atom)
open Abel.Cell (moves shades)
variable {H : Hall r s Y k}

structure Feed (ρ : Tariff ι) (t : Space b T) (H : Hall r s Y k) (z : Space b C)
    (w : Space b W) (x : Space b X) (S : ∀ i, Abel.Spectrum (X i))
    (G : ∀ i, Abel.Tone (D i)) : Prop where
  useLines : ∀ {J : ι → Type} [∀ i, Fintype (J i)] {j : Space b J}
    {M : Matrices J (fun i => Full (C i) (X i) (I i) (W i) Y (D i) (k i))},
    Lines j (H.full z w x) M → (∀ i, j.n i ≤ k i) →
    Cost ρ (H.full z w x) t (fun i => ∑ u, M i u) 1
  child : Cost ρ H.blocks t (fun i => Abel.tensor (fun _ : I i => (G i).matrix)) 1

namespace Feed
variable (u : Feed ρ t H z w x S G)

include u
omit [(i : ι) → DecidableEq (C i)] [(i : ι) → DecidableEq (W i)] in
theorem joined (fit : ∀ i, j.n i ≤ k i)
    {M : Matrices J (fun i => Room (C i) (X i) (I i) (W i) Y (D i))}
    (h : Lines j (H.room z w x) M) :
    Joined ρ t j H.tags (H.room z w x) M 1 :=
  fun g => u.useLines (g.kron h) fit
variable {P : Matrices J C} {E : Matrices J (fun i => Bits (I i))}
    {Q : Matrices J W} {a : ∀ i, J i → I i → Pair (S i) (G i)}

theorem transform (fit : ∀ i, j.n i ≤ k i)
    (V : Abel.Digit.Device Y U) (v : Kind Y)
    (p : Lines j z P) (e : Lines j H.markers E) (d : Lines j w Q)
    (tr : Trace ((x.via j.base).via (r.via j.base).base)
      ((s.via j.base).via (r.via j.base).base)
      (S:=fun i => S i.1.1) (G:=fun i => G i.1.1)
      (fun i => a i.1.1 i.1.2 i.2)) :
    Joined ρ t j H.tags (H.room z w x)
      (fun i h => (S i).lift (fun ξ => atom (P i h) (E i h) (Q i h)
        (moves V (fun _ => v) (a i h) ξ))) 4 := by
  let A (i : ι) (h : J i) := (S i).lift (fun ξ => atom (P i h) (E i h) (Q i h)
    (moves V (fun _ => v) (a i h) ξ))
  let B (i : ι) (h : J i) := (S i).lift (fun ξ => atom (P i h) (E i h) (Q i h)
    (shades V (fun _ => v) (a i h) ξ))
  have b' : Lines j (H.room z w x) B := by
    constructor
    · exact (H.via j.base).dye (x:=x.via j.base) (S:=fun i => S i.1)
        (G:=fun i => G i.1) (z:=z.via j.base) (w:=w.via j.base)
        (a:=fun i => a i.1 i.2) V v p.coeff e.coeff d.coeff tr
    · intro i h
      exact (((Abel.Spectrum.Pattern.const (S i) _ (e.sparse i h)).kron
        ((Abel.Spectrum.Pattern.const (S i) _ (d.sparse i h)).kron
          (Abel.Cell.shades_pattern V _ _))).kron
            (Abel.Spectrum.Pattern.const (S i) _ (p.sparse i h))).sparse
  have fw := H.wall (H:=fun i => (G i).matrix) u.child z w x S v
  have bw := H.wall (H:=fun i => (G i).reverse)
    (H.toBoard.reverse (G:=G) u.child) z w x S v
  intro R g
  refine (((bw.mul (u.joined fit b' g)).mul fw).smul H.inverse).congr fun i => ?_
  have q := Abel.Shared.restore_join _ _
    (Abel.Shared.wall_reverse (S:=S i) (C:=C i) (W:=W i) (I:=I i) v (G i))
    (A i) (B i) (R i) (fun h => Abel.Shared.wall_change V v (a i h) _ _ _)
  rw [q,inv_smul_smul₀]
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fintype.card_pos.ne'))
end Feed
end
end Sharp.Uniform.Zed

/-! # Uniform synthesis of the marked sums -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 440000
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {M R : ι → ℕ}

open Abel.Cell (Kind)
variable {D I X : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    {x : Space b X} {r : Space b I} {s : Space b D}
    {S : ∀ i, Abel.Spectrum (X i)} {G : ∀ i, Abel.Tone (D i)}

variable {C W J T : ι → Type}
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    [∀ i, Fintype (J i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    {z : Space b C} {w : Space b W} {j : Space b J} {t : Space b T}
    {k : ι → ℕ} {ρ : Tariff ι}
    {Z : ∀ i, X i → Abel.Sq (C i)}
open Abel.Shared (tag)

variable {H : Hall r s Y k}
open Abel.Shared (Term layout)

def calls (Y : Type) [Fintype Y] : ℕ := 32^(Fintype.card (Kind Y)+1)

theorem Feed.synthesize (u : Feed ρ t H z w x S G) (fit : ∀ i, j.n i ≤ k i)
    (V : Abel.Digit.Device Y U)
    {E : ∀ i, J i → Term (S i) (Z i) (I i) (W i) Y (G i)}
    (h : TermData (ι:=Σ i, J i) (X:=fun j => X j.1) (C:=fun j => C j.1)
      (D:=fun j => D j.1) (I:=fun j => I j.1) (W:=fun j => W j.1)
      (r.via j.base) (s.via j.base) (z.via j.base) (w.via j.base)
      (x.via j.base) (S:=fun i => S i.1) (G:=fun i => G i.1)
      (Z:=fun i => Z i.1) (fun i => E i.1 i.2)) :
    Cost ρ (H.full z w x) t
      (fun i => tag (Tag Y (k i)) ((S i).lift (fun ξ => ∑ l, (E i l).run V ξ))) (calls Y) := by
  let g i := layout V (E i)
  have ready : Leaves ρ t j H.tags (H.room z w x) g := by
    constructor
    · intro R q
      exact (u.joined fit (M:=fun i => (g i).head)
        ⟨h.head (H.via j.base),fun i l =>
          (Abel.Spectrum.Pattern.const (S i) _ (E i l).sparse_head).sparse⟩ q).mono (by decide)
    · have eq : (fun i => (g i).pieces ∅) = fun i _ => (1 :
          Abel.Sq (Room (C i) (X i) (I i) (W i) Y (D i))) := by
        funext i l
        change (S i).lift ((E i l).group V ∅) = 1
        rw [funext ((E i l).group_empty V),Abel.Spectrum.lift_one]
      rw [eq]
      intro R q
      exact u.joined fit Lines.one q
    · intro v
      have rise : Lines j H.markers (fun i l => Abel.Shared.rise ((E i l).selected {v})) :=
        ⟨Entry.cast (Uniform.Entry.rise (cap:=(H.via j.base).cap) (h.selected v)),fun _ _ => Abel.Shared.rise_sparse _⟩
      intro R q
      refine (u.transform (a:=fun i l => (E i l).mask v)
        fit V v Lines.one rise Lines.one (h.mask v) q).congr fun i => ?_
      apply congrArg (Abel.Shared.join (R i))
      funext l
      exact congrArg (S i).lift (funext ((E i l).group_mask V v)).symm
  exact (ready.combine fit).congr fun i =>
    congrArg (tag (Tag Y (k i))) (Abel.Shared.layout_run V (E i))
end
end Sharp.Uniform.Zed

/-! # Assigning slot data to marked cells -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 440000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}

variable {D I X : ι → Type} [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {x : Space b X} {r : Space b I}
    {s : Space b D} {S : ∀ i, Abel.Spectrum (X i)} {G : ∀ i, Abel.Tone (D i)}

variable {C W J T : ι → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (W i)] [∀ i, Fintype (J i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    {z : Space b C} {w : Space b W} {j : Space b J} {t : Space b T}

open Abel.Cell (Seat area scatter_at scatter_out)
open Abel.Shared (Line spread)
variable {q : ι → ℕ} {h : b.PolyWord q}
    {L : ∀ i, Seat (I i) (q i)} {a : ∀ i, Line (S i) (G i) (q i)}

structure Guided (x : Space b X) (s : Space b D)
    (a : ∀ i, Line (S i) (G i) (q i)) : Prop where
  get : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, ∀ e : c.PolyReads b f,
    ∀ p : ∀ j, Fin (q (f j)), c.PolyWord (fun j => (p j).val) →
      Trace (x.via e) (s.via e) (S:=fun j => S (f j)) (G:=fun j => G (f j))
        (fun j => a (f j) (p j))

theorem Guided.via (u : Guided x s a) (e : c.PolyReads b f) :
    Guided (x.via e) (s.via e) (q:=fun j => q (f j)) (fun j => a (f j)) :=
  ⟨fun v => u.get (v.next e)⟩

def Placed (h : b.PolyWord q) (r : Space b I) (L : ∀ i, Seat (I i) (q i)) :=
  Func (Space.fin h) r (fun i => L i)

namespace Placed
variable (v : Placed h r L)

include v
omit [(i : ι) → Fintype (I i)] [(i : ι) → DecidableEq (I i)] [∀ (i : ι), Nonempty (I i)] in
theorem via (e : c.PolyReads b f) :
    Placed (draw e h) (r.via e) (fun j => L (f j)) := Func.via v e
omit [(i : ι) → Fintype (I i)] [(i : ι) → DecidableEq (I i)] [∀ (i : ι), Nonempty (I i)] in
theorem points {u : ∀ i, I i} (y : b.PolyWord fun i => r.rank i (u i)) :
    Pred (Space.fin h) (fun i p => L i p = u i) :=
  ⟨fun e p z => Space.eq (x:=r.via e) (Func.get v e p z) (draw e y)⟩
omit [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] in
theorem mask : Mask r (fun i => area (L i)) := by
  constructor
  intro κ c f e u y
  exact ((v.via e).points (u:=u) y).some.of_iff fun _ => by simp [area]
omit [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] in
theorem trace (g : Guided x s a) :
    Trace (x.via r.base) (s.via r.base)
      (S:=fun i => S i.1) (G:=fun i => G i.1)
      (fun i => spread (L i.1) (a i.1) i.2) := by
  let P (i : Σ j, I j) := i.2 ∈ area (L i.1)
  apply Trace.cases (Pred.scan v.mask)
  · let e := restricted r.scan P
    let T := { i : Σ j, I j // P i }
    have ok (j : T) : ∃ p, L j.val.1 p = j.val.2 := by
      obtain ⟨l,_,t⟩ := mem_image.mp j.property
      exact ⟨l,t⟩
    let p (j : T) := (ok j).choose
    have ep (j : T) : L j.val.1 (p j) = j.val.2 := (ok j).choose_spec
    have w := ((v.via (e.next r.base)).points (u:=fun j => j.val.2) (draw e r.token)).find
      (u:=p) ep (fun j _ a => (L j.val.1).injective (a.trans (ep j).symm))
    refine (g.get (e.next r.base) p w).congr ?_
    intro j
    change a j.val.1 (p j) = spread (L j.val.1) (a j.val.1) j.val.2
    rw [←ep j,spread,scatter_at]
  · refine Trace.blank.congr fun i => ?_
    rw [spread, scatter_out _ _ _ i.property]
end Placed

omit [(i : ι) → Fintype (W i)] in
theorem Entry.pin {u v : ∀ i, W i} (l : b.PolyWord fun i => w.rank i (u i))
    (g : b.PolyWord fun i => w.rank i (v i)) :
    Entry w w (fun i => Abel.Shared.pin (u i) (v i)) := by
  constructor
  intro κ c f e y z a d
  exact Money.branch ((Space.eq (x:=w.via e) a (draw e l)).both
    (Space.eq (x:=w.via e) d (draw e g))) Money.one Money.zero
end
end Sharp.Uniform.Zed

/-! # Interface for a common calculation of many bilinear phases -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 260000
open Abel.Shared (count reserve Request)

def SharedTop (c : ℕ) : Prop :=
  ∀ {ι : Type} {b : Bench false ι} {D T U X C J : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
    [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Nonempty (C i)]
    [∀ i, Fintype (J i)]
    {s : Space b D} {G : ∀ i, Abel.Tone (D i)} {t : Space b T} {y : Space b U}
    {x : Space b X} {z : Space b C} {j : Space b J}
    {q B ord : ι → ℕ} {A : ℕ}, 1 ≤ A →
    GroupOps s →
    b.PolyWord q → b.PolyWord B → b.PolyWord ord →
    (∀ i, c ≤ q i) → (∀ i, 1 ≤ B i) →
    (∀ i, Fintype.card (D i) ≤ 2^B i) →
    (∀ i, 2 ≤ ord i) → (∀ i, ord i ≤ 2^(q i/4)) →
    (∀ i a d, (G i).χ a d ^ ord i = 1) →
    ((∀ i, 2^(c*q i) ≤ B i) ∨ (∀ i, q i ^ c ≤ B i ∧ B i ≤ 2^q i ∧
      z.n i*x.n i ≤ 2^(2^(8*q i)))) →
    (∀ i, t.n i * reserve c (q i) (B i) ≤ y.n i) →
    Child s G t q B A →
    ∀ {S : ∀ i, Abel.Spectrum (X i)} {Z : ∀ i, X i → Abel.Sq (C i)}
      {a : ∀ i, Request (J i) (S i) (C i) ((G i).power (Fin (count (q i) 0))) (q i) (Z i)}
      {h : b.PolyWord (fun i => count (q i) 0)}
      {cap : Small b.size (fun i => s.n i ^ count (q i) 0)},
    (∀ i, j.n i ≤ 2^q i) →
    Lines j z (fun i => (a i).P) →
    Guided (x.via j.base) (((Space.fin h).arr s cap).via j.base)
      (q:=fun i => q i.1) (S:=fun i => S i.1)
      (G:=fun i => (G i.1).power (Fin (count (q i.1) 0)))
      (fun i => (a i.1).slots i.2) →
    Copies (z.prod x) y (fun _ => 0) (fun i => (a i).target)
      (fun i => c*A*((Abel.Shared.width (q i) (B i) 0).sqrt+1))
end
end Sharp.Uniform.Zed
