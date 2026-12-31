import Submission.Sharp.UniformZMarks

set_option autoImplicit false

set_option maxRecDepth 7800

/-! # Bounds on the full arrays and the recovered marker subspace -/
namespace Sharp.Uniform.Zed.Share
open OAI.PowerSaving RAM Ty Bench
open Finset
open Abel.Shared

noncomputable section
set_option maxHeartbeats 340000
set_option synthInstance.maxSize 2600

attribute [local irreducible] digit rounds count budget dense Branch.tags
  tower Zed.calls Zed.fee load
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {C h A : ℕ}
    {ι : Type} {b : Bench false ι} {q B n u l : ι → ℕ}

variable {D T X Z J : ι → Type} [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)] [∀ i, Fintype (Z i)]
    [∀ i, DecidableEq (Z i)] [∀ i, Nonempty (Z i)] [∀ i, Fintype (J i)] {s : Space b D}
    {G : ∀ i, Abel.Tone (D i)} {v : Space b T} {x : Space b X} {z : Space b Z}

namespace Equipment
variable (p : Equipment α β h C A q B s G v)
    [∀ i, Nonempty (Rows (q i))]
    (w : b.PolyWord l) (e : ∀ i, l i+n i = rounds (q i))

include p w e

theorem frame (i : ι) :
    (p.hall w e).tags.n i *
      ((p.hall w e).markers.n i * (p.paper.n i * (p.hall w e).mem.n i)) *
      (p.album.n i*p.album.n i) ≤ 2^frameBits α (q i) (B i) (reps (q i) (n i)) := by
  rw [←(p.hall w e).tags.card,←p.paper.card,←(p.hall w e).mem.card,←p.album.card]
  have u := room (α:=α) (k:=count (q i) (l i)) (q:=q i) (p.size i)
  exact u.trans_eq (by rw [count_at (e i)])
omit [(i : ι) → DecidableEq (X i)] [(i : ι) → DecidableEq (Z i)] in
theorem live [Nonempty α] (z : Space b Z) (x : Space b X) (i : ι) :
    0 < ((p.hall w e).full ((p.album.prod p.album).prod z) p.paper x).n i :=
  Space.positive _ i
omit [(i : ι) → Fintype (X i)]
    [(i : ι) → DecidableEq (X i)]
    [∀ (i : ι), Nonempty (X i)]
    [(i : ι) → Fintype (Z i)]
    [(i : ι) → DecidableEq (Z i)]
    [∀ (i : ι), Nonempty (Z i)] in
theorem full (z : Space b Z) (x : Space b X)
    (val : ∀ i, B i ≤ 2^q i ∧ z.n i*x.n i ≤ 2^(budget α (q i) + 2^(8*q i))) (i : ι) :
    ((p.hall w e).full ((p.album.prod p.album).prod z) p.paper x).n i ≤ 2^broad h (q i) := by
  let H := p.hall w e
  have b₁ := Nat.mul_le_mul (p.frame w e i) (val i).2
  rw [←pow_add] at b₁
  apply le_trans _ (b₁.trans (Nat.pow_le_pow_right (by decide)
    (small_frame p.pack.constants (p.pack.big i) (val i).1 _ (Equipment.length_le e i))))
  change H.tags.n i * ((H.markers.n i * (p.paper.n i * H.mem.n i) *
    (p.album.n i * p.album.n i * z.n i)) * x.n i) ≤ _
  exact le_of_eq (by  ac_rfl)
variable {L : ι → Type} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    {y : Space b L}

abbrev layers (y : Space b L) (src : Space b J) :=
  (((y.prod (p.hall w e).tags).prod (src.prod (p.paper.prod (p.hall w e).mem))).prod
    (p.album.prod p.album))
omit [(i : ι) → DecidableEq (L i)] in
theorem layers_pos [Nonempty α] [∀ i, Nonempty (L i)] [∀ i, Nonempty (J i)]
    (y : Space b L) (src : Space b J) (i : ι) :
    0 < (p.layers w e y src).n i :=
  Space.positive _ i
omit [(i : ι) → Fintype (J i)] [(i : ι) → Fintype (L i)] [(i : ι) → DecidableEq (L i)] in
theorem layers_size (src : Space b J) (sm : ∀ i, src.n i ≤ (p.hall w e).markers.n i)
    (len : ∀ i, y.n i = slots α h (q i) (B i) (v.n i) (n i)) (i : ι) :
    (p.layers w e y src).n i ≤ slots α h (q i) (B i) (v.n i) (n i+1) := by
  let H := p.hall w e
  apply le_trans _ (slots_step _)
  rw [←len i]
  apply le_trans _ (Nat.mul_le_mul_left _ (p.frame w e i))
  change (y.n i * H.tags.n i * (src.n i * (p.paper.n i * H.mem.n i))) *
    (p.album.n i * p.album.n i) ≤ _
  apply (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.mul_le_mul (sm i) le_rfl)) le_rfl).trans
  exact le_of_eq (by ac_rfl)
end Equipment
end
end Sharp.Uniform.Zed.Share

/-! # Paying for the shared sparse bank and flat Fourier child -/
namespace Sharp.Uniform.Zed.Share
open OAI.PowerSaving RAM Ty Bench
open Finset
open Abel.Shared

noncomputable section
set_option maxHeartbeats 340000
set_option synthInstance.maxSize 2600

attribute [local irreducible] digit rounds count budget dense Branch.tags
  tower Zed.calls Zed.fee load
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {C h A : ℕ}
    {ι : Type} {b : Bench false ι} {q B n u l : ι → ℕ}

variable {D T X Z : ι → Type} [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)] [∀ i, Fintype (Z i)]
    [∀ i, DecidableEq (Z i)] [∀ i, Nonempty (Z i)] {s : Space b D} {G : ∀ i, Abel.Tone (D i)}
    {v : Space b T} {x : Space b X} {z : Space b Z} {S : ∀ i, Abel.Spectrum (X i)}

namespace Equipment
variable (p : Equipment α β h C A q B s G v)
    [∀ i, Nonempty (Rows (q i))]
    (w : b.PolyWord l) (e : ∀ i, l i+n i = rounds (q i))

include p w e
variable [Nonempty α] {L : ι → Type} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    {y : Space b L}

omit [Nonempty α] [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Z i)] [∀ i, Fintype (X i)]
    [∀ i, Fintype (Z i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (Z i)] in
theorem buy (z : Space b Z) (x : Space b X)
    (len : ∀ i, y.n i = slots α h (q i) (B i) (v.n i) (n i))
    (need : Enough α C q B (fun i => z.n i*x.n i)) :
    ∃ u : ι → ℕ, Stock y (fun _ => 0) (fun i => budget α (q i)) u (p.tariff n).price ∧
      ∀ i, ((p.hall w e).full ((p.album.prod p.album).prod z) p.paper x).n i ≤ 2^u i := by
  rcases need with big|small
  · refine ⟨((p.hall w e).full ((p.album.prod p.album).prod z) p.paper x).n,
      Stock.direct ?_,fun _ => Nat.lt_two_pow_self.le⟩
    exact fun i => local_large p.pack.constants (p.pack.big i) p.high (big i)
      (radix (p.pack.good i) _) p.work
  · refine ⟨fun i => broad h (q i),
      Stock.ordinary p.pack.keyWord (fun i => by rw [budget]; exact Nat.two_pow_pos _) ?_ ?_,
      p.full w e _ _ (fun i => (small i).2)⟩
    · intro i
      rw [len i,slots]
      exact (Nat.pow_le_pow_right (by decide)
        ((bag p.pack.constants (p.pack.big i)).trans (Nat.le_add_right ..))).trans
          (Nat.le_mul_of_pos_left _ (p.pack.pos i))
    · exact fun i => local_small p.pack.constants (p.pack.big i) p.low (small i).1
        (radix (p.pack.good i) _) p.work

theorem fund (z : Space b Z) (x : Space b X) (S : ∀ i, Abel.Spectrum (X i))
    (len : ∀ i, y.n i = slots α h (q i) (B i) (v.n i) (n i))
    (need : Enough α C q B (fun i => z.n i*x.n i)) :
    Feed (p.tariff n) y (p.hall w e) ((p.album.prod p.album).prod z) p.paper x S
      (fun i => (G i).power (Fin (count (q i) (l i)))) := by
  constructor
  · intro I _ g M d fit
    obtain ⟨u,buy,sz⟩ := p.buy w e z x len need
    exact (Zed.lines buy d fit (p.live w e z x) sz).mono fun _ => (Nat.one_mul _).ge
  · have a := p.children (PolyReads.along b id) l w (Equipment.index_lt e)
    have r := Zed.Panel.rowsFourier (r:=p.display) (hw:=p.pack.countWord w)
      (cap:=p.cellCap e) (cap':=(p.hall w e).blockCap) a
    have g : ∀ i, v.n i ≤ y.n i := by
      intro i
      rw [len i,slots]
      exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    refine (r.cover y p.pack.pos g).mono fun i => ?_
    change 2*(A*((Abel.Shared.width (q i) (B i) (l i)).sqrt+1)) ≤
      1 * localFee (q i) (B i) A (reps (q i) (n i))
    rw [Abel.Shared.width,count_at (e i),localFee,widthAt,one_mul,Nat.mul_assoc 2 A]
end Equipment
end
end Sharp.Uniform.Zed.Share

/-! # Recovering a full answer from the surviving marker submatrix -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 440000
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {M : ι → ℕ}

set_option synthInstance.maxSize 2600
open Abel.Cell (Grid)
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
    {z : Space b C} {w : Space b W} {t : Space b T} {k : ι → ℕ}

open Abel.Shared (atom tag)

variable {H : Hall r s Y k}
open Abel.Cell (area)
open Abel.Shared (Line)
variable {q : ι → ℕ} {h : b.PolyWord q} {a : ∀ i, J i → Line (S i) (G i) (q i)}
    {E : Matrices J (fun i => Bits (I i))}

variable {Q : ι → Type} [∀ i, Fintype (Q i)] {u : Space b Q}

open Abel.Shared (budget dense)
attribute [local irreducible] Abel.Shared.digit Abel.Shared.count Abel.Shared.rounds budget dense
  Abel.Shared.Branch.tags tower
variable {B : ι → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] {y : Space b B}

variable {d₀ W₀ : ι → ℕ}

open Abel.Shared (seats reaches isolate_more)
omit [∀ i, DecidableEq (C i)] in
theorem Wave.restore
    (family : ∀ i, Marker.Family (I i) (q i))
    (src : Space b (fun i => (family i).Source))
    (st : Func src H.markers (fun i => (family i).src))
    (en : Func src H.markers (fun i => (family i).dst))
    (size : ∀ i, H.markers.n i ≤ 256*src.n i)
    {M : ∀ i, X i → Abel.Sq (C i)}
    (u : Wave x (H.store (y.prod z) w) t d₀ S
      (fun i ξ => atom (tag (B i) (M i ξ))
        (∑ v, Abel.Shared.rise (area (seats (family i) v))) (1:Abel.Sq (W i))
        (1:Abel.Sq (Grid (I i) Y (D i)))) W₀) :
    Wave x z ((t.prod (src.prod (w.prod H.mem))).prod y) d₀ S M
      (fun i => 256*W₀ i) := by
  let E i := reaches (family i) ⊗ₖ (1:Abel.Sq (W i × Grid (I i) Y (D i)))
  let M' i ξ := tag (B i) (M i ξ)
  have h : Wave x ((H.area w).prod (y.prod z)) t d₀ S
      (fun i ξ => E i ⊗ₖ M' i ξ) W₀ := by
    refine u.of_eq fun i ξ => ?_
    rw [atom,Matrix.one_kronecker_one]
    rfl
  have a := h.recover (en.prod (Func.id (w.prod H.mem))) (st.prod (Func.id (w.prod H.mem)))
    (fun i => (family i).src.injective.prodMap Function.injective_id)
    (fun i => isolate_more (family i) _) (C:=256)
    (fun i => (Nat.mul_le_mul_right ((w.prod H.mem).n i) (size i)).trans_eq (Nat.mul_assoc ..))
  exact Wave.flatten (U:=M) a
end
end Sharp.Uniform.Zed

/-! # A scalar sharing identity as a uniform transform on its recursive budget -/
namespace Sharp.Uniform.Zed.Share
open OAI.PowerSaving RAM Ty Bench
open Finset
open Abel.Shared

noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 5000

attribute [local irreducible] digit rounds count budget dense Branch.tags
  tower Zed.calls Zed.fee load
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {C h A : ℕ}
    {ι κ : Type} {b : Bench false ι} {f : κ → ι} {q B n l : ι → ℕ}

variable {D T X Z J : ι → Type}
  [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
  [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)] [∀ i, Nonempty (Z i)]
  [∀ i, Fintype (J i)]
  {s : Space b D} {G : ∀ i, Abel.Tone (D i)} {v : Space b T}
  {x : Space b X} {z : Space b Z} {S : ∀ i, Abel.Spectrum (X i)}
  {j : Space b J}

namespace Equipment
variable (p : Equipment α β h C A q B s G v)
    [∀ i, Nonempty (Rows (q i))]
    (w : b.PolyWord l) (e : ∀ i, l i+n i = rounds (q i))

include p w e
variable [Nonempty α] {L : ι → Type} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    {y : Space b L}
variable {F N : ι → Type} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    [∀ i, Fintype (N i)] {y' : Space b F} {a : Space b N} {P : Matrices J Z}
    {goal : ∀ i, J i → X i → ℂ} {next : ∀ i, N i → X i → ℂ}
    {V : Abel.Digit.Device α β} {head : Matrices N (fun i => Album (budget α (q i)))}

theorem act
    {r : ∀ i, Program (q i) 0 (S i) ((G i).power (Fin (count (q i) (l i))))
      (goal i) (next i)}
    (sg : Trit.Signed V)
    (small : 2^(dense*digit) * Fintype.card β ≤ Fintype.card α)
    (prep : Prepared p.pack.words x (p.cell w e) j a r)
    (len : ∀ i, y.n i = slots α h (q i) (B i) (v.n i) (n i))
    (len' : ∀ i, y'.n i = slots α h (q i) (B i) (v.n i) (n i+1))
    (need : Enough α C q B (fun i => z.n i*x.n i))
    (P₀ : Lines j z P) (few : ∀ i, j.n i ≤ 2^(Branch.tags*q i))
    (lbl : Lines a p.album head) (tags : ∀ i, Abel.Shared.Tags (head i))
    (child : Wave x p.album y (fun _ => 0) S (fun i => sumOf (head i) (next i))
      (fun i => price α (q i) (B i) A (n i))) :
    Wave x z y' (fun _ => 0) S (fun i => sumOf (P i) (goal i))
      (fun i => price α (q i) (B i) A (n i+1)) := by
  obtain ⟨a,sz⟩ := RosterBuild.tight_family p.pack.markerSize
  have m := prep.merge (p.fund w e z x S len need) a.seats sg P₀ lbl tags
    p.pack.markerSize.bits p.pack.readCap small
    (fun i => (a.ids.card i).ge.trans (a.family i).count) few child
  let H := p.hall w e
  have f := Wave.restore (H:=H) (y:=p.album.prod p.album) (M:=fun i => sumOf (P i) (goal i))
    a.family a.source a.src a.dst (fun i => by rw [←H.markers.card,←a.source.card];exact sz i) m
  let : ∀ i, Nonempty ((a.family i).Source) :=
    fun i => Fintype.card_pos_iff.mp (source_size _).1
  let : ∀ i, Nonempty (L i) := fun i => Fintype.card_pos_iff.mp
    (by rw [y.card,len];exact p.pack.slots_pos i _)
  have sm (i : ι) : a.source.n i ≤ H.markers.n i := by
    rw [←a.source.card,←H.markers.card]
    exact (source_size _).2
  refine (f.run.cover y' (p.layers_pos w e y a.source)
    (fun i => (p.layers_size w e a.source sm len i).trans_eq (len' i).symm)).mono ?_
  exact fun i => charge (p.pack.good i) p.work (n i)
end Equipment
end
end Sharp.Uniform.Zed.Share

/-! # A reindexed step with arbitrary sparse output controls -/
namespace Sharp.Uniform.Zed.Share
open OAI.PowerSaving RAM Ty Bench
open Finset
open Abel.Shared

noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 5000

attribute [local irreducible] digit rounds count budget dense Branch.tags
  tower Zed.calls Zed.fee load
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {C h A : ℕ}
    {ι κ : Type} {b : Bench false ι} {c : Bench false κ} {f : κ → ι} {q B t n l : ι → ℕ}

variable {D T X Z J : ι → Type}
  [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
  [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)] [∀ i, Nonempty (Z i)]
  [∀ i, Fintype (J i)]
  {s : Space b D} {G : ∀ i, Abel.Tone (D i)} {v : Space b T}
  {x : Space b X} {z : Space b Z} {S : ∀ i, Abel.Spectrum (X i)}
  {j : Space b J}
variable {goal : ∀ i, J i → X i → ℂ} {V : Abel.Digit.Device α β}

namespace Equipment
variable (p : Equipment α β h C A q B s G v)
  (d : Series p.pack.words x s j S G goal)

include p d
variable [Nonempty α] (sg : Trit.Signed V)
    (ratio : 2^(dense*digit)*Fintype.card β ≤ Fintype.card α)

include sg ratio
omit [∀ i, Fintype (J i)] in
theorem advance (e : c.PolyReads b f)
    {U : κ → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] [∀ i, Nonempty (U i)]
    {z : Space c U} (l n : κ → ℕ) (w : c.PolyWord l)
    (eq : ∀ i, l i + n i = rounds (q (f i)))
    (word : c.PolyWord (fun i => d.n (f i) (l i)))
    (a : c.PolyWord (fun i => (p.loop d).n (f i) (n i)))
    (a' : c.PolyWord (fun i => (p.loop d).n (f i) (n i+1)))
    {P : Matrices (fun i => Fin (d.n (f i) (l i))) U} (data : Lines (Space.fin word) z P)
    (need : Enough α C (q ∘ f) (B ∘ f) (fun i => z.n i*x.n (f i)))
    (child : Copies ((p.album.prod x).via e) (Space.fin a) (fun _ => 0)
      (fun i => (p.loop d).matrix (f i) (n i)) (fun i => (p.loop d).price (f i) (n i))) :
    Wave (x.via e) z (Space.fin a') (fun _ => 0) (fun i => S (f i))
      (fun i => sumOf (P i) (d.value (f i) (l i)))
      (fun i => (p.loop d).price (f i) (n i+1)) := by
  let t := p.via e
  let _ : ∀ i, Nonempty (Rows ((q ∘ f) i)) := t.rows
  have bound : ∀ i, l i ≤ rounds (q (f i)) := Equipment.index_lt eq
  have word' := d.word e _ (w.add (.wc 1)) (fun i => Nat.succ_le_succ (bound i))
  obtain ⟨r,prep⟩ := d.step e l w bound word word' (t.pack.countWord w) (t.cellCap eq)
  refine t.act w eq sg ratio prep (y:=Space.fin a) (fun _ => rfl) (fun _ => rfl)
    need data (fun _ => d.fits _ _) (p.labels d e _ word') (fun i => p.tags d _ _) ?_
  refine child.agrees ?_
  intro i
  change (S (f i)).lift (p.signal d (f i) (rounds (q (f i))+1-n i)) = _
  rw [show rounds (q (f i))+1-n i = l i+1 by have := eq i;omega]
  rfl
end Equipment
end
end Sharp.Uniform.Zed.Share

/-! # Iterating all internal levels of a scalar sharing program -/
namespace Sharp.Uniform.Zed.Share
open OAI.PowerSaving RAM Ty Bench
open Finset
open Abel.Shared

noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 5000

attribute [local irreducible] digit rounds count budget dense Branch.tags
  tower Zed.calls Zed.fee load
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {C h A : ℕ}
    {ι κ : Type} {b : Bench false ι} {c : Bench false κ} {f : κ → ι} {q B n u l : ι → ℕ}

variable {D T X Z J : ι → Type}
  [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
  [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)] [∀ i, Nonempty (Z i)]
  [∀ i, Fintype (J i)]
  {s : Space b D} {G : ∀ i, Abel.Tone (D i)} {v : Space b T}
  {x : Space b X} {z : Space b Z} {S : ∀ i, Abel.Spectrum (X i)}
  {j : Space b J}
variable {goal : ∀ i, J i → X i → ℂ} {V : Abel.Digit.Device α β}

namespace Equipment
variable (p : Equipment α β h C A q B s G v)
  (d : Series p.pack.words x s j S G goal)

include p d
variable [Nonempty α] (sg : Trit.Signed V)
    (ratio : 2^(dense*digit)*Fintype.card β ≤ Fintype.card α)

include sg ratio
omit [∀ i, Fintype (J i)] in
theorem raise (need : Enough α C q B (fun i => p.album.n i*x.n i)) :
    (p.loop d).Raise (fun _ => 0) := by
  intro κ c f e n u short a a' child
  let l (i : κ) := rounds (q (f i)) - n i
  have eq (i : κ) : l i + n i = rounds (q (f i)) :=
    Nat.sub_add_cancel (short i).le
  have w : c.PolyWord l := (draw e p.pack.steps).sub u
  have word := d.word e l w (fun i => Nat.le_succ_of_le (Nat.sub_le ..))
  have cost : Enough α C (q ∘ f) (B ∘ f) (fun i => (p.via e).album.n i*x.n (f i)) :=
    need.imp (fun h _ => h _) (fun h _ => h _)
  have v := p.advance d sg ratio e l n w eq word a a' (p.labels d e l word) cost child
  refine v.run.agrees ?_
  intro i
  change (S (f i)).lift (p.signal d (f i) (l i)) =
    (S (f i)).lift (p.signal d (f i) (rounds (q (f i))+1 - (n i+1)))
  rw [Nat.add_sub_add_right]
omit [∀ i, Nonempty (T i)] in
omit d sg ratio [Nonempty α] in
omit [(i : ι) → Fintype (X i)]
    [(i : ι) → DecidableEq (X i)]
    [∀ (i : ι), Nonempty (X i)]
    [(i : ι) → DecidableEq (Z i)] in
theorem expenses (z : Space b Z)
    (need : (∀ i, 2^(C*q i) ≤ B i) ∨ (∀ i, q i ^ C ≤ B i ∧ B i ≤ 2^q i ∧
      z.n i*x.n i ≤ 2^(2^(8*q i)))) :
    Enough α C q B (fun i => p.album.n i*x.n i) ∧
      Enough α C q B (fun i => z.n i*x.n i) := by
  rcases need with big|small
  · exact ⟨Or.inl big,Or.inl big⟩
  refine ⟨Or.inr fun i => ⟨(small i).1,(small i).2.1,?_⟩,
    Or.inr fun i => ⟨(small i).1,(small i).2.1,?_⟩⟩
  · change p.album.n i * x.n i ≤ _
    rw [p.album_n, pow_add]
    exact Nat.mul_le_mul_left _
      ((Nat.le_mul_of_pos_left _ (z.positive i)).trans (small i).2.2)
  · exact (small i).2.2.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
end Equipment
end
end Sharp.Uniform.Zed.Share

/-! # Recover the original coefficient labels at the root of a sharing program -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Abel.Shared (sumOf)
noncomputable section
set_option maxHeartbeats 340000
set_option synthInstance.maxSize 2600
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {q : ι → ℕ}
    {D X Z J : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Z i)] [∀ i, Fintype (J i)]
    {h : b.PolyWord q} {s : Space b D} {x : Space b X} {j : Space b J} {z : Space b Z}
    {S : ∀ i, Abel.Spectrum (X i)} {G : ∀ i, Abel.Tone (D i)}
    {goal : ∀ i, J i → X i → ℂ} {P : Matrices J Z}

theorem Series.rootRun (r : Series h x s j S G goal)
    (w : b.PolyWord (fun i => r.n i 0)) (p : Lines j z P) :
    ∃ R : Matrices (fun i => Fin (r.n i 0)) Z, Lines (Space.fin w) z R ∧
      ∀ i, sumOf (R i) (r.value i 0) = sumOf (P i) (goal i) := by
  refine ⟨fun i u => P i ((r.root i).symm u),⟨?_,fun i _ => p.sparse i _⟩,?_⟩
  · have key := j.select (Space.fin w).base (fun u => (r.root u.1).symm u.2)
      ((Space.fin w).token.congr fun u => by
        rw [←r.rank,Equiv.apply_symm_apply]
        rfl)
    exact p.coeff.via key
  · intro i
    funext ξ
    unfold sumOf
    symm
    apply Fintype.sum_equiv (r.root i)
    intro u
    simp only [r.initial,Equiv.symm_apply_apply]
end
end Sharp.Uniform.Zed

/-! # Uniform shared transforms with sharp square-root cost -/
namespace Sharp.Uniform.Zed.Share
open OAI.PowerSaving RAM Ty Bench
open Finset
open Abel.Shared

noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 5000

attribute [local irreducible] digit rounds count budget dense Branch.tags
  tower Zed.calls Zed.fee load

theorem solve : Solve := by
  intro α β _ _ _ _ _ _ C h ι b D T U X Z J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    s G v y x z j q B A V S P goal sg ratio p need len data d
  obtain ⟨cost,output⟩ := p.expenses (x:=x) z need
  have inner := (p.loop d).finish (p.seed d) (p.raise d sg ratio cost)
  have here := PolyReads.along b id
  have word : b.PolyWord (fun i => d.n i 0) :=
    d.word here _ (.wc 0) (fun _ => Nat.zero_le _)
  obtain ⟨R,fits,results⟩ := d.rootRun word data
  have run := p.advance d sg ratio here (fun _ => 0) (fun i => rounds (q i)) (.wc 0)
    (fun _ => Nat.zero_add _) word (p.loop d).last p.pack.totalWord fits output inner
  have exactResult := run.of_eq (R:=fun i => sumOf (P i) (goal i))
    (fun i ξ => congrFun (results i) ξ)
  refine (exactResult.run.cover y (fun i => p.pack.slots_pos i _)
    (fun i => (slots_top p.pack.constants (p.pack.big i) p.high).trans (len i))).mono ?_
  exact fun i => final (p.pack.good i) (p.unit i) p.rate
end
end Sharp.Uniform.Zed.Share
