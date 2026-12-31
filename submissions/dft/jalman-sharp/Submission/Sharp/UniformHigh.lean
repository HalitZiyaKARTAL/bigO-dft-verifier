import Submission.Sharp.UniformNormal
import Submission.Sharp.UniformProgramTop

set_option autoImplicit false

set_option maxHeartbeats 440000
set_option maxRecDepth 7800
set_option synthInstance.maxSize 2600

/-! # The read and write halves of packed erased digits -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
variable {ι : Type} {mode : Bool} {b : Bench mode ι}

variable {D I X : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    {x : Space b X} {r : Space b I} {s : Space b D}
    {S : ∀ i, Abel.Spectrum (X i)} {G : ∀ i, Abel.Tone (D i)}

variable {C W J T : ι → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (W i)] [∀ i, Fintype (J i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    {z : Space b C} {w : Space b W} {j : Space b J} {t : Space b T} {k : ι → ℕ} {ρ : Tariff ι}

variable {H : Hall r s Y k}
open Abel.Cell (Seat area Block)
open Abel.Shared (Line)
variable {q : ι → ℕ} {h : b.PolyWord q} {L : ∀ i, J i → Seat (I i) (q i)}
    {a : ∀ i, J i → Line (S i) (G i) (q i)} {d : ∀ i, J i ↪ W i}

open Abel.Cell (Digits)
variable {m e : ∀ i, J i → Finset (Fin (q i))}
    {wCap : Small b.size (fun i => Fintype.card Y ^ q i)}

open Abel.Shared (readout writein leftSide rightSide rise)

variable {V : Abel.Digit.Device Y U} {g : ∀ i, J i ↪ Digits Y (q i)}
   {v : ∀ i, J i → Fin (q i) → Y ⊕ U}

theorem Feed.edged (F : Feed ρ t H z (letters h Y wCap) x S G)
    (fit : ∀ i, j.n i * (letters h Y wCap).n i ≤ k i)
    (sg : Trit.Signed V) (p : Func j (letters h Y wCap) (fun i => g i))
    (o : Seats j r h L) (l : Score j x s a) (b₁ : Badges j h e) (b₂ : Badges j h m)
    (d : Text j h v) :
    Built ρ t H z (letters h Y wCap) x S
      (fun i ξ => readout (C i) (g i) (fun y => rise (area (L i y)))
        (fun y => leftSide (L i y) V (a i y) ξ (e i y) (v i y))) (calls Y) ∧
    Built ρ t H z (letters h Y wCap) x S
      (fun i ξ => writein (C i) (g i) (fun y => rise (area (L i y)))
        (fun y => rightSide (L i y) V (a i y) ξ (e i y) (m i y) (v i y))) (calls Y) := by
  let w := letters h Y wCap
  let a₁ := Func.fst j w
  let a₂ := Func.snd j w
  constructor
  · have go := F.routes fit V Lines.one (o.pick a₁) (l.pick a₁) a₂ (a₁.comp p)
      (fun i y => Block.left V (e i y.1)) (fun _ y => y.2) (fun i y => v i y.1)
      (Paint.left (e:=fun i => e i.1.1 i.1.2.1) (v:=fun i => i.2) sg
        (Pred.scan (b₁.pick a₁)) (Text.read a₂) (d.pick a₁))
    exact go.of_eq fun i ξ => by rw [Fintype.sum_prod_type]; rfl
  · have go := F.routes fit V Lines.one (o.pick a₁) (l.pick a₁) (a₁.comp p) a₂
      (fun i y => Block.right V (e i y.1) (m i y.1)) (fun i y => v i y.1) (fun _ y => y.2)
      (Paint.right (e:=fun i => e i.1.1 i.1.2.1) (m:=fun i => m i.1.1 i.1.2.1)
        (v:=fun i => i.2) sg (Pred.scan (b₁.pick a₁)) (Pred.scan (b₂.pick a₁))
        (d.pick a₁) (Text.read a₂))
    exact go.of_eq fun i ξ => by rw [Fintype.sum_prod_type]; rfl
end
end Sharp.Uniform.Zed

/-! # Computable low- and high-erasure index sets -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}

variable {D X : ι → Type} [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {x : Space b X}
    {s : Space b D} {S : ∀ i, Abel.Spectrum (X i)} {G : ∀ i, Abel.Tone (D i)}

variable {C W J : ι → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (W i)] [∀ i, Fintype (J i)] {z : Space b C} {j : Space b J} {k : ι → ℕ}

open Abel.Shared (Line)
variable {q : ι → ℕ} {h : b.PolyWord q} {a : ∀ i, J i → Line (S i) (G i) (q i)}
    {P : Matrices J C} {d : ∀ i, J i ↪ W i}

variable {Q : ι → Type} [∀ i, Fintype (Q i)] {u : Space b Q}
    {m e : ∀ i, J i → Finset (Fin (q i))}

open Abel.Shared (Low High budget dense)
attribute [local irreducible] Abel.Shared.digit Abel.Shared.count Abel.Shared.rounds budget dense
  Abel.Shared.Branch.tags tower
variable {B : ι → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] {y : Space b B}
    {cap : Small b.size fun i => 2^q i}

abbrev lowSpace (h : b.PolyWord q) (c : Small b.size fun i => 2^q i) :
    Space b (fun i => Low (q i)) :=
  ((Space.fin h).sets c).prod ((Space.fin h).sets c)

theorem lowMasks {v : ∀ i, Low (q i)}
    (a : b.PolyWord fun i => (lowSpace h cap).rank i (v i)) :
    Mask (Space.fin h) (fun i => (v i).1) ∧ Mask (Space.fin h) (fun i => (v i).2) := by
  let s := (Space.fin h).sets cap
  exact ⟨Mask.fromRank (cap:=cap) (Space.fst (x:=s) (y:=s) a),
    Mask.fromRank (cap:=cap) (Space.snd (x:=s) (y:=s) a)⟩

theorem heavyTest (h : b.PolyWord q) (c : Small b.size fun i => 2^q i) :
    Pred ((Space.fin h).sets c) (fun i v => v ∈ Abel.Moment.heavy (q i)) := by
  constructor
  intro κ d f e v a
  have m := Mask.fromRank (x:=Space.fin (draw e h)) (S:=v)
    (cap:=(c.reindex _).trans e.size) a
  exact (Decides.lt ((draw e h).div (.wc (2^32))) m.card).of_iff fun _ => by
    exact mem_filter.trans (and_iff_right (mem_univ _))

abbrev highSpace (h : b.PolyWord q) (c : Small b.size fun i => 2^q i) :
    Space b (fun i => High (q i)) := (heavyTest h c).sub

theorem highMasks {v : ∀ i, High (q i)}
    (a : b.PolyWord fun i => (highSpace h cap).rank i (v i)) :
    Mask (Space.fin h) (fun i => (v i).val) :=
  Mask.fromRank (cap:=cap) ((heavyTest h cap).forget.get (PolyReads.along b id) _ a)
omit [(i : ι) → DecidableEq (C i)] [(i : ι) → Fintype (J i)] in
theorem Lines.scale {v : ∀ i, J i → ℂ} (u : Lines j z P)
    (a : Money j.scan fun i => v i.1 i.2) :
    Lines j z (fun i k => v i k • P i k) :=
  ⟨u.coeff.smul a,fun i a => Abel.Shared.sparse_smul (u.sparse i a) _⟩
end
end Sharp.Uniform.Zed

/-! # Effective packing of the middle labels -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {R : ι → ℕ}

variable {D I X : ι → Type} [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {Y U : Type} [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] {x : Space b X} {r : Space b I} {S : ∀ i, Abel.Spectrum (X i)}
    {G : ∀ i, Abel.Tone (D i)}

variable {C W J : ι → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (W i)] [∀ i, Fintype (J i)] {z : Space b C} {w : Space b W}
    {j : Space b J}

open Abel.Shared (Line)
variable {q : ι → ℕ} {h : b.PolyWord q} {a : ∀ i, J i → Line (S i) (G i) (q i)}
    {d : ∀ i, J i ↪ W i}

open Abel.Cell (Digits)
variable {e : ∀ i, J i → Finset (Fin (q i))}
    {wCap : Small b.size (fun i => Fintype.card Y ^ q i)}

open Abel.Cell (Mid fits)
open scoped Classical
attribute [local irreducible] Abel.Shared.digit

def midPair {J Y R : Type} {q : ℕ} (e : J → Finset (Fin q)) :
    (Σ j, Mid Y R (e j)) ≃ {z : J × (Fin q → Y ⊕ R) // fits (e z.1) z.2} :=
  ⟨fun p => ⟨(p.1,p.2.val),p.2.property⟩,fun p => ⟨p.val.1,⟨p.val.2,p.property⟩⟩,
    fun _ => rfl,fun _ => rfl⟩
omit [DecidableEq Y] [DecidableEq U] [(i : ι) → Fintype (J i)] in
theorem Badges.fits {v : ∀ i, J i → Fin (q i) → Y ⊕ U} (d : Badges j h e)
    (p : Text j h v) :
    Pred j fun i y => Abel.Cell.fits (e i y) (v i y) := by
  have r := (Color.pair p (Color.bool (Pred.scan d))).test fun z => z.1.isRight = z.2
  exact Pred.ofScan (Pred.all (x:=Space.fin (draw j.base h)) (Pred.ofScan r))
omit [DecidableEq U] [DecidableEq Y] in
theorem Badges.packed (d : Badges j h e)
    (p : Small b.size (fun i => Fintype.card (Y ⊕ U) ^ q i)) {c : ℕ}
    (few : ∀ i, j.n i ≤ 2^(c*q i))
    (high : ∀ i z, q i / Abel.Shared.digit < (e i z).card)
    (small : 2^(c*Abel.Shared.digit) * Fintype.card U ≤ Fintype.card Y) :
    ∃ (l : Space b (fun i => Σ z : J i, Mid Y U (e i z)))
      (g : ∀ i, (Σ z : J i, Mid Y U (e i z)) ↪ Digits Y (q i)),
      Func l j (fun _ => Sigma.fst) ∧
      Text l h (fun _ z => z.2.val) ∧
      Func l (letters h Y wCap) (fun i => g i) ∧
      (∀ i, l.n i ≤ (letters h Y wCap).n i) := by
  let w := letters h (Y ⊕ U) p
  let a := (d.pick (Func.fst j w)).fits (Text.read (Func.snd j w))
  let l := a.sub.rename (fun i => midPair (e i))
  have f : Func l (j.prod w) (fun _ z => (z.1,z.2.val)) :=
    (show Func l a.sub (fun i => midPair (e i)) from ⟨fun _ _ v => v⟩).comp a.forget
  let y := letters h Y wCap
  have n (i : ι) : l.n i ≤ y.n i := by
    rw [←l.card,←y.card]
    obtain ⟨e⟩ := Abel.Cell.packed (e:=e i) ((j.card i).le.trans (few i)) (high i) small
    exact Fintype.card_le_of_embedding e
  refine ⟨l,fun i => ⟨l.embed y n i, Space.embed_inj n i⟩,f.comp (Func.fst _ _),
    Text.read (f.comp (Func.snd _ _)),Space.embed_func n,n⟩
end
end Sharp.Uniform.Zed

/-! # The second calculation, with the high-erasure labels packed -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ}

variable {D I X : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    {x : Space b X} {r : Space b I} {s : Space b D}
    {S : ∀ i, Abel.Spectrum (X i)} {G : ∀ i, Abel.Tone (D i)}

variable {C W J T : ι → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (W i)] [∀ i, Fintype (J i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    {z : Space b C} {w : Space b W} {j : Space b J} {t : Space b T} {k : ι → ℕ} {ρ : Tariff ι}

variable {H : Hall r s Y k}
open Abel.Cell (Seat area)
open Abel.Shared (Line)
variable {q : ι → ℕ} {h : b.PolyWord q} {L : ∀ i, J i → Seat (I i) (q i)}
    {a : ∀ i, J i → Line (S i) (G i) (q i)} {P : Matrices J C} {d : ∀ i, J i ↪ W i}

open Abel.Cell (Digits)
variable {Q : ι → Type} [∀ i, Fintype (Q i)] {u : Space b Q} {σ : ∀ i, Q i → J i}
    {m e : ∀ i, J i → Finset (Fin (q i))} {wCap : Small b.size (fun i => Fintype.card Y ^ q i)}
open Abel.Shared (leftSide rightSide rise)
open Abel.Cell (packet)
variable {V : Abel.Digit.Device Y U} {g : ∀ i, J i ↪ Digits Y (q i)}
   {v : ∀ i, J i → Fin (q i) → Y ⊕ U}
open Abel.Shared (matched rise_flip atom_sum)
open Abel.Cell (packed_packet)
open scoped Classical
attribute [local irreducible] Abel.Shared.digit

def secondCost (Y : Type) [Fintype Y] := calls Y + 12 + calls Y

theorem Feed.second (F : Feed ρ t H z (letters h Y wCap) x S G)
    (single : ∀ i, (letters h Y wCap).n i ≤ k i)
    (sq : ∀ i, (letters h Y wCap).n i * (letters h Y wCap).n i ≤ k i)
    (cap : Small b.size (fun i => Fintype.card (Y ⊕ U) ^ q i)) {c : ℕ}
    (few : ∀ i, j.n i ≤ 2^(c*q i))
    (high : ∀ i y, q i / Abel.Shared.digit < (e i y).card)
    (small : 2^(c*Abel.Shared.digit) * Fintype.card U ≤ Fintype.card Y)
    (sg : Trit.Signed V) (p : Lines j z P)
    (o : Seats j r h L) (l : Score j x s a)
    {v : ∀ i, J i → Line (S i) (G i) (q i)} (u' : Score j x s v)
    (b₁ : Badges j h e) (b₂ : Badges j h m) :
    Built ρ t H z (letters h Y wCap) x S
      (fun i ξ => ∑ y, Abel.Shared.panel (L i y) (Line.value (v i y) ξ • P i y)
        (packet (L i y) V (a i y) ξ (e i y) (m i y))) (secondCost Y) := by
  obtain ⟨l',d,σ,w,g,sz⟩ := b₁.packed (wCap:=wCap) cap few high small
  obtain ⟨left,right⟩ := F.edged (j:=l') (g:=d)
    (fun i => (Nat.mul_le_mul_right _ (sz i)).trans (sq i)) sg g
    (o.pick σ) (l.pick σ) (b₁.pick σ) (b₂.pick σ) w
  have middle := F.middle (j:=l') (d:=d) (fun i => (sz i).trans (single i)) V
    (p.pick σ) g (o.pick σ) (u'.pick σ)
  apply ((left.mul middle).mul right).of_eq
  intro i ξ
  rw [matched (d i) _ (fun y => rise (area (L i y.1)))
      (fun y => Abel.Shared.flip (area (L i y.1))) _ _
      (fun y => Line.value (v i y.1) ξ) (fun _ => rise_flip _), Fintype.sum_sigma]
  apply sum_congr rfl
  intro j _
  rw [sum_comm,Abel.Shared.panel]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  dsimp only [leftSide,rightSide]
  rw [←atom_sum,packed_packet]
end
end Sharp.Uniform.Zed

/-! # Terms of the packed sum before mixing -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
variable {ι : Type} {mode : Bool} {b : Bench mode ι}

variable {D I X : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    {x : Space b X} {r : Space b I} {s : Space b D}
    {S : ∀ i, Abel.Spectrum (X i)} {G : ∀ i, Abel.Tone (D i)}

variable {C W J T : ι → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (W i)] [∀ i, Fintype (J i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    {z : Space b C} {w : Space b W} {j : Space b J} {t : Space b T} {ρ : Tariff ι}

open Abel.Cell (Seat)
open Abel.Shared (Line)
variable {q : ι → ℕ} {h : b.PolyWord q} {a : ∀ i, J i → Line (S i) (G i) (q i)}
    {P : Matrices J C}

variable {m e : ∀ i, J i → Finset (Fin (q i))}
    {wCap : Small b.size (fun i => Fintype.card Y ^ q i)}

open Abel.Shared (Program High budget dense digit)
attribute [local irreducible] Abel.Shared.digit Abel.Shared.count Abel.Shared.rounds budget dense
  Abel.Shared.Branch.tags tower
variable {A B F : ι → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] {l : Space b A} {y : Space b B}
    {g : Space b F} {goal : ∀ i, J i → X i → ℂ} {next : ∀ i, A i → X i → ℂ}
    {p : ∀ i, Program (q i) 0 (S i) (G i) (goal i) (next i)} {cap : Small b.size fun i => 2^q i}

variable {se : ∀ i, F i → Seat (I i) (q i)} {V : Abel.Digit.Device Y U}
  {H₀ : Hall r s Y (fun i => budget Y (q i))}

namespace Prepared
variable (prep : Prepared h x s j l p)

include prep
omit [(i : ι) → Fintype (A i)] [(i : ι) → DecidableEq (F i)] in
theorem highRun (F₀ : Feed ρ t H₀ (y.prod z) (letters h Y wCap) x S G)
    (o : Seats g r h se) (sg : Trit.Signed V)
    (P₀ : Lines j z P)
    (mix : Small b.size (fun i => Fintype.card (Y ⊕ U) ^ q i))
    (small : 2^(dense*digit) * Fintype.card U ≤ Fintype.card Y)
    (cap : Small b.size fun i => 2^q i)
    (sz : ∀ i, g.n i ≤ 2^q i) (few : ∀ i, j.n i ≤ 2^(Abel.Shared.Branch.tags*q i)) :
    Built ρ t H₀ (y.prod z) (letters h Y wCap) x S
      (fun i => (p i).highSum V (se i) (P i) (B i)) (secondCost Y) := by
  let w := letters h Y wCap
  let a₀ := highSpace h cap
  let b₀ := g.prod (j.prod a₀)
  let π := Func.fst g (j.prod a₀)
  let π₁ := (Func.snd g (j.prod a₀)).comp (Func.fst j a₀)
  let π₂ := (Func.snd g (j.prod a₀)).comp (Func.snd j a₀)
  have fit (i : ι) : b₀.n i ≤ 2^(dense*q i) := by
    rw [←b₀.card]
    exact Abel.Shared.budget_high ((g.card i).le.trans (sz i)) ((j.card i).le.trans (few i))
  let B₀ := Σ i, F i × J i × High (q i)
  let z₁ (i : B₀) := i.2.2.1
  let z₂ (i : B₀) := i.2.2.2
  have token := π₁.get b₀.base Sigma.snd b₀.token
  have m := highMasks (h:=draw b₀.base h)
    (cap:=(cap.reindex _).trans b₀.base.size) (v:=z₂) (π₂.get b₀.base _ b₀.token)
  obtain ⟨coef,tags⟩ := prep.high b₀.base z₂ m
  have ctl : Lines b₀ (y.prod z)
      (fun i t => (p i).highP (P i t.2.1) (B i) t.2.2) :=
    (Lines.one.kron (P₀.pick π₁)).scale (v:=fun i t => (p i).beta t.2.2) coef
  have single (i : ι) : w.n i ≤ budget Y (q i) := by
    rw [←w.card]
    exact Abel.Shared.budget_digits
  have square (i : ι) : w.n i * w.n i ≤ budget Y (q i) := by
    rw [←w.card]
    exact Abel.Shared.budget_square
  have go := F₀.second (j:=b₀) (a:=fun i t => (p i).line t.2.1)
    (m:=fun i t => (p i).extra t.2.2) (e:=fun _ t => t.2.2.val)
    (v:=fun i t => (p i).phases t.2.1 t.2.2)
    single square mix fit (fun _ _ => Abel.Shared.high_many _) small sg ctl (o.pick π)
    (prep.line b₀.base z₁ token) (prep.phases b₀.base z₁ token z₂ m) m tags
  exact go.of_eq fun _ _ => by
    simp only [Fintype.sum_prod_type,Program.highSum,Program.highAt]
end Prepared
end
end Sharp.Uniform.Zed
