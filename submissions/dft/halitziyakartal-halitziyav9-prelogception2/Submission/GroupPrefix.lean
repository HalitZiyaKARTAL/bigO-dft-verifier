import Submission.CostCalculus
import Submission.WorkModulus

section
set_option linter.all false

section
namespace OAI
namespace PowerSaving.AxisTensor
open ReelKit
def climb {α : Type*} (r : Axes) (x : α)
    (step : ℕ → ℕ → ℕ → α → α) : ℕ → ℕ → α
  | 0 => fun _ => x
  | l+1 => fun i => step l (i/r l) (i%r l) (climb r x step l (i/r l))
def survey (r : Axes) (u : ℕ → Stroke) : ℕ → ℕ → ℕ × ℂ :=
  climb r (0,1) fun i _ a s => (s.1*r i+(u i).ix a,s.2*(u i).dye a)
end PowerSaving.AxisTensor
namespace PowerSaving.RAM
open Ty ReelKit ReelKit.Stroke
noncomputable section
abbrev strokeCellTy := p w (p sc w)
abbrev strokeTapeTy := a strokeCellTy
abbrev reelTapeTy := a strokeTapeTy
def strokeCell (s : Stroke) (i : ℕ) : T strokeCellTy := (s.ix i,s.dye i,s.partner i)
def strokeTape (n : ℕ) (s : Stroke) : T strokeTapeTy := Tape.tab n (strokeCell s)
def reelTape (n : ℕ) (r : Reel) : T reelTapeTy := Tape.tab r.beats fun i => strokeTape n (r.atBeat i)
section
open AxisTensor PowBlock ReelKit PairBlocks
abbrev blockCellTy := p w (p w (p w w))
abbrev surveyCellTy := p w sc
abbrev strokeBlockCellTy := p surveyCellTy blockCellTy
abbrev strokeBlocksTy := a strokeBlockCellTy
abbrev reelBlocksTy := a strokeBlocksTy
def blockCell (s : PowBlock) : T blockCellTy := (s.start,s.width,s.height,s.seat)
def strokeBlockCell (u : Stroke) (i : ℕ) : T strokeBlockCellTy := ((u.ix i,u.dye i),blockCell (block u i))
def strokeBlocksT (n : ℕ) (u : Stroke) : T strokeBlocksTy := Tape.tab n (strokeBlockCell u)
def reelBlocksT (n : ℕ) (u : Reel) : T reelBlocksTy := Tape.tab u.beats fun i => strokeBlocksT n (u.atBeat i)
end
universe U V
namespace Bench
variable {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {q : Bench m κ}
section
open Complex
structure ConjComputes (b : Bench m ι) (f : ι→ℂ) : Prop where
  bright : b.Computes sc f
  dull : b.Computes sc (fun i => starRingEnd ℂ (f i))
variable {f : ι→ℂ}
lemma ConjComputes.transfer {p : ι→κ} {f : κ→ℂ} (h : q.ConjComputes f) (g : b.PolyReads q p) :
    b.ConjComputes (fun i => f (p i)) := ⟨pull g h.1, pull g h.2⟩

lemma ConjComputes.of_root {n : ι→ℕ} (h : b.Computes sc f) (hn : ∀ i, 0<n i)
    (hf : ∀ i, f i ^ n i = 1) : b.ConjComputes f :=
  ⟨h, (h.inv fun i e => by simpa [e, zero_pow (hn i).ne'] using hf i).congr fun i => (Spectral.conj_of_root (hn i) (hf i)).symm⟩
end


variable {n : ι→ℕ}
lemma leadOffset_le (u : Stroke) (k : ℕ) : AxisTensor.PairBlocks.leadOffset u k ≤ 2*k :=
  (Finset.sum_le_card_nsmul _ _ 2 fun a _ => by unfold AxisTensor.PairBlocks.leadSize AxisTensor.PairBlocks.pairSize; split_ifs <;> omega).trans (by simp [mul_comm])
open AxisTensor
structure AxisCtx (b : Bench m ι) (l : ι→ℕ) (r : ι→Axes) : Prop where
  high : b.FreeWord l
  good : ∀ i,Splits (r i) (l i)
  span : Small b.size fun i => extent (r i) (l i)
  part : (b.scan l).FreeWord fun d => r d.i d.j
abbrev axisSteps {ι : Type*} (l : ι→ℕ) (r : ι→Axes) (d : During l) :=
  extent (r d.i) (d.j+1)
abbrev AxisStep (l : ι→ℕ) (r : ι→Axes) := During (axisSteps l r)
namespace AxisStep
variable {l : ι→ℕ} {r : ι→Axes}
def stepHigh (d : AxisStep l r) := d.j/r d.i.i d.i.j
def stepLow (d : AxisStep l r) := d.j%r d.i.i d.i.j
end AxisStep
namespace AxisCtx
open AxisStep
variable {l : ι→ℕ} {r : ι→Axes} {s : Ty}
lemma scanInstant {l : κ→ℕ} {f} (g : b.FreeReads q f) :
    (b.scan fun i => l (f i)).FreeReads (q.scan l) fun d => ⟨f d.i, d.j, d.hj⟩ := ((FreeReads.scan _ _).next g).select (Can.second)
lemma transfer {l : κ→ℕ} {r : κ→Axes} (h : q.AxisCtx l r) {f} (g : b.FreeReads q f) :
    b.AxisCtx (fun i => l (f i)) (fun i => r (f i)) :=
  ⟨h.1.transfer g, fun i => h.2 (f i), (h.3.reindex f).trans g.2, h.4.transfer (scanInstant g)⟩
lemma extent_small (h : b.AxisCtx l r) :
    Small (fun d : During l => b.size d.i) fun d => extent (r d.i) d.j :=
  (h.3.reindex During.i).mono fun d => (h.2 d.i).extent_le d.hj.le
lemma smaller (h : b.AxisCtx l r) (d : AxisStep l r) : stepHigh d<extent (r d.i.i) d.i.j :=
  ((h.2 _).cut d.i.hj).div_lt d.hj
lemma lower (h : b.AxisCtx l r) (d : AxisStep l r) : stepLow d<r d.i.i d.i.j :=
  ((h.2 _).cut d.i.hj).mod_lt _
def stepBench (b : Bench m ι) (l : ι→ℕ) (r : ι→Axes) (s : Ty) (S : ι → ℕ → ℕ → T s) :
    Bench m (AxisStep l r) :=
  ((b.scan l).along During.i).extend (p w (p w s))
    (fun i => (stepHigh i,stepLow i,S i.i.i i.i.j (stepHigh i)))
lemma stepBench_reads (b : Bench m ι) (l : ι→ℕ) (r : ι→Axes) (s : Ty) (S : ι → ℕ → ℕ → T s) :
    (stepBench b l r s S).FreeReads (b.scan l) During.i := (FreeReads.extend _ _).next (FreeReads.along _ _)
lemma stepBench_words (h : b.AxisCtx l r) (S : ι → ℕ → ℕ → T s) :
    let B := stepBench b l r s S
    B.FreeWord stepHigh ∧ B.FreeWord stepLow ∧ B.Moves (fun _ => 0) s (fun i => S i.i.i i.i.j (stepHigh i)) :=
  have M := newestMoves ((b.scan l).along During.i) (t := p w (p w s)) _
  ⟨⟨M.fst.toPoly _, (h.3.reindex fun d : AxisStep l r => d.i.i).mono fun d => ((h.smaller d).trans_le ((h.2 _).extent_le d.i.hj.le)).le⟩,
   ⟨M.snd.fst.toPoly _, (h.4.2.reindex During.i).mono fun d => (h.lower d).le⟩, M.snd.snd⟩
theorem climbAxes (h : b.AxisCtx l r) (S : ι → ℕ → ℕ → T s)
    (hS : b.Moves (fun _ => 0) s fun i => S i 0 0)
    (hs : (stepBench b l r s S).Moves (fun _ => 0) s fun d => S d.i.i (d.i.j+1) d.j) :
    b.Moves (fun i => extent (r i) (l i)) (a s) fun i =>
      Tape.tab (extent (r i) (l i)) (S i (l i)) := by
  let f : ι → ℕ → T (a s) := fun i k => Tape.tab (extent (r i) k) (S i k)
  have I0 : (b.climbs l (a s) f).FreeReads (b.scan l) id := (FreeReads.climbs ..).select (climbIndex h.1 f).toMoves
  have T0 := tokenNow b l f
  have Nr := h.4.transfer I0
  have NE : (b.climbs l (a s) f).FreeWord fun d => extent (r d.i) d.j * r d.i d.j :=
    WordIn.mul ⟨(T0.len h.extent_small).toPoly _, h.extent_small⟩ Nr
  have I1 := FreeReads.scan (b.climbs l (a s) f) fun d => extent (r d.i) d.j * r d.i d.j
  have Nj := scanIndex NE; have Nr' := Nr.transfer I1
  have IA : (b.climbs l (a s) f |>.scan fun d => extent (r d.i) d.j * r d.i d.j).FreeReads
      ((b.scan l).along During.i) (fun e => (⟨e.i, e.j, e.hj⟩ : AxisStep l r)) := ⟨(I1.next I0).1, (I1.next I0).2⟩
  have B := hs.transfer (IA.supply _ ((Nj.div Nr').toMoves.pair ((Nj.residue Nr').toMoves.pair
    ((T0.transfer I1).pick _ (Nj.div Nr').toMoves fun e => ((h.2 _).cut e.i.hj).div_lt e.hj))))
  refine ((repeatM (u := fun i k => extent (r i) k * r i k) h.1 f ((arrayNow (WordIn.wc 1) (fun i j => S i 0 j) ((hS.transfer (FreeReads.scan _ _)).congr fun d => by
    rw [show d.j = 0 by have := d.hj; omega])).weaken (Dom.const _ 1)) (arrayNow NE (fun d j => S d.i (d.j+1) j) B)).weaken ⟨3, fun i => ?_⟩)
  have := (h.2 i).tree_bound; have := (h.2 i).axes_le; have := Finset.sum_range_succ' (fun j => extent (r i) j) (l i)
  dsimp only [extent] at *; omega
end AxisCtx
structure ExpWords (b : Bench m ι) (e : ι→ℕ) : Prop where
  ep : b.PolyWord e
  span : b.PolyWord (fun i => 2^e i)
variable {e : ι→ℕ}

lemma WordIn.pow2 (h : b.PolyWord e) : Small b.size (fun i => 2^e i) → b.PolyWord (fun i => 2^e i) := h.twoPow h.2
lemma ExpWords.fromSmall (h : b.PolyWord e) (g : Small b.size (fun i => 2^e i)) : b.ExpWords e := ⟨h, h.pow2 g⟩

section
open Complex Spectral Finset
variable {c : Bench m ι} {μ : Type U} {c' : Bench m μ} {f : μ→ι}
def LineComputes (c : Bench m ι) (F : ι→ℕ→ℂ) : Prop :=
  ∀ (μ : Type U) (c' : Bench m μ) (f : μ→ι) (j : μ→ℕ), c'.PolyReads c f → c'.PolyWord j →
    c'.Computes sc fun k => F (f k) (j k)
namespace LineComputes
variable {F G : ι→ℕ→ℂ}
lemma at_ {j : ι→ℕ} (h : c.LineComputes F) (hj : c.PolyWord j) : c.Computes sc fun k => F k (j k) := h _ c id j ⟨PolyCan.id, Small.self _⟩ hj
lemma pow {z : ι→ℂ} (h : c.Computes sc z) : c.LineComputes fun k i => z k^i := fun _ _ _ _ hf hj =>
  loop hj _ (PolyCan.one.congr fun _ => (pow_zero _).symm) (((PolyMoves.token ..).mul (pull ((PolyReads.climbs ..).next hf) h)).congr fun _ => (pow_succ ..).symm)
end LineComputes


end
section
open Complex Finset Spectral
variable {ν : Type U} {c : Bench m ι} {d : Bench m ν} {A B : ι → Reel} {x y : ι → ℕ} {F G : ι → Line}
local notation "FS" => PolyReads.scan _ _
local notation "RS" => restricted _ _
lemma PolyReads.into {P : ι → Prop} {g : ν → {i // P i}} (h : d.PolyReads c fun k => (g k).1) : d.PolyReads (c.onlyWhere P) g := ⟨h.1, h.2⟩
lemma PolyReads.res {P : ν → Prop} {f : ν → ι} (hf : d.PolyReads c f) : (d.onlyWhere P).PolyReads c fun k => f k.1 := (restricted d P).next hf
lemma Decides.on {P : ι → Prop} (h : c.Decides P) {f : ν → ι} (hf : d.PolyReads c f) : d.Decides fun k => P (f k) :=
  let ⟨_, hx, e⟩ := h; ⟨_, draw hf hx, fun _ => e _⟩
lemma Computes.ite {P : ι → Prop} [DecidablePred P] {t} {x y : ι → T t} (h : c.Decides P) (a : c.Computes t x) (b : c.Computes t y) :
    c.Computes t fun k => if P k then x k else y k := branchM h (pull RS a) (pull RS b)
lemma Computes.sum {N : ι → ℕ} {F : ι → ℕ → ℂ} (hN : c.PolyWord N) (hF : (c.scan N).Computes sc fun e => F e.i e.j) :
    c.Computes sc fun k => ∑ j ∈ range (N k), F k j :=
  loop (t := sc) hN (fun k i => ∑ j ∈ range i, F k j) (PolyCan.zero.congr fun _ => rfl)
    (((PolyMoves.token ..).add (pull ((PolyReads.climbs ..).select (climbIndex hN _).1) hF)).congr fun _ => (sum_range_succ ..).symm)

lemma Computes.cast {N : ι → ℕ} (hN : c.PolyWord N) : c.Computes sc fun k => (N k : ℂ) :=
  loop (t := sc) hN (fun _ i => (i : ℂ)) (PolyCan.zero.congr fun _ => Nat.cast_zero.symm) (((PolyMoves.token ..).add PolyCan.one).congr fun _ => (Nat.cast_succ _).symm)
lemma WordIn.sum {M : ι → ℕ} {F : ι → ℕ → ℕ} (hM : c.PolyWord M) (hF : (c.scan M).PolyWord fun e => F e.i e.j)
    (hs : Small c.size fun k => ∑ a ∈ range (M k), F k a) : c.PolyWord fun k => ∑ a ∈ range (M k), F k a :=
  ⟨loop (t := w) hM (fun k i => ∑ a ∈ range i, F k a) ((PolyCan.wc 0).congr fun _ => rfl)
    ((WordIn.add ⟨PolyMoves.token .., (hs.reindex During.i).mono fun e => sum_le_sum_of_subset (range_mono e.hj.le)⟩
      (draw ((PolyReads.climbs ..).select (climbIndex hM _).1) hF)).1.congr fun _ => (sum_range_succ ..).symm), hs⟩
open AxisTensor.PairBlocks in
lemma blockCell_computes {S : ι → Stroke} {N j : ι → ℕ} (hP : ∀ (ν : Type U) (d : Bench m ν) (f : ν → ι) (j : ν → ℕ), d.PolyReads c f →
    d.PolyWord j → (∀ k, j k < N (f k)) → d.PolyWord fun k => (S (f k)).partner (j k)) (hN : Small c.size N) (hj : c.PolyWord j)
    (hjN : ∀ k, j k < N k) : c.Computes blockCellTy fun k => blockCell (block (S k) (j k)) :=
  have hP' := hP _ c id j ⟨PolyCan.id, Small.self _⟩ hj hjN
  have cr := hj.minimum hP'; have s := scanIndex cr
  have hP := hP _ _ _ _ FS s fun e => by have := e.hj; have := hjN e.i; unfold pairLead at *; omega
  have E := Decides.eq hj hP'
  (WordIn.sum (F := fun k a => leadSize (S k) a) cr (iteN (Decides.eq s (s.minimum hP)) (iteN (Decides.eq s hP) (.wc 1) (.wc 2)) (.wc 0))
    ((hN.add hN).mono fun k => (leadOffset_le _ _).trans (by have := hjN k; omega))).1.pair
    ((iteN E (.wc 1) (.wc 2)).1.pair ((iteN E (.wc 0) (.wc 1)).1.pair (iteN (Decides.eq hj cr) (.wc 0) (.wc 1)).1))
namespace LineComputes
lemma congr (h : c.LineComputes F) (e : ∀ k i, F k i = G k i) : c.LineComputes G := fun _ _ _ _ hf hj => (h _ _ _ _ hf hj).congr fun _ => e _ _
lemma const {z : ι → ℂ} (h : c.Computes sc z) : c.LineComputes fun k _ => z k := fun _ _ _ _ hf _ => pull hf h
lemma rat (z : ℚ) : c.LineComputes fun _ _ => (z : ℂ) := fun _ _ _ _ _ _ => ⟨0, Can.rat z⟩
lemma on (h : c.LineComputes F) {f : ν → ι} (hf : d.PolyReads c f) : d.LineComputes fun k => F (f k) := fun _ _ _ _ hg => h _ _ _ _ (hg.next hf)
lemma one : c.LineComputes fun _ _ => 1 := fun _ _ _ _ _ _ => PolyCan.one
lemma lift (o : ℂ → ℂ → ℂ) (p : ∀ {ν : Type U} {d : Bench m ν} {x y}, d.Computes sc x → d.Computes sc y → d.Computes sc fun k => o (x k) (y k))
    (h : c.LineComputes F) (g : c.LineComputes G) : c.LineComputes fun k i => o (F k i) (G k i) := fun _ _ _ _ hf hj => p (h _ _ _ _ hf hj) (g _ _ _ _ hf hj)
lemma add : c.LineComputes F → c.LineComputes G → c.LineComputes fun k i => F k i + G k i := lift _ PolyCan.add
lemma sub : c.LineComputes F → c.LineComputes G → c.LineComputes fun k i => F k i - G k i := lift _ PolyCan.sub
lemma mul : c.LineComputes F → c.LineComputes G → c.LineComputes fun k i => F k i * G k i := lift _ PolyCan.mul
lemma inv (h : c.LineComputes F) (nz : ∀ k i, F k i ≠ 0) : c.LineComputes fun k i => (F k i)⁻¹ := fun _ _ _ _ hf hj => (h _ _ _ _ hf hj).inv fun _ => nz _ _


lemma freq {N : ι → ℕ} {z : ι → ℂ} (hN : c.PolyWord N) (hz : c.Computes sc z) (h : c.LineComputes F) : c.LineComputes fun k i => freq (N k) (z k) (F k) i :=
  fun _ _ _ _ hf hj => have hN := draw hf hN; have g := PolyReads.next FS hf
    Computes.sum hN ((pow hz _ _ _ _ g ((draw FS hj).mul (scanIndex hN))).mul (h _ _ _ _ g (scanIndex hN)))


end LineComputes
abbrev HasIConst (c : Bench m ι) := c.LineComputes fun _ _ => I
def LineConj (c : Bench m ι) (F : ι → Line) : Prop := c.LineComputes F ∧ c.LineComputes fun k i => starRingEnd ℂ (F k i)
namespace LineConj
lemma congr (h : c.LineConj F) (e : ∀ k i, F k i = G k i) : c.LineConj G := ⟨h.1.congr e, h.2.congr fun _ _ => by rw [e]⟩

lemma rat (z : ℚ) : c.LineConj fun _ _ => (z : ℂ) := ⟨LineComputes.rat z, (LineComputes.rat z).congr fun _ _ => (map_ratCast _ _).symm⟩
lemma neg (h : c.LineConj F) : c.LineConj fun k i => -F k i := ⟨((LineComputes.rat 0).sub h.1).congr fun _ _ => by simp, ((LineComputes.rat 0).sub h.2).congr fun _ _ => by simp⟩
lemma freq {N : ι → ℕ} {z : ι → ℂ} (hN : c.PolyWord N) (hz : c.Computes sc z) (hz' : c.Computes sc fun k => starRingEnd ℂ (z k)) (h : c.LineConj F) :
    c.LineConj fun k i => freq (N k) (z k) (F k) i := ⟨LineComputes.freq hN hz h.1, (LineComputes.freq hN hz' h.2).congr fun _ _ => by simp only [Spectral.freq, map_sum, map_mul, map_pow]⟩

end LineConj
def ZoneWords (c : Bench m ι) (U : ι → Zone) : Prop := c.PolyWord (fun i => (U i).lo) ∧ c.PolyWord fun i => (U i).wide
lemma ZoneWords.on {U : ι → Zone} (h : c.ZoneWords U) {f : ν → ι} (hf : d.PolyReads c f) : d.ZoneWords fun k => U (f k) := ⟨draw hf h.1, draw hf h.2⟩
lemma ZoneWords.has {U : ι → Zone} {j : ι → ℕ} (h : c.ZoneWords U) (hj : c.PolyWord j) : c.Decides fun k => (U k).has (j k) :=
  Decides.both (Decides.le h.1 hj) (Decides.lt hj (h.1.add h.2))
def RootData (c : Bench m ι) (D : ι → ℕ) (z : ι → ℂ) : Prop :=
  c.PolyWord D ∧ c.PolyWord (fun i => 2^D i) ∧ c.Computes sc z ∧ c.Computes sc (fun i => starRingEnd ℂ (z i)) ∧ ∀ i, z i ≠ 0
lemma RootData.on {D : ι → ℕ} {z : ι → ℂ} (h : c.RootData D z) {f : ν → ι} (hf : d.PolyReads c f) : d.RootData (fun k => D (f k)) fun k => z (f k) :=
  ⟨draw hf h.1, draw hf h.2.1, pull hf h.2.2.1, pull hf h.2.2.2.1, fun _ => h.2.2.2.2 _⟩

def StrokeAt (c : Bench m ι) (S : ι → Stroke) (j : ι → ℕ) : Prop :=
  c.PolyWord (fun k => (S k).ix (j k)) ∧ c.Computes sc (fun k => (S k).dye (j k)) ∧ c.PolyWord fun k => (S k).partner (j k)
def ReelComputes (c : Bench m ι) (R : ι → Reel) : Prop :=
  c.PolyWord (fun i => (R i).beats) ∧ ∀ (ν : Type U) (d : Bench m ν) (f : ν → ι) (t j : ν → ℕ), d.PolyReads c f → d.PolyWord t → d.PolyWord j →
    (∀ k, t k < (R (f k)).beats) → d.StrokeAt (fun k => (R (f k)).atBeat (t k)) j

lemma StrokeAt.ite {P : ι → Prop} [DecidablePred P] {S S' : ι → Stroke} {j} (h : c.Decides P)
    (a : (c.onlyWhere P).StrokeAt (fun k => S k.1) (fun k => j k.1)) (b : (c.onlyWhere fun k => ¬P k).StrokeAt (fun k => S' k.1) (fun k => j k.1)) :
    c.StrokeAt (fun k => if P k then S k else S' k) j :=
  ⟨(branchN (x := fun k => (S k).ix (j k)) (y := fun k => (S' k).ix (j k)) h a.1 b.1).congr fun k => by by_cases p : P k <;> simp [p],
   (branchM (x := fun k => (S k).dye (j k)) (y := fun k => (S' k).dye (j k)) h a.2.1 b.2.1).congr fun k => by by_cases p : P k <;> simp [p],
   (branchN (x := fun k => (S k).partner (j k)) (y := fun k => (S' k).partner (j k)) h a.2.2 b.2.2).congr fun k => by by_cases p : P k <;> simp [p]⟩
lemma StrokeAt.congr {S S' : ι → Stroke} {j} (h : c.StrokeAt S j) (e : ∀ k, S k = S' k) : c.StrokeAt S' j := funext e ▸ h
namespace ReelComputes
lemma congr (h : c.ReelComputes A) (e : ∀ i, A i = B i) : c.ReelComputes B := funext e ▸ h
lemma on (h : c.ReelComputes A) {f : ν → ι} (hf : d.PolyReads c f) : d.ReelComputes fun k => A (f k) :=
  ⟨draw hf h.1, fun _ _ _ _ _ hg => h.2 _ _ _ _ _ (hg.next hf)⟩
lemma wait {D : ι → ℕ} (h : c.PolyWord D) : c.ReelComputes fun i => Reel.wait (D i) := ⟨h, fun _ _ _ _ _ _ _ hj _ => ⟨hj, PolyCan.one, hj⟩⟩
lemma stack (ha : c.ReelComputes A) (hb : c.ReelComputes B) : c.ReelComputes fun i => (A i).stack (B i) :=
  ⟨ha.1.add hb.1, fun _ _ f t _ hf ht hj hb' => StrokeAt.ite (Decides.lt ht (draw hf ha.1))
    (ha.2 _ _ _ _ _ hf.res (draw RS ht) (draw RS hj) fun k => k.2) (hb.2 _ _ _ (fun k => t k.1 - (A (f k.1)).beats) _
      hf.res (draw RS (ht.sub (draw hf ha.1))) (draw RS hj) fun k => by have := hb' k.1; have := k.2; simp only [Reel.stack] at *; omega)⟩
lemma par {p : ι → ℕ} (ha : c.ReelComputes A) (hb : c.ReelComputes B) (e : ∀ i, (A i).beats = (B i).beats) (hp : c.PolyWord p) :
    c.ReelComputes fun i => Reel.parallel (p i) (A i) (B i) :=
  ⟨ha.1, fun _ _ _ _ _ hf ht hj hb' => have hp := draw hf hp; have a := ha.2 _ _ _ _ _ hf ht hj hb'
    have b := hb.2 _ _ _ _ _ hf ht (hj.sub hp) fun k => e _ ▸ hb' k; have h := Decides.lt hj hp
    ⟨iteN h a.1 (hp.add b.1), Computes.ite h a.2.1 b.2.1, iteN h a.2.2 (hp.add b.2.2)⟩⟩
lemma ite {P : ι → Prop} [DecidablePred P] (h : c.Decides P) (ha : (c.onlyWhere P).ReelComputes fun k => A k.1)
    (hb : (c.onlyWhere fun k => ¬P k).ReelComputes fun k => B k.1) : c.ReelComputes fun i => if P i then A i else B i :=
  ⟨(branchN (x := fun i => (A i).beats) (y := fun i => (B i).beats) h ha.1 hb.1).congr fun k => by by_cases p : P k <;> simp [p],
   fun _ _ f t j hf ht hj hb' => (StrokeAt.ite (S := fun k => (A (f k)).atBeat (t k)) (S' := fun k => (B (f k)).atBeat (t k)) (h.on hf)
      (ha.2 _ _ (fun k : {k // P (f k)} => ⟨f k.1, k.2⟩) _ _ (PolyReads.into hf.res) (draw RS ht) (draw RS hj) fun k => by
        have := hb' k.1; simp only [k.2] at this; exact this)
      (hb.2 _ _ (fun k : {k // ¬P (f k)} => ⟨f k.1, k.2⟩) _ _ (PolyReads.into hf.res) (draw RS ht) (draw RS hj) fun k => by
        have := hb' k.1; simp only [k.2] at this; exact this)).congr fun k => by by_cases p : P (f k) <;> simp [p]⟩
lemma sel {P : ι → Prop} [DecidablePred P] (h : c.Decides P) (ha : c.ReelComputes A) (hb : c.ReelComputes B) : c.ReelComputes fun i => if P i then A i else B i :=
  ite h (ha.on RS) (hb.on RS)


lemma plain {N : ι → ℕ} {L : ι → ℕ → ℕ} {D : ι → Line} (hN : c.PolyWord N)
    (hL : ∀ (ν : Type U) (d : Bench m ν) (f : ν → ι) (j : ν → ℕ), d.PolyReads c f → d.PolyWord j → d.PolyWord fun k => L (f k) (j k))
    (hD : c.LineComputes D) : c.ReelComputes fun i => Reel.tick (Stroke.plain (N i) (L i) (D i)) :=
  ⟨.wc 1, fun _ _ _ _ _ hf _ hj _ => have h := Decides.lt hj (draw hf hN); ⟨iteN h (hL _ _ _ _ hf hj) hj, Computes.ite h (hD _ _ _ _ hf hj) PolyCan.one, hj⟩⟩
lemma scaleReel {N : ι → ℕ} (hN : c.PolyWord N) (hD : c.LineComputes F) : c.ReelComputes fun i => Reel.scaleReel (N i) (F i) :=
  plain (L := fun _ => id) hN (fun _ _ _ _ _ hj => hj) hD
lemma scaleZones {U V : ι → Zone} (hU : c.ZoneWords U) (hV : c.ZoneWords V) (hF : c.LineComputes F) (hG : c.LineComputes G) : c.ReelComputes fun i => scaleZones (U i) (V i) (F i) (G i) :=
  ⟨.wc 1, fun _ _ _ _ _ hf _ hj _ => have hU := hU.on hf; have hV := hV.on hf
    ⟨hj, Computes.ite (hU.has hj) (hF _ _ _ _ hf (hj.sub hU.1)) (Computes.ite (hV.has hj) (hG _ _ _ _ hf (hj.sub hV.1)) PolyCan.one), hj⟩⟩
lemma mixZones {U V : ι → Zone} (hU : c.ZoneWords U) (hV : c.ZoneWords V) : c.ReelComputes fun i => mixZones (U i) (V i) :=
  ⟨.wc 1, fun _ _ _ _ _ hf _ hj _ => have hU := hU.on hf; have hV := hV.on hf
    ⟨hj, PolyCan.one, iteN (hU.has hj) (hV.1.add (hj.sub hU.1)) (iteN (hV.has hj) (hU.1.add (hj.sub hV.1)) hj)⟩⟩
lemma reelTape {N : ι → ℕ} (h : c.ReelComputes A) (hN : c.PolyWord N) : c.Computes reelTapeTy fun i => RAM.reelTape (N i) (A i) :=
  tab h.1 _ (tab (draw FS hN) _ (
    let I := h.2 _ _ (fun e : During (fun d : During (fun i => (A i).beats) => N d.i) => e.i.i) (fun e => e.i.j) During.j
      (PolyReads.next FS FS) (draw FS (scanIndex h.1)) (scanIndex (draw FS hN)) fun e => e.i.hj
    I.1.1.pair (I.2.1.pair I.2.2.1)))
theorem tree {N : ι → ℕ} (h : c.ReelComputes A) (hN : c.PolyWord N) :
    c.Computes reelBlocksTy fun i => reelBlocksT (N i) (A i) :=
  have G := PolyReads.next FS FS; have T := draw FS (scanIndex h.1)
  have I := h.2 _ _ (fun e : During (fun d : During (fun i => (A i).beats) => N d.i) => e.i.i) (fun e => e.i.j) During.j G T (scanIndex (draw FS hN)) fun e => e.i.hj
  tab h.1 _ (tab (draw FS hN) _ ((I.1.1.pair I.2.1).pair (blockCell_computes (S := fun e : During (fun d : During (fun i => (A i).beats) => N d.i) => (A e.i.i).atBeat e.i.j) (fun _ _ f _ hf hj _ =>
    (h.2 _ _ _ _ _ (hf.next G) (draw hf T) hj fun k => (f k).i.hj).2.2) (draw G hN).2 (scanIndex (draw FS hN)) fun e => e.hj)))
lemma of_reelTape {N : ι → ℕ} (hF : c.Computes reelTapeTy fun i => RAM.reelTape (N i) (A i)) (hb : c.PolyWord fun i => (A i).beats)
    (hN : c.PolyWord N) (hs : ∀ i, (A i).Sound (N i)) : c.ReelComputes A :=
  ⟨hb, fun _ d f t j hf ht hj hb' => have hN' := draw hf hN
    (StrokeAt.ite (Decides.lt hj hN') (have r := restricted d fun k => j k < N (f k)
      let E := ((pull (r.next hf) hF).pick _ (draw r ht).1 fun k => hb' k.1).pick _ (draw r hj).1 fun k => k.2
      ⟨⟨E.fst, (draw r hN').2.mono fun k => ((hs _ _ (hb' k.1)).bdix _ k.2).le⟩, E.snd.fst,
       ⟨E.snd.snd, (draw r hN').2.mono fun k => ((hs _ _ (hb' k.1)).bdp _ k.2).le⟩⟩)
      (have r := restricted d fun k => ¬ j k < N (f k); have s := fun k : {k // ¬ j k < N (f k)} => hs _ _ (hb' k.1)
       ⟨(draw r hj).congr fun k => ((s k).awayix _ (not_lt.1 k.2)).symm, PolyCan.one.congr fun k => ((s k).awayd _ (not_lt.1 k.2)).symm,
       (draw r hj).congr fun k => ((s k).awayp _ (not_lt.1 k.2)).symm⟩)).congr fun _ => ite_self _⟩
end ReelComputes

def StrokeComputes (c : Bench m ι) (S : ι → Stroke) : Prop :=
  ∀ (ν : Type U) (d : Bench m ν) (f : ν → ι) (j : ν → ℕ),
    d.PolyReads c f → d.PolyWord j → d.StrokeAt (fun k => S (f k)) j

namespace StrokeComputes
variable {A B : ι → Stroke}
lemma on (ha : c.StrokeComputes A) {f : ν → ι} (hf : d.PolyReads c f) :
    d.StrokeComputes fun k => A (f k) := fun _ _ _ _ hg => ha _ _ _ _ (hg.next hf)
lemma congr (ha : c.StrokeComputes A) (e : ∀ i,A i=B i) : c.StrokeComputes B :=
  funext e ▸ ha
lemma idStroke : c.StrokeComputes fun _ => Stroke.idStroke :=
  fun _ _ _ _ _ hj => ⟨hj,PolyCan.one,hj⟩
lemma precompose (ha : c.StrokeComputes A) (hb : c.StrokeComputes B) :
    c.StrokeComputes fun i => (A i).precompose (B i) := by
  intro _ _ _ _ hf hj
  have b := hb _ _ _ _ hf hj
  have a := ha _ _ _ _ hf b.1
  exact ⟨a.1,b.2.1.mul a.2.1,b.2.2⟩
lemma tick (ha : c.StrokeComputes A) : c.ReelComputes fun i => Reel.tick (A i) :=
  ⟨.wc 1,fun _ _ _ _ _ hf _ hj _ => ha _ _ _ _ hf hj⟩
lemma of_tick (ha : c.ReelComputes fun i => Reel.tick (A i)) : c.StrokeComputes A :=
  fun _ _ _ _ hf hj => ha.2 _ _ _ (fun _=>0) _ hf (.wc 0) hj (fun _=>by change 0<1; omega)
lemma parallel {p : ι → ℕ} (ha : c.StrokeComputes A) (hb : c.StrokeComputes B)
    (hp : c.PolyWord p) : c.StrokeComputes fun i => Stroke.sideBySide (p i) (A i) (B i) :=
  of_tick ((ha.tick.par hb.tick (fun _=>rfl) hp).congr (fun _=>rfl))
lemma ite {P : ι → Prop} [DecidablePred P] (h : c.Decides P)
    (ha : (c.onlyWhere P).StrokeComputes fun k => A k.1)
    (hb : (c.onlyWhere fun k => ¬P k).StrokeComputes fun k => B k.1) :
    c.StrokeComputes fun i => if P i then A i else B i :=
  of_tick ((ReelComputes.ite h ha.tick hb.tick).congr fun i=>by split_ifs <;> rfl)
end StrokeComputes

namespace ReelComputes
variable {A : ι → Reel} {S : ι → Stroke}
lemma atStroke {t : ι → ℕ} (ha : c.ReelComputes A) (ht : c.PolyWord t)
    (bound : ∀ i,t i<(A i).beats) : c.StrokeComputes fun i => (A i).atBeat (t i) :=
  fun _ _ _ _ hf hj => ha.2 _ _ _ _ _ hf (draw hf ht) hj (fun i => bound _)
lemma absorbFirst (ha : c.StrokeComputes S) (hb : c.ReelComputes A) :
    c.ReelComputes fun i => Reel.absorbFirst (S i) (A i) := by
  refine ⟨hb.1,?_⟩
  intro _ d f t j hf ht hj bound
  have bs := (hb.on hf).atStroke ht bound
  have h := Decides.eq ht (.wc 0)
  have u : d.StrokeComputes (fun k=>if t k=0 then (S (f k)).precompose ((A (f k)).atBeat (t k)) else (A (f k)).atBeat (t k)) :=
    StrokeComputes.ite (A:=fun k=>(S (f k)).precompose ((A (f k)).atBeat (t k)))
      (B:=fun k=>(A (f k)).atBeat (t k)) h
      (((ha.on hf).precompose bs).on (restricted d _)) (bs.on (restricted d _))
  exact u _ d id j ⟨PolyCan.id,Small.self _⟩ hj
end ReelComputes

def PackedComputes (c : Bench m ι) (P : ι → PackedReel) : Prop :=
  c.ReelComputes (fun i => (P i).body) ∧ c.StrokeComputes (fun i => (P i).tail)

namespace PackedComputes
variable {A B : ι → PackedReel}
lemma on (ha : c.PackedComputes A) {f : ν → ι} (hf : d.PolyReads c f) :
    d.PackedComputes fun k => A (f k) := ⟨ha.1.on hf,ha.2.on hf⟩
lemma congr (ha : c.PackedComputes A) (e : ∀ i,A i=B i) : c.PackedComputes B :=
  funext e ▸ ha
lemma unfold (ha : c.PackedComputes A) : c.ReelComputes fun i => (A i).unfold :=
  ha.1.stack ha.2.tick
lemma pure {S : ι → Stroke} (ha : c.StrokeComputes S) (quiet : ∀ i j,(S i).partner j=j) :
    c.PackedComputes fun i => PackedReel.pure (S i) (quiet i) :=
  ⟨ReelComputes.wait (.wc 0),ha⟩
lemma mix {S : ι → Stroke} (ha : c.StrokeComputes S) :
    c.PackedComputes fun i => PackedReel.mix (S i) :=
  ⟨ha.tick,StrokeComputes.idStroke⟩
lemma parallel {p : ι → ℕ} (ha : c.PackedComputes A) (hb : c.PackedComputes B)
    (eq : ∀ i,(A i).body.beats=(B i).body.beats) (hp : c.PolyWord p) :
    c.PackedComputes fun i => PackedReel.parallel (p i) (A i) (B i) :=
  ⟨ha.1.par hb.1 eq hp,ha.2.parallel hb.2 hp⟩
lemma stack (ha : c.PackedComputes A) (hb : c.PackedComputes B) :
    c.PackedComputes fun i => (A i).stack (B i) := by
  have h := Decides.eq hb.1.1 (.wc 0)
  refine ⟨?_,?_⟩
  · exact (ReelComputes.sel h ha.1 (ha.1.stack (ReelComputes.absorbFirst ha.2 hb.1))).congr
      (fun i=>by dsimp only; unfold PackedReel.stack; split_ifs <;> rfl)
  · exact (StrokeComputes.ite (A:=fun i=>(A i).tail.precompose (B i).tail)
      (B:=fun i=>(B i).tail) h ((ha.2.precompose hb.2).on (restricted c _))
      (hb.2.on (restricted c _))).congr (fun i=>by dsimp only; unfold PackedReel.stack; split_ifs <;> rfl)

lemma of_unfold (ha : c.ReelComputes fun i => (A i).unfold)
    (hb : c.PolyWord fun i => (A i).body.beats) : c.PackedComputes A := by
  constructor
  · refine ⟨hb,?_⟩
    intro _ _ _ _ _ hf ht hj bound
    exact (ha.2 _ _ _ _ _ hf ht hj (fun i => by
      change _ < (A _).body.beats+1; exact Nat.lt_succ_of_lt (bound i))).congr
      (fun i=>by simp only [PackedReel.unfold,Reel.stack,if_pos (bound i)])
  · exact (ha.atStroke hb (fun i=>Nat.lt_succ_self _)).congr
      (fun i=>by simp [PackedReel.unfold,Reel.stack,Reel.tick])

lemma scaling {N : ι → ℕ} {F : ι → Line} (hN : c.PolyWord N) (hF : c.LineComputes F) :
    c.PackedComputes fun i => PackedReel.scaling (N i) (F i) :=
  pure (StrokeComputes.of_tick (ReelComputes.scaleReel hN hF)) _
lemma permutation {N : ι → ℕ} {q : ι → ℕ → ℕ} (hN : c.PolyWord N)
    (hq : ∀ (ν : Type U) (d : Bench m ν) (f : ν → ι) (j : ν → ℕ),
      d.PolyReads c f → d.PolyWord j → d.PolyWord fun k => q (f k) (j k)) :
    c.PackedComputes fun i => PackedReel.permutation (N i) (q i) :=
  pure (StrokeComputes.of_tick (ReelComputes.plain hN hq LineComputes.one)) _
lemma scaleZones {U V : ι → Zone} {F G : ι → Line} (hU : c.ZoneWords U) (hV : c.ZoneWords V)
    (hF : c.LineComputes F) (hG : c.LineComputes G) :
    c.PackedComputes fun i => PackedReel.scaleZones (U i) (V i) (F i) (G i) :=
  pure (StrokeComputes.of_tick (ReelComputes.scaleZones hU hV hF hG)) _
lemma mixZones {U V : ι → Zone} (hU : c.ZoneWords U) (hV : c.ZoneWords V) :
    c.PackedComputes fun i => PackedReel.mixZones (U i) (V i) :=
  mix (StrokeComputes.of_tick (ReelComputes.mixZones hU hV))
lemma butterfly {U V : ι → Zone} (hU : c.ZoneWords U) (hV : c.ZoneWords V) (hI : c.HasIConst) :
    c.PackedComputes fun i => PackedReel.butterfly (U i) (V i) :=
  ((scaleZones hU hV LineComputes.one hI).stack (mixZones hU hV)).stack
    (scaleZones hU hV (LineComputes.one.sub hI) (LineComputes.one.add hI))

lemma fft {D : ι → ℕ} {z : ι → ℂ} (hD : c.PolyWord D)
    (h2 : Small c.size fun i=>2^D i) (hz : c.Computes sc z) (hI : c.HasIConst) :
    c.PackedComputes fun i=>PackedReel.fft (D i) (z i) := by
  let X : ι → ℕ → T reelTapeTy := fun i k =>
    RAM.reelTape (2^k) (PackedReel.fft k (z i ^ 2^(D i-k))).unfold
  have step : (c.climbs D reelTapeTy X).Computes reelTapeTy fun e=>X e.i (e.j+1) := by
    have F := PolyReads.climbs c D X
    have hk := climbIndex hD X
    have sm : ∀ {x : During D → ℕ}, (∀ e,x e≤D e.i) →
        Small (c.climbs D reelTapeTy X).size fun e=>2^x e :=
      fun h => (h2.reindex During.i).mono fun e => Nat.pow_le_pow_right two_pos (h e)
    have hp := hk.pow2 (sm fun e=>e.hj.le)
    have P : (c.climbs D reelTapeTy X).PackedComputes fun e=>
        PackedReel.fft e.j ((z e.i ^ 2^(D e.i-(e.j+1)))^2) :=
      (of_unfold (ReelComputes.of_reelTape (PolyMoves.token ..)
        ((hk.add (.wc 1)).congr fun _=>(PackedReel.fft_beats _ _).symm) hp
        (fun _=>(PackedReel.sound_fft _ _).unfold))
        (hk.congr fun _=>(PackedReel.body_beats_fft _ _).symm)).congr fun e=>by
          rw [←pow_mul,←pow_succ,show D e.i-(e.j+1)+1=D e.i-e.j by have := e.hj; omega]
    have w := (LineComputes.pow (pull F hz)).at_
      (((draw F hD).sub (hk.add (.wc 1))).pow2 (sm fun e=>by omega))
    have hI := hI.on F
    have Zi : ZoneWords _ fun e : During D=>lowHalf (2^e.j) := ⟨.wc 0,hp⟩
    have Ze : ZoneWords _ fun e : During D=>highHalf (2^e.j) := ⟨hp,hp⟩
    exact ReelComputes.reelTape
      (((permutation (hp.add hp) (fun _ _ _ _ _ hj=>
        iteN (Decides.lt hj (draw ‹_› hp)) ((WordIn.wc 2).mul hj)
          (((WordIn.wc 2).mul (hj.sub (draw ‹_› hp))).add (.wc 1)))).stack
        (P.parallel P (fun _=>rfl) hp)).stack
        ((scaleZones Zi Ze LineComputes.one (LineComputes.pow w)).stack (butterfly Zi Ze hI))).unfold
      ((hp.add hp).congr fun _=>(two_mul _).symm.trans (pow_succ' _ _).symm)
  apply of_unfold
  · exact ReelComputes.of_reelTape
      ((loop hD X (ReelComputes.reelTape
        (pure StrokeComputes.idStroke (fun _ _=>rfl)).unfold (.wc 1)) step).congr
          fun i=>by simp [X])
      ((hD.add (.wc 1)).congr fun _=>(PackedReel.fft_beats _ _).symm)
      (hD.pow2 h2) (fun _=>(PackedReel.sound_fft _ _).unfold)
  · exact hD.congr fun _=>(PackedReel.body_beats_fft _ _).symm

lemma idle {N : ι → ℕ} (hN : c.PolyWord N) : c.PackedComputes fun i=>PackedReel.idle (N i) :=
  ⟨ReelComputes.wait hN,StrokeComputes.idStroke⟩

lemma atOffset {p : ι → ℕ} (ha : c.PackedComputes A) (hp : c.PolyWord p) :
    c.PackedComputes fun i=>PackedReel.atOffset (p i) (A i) :=
  (idle ha.1.1).parallel ha (fun _=>rfl) hp

lemma ite {P : ι → Prop} [DecidablePred P] (h : c.Decides P)
    (ha : (c.onlyWhere P).PackedComputes fun k=>A k.1)
    (hb : (c.onlyWhere fun k=>¬P k).PackedComputes fun k=>B k.1) :
    c.PackedComputes fun i=>if P i then A i else B i :=
  ⟨(ReelComputes.ite h ha.1 hb.1).congr (fun i=>by dsimp only; split_ifs <;> rfl),
    (StrokeComputes.ite (A:=fun i=>(A i).tail) (B:=fun i=>(B i).tail) h ha.2 hb.2).congr (fun i=>by dsimp only; split_ifs <;> rfl)⟩

lemma sel {P : ι → Prop} [DecidablePred P] (h : c.Decides P)
    (ha : c.PackedComputes A) (hb : c.PackedComputes B) :
    c.PackedComputes fun i=>if P i then A i else B i :=
  ite h (ha.on (restricted c _)) (hb.on (restricted c _))

lemma dualAt {a b : ι → ℕ} (ha : c.PolyWord a) (hb : c.PolyWord b) (hp : c.PackedComputes A) :
    c.PackedComputes fun i=>PackedReel.dualAt (a i) (b i) (A i) :=
  sel (Decides.lt ha hb) ((hp.atOffset ha).parallel hp (fun _=>rfl) hb)
    ((hp.atOffset hb).parallel hp (fun _=>rfl) ha)

lemma threeMix {U V : ι → Zone} {a b e f g h j k : ι → Line}
    (hU : c.ZoneWords U) (hV : c.ZoneWords V) (hI : c.HasIConst)
    (ha : c.LineComputes a) (hb : c.LineComputes b) (he : c.LineComputes e)
    (hf : c.LineComputes f) (hg : c.LineComputes g) (hh : c.LineComputes h)
    (hj : c.LineComputes j) (hk : c.LineComputes k) :
    c.PackedComputes fun i=>PackedReel.threeMix (U i) (V i) (a i) (b i) (e i) (f i) (g i) (h i) (j i) (k i) :=
  have mix := mixZones hU hV
  have mI := LineComputes.one.sub hI
  have Im := hI.sub LineComputes.one
  ((((((scaleZones hU hV ha (hI.mul hb)).stack mix).stack
    (scaleZones hU hV (mI.mul he) (Im.mul hf))).stack mix).stack
    (scaleZones hU hV (mI.mul hg) (Im.mul hh))).stack mix).stack
    (scaleZones hU hV (mI.mul hj) ((LineComputes.one.add hI).mul hk))

lemma addScaled {U V : ι → Zone} {F : ι → Line} (hU : c.ZoneWords U) (hV : c.ZoneWords V)
    (hI : c.HasIConst) (hF : c.LineConj F) :
    c.PackedComputes fun i=>PackedReel.addScaled (U i) (V i) (F i) := by
  have hT : c.LineComputes fun k i=>shearT (F k i) := LineComputes.one.add (hF.1.mul hF.2)
  have hB : c.LineComputes fun k i=>shearB (F k i) := (hI.mul hT).add hF.1
  have negTwo : c.LineComputes fun _ _=>(-2:ℂ) := (LineComputes.rat (-2)).congr fun _ _=>by norm_num
  have negFour : c.LineComputes fun _ _=>(-4:ℂ) := (LineComputes.rat (-4)).congr fun _ _=>by norm_num
  have hG : c.LineComputes fun k i=>shearG (F k i) := negTwo.mul (hB.add (hI.mul hT))
  have hX : c.LineComputes fun k i=>shearX (F k i) := (negFour.mul hB).mul hT
  have hY : c.LineComputes fun k i=>shearY (F k i) := (negTwo.mul (hB.add hT)).mul (hB.sub hT)
  have left := (hX.mul hG).inv fun k i=>mul_ne_zero (shear_factors_ne _).1 (shear_factors_ne _).2.2
  have right := (hY.mul hX).inv fun k i=>mul_ne_zero (shear_factors_ne _).2.1 (shear_factors_ne _).1
  have negP : c.LineComputes fun k i=>-(shearB (F k i)+shearT (F k i)) :=
    ((LineComputes.rat 0).sub (hB.add hT)).congr fun _ _=>by simp
  exact threeMix hU hV hI hG hX negP (hB.sub hT) hB hT left right

lemma cyclicConv {D : ι → ℕ} {z : ι → ℂ} {U V : ι → Zone} {F : ι → Line}
    (hR : c.RootData D z) (hI : c.HasIConst) (hU : c.ZoneWords U) (hV : c.ZoneWords V)
    (hH : c.LineConj F) : c.PackedComputes fun i=>PackedReel.cyclicConv (D i) (z i) (U i) (V i) (F i) :=
  have p := fft hR.1 hR.2.1.2 hR.2.2.1 hI
  have b : c.PackedComputes fun i=>PackedReel.inverseFft (D i) (z i) :=
    (fft hR.1 hR.2.1.2 (hR.2.2.1.inv hR.2.2.2.2) hI).stack
      (scaling hR.2.1 (LineComputes.const ((Computes.cast hR.2.1).inv fun _=>Nat.cast_ne_zero.2 (by positivity))))
  ((dualAt hU.1 hV.1 p).stack
    (addScaled hV hU hI (LineConj.freq hR.2.1 hR.2.2.1 hR.2.2.2.1 hH))).stack
    (dualAt hU.1 hV.1 b)


end PackedComputes

end

end Bench
end
end PowerSaving.RAM
namespace PowerSaving.AxisTensor
open ReelKit PowBlock PairBlocks Binary Finset Matrix
noncomputable section
def blockKernel (f g : PowBlock) : ℂ := if f.start=g.start then blockRippleMat f.height f.seat g.seat else 0
def permLine (n : ℕ) (f : ℕ → PowBlock) (x : Line) : Line := fun j => x (seek n (fun i => (f i).addr) j)
def lineFrom (n : ℕ) (f : ℕ → PowBlock) (x : Line) (s : ℕ) : Line := fun j => permLine n f x (s+j)
def blockAtRipple (n : ℕ) (f : ℕ → PowBlock) (x : Line) (j : ℕ) : Line :=
  blockRipple (blockAt n f j).height (lineFrom n f x j)
lemma leafC_hem {n : ℕ} {u : Stroke} (h : u.Sound n) {a k : ℕ} (ha : a<n) (hk : k<n) :
    leafC u a k = blockKernel (block u a) (block u k) := by
  have q : ∀ i, pairSeat u i < 2 := fun i => by unfold pairSeat; split_ifs <;> omega
  have p1 : ∀ s s', s < 2 → s' < 2 → blockRippleMat 1 s s' = if s = s' then ca else cb := fun s s' hs hs' => by
    simp [blockRippleMat, rippleEntry, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hs']
  unfold blockKernel
  by_cases g : pairLead u a = pairLead u k
  · rw [if_pos (by simp only [block, g] : _ = _)]
    simp only [block, up, leafC, idxOne]
    obtain e|e := pairLead_class h g <;> subst e
    · by_cases e : u.partner k = k <;> simp [e, eq_comm (a := k), p1 _ _ (q _) (q _)]; rfl
    · have := h.pair a; by_cases e : u.partner a = a
      · simp [e]; rfl
      · simp [e, eq_comm (a := a), p1 _ _ (q _) (q _)]; exact fun x => (pairSeat_partner_ne h e x.symm).elim
  · rw [if_neg fun e => g (pairLead_of_start h ha hk e)]
    have : k ≠ a ∧ k ≠ u.partner a := ⟨fun e => g (e ▸ rfl), fun e => g (e ▸ pairLead_partner h).symm⟩
    simp [leafC, idxOne, this]
lemma blockKernel_blockMul {R n i j : ℕ} {s s' t t' : PowBlock} (ha : s.Mark n i) (ha' : s'.Mark n i)
    (hs : s.fits s') (hg : t.Mark R j) (hg' : t'.Mark R j) (ht : t.fits t') :
    blockKernel (blockMul R s t) (blockMul R s' t') = blockKernel s s' * blockKernel t t' := by
  have sm : ∀ {a b : PowBlock}, a.fits b → 0 < a.width → 0 < b.width → a.start = b.start → a.same b :=
    fun f p q e => by rcases f with f|f|f; exact f; all_goals (unfold blockEnd at f; omega)
  have p := Nat.mul_pos ha.positive hg.positive; have p' := Nat.mul_pos ha'.positive hg'.positive
  unfold blockKernel
  by_cases H : (blockMul R s t).start = (blockMul R s' t').start
  · obtain ⟨⟨a1, -, a3⟩, ⟨b1, b2, b3⟩⟩ := blockMul_unique R j hg hg' ha ha' hs ht
      (by unfold blockEnd; simp only [blockMul] at *; omega) (by unfold blockEnd; simp only [blockMul] at *; omega)
    rw [if_pos H, if_pos a1, if_pos b1]; simp only [blockMul]
    rw [← b2, hg.size, blockRippleMat_mul _ _ _ _ _ _ (hg.size ▸ hg.place) (b3 ▸ hg'.size ▸ hg'.place)]
  · rw [if_neg H]; split_ifs with a b <;> simp
    refine (H ?_).elim; exact (by simp only [blockMul]; rw [a, b, (sm hs ha.positive ha'.positive a).2.1])
lemma axisKron_leafC (r : Axes) (u : ℕ → Stroke) (l : ℕ) (h : Splits r l) (g : ∀ i<l, (u i).Sound (r i))
    (i : ℕ) (hi : i<extent r l) (k : ℕ) (hk : k<extent r l) :
    axisKron r (fun t => leafC (u t)) l i k = blockKernel (strokeBlocks r u l i) (strokeBlocks r u l k) := by
  induction l generalizing i k with
  | zero => simp [axisKron, strokeBlocks, blockKernel]; rfl
  | succ l ih =>
    have c := h.cut l.le_succ; have g' := fun i (hi : i < l) => g i (by omega)
    have Q := strokeBlocks_cover r l u c g'; have W := pairBlocks_cover (g l l.lt_succ_self)
    have := h.div_lt hi; have := h.div_lt hk; have := h.mod_lt i; have := h.mod_lt k
    show axisKron r _ l (i / r l) (k / r l) * leafC (u l) (i % r l) (k % r l) = blockKernel (blockMul _ _ _) (blockMul _ _ _)
    rw [ih c g' _ ‹_› _ ‹_›, leafC_hem (g l l.lt_succ_self) ‹_› ‹_›,
      blockKernel_blockMul (Q.mark _ ‹_›) (Q.mark _ ‹_›) (Q.seam _ ‹_› _ ‹_›) (W.mark _ ‹_›) (W.mark _ ‹_›) (W.seam _ ‹_› _ ‹_›)]
lemma idxApply_eq_blockAtRipple (r : Axes) (l : ℕ) (u : ℕ→Stroke)
    (h : Splits r l) (g : ∀ i<l, (u i).Sound (r i)) (x : Line)
    (i : ℕ) (hi : i<extent r l) :
    let f := strokeBlocks r u l
    idxApply (extent r l) (axisKron r (fun i => leafC (u i)) l) x i =
      blockAtRipple (extent r l) f x (f i).start (f i).seat := by
  intro f
  have Q : PowBlockCover _ l f := strokeBlocks_cover r l u h g
  have M := Q.mark i hi; have P := M.positive
  set N := extent r l; set S := (f i).start
  have A := Q.blockAt_align hi le_rfl (show S < (f i).blockEnd by unfold blockEnd; omega)
  have e1 : ∀ k ∈ range N, axisKron r (fun i => leafC (u i)) l i k * x k =
      (fun a => blockKernel (f i) (blockAt N f a) * x (seek N (fun i => (f i).addr) a)) (f k).addr := fun k hk => by
    simp only [blockAt, Q.reloc.seeks_at (mem_range.1 hk), axisKron_leafC r u l h g i hi k (mem_range.1 hk)]; rfl
  have e2 : ∀ a ∈ range N, a ∉ Ico S (S+(f i).width) → blockKernel (f i) (blockAt N f a) * x (seek N (fun i => (f i).addr) a) = 0 :=
    fun a ha hn => by
    have := Q.blockAt_addr (mem_range.1 ha); have := (Q.blockAt_mark (mem_range.1 ha)).place
    rw [blockKernel, if_neg, zero_mul]; intro e
    have := Q.matches_of_eq hi (Q.reloc.seeks (mem_range.1 ha)).1 e
    simp only [mem_Ico, same, blockAt, addr] at *; omega
  simp only [idxApply, blockAtRipple, blockRipple, lineFrom, permLine]
  rw [sum_congr rfl e1, Q.reloc.sum (fun a => blockKernel (f i) (blockAt N f a) * x (seek N (fun i => (f i).addr) a)), ← sum_subset (fun a ha => mem_range.2 (by
    have := M.endsBy; unfold blockEnd at this; simp at ha; omega)) e2, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
    A.1.2.2, M.size]
  refine sum_congr rfl fun m hm => ?_
  have B := Q.blockAt_align hi (Nat.le_add_right S m) (by unfold blockEnd; simp at hm; rw [M.size]; omega)
  rw [blockKernel, if_pos B.1.1.symm, B.2, Nat.add_sub_cancel_left]
def headWidth (n : ℕ) (f : ℕ→PowBlock) (j : ℕ) :=
  if (blockAt n f j).seat=0 then (blockAt n f j).width else 0
theorem headWidth_fiber_card (n l : ℕ) (f : ℕ → PowBlock)
    (h : PowBlockCover n l f) (j : ℕ) (hj : j ∈ range n) :
    headWidth n f j = ((range n).filter fun a => (blockAt n f a).start = j).card := by
  have st : ∀ a < n, (blockAt n f a).start < n ∧ (blockAt n f (blockAt n f a).start).seat = 0 := fun a ha => by
    have M := h.blockAt_mark ha; have := M.positive; have := M.endsBy; unfold blockEnd at this
    have A := h.blockAt_align (h.reloc.seeks ha).1 le_rfl (show (blockAt n f a).start < (blockAt n f a).blockEnd by unfold blockEnd; omega)
    exact ⟨by omega, A.2.trans (Nat.sub_self _)⟩
  rw [mem_range] at hj
  have M := h.blockAt_mark hj; have := h.blockAt_addr hj; have := M.place; have := M.endsBy; unfold blockEnd addr at *
  unfold headWidth; split_ifs with e
  · rw [show (blockAt n f j).width = (Ico j (j + (blockAt n f j).width)).card by simp]; congr 1; ext a
    simp only [mem_filter, mem_range, mem_Ico]; constructor
    · rintro ⟨h1, h2⟩
      have B := h.blockAt_align (h.reloc.seeks hj).1 (j := a) (by change (blockAt n f j).start ≤ a; omega)
        (by change a < (blockAt n f j).start + (blockAt n f j).width; omega)
      change (blockAt n f a).same (blockAt n f j) ∧ _ at B; unfold same at B; omega
    · rintro ⟨ha, e'⟩
      have B := h.matches_of_eq (h.reloc.seeks hj).1 (h.reloc.seeks ha).1 (by change (blockAt n f j).start = (blockAt n f a).start; omega)
      change (blockAt n f j).same (blockAt n f a) at B; unfold same at B
      have := h.blockAt_addr ha; have := (h.blockAt_mark ha).place; unfold addr at *; omega
  · symm; rw [card_eq_zero, filter_eq_empty_iff]; intro a ha e'
    exact e (e' ▸ (st a (mem_range.1 ha)).2)
theorem headWeight_sum (n l : ℕ) (f : ℕ → PowBlock)
    (h : PowBlockCover n l f) (w : ℕ → ℕ) :
    (∑ j ∈ range n, headWidth n f j * w (blockAt n f j).height) =
      ∑ a ∈ range n, w (f a).height := by
  have hs : ∀ a ∈ range n, (blockAt n f a).start ∈ range n := by
    intro a ha
    have M := h.blockAt_mark (mem_range.mp ha)
    exact mem_range.mpr (M.starts.trans_le M.endsBy)
  calc
    _ = ∑ j ∈ range n, ∑ a ∈ (range n).filter
        (fun a => (blockAt n f a).start = j), w (blockAt n f a).height := by
      refine sum_congr rfl fun j hj => ?_
      calc
        _ = ∑ _a ∈ (range n).filter (fun a => (blockAt n f a).start=j),
            w (blockAt n f j).height := by
          rw [headWidth_fiber_card n l f h j hj]
          simp only [sum_const,smul_eq_mul]
        _ = _ := by
          refine sum_congr rfl fun a ha => ?_
          have ha0 := mem_range.mp (mem_filter.mp ha).1
          have he := (mem_filter.mp ha).2
          have hh := h.blockAt_align (h.reloc.seeks ha0).1 (j:=j)
            (show (blockAt n f a).start ≤ j from he.le)
            (show j < (blockAt n f a).blockEnd by
              rw [←he]; exact (h.blockAt_mark ha0).starts)
          exact congrArg w hh.1.2.2
    _ = ∑ a ∈ range n, w (blockAt n f a).height :=
      Finset.sum_fiberwise_of_maps_to hs _
    _ = ∑ a ∈ range n, w (blockAt n f ((f a).addr)).height :=
      (h.reloc.sum (fun a => w (blockAt n f a).height)).symm
    _ = _ := by
      refine sum_congr rfl fun a ha => ?_
      have M := h.mark a (mem_range.mp ha)
      have hh := h.blockAt_align (mem_range.mp ha)
        (j:=(f a).addr) (by unfold addr; omega)
        (by unfold addr blockEnd; have := M.place; omega)
      exact congrArg w hh.1.2.2
lemma headWidth_sum (n l : ℕ) (f : ℕ → PowBlock) (h : PowBlockCover n l f) :
    ∑ j ∈ range n, headWidth n f j = n := by
  simpa using headWeight_sum n l f h (fun _ => 1)
end
end PowerSaving.AxisTensor
namespace PowerSaving.RAM.Bench
open Ty AxisTensor PowBlock ReelKit PairBlocks
universe U V
variable {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {q : Bench m κ}
  {l : ι→ℕ} {r : ι→Axes} {u : ι→ℕ→Stroke} {n : ι→ℕ} {Y : ι→PowBlock}
structure StrokeBlocks (b : Bench m ι) (n : ι→ℕ) (s : ι→Stroke) : Prop where
  good : ∀ i, (s i).Sound (n i)
  tree : b.Moves (fun _ => 0) strokeBlocksTy fun i => strokeBlocksT (n i) (s i)
structure AxisStroke (b : Bench m ι) (l : ι→ℕ) (r : ι→Axes) (u : ι→ℕ→Stroke) : Prop where
  axisCtx : b.AxisCtx l r
  leaf : (b.scan l).StrokeBlocks (fun i => r i.i i.j) (fun i => u i.i i.j)
lemma AxisStroke.good (h : b.AxisStroke l r u) (i : ι) (j : ℕ) (hj : j<l i) : (u i j).Sound (r i j) := h.2.1 ⟨i, j, hj⟩
lemma AxisStroke.transfer {l : κ→ℕ} {r : κ→Axes} {u : κ→ℕ→Stroke} (h : q.AxisStroke l r u) {f}
    (g : b.FreeReads q f) :
    b.AxisStroke (fun i => l (f i)) (fun i => r (f i)) (fun i => u (f i)) :=
  ⟨h.1.transfer g, fun d => h.2.1 ⟨f d.i, d.j, d.hj⟩, h.2.2.transfer (AxisCtx.scanInstant g)⟩
structure BlockFields (b : Bench m ι) (Y : ι→PowBlock) : Prop where
  starts : b.FreeWord fun i => (Y i).start
  widths : b.FreeWord fun i => (Y i).width
  tall : b.FreeWord fun i => (Y i).height
  seat : b.FreeWord fun i => (Y i).seat
lemma BlockFields.blockCell_moves (h : b.BlockFields Y) : b.Moves (fun _ => 0) blockCellTy fun i => blockCell (Y i) := h.1.toMoves.pair (h.2.toMoves.pair (h.3.toMoves.pair h.4.toMoves))
lemma BlockFields.addr (h : b.BlockFields Y) : b.FreeWord fun i => (Y i).addr := h.1.add h.4
lemma BlockFields.of_blockCell {l : ι→ℕ} (h : Small b.size n) (hh : ∀ i,(Y i).Mark (n i) (l i))
    (hg : b.Moves (fun _ => 0) blockCellTy fun i => blockCell (Y i)) : b.BlockFields Y :=
  have M := fun i => hh i; have T := fun i => (Y i).height.lt_two_pow_self
  ⟨⟨hg.fst.toPoly _, h.mono fun i => by have := (M i).1; unfold blockEnd at this; omega⟩,
   ⟨hg.snd.fst.toPoly _, h.mono fun i => by have := (M i).1; unfold blockEnd at this; omega⟩,
   ⟨hg.snd.snd.fst.toPoly _, h.mono fun i => by have := (M i).1; have := (M i).2; have := T i; unfold blockEnd at *; omega⟩,
   ⟨hg.snd.snd.snd.toPoly _, h.mono fun i => by have := (M i).1; have := (M i).4; unfold blockEnd at *; omega⟩⟩
lemma survey_lt {r : Axes} {u : ℕ → Stroke} {L : ℕ} (h : Splits r L)
    (g : ∀ i<L, (u i).Sound (r i)) (j : ℕ) (hj : j ≤ L) (k : ℕ) (hk : k<extent r j) :
    (survey r u j k).1 < extent r j := by
  induction j generalizing k with
  | zero => show 0 < 1; omega
  | succ j ih =>
    have c := h.cut hj
    exact c.join_lt (ih (by omega) _ (c.div_lt hk)) ((g j hj).bdix _ (c.mod_lt k))
lemma axisKron_leafM (r : Axes) (u : ℕ → Stroke) {L : ℕ} (h : Splits r L) (g : ∀ i<L, (u i).Sound (r i))
    (j : ℕ) (hj : j ≤ L) (i : ℕ) (hi : i<extent r j) (k : ℕ) (hk : k<extent r j) :
    axisKron r (fun t => leafM (u t)) j i k =
      if k = (survey r u j i).1 then (survey r u j i).2 else 0 := by
  induction j generalizing i k with
  | zero => simp_all [extent, axisKron, survey, climb]
  | succ j ih =>
    have c := h.cut hj
    have hx := (g j hj).bdix _ (c.mod_lt i); have hr : 0 < r j := by omega
    show axisKron r _ j (i/r j) (k/r j) * leafM (u j) (i%r j) (k%r j) = if k = (survey r u j (i/r j)).1*r j+_ then (survey r u j (i/r j)).2*_ else 0
    rw [ih (by omega) _ (c.div_lt hi) _ (c.div_lt hk), leafM]
    by_cases e : k = (survey r u j (i/r j)).1*r j + (u j).ix (i%r j)
    · have e1 : k/r j = (survey r u j (i/r j)).1 := by rw [e, Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hx, zero_add]
      have e2 : k%r j = (u j).ix (i%r j) := by rw [e, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
      rw [if_pos e, e1, e2]; simp
    · have := Nat.div_add_mod k (r j)
      rw [if_neg e]; split_ifs with a b
      · exact absurd (by rw [← this, a, b, Nat.mul_comm]) e
      all_goals simp only [mul_zero, zero_mul]
lemma idxApply_leafM (r : Axes) (u : ℕ → Stroke) {L : ℕ} (h : Splits r L) (g : ∀ i<L, (u i).Sound (r i))
    (x : Line) (k : ℕ) (hk : k<extent r L) :
    idxApply (extent r L) (axisKron r (fun t => leafM (u t)) L) x k =
      (survey r u L k).2 * x (survey r u L k).1 := by
  rw [idxApply, Finset.sum_eq_single (survey r u L k).1 (fun b hb e => by rw [axisKron_leafM r u h g L le_rfl k hk b (Finset.mem_range.1 hb), if_neg e, zero_mul])
    (fun e => (e (Finset.mem_range.2 (survey_lt h g L le_rfl k hk))).elim), axisKron_leafM r u h g L le_rfl k hk _ (survey_lt h g L le_rfl k hk), if_pos rfl]
lemma AxisStroke.climbing (h : b.AxisStroke l r u) {s : Ty} (S : ι → ℕ → ℕ → T s)
    (hS : b.Moves (fun _ => 0) s fun i => S i 0 0)
    (step : (AxisCtx.stepBench b l r s S).Moves (fun _ => 0) strokeBlockCellTy
        (fun d => strokeBlockCell (u d.i.i d.i.j) (AxisStep.stepLow d)) →
      (AxisCtx.stepBench b l r s S).Moves (fun _ => 0) s fun d => S d.i.i (d.i.j+1) d.j) :
    b.Moves (fun i => extent (r i) (l i)) (a s) fun i =>
      Tape.tab (extent (r i) (l i)) (S i (l i)) :=
  h.1.climbAxes S hS (step (((h.2.2.transfer (AxisCtx.stepBench_reads ..)).pick _ (AxisCtx.stepBench_words h.1 S).2.1.toMoves h.1.lower)))
theorem AxisStroke.survey_moves (h : b.AxisStroke l r u) :
    b.Moves (fun i => extent (r i) (l i)) (a surveyCellTy) fun i =>
      Tape.tab (extent (r i) (l i)) (survey (r i) (u i) (l i)) :=
  h.climbing (s := surveyCellTy) (fun i k j => survey (r i) (u i) k j) ((Can.wc 0).pair Can.one) fun hb =>
    have R := AxisCtx.stepBench_words (s := surveyCellTy) h.1 (fun i k j => survey (r i) (u i) k j)
    have Nr := h.1.4.transfer (AxisCtx.stepBench_reads ..)
    have N1 : (AxisCtx.stepBench b l r surveyCellTy _).FreeWord fun d => (survey (r d.i.i) (u d.i.i) d.i.j (AxisStep.stepHigh d)).1 :=
      ⟨R.2.2.fst.toPoly _, (h.1.3.reindex fun d : AxisStep l r => d.i.i).mono fun d => (survey_lt (h.1.2 _) (fun i hi => h.good _ i hi)
        d.i.j d.i.hj.le _ (h.1.smaller d) |>.trans_le ((h.1.2 _).extent_le d.i.hj.le)).le⟩
    ((N1.mul Nr).add ⟨hb.fst.fst.toPoly _, Nr.2.mono fun d => ((h.good _ _ d.i.hj).bdix _ (h.1.lower d)).le⟩).toMoves.pair (R.2.2.snd.mul hb.fst.snd)
theorem AxisStroke.blocks_moves (h : b.AxisStroke l r u) :
    b.Moves (fun i => extent (r i) (l i)) (a blockCellTy) fun i =>
      Tape.tab (extent (r i) (l i)) fun j => blockCell (strokeBlocks (r i) (u i) (l i) j) :=
  h.climbing (s := blockCellTy) (fun i k j => blockCell (strokeBlocks (r i) (u i) k j)) ((Can.wc 0).pair ((Can.wc 1).pair ((Can.wc 0).pair (Can.wc 0)))) fun hb =>
    have R := AxisCtx.stepBench_words (s := blockCellTy) h.1 (fun i k j => blockCell (strokeBlocks (r i) (u i) k j))
    have Nr := h.1.4.transfer (AxisCtx.stepBench_reads ..)
    have Ks := BlockFields.of_blockCell (l := fun d : AxisStep l r => d.i.j) (h.1.extent_small.reindex During.i) (fun d => (strokeBlocks_cover (r d.i.i) d.i.j (u d.i.i) ((h.1.2 _).cut d.i.hj.le)
      fun i hi => h.good _ i (by have := d.i.hj; omega)).mark _ (h.1.smaller d)) R.2.2
    have Kt := BlockFields.of_blockCell (l := fun _ => 1) Nr.2 (fun d => PairBlocks.marked (h.good _ _ d.i.hj) (h.1.lower d)) hb.snd
    BlockFields.blockCell_moves (b := AxisCtx.stepBench b l r blockCellTy fun i k j => blockCell (strokeBlocks (r i) (u i) k j)) (Y := fun d => blockMul (r d.i.i d.i.j) (strokeBlocks (r d.i.i) (u d.i.i) d.i.j (AxisStep.stepHigh d)) (block (u d.i.i d.i.j) (AxisStep.stepLow d)))
      ⟨(Ks.1.mul Nr).add (Ks.2.mul Kt.1), Ks.2.mul Kt.2, Ks.3.add Kt.3, (Ks.4.mul Kt.2).add Kt.4⟩

end PowerSaving.RAM.Bench
end OAI
end


section

namespace OAI.PowerSaving

namespace RAM
open Ty Finset AxisTensor PowBlock Binary ReelKit
noncomputable section

universe U V

def blockFee (rate : ℕ → ℕ) (n : ℕ) (f : ℕ → PowBlock) : ℕ :=
  ∑ j ∈ range n, headWidth n f j * rate (blockAt n f j).height
theorem blockFee_ge {rate : ℕ → ℕ} (hpos : ∀ k, 0 < rate k) {n l : ℕ} {f : ℕ → PowBlock}
    (h : PowBlockCover n l f) : n ≤ blockFee rate n f := by
  calc
    n = ∑ j ∈ range n, headWidth n f j := (headWidth_sum n l f h).symm
    _ ≤ blockFee rate n f := Finset.sum_le_sum fun j _ => Nat.le_mul_of_pos_right _ (hpos _)
theorem blockFee_le {rate : ℕ → ℕ} (hmono : Monotone rate) {n l : ℕ} {f : ℕ → PowBlock}
    (h : PowBlockCover n l f) : blockFee rate n f ≤ n * rate l := by
  calc
    _ ≤ ∑ j ∈ range n, headWidth n f j * rate l :=
      Finset.sum_le_sum fun j hj => Nat.mul_le_mul_left _
        (hmono (h.blockAt_mark (Finset.mem_range.mp hj)).tall)
    _ = _ := by rw [← sum_mul, headWidth_sum n l f h]
def axisFee (rate : ℕ → ℕ) (r : Axes) (l : ℕ) (p : ℕ → Reel) (t : ℕ) :=
  blockFee rate (extent r l) (strokeBlocks r (fun j => (p j).atBeat t) l)
def scheduleFee (rate : ℕ → ℕ) (r : Axes) (l d : ℕ) (p : ℕ → Reel) :=
  ∑ t ∈ range d, axisFee rate r l p t
theorem scheduleFee_le {rate : ℕ → ℕ} (hmono : Monotone rate) {r : Axes} {l d : ℕ} {u : ℕ → Reel}
    (hr : Splits r l) (hs : ∀ j, j<l → (u j).Sound (r j)) (he : ∀ j, j<l → (u j).beats=d) :
    scheduleFee rate r l d u ≤ d*(extent r l * rate l) := by
  calc
    _ ≤ ∑ _t ∈ range d, extent r l * rate l :=
      sum_le_sum fun t ht => blockFee_le hmono (strokeBlocks_cover _ _ _ hr
        (fun j hj => hs j hj t (by rw [he j hj]; exact mem_range.mp ht)))
    _ = _ := by simp
def headRun (n : ℕ) (f : ℕ → PowBlock) (x : Line) (a : ℕ) : Tape ℂ :=
  if (blockAt n f a).seat = 0 then Tape.tab (blockAt n f a).width (blockAtRipple n f x a) else Tape.tab 0 fun _ => 0

namespace Bench
variable {cl : Paint} {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {rt : ι → ℕ → ℕ}



lemma BlockFields.transfer {q : Bench m κ} {Y : κ → PowBlock} (h : q.BlockFields Y) {g : ι → κ}
    (hg : b.FreeReads q g) : b.BlockFields fun i => Y (g i) :=
  ⟨h.1.transfer hg, h.2.transfer hg, h.3.transfer hg, h.4.transfer hg⟩

lemma blockFields_of_tape {t : Ty} {n l j : ι → ℕ} {g : ι → ℕ → PowBlock} {e : ι → ℕ → T t} (pr : T t → T blockCellTy)
    (hpr : ∀ i a, pr (e i a) = blockCell (g i a)) (hs : Small b.size n) (hm : ∀ i, (g i (j i)).Mark (n i) (l i))
    (he : b.Moves (fun _ => 0) (a t) fun i => Tape.tab (n i) (e i)) (hj : b.FreeWord j) (hl : ∀ i, j i < n i)
    (hp : ∀ {v : ι → T t}, b.Moves (fun _ => 0) t v → b.Moves (fun _ => 0) blockCellTy fun i => pr (v i)) :
    b.BlockFields fun i => g i (j i) :=
  BlockFields.of_blockCell hs hm ((hp (Can.pick e he hj.toMoves hl)).congr fun i => hpr _ _)

theorem cover_ripple_from_reads_with (hE : b.RateTableEngine rt) {n l : ι → ℕ} {f : ι → ℕ → PowBlock} {x : ι → Line}
    (hn : b.FreeWord n) (hf : ∀ i, PowBlockCover (n i) (l i) (f i))
    (hc : b.Moves (fun _ => 0) (a blockCellTy) fun i => Tape.tab (n i) fun j => blockCell (f i j))
    (read : (b.scan n).Moves (fun _ => 0) (c cl) fun d => x d.i d.j) (hI : b.HasI) :
    b.Tables (fun i => blockFee (rt i) (n i) (f i)) cl n fun i j =>
      blockAtRipple (n i) (f i) (x i) (f i j).start (f i j).seat := by
  have dom : Dom (fun i => blockFee (rt i) (n i) (f i)) n :=
    Dom.of_le fun i => blockFee_ge (hE.1 i) (hf i)
  let P : ι → T (a (p blockCellTy (c cl))) := fun i =>
    Tape.tab (n i) fun e => (blockCell (blockAt (n i) (f i) e), permLine (n i) (f i) (x i) e)
  have hP : b.Moves n _ P := by
    have S := FreeReads.scan b n
    have fj := blockFields_of_tape id (fun _ _ => rfl) (hn.transfer S).small (fun d => (hf d.i).mark _ d.hj)
      (hc.transfer S) (scanIndex hn) During.hj id
    exact (scatterNow hn (fun i j => ((f i j).addr, blockCell (f i j), x i j)) (fj.addr.toMoves.pair
      (fj.blockCell_moves.pair read))).congr
      fun i => (hf i).reloc.sow (fun j => (blockCell (f i j), x i j)) _
  refine Can.bind (hP.weaken dom) ?_
  have E := FreeReads.extend b (t := a (p blockCellTy (c cl))) P
  let B1 := b.extend (a (p blockCellTy (c cl))) P
  have hn1 : B1.FreeWord n := hn.transfer E
  let R : ι → T (a (a (c cl))) := fun i => Tape.tab (n i) (headRun (n i) (f i) (x i))
  have hR : B1.Moves (fun i => blockFee (rt i) (n i) (f i)) _ R := by
    have S := FreeReads.scan B1 n
    have pa := fun (d : During n) => (hf d.i).blockAt_mark d.hj
    have fa := blockFields_of_tape (b := B1.scan n) Prod.fst (fun _ _ => rfl) (hn1.transfer S).small pa
      ((newestMoves (W := fun _ => 0) b P).transfer S) (scanIndex hn1) During.hj fun h => h.fst
    refine (arrayM hn1 _ (u := fun i e => headWidth (n i) (f i) e * rt i (blockAt (n i) (f i) e).height)
      (Can.testz fa.seat.toMoves.anyCost ?_ ?_)).weaken ⟨3, fun i => ?_⟩
    · let Z := (B1.scan n).along (Subtype.val (p := fun d : During n => (blockAt (n d.i) (f d.i) d.j).seat = 0))
      have A : Z.FreeReads (B1.scan n) Subtype.val := FreeReads.along _ _
      have fz := fa.transfer A
      have fit : ∀ d : {d : During n // (blockAt (n d.i) (f d.i) d.j).seat = 0},
          d.1.j + (blockAt (n d.1.i) (f d.1.i) d.1.j).width ≤ n d.1.i := fun d => by
        have h1 := (pa d.1).endsBy; have h2 := (hf d.1.i).blockAt_addr d.1.hj; have h3 := d.2
        unfold blockEnd at h1; unfold addr at h2; omega
      let wd : {d : During n // (blockAt (n d.i) (f d.i) d.j).seat = 0} → ℕ :=
        fun d => (blockAt (n d.1.i) (f d.1.i) d.1.j).width
      have S' := FreeReads.scan Z wd
      have hj := (((scanIndex hn1).transfer A).transfer S').add (scanIndex fz.widths)
      have rd := Can.pick (t := p blockCellTy (c cl)) (n := fun e : During wd => n e.i.1.i) (fun (e : During wd) a => (blockCell (blockAt (n e.i.1.i) (f e.i.1.i) a), permLine (n e.i.1.i) (f e.i.1.i) (x e.i.1.i) a))
        ((newestMoves (W := fun _ => 0) b P).transfer ((S'.next A).next S)) (k := fun e : During wd => e.i.1.j + e.j) hj.toMoves fun e => by have := fit e.i; have := e.hj; simp only [wd] at *; omega
      have rd' : (Z.scan wd).Moves (fun _ => 0) (c cl) fun e => lineFrom (n e.i.1.i) (f e.i.1.i) (x e.i.1.i) e.i.1.j e.j :=
        rd.snd
      have sl : Z.Moves wd (a (c cl)) fun d => Tape.tab (wd d) (lineFrom (n d.1.i) (f d.1.i) (x d.1.i) d.1.j) :=
        arrayNow (fz.widths : Z.FreeWord wd) _ rd'
      have run := RateTableEngine.run (hE.transfer ((A.next S).next E)) (fun d => (pa d.1).size) (fun _ => le_rfl) fz.widths fz.tall
        (((hI.transfer E).transfer S).transfer A) sl
      refine (run.congr fun d => ?_).weaken (Dom.of_le fun d => ?_)
      · simp only [headRun, d.2, ↓reduceIte]; rfl
      · simp only [headWidth, d.2, ↓reduceIte]; exact le_rfl
    · let M := (B1.scan n).along (Subtype.val (p := fun d : During n => (blockAt (n d.i) (f d.i) d.j).seat ≠ 0))
      exact ((arrayNow (b := M) (t := c cl) (WordIn.wc 0) (fun _ _ => (0 : ℂ)) Can.zero).weaken (Dom.const _ 0)).congr
        fun (d : {d : During n // (blockAt (n d.i) (f d.i) d.j).seat ≠ 0}) => by simp only [headRun, d.2, ↓reduceIte]
    · change n i + blockFee (rt i) (n i) (f i) + 1 ≤
        3 * (blockFee (rt i) (n i) (f i) + 1)
      have hb := blockFee_ge (hE.1 i) (hf i)
      omega
  refine Can.bind hR ?_
  have E2 := FreeReads.extend B1 (t := a (a (c cl))) R
  have hn2 : (B1.extend _ R).FreeWord n := hn1.transfer E2
  have S := FreeReads.scan (B1.extend _ R) n
  have fb := blockFields_of_tape id (fun _ _ => rfl) (hn2.transfer S).small (fun d => (hf d.i).mark _ d.hj)
    (((hc.transfer E).transfer E2).transfer S) (scanIndex hn2) During.hj id
  have row := Can.pick (t := a (c cl)) (n := fun d : During n => n d.i) (fun d e => headRun (n d.i) (f d.i) (x d.i) e) ((newestMoves (W := fun _ => 0) B1 R).transfer S) fb.starts.toMoves
    fun d => ((hf d.i).mark _ d.hj).starts.trans_le ((hf d.i).mark _ d.hj).endsBy
  have row' : ((B1.extend _ R).scan n).Moves (fun _ => 0) (a (c cl)) fun d =>
      Tape.tab (f d.i d.j).width (blockAtRipple (n d.i) (f d.i) (x d.i) (f d.i d.j).start) := row.congr fun d => by
      have M := (hf d.i).blockAt_align d.hj le_rfl ((hf d.i).mark _ d.hj).starts
      simp only [headRun, M.2, Nat.sub_self, ↓reduceIte, M.1.2.1]
  have hs : ((B1.extend _ R).scan n).Moves (fun _ => 0) (c cl) fun d =>
      blockAtRipple (n d.i) (f d.i) (x d.i) (f d.i d.j).start (f d.i d.j).seat :=
    (Can.pick (t := c cl) (n := fun d : During n => (f d.i d.j).width)
      (fun d e => blockAtRipple (n d.i) (f d.i) (x d.i) (f d.i d.j).start e) row' fb.seat.toMoves
      fun d => ((hf d.i).mark _ d.hj).place)
  exact (arrayNow hn2 _ hs).weaken dom


variable {l d : ι → ℕ} {r : ι → Axes} {x : ι → Line}
theorem AxisStroke.step_moves_weighted_with (hE : b.RateTableEngine rt) {u : ι → ℕ → Stroke} (h : b.AxisStroke l r u)
    (hI : b.HasI) (hx : b.Tables (fun _ => 0) cl (fun i => extent (r i) (l i)) x) :
    let N := fun i => extent (r i) (l i)
    b.Tables (fun i => blockFee (rt i) (N i) (strokeBlocks (r i) (u i) (l i))) cl N fun i =>
      idxApply (N i) (AxisTensor.axisKron (r i) (fun j => leafC (u i j)) (l i))
        (idxApply (N i) (AxisTensor.axisKron (r i) (fun j => leafM (u i j)) (l i)) (x i)) := by
  intro N
  have dom : Dom (fun i => blockFee (rt i) (N i) (strokeBlocks (r i) (u i) (l i))) N :=
    Dom.of_le fun i => blockFee_ge (hE.1 i) (strokeBlocks_cover _ _ _ (h.axisCtx.good i) (h.good i))
  let V : ι → T (a surveyCellTy) := fun i => Tape.tab (N i) (survey (r i) (u i) (l i))
  refine Can.bind (h.survey_moves.weaken dom) ?_
  have E := FreeReads.extend b (t := a surveyCellTy) V
  let K : ι → T (a blockCellTy) := fun i => Tape.tab (N i) fun j => blockCell (strokeBlocks (r i) (u i) (l i) j)
  refine Can.bind ((h.transfer E).blocks_moves.weaken dom) ?_
  have E2 := FreeReads.extend (b.extend _ V) (t := a blockCellTy) K
  have hN : (b.extend _ V).extend _ K |>.FreeWord N := (show b.FreeWord N from ⟨(hx.len h.axisCtx.span).toPoly _, h.axisCtx.span⟩).transfer (E2.next E)
  have S := FreeReads.scan ((b.extend _ V).extend _ K) N
  have P := Can.pick (t:=surveyCellTy) (n:=fun d : During N=>N d.i) (fun d j=>survey (r d.i) (u d.i) (l d.i) j) ((((newestMoves (W:=fun _=>0) b V).transfer E2).transfer S))
    (scanIndex hN).toMoves During.hj
  have read := P.snd.mul (Can.pick (t:=c cl) (n:=fun d : During N => N d.i)
    (fun d j=>x d.i j) (((hx.transfer E).transfer E2).transfer S) P.fst fun d=>
      survey_lt (h.axisCtx.good d.i) (fun j hj=>h.good _ j hj) _ le_rfl d.j d.hj)
  have input := read.congr fun d=>
    (idxApply_leafM (r d.i) (u d.i) (h.axisCtx.good d.i) (fun j hj=>h.good _ j hj) (x d.i) d.j d.hj).symm
  exact (cover_ripple_from_reads_with (hE.transfer (E2.next E)) hN (fun i => strokeBlocks_cover _ _ _ (h.axisCtx.good i) (h.good i))
    (newestMoves _ K) input ((hI.transfer E).transfer E2)).congr fun i =>
      tape_congr_sized fun j hj => (idxApply_eq_blockAtRipple _ _ _ (h.axisCtx.good i) (h.good i) _ _ hj).symm


def axisReelBlocks (ax : Axes) (len : ℕ) (reel : ℕ → Reel) : T (a reelBlocksTy) := Tape.tab len fun j => reelBlocksT (ax j) (reel j)

structure AxisReels (b : Bench m ι) (len ticks : ι → ℕ) (ax : ι → Axes) (reel : ι → ℕ → Reel) : Prop where
  axisCtx : b.AxisCtx len ax
  count : b.FreeWord ticks
  sound : ∀ i j, j < len i → (reel i j).Sound (ax i j)
  even : ∀ i j, j < len i → (reel i j).beats = ticks i
  trees : b.Moves (fun _ => 0) (a reelBlocksTy) fun i => axisReelBlocks (ax i) (len i) (reel i)

lemma AxisReels.transfer {q : Bench m κ} {l d : κ→ℕ} {r : κ→Axes} {u : κ → ℕ→Reel} (h : q.AxisReels l d r u)
    {g} (hg : b.FreeReads q g) :
    b.AxisReels (fun i => l (g i)) (fun i => d (g i)) (fun i => r (g i)) (fun i => u (g i)) :=
  ⟨h.1.transfer hg, h.2.transfer hg, fun i => h.3 (g i), fun i => h.4 (g i), h.5.transfer hg⟩

lemma AxisReels.beat_cover {pV : ι → ℕ → Reel} (h : b.AxisReels l d r pV) (i : ι) {t : ℕ}
    (ht : t ∈ range (d i)) :
    PowBlockCover (extent (r i) (l i)) (l i) (strokeBlocks (r i) (fun j => (pV i j).atBeat t) (l i)) :=
  strokeBlocks_cover _ _ _ (h.axisCtx.good i) fun j hj => h.sound i j hj t ((h.even i j hj).symm ▸ mem_range.mp ht)

theorem AxisReels.prefix_moves_with (hE : b.RateTableEngine rt)
    {l d D : ι → ℕ} {r : ι → Axes} {pV : ι → ℕ → Reel} {x : ι → Line}
    (h : b.AxisReels l D r pV) (hd : b.FreeWord d) (hle : ∀ i, d i≤D i)
    (hI : b.HasI) (hx : b.Tables (fun _ => 0) cl (fun i => extent (r i) (l i)) x) :
    b.Tables (fun i => ∑ t ∈ range (d i), axisFee (rt i) (r i) (l i) (pV i) t) cl
      (fun i => extent (r i) (l i)) (fun i => axisRun (r i) (l i) (pV i) (x i) (d i)) := by
  let N i := extent (r i) (l i)
  let A : ι → ℕ → T (a (c cl)) := fun i t => Tape.tab (N i) (axisRun (r i) (l i) (pV i) (x i) t)
  have C := FreeReads.climbs b d (t := a (c cl)) A
  have S := FreeReads.scan (b.climbs d _ A) fun e => l e.i
  have hb : ∀ e : During fun e : During d => l e.i, e.i.j < (pV e.i.i e.j).beats := fun e =>
    (h.even _ _ e.hj).symm ▸ e.i.hj.trans_le (hle e.i.i)
  have strokes : (b.climbs d _ A).AxisStroke (fun e => l e.i) (fun e => r e.i)
      fun e j => (pV e.i j).atBeat e.j :=
    ⟨h.axisCtx.transfer C, ⟨fun e => h.sound _ _ e.hj _ (hb e),
      Can.pick (t := strokeBlocksTy) (n := fun e => (pV e.i.i e.j).beats) _
        (Can.pick (t := reelBlocksTy) (n := fun e => l e.i.i) (fun e j => reelBlocksT (r e.i.i j) (pV e.i.i j))
          (h.trees.transfer (S.next C)) (scanIndex (h.axisCtx.high.transfer C)).toMoves During.hj)
        ((climbIndex hd A).transfer S).toMoves hb⟩⟩
  have run := repeatM (u := fun i t => axisFee (rt i) (r i) (l i) (pV i) t) hd A hx
    (strokes.step_moves_weighted_with (hE.transfer C) (hI.transfer C) (tokenNow b d A))
  refine run.weaken ⟨2, fun i => ?_⟩
  have hsum : d i ≤ ∑ t ∈ range (d i), axisFee (rt i) (r i) (l i) (pV i) t := calc
    d i = ∑ _t ∈ range (d i), (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun t ht =>
      (h.axisCtx.good i).extent_pos.trans_le (blockFee_ge (hE.1 i) (h.beat_cover i (mem_range.mpr ((mem_range.mp ht).trans_le (hle i)))))
  change d i + (∑ t ∈ range (d i), axisFee (rt i) (r i) (l i) (pV i) t) + 1 ≤
    2*((∑ t ∈ range (d i), axisFee (rt i) (r i) (l i) (pV i) t)+1)
  omega


theorem AxisReels.kron_moves_weighted_with (hE : b.RateTableEngine rt) {pV : ι → ℕ → Reel} (h : b.AxisReels l d r pV)
    (hI : b.HasI) (hx : b.Tables (fun _ => 0) cl (fun i => extent (r i) (l i)) x)
    (X : ι→ℕ→IdxMat) (hg : ∀ i, ∀ j<l i, Creates (pV i j) (r i j) (AxisTensor.frame _ (X i j))) :
    b.Tables (fun i => ∑ t ∈ range (d i), axisFee (rt i) (r i) (l i) (pV i) t) cl (fun i => extent (r i) (l i))
      fun i => idxApply (extent (r i) (l i)) (AxisTensor.axisKron (r i) (X i) (l i)) (x i) := by
  exact (h.prefix_moves_with hE h.count (fun _ => le_rfl) hI hx).congr fun i => tape_congr_sized fun j hj =>
    axisRun_eq_kron (r i) (l i) (pV i) (h.axisCtx.good i) (d i) (h.sound i) (h.even i)
      (X i) (hg i) (x i) j hj


end Bench
end
end RAM
end OAI.PowerSaving


end

section
namespace OAI.PowerSaving.RAM.Bench
open ReelKit ReelKit.Reel ReelKit.Stroke Ty
noncomputable section
universe U
variable {ι : Type U} {m : Bool} {c : Bench m ι}
theorem ReelComputes.repeatReel {P Q : ι→ℕ} {A : ι→Reel}
    (hP : c.PolyWord P) (hQ : c.PolyWord Q) (hA : c.ReelComputes A) :
    c.ReelComputes fun i => ReelKit.repeatReel (P i) (Q i) (A i) := by
  refine ⟨hA.1,?_⟩
  intro ν d f t j hf ht hj hbeat
  have p := draw hf hP
  have q := draw hf hQ
  have b := (hj.div p).mul p
  have h := Decides.lt hj (q.mul p)
  have R := hA.2 ν d f t (fun k => j k%P (f k)) hf ht (hj.residue p) hbeat
  exact ⟨iteN h (b.add R.1) hj,Computes.ite h R.2.1 PolyCan.one,
    iteN h (b.add R.2.2) hj⟩
end
end OAI.PowerSaving.RAM.Bench
end
section
namespace OAI.PowerSaving.RAM.Bench
open ReelKit ReelKit.Zone ReelKit.Stroke ReelKit.Reel Spectral Complex Ty
noncomputable section
universe U
variable {ι : Type U} {m : Bool} {c : Bench m ι}
theorem LineComputes.chirp {z : ι→ℂ} (hz : c.Computes sc z) :
    c.LineComputes fun k i => Spectral.chirp (z k) i :=
  fun _ _ _ _ hf hj => LineComputes.pow hz _ _ _ _ hf (hj.mul hj)
theorem LineComputes.chirpFilter {z : ι→ℂ} {N L : ι→ℕ}
    (hz : c.Computes sc z) (hne : ∀ k,z k≠0)
    (hN : c.PolyWord N) (hL : c.PolyWord L) :
    c.LineComputes fun k i => Spectral.chirpFilter (N k) (L k) (z k) i := by
  intro ν d f i hf hi
  let t := iteN (Decides.lt hi (draw hf hN)) hi ((draw hf hL).sub hi)
  exact ((LineComputes.chirp hz _ _ _ _ hf t).inv fun k => pow_ne_zero _ (hne (f k))).congr fun k => rfl
theorem LineConj.chirpFilter {z : ι→ℂ} {N L : ι→ℕ}
    (hz : c.ConjComputes z) (hne : ∀ k,z k≠0)
    (hN : c.PolyWord N) (hL : c.PolyWord L) :
    c.LineConj fun k i => Spectral.chirpFilter (N k) (L k) (z k) i := by
  refine ⟨LineComputes.chirpFilter hz.1 hne hN hL,?_⟩
  exact (LineComputes.chirpFilter hz.2
    (fun k => (map_ne_zero (starRingEnd ℂ)).mpr (hne k)) hN hL).congr fun k i => by
      simp only [Spectral.chirpFilter,Spectral.chirp,map_inv₀,map_pow]

theorem ReelComputes.signedSwapReel {N : ι→ℕ} {U V : ι→Zone}
    (hN : c.PolyWord N) (hU : c.ZoneWords U) (hV : c.ZoneWords V) :
    c.ReelComputes fun k => ReelKit.signedSwapReel (N k) (U k) (V k) := by
  apply ReelComputes.plain hN
  · intro ν d f j hf hj
    have u := hU.on hf
    have v := hV.on hf
    exact iteN (u.has hj) (v.1.add (hj.sub u.1))
      (iteN (v.has hj) (u.1.add (hj.sub v.1)) hj)
  · intro ν d f j hf hj
    exact Computes.ite ((hU.on hf).has hj) (PolyCan.one.neg) PolyCan.one
theorem ReelComputes.inverseFlipReel {N : ι→ℕ} {V : ι→Zone}
    (hN : c.PolyWord N) (hV : c.ZoneWords V) :
    c.ReelComputes fun k => ReelKit.inverseFlipReel (N k) (V k) := by
  apply ReelComputes.plain hN
  · intro ν d f j hf hj
    have v := hV.on hf
    have t := hj.sub v.1
    exact iteN (v.has hj)
      (v.1.add (iteN (Decides.eq t (.wc 0)) (.wc 0) (v.2.sub t))) hj
  · intro ν d f j hf hj
    exact Computes.ite ((hV.on hf).has hj) (Computes.cast (hV.on hf).2) PolyCan.one


end
end OAI.PowerSaving.RAM.Bench
end
section
namespace OAI.PowerSaving.RAM.Bench
open ReelKit ReelKit.Reel ReelKit.Stroke AxisTensor Spectral Complex Ty
noncomputable section
universe U
variable {ι : Type U} {m : Bool} {c : Bench m ι}
theorem ReelComputes.packAxisReel {A S B : ι→ℕ}
    (hA : c.PolyWord A) (hS : c.PolyWord S) (hB : c.PolyWord B) :
    c.ReelComputes fun k => permReel (A k*S k*B k) (packAxisIndex (S k) (B k)) :=
  ReelComputes.plain ((hA.mul hS).mul hB) (fun _ _ _ _ hf hj =>
    have s := draw hf hS
    have b := draw hf hB
    have q := hj.div b
    ((((q.div s).mul b).add (hj.residue b)).mul s).add (q.residue s))
    LineComputes.one
theorem ReelComputes.unpackAxisReel {A S B : ι→ℕ}
    (hA : c.PolyWord A) (hS : c.PolyWord S) (hB : c.PolyWord B) :
    c.ReelComputes fun k => permReel (A k*S k*B k) (unpackAxisIndex (S k) (B k)) := by
  change c.ReelComputes (fun k => permReel (A k*S k*B k) (packAxisIndex (B k) (S k)))
  simpa only [Nat.mul_right_comm] using ReelComputes.packAxisReel hA hB hS


end
end OAI.PowerSaving.RAM.Bench
end
section
namespace OAI.PowerSaving.Tape
universe U
variable {α : Type U}
theorem sow_look_unwritten {n k i : ℕ} {z out : α} {f : ℕ → ℕ × α}
    (hi : i<n) (h : ∀ j<k,(f j).1≠i) :
    (sow n k z f).look i out=z := by
  induction k with
  | zero => exact (look_tab n (fun _ => z) i out).trans (if_pos hi)
  | succ k ih =>
    have e := ih (fun j hj => h j (by omega))
    show ((sow n k z f).set (f k).1 (f k).2).look i out = z
    conv_rhs => rw [←e]
    simp [look,set,Ne.symm (h k (by omega))]
end OAI.PowerSaving.Tape
namespace OAI.PowerSaving.AxisTensor
open ReelKit Spectral
noncomputable section
theorem sow_padIndex {r s : Axes} {l : ℕ} (h : Splits r l)
    (hle : ∀ i<l,r i≤s i) (x : Line) :
    Tape.sow (extent s l) (extent r l) 0 (fun j => (padIndex r s l j,x j)) =
      Tape.tab (extent s l) (padLine r s l x) := by
  classical
  have hlen : (Tape.sow (extent s l) (extent r l) 0 (fun j => (padIndex r s l j,x j))).len
      = (Tape.tab (extent s l) (padLine r s l x)).len := by
    rw [Tape.len_sow]
    rfl
  apply Tape.ext_look hlen 0
  intro i hi
  rw [Tape.len_sow] at hi
  rw [Tape.look_tab,if_pos hi]
  by_cases hv : validPad r s l i
  · have hp := pad_unpadIndex hle i hv
    have hu := unpadIndex_lt hv
    rw [Tape.sow_look_written (j:=unpadIndex r s l i) hi hu hp]
    · simp only [padLine,if_pos hv]
    · intro k hk hk'
      intro he
      have e := padIndex_inj h hle hk' hu (he.trans hp.symm)
      omega
  · rw [Tape.sow_look_unwritten hi]
    · simp only [padLine,if_neg hv]
    · intro k hk he
      exact hv (he ▸ padIndex_valid h hle k hk)
end
end OAI.PowerSaving.AxisTensor
end
section
namespace OAI.PowerSaving.RAM.Bench
open AxisTensor ReelKit ReelKit.Reel Spectral Ty
noncomputable section
universe U
variable {ι : Type U} {m : Bool} {b : Bench m ι}
  {L D : ι→ℕ} {S N E : ι→Axes} {r z : ι→Line}
theorem groupCount_word (h : b.PolyWord L) :
    b.PolyWord fun i => groupCount (L i) :=
  h.div (.wc 2)
theorem groupPrefix_word {J : ι→ℕ} (hL : b.PolyWord L) (hJ : b.PolyWord J) :
    b.PolyWord fun i => groupPrefix (L i) (J i) :=
  iteN (Decides.lt hJ (groupCount_word hL)) ((WordIn.wc 2).mul hJ) hL
theorem groupWidth_word {J : ι→ℕ} (hL : b.PolyWord L) (hJ : b.PolyWord J) :
    b.PolyWord fun i => groupWidth (L i) (J i) :=
  (groupPrefix_word hL (hJ.add (.wc 1))).sub ((WordIn.wc 2).mul hJ)

namespace PackedGroupScan
abbrev GroupCursor (L : ι → ℕ) := During fun i => groupCount (L i)
abbrev ThirdCursor (L : ι → ℕ) :=
  {a : GroupCursor L // groupWidth (L a.i) a.j ≠ 2}
theorem pairIndex (a : GroupCursor L) (k : ℕ) (hk : k<2) : 2*a.j+k < L a.i :=
  groupIndex_lt a.hj (by have := groupWidth_two_three a.hj; omega)
theorem thirdWidth (a : ThirdCursor L) : groupWidth (L a.1.i) a.1.j=3 :=
  (groupWidth_two_three a.1.hj).resolve_left a.2
theorem thirdIndex (a : ThirdCursor L) : 2*a.1.j+2 < L a.1.i :=
  groupIndex_lt a.1.hj (by rw [thirdWidth a]; decide)

theorem groupRead (hL : b.PolyWord L) (k : ℕ) (hk : k<2) :
    (b.scan fun i => groupCount (L i)).PolyReads (b.scan L)
      (fun a => ⟨a.i,2*a.j+k,pairIndex a k hk⟩) :=
  (PolyReads.scan b _).select (n:=L) (f:=fun a => ⟨a.i,2*a.j+k,pairIndex a k hk⟩) (((WordIn.wc 2).mul (scanIndex (groupCount_word hL))).add (.wc k)).1

theorem thirdRead (hL : b.PolyWord L) :
    ((b.scan fun i => groupCount (L i)).onlyWhere
      (fun a => groupWidth (L a.i) a.j ≠ 2)).PolyReads (b.scan L)
        (fun a => ⟨a.1.i,2*a.1.j+2,thirdIndex a⟩) := by
  let R := restricted (b.scan fun i => groupCount (L i)) (fun a => groupWidth (L a.i) a.j ≠ 2)
  exact (R.next (PolyReads.scan b _)).select (n:=L) (f:=fun a => ⟨a.1.i,2*a.1.j+2,thirdIndex a⟩)
    (((WordIn.wc 2).mul (draw R (scanIndex (groupCount_word hL)))).add (.wc 2)).1
end PackedGroupScan
open PackedGroupScan

variable
    (hL : b.PolyWord L) (hD : b.PolyWord D)
    (hS : (b.scan L).PolyWord fun a => S a.i a.j)
    (hN : (b.scan L).PolyWord fun a => N a.i a.j)
    (hR : (b.scan L).RootData (fun a => E a.i a.j) (fun a => r a.i a.j))
    (hZ : (b.scan L).ConjComputes fun a => z a.i a.j)
    (hI : b.HasIConst)
    (hne : ∀ i j,j<L i → z i j≠0)
    (hn : ∀ i j,j<L i → 0<N i j)


theorem groupedAxes_words (hL : b.PolyWord L)
    (hS : (b.scan L).PolyWord fun a => S a.i a.j) :
    (b.scan fun i => groupCount (L i)).PolyWord fun a => groupedAxes (S a.i) (L a.i) a.j := by
  let G i := groupCount (L i)
  let C := b.scan G
  let F := PolyReads.scan b G
  let W (a : During G) := groupWidth (L a.i) a.j
  have hJ := scanIndex (groupCount_word hL)
  have hW : C.PolyWord W := groupWidth_word (draw F hL) hJ
  have F0 := groupRead hL 0 (by decide)
  have F1 := groupRead hL 1 (by decide)
  have h2 := (draw F0 hS).mul (draw F1 hS)
  let B := C.onlyWhere (fun a => ¬W a=2)
  let R := restricted C (fun a => ¬W a=2)
  have F2 := thirdRead hL
  let T (a : During G) := groupedAxes (S a.i) (L a.i) a.j
  have hP : (C.onlyWhere (fun a => W a=2)).PolyWord (fun a => T a.1) :=
    (draw (restricted C (fun a => W a=2)) h2).congr fun a => by
      have e : groupWidth (L a.1.i) a.1.j=2 := a.2
      simp [T,groupedAxes,e,extent,shiftedAxes]
  have hT : B.PolyWord (fun a => T a.1) :=
    ((draw R h2).mul (draw F2 hS)).congr fun a => by
      have e := thirdWidth a
      simp [T,groupedAxes,e,extent,shiftedAxes]
  exact (branchN (Decides.eq hW (.wc 2)) hP hT).congr fun a => by
    split_ifs <;> rfl

end
end OAI.PowerSaving.RAM.Bench
end


end

section
namespace OAI.PowerSaving.AxisTensor
open ReelKit ReelKit.Reel Finset
noncomputable section


def cutAt (p : Reel) (t : ℕ) : Reel := ⟨t,p.atBeat⟩


end
end OAI.PowerSaving.AxisTensor

namespace OAI.PowerSaving.AxisTensor
open ReelKit ReelKit.Reel
noncomputable section

theorem axisRun_cut (r : Axes) (l : ℕ) (p : ℕ → Reel) (w : ℕ) (x : Line) (t : ℕ) :
    axisRun r l (fun j => cutAt (p j) w) x t = axisRun r l p x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [axisRun]; rw [ih]; rfl

theorem prefix_creates_kron {r : Axes} {l d : ℕ} {p : ℕ → Reel} (h : Splits r l)
    (hs : ∀ j<l, (p j).Sound (r j)) (hd : ∀ j<l,d≤(p j).beats)
    (ends : ∀ j<l, ∀ x, (cutAt (p j) d).go x=(p j).go x)
    (X : ℕ → IdxMat) (hX : ∀ j<l, Creates (p j) (r j) (frame _ (X j)))
    (x : Line) (i : ℕ) (hi : i<extent r l) :
    axisRun r l p x d i = idxApply (extent r l) (axisKron r X l) x i := by
  rw [←axisRun_cut r l p d x]
  apply axisRun_eq_kron _ _ _ h d
  · intro j hj t ht; exact hs _ hj t (ht.trans_le (hd j hj))
  · intro j hj; rfl
  · intro j hj x; rw [ends j hj x]; exact hX j hj x
  · exact hi


end
end OAI.PowerSaving.AxisTensor

namespace OAI.PowerSaving.RAM.Bench
open AxisTensor ReelKit Ty
noncomputable section
universe U
variable {ι : Type U} {m : Bool} {b : Bench m ι} {cl : Paint}


theorem AxisReels.finished_prefix_with {rt : ι → ℕ → ℕ} (hE : b.RateTableEngine rt)
    {l d D : ι → ℕ} {r : ι → Axes} {p : ι → ℕ → Reel} {x : ι → Line}
    (h : b.AxisReels l D r p) (hd : b.FreeWord d) (hle : ∀ i,d i≤D i)
    (ends : ∀ i j, j<l i → ∀ y, (cutAt (p i j) (d i)).go y = (p i j).go y)
    (X : ι → ℕ → IdxMat) (hX : ∀ i j, j<l i → Creates (p i j) (r i j) (frame _ (X i j)))
    (hI : b.HasI) (hx : b.Tables (fun _ => 0) cl (fun i => extent (r i) (l i)) x) :
    b.Tables (fun i => ∑ t ∈ Finset.range (d i), axisFee (rt i) (r i) (l i) (p i) t) cl
      (fun i => extent (r i) (l i)) fun i => idxApply (extent (r i) (l i)) (axisKron (r i) (X i) (l i)) (x i) := by
  exact (h.prefix_moves_with hE hd hle hI hx).congr fun i => tape_congr_sized fun j hj =>
    prefix_creates_kron (h.axisCtx.good i) (h.sound i) (fun j hj => (h.even i j hj).symm ▸ hle i)
      (ends i) (X i) (hX i) _ _ hj


end
end OAI.PowerSaving.RAM.Bench


namespace OAI.PowerSaving.RAM.Bench
open AxisTensor ReelKit Ty Finset
noncomputable section
universe U
variable {ι : Type U} {m : Bool} {b : Bench m ι} {d l : ι → ℕ} {p : ι → ℕ → Reel}
structure FinishedPrefix (b : Bench m ι) (l d : ι → ℕ) (p : ι → ℕ → Reel) where
  stop : ι → ℕ
  word : b.FreeWord stop
  bounded : ∀ i, stop i ≤ d i
  complete : ∀ i j, j<l i → ∀ x, (cutAt (p i j) (stop i)).go x=(p i j).go x

def FinishedPrefix.transfer {c : Bench m ι} (h : FinishedPrefix b l d p) (F : c.FreeReads b id) :
    FinishedPrefix c l d p := ⟨h.stop,h.word.transfer F,h.bounded,h.complete⟩

def selectedDepth (cut : Option (FinishedPrefix b l d p)) (i : ι) : ℕ :=
  match cut with
  | none => d i
  | some finished => finished.stop i

@[simp] theorem selectedDepth_transfer {c : Bench m ι} (cut : Option (FinishedPrefix b l d p))
    (F : c.FreeReads b id) (i : ι) :
    selectedDepth (cut.map (fun v=>v.transfer F)) i = selectedDepth cut i := by cases cut <;> rfl

theorem AxisReels.run_finished_with {rt : ι → ℕ → ℕ} (hE : b.RateTableEngine rt)
    {r : ι → Axes} {x : ι → Line} {cl : Paint}
    (h : b.AxisReels l d r p) (cut : Option (FinishedPrefix b l d p))
    (hi : b.HasI) (hx : b.Tables (fun _ => 0) cl (fun i => extent (r i) (l i)) x)
    (X : ι → ℕ → IdxMat) (hg : ∀ i j,j<l i → Creates (p i j) (r i j) (frame _ (X i j))) :
    b.Tables (fun i=>∑ t ∈ range (selectedDepth cut i), axisFee (rt i) (r i) (l i) (p i) t) cl
      (fun i=>extent (r i) (l i)) fun i=>idxApply (extent (r i) (l i)) (axisKron (r i) (X i) (l i)) (x i) := by
  cases cut with
  | none => exact h.kron_moves_weighted_with hE hi hx X hg
  | some c =>
    exact (h.finished_prefix_with hE c.word c.bounded c.complete X hg hi hx)


end
end OAI.PowerSaving.RAM.Bench

end
