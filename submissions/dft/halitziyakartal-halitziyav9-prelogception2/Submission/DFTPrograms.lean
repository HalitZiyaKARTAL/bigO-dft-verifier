import Submission.ConvolutionGoal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Submission.GroupPrefix
import Submission.OuterPackedGroupsCompile
import Submission.WorkModulus
set_option linter.all false




namespace OAI
namespace PowerSaving
noncomputable section
open RAM RAM.Ty Filter Asymptotics



def paperM : ℝ := 1000000
def paperW : ℝ := ((2 : ℕ) : ℝ) ^ (71:ℕ)
def paperDelta : ℝ := 6871402692000000
def paperMultiplier := paperM - paperDelta / paperW
def theta : ℝ := Real.log paperMultiplier / Real.log paperM

def paperTime (n : ℕ) : ℝ :=
  (n:ℝ) * (Real.log (n:ℝ)) ^ theta * (Real.log (Real.log (n:ℝ))) ^ (4-theta)

def nlogn (n : ℕ) : ℝ := (n:ℝ) * Real.log (n:ℝ)



end
end PowerSaving
end OAI

namespace OAI.PowerSaving
namespace WHT
noncomputable section

open RAM RAM.Ty RAM.Bench Finset Complex WeightTable AxisTensor Spectral Filter Asymptotics
universe U


lemma tab_mul {m : Bool} {ι : Type U} {b : Bench m ι} {n W : ι → ℕ} {cl : Paint} {u v : ι → Line}
    (hn : b.FreeWord n) (hW : Dom W n) (hu : b.Tables W .scalar n u) (hv : b.Tables W cl n v) :
    b.Tables W cl n fun i j => u i j * v i j := by
  let U : ι → T (a sc) := fun i => Tape.tab (n i) (u i)
  let V : ι → T (a (c cl)) := fun i => Tape.tab (n i) (v i)
  have E1 := FreeReads.extend b U
  have E2 := FreeReads.extend (b.extend _ U) V
  have hn2 := (hn.transfer E1).transfer E2
  have S := FreeReads.scan ((b.extend _ U).extend _ V) n
  have j : (((b.extend _ U).extend _ V).scan n).Moves (fun _ => 0) w During.j := (scanIndex hn2).toMoves
  refine Can.bind hu (Can.bind (hv.transfer E1) ((arrayNow hn2 _ ?_).weaken hW))
  have tu : (((b.extend _ U).extend _ V).scan n).Moves (fun _ => 0) (a sc) fun d => Tape.tab (n d.i) (u d.i) :=
    ((newestMoves (W := fun _ => 0) b U).transfer E2).transfer S
  have tv : (((b.extend _ U).extend _ V).scan n).Moves (fun _ => 0) (a (c cl)) fun d => Tape.tab (n d.i) (v d.i) :=
    (newestMoves (W := fun _ => 0) _ V).transfer S
  exact (Can.pick _ tu j During.hj).mul (Can.pick _ tv j During.hj)


end
end WHT
end OAI.PowerSaving



namespace OAI.PowerSaving.RAM
open AxisTensor ReelKit Ty Spectral
noncomputable section
universe U V

namespace Bench
variable {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {q : Bench m κ}
  {cl : Paint} {l d : ι→ℕ} {r : ι→Axes} {u : ι→ℕ→Reel} {x : ι→Line}

abbrev dualWord := p w w
def crtChart (r : Axes) (l : ℕ) (j : ℕ) : T dualWord := (extent r l,crtIndex r l j)

namespace AxisCtx

open AxisStep

theorem dualChart_moves {s : ι→Axes} (h : b.AxisCtx l r) (hs : b.AxisCtx l s) (idx : ι → ℕ → ℕ → ℕ)
    (base : b.Moves (fun _ => 0) w fun i => idx i 0 0)
    (bound : ∀ d : During (axisSteps l r), idx d.i.i d.i.j (stepHigh d) ≤ extent (s d.i.i) d.i.j)
    (step : let D := AxisCtx.stepBench b l r dualWord fun i k j => (extent (s i) k, idx i k j)
      D.FreeWord (fun d => extent (s d.i.i) d.i.j) → D.FreeWord (fun d => s d.i.i d.i.j) →
      D.FreeWord (fun d => idx d.i.i d.i.j (stepHigh d)) → D.FreeWord stepLow →
      D.FreeWord fun d => idx d.i.i (d.i.j+1) d.j) :
    b.Moves (fun i => extent (r i) (l i)) (a dualWord) fun i =>
      Tape.tab (extent (r i) (l i)) (fun j => (extent (s i) (l i), idx i (l i) j)) := by
  let S i k j : T dualWord := (extent (s i) k, idx i k j)
  refine h.climbAxes S ((Can.wc 1).pair base) ?_
  have F := AxisCtx.stepBench_reads b l r dualWord S
  have hv := h.stepBench_words S
  have hb := hs.extent_small.reindex (During.i (n:=axisSteps l r))
  have ha := (⟨hv.2.2.fst.toPoly _,hb⟩ : (AxisCtx.stepBench b l r dualWord S).FreeWord
    fun d => extent (s d.i.i) d.i.j)
  have hk := hs.part.transfer F
  exact (ha.mul hk).toMoves.pair (step ha hk ⟨hv.2.2.snd.toPoly _,hb.mono bound⟩ hv.2.1).toMoves

lemma crtChart_moves (h : b.AxisCtx l r) (hh : ∀ i, CoprimeAxes (r i) (l i)) :
    b.Moves (fun i => extent (r i) (l i)) (a dualWord) fun i =>
      Tape.tab (extent (r i) (l i)) (crtChart (r i) (l i)) :=
  h.dualChart_moves h (fun i => crtIndex (r i)) (Can.wc 0)
    (fun d => ((crtIndex_reloc ((hh d.i.i).cut d.i.hj.le)).bd _ (h.smaller _)).le)
    fun ha hk hm hl => ((hm.mul hk).add (hl.mul ha)).residue (ha.mul hk)
end AxisCtx

namespace AxisReels
variable {z : ι → ℂ}


lemma scatterMapped {N M P : ι → ℕ} {C J : ι → ℕ → ℕ} (hn : b.FreeWord N) (hp : b.FreeWord P)
    (dst : (b.scan N).Moves (fun _ => 0) w fun e => C e.i e.j)
    (src : (b.scan N).Moves (fun _ => 0) w fun e => J e.i e.j)
    (bound : ∀ i j, j < N i → J i j < M i) (hx : b.Tables (fun _ => 0) cl M x) :
    b.Moves (fun i => P i + N i) (a (c cl)) fun i =>
      Tape.sow (P i) (N i) 0 (fun j => (C i j, x i (J i j))) := by
  have pick := Can.pick (t := c cl) (n := fun e : During N => M e.i) (fun e => x e.i)
    (hx.transfer (FreeReads.scan b N)) src fun e => bound _ _ e.hj
  exact (Can.sow (t := c cl) (v := fun i j => (C i j, x i (J i j))) (uB := fun _ _ => 0)
    hp.toMoves hn.toMoves (dst.pair pick) hp.small hn.small).mono fun i => by simp

private theorem chartEntry {N : ι → ℕ} (f : ι → ℕ → T dualWord) (hn : b.FreeWord N)
    (table : b.Moves (fun _ => 0) (a dualWord) fun i => Tape.tab (N i) (f i)) :
    (b.scan N).Moves (fun _ => 0) w fun j => (f j.i j.j).2 :=
  (Can.pick (t := dualWord) (n := fun e : During N => N e.i) (fun e => f e.i)
    (table.transfer (FreeReads.scan b N)) (scanIndex hn).toMoves During.hj).snd

abbrev scheduleCost (z : ℝ) := scheduleFee (envelope z)

private theorem mappedKron {rt : ι → ℕ → ℕ} {W N : ι → ℕ} {C J : ι → ℕ → ℕ} {y out : ι → Line}
    (hE : b.RateTableEngine rt) (h : b.AxisReels l d r u) (hI : b.HasI)
    (X : ι → ℕ → IdxMat) (hg : ∀ i j, j < l i → Creates (u i j) (r i j) (frame _ (X i j)))
    (hn : b.FreeWord N) (hC : (b.scan N).Moves (fun _ => 0) w fun e => C e.i e.j)
    (hJ : (b.scan N).Moves (fun _ => 0) w fun e => J e.i e.j)
    (reloc : ∀ i, Reloc (N i) (C i)) (inside : ∀ i j, j < N i → J i j < extent (r i) (l i))
    (cut : Option (FinishedPrefix b l d u))
    (hN : Dom W N) (cost : Dom W fun i => scheduleFee (rt i) (r i) (l i) (selectedDepth cut i) (u i))
    (hy : b.Tables W cl (fun i => extent (r i) (l i)) y)
    (correct : ∀ i j, j < N i →
      idxApply (extent (r i) (l i)) (axisKron (r i) (X i) (l i)) (y i) (J i j) = out i (C i j))
 :
    b.Tables W cl N out := by
  let P i := extent (r i) (l i)
  let source i : T (a (c cl)) := Tape.tab (P i) (y i)
  let target i := idxApply (P i) (axisKron (r i) (X i) (l i)) (y i)
  let result i : T (a (c cl)) := Tape.tab (P i) (target i)
  have E := FreeReads.extend b source
  refine Can.bind hy (Can.bind (((h.transfer E).run_finished_with (hE.transfer E) (cut.map (fun c=>c.transfer E)) (hI.transfer E)
    (newestMoves b source) X hg).weaken (by cases cut <;> simpa [selectedDepth, FinishedPrefix.transfer, scheduleFee] using cost)) ?_)
  have F := (FreeReads.extend (b.extend _ source) result).next E
  have scan := AxisCtx.scanInstant (l := N) F
  have len := hn.transfer F
  have write := scatterMapped (C := C) (J := J) len len (hC.transfer scan) (hJ.transfer scan)
    inside (newestMoves (W := fun _ => 0) (b.extend _ source) result)
  refine (write.weaken (hN.add hN)).congr fun i => ?_
  change Tape.sow (N i) (N i) (c cl).blank (fun j => (C i j, target i (J i j))) = _
  rw [(reloc i).sow _ _]
  exact tape_congr_sized fun j hj => (correct i _ ((reloc i).seeks hj).1).trans
    (congrArg (out i) ((reloc i).seeks hj).2)

theorem freq_moves_with {rt : ι → ℕ → ℕ} (hE : b.RateTableEngine rt) (h : b.AxisReels l d r u)
    (hh : ∀ i, CoprimeAxes (r i) (l i)) (hz : ∀ i, PrimRoot (z i) (extent (r i) (l i)))
    (hg : ∀ i j, j < l i → Creates (u i j) (r i j)
      (frame _ (powMat (axisRoot (z i) (extent (r i) (l i)) (r i j)))))
    (hI : b.HasI)
    (hx : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (extent (r i) (l i)) (x i)) :
    b.Moves (fun i => extent (r i) (l i) + scheduleFee (rt i) (r i) (l i) (d i) (u i)) (a (c cl))
      fun i => Tape.tab (extent (r i) (l i)) (freq (extent (r i) (l i)) (z i) (x i)) := by
  let n i := extent (r i) (l i)
  let C i := crtIndex (r i) (l i)
  have hn : b.FreeWord n := ⟨(hx.len h.axisCtx.span).toPoly _, h.axisCtx.span⟩
  have HN : Dom (fun i => n i + scheduleFee (rt i) (r i) (l i) (d i) (u i)) n :=
    Dom.of_le fun i => Nat.le_add_right _ _
  let Ch i : T (a dualWord) := Tape.tab (n i) (crtChart (r i) (l i))
  refine Can.bind ((h.axisCtx.crtChart_moves hh).weaken HN) ?_
  have E1 := FreeReads.extend b Ch
  have hn1 : (b.extend _ Ch).FreeWord n := hn.transfer E1
  have crt : ((b.extend _ Ch).scan n).Moves (fun _ => 0) w fun e => C e.i e.j :=
    chartEntry (fun i => crtChart (r i) (l i)) hn1 (newestMoves b Ch)
  have pick := Can.pick (t := c cl) (n := fun e : During n => n e.i) (fun e => x e.i)
    ((hx.transfer E1).transfer (FreeReads.scan (b.extend _ Ch) n)) crt
    (fun e => (crtIndex_reloc (hh e.i)).bd _ e.hj)
  have hy := (arrayNow (t := c cl) hn1 (fun i j => x i (C i j)) pick).weaken HN
  exact mappedKron (cut := none) (C := C) (J := fun _ j => j) (y := fun i j => x i (C i j))
    (out := fun i => freq (n i) (z i) (x i)) (hE.transfer E1) (h.transfer E1) (hI.transfer E1)
    (fun i j => powMat (axisRoot (z i) (n i) (r i j))) hg hn1 crt (scanIndex hn1).toMoves
    (fun i => crtIndex_reloc (hh i)) (fun _ _ hj => hj) HN
    (Dom.of_le fun i => Nat.le_add_left _ _) hy
    (fun i j hj => crt_freq (hh i) (hz i) (x i) j hj)

theorem freq_moves {zE : ℝ} (hE : RippleEngine.{U} zE) (h : b.AxisReels l d r u)
    (hh : ∀ i, CoprimeAxes (r i) (l i)) (hz : ∀ i, PrimRoot (z i) (extent (r i) (l i)))
    (hg : ∀ i j, j < l i → Creates (u i j) (r i j)
      (frame _ (powMat (axisRoot (z i) (extent (r i) (l i)) (r i j)))))
    (hI : b.HasI)
    (hx : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (extent (r i) (l i)) (x i)) :
    b.Moves (fun i => (d i+1)*(extent (r i) (l i)*envelope zE (l i))) (a (c cl))
      fun i => Tape.tab (extent (r i) (l i)) (freq (extent (r i) (l i)) (z i) (x i)) :=
  (freq_moves_with (TableEngine.of_ripple hE) h hh hz hg hI hx).mono fun i => by
    have hs := scheduleFee_le (envelope_monotone hE.1) (h.axisCtx.good i) (h.sound i) (h.even i)
    have he := Nat.le_mul_of_pos_right (extent (r i) (l i)) (envelope_positive zE (l i))
    rw [Nat.add_mul, one_mul]
    omega

end AxisReels

end Bench
end
end OAI.PowerSaving.RAM


namespace OAI.PowerSaving.RAM
noncomputable section
universe U V
namespace Bench
section
open Ty ReelKit AxisTensor Spectral
variable {m : Bool} {ι : Type U} {b : Bench m ι}
  {cl : Paint} {l e S : ι→ℕ} {r : ι→Axes} {x : ι→Line} {z : ι→ℂ}

def twoPowRoots : Line := fun i => root (2^i)


abbrev axisDataTy :=
  p w (p w (p (a w) (p sc (p (a sc) (a sc)))))

def axisData (l e : ℕ) (r : Axes) (z : ℂ) : T axisDataTy :=
  (l, e, Tape.tab l r, Complex.I,Tape.tab (e+1) twoPowRoots,
    Tape.tab l fun i => axisRoot z (extent r l) (r i))


lemma axisData_words (hP : b.Moves (fun _ => 0) axisDataTy fun i => axisData (l i) (e i) (r i) (z i))
    (ha : Small b.size l) (hs : Small b.size fun i => 2^e i) (hl : ∀ i, ∀ j<l i, r i j ≤ 2^e i) :
    b.FreeWord l ∧ b.ExpWords e ∧ (b.scan l).FreeWord fun d => r d.i d.j :=
  have hL : b.FreeWord l := ⟨hP.fst.toPoly _,ha⟩
  have hE : b.FreeWord e := ⟨hP.snd.fst.toPoly _,hs.mono fun i => Nat.lt_two_pow_self.le⟩
  ⟨hL,ExpWords.fromSmall (hE.grain _) hs,
    (Can.pick (t:=w) (n:=fun i : During l => l i.i) (fun i => r i.i)
      (Moves.transfer hP.snd.snd.fst (FreeReads.scan b l)) (scanIndex hL).toMoves During.hj).toPoly _,
    (hs.reindex During.i).mono fun d => hl d.i d.j d.hj⟩


end

section
open Ty Modulus AxisTensor Spectral
variable {ι : Type U} {κ : Type V} {m : Bool} {b : Bench m ι} {q : Bench m κ} {zE : ℝ}
  {n k S : ι→ℕ} {t : Ty}

abbrev shiftTy := p w (p sc sc)
theorem powByBits_moves {bits exponent : ι → ℕ} {x : ι → ℂ}
    (hbits : b.FreeWord bits) (he : b.FreeWord exponent)
    (hx : b.Moves (fun _ => 0) sc x) (fit : ∀ i,exponent i<2^(bits i)) :
    b.Moves bits sc (fun i => x i^(exponent i)) := by
  let state (i : ι) (j : ℕ) : T shiftTy :=
    (exponent i/2^j,x i^(2^j),x i^(exponent i%2^j))
  let B := b.climbs bits shiftTy state
  have saved := tokenNow (t:=shiftTy) b bits state
  have quotient : B.FreeWord (fun e => exponent e.i/2^e.j) :=
    ⟨saved.fst.toPoly _,(he.small.reindex During.i).mono fun e => Nat.div_le_self ..⟩
  have initial : b.Moves (fun _ => 0) shiftTy (fun i => state i 0) :=
    (he.toMoves.pair (hx.pair Can.one)).congr fun i => by simp [state,Nat.mod_one]
  have step : B.Moves (fun _ => 0) shiftTy (fun e => state e.i (e.j+1)) := by
    refine (((quotient.div (.wc 2)).toMoves.pair
      ((saved.snd.fst.mul saved.snd.fst).pair
        (Can.branch (quotient.residue (.wc 2)).toMoves saved.snd.snd
          (saved.snd.snd.mul saved.snd.fst))))).congr fun e => ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change exponent e.i/2^e.j/2=exponent e.i/2^(e.j+1)
      rw [Nat.div_div_eq_div_mul,pow_succ]
    · change x e.i^2^e.j*x e.i^2^e.j=x e.i^2^(e.j+1)
      rw [←pow_add,pow_succ,mul_two]
    · change (if exponent e.i/2^e.j%2=0 then x e.i^(exponent e.i%2^e.j)
        else x e.i^(exponent e.i%2^e.j)*x e.i^2^e.j)=
          x e.i^(exponent e.i%2^(e.j+1))
      rw [Nat.mod_pow_succ]
      rcases Nat.mod_two_eq_zero_or_one (exponent e.i/2^e.j) with h | h <;>
        simp [h,pow_add]
  have run := repeatM (t:=shiftTy) (u:=fun _ _ => 0) hbits state initial step
  simpa only [Finset.sum_const_zero,add_zero] using run.snd.snd.congr
    (fun i => by dsimp only [state];rw [Nat.mod_eq_of_lt (fit i)])

lemma powByBits (h : b.WordIn S k) (g : b.WordIn S n) (hs : Small S n)
    (hh : ∀ i,k i<2^n i) {x : ι→ℂ} (hp : b.PolyMoves S sc x) :
    b.PolyMoves S sc fun i => x i^k i := by
  let data (i : ι) : T (p w (p w sc)) := (k i,n i,x i)
  let B := b.extend (p w (p w sc)) data
  have saved : B.Moves (fun _ => 0) (p w (p w sc)) data := newestMoves b data
  have k : B.FreeWord k := ⟨saved.fst.toPoly _,h.small⟩
  have n : B.FreeWord n := ⟨saved.snd.fst.toPoly _,g.small⟩
  have body := PolyCan.of_can (powByBits_moves n k saved.snd.snd hh) hs
  exact PolyCan.lift2 (h.dry.pair (g.dry.pair hp)) body Can.bind

namespace LenCtx

lemma n_lt (h : b.LenCtx S n) (i) :
    n i < 2^S i := by
  have hh := axisBudget_above (n i)
  rw [h.budget_eq] at hh
  omega

def cubeExp (S : ℕ) : ℕ := 3*S+4
lemma cubeExp_word (h : b.LenCtx S n) :
    b.WordIn S fun i => cubeExp (S i) :=
  (((WordIn.wc 3).mul (h.budgetFree.grain S)).add (WordIn.wc 4))
lemma cubeExp_small (S : ι→ℕ) : Small S fun i => cubeExp (S i) :=
  ((Small.const _ 3).mul (Small.self S)).add (Small.const _ 4)
lemma cubeExp_bound (h : b.LenCtx S n) (i) :
    8*(n i)^3 < 2^cubeExp (S i) := by
  have he : 0<n i := h.pos _
  rw [cubeExp,pow_add,Nat.mul_comm 3,pow_mul]
  calc
    _ ≤ 8*((2^S i)^3) := by gcongr; exact (h.n_lt i).le
    _ < _ := by
      have hh : 0 < (2^S i)^3 := by positivity
      norm_num
      omega

theorem preparedRootFromOrder {K order : ι → ℕ} (h : b.LenCtx S n)
    (hK : b.FreeWord K) (ho : b.FreeWord order)
    (bound : ∀ i,0<K i ∧ K i<8*(n i)^3) (dvd : ∀ i,order i∣K i)
    (hz : b.Moves (fun _ => 0) sc (fun i => root (K i))) :
    b.Moves (fun i => 3*S i+4) sc (fun i => root (order i)) := by
  have run := powByBits_moves (((WordIn.wc 3).mul h.budgetFree).add (.wc 4))
    (hK.div ho) hz (fun i =>
      lt_trans ((Nat.div_le_self ..).trans_lt (bound i).2) (h.cubeExp_bound i))
  exact run.congr fun i => root_factor (bound i).1 (dvd i)

lemma rootFromOrder {K : ι → ℕ} (h : b.LenCtx S n) (order : b.WordIn S K)
    (bound : ∀ i, 0 < K i ∧ K i < 8*(n i)^3) (u : b.WordIn S k)
    (dvd : ∀ i, k i ∣ K i) (hz : b.PolyMoves S sc fun i => root (K i)) :
    b.PolyMoves S sc fun i => root (k i) :=
  (powByBits (order.div u) h.cubeExp_word (cubeExp_small _)
    (fun i => lt_trans ((Nat.div_le_self ..).trans_lt (bound i).2) (h.cubeExp_bound i)) hz).congr
    fun i => root_factor (bound i).1 (dvd i)


lemma batchRootOfDvd {k : ι→ℕ} (h : b.LenCtx S n) (g : ∀ i,IsBatchLargeLen (n i))
    (u : b.WordIn S k) (hk : ∀ i,k i∣batchLargeWorkModulus (n i))
    (hz : b.PolyMoves S sc fun i => root (batchWorkModulus (n i))) :
    b.PolyMoves S sc fun i => root (k i) :=
  h.rootFromOrder h.batchWorkModulus_grain (fun i => batchWorkModulus_bound _ (h.pos i)) u
    (fun i => by simpa [batchWorkModulus,g i] using hk i) hz


lemma ratioSq {a b n : ℕ} (h : a<4*n) (g : 2 ≤ b) :
    (a/b)*(a/b) ≤ 8*n^3 := by
  have H : (a/b)*2 ≤ a := le_trans (Nat.mul_le_mul_left _ g)
    (Nat.div_mul_le_self a b)
  have hh : a/b ≤ 2*n := by omega
  calc
    _ ≤ (2*n)*(2*n) := Nat.mul_le_mul hh hh
    _ = n^2*4 := by ring
    _ ≤ n^2*(8*n) := Nat.mul_le_mul_left _ (by omega)
    _ = 8*n^3 := by ring

lemma primeList_entry {X : ι→PrimeList} {e : ι→ℕ}
    (h : b.PrimeListIn S X) (g : Small b.size e) (hk : ∀ i, ∀ j<(X i).l, (X i).q j ≤ e i) :
    (b.scan fun i => (X i).l).WordIn (fun i => S i.i) fun i => (X i.i).q i.j := by
  let L i := (X i).l
  have H := h.dataL.transfer (FreeReads.scan b L)
  refine ⟨PolyCan.pick (t:=w) (k:=During.j) (n:=fun i : During L => L i.i)
    (v:=fun i j => (X i.i).q j) H (scanIndex h.dimL).dry During.hj,
    (g.reindex _).mono (fun i => hk _ i.j i.hj)⟩

lemma axisDataOfOrder {M : ι → PrimeList} {e cutoff K : ι → ℕ} {z : ι → ℂ}
    (h : b.LenCtx S n) (H : b.PrimeListIn S M) (spec : ∀ i, AxesSpec (n i) (cutoff i) (M i))
    (width : ∀ i, cutoff i ≤ 2^e i) (he : b.WordIn S e) (hp : Small S fun i => 2^e i)
    (hK : b.WordIn S K) (bound : ∀ i, 0 < K i ∧ K i < 8*(n i)^3)
    (two : ∀ i, 2 ≤ e i) (dyadic : ∀ i, 2^e i ∣ K i)
    (hu : b.PolyMoves S sc z) (hz : b.PolyMoves S sc fun i => root (K i)) :
    b.PolyMoves S axisDataTy fun i => axisData (M i).l (e i) (M i).q (z i) := by
  have divisor (i) (j) (hj : j ≤ e i) : 2^j ∣ K i := (pow_dvd_pow 2 hj).trans (dyadic i)
  have hI := (h.rootFromOrder hK bound (WordIn.wc 4)
    (fun i => divisor i 2 (two i)) hz).congr (fun _ => root_four)
  have hY := he.add (WordIn.wc 1)
  have hSY := (hp.mono fun i => Nat.lt_two_pow_self.le : Small S e).add (Small.const _ 1)
  let F := FreeReads.scan b fun i => e i+1
  have hE := hp.trans h.budgetFree.small
  have hk := (scanIndex hY).twoPow ((hSY.reindex _).mono fun i => i.hj.le)
    ((hE.reindex _).mono fun i => Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt_succ i.hj))
  have hv := tabPoly hY hSY (fun _ => twoPowRoots) (t:=sc)
    ((h.transfer F).rootFromOrder (hK.transfer F) (fun i => bound i.i) hk
      (fun i => divisor _ _ (Nat.le_of_lt_succ i.hj)) (hz.transfer F))
  let G := FreeReads.scan b fun i => (M i).l
  have hb := primeList_entry H hE (fun i j hj =>
    ((spec i).sizes j hj).trans (width i))
  have ratio := (H.volL.transfer G).div hb
  have HG := h.transfer G
  have HD := powByBits (ratio.mul ratio) HG.cubeExp_word (cubeExp_small _)
    (fun i => (ratioSq (spec i.i).upper ((spec i.i).square.isles.good i.j i.hj)).trans_lt
      (HG.cubeExp_bound i)) (hu.transfer G)
  have HS := tabPoly H.dimL H.countS
    (fun i j => axisRoot (z i) (extent (M i).q (M i).l) ((M i).q j)) (t:=sc)
    (HD.congr fun i => by rw [axisRoot, ← (spec i.i).square.agrees])
  exact H.dimL.dry.pair (he.dry.pair (H.dataL.pair (hI.pair (hv.pair HS))))


lemma batchRootTwoN (h : b.LenCtx S n) (g : ∀ i,IsBatchLargeLen (n i))
    (hz : b.PolyMoves S sc fun i => root (batchWorkModulus (n i))) :
    b.PolyMoves S sc fun i => root (2*n i) :=
  h.batchRootOfDvd g ((WordIn.wc 2).mul (h.num.grain S))
    (fun i => batch_eta_dvd (n i)) hz
lemma batchRootTwoVol (h : b.LenCtx S n) (g : ∀ i,IsBatchLargeLen (n i))
    (hz : b.PolyMoves S sc fun i => root (batchWorkModulus (n i))) :
    b.PolyMoves S sc fun i => root (2*(largeModulusAxes (n i)).vol) :=
  h.batchRootOfDvd g ((WordIn.wc 2).mul h.largeModulusAxes_in.volL)
    (fun i => batch_twoVol_dvd (n i)) hz

lemma batchAxisData_dry (h : b.LenCtx S n) (g : ∀ i, IsBatchLargeLen (n i))
    {z : ι → ℂ} (hu : b.PolyMoves S sc z)
    (hz : b.PolyMoves S sc fun i => root (batchWorkModulus (n i))) :
    b.PolyMoves S axisDataTy fun i => axisData (largeModulusAxes (n i)).l
      (batchOrder (n i)) (largeModulusAxes (n i)).q (z i) :=
  h.axisDataOfOrder h.largeModulusAxes_in (fun i => (largeModulusAxes_spec _ (h.pos i)).axes)
    (fun i => (largeLimit_lt _).le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ 2)))
    h.batchOrderG h.batchPowOrderS h.batchWorkModulus_grain
    (fun i => batchWorkModulus_bound _ (h.pos i)) (fun i => by unfold batchOrder; omega)
    (fun i => by simpa [batchWorkModulus, g i] using batch_twoPow_dvd (n i) _ le_rfl) hu hz

end LenCtx

open ReelKit


end
section
open Ty Modulus Spectral
variable {ι : Type U} {κ : Type V} {m : Bool} {b : Bench m ι} {q : Bench m κ} {zE : ℝ}
  {s t : Ty} {S n N : ι→ℕ}

structure FourierMethod where
  volume : ℕ → ℕ
  order : ℕ → ℕ
  axisCost : ℝ → ℕ → ℕ
  volume_bounds : ∀ n, 0 < n → 2*n ≤ volume n ∧ volume n < 4*n
namespace FourierMethod
abbrev large (method : FourierMethod) (n : ℕ) := 2^method.order n ≤ n
def modulus (method : FourierMethod) (n : ℕ) :=
  if method.large n then (2*n)*method.volume n*2^method.order n else n
def budget (method : FourierMethod) (z : ℝ) (d n : ℕ) :=
  n + method.axisCost z n + (axisBudget n+2)^d + (if method.large n then 0 else (n+2)^d)
end FourierMethod

variable {method : FourierMethod}
lemma methodBudget_deg {c d : ℕ} (n : ℕ) (h : c≤d) : method.budget zE c n≤method.budget zE d n := by
  have := Small.pow_mono_degree (axisBudget n) h; have := Small.pow_mono_degree n h
  unfold FourierMethod.budget; split <;> omega
lemma methodBudget_left (n d : ℕ) : n + (axisBudget n+2)^d ≤ method.budget zE d n := by
  unfold FourierMethod.budget; omega
lemma LenCtx.methodBudget_fair (h : b.LenCtx S n) (g : ∀ i,method.large (n i)) (d : ℕ) (i : ι) :
    n i+method.axisCost zE (n i)+(S i+2)^d ≤ method.budget zE d (n i) := by
  simp [FourierMethod.budget, h.budget_eq, g i]
def MethodMoves (method : FourierMethod) (zE : ℝ) (b : Bench m ι) (n : ι→ℕ) (t : Ty) (x : ι→T t) : Prop :=
  Can.Within m b.size (fun d i => method.budget zE d (n i)) b.tray t b.env x
namespace MethodMoves
variable {x y : ι→T t}
lemma of_moves {W} (h : b.Moves W t x) (g : Dom n W) : b.MethodMoves method zE n t x :=
  ⟨0,h.weaken ((Dom.of_le fun i => (Nat.le_add_right _ _).trans (methodBudget_left (n i) 0)).trans g)⟩
lemma of_dry (h : b.LenCtx S n) (g : ∀ i,method.large (n i)) (hx : b.PolyMoves S t x) : b.MethodMoves method zE n t x :=
  let ⟨d,hd⟩ := hx
  ⟨d, hd.mono fun i => (Nat.le_add_left _ _).trans (h.methodBudget_fair g d i)⟩
lemma pair {v : ι→T s} (h : b.MethodMoves method zE n t x) (g : b.MethodMoves method zE n s v) :
    b.MethodMoves method zE n (p t s) fun i => (x i,v i) :=
  Can.Within.lift2 (fun h i => methodBudget_deg (n i) h) h g Can.pair
lemma bind {v : ι→T s} (h : b.MethodMoves method zE n t x) (g : (b.extend t x).MethodMoves method zE n s v) :
    b.MethodMoves method zE n s v :=
  Can.Within.lift2 (fun h i => methodBudget_deg (n i) h) h g Can.bind
end MethodMoves
structure ChirpCtx (method : FourierMethod) (b : Bench m ι) (n S N : ι→ℕ) : Prop where
  dims : b.LenCtx S n
  port : ∀ i, method.large (n i)
  rootP : b.PolyMoves S sc fun i => root (method.modulus (n i))
  ac : ∀ i, method.volume (n i)=N i
  sizeL : b.FreeWord N
lemma signP (ret : Bool) (h : ∀ i,0<n i) (g : b.PolyMoves S sc fun i => root (n i)) :
    b.PolyMoves S sc fun i => signedRoot ret (n i) := by
  cases ret
  · exact g
  · exact g.inv fun i => (root_primitive _ (h i)).ne_zero (Nat.ne_of_gt (h i))
namespace LenCtx
theorem actualBatchAxisData_dry (h : b.LenCtx S n) (g : ∀ i,IsBatchLargeLen (n i))
    (ret : Bool) (hz : b.PolyMoves S sc fun i => root (batchWorkModulus (n i))) :
    b.PolyMoves S axisDataTy fun i =>
      axisData (largeModulusAxes (n i)).l (batchOrder (n i))
        (largeModulusAxes (n i)).q (signedRoot ret (2*(largeModulusAxes (n i)).vol)) :=
  h.batchAxisData_dry g
    (signP ret (fun i => by
      have hl : 2*n i ≤ (largeModulusAxes (n i)).vol := (largeModulusAxes_spec (n i) (h.pos i)).axes.lower
      have := h.pos i
      omega) (h.batchRootTwoVol g hz)) hz

end LenCtx

namespace ChirpCtx
variable {cl : Paint} {x y : ι→Line}
lemma transfer {S n N : κ→ℕ} (h : q.ChirpCtx method n S N) {f} (g : b.FreeReads q f) :
    b.ChirpCtx method (fun i => n (f i)) (fun i => S (f i)) (fun i => N (f i)) :=
  ⟨h.dims.transfer g,fun _ => h.port _,h.rootP.transfer g,fun _ => h.ac _,h.sizeL.transfer g⟩
lemma volume_ge (h : b.ChirpCtx method n S N) (i) : 2*n i ≤ N i :=
  h.ac i ▸ (method.volume_bounds _ (h.dims.pos i)).1
lemma volume_lt (h : b.ChirpCtx method n S N) (i) : N i < 4*n i :=
  h.ac i ▸ (method.volume_bounds _ (h.dims.pos i)).2
lemma volume_pos (h : b.ChirpCtx method n S N) (i) : 0<N i := by
  have hh := h.volume_ge i; have hk := h.dims.pos i; omega
lemma dom (h : b.ChirpCtx method n S N) : Dom n N :=
  ⟨4,fun i => by have := h.volume_lt i; omega⟩
lemma chirp_moves (h : b.ChirpCtx method n S N) (r : Bool)
    (hp : b.Moves (fun _ => 0) (a sc) fun i => tablePow (signedRoot r (2*n i)) (S i))
    {k} (hk : b.FreeWord k) :
    b.Moves (fun _ => 0) sc fun i => chirp (signedRoot r (2*n i)) (k i) :=
  square_pow hp ((WordIn.wc 2).mul h.dims.num)
    (fun i => ⟨by have := h.dims.pos i; omega,h.dims.budget_eq i ▸ (axisBudget_above (n i)).le⟩)
    (fun i => (primitive_pr (2*n i) (by have := h.dims.pos i; omega) r).pow_eq_one) hk
lemma bluestein_moves (h : b.ChirpCtx method n S N)
    (rootTwo : b.PolyMoves S sc fun i => root (2*n i))
    (inner : ∀ {q : Bench m ι} {paint : Paint} {v : ι → Line},
      q.ChirpCtx method n S N → (back : Bool) →
      q.MethodMoves method zE n (a (c paint)) (fun i => Tape.tab (N i) (v i)) →
      q.MethodMoves method zE n (a (c paint)) (fun i => Tape.tab (N i) (freq (N i) (signedRoot back (N i)) (v i))))
    (r : Bool)
    (hx : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (n i) (x i)) :
    b.MethodMoves method zE n (a (c cl)) fun i =>
      Tape.tab (n i) (freq (n i) (signedRoot r (n i)) (x i)) := by
  let z (i) : T sc := signedRoot r (2*n i)
  let V i := tablePow (signedRoot r (2*n i)) (S i)
  have Fz := FreeReads.extend b z (t:=sc)
  have hz : b.MethodMoves method zE n sc z := MethodMoves.of_dry h.dims h.port (signP r (fun i => by have := h.dims.pos i; omega)
      rootTwo)
  have hT : b.MethodMoves method zE n (a sc) V := hz.bind (MethodMoves.of_moves (powTable_moves (h.dims.budgetFree.transfer Fz)
    (g:=h.dims.budgetPow_small) (newestMoves b z (t:=sc))) ⟨4,fun i => by
    dsimp only [id]
    have hh : 2^S i ≤ 4*n i := h.dims.budget_eq i ▸ axisBudget_pow (n i) (h.dims.pos i); omega⟩)
  refine hT.bind ?_
  let B := b.extend (a sc) V
  have F0 := FreeReads.extend b V (t:=a sc)
  have hc : B.ChirpCtx method n S N := h.transfer F0
  have hp : B.Moves (fun _ => 0) (a sc) V := newestMoves b V (t:=a sc)
  have hx : B.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (n i) (x i) := hx.transfer F0
  have F := FreeReads.scan B N
  have hh := hc.transfer F
  have hj := scanIndex hc.sizeL
  have hR : B.MethodMoves method zE n (a (c cl)) fun i =>
      Tape.tab (N i) (chirpSeed (n i) (signedRoot r (2*n i)) (x i)) := by
    have H := (hh.chirp_moves r (hp.transfer F) hj).mul (pick_all (t:=c cl)
      (n:=fun i : During N => n i.i) (fun (i : During N) j => x i.i j) (hx.transfer F) hj)
    refine MethodMoves.of_moves (arrayNow hc.sizeL _ (H.congr fun i => ?_)) hc.dom
    simp only [chirpSeed,mul_ite]; congr 1
    exact mul_zero _
  have hF : B.MethodMoves method zE n (a sc) fun i => Tape.tab (N i) (chirpFilter (n i) (N i) (signedRoot r (2*n i))) := by
    have hk := (((hj.cmp hh.dims.num).branch (hh.sizeL.sub hj) hj)).congr
      (y:=fun i => chirpDist (n i.i) (N i.i) i.j) (fun i => by
      by_cases e : i.j < n i.i <;> simp [chirpDist,e])
    refine MethodMoves.of_moves (arrayNow hc.sizeL _ ((hh.chirp_moves r (hp.transfer F) hk).inv fun i => ?_)) hc.dom
    have Hu : 0<2*n i.i := by have := hc.dims.pos i.i; omega
    exact pow_ne_zero _ ((primitive_pr _ Hu r).ne_zero (Nat.ne_of_gt Hu))
  let A i := freq (N i) (signedRoot false (N i)) (chirpFilter (n i) (N i) (signedRoot r (2*n i)))
  let C i := freq (N i) (signedRoot false (N i)) (chirpSeed (n i) (signedRoot r (2*n i)) (x i))
  let D i := fetchC (N i) (signedRoot false (N i)) (chirpFilter (n i) (N i) (signedRoot r (2*n i)))
    (chirpSeed (n i) (signedRoot r (2*n i)) (x i))
  let Wl (i) : T (p (a sc) (a (c cl))) := (Tape.tab (N i) (A i),Tape.tab (N i) (C i))
  have hw := newestMoves B Wl (W:=fun _ => 0)
  have HW : (B.extend _ Wl).FreeWord N := hc.sizeL.transfer (FreeReads.extend B Wl)
  have hP : B.MethodMoves method zE n (a (c cl)) fun i => Tape.tab (N i) (D i) :=
    inner hc true (v:=fun i => pointC (N i) (signedRoot false (N i))
      (chirpFilter (n i) (N i) (signedRoot r (2*n i))) (chirpSeed (n i) (signedRoot r (2*n i)) (x i)))
    (((inner hc false hF).pair (inner hc false hR)).bind (MethodMoves.of_moves
      (WHT.tab_mul HW (Dom.self N) hw.fst.anyCost hw.snd.anyCost) hc.dom))
  let U (i : ι) : T (p (a (c cl)) sc) := (Tape.tab (N i) (D i),(N i:ℂ))
  have G0 := FreeReads.extend B U
  have G := FreeReads.scan (B.extend _ U) n
  have hh' := hc.transfer (G.next G0)
  have hk := Moves.transfer (newestMoves B U (W:=fun _ => 0)) G
  have hn := hc.dims.num.transfer G0
  have HL := scanIndex hn
  have HS := Can.pick (n:=fun i : During n => N i.i) (t:=c cl)
    (fun i => D i.i) hk.fst HL.toMoves (fun i => by
      have := hc.volume_ge i.i; have := i.hj; omega)
  have hd := (hh'.chirp_moves r (hp.transfer (G.next G0)) HL).mul
    ((hk.snd.inv fun i => Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hc.volume_pos i.i))).mul HS)
  exact (hP.pair (MethodMoves.of_moves hc.sizeL.numeralM hc.dom)).bind
    (MethodMoves.of_moves (arrayNow hn _ (hd.congr fun i =>
      bluestein_freq _ _ (hc.dims.pos i.i) (hc.volume_ge i.i) r _ _ i.hj)) (Dom.self n))
end ChirpCtx

variable {cl : Paint} {x : ι → Line}


structure FourierKernel (method : FourierMethod) (m : Bool) (z : ℝ) : Prop where
  volumeWord : ∀ {ι : Type U} {b : Bench m ι} {S n}, b.LenCtx S n →
    b.WordIn S fun i => method.volume (n i)
  cutoffWord : ∀ {ι : Type U} {b : Bench m ι} {S n}, b.LenCtx S n →
    b.WordIn S fun i => if method.large (n i) then 0 else 1
  chirpRoot : ∀ {ι : Type U} {b : Bench m ι} {S n N}, b.ChirpCtx method n S N →
    b.PolyMoves S sc fun i => root (2*n i)
  frequency : ∀ {ι : Type U} {b : Bench m ι} {S n N} {cl : Paint} {x : ι→Line},
    b.ChirpCtx method n S N → (r : Bool) →
    b.MethodMoves method z n (a (c cl)) (fun i => Tape.tab (N i) (x i)) →
    b.MethodMoves method z n (a (c cl)) (fun i => Tape.tab (N i) (freq (N i) (signedRoot r (N i)) (x i)))
open Finset
lemma PolyMoves.naive_freq (h : b.FreeWord N)
    {x : ι→Line} {cl} (hx : b.PolyMoves N (a (c cl)) fun i => Tape.tab (N i) (x i))
    {z : ι→ℂ} (hz : b.PolyMoves N sc z) :
    b.PolyMoves N (a (c cl)) fun i => Tape.tab (N i) (freq (N i) (z i) (x i)) := by
  have F := FreeReads.scan b N
  have hj := scanIndex (h.grain N)
  let K (d : During N) := N d.i
  let V (d : During N) (k : ℕ) : T (p (c cl) sc) :=
    (∑ k' ∈ range k, (z d.i^d.j)^k'*x d.i k', (z d.i^d.j)^k)
  have hk : (b.scan N).WordIn K K := (h.transfer F).grain _
  have G := FreeReads.climbs (b.scan N) K V
  have st := PolyMoves.token (b.scan N) K K V
  have hw := (powByBits hj hj (Small.self N).during (fun _ => Nat.lt_two_pow_self) (hz.transfer F)).transfer G
  have hxk := PolyCan.pick (t:=c cl) (v:=fun (e : During K) k => x e.i.i k) (n:=fun e : During K => N e.i.i)
    (hx.transfer (G.next F)) (climbIndex hk V).dry During.hj
  refine tabPoly (h.grain N) (Small.self N) _ (((loopPoly hk (Small.self K) V
    ((PolyCan.zero.pair PolyCan.one).congr fun d => by simp [V])
    (((st.fst.add (st.snd.mul hxk)).pair (st.snd.mul hw)).congr fun e =>
      Prod.ext (sum_range_succ ..).symm (pow_succ ..).symm)).fst).congr fun d => ?_)
  show ∑ k ∈ range (N d.i), (z d.i^d.j)^k*x d.i k = ∑ k ∈ range (N d.i), z d.i^(d.j*k)*x d.i k
  exact sum_congr rfl fun k _ => by rw [← pow_mul]
lemma FourierKernel.largeMoves (K : FourierKernel.{U} method m zE) (h : b.LenCtx S n) (g : ∀ i,method.large (n i))
    (hz : b.PolyMoves S sc fun i => root (method.modulus (n i))) (r : Bool)
    {x : ι→Line} {cl} (hx : b.Moves (fun _ => 0) (a (c cl)) fun i =>
      Tape.tab (n i) (x i)) :
    b.MethodMoves method zE n (a (c cl)) fun i =>
      Tape.tab (n i) (freq (n i) (signedRoot r (n i)) (x i)) := by
  let N i := method.volume (n i)
  have F := FreeReads.extend b N (t:=w)
  have hh : (b.extend w N).ChirpCtx method n S N :=
    ⟨h.transfer F,g,hz.transfer F,fun i => rfl,⟨(newestMoves b N (t:=w)).toPoly _,(K.volumeWord h).small⟩⟩
  exact (MethodMoves.of_dry (method:=method) h g (K.volumeWord h).dry).bind (hh.bluestein_moves (K.chirpRoot hh) (fun ctx => K.frequency ctx) r (hx.transfer F))
lemma FourierKernel.moves (K : FourierKernel.{U} method m zE) (h : b.LenCtx (fun i => axisBudget (n i)) n)
    (hz : b.Moves (fun _ => 0) sc fun i => root (method.modulus (n i)))
    (r : Bool) {x : ι→Line} {cl} (hx : b.Moves (fun _ => 0) (a (c cl)) fun i =>
      Tape.tab (n i) (x i)) :
    b.MethodMoves method zE n (a (c cl)) fun i => Tape.tab (n i) (freq (n i) (signedRoot r (n i)) (x i)) := by
  let f (i : ι) := if method.large (n i) then 0 else 1
  obtain ⟨d,hd⟩ := (K.cutoffWord h).dry
  have Fy := FreeReads.along b (Subtype.val (p:=fun i => f i = 0))
  have Fn := FreeReads.along b (Subtype.val (p:=fun i => f i ≠ 0))
  have hl := K.largeMoves (h.transfer Fy) (fun i => by
      by_contra k; have hi : f i.val=0 := i.property; simp [f,k] at hi)
    ((hz.transfer Fy).toPoly _) r (hx.transfer Fy)
  have hp : ∀ i : {i // f i ≠ 0}, ¬ method.large (n i.val) := fun i g => i.property (by simp [f,g])
  have H := h.transfer Fn
  obtain ⟨k,hk⟩ := PolyMoves.naive_freq H.num ((hx.transfer Fn).toPoly _) (signP r H.pos
    ((hz.transfer Fn).toPoly (fun i => n i.val) |>.congr
      (y':=fun i => root (n i.val)) fun i => by rw [FourierMethod.modulus,ite_eq_right (hp i)]))
  exact Can.Within.testz (fun h i => methodBudget_deg (n i) h) (n := f)
    ⟨d, Can.mono hd fun i => (Nat.le_add_left _ _).trans (methodBudget_left _ d)⟩ hl
    ⟨k, Can.mono hk fun i => by change _ ≤ method.budget zE k (n i.val); unfold FourierMethod.budget; rw [ite_eq_right (hp i)]; exact Nat.le_add_left _ _⟩
lemma FourierKernel.transform (K : FourierKernel.{U} method m zE) (h : b.FreeWord N) (g : ∀ i, 0<N i)
    (hz : b.Moves (fun _ => 0) sc fun i => root (method.modulus (N i)))
    (r : Bool) {x : ι→Line} {cl} (hx : b.MethodMoves method zE N (a (c cl)) fun i =>
      Tape.tab (N i) (x i)) :
    b.MethodMoves method zE N (a (c cl)) fun i => Tape.tab (N i) (freq (N i) (signedRoot r (N i)) (x i)) := by
  let V (i : ι) : T (a (c cl)) := Tape.tab (N i) (x i)
  have F := FreeReads.extend b V (t:=a (c cl))
  have hN : (b.extend _ V).FreeWord N := h.transfer F
  obtain ⟨hu,hk⟩ := hN.axisBudget_moves g
  have H := FreeReads.extend (b.extend _ V) (fun i => axisBudget (N i)) (t:=w)
  exact hx.bind ((MethodMoves.of_moves (method:=method) hu (Dom.self N)).bind (K.moves hk ((hz.transfer F).transfer H) r
    ((newestMoves (W:=fun _ => 0) b V (t:=a (c cl))).transfer H)))

end
section
open RAM Ty Modulus Spectral Finset
variable {ι : Type U} {κ : Type V} {b : Bench true ι} {n N : ι→ℕ} {zE : ℝ}
def convLen (n : ℕ) := 2*n-1
def padLine (n : ℕ) (x : Line) : Line := fun j => if j<n then x j else 0
lemma freq_mul (n : ℕ) (u c : ℂ) (f g : Line) (i : ℕ) :
    freq n u (fun j => c*(f j*g j)) i = c*freq n u (fun j => g j*f j) i := by
  simp only [freq,mul_sum]; exact sum_congr rfl fun _ _ => by ring
lemma freq_pad_conv {n : ℕ} (hn : 0<n) (x y : Line) :
    Tape.tab (2*n-1) (freq (2*n-1) (signedRoot true (2*n-1)) fun j => ((2*n-1:ℕ):ℂ)⁻¹*
      (freq (2*n-1) (signedRoot false (2*n-1)) (padLine n x) j*freq (2*n-1) (signedRoot false (2*n-1)) (padLine n y) j)) =
    ⟨2*n-1,conv n (front n x) (front n y)⟩ := by
  refine congrArg (Tape.mk _) (funext fun k => ?_)
  have hk := k.isLt
  refine ((freq_mul ..).trans (cyc_formula (primitive_pr _ (by omega) false) _ _ hk)).trans ?_
  calc cyclic (2*n-1) (padLine n y) (padLine n x) k
      = ∑ r ∈ range n, ∑ s ∈ range n, if r+s=k then x r*y s else 0 := by
        unfold cyclic
        rw [← range_pad n (2*n-1) (by omega)]
        refine sum_congr rfl fun r _ => ?_
        by_cases hr : r<n
        · rw [ite_eq_left hr,show padLine n x r = x r from ite_eq_left hr]
          by_cases hi : r ≤ k
          · simp only [show ∀ s, r+s=(k:ℕ) ↔ s=k-r from fun s => by omega,sum_ite_eq',mem_range,
              padLine,predAt,ite_eq_left hi]
            split_ifs <;> ring
          · have h1 : ∀ s, ¬ r+s=(k:ℕ) := fun s => by omega
            have h2 : ¬ (k:ℕ)+(2*n-1)-r < n := by omega
            simp only [padLine,predAt,ite_eq_right hi,h1,h2,↓reduceIte,zero_mul,sum_const_zero]
        · rw [ite_eq_right hr,show padLine n x r = 0 from ite_eq_right hr,mul_zero]
    _ = _ := by simp only [sum_range]; rfl
lemma methodCross_moves {method : FourierMethod} (h : b.FreeWord N) {u : ι→ℂ} {x y : ι→Line}
    (hP : b.MethodMoves method zE N (p sc (p (a (c .left)) (a (c .right)))) fun i =>
      (u i,Tape.tab (N i) (x i),Tape.tab (N i) (y i))) :
    b.MethodMoves method zE N (a (c .both)) fun i => Tape.tab (N i) fun j => u i*(x i j*y i j) := by
  let P (i : ι) : T (p sc (p (a (c .left)) (a (c .right)))) := (u i,Tape.tab (N i) (x i),Tape.tab (N i) (y i))
  have hN : (b.extend _ P).FreeWord N := h.transfer (FreeReads.extend b P)
  have H := (newestMoves (W:=fun _ => 0) b P).transfer (FreeReads.scan _ N)
  have k := (scanIndex hN).toMoves
  exact hP.bind (MethodMoves.of_moves (arrayNow (t:=c .both) hN (fun i j => u i*(x i j*y i j)) (H.fst.mul (cl:=.both) (Can.cross
    (Can.pick (t:=c .left) (n:=fun d : During N => N d.i) (fun d j => x d.i j) H.snd.fst k During.hj)
    (Can.pick (t:=c .right) (n:=fun d : During N => N d.i) (fun d j => y d.i j) H.snd.snd k During.hj))))
    (Dom.self N))
end
section
open RAM Ty Modulus Spectral ReelKit
variable {ι : Type U} {κ : Type*} {m : Bool} {b : Bench m ι} {zE : ℝ}
  {n : ι→ℕ} {t : Ty}

abbrev Sizes := {n : ℕ // 0<n}
abbrev entry : Sizes→ℕ := Subtype.val
structure CostWitness where
  d : ℕ
  c : ℕ
  p : ℕ
def FourierMethod.stage (method : FourierMethod) (z : ℝ) (a : CostWitness) (n : ℕ) :=
  a.c*(method.budget z a.d n+1)
def FourierMethod.total (method : FourierMethod) (z : ℝ) (a b : CostWitness) (N : ℕ→ℕ) (n : ℕ) :=
  method.stage z a (N n)+1+method.stage z b (N n)
variable {method : FourierMethod}
lemma MethodMoves.ration {x : ι→T t} (h : b.MethodMoves method zE n t x) :
    ∃ (s : Prog m b.tray t) (a : CostWitness), ∀ i,
      (run s (b.env i)).OK (x i) (method.stage zE a (n i)) ((b.size i+2)^a.p) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨s,c,p,hc⟩ := Can.unfold_bound hd
  exact ⟨s,⟨d,c,p⟩,hc⟩


def lengthOnly : Bench false Sizes := ⟨entry,w,entry⟩
lemma lengthOnly_word : lengthOnly.FreeWord entry := ⟨PolyCan.id,Small.self _⟩
structure FourierMethod.Preparation (method : FourierMethod) (z : ℝ) : Prop where
  order : ∀ {N : ℕ→ℕ}, (lengthOnly.FreeWord fun i => N (entry i)) →
    (∀ i : Sizes, 0<N (entry i)) →
    lengthOnly.MethodMoves method z (fun i => N (entry i)) w (fun i => method.modulus (N (entry i)))
  small : ∀ (N : Sizes→ℕ), (∀ i, 0 < N i) → ∀ d, Small N fun i => method.budget z d (N i)
lemma FourierMethod.modulusBound (method : FourierMethod) (n : ℕ) (hn : 0 < n) :
    0 < method.modulus n ∧ method.modulus n < 8*n^3 :=
  let ⟨hl, hu⟩ := method.volume_bounds n hn
  chosenModulus_bound (method.volume n) (method.order n) n hn hl hu

def FourierMethod.Receipt (method : FourierMethod) (zE : ℝ) (N : ℕ → ℕ) (b : CostWitness)
    (o : Prog false w w) (a : CostWitness) (c : ℕ) : Prop :=
  ∀ n,0<n →
      (run o n).val = method.modulus (N n) ∧ method.total zE a b N n + 10*(n+2) ≤ (n+2)^c ∧
      (run o n).peak ≤ (n+2)^c ∧ (run o n).valid ∧ 0 < method.modulus (N n) ∧
      method.modulus (N n) < 1024*N n^3 ∧ method.modulus (N n) ≤ (n+2)^c ∧
      ∀ (v : Tape ℂ) (r : Bill (Tape ℂ)), r.OK v (method.stage zE b (N n)) ((n+2)^b.p) →
        r.valid ∧ r.peak ≤ (n+2)^c ∧ (run o n).work+1+r.work ≤ method.total zE a b N n ∧ r.val = v
lemma FourierMethod.Preparation.assemble (prep : method.Preparation zE) {N : ℕ→ℕ} (hk : lengthOnly.FreeWord fun i => N (entry i))
    (h : ∀ n,0<n → 0<N n ∧ N n ≤ 2*n) (b : CostWitness) :
    ∃ (o : Prog false w w) (a : CostWitness) (c : ℕ), method.Receipt zE N b o a c := by
  obtain ⟨o,a,ho⟩ := (prep.order hk (fun i => (h _ i.2).1)).ration
  let M i := N (entry i)
  have g : Small entry M := ((Small.const _ 2).mul (Small.self _)).mono fun i => (h _ i.2).2
  have H (a : CostWitness) : Small entry (fun i => method.stage zE a (M i)) :=
    (Small.const _ a.c).mul (((prep.small M (fun i => (h _ i.property).1) a.d).trans g).add
      (Small.const _ 1))
  have hu := (Small.self entry).add (Small.const _ 2)
  have hp := ((Small.const _ 8).mul (g.pow 3)).mono
    (fun i => (method.modulusBound _ (h _ i.property).1).2.le)
  obtain ⟨c,hc⟩ := ((((((H a).add (Small.const _ 1)).add (H b)).add ((Small.const _ 10).mul hu)).max
    (hu.pow a.p)).max (hu.pow b.p)).max hp
  refine ⟨o,a,c,fun n hn => ?_⟩
  have hx : max (max (max (method.total zE a b N n + 10*(n+2)) ((n+2)^a.p)) ((n+2)^b.p)) (method.modulus (N n)) ≤
      (n+2)^c := hc ⟨n,hn⟩
  have h1 := max_le_iff.mp hx
  have h2 := max_le_iff.mp h1.1
  have h3 := max_le_iff.mp h2.1
  have Ho := ho ⟨n,hn⟩
  have HH := method.modulusBound _ (h n hn).1
  exact ⟨Ho.result,h3.1,Ho.bound.trans h3.2,Ho.valid,HH.1,HH.2.trans_le (by omega),h1.2,
    fun v r hr => ⟨hr.valid,hr.bound.trans h2.2,add_le_add (add_le_add_left Ho.time 1) hr.time,hr.result⟩⟩

def FourierMethod.inputs (method : FourierMethod) : Bench false (Sizes×Line) :=
  ⟨fun i => entry i.1,dftInKind,fun i =>
    (entry i.1, root (method.modulus (entry i.1)),Tape.tab (entry i.1) i.2)⟩
lemma FourierKernel.dftSolver (K : FourierKernel.{0} method false zE) : ∃ (s : Prog false dftInKind dftOutKind) (a : CostWitness),
    ∀ (n : ℕ),0<n → ∀ x : Vec n,
    (run s (n, root (method.modulus n), (⟨n,x⟩ : Tape ℂ))).OK
      (⟨n, dft n x⟩ : Tape ℂ) (method.stage zE a n) ((n+2)^a.p) := by
  have ht : method.inputs.Moves (fun _ => 0) dftInKind method.inputs.env := Can.id
  obtain ⟨s,a,ha⟩ := (K.transform (show method.inputs.FreeWord fun i => entry i.1 from ⟨ht.fst.toPoly _,Small.self _⟩)
    (fun i => i.1.property) ht.snd.fst false (x:=Prod.snd) (cl:=Paint.left)
    (MethodMoves.of_moves ht.snd.snd (Dom.const _ 0))).ration
  refine ⟨s,a,fun n hn x => ?_⟩
  specialize ha ((⟨n,hn⟩:Sizes),extendLine x)
  change (run s (n,root (method.modulus n),(⟨n,front n (extendLine x)⟩:Tape ℂ))).OK
    (⟨n,front n (freq n (signedRoot false n) (extendLine x))⟩ : Tape ℂ) _ _ at ha
  rw [← dft_front n,front_exact] at ha
  exact ha
lemma FourierKernel.convolutionSolver (kernel : FourierKernel.{0} method true zE) : ∃ (s : Prog true convInKind convOutKind) (a : CostWitness),
    ∀ n,0<n → ∀ x y : Vec n,
    (run s (n,root (method.modulus (convLen n)),(⟨n,x⟩ : Tape ℂ),(⟨n,y⟩ : Tape ℂ))).OK
      (⟨2*n-1,conv n x y⟩ : Tape ℂ) (method.stage zE a (convLen n)) ((n+2)^a.p) := by
  let K : Bench true (Sizes×Line×Line) := ⟨fun i => i.1.val,convInKind,fun i =>
    (i.1.val,root (method.modulus (convLen i.1.val)),Tape.tab i.1.val i.2.1,Tape.tab i.1.val i.2.2)⟩
  have ht : K.Moves (fun _ => 0) convInKind K.env := Can.id
  let N (i : Sizes×Line×Line) := convLen i.1.val
  have hN : K.FreeWord N := ((WordIn.wc 2).mul (⟨ht.fst.toPoly _,Small.self _⟩ : K.FreeWord fun i => i.1.val)).sub (WordIn.wc 1)
  have gN : ∀ i, 0<N i := fun i => by have := i.1.property; show 0<2*_-1; omega
  have F (cl : Paint) (v : Sizes×Line×Line → Line)
      (hv : K.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab i.1.val (v i)) :=
    kernel.transform hN gN ht.snd.fst false (MethodMoves.of_moves (arrayNow (t:=c cl) hN (fun i => padLine i.1.val (v i))
      (pick_all (t:=c cl) (n:=fun d : During N => d.i.1.val) (fun d j => v d.i j) (hv.transfer (FreeReads.scan K N)) (scanIndex hN))) (Dom.self N))
  have hP := (MethodMoves.of_moves (hN.numeralM.inv fun i => Nat.cast_ne_zero.mpr (gN i).ne') (Dom.self N)).pair
    ((F _ (fun i => i.2.1) ht.snd.snd.fst).pair (F _ (fun i => i.2.2) ht.snd.snd.snd))
  obtain ⟨s,a,ha⟩ := (kernel.transform hN gN ht.snd.fst true (methodCross_moves hN hP)).ration
  refine ⟨s,a,fun n hn x y => ?_⟩
  rw [← front_exact x,← front_exact y,← freq_pad_conv hn]
  exact ha (⟨n,hn⟩,extendLine x,extendLine y)
theorem FourierKernel.dftProgram (kernel : FourierKernel.{0} method false zE)
    (prep : method.Preparation zE) : ∃ order solve a b,
    DFTProgram order solve (method.total zE a b id) ∧
    ∀ n, 0<n → (run order n).val = method.modulus n := by
  obtain ⟨s,b,hs⟩ := kernel.dftSolver
  obtain ⟨o,a,c,hc⟩ := prep.assemble (N:=id) lengthOnly_word (fun n h => ⟨h,show n ≤ 2*n by omega⟩) b
  refine ⟨o,s,a,b,⟨c,fun n hn => ?_⟩,fun n hn => (hc n hn).1⟩
  obtain ⟨he,h1,h2,h3,h4,h5,h6,h7⟩ := hc n hn
  dsimp only
  rw [he]
  exact ⟨h1,h2,h3,h4,h5,h6,fun x => h7 _ _ (hs n hn x)⟩
theorem FourierKernel.convolutionProgram (kernel : FourierKernel.{0} method true zE)
    (prep : method.Preparation zE) : ∃ order solve a b,
    ConvProgram order solve (method.total zE a b convLen) ∧
    ∀ n, 0<n → (run order n).val = method.modulus (convLen n) := by
  obtain ⟨s,b,hs⟩ := kernel.convolutionSolver
  obtain ⟨o,a,c,hc⟩ := prep.assemble (N:=convLen) (((WordIn.wc 2).mul lengthOnly_word).sub (WordIn.wc 1))
    (fun n h => by unfold convLen; omega) b
  refine ⟨o,s,a,b,⟨c,fun n hn => ?_⟩,fun n hn => (hc n hn).1⟩
  obtain ⟨he,h1,h2,h3,h4,h5,h6,h7⟩ := hc n hn
  dsimp only
  rw [he]
  exact ⟨h1,h2,h3,h4,h5,h6,fun x y => h7 _ _ (hs n hn x y)⟩


end
end Bench
end
end OAI.PowerSaving.RAM
namespace OAI.PowerSaving
open RAM Bench Modulus ReelKit Filter Asymptotics Real
noncomputable section
namespace Timing
abbrev logN (n : ℕ) : ℝ := log (n:ℝ)
abbrev logLogN (n : ℕ) : ℝ := log (logN n)
lemma logN_tendsto : Tendsto logN atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
lemma logLogN_tendsto : Tendsto logLogN atTop atTop := Real.tendsto_log_atTop.comp logN_tendsto
lemma log2_min : 2/3 ≤ log (2:ℝ) := by
  have hh := le_log_one_add_of_nonneg (show (0:ℝ)≤1 by norm_num)
  norm_num at *
  exact hh
def targetTime (zE : ℝ) (n : ℕ) := (n:ℝ)*(logN n)^zE*logLogN n^2

open AxisTensor in
theorem batch_axis_count : ∀ᶠ n : ℕ in atTop,
    (((largeModulusAxes n).l : ℝ)+1) * logLogN n ≤ 20*logN n := by
  filter_upwards [eventually_gt_atTop (0:ℕ), logN_tendsto.eventually_ge_atTop 1]
    with n hn hX
  let B := axisBudget n
  let x := largeOddPart n
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hG : GreedyState (2*n) (largePrimeSearchLimit n+1) x (LargePrime B) :=
    greedySelected_state _ (fun _ hp => hp.2) (by omega) _
  have hp : B^x.l ≤ 2*n := (extent_lower_pow x.q B x.l (fun j hj => (hG.vars j hj).1.1)).trans
    (by rw [← hG.square.agrees]; exact hG.top)
  have hB : 0 < B := by simp [B, axisBudget]
  have hBR : 0 < (B:ℝ) := by exact_mod_cast hB
  have hlog2 : log (2:ℝ) ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hnB : n ≤ 2^B := by have := axisBudget_above n; dsimp [B]; omega
  have hnBR : (n:ℝ) ≤ (2:ℝ)^B := by exact_mod_cast hnB
  have hXB := log_le_log hnR hnBR
  rw [log_pow] at hXB
  have hXB' : logN n ≤ (B:ℝ) := by
    exact hXB.trans (by simpa using mul_le_mul_of_nonneg_left hlog2 hBR.le)
  have hYB := log_le_log (by linarith : 0 < logN n) hXB'
  have hpR : (B:ℝ)^x.l ≤ 2*(n:ℝ) := by exact_mod_cast hp
  have hx := log_le_log (by positivity : 0 < (B:ℝ)^x.l) hpR
  rw [log_pow, log_mul (by norm_num) hnR.ne'] at hx
  have hmain := mul_le_mul_of_nonneg_left hYB (Nat.cast_nonneg x.l : (0:ℝ) ≤ x.l)
  have hy := log_le_sub_one_of_pos (by linarith : 0 < logN n)
  change ((↑(x.l + 1) : ℝ)+1)*logLogN n ≤ _
  push_cast
  dsimp [logLogN,logN] at *
  nlinarith only [hmain,hx,hy,hlog2,hX]

open AxisTensor in
theorem paddedBatch_volume_eventually : ∀ᶠ n : ℕ in atTop,
    (extent (paddedBatchAxes n) (largeModulusAxes n).l : ℝ) ≤ 37*n := by
  filter_upwards [batch_axis_count, eventually_gt_atTop (0:ℕ), logN_tendsto.eventually_ge_atTop 1,
    logLogN_tendsto.eventually_ge_atTop 11100] with n hc hn hX hY
  let B := axisBudget n
  let l := (largeOddPart n).l
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hB : 0 < B := by simp [B, axisBudget]
  have hBR : 0 < (B:ℝ) := by exact_mod_cast hB
  have hlog2 : log (2:ℝ) ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hnB : n ≤ 2^B := by have := axisBudget_above n; dsimp [B]; omega
  have hXB := log_le_log hnR (show (n:ℝ) ≤ (2:ℝ)^B by exact_mod_cast hnB)
  rw [log_pow] at hXB
  have hXB' : logN n ≤ (B:ℝ) := hXB.trans (by simpa using mul_le_mul_of_nonneg_left hlog2 hBR.le)
  have hl : ((l:ℝ)+2) * logLogN n ≤ 20 * logN n := by
    have e : ((largeModulusAxes n).l : ℝ) = l + 1 := by
      simp [l, largeModulusAxes, PrimeList.pushQ]
    rw [e] at hc; linarith
  have hY0 : 0 < logLogN n := by linarith
  have ht : (l:ℝ) * 15 / B ≤ 1/37 := by
    rw [div_le_iff₀ hBR]
    have h1 : (l:ℝ) * logLogN n ≤ 20 * B := by nlinarith
    have h2 : (l:ℝ) * 11100 ≤ 20 * B := by
      have := mul_le_mul_of_nonneg_left hY (Nat.cast_nonneg l : (0:ℝ) ≤ l); linarith
    nlinarith
  have ht0 : 0 ≤ (l:ℝ) * 15 / B := by positivity
  have hexp : Real.exp ((l:ℝ) * 15 / B) ≤ 37/36 := by
    have h := Real.add_one_le_exp (-((l:ℝ) * 15 / B))
    rw [Real.exp_neg] at h
    have hpos := Real.exp_pos ((l:ℝ) * 15 / B)
    rw [le_inv_comm₀ (by linarith) hpos] at h
    refine h.trans ?_
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc (extent (paddedBatchAxes n) (largeModulusAxes n).l : ℝ)
      ≤ 36*Real.exp ((l:ℝ) * 15 / B)*n := paddedBatch_volume_exp n hn
    _ ≤ 36*(37/36)*n := by gcongr
    _ = 37*n := by ring

lemma dyadic_order_lim (n k : ℕ) (C : ℝ) (hC : 1 ≤ C)
    (ht : 1 ≤ logN n) (hu : 1 ≤ logLogN n)
    (h : (2:ℝ)^k ≤ C*logN n^2) : (k:ℝ) ≤ 3*C*logLogN n := by
  have H := log_le_log (by positivity : 0<(2:ℝ)^k) h
  have hx : 0<logN n := one_pos.trans_le ht
  rw [log_pow, log_mul (by linarith : C ≠ 0) (by positivity), log_pow] at H
  have hlog := log_le_sub_one_of_pos (show 0<C by linarith)
  have hbase := mul_le_mul_of_nonneg_left log2_min (Nat.cast_nonneg (α := ℝ) k)
  have hscale := mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hu)
  dsimp [logLogN] at hscale ⊢
  push_cast at H
  nlinarith only [H, hlog, hbase, hscale, hC]
lemma envelope_le_scaled_rpow {l : ℕ} {z K a : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hK : 1 ≤ K) (ha : 0 ≤ a)
    (hl : (l:ℝ)+1 ≤ K*a) : (envelope z l : ℝ) ≤ 2*K*a^z := by
  have hl0 : (1:ℝ) ≤ (l:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
  calc
    _ ≤ 2*((l:ℝ)+1)^z := natCeil_le_double (one_le_rpow hl0 hz)
    _ ≤ 2*(K*a)^z := mul_le_mul_of_nonneg_left
      (rpow_le_rpow (zero_le_one.trans hl0) hl hz) zero_le_two
    _ = 2*(K^z*a^z) := by rw [mul_rpow (zero_le_one.trans hK) ha]
    _ ≤ _ := by
      have hKz : K^z ≤ K := by simpa using rpow_le_rpow_of_exponent_le hK hz1
      calc
        _ ≤ 2*(K*a^z) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hKz (rpow_nonneg ha _)) zero_le_two
        _ = _ := by ring
section Chain
variable (n N : ℕ) (hn : 0<n) (h : n≤N) (hk : N ≤ 2*n) (ht : 1≤logN n) (hu : 1 ≤ logLogN n) {zE : ℝ}
include hn h hk ht
lemma axisBudget_lim :
    (axisBudget N:ℝ) ≤ 10 * logN n := by
  let k := Nat.log 2 (2*N)
  have H : 2^k ≤ 2*N := Nat.pow_log_le_self _ (by omega)
  have H0 : 2^k ≤ 4*n := by omega
  have he : 0<(n:ℝ) := by exact_mod_cast hn
  have HH := log_le_log (by positivity : 0<(2:ℝ)^k)
    (show (2:ℝ)^k ≤ 4*n by exact_mod_cast H0)
  rw [log_pow,log_mul (by norm_num) he.ne'] at HH
  have H4 := log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)
  have H5 := mul_le_mul_of_nonneg_left log2_min (show (0:ℝ) ≤ k by positivity)
  change (((k+1:ℕ):ℝ)) ≤ _
  push_cast
  unfold logN at *
  linarith
lemma sieveOrder_pow_lim {o k a : ℕ} {C : ℝ}
    (hpow : 2^o ≤ k * primeSearchBound (a * axisBudget N))
    (hC : (k:ℝ) * (16*(10*a+4))^2 ≤ C) : (2:ℝ)^o ≤ C*logN n^2 := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
  rw [mul_assoc, ← mul_pow, mul_assoc]
  refine (show (2:ℝ)^o ≤ (k:ℝ) * (16*((a:ℝ)*axisBudget N+4))^2
    by exact_mod_cast hpow).trans ?_
  gcongr
  nlinarith only [ht, mul_le_mul_of_nonneg_left (axisBudget_lim n N hn h hk ht)
    (Nat.cast_nonneg (α := ℝ) a), Nat.cast_nonneg (α := ℝ) a]


end Chain

lemma log_pow_le_rpow {v : ℕ→ℝ} (h : Tendsto v atTop atTop) (d : ℕ) {p c : ℝ} (hp : 0<p) (hc : 0<c) :
    ∀ᶠ n in atTop, log (v n)^d ≤ c*v n^p := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop (d:ℝ) hp).comp_tendsto h).def hc,
    h.eventually_ge_atTop 1] with n hn he
  rwa [Function.comp_apply, Function.comp_apply, rpow_natCast, Real.norm_of_nonneg (pow_nonneg
    (Real.log_nonneg he) _), Real.norm_of_nonneg (rpow_nonneg (by linarith) _)] at hn
lemma logPow_eventually (K : ℝ) (d : ℕ) : ∀ᶠ n : ℕ in atTop, K*logN n^d ≤ n ∧ 0<n ∧ 1 ≤ logN n := by
  have hK : 0 < max K 1 := lt_max_of_lt_right one_pos
  filter_upwards [log_pow_le_rpow (v:=fun n : ℕ => (n:ℝ)) tendsto_natCast_atTop_atTop d (p:=1) one_pos (inv_pos.2 hK),
    eventually_gt_atTop 0,logN_tendsto.eventually_ge_atTop 1] with n hh hn ht
  rw [rpow_one] at hh
  refine ⟨?_,hn,ht⟩
  calc K*logN n^d ≤ max K 1*((max K 1)⁻¹*n) :=
        mul_le_mul (le_max_left _ _) hh (pow_nonneg (by linarith) _) hK.le
    _ = n := by rw [← mul_assoc,mul_inv_cancel₀ hK.ne',one_mul]
variable {N : ℕ→ℕ} {zE : ℝ}
theorem batchOrder_pow_lim (n N : ℕ) (hn : 0 < n) (h : n ≤ N) (hk : N ≤ 2*n)
    (ht : 1 ≤ logN n) : (2:ℝ)^batchOrder N ≤ 5000000 * logN n^2 := by
  apply sieveOrder_pow_lim n N hn h hk ht (k := 32) (a := 2) _ (by norm_num)
  have horder := largeAxisLogBound_pow N
  rw [batchOrder, pow_add, two_mul, ← largePrimeSearchLimit]
  omega
theorem batchLargeLen_eventually {N : ℕ → ℕ} (h : ∀ n, n ≤ N n ∧ N n ≤ 2*n) :
    ∀ᶠ n in atTop, IsBatchLargeLen (N n) := by
  filter_upwards [logPow_eventually 5000000 2] with n ⟨bound,hn,ht⟩
  have H := (batchOrder_pow_lim n (N n) hn (h n).1 (h n).2 ht).trans bound
  exact (show 2^batchOrder (N n) ≤ n by exact_mod_cast H).trans (h n).1


lemma polylog_ev (h : ∀ n:ℕ,n ≤ N n ∧ N n ≤ 2*n) (d : ℕ) :
    ∀ᶠ n in atTop, ((axisBudget (N n):ℝ)+2)^d ≤ n := by
  filter_upwards [logPow_eventually (12^d) d] with n ⟨hh,hn,ht⟩
  have hh1 := axisBudget_lim n (N n) hn (h n).1 (h n).2 ht
  calc _ ≤ (12*logN n)^d := by gcongr; linarith
    _ = 12^d*logN n^d := mul_pow ..
    _ ≤ n := hh
lemma twoStageCost_isBigO {B : ℕ → ℕ → ℕ} {bound : ℕ → ℝ}
    (hb : ∀ d, (fun n : ℕ => ((B d n + 1 : ℕ) : ℝ)) =O[atTop] bound)
    (a b : CostWitness) :
    (fun n : ℕ => ((a.c*(B a.d n+1)+1+b.c*(B b.d n+1):ℕ):ℝ)) =O[atTop] bound := by
  have one : (fun _ : ℕ => (1:ℝ)) =O[atTop] bound := (isBigO_of_le _ fun n => by
    rw [norm_one, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Nat.le_add_left 1 (B 0 n)).trans (hb 0)
  refine ((((hb a.d).const_mul_left (a.c:ℝ)).add one).add
    ((hb b.d).const_mul_left (b.c:ℝ))).congr_left fun n => ?_
  push_cast
  ring

end Timing
end
end OAI.PowerSaving
namespace OAI.PowerSaving.Timing
open RAM Bench Modulus ReelKit Filter Asymptotics Real
noncomputable section

theorem envelope_of_axis_count {axes : ℕ → ℕ} {z : ℝ}
    (count : ∀ᶠ n in atTop, ((axes n:ℝ)+1)*logLogN n ≤ 20*logN n)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ∀ᶠ n in atTop, (envelope z (axes n) : ℝ) ≤ 40*(logN n / logLogN n)^z := by
  filter_upwards [count,
    logN_tendsto.eventually_ge_atTop 1, logLogN_tendsto.eventually_ge_atTop 1]
    with n hcount hX hY
  have hy : 0 < logLogN n := by linarith
  have hxy : 0 ≤ logN n / logLogN n := div_nonneg (by linarith) hy.le
  have hL : ((axes n):ℝ)+1 ≤ 20*(logN n / logLogN n) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hy).2 hcount
  simpa only [show (2*20 : ℝ) = 40 by norm_num] using
    envelope_le_scaled_rpow hz0 hz1 (by norm_num : (1:ℝ) ≤ 20) hxy hL
open AxisTensor in
theorem batch_group_envelope_sharp_eventually {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ∀ᶠ n in atTop, (envelope z (groupCount (largeModulusAxes n).l) : ℝ) ≤
      40*(logN n / logLogN n)^z := by
  apply envelope_of_axis_count _ hz0 hz1
  filter_upwards [batch_axis_count, logLogN_tendsto.eventually_ge_atTop 1] with n hc hy
  apply le_trans _ hc
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  gcongr
  exact_mod_cast Nat.div_le_self (largeModulusAxes n).l 2


end
end OAI.PowerSaving.Timing
namespace OAI.PowerSaving.Timing
open RAM Bench Modulus ReelKit Filter Asymptotics Real
noncomputable section
def loglogTime (d : ℕ) (z : ℝ) (n : ℕ) : ℝ :=
  (n:ℝ)*(logN n / logLogN n)^z*logLogN n^d

lemma loglogTime_ge_length (d : ℕ) {z : ℝ} (hz : 0 ≤ z) (n : ℕ)
    (hX : 1 ≤ logN n) (hY : 1 ≤ logLogN n) :
    (n:ℝ) ≤ loglogTime d z n := by
  have hy : 0 < logLogN n := by linarith
  have hxy : logLogN n ≤ logN n := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < logN n by linarith)]
  have hdiv : 1 ≤ logN n / logLogN n := (le_div_iff₀ hy).2 (by simpa using hxy)
  unfold loglogTime
  rw [mul_assoc]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _)
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hdiv hz) (one_le_pow₀ hY))

theorem methodBudget_isBigO_of_axis {method : FourierMethod} {N : ℕ → ℕ} {z : ℝ}
    {bound : ℕ → ℝ} (hN : ∀ n, n ≤ N n ∧ N n ≤ 2*n)
    (hlarge : ∀ᶠ n in atTop, method.large (N n))
    (hlen : ∀ᶠ n : ℕ in atTop, (n:ℝ) ≤ bound n) {C : ℝ}
    (haxis : ∀ᶠ n in atTop, (method.axisCost z (N n):ℝ) ≤ C*bound n) (d : ℕ) :
    (fun n : ℕ => ((method.budget z d (N n)+1:ℕ):ℝ)) =O[atTop] bound := by
  refine IsBigO.of_bound (C+4) ?_
  filter_upwards [haxis, hlarge, polylog_ev hN d, hlen, eventually_gt_atTop (0:ℕ)]
    with n hp hh hk he hn
  have he' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hx : (N n:ℝ) ≤ 2*n := by exact_mod_cast (hN n).2
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg ((Nat.cast_nonneg n).trans he)]
  unfold FourierMethod.budget
  rw [ite_eq_left hh, Nat.add_zero]
  push_cast
  linarith


variable {N : ℕ → ℕ} {zE : ℝ}


theorem loglogTime_eventually_eq (d : ℕ) (z : ℝ) :
    ∀ᶠ n : ℕ in atTop, loglogTime d z n =
      (n:ℝ)*(logN n)^z*(logLogN n)^((d:ℝ)-z) := by
  filter_upwards [logN_tendsto.eventually_ge_atTop 1,
    logLogN_tendsto.eventually_ge_atTop 1] with n hx hy
  have hx0 : 0 ≤ logN n := by linarith
  have hy0 : 0 < logLogN n := by linarith
  unfold loglogTime
  rw [Real.div_rpow hx0 hy0.le, Real.rpow_sub hy0, Real.rpow_natCast]
  ring
theorem loglogTime_reindex (d : ℕ) (z : ℝ) {N : ℕ → ℕ}
    (hN : ∀ n, n ≤ N n ∧ N n ≤ 2*n) :
    (fun n => loglogTime d z (N n)) =Θ[atTop] loglogTime d z := by
  let B (f g : ℕ → ℝ) := ∀ᶠ n in atTop, 0 < f n ∧ f n ≤ g n ∧ g n ≤ 2 * f n
  have logB {f g} (h : B f g) (h1 : ∀ᶠ n in atTop, 1 ≤ log (f n)) :
      B (fun n => log (f n)) (fun n => log (g n)) := by
    filter_upwards [h,h1] with n ⟨hp,hl,hu⟩ hx
    have H := log_le_log (hp.trans_le hl) hu
    rw [log_mul (by norm_num) hp.ne'] at H
    exact ⟨by linarith, log_le_log hp hl, by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]⟩
  have thetaB {f g} (h : B f g) : g =Θ[atTop] f := by
    constructor
    · apply IsBigO.of_bound 2
      filter_upwards [h] with n ⟨hp,hl,hu⟩
      simpa [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (hp.le.trans hl)] using hu
    · apply IsBigO.of_bound'
      filter_upwards [h] with n ⟨hp,hl,hu⟩
      simpa [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (hp.le.trans hl)] using hl
  have power {f g} (h : B f g) (p : ℝ) : (fun n => g n^p) =Θ[atTop] (fun n => f n^p) :=
    (thetaB h).rpow (h.mono fun n h => h.1.le.trans h.2.1) (h.mono fun n h => h.1.le)
  have base : B (fun n => (n:ℝ)) (fun n => (N n:ℝ)) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact_mod_cast (show 0 < n ∧ n ≤ N n ∧ N n ≤ 2*n from ⟨hn,hN n⟩)
  have first := logB base (logN_tendsto.eventually_ge_atTop 1)
  have second := logB first (logLogN_tendsto.eventually_ge_atTop 1)
  have hlim := tendsto_atTop_mono (fun n => (hN n).1) tendsto_id
  have eq : loglogTime d z =ᶠ[atTop] (fun n => (n:ℝ)*(logN n)^z*(logLogN n)^((d:ℝ)-z)) :=
    loglogTime_eventually_eq d z
  exact (eq.comp_tendsto hlim).isTheta.trans
    (((thetaB base).mul (power first z) |>.mul (power second ((d:ℝ)-z))).trans
      eq.isTheta.symm)


end
end OAI.PowerSaving.Timing


namespace OAI.PowerSaving
noncomputable section
open RAM Bench Modulus Filter Asymptotics Real Timing

lemma theta_lt_one : theta < 1 := by
  unfold theta
  rw [div_lt_one (log_pos (by norm_num [paperM]))]
  exact log_lt_log (by norm_num [paperMultiplier,paperM,paperDelta,paperW])
    (by norm_num [paperMultiplier,paperM,paperDelta,paperW])

lemma targetTime_le_eventually {zE p c : ℝ} (hp : zE < p) (hc : 0<c) :
    ∀ᶠ n in atTop, targetTime zE n ≤ c*((n:ℝ)*logN n^p) := by
  filter_upwards [log_pow_le_rpow logN_tendsto 2 (sub_pos.2 hp) hc,logN_tendsto.eventually_ge_atTop 1] with n h ht
  calc targetTime zE n ≤ n*logN n^zE*(c*logN n^(p-zE)) :=
        mul_le_mul_of_nonneg_left h (mul_nonneg (Nat.cast_nonneg _) (rpow_nonneg (by linarith) _))
    _ = c*((n:ℝ)*(logN n^zE*logN n^(p-zE))) := by ring
    _ = _ := by rw [← rpow_add (by linarith)]; ring_nf

lemma targetTime_nonneg (zE : ℝ) (n : ℕ) : 0 ≤ targetTime zE n :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (rpow_nonneg (log_natCast_nonneg n) _)) (sq_nonneg _)


lemma exists_exp {κ s : ℝ} (hκ1 : κ < 1) (hs : s < 1 - κ) :
    ∃ z, κ < z ∧ z < 1 ∧ z < 1 - s ∧ (κ < theta → z < theta) := by
  by_cases hθ : κ < theta
  · have := lt_min (show κ < 1 - s by linarith) hθ
    have := min_le_left (1 - s) theta; have := min_le_right (1 - s) theta; have := theta_lt_one
    exact ⟨(κ + min (1 - s) theta) / 2, by linarith, by linarith, by linarith, fun _ => by linarith⟩
  · have := lt_min (show κ < 1 - s by linarith) hκ1
    have := min_le_left (1 - s) 1; have := min_le_right (1 - s) 1
    exact ⟨(κ + min (1 - s) 1) / 2, by linarith, by linarith, by linarith, fun h => absurd h hθ⟩

end
end OAI.PowerSaving


namespace OAI.PowerSaving.RAM.Bench
open AxisTensor ReelKit Spectral Ty
noncomputable section
universe U
variable {ι : Type U} {m : Bool} {b : Bench m ι} {cl : Paint}
  {l : ι→ℕ} {r s : ι→Axes}
def padChart (r s : Axes) (l j : ℕ) : T dualWord :=
  (extent s l,padIndex r s l j)
theorem AxisCtx.padChart_moves (h : b.AxisCtx l r) (hs : b.AxisCtx l s)
    (hle : ∀ i j, j<l i → r i j≤s i j) :
    b.Moves (fun i => extent (r i) (l i)) (a dualWord) fun i =>
      Tape.tab (extent (r i) (l i)) (padChart (r i) (s i) (l i)) :=
  h.dualChart_moves hs (fun i => padIndex (r i) (s i)) (Can.wc 0)
    (fun d => (padIndex_lt ((h.good d.i.i).cut d.i.hj.le)
      (fun j hj => hle _ j (by have := d.i.hj; omega)) _ (h.smaller d)).le)
    fun _ hk hm hl => (hm.mul hk).add hl
end
end OAI.PowerSaving.RAM.Bench

section
namespace OAI.PowerSaving.RAM.Bench
open AxisTensor ReelKit Spectral Ty Finset
noncomputable section
universe U
variable {ι : Type U} {m : Bool} {b : Bench m ι} {cl : Paint}
  {l d : ι→ℕ} {r s : ι→Axes} {u : ι→ℕ→Reel}
  {z : ι→ℂ} {x : ι→Line}
theorem groupedPaddedFreq_moves_weighted_with {rt : ι → ℕ → ℕ} (hE : b.RateTableEngine rt)
    (hr : b.AxisCtx l r) (hs : b.AxisCtx l s)
    (hl : ∀ i,2≤l i) (hle : ∀ i j,j<l i → r i j≤s i j)
    (hc : ∀ i,CoprimeAxes (r i) (l i))
    (hz : ∀ i,PrimRoot (z i) (extent (r i) (l i)))
    (hN : b.FreeWord fun i => extent (r i) (l i))
    (hP : b.FreeWord fun i => extent (s i) (l i))
    (h : b.AxisReels (fun i => groupCount (l i)) d
      (fun i => groupedAxes (s i) (l i)) u)
    (hg : ∀ i j,j<groupCount (l i) →
      Creates (u i j) (groupedAxes (s i) (l i) j)
        (frame _ (groupedMatrices (s i)
          (fun k => paddedFourier (r i k) (axisRoot (z i) (extent (r i) (l i)) (r i k))) (l i) j)))
    (hI : b.HasI)
    (hx : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (extent (r i) (l i)) (x i))
    (cut : Option (FinishedPrefix b (fun i => groupCount (l i)) d u) := none) :
    b.Moves (fun i => extent (r i) (l i)+extent (s i) (l i)+
      scheduleFee (rt i) (groupedAxes (s i) (l i)) (groupCount (l i)) (selectedDepth cut i) (u i)) (a (c cl))
      fun i => Tape.tab (extent (r i) (l i)) (freq (extent (r i) (l i)) (z i) (x i)) := by
  let N i := extent (r i) (l i)
  let P i := extent (s i) (l i)
  let W i := N i+P i+scheduleFee (rt i) (groupedAxes (s i) (l i)) (groupCount (l i)) (selectedDepth cut i) (u i)
  let C i := crtIndex (r i) (l i)
  let J i := padIndex (r i) (s i) (l i)
  let X i := groupedMatrices (s i)
    (fun k => paddedFourier (r i k) (axisRoot (z i) (N i) (r i k))) (l i)
  let A i := groupedAxes (s i) (l i)
  let G i := groupCount (l i)
  let T i := AxisTensor.padLine (r i) (s i) (l i) (fun j => x i (C i j))
  have eqP (i : ι) : extent (A i) (G i)=P i := grouped_extent (s i) (hl i)
  have hC i : Reloc (N i) (C i) := crtIndex_reloc (hc i)
  have hJ (i : ι) (j : ℕ) (hj : j<N i) : J i j<P i :=
    padIndex_lt (hr.good i) (hle i) j hj
  have HN : Dom W N := Dom.of_le fun i => by unfold W; omega
  have HNP : Dom W (fun i => P i+N i) := Dom.of_le fun i => by unfold W; omega
  let Ch i : Ty.T (p (a dualWord) (a dualWord)) :=
    (Tape.tab (N i) (crtChart (r i) (l i)),Tape.tab (N i) (padChart (r i) (s i) (l i)))
  have hCh : b.Moves W (p (a dualWord) (a dualWord)) Ch :=
    ((hr.crtChart_moves hc).pair (hr.padChart_moves hs hle)).weaken HN
  refine Can.bind hCh ?_
  let B := b.extend _ Ch
  have E1 := FreeReads.extend b Ch
  have charts := newestMoves (W := fun _ => 0) b Ch
  have length := hN.transfer E1
  have crt := AxisReels.chartEntry _ length charts.fst
  have pad := AxisReels.chartEntry _ length charts.snd
  have packed := AxisReels.scatterMapped (C := J) (J := C) length (hP.transfer E1) pad crt
    (fun i j hj => (hC i).bd j hj) (hx.transfer E1)
  have hSow := packed.congr fun i => sow_padIndex (hr.good i) (hle i) (fun j => x i (C i j))
  apply AxisReels.mappedKron (cut := cut.map (fun c=>c.transfer E1)) (C := C) (J := J) (y := T) (hE.transfer E1) (h.transfer E1) (hI.transfer E1) X hg length crt pad hC
  · intro i j hj
    change J i j < extent (A i) (G i)
    rw [eqP]; exact hJ i j hj
  · exact HN
  · apply Dom.of_le
    intro i
    simp only [id_eq,selectedDepth_transfer]
    exact Nat.le_add_left _ _
  · exact (hSow.weaken HNP).congr fun i => by change Tape.tab (P i) (T i) = Tape.tab (extent (A i) (G i)) (T i); rw [eqP]
  · intro i j hj
    change idxApply (extent (A i) (G i)) (axisKron (A i) (X i) (G i)) (T i) (J i j) = _
    rw [eqP]
    have kernel : axisKron (A i) (X i) (G i) = axisKron (s i) (fun k => paddedFourier (r i k)
        (axisRoot (z i) (N i) (r i k))) (l i) :=
      funext fun a => funext fun b => groupedKron (hl i) (hs.good i) _ a b
    rw [kernel]
    exact (paddedKron_restrict (hr.good i) (hle i) (fun k => axisRoot (z i) (N i) (r i k))
      (fun k => x i (C i k)) hj).trans (crt_freq (hc i) (hz i) (x i) j hj)


end
end OAI.PowerSaving.RAM.Bench
end

namespace OAI.PowerSaving.RAM.Bench
open AxisTensor ReelKit Spectral Ty Finset
noncomputable section
universe U
variable {ι : Type U} {m : Bool} {b : Bench m ι} {cl : Paint}
  {l d : ι→ℕ} {r s : ι→Axes} {u : ι→ℕ→Reel}
  {z : ι→ℂ} {x : ι→Line}
theorem AxisCtx.extent_moves (h : b.AxisCtx l r) :
    b.Moves l w fun i => extent (r i) (l i) := by
  let f (i : ι) (j : ℕ) : T w := extent (r i) j
  have reads : (b.climbs l w f).FreeReads (b.scan l) id :=
    (FreeReads.climbs ..).select (climbIndex h.high f).toMoves
  have acc : (b.climbs l w f).FreeWord fun k => extent (r k.i) k.j :=
    ⟨(tokenNow b l f).toPoly _, h.extent_small⟩
  have step := acc.mul (h.part.transfer reads)
  simpa only [Finset.sum_const_zero, Nat.add_zero] using
    (repeatM (u := fun _ _ => 0) h.high f (WordIn.wc 1).toMoves step.toMoves)
theorem groupedPaddedFreq_of_axes_weighted_with {rt : ι → ℕ → ℕ} (hE : b.RateTableEngine rt)
    (hr : b.AxisCtx l r) (hs : b.AxisCtx l s)
    (hl : ∀ i,2≤l i) (hle : ∀ i j,j<l i → r i j≤s i j)
    (hc : ∀ i,CoprimeAxes (r i) (l i))
    (hz : ∀ i,PrimRoot (z i) (extent (r i) (l i)))
    (h : b.AxisReels (fun i => groupCount (l i)) d
      (fun i => groupedAxes (s i) (l i)) u)
    (hg : ∀ i j,j<groupCount (l i) →
      Creates (u i j) (groupedAxes (s i) (l i) j)
        (frame _ (groupedMatrices (s i)
          (fun k => paddedFourier (r i k) (axisRoot (z i) (extent (r i) (l i)) (r i k))) (l i) j)))
    (hI : b.HasI)
    (hx : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (extent (r i) (l i)) (x i))
    (cut : Option (FinishedPrefix b (fun i => groupCount (l i)) d u) := none) :
    b.Moves (fun i => extent (r i) (l i)+extent (s i) (l i)+
      scheduleFee (rt i) (groupedAxes (s i) (l i)) (groupCount (l i)) (selectedDepth cut i) (u i)) (a (c cl))
      fun i => Tape.tab (extent (r i) (l i)) (freq (extent (r i) (l i)) (z i) (x i)) := by
  let V i : T (p w w) := (extent (r i) (l i), extent (s i) (l i))
  have volumes := hr.extent_moves.pair hs.extent_moves
  refine Can.bind (volumes.weaken (Dom.of_le fun i => ?_)) ?_
  · have hlN := (hr.good i).axes_le
    omega
  · let F := FreeReads.extend (t:=p w w) b V
    have hv := newestMoves (t:=p w w) (W:=fun _ => 0) b V
    have output := groupedPaddedFreq_moves_weighted_with (hE.transfer F) (hr.transfer F) (hs.transfer F) hl hle hc hz
      ⟨hv.fst.toPoly _, hr.span⟩ ⟨hv.snd.toPoly _, hs.span⟩
      (h.transfer F) hg (hI.transfer F) (hx.transfer F) (cut.map (fun c=>c.transfer F))
    cases cut <;> simpa [selectedDepth, FinishedPrefix.transfer, Bench.Moves, Bench.extend, V] using output


end
end OAI.PowerSaving.RAM.Bench

namespace OAI.PowerSaving.RAM.Bench
open Ty Modulus AxisTensor Spectral ReelKit
noncomputable section
universe U
variable {ι : Type U} {m : Bool} {b : Bench m ι} {S n : ι → ℕ}
def actualGroupedBlocks (n : ℕ) (ret : Bool) : T (a reelBlocksTy) :=
  let M := largeModulusAxes n
  axisReelBlocks (groupedAxes (paddedBatchAxes n) M.l) (groupCount M.l)
    (outerPackedGroup (paddedBatchAxes n) M.q (batchDepths n) (batchRoots n)
      (batchChirps n ret) M.l (batchOrder n))
theorem axisTableRoot {l e : ι → ℕ} {r : ι → Axes} {z : ι → ℂ}
    (h : b.Computes axisDataTy fun i => axisData (l i) (e i) (r i) (z i))
    {j : During l → ℕ} (hj : (b.scan l).PolyWord j) (hle : ∀ k, j k ≤ e k.i) :
    (b.scan l).Computes sc fun k => twoPowRoots (j k) :=
  PolyCan.pick (t:=sc) (k:=j) (n:=fun k : During l => e k.i + 1)
    (fun _ => twoPowRoots) (pull (PolyReads.scan b l) h.snd.snd.snd.snd.fst)
    hj.dry (fun k => Nat.lt_succ_of_le (hle k))
theorem axisTableChirp {l e : ι → ℕ} {r : ι → Axes} {z : ι → ℂ}
    (h : b.Computes axisDataTy fun i => axisData (l i) (e i) (r i) (z i))
    (hl : b.PolyWord l) :
    (b.scan l).Computes sc fun k => axisRoot (z k.i) (extent (r k.i) (l k.i)) (r k.i k.j) :=
  PolyCan.pick (t:=sc) (k:=During.j) (n:=fun k : During l => l k.i)
    (fun k j => axisRoot (z k.i) (extent (r k.i) (l k.i)) (r k.i j))
    (pull (PolyReads.scan b l) h.snd.snd.snd.snd.snd) (scanIndex hl).dry During.hj
theorem groupedBlocks_of_axisTable (ret : Bool) (hn : ∀ i, 0 < n i)
    (hl : Small b.size fun i => (largeModulusAxes (n i)).l)
    (hp : Small b.size fun i => 2^batchOrder (n i))
    (ht : b.Moves (fun _ => 0) axisDataTy fun i =>
      axisData (largeModulusAxes (n i)).l (batchOrder (n i)) (largeModulusAxes (n i)).q
        (signedRoot ret (2*(largeModulusAxes (n i)).vol))) :
    b.Computes (a reelBlocksTy) fun i => actualGroupedBlocks (n i) ret := by
  let M i := largeModulusAxes (n i)
  let L i := (M i).l
  let D i := batchOrder (n i)
  have bound (i : ι) (j : ℕ) (hj : j<L i) : (M i).q j ≤ 2^D i :=
    ((largeAxes_logSpec _ (hn i)).sizes j hj).trans
      (Nat.pow_le_pow_right (by decide) (by unfold D batchOrder; omega))
  obtain ⟨hL,hD,hN⟩ := axisData_words ht hl hp bound
  have N := hN.grain (b.scan L).size
  have doubled := (WordIn.wc 2).mul N
  have depth : (b.scan L).PolyWord fun k => batchDepths (n k.i) k.j :=
    (doubled.logtwo doubled.small).add (.wc 1)
  have width : (b.scan L).PolyWord fun k => paddedBatchAxes (n k.i) k.j :=
    (WordIn.wc 16).mul ((N.add (.wc 15)).div (.wc 16))
  have data (k : During L) := actualBatchAxisData _ (hn k.i) ret k.hj
  have sizePos (k : During L) : 0 < (M k.i).q k.j :=
    lt_of_lt_of_le (by decide) ((largeAxes_logSpec _ (hn k.i)).square.isles.good k.j k.hj)
  have smallPow : Small (b.scan L).size (fun k => 2^batchDepths (n k.i) k.j) :=
    ((hp.reindex During.i).mono fun k => Nat.pow_le_pow_right (by decide)
      (batchDepths_bound _ (hn k.i) k.hj))
  have table := PolyCan.of_can ht (Small.const b.size 0)
  have rho : (b.scan L).Computes sc fun k => batchRoots (n k.i) k.j :=
    axisTableRoot (b:=b) (l:=L) (e:=D) (r:=fun i => (M i).q) (z:=fun i => signedRoot ret (2*(M i).vol)) table depth (fun k => batchDepths_bound _ (hn k.i) k.hj)
  have rhoConj := ConjComputes.of_root (b:=b.scan L) (f:=fun k => batchRoots (n k.i) k.j) rho (n:=fun k => 2^batchDepths (n k.i) k.j)
    (fun _ => by positivity) (fun k => (data k).root.pow_eq_one)
  have chirp : (b.scan L).Computes sc fun k => batchChirps (n k.i) ret k.j := by
    have H := axisTableChirp (b:=b) (l:=L) (e:=D) (r:=fun i => (M i).q) (z:=fun i => signedRoot ret (2*(M i).vol)) table (hL.grain _)
    exact H.congr fun k => by
      change axisRoot _ (extent (M k.i).q (L k.i)) _ = axisRoot _ (M k.i).vol _
      rw [← (largeAxes_logSpec _ (hn k.i)).square.agrees]
  have chirpConj := ConjComputes.of_root (b:=b.scan L) (f:=fun k => batchChirps (n k.i) ret k.j) chirp (n:=fun k => 2*(M k.i).q k.j)
    (fun k => Nat.mul_pos (by decide) (sizePos k))
    (fun k => by rw [pow_mul]; exact (data k).chirp_root.pow_eq_one)
  exact outerPackedGroupBlocks_computes (b:=b) (L:=L) (D:=D)
    (S:=fun i => paddedBatchAxes (n i)) (N:=fun i => (M i).q)
    (E:=fun i => batchDepths (n i)) (r:=fun i => batchRoots (n i))
    (z:=fun i => batchChirps (n i) ret) (hL.grain _) hD.ep width N
    ⟨depth,depth.pow2 smallPow,rho,rhoConj.2,fun k => (data k).root.ne_zero (by positivity)⟩
    chirpConj (LineComputes.const table.snd.snd.snd.fst)
    (fun i j hj => (data ⟨i,j,hj⟩).chirp_ne) (fun i j hj => sizePos ⟨i,j,hj⟩)
theorem actualGroup_spec (n : ℕ) (hn : 0 < n) (ret : Bool) {j : ℕ}
    (hj : j < groupCount (largeModulusAxes n).l) :
    let M := largeModulusAxes n
    let s := paddedBatchAxes n
    let u := outerPackedGroup s M.q (batchDepths n) (batchRoots n) (batchChirps n ret) M.l (batchOrder n) j
    let w := groupedAxes s M.l j
    u.Sound w ∧ Creates u w (frame w (groupedMatrices s (fun k =>
      paddedFourier (M.q k) (axisRoot (signedRoot ret M.vol) (extent M.q M.l) (M.q k))) M.l j)) ∧
      u.beats = outerPackedDepth M.l (batchOrder n) := by
  dsimp only
  have H := outerPackedGroup_spec (D:=batchOrder n) hj
    (fun i hi => actualBatchAxisData n hn ret hi) (fun i hi => batchDepths_bound n hn hi)
  simpa only [batchChirps_sq n hn ret, ← (largeAxes_logSpec n hn).square.agrees] using H
theorem actualAxisReels (ret : Bool) (hn : ∀ i, 0 < n i)
    (count : b.FreeWord fun i=>(largeModulusAxes (n i)).l)
    (axes : b.AxisCtx (fun i => groupCount (largeModulusAxes (n i)).l)
      (fun i => groupedAxes (paddedBatchAxes (n i)) (largeModulusAxes (n i)).l))
    (ticks : b.FreeWord fun i => groupDepth (batchOrder (n i)))
    (trees : b.Moves (fun _ => 0) (a reelBlocksTy) fun i => actualGroupedBlocks (n i) ret) :
    b.AxisReels (fun i => groupCount (largeModulusAxes (n i)).l)
      (fun i => outerPackedDepth (largeModulusAxes (n i)).l (batchOrder (n i)))
      (fun i => groupedAxes (paddedBatchAxes (n i)) (largeModulusAxes (n i)).l)
      (fun i => outerPackedGroup (paddedBatchAxes (n i)) (largeModulusAxes (n i)).q
        (batchDepths (n i)) (batchRoots (n i)) (batchChirps (n i) ret)
        (largeModulusAxes (n i)).l (batchOrder (n i))) :=
  ⟨axes, outerPackedDepth_of_ticks count ticks, fun i _ hj => (actualGroup_spec _ (hn i) ret hj).1,
    fun i _ hj => (actualGroup_spec _ (hn i) ret hj).2.2, trees⟩
theorem LenCtx.actualGroupedBlocks_dry (h : b.LenCtx S n)
    (g : ∀ i, IsBatchLargeLen (n i)) (ret : Bool)
    (hz : b.PolyMoves S sc fun i => root (batchWorkModulus (n i))) :
    b.PolyMoves S (a reelBlocksTy) fun i => actualGroupedBlocks (n i) ret := by
  let f i := axisData (largeModulusAxes (n i)).l (batchOrder (n i)) (largeModulusAxes (n i)).q
    (signedRoot ret (2*(largeModulusAxes (n i)).vol))
  let q := (Bench.mk (m:=m) S b.tray b.env).extend axisDataTy f
  have qtab : q.Moves (fun _ => 0) axisDataTy f := newestMoves _ f
  have blocks := groupedBlocks_of_axisTable ret h.pos (b:=q)
    h.largeModulusAxes_in.countS h.batchPowOrderS qtab
  exact (PolyCan.id.pair (h.actualBatchAxisData_dry g ret hz)).pipe
    (blocks.weaken h.budgetFree.small (Small.self S))
end
end OAI.PowerSaving.RAM.Bench

namespace OAI.PowerSaving.RAM.Bench
open AxisTensor ReelKit Spectral Modulus Ty Finset
noncomputable section
universe U
variable {ι : Type U} {m : Bool} {b : Bench m ι} {cl : Paint}
  {S n : ι → ℕ} {x : ι → Line}
def batchFrequencyFee (rate : ℕ → ℕ) (n : ℕ) (ret : Bool) :=
  let M := largeModulusAxes n
  let s := paddedBatchAxes n
  M.vol + extent s M.l + scheduleFee rate (groupedAxes s M.l) (groupCount M.l)
    (outerPackedDepth M.l (batchOrder n)) (outerPackedGroup s M.q (batchDepths n) (batchRoots n) (batchChirps n ret) M.l (batchOrder n))
abbrev batchWeightedFrequencyCost (z : ℝ) := batchFrequencyFee (envelope z)

theorem batchFrequencyFee_le_outer {rate : ℕ → ℕ} (hmono : Monotone rate) {n : ℕ} (hn : 0<n)
    (g : IsBatchLargeLen n) (ret : Bool) :
    batchFrequencyFee rate n ret ≤
      let M := largeModulusAxes n
      let P := extent (paddedBatchAxes n) M.l
      M.vol + P + outerPackedDepth M.l (batchOrder n)*(P*rate (groupCount M.l)) := by
  have hl := largeModulusAxes_two n hn ((Nat.pow_le_pow_right (by decide : 0<2)
    (show largeAxisLogBound n≤batchOrder n by unfold batchOrder; omega)).trans g)
  apply Nat.add_le_add_left
  simpa only [grouped_extent _ hl] using scheduleFee_le hmono
    (groupedAxes_splits (fun j hj=>(paddedBatchAxis_spec n hn hj).2.1))
    (fun j hj=>(actualGroup_spec n hn ret hj).1)
    (fun j hj=>(actualGroup_spec n hn ret hj).2.2)

theorem batchWeightedFrequencyCost_le {z : ℝ} (hz : 0≤z) {n : ℕ} (hn : 0<n)
    (g : IsBatchLargeLen n) (ret : Bool) :
    batchWeightedFrequencyCost z n ret ≤
      let M := largeModulusAxes n
      let P := extent (paddedBatchAxes n) M.l
      M.vol + P + groupDepth (batchOrder n)*(P*envelope z (groupCount M.l)) := by
  have hl := largeModulusAxes_two n hn ((Nat.pow_le_pow_right (by decide : 0<2)
    (show largeAxisLogBound n ≤ batchOrder n by unfold batchOrder; omega)).trans g)
  apply Nat.add_le_add_left
  have actual := scheduleFee_le (envelope_monotone hz)
    (groupedAxes_splits (fun j hj => (paddedBatchAxis_spec n hn hj).2.1))
    (fun j hj => (actualGroup_spec n hn ret hj).1)
    (fun j hj => (actualGroup_spec n hn ret hj).2.2)
  rw [grouped_extent _ hl] at actual
  exact actual.trans (Nat.mul_le_mul_right _ (outerPackedDepth_le _ _))

theorem LenCtx.preparedBatchFreq_moves_weighted_with (h : b.LenCtx S n)
    (g : ∀ i, IsBatchLargeLen (n i)) (ret : Bool)
    (hz : b.PolyMoves S sc fun i => root (batchWorkModulus (n i)))
    {rt : ι → ℕ → ℕ} (hE : b.RateTableEngine rt)
    (hr : b.AxisCtx (fun i => (largeModulusAxes (n i)).l) (fun i => (largeModulusAxes (n i)).q))
    (hs : b.AxisCtx (fun i => (largeModulusAxes (n i)).l) (fun i => paddedBatchAxes (n i)))
    (axes : b.AxisCtx (fun i => groupCount (largeModulusAxes (n i)).l)
      (fun i => groupedAxes (paddedBatchAxes (n i)) (largeModulusAxes (n i)).l))
    (ticks : b.FreeWord fun i => groupDepth (batchOrder (n i)))
    (hI : b.HasI)
    (hx : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (largeModulusAxes (n i)).vol (x i)) :
    ∃ k : ℕ, b.Moves (fun i =>
      (S i + 2)^k + batchFrequencyFee (rt i) (n i) ret) (a (c cl))
      fun i => Tape.tab (largeModulusAxes (n i)).vol
        (freq (largeModulusAxes (n i)).vol (signedRoot ret (largeModulusAxes (n i)).vol) (x i)) := by
  let M i := largeModulusAxes (n i)
  have eqV (i : ι) : extent (M i).q (M i).l = (M i).vol :=
    (largeAxes_logSpec _ (h.pos i)).square.agrees.symm
  obtain ⟨k, prep⟩ := h.actualGroupedBlocks_dry g ret hz
  refine ⟨k, prep.save ?_⟩
  let F := FreeReads.extend (t:=a reelBlocksTy) b (fun i => actualGroupedBlocks (n i) ret)
  have trees := newestMoves (t:=a reelBlocksTy) (W:=fun _ => 0) b (fun i => actualGroupedBlocks (n i) ret)
  have reels := actualAxisReels ret h.pos (hr.high.transfer F) (axes.transfer F) (ticks.transfer F) trees
  have hl (i : ι) : 2 ≤ (M i).l :=
    largeModulusAxes_two _ (h.pos i) ((Nat.pow_le_pow_right (by decide : 0<2)
      (show largeAxisLogBound (n i) ≤ batchOrder (n i) by unfold batchOrder; omega)).trans (g i))
  have rootOK (i : ι) : PrimRoot (signedRoot ret (M i).vol) (extent (M i).q (M i).l) := by
    rw [← eqV]
    exact primitive_pr _ (hr.good i).extent_pos ret
  have input := hx.transfer F
  have input' : (b.extend _ (fun i => actualGroupedBlocks (n i) ret)).Moves (fun _ => 0) (a (c cl))
      fun i => Tape.tab (extent (M i).q (M i).l) (x i) := by simpa only [eqV, id_eq, M] using input
  have run := groupedPaddedFreq_of_axes_weighted_with (hE.transfer F) (hr.transfer F) (hs.transfer F) hl
    (fun i j hj => (paddedBatchAxis_spec _ (h.pos i) hj).1)
    (fun i => (largeAxes_logSpec _ (h.pos i)).square.isles) rootOK reels
    (fun i j hj => (actualGroup_spec _ (h.pos i) ret hj).2.1) (hI.transfer F) input' none
  simpa only [batchFrequencyFee, selectedDepth, Bench.Moves, Bench.extend, id_eq, M, show ∀ i, extent (largeModulusAxes (n i)).q (largeModulusAxes (n i)).l =
    (largeModulusAxes (n i)).vol from eqV] using run


end
end OAI.PowerSaving.RAM.Bench

namespace OAI.PowerSaving.RAM.Bench
open AxisTensor ReelKit Spectral Modulus Ty Finset
noncomputable section
universe U
variable {ι : Type U} {m : Bool} {b : Bench m ι} {cl : Paint}
  {S n : ι → ℕ} {x : ι → Line}
private def groupTable (n : ℕ) : T (a w) :=
  let M := largeModulusAxes n
  Tape.tab (groupCount M.l) (groupedAxes (paddedBatchAxes n) M.l)
private theorem groupTable_of_axisData (ret : Bool) (hn : ∀ i, 0<n i)
    (hl : Small b.size fun i => (largeModulusAxes (n i)).l)
    (hp : Small b.size fun i => 2^batchOrder (n i))
    (ht : b.Moves (fun _ => 0) axisDataTy fun i =>
      axisData (largeModulusAxes (n i)).l (batchOrder (n i)) (largeModulusAxes (n i)).q
        (signedRoot ret (2*(largeModulusAxes (n i)).vol))) :
    b.Computes (a w) fun i => groupTable (n i) := by
  let L i := (largeModulusAxes (n i)).l
  obtain ⟨hL,_,hN⟩ := axisData_words ht hl hp (fun i j hj =>
    ((largeAxes_logSpec _ (hn i)).sizes j hj).trans
      (Nat.pow_le_pow_right (by decide) (by unfold batchOrder; omega)))
  have width : (b.scan L).PolyWord fun a => paddedBatchAxes (n a.i) a.j :=
    (WordIn.wc 16).mul (((hN.grain _).add (.wc 15)).div (.wc 16))
  exact tab (groupCount_word (hL.grain _)) _ (groupedAxes_words (S:=fun i => paddedBatchAxes (n i)) (hL.grain _) width).dry
private theorem ctx_of_table {L : ι → ℕ} {A : ι → Axes} (hl : b.FreeWord L)
    (hs : ∀ i, Splits (A i) (L i)) (hv : Small b.size fun i => extent (A i) (L i))
    (ht : b.Moves (fun _ => 0) (a w) fun i => Tape.tab (L i) (A i)) : b.AxisCtx L A := by
  refine ⟨hl,hs,hv,⟨(Can.pick (t:=w) (n:=fun k : During L => L k.i) (fun k => A k.i)
    (ht.transfer (FreeReads.scan b L)) (scanIndex hl).toMoves During.hj).toPoly _,?_⟩⟩
  refine (hv.reindex During.i).mono fun k => ?_
  exact (Nat.le_mul_of_pos_left _ (((hs k.i).cut k.hj.le).extent_pos)).trans
    ((hs k.i).extent_le k.hj)
theorem LenCtx.batchFreq_moves_weighted_with (h : b.LenCtx S n)
    (g : ∀ i, IsBatchLargeLen (n i)) (ret : Bool)
    (hz : b.PolyMoves S sc fun i => root (batchWorkModulus (n i)))
    {rt : ι → ℕ → ℕ} (hE : b.RateTableEngine rt)
    (hx : b.Moves (fun _ => 0) (a (c cl)) fun i => Tape.tab (largeModulusAxes (n i)).vol (x i)) :
    ∃ k : ℕ, b.Moves (fun i =>
      (S i + 2)^k + batchFrequencyFee (rt i) (n i) ret) (a (c cl))
      fun i => Tape.tab (largeModulusAxes (n i)).vol
        (freq (largeModulusAxes (n i)).vol (signedRoot ret (largeModulusAxes (n i)).vol) (x i)) := by
  let M i := largeModulusAxes (n i)
  let L i := (M i).l
  let D i := batchOrder (n i)
  let A i := axisData (L i) (D i) (M i).q (signedRoot ret (2*(M i).vol))
  let q := (Bench.mk (m:=m) S b.tray b.env).extend axisDataTy A
  have saved := newestMoves (Bench.mk (m:=m) S b.tray b.env) (t:=axisDataTy) (W:=fun _ => 0) A
  have gt := groupTable_of_axisData (b:=q) ret h.pos h.largeModulusAxes_in.countS h.batchPowOrderS saved
  let V i : T (p axisDataTy (a w)) := (A i, groupTable (n i))
  obtain ⟨a,setup⟩ := (PolyCan.id.pair (h.actualBatchAxisData_dry g ret hz)).pipe
    (((saved.toPoly _).pair gt).weaken h.budgetFree.small (Small.self S))
  let B := b.extend (p axisDataTy (Ty.a w)) V
  let F := FreeReads.extend (t:=p axisDataTy (Ty.a w)) b V
  have v := newestMoves (W:=fun _ => 0) (t:=p axisDataTy (Ty.a w)) b V
  have H := h.largeModulusAxes_in
  have bound (i : ι) (j : ℕ) (hj : j<L i) : (M i).q j ≤ 2^D i :=
    ((largeAxes_logSpec _ (h.pos i)).sizes j hj).trans
      (Nat.pow_le_pow_right (by decide) (by unfold D batchOrder; omega))
  obtain ⟨hL,_,hN⟩ := axisData_words (b:=B) v.fst H.countB
    (h.batchPowOrderS.trans h.budgetFree.small) bound
  have hD : B.FreeWord D := ⟨v.fst.snd.fst.toPoly _, h.batchOrderG.small⟩
  have hr : B.AxisCtx L (fun i => (M i).q) := ⟨hL, fun i => (largeAxes_logSpec _ (h.pos i)).square.isles.good,
    H.volume.mono (fun i => (largeAxes_logSpec _ (h.pos i)).square.agrees.symm.le), hN⟩
  obtain ⟨C,hC⟩ := exists_nat_ge (36*Real.exp 15)
  have span : Small B.size fun i => extent (paddedBatchAxes (n i)) (L i) :=
    ((Small.const B.size C).mul h.num.small).mono fun i => by
      exact_mod_cast (paddedBatch_volume _ (h.pos i)).trans (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _))
  have hs : B.AxisCtx L (fun i => paddedBatchAxes (n i)) :=
    ⟨hL, fun i j hj => (by have := (paddedBatchAxis_spec _ (h.pos i) hj).2.1; omega),
      span, (WordIn.wc 16).mul ((hN.add (.wc 15)).div (.wc 16))⟩
  have hl (i : ι) : 2 ≤ L i :=
    largeModulusAxes_two _ (h.pos i) ((Nat.pow_le_pow_right (by decide : 0<2)
      (show largeAxisLogBound (n i) ≤ batchOrder (n i) by unfold batchOrder; omega)).trans (g i))
  have axes := ctx_of_table (b:=B) (L:=fun i => groupCount (L i))
    (A:=fun i => groupedAxes (paddedBatchAxes (n i)) (L i)) (hL.div (.wc 2))
    (fun i => groupedAxes_splits (fun j hj => (paddedBatchAxis_spec _ (h.pos i) hj).2.1))
    (span.mono (fun i => (grouped_extent _ (hl i)).le)) v.snd
  have ticks : B.FreeWord fun i => groupDepth (D i) :=
    (WordIn.wc 3).mul (((WordIn.wc 8).mul (((WordIn.wc 24).mul hD).add (.wc 182))).add (.wc 4))
  obtain ⟨k,run⟩ := (h.transfer F).preparedBatchFreq_moves_weighted_with g ret (hz.transfer F) (hE.transfer F) hr hs axes ticks
    v.fst.snd.snd.snd.fst (hx.transfer F)
  refine ⟨a+k,Can.bind (setup.mono fun i => ?_) (run.mono fun i => ?_)⟩
  · exact (Small.pow_mono_degree _ (show a≤a+k by omega)).trans (Nat.le_add_right _ _)
  · exact Nat.add_le_add_right (Small.pow_mono_degree _ (show k≤a+k by omega)) _


end
end OAI.PowerSaving.RAM.Bench

namespace OAI.PowerSaving.RAM.Bench
noncomputable section
universe U V
open AxisTensor ReelKit
open Ty Modulus Spectral
variable {ι : Type U} {κ : Type V} {m : Bool} {b : Bench m ι} {q : Bench m κ} {zE : ℝ}
  {s t : Ty} {S n N : ι→ℕ}
def batchAxisCost (zE : ℝ) (n : ℕ) :=
  let M := largeModulusAxes n
  let P := extent (paddedBatchAxes n) M.l
  M.vol + P + groupDepth (batchOrder n) * (P * envelope zE (groupCount M.l))
def outerPackedAxisCost (zE : ℝ) (n : ℕ) :=
  let M := largeModulusAxes n
  let P := extent (paddedBatchAxes n) M.l
  M.vol + P + outerPackedDepth M.l (batchOrder n)*(P*envelope zE (groupCount M.l))

theorem outerPackedAxisCost_le (zE : ℝ) (n : ℕ) : outerPackedAxisCost zE n≤batchAxisCost zE n :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (outerPackedDepth_le _ _)) _

def batchMethod : FourierMethod :=
  ⟨fun n => (largeModulusAxes n).vol, batchOrder, batchAxisCost,
   fun n hn => ⟨(largeAxes_logSpec n hn).lower,(largeAxes_logSpec n hn).upper⟩⟩
abbrev batchBudget := batchMethod.budget
variable {cl : Paint} {x : ι → Line}

private def batchWithCharge (fee : ℝ → ℕ → ℕ) : FourierMethod := { batchMethod with axisCost := fee }

def outerPackedBatchMethod := batchWithCharge outerPackedAxisCost


def batchScheduleCharge (z : ℝ) (n : ℕ) :=
  min (batchAxisCost z n) (max (batchWeightedFrequencyCost z n false) (batchWeightedFrequencyCost z n true))


def weightedBatchMethod := batchWithCharge batchScheduleCharge

theorem batchFrequencyOfTables {F : FourierMethod} {cl : Paint} {x : ι → Line}
    (h : b.ChirpCtx F n S N)
    (volume : ∀ i,F.volume (n i)=(largeModulusAxes (n i)).vol)
    (large : ∀ i,IsBatchLargeLen (n i))
    (root : b.PolyMoves S sc (fun i => OAI.PowerSaving.root (batchWorkModulus (n i))))
    {rt : ι → ℕ → ℕ} (tables : b.RateTableEngine rt)
    (covers : ∀ i ret,batchFrequencyFee (rt i) (n i) ret ≤ F.axisCost zE (n i))
    (ret : Bool) (input : b.Moves (fun _ => 0) (a (c cl)) (fun i => Tape.tab (N i) (x i))) :
    b.MethodMoves F zE n (a (c cl))
      (fun i => Tape.tab (N i) (freq (N i) (signedRoot ret (N i)) (x i))) := by
  have shape (i : ι) : (largeModulusAxes (n i)).vol=N i := (volume i).symm.trans (h.ac i)
  obtain ⟨d,run⟩ := h.dims.batchFreq_moves_weighted_with large ret root tables
    (input.congr fun i => congrArg (fun u => Tape.tab u (x i)) (shape i).symm)
  refine ⟨d,(run.mono fun i => ?_).congr fun i => by rw [shape i]⟩
  have fair := h.dims.methodBudget_fair (method:=F) (zE:=zE) h.port d i
  have fee := covers i ret
  change (S i+2)^d+batchFrequencyFee (rt i) (n i) ret≤F.budget zE d (n i)
  omega

private lemma batchFrequency {fee : ℝ → ℕ → ℕ} (hE : RippleEngine.{U} zE)
    (covers : ∀ n, 0<n → IsBatchLargeLen n → ∀ ret, batchWeightedFrequencyCost zE n ret ≤ fee zE n) (h : b.ChirpCtx (batchWithCharge fee) n S N) (r : Bool) (hx : b.MethodMoves (batchWithCharge fee) zE n (a (c cl)) fun i =>
    Tape.tab (N i) (x i)) :
    b.MethodMoves (batchWithCharge fee) zE n (a (c cl)) fun i => Tape.tab (N i) (freq (N i) (signedRoot r (N i)) (x i)) := by
  let V (i : ι) : T (a (c cl)) := Tape.tab (N i) (x i)
  have F := FreeReads.extend b V (t:=a (c cl))
  refine hx.bind ?_
  have h : (b.extend _ V).ChirpCtx (batchWithCharge fee) n S N := h.transfer F
  have input := newestMoves (W:=fun _ => 0) b V (t:=a (c cl))
  exact batchFrequencyOfTables h (fun _ => rfl) h.port h.rootP (TableEngine.of_ripple hE)
    (fun i => covers (n i) (h.dims.pos i) (h.port i)) r input

private def batchKernelWithCharge {fee : ℝ → ℕ → ℕ} (hE : RippleEngine.{U} zE)
    (covers : ∀ n, 0<n → IsBatchLargeLen n → ∀ ret, batchWeightedFrequencyCost zE n ret ≤ fee zE n) : FourierKernel.{U} (batchWithCharge fee) m zE where
  volumeWord h := h.largeModulusAxes_in.volL
  cutoffWord h := h.batchLargeLen_word
  chirpRoot h := h.dims.batchRootTwoN h.port h.rootP
  frequency h := batchFrequency hE covers h
def batchKernel (hE : RippleEngine.{U} zE) : FourierKernel.{U} batchMethod m zE :=
  batchKernelWithCharge (fee:=batchAxisCost) hE (fun _ hn g => batchWeightedFrequencyCost_le hE.1 hn g)


def weightedBatchKernel (hE : RippleEngine.{U} zE) : FourierKernel.{U} weightedBatchMethod m zE :=
  batchKernelWithCharge (fee:=batchScheduleCharge) hE fun n hn g ret => le_min (batchWeightedFrequencyCost_le hE.1 hn g ret)
    (by cases ret
        · exact le_max_left _ _
        · exact le_max_right _ _)
lemma FreeWord.batch_order_moves (h : b.FreeWord N) (g : ∀ i, 0<N i) :
    b.MethodMoves batchMethod zE N w fun i => batchWorkModulus (N i) :=
  let ⟨d,hd⟩ := h.batchWorkModulus_moves g
  ⟨d, hd.weaken (Dom.of_le fun i => methodBudget_left (method := batchMethod) (N i) d)⟩
end
end OAI.PowerSaving.RAM.Bench

namespace OAI.PowerSaving.RAM.Bench
open Ty Modulus Spectral ReelKit AxisTensor
noncomputable section
universe U
variable {ι : Type U} {m : Bool} {b : Bench m ι} {zE : ℝ} {n : ι → ℕ} {t : Ty}
lemma batchBudget_small (hz1 : zE ≤ 1) (N : ι → ℕ) (hn : ∀ i, 0 < N i) (d : ℕ) :
    Small N fun i => batchBudget zE d (N i) := by
  have H := Small.self N
  have h4 := (Small.const _ 4).mul H
  have hu := h4.mono fun i => axisBudget_le (N i) (hn i)
  have hk : Small N fun i => largePrimeSearchLimit (N i) :=
    ((Small.const _ 16).mul ((hu.add hu).add (Small.const _ 4))).pow 2
  have hh := ((Small.const _ 8).mul hk).mono
    (fun i => Nat.lt_two_pow_self.le.trans (largeAxisLogBound_pow (N i)))
  have hd : Small N fun i => groupDepth (batchOrder (N i)) :=
    (Small.const _ 3).mul (((Small.const _ 8).mul
      (((Small.const _ 24).mul (hh.add (Small.const _ 2))).add (Small.const _ 182))).add (Small.const _ 4))
  have hM i := largeAxes_logSpec (N i) (hn i)
  have hp : Small N fun i => envelope zE (groupCount (largeModulusAxes (N i)).l) :=
    (hu.add (Small.const _ 1)).mono fun i => envelope_le_of hz1
      (Nat.add_le_add_right ((Nat.div_le_self _ 2).trans (hM i).count) _)
  let C : ℕ := ⌈36 * Real.exp 15⌉₊
  have hP : Small N fun i => extent (paddedBatchAxes (N i)) (largeModulusAxes (N i)).l :=
    ((Small.const _ C).mul H).mono fun i => by
      have hc : 36 * Real.exp 15 ≤ (C : ℝ) := Nat.le_ceil _
      exact_mod_cast (paddedBatch_volume (N i) (hn i)).trans
        (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (N i)))
  have hv := h4.mono fun i => (hM i).upper.le
  have hrun := (hv.add hP).add (hd.mul (hP.mul hp))
  exact (((H.add hrun).add ((hu.add (Small.const _ 2)).pow d))).add
    (((H.add (Small.const _ 2)).pow d).mono fun i => by split <;> omega)

def batchTotalCost (zE : ℝ) := batchMethod.total zE
def batchPreparation (hz1 : zE ≤ 1) : batchMethod.Preparation zE where
  order := fun h g => h.batch_order_moves g
  small := batchBudget_small hz1
def weightedBatchPreparation (hz : zE ≤ 1) : weightedBatchMethod.Preparation zE where
  order h g :=
    let ⟨d,hd⟩ := h.batchWorkModulus_moves g
    ⟨d,hd.weaken (Dom.of_le fun i => methodBudget_left (method:=weightedBatchMethod) _ d)⟩
  small N hn d := (batchBudget_small hz N hn d).mono fun i => by
    change _ + batchScheduleCharge zE (N i) + _ + _ ≤ _ + batchAxisCost zE (N i) + _ + _
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left (min_le_left _ _) _) _) _


theorem batch_dft_program (hE : RippleEngine.{0} zE) (hz1 : zE ≤ 1) : ∃ order solve a b,
    DFTProgram order solve (batchTotalCost zE a b id) ∧
    ∀ n, 0<n → (run order n).val = batchWorkModulus n :=
  (batchKernel hE).dftProgram (batchPreparation hz1)
theorem batch_conv_program (hE : RippleEngine.{0} zE) (hz1 : zE ≤ 1) : ∃ order solve a b,
    ConvProgram order solve (batchTotalCost zE a b convLen) ∧
    ∀ n, 0<n → (run order n).val = batchWorkModulus (convLen n) :=
  (batchKernel hE).convolutionProgram (batchPreparation hz1)


end
end OAI.PowerSaving.RAM.Bench
