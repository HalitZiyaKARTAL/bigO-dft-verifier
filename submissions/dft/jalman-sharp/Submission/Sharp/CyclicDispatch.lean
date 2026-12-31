import Submission.Sharp.CyclicTrail

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

/-! # CRT gather, transform, pointwise product and inverse scatter

The CRT bookkeeping follows `Parcel.Vessel.fetch` in `Submission.FivePrograms`.
Here all three tensor products are evaluated by the fixed partition.
-/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Modulus Filter
open Pro9.B10.Sparse (hold)
open Venue
variable {j N₀ : ℕ} {P : Partition j N₀} {ι κ : Type} {b : Bench false ι} {n u l : ι → ℕ}
    {x : ι → Line}

namespace Board
variable (h : Board P b n)

include h

theorem fetch {lp rp tp:Paint} {u v:ι→Line}
    (hu:b.Now (Ty.a (c lp)) fun i=>Tape.tab (orders (n i)) (u i))
    (hv:b.Now (Ty.a (c rp)) fun i=>Tape.tab (orders (n i)) (v i))
    (mul:∀ {q:Bench false (During (fun i=>orders (n i)))} {x y},
      q.Now (c lp) x → q.Now (c rp) y → q.Now (c tp) (fun d=>x d*y d)):
    b.Moves (fun i=>method.budget (n i)) (Ty.a (c tp)) fun i=>
      Tape.tab (orders (n i)) (fetchC (orders (n i)) (signedRoot false (orders (n i))) (u i) (v i)):=by
  have hc i := smooth_spec (h.positive i)
  have hz i : PrimRoot (signedRoot false (orders (n i))) (orders (n i)) :=
    primitive_pr _ (h.axis.good i).extent_pos false
  have HN := h.charge
  let N i:=orders (n i)
  let z i:=signedRoot false (orders (n i))
  let C i:=crtIndex (radix (n i)) (depth (n i))
  let A i:=axisKron (radix (n i)) (fun j=>powMat (axisRoot (z i) (N i) (radix (n i) j))) (depth (n i))
  let X i:=idxApply (N i) (A i) (fun j=>u i (C i j))
  let Y i:=idxApply (N i) (A i) (fun j=>v i (C i j))
  let M i j:=X i j*Y i j
  let O i:=idxApply (N i) (A i) (M i)
  let J i j:=negFiberIndex (N i) (C i j)
  have length:b.FreeWord N:=⟨(hu.len h.axis.span).toPoly _,h.axis.span⟩
  have hC i:=crtIndex_reloc (hc i)
  refine hold ((h.axis.crt_moves hc).weaken HN) ?_
  intro D E chart
  have crt:=scanNow (t:=w) (x:=C) (n:=N) chart
  have scanD:=FreeReads.scan D N
  have px:=Can.pick (t:=c lp) (n:=fun e:During N=>N e.i) (fun e=>u e.i)
    ((hu.transfer E).transfer scanD) crt fun e=>(hC e.i).bd _ e.hj
  have py:=Can.pick (t:=c rp) (n:=fun e:During N=>N e.i) (fun e=>v e.i)
    ((hv.transfer E).transfer scanD) crt fun e=>(hC e.i).bd _ e.hj
  refine hold ((tensor (x:=fun i j=>u i (C i j)) (h.transfer E) px).pair
    (tensor (x:=fun i j=>v i (C i j)) (h.transfer E) py)) ?_
  intro D1 F1 r0
  have len1:=length.transfer (F1.next E)
  refine hold ((arrayNow (t:=c tp) len1 M (mul (scanNow r0.fst) (scanNow r0.snd))).weaken HN) ?_
  intro D2 F2 rows
  have G:=F2.next (F1.next E)
  have mv:=scanNow (t:=c tp) (x:=M) (n:=N) rows
  refine hold (tensor (x:=M) (h.transfer G) mv) ?_
  intro D3 F3 rows
  have get:=scanNow (t:=c tp) (x:=O) (n:=N) rows
  have hj i:AxisTensor.Port (N i) (N i) (J i):=by
    refine ⟨fun _ hj=>negFiberIndex_lt ((hC i).bd _ hj),fun j hj k hk e=>(hC i).inj _ hj _ hk ?_⟩
    change C i j=C i k
    have a:C i j<N i:=(hC i).bd _ hj
    have d:C i k<N i:=(hC i).bd _ hk
    change negFiberIndex (N i) (C i j)=negFiberIndex (N i) (C i k) at e
    unfold negFiberIndex at e
    split at e <;> split at e <;> omega
  have dst:(D.scan N).Now w (fun e=>J e.i e.j):=by
    let len:=length.transfer (scanD.next E)
    exact Can.branch crt (Can.wc 0) (len.toMoves.wsub crt len.small.sub)
  have w:=length.transfer (F3.next G)
  have write:=AxisReels.scatterView (t:=c tp) (C:=J) (x:=O) w w
    (dst.transfer (AxisCtx.scanInstant (l:=N) (F3.next (F2.next F1)))) get
  refine (write.weaken (HN.add HN)).congr fun i=>Tape.ext_look (Tape.len_sow ..) (c tp).pad fun a ha=>?_
  rw [Tape.len_sow] at ha
  obtain ⟨a0,hu,rfl⟩:=(hj i).image ha
  refine ((hj i).read (c tp).pad (O i) hu).trans ?_
  rw [Tape.look_tab,ite_eq_left ((hj i).bd _ hu)]
  have η (j:Nat) (hj:j<N i):M i j=pointC (N i) (z i) (u i) (v i) (C i j):=by
    change X i j * Y i j = _
    unfold X Y pointC
    rw [crt_freq (hc i) (hz i) (u i) j hj,crt_freq (hc i) (hz i) (v i) j hj]
  exact ((idxApply_congr (A i) η a0).trans (crt_freq (hc i) (hz i) _ a0 hu)).trans
    (freq_inverse_flip (hz i) _ _ ((hC i).bd _ hu)).symm

theorem chirp {S : ι → ℕ} (g : b.LenCtx S n)
    (r : b.PolyMoves S sc fun i => knot (2*n i)) :
    b.ChirpCtx method n S (fun i => orders (n i)) := by
  refine ⟨g,r,fun _ => rfl,h.length,?_⟩
  intro κ q f lp rp tp x y E hx hy mul
  refine hold (hx.pair hy) ?_
  intro q' U get
  exact (h.transfer (U.next E)).fetch (u:=x) (v:=y) get.fst get.snd mul
end Board
end
end Sharp.Cyclic

/-! # Computation of a single sufficient root order -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Modulus Filter
variable {j N₀ : ℕ} {P : Partition j N₀} {ι κ : Type} {b : Bench false ι} {n : ι → ℕ}

variable {S : ι → ℕ}

def mainOrder (j n : ℕ) := 2*n*orders n*extra j n

def Partition.rootOrder (P : Partition j N₀) (n : ℕ) :=
  if P.cutoff ≤ n then mainOrder j n else n

theorem mainOrder_bound {n : ℕ} (t : Admissible j N₀ n) :
    0 < mainOrder j n ∧ mainOrder j n < 8*n^3 := by
  have h := t.positive
  have p := Nat.mul_pos (by decide : 0 < 2) h
  refine ⟨Nat.mul_pos (Nat.mul_pos p (volume_pos h)) (extra_pos _ _),?_⟩
  calc
    mainOrder j n ≤ 2*n*orders n*n := Nat.mul_le_mul_left _ t.extra_le
    _ < 2*n*(4*n)*n := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left (volume_bounds h).2 p) h
    _ = 8*n^3 := by ring

theorem Partition.rootOrder_bound (P : Partition j N₀) {n : ℕ} (p : 0 < n) :
    0 < P.rootOrder n ∧ P.rootOrder n < 8*n^3 := by
  unfold rootOrder
  split
  · rename_i h
    exact mainOrder_bound (P.fit _ h).good
  exact ⟨p,lt_of_le_of_lt (Nat.le_self_pow (by decide : 3 ≠ 0) _)
    (by simpa using Nat.mul_lt_mul_of_pos_right (by decide : 1 < 8) (Nat.pow_pos p (n:=3)))⟩

def meter (S : ι → ℕ) : Bench false ι := ⟨S,w,S⟩
theorem meter_read (h : b.LenCtx S n) : b.FreeReads (meter S) id :=
  ⟨h.budgetFree.toMoves,h.budgetFree.small⟩

theorem initial (g : ∀ i, axisBudget (n i) = S i) :
    (meter S).PolyWord (fun i => drop (n i)) := by
  have s : (meter S).PolyWord S := ⟨Can.id,Small.self _⟩
  have k := s.add (.wc 2)
  exact ((WordIn.wc 32768).mul (k.mul k)).congr fun i => by rw [drop,g,sq]

theorem repeated (j : ℕ) (h : b.PolyWord n) :
    b.PolyWord (fun i => shrink j (n i)) := by
  induction j generalizing n with
  | zero => exact h
  | succ j ih => exact ih (drop_word h)

theorem cap_code (j : ℕ) (g : ∀ i, axisBudget (n i) = S i) :
    (meter S).PolyWord (fun i => ceiling j (n i)) :=
  (WordIn.wc 8).add (repeated (j+1) (initial g))

theorem quota_code (j : ℕ) (g : ∀ i, axisBudget (n i) = S i) :
    (meter S).PolyWord (fun i => quota j (n i)) :=
  ((WordIn.wc 2).mul (cap_code j g)).add (drop_word (initial g))

structure Active {j N₀ : ℕ} (P : Partition j N₀) {ι : Type} (b : Bench false ι)
    (S n : ι → ℕ) : Prop where
  ctx : b.LenCtx S n
  ok : ∀ i, P.cutoff ≤ n i

namespace Active
variable (h : Active P b S n)

include h

theorem transfer {q : Bench false κ} {f : κ → ι} (e : q.FreeReads b f) :
    Active P q (fun i => S (f i)) (fun i => n (f i)) :=
  ⟨h.ctx.transfer e,fun _ => h.ok _⟩

theorem good (i : ι) : Admissible j N₀ (n i) := (P.fit _ (h.ok i)).good

theorem cap : b.WordIn S fun i => ceiling j (n i) :=
  (cap_code j h.ctx.budget_eq).transfer (meter_read h.ctx)

theorem extra_in : b.WordIn S fun i => extra j (n i) := by
  have q := quota_code j h.ctx.budget_eq
  exact (WordIn.wc 16).mul (word_factorial (q.transfer (meter_read h.ctx)) q.small
    (h.ctx.num.small.mono fun i => le_trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)) (h.good i).extra_le))

theorem count : b.WordIn S fun i => depth (n i) :=
  ⟨h.ctx.largeModulusAxes_in.tape.fst.fst,h.ctx.largeModulusAxes_in.countB⟩

theorem volume : b.WordIn S fun i => orders (n i) :=
  h.ctx.largeModulusAxes_in.volL.congr fun i => (largeAxes_logSpec _ (h.ctx.pos i)).square.agrees

theorem code : b.WordIn S fun i => mainOrder j (n i) :=
  (((WordIn.wc 2).mul (h.ctx.num.grain S)).mul h.volume).mul h.extra_in

theorem equation (i : ι) : P.rootOrder (n i) = mainOrder j (n i) :=
  ite_eq_left (h.ok i)

theorem root {k : ι → ℕ} (y : b.Now sc fun i => knot (P.rootOrder (n i)))
    (v : b.WordIn S k) (d : ∀ i, k i ∣ mainOrder j (n i)) :
    b.PolyMoves S sc fun i => knot (k i) :=
  h.ctx.rootFromFactor (K:=fun i => mainOrder j (n i)) (fun i => mainOrder_bound (h.good i))
    (h.code.div v) (fun i => (Nat.div_mul_cancel (d i)).symm)
    ((y.toPoly _).congr fun i => congrArg knot (h.equation i))
end Active
end
end Sharp.Cyclic

/-! # Preparing a transform for large input lengths -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Modulus Filter
open Pro9.B10.Sparse (hold)
variable {j N₀ : ℕ} {P : Partition j N₀} {ι : Type} {b : Bench false ι} {n u l : ι → ℕ}
    {x : ι → Line} {cl : Paint}

variable {S : ι → ℕ}

namespace Active
variable (h : Active P b S n)

include h

theorem radices :
    (b.scan (fun i => depth (n i))).WordIn (fun d => S d.i)
      (fun d => radix (n d.i) d.j) := by
  let l i := depth (n i)
  let e := FreeReads.scan b l
  refine ⟨Can.pick (t:=w) (fun d : During l => radix (n d.i))
    (PolyMoves.transfer h.ctx.largeModulusAxes_in.tape.snd e) (scanIndex h.count).dry
    (fun d => d.hj), (h.volume.small.reindex During.i).mono ?_⟩
  intro d
  exact Nat.le_of_dvd (volume_pos (h.ctx.pos d.i))
    (split_axis (smooth_spec (h.ctx.pos d.i)) d.j d.hj).1

theorem table (y : b.Now sc fun i => knot (P.rootOrder (n i))) :
    b.PolyMoves S (Ty.a axisTy) (fun i => Tape.tab (depth (n i)) (axisCell (n i))) := by
  let l i := depth (n i)
  let e := FreeReads.scan b l
  have k := h.radices
  refine tabPoly (t:=axisTy) h.count h.ctx.largeModulusAxes_in.countS
    (fun i => axisCell (n i)) ?_
  refine k.dry.pair ((((h.volume.transfer e).div k).residue k).dry.pair
    ((h.transfer e).root (y.transfer e) ((WordIn.wc 2).mul k) ?_))
  intro d
  unfold mainOrder
  apply dvd_mul_of_dvd_left
  rw [Nat.mul_assoc]
  exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right
    (split_axis (smooth_spec (h.ctx.pos d.i)) d.j d.hj).1 _)

theorem crate_in (y : b.Now sc fun i => knot (P.rootOrder (n i))) :
    b.PolyMoves S crateTy (fun i => crate j (n i)) :=
  ((h.ctx.budgetFree.congr fun i => (h.ctx.budget_eq i).symm).toMoves.toPoly _).pair
    (h.cap.dry.pair (h.extra_in.dry.pair
      ((h.root y h.extra_in fun _ => dvd_mul_left ..).pair (h.table y))))

theorem chirp_root (y : b.Now sc fun i => knot (P.rootOrder (n i))) :
    b.PolyMoves S sc (fun i => knot (2*n i)) :=
  h.root y ((WordIn.wc 2).mul (h.ctx.num.grain S)) fun _ =>
    dvd_mul_of_dvd_left (dvd_mul_right ..) _

theorem run (y : b.Now sc fun i => knot (P.rootOrder (n i)))
    (a : b.Now (Ty.a (c cl)) fun i => Tape.tab (n i) (x i)) :
    b.MethodMoves method n (Ty.a (c cl)) fun i =>
      Tape.tab (n i) (freq (n i) (signedRoot false (n i)) (x i)) := by
  refine hold (MethodMoves.of_dry h.ctx (h.count.dry.pair
    (h.volume.dry.pair (h.crate_in y)))) ?_
  intro d e t
  have g := h.transfer e
  have u : Board P d n :=
    ⟨h.ok,g.ctx.num,⟨t.fst.toPoly _,g.count.small⟩,⟨t.snd.fst.toPoly _,g.volume.small⟩,t.snd.snd⟩
  exact (u.chirp g.ctx (g.chirp_root (y.transfer e))).viaCycle false (x:=x) (a.transfer e)
end Active
end
end Sharp.Cyclic

/-! # Uniform choice between a bounded direct transform and the CRT algorithm -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Modulus Filter
variable {j N₀ : ℕ} {ι κ : Type} {b : Bench false ι} {n u : ι → ℕ} {x : ι → Line} {cl : Paint}

namespace Partition
variable (P : Partition j N₀)

include P

theorem dispatch {t : Ty} {y : ι → Cell t} (h : b.FreeWord n) (g : ∀ i, 0 < n i)
    (large : ∀ {κ : Type} {q : Bench false κ} {f : κ → ι},
      q.FreeReads b f → Active P q (fun i => axisBudget (n (f i))) (fun i => n (f i)) →
      q.MethodMoves method (fun i => n (f i)) t (fun i => y (f i)))
    (small : ∀ {κ : Type} {q : Bench false κ} {f : κ → ι},
      q.FreeReads b f → (∀ i, n (f i) < P.cutoff) →
      q.PolyMoves (fun i => n (f i)) t (fun i => y (f i))) :
    b.MethodMoves method n t y := by
  obtain ⟨u,H⟩ := h.axisBudget_moves g
  let S i := axisBudget (n i)
  let B := b.extend w S
  let E := FreeReads.extend (t:=w) b S
  let z (i : ι) : ℕ := if n i < P.cutoff then 1 else 0
  have v : B.FreeWord z := H.num.cmp (.wc P.cutoff)
  refine (MethodMoves.of_moves (method:=method) u (Dom.self n)).bind
    (Can.testz (n:=z) v.toMoves.anyCost ?_ ?_)
  · let e := FreeReads.along B (Subtype.val (p:=fun i => z i = 0))
    refine large (e.next E) ⟨H.transfer e,?_⟩
    intro i
    change P.cutoff ≤ n i.val
    have t : z i.val = 0 := i.property
    unfold z at t
    split at t <;> omega
  let e := FreeReads.along B (Subtype.val (p:=fun i => z i ≠ 0))
  have f (i : {i // z i ≠ 0}) : n i.val < P.cutoff :=
    by
      have t : z i.val ≠ 0 := i.property
      unfold z at t
      split at t <;> omega
  exact MethodMoves.of_dry (method:=method) (H.transfer e)
    (PolyCan.weaken (small (e.next E) f) (Small.self _)
      ((Small.const _ P.cutoff).mono fun i => (f i).le))

theorem select : lengthOnly.MethodMoves method Bench.entry w (fun i => P.rootOrder (Bench.entry i)) := by
  refine P.dispatch lengthOnly_word (fun i => i.property) ?_ ?_
  · intro κ q f _ h
    exact MethodMoves.of_dry h.ctx (h.code.dry.congr fun i => (h.equation i).symm)
  intro κ q f e h
  exact ((lengthOnly_word.transfer e).toMoves.toPoly _).congr fun i =>
    (ite_eq_right (Nat.not_le.mpr (h i))).symm

theorem solve (h : b.FreeWord n) (g : ∀ i, 0 < n i)
    (y : b.Now sc fun i => knot (P.rootOrder (n i)))
    (a : b.Now (Ty.a (c cl)) fun i => Tape.tab (n i) (x i)) :
    b.MethodMoves method n (Ty.a (c cl)) fun i =>
      Tape.tab (n i) (freq (n i) (signedRoot false (n i)) (x i)) := by
  refine P.dispatch h g ?_ ?_
  · intro κ q f e r
    exact r.run (x:=fun i => x (f i)) (y.transfer e) (a.transfer e)
  intro κ q f e t
  have r : q.Now sc (fun i => knot (n (f i))) := (y.transfer e).congr fun i =>
    congrArg knot (ite_eq_right (Nat.not_le.mpr (t i)))
  exact PolyMoves.naive_freq (h.transfer e) (cl:=cl) (x:=fun i => x (f i))
    ((a.transfer e).toPoly _) (r.toPoly _)

theorem deliver :
    method.Task false id id (p w (p sc (a (c .left)))) .left
      (fun n (x : Line) => (n,knot (P.rootOrder n),Tape.tab n x))
      (fun n x => freq n (signedRoot false n) x) := by
  let A := p w (p sc (a (c .left)))
  let B : Bench false (Sizes × Line) := ⟨fun i => i.1.val,A,fun i =>
    (i.1.val,knot (P.rootOrder i.1.val),Tape.tab i.1.val i.2)⟩
  have ht : B.Now A B.env := Can.id
  have hN : B.FreeWord (fun i => i.1.val) := ⟨ht.fst.toPoly _,Small.self _⟩
  exact P.solve (cl:=.left) (x:=fun i => i.2) hN (fun i => i.1.property) ht.snd.fst ht.snd.snd
end Partition
end
end Sharp.Cyclic
