/-
Adapted from TensorLanes.lean, WeightedAdjacencyClosed.lean and FivePrograms.lean by Halit Ziya KARTAL, Logception3 (PR 450), Apache-2.0.
This file retains the definitions and lemmas used in the exact DFT proof.
-/
prelude
import Submission.GroupPrefix
import Submission.JointRate

/-! # Cyclic shifts, Chinese remainder indices and the chirp reduction -/
open OAI.PowerSaving.RAM SumRing Venue
namespace OAI.PowerSaving.AxisTensor
open Spectral DigitArith
noncomputable section
variable [F : Venue]

def turn (r:Axes) (l s:Nat) (z x:Line) : Line := fun i=>
  idxApply (extent r l) (axisKron r (fun j=>powMat (z j)) l)
    (fun j=>x (i%s*extent r l+j)) (i/s)

end
end OAI.PowerSaving.AxisTensor

namespace OAI.PowerSaving.RAM.Bench
open AxisTensor DigitArith Ty
open Nat (le_of_lt)
noncomputable section
universe u
variable [F : Venue] {m : Bool} {ι : Type u} {b : Bench m ι} {l : ι → Nat} {r : ι → Axes}

open AxisStep in
theorem AxisCtx.crt_moves (h:b.AxisCtx l r) (hc:∀ i,CoprimeAxes (r i) (l i)) :
    b.Moves (fun i=>extent (r i) (l i)) (Ty.a w) fun i=>
      Tape.tab (extent (r i) (l i)) (crtIndex (r i) (l i)) := by
  let S i := crtIndex (r i)
  refine h.climbAxes (s:=w) S (Can.wc 0) ?_
  let D:=AxisCtx.stepBench b l r w S
  have v:=h.stepBench_words (s:=w) S
  have a:=h.extent_small.reindex (During.i (n:=axisSteps l r))
  have m:D.FreeWord (fun d=>extent (r d.i.i) d.i.j):=
    ⟨(((tokenNow ..).transfer (FreeReads.scan ..)).len a).toPoly _,a⟩
  have c:D.FreeWord (fun d=>crtIndex (r d.i.i) d.i.j (stepHigh d)) :=
    ⟨v.2.2.toPoly _,a.mono fun d=>le_of_lt
      ((crtIndex_reloc ((hc d.i.i).cut (le_of_lt d.i.hj))).bd _ (h.smaller _))⟩
  have k:=h.part.transfer (AxisCtx.stepBench_reads b l r w S)
  exact (((c.mul k).add (v.2.1.mul m)).residue (m.mul k)).toMoves

end
end OAI.PowerSaving.RAM.Bench

open Pro9.B10.Sparse (hold)
open Nat (add_le_add div_le_self div_lt_iff_lt_mul le_add_left le_add_right le_of_eq le_of_lt
  le_of_lt_succ le_refl le_trans lt_of_le_of_lt lt_of_lt_of_le mod_lt mul_le_mul_left
  mul_le_mul_right mul_pos mul_two ne_of_gt pow_le_pow_left sub_add_cancel sub_le two_pow_pos)
namespace OAI.PowerSaving.RAM.Bench
open AxisTensor
noncomputable section
universe u
section
open DigitArith ReelKit Ty Spectral SumRing Venue
open Modulus
variable [F:Venue] {m:Bool}{ι:Type u}{b:Bench m ι}{l t n d a:ι→Nat}{r:ι→Axes}
section

abbrev radix (n:Nat):=(largeModulusAxes n).q
abbrev depth (n:Nat):=(largeModulusAxes n).l
abbrev orders (n:Nat):=extent (radix n) (depth n)
abbrev od (n:Nat):=(largeOddPart n).l
end

section
namespace Parcel

theorem turnFuse (r:Axes) (a d s:Nat)(p:0<s)(e:0<extent (shiftedAxes r a) d)(z x:Line):
    turn r a (extent (shiftedAxes r a) d*s) z
      (turn (shiftedAxes r a) d (s*extent r a) (fun j=>z (a+j)) x)=
    turn r (a+d) s z x:=by
  funext i
  let A:=extent r a
  let B:=extent (shiftedAxes r a) d
  have y:=mod_lt i p
  have v:=mod_lt (i/s) e
  have split {m n k j:Nat}(b:j<n)(c:k<m):
      ((k*n+j))<m*n:=lt_join c b
  have f:i=(i/s/B)*(B*s)+(i/s%B*s+i%s):=by
    rw [←Nat.mul_assoc,←Nat.add_assoc,←Nat.add_mul,Nat.div_add_mod',Nat.div_add_mod']
  have shift (j:Nat):i%(B*s)*A+j=i/s%B*(s*A)+(i%s*A+j):=by
    have g:=congrArg (·%(B*s)) f
    rw [mod_join (split y v)] at g
    rw [g,Nat.add_mul,Nat.add_assoc,Nat.mul_assoc]
  simp only [turn,idxApply,extent_append]
  rw [Venue.blocks,Nat.mul_comm B s,←Nat.div_div_eq_div_mul]
  refine S_congr fun j hj=>?_
  have g:=lt_join y hj
  simp only [S_lmul]
  refine S_congr fun k hk=>?_
  simp only [axisKron_split,div_join hk,mod_join hk,mul_assoc]
  simp only [A,B] at shift
  rw [Nat.mul_comm s (extent (shiftedAxes r a) d),shift,mod_join g,div_join g]
  simp only [B,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]
end Parcel
end
end
end
end OAI.PowerSaving.RAM.Bench

section
open OAI.PowerSaving.RAM.SumRing
section
namespace OAI.PowerSaving.RAM.Bench
open AxisTensor ReelKit Spectral Ty
noncomputable section
universe U V
variable [F:Venue]
open Modulus
section
variable {ι : Type U} {κ : Type V} {m : Bool} {b : Bench m ι} {q : Bench m κ}
  {n k S : ι→Nat} {t : Ty}

abbrev shiftTy := p w (p sc sc)
theorem powByBits_moves {bits exponent : ι → Nat} {x : ι → F.K}
    (hbits : b.FreeWord bits) (he : b.FreeWord exponent)
    (hx : b.Now sc x) (fit : ∀ i,exponent i<2^(bits i)) :
    b.Moves bits sc (fun i => x i^(exponent i)) := by
  let state (i : ι) (j : Nat) : Cell shiftTy :=
    (exponent i/2^j,x i^(2^j),x i^(exponent i%2^j))
  have initial : b.Now shiftTy (fun i => state i 0) :=
    (he.toMoves.pair (hx.pair Can.one)).congr fun i => by simp [state,Nat.mod_one,pow_zero,pow_one]
  refine (sweep (t:=shiftTy) hbits state initial ?_).snd.snd.congr
    (fun i=>by dsimp only [state];rw [Nat.mod_eq_of_lt (fit i)])
  intro B E _ _ saved
  have quotient : B.FreeWord (fun e=>exponent e.i/2^e.j) :=
    ⟨saved.fst.toPoly _,((he.small.reindex During.i).trans E.covers).mono fun _=>div_le_self ..⟩
  ·
    refine (((quotient.div (.wc 2)).toMoves.pair
      ((saved.snd.fst.mul saved.snd.fst).pair
        (Can.branch (quotient.residue (.wc 2)).toMoves saved.snd.snd
          (saved.snd.snd.mul saved.snd.fst))))).congr fun e => ?_
    refine Prod.rEq ?_ (Prod.rEq ?_ ?_)
    · change exponent e.i/2^e.j/2=exponent e.i/2^(e.j+1)
      rw [Nat.div_div_eq_div_mul,Nat.pow_succ]
    · change x e.i^2^e.j*x e.i^2^e.j=x e.i^2^(e.j+1)
      rw [←pow_add,Nat.pow_succ,mul_two]
    · change (if exponent e.i/2^e.j%2=0 then x e.i^(exponent e.i%2^e.j)
        else x e.i^(exponent e.i%2^e.j)*x e.i^2^e.j)=
          x e.i^(exponent e.i%2^(e.j+1))
      rw [Nat.mod_pow_succ]
      rcases Nat.mod_two_eq_zero_or_one (exponent e.i/2^e.j) with h | h <;>
        simp [h,pow_add]

theorem powByBits (h : b.WordIn S k) (g : b.WordIn S n) (hs : Small S n)
    (hh : ∀ i,k i<2^n i) {x : ι→F.K} (hp : b.PolyMoves S sc x) :
    b.PolyMoves S sc fun i => x i^k i := by
  let q:Bench m ι:=⟨b.size,p w (p w sc),fun i=>(k i,n i,x i)⟩
  exact (h.dry.pair (g.dry.pair hp)).pipe (PolyCan.of_can (powByBits_moves (b:=q)
    ⟨Can.second.fst,g.small⟩ ⟨.first,h.small⟩ Can.second.snd hh) hs)

namespace LenCtx
omit F in
theorem cubeExp_small (S:ι→Nat) : Small S fun i=>3*S i :=
  (Small.const _ 3).mul (Small.self S)
theorem cubeExp_bound (h:b.LenCtx S n) (i) : 8*(n i)^3 < 2^(3*S i) := by
  have e:=axisBudget_above (n i)
  rw [h.budget_eq] at e
  rw [Nat.mul_comm 3,Nat.pow_mul]
  have g:=Nat.pow_lt_pow_left e (show 3≠0 by decide)
  rw [Nat.mul_pow] at g
  exact g

theorem rootFromFactor [Quarter] [PhaseLaw] {K j : ι→Nat} (h:b.LenCtx S n)
    (bound:∀i,0<K i ∧ K i<8*(n i)^3) (divisor:b.WordIn S j)
    (fit:∀i,K i=j i*k i) (hz:b.PolyMoves S sc fun i=>knot (K i)) :
    b.PolyMoves S sc fun i=>knot (k i) := by
  have ex i:=Nat.div_eq_of_eq_mul_left (Nat.pos_of_mul_pos_left ((fit i) ▸ (bound i).1)) (fit i)
  exact (powByBits divisor ((WordIn.wc 3).mul (h.budgetFree.grain S)) (cubeExp_small _)
    (fun i=>by rw [←ex];exact Nat.lt_trans (lt_of_le_of_lt (div_le_self ..)
      (bound i).2) (h.cubeExp_bound i)) hz).congr fun i=>by
    rw [←ex];exact knot_factor (bound i).1 ⟨j i,by rw [fit,Nat.mul_comm]⟩
end LenCtx
end

section
variable {ι : Type U} {κ : Type V} {m : Bool} {b : Bench m ι} {q : Bench m κ}
  {s t : Ty} {S n N : ι→Nat}

abbrev FourierMethod := Plan axisBudget
variable {method : FourierMethod}
theorem MethodMoves.of_dry {x:ι→Cell t} (h:b.LenCtx S n) (hx:b.PolyMoves S t x) :
    b.MethodMoves method n t x := of_moves (h.lower hx) (Dom.self _)
variable [Quarter] [PhaseLaw]
structure ChirpCtx (method : FourierMethod) (b : Bench m ι) (n S N : ι→Nat) : Prop where
  dims : b.LenCtx S n
  chi : b.PolyMoves S sc fun i=>knot (2*n i)
  ac : ∀ i, method.volume (n i)=N i
  sizeL : b.FreeWord N
  fetch : ∀ {κ:Type U} {q:Bench m κ} {f:κ→ι} {l r t:Paint} {x y:κ→Line},
    q.FreeReads b f →
    q.MethodMoves method (fun i=>n (f i)) (a (c l)) (fun i=>Tape.tab (N (f i)) (x i)) →
    q.MethodMoves method (fun i=>n (f i)) (a (c r)) (fun i=>Tape.tab (N (f i)) (y i)) →
    (∀ {q':Bench m (During (fun i=>N (f i)))} {u v},
      q'.Now (c l) u → q'.Now (c r) v → q'.Now (c t) (fun i=>u i*v i)) →
    q.MethodMoves method (fun i=>n (f i)) (a (c t)) fun i=>
      Tape.tab (N (f i)) (fetchC (N (f i)) (signedRoot false (N (f i))) (x i) (y i))
theorem signP (ret : Bool) (h : ∀ i,0<n i) (g : b.PolyMoves S sc fun i => knot (n i)) :
    b.PolyMoves S sc fun i => signedRoot ret (n i) := by
  cases ret
  · exact g
  · exact g.inv fun i => (knot_primitive _ (h i)).ne_zero (ne_of_gt (h i))
end
end
end OAI.PowerSaving.RAM.Bench

namespace OAI.PowerSaving
open RAM RAM.Ty RAM.Bench AxisTensor Spectral Venue
noncomputable section
universe U V
variable [E:Venue]
namespace RAM.Bench
open Modulus
variable {ι : Type U} {κ : Type U} {m : Bool} {b : Bench m ι} {q : Bench m κ}
  {n k S N : ι→Nat} {method:FourierMethod}
variable [Quarter] [PhaseLaw]
namespace ChirpCtx
variable {cl : Paint} {x y : ι→Line}
theorem transfer {S n N : κ→Nat} (h : q.ChirpCtx method n S N) {f} (g : b.FreeReads q f) :
    b.ChirpCtx method (fun i => n (f i)) (fun i => S (f i)) (fun i => N (f i)) :=
  ⟨h.dims.transfer g,h.chi.transfer g,fun _=>h.ac _,h.sizeL.transfer g,
    fun r=>h.fetch (r.next g)⟩
theorem volume_ge (h : b.ChirpCtx method n S N) (i) : 2*n i ≤ N i :=
  h.ac i ▸ (method.volume_bounds _ (h.dims.pos i)).1
theorem volume_lt (h : b.ChirpCtx method n S N) (i) : N i < 4*n i :=
  h.ac i ▸ (method.volume_bounds _ (h.dims.pos i)).2
private theorem orderPos (h : b.ChirpCtx method n S N) (i) : 0 < 2 * n i :=
  Nat.mul_pos (by decide) (h.dims.pos i)

theorem volume_pos (h : b.ChirpCtx method n S N) (i) : 0<N i :=
  Nat.lt_of_lt_of_le (h.orderPos i) (h.volume_ge i)

theorem dom (h : b.ChirpCtx method n S N) : Dom n N :=
  ⟨4, fun i => Nat.le_trans (h.volume_lt i) (Nat.mul_le_mul_left 4 (Nat.le_succ _))⟩

theorem chirp_moves (h : b.ChirpCtx method n S N) (r : Bool)
    (hp : b.Now (a sc) fun i => tablePow (signedRoot r (2*n i)) (S i))
    {k} (hk : b.FreeWord k) :
    b.Now sc fun i => chirp (signedRoot r (2*n i)) (k i) := by
  refine square_pow hp (n := fun i => 2 * n i) ?_ (fun i => ⟨h.orderPos i, ?_⟩)
    (fun i => (primitive_pr _ (h.orderPos i) r _).mpr (Nat.dvd_refl _)) hk
  · exact (h.dims.num.add h.dims.num).congr fun i => (Nat.two_mul _).symm
  · rw [← h.dims.budget_eq i]
    exact Nat.le_of_lt (axisBudget_above _)

private theorem reflectedIndex (h : b.ChirpCtx method n S N) {j : ι → Nat}
    (hj : b.FreeWord j) : b.FreeWord (fun i => chirpDist (n i) (N i) (j i)) := by
  apply (WordIn.branch (h.dims.num.sub hj) (h.sizeL.sub hj) hj).congr
  intro i
  simp only [chirpDist, Nat.sub_eq_zero_iff_le, ← Nat.not_le, ite_not]

private theorem paidTable (h : b.ChirpCtx method n S N) (r : Bool) :
    b.MethodMoves method n (a sc)
      (fun i => tablePow (signedRoot r (2 * n i)) (S i)) := by
  have linear (i) : 2 ^ S i ≤ 4 * n i := by
    rw [← h.dims.budget_eq i]
    exact axisBudget_pow (n i) (h.dims.pos i)
  have root := signP r h.orderPos h.chi
  apply hold (MethodMoves.of_dry (method := method) h.dims root)
  intro q rd z
  have dim := (h.transfer rd).dims
  have sz := ((Small.const q.size 4).mul dim.num.small).mono linear
  apply MethodMoves.of_moves (powTable_moves dim.budgetFree sz z)
  refine ⟨4, fun i => ?_⟩
  rw [Nat.mul_succ]
  exact Nat.add_le_add (linear i) (by decide)
end ChirpCtx
variable {cl : Paint} {x : ι → Line}
omit [Quarter] [PhaseLaw] in
theorem PolyMoves.naive_freq (h : b.FreeWord N)
    {x : ι→Line} {cl} (hx : b.PolyMoves N (a (c cl)) fun i => Tape.tab (N i) (x i))
    {z : ι→E.K} (hz : b.PolyMoves N sc z) :
    b.PolyMoves N (a (c cl)) fun i => Tape.tab (N i) (freq (N i) (z i) (x i)) := by
  have F := FreeReads.scan b N
  have hj := scanIndex (h.grain N)
  let K (d : During N) := N d.i
  let V (d : During N) (k : Nat) : Cell (p (c cl) sc) :=
    (Venue.S (fun j=>(z d.i^d.j)^j*x d.i j) k, (z d.i^d.j)^k)
  have hk : (b.scan N).WordIn K K := (h.transfer F).grain _
  have G := FreeReads.climbs (b.scan N) K V
  have st := PolyMoves.token (b.scan N) K K V
  have hw := (powByBits hj hj (Small.self N).during (fun _ => Nat.lt_two_pow_self) (hz.transfer F)).transfer G
  have hxk := Can.pick (t:=c cl) (v:=fun (e : During K) k => x e.i.i k) (n:=fun e : During K => N e.i.i)
    (hx.transfer (G.next F)) (climbIndex hk V).dry During.hj
  refine tabPoly (h.grain N) (Small.self N) _ (((loopPoly hk (Small.self K) V
    ((Can.zero.pair Can.one).congr fun d => by simp [V,start,pow_zero])
    (((st.fst.add (st.snd.mul hxk)).pair (st.snd.mul hw)).congr fun e =>
      Prod.rEq (Venue.next _ _).symm (pow_succ ..).symm)).fst).congr fun d => ?_)
  exact S_congr fun k _=>by rw [←powStride]
theorem ChirpCtx.fits (H:b.ChirpCtx method n S N) (i:ι) : n i≤N i :=
  le_trans (Nat.le_mul_of_pos_left _ (by decide:0<2)) (H.volume_ge i)

theorem ChirpCtx.cycle [Venue.Char0] (H:b.ChirpCtx method n S N)
    {l r t:Paint} {x y z:ι→Line}
    (hx:b.MethodMoves method n (a (c l)) fun i=>Tape.tab (N i) (x i))
    (hy:b.MethodMoves method n (a (c r)) fun i=>Tape.tab (N i) (y i))
    (mul:∀ {q:Bench m (During N)} {f g:During N→E.K}, q.Now (c l) f → q.Now (c r) g →
      q.Now (c t) (fun d=>f d*g d))
    (tail:∀ {q:Bench m (During n)}, q.FreeReads b During.i → q.FreeWord During.j →
      q.Now (c t) (fun d=>(Nat.cast (N d.i):E.K)⁻¹*fetchC (N d.i) (signedRoot false (N d.i)) (x d.i) (y d.i) d.j) →
      q.Now (c t) (fun d=>z d.i d.j)) :
    b.MethodMoves method n (a (c t)) fun i=>Tape.tab (n i) (z i) := by
  let D i := fetchC (N i) (signedRoot false (N i)) (x i) (y i)
  have access:b.FreeReads b id:=⟨Can.id,Small.self _⟩
  have hP : b.MethodMoves method n (a (c t)) fun i=>Tape.tab (N i) (D i) :=
    H.fetch access hx hy mul
  refine hold (hP.pair (MethodMoves.of_moves (H.sizeL.numeralM.inv fun i=>cast_nz.mpr (ne_of_gt (H.volume_pos i))) H.dom)) ?_
  intro B G0 saved
  have G:=FreeReads.scan B n
  have hk:=saved.transfer G
  have hi := H.dims.num.transfer G0
  have j := scanIndex hi
  have HS := Can.pick (n:=fun i : During n=>N i.i) (t:=c t)
    (fun i=>D i.i) hk.fst j.toMoves (fun i=>lt_of_lt_of_le i.hj (H.fits i.i))
  exact MethodMoves.of_moves (arrayNow hi _ (tail (G.next G0) j (hk.snd.mul HS))) (Dom.self n)

namespace ChirpCtx
variable [Venue.Char0] {cl:Paint} {x:ι→Line}
theorem viaCycle (h:b.ChirpCtx method n S N)
    (r : Bool)
    (hx : b.Now (a (c cl)) fun i => Tape.tab (n i) (x i)) :
    b.MethodMoves method n (a (c cl)) fun i =>
      Tape.tab (n i) (freq (n i) (signedRoot r (n i)) (x i)) := by
  apply hold (paidTable h r)
  intro b' rd hp
  let z := fun i => signedRoot r (2 * n i)
  have ctx := h.transfer rd
  have down := FreeReads.scan b' N
  have sub := ctx.transfer down
  have index := scanIndex ctx.sizeL
  have read {k} := sub.chirp_moves r (hp.transfer down) (k := k)
  apply ctx.cycle (l := Paint.scalar) (r := cl)
    (x := fun i => chirpFilter (n i) (N i) (z i))
    (y := fun i => chirpSeed (n i) (z i) (x i))
  · apply MethodMoves.of_moves _ ctx.dom
    apply arrayNow ctx.sizeL
    apply (read (reflectedIndex sub index)).inv
    intro d
    have pos := h.orderPos d.i
    exact pow_nz ((primitive_pr _ pos r).ne_zero (Nat.ne_of_gt pos)) _
  · apply MethodMoves.of_moves _ ctx.dom
    apply arrayNow ctx.sizeL
    have datum := pick_all (t := c cl) (fun d : During N => x d.i) ((hx.transfer rd).transfer down) index
    apply ((read index).mul datum).congr
    intro d
    simp only [chirpSeed, id]
    split
    · rfl
    · exact Lean.Grind.Semiring.mul_zero (chirp (z d.i) d.j)
  · exact fun hf hg => hf.mul hg
  · intro q lift j coeff
    have read := (ctx.transfer lift).chirp_moves r (hp.transfer lift) j
    refine (read.mul coeff).congr fun d => ?_
    exact bluestein_freq _ _ (h.dims.pos _) (h.volume_ge _) r _ _ d.hj
end ChirpCtx
end RAM.Bench
end
end OAI.PowerSaving
end
