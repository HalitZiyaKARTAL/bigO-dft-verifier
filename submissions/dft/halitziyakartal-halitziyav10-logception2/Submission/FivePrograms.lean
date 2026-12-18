prelude
import Submission.WeightedAdjacencyClosed
open Nat (add_le_add div_le_self div_lt_iff_lt_mul le_add_left le_add_right le_of_eq le_of_lt
  le_of_lt_succ le_refl le_trans log2_self_le lt_of_le_of_lt lt_of_lt_of_le mod_lt mul_le_mul_left
  mul_le_mul_right mul_pos mul_two ne_of_gt pow_le_pow_left sub_add_cancel sub_le two_pow_pos
  zero_le)
namespace OAI.PowerSaving.RAM.Bench
open AxisTensor
noncomputable section
universe u
section
open DigitArith ReelKit Ty Spectral SumRing Festival Venue PlainAxis Dual
open Modulus Notch
open Lean.Grind Semiring CommSemiring Field
variable [F:Venue] {m:Bool}{ι:Type u}{b:Bench m ι}{l t n d a:ι→Nat}{r:ι→Axes}
section
theorem coprime_mix {x y:F.K}{r s:Nat}(f:PrimRoot x r)(g:PrimRoot y s)(h:r.Coprime s):
    PrimRoot (x*y) (r*s):=by
  intro j
  rw [mul_pow]
  constructor
  · intro e
    have cut {u v:F.K}{a b:Nat}(p:PrimRoot u a)(q:PrimRoot v b)(c:a.Coprime b)
        (l:u^j*v^j=1):a∣j:=by
      have z:=congrArg (·^b) l
      simp only [mul_pow,←powStride,Nat.mul_comm j b,powStride v b j,q.pow_eq_one,one_pow,mul_one] at z
      exact c.dvd_of_dvd_mul_right ((p (j*b)).mp (by rwa [Nat.mul_comm]))
    have u:=cut f g h e
    have v:=cut g f h.symm ((mul_comm ..).trans e)
    obtain ⟨k,rfl⟩:=u
    obtain ⟨p,rfl⟩:=h.symm.dvd_of_dvd_mul_right (show s∣k*r by rwa [Nat.mul_comm])
    exact ⟨p,(Nat.mul_assoc _ _ _).symm⟩
  intro q
  rw [(f j).mpr (Nat.dvd_trans (Nat.dvd_mul_right ..) q),(g j).mpr (Nat.dvd_trans (Nat.dvd_mul_left ..) q),mul_one]
abbrev radix (n:Nat):=(largeModulusAxes n).q
abbrev depth (n:Nat):=(largeModulusAxes n).l
abbrev count4 (n:Nat):=4^depth n
abbrev orders (n:Nat):=extent (radix n) (depth n)
abbrev label (n:Nat):=(largeOddPart n).vol
abbrev oddRadix (n:Nat):=(largeOddPart n).q
abbrev od (n:Nat):=(largeOddPart n).l
abbrev tailBit (n:Nat):=((2*n-1)/label n).log2+1
omit F in
theorem last_size {n:Nat}(p:0<n):radix n (od n)=2^tailBit n:=by
  simp only [radix,largeModulusAxes,ite_eq_left p,PrimeList.pushQ,od,ite_true];rfl
omit F in
theorem stem_size {n:Nat}(p:0<n):orders n=label n*2^tailBit n:=by
  rw [show orders n=(largeModulusAxes n).vol from (largeAxes_logSpec n p).square.agrees.symm,
    largeModulusAxes,ite_eq_left p];rfl
omit F in
theorem tail_size {n:Nat}(p:0<n):tailBit n+1≤batchOrder n:=by
  have t:2^tailBit n≤2^largeAxisLogBound n:=(largeAxes_logSpec n p).last
  exact Nat.add_le_add ((Nat.pow_le_pow_iff_right (by decide:1<2)).mp t) (by decide)
omit F in
theorem four_bound {n:Nat}(p:0<n)(e:4≤axisBudget n):count4 n≤4*label n:=by
  change 4^(od n+1)≤_
  rw [Nat.pow_succ,Nat.mul_comm _ 4]
  have h:=(safe_deck p e (Modulus.height n)).power
  rw [←(deck_at p (Modulus.height n)).square.agrees] at h
  exact mul_le_mul_left _ h
variable [Quarter] [PhaseLaw]
def lens (n:Nat)(v:F.K):=v^((label n+1)/2)*knot (2^(tailBit n+1))
theorem lens_prim {n:Nat}(p:0<n){v:F.K}(h:PrimRoot v (label n)):
    PrimRoot (lens n v) (orders n+orders n):=by
  have q:label n%2=1:=(deck_at p (Modulus.height n)).odd
  have sq:(v^((label n+1)/2))^2=v:=by
    rw [←powStride,show (label n+1)/2*2=label n+1 by omega,pow_succ,h.pow_eq_one,one_mul]
  have u:PrimRoot (v^((label n+1)/2)) (label n):=by
    intro j
    constructor
    · intro e
      apply (h j).mp
      rw [←sq,←powStride,Nat.mul_comm 2 j,powStride,e,one_pow]
    intro g
    rw [←powStride,Nat.mul_comm,powStride,(h j).mpr g,one_pow]
  have b:Nat.Coprime 2 (label n):=by unfold Nat.Coprime;rw [Nat.gcd_rec,q];rfl
  rw [stem_size p,←mul_two,Nat.mul_assoc,←Nat.pow_succ]
  exact coprime_mix u (knot_primitive _ (two_pow_pos _)) (b.pow_left _).symm
end
section
theorem WordIn.tighten {S x:ι→Nat} (h:b.WordIn S x):b.WordIn S fun i=>reduced (x i):=
  ((h.sub (.wc 27)).div (.wc 2)).add (.wc 11)
theorem computePowers {z:ι→F.K}(h:b.Computes sc z):b.LineComputes (fun i j=>z i^j):=by
  intro ν q f j e u
  exact polySweep (t:=sc) u (fun i k=>z (f i)^k)
    (Can.one.congr fun _=>(pow_zero _).symm)
    (fun g _ y=>((y.toPoly _).mul (pull (g.next e) h)).congr fun _=>(pow_succ ..).symm)
variable [Quarter] [PhaseLaw]
def wheel (d:Nat):F.K:=knot (2^d)
structure Shop (b:Bench m ι)(n k:ι→Nat):Prop where
  pos:∀i,0<n i
  odd:b.Alphabet (fun i=>oddRadix (n i)) (fun i=>od (n i)) (fun i=>label (n i))
  axes:b.AxisCtx (fun i=>depth (n i)) (fun i=>radix (n i))
  t:b.FreeWord fun i=>label (n i)
  size:b.FreeWord fun i=>orders (n i)
  R:b.FreeWord fun i=>count4 (n i)
  order:b.PolyWord fun i=>batchOrder (n i)
  divider:b.PolyWord fun i=>tailBit (n i)+1
  budget:∀i,batchOrder (n i)≤k i
  cap:Small b.size fun i=>2^k i
  roots:b.Computes (Ty.a sc) fun i=>Tape.tab (k i+1) wheel
  quarter:b.HasIConst
namespace Shop
variable {k:ι→Nat}
theorem move {κ:Type u}{u:Bench m κ}{f:κ→ι}(h:b.Shop n k)(g:u.FreeReads b f):
    u.Shop (fun i=>n (f i)) (fun i=>k (f i)):=by
  have e:u.PolyReads b f:=⟨g.1.toPoly _,g.2⟩
  exact ⟨fun _=>h.pos _,h.odd.move e,h.axes.transfer g,h.t.transfer g,h.size.transfer g,
    h.R.transfer g,draw e h.order,draw e h.divider,fun _=>h.budget _,(h.cap.reindex f).trans g.2,
    pull e h.roots,h.quarter.on e⟩
theorem fetch (h:b.Shop n k)(q:b.PolyWord d)(z:∀i,d i≤k i):
    b.Computes sc (fun i=>knot (2^d i)):=
  Can.pick (t:=sc) (n:=fun i=>k i+1) (fun _=>wheel) h.roots q.dry (fun _=>Nat.lt_succ_of_le (z _))
theorem beats (h:b.Shop n k):b.PolyWord fun i=>groupDepth (reduced (batchOrder (n i))):=
  (WordIn.wc 2).mul (((WordIn.wc 18).mul h.order.tighten).add (.wc 31))
theorem raw [Dual] [Reflect] (h:b.Shop n k):
    b.Tone (fun i=>label (n i)) fun i=>lens (n i):=by
  have y:=h.fetch h.divider fun i=>(tail_size (h.pos i)).via (h.budget i)
  have G:=h.odd
  have z:=Tone.base G.degree G.pos y
    (fun _=>norm (two_pow_pos _) (knot_primitive _ (two_pow_pos _)).pow_eq_one)
    (fun _=>(knot_primitive _ (two_pow_pos _)).ne_zero (ne_of_gt (two_pow_pos _)))
  exact ((Tone.letter G.degree G.pos).pow ((G.degree.add (.wc 1)).div (.wc 2))).mul z
end Shop
end
section
variable [Quarter] [PhaseLaw] [Dual] [Reflect] [Venue.Char0]
variable {k s:ι→Nat}{z:ι→F.K→F.K}
namespace Shop
set_option maxHeartbeats 1300000 in
theorem bunch (h:b.Shop n k)(Z:b.Tone (fun i=>label (n i)) z)
    (q:∀i v,PrimRoot v (label (n i))→PrimRoot (z i v) (orders (n i)+orders (n i)))
    (W:b.FreeWord s)(fit:∀i,orders (n i)≤s i):
    b.Staged (fun i=>label (n i)) (fun i=>count4 (n i)*s i)
      (fun i=>groupDepth (reduced (batchOrder (n i)))+2) (fun i=>depth (n i))
      (fun i v=>multiple (s i) (orders (n i)) (z i v^2)):=by
  let L i:=depth (n i)
  let P i:=radix (n i)
  let T i:=label (n i)
  have C i:=(largeAxes_logSpec _ (h.pos i)).square.isles
  refine Staged.bunch (z:=fun i v=>z i v^2) h.axes C h.t h.odd.pos h.R h.beats W fit
    (fun i v p=>even_prim (q i v p)) ?_
  let E:=FreeReads.scan b L
  let B:=b.scan L
  let N (i:During L):=P i.i i.j
  let U (i:During L):=batchDepths (n i.i) i.j
  have A:=h.move E
  have J:B.PolyReads b During.i:=⟨E.1.toPoly _,E.2⟩
  have p (i:During L):0<N i:=lt_of_lt_of_le (by decide:0<2) (h.axes.good i.i i.j i.hj)
  have m:B.PolyWord N:=h.axes.part.grain _
  have g:=(WordIn.wc 2).mul m
  have w:B.PolyWord U:=(g.logarithm g.small).add (.wc 1)
  have bound (i:During L):U i≤batchOrder (n i.i):=batchDepths_bound _ (h.pos i.i) i.hj
  have D (i:During L):=le_trans (bound i) (h.budget _)
  have ρ:=A.fetch w D
  have nz (i:During L):knot (2^U i)≠0:=(knot_primitive _ (two_pow_pos _)).ne_zero (ne_of_gt (two_pow_pos _))
  have R:B.RootData (fun i=>U i-1) (fun i=>knot (2^U i)):=
    ⟨w.sub (.wc 1),(w.sub (.wc 1)).pow2 (A.cap.mono fun i=>
      Nat.pow_le_pow_right (by decide) ((sub_le _ 1).via (D i))),computePowers ρ,nz⟩
  have r:=Tone.base A.odd.degree A.odd.pos ρ
    (fun _=>norm (two_pow_pos _) (knot_primitive _ (two_pow_pos _)).pow_eq_one) nz
  have V:B.Tone (fun i=>T i.i) (fun i v=>z i.i v):=⟨Z.up.move J,Z.down.move J,fun i=>Z.mirror i.i⟩
  have j:=(A.size.grain B.size).div m
  have G:=V.pow (j.mul j)
  obtain ⟨u,b0,g0,e,y⟩:=Script.plate A.odd A.quarter m A.order.tighten R r G p (fun i=>Nat.succ_pos _)
    (fun i=>roomAt (p i) ((largeAxes_logSpec _ (h.pos i.i)).tight _ i.hj))
    (fun i v e=>by
      let r:=z i.i v
      have a:=actualBatchAxisData _ (h.pos i.i) false i.hj
      have h0:=q i.i v e
      refine ⟨le_refl _,a.lower,a.upper,a.root,pow_nz (h0.ne_zero (ne_of_gt (Nat.add_pos_left (h.axes.good _).extent_pos _))) _,?_⟩
      have l:=axisRoot_primitive (C i.i) (even_prim h0) i.j i.hj
      unfold axisRoot at l
      change (PrimRoot ((r^(_*_))^2) (N i))
      rw [←powStride,Nat.mul_comm _ 2,powStride]
      exact l)
  refine ⟨u,b0,g0,e,fun i v p x y0 a j k=>(y i _ p x y0 a j k).trans ?_⟩
  simp only [Hall.allLanes,axisRoot,←powStride,Nat.mul_comm _ 2]
  rfl
end Shop
end
section
variable [Quarter] [PhaseLaw] [Dual] [Reflect] [Venue.Char0]
variable {k s:ι→Nat}{z:ι→F.K}
namespace Shop
def jobWidth (n:Nat):=Hall.jobs (depth n)
def runtime (n:Nat):=Hall.strokes (groupDepth (reduced (batchOrder n)))
def pairs4 (n:Nat):=count4 n/2
omit F [Quarter] [PhaseLaw] [Dual] [Reflect] [Venue.Char0] in
theorem pairs (n:Nat):2*pairs4 n=count4 n:=by
  unfold pairs4
  change 2*(4^(od n+1)/2)=4^(od n+1)
  rw [Nat.pow_succ];omega
theorem forge (h:b.Shop n k) (N:b.FreeWord s) (p:∀i,0<s i)
    (fit:∀i,s i≤orders (n i)) (e:∀i,orders (n i)≤8*s i)
    (Z:b.Computes sc z)(hz:∀i,PrimRoot (z i^2) (s i)):
    b.Staged (fun i=>label (n i)) (fun i=>jobWidth (n i)*s i) (fun i=>runtime (n i))
       (fun i=>depth (n i)) (fun i _=>Hall.allLanes (s i) (z i^2)):=by
  have ⟨G,X⟩:=(And.intro h.odd h.raw)
  have v i:z i≠0:=fun a=>(hz i).ne_zero (ne_of_gt (p i)) (by rw [pow_succ,a,mul_zero])
  have Y:=Tone.base G.degree G.pos Z (fun i=>norm (mul_pos (by decide:0<2) (p i))
    (by rw [powStride];exact (hz i).pow_eq_one)) v
  have r i v (q:PrimRoot v (label (n i))):=lens_prim (h.pos i) q
  have W:=(WordIn.wc 8).mul N
  have A:=h.bunch X r W e
  have B:=h.bunch X.flip (fun i v hv=>(r i v hv).inv) W e
  have J i:count4 (n i)*(8*s i)=pairs4 (n i)*(2*(8*s i)):=by rw [←pairs];ac_rfl
  have H:b.Hall (fun i=>label (n i)) (fun i=>pairs4 (n i)) (fun i=>8*s i) (fun i=>orders (n i))
      (fun i=>groupDepth (reduced (batchOrder (n i)))+2) (fun i=>depth (n i)) (fun i v=>lens (n i) v^2):=by
    refine ⟨(h.R.div (.wc 2)).grain _,W.grain _,h.size.grain _,fun _=>(h.axes.good _).extent_pos,e,
      fun _=>Nat.succ_pos _,?_,Staged.twins _ (A.reframe J) e,?_⟩
    · intro i;rw [←J]
      exact (pow_le_pow_left (by decide:2≤4) _).via (Nat.le_mul_of_pos_right _ (mul_pos (by decide) (p i)))
    have t:=Staged.twins _ (B.reframe J) e
    simpa only [invPower] using t
  have g:=H.plates 8 (by decide) G h.quarter (N.grain _) p fit X Y r (fun i _ _=>hz i)
  have eq i:pairs4 (n i)*(2*(8*s i))=jobWidth (n i)*s i:=by
    rw [←J];change _=8*count4 (n i)*s i;ac_rfl
  exact (g.reframe eq).rewrite (fun _=>by unfold runtime Hall.strokes;omega) (fun _ _ _ _ _ _=>rfl)
end Shop
end
section
namespace Shop
abbrev caseTy:=Ty.p primeListTy (Ty.p w w)
def casing (n:Nat):Cell caseTy:=(primeListT (largeModulusAxes n),batchOrder n,count4 n)
abbrev baseTy:=Ty.p caseTy walkTy
def gantry (n:Nat):Cell baseTy:=(casing n,walk (label n) (oddRadix n) (od n))
structure Fixed (b:Bench m ι)(n:ι→Nat):Prop where
  num:b.FreeWord n
  pos:∀i,0<n i
  broad:∀i,4≤axisBudget (n i)
theorem Fixed.move {κ:Type u}{u:Bench m κ}{f:κ→ι}(h:Fixed b n)(g:u.FreeReads b f):Fixed u (fun i=>n (f i)):=
  ⟨h.num.transfer g,fun _=>h.pos _,fun _=>h.broad _⟩
namespace Fixed
variable (h:Fixed b n)
include h
theorem oddRoom:Small b.size (fun i=>label (n i)):=
  ((Small.const _ 2).mul h.num.small).mono fun i=>(deck_at (h.pos i) (Modulus.height (n i))).top
theorem room:Small b.size (fun i=>count4 (n i)):=
  ((Small.const _ 4).mul h.oddRoom).mono fun i=>four_bound (h.pos i) (h.broad i)
theorem packed:b.Computes caseTy fun i=>casing (n i):=by
  let S i:=axisBudget (n i)
  let q:=b.extend w S
  let U:=(WordIn.wc 2).mul (h.num.grain b.size)
  have K:b.PolyWord S:=(U.logarithm U.small).add (.wc 1)
  have J:q.FreeWord S:=⟨.second,K.small⟩
  have G:q.LenCtx S n:=⟨h.num.transfer (.extend b (t:=Ty.w) S),J,fun _=>rfl,h.pos⟩
  have v:q.Computes primeListTy (fun i=>primeListT (largeModulusAxes (n i))):=
    PolyCan.weaken G.largeModulusAxes_in.tape (.self _) K.small
  have o:q.Computes Ty.w (fun i=>batchOrder (n i)):=PolyCan.weaken G.batchOrderG.dry (.self _) K.small
  have l:q.PolyWord (fun i=>depth (n i)):=⟨v.fst.fst,G.largeModulusAxes_in.countB⟩
  have k:q.PolyWord (fun i=>count4 (n i)):=
    ((WordIn.wc 2).mul l).pow2 (h.room.mono fun i=>by
      show 2^(2*depth (n i))≤4^depth (n i);rw [Nat.pow_mul];exact le_refl _)
      |>.congr fun i=>by rw [Nat.pow_mul]
  exact (Can.id.pair K.dry).pipe (v.pair (o.pair k.dry))
theorem carrier (g:b.Now caseTy fun i=>casing (n i)):
    b.AxisCtx (fun i=>depth (n i)) (fun i=>radix (n i)) ∧ b.FreeWord (fun i=>orders (n i)) ∧
    b.FreeWord (fun i=>label (n i)) ∧ b.FreeWord (fun i=>tailPower (n i)):=by
  have H i:=largeAxes_logSpec _ (h.pos i)
  have V:=((Small.const _ 4).mul h.num.small).mono fun i=>le_of_lt (H i).upper
  have v:b.FreeWord (fun i=>orders (n i)):=⟨(g.fst.fst.snd.toPoly _).congr fun _=>(H _).square.agrees,
    V.mono fun _=>le_of_eq (H _).square.agrees.symm⟩
  have d:b.FreeWord (fun i=>depth (n i)):=⟨g.fst.fst.fst.toPoly _,
    ((Small.const _ 4).mul h.num.small).mono fun i=>(H i).count.via (axisBudget_le _ (h.pos i))⟩
  let L i:=depth (n i)
  have a:(b.scan L).FreeWord (fun i=>radix (n i.i) i.j):=
    ⟨(scanNow (t:=Ty.w) (x:=fun i=>radix (n i)) g.fst.snd).toPoly _,
      (v.small.reindex During.i).mono fun i=>Nat.le_of_dvd (H i.i).square.isles.good.extent_pos
        (split_axis (H i.i).square.isles i.j i.hj).1⟩
  have j:b.FreeWord (fun i=>od (n i)):=(d.sub (.wc 1)).congr fun _=>rfl
  let f (i:ι):During L:=⟨i,od (n i),Nat.lt_succ_self _⟩
  have t:b.FreeWord (fun i=>tailPower (n i)):=(a.transfer ((FreeReads.along b id).select (f:=f) j.toMoves)).congr
    fun i=>last_size (h.pos i)
  refine ⟨⟨d,fun i=>(H i).square.isles.good,v.small,a⟩,v,(v.div t).congr ?_,t⟩
  intro i
  rw [stem_size (h.pos i)];exact Nat.mul_div_cancel _ (two_pow_pos _)
theorem alphabet (g:b.Now caseTy fun i=>casing (n i)):
    b.AxisCtx (fun i=>od (n i)) (fun i=>oddRadix (n i)):=by
  have A:=(h.carrier g).1
  have d:b.FreeWord (fun i=>od (n i)):=(A.high.sub (.wc 1)).congr fun _=>rfl
  have E:=(FreeReads.scan b (fun i=>od (n i))).select (n:=fun i=>depth (n i))
    (f:=fun i:During (fun j=>od (n j))=>⟨i.i,i.j,Nat.lt_succ_of_lt i.hj⟩) Can.second
  refine ⟨d,fun i=>(deck_at (h.pos i) (Modulus.height (n i))).square.isles.good,
    h.oddRoom.mono fun i=>le_of_eq (deck_at (h.pos i) (Modulus.height (n i))).square.agrees.symm,
    (A.part.transfer E).congr ?_⟩
  intro i
  exact ite_eq_right (Nat.ne_of_lt i.hj)
theorem payment:b.Computes baseTy fun i=>gantry (n i):=by
  let Q:=fun i=>casing (n i)
  let E:=FreeReads.extend b (t:=caseTy) Q
  have a:=(h.move E)
  have Z:=newestMoves b (W:=fun _=>0) (t:=caseTy) Q
  have t:=(a.carrier Z).2.2.1
  have d:=walk_paid (t.grain _) (a.alphabet Z) (fun i=>safe_deck (h.pos i) (h.broad i) (Modulus.height _))
  exact (Can.id.pair h.packed).pipe (Can.second.pair d)
end Fixed
end Shop
end
section
namespace Shop
variable [Quarter] [PhaseLaw]
theorem Fixed.read {k:ι→Nat}(h:Fixed b n)(g:b.Now baseTy fun i=>gantry (n i))
    (R:b.Computes (Ty.a sc) fun i=>Tape.tab (k i+1) wheel)
    (g0:Small b.size fun i=>2^k i)(cap:∀i,batchOrder (n i)≤k i)(u:b.HasIConst):b.Shop n k:=by
  obtain ⟨A,W,T,S⟩:=h.carrier g.fst
  have a:b.FreeWord (fun i=>count4 (n i)):=⟨g.fst.snd.snd.toPoly _,h.room⟩
  have e:=h.alphabet g.fst
  have o:b.PolyWord (fun i=>batchOrder (n i)):=⟨g.fst.snd.fst.toPoly _,
    g0.mono fun i=>(cap i).via (le_of_lt Nat.lt_two_pow_self)⟩
  refine ⟨h.pos,⟨fun i=>safe_deck (h.pos i) (h.broad i) _,fun i=>(deck_at (h.pos i) (Modulus.height _)).square.agrees,
    T.grain _,(e.high.grain _).pow2 ?_,g.snd.snd.snd.toPoly _⟩,A,T,W,a,o,?_,cap,g0,R,u⟩
  · exact e.span.mono fun _=>extent_lower_pow _ _ _ (e.good _)
  exact (((S.grain _).logarithm S.small).add (.wc 1)).congr fun i=>by
    change (2^tailBit (n i)).log2+1=_
    rw [Nat.log2_two_pow]
end Shop
end

section
namespace Parcel
section
omit F
structure Plan (J t s:Nat) (r q:Axes)(l g:Nat):Prop where
  jobs:0<J
  side:0<s
  order:t=extent q g
  safe:Safe q g
  isles:Splits r l
  half:t≤2*count q g
  fit:t*J^l≤4*s
def packets (s D f:Nat):=(s-1)/D/f+1
def flat (y D f t:Nat)(q:Axes)(g k:Nat):=y/D/f*t+tap q g (y/D%f) k
def destination (J t:Nat)(r q:Axes)(l g i:Nat):=
  let A:=extent (lanes J r) l
  let B:=extent r l
  let u:=groove J r (i/B) l (i%B)
  (u.1/count q g*t+tap q g (u.1%count q g) 0)*A+u.2
namespace Plan
variable {J t s l g:Nat}{r q:Axes} (h:Plan J t s r q l g)
include h
theorem width:0<t:=by rw [h.order];exact h.safe.split.good.extent_pos
theorem fits:packets s (J^l) (count q g)*t*extent (lanes J r) l≤6*(s*extent r l):=by
  let f:=count q g
  let D:=J^l
  let k:=(s-1)/D/f
  have a:=Nat.div_mul_le_self ((s-1)/D) f
  have b:=Nat.mul_le_mul_right D a
  have u:k*f*D≤s:=b.via ((Nat.div_mul_le_self _ _).via (sub_le _ _))
  have v:=mul_le_mul_left k (mul_le_mul_right D h.half)
  change k*(t*D)≤k*(2*f*D) at v
  rw [Nat.mul_assoc 2,Nat.mul_left_comm k 2,←Nat.mul_assoc k f] at v
  rw [lanes_extent,←Nat.mul_assoc,←Nat.mul_assoc]
  refine mul_le_mul_right _ ?_
  change (k+1)*t*D≤6*s
  rw [Nat.mul_assoc,Nat.succ_mul]
  have r:t*D≤4*s:=h.fit
  omega
omit h in
theorem envelope {y:Nat}(hy:y<s):y/J^l/count q g<packets s (J^l) (count q g):=
  Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.div_le_div_right (by omega)))
theorem tap_bound (d k:Nat):tap q g d k<t:=by rw [h.order];exact h.safe.bd _ _
omit h in
theorem key {y j:Nat} (hj:j<extent r l):
    destination J t r q l g (y*extent r l+j)=
      flat y (J^l) (count q g) t q g 0*extent (lanes J r) l+(groove J r y l j).2:=by
  simp only [destination,div_join hj,mod_join hj,carry,flat]
theorem route {y j:Nat}(hy:y<s)(hj:j<extent r l)(k:Nat):
    flat y (J^l) (count q g) t q g k*extent (lanes J r) l+(groove J r y l j).2<
      packets s (J^l) (count q g)*t*extent (lanes J r) l:=
  lt_join (lt_join (envelope hy) (h.tap_bound _ _)) (sit h.isles h.jobs y hj)
theorem unique {y j u v k:Nat}(hj:j<extent r l)(hv:v<extent r l)(hk:k<2^g)
    (e:flat y (J^l) (count q g) t q g k*extent (lanes J r) l+(groove J r y l j).2=
      destination J t r q l g (u*extent r l+v)): k=0 ∧ y=u ∧ j=v:=by
  rw [key hv] at e
  have split {a b c d p:Nat} (hc:c<p) (hd:d<p) (e:a*p+c=b*p+d):a=b ∧ c=d:=by
    simpa only [div_join hc,div_join hd,mod_join hc,mod_join hd] using
      And.intro (congrArg (·/p) e) (congrArg (·%p) e)
  obtain ⟨d,g0⟩:=split (sit h.isles h.jobs y hj) (sit h.isles h.jobs u hv) e
  obtain ⟨p,a⟩:=split (h.tap_bound _ _) (h.tap_bound _ _) d
  obtain ⟨b,c⟩:=h.safe.isolate (mod_lt _ h.safe.labels.extent_pos)
    (mod_lt _ h.safe.labels.extent_pos) hk a
  refine ⟨c,apart h.isles h.jobs hj hv (Prod.ext ?_ g0)⟩
  rw [carry,carry,←Nat.div_add_mod (y/J^l) (count q g),←Nat.div_add_mod (u/J^l) (count q g),p,b]
theorem port:AxisTensor.Port (s*extent r l) (packets s (J^l) (count q g)*t*extent (lanes J r) l)
    (destination J t r q l g):=by
  have p:=h.isles.extent_pos
  have e i:=mod_lt i p
  refine ⟨fun i hi=>?_,fun i _ j _ z=>?_⟩
  · rw [←Nat.div_add_mod' i (extent r l),key (e i)]
    exact h.route ((div_lt_iff_lt_mul p).mpr hi) (e i) 0
  rw [←Nat.div_add_mod' i (extent r l),←Nat.div_add_mod' j (extent r l),key (e i)] at z
  have H:=h.unique (e i) (e j) (two_pow_pos _) z
  rw [←Nat.div_add_mod i (extent r l),←Nat.div_add_mod j (extent r l),H.2.1,H.2.2]
end Plan
end
end Parcel
end
section
namespace Parcel
def encoded (J t s:Nat)(r q:Axes)(l g:Nat)(x:Line):Tape F.K:=
  let A:=extent (lanes J r) l
  Tape.sow (packets s (J^l) (count q g)*t*A) (s*extent r l) 0
    fun j=>(destination J t r q l g j,x j)
def stash (J t s:Nat)(r q:Axes)(l g:Nat)(x:Line)(b:Nat):Line:=fun k=>
  (encoded J t s r q l g x).look (b*extent (lanes J r) l+k) 0
def peak (J t:Nat)(r q:Axes)(l g y:Nat)(x:Nat→Line)(j:Nat):Line:=fun i=>
  x ((y/J^l/count q g)*t+i) (groove J r y l j).2
def Steer (J t d a:Nat)(r:Axes)(l:Nat)(f:Nat→Festival)(z:Line):Prop:=
  sync (lanes J r) l d a f ∧ ∀p<l,∀v,PrimRoot v t→∀x:Line,∀j<J*r p,
    (f p).go t v x j=Hall.allLanes (r p) (z p) x j
namespace Plan
variable {J t s l g a d:Nat}{r q:Axes}{f:Nat→Festival}{z:Line} (h:Plan J t s r q l g)
include h
theorem stored (x:Line){y j:Nat}(hy:y<s)(hj:j<extent r l):
    decode q g (peak J t r q l g y (stash J t s r q l g x) j) (y/J^l%count q g)=x (y*extent r l+j):=by
  rw [clean]
  · have z:=h.port.read (0:F.K) x (lt_join hy hj)
    rw [key hj] at z
    exact z
  intro k hk nk
  refine Tape.sow_look_unwritten (h.route hy hj k) ?_
  intro u _ eq
  change destination J t r q l g u=_ at eq
  rw [←Nat.div_add_mod' u (extent r l)] at eq
  exact nk (h.unique hj (mod_lt _ h.isles.extent_pos) hk eq.symm).1
theorem component (st:Steer J t d a r l f z)(x:Nat→Line)(y:Nat){i:Nat}(hi:i<extent r l)
    (v:F.K)(pv:PrimRoot v t):
    Phase.val t v (peak J t r q l g y ((Festival.weave t (lanes J r) l d f).play t x d) i)=
      idxApply (extent r l) (axisKron r (fun j=>powMat (z j)) l)
        (fun j=>Phase.val t v (peak J t r q l g y x j)) i:=by
  let P:=Festival.weave t (lanes J r) l d f
  let L:=lanes J r
  let I:=groove J r y l
  let c:=y/J^l/count q g
  have b:Splits L l:=fun j e=>(h.isles j e).via (Nat.le_mul_of_pos_left _ h.jobs)
  have k:=sit h.isles h.jobs y hi
  have G:∀j<l,∀u<L j,∀c<L j,sheet f t v d j u c=Hall.allLanes (r j) (z j) (fun b=>idxOne b c) u:=by
    intro j hj u hu c _
    rw [sheet,←(st.1 j hj).2];exact st.2 _ hj v pv _ _ hu
  change atLane t v (P.play t x d) c (I i).2=_
  rw [project pv.pow_eq_one,columns h.width pv.pow_eq_one b st.1 (le_refl _) _ k]
  refine Eq.trans ?_ (skimK h.isles h.jobs z y (atLane t v x c) hi)
  exact S_congr fun u hu=>congrArg (· * atLane t v x c u) (chart_change b G _ _ k hu)
theorem extract [Venue.Char0] [Quarter] [PhaseLaw] (st:Steer J t d a r l f z)(x:Line){y i:Nat}(hy:y<s)(hi:i<extent r l):
    decode q g (peak J t r q l g y
      ((Festival.weave t (lanes J r) l d f).play t (stash J t s r q l g x) d) i) (y/J^l%count q g)=
      idxApply (extent r l) (axisKron r (fun j=>powMat (z j)) l)
        (fun j=>x (y*extent r l+j)) i:=by
  let A:=axisKron r (fun j=>powMat (z j)) l
  let X:=peak J t r q l g y (stash J t s r q l g x)
  let Y:Line:=fun b=>idxApply (extent r l) A (fun j=>X j b) i
  refine Eq.trans (h.safe.preserves (knot_primitive _ h.safe.split.good.extent_pos) (y:=Y) ?_ _) ?_
  · rw [←h.order]
    intro v p
    refine (h.component st _ y hi _ p).trans ?_
    simp only [Phase.val,freq,idxApply,Y,X,A,S_lmul]
    rw [S_comm]
    exact S_congr fun _ _=>S_congr fun _ _=>mul_left_comm ..
  refine Eq.trans ?_ (idxApply_congr A (fun j hj=>h.stored x hy hj) i)
  simp only [decode,idxApply,Y,X,S_lmul]
  rw [S_comm]
  exact S_congr fun _ _=>S_congr fun _ _=>mul_left_comm ..
end Plan
end Parcel
end

section
namespace Parcel

open Pro9.B10.Sparse
def invoice (rate:Nat→Nat) (n t g d l:Nat):=
  n+n*2^g+d*(n*(10+Pro9.B10.Sparse.height t+rate l))
set_option maxHeartbeats 1800000 in
theorem rotate [Venue.Char0] [Quarter] [PhaseLaw] {s J g:ι→Nat} {odd:ι→Axes}
    {cl:Paint} {z x:ι→Line} {rate:Nat→Nat} {u:ι→Nat→Festival}
    (hE:b.RateTableEngine fun _=>rate) (mono:∀⦃j k⦄,j≤k→rate j≤rate k)
    (h:b.AxisCtx l r) (time:b.FreeWord d)(side:b.FreeWord t)
    (stock:(b.scan l).Now rollTy fun j=>roll (t j.i) (J j.i*r j.i j.j) (u j.i j.j))
    (H:∀i,Plan (J i) (t i) (s i) (r i) (odd i) (l i) (g i))
    (len:b.FreeWord n) (dim:∀i,n i=s i*extent (r i) (l i))
    (hr:∀i,Steer (J i) (t i) (d i) (a i) (r i) (l i) (u i) (z i))
    (room:Margin n (fun i=>extent (lanes (J i) (r i)) (l i)) t)
    (wj:b.FreeWord J)(wf:b.FreeWord fun i=>count (odd i) (g i))
    (wm:b.FreeWord fun i=>2^g i)(wt:b.Now (Ty.a (Ty.a (p w sc))) fun i=>taps (t i) (odd i) (g i))
    (rd:(b.scan n).Now (c cl) fun j=>x j.i j.j){plain:Bool}(low:plain=true→∀i,t i=1)(spin:plain=false→b.Now sc fun i=>Pro9.B10.Sparse.wheel (t i)):
    b.Moves (fun i=>invoice rate (n i) (t i) (g i) (d i) (l i*a i)) (Ty.a (c cl)) fun i=>
      Tape.tab (n i) (turn (r i) (l i) (s i) (z i) (x i)) := by
  let W i:=invoice rate (n i) (t i) (g i) (d i) (l i*a i)
  have Lanes:b.AxisCtx l (fun i=>lanes (J i) (r i)):=by
    refine ⟨h.high,fun i j hj=>(h.good i j hj).via (Nat.le_mul_of_pos_left _ (H i).jobs),
      ((Small.const _ 4).mul len.small).mono ?_,(wj.transfer (FreeReads.scan b l)).mul h.part⟩
    intro i
    change extent (lanes _ _) _≤4*n i
    rw [lanes_extent,dim,←Nat.mul_assoc]
    exact mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ (H i).width).via (H i).fit)
  have pV:b.Band t l d a (fun i=>lanes (J i) (r i)) u:=
    ⟨Lanes,time,side,fun i=>(H i).width,fun i=>(hr i).1,stock⟩
  let A i:=extent (lanes (J i) (r i)) (l i)
  let B i:=extent (r i) (l i)
  let K i:=packets (s i) (J i^l i) (count (odd i) (g i))
  let E i:=K i*t i
  have hs i:0<s i:=(H i).side
  have hp i:0<B i:=(h.good i).extent_pos
  have hl i:l i≤n i:=by rw [dim];exact le_trans (le_of_lt (h.good i).axes_le) (Nat.le_mul_of_pos_left _ (hs _))
  have fee:Dom W n:=Dom.of_le fun _=>le_trans (le_add_right ..) (le_add_right ..)
  have bound i:E i*A i≤6*n i:=by rw [dim];exact (H i).fits
  have hd:Dom W (fun i=>E i*A i):=⟨6,fun i=>by have:=bound i;dsimp only [W,invoice];omega⟩
  let M i:Cell (p w w):=(B i,A i)
  refine Can.bind ((h.width.pair pV.axis.width).weaken (fee.trans (Dom.of_le hl))) ?_
  let q:=b.extend _ M
  have Q:=FreeReads.extend b M
  have tu:=newestMoves (W:=fun _=>0) b M
  have wb:q.FreeWord B:=⟨tu.fst.toPoly _,h.span⟩
  have wa:q.FreeWord A:=⟨tu.snd.toPoly _,pV.axis.span⟩
  have ws:q.FreeWord s:=((len.transfer Q).div wb).congr fun i=>by rw [dim];exact Nat.mul_div_cancel _ (hp i)

  have wk:q.FreeWord K:=((((ws.sub (.wc 1)).div (wa.div wb)).div (wf.transfer Q)).add (.wc 1)).congr fun i=>by
    dsimp only [A,B,K,packets,id_eq];rw [lanes_extent,Nat.mul_div_cancel _ (hp i)]
  have we:q.FreeWord E:=wk.mul (pV.side.transfer Q)
  let P i y:=groove (J i) (r i) y (l i)
  let T i:Cell (Ty.a (Ty.a (p w w))):=Tape.tab (s i) fun y=>Tape.tab (B i) (P i y)
  have Y:=(FreeReads.scan q s).next Q
  have make:=arrayM (t:=Ty.a (p w w)) (u:=fun i _=>B i) ws
    (fun i y=>Tape.tab (B i) (P i y)) (grooveM (wj.transfer Y) (fun _=>(H _).jobs) (h.transfer Y) (pV.axis.transfer Y) (scanIndex ws))
  refine Can.bind (make.weaken ⟨2,fun i=>?_⟩) ?_
  · dsimp only;rw [Bill.constant];have d:=dim i
    have u:s i≤n i:=by rw [d];exact Nat.le_mul_of_pos_right _ (hp i)
    change n i=s i*B i at d
    unfold invoice;omega
  let C:=q.extend _ T
  have G:=FreeReads.extend q T
  have R:=G.next Q
  have lookup {κ:Type u} {D:Bench m κ} {f:κ→ι} (g:D.FreeReads C f)
      {y j:κ→Nat} (v:D.FreeWord y) (w:D.FreeWord j)
      (hy:∀e,y e<s (f e)) (hj:∀e,j e<B (f e)):
      D.Now (p Ty.w Ty.w) fun e=>P (f e) (y e) (j e):=by
    have t:=Can.pick (t:=Ty.a (p Ty.w Ty.w)) (n:=fun e=>s (f e))
      (fun e a=>Tape.tab (B (f e)) (P (f e) a)) ((newestMoves (W:=fun _=>0) q T).transfer g)
      v.toMoves hy
    exact Can.pick (t:=p Ty.w Ty.w) (n:=fun e=>B (f e)) (fun e=>P (f e) (y e)) t w.toMoves hj

  let L i:=destination (J i) (t i) (r i) (odd i) (l i) (g i)
  have bp i:AxisTensor.Port (n i) (E i*A i) (L i):=by rw [dim];exact (H i).port
  have length:=len.transfer R
  have ea:=(we.mul wa).transfer G
  have small {κ:Type u} {D:Bench m κ} {f:κ→ι} {y j:κ→Nat} (e:D.FreeReads C f)
      (v:D.Now (p Ty.w Ty.w) fun i=>P (f i) (y i) (j i)) (hy:∀i,y i<s (f i))(hj:∀i,j i<B (f i)):
      D.FreeWord (fun i=>(P (f i) (y i) (j i)).1) ∧ D.FreeWord (fun i=>(P (f i) (y i) (j i)).2):=by
    refine ⟨⟨v.fst.toPoly _,(ws.transfer (e.next G)).small.mono fun i=>?_⟩,
      ⟨v.snd.toPoly _,(wa.transfer (e.next G)).small.mono fun i=>?_⟩⟩
    · unfold P;rw [carry];exact le_trans (div_le_self ..) (le_of_lt (hy _))
    exact le_of_lt (sit (h.good _) (H _).jobs _ (hj _))
  have label_bd (i:ι) (u:Nat) : u%count (odd i) (g i)<t i:=by
    rw [(H i).order];exact lt_of_lt_of_le (mod_lt _ (H i).safe.labels.extent_pos) (H i).safe.count_le
  have put:(C.scan n).Now Ty.w (fun v=>L v.i v.j):=by
    have Z:=FreeReads.scan C n
    have a:=wa.transfer (Z.next G)
    have b:=wb.transfer (Z.next G)
    have j:=scanIndex length
    have hy (e:During n):e.j/B e.i<s e.i:=(div_lt_iff_lt_mul (hp e.i)).mpr (lt_of_lt_of_le e.hj (le_of_eq (dim e.i)))
    have hx (e:During n):e.j%B e.i<B e.i:=mod_lt _ (hp _)
    have v:=lookup Z (j.div b) (j.residue b) hy hx
    obtain ⟨k,r0⟩:=small Z v hy hx
    have V:=Z.next R
    have o:=wf.transfer V
    have a0:=pV.side.transfer V
    have c:=chip_paid (b:=C.scan n) (wt.transfer V) (k.residue o).toMoves (Can.wc 0)
      (fun _=>label_bd _ _) (fun _=>(H _).width)
    have u:(C.scan n).FreeWord (fun e=>tap (odd e.i) (g e.i) ((P e.i (e.j/B e.i) (e.j%B e.i)).1%count (odd e.i) (g e.i)) 0):=
      ⟨c.fst.toPoly _,a0.small.mono fun _=>le_of_lt ((H _).tap_bound ..)⟩
    exact (((((k.div o).mul a0).add u).mul a).add r0).toMoves
  let I i:Cell (Ty.a (c cl)):=encoded (J i) (t i) (s i) (r i) (odd i) (l i) (g i) (x i)
  let F i:=stash (J i) (t i) (s i) (r i) (odd i) (l i) (g i) (x i)
  have write:=AxisReels.scatterView (t:=c cl) (C:=L) (x:=x) length ea put (rd.transfer (AxisCtx.scanInstant R))
  have write':C.Moves W (Ty.a (c cl)) I:=(write.weaken (hd.add fee)).congr fun i=>by
    unfold I encoded
    dsimp only
    rw [←dim];rfl
  refine Can.bind write' ?_
  let D:=C.extend _ I
  have U:=FreeReads.extend C I
  have Y:=U.next G
  have V:=Y.next Q
  have op:=pV.transfer V
  have input:D.Access cl E A F:=by
    intro κ b f e j R ew jw _ _
    exact ((newestMoves (W:=fun _=>0) C I).transfer R).look ((ew.mul (wa.transfer (R.next Y))).add jw).toMoves

  let Fes i:=Festival.weave (t i) (lanes (J i) (r i)) (l i) (d i) (u i)
  have pass:=op.program (N:=n) (P:=K) room (wa.transfer Y) (wk.transfer Y) input (hE.transfer V) (plain:=plain) low (fun e=>(spin e).transfer V)
  have safe i:sound (A i) (l i*a i) (Fes i):=(pV.sound i).cover _
  refine Can.bind (pass.weaken ⟨8,fun i=>?_⟩) ?_
  · change programFee plain (n i) (A i) (t i) (K i) rate (Fes i)+1≤8*(W i+1)
    refine le_trans (Nat.add_le_add_right (programFee_le (plain:=plain) (p:=(Fes i)) (H i).width (safe i) mono) _) ?_
    let k:=10+Pro9.B10.Sparse.height (t i)+rate (l i*a i)
    have j:=Nat.le_mul_of_pos_right (n i) (show 0<k by unfold k;omega)
    have b0:0<n i:=by rw [dim];exact mul_pos (hs _) (hp _)
    have bd:K i*t i*A i*k≤6*(n i*k):=by rw [←Nat.mul_assoc 6];exact mul_le_mul_right _ (bound _)
    have o:=mul_le_mul_left (d i) (show 1+(n i+K i*t i*A i*k)≤8*(n i*k) by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (d i) 8] at o
    change d i+d i*(n i+K i*t i*A i*k)+1≤8*(n i+n i*2^g i+d i*(n i*k)+1)
    omega
  let B0 i:Cell (Rooms cl):=stage cl (A i) (E i) (t i) (Fes i) (F i) (d i)
  let D':=D.extend _ B0
  have R':=FreeReads.extend D B0
  have out:D'.Access cl E A (fun i=>(Fes i).play (t i) (F i) (d i)):=stage_read (b:=D') (cl:=cl) (E:=E) (x:=F) (d:=d) (t:=t) (pV:=Fes) safe (pV.length.transfer (R'.next V)) (fun _=>le_refl _)
    (input.transfer R') (newestMoves (W:=fun _=>0) D B0)
  have nn:=length.transfer (R'.next U)
  have j:=scanIndex nn
  have z0:=(FreeReads.scan D' n).next (R'.next U)
  have v:=ws.transfer (z0.next G)
  have hy (e:During n):e.j%s e.i<s e.i:=mod_lt _ (hs _)
  have hx (e:During n):e.j/s e.i<B e.i:=(div_lt_iff_lt_mul (hs _)).mpr
    (lt_of_lt_of_le e.hj (le_of_eq ((dim _).trans (Nat.mul_comm ..))))
  have p:=lookup z0 (j.residue v) (j.div v) hy hx
  obtain ⟨k,r0⟩:=small z0 p hy hx
  have z1:=z0.next R
  have o:=wf.transfer z1
  have get:=restore_live (cl:=cl) (x:=fun i:During n=>(Fes i.i).play (t i.i) (F i.i) (d i.i)) (P:=fun e:During n=>K e.i)
    (fun e=>(H e.i).safe) (fun e=>(H e.i).order) (pV.side.transfer z1)
    (wt.transfer z1) (k.residue o) (fun _=>label_bd _ _) (wm.transfer z1)
    (k.div o) (fun e=>by unfold P;rw [carry];exact Plan.envelope (hy e)) r0
    (fun e=>sit (H e.i).isles (H e.i).jobs _ (hx e)) (out.transfer (FreeReads.scan D' n))
  refine Can.weaken (arrayM (t:=c cl) (u:=fun i _=>2^(g i)) nn _ (get.congr ?_)) (Dom.of_le ?_)
  · intro e
    unfold P;rw [carry]
    exact (H e.i).extract (hr _) _ (hy e) (hx e)
  intro i;rw [Bill.constant];exact le_add_right ..
end Parcel
end

section
namespace Parcel

section
omit F
def aux (n:Nat):=2*axisBudget n
def lead (n:Nat):=od n/2
def tail (n:Nat):=od n-lead n
def air (L D T:Nat):Prop:=100≤L ∧ 3*(L.log2+3+T*(L.log2+3+(3+2*D)))≤2*(L-1)
def Open (n:Nat):=air (axisBudget n) (depth (aux n)) (tail n)
instance (n:Nat):Decidable (Open n):=by unfold Open air;infer_instance
theorem aux_pos (n:Nat):0<aux n:=mul_pos (by decide) (Nat.succ_pos _)
theorem aux_width (n:Nat) (e:4≤axisBudget n):4≤axisBudget (aux n):=by
  apply Nat.succ_le_succ
  exact le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide:1<2)).mp
    (lt_of_le_of_lt (show 2^3≤2*aux n by unfold aux;omega) (logAbove _)))
theorem min_orders {n:Nat} (p:0<n):2*n≤orders n:=
  (largeAxes_logSpec _ p).lower.via (le_of_eq (largeAxes_logSpec _ p).square.agrees)
theorem upper_label (n:Nat):label (aux n)≤4*axisBudget n:=by
  have u:label (aux n)≤2*aux n:=(deck_at (aux_pos n) (Modulus.height _)).top
  unfold aux at *
  omega
theorem air_base {n:Nat} (o:Open n):100≤axisBudget n:=o.1
theorem allowance {n i:Nat}(p:0<n)(o:Open n)(e:i<od n):
    axisBudget n≤radix n i ∧ radix n i≤4*axisBudget n:=by
  have b:=air_base o
  have u:=(deck_at p (Modulus.height n)).vars i e
  change axisBudget n≤oddRadix n i ∧ oddRadix n i<Modulus.height n*2+1 at u
  have v:Modulus.height n=2*axisBudget n:=by rw [Modulus.height,ite_eq_right (by omega)]
  rw [v] at u
  have g:radix n i=oddRadix n i:=ite_eq_right (Nat.ne_of_lt e)
  rw [g]
  exact ⟨u.1,le_of_lt_succ u.2 |>.via (by omega)⟩
theorem aux_bounds {n i:Nat}(p:0<n)(o:Open n)(e:i<od n):
    radix n i≤orders (aux n) ∧ orders (aux n)≤8*radix n i:=by
  have a:=allowance p o e
  have b:=min_orders (aux_pos n)
  have h:=largeAxes_logSpec _ (aux_pos n)
  have c:orders (aux n)<4*aux n:=by exact lt_of_le_of_lt (le_of_eq h.square.agrees.symm) h.upper
  generalize orders (aux n)=x at *
  unfold aux at b c
  omega
theorem guard_order {n:Nat}(p:0<n)(o:Open n):batchOrder (aux n)≤batchOrder n:=by
  have s:=air_base o
  have lo:2^(axisBudget n-1)≤2*n:=log2_self_le (ne_of_gt (mul_pos (by decide) p))
  have hi (l:Nat) (h:100≤l):4*l≤2^(l-1):=by
    induction l with
    | zero=>omega
    | succ l ih=>
      by_cases e:l=99
      · subst l;decide
      have v:=ih (by omega)
      rw [Nat.succ_sub_one,show l=l-1+1 by omega,Nat.pow_succ]
      omega
  have t:=le_trans (hi _ s) lo
  have e:aux n≤n:=by unfold aux;omega
  exact Nat.add_le_add_right (Nat.add_le_add_right (Pro9.B10.Q64.lmono (pow_le_pow_left
    (Nat.add_le_add_right (Nat.succ_le_succ (Pro9.B10.Q64.lmono (mul_le_mul_left 2 e))) 2) 2)) 13) 2
theorem exponent (n:Nat):Shop.jobWidth n=2^(3+2*depth n):=by
  rw [Nat.pow_add,Nat.pow_mul];rfl
theorem headroom {n l:Nat}{r:Axes}(p:0<n)(o:Open n)(hl:l≤tail n)
    (h:∀i<l,r i≤4*axisBudget n):
    (label (aux n)*extent (lanes (Shop.jobWidth (aux n)) r) l)^3≤orders n^2:=by
  let L:=axisBudget n
  let u:=L.log2+3
  let e:=3+2*depth (aux n)
  have b:4*L≤2^u:=by
    have w:=logAbove L
    unfold u;rw [show L.log2+3=L.log2+1+2 by omega,Nat.pow_add];omega
  have cap:extent (lanes (Shop.jobWidth (aux n)) r) l≤2^(l*(u+e)):=by
    rw [Nat.mul_comm,Nat.pow_mul,Nat.pow_add,exponent,Nat.mul_comm (2^u)]
    induction l with
    | zero=>exact le_refl _
    | succ l ih=>
      rw [extent,Nat.pow_succ]
      exact Nat.mul_le_mul (ih (by omega) (fun i x=>h i (by omega)))
        (mul_le_mul_left _ ((h _ l.lt_succ_self).via b))
  have v:=pow_le_pow_left (Nat.mul_le_mul ((upper_label n).via b) cap) 3
  rw [←Nat.pow_add,←Nat.pow_mul,Nat.mul_comm _ 3] at v
  have lo:2^(L-1)≤2*n:=log2_self_le (ne_of_gt (mul_pos (by decide) p))
  have z:=pow_le_pow_left (lo.via (min_orders p)) 2
  rw [←Nat.pow_mul,Nat.mul_comm _ 2] at z
  exact v.via ((Nat.pow_le_pow_right (by decide) ((mul_le_mul_left 3
    (Nat.add_le_add_left (mul_le_mul_right (u+e) hl) u)).via o.2)).via z)
end
end Parcel
end
section
namespace Parcel

section
omit F
theorem job_pos (n:Nat):0<Shop.jobWidth n:=by rw [exponent];exact two_pow_pos _
theorem label_pos (n:Nat):0<label (aux n):=by
  have h:=deck_at (aux_pos n) (Modulus.height (aux n))
  exact lt_of_lt_of_le h.square.isles.good.extent_pos (le_of_eq h.square.agrees.symm)
theorem collar_bound (n:Nat):Pro9.B10.Sparse.height (label (aux n))+4<batchOrder n+1:=by
  apply (Nat.pow_lt_pow_iff_right (by decide:1<2)).mp
  change Pro9.B10.Sparse.Dyad.P (Pro9.B10.Sparse.height (label (aux n)))<2^(batchOrder n+1)
  rw [Pro9.B10.Sparse.Dyad.faceP,batchOrder,largeAxisLogBound,show ∀x:Nat,x+13+2+1=x+1+15 by omega,Nat.pow_add]
  have A:=logAbove ((axisBudget n+2)^2)
  have B:=Nat.le_self_pow (by decide:2≠0) (axisBudget n+2)
  have C:label (aux n)≤4*axisBudget n:=upper_label _
  have D:= (Pro9.B10.Sparse.aperture (label (aux n)) (label_pos n)).2.1
  omega
theorem cube {u v:Nat}(h:u^3≤v^3):u≤v:=
  Nat.le_of_not_gt fun e=>Nat.not_lt_of_ge h (Nat.pow_lt_pow_left e (by decide))
theorem space {n l s:Nat}{r:Axes}(p:0<n)(o:Open n)(hl:l≤tail n)
    (h:∀i<l,r i≤4*axisBudget n)(e:orders n=s*extent r l) (c:Splits r l):
    Plan (Shop.jobWidth (aux n)) (label (aux n)) s r (oddRadix (aux n)) l (od (aux n)):=by
  have u:=aux_pos n
  have v:=aux_width n (le_trans (by decide) (air_base o))
  have w:=le_trans (headroom p o hl h) (Nat.pow_le_pow_right (show 0<orders n by
    exact (largeAxes_logSpec _ p).square.isles.good.extent_pos) (by decide:2≤3))
  have d:=cube w
  rw [lanes_extent,e,←Nat.mul_assoc] at d
  have s0:0<s:=Nat.pos_of_mul_pos_right (show 0<s*extent r l by
    rw [←e];exact (largeAxes_logSpec _ p).square.isles.good.extent_pos)
  exact ⟨job_pos _,s0,(deck_at u (Modulus.height _)).square.agrees,safe_deck u v _,
    c,half u v _,(Nat.le_of_mul_le_mul_right d c.extent_pos).via (Nat.le_mul_of_pos_left _ (by decide))⟩
theorem margin {A:ι→Nat}(p:∀i,0<n i)
    (e:∀i,(label (aux (n i))*A i)^3≤orders (n i)^2):
    Margin (fun i=>orders (n i)) A (fun i=>label (aux (n i))):=by
  intro j
  let C:=4^(3*j)*((3*j+2)^(3*j)*2)
  refine ⟨C+1,fun i=>?_⟩
  let N:=orders (n i)
  let L:=axisBudget (n i)
  have pos:0<N:=(largeAxes_logSpec _ (p i)).square.isles.good.extent_pos
  have x:A i^3≤N^2:=(pow_le_pow_left (Nat.le_mul_of_pos_left _ (label_pos _)) 3).via (e i)
  have B:(label (aux (n i))+2)^(j*3)≤C*N:=by
    rw [Nat.mul_comm j 3]
    have h:label (aux (n i))+2≤4*(L+2):=by have:label (aux (n i))≤4*L:=upper_label _;omega
    refine (pow_le_pow_left h _).via ?_
    rw [Nat.mul_pow,show C*N=4^(3*j)*((3*j+2)^(3*j)*(2*N)) by unfold C;ac_rfl]
    exact mul_le_mul_left _ ((Pro8.SpinBlock.poly_bound _ _).via (mul_le_mul_left _
      ((axisBudget_pow _ (p i)).via (by have a:2*n i≤N:=min_orders (p i);omega))))
  have z:A i*(label (aux (n i))+2)^j≤C*N:=by
    apply cube
    rw [Nat.mul_pow,←Nat.pow_mul]
    refine (Nat.mul_le_mul x B).via ?_
    rw [Nat.mul_pow,Nat.pow_succ N 2,Nat.mul_left_comm (N^2)]
    exact mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
  change A i*(label (aux (n i))+2)^j+1≤(C+1)*(N+1)
  rw [Nat.succ_mul,Nat.mul_succ]
  omega
end
end Parcel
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
section
namespace Parcel

section
omit F
open Pro9.B10.Q64
theorem steady {n:Nat}(p:0<n)(v:1024≤(axisBudget n).log2):Open n:=by
  let L:=axisBudget n
  let g:=L.log2
  let r:=od (aux n)
  let k:=tail n
  let e:=3+2*(r+1)
  have base:2^g≤L:=log2_self_le (ne_of_gt (Nat.succ_pos _))
  change 1024≤g at v
  have H:64*(g+1)^1≤2^g:=power_volume (by omega)
  rw [Nat.pow_one] at H
  have q:od n*g<L:=by
    apply (Nat.pow_lt_pow_iff_right (by decide:1<2)).mp
    rw [Nat.mul_comm,Nat.pow_mul]
    exact lt_of_le_of_lt ((pow_le_pow_left base _).via (largeAxes_logSpec _ p).seats) (axisBudget_above n)
  have g0:g≤axisBudget (aux n):=by
    have z:=lmono (show L≤2*aux n by change L≤2*(2*L);omega)
    exact z.via (le_add_right ..)
  have a:10*r<g+3:=by
    apply (Nat.pow_lt_pow_iff_right (by decide:1<2)).mp
    rw [Nat.pow_mul]
    refine lt_of_le_of_lt ((pow_le_pow_left (v.via g0) _).via (largeAxes_logSpec _ (aux_pos n)).seats) ?_
    have h:L<2^(g+1):=logAbove L
    rw [show g+3=g+1+2 by omega,Nat.pow_add];change 2*(2*L)<_;omega
  have h:2*k≤od n+1:=by unfold k tail lead;omega
  have t:=Nat.mul_le_mul h (show 4*(g+3+e)≤5*g by unfold e;omega)
  have r0:8*(k*(g+3+e))≤5*(od n*g)+5*g:=by
    rw [show 8=2*4 from rfl,show 2*4*(k*(g+3+e))=2*k*(4*(g+3+e)) by ac_rfl]
    exact t.via (by rw [Nat.succ_mul,Nat.mul_left_comm];exact le_refl _)
  change 100≤L ∧ 3*(g+3+k*(g+3+e))≤2*(L-1)
  omega
theorem admitted:Tail Open:=by
  refine ((far 1).and ((log_growth.next log_growth) (1024))).mono fun n h=>steady h.1 ?_
  exact h.2.via (lmono ((lmono (show n≤2*n by omega)).via (le_add_right ..)))
end
section
theorem gate {D:ι→Nat} (h:b.PolyWord fun i=>axisBudget (n i))
    (v:b.PolyWord fun i=>depth (n i))(o:b.PolyWord D)
    (e:∀i,D i=depth (aux (n i))):b.Decides fun i=>Open (n i):=by
  have g:=(h.logarithm h.small).add (.wc 3)
  have u:b.PolyWord (fun i=>od (n i)):=(v.sub (.wc 1)).congr fun _=>Nat.add_sub_cancel ..
  have t:=u.sub (u.div (.wc 2))
  have a:=g.add ((WordIn.wc 3).add ((WordIn.wc 2).mul (o.congr e)))
  exact Decides.both (Decides.le (.wc 100) h) (Decides.le
    ((WordIn.wc 3).mul (g.add (t.mul a))) ((WordIn.wc 2).mul (h.sub (.wc 1))))
end
end Parcel
end
end
end
end OAI.PowerSaving.RAM.Bench

namespace OAI.PowerSaving.Modulus
theorem orderLift (n:Nat) : 2^largeAxisLogBound n ≤ 2^batchOrder n :=
  Nat.pow_le_pow_right (by decide) (le_add_right _ 2)
end OAI.PowerSaving.Modulus
section
open OAI.PowerSaving.RAM.SumRing
section
namespace OAI.PowerSaving.RAM.Bench
open AxisTensor ReelKit Spectral Ty
noncomputable section
universe U V
variable [F:Venue]
section
variable {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {q : Bench m κ}
  {cl : Paint} {l d : ι→Nat} {r s : ι→Axes} {x : ι→Line}



end
open Modulus
section
variable {m : Bool} {ι : Type U} {b : Bench m ι}
  {cl : Paint} {l e S : ι→Nat} {r : ι→Axes} {x : ι→Line} {z : ι→F.K}

variable [Quarter] [PhaseLaw]
def twoPowRoots : Line := fun i => knot (2^i)

abbrev axisDataTy := p primeListTy (p w (p sc (p (a sc) (a sc))))
def axisData (n:Nat) : Cell axisDataTy :=
  let M:=largeModulusAxes n
  let e:=batchOrder n
  (primeListT M,e,Quarter.I,Tape.tab (e+1) twoPowRoots,Tape.tab M.l (batchChirps n false))

theorem axisData_words {n:ι→Nat} (hP:b.Now axisDataTy fun i=>axisData (n i))
    (ha:Small b.size fun i=>(largeModulusAxes (n i)).l)
    (hs:Small b.size fun i=>2^batchOrder (n i)) (hn:∀i,0<n i) :
    b.FreeWord (fun i=>(largeModulusAxes (n i)).l) ∧ b.FreeWord (fun i=>batchOrder (n i)) ∧
    (b.scan fun i=>(largeModulusAxes (n i)).l).FreeWord fun d=>(largeModulusAxes (n d.i)).q d.j :=
  ⟨⟨hP.fst.fst.fst.toPoly _,ha⟩,⟨hP.snd.fst.toPoly _,hs.mono fun _=>le_of_lt Nat.lt_two_pow_self⟩,
    (scanNow (t:=w) (x:=fun i=>(largeModulusAxes (n i)).q) hP.fst.snd).toPoly _,
    (hs.reindex During.i).mono fun d=>le_trans ((largeAxes_logSpec _ (hn d.i)).sizes d.j d.hj) (orderLift _)⟩

end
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
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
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

omit F in
theorem ratioSq {a b n : Nat} (h : a<4*n) (g : 2 ≤ b) :
    (a/b)*(a/b) ≤ 8*n^3 := by
  have H : (a/b)*2 ≤ a := le_trans (mul_le_mul_left _ g)
    (Nat.div_mul_le_self a b)
  have hh : a/b ≤ 2*n := by omega
  calc
    _ ≤ (2*n)^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hh hh
    _ = 4*n^2 := Nat.mul_pow _ _ _
    _ ≤ 8*n*n^2 := mul_le_mul_right _ (by omega)
    _ = 8*n^3 := by rw [Nat.mul_assoc,Nat.mul_comm n,Nat.pow_succ n 2]

variable [Quarter] [PhaseLaw]
theorem dyadicSheet {e : ι→Nat} (he : b.FreeWord e)
    (hw : b.Now sc fun i=>knot (2^e i)) :
    b.Moves (fun i=>e i+1+Bill.total (fun j=>e i-j) (e i+1)) (a sc)
      (fun i=>Tape.tab (e i+1) twoPowRoots) := by
  have l:=he.add (.wc 1)
  refine arrayM (u:=fun i j=>e i-j) l _ ?_
  let D i:=e i+1
  have g:=FreeReads.scan b D
  let v (i:During D) j:=knot (2^e i.i)^2^j
  refine (sweep (t:=sc) ((he.transfer g).sub (scanIndex l)) v
    ((hw.transfer g).congr fun _=>by simp [v,pow_one]) ?_).congr fun i=>?_
  · intro _ _ _ _ x
    exact (x.mul x).congr fun d=>by
      change v d.i d.j*v d.i d.j=v d.i (d.j+1)
      unfold v;rw [←pow_add,Nat.pow_succ,mul_two]
  · have h:=le_of_lt_succ i.hj
    unfold v;rw [←Nat.pow_div h (by decide:0<2)]
    exact knot_factor (two_pow_pos _) (Nat.pow_dvd_pow _ h)
theorem batchRootTwoN (h : b.LenCtx S n) (g : ∀ i,IsBatchLargeLen (n i))
    (v:b.WordIn S fun i=>(largeModulusAxes (n i)).vol)
    (hz : b.PolyMoves S sc fun i => knot (batchWorkModulus (n i))) :
    b.PolyMoves S sc fun i => knot (2*n i) :=
  h.rootFromFactor (fun i=>batchWorkModulus_bound _ (h.pos i))
    (v.mul h.batchPowOrderG)
    (fun i=>by rw [batchWorkModulus,ite_eq_left (g i),batchLargeWorkModulus,Nat.mul_assoc,Nat.mul_comm (2*n i)]) hz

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
  frequency : ∀ {κ:Type U} {q:Bench m κ} {f:κ→ι} {cl:Paint} {x:κ→Line},
    q.FreeReads b f → (r:Bool) →
    q.MethodMoves method (fun i=>n (f i)) (a (c cl)) (fun i=>Tape.tab (N (f i)) (x i)) →
    q.MethodMoves method (fun i=>n (f i)) (a (c cl)) fun i=>
      Tape.tab (N (f i)) (freq (N (f i)) (signedRoot r (N (f i))) (x i))
theorem signP (ret : Bool) (h : ∀ i,0<n i) (g : b.PolyMoves S sc fun i => knot (n i)) :
    b.PolyMoves S sc fun i => signedRoot ret (n i) := by
  cases ret
  · exact g
  · exact g.inv fun i => (knot_primitive _ (h i)).ne_zero (ne_of_gt (h i))
namespace LenCtx
theorem actualBatchAxisData_dry (h:b.LenCtx S n) (g:∀i,IsBatchLargeLen (n i))
    (hz:b.Now sc fun i=>knot (batchWorkModulus (n i))) :
    b.PolyMoves S axisDataTy fun i=>axisData (n i) := by
  let M i:=largeModulusAxes (n i)
  let D i:=batchOrder (n i)
  let L i:=(M i).l
  let T i:Cell (p primeListTy (p w sc)):=(primeListT (M i),D i,knot (batchWorkModulus (n i)))
  let B:=b.extend _ T
  have a:=h.transfer (FreeReads.extend b T)
  have H:=h.largeModulusAxes_in
  refine PolyCan.lift2 (H.tape.pair (h.batchOrderG.dry.pair (hz.toPoly _))) ?_ Can.bind
  have r:=newestMoves b (W:=fun _=>0) T
  have e:B.WordIn S D:=⟨.fst (.snd .second),h.batchOrderG.small⟩
  have z:B.PolyMoves S sc (fun i=>knot (batchWorkModulus (n i))):=.snd (.snd .second)
  have vol:B.FreeWord (fun i=>(M i).vol):=⟨r.fst.fst.snd.toPoly _,H.volume⟩
  have hl:B.FreeWord L:=⟨r.fst.fst.fst.toPoly _,H.countB⟩
  have bound i:=batchWorkModulus_bound _ (h.pos i)
  have size:=a.num.grain S
  have span:=a.batchPowOrderS.trans a.budgetFree.small
  have u:=a.rootFromFactor (k:=fun i=>2*(M i).vol) bound (size.mul (e.twoPow a.batchOrderS span))
    (fun i=>by rw [batchWorkModulus,ite_eq_left (g i),batchLargeWorkModulus,Nat.mul_right_comm 2,Nat.mul_assoc,Nat.mul_comm (2*_)];rfl) z
  have f:=a.rootFromFactor (k:=fun i=>2^D i) bound (((WordIn.wc 2).mul size).mul (vol.grain S)) (fun i=>ite_eq_left (g i)) z
  have se:=a.batchOrderS
  have l:=se.add (.const _ 1)
  let A:=Bench.mk (m:=m) b.size (p w sc) fun i=>(D i,knot (2^D i))
  have hv:B.PolyMoves S (Ty.a sc) (fun i=>Tape.tab (D i+1) twoPowRoots) :=
    (e.dry.pair f).pipe (PolyCan.of_can (dyadicSheet (b:=A) ⟨.first,e.small⟩ .second)
      (l.add ((l.mul se).mono fun i=>le_trans (Bill.total_le fun _ _=>sub_le ..)
        (le_of_eq (Bill.constant ..)))))
  refine (r.fst.toPoly _).pair (e.dry.pair ((hv.pair ?_).pipe (Can.pair ?_ .id)))
  · let Z i:=knot (2*(M i).vol)
    let C:=B.extend sc Z
    have J:=FreeReads.extend B (t:=sc) Z
    have G:=FreeReads.scan C L
    have hw:=newestMoves B (W:=fun _=>0) (t:=sc) Z
    have HG:=a.transfer (G.next J)
    have ratio:=(vol.transfer (G.next J)).div
      ⟨(scanNow (t:=w) (x:=fun i=>(M i).q) (Moves.transfer r.fst.snd J)).toPoly _,
       (span.reindex _).mono fun d=>le_trans ((largeAxes_logSpec _ (h.pos d.i)).sizes d.j d.hj) (orderLift _)⟩
    have spec i:=(largeAxes_logSpec _ (h.pos i)).toAxesSpec
    have HD:=powByBits_moves ((WordIn.wc 3).mul HG.budgetFree) (ratio.mul ratio) (hw.transfer G)
      (fun i=>lt_of_le_of_lt (ratioSq (spec i.i).upper ((spec i.i).square.isles.good i.j i.hj)) (HG.cubeExp_bound i))
    exact PolyCan.lift2 u (tabPoly ((hl.transfer J).grain S) H.countS
      (fun i=>batchChirps (n i) false) (t:=sc) (PolyCan.of_can HD (cubeExp_small _))) Can.bind
  · exact (Can.pick (t:=sc) (n:=fun i=>D i+1) (k:=fun _=>2) (fun _=>twoPowRoots) .first
      (.wc 2) (fun i=>Nat.lt_succ_of_le (le_add_left ..))).congr fun _=>knot_four
end LenCtx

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
    fun r=>h.frequency (r.next g)⟩
theorem volume_ge (h : b.ChirpCtx method n S N) (i) : 2*n i ≤ N i :=
  h.ac i ▸ (method.volume_bounds _ (h.dims.pos i)).1
theorem volume_lt (h : b.ChirpCtx method n S N) (i) : N i < 4*n i :=
  h.ac i ▸ (method.volume_bounds _ (h.dims.pos i)).2
theorem volume_pos (h : b.ChirpCtx method n S N) (i) : 0<N i := by
  have hh := h.volume_ge i; have hk := h.dims.pos i; omega
theorem dom (h : b.ChirpCtx method n S N) : Dom n N :=
  ⟨4,fun i => by have := h.volume_lt i; omega⟩
theorem chirp_moves (h : b.ChirpCtx method n S N) (r : Bool)
    (hp : b.Now (a sc) fun i => tablePow (signedRoot r (2*n i)) (S i))
    {k} (hk : b.FreeWord k) :
    b.Now sc fun i => chirp (signedRoot r (2*n i)) (k i) :=
  square_pow hp ((WordIn.wc 2).mul h.dims.num)
    (fun i => ⟨by have := h.dims.pos i; omega,h.dims.budget_eq i ▸ le_of_lt (axisBudget_above (n i))⟩)
    (fun i => (primitive_pr (2*n i) (by have := h.dims.pos i; omega) r).pow_eq_one) hk
end ChirpCtx

variable {cl : Paint} {x : ι → Line}

structure FourierKernel (method : FourierMethod) (m : Bool) : Prop where
  cutoffWord : ∀ {ι : Type U} {b : Bench m ι} {S n}, b.LenCtx S n →
    (b.WordIn S fun i => if method.large (n i) then 0 else 1) ∧ Small S (fun i=>2^method.order (n i))
  prepare : ∀ {ι:Type U} {b:Bench m ι} {S n}, b.LenCtx S n →
    (∀ i,method.large (n i)) → b.Now sc (fun i=>knot (method.modulus (n i))) →
    ∀{t:Ty}{x:ι→Cell t},
      (∀ {κ:Type U} {q:Bench m κ} {f:κ→ι},q.FreeReads b f →
        q.ChirpCtx method (fun i=>n (f i)) (fun i=>S (f i)) (fun i=>method.volume (n (f i))) →
        q.MethodMoves method (fun i=>n (f i)) t (fun i=>x (f i))) → b.MethodMoves method n t x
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
      Prod.ext (Venue.next _ _).symm (pow_succ ..).symm)).fst).congr fun d => ?_)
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
  let w i := signedRoot false (N i)
  let L (i:ι) : Cell (p (a (c l)) (a (c r))) :=
    (Tape.tab (N i) (freq (N i) (w i) (x i)),Tape.tab (N i) (freq (N i) (w i) (y i)))
  let D i := fetchC (N i) (w i) (x i) (y i)
  have hw := newestMoves b L (W:=fun _=>0)
  have HW := H.sizeL.transfer (FreeReads.extend b L)
  have access:b.FreeReads b id:=⟨Can.id,Small.self _⟩
  have hP : b.MethodMoves method n (a (c t)) fun i=>Tape.tab (N i) (D i) :=
    H.frequency access true (x:=fun i=>pointC (N i) (w i) (x i) (y i))
      (((H.frequency access false hx).pair (H.frequency access false hy)).bind (MethodMoves.of_moves
        (arrayNow (t:=c t) HW (fun i=>pointC (N i) (w i) (x i) (y i)) (mul (scanNow hw.fst) (scanNow hw.snd))) H.dom))
  let U (i:ι) : Cell (p (a (c t)) sc) := (Tape.tab (N i) (D i),(Nat.cast (N i):E.K)⁻¹)
  have G0 := FreeReads.extend b U
  have G := FreeReads.scan (b.extend _ U) n
  have hk := Moves.transfer (newestMoves b U (W:=fun _=>0)) G
  have hi := H.dims.num.transfer G0
  have j := scanIndex hi
  have HS := Can.pick (n:=fun i : During n=>N i.i) (t:=c t)
    (fun i=>D i.i) hk.fst j.toMoves (fun i=>lt_of_lt_of_le i.hj (H.fits i.i))
  exact (hP.pair (MethodMoves.of_moves (H.sizeL.numeralM.inv fun i=>cast_nz.mpr (ne_of_gt (H.volume_pos i))) H.dom)).bind
    (MethodMoves.of_moves (arrayNow hi _ (tail (G.next G0) j
      (hk.snd.mul HS))) (Dom.self n))

def linearCoeff (n:Nat) (x y:Line) : Line := fun i=>
  Venue.S (fun r=>Venue.S (fun s=>if r+s=i then x r*y s else 0) n) n

theorem ChirpCtx.product [Venue.Char0] {b:Bench true ι}
    (H:b.ChirpCtx method (fun i=>convLen (k i)) S N)
    {x y:ι→Line} (hx:b.Now (a (c .left)) fun i=>Tape.tab (k i) (x i))
    (hy:b.Now (a (c .right)) fun i=>Tape.tab (k i) (y i)) :
    b.MethodMoves method (fun i=>convLen (k i)) (a (c .both)) fun i=>
      Tape.tab (convLen (k i)) (linearCoeff (k i) (x i) (y i)) := by
  have pad (t:Paint) (v:ι→Line) (hv:b.Now (a (c t)) fun i=>Tape.tab (k i) (v i)) :
      b.MethodMoves method (fun i=>convLen (k i)) (a (c t)) fun i=>Tape.tab (N i) (padLine (k i) (v i)) :=
    MethodMoves.of_moves (arrayNow (t:=c t) H.sizeL (fun i=>padLine (k i) (v i))
      (pick_all (t:=c t) (n:=fun d:During N=>k d.i) (fun d j=>v d.i j)
        (hv.transfer (FreeReads.scan b N)) (scanIndex H.sizeL))) H.dom
  refine H.cycle (pad _ x hx) (pad _ y hy) (fun f g=>Can.cross f g) (fun _ _ d=>d.congr fun i=>?_)
  exact (ReelKit.freq_const_mul _ _ _ (pointC (N i.i) (signedRoot false (N i.i))
    (padLine (k i.i) (x i.i)) (padLine (k i.i) (y i.i))) _).symm.trans
      (freq_pad_sum (H.fits i.i) _ _ _ (lt_of_lt_of_le i.hj (H.fits i.i)))

def lanes (n j:Nat) := min n (j+1)-(j+1-n)
omit E [Quarter] [PhaseLaw] in
theorem inLane {n j u:Nat} (h:u<lanes n j) :
    let r:=u+(j+1-n); r<n ∧ r≤j ∧ j-r<n := by
  have H:=Nat.lt_min.mp (Nat.add_lt_of_lt_sub h)
  have r:=le_of_lt_succ H.2
  exact ⟨H.1,r,(Nat.sub_lt_iff_lt_add' r).mpr (Nat.sub_le_iff_le_add.mp (le_add_left _ _))⟩
omit [Quarter] [PhaseLaw] in
theorem school {b:Bench true ι} {x y:ι→Line} (h:b.FreeWord n) (hk:b.FreeWord k)
    (hx:b.Now (a (c .left)) fun i=>Tape.tab (k i) (x i))
    (hy:b.Now (a (c .right)) fun i=>Tape.tab (k i) (y i)) :
    b.Moves (fun i=>n i+Bill.total (lanes (k i)) (n i)) (a (c .both)) fun i=>Tape.tab (n i) (linearCoeff (k i) (x i) (y i)) := by
  let K (d:During n):=lanes (k d.i) d.j
  let R (d:During n) u:=u+(d.j+1-k d.i)
  let V (d:During n) (t:Nat) : Cell (c .both) :=
    Venue.S (fun u=>x d.i (R d u)*y d.i (d.j-R d u)) t
  have F:=FreeReads.scan b n
  have L:=hk.transfer F
  have j:=scanIndex h
  have J:=j.add (.wc 1)
  have d:=J.sub L
  have t:= (L.minimum J).sub d
  refine arrayM (u:=fun i=>lanes (k i)) h _ ((sweep (t:=c .both) t V
    Can.zero ?_).congr fun e=>?_)
  · intro q G _ u a
    have H:=G.next F
    have r:=u.add (d.transfer G)
    have p (i:During K) := inLane i.hj
    have X:=Can.pick (t:=c .left) (n:=fun i:During K=>k i.i.i) (fun i=>x i.i.i)
      (hx.transfer H) r.toMoves (fun i=>(p i).1)
    have Y:=Can.pick (t:=c .right) (n:=fun i:During K=>k i.i.i) (fun i=>y i.i.i)
      (hy.transfer H) (((j.transfer G).sub r).toMoves) (fun i=>(p i).2.2)
    exact a.add (Can.cross X Y)
  let z:=e.j+1-k e.i
  refine (S_lens (n:=k e.i) (m:=K e) (fun r=>x e.i r*y e.i (e.j-r)) (R e) (·-z)
    (fun r=>r≤e.j ∧ e.j-r<k e.i) (fun u g=>⟨(inLane g).1,(inLane g).2,Nat.add_sub_cancel ..⟩)
    (fun r hr p=>?_)).symm.trans (S_congr fun r _=>?_)
  · have h0:z≤r:=Nat.sub_le_iff_le_add.mpr ((Nat.sub_lt_iff_lt_add' p.1).mp p.2)
    exact ⟨Nat.lt_sub_of_add_lt (by rw [sub_add_cancel h0];exact Nat.lt_min.mpr ⟨hr,Nat.lt_succ_of_le p.1⟩),sub_add_cancel h0⟩
  · by_cases g:r≤e.j
    · have eq:∀s,r+s=e.j ↔ s=e.j-r:=fun s=>⟨fun u=>by rw [←u,Nat.add_sub_cancel_left],fun u=>by rw [u,Nat.add_sub_of_le g]⟩
      simp only [g,true_and,eq,S_delta]
    · rw [S_congr (g:=fun _=>0) (fun s _=>ite_eq_right fun (u:r+s=e.j)=>g (u ▸ le_add_right r s)),S_zero]
      exact ite_eq_right (fun a=>g a.1)

theorem FourierKernel.dispatch (K:FourierKernel.{U} method m)
    (h:b.FreeWord n) (g:∀ i,0<n i) (hz:b.Now sc fun i=>knot (method.modulus (n i)))
    {t:Ty} {x:ι→Cell t}
    (large:∀ {κ:Type U} {q:Bench m κ} {f:κ→ι} {V:κ→Nat}, q.FreeReads b f →
      q.ChirpCtx method (fun i=>n (f i)) (fun i=>axisBudget (n (f i))) V →
      q.MethodMoves method (fun i=>n (f i)) t (fun i=>x (f i)))
    (small:∀ {κ:Type U} {q:Bench m κ} {f:κ→ι}, q.FreeReads b f →
      q.FreeWord (fun i=>n (f i)) → q.Now sc (fun i=>knot (n (f i))) →
      q.PolyMoves (fun i=>n (f i)) t (fun i=>x (f i))) :
    b.MethodMoves method n t x := by
  obtain ⟨hu,H⟩ := h.axisBudget_moves g
  let B:=b.extend w (fun i=>axisBudget (n i))
  have E0 := FreeReads.extend b (fun i=>axisBudget (n i)) (t:=w)
  let f (i:ι) := if method.large (n i) then 0 else 1
  obtain ⟨tag,cap⟩:=K.cutoffWord H
  refine (MethodMoves.of_moves (method:=method) hu (Dom.self n)).bind
    (Can.testz (n:=f) (MethodMoves.of_dry (method:=method) H tag.dry) ?_ ?_)
  · have Fy:=FreeReads.along B (Subtype.val (p:=fun i=>f i=0))
    have port:∀ i:{i//f i=0}, method.large (n i.val) := fun i=>by
      apply Classical.byContradiction; intro k; have hi : f i.val=0 := i.property; simp [f,k] at hi
    have D:=H.transfer Fy
    have R:=Fy.next E0
    exact K.prepare D port (hz.transfer R) (fun g c=>large (g.next R) c)
  · have Fn:=(FreeReads.along B (Subtype.val (p:=fun i=>f i≠0))).next E0
    have hp : ∀ i:{i//f i≠0}, ¬method.large (n i.val) := fun i g=>i.property (ite_eq_left g)
    have u:=small Fn (h.transfer Fn) ((hz.transfer Fn).congr fun i=>by
      simp only [id,Plan.modulus,ite_eq_right (hp i)])
    let A:=FreeReads.along B (Subtype.val (p:=fun i=>f i≠0))
    exact MethodMoves.of_dry (method:=method) (H.transfer A) (PolyCan.weaken u (Small.self _)
      ((cap.reindex (Subtype.val (p:=fun i=>f i≠0))).mono fun i=>le_of_lt (Nat.lt_of_not_ge (hp i))))

theorem FourierKernel.paired [Venue.Char0] (K:FourierKernel.{0} method true) (prep:method.Preparation) :
    method.Fixed true convLen (p w (p sc (p (a (c .left)) (a (c .right))))) .both
      (fun n (x:Line×Line)=>(n,knot (method.modulus (convLen n)),Tape.tab n x.1,Tape.tab n x.2))
      (fun n x=>linearCoeff n x.1 x.2) := by
  let A:=p w (p sc (p (a (c .left)) (a (c .right))))
  let B:Bench true (Sizes×Line×Line):=⟨fun i=>i.1.val,A,fun i=>
    (i.1.val,knot (method.modulus (convLen i.1.val)),Tape.tab i.1.val i.2.1,Tape.tab i.1.val i.2.2)⟩
  have ht:B.Now A B.env:=Can.id
  let N (i:Sizes×Line×Line):=convLen i.1.val
  have m:B.FreeWord (fun i=>i.1.val) :=⟨ht.fst.toPoly _,Small.self _⟩
  have hN:B.FreeWord N:=((WordIn.wc 2).mul m).sub (WordIn.wc 1)
  have span (n:Nat) (h:0<n) : 0<convLen n ∧ convLen n≤2*n :=
    ⟨Nat.sub_pos_of_lt (mul_le_mul_left 2 h),sub_le ..⟩
  have gN:∀ i,0<N i:=fun i=>(span _ i.1.property).1
  refine prep.fixed (((WordIn.wc 2).mul lengthOnly_word).sub (WordIn.wc 1))
    span (K.dispatch hN gN ht.snd.fst ?_ ?_)
  · intro κ q f V e C
    exact C.product (k:=fun i=>(f i).1.val)
      (x:=fun i=>(f i).2.1) (y:=fun i=>(f i).2.2) (ht.transfer e).snd.snd.fst (ht.transfer e).snd.snd.snd
  · intro κ q f e h _
    apply PolyCan.of_can (school h (m.transfer e)
      (x:=fun i=>(f i).2.1) (y:=fun i=>(f i).2.2) (ht.transfer e).snd.snd.fst (ht.transfer e).snd.snd.snd)
    refine (Small.self _).add (((Small.self _).mul (Small.self _)).mono fun i=>?_)
    rw [←Bill.constant]
    exact Bill.total_le fun j g=>le_trans (sub_le ..) (le_trans (Nat.min_le_right ..) g)


namespace ChirpCtx
variable [Venue.Char0] {cl:Paint} {x:ι→Line}
theorem viaCycle (h:b.ChirpCtx method n S N)
    (r : Bool)
    (hx : b.Now (a (c cl)) fun i => Tape.tab (n i) (x i)) :
    b.MethodMoves method n (a (c cl)) fun i =>
      Tape.tab (n i) (freq (n i) (signedRoot r (n i)) (x i)) := by
  let z (i) : Cell sc := signedRoot r (2*n i)
  let V i := tablePow (signedRoot r (2*n i)) (S i)
  have Fz := FreeReads.extend b z (t:=sc)
  have hz : b.MethodMoves method n sc z := MethodMoves.of_dry h.dims (signP r (fun i => mul_pos (by decide) (h.dims.pos i)) h.chi)
  have hT : b.MethodMoves method n (a sc) V := hz.bind (MethodMoves.of_moves (powTable_moves (h.dims.budgetFree.transfer Fz)
    (g:=h.dims.budgetPow_small) (newestMoves b z (t:=sc))) ⟨4,fun i => by
    dsimp only [id]
    have hh : 2^S i ≤ 4*n i := h.dims.budget_eq i ▸ axisBudget_pow (n i) (h.dims.pos i)
    rw [Nat.mul_succ]; exact add_le_add hh (by decide)⟩)
  refine hT.bind ?_
  let B := b.extend (a sc) V
  have F0 := FreeReads.extend b V (t:=a sc)
  have hc : B.ChirpCtx method n S N := h.transfer F0
  have hp : B.Now (a sc) V := newestMoves b V (t:=a sc)
  have hx : B.Now (a (c cl)) fun i => Tape.tab (n i) (x i) := hx.transfer F0
  have F := FreeReads.scan B N
  have hh := hc.transfer F
  have hj := scanIndex hc.sizeL
  have hR : B.MethodMoves method n (a (c cl)) fun i =>
      Tape.tab (N i) (chirpSeed (n i) (signedRoot r (2*n i)) (x i)) := by
    have H := (hh.chirp_moves r (hp.transfer F) hj).mul (pick_all (t:=c cl)
      (n:=fun i : During N => n i.i) (fun (i : During N) j => x i.i j) (hx.transfer F) hj)
    refine MethodMoves.of_moves (arrayNow hc.sizeL _ (H.congr fun i => ?_)) hc.dom
    change chirp _ _ * (if i.j<n i.i then x i.i i.j else 0) = _
    unfold chirpSeed; split
    · rfl
    · exact mul_zero _
  have hF : B.MethodMoves method n (a sc) fun i => Tape.tab (N i) (chirpFilter (n i) (N i) (signedRoot r (2*n i))) := by
    have hk := (((hj.cmp hh.dims.num).branch (hh.sizeL.sub hj) hj)).congr
      (y:=fun i => chirpDist (n i.i) (N i.i) i.j) (fun i => by
      by_cases e : i.j < n i.i <;> simp [chirpDist,e])
    refine MethodMoves.of_moves (arrayNow hc.sizeL _ ((hh.chirp_moves r (hp.transfer F) hk).inv fun i => ?_)) hc.dom
    have Hu : 0<2*n i.i := mul_pos (by decide) (hc.dims.pos i.i)
    exact pow_nz ((primitive_pr _ Hu r).ne_zero (ne_of_gt Hu)) _
  exact hc.cycle hF hR (fun f g=>Can.mul f g) fun G j d=>
      (((hc.transfer G).chirp_moves r (hp.transfer G) j).mul d).congr fun i=>
        bluestein_freq _ _ (hc.dims.pos i.i) (hc.volume_ge i.i) r _ _ i.hj
end ChirpCtx

theorem FourierKernel.deliver [Venue.Char0] (K:FourierKernel.{0} method false) (prep:method.Preparation) :
    method.Fixed false id (p w (p sc (a (c .left)))) .left
      (fun n (x:Line)=>(n,knot (method.modulus n),Tape.tab n x)) (fun n x=>freq n (signedRoot false n) x) := by
  let A:=p w (p sc (a (c .left)))
  let B:Bench false (Sizes×Line):=⟨fun i=>i.1.val,A,fun i=>
    (i.1.val,knot (method.modulus i.1.val),Tape.tab i.1.val i.2)⟩
  have ht:B.Now A B.env:=Can.id
  have hN:B.FreeWord (fun i=>i.1.val):=⟨ht.fst.toPoly _,Small.self _⟩
  refine prep.fixed lengthOnly_word (fun n h=>⟨h,Nat.le_mul_of_pos_left _ (by decide:0<2)⟩)
    (K.dispatch hN (fun i=>i.1.property) ht.snd.fst ?_ ?_)
  · intro κ q f V e C
    exact C.viaCycle false (cl:=.left) (x:=fun i=>(f i).2) (ht.transfer e).snd.snd
  · intro κ q f e h z
    exact PolyMoves.naive_freq h (cl:=.left) (x:=fun i=>(f i).2)
      ((ht.transfer e).snd.snd.toPoly _) (z.toPoly _)

end RAM.Bench
end
end OAI.PowerSaving
end
namespace OAI.PowerSaving.RAM.Bench
open AxisTensor ReelKit Spectral Ty
noncomputable section
universe U V
section
variable [F:Venue]
variable {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {q : Bench m κ}
  {cl : Paint} {l d : ι→Nat} {r s : ι→Axes} {u : ι→Nat→Festival} {x : ι→Line}


open DigitArith Notch Festival
abbrev crates (r:Axes)(l:Nat)(f:Nat→Festival):Cell (a rollTy):=
  Tape.tab l fun j=>roll 1 (4*r j) (f j)
omit F in
private theorem flatSafe:Safe (fun _=>1) 0:=
  ⟨⟨fun _ e=>by omega,fun _ e=>by omega⟩,fun _ e=>by omega,fun _ e=>by omega⟩
private theorem emptyRoster:b.Now (a (a (p w sc))) (fun _=>taps 1 (fun _=>1) 0):=by
  refine (arrayNow (.wc 1) _ ?_).weaken (Dom.const _ _)
  exact (arrayNow (.wc 1) _ ((Can.wc 0).pair Can.one)).weaken (Dom.const _ _)
variable [Quarter] [PhaseLaw] [Venue.Char0]
theorem scalarCall {s n:ι→Nat}{z:ι→Line}{rate:Nat→Nat}
    (he:b.RateTableEngine fun _=>rate)(mono:∀⦃j k⦄,j≤k→rate j≤rate k)
    (h:b.AxisCtx l r)(hd:b.FreeWord d)
    (hs:∀i,0<s i)(hh:∀i,4^l i≤4*s i)(len:b.FreeWord n)(dim:∀i,n i=s i*extent (r i) (l i))
    (run:∀i,Parcel.Steer 4 1 (d i) 1 (r i) (l i) (u i) (z i))
    (grid:(b.scan l).Now rollTy fun j=>roll 1 (4*r j.i j.j) (u j.i j.j))
    (rd:(b.scan n).Now (c cl) fun j=>x j.i j.j):
    b.Moves (fun i=>n i+d i*(n i*rate (l i))) (a (c cl)) fun i=>
      Tape.tab (n i) (turn (r i) (l i) (s i) (z i) (x i)):=by
  let A i:=extent (Parcel.lanes 4 (r i)) (l i)
  have cap i:A i≤4*n i:=by
    rw [show A i=_ from Parcel.lanes_extent ..,dim,←Nat.mul_assoc]
    exact mul_le_mul_right _ (hh i)
  have m:Margin n A (fun _=>1):=by
    intro j;refine ⟨4*3^j+1,fun i=>?_⟩
    have e:=mul_le_mul_right (3^j) (cap i)
    rw [Nat.mul_right_comm 4] at e
    rw [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
    change A i*3^j+1≤_
    omega
  refine (Parcel.rotate (x:=x) (z:=z) (g:=fun _=>0) (odd:=fun _ _=>1) he mono h hd (.wc 1) grid
    (fun i=>⟨by decide,hs i,rfl,flatSafe,h.good i,by decide,by rw [Nat.one_mul];exact hh i⟩)
    len dim run m (.wc 4) (.wc 1) (.wc 1) emptyRoster rd (plain:=true) (fun _ _=>rfl) (fun _=>by contradiction)).weaken ⟨16,fun i=>?_⟩
  simp only [Parcel.invoice,Nat.mul_one,Nat.pow_zero]
  change n i+n i+d i*(n i*(10+rate (l i)))+1≤16*(n i+d i*(n i*rate (l i))+1)
  have e:d i*n i≤d i*(n i*rate (l i)):=mul_le_mul_left (d i) (Nat.le_mul_of_pos_right (n i) (he.1 i (l i)))
  rw [Nat.mul_add (n i),Nat.mul_comm (n i) 10,Nat.mul_add (d i),Nat.mul_left_comm (d i) 10]
  omega

omit [Quarter] [PhaseLaw] [Venue.Char0] in
theorem signedFrame {z:ι→F.K} {W:ι→Nat} (ret:Bool) (h:b.AxisCtx l r)
    (hc:∀i,CoprimeAxes (r i) (l i)) (hz:∀i,PrimRoot (z i) (extent (r i) (l i)))
    (HN:Dom W (fun i=>extent (r i) (l i)))
    (hx:b.Now (a (c cl)) fun i=>Tape.tab (extent (r i) (l i)) (x i))
    (use:let N i:=extent (r i) (l i)
         let C i:=crtIndex (r i) (l i)
         ∀{D:Bench m ι},D.FreeReads b id→
           (D.scan N).Now (c cl) (fun i=>x i.i (C i.i i.j))→
           D.Moves W (a (c cl)) fun i=>Tape.tab (N i) (idxApply (N i)
             (axisKron (r i) (fun j=>powMat (axisRoot (z i) (N i) (r i j))) (l i))
             (fun j=>x i (C i j)))):
    b.Moves W (a (c cl)) fun i=>Tape.tab (extent (r i) (l i))
      (freq (extent (r i) (l i)) (bif ret then (z i)⁻¹ else z i) (x i)):=by
  let N i:=extent (r i) (l i)
  let C i:=crtIndex (r i) (l i)
  have length:b.FreeWord N:=⟨(hx.len h.span).toPoly _,h.span⟩
  have hC i:=crtIndex_reloc (hc i)
  let Ch i:Cell (a w):=Tape.tab (N i) (C i)
  refine Can.bind ((h.crt_moves hc).weaken HN) ?_
  let D:=b.extend _ Ch
  have E:=FreeReads.extend b Ch
  have crt:=(scanNow (t:=w) (x:=C) (n:=N) (newestMoves (W:=fun _=>0) b Ch))
  have pick:=Can.pick (t:=c cl) (n:=fun e:During N=>N e.i) (fun e=>x e.i)
    ((hx.transfer E).transfer (FreeReads.scan D N)) crt fun e=>(hC e.i).bd _ e.hj
  let O i:=idxApply (N i) (axisKron (r i)
    (fun j=>powMat (axisRoot (z i) (N i) (r i j))) (l i)) (fun j=>x i (C i j))
  let R i:Cell (a (c cl)):=Tape.tab (N i) (O i)
  refine Can.bind (use E pick) ?_
  have G:=FreeReads.extend D R
  have get:=scanNow (t:=c cl) (x:=O) (n:=N) (newestMoves (W:=fun _=>0) D R)
  let Y i j:=bif ret then negFiberIndex (N i) (C i j) else C i j
  have hY i:AxisTensor.Port (N i) (N i) (Y i):=by
    cases ret
    · exact hC i
    refine ⟨fun _ hj=>negFiberIndex_lt ((hC i).bd _ hj),fun j hj k hk e=>(hC i).inj _ hj _ hk ?_⟩
    change C i j=C i k
    have a:C i j<N i:=(hC i).bd _ hj
    have d:C i k<N i:=(hC i).bd _ hk
    change negFiberIndex (N i) (C i j)=negFiberIndex (N i) (C i k) at e
    unfold negFiberIndex at e
    split at e <;> split at e <;> omega
  have dst:(D.scan N).Now w (fun e=>Y e.i e.j):=by
    cases ret
    · exact crt
    let len:=length.transfer ((FreeReads.scan D N).next E)
    exact Can.branch crt (Can.wc 0) (len.toMoves.wsub crt len.small.sub)
  have w:=length.transfer (G.next E)
  have write:=AxisReels.scatterView (t:=c cl) (C:=Y) (x:=O) w w
    (dst.transfer (AxisCtx.scanInstant (l:=N) G)) get
  refine (write.weaken (HN.add HN)).congr fun i=>Tape.ext_look (Tape.len_sow ..) (c cl).pad fun a ha=>?_
  rw [Tape.len_sow] at ha
  obtain ⟨u,hu,rfl⟩:=(hY i).image ha
  refine ((hY i).read (c cl).pad (O i) hu).trans ?_
  rw [Tape.look_tab,ite_eq_left ((hY i).bd _ hu)]
  refine (crt_freq (hc i) (hz i) (x i) _ hu).trans ?_
  cases ret
  · rfl
  exact (freq_inverse_flip (hz i) _ _ ((hC i).bd _ hu)).symm

end

open Modulus
variable [v:Venue] {ι:Type U} {m:Bool} {b:Bench m ι} {S n N:ι→Nat} {cl:Paint} {x:ι→Line}
variable [Quarter] [PhaseLaw]
variable [Dual]

variable [Venue.Char0]


open Dual Notch Festival Lean.Grind Semiring CommSemiring Field
theorem deck_of_axisTable (L:ι→Nat) (f:ι→Nat→Nat) [Reflect] (hn:∀i,0<n i)
    (hl : Small b.size fun i => depth (n i))
    (hp : Small b.size fun i => 2^batchOrder (n i))
    (ht:b.Now axisDataTy fun i=>axisData (n i))
    (hL:b.FreeWord L) (w:(b.scan L).FreeWord fun k=>f k.i k.j) (fit:∀i j,j<L i→f i j<depth (n i)) :
    ∃g:ι→Nat→Festival,
      (∀i,Parcel.Steer 4 1 (groupDepth (reduced (batchOrder (n i)))) 1 (fun j=>radix (n i) (f i j)) (L i)
        (g i) (fun j=>axisRoot (signedRoot false (largeModulusAxes (n i)).vol)
           (orders (n i)) (radix (n i) (f i j)))) ∧
      b.Computes (a rollTy) fun i=>crates (fun j=>radix (n i) (f i j)) (L i) (g i):=by
  let M i := largeModulusAxes (n i)
  let D i := batchOrder (n i)
  obtain ⟨_,hD,hN⟩:=axisData_words ht hl hp hn
  let I (k:During L):During (fun i=>depth (n i)):=⟨k.i,f k.i k.j,fit k.i k.j k.hj⟩
  have G:=(FreeReads.scan b L).select (f:=I) w.toMoves
  have N := (hN.transfer G).grain (b.scan L).size
  have doubled := (WordIn.wc 2).mul N
  have depth : (b.scan L).PolyWord fun k => batchDepths (n k.i) (f k.i k.j) :=
    (doubled.logarithm doubled.small).add (.wc 1)
  have data (k : During L) := actualBatchAxisData _ (hn k.i) false (I k).hj
  have sizePos (k : During L) : 0 < (M k.i).q (f k.i k.j) :=
    lt_of_lt_of_le (by decide) ((largeAxes_logSpec _ (hn k.i)).square.isles.good (f k.i k.j) (I k).hj)
  have smallPow : Small (b.scan L).size (fun k => 2^batchDepths (n k.i) (f k.i k.j)) :=
    ((hp.reindex During.i).mono fun k => Nat.pow_le_pow_right (by decide)
      (batchDepths_bound _ (hn k.i) (I k).hj))
  have table := PolyCan.of_can ht (Small.const b.size 0)
  have rho : (b.scan L).Computes sc fun k => batchRoots (n k.i) (f k.i k.j) :=
    Can.pick (t:=sc) (k:=fun k:During L=>batchDepths (n k.i) (f k.i k.j)) (n:=fun k:During L=>D k.i+1)
      (fun _=>twoPowRoots) (pull (PolyReads.scan b L) table.snd.snd.snd.fst)
      depth.dry (fun k=>Nat.lt_succ_of_le (batchDepths_bound _ (hn k.i) (I k).hj))
  have chirp:=((scanNow (t:=sc) (x:=fun i=>batchChirps (n i) false) ht.snd.snd.snd.snd).transfer G).toPoly (b.scan L).size

  let B:=b.scan L
  let U (i:During L):=batchDepths (n i.i) (f i.i i.j)
  have A:B.Alphabet (fun _ _=>1) (fun _=>0) (fun _=>1):=
    ⟨fun _=>flatSafe,fun _=>rfl,.wc 1,.wc 1,emptyRoster.toPoly _⟩
  have live i:=(data i).root.ne_zero (Nat.ne_of_gt (two_pow_pos _))
  have R:B.RootData (fun i=>U i-1) (fun i=>batchRoots (n i.i) (f i.i i.j)):=
    ⟨depth.sub (.wc 1),(depth.sub (.wc 1)).pow2 (smallPow.mono fun i=>
      Nat.pow_le_pow_right (by decide) (sub_le _ 1)),computePowers rho,live⟩
  have t:=Tone.base A.degree A.pos rho
    (fun i=>norm (two_pow_pos _) (data i).root.pow_eq_one) live
  have z:=Tone.base A.degree A.pos chirp
    (fun i=>norm (mul_pos (by decide : 0<2) (sizePos i)) (by rw [powStride];exact (data i).chirp_root.pow_eq_one))
    (fun i=>(data i).chirp_ne)
  have K:B.HasIConst:=LineComputes.const (pull (PolyReads.scan b L) table.snd.snd.fst)
  obtain ⟨Y,P,V,d,o⟩:=Script.plate (d:=U) A K N (draw (PolyReads.scan b L) (hD.grain _)).tighten R t z
    sizePos (fun _=>Nat.succ_pos _) (fun i=>roomAt (sizePos i) ((largeAxes_logSpec _ (hn i.i)).tight _ (I i).hj)) (fun i _ _=>data i)
  let g i j:=if e:j<L i then Y ⟨i,j,e⟩ else Festival.tick Phase.idle
  have eq i j (e:j<L i):g i j=Y ⟨i,j,e⟩:=dite_eq_left e
  refine ⟨g,?_,tab (t:=rollTy) (hL.grain _) _ (P.rows.congr fun i=>by rw [eq _ _ i.hj])⟩
  intro i;constructor
  · intro j hj;rw [eq _ _ hj];exact ⟨V ⟨i,j,hj⟩,d ⟨i,j,hj⟩⟩
  intro j hj u hu x k hk
  rw [eq _ _ hj]
  refine (o ⟨i,j,hj⟩ u hu x x (fun _ _=>rfl) k hk).trans ?_
  dsimp only [I]
  rw [batchChirps_sq _ (hn i)]
  unfold orders radix
  rw [←(largeAxes_logSpec _ (hn i)).square.agrees]
end
end OAI.PowerSaving.RAM.Bench
end

namespace OAI.PowerSaving.RAM.Bench
open AxisTensor DigitArith ReelKit Ty Spectral SumRing Festival Venue PlainAxis Dual
open Modulus Notch
open Lean.Grind Semiring CommSemiring Field
noncomputable section
universe u
variable [F:Venue] {m:Bool}{ι:Type u}{b:Bench m ι}{l t n d a:ι→Nat}{r:ι→Axes}
section
namespace Parcel

abbrev docksTy:=p w (Ty.a rollTy)
def harbour (n:Nat)(f:Nat→Festival):Cell docksTy:=
  let m:=aux n
  (2^od m,Tape.tab (od n) fun j=>roll (label m) (Shop.jobWidth m*radix n j) (f j))
variable [Quarter] [PhaseLaw]
def key (n:Nat):Line:=fun j=>axisRoot (signedRoot false (largeModulusAxes n).vol) (orders n) (radix n j)
def Master (n:Nat) (f:Nat→Festival):Prop:=
  let m:=aux n
  Steer (Shop.jobWidth m) (label m) (Shop.runtime m) (depth m) (radix n) (od n) f (key n)
theorem issue [Venue.Char0] [Dual] [Reflect]
    (p:∀i,0<n i)(o:∀i,Open (n i))(a:b.Shop (fun i=>aux (n i)) (fun i=>batchOrder (n i)))
    (m0:Small b.size fun i=>depth (n i))
    (given:b.Now axisDataTy fun i=>axisData (n i)):
    ∃f:ι→Nat→Festival,(∀i,Master (n i) (f i)) ∧ b.Computes docksTy (fun i=>harbour (n i) (f i)):=by
  let m i:=aux (n i)
  let Q i:=od (n i)
  let V i:=depth (n i)
  obtain ⟨v,_,h⟩:=axisData_words given m0 a.cap p
  have q:b.FreeWord Q:=(v.sub (.wc 1)).congr fun _=>Nat.add_sub_cancel ..
  let I (j:During Q):During V:=⟨j.i,j.j,Nat.lt_succ_of_lt j.hj⟩
  have E:=FreeReads.scan b Q
  have U:=E.select (f:=I) (scanIndex q).toMoves
  let X (j:During Q):=batchChirps (n j.i) false j.j
  have givenX:(b.scan Q).Computes sc X:=((scanNow (t:=sc)
    (x:=fun i=>batchChirps (n i) false) given.snd.snd.snd.snd).transfer U).toPoly _
  have G (i:During Q):=aux_bounds (p i.i) (o i.i) i.hj
  have P (i:During Q):0<radix (n i.i) i.j:=lt_of_lt_of_le (by decide)
    ((largeAxes_logSpec _ (p i.i)).square.isles.good _ (I i).hj)
  obtain ⟨z,S,F,D,R⟩:=(a.move E).forge (h.transfer U) P (fun i=>(G i).1) (fun i=>(G i).2) givenX
    (fun i=>(actualBatchAxisData _ (p i.i) false (I i).hj).chirp_root)
  let f (i:ι) (j:Nat):=if e:j<Q i then z ⟨i,j,e⟩ else Festival.tick Phase.idle
  have eq (i:ι)(j:Nat)(e:j<od (n i)):f i j=z ⟨i,j,e⟩:=dite_eq_left e
  refine ⟨f,?_,a.odd.mask.dry.pair (tab (t:=rollTy) (q.grain _) _ (S.rows.congr fun i=>by rw [eq _ _ i.hj]))⟩
  intro i;constructor
  · intro j hj;rw [eq _ _ hj];exact ⟨F ⟨i,j,hj⟩,D ⟨i,j,hj⟩⟩
  intro j hj v hv x k hk
  rw [eq _ _ hj]
  refine (R ⟨i,j,hj⟩ v hv x x (fun _ _=>rfl) k hk).trans ?_
  dsimp only [X,key]
  rw [batchChirps_sq _ (p i),show orders (n i)=(largeModulusAxes (n i)).vol from
    (largeAxes_logSpec _ (p i)).square.agrees.symm]
end Parcel
end
section
namespace Parcel

def back (n:Nat):=shiftedAxes (radix n) (od n)
variable [Quarter] [PhaseLaw]
def fare (live:Bool) (rate:Nat→Nat)(n:Nat):=
  let N:=orders n
  let m:=aux n
  (N+groupDepth (reduced (batchOrder n))*(N*rate 1))+
    if live=true then invoice rate N (label m) (od m) (Shop.runtime m) (tail n*depth m)
      else N+groupDepth (reduced (batchOrder n))*(N*rate (tail n))
def bill (r:Nat→Nat) (n:Nat):=fare true r n
def duty (live:Bool) (n:Nat) (f:Nat→Festival):Prop:=
  if live=true then Master n f else Steer 4 1 (groupDepth (reduced (batchOrder n))) 1 (radix n) (od n) f (key n)
def docked (live:Bool)(n:Nat)(f:Nat→Festival):Cell docksTy:=
  if live=true then harbour n f else (1,crates (radix n) (od n) f)
variable {live:Bool} {f:ι→Nat→Festival}
structure Vessel (b:Bench m ι)(live:Bool)(n:ι→Nat)(f:ι→Nat→Festival):Prop where
  positive:∀i,0<n i
  aperture:∀i,4≤axisBudget (n i)
  access:live=true → ∀i,Open (n i)
  axis:b.AxisCtx (fun i=>depth (n i)) (fun i=>radix (n i))
  length:b.FreeWord fun i=>orders (n i)
  draft:b.FreeWord (fun i=>groupDepth (reduced (batchOrder (n i))))
  stern:∃g:ι→Nat→Festival,
    (∀i,Steer 4 1 (groupDepth (reduced (batchOrder (n i)))) 1 (back (n i)) 1 (g i)
      (fun j=>key (n i) (od (n i)+j))) ∧
    b.Now (Ty.a rollTy) (fun i=>crates (back (n i)) 1 (g i))
  base:Shop.Fixed b (fun i=>aux (n i))
  symbols:b.Now Shop.baseTy (fun i=>Shop.gantry (aux (n i)))
  ready:∀i,duty live (n i) (f i)
  fleet:b.Now docksTy (fun i=>docked live (n i) (f i))
  wheels:b.Now sc fun i=>Pro9.B10.Sparse.wheel (label (aux (n i)))
namespace Vessel
variable (h:Vessel b live n f)
include h
theorem transfer {κ:Type u}{q:Bench m κ}{v:κ→ι}(e:q.FreeReads b v):
    Vessel q live (fun i=>n (v i)) (fun i=>f (v i)):=
  ⟨fun _=>h.positive _,fun _=>h.aperture _,fun z _=>h.access z _,h.axis.transfer e,h.length.transfer e,h.draft.transfer e,(by
    obtain ⟨g,w,z⟩:=h.stern;exact ⟨g∘v,fun _=>w _,z.transfer e⟩),
    h.base.move e,h.symbols.transfer e,fun _=>h.ready _,h.fleet.transfer e,h.wheels.transfer e⟩
theorem count:b.FreeWord fun i=>od (n i):=(h.axis.high.sub (.wc 1)).congr fun _=>rfl
end Vessel
end Parcel
end
section
namespace Parcel

variable [Quarter] [PhaseLaw] [Venue.Char0] {live:Bool} {f:ι→Nat→Festival} {cl:Paint} {x:ι→Line}
variable {rate:Nat→Nat} (hE:b.RateTableEngine fun _=>rate) (mono:∀⦃j k⦄,j≤k→rate j≤rate k)
namespace Vessel
variable (h:Vessel b live n f)

def baseVol (n:Nat):=extent (radix n) (od n)
include h hE mono
set_option maxHeartbeats 600000 in
theorem call {s:ι→Nat} (k:ι→Nat→Nat)
    (w:b.FreeWord l)(kw:(b.scan l).FreeWord fun i=>k i.i i.j)
    (cut:∀i j,j<l i→k i j<depth (n i))
    (choice:(l=(fun _=>1) ∧ k=(fun i j=>od (n i)+j)) ∨
      ((∀i j,j<l i→k i j<od (n i)) ∧ (∀i,l i≤tail (n i)) ∧ (∀i,4^l i≤4*s i)))
    (eq:∀i,orders (n i)=s i*extent (fun j=>radix (n i) (k i j)) (l i))
    (rd:(b.scan fun i=>orders (n i)).Now (c cl) fun j=>x j.i j.j):
    b.Moves (fun i=>fare live rate (n i)) (Ty.a (c cl)) fun i=>Tape.tab (orders (n i))
      (turn (fun j=>radix (n i) (k i j)) (l i) (s i) (fun j=>key (n i) (k i j)) (x i)):=by
  let r i j:=radix (n i) (k i j)
  let Y i j:=f i (k i j)
  let Z i j:=key (n i) (k i j)
  let N i:=orders (n i)

  let E:=FreeReads.scan b l
  let I' (i:During l):During fun i=>depth (n i):=⟨i.i,k i.i i.j,cut _ _ i.hj⟩
  have G (i:ι):Splits (r i) (l i):=fun j a=>h.axis.good i _ (cut i j a)
  have pos (i:ι):0<s i:=Nat.pos_of_mul_pos_right (eq i ▸ (show 0<orders (n i) from (h.axis.good i).extent_pos))
  have ctx:b.AxisCtx l r:=⟨w,G,h.length.small.mono (fun i=>(Nat.le_mul_of_pos_left _ (pos i)).via
    (le_of_eq (eq i).symm)),h.axis.part.transfer (E.select (f:=I') kw.toMoves)⟩
  rcases choice with ⟨rfl,rfl⟩|⟨oddOk,fit,spare⟩
  · obtain ⟨g,u,v⟩:=h.stern
    exact (scalarCall (s:=s) (z:=Z) (x:=x) hE mono ctx h.draft pos (fun i=>by have:=pos i;omega)
      h.length eq u (scanNow (t:=rollTy) (x:=fun i j=>roll 1 (4*back (n i) j) (g i j)) v) rd).mono
      fun _=>le_add_right ..
  let I (i:During l):During fun i=>od (n i):=⟨i.i,k i.i i.j,oddOk _ _ i.hj⟩
  have R:=E.select (f:=I) kw.toMoves
  cases live
  case false =>
    have U i:Steer 4 1 (groupDepth (reduced (batchOrder (n i)))) 1 (radix (n i)) (od (n i)) (f i) (key (n i)):=h.ready i
    have Y0 i:Steer 4 1 (groupDepth (reduced (batchOrder (n i)))) 1 (r i) (l i) (Y i) (Z i):=
      ⟨fun j hj=>(U i).1 _ (oddOk _ _ hj),fun j hj=>(U i).2 _ (oddOk _ _ hj)⟩
    have raw:=(scanNow (t:=rollTy) (x:=fun i j=>roll 1 (4*radix (n i) j) (f i j)) (n:=fun i=>od (n i)) h.fleet.snd).transfer R
    exact (scalarCall (s:=s) (z:=Z) (x:=x) hE mono ctx h.draft pos spare h.length eq Y0 raw rd).mono fun i=>
      Nat.le_trans (Nat.add_le_add_left (mul_le_mul_left _ (mul_le_mul_left _ (mono (fit i)))) _) (le_add_left ..)
  let q i:=aux (n i)
  let J i:=Shop.jobWidth (q i)
  have a i j hj: r i j≤4*axisBudget (n i):=(allowance (h.positive i) (h.access rfl i) (oddOk i j hj)).2
  have B i:=space (h.positive i) (h.access rfl i) (fit i) (a i) (eq i) (G i)
  have M i:=headroom (h.positive i) (h.access rfl i) (fit i) (a i)
  have FJ:b.FreeWord J:=(WordIn.wc 8).mul (show b.FreeWord (fun i=>count4 (q i)) from
    ⟨h.symbols.fst.snd.snd.toPoly _,h.base.room⟩)
  have D:b.FreeWord fun i=>batchOrder (q i):=⟨h.symbols.fst.snd.fst.toPoly _,
    h.draft.small.mono fun i=>(guard_order (h.positive i) (h.access rfl i)).via (by unfold groupDepth Modulus.reduced;omega)⟩
  have time:b.FreeWord fun i=>Shop.runtime (q i):=(WordIn.wc 144).mul
    ((WordIn.wc 2).mul (((WordIn.wc 18).mul D.tighten).add (.wc 31))) |>.add (.wc 680)
  have degree:b.FreeWord fun i=>label (q i):=⟨(h.symbols.snd.fst.toPoly _).congr fun i=>(B i).order.symm,h.base.oddRoom⟩
  have chips:b.FreeWord (fun i=>Notch.count (oddRadix (q i)) (od (q i))):=
    ⟨h.symbols.snd.snd.fst.toPoly _,h.base.oddRoom.mono fun i=>
      (B i).safe.count_le.via (le_of_eq (B i).order.symm)⟩
  have mask:b.FreeWord (fun i=>2^od (q i)):=⟨h.fleet.fst.toPoly _,h.base.oddRoom.mono
    fun i=>(width_mask (B i).safe).via (le_of_eq (B i).order.symm)⟩
  have data:=(scanNow (t:=rollTy) (x:=fun i j=>roll (label (q i))
    (J i*radix (n i) j) (f i j)) h.fleet.snd).transfer R

  refine (rotate (z:=Z) (x:=x) hE mono ctx time degree data B h.length eq
    (fun i=>⟨fun j hj=>((show Master (n i) (f i) from h.ready i)).1 _ (oddOk i j hj),fun j hj=>((show Master (n i) (f i) from h.ready i)).2 _ (oddOk i j hj)⟩)
    (margin h.positive M) FJ chips mask h.symbols.snd.snd.snd rd (plain:=false) (fun bad=>by contradiction) (fun _=>h.wheels)).mono ?_
  exact fun i=>le_trans (Nat.add_le_add_left (mul_le_mul_left _ (mul_le_mul_left _
    (Nat.add_le_add_left (mono (mul_le_mul_right _ (fit i))) _))) _) (le_add_left ..)

omit h hE mono
def lower (n:Nat):=extent (radix n) (lead n)
def rest (n:Nat):=shiftedAxes (radix n) (lead n)
def high (n:Nat):=extent (rest n) (tail n)
def endVol (n:Nat):=extent (back n) 1
section
omit F [Quarter] [PhaseLaw] [Venue.Char0]
theorem merge (n:Nat):lead n+tail n=od n:=Nat.add_sub_of_le (div_le_self ..)
theorem shape (n:Nat):baseVol n=lower n*high n:=
  (congrArg (extent (radix n)) (merge n).symm).trans (extent_append ..)
theorem volume (n:Nat):orders n=baseVol n*endVol n:=extent_append _ (od n) 1
end
omit [Venue.Char0] in
theorem flow (n:Nat) (p:0<n) (x:Line) (i:Nat):
    turn (radix n) (lead n) (high n*endVol n) (key n)
      (turn (rest n) (tail n) (endVol n*lower n) (fun j=>key n (lead n+j))
        (turn (back n) 1 (baseVol n) (fun j=>key n (od n+j)) x)) i=
    idxApply (orders n) (axisKron (radix n) (fun j=>powMat (key n j)) (depth n)) x i:=by
  have e:back n=shiftedAxes (rest n) (tail n):=by
    funext j;unfold back rest shiftedAxes;rw [←Nat.add_assoc,merge]
  have z:(fun j=>key n (od n+j))=(fun j=>key n (lead n+(tail n+j))):=by
    funext j;rw [←Nat.add_assoc,merge]
  have s:=largeAxes_logSpec n p
  have v:0<orders n:=s.square.isles.good.extent_pos
  rw [volume,shape] at v
  have p0:0<lower n:=Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right v)
  have p1:0<endVol n:=Nat.pos_of_mul_pos_left v
  unfold endVol at *
  rw [shape,e,z]
  unfold high
  rw [turnFuse (rest n) (tail n) 1 _ p0 (by rw [←e];exact p1) (fun j=>key n (lead n+j))]
  unfold rest lower
  rw [←extent_append,turns,←Nat.add_assoc,merge]
  rfl
include h hE mono
set_option maxHeartbeats 800000 in
theorem signed (ret:Bool)
    (hx:b.Now (Ty.a (c cl)) fun i=>Tape.tab (orders (n i)) (x i)):
    b.Moves (fun i=>fare live rate (n i)) (Ty.a (c cl)) fun i=>
      Tape.tab (orders (n i)) (freq (orders (n i)) (signedRoot ret (largeModulusAxes (n i)).vol) (x i)):=by
  let N i:=orders (n i)
  let C i:=crtIndex (radix (n i)) (depth (n i))
  let W i:=fare live rate (n i)
  have hc i:=(largeAxes_logSpec _ (h.positive i)).square.isles
  have hz i:PrimRoot (signedRoot false (largeModulusAxes (n i)).vol) (N i):=by
    have e:N i=(largeModulusAxes (n i)).vol:=(largeAxes_logSpec _ (h.positive i)).square.agrees.symm
    rw [←e];exact primitive_pr _ (h.axis.good i).extent_pos false
  have HN:Dom W N:=Dom.of_le fun _=>(le_add_right ..).via (le_add_right ..)
  refine signedFrame ret h.axis hc hz HN hx ?_
  intro _ _ D E pick
  let A i:=turn (back (n i)) 1 (baseVol (n i)) (fun j=>key (n i) (od (n i)+j)) (fun j=>x i (C i j))
  let V i:Cell (Ty.a (c cl)):=Tape.tab (N i) (A i)
  have H1:b.FreeWord (fun _=>1):=.wc 1
  have k0:=((h.count.transfer (FreeReads.scan b (fun _=>1))).add (scanIndex H1))
  refine Can.bind (call (x:=fun i j=>x i (C i j)) (s:=fun i=>baseVol (n i))
    (hE.transfer E) mono (h.transfer E) (fun i j=>od (n i)+j) (H1.transfer E)
    (k0.transfer (AxisCtx.scanInstant (l:=fun _:ι=>1) E)) (fun _ _ hj=>Nat.add_lt_add_left hj _)
    (.inl ⟨rfl,rfl⟩) (fun i=>volume _) pick) ?_
  have H:=FreeReads.extend D V
  have F:=H.next E
  let k i:=lead (n i)
  let d i:=tail (n i)
  have hd:b.FreeWord k:=h.count.div (.wc 2)
  have v:b.FreeWord d:=h.count.sub hd
  have cut (i:ι):k i+d i=od (n i):=merge _
  have side i:0<endVol (n i):=Nat.pos_of_mul_pos_left (volume _ ▸ (show 0<orders (n i) from (h.axis.good i).extent_pos))
  have spread i j (hj:j<od (n i)):=Nat.le_trans (h.aperture i)
    ((largeAxes_logSpec _ (h.positive i)).broad j hj)
  have spare i:4^d i≤4*(endVol (n i)*lower (n i)):=by
    have a:=extent_lower_pow (radix (n i)) 4 (k i) (fun j hj=>spread i j (lt_of_lt_of_le hj (div_le_self ..)))
    have v:d i≤k i+1:=by unfold d tail k lead;omega
    exact (Nat.pow_le_pow_right (by decide:0<4) v).via (by
      rw [Nat.pow_succ'];exact Nat.mul_le_mul_left _ (a.via (Nat.le_mul_of_pos_left _ (side i))))
  have reserve i:4^k i≤4*(high (n i)*endVol (n i)):=by
    have a:=extent_lower_pow (rest (n i)) 4 (d i)
      (fun j hj=>spread i (k i+j) (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hj _) (cut i)))
    have v:k i≤d i:=by unfold d tail k lead;omega
    exact (Nat.pow_le_pow_right (by decide:0<4) v).via (a.via
      ((Nat.le_mul_of_pos_right _ (side i)).via (Nat.le_mul_of_pos_left _ (by decide))))
  have B (i:ι):N i=endVol (n i)*lower (n i)*extent (rest (n i)) (d i):=by
    change orders _=endVol _*lower _*high _
    rw [volume,shape];ac_rfl
  have second:=call (l:=d) (s:=fun i=>endVol (n i)*lower (n i)) (x:=A)
    (hE.transfer F) mono (h.transfer F) (fun i j=>k i+j) (v.transfer F)
    (((hd.transfer F).transfer (FreeReads.scan _ d)).add (scanIndex (v.transfer F)))
    (fun i j hj=>Nat.lt_succ_of_lt (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hj _) (cut i)))
    (.inr ⟨fun i j hj=>Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hj _) (cut i),fun _=>le_refl _,spare⟩) B
    (scanNow (t:=c cl) (x:=A) (n:=N) (newestMoves (W:=fun _=>0) D V))
  let T i:=turn (rest (n i)) (d i) (endVol (n i)*lower (n i)) (fun j=>key (n i) (k i+j)) (A i)
  let R i:Cell (Ty.a (c cl)):=Tape.tab (N i) (T i)
  let D':=D.extend _ V
  refine Can.bind second ?_
  have P:=FreeReads.extend D' R
  have K0:=P.next H
  have F0:=K0.next E
  have last:=call (l:=k) (s:=fun i=>high (n i)*endVol (n i)) (x:=T)
    (hE.transfer F0) mono (h.transfer F0) (fun _ j=>j) (hd.transfer F0) (scanIndex (hd.transfer F0))
    (fun _ _ hj=>Nat.lt_succ_of_lt (lt_of_lt_of_le hj (div_le_self ..)))
    (.inr ⟨fun _ _ hj=>lt_of_lt_of_le hj (div_le_self ..),
      fun i=>by change lead (n i)≤tail (n i);unfold tail lead;omega,reserve⟩)
    (fun i=>by change orders _=high _*endVol _*lower _;rw [volume,shape];ac_rfl)
    (scanNow (t:=c cl) (x:=T) (n:=N) (newestMoves (W:=fun _=>0) D' R))
  exact last.congr fun i=>congrArg (Tape.tab (N i)) (funext fun a=>flow _ (h.positive i) _ a)

end Vessel
end Parcel
end

section
namespace Parcel

variable [Quarter] [PhaseLaw]
abbrev budget (n:ι→Nat):=fun i=>axisBudget (n i)

abbrev frameTy:=p w axisDataTy
abbrev boxTy:=p frameTy Shop.baseTy
def frame (n:Nat):Cell frameTy:=(axisBudget n,axisData n)
def box (n:Nat):Cell boxTy:=(frame n,Shop.gantry (aux n))
def tiny (m:Bool)(n:ι→Nat):Bench m ι:=⟨budget n,boxTy,fun i=>box (n i)⟩
omit F [Quarter] [PhaseLaw] in
theorem broad {n:Nat}(e:IsBatchLargeLen n):4≤axisBudget n:=(by decide:4≤16).via (wideAt e)
theorem packageBox (h:b.LenCtx (budget n) n)(g:∀i,IsBatchLargeLen (n i))
    (hz:b.Now sc fun i=>knot (batchWorkModulus (n i))):
    b.PolyMoves (budget n) boxTy fun i=>box (n i):=by
  let T:Bench m ι:=⟨budget n,frameTy,fun i=>frame (n i)⟩
  have W:T.FreeWord (budget n):=⟨Can.first.toPoly _,Small.self _⟩
  have A:Shop.Fixed T (fun i=>aux (n i)):=
    ⟨(WordIn.wc 2).mul W,fun _=>aux_pos _,fun i=>aux_width _ (broad (g i))⟩
  have frame0:b.PolyMoves (budget n) frameTy fun i=>frame (n i):=
    (h.budgetFree.grain _).dry.pair (h.actualBatchAxisData_dry g hz)
  exact frame0.pipe (PolyCan.weaken ((Can.id.toPoly _).pair A.payment) h.budgetFree.small (.self _))
structure Board (b:Bench m ι) (n:ι→Nat):Prop where
  dims:b.LenCtx (budget n) n
  large:∀i,IsBatchLargeLen (n i)
  root:b.Now sc fun i=>knot (batchWorkModulus (n i))
  saved:b.Now boxTy fun i=>box (n i)
namespace Board
variable (h:Board b n)
include h
theorem transfer {κ:Type u}{q:Bench m κ}{v:κ→ι}(g:q.FreeReads b v):
    Board q (fun i=>n (v i)):=
  ⟨h.dims.transfer g,fun _=>h.large _,h.root.transfer g,h.saved.transfer g⟩
theorem lift {τ:Ty}{v:ι→Cell τ}(a:(tiny m n).Computes τ v):b.PolyMoves (budget n) τ v:=
  (h.saved.toPoly _).pipe (PolyCan.weaken a h.dims.budgetFree.small (.self _))
theorem conf:Shop.Fixed (tiny m n) (fun i=>aux (n i)):=
  ⟨(WordIn.wc 2).mul (show (tiny m n).FreeWord (budget n) from
    ⟨Can.first.fst.toPoly _,Small.self _⟩),fun _=>aux_pos _,fun i=>aux_width _ (broad (h.large i))⟩
theorem setting:Shop.Fixed b (fun i=>aux (n i)):=
  ⟨(WordIn.wc 2).mul h.dims.budgetFree,fun _=>aux_pos _,fun i=>aux_width _ (broad (h.large i))⟩
theorem numerals:(tiny m n).FreeWord (fun i=>depth (n i)):=
  ⟨Can.first.snd.fst.fst.fst.toPoly _,h.dims.largeModulusAxes_in.countS⟩
theorem decide:∃w:ι→Nat,b.PolyMoves (budget n) Ty.w w ∧ ∀i,Open (n i)↔w i≠0:=by
  have J:=(h.conf.carrier Can.second.fst).1.high
  have G:=gate (n:=n) (b:=tiny m n)
    ⟨Can.first.fst.toPoly _,Small.self _⟩ (h.numerals.grain _) (J.grain _) (fun _=>rfl)
  obtain ⟨w,k,e⟩:=G
  exact ⟨w,h.lift k.dry,e⟩
end Board
end Parcel
end
section
namespace Parcel

def traffic (rate:Nat→Nat) (n:Nat):=if Open n then bill rate n else fare false rate n
variable [Quarter] [PhaseLaw]
def Installed (b:Bench m ι) (n:ι→Nat):Prop:=
  ∃ (τ:Ty) (y:ι→Cell τ),b.PolyMoves (budget n) τ y ∧
    ∀ {κ:Type u} {q:Bench m κ} {f:κ→ι} {cl:Paint} {x:κ→Line} {rate:Nat→Nat},
      q.FreeReads (b.extend τ y) f → q.RateTableEngine (fun _=>rate) →
      (∀⦃j k⦄,j≤k→rate j≤rate k) → ∀ret:Bool,
      q.Now (Ty.a (c cl)) (fun i=>Tape.tab (orders (n (f i))) (x i)) →
      q.Moves (fun i=>traffic rate (n (f i))) (Ty.a (c cl)) fun i=>
        Tape.tab (orders (n (f i))) (freq (orders (n (f i))) (signedRoot ret (largeModulusAxes (n (f i))).vol) (x i))
namespace Board
variable (h:Board b n)
include h
theorem basis:
    b.AxisCtx (fun i=>depth (n i)) (fun i=>radix (n i)) ∧ b.FreeWord (fun i=>orders (n i)) ∧
    b.FreeWord (fun i=>groupDepth (reduced (batchOrder (n i)))):=by
  have H:=h.dims.largeModulusAxes_in
  obtain ⟨v,D,r⟩:=axisData_words h.saved.fst.snd H.countB
    (h.dims.batchPowOrderS.trans h.dims.budgetFree.small) h.dims.pos
  have g i:=largeAxes_logSpec _ (h.dims.pos i)
  have e i:(largeModulusAxes (n i)).vol=orders (n i):=(g i).square.agrees
  have K:=H.volume.mono (fun i=>le_of_eq (e i).symm)
  exact ⟨⟨v,fun i=>(g i).square.isles.good,K,r⟩,⟨(h.saved.fst.snd.fst.fst.snd.toPoly _).congr e,K⟩,
    (WordIn.wc 2).mul (((WordIn.wc 18).mul D.tighten).add (.wc 31))⟩
variable [Dual] [Venue.Char0] [Reflect]
theorem sail (v:Bool) (o:∀i,Open (n i)↔v=true):Installed b n:=by
  let T:=tiny m n
  have src:T.Now axisDataTy (fun i=>axisData (n i)):=Can.first.snd
  have H:=h.dims.largeModulusAxes_in
  have w:T.FreeWord fun i=>od (n i):=(h.numerals.sub (.wc 1)).congr fun _=>rfl
  obtain ⟨Y0,U0,A⟩:=deck_of_axisTable (fun _=>1) (fun i j=>od (n i)+j)
    h.dims.pos H.countS h.dims.batchPowOrderS src (.wc 1)
    ((w.transfer (FreeReads.scan T (fun _=>1))).add (scanIndex (.wc 1:T.FreeWord fun _=>1)))
    (fun _ _ hj=>Nat.add_lt_add_left hj _)
  obtain ⟨f,s,paid⟩ : ∃f:ι→Nat→Festival,(∀i,duty v (n i) (f i)) ∧
      T.Computes docksTy (fun i=>docked v (n i) (f i)):=by
    cases v
    · obtain ⟨f,s,a⟩:=deck_of_axisTable (fun i=>od (n i)) (fun _ j=>j)
        h.dims.pos H.countS h.dims.batchPowOrderS src w (scanIndex w) (fun _ _ hj=>Nat.lt_succ_of_lt hj)
      exact ⟨f,s,((Can.wc 1).toPoly T.size).pair a⟩
    have u i:=(o i).mpr rfl
    have Y:=(h.conf.read Can.second (src.snd.snd.snd.fst.toPoly _) h.dims.batchPowOrderS
      (fun i=>guard_order (h.dims.pos i) (u i)) (LineComputes.const (src.snd.snd.fst.toPoly _)))
    exact issue h.dims.pos u Y H.countS src
  have collar:T.Computes sc (fun i=>Pro9.B10.Sparse.wheel (label (aux (n i)))):=by
    let t i:=label (aux (n i))
    have G:T.Now Shop.baseTy fun i=>Shop.gantry (aux (n i)):=Can.second
    have Y:T.PolyWord t:=⟨(G.snd.fst.toPoly _).congr fun i=>(deck_at (aux_pos (n i)) (Modulus.height _)).square.agrees.symm,
      h.conf.oddRoom⟩
    have I:=((Y.logarithm Y.small).sub (.wc 2)).add (.wc 4)
    refine Can.pick (t:=sc) (n:=fun i=>batchOrder (n i)+1)
      (fun _=>twoPowRoots) (src.snd.snd.snd.fst.toPoly _) I.dry ?_
    exact fun i=>collar_bound (n i)
  let y i:Cell (p (Ty.a rollTy) (p docksTy sc)):=(crates (back (n i)) 1 (Y0 i),docked v (n i) (f i),Pro9.B10.Sparse.wheel (label (aux (n i))))
  let D:=b.extend _ y
  have g:=FreeReads.extend b y
  obtain ⟨R,U,K⟩:=h.basis
  have V:=newestMoves (W:=fun _=>0) b y
  have B:Vessel D v n f:=⟨h.dims.pos,fun i=>broad (h.large i),fun e i=>(o i).mpr e,R.transfer g,U.transfer g,K.transfer g,⟨Y0,U0,V.fst⟩,
    h.setting.move g,Moves.transfer h.saved.snd g,s,V.snd.fst,V.snd.snd⟩
  refine ⟨_,y,h.lift (A.pair (paid.pair collar)),?_⟩
  intro κ q k cl x rate E he mono ret hx
  exact (Vessel.signed (x:=x) he mono (B.transfer E) ret hx).mono fun i=>by
    cases v <;> simp [traffic,bill,o]
end Board
end Parcel
end
section
namespace Parcel

variable [Quarter] [PhaseLaw] {rate:Nat→Nat}
theorem openBoard (mono:∀⦃j k⦄,j≤k→rate j≤rate k)
    (generate:∀{κ:Type u}{q:Bench m κ},q.RateTableEngine fun _=>rate)
    (h:Board b n) (ok:Installed b n) :
    let method:=batchPlan (traffic rate)
    ∃ (τ:Ty) (y:ι→Cell τ),b.PolyMoves (budget n) τ y ∧
      (b.extend τ y).ChirpCtx method n (budget n) (fun i=>method.volume (n i)):=by
  intro method
  obtain ⟨t,y,paid,go⟩:=ok
  let B:=b.extend t y
  have U:=FreeReads.extend b y
  let N i:=(largeModulusAxes (n i)).vol
  have e i:orders (n i)=N i:=(largeAxes_logSpec _ (h.dims.pos i)).square.agrees.symm
  have size:B.FreeWord N:=(h.basis.2.1.transfer U).congr e
  have H:=h.dims.transfer U
  refine ⟨_,y,paid,H,H.batchRootTwoN h.large (size.grain _)
    ((h.root.transfer U).toPoly _),fun _=>rfl,size,?_⟩
  intro κ q f cl x E ret hx
  refine hx.bind ?_
  let X i:Cell (Ty.a (c cl)):=Tape.tab (N (f i)) (x i)
  have R:=(FreeReads.extend q X).next E
  have input:=(newestMoves (W:=fun _=>0) q X).congr
    (fun i=>congrArg (fun k=>Tape.tab k (x i)) (e (f i)).symm)
  have run:=go (x:=x) (cl:=cl) R generate mono ret input
  exact (run.congr fun i=>by rw [e];rfl).mono fun _=>le_add_left ..
theorem supply [Venue.Char0] [Dual] [Reflect]
    (mono:∀⦃j k⦄,j≤k→rate j≤rate k)
    (generate:∀{κ:Type u}{q:Bench m κ},q.RateTableEngine fun _=>rate):
    FourierKernel.{u} (batchPlan (traffic rate)) m where
  cutoffWord h := ⟨h.batchLargeLen_word,h.batchPowOrderS⟩
  prepare := by
    intro ι b S n h g hz τ x done
    have eq:budget n=S:=funext h.budget_eq
    subst S
    let method:=batchPlan (traffic rate)
    let B:=b.extend boxTy (fun i=>box (n i))
    have E:=FreeReads.extend b (t:=boxTy) (fun i=>box (n i))
    have V:Board B n:=⟨h.transfer E,g,hz.transfer E,newestMoves b _⟩
    obtain ⟨r,w,p⟩:=V.decide
    refine (MethodMoves.of_dry (method:=method) h (packageBox h g hz)).bind ?_
    have branch {κ:Type u} {q:Bench m κ} {f:κ→ι} (F:q.FreeReads B f)
        (ok:Installed q (fun i=>n (f i))):
        q.MethodMoves method (fun i=>n (f i)) τ (fun i=>x (f i)):=by
      obtain ⟨t,y,paid,a⟩:=openBoard mono generate (V.transfer F) ok
      exact (MethodMoves.of_dry (method:=method) (V.transfer F).dims paid).bind
        (done ((FreeReads.extend q (t:=t) y).next (F.next E)) a)
    refine Can.testz (n:=r) (MethodMoves.of_dry (method:=method) V.dims w) ?_ ?_
    · have R:=FreeReads.along B (Subtype.val (p:=fun i=>r i=0))
      exact branch R ((V.transfer R).sail false fun i=>iff_of_false (fun e=>(p i.val).mp e i.property) (by decide))
    have R:=FreeReads.along B (Subtype.val (p:=fun i=>r i≠0))
    exact branch R ((V.transfer R).sail true fun i=>iff_of_true ((p i.val).mpr i.property) rfl)
end Parcel
end
end
end OAI.PowerSaving.RAM.Bench

section
open OAI.PowerSaving.RAM.SumRing
namespace Pro9.B10.LineWalsh
open OAI.PowerSaving OAI.PowerSaving.RAM Bench
open AxisTensor ReelKit Modulus
noncomputable section
section
open OAI.PowerSaving.WHT Ty Quarter Venue
universe U
set_option maxHeartbeats 900000

variable [E:Venue]
abbrev Increasing (r:Nat→Nat) := ∀⦃i j⦄,i≤j→r i≤r j
def Runs (bill : Nat → Nat) : Prop :=
  ∀ (cl : Paint) (mode : Bool),
    Can mode (fun i : Nat × Line => 2^i.1) (Ty.p Ty.w (bundle cl)) (bundle cl)
      (fun i => (i.1,Tape.tab (2^i.1) i.2))
      (fun i => Tape.tab (2^i.1) (walshLine i.1 i.2)) (fun i => bill i.1)

variable {rate : Nat → Nat} {mode : Bool} {ι : Type U} {b : Bench mode ι}

theorem tables (run : Runs (fun k => 2^k * rate k)) (pos : ∀ k, 0 < rate k)
    (mono : Increasing rate) : b.RateTableEngine (fun _ => rate) := by
  refine ⟨fun _ => pos,?_⟩
  intro κ q f _ cl k l n y hw hkl hn hk hy
  have e:n=(fun i=>2^k i):=funext hw
  subst n
  let W i:=2^k i*rate (l i)
  have pre:q.Tables W cl (fun i=>2^k i) y:=(arrayNow (t:=Ty.c cl) hn y hy).weaken
    (Dom.of_le fun i=>Nat.le_mul_of_pos_right _ (pos _))
  unfold Tables
  exact ((hk.toMoves.anyCost.pair pre).then_do
    (((run cl mode).reindex (fun i => (k i,y i))).ambient hn.small |>.mono
      fun i => mul_le_mul_left _ (mono (hkl i))))

def charge (rate:Nat→Nat) (n:Nat):=Parcel.traffic rate n
def method (rate:Nat→Nat):FourierMethod:=batchPlan (charge rate)
open Spectral
theorem kernel [Quarter] [PhaseLaw] [Dual] [Venue.Char0] [Reflect] (run : Runs (fun k => 2^k * rate k)) (pos : ∀ k, 0<rate k)
    (mono : Increasing rate) : FourierKernel.{U} (method rate) mode :=
  Parcel.supply mono (tables run pos mono)
end
universe U
set_option maxHeartbeats 900000

theorem logLo {k n:Nat} (h:2^k≤n) : k≤n.log2 :=
  le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (lt_of_le_of_lt h (logAbove n)))
def cushion (rate:Nat→Nat) (k:Nat):=max (rate k) (k.sqrt+1)
theorem cushioned (rate:Nat→Nat)(k:Nat):k≤cushion rate k^2:=
  (le_of_lt (Q64.sq_h _)).via (pow_le_pow_left (Nat.le_max_right ..) 2)
theorem cushion_size {rate:Nat→Nat}{k y D R:Nat} (pos:∀i,0<rate i)
    (h:rate k^2*y^2≤D*((k+1)*R))(z:rate 0^2*y^2≤D*((0+1)*R)):
    cushion rate k^2*y^2≤4*D*((k+1)*R):=by
  unfold cushion
  cases Nat.le_total (k.sqrt+1) (rate k) with
  |inl u=>rw [Nat.max_eq_left u];exact h.via (mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide)))
  |inr u=>
    rw [Nat.max_eq_right u]
    have a:k.sqrt≤k.sqrt^2:=Nat.le_self_pow (by decide) _
    have b:(k.sqrt+1)^2≤4*(k+1):=by
      have v:=Q64.sq_l k
      rw [Nat.pow_two] at v a
      rw [Nat.pow_two,Nat.succ_mul,Nat.mul_succ]
      omega
    have c:y^2≤D*R:=(Nat.le_mul_of_pos_left _ (Nat.pow_pos (pos 0))).via (by simpa only [Nat.zero_add,Nat.one_mul] using z)
    exact (Nat.mul_le_mul b c).via (le_of_eq (by ac_rfl))

theorem dimensions {n N:Nat} (lo:n≤N)(hi:N≤2*n)(ht:1024≤n.log2.log2):
    let K:=n.log2.log2
    let L:=axisBudget N
    let g:=L/3
    K^2≤g ∧ g+1≤n.log2 ∧ g.log2+1≤K ∧ L+2≤2*(n.log2+1) ∧
    groupDepth (reduced (batchOrder N))≤37*K ∧ Shop.runtime (Parcel.aux N)≤9000*(K.log2+1):=by
  let J:=n.log2
  let K:=n.log2.log2
  let L:=axisBudget N
  change 1024≤K at ht
  have hJ:K≤J:=Nat.log2_le_self J
  have hn:J≤n:=Nat.log2_le_self n
  have hp:0<N:=by omega
  have j:J<2^(K+1):=logAbove _
  have hl:J<L:=(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (lt_of_le_of_lt (le_trans (log2_self_le (by omega : n≠0)) (show n≤2*N by omega)) (axisBudget_above N))
  have hu:L<J+4:=by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [show J+4=J+1+3 by omega,Nat.pow_add]
    have e:n<2^(J+1):=logAbove n
    exact lt_of_le_of_lt (axisBudget_pow N hp) (by omega)
  have j1:2^K≤J:=log2_self_le (by omega)
  have y:3*(K+1)^2≤2^K:=power_volume (by omega)
  have c:K^2≤L/3:=by have:=pow_le_pow_left (show K≤K+1 from Nat.le_succ K) 2;omega
  have w:(L/3).log2+1≤K:=by
    rw [Nat.pow_succ] at j
    have t:2^(L/3).log2≤L/3:=log2_self_le (by omega)
    exact (Nat.pow_lt_pow_iff_right (by decide:1<2)).mp (by omega)
  have u:axisBudget (Parcel.aux N)≤K+4:=by
    have h:2*Parcel.aux N=4*L:=by change 2*(2*L)=_;omega
    rw [axisBudget,h]
    apply (Nat.pow_lt_pow_iff_right (by decide:1<2)).mp
    have t:2^(4*L).log2≤4*L:=log2_self_le (by omega)
    rw [show K+4=K+1+3 by omega,Nat.pow_add];omega
  have bound (m v:Nat) (e:axisBudget m+2≤2*2^(v+1)):
      groupDepth (batchOrder m)≤674+72*(v+1):=by
    have b:batchOrder m≤17+(v+1)*2:=by
      apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      rw [Nat.pow_add,Nat.pow_mul]
      have f:=pow_le_pow_left e 2
      rw [Nat.mul_pow] at f
      exact (batchOrder_bound _).via ((mul_le_mul_left 32768 f).via (by omega))
    unfold groupDepth;omega
  have a:=bound N K (by change L+2≤_;omega)
  have b:=bound (Parcel.aux N) K.log2 (by have h:=logAbove K;omega)
  refine ⟨c,by omega,w,by omega,by unfold groupDepth at a ⊢;unfold Modulus.reduced;omega,?_⟩
  change Shop.runtime _≤9000*(K.log2+1)
  unfold Shop.runtime Hall.strokes
  have :10≤K.log2:=(Nat.le_log2 (by omega:K≠0)).mpr ht
  unfold groupDepth at b ⊢;unfold Modulus.reduced
  omega

def mark (rate:Nat→Nat):=243006+37*rate 1
theorem trafficBound {n K:Nat} {rate:Nat→Nat} (mono:Increasing rate)
    (a:Parcel.Open n) (d:groupDepth (reduced (batchOrder n))≤37*K)
    (e:Shop.runtime (Parcel.aux n)≤9000*(K.log2+1))
    (g:K^2≤axisBudget n/3) :
    charge rate n≤mark rate*(orders n*(K.log2+1)*cushion rate (axisBudget n/3)):=by
  let L:=axisBudget n
  let m:=Parcel.aux n
  let t:=label m
  let V:=orders n
  let k:=L/3
  let r:=cushion rate k
  let Y:=K.log2+1
  let S:=Sparse.height t
  have c:k≤r^2:=cushioned .. 
  have p:0<r:=lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_max_right ..)
  have s:0<Y:=Nat.succ_pos _
  have k0:K≤r:=(Nat.pow_le_pow_iff_left (by decide:(2:Nat)≠0)).mp (g.via c)
  have l:100≤L:=a.1
  have y:t≤16*r^2:=by have h:t≤4*L:=Parcel.upper_label _;unfold k at c;omega
  have u:2^od m≤4*r:=by
    apply (Nat.pow_le_pow_iff_left (by decide:(2:Nat)≠0)).mp
    rw [←Nat.pow_mul,Nat.mul_comm (od m),Nat.pow_mul]
    have H:=Notch.safe_deck (Parcel.aux_pos n) (Parcel.aux_width n (by omega)) (Modulus.height m)
    have v:4^od m≤t:=H.power.via (le_of_eq (deck_at (Parcel.aux_pos n) _).square.agrees.symm)
    rw [Nat.mul_pow]
    exact v.via y
  have j:S≤16*r:=by
    have v:S+4<batchOrder n+1:=Parcel.collar_bound _
    unfold groupDepth reduced at d
    omega
  have z:Parcel.tail n*depth m≤k:=by
    have w:=mul_le_mul_left (Parcel.tail n) (show 2*depth m≤L.log2+3+(3+2*depth m) by omega)
    have h:3*(L.log2+3+Parcel.tail n*(L.log2+3+(3+2*depth m)))≤2*(L-1):=a.2
    rw [Nat.mul_left_comm] at w
    unfold k;omega
  have o:rate (Parcel.tail n*depth m)≤r:=(mono z).via (Nat.le_max_left ..)
  have b:10+S+rate (Parcel.tail n*depth m)≤27*r:=by omega
  have v:V≤V*Y*r:=(Nat.le_mul_of_pos_right _ s).via (Nat.le_mul_of_pos_right _ p)
  have h:V*2^od m≤4*(V*Y*r):=(mul_le_mul_left V u).via
    ((le_of_eq (Nat.mul_left_comm ..)).via (mul_le_mul_left 4 (mul_le_mul_right r (Nat.le_mul_of_pos_right _ s))))
  have i:groupDepth (reduced (batchOrder n))*(V*rate 1)≤37*rate 1*(V*Y*r):=by
    have h:=mul_le_mul_right (V*rate 1) d
    exact h.via ((le_of_eq (show 37*K*(V*rate 1)=37*rate 1*(V*K) by ac_rfl)).via
      (mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ s) k0)))
  have t0:Shop.runtime m*(V*(10+S+rate (Parcel.tail n*depth m)))≤243000*(V*Y*r):=by
    exact (Nat.mul_le_mul e (mul_le_mul_left V b)).via
      (le_of_eq (show 9000*Y*(V*(27*r))=9000*27*(V*Y*r) by ac_rfl))
  rw [charge,Parcel.traffic,ite_eq_left a]
  change V+groupDepth (reduced (batchOrder n))*(V*rate 1)+(V+V*2^od m+
    Shop.runtime m*(V*(10+S+rate (Parcel.tail n*depth m))))≤(243006+37*rate 1)*(V*Y*r)
  rw [Nat.add_mul]
  omega
theorem preparation {rate:Nat→Nat} [E:Venue] [Venue.Char0] (mono : Increasing rate)
    (poly : Small id rate) : (method rate).Preparation where
  order {N} h g := by
    have ord : (method rate).modulus = batchWorkModulus := rfl
    rw [ord]
    exact (h.batchWorkModulus_moves g).mono fun _=>le_add_right ..
  small N hn := by
    obtain ⟨U,h⟩:=Parcel.admitted.and ((Q64.log_growth.next Q64.log_growth) 1024)
    have finite (n:Nat):∃C,∀k<n,charge rate k≤C:=by
      induction n with
      | zero=>exact ⟨0,by omega⟩
      | succ n ih=>
        obtain ⟨v,w⟩:=ih
        exact ⟨v+charge rate n,fun k j=>by
          by_cases l:k=n
          · subst k;exact le_add_left ..
          exact (w k (by omega)).via (le_add_right ..)⟩
    obtain ⟨C,w⟩:=finite U
    have s:=Small.self N
    have r:=s.add (.const _ 1)
    refine s.add (((Small.const _ C).add ((Small.const _ (mark rate)).mul
      ((((Small.const _ 4).mul s).mul r).mul ((poly.reindex N).max r)))).mono ?_)
    intro i
    by_cases e:N i<U
    · exact (w _ e).via (le_add_right ..)
    obtain ⟨a,y⟩:=h (Nat.le_of_not_gt e)
    obtain ⟨k,j,_,_,d,t⟩:=dimensions (le_refl (N i)) (by omega) y
    apply (trafficBound mono a d t k).via
    refine le_trans ?_ (le_add_left ..)
    have M:=largeAxes_logSpec _ (hn i)
    have l:axisBudget (N i)/3≤N i:=(Nat.le_of_succ_le j).via (Nat.log2_le_self _)
    refine mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
      (le_trans (le_of_eq M.square.agrees.symm) (le_of_lt M.upper)) ?_) (Nat.max_le_of_le_of_le ((mono l).via (Nat.le_max_left ..)) (le_trans ?_ (Nat.le_max_right ..))))
    · exact Nat.succ_le_succ ((Nat.log2_le_self _).via ((Nat.log2_le_self _).via (Nat.log2_le_self _)))
    · exact Nat.succ_le_succ ((Nat.le_self_pow (by decide:2≠0) _).via ((Q64.sq_l _).via l))
end
end Pro9.B10.LineWalsh
end

section
open OAI.PowerSaving.RAM.SumRing
namespace Pro9.B10.LineWalsh
open OAI.PowerSaving OAI.PowerSaving.RAM Bench
open AxisTensor ReelKit Modulus
noncomputable section
universe U
set_option maxHeartbeats 900000

theorem invoiceFast {rate R f:Nat→Nat} (pos:∀k,0<rate k) (mono:Increasing rate)
    (size:∃D T:Nat,∀k t:Nat,T≤t→k.log2+1≤t→rate k^2*(t.log2+1)^2≤D*((k+1)*R t))
    (hf:∀n,n≤f n ∧ f n≤2*n) (a b:CostWitness) :
    ∃ B T:Nat,∀n:Nat,T≤n→((method rate).total a b f n)^2≤B*n^2*n.log2*R n.log2.log2 := by

  obtain ⟨D,T,size⟩:=size
  obtain ⟨U,ok⟩:=Parcel.admitted
  let H:=mark rate*8+4
  let C:Nat:=(a+1+b)*H
  refine ⟨C^2*(4*D),max U (2^(2^(T+1024))),?_⟩
  intro n h0
  have hn:=le_trans (Nat.le_max_right ..) h0
  let N:=f n
  let K:=n.log2.log2
  let Y:=K.log2+1
  let g:=axisBudget N/3
  let r:=cushion rate g
  have lo:n≤N:=(hf n).1
  have hi:N≤2*n:=(hf n).2
  have hK:T+1024≤K:=logLo (logLo hn)
  have n0:0<n:=lt_of_lt_of_le (two_pow_pos _) hn
  have N0:0<N:=lt_of_lt_of_le n0 lo
  obtain ⟨g0,g1,w,clip,depth,run⟩:=dimensions lo hi (by omega)
  have hr:Y^2*r^2≤4*D*n.log2*R K:=by
    have a0:=cushion_size pos (size g K (by omega) w) (size 0 K (by omega) (by change 0+1≤K;omega))
    rw [Nat.mul_comm, Nat.mul_assoc (4*D)]
    exact a0.via (mul_le_mul_left _ (mul_le_mul_right _ g1))
  have h:n≤n*Y*r:=le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (pos g) (Nat.le_max_left ..)))
  have ch:charge rate N≤mark rate*8*(n*Y*r):=by
    have v:orders N<4*N:=lt_of_le_of_lt (le_of_eq (largeAxes_logSpec _ N0).square.agrees.symm)
      (largeAxes_logSpec _ N0).upper
    have t:=trafficBound mono (ok (le_trans (Nat.le_max_left ..) (h0.via lo))) depth run g0
    refine t.via ?_
    rw [Nat.mul_assoc (mark rate),←Nat.mul_assoc 8,←Nat.mul_assoc 8]
    exact mul_le_mul_left _ (mul_le_mul_right _ (mul_le_mul_right _ (by omega)))
  have cost:(method rate).budget N+1≤H*(n*Y*r):=by
    change N+charge rate N+1≤_
    unfold H;rw [Nat.add_mul];omega
  have total:(method rate).total a b f n≤C*n*(Y*r):=
    le_trans (mul_le_mul_left (a+1+b) cost) (le_of_eq (by unfold C;ac_rfl))
  apply le_trans (pow_le_pow_left total 2)
  rw [Nat.mul_pow,Nat.mul_pow Y]
  exact le_trans (mul_le_mul_left _ hr) (le_of_eq (by rw [Nat.mul_pow C];unfold K;ac_rfl))
theorem invoice {rate R f:Nat→Nat} (pos:∀k,0<rate k) (mono:Increasing rate)
    (size:∃D T:Nat,∀k t:Nat,T≤t→k.log2+1≤t→rate k^2*t≤D*((k+1)*R t))
    (hf:∀n,n≤f n ∧ f n≤2*n) (a b:CostWitness) :
    ∃ B T:Nat,∀n:Nat,T≤n→((method rate).total a b f n)^2≤B*n^2*n.log2*R n.log2.log2 := by

  obtain ⟨D,T,j⟩:=size
  obtain ⟨U,h⟩:=Q64.log_growth.lift (Q64.exponential 1 2)
  refine invoiceFast pos mono ⟨D,T+U+1,?_⟩ hf a b
  intro k t ht e
  have p:1*(t.log2+1)^2≤2^t.log2:=h (show U≤t by omega)
  rw [Nat.one_mul] at p
  exact (mul_le_mul_left _ (p.via (log2_self_le (by omega)))).via (j k t (by omega) e)
theorem fifth {rate f:Nat→Nat} (pos:∀k,0<rate k) (mono:Increasing rate)
    (size:∀k,rate k^2≤4*((k+1)*(k.log2+1)^9))
    (hf:∀n,n≤f n ∧ f n≤2*n) (a b:CostWitness) :
    ∃ B T:Nat,∀n:Nat,T≤n→((method rate).total a b f n)^2≤B*n^2*n.log2*n.log2.log2^10 := by
  refine invoice (R:=fun t=>t^10) pos mono ⟨4,0,?_⟩ hf a b
  intro k t _ h
  apply le_trans (mul_le_mul_right t (size k))
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.pow_succ t 9]
  exact mul_le_mul_left _ (mul_le_mul_left _ (mul_le_mul_right _ (pow_le_pow_left h _)))
end
end Pro9.B10.LineWalsh
end
