prelude
import Submission.HalitZiyaKARTAL_20_ClockChartsAndTensorAxes




section
open Nat (div_le_self div_lt_iff_lt_mul le_add_right le_of_eq le_of_lt le_refl lt_of_lt_of_le
  mod_lt mul_le_mul_left mul_le_mul_right mul_pos mul_two ne_of_gt sub_le two_pow_pos)

namespace OAI.PowerSaving.RAM.Bench
open AxisTensor
noncomputable section
universe u
section
open Notch Sheet Ty Spectral ReelKit Dual PlainAxis SumRing Venue
variable [F:Venue] {m:Bool} {ι:Type u} {b:Bench m ι}
  {l t n d:ι→Nat}{r:ι→Axes}{x y:ι→F.K→F.K}
variable [Quarter] [Dual] [Reflect]
structure Tone (b:Bench m ι)(t:ι→Nat)(x:ι→F.K→F.K):Prop where
  up:b.Spot t false x
  down:b.Spot t false fun i v=>(x i v)⁻¹
  mirror:∀i v,v^t i=1→bar (x i v)=(x i v)⁻¹
namespace Tone
omit [Reflect] in
theorem letter (k:b.PolyWord t)(p:∀i,0<t i):b.Tone t (fun _ v=>v):=by
  refine ⟨(Spot.atPower k p (.wc 1)).congr fun _ _ _=>pow_one _,
    (Spot.atPower k p (k.sub (.wc 1))).congr fun i v h=>?_,fun i _ h=>Dual.norm (p i) h⟩
  have w:v^(t i)=1:=h
  apply Lean.Grind.Field.eq_inv_of_mul_eq_one
  rw [←pow_succ,Nat.sub_add_cancel (p i),w]
omit [Reflect] in
theorem base {a:ι→F.K}(k:b.PolyWord t)(p:∀i,0<t i)(u:b.Computes sc a)
    (q:∀i,bar (a i)=(a i)⁻¹)(v:∀i,a i≠0):b.Tone t (fun i _=>a i):=
  ⟨Spot.constant k p u,Spot.constant k p (u.inv v),fun i _ _=>q i⟩
theorem flip (h:b.Tone t x):b.Tone t (fun i v=>(x i v)⁻¹):=
  ⟨h.down,h.up.congr fun _ _ _=>(inv_inv _).symm,fun i v p=>by rw [bar_inv,h.mirror _ _ p]⟩
theorem mul (h:b.Tone t x)(a:b.Tone t y):b.Tone t (fun i v=>x i v*y i v):=
  ⟨h.up.mul a.up,(h.down.mul a.down).congr fun _ _ _=>(inv_mul ..).symm,
   fun i v p=>by rw [bar_mul,h.mirror _ _ p,a.mirror _ _ p,inv_mul]⟩
theorem pow (h:b.Tone t x)(a:b.PolyWord n):b.Tone t (fun i v=>x i v^n i):=
  ⟨h.up.pow a,(h.down.pow a).congr fun _ _ _=>invPower ..,fun i v p=>by rw [bar_pow,h.mirror _ _ p,invPower]⟩
omit [Quarter] [Dual] [Reflect] in
theorem marker (k:b.PolyWord t)(p:∀i,0<t i)(a:b.PolyWord n):b.Rays t true (fun i _=>mark (n i)):=by
  intro κ q f j u h
  have o:=Spot.constant (e:=true) (c:=fun _=>1) (draw u k) (fun _=>p _) Can.one
  exact Spot.ite (Decides.lt h (draw u a)) o.neg o
omit [Reflect] in
theorem heel (h:b.Tone t x)(s:b.PolyWord n):b.Rays t false (fun i v=>PlainAxis.heel (n i) (x i v)):=by
  intro κ q f j u a
  let z:=h.up
  have g:=Spot.constant (e:=false) (c:=fun _=>0) (draw u z.degree) (fun _=>z.pos _) Can.zero
  have k:=(h.down.move u).pow (a.mul a)
  exact Spot.ite (Decides.lt a (draw u s)) (k.congr (y:=fun i v=>(chirp (x (f i) v) (j i))⁻¹)
    fun _ _ _=>invPower ..) g
omit [Reflect] in
theorem wing (h:b.Tone t x)(w:b.PolyWord d)(s:b.PolyWord n):
    b.Rays t false (fun i v=>PlainAxis.wing (d i) (n i) (x i v)):=
  fun _ _ _ _ u a=>h.heel s u ((draw u w).sub a)
omit [Reflect] in
theorem seam (h:b.Tone t x)(z:b.Tone t y)(w:b.PolyWord d)(s:b.PolyWord n):
    b.Rays t false (fun i v=>PlainAxis.seam (d i) (n i) (x i v) (y i v)):=by
  have d0:b.Rays t false fun i v j=>(x i v^j)⁻¹:=
    fun _ _ _ _ u a=>((h.down.move u).pow a).congr fun _ _ _=>invPower ..
  exact d0.mul ((z.wing w s).sub (z.heel s))
end Tone
omit [Quarter] [Dual] [Reflect] in
theorem Rays.amp [Venue.Char0] {x:ι→F.K→Line}{c:ι→F.K} (h:b.Rays t false x)(k:b.PolyWord t)(p:∀i,0<t i)(q:b.Computes sc c):
    b.Rays t false fun i v=>PlainAxis.amp (c i) (x i v):=by
  have y:b.Computes sc (fun _=>(2:F.K)):=⟨0,(Can.natC 2).congr fun _=>(ofNat_eq_natCast _).symm⟩
  exact (Rays.constant (Spot.constant k p ((y.inv fun _=>two_ne_zero).mul q))).mul h
end
section
open Notch Sheet Ty Spectral ReelKit Dual PlainAxis SumRing Venue
variable [F:Venue] [Quarter] [Dual] [Reflect] [PhaseLaw] [Venue.Char0]
  {m:Bool} {ι:Type u} {b:Bench m ι} {l t n d s:ι→Nat}{r:ι→Axes}{z:ι→F.K→F.K}
  {root:ι→F.K}
def Hall.allLanes (n:Nat)(z:F.K)(x:Line):Line:=fun j=>freq n z (fun k=>x (j/n*n+k)) (j%n)
end

section
open DigitArith ReelKit Ty Spectral SumRing
theorem join_inj {a b c d p:Nat} (hc:c<p) (hd:d<p) (e:a*p+c=b*p+d):a=b ∧ c=d:=by
  simpa only [div_join hc,div_join hd,mod_join hc,mod_join hd] using
    And.intro (congrArg (·/p) e) (congrArg (·%p) e)

variable [F:Venue] {m:Bool}{ι:Type u}{b:Bench m ι}{l t n d a:ι→Nat}{r:ι→Axes}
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
theorem AxisCtx.width (h:b.AxisCtx l r) :
    b.Moves l w fun i=>extent (r i) (l i) :=
  sweep (t:=w) h.high (fun i=>extent (r i)) (Can.wc 1) fun _ R _ u=>
    u.wmul (h.part.transfer R).toMoves
      ((h.extent_small.trans R.2).mul (h.part.transfer R).small)

open Festival Venue
namespace Parcel
section
omit F
def lanes (J:Nat)(r:Axes) : Axes := fun j=>J*r j
def groove (J:Nat)(r:Axes) (y:Nat) : Nat→Nat→Nat×Nat
  | 0,_=>(y,0)
  | k+1,x=>
    let z:=groove J r y k (x/r k)
    (z.1/J,z.2*lanes J r k+(z.1%J*r k+x%r k))
variable {J:Nat}
theorem lanes_extent (r:Axes) (l:Nat) : extent (lanes J r) l=J^l*extent r l := by
  induction l with
  | zero => rfl
  | succ k ih=>rw [extent,ih,Nat.pow_succ,extent,lanes,Nat.mul_mul_mul_comm]
theorem carry (r:Axes) (y l x:Nat) : (groove J r y l x).1=y/J^l := by
  induction l generalizing x with
  | zero=>simp [groove]
  | succ k ih=>simp only [groove,ih,Nat.div_div_eq_div_mul,Nat.pow_succ]

variable {r:Axes} {l s:Nat} (h:Splits r l)(p:0<J)
include h p
theorem sit {x:Nat} (y:Nat) (hx:x<extent r l) :
    (groove J r y l x).2<extent (lanes J r) l := by
  induction l generalizing x with
  | zero=>exact Nat.one_pos
  | succ k ih=>
    exact lt_join (ih (h.cut k.le_succ) (h.div_lt hx))
      (lt_join (mod_lt _ p) (h.mod_lt x))
theorem apart {x y u v:Nat} (hx:x<extent r l) (hu:u<extent r l)
    (e:groove J r y l x=groove J r v l u):y=v ∧ x=u:=by
  induction l generalizing x y u v with
  | zero=>simp [extent] at hx hu;exact ⟨congrArg Prod.fst e,hx.trans hu.symm⟩
  | succ k ih=>
    simp only [groove,Prod.mk.injEq,lanes] at e
    have d (i:Nat):=(mod_lt (groove J r i k (x/r k)).1 p)
    obtain ⟨a,b⟩:=join_inj (lt_join (d y) (h.mod_lt x))
      (lt_join (mod_lt _ p) (h.mod_lt u)) e.2
    obtain ⟨c,d⟩:=join_inj (h.mod_lt x) (h.mod_lt u) b
    obtain ⟨f,g⟩:=ih (h.cut k.le_succ) (y:=y) (v:=v) (h.div_lt hx) (h.div_lt hu)
      (Prod.rEq (by rw [←Nat.div_add_mod (groove J r y k (x/r k)).1 J,←Nat.div_add_mod (groove J r v k (u/r k)).1 J,e.1,c]) a)
    exact ⟨f,by rw [←Nat.div_add_mod x (r k),←Nat.div_add_mod u (r k),g,d]⟩
end
theorem skimK {r:Axes}{l J:Nat}(h:Splits r l)(p:0<J)(z:Line)(y:Nat)(x:Line){i:Nat}(hi:i<extent r l):
    idxApply (extent (lanes J r) l) (axisKron (lanes J r)
      (fun j a c=>Hall.allLanes (r j) (z j) (fun b=>idxOne b c) a) l) x (groove J r y l i).2 =
    idxApply (extent r l) (axisKron r (fun j=>powMat (z j)) l)
      (fun j=>x (groove J r y l j).2) i:=by
  induction l generalizing x i with
  | zero=>rfl
  | succ k ih=>
    have a:=h.mod_lt i
    have b:=mod_lt (groove J r y k (i/r k)).1 p
    have t:=axisKron_apply_join r (fun j=>powMat (z j)) k
      (fun j=>x (groove J r y (k+1) j).2) (a:=i/r k) a
    rw [Nat.div_add_mod'] at t
    rw [t,groove,axisKron_apply_join (lanes J r) _ _ _ (lt_join b a),
      ih (h.cut k.le_succ) _ (h.div_lt hi)]
    refine idxApply_congr _ (fun j _=>?_) _
    simp only [idxApply,Hall.allLanes,div_join a,mod_join a,freq,S_mul]
    rw [S_comm]
    refine S_congr fun w hw=>?_
    simp only [mul_assoc,←S_lmul,groove,div_join hw,mod_join hw,carry,powMat]
    exact congrArg (z k ^ (i%r k*w)*·) (idxApply_idxOne
      (fun c=>x ((groove J r y k j).2*lanes J r k+c)) (lt_join (mod_lt (y/J^k) p) hw))
end Parcel
namespace Parcel

open AxisStep in
theorem grooveM {J:ι→Nat} (j:b.FreeWord J) (p0:∀i,0<J i) (h:b.AxisCtx l r)
    (H:b.AxisCtx l (fun i=>lanes (J i) (r i))) {y:ι→Nat} (v:b.FreeWord y) :
    b.Moves (fun i=>extent (r i) (l i)) (Ty.a (p w w)) fun i=>
      Tape.tab (extent (r i) (l i)) (groove (J i) (r i) (y i) (l i)) := by
  let S i:=groove (J i) (r i) (y i)
  refine h.climbAxes (s:=p w w) S (v.toMoves.pair (Can.wc 0)) ?_
  let D:=AxisCtx.stepBench b l r (p w w) S
  have R:=AxisCtx.stepBench_reads b l r (p w w) S
  have t:=h.stepBench_words (s:=p w w) S
  have g:=t.2.2
  have a:D.FreeWord (fun i=>(S i.i.i i.i.j (stepHigh i)).1):=
    ⟨g.fst.toPoly _,((v.transfer (R.next (FreeReads.scan b l))).small).mono
      (fun i=>by unfold S;rw [carry];exact div_le_self ..)⟩
  have c:D.FreeWord (fun i=>(S i.i.i i.i.j (stepHigh i)).2):=
    ⟨g.snd.toPoly _,(H.extent_small.reindex (During.i (n:=axisSteps l r))).mono fun i=>
      le_of_lt (sit ((h.good _).cut (le_of_lt i.i.hj)) (p0 _) _ (h.smaller i))⟩
  have o:=j.transfer (R.next (FreeReads.scan b l))
  exact (a.div o).toMoves.pair (((c.mul (H.part.transfer R)).add
    (((a.residue o).mul (h.part.transfer R)).add t.2.1)).toMoves)

end Parcel
variable {q:ι→Nat→Phase}{f:ι→Nat→Festival}
theorem fill_local (h:b.AxisCtx l r) (k:b.FreeWord t)
    (ok:∀i j,j<l i→Phase.Bound (r i j) (a i) (q i j))
    (data:(b.scan l).Computes (Ty.a columnTy) fun i=>Tape.tab (r i.i i.j) (header (t i.i) (q i.i i.j))):
    b.Computes (Ty.a columnTy) fun i=>Tape.tab (extent (r i) (l i)) (loomRows (t i) (r i) (q i) (l i)):=by
  let X i j:=Tape.tab (r i j) (header (t i) (q i j))
  let H i:Cell (p columnTy (Ty.a (Ty.a columnTy))):=(header (t i) Phase.idle 0,Tape.tab (l i) (X i))
  have c:b.Computes _ H:=(PolyCan.of_can (startHeader k) k.small).pair (tab (t:=Ty.a columnTy) (h.high.grain _) X data)
  let E:=FreeReads.extend b H
  have z:=newestMoves b (W:=fun _=>0) H
  obtain ⟨j,s⟩:=fillCost (h.transfer E) ok (k.transfer E) (scanNow (t:=Ty.a columnTy) (n:=l) (x:=X) z.snd) z.fst
  exact PolyCan.lift2 c (PolyCan.of_can s (h.span.add (h.span.mul ((k.small.add (.const _ 2)).pow j)))) Can.bind
theorem Stock.weave (h:b.AxisCtx l r) (k:b.FreeWord t)(D:b.PolyWord d)
    (g:∀i,sync (r i) (l i) (d i) (a i) (f i))
    (leaf:(b.scan l).Stock (fun i=>t i.i) (fun i=>r i.i i.j) (fun i=>f i.i i.j)):
    b.Stock t (fun i=>extent (r i) (l i)) (fun i=>Festival.weave (t i) (r i) (l i) (d i) (f i)):=by
  refine ⟨D,⟨PolyCan.of_can h.width h.high.small,h.span⟩,?_⟩
  let E:=FreeReads.scan b d
  have J:((b.scan d).scan (fun i=>l i.i)).PolyReads (b.scan l) fun i=>⟨i.i.i,i.j,i.hj⟩:=by
    have r:=AxisCtx.scanInstant (l:=l) E
    exact ⟨r.1.toPoly _,r.2⟩
  refine fill_local (h.transfer E) (k.transfer E) (fun i=>(g _).atStep i.hj) ?_
  refine leaf.read J (draw (PolyReads.scan ..) (scanIndex D)) ?_
  · intro i;rw [(g _ _ i.hj).2];exact i.i.hj
end
section
open DigitArith ReelKit Ty Spectral SumRing Festival Venue
variable [F:Venue] {m:Bool}{ι:Type u}{b:Bench m ι}{l t n d a:ι→Nat}{r:ι→Axes}
section
section
def sheet4 (r:Axes)(z:Line)(j:Nat):IdxMat:=fun i c=>Hall.allLanes (r j) (z j) (fun b=>idxOne b c) i
theorem chart_change {r:Axes}{l:Nat}(h:Splits r l) {u v:Nat→IdxMat}
    (e:∀j<l,∀i<r j,∀k<r j,u j i k=v j i k) (i k:Nat) (hi:i<extent r l)(hk:k<extent r l):
    axisKron r u l i k=axisKron r v l i k:=by
  induction l generalizing i k with
  | zero=>rfl
  | succ m ih=>
    simp only [axisKron,ih (h.cut m.le_succ) (fun j hj=>e j (Nat.lt_succ_of_lt hj)) _ _
      (h.div_lt hi) (h.div_lt hk),e _ m.lt_succ_self _ (h.mod_lt i) _ (h.mod_lt k)]
end
end
section
open PowBlock
theorem StageRow {j k:ι→Nat} (K:b.PolyWord t)(x:b.PolyWord j)(y:b.PolyWord k):
    b.Computes columnTy fun i=>((k i,Tape.tab (t i) (Phase.unit 1)),blockCell (single (j i))):=by
  have g:b.Computes (Ty.a sc) (fun i=>Tape.tab (t i) (Phase.unit 1)):=Ink.atom K .one
  have h:=tab (t:=w) (WordIn.wc (b:=b) (S:=b.size) 1) (fun i _=>j i) (draw (.scan ..) x).dry
  exact (y.dry.pair g).pair ((x.dry.pair (Can.wc 0)).pair ((Can.wc 0).pair h))
theorem Staged.map {s:ι→Nat→Nat} (K:b.PolyWord t)(pt:∀i,0<t i)(w:b.PolyWord n)
    (u:∀i,2^a i≤n i)(bd:∀i j,j<n i→s i j<n i)
    (z:b.Computes (Ty.a Ty.w) fun i=>Tape.tab (n i) (s i)):
    b.Staged t n (fun _=>1) a (fun i _ x j=>x (s i j)):=by
  let f i:Phase:=⟨s i,fun _=>Phase.unit 1,single⟩
  let Z i:Cell (Ty.a Ty.w):=Tape.tab (n i) (s i)
  let E:=FreeReads.extend b (t:=Ty.a Ty.w) Z
  have u0:=w.transfer E
  have j:=scanIndex u0
  have y:(b.extend _ Z).Computes (Ty.a columnTy) (fun i=>Tape.tab (n i) (header (t i) (f i))):=by
    refine tab (t:=columnTy) u0 (fun i=>header (t i) (f i)) (StageRow (draw (.scan ..) (K.transfer E)) j ⟨Can.pick (ι:=During n) (t:=Ty.w) (n:=fun i=>n i.i) (fun i=>s i.i) Can.first.snd Can.second During.hj,?_⟩)
    exact (u0.small.reindex (During.i (n:=n))).mono fun i=>le_of_lt (bd _ _ i.hj)
  have g:=(Can.id.pair z).pipe y
  refine ⟨fun i=>Festival.tick (f i),⟨.wc 1,w,
    pull (.scan ..) g⟩,
    fun i _ _=>⟨bd _,?_⟩,fun _=>rfl,?_⟩
  · have h:=PowBlock.one (lt_of_lt_of_le (two_pow_pos _) (u i))
    exact ⟨u i,h.total,h.leader,h.place,fun _ _=>Nat.zero_le _,h.size,h.read⟩
  intro i v _ x y xy j hj
  change (f i).touch (t i) v x j=_
  simp only [Phase.touch,f,act_single,Phase.value (pt i),one_mul,xy _ (bd i j hj)]
def extendLow (n:Nat)(x:Phase):Phase:=
  ⟨fun i=>if i<n then x.src i else i,fun i=>if i<n then x.dye i else Phase.unit 1,enlarge n x.rows⟩
theorem extendLow_bound {n u a:Nat}{x:Phase}(h:x.Bound n a)(e:n≤u):(extendLow n x).Bound u a:=by
  refine ⟨fun i hi=>?_,PowBlock.PowBlockCover.enlarge h.cover e⟩
  simp only [extendLow]
  split
  next t=>exact lt_of_lt_of_le (h.index _ t) e
  exact hi
theorem extendLow_go {n t a:Nat}{x:Phase}{i:Nat}(h:x.Bound n a)(p:0<t)(v:F.K)(u:Line):
    (extendLow n x).touch t v u i=if i<n then x.touch t v u i else u i:=by
  by_cases e:i<n
  · simp only [extendLow,Phase.touch,act,enlarge,ite_eq_left e,ite_eq_left (h.cover.leader i e)]
    refine S_congr fun j hj=>?_
    have b:=Phase.read h e hj
    simp only [ite_eq_left b]
  simp only [extendLow,Phase.touch,act,enlarge,ite_eq_right e,single,sample,blockRipple,idxApply,
    blockRippleMat,Pro8.Shear.chi,unit,Nat.pow_zero,Venue.next,Venue.start,one_mul,plus_zero,Phase.value p]
def prolong (n:Nat)(q:Festival):Festival:=⟨q.beats,fun j=>extendLow n (q.atBeat j)⟩
theorem prolong_reach {n t a:Nat}{x:Festival}{d:Nat}(h:sound n a x)(p:0<t)(v:F.K)(u:Line)
    (hd:d≤x.beats)(i:Nat):(prolong n x).reach t v u d i=if i<n then x.reach t v u d i else u i:=by
  induction d generalizing i with
  | zero=>simp only [reach,ite_self]
  | succ k ih=>
    rw [reach,reach,show (prolong n x).atBeat k=extendLow n (x.atBeat k) from rfl,extendLow_go (h k hd) p]
    split
    next e=>exact Phase.congr (h k hd) e fun j hj=>(ih (Nat.le_of_succ_le hd) j).trans (ite_eq_left hj)
    next e=>exact (ih (Nat.le_of_succ_le hd) i).trans (ite_eq_right e)
theorem Staged.pad {u:ι→Nat}{x:ι→F.K→Line→Line}(h:b.Staged t n d a x)(K:b.PolyWord t)(p:∀i,0<t i)
    (G:b.PolyWord u)(e:∀i,n i≤u i):
    b.Staged t u d a (fun i v y j=>if j<n i then x i v y j else y j):=by
  obtain ⟨w,g,q,s,r⟩:=h
  refine ⟨fun i=>prolong (n i) (w i),⟨g.time,G,?_⟩,fun i j hj=>extendLow_bound (q i j hj) (e i),s,?_⟩
  · let D i:=(w i).beats
    let E:=PolyReads.scan b D
    let X (i:During D):=Tape.tab (n i.i) (header (t i.i) ((w i.i).atBeat i.j))
    let C:=(b.scan D).extend (Ty.a columnTy) X
    have T:C.PolyReads (b.scan D) id:=⟨Can.first,Small.self _⟩
    have U:=draw (T.next E) G
    let L:=PolyReads.scan C (fun i=>u i.i)
    let B:=L.next (T.next E)
    refine (Can.id.pair g.row).pipe
      (tab (t:=columnTy) U (fun i=>header (t i.i) (extendLow (n i.i) ((w i.i).atBeat i.j))) ?_)
    have V:=scanIndex U
    have f:=StageRow (draw B K) V V
    refine (branchM (b:=C.scan (fun i=>u i.i)) (t:=columnTy)
      (x:=fun i=>header (t i.i.i) ((w i.i.i).atBeat i.i.j) i.j)
      (y:=fun i=>((i.j,Tape.tab (t i.i.i) (Phase.unit 1)),blockCell (single i.j)))
      (Decides.lt V (draw B g.span)) ?_ (pull (restricted _ _) f)).congr ?_
    · exact Can.pick (ι:={i:During (fun p:During D=>u p.i) // i.j<n i.i.i}) (t:=columnTy) (n:=fun i=>n i.val.i.i)
        (fun i=>header (t i.val.i.i) ((w i.val.i.i).atBeat i.val.i.j)) Can.first.snd Can.second (fun i=>i.2)
    intro i
    by_cases e:i.j<n i.i.i <;>simp only [id,header,extendLow,enlarge,e,ite_false,ite_true]
  intro i v p0 y z g j hj
  refine Eq.trans (prolong_reach (q i) (p i) v y (le_refl _) j) ?_
  simp only
  split
  next a=>exact r i _ p0 _ _ (fun j hj=>g j (lt_of_lt_of_le hj (e _))) j a
  exact g _ hj
end
section
section
open Parcel
def back (n:Nat)(q:Nat→Nat)(j:Nat):=(Tape.sow n n 0 (fun i=>(q i,i))).look j 0
omit F in
theorem back_at {N j:Nat}{q:Nat→Nat}(h:AxisTensor.Port N N q)(k:j<N): back N q (q j)=j:=
  h.read 0 id k
omit F in
theorem back_small {N j:Nat}{q:Nat→Nat}(h:AxisTensor.Port N N q)(k:j<N): back N q j<N:=by
  obtain ⟨u,v,rfl⟩:=h.image k;rw [back_at h v];exact v
theorem backM {q:ι→Nat→Nat}(w:b.PolyWord n)
    (z:b.Computes (Ty.a Ty.w) fun i=>Tape.tab (n i) (q i)):
    b.Computes (Ty.a Ty.w) fun i=>Tape.tab (n i) (back (n i) (q i)):=by
  let Z i:=Tape.tab (n i) (q i)
  let D:=b.extend (Ty.a Ty.w) Z
  have J:=newestMoves b (W:=fun _=>0) (t:=Ty.a Ty.w) Z
  have L:D.FreeWord n:=⟨(J.len w.small).toPoly _,w.small⟩
  have W:=AxisReels.scatterView (t:=Ty.w) (x:=fun _=>id) (C:=q) L L (scanNow J) Can.second
  refine ((Can.id.pair z).pipe (PolyCan.of_can W (w.small.add w.small))).congr fun i=>
    Tape.ext_look (Tape.len_sow ..) 0 fun j hj=>?_
  rw [Tape.len_sow] at hj
  rw [Tape.look_tab,ite_eq_left hj]
  rfl
end
end
section
def multiple (m M:Nat)(z:F.K)(x:Line):Line:=fun j=>
  if j%m<M then freq M z (fun k=>x (j/m*m+k)) (j%m) else x j



open Parcel PlainAxis Dual
variable {B:ι→Nat}
set_option maxHeartbeats 1800000
def grid (B:Nat) (r:Axes)(l:Nat)(z x:Line):Line:=idxApply (extent (Parcel.lanes B r) l) (axisKron (Parcel.lanes B r) (sheet4 r z) l) x
theorem AxisCtx.spread (w:b.FreeWord B) (z:∀i,0<B i) (h:b.AxisCtx l r)(k:Small b.size (fun i=>B i^l i)):
    b.AxisCtx l (fun i=>Parcel.lanes (B i) (r i)):=
  ⟨h.high,fun i j u=>(h.good i j u).via (Nat.le_mul_of_pos_left _ (z i)),
   (k.mul h.span).mono fun _=>le_of_eq (Parcel.lanes_extent ..), (w.transfer (FreeReads.scan b l)).mul h.part⟩
theorem Staged.placeAll (w:b.FreeWord B) (pos:∀i,0<B i) {z:ι→F.K→Line} (h:b.AxisCtx l r) (k:b.FreeWord t)(pt:∀i,0<t i)
    (C:Small b.size (fun i=>B i^l i))(D:b.PolyWord d)
    (leaf:(b.scan l).Staged (fun i=>t i.i) (fun i=>B i.i*r i.i i.j) (fun i=>d i.i) (fun i=>a i.i)
      (fun i v=>Hall.allLanes (r i.i i.j) (z i.i v i.j))):
    b.Staged t (fun i=>extent (Parcel.lanes (B i) (r i)) (l i)) d (fun i=>l i*a i) (fun i v=>grid (B i) (r i) (l i) (z i v)):=by
  obtain ⟨u,s,g,j,e⟩:=leaf
  let f i y:=if p:y<l i then u ⟨i,y,p⟩ else Festival.tick Phase.idle
  have E i y (p:y<l i):f i y=u ⟨i,y,p⟩:=by simp [f,p]
  have Z i:sync (Parcel.lanes (B i) (r i)) (l i) (d i) (a i) (f i):=by
    intro y hy;rw [E i y hy];exact ⟨g _,j _⟩
  have t0:(b.scan l).Stock (fun i=>t i.i) (fun i=>Parcel.lanes (B i.i) (r i.i) i.j) (fun i=>f i.i i.j):=by
    rw [show (fun i:During l=>f i.i i.j)=u by funext i;exact E _ _ i.hj];exact s
  have H:=h.spread w pos C
  refine ⟨_,Stock.weave H k D Z t0,fun i=>(Z i).cover (t i),fun _=>rfl,?_⟩
  intro i v hv x y xy a ha
  refine Eq.trans (columns (pt i) hv.pow_eq_one (H.good i) (Z i) (le_refl _) x ha) ?_
  refine S_congr fun c hc=>?_
  rw [xy c hc];refine congrArg (· * y c) (chart_change (H.good _) ?_ a c ha hc)
  intro p hp w hw q _
  rw [Festival.sheet,E _ _ hp,←show (u ⟨i,p,hp⟩).beats=d i from j _]
  exact e ⟨i,p,hp⟩ v hv (fun b=>idxOne b q) (fun b=>idxOne b q) (fun _ _=>rfl) w hw


def orientSlot (neg:Bool) (n k:Nat):=if neg then negFiberIndex n k else k
omit F in
theorem turned (neg:Bool) {k n:Nat} (h:k<n):orientSlot neg n k<n:=by
  cases neg
  · exact h
  exact negFiberIndex_lt h

def placed (neg:Bool) (j0:Nat) (Q:Axes)(k u j:Nat):=if j%u<extent Q k then
  (groove j0 Q (j/u) k (back (extent Q k) (crtIndex Q k) (orientSlot neg (extent Q k) (j%u)))).2 else j%u*j0^k+j/u
section
omit F
variable {Q:Axes}{k u:Nat} {j0:Nat} (H:CoprimeAxes Q k)
include H
theorem placed_low {q:Nat}(c:Nat)(hq:q<extent Q k)(e:extent Q k≤u):
    placed false j0 Q k u (c*u+crtIndex Q k q)=(groove j0 Q c k q).2:=by
  have A:=crtIndex_reloc H
  have h:=lt_of_lt_of_le (A.bd _ hq) e
  rw [placed,mod_join h,div_join h,ite_eq_left (A.bd _ hq),show orientSlot false (extent Q k) (crtIndex Q k q)=crtIndex Q k q from rfl,back_at A hq]
theorem placed_port (neg:Bool) (z:0<j0) (e:extent Q k≤u):AxisTensor.Port (j0^k*u) (j0^k*u) (placed neg j0 Q k u):=by
  let M:=extent Q k
  let R:=j0^k
  have p:=lt_of_lt_of_le H.good.extent_pos e
  have A:=crtIndex_reloc H
  have a (i:Nat)(hi:i<R*u):i/u<R:=(div_lt_iff_lt_mul p).mpr hi
  have d (i:Nat)(hi:i<R*u):placed neg j0 Q k u i<R*u ∧ (placed neg j0 Q k u i<R*M ↔ i%u<M):=by
    unfold placed
    by_cases h:i%u<M
    · have L:=sit H.good z (i/u) (back_small A (turned neg h))
      rw [lanes_extent] at L
      rw [ite_eq_left h]
      exact ⟨lt_of_lt_of_le L (mul_le_mul_left _ e),⟨fun _=>h,fun _=>L⟩⟩
    rw [ite_eq_right h,Nat.mul_comm R u,Nat.mul_comm R M]
    exact ⟨lt_join (mod_lt _ p) (a _ hi),iff_of_false
      (Nat.not_lt.mpr ((mul_le_mul_right _ (Nat.le_of_not_lt h)).via (le_add_right ..))) h⟩
  refine ⟨fun i h=>(d _ h).1,fun i hi j hj g=>?_⟩
  have t:i%u<M ↔ j%u<M:=by rw [←(d _ hi).2,←(d _ hj).2,g]
  have E:i/u=j/u ∧ i%u=j%u:=by
    unfold placed at g
    by_cases h:i%u<M
    · rw [ite_eq_left h,ite_eq_left (t.mp h)] at g
      obtain ⟨x,b,r⟩:=A.image (turned neg h)
      obtain ⟨y,c,s⟩:=A.image (turned neg (t.mp h))
      rw [←r,←s,back_at A b,back_at A c] at g
      obtain ⟨q,f⟩:=apart H.good z b c (y:=i/u) (v:=j/u) (Prod.rEq
        (by rw [carry,carry,Nat.div_eq_of_lt (a _ hi),Nat.div_eq_of_lt (a _ hj)]) g)
      refine ⟨q,?_⟩
      have eq:orientSlot neg M (i%u)=orientSlot neg M (j%u):=by rw [←r,←s,f]
      have:=t.mp h
      cases neg
      · exact eq
      change negFiberIndex M (i%u)=negFiberIndex M (j%u) at eq
      unfold negFiberIndex at eq;split at eq <;> split at eq <;> omega
    rw [ite_eq_right h,ite_eq_right (mt t.mpr h)] at g
    change i%u*R+i/u=j%u*R+j/u at g
    exact (join_inj (a _ hi) (a _ hj) g).symm
  rw [←Nat.div_add_mod i u,←Nat.div_add_mod j u,E.1,E.2]
end
theorem gridSlotM (neg:Bool) (w0:b.FreeWord B) (z:∀i,0<B i) (h:b.AxisCtx l r)(hc:∀i,CoprimeAxes (r i) (l i))
    (C:b.FreeWord (fun i=>B i^l i))(W:b.FreeWord n)(e:∀i,extent (r i) (l i)≤n i):
    b.Computes (Ty.a Ty.w) fun i=>Tape.tab (B i^l i*n i) (placed neg (B i) (r i) (l i) (n i)):=by
  let M i:=extent (r i) (l i)
  let V i:=B i^l i*n i
  have m:b.PolyWord M:=⟨PolyCan.of_can h.width h.high.small,h.span⟩
  have U:=h.spread w0 z C.small
  let E0:=FreeReads.scan b (fun i=>B i^l i)
  let L i y:=groove (B i) (r i) y (l i)
  let A i y:=Tape.tab (M i) (L i y)
  let I i:=back (M i) (crtIndex (r i) (l i))
  let Z i:Cell (Ty.p (Ty.a (Ty.a (p Ty.w Ty.w))) (Ty.a Ty.w)):=(Tape.tab (B i^l i) (A i),Tape.tab (M i) (I i))
  have f:=arrayM (t:=Ty.a (p Ty.w Ty.w)) (u:=fun i _=>M i) C A
    (grooveM (w0.transfer E0) (fun i=>z i.i) (h.transfer E0) (U.transfer E0) (scanIndex C))
  have G:=PolyCan.of_can f ((C.small.add (C.small.mul h.span)).mono fun i=>by rw [Bill.constant];exact le_refl _)
  have H:=backM m (PolyCan.of_can (h.crt_moves hc) h.span)
  let E:=FreeReads.extend b Z
  let T:=FreeReads.scan (b.extend _ Z) V
  let U0:=T.next E
  have d:=((C.mul W).transfer E).grain b.size
  have x:=scanIndex d
  have j:=x.div ((W.transfer U0).grain _)
  have y:=x.residue ((W.transfer U0).grain _)
  have N:(b.extend _ Z).FreeWord M:=⟨(Can.second.snd.len m.small).toPoly _,m.small⟩
  have m':=(N.transfer T).grain (fun i=>b.size i.i)
  refine (Can.id.pair (G.pair H)).pipe (tab (t:=Ty.w) d _ (branchM (Decides.lt y m') ?_
    (pull (restricted _ _) ((y.mul ((C.transfer U0).grain _)).add j).dry)))
  let P:=restricted ((b.extend _ Z).scan V) (fun i=>i.j%n i.i<M i.i)
  let J:={i:During V // i.j%n i.i<M i.i}
  have rev:((b.extend _ Z).scan V).PolyWord (fun i=>orientSlot neg (M i.i) (i.j%n i.i)):=by
    cases neg
    · exact y
    simp only [orientSlot,ite_true,negFiberIndex]
    exact iteN (Decides.eq y (.wc 0)) (.wc 0) (m'.sub y)
  have a:=Can.pick (ι:=J) (t:=Ty.w) (n:=fun i=>M i.val.i) (fun i=>I i.val.i)
    Can.first.snd.snd (draw P rev).dry (fun i=>turned neg i.2)
  have c:=Can.pick (ι:=J) (t:=Ty.a (p Ty.w Ty.w)) (n:=fun i=>B i.val.i^l i.val.i) (fun i=>A i.val.i)
    Can.first.snd.fst (draw P j).dry
    (fun i=>(div_lt_iff_lt_mul (lt_of_lt_of_le (h.good _).extent_pos (e _))).mpr i.val.hj)
  exact (Can.pick (ι:=J) (t:=p Ty.w Ty.w) (n:=fun i=>M i.val.i) (fun i=>L i.val.i (i.val.j/n i.val.i))
    c a (fun i=>back_small (crtIndex_reloc (hc _)) (turned neg i.2))).snd
theorem Staged.gather (neg:Bool) (w0:b.FreeWord B) (pos:∀i,0<B i) (space:∀i,2^a i≤B i) {z:ι→F.K→F.K} (h:b.AxisCtx l r) (hc:∀i,CoprimeAxes (r i) (l i))
    (k:b.FreeWord t)(pt:∀i,0<t i)(C:b.FreeWord (fun i=>B i^l i))
    (U:b.FreeWord n)(e:∀i,extent (r i) (l i)≤n i)
    (hz:∀i v,PrimRoot v (t i)→PrimRoot (z i v) (extent (r i) (l i)))
    (leaf:b.Staged t (fun i=>extent (Parcel.lanes (B i) (r i)) (l i)) d (fun i=>l i*a i)
      (fun i v=>grid (B i) (r i) (l i)
        (fun j=>axisRoot (z i v) (extent (r i) (l i)) (r i j)))):
    b.Staged t (fun i=>B i^l i*n i) (fun i=>d i+2) (fun i=>l i*a i)
      (fun i v=>multiple (n i) (extent (r i) (l i)) (if neg then (z i v)⁻¹ else z i v)):=by
  let M i:=extent (r i) (l i)
  let R i:=B i^l i
  let V i:=R i*n i
  let f i:=placed false (B i) (r i) (l i) (n i)
  have p i:0<n i:=lt_of_lt_of_le (h.good i).extent_pos (e i)
  have u i:2^(l i*a i)≤V i:=by
    rw [Nat.mul_comm,Nat.pow_mul]
    exact (Nat.pow_le_pow_left (space i) (l i)).via (Nat.le_mul_of_pos_right _ (p i))
  let f' i:=placed neg (B i) (r i) (l i) (n i)
  have g i:=placed_port (hc i) false (pos i) (e i)
  have w:=(C.mul U).grain b.size
  have z0:=gridSlotM false w0 pos h hc C U e
  have x:=Staged.map (k.grain _) pt w u (fun i _ h=>back_small (g i) h) (backM w z0)
  have y:=Staged.map (k.grain _) pt w u (fun i=>(placed_port (hc i) neg (pos i) (e i)).bd)
    (gridSlotM neg w0 pos h hc C U e)
  let A i v j:=axisRoot (z i v) (M i) (r i j)
  have J:=leaf.pad (k.grain _) pt ((C.mul U).grain _)
    (fun i=>by rw [Parcel.lanes_extent];exact mul_le_mul_left _ (e i))
  refine ((x.stack J).stack y).rewrite (fun i=>by omega) ?_
  intro i v hv X j hj
  let Z0:=j/n i
  let b:=j%n i
  have lB:Z0<R i:=(div_lt_iff_lt_mul (p i)).mpr hj
  have lb:b<n i:=mod_lt _ (p i)
  have L:Z0*n i+b=j:=Nat.div_add_mod' ..
  let Y j:=X (back (V i) (f i) j)
  change (if f' i j<extent (Parcel.lanes (B i) (r i)) (l i) then grid (B i) (r i) (l i) (A i v) Y (f' i j) else Y (f' i j))=
    (if b<M i then freq (M i) (if neg then (z i v)⁻¹ else z i v) (fun k=>X (Z0*n i+k)) b else X j)
  by_cases w:b<M i
  · obtain ⟨q,hq,qb⟩:=(crtIndex_reloc (hc i)).image (turned neg w)
    have Q (q:Nat)(d:q<M i):Y (Parcel.groove (B i) (r i) Z0 (l i) q).2=X (Z0*n i+crtIndex (r i) (l i) q):=by
      unfold Y
      rw [←placed_low (j0:=B i) (hc i) Z0 d (e i)]
      exact congrArg X (back_at (g i) (lt_join lB (lt_of_lt_of_le ((crtIndex_reloc (hc i)).bd _ d) (e i))))
    have r:f' i j=(Parcel.groove (B i) (r i) Z0 (l i) q).2:=by
      unfold f' placed
      rw [ite_eq_left w,←qb,back_at (crtIndex_reloc (hc i)) hq]
    rw [r,ite_eq_left (Parcel.sit (h.good i) (pos i) Z0 hq),ite_eq_left w,grid]
    refine (Parcel.skimK (h.good i) (pos i) (A i v) Z0 Y hq).trans ?_
    rw [idxApply_congr _ Q _]
    rw [crt_freq (hc i) (hz i _ hv) (fun k=>X (Z0*n i+k)) q hq,qb]
    cases neg
    · rfl
    simpa only [orientSlot,ite_true,inv_inv] using
      freq_inverse_flip (hz i _ hv).inv (fun k=>X (Z0*n i+k)) b w
  have H:f i j=b*R i+Z0:=ite_eq_right w
  have eq:f' i j=f i j:=(ite_eq_right w).trans H.symm
  rw [eq]
  have s:¬f i j<R i*M i:=by
    rw [H,Nat.mul_comm (R i)]
    exact Nat.not_lt.mpr ((mul_le_mul_right _ (Nat.le_of_not_lt w)).via (le_add_right ..))
  rw [ite_eq_right w,Parcel.lanes_extent,ite_eq_right s]
  unfold Y;rw [back_at (g i) hj]
end
end
section
open DigitArith ReelKit Ty Spectral SumRing Festival Venue PlainAxis Dual
open Lean.Grind Semiring CommSemiring Field
variable [F:Venue] {m:Bool}{ι:Type u}{b:Bench m ι}{l t n d a:ι→Nat}{r:ι→Axes}
section
variable {r z:F.K}{w m0 k:Nat}
theorem twin_read (w:Nat)(r:F.K)(x:Line)(o:Bool)(hk:k<m0):
    rail m0 o (multiple m0 w r x) k=
      if k<w then freq w r (rail m0 o x) k else rail m0 o x k:=by
  have a (j:Nat):multiple m0 w r x (j*m0+k)=
      if k<w then freq w r (fun i=>x (j*m0+i)) k else x (j*m0+k):=by
    simp only [multiple,div_join hk,mod_join hk]
  unfold rail
  cases o
  · simpa only [Bool.false_eq_true,ite_false,Nat.zero_mul,Nat.zero_add] using a 0
  simpa only [ite_true,Nat.one_mul] using a 1
variable [Quarter] [Dual]
def incline (m w:Nat)(r:F.K)(o:Bool)(h x:Line):Line:=
  multiple m w r⁻¹ ((addScaledReel m w (!o) (freq w r h)
    (fun _=>(Nat.cast w:F.K)⁻¹)) (multiple m w r x))
theorem layer [Venue.Char0] (hr:PrimRoot r w)(fit:w≤m0)(o:Bool):
    Layer m0 w o (incline m0 w r o):=by
  intro h x k hk
  let P:=multiple m0 w r x
  let c:=(Nat.cast w:F.K)⁻¹
  let A:=freq w r
  let B:=addScaledReel m0 w (!o) (A h) (fun _=>c)
  let Y:=B P
  have action (i:Nat) (hi:i<m0):=gain_read fit (!o) (A h) (fun _=>c) P hi
  simp only [Bool.not_not] at action
  have E (i:Nat) (hi:i<w) :
      rail m0 o Y i=c*A (rail m0 o x) i ∧
      rail m0 (!o) Y i=c*(A (rail m0 (!o) x) i+A h i*A (rail m0 o x) i) := by
    have l:=lt_of_lt_of_le hi fit
    dsimp only [Y,B]
    rw [(action i l).1,(action i l).2,ite_eq_left hi,ite_eq_left hi]
    unfold P A
    rw [twin_read w r x o l,twin_read w r x (!o) l,ite_eq_left hi,ite_eq_left hi];exact ⟨rfl,rfl⟩
  change rail m0 o (multiple m0 w r⁻¹ Y) k=_ ∧ rail m0 (!o) (multiple m0 w r⁻¹ Y) k=_
  rw [twin_read _ _ _ _ hk,twin_read _ _ _ (!o) hk]
  split
  next e=>
    rw [freq_congr (fun i t=>(E i t).1),freq_congr (fun i t=>(E i t).2),
      freq_const_mul,freq_const_mul,freq_add',left_distrib,
      freq_inv hr _ _ e,freq_inv hr _ _ e,Spectral.cyc_formula hr _ h e]
    exact ⟨rfl,rfl⟩
  next e=>
    dsimp only [Y,B]
    rw [(action k hk).2,(action k hk).1,ite_eq_right e,ite_eq_right e]
    unfold P
    rw [twin_read _ _ _ _ hk,twin_read _ _ _ (!o) hk,ite_eq_right e,ite_eq_right e]
    exact ⟨rfl,rfl⟩
def plank (w m n:Nat)(r z c:F.K)(o:Bool):Line→Line:=sendPlait w r z c m n o
  (incline m w (r^2) o) (incline m w (r^2)⁻¹ o)
def lever (w m n:Nat)(r z:F.K)(x:Line):Line:=
  let a:=plank w m n r z 1 true
  a (plank w m n r⁻¹ z⁻¹ (-(Nat.cast n:F.K)⁻¹) false (a x))
theorem lever_ok [Venue.Char0] {n:Nat}(h:PrimRoot r (w+w))(g:PrimRoot (z^2) n)
    (p:0<n)(fit:n≤w)(e:w≤m0):Pairing m0 n z (lever w m0 n r z):=by
  have b:z≠0:=fun a=>g.ne_zero (ne_of_gt p) (by rw [pow_succ,a,mul_zero])
  have c:=even_prim h
  have q:=even_prim h.inv
  exact drive_pair g (fit.via e)
    (send_adds h fit e (lt_of_lt_of_le p fit) b (layer c e true) (layer c.inv e true))
    (send_adds h.inv fit e (lt_of_lt_of_le p fit) (fun u=>b (inv_eq_zero_iff.mp u))
      (layer q e false) (layer q.inv e false))
end
section
def orbit (T:Line→Line)(x:Line):Nat→Line
  |0=>x
  |u+1=>T (orbit T x u)
def rotator (a n:Nat)(T:Line→Line)(x:Line):Line:=motor a n n (T x)
theorem whirl [Quarter] {s n:Nat} {T:Line→Line} {z:F.K}
    (g:Pairing (s*n) n z T)(x:Line){b j i:Nat}(hb:b<2)(hj:j<s)(hi:i<n):
    orbit (rotator s n T) x s (b*(s*n)+(j*n+i))=
      freq n (z^2) (fun k=>x (b*(s*n)+(j*n+k))) i:=by
  let m:=s*n
  let u:=b*m
  let W:=orbit (rotator s n T) x
  let J j k:=u+(j*n+k)
  have act (y:Line)(j i:Nat)(e:j<s)(f:i<n):
      rotator s n T y (J j i)=unwind m n (T y) (u+(j*n+i+n)%m):=by
    have t:=lt_join hb (lt_join e f);rw [←Nat.mul_assoc 2 s n] at t
    rw [rotator,motor_go _ t]
    simp only [u,m,rowPull,div_join (lt_join e f),mod_join (lt_join e f)]
  have A (d:Nat)(hd:d≤s):∀j<s,∀i<n,
      W d (J j i)=if j+d<s then x (J (j+d) i) else freq n (z^2) (fun k=>x (J (j+d-s) k)) i:=by
    induction d with
    | zero=>intro j e i _;rw [Nat.add_zero,ite_eq_left e];rfl
    | succ d ih=>
      intro j e i f
      have h:=ih (Nat.le_of_succ_le hd)
      change rotator s n T (W d) (J j i)=_
      rw [act _ _ _ e f,show j*n+i+n=(j+1)*n+i by rw [Nat.succ_mul,Nat.add_right_comm]]
      by_cases r:j+1<s
      · have a:=lt_join r f
        rw [Nat.mod_eq_of_lt a,g _ hb a,ite_eq_right (show ¬ (j+1)*n+i<n by rw [Nat.succ_mul];omega),
          h _ r _ f,show j+1+d=j+(d+1) by omega]
      rw [show j+1=s by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (lt_of_lt_of_le f (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt e))),
        g _ hb (lt_of_lt_of_le f (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt e))),ite_eq_left f,
        ite_eq_right (show ¬j+(d+1)<s by omega),show j+(d+1)-s=d by omega]
      refine S_congr fun k hk=>congrArg (_ * ·) ?_
      have K:=h 0 (Nat.zero_lt_of_lt e) k hk
      simp only [Nat.zero_add,Nat.zero_mul,ite_eq_left (show d<s from hd),J] at K
      exact K
  have q:=A s (le_refl _) _ hj _ hi
  rw [ite_eq_right (show ¬ j+s<s by omega),Nat.add_sub_cancel] at q
  exact q
theorem whirl_all [Quarter] {s n:Nat}{T:Line→Line}{z:F.K}(g:Pairing (s*n) n z T)(x:Line)
    {j i:Nat}(hj:j<2*s)(hi:i<n):orbit (rotator s n T) x s (j*n+i)=freq n (z^2) (fun k=>x (j*n+k)) i:=by
  have a:=Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hj)
  have e (k:Nat):j*n+k=j/s*(s*n)+(j%s*n+k):=by
    rw [←Nat.add_assoc,←Nat.mul_assoc,←Nat.add_mul,Nat.div_add_mod']
  simp only [e]
  exact whirl g x ((div_lt_iff_lt_mul a).mpr hj) (mod_lt _ a) hi
end
section
variable {c w:ι→Nat}{z:ι→F.K→F.K}{x y:ι→F.K→Line→Line}
def Copies (b:Bench m ι)(t c n d a:ι→Nat)(X:ι→F.K→Line→Line):Prop:=
  ∃f:ι→F.K→Line→Line,b.Staged t (fun i=>c i*n i) d a f ∧
    ∀i v,PrimRoot v (t i)→∀x y:Line,∀p<c i,(∀j<n i,x (p*n i+j)=y j)→
      ∀j<n i,f i v x (p*n i+j)=X i v y j
theorem Copies.stack (h:b.Copies t c n d a x)(g:b.Copies t c n l a y):
    b.Copies t c n (fun i=>d i+l i) a fun i v r=>y i v (x i v r):=by
  obtain ⟨p,X,u⟩:=h;obtain ⟨q,Y,w⟩:=g
  exact ⟨_,X.stack Y,fun i v e A B k h a=>w _ _ e _ _ _ h (u _ _ e _ _ k h a)⟩
theorem Copies.shift (h:b.Copies t c n d a x)(e:∀i,d i=l i):b.Copies t c n l a x:=funext e ▸ h
theorem Copies.cycle (h:b.Copies t c n d a x)(k:Nat)(p:0<k):
    b.Copies t c n (fun i=>k*d i) a (fun i v X=>orbit (x i v) X k):=by
  induction k with
  | zero=>omega
  | succ k ih=>
    cases k with
    | zero=>exact h.shift fun _=>(Nat.one_mul _).symm
    | succ j=>exact ((ih (by omega)).stack h).shift fun i=>(Nat.succ_mul _ _).symm
theorem Staged.reframe (h:b.Staged t n d a x)(s:∀i,n i=w i):b.Staged t w d a x:=funext s ▸ h
theorem Staged.twins (C:ι→Nat)
    (u:b.Staged t (fun i=>C i*(2*n i)) d a fun i v=>multiple (n i) (w i) (z i v))
    (fit:∀i,w i≤n i):
    b.Copies t C (fun i=>2*n i) d a fun i v=>multiple (n i) (w i) (z i v):=by
  refine ⟨_,u,?_⟩
  intro i v _ x y p _ eq j hj
  have b:j/n i<2:=(div_lt_iff_lt_mul (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hj))).mpr hj
  have D:p*(2*n i)+j=(p*2+j/n i)*n i+j%n i:=by
    rw [Nat.add_mul,Nat.add_assoc,Nat.div_add_mod',Nat.mul_assoc]
  have M:=mod_lt j (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hj))
  simp only [multiple,D,div_join M,mod_join M]
  split
  · refine S_congr fun k h=>congrArg (_ * ·) ?_
    simp only [Nat.add_mul,Nat.add_assoc,Nat.mul_assoc,eq _ (lt_join b (lt_of_lt_of_le h (fit _)))]
  rw [←D,eq _ hj]
open Sheet Notch FourierReel
set_option maxHeartbeats 1200000
def routeCopy (n c : Nat) (f:Nat→Nat) (i:Nat):=if i<c*n then i/n*n+f (i%n) else i
def gang (n c:Nat)(s:Stroke):Stroke:=⟨routeCopy n c s.ix,routeCopy n c s.partner⟩
omit F in
theorem wslot {n c i j:Nat}(f:Nat→Nat)(h:i<c)(e:j<n):
    routeCopy n c f (i*n+j)=i*n+f j:=by simp only [routeCopy,ite_eq_left (lt_join h e),div_join e,mod_join e]
omit F in
theorem gang_safe {n:Nat}{s:Stroke}(h:s.Sound n)(c:Nat):(gang n c s).Sound (c*n):=by
  have b (f:Nat→Nat)(g:∀i<n,f i<n)(i:Nat)(u:i<c*n):routeCopy n c f i<c*n:=by
    have p:=Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt u)
    rw [routeCopy,ite_eq_left u]; exact lt_join ((div_lt_iff_lt_mul p).mpr u) (g _ (mod_lt _ p))
  have off (f:Nat→Nat)(i:Nat)(u:c*n≤i):routeCopy n c f i=i:=ite_eq_right (Nat.not_lt.mpr u)
  refine ⟨b _ h.bdix,b _ h.bdp,?_⟩
  intro i;change routeCopy n c s.partner (routeCopy n c s.partner i)=i
  by_cases t:i<c*n
  · have p:=Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt t)
    rw [←Nat.div_add_mod' i n,wslot _ ((div_lt_iff_lt_mul p).mpr t) (mod_lt i p),
      wslot _ ((div_lt_iff_lt_mul p).mpr t) (h.bdp _ (mod_lt _ p)),h.pair]
  rw [off _ _ (Nat.le_of_not_lt t),off _ _ (Nat.le_of_not_lt t)]
theorem Copies.launch {R:ι→Reel} {A:ι→F.K→Nat→Line} (N:b.PolyWord n)(C:b.PolyWord c)(D:b.PolyWord d)
    (s:∀i,1≤a i)(cap0:∀i,2^a i≤c i*n i)
    (q:∀i k,k<d i→(R i k).Sound (n i))
    (emit:∀{κ:Type u}{z:Bench m κ}{f:κ→ι}{r y:κ→Nat},z.PolyReads b f→
      z.PolyWord r→z.PolyWord y→(∀i,r i<d (f i))→(∀i,y i<n (f i))→
      z.PolyWord (fun i=>(R (f i) (r i)).ix (y i)) ∧ z.PolyWord (fun i=>(R (f i) (r i)).partner (y i)) ∧
      z.Spot (fun i=>t (f i)) true (fun i v=>A (f i) v (r i) (y i))):
    b.Copies t c n d a (fun i v x=>Reel.reach (R i) (A i v) x (d i)):=by
  let V i:=c i*n i
  have p i:0<n i:=Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (cap0 i))
  let L (i:During d):=V i.i
  let E:=PolyReads.scan b d
  let G:=PolyReads.scan (b.scan d) L
  have W:=C.mul N
  have B:=draw E W
  have k:=scanIndex B
  have w:=draw (G.next E) N
  have e:=emit (G.next E) (draw G (scanIndex D)) (k.residue w) (fun i=>i.i.hj) (fun i=>mod_lt _ (p _))
  obtain ⟨X,P,r⟩:=e.2.2.supply
  let Z i j k:=if l:j<d i then if h:k<V i then X ⟨⟨i,j,l⟩,k,h⟩ else fun _=>0 else fun _=>0
  let Y i j:=gang (n i) (c i) (R i j)
  let M i:Festival:=⟨d i,fun j=>⟨(Y i j).ix,Z i j,mates (V i) (Y i j)⟩⟩
  have X0 (i:During L):Z i.i.i i.i.j i.j=X i:=by unfold Z;rw [dite_eq_left i.i.hj,dite_eq_left i.hj]
  have y0 i k h:=gang_safe (q i k h) (c i)
  have safe i:Festival.sound (V i) (a i) (M i):=fun k h=>⟨(y0 i k h).bdix,mates_safe (cap0 i) (s i) (y0 i k h)⟩
  refine ⟨fun i v=>(M i).go (t i) v,⟨M,⟨D,W,?_⟩,safe,fun _=>rfl,?_⟩,?_⟩
  · refine tab (t:=columnTy) B (fun i=>header (t i.i) ((M i.i).atBeat i.j)) ?_
    have g (f:During L→Nat)(A:((b.scan d).scan L).PolyWord f):=
      (((k.div w).mul w).add A).congr (y:=fun i=>if i.j<L i.i then i.j/n i.i.i*n i.i.i+f i else i.j)
        fun i=>(ite_eq_left i.hj).symm
    have y:=mates_paid (s:=fun i:During L=>Y i.i.i i.i.j) (draw G B) k (g _ e.2.1) During.hj
    exact (((g _ e.1).dry.pair P).pair y).congr fun i=>by rw [←X0 i];rfl
  · intro i v _ x y eq
    suffices ∀k≤d i,∀a<V i,(M i).reach (t i) v x k a=(M i).reach (t i) v y k a from this _ (le_refl _)
    intro k;induction k with
    | zero=>exact fun _=>eq
    | succ k ih=>exact fun h _ m=>Phase.congr (safe i k h) m (ih (Nat.le_of_succ_le h))
  intro i v hv x y b hb eq
  suffices ∀k≤d i,∀a<n i,(M i).reach (t i) v x k (b*n i+a)=Reel.reach (R i) (A i v) y k a from this _ (le_refl _)
  intro k;induction k with
  | zero=>exact fun _=>eq
  | succ k ih=>
    intro h a ha
    let Q:=R i k
    let g l:=Phase.val (t i) v (Z i k l)*(M i).reach (t i) v x k ((Y i k).ix l)
    have z (j:Nat)(m:j<n i):g (b*n i+j)=A i v k j*Reel.reach (R i) (A i v) y k (Q.ix j):=by
      let f:During L:=⟨⟨i,k,h⟩,_,lt_join hb m⟩
      have hd:=r f v hv
      simp only [f,mod_join m] at hd
      dsimp only [g,Y,Q,gang]
      rw [show Z i k (b*n i+j)=X f from X0 f,hd,wslot _ hb m,ih (Nat.le_of_succ_le h) _ ((q i k h).bdix _ m)]
    change act (mates (V i) (Y i k)) g (b*n i+a)=Q.send (A i v k) (Reel.reach (R i) (A i v) y k) a
    rw [mate_action (y0 i k h) (lt_join hb ha),Stroke.applyC,Stroke.send,Stroke.applyC]
    have t:(Y i k).partner (b*n i+a)=b*n i+Q.partner a:=wslot _ hb ha
    rw [t,z a ha,z _ ((q i k h).bdp _ ha)]
    simp only [Q,Nat.add_right_inj,Nat.add_lt_add_iff_left]
theorem gate_at {x y:ι→F.K→Line}(k:b.PolyWord t)(p:∀i,0<t i)(s:b.PolyWord l)(n0:b.PolyWord n)
    (o r:Bool)(a:b.Rays t true x)(c:b.Rays t true y)
    {κ:Type u}{q:Bench m κ}{f:κ→ι}{j:κ→Nat}(g:q.PolyReads b f)(u:q.PolyWord j):
    q.PolyWord (fun i=>(harness (l (f i)) (n (f i)) r).partner (j i)) ∧
    q.Spot (fun i=>t (f i)) true fun i v=>dye (l (f i)) (n (f i)) o (x (f i) v) (y (f i) v) (j i):=by
  have m0:=draw g s;have N:=draw g n0
  have v:=Decides.lt u N
  have h:=(Decides.le m0 u).both (Decides.lt u (m0.add N))
  have y1:b.Rays t true (fun i z=>if o then y i z else x i z):=by cases o;exact a;exact c
  have y2:b.Rays t true (fun i z=>if o then x i z else y i z):=by cases o;exact c;exact a
  refine ⟨?_,Spot.ite v (y1 g u) (Spot.ite h (y2 g (u.sub m0))
    (Spot.constant (draw g k) (fun _=>p _) Can.one))⟩
  cases r
  · exact u
  exact iteN v (m0.add u) (iteN h (u.sub m0) u)
theorem Copies.gate {x y:ι→F.K→Line}(k:b.PolyWord t)(p:∀i,0<t i)(S:b.PolyWord l)(N:b.PolyWord n)
    (C:b.PolyWord c)(s:∀i,1≤a i)(u:∀i,2^a i≤c i*(2*l i))(v:∀i,n i≤l i)
    (o r:Bool)(A:b.Rays t true x)(B:b.Rays t true y):
    b.Copies t c (fun i=>2*l i) (fun _=>1) a
      (fun i v=>ReelKit.gate (l i) (n i) o r (x i v) (y i v)):=
  Copies.launch (R:=fun i _=>harness (l i) (n i) r) (A:=fun i v _=>dye (l i) (n i) o (x i v) (y i v))
    ((WordIn.wc 2).mul S) C (.wc 1) s u (fun i _ _=>harness_safe (v i) (le_refl _) r)
    fun g _ j _ _=>⟨j,gate_at k p S N o r A B g j⟩
theorem Copies.motor (q:Nat)(T:b.PolyWord t)(p:∀i,0<t i)(N:b.PolyWord n)
    (C:b.PolyWord c)(s:∀i,1≤a i)(u:∀i,2^a i≤c i*(2*(q*n i))):
    b.Copies t c (fun i=>2*(q*n i)) (fun _=>1) a (fun i _=>PlainAxis.motor q (n i) (n i)):=by
  refine Copies.launch (R:=fun i _=>pulley q (n i) (n i)) (A:=fun i _ _=>exitGain (n i) ∘ rowPull q (n i))
    ((WordIn.wc 2).mul ((WordIn.wc q).mul N)) C (.wc 1) s u
    (fun _ _ _=>by rw [←Nat.mul_assoc];exact motor_sound (le_refl _)) ?_
  intro κ d f r j h _ v _ hj
  have L:=draw h N
  have M:=(WordIn.wc q).mul L
  have Z:=((v.div M).mul M).add (((v.residue M).add L).residue M)
  have W:=Decides.lt Z L
  have A:=iteN W (M.add (iteN (Decides.eq Z (.wc 0)) (.wc 0) (L.sub Z)))
    (iteN ((Decides.le M Z).both (Decides.lt Z (M.add L))) (Z.sub M) Z)
  have B:=Computes.ite W (Computes.cast L).neg Can.one
  exact ⟨A,v,Spot.constant (draw h T) (fun _=>p _) B⟩
variable [Quarter]
omit [Quarter] in
theorem Copies.twoFFT {z:ι→F.K}(K:b.PolyWord t)(p:∀i,0<t i)(N:b.PolyWord n)(R:b.RootData d z)
    (fit:∀i,2^d i≤n i)(g:∀i,PrimRoot (z i) (2^d i)):
    b.Copies t (fun _=>1) (fun i=>2*n i) d (fun _=>1) (fun i _=>multiple (n i) (2^d i) (z i)):=by
  have w i:=lt_of_lt_of_le (two_pow_pos _) (fit i)
  have G:b.Copies t (fun _=>2) n d (fun _=>1) (fun i _=>fft (d i) (z i)):=by
    refine Copies.launch (R:=fun i=>FourierReel.sweep (d i)) (A:=fun i _=>ink (d i) (z i)) N (.wc 2) R.1 (fun _=>le_refl _)
      (fun i=>Nat.le_mul_of_pos_right _ (w i)) (fun i _=>sound_sweep (fit i)) ?_
    intro ν b f u j hf ht hj bound _
    have h2:=R.2.1.small
    have hD:=R.1
    have sm : ∀{v:ν→Nat},(∀i,v i≤d (f i)) → Small b.size (fun i=>2^v i) :=
      fun h=>((h2.reindex f).trans hf.2).mono fun i=>Nat.pow_le_pow_right (Nat.succ_pos 1) (h i)
    have H:=draw hf hD
    have P:=(H.sub (.wc 1)).pow2 (sm fun _=>sub_le ..)
    have W:=(H.sub (ht.add (.wc 1))).pow2 (sm fun _=>sub_le ..)
    have i:=Decides.lt hj P
    have j' := iteN i hj (hj.sub P)
    have r:=(((j'.div W).mul (W.add W)).add (j'.residue W)).add (iteN i (.wc 0) W)
    have x:=iteN (Decides.lt hj (P.add P)) r hj
    have L:b.LineComputes (fun i j=>(z (f i)^2^(d (f i)-(u i+1)))^(j/2^(d (f i)-(u i+1)))):=by
      intro μ q g j p v
      exact ((R.2.2.1.on hf) _ _ _ _ p ((draw p W).mul (v.div (draw p W)))).congr fun _=>powStride ..
    have T:=draw hf K;have e:=fun i=>p (f i)
    have q:=gate_at T e P P false true (Rays.one T e) (Rays.scalars T e L) ⟨Can.id,Small.self _⟩ hj
    exact ⟨x,q⟩
  obtain ⟨f,H,q⟩:=G
  refine Staged.twins (fun _=>1) ((H.rewrite (y:=fun i _=>multiple (n i) (2^d i) (z i)) (fun _=>rfl) ?_).reframe (fun _=>(Nat.one_mul _).symm)) fit
  intro i v e x j hj
  have h:=mod_lt j (w i)
  have z:=q i v e x (fun k=>x (j/n i*n i+k)) _ ((div_lt_iff_lt_mul (w i)).mpr hj) (fun _ _=>rfl) _ h
  rw [Nat.div_add_mod'] at z
  rw [z,multiple];split
  next u=>exact fft_correct (g i) _ u
  next u=>dsimp only [fft,ink];rw [FourierReel.tail (Nat.le_of_not_lt u) _ _ _ _ (le_refl _),Nat.div_add_mod']
variable [Dual] [Venue.Char0] [PhaseLaw]
open Quarter
theorem Copies.addScaled {x y:ι→F.K→Line} (H:b.Alphabet r l t)(hI:b.HasIConst)(s:b.PolyWord d)(k:b.PolyWord n)
    (C:b.PolyWord c)(S:∀i,1≤a i)(B:∀i,2^a i≤c i*(2*d i))(v:∀i,n i≤d i)
    (o:Bool)(f:b.Rays t false x)(fb:b.Rays t false fun i v j=>bar (x i v j))(A:b.Rays t true y):
    b.Copies t c (fun i=>2*d i) (fun _=>4) a fun i v=>addScaledReel (d i) (n i) o (x i v) (y i v):=by
  have j:b.Rays t false (fun _ _ _=>I):=Rays.scalars H.degree H.pos hI
  have q:= (Rays.one H.degree H.pos).add (f.mul fb)
  have w:=(j.mul q).add f
  have g:=w.add (j.mul q)
  have z:=w.mul q
  have u:b.Rays t false (fun _ _ _=>(2:F.K)):=
    Rays.scalars H.degree H.pos ((LineComputes.nat 2).congr fun _ _=>(ofNat_eq_natCast _).symm)
  have p:=((u.mul u).mul (z.mul g)).inv H fun _ _ _ _=>nonz (nonz two_ne_zero two_ne_zero) (shear_factors_ne _).1
  have b2:=((u.mul u).mul (z.mul ((w.add q).mul (w.sub q)))).inv H fun _ _ _ _=>
    nonz (nonz two_ne_zero two_ne_zero) (shear_factors_ne _).2
  have flip {h:ι→F.K→Line}(v:b.Rays t true h):b.Rays t true fun i a j=>side o (h i a j):=by
    cases o;exact v;exact v.neg
  have G {x y:ι→F.K→Line} (r:Bool)(X:b.Rays t true x)(Y:b.Rays t true y):=
    Copies.gate H.degree H.pos s k C S B v o r X Y
  exact (((G true (flip g.restrict) (u.mul z).restrict).stack
    (G true (flip (w.add q).restrict) (flip (w.sub q).restrict))).stack
    (G true (flip q.restrict) (flip w.restrict))).stack
    (G false (A.mul p) (flip (A.mul b2).neg))
end
section
variable [Quarter] [Dual] [Reflect] [PhaseLaw] [Venue.Char0]
variable {c s w L:ι→Nat}{z y:ι→F.K→F.K}{x:ι→F.K→Line}{v:ι→F.K}
structure Hall (b:Bench m ι)(t c s w d a:ι→Nat)(z:ι→F.K→F.K):Prop where
  copies:b.PolyWord c
  span:b.PolyWord s
  size:b.PolyWord w
  pos:∀i,0<w i
  fit:∀i,w i≤s i
  lower:∀i,1≤a i
  upper:∀i,2^a i≤c i*(2*s i)
  direct:b.Copies t c (fun i=>2*s i) d a (fun i v=>multiple (s i) (w i) (z i v))
  inverse:b.Copies t c (fun i=>2*s i) d a (fun i v=>multiple (s i) (w i) (z i v)⁻¹)
namespace Hall
omit [Quarter] [Dual] [Reflect] [Venue.Char0] in
theorem flip (j:b.Hall t c s w d a z):b.Hall t c s w d a (fun i v=>(z i v)⁻¹):=by
  refine ⟨j.copies,j.span,j.size,j.pos,j.fit,j.lower,j.upper,j.inverse,?_⟩
  simpa only [inv_inv] using j.direct
theorem add {x':ι→F.K→Line} (j:b.Hall t c s w d a z)(H:b.Alphabet r l t)(I:b.HasIConst)(Z:b.Tone t z)
    (o:Bool)(X:b.Rays t false x)(Y:b.Rays t false x')(q:b.Computes sc v)(u:∀i,bar (v i)=v i)
    (eq:∀i v,v^t i=1→∀j,bar (x i v j)=x' i v j):
    b.Copies t c (fun i=>2*s i) (fun i=>2*d i+4) a
      (fun i j=>incline (s i) (w i) (z i j) o (amp (v i) (x i j))):=by
  have f:=(X.amp H.degree H.pos q).freq j.size Z.up
  have fb:=(Y.amp H.degree H.pos q).freq j.size Z.down
  have g:=Rays.constant (e:=true) (Spot.constant H.degree H.pos
    ((Computes.cast j.size).inv fun i=>cast_nz.mpr (ne_of_gt (j.pos i))))
  have r:=Copies.addScaled H I j.span j.size j.copies j.lower j.upper j.fit (!o) f
    (fb.reword fun i l h k=>by simp [Spectral.freq,bar_S,amp,Z.mirror i l h,eq i l h,u,ofNat_eq_natCast]) g
  exact ((j.direct.stack r).stack j.inverse).shift fun _=>by omega
set_option maxHeartbeats 1000000 in
theorem stitch (j:b.Hall t c s w d a (fun i v=>z i v^2))(H:b.Alphabet r l t)(I:b.HasIConst)
    (N:b.PolyWord n)(fit:∀i,n i≤w i)(Z:b.Tone t z)(Y:b.Tone t y)
    (q:b.Computes sc v)(u:∀i,bar (v i)=v i)(o:Bool):
    b.Copies t c (fun i=>2*s i) (fun i=>6*d i+16) a
      (fun i h=>plank (w i) (s i) (n i) (z i h) (y i h) (v i) o):=by
  have P:=Z.pow (.wc 2)
  have mark0:=Tone.marker H.degree H.pos N
  have e i v (h:v^t i=1) k:bar (heel (n i) (y i v) k)=heel (n i) ((y i v)⁻¹) k:=by
    unfold heel;split <;> simp [Spectral.chirp,Y.mirror i v h]
  have A:=j.add H I P o (Y.heel N) (Y.flip.heel N) q u e
  have B:=j.add H I P o (Z.seam Y j.size N) (Z.flip.seam Y.flip j.size N) q u
    fun i v h k=>by simp [seam,wing,sub_eq_add_neg,Z.mirror i v h,e i v h]
  have C:=j.flip.add H I P.flip o (Y.wing j.size N) (Y.flip.wing j.size N) q u fun i v h k=>e i v h _
  have gate {n0:ι→Nat}{p q:ι→F.K→Line}(M:b.PolyWord n0)(v:∀i,n0 i≤s i)
      (f:b.Rays t true p)(g:b.Rays t true q):=
    Copies.gate H.degree H.pos j.span M j.copies j.lower j.upper v o false f g
  have m:=(Rays.powers Z.down).restrict
  have h:=(Rays.powers Z.up).restrict
  have g:=gate j.size j.fit m (mark0.mul m)
  have e:=gate j.size j.fit (mark0.mul h) h
  have f i:=(fit i).via (j.fit i)
  have X:=(Rays.chirp Y.up).restrict
  have U:=(Rays.chirp Y.down).restrict
  exact (((gate N f X U).stack ((((A.stack g).stack B).stack e).stack C)).stack
    (gate N f U.neg X.neg)).shift fun _=>by omega
set_option maxHeartbeats 1600000 in
theorem plates (q:Nat)(hq:0<q) (j:b.Hall t c (fun i=>q*n i) w d a (fun i v=>z i v^2))
    (H:b.Alphabet r l t)(I:b.HasIConst)
    (N:b.PolyWord n)(p:∀i,0<n i)(fit:∀i,n i≤w i)(Z:b.Tone t z)(Y:b.Tone t y)
    (hz:∀i v,PrimRoot v (t i)→PrimRoot (z i v) (w i+w i))
    (hy:∀i v,PrimRoot v (t i)→PrimRoot (y i v^2) (n i)):
    b.Staged t (fun i=>c i*(2*(q*n i))) (fun i=>q*(18*d i+49)) a
      (fun i v=>allLanes (n i) (y i v^2)):=by
  have f:b.Hall t c (fun i=>q*n i) w d a (fun i v=>(z i v)⁻¹^2):=by
    simp only [invPower];exact j.flip
  have C:=PolyCan.neg ((Computes.cast N).inv fun i=>cast_nz.mpr (ne_of_gt (p i)))
  have A:=j.stitch H I N fit Z Y (v:=fun _=>1) Can.one (fun _=>bar_one) true
  have B:=f.stitch H I N fit Z.flip Y.flip C (fun _=>by simp) false
  have m:=Copies.motor q H.degree H.pos N j.copies j.lower j.upper
  let T i v:=lever (w i) (q*n i) (n i) (z i v) (y i v)
  have u:b.Copies t c (fun i=>2*(q*n i)) (fun i=>q*(18*d i+49)) a
      (fun i v x=>orbit (rotator q (n i) (T i v)) x q):=
    ((((A.stack B).stack A).stack m).cycle q hq).shift fun _=>congrArg (q*·) (by omega)
  obtain ⟨g,b0,o⟩:=u
  refine b0.rewrite (fun _=>rfl) ?_
  intro i v hv X k hk
  have h:=lever_ok (hz i _ hv) (hy i _ hv) (p i) (fit i) (j.fit i)
  let f:=k/n i
  let b:=k%n i
  have L:f<c i*(2*q):=(div_lt_iff_lt_mul (p i)).mpr (by rw [Nat.mul_assoc,Nat.mul_assoc];exact hk)
  have r:f/(2*q)<c i:=(div_lt_iff_lt_mul (mul_pos (by decide:0<2) hq)).mpr L
  have s:=mod_lt f (mul_pos (by decide:0<2) hq)
  have t0:=mod_lt k (p i)
  have J (d:Nat):f*n i+d=f/(2*q)*(2*(q*n i))+(f%(2*q)*n i+d):=by
    rw [←Nat.mul_assoc 2,←Nat.add_assoc,←Nat.mul_assoc,←Nat.add_mul,Nat.div_add_mod']
  have eq:=o i _ hv X (fun j=>X (f/(2*q)*(2*(q*n i))+j)) _ r (fun _ _=>rfl)
  have w0:=lt_join s t0
  rw [Nat.mul_assoc] at w0
  have Z0:=eq _ w0
  dsimp only [T] at Z0
  rw [whirl_all h _ s t0,←J,Nat.div_add_mod'] at Z0
  exact Z0.trans (congrArg (fun f=>freq (n i) (y i v^2) f b) (funext fun k=>congrArg X (J k).symm))
end Hall
end
end
section
open Notch Sheet Ty Spectral ReelKit Dual PlainAxis SumRing Venue
open Nat (le_refl two_pow_pos)
variable [F:Venue] [Quarter] [Dual] [Reflect] [PhaseLaw] [Venue.Char0]
  {m:Bool} {ι:Type u} {b:Bench m ι} {l t n d s:ι→Nat}{r:ι→Axes}{z:ι→F.K→F.K}
  {root:ι→F.K}
set_option maxHeartbeats 900000 in
theorem Script.plate (H:b.Alphabet r l t)(I:b.HasIConst)(N:b.PolyWord n)(L:b.PolyWord s)
    (R:b.RootData (fun i=>d i-1) root)(U:b.Tone t fun i _=>root i)(Z:b.Tone t z)
    (p:∀i,0<n i)(j:∀i,0<d i)(e:∀i,d i≤s i)
    (good:∀i v,PrimRoot v (t i)→BatchAxisData (n i) (n i) (d i) (root i) (z i v)):
    b.Staged t (fun i=>4*n i) (fun i=>groupDepth (s i)) (fun _=>1) (fun i v=>Hall.allLanes (n i) (z i v^2)):=by
  let w i:=2^(d i-1)
  have D i:=good i _ (knot_primitive _ (H.pos i))
  have E i:2^d i=w i+w i:=by
    unfold w;rw [←mul_two,←Nat.pow_succ,show (d i-1).succ=d i by have:=j i;omega]
  have g i:PrimRoot (root i) (w i+w i):=E i ▸ (D i).root
  have h i:=even_prim (g i)
  have l i:n i≤w i:=by have a:=(D i).lower;rw [E i] at a;omega
  have f i:w i≤2*n i:=by have a:=(D i).upper;rw [E i] at a;omega
  have T:=(WordIn.wc 2).mul N
  have W:b.Hall t (fun _=>1) (fun i=>2*n i) w (fun i=>d i-1) (fun _=>1) (fun i _=>root i^2):=
    ⟨.wc 1,T,R.2.1,fun _=>two_pow_pos _,f,fun _=>le_refl _,fun i=>by have:=p i;omega,
      Copies.twoFFT H.degree H.pos T R.double f h,
      Copies.twoFFT H.degree H.pos T R.double.flip f fun i=>(h i).inv⟩
  have A:=(W.plates 2 (by decide) H I N p l U Z (fun i _ _=>g i)
    (fun i v h=>(good i v h).chirp_root)).reframe (w:=fun i=>4*n i) fun _=>by omega
  let gap i:=groupDepth (s i)-2*(18*(d i-1)+49)
  have m:b.PolyWord gap:=((WordIn.wc 2).mul (((WordIn.wc 18).mul L).add (.wc 31))).sub
    ((WordIn.wc 2).mul (((WordIn.wc 18).mul R.1).add (.wc 49)))
  have y:b.Copies t (fun _=>1) (fun i=>4*n i) gap (fun _=>1)
      (fun i _ x=>Reel.reach (fun _=>⟨id,id⟩) (fun _ _=>1) x (gap i)):=
    Copies.launch ((WordIn.wc 4).mul N) (.wc 1) m (fun _=>le_refl _) (fun i=>by have:=p i;omega)
      (fun _ _ _=>⟨fun _ e=>e,fun _ e=>e,fun _=>rfl⟩)
      fun E _ j _ _=>⟨j,j,Spot.constant (draw E H.degree) (fun _=>H.pos _) Can.one⟩
  obtain ⟨g,Y,a⟩:=y
  refine (A.stack (Y.reframe fun _=>Nat.one_mul _)).rewrite (fun i=>?_) ?_
  · unfold gap groupDepth;have:=j i;have:=e i;omega
  intro i v hv X k hk
  let x:=Hall.allLanes (n i) (z i v^2) X
  simpa only [Nat.zero_mul,Nat.zero_add,Reel.fixed] using
    a i v hv x x 0 (by decide:0<1) (fun _ _=>by rw [Nat.zero_mul,Nat.zero_add]) k hk

end
end
end OAI.PowerSaving.RAM.Bench
end


section
open Pro9.B10.Sparse (hold holdSum)
open Nat (add_le_add div_le_self div_lt_iff_lt_mul le_add_left le_add_right le_of_eq le_of_lt
  le_of_lt_succ le_refl le_trans lt_of_le_of_lt lt_of_lt_of_le mod_lt mul_le_mul_left
  mul_le_mul_right mul_pos mul_two ne_of_gt pow_le_pow_left sub_add_cancel sub_le two_pow_pos)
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
theorem coprime_mix {x y:F.K}{r s:Nat}(f:PrimRoot x r)(g:PrimRoot y s)(h:r.R118Apart s):
    PrimRoot (x*y) (r*s):=by
  intro j
  rw [mul_pow]
  constructor
  · intro e
    have cut {u v:F.K}{a b:Nat}(p:PrimRoot u a)(q:PrimRoot v b)(c:a.R118Apart b)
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
abbrev orders (n:Nat):=extent (radix n) (depth n)
abbrev oddRadix (n:Nat):=(largeOddPart n).q
abbrev od (n:Nat):=(largeOddPart n).l
end
section
theorem computePowers {z:ι→F.K}(h:b.Computes sc z):b.LineComputes (fun i j=>z i^j):=by
  intro ν q f j e u
  exact polySweep (t:=sc) u (fun i k=>z (f i)^k)
    (Can.one.congr fun _=>(pow_zero _).symm)
    (fun g _ y=>((y.toPoly _).mul (pull (g.next e) h)).congr fun _=>(pow_succ ..).symm)
variable [Quarter] [PhaseLaw]
def wheel (d:Nat):F.K:=knot (2^d)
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
  obtain ⟨d,g0⟩:=join_inj (sit h.isles h.jobs y hj) (sit h.isles h.jobs u hv) e
  obtain ⟨p,a⟩:=join_inj (h.tap_bound _ _) (h.tap_bound _ _) d
  obtain ⟨b,c⟩:=h.safe.isolate (mod_lt _ h.safe.labels.extent_pos)
    (mod_lt _ h.safe.labels.extent_pos) hk a
  refine ⟨c,apart h.isles h.jobs hj hv (Prod.rEq ?_ g0)⟩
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
    (rd:(b.scan n).Now (c cl) fun j=>x j.i j.j)(spin:b.Now sc fun i=>Pro9.B10.Sparse.wheel (t i)):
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
  refine hold ((h.width.pair pV.axis.width).weaken (fee.trans (Dom.of_le hl))) ?_
  intro q Q tu
  have wb:q.FreeWord B:=⟨tu.fst.toPoly _,h.span.trans Q.covers⟩
  have wa:q.FreeWord A:=⟨tu.snd.toPoly _,pV.axis.span.trans Q.covers⟩
  have ws:q.FreeWord s:=((len.transfer Q).div wb).congr fun i=>by rw [dim];exact Nat.mul_div_cancel _ (hp i)

  have wk:q.FreeWord K:=((((ws.sub (.wc 1)).div (wa.div wb)).div (wf.transfer Q)).add (.wc 1)).congr fun i=>by
    dsimp only [A,B,K,packets,id_eq];rw [lanes_extent,Nat.mul_div_cancel _ (hp i)]
  have we:q.FreeWord E:=wk.mul (pV.side.transfer Q)
  let P i y:=groove (J i) (r i) y (l i)
  have Y:=(FreeReads.scan q s).next Q
  have make:=arrayM (t:=Ty.a (p w w)) (u:=fun i _=>B i) ws
    (fun i y=>Tape.tab (B i) (P i y)) (grooveM (wj.transfer Y) (fun _=>(H _).jobs) (h.transfer Y) (pV.axis.transfer Y) (scanIndex ws))
  refine hold (make.weaken ⟨2,fun i=>?_⟩) ?_
  · dsimp only;rw [Bill.constant];have d:=dim i
    have u:s i≤n i:=by rw [d];exact Nat.le_mul_of_pos_right _ (hp i)
    change n i=s i*B i at d
    unfold invoice;omega
  intro C G tiles
  have R:=G.next Q
  have lookup {κ:Type u} {D:Bench m κ} {f:κ→ι} (g:D.FreeReads C f)
      {y j:κ→Nat} (v:D.FreeWord y) (w:D.FreeWord j)
      (hy:∀e,y e<s (f e)) (hj:∀e,j e<B (f e)):
      D.Now (p Ty.w Ty.w) fun e=>P (f e) (y e) (j e):=by
    have t:=Can.pick (t:=Ty.a (p Ty.w Ty.w)) (n:=fun e=>s (f e))
      (fun e a=>Tape.tab (B (f e)) (P (f e) a)) (tiles.transfer g)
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
  refine hold write' ?_
  intro D U rows
  have Y:=U.next G
  have V:=Y.next Q
  have op:=pV.transfer V
  have input:D.Access cl E A F:=by
    intro κ b f e j R ew jw _ _
    exact (rows.transfer R).look ((ew.mul (wa.transfer (R.next Y))).add jw).toMoves

  let Fes i:=Festival.weave (t i) (lanes (J i) (r i)) (l i) (d i) (u i)
  have pass:=op.program (N:=n) (P:=K) room (wa.transfer Y) (wk.transfer Y) input (hE.transfer V) (spin.transfer V)
  have safe i:sound (A i) (l i*a i) (Fes i):=(pV.sound i).cover _
  refine hold (pass.weaken ⟨8,fun i=>?_⟩) ?_
  · change programFee (n i) (A i) (t i) (K i) rate (Fes i)+1≤8*(W i+1)
    refine le_trans (Nat.add_le_add_right (programFee_le (p:=(Fes i)) (H i).width (safe i) mono) _) ?_
    let k:=10+Pro9.B10.Sparse.height (t i)+rate (l i*a i)
    have j:=Nat.le_mul_of_pos_right (n i) (show 0<k by unfold k;omega)
    have b0:0<n i:=by rw [dim];exact mul_pos (hs _) (hp _)
    have bd:K i*t i*A i*k≤6*(n i*k):=by rw [←Nat.mul_assoc 6];exact mul_le_mul_right _ (bound _)
    have o:=mul_le_mul_left (d i) (show 1+(n i+K i*t i*A i*k)≤8*(n i*k) by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (d i) 8] at o
    change d i+d i*(n i+K i*t i*A i*k)+1≤8*(n i+n i*2^g i+d i*(n i*k)+1)
    omega
  intro D' R' state
  have out:D'.Access cl E A (fun i=>(Fes i).play (t i) (F i) (d i)):=stage_read (b:=D') (cl:=cl) (E:=E) (x:=F) (d:=d) (t:=t) (pV:=Fes) safe (pV.length.transfer (R'.next V)) (fun _=>le_refl _)
    (input.transfer R') state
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
def lead (n:Nat):=od n/2
def tail (n:Nat):=od n-lead n
def Open (n:Nat):Prop:=100≤axisBudget n
theorem min_orders {n:Nat} (p:0<n):2*n≤orders n:=
  (largeAxes_logSpec _ p).lower.via (le_of_eq (largeAxes_logSpec _ p).square.agrees)
theorem air_base {n:Nat} (o:Open n):100≤axisBudget n:=o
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
end
end Parcel
end
section
namespace Parcel

section
omit F
theorem cube {u v:Nat}(h:u^3≤v^3):u≤v:=
  Nat.le_of_not_gt fun e=>Nat.not_lt_of_ge h (Nat.pow_lt_pow_left e (by decide))
structure Cargo where
  J:Nat
  t:Nat
  d:Nat
  a:Nat
  g:Nat
  q:Axes

namespace Cargo
def fare (u:Cargo) (rate:Nat→Nat)(n:Nat):=
  let N:=orders n
  (N+groupDepth (reduced (batchOrder n))*(N*rate 1))+
    invoice rate N u.t u.g u.d (tail n*u.a)
structure Fits (u:Cargo)(n:Nat):Prop where
  jobs:0<u.J
  order:u.t=extent u.q u.g
  safe:Safe u.q u.g
  half:u.t≤2*count u.q u.g
  small:u.t≤(axisBudget n+2)^4
  room:∀{l:Nat}{r:Axes},l≤tail n → (∀j<l,r j≤4*axisBudget n) →
    (u.t*extent (lanes u.J r) l)^3≤orders n^2

theorem Fits.pos {u:Cargo} {n:Nat} (h:Fits u n):0<u.t:=by
  rw [h.order];exact h.safe.split.good.extent_pos

theorem Fits.space {u:Cargo}{n l s:Nat}{r:Axes}(g:Fits u n) (p:0<n)(hl:l≤tail n)
    (h:∀i<l,r i≤4*axisBudget n)(e:orders n=s*extent r l) (c:Splits r l):
    Plan u.J u.t s r u.q l u.g:=by
  have w:=le_trans (g.room hl h) (Nat.pow_le_pow_right (show 0<orders n by
    exact (largeAxes_logSpec _ p).square.isles.good.extent_pos) (by decide:2≤3))
  have d:=cube w
  rw [lanes_extent,e,←Nat.mul_assoc] at d
  have s0:0<s:=Nat.pos_of_mul_pos_right (show 0<s*extent r l by
    rw [←e];exact (largeAxes_logSpec _ p).square.isles.good.extent_pos)
  exact ⟨g.jobs,s0,g.order,g.safe,c,g.half,
    (Nat.le_of_mul_le_mul_right d c.extent_pos).via (Nat.le_mul_of_pos_left _ (by decide))⟩

theorem margin {A:ι→Nat}{P:ι→Cargo}(p:∀i,0<n i) (f:∀i,Fits (P i) (n i))
    (e:∀i,((P i).t*A i)^3≤orders (n i)^2):
    Margin (fun i=>orders (n i)) A (fun i=>(P i).t):=by
  intro j
  let C:=3^(3*j)*((4*(3*j)+2)^(4*(3*j))*2)
  refine ⟨C+1,fun i=>?_⟩
  let N:=orders (n i)
  let L:=axisBudget (n i)
  have pos:0<N:=(largeAxes_logSpec _ (p i)).square.isles.good.extent_pos
  have x:A i^3≤N^2:=(pow_le_pow_left (Nat.le_mul_of_pos_left _ (f i).pos) 3).via (e i)
  have B:((P i).t+2)^(j*3)≤C*N:=by
    rw [Nat.mul_comm j 3]
    have h:(P i).t+2≤3*(L+2)^4:=by
      have a:(P i).t≤(L+2)^4:=(f i).small
      have v:=Nat.le_self_pow (by decide:4≠0) (L+2)
      omega
    refine (pow_le_pow_left h _).via ?_
    rw [Nat.mul_pow,←Nat.pow_mul,show C*N=3^(3*j)*((4*(3*j)+2)^(4*(3*j))*(2*N)) by unfold C;ac0]
    exact mul_le_mul_left _ ((Pro8.SpinBlock.poly_bound _ _).via (mul_le_mul_left _
      ((axisBudget_pow _ (p i)).via (by have a:2*n i≤N:=min_orders (p i);omega))))
  have z:A i*((P i).t+2)^j≤C*N:=by
    apply cube
    rw [Nat.mul_pow,←Nat.pow_mul]
    refine (Nat.mul_le_mul x B).via ?_
    rw [Nat.mul_pow,Nat.pow_succ N 2,Nat.mul_left_comm (N^2)]
    exact mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
  change A i*((P i).t+2)^j+1≤(C+1)*(N+1)
  rw [Nat.succ_mul,Nat.mul_succ]
  omega
end Cargo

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
theorem steady {n:Nat}(_p:0<n)(v:1024≤(axisBudget n).log2):Open n:=by
  have:=Nat.log2_le_self (axisBudget n)
  unfold Open
  omega
theorem admitted:Tail Open:=by
  refine ((far 1).and ((log_growth.next log_growth) (1024))).mono fun n h=>steady h.1 ?_
  exact h.2.via (lmono ((lmono (show n≤2*n by omega)).via (le_add_right ..)))
end
section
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
    have HD:=powByBits_moves ((HG.budgetFree.mul (.wc 2))) (ratio.mul ratio) (hw.transfer G) fun i=>by
      have spec:=largeAxes_logSpec _ (h.pos i.i)
      have a:=spec.upper
      have f:=(mul_le_mul_left ((M i.i).vol/(M i.i).q i.j)
        (spec.square.isles.good i.j i.hj)).via (Nat.div_mul_le_self ..)
      have c:=axisBudget_above (n i.i)
      rw [h.budget_eq] at c
      rw [Nat.pow_mul,←Nat.pow_two]
      dsimp only [M,id_eq] at f ⊢
      exact Nat.pow_lt_pow_left (by omega) (by decide)
    exact PolyCan.lift2 u (tabPoly ((hl.transfer J).grain S) H.countS
      (fun i=>batchChirps (n i) false) (t:=sc) (PolyCan.of_can HD ((Small.self _).mul (.const _ 2)))) Can.bind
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

open Pro9.B10.Sparse (hold)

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

structure FourierKernel (method : FourierMethod) (m : Bool) : Prop where
  cutoffWord : ∀ {ι : Type U} {b : Bench m ι} {S n}, b.LenCtx S n →
    (b.WordIn S fun i => if method.large (n i) then 0 else 1) ∧ Small S (fun i=>2^method.order (n i))
  prepare : ∀ {ι:Type U} {b:Bench m ι} {S n}, b.LenCtx S n →
    (∀ i,method.large (n i)) → b.Now sc (fun i=>knot (method.modulus (n i))) →
    ∀{t:Ty}{x:ι→Cell t},
      (∀ {κ:Type U} {q:Bench m κ} {f:κ→ι},q.FreeReads b f →
        q.ChirpCtx method (fun i=>n (f i)) (fun i=>S (f i)) (fun i=>method.volume (n (f i))) →
        q.MethodMoves method (fun i=>n (f i)) t (fun i=>x (f i))) →
      (∀ {κ:Type U} {q:Bench m κ} {f:κ→ι},q.FreeReads b f →
        q.Now sc (fun i=>knot (n (f i))) → ∀C:Nat,(∀i,n (f i)≤C) →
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
  · rw [S_antidiag]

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
    refine K.prepare D port (hz.transfer R) (fun g c=>large (g.next R) c) ?_
    intro κ q f E root C lim
    have a:=E.next R
    exact MethodMoves.of_dry (D.transfer E) (PolyCan.weaken (small a (h.transfer a) root)
      (Small.self _) ((Small.const _ C).mono lim))
  · have Fn:=(FreeReads.along B (Subtype.val (p:=fun i=>f i≠0))).next E0
    have hp : ∀ i:{i//f i≠0}, ¬method.large (n i.val) := fun i g=>i.property (ite_eq_left g)
    have u:=small Fn (h.transfer Fn) ((hz.transfer Fn).congr fun i=>by
      simp only [id,Plan.modulus,ite_eq_right (hp i)])
    let A:=FreeReads.along B (Subtype.val (p:=fun i=>f i≠0))
    exact MethodMoves.of_dry (method:=method) (H.transfer A) (PolyCan.weaken u (Small.self _)
      ((cap.reindex (Subtype.val (p:=fun i=>f i≠0))).mono fun i=>le_of_lt (Nat.lt_of_not_ge (hp i))))

theorem FourierKernel.paired [Venue.Char0] (K:FourierKernel.{0} method true) :
    method.Task true convLen convLen (p w (p sc (p (a (c .left)) (a (c .right))))) .both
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
  refine K.dispatch hN gN ht.snd.fst ?_ ?_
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

theorem FourierKernel.deliver [Venue.Char0] (K:FourierKernel.{0} method false) :
    method.Task false id id (p w (p sc (a (c .left)))) .left
      (fun n (x:Line)=>(n,knot (method.modulus n),Tape.tab n x)) (fun n x=>freq n (signedRoot false n) x) := by
  let A:=p w (p sc (a (c .left)))
  let B:Bench false (Sizes×Line):=⟨fun i=>i.1.val,A,fun i=>
    (i.1.val,knot (method.modulus i.1.val),Tape.tab i.1.val i.2)⟩
  have ht:B.Now A B.env:=Can.id
  have hN:B.FreeWord (fun i=>i.1.val):=⟨ht.fst.toPoly _,Small.self _⟩
  refine K.dispatch hN (fun i=>i.1.property) ht.snd.fst ?_ ?_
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
open AxisTensor DigitArith ReelKit Ty Spectral SumRing Festival Venue PlainAxis Dual
open Modulus Notch
open Lean.Grind Semiring CommSemiring Field
noncomputable section
universe u
variable [F:Venue] {m:Bool}{ι:Type u}{b:Bench m ι}{l t n d a:ι→Nat}{r:ι→Axes}
section
namespace Parcel

variable [Quarter] [PhaseLaw]
def key (n:Nat):Line:=fun j=>axisRoot (signedRoot false (largeModulusAxes n).vol) (orders n) (radix n j)
end Parcel
end
section
namespace Parcel

def back (n:Nat):=shiftedAxes (radix n) (od n)
variable {f:ι→Nat→Festival}
variable [Quarter] [PhaseLaw]
def Cargo.Master (u:Cargo)(n:Nat)(f:Nat→Festival):Prop:=
  Steer u.J u.t u.d u.a (radix n) (od n) f (key n)

def Cargo.rolls (u:Cargo)(n:Nat)(f:Nat→Festival):Cell (Ty.a rollTy):=
  Tape.tab (od n) fun j=>roll u.t (u.J*radix n j) (f j)

omit F [Quarter] [PhaseLaw] in
def Gate (P:Nat→Cargo) (n:ι→Nat):Prop:=
  (∀i,Open (n i)) ∧ (∀i,(P (n i)).Fits (n i))

structure Load (b:Bench m ι)(n:ι→Nat)(f:ι→Nat→Festival)(P:ι→Cargo):Prop where
  ready:∀i,(P i).Master (n i) (f i)
  fleet:b.Now (Ty.a rollTy) (fun i=>(P i).rolls (n i) (f i))
  wheels:b.Now sc fun i=>Pro9.B10.Sparse.wheel (P i).t
  jobs:b.FreeWord fun i=>(P i).J
  time:b.FreeWord fun i=>(P i).d
  degree:b.FreeWord fun i=>(P i).t
  chips:b.FreeWord (fun i=>Notch.count (P i).q (P i).g)
  mask:b.FreeWord (fun i=>2^(P i).g)
  symbols:b.Now (Ty.a (Ty.a (p w sc))) fun i=>taps (P i).t (P i).q (P i).g

open Pro9.B10.Sparse (vec)
open Pro9.B10.Sparse.Dyad (clockTy clock heat plane plane_read clock_paid)



def bits (n:Nat):=((2*n-1)/(largeOddPart n).vol).log2
def width (n:Nat):=2^(bits n+1)
def lastRoot (n:Nat):=key n (od n)
omit F [Quarter] [PhaseLaw] in
theorem last_axis {n:Nat} (p:0<n):radix n (od n)=width n:=by
  simp only [radix,largeModulusAxes,PrimeList.pushQ,od,ite_eq_left p]
  rfl
theorem last_prim {n:Nat} (p:0<n):PrimRoot (lastRoot n) (width n):=by
  have h:=largeAxes_logSpec n p
  rw [←last_axis p]
  unfold lastRoot key orders
  rw [h.square.agrees]
  exact axisRoot_primitive h.square.isles
    (primitive_pr _ h.square.isles.good.extent_pos false) _ (Nat.lt_succ_self _)

structure Vessel (P:Nat→Cargo) (b:Bench m ι)(n:ι→Nat)(f:ι→Nat→Festival):Prop where
  positive:∀i,0<n i
  access:Gate P n
  axis:b.AxisCtx (fun i=>depth (n i)) (fun i=>radix (n i))
  length:b.FreeWord fun i=>orders (n i)
  stern:b.Now clockTy fun i=>clock (bits (n i)) (lastRoot (n i))
  loaded:Load b n f (P∘n)
variable {P:Nat→Cargo}
namespace Vessel
variable (h:Vessel P b n f)
include h
theorem transfer {κ:Type u}{q:Bench m κ}{v:κ→ι}(e:q.FreeReads b v):
    Vessel P q (fun i=>n (v i)) (fun i=>f (v i)):=
  let a:=h.loaded
  ⟨fun _=>h.positive _,⟨fun _=>h.access.1 _,fun _=>h.access.2 _⟩,
    h.axis.transfer e,h.length.transfer e,h.stern.transfer e,
    fun _=>a.ready _,a.fleet.transfer e,a.wheels.transfer e,
    a.jobs.transfer e,a.time.transfer e,a.degree.transfer e,a.chips.transfer e,a.mask.transfer e,a.symbols.transfer e⟩
theorem count:b.FreeWord fun i=>od (n i):=(h.axis.high.sub (.wc 1)).congr fun _=>rfl
end Vessel
end Parcel
end
section
namespace Parcel
open Pro9.B10.Sparse (vec)
open Pro9.B10.Sparse.Dyad (clockTy clock heat plane plane_read clock_paid)
variable [Quarter] [PhaseLaw] [Venue.Char0] {f:ι→Nat→Festival} {cl:Paint} {x:ι→Line}
variable {rate:Nat→Nat} (hE:b.RateTableEngine fun _=>rate) (mono:∀⦃j k⦄,j≤k→rate j≤rate k)
namespace Vessel
variable {P:Nat→Cargo} (h:Vessel P b n f)
def baseVol (n:Nat):=extent (radix n) (od n)
include h hE mono
set_option maxHeartbeats 600000 in
theorem call {s:ι→Nat} (k:ι→Nat→Nat)
    (w:b.FreeWord l)(kw:(b.scan l).FreeWord fun i=>k i.i i.j)
    (oddOk:∀i j,j<l i→k i j<od (n i)) (fit:∀i,l i≤tail (n i))
    (eq:∀i,orders (n i)=s i*extent (fun j=>radix (n i) (k i j)) (l i))
    (rd:(b.scan fun i=>orders (n i)).Now (c cl) fun j=>x j.i j.j):
    b.Moves (fun i=>(P (n i)).fare rate (n i)) (Ty.a (c cl)) fun i=>Tape.tab (orders (n i))
      (turn (fun j=>radix (n i) (k i j)) (l i) (s i) (fun j=>key (n i) (k i j)) (x i)):=by
  let r i j:=radix (n i) (k i j)
  let Y i j:=f i (k i j)
  let Z i j:=key (n i) (k i j)
  have cut i j hj:k i j<depth (n i):=Nat.lt_succ_of_lt (oddOk i j hj)
  let E:=FreeReads.scan b l
  let I' (i:During l):During fun i=>depth (n i):=⟨i.i,k i.i i.j,cut _ _ i.hj⟩
  have G (i:ι):Splits (r i) (l i):=fun j a=>h.axis.good i _ (cut i j a)
  have pos (i:ι):0<s i:=Nat.pos_of_mul_pos_right (eq i ▸ (show 0<orders (n i) from (h.axis.good i).extent_pos))
  have ctx:b.AxisCtx l r:=⟨w,G,h.length.small.mono (fun i=>(Nat.le_mul_of_pos_left _ (pos i)).via
    (le_of_eq (eq i).symm)),h.axis.part.transfer (E.select (f:=I') kw.toMoves)⟩
  let I (i:During l):During fun i=>od (n i):=⟨i.i,k i.i i.j,oddOk _ _ i.hj⟩
  have R:=E.select (f:=I) kw.toMoves
  have A:=h.loaded
  have cap:(∀i,Plan (P (n i)).J (P (n i)).t (s i) (r i) (P (n i)).q (l i) (P (n i)).g) ∧
      Margin (fun i=>orders (n i)) (fun i=>extent (lanes (P (n i)).J (r i)) (l i)) (fun i=>(P (n i)).t):=by
    obtain ⟨go,ok⟩:=h.access
    have a i j hj: r i j≤4*axisBudget (n i):=(allowance (h.positive i) (go i) (oddOk i j hj)).2
    exact ⟨fun i=>(ok i).space (h.positive i) (fit i) (a i) (eq i) (G i),
        Cargo.margin h.positive ok fun i=>(ok i).room (fit i) (a i)⟩
  have data:=(scanNow (t:=rollTy) (x:=fun i j=>roll (P (n i)).t
    ((P (n i)).J*radix (n i) j) (f i j)) (n:=fun i=>od (n i)) A.fleet).transfer R
  refine (rotate (z:=Z) (x:=x) (a:=fun i=>(P (n i)).a) (J:=fun i=>(P (n i)).J) (u:=Y) hE mono ctx A.time A.degree data cap.1 h.length eq
    (fun i=>⟨fun j hj=>(A.ready i).1 _ (oddOk i j hj),fun j hj=>(A.ready i).2 _ (oddOk i j hj)⟩)
    cap.2 A.jobs A.chips A.mask A.symbols rd A.wheels).mono ?_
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
include h hE
omit [Venue.Char0] in
set_option maxHeartbeats 650000 in
theorem finalAxis
    (pick:(b.scan (fun i=>orders (n i))).Now (c cl) (fun i=>x i.i i.j)):
    b.Moves (fun i=>(P (n i)).fare rate (n i)) (Ty.a (c cl)) fun i=>
      Tape.tab (orders (n i)) (turn (back (n i)) 1 (baseVol (n i)) (fun j=>key (n i) (od (n i)+j)) (x i)):=by
  let N i:=orders (n i)
  let A i:=baseVol (n i)
  let D i:=bits (n i)
  let W i:=width (n i)
  have dim i:N i=A i*W i:=by
    rw [←show radix (n i) (od (n i))=W i from last_axis (h.positive i)]
    rfl
  have p i:0<W i:=two_pow_pos _
  have v i:0<A i:=Nat.pos_of_mul_pos_right ((dim i) ▸ (show 0<N i from (h.axis.good i).extent_pos))
  have sm:Small b.size W:=h.length.small.mono fun i=>(Nat.le_mul_of_pos_left _ (v i)).via (le_of_eq (dim i).symm)
  have k:b.FreeWord W:=⟨(h.stern.snd.snd.len sm).toPoly _,sm⟩
  have s:b.FreeWord A:=(h.length.div k).congr fun i=>by rw [show orders (n i)=_ from dim i,Nat.mul_div_cancel _ (p i)]
  let L (i:During A):=W i.i
  let E:=FreeReads.scan b A
  let G:=FreeReads.scan (b.scan A) L
  let X i j:=Tape.tab (W i) fun u=>x i (j*W i+u)
  let Y i j:=plane (D i) (lastRoot (n i)) (X i j) (D i+1)
  have input:(b.scan A).Moves L (vec cl) fun i=>X i.i i.j:=by
    let f (i:During L):During N:=⟨i.i.i,_,lt_of_lt_of_le (lt_join i.i.hj i.hj) (le_of_eq (dim _).symm)⟩
    have ix:=(((scanIndex s).mul (k.transfer E)).transfer G).add (scanIndex (k.transfer E))
    exact arrayNow (k.transfer E) _ (pick.transfer ((G.next E).select (f:=f) ix.toMoves))
  have rows:(b.scan A).Moves (fun i=>W i.i*(D i.i+2)) (vec cl) fun i=>Y i.i i.j:=by
    refine hold (input.mono fun _=>Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) ?_
    exact fun u a=>heat (h.stern.transfer (u.next E)) ((sm.reindex During.i).trans u.2) a
  refine hold ((arrayM (t:=vec cl) (u:=fun i _=>W i*(D i+2)) s Y rows).mono ?_) ?_
  · intro i
    have a:D i+1≤largeAxisLogBound (n i):=
      (Nat.pow_le_pow_iff_right (by decide:1<2)).mp (largeAxes_logSpec _ (h.positive i)).last
    have g:D i+2≤groupDepth (reduced (batchOrder (n i))):=by unfold batchOrder groupDepth Modulus.reduced;omega
    rw [Bill.constant,←Nat.mul_assoc,←dim]
    refine le_trans (add_le_add ((Nat.le_mul_of_pos_right _ (p i)).via (le_of_eq (dim _).symm)) ?_) (le_add_right ..)
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul g (Nat.le_mul_of_pos_right _ (hE.1 i 1))
  intro B H ready
  have len:=h.length.transfer H
  have j:=scanIndex len
  let R:=FreeReads.scan B N
  have a:=s.transfer (R.next H)
  refine Can.mono (arrayNow len _ ?_) (fun _=>(le_add_right ..).via (le_add_right ..))
  have y:=(ready.transfer R).pick _ (j.residue a).toMoves fun i=>mod_lt _ (v i.i)
  refine (y.look (j.div a).toMoves).congr fun i=>?_
  have w:i.j/A i.i<W i.i:=(div_lt_iff_lt_mul (v _)).mpr (by rw [Nat.mul_comm,←dim];exact i.hj)
  have r:=last_prim (h.positive i.i)
  refine (plane_read w _ (X _ _) _).trans ((ReelKit.FourierReel.fft_correct r _ w).trans ?_)
  simp only [turn,back,shiftedAxes,extent,Nat.one_mul,axisKron,Nat.add_zero,last_axis (h.positive i.i),
    idxApply,powMat,one_mul]
  refine S_congr fun j hj=>?_
  rw [Nat.mod_eq_of_lt (show j<width (n i.i) from hj),Nat.mod_eq_of_lt (show i.j/baseVol (n i.i)<width (n i.i) from w)]
  simp only [X,Tape.look_tab,ite_eq_left (show j<W i.i from hj)]
  rfl

include mono
set_option maxHeartbeats 800000 in
theorem tensor
    (pick:(b.scan (fun i=>orders (n i))).Now (c cl) (fun i=>x i.i i.j)):
    b.Moves (fun i=>(P (n i)).fare rate (n i)) (Ty.a (c cl)) fun i=>
      Tape.tab (orders (n i)) (idxApply (orders (n i))
        (axisKron (radix (n i)) (fun j=>powMat (axisRoot
          (signedRoot false (largeModulusAxes (n i)).vol) (orders (n i)) (radix (n i) j))) (depth (n i)))
        (x i)):=by
  let N i:=orders (n i)
  let A i:=turn (back (n i)) 1 (baseVol (n i)) (fun j=>key (n i) (od (n i)+j)) (x i)
  refine hold (finalAxis (x:=x) hE h pick) ?_
  intro D F rows
  let k i:=lead (n i)
  let d i:=tail (n i)
  have hd:b.FreeWord k:=h.count.div (.wc 2)
  have v:b.FreeWord d:=h.count.sub hd
  have cut (i:ι):k i+d i=od (n i):=merge _
  have B (i:ι):N i=endVol (n i)*lower (n i)*extent (rest (n i)) (d i):=by
    change orders _=endVol _*lower _*high _
    rw [volume,shape];ac0
  have second:=call (l:=d) (s:=fun i=>endVol (n i)*lower (n i)) (x:=A)
    (hE.transfer F) mono (h.transfer F) (fun i j=>k i+j) (v.transfer F)
    (((hd.transfer F).transfer (FreeReads.scan _ d)).add (scanIndex (v.transfer F)))
    (fun i j hj=>Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hj _) (cut i)) (fun _=>le_refl _) B
    (scanNow (t:=c cl) (x:=A) (n:=N) rows)
  let T i:=turn (rest (n i)) (d i) (endVol (n i)*lower (n i)) (fun j=>key (n i) (k i+j)) (A i)
  refine hold second ?_
  intro D' P out
  have F0:=P.next F
  have last:=call (l:=k) (s:=fun i=>high (n i)*endVol (n i)) (x:=T)
    (hE.transfer F0) mono (h.transfer F0) (fun _ j=>j) (hd.transfer F0) (scanIndex (hd.transfer F0))
    (fun _ _ hj=>lt_of_lt_of_le hj (div_le_self ..))
    (fun i=>by change lead (n i)≤tail (n i);unfold tail lead;omega)
    (fun i=>by change orders _=high _*endVol _*lower _;rw [volume,shape];ac0;rfl)
    (scanNow (t:=c cl) (x:=T) (n:=N) out)
  exact last.congr fun i=>congrArg (Tape.tab (N i)) (funext fun a=>flow _ (h.positive i) _ a)

theorem fetch {lp rp tp:Paint} {u v:ι→Line}
    (hu:b.Now (Ty.a (c lp)) fun i=>Tape.tab (orders (n i)) (u i))
    (hv:b.Now (Ty.a (c rp)) fun i=>Tape.tab (orders (n i)) (v i))
    (mul:∀ {q:Bench m (During (fun i=>orders (n i)))} {x y},
      q.Now (c lp) x → q.Now (c rp) y → q.Now (c tp) (fun d=>x d*y d)):
    b.Moves (fun i=>(P (n i)).fare rate (n i)) (Ty.a (c tp)) fun i=>
      Tape.tab (orders (n i)) (fetchC (orders (n i)) (signedRoot false (largeModulusAxes (n i)).vol) (u i) (v i)):=by
  have hc i:=(largeAxes_logSpec _ (h.positive i)).square.isles
  have hz i:PrimRoot (signedRoot false (largeModulusAxes (n i)).vol) (orders (n i)):=by
    have e:orders (n i)=(largeModulusAxes (n i)).vol:=(largeAxes_logSpec _ (h.positive i)).square.agrees.symm
    rw [←e];exact primitive_pr _ (h.axis.good i).extent_pos false
  have HN:Dom (fun i=>(P (n i)).fare rate (n i)) (fun i=>orders (n i)):=
    Dom.of_le fun _=>(le_add_right ..).via (le_add_right ..)
  let N i:=orders (n i)
  let z i:=signedRoot false (largeModulusAxes (n i)).vol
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
  refine hold ((tensor (x:=fun i j=>u i (C i j)) (hE.transfer E) mono (h.transfer E) px).pair
    (tensor (x:=fun i j=>v i (C i j)) (hE.transfer E) mono (h.transfer E) py)) ?_
  intro D1 F1 r0
  have len1:=length.transfer (F1.next E)
  refine hold ((arrayNow (t:=c tp) len1 M (mul (scanNow r0.fst) (scanNow r0.snd))).weaken HN) ?_
  intro D2 F2 rows
  have G:=F2.next (F1.next E)
  have mv:=scanNow (t:=c tp) (x:=M) (n:=N) rows
  refine hold (tensor (x:=M) (hE.transfer G) mono (h.transfer G) mv) ?_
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

end Vessel
end Parcel
end

section
namespace Parcel

variable [Quarter] [PhaseLaw]
abbrev budget (n:ι→Nat):=fun i=>axisBudget (n i)

abbrev boxTy:=p w axisDataTy
def box (n:Nat):Cell boxTy:=(axisBudget n,axisData n)
def tiny (m:Bool)(n:ι→Nat):Bench m ι:=⟨budget n,boxTy,fun i=>box (n i)⟩
theorem packageBox (h:b.LenCtx (budget n) n)(g:∀i,IsBatchLargeLen (n i))
    (hz:b.Now sc fun i=>knot (batchWorkModulus (n i))):
    b.PolyMoves (budget n) boxTy fun i=>box (n i):=by
  exact (h.budgetFree.grain _).dry.pair (h.actualBatchAxisData_dry g hz)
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
theorem numerals:(tiny m n).FreeWord (fun i=>depth (n i)):=
  ⟨Can.second.fst.fst.fst.toPoly _,h.dims.largeModulusAxes_in.countS⟩
end Board
end Parcel
end
section
namespace Parcel

variable [Quarter] [PhaseLaw]
namespace Board
variable (h:Board b n)
include h
open Pro9.B10.Sparse.Dyad (clockTy clock clock_paid)
theorem basis:
    b.AxisCtx (fun i=>depth (n i)) (fun i=>radix (n i)) ∧ b.FreeWord (fun i=>orders (n i)):=by
  have H:=h.dims.largeModulusAxes_in
  obtain ⟨v,_,r⟩:=axisData_words h.saved.snd H.countB
    (h.dims.batchPowOrderS.trans h.dims.budgetFree.small) h.dims.pos
  have g i:=largeAxes_logSpec _ (h.dims.pos i)
  have e i:(largeModulusAxes (n i)).vol=orders (n i):=(g i).square.agrees
  have K:=H.volume.mono (fun i=>le_of_eq (e i).symm)
  exact ⟨⟨v,fun i=>(g i).square.isles.good,K,r⟩,⟨(h.saved.snd.fst.fst.snd.toPoly _).congr e,K⟩⟩
theorem clockwork:(tiny m n).Computes clockTy fun i=>clock (bits (n i)) (lastRoot (n i)):=by
  let T:=tiny m n
  have src:T.Now axisDataTy (fun i=>axisData (n i)):=Can.second
  have hp:=h.dims.batchPowOrderS
  have w:T.FreeWord fun i=>od (n i):=(h.numerals.sub (.wc 1)).congr fun _=>rfl
  let I (i:ι):During fun i=>depth (n i):=⟨_,_,Nat.lt_succ_self (od (n i))⟩
  have R:T.FreeReads (T.scan (fun i=>depth (n i))) I:=⟨Can.id.pair w.toMoves,Small.self _⟩
  have W:T.PolyWord (fun i=>width (n i)):=
    (((axisData_words src h.numerals.small hp h.dims.pos).2.2.transfer R).grain _).congr fun i=>last_axis (h.dims.pos i)
  have d:T.PolyWord fun i=>bits (n i):=((W.logarithm W.small).sub (.wc 1)).congr fun i=>by
    rw [width,Nat.log2_two_pow,Nat.add_sub_cancel]
  have z:=((scanNow (t:=sc) (x:=fun i=>batchChirps (n i) false) src.snd.snd.snd.snd).transfer R).toPoly T.size
  refine clock_paid d W.small ((z.mul z).congr fun i=>?_)
  change batchChirps (n i) false (od (n i))*_=_
  rw [←pow_two,batchChirps_sq _ (h.dims.pos i)]
  unfold lastRoot key orders;rw [←(largeAxes_logSpec _ (h.dims.pos i)).square.agrees]
end Board

def Ticket (P:Nat→Cargo) (b:Bench m ι) (n:ι→Nat):Prop:=
  Gate P n ∧ ∃(f:ι→Nat→Festival)(τ:Ty)(y:ι→Cell τ),(tiny m n).Computes τ y ∧
    ∀{q:Bench m ι}, q.FreeReads b id → q.Now τ y → Load q n f (P∘n)

namespace Board
open Pro9.B10.Sparse.Dyad (clockTy clock)
variable [Venue.Char0] (h:Board b n)
include h


theorem sailAt {P:Nat→Cargo} {policy:(Nat→Nat)→Nat→Nat}
    {rate:Nat→Nat} (target:∀i,(P (n i)).fare rate (n i)≤16*policy rate (n i))
    (offer:Ticket P b n)
    (mono:∀⦃j k⦄,j≤k→rate j≤rate k)
    (generate:∀{κ:Type u}{q:Bench m κ},q.RateTableEngine fun _=>rate):
    let method:=batchPlan (policy rate)
    ∃ (τ:Ty) (y:ι→Cell τ),b.PolyMoves (budget n) τ y ∧
      (b.extend τ y).ChirpCtx method n (budget n) (fun i=>method.volume (n i)):=by
  intro method
  obtain ⟨o,f,τ,y,paid,read⟩:=offer
  let z i:Cell (p clockTy τ):=(clock (bits (n i)) (lastRoot (n i)),y i)
  let D:=b.extend _ z
  have g:=FreeReads.extend b z
  obtain ⟨R,U⟩:=h.basis
  have V:=newestMoves (W:=fun _=>0) b z
  have B:Vessel P D n f:=⟨h.dims.pos,o,R.transfer g,U.transfer g,V.fst,read g V.snd⟩
  let N i:=(largeModulusAxes (n i)).vol
  have e i:orders (n i)=N i:=(largeAxes_logSpec _ (h.dims.pos i)).square.agrees.symm
  have size:D.FreeWord N:=B.length.congr e
  have L:=h.dims.transfer g
  refine ⟨_,z,h.lift (h.clockwork.pair paid),L,L.batchRootTwoN h.large (size.grain _)
    ((h.root.transfer g).toPoly _),fun _=>rfl,size,?_⟩
  intro κ q f lp rp tp x y E hx hy mul
  refine hold (hx.pair hy) ?_
  intro q' U get
  have R:=U.next E
  have eq:(fun i=>orders (n (f i)))=(fun i=>N (f i)):=funext fun i=>e (f i)
  have h₁:=get.fst.congr (fun i=>congrArg (fun k=>Tape.tab k (x i)) (e (f i)).symm)
  have h₂:=get.snd.congr (fun i=>congrArg (fun k=>Tape.tab k (y i)) (e (f i)).symm)
  have run:=Vessel.fetch (tp:=tp) generate mono (B.transfer R) h₁ h₂ (by dsimp only [id];rw [eq];exact mul)
  refine (run.congr fun i=>by rw [e];rfl).weaken ⟨16,fun i=>?_⟩
  have a:=target (f i)
  change (P (n (f i))).fare rate (n (f i))+1≤16*(n (f i)+policy rate (n (f i))+1)
  omega
end Board
variable {rate:Nat→Nat}
theorem supplyAt [Venue.Char0] {P:Nat→Cargo} {policy:(Nat→Nat)→Nat→Nat} (L:Nat)
    (target:∀n,L≤axisBudget n→policy rate n=(P n).fare rate n)
    (build:∀{ι:Type u}{b:Bench m ι}{n:ι→Nat}, Board b n → (∀i,L≤axisBudget (n i)) → Ticket P b n)
    (mono:∀⦃j k⦄,j≤k→rate j≤rate k)
    (generate:∀{κ:Type u}{q:Bench m κ},q.RateTableEngine fun _=>rate):
    FourierKernel.{u} (batchPlan (policy rate)) m where
  cutoffWord h := ⟨h.batchLargeLen_word,h.batchPowOrderS⟩
  prepare := by
    intro ι b S n h g hz τ x done finite
    have eq:budget n=S:=funext h.budget_eq
    subst S
    let method:=batchPlan (policy rate)
    let B:=b.extend boxTy (fun i=>box (n i))
    let E:=FreeReads.extend b (t:=boxTy) (fun i=>box (n i))
    have V:Board B n:=⟨h.transfer E,g,hz.transfer E,newestMoves b _⟩
    let r i:=axisBudget (n i)+1-L
    refine (MethodMoves.of_dry (method:=method) h (packageBox h g hz)).bind ?_
    have branch {κ:Type u} {q:Bench m κ} {f:κ→ι} {C:Nat→Cargo} (F:q.FreeReads B f)
        (offer:Ticket C q (fun i=>n (f i))) (bound:∀i,(C (n (f i))).fare rate (n (f i))≤16*policy rate (n (f i))):
        q.MethodMoves method (fun i=>n (f i)) τ (fun i=>x (f i)):=by
      obtain ⟨t,y,paid,a⟩:=(V.transfer F).sailAt (policy:=policy) bound offer mono generate
      exact (MethodMoves.of_dry (method:=method) (V.transfer F).dims paid).bind
        (done ((FreeReads.extend q (t:=t) y).next (F.next E)) a)
    refine Can.testz (n:=r) ((V.dims.budgetFree.add (.wc 1)).sub (.wc L)).toMoves.anyCost ?_ ?_
    · have R:=FreeReads.along B (Subtype.val (p:=fun i=>r i=0))
      have low (i:{i//r i=0}):axisBudget (n i.val)≤L:=by
        have t:=i.property
        unfold r at t
        omega
      have root:=V.dims.rootFromFactor (k:=n) (fun i=>batchWorkModulus_bound _ (h.pos i))
        (((WordIn.wc 2).mul (V.basis.2.grain _)).mul V.dims.batchPowOrderG)
        (fun i=>by
          rw [batchWorkModulus,ite_eq_left (V.large i),batchLargeWorkModulus,
            (largeAxes_logSpec _ (h.pos i)).square.agrees]
          ac0) (V.root.toPoly _)
      obtain ⟨d,a⟩:=root.transfer R
      refine finite (R.next E) (Can.weaken a ((Dom.const _ ((L+2)^d)).trans
        (Dom.of_le fun i=>Nat.pow_le_pow_left (Nat.add_le_add_right (low i) _) _))) (2^L) ?_
      intro i
      exact Nat.le_trans
        (Nat.le_mul_of_pos_left _ (by decide:0<2)) ((le_of_lt (axisBudget_above _)).via (Nat.pow_le_pow_right (by decide) (low i)))
    have R:=FreeReads.along B (Subtype.val (p:=fun i=>r i≠0))
    have ok (i:{i//r i≠0}):L≤axisBudget (n i.val):=by have e:=i.2;unfold r at e;omega
    exact branch R (build (V.transfer R) ok) fun i=>by rw [target _ (ok i)];exact Nat.le_mul_of_pos_left _ (by decide)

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
end
end
end Pro9.B10.LineWalsh
end
end
end


section
section
open Nat (le_of_eq le_of_lt le_refl le_trans lt_of_le_of_lt lt_of_lt_of_le mul_le_mul_left
  mul_le_mul_right mul_pos mul_two ne_of_gt pow_le_pow_left two_pow_pos)
namespace OAI.PowerSaving.RAM.Bench
open AxisTensor
noncomputable section
universe u
open DigitArith ReelKit Ty Spectral SumRing Festival Venue PlainAxis Dual
open Modulus Notch
open Lean.Grind Semiring CommSemiring Field
variable [F:Venue] {m:Bool}{ι:Type u}{b:Bench m ι}{l t n d a B s g:ι→Nat}{r o:ι→Axes}
variable [Quarter] [PhaseLaw] [Dual] [Reflect] [Venue.Char0]
set_option maxHeartbeats 1800000

structure Grid (b:Bench m ι) (t g K:ι→Nat) (o:ι→Axes) : Prop where
  alphabet:b.Alphabet o g t
  level:b.FreeWord t
  cap:Small b.size fun i=>2^K i
  roots:b.Computes (Ty.a sc) fun i=>Tape.tab (K i+1) wheel
  quarter:b.HasIConst

namespace Grid
variable {K:ι→Nat} {κ:Type u} {c:Bench m κ} {f:κ→ι}
omit [Dual] [Reflect] [Venue.Char0] in
theorem move (j:b.Grid t g K o)(e:c.FreeReads b f):
    c.Grid (fun i=>t (f i)) (fun i=>g (f i)) (fun i=>K (f i)) (fun i=>o (f i)):=by
  have p:c.PolyReads b f:=⟨e.1.toPoly _,e.2⟩
  exact ⟨j.alphabet.move p,j.level.transfer e,(j.cap.reindex f).trans e.2,pull p j.roots,j.quarter.on p⟩
omit [Dual] [Reflect] [Venue.Char0] in
theorem fetch (j:b.Grid t g K o)(q:b.PolyWord d)(z:∀i,d i≤K i):
    b.Computes sc (fun i=>knot (2^d i)):=
  Can.pick (t:=sc) (n:=fun i=>K i+1) (fun _=>wheel) j.roots q.dry (fun _=>Nat.lt_succ_of_le (z _))

end Grid

def Plates (b:Bench m ι) (t n B d a:ι→Nat):Prop:=
  ∀ {z:ι→F.K→F.K},b.Tone t z → (∀i v,PrimRoot v (t i)→PrimRoot (z i v^2) (n i)) →
  b.Staged t (fun i=>B i*n i) d a (fun i v=>Hall.allLanes (n i) (z i v^2))

namespace Grid
variable {K:ι→Nat}

theorem base (j:b.Grid t g K o)(m0:b.PolyWord n) (p:∀i,0<n i)
    (D:b.PolyWord d) (bound:∀i,axisBudget (n i)≤d i) (low:∀i,d i≤K i):
    b.Plates t n (fun _=>4) (fun i=>groupDepth (d i)) (fun _=>1):=by
  let U i:=axisBudget (n i)
  have w:b.PolyWord U:=(((WordIn.wc 2).mul m0).logarithm ((WordIn.wc 2).mul m0).small).add (.wc 1)
  have q:=j.fetch w fun i=>le_trans (bound i) (low i)
  have pm i:=knot_primitive (2^U i) (two_pow_pos _)
  have nz i:=(pm i).ne_zero (ne_of_gt (two_pow_pos _))
  have v:=w.sub (.wc 1)
  have R:b.RootData (fun i=>U i-1) (fun i=>knot (2^U i)):=
    ⟨v,v.pow2 (j.cap.mono fun i=>Nat.pow_le_pow_right (by decide)
      ((Nat.sub_le ..).via ((bound i).via (low i)))),computePowers q,nz⟩
  have c:=Tone.base j.alphabet.degree j.alphabet.pos q
    (fun i=>Dual.norm (two_pow_pos _) (pm i).pow_eq_one) nz
  intro z Z r
  refine Script.plate j.alphabet j.quarter m0 D R c Z p (fun _=>Nat.succ_pos _) bound ?_
  intro i v e
  exact ⟨le_refl _,le_of_lt (axisBudget_above _),axisBudget_pow _ (p i),pm i,
    fun a=>(r _ _ e).ne_zero (ne_of_gt (p i)) (by rw [a,pow_two,zero_mul]),r _ _ e⟩

end Grid

namespace Parcel.Cargo
variable {P:ι→Cargo}
structure Provision (b:Bench m ι)(n:ι→Nat)(P:ι→Cargo) (condition:Prop):Prop where
  fits:condition
  alphabet:b.Grid (fun i=>(P i).t) (fun i=>(P i).g) (fun i=>batchOrder (n i)) (fun i=>(P i).q)
  jobs:b.PolyWord fun i=>(P i).J
  time:b.PolyWord fun i=>(P i).d
  chips:b.PolyWord (fun i=>Notch.count (P i).q (P i).g)
  collar:∀i,Pro9.B10.Sparse.height (P i).t+4≤batchOrder (n i)
  plates:(b.scan (fun i=>od (n i))).FreeWord (fun j=>radix (n j.i) j.j) →
    (∀j:During (fun i=>od (n i)),0<radix (n j.i) j.j) →
    (b.scan (fun i=>od (n i))).Plates (fun j=>(P j.i).t) (fun j=>radix (n j.i) j.j)
    (fun j=>(P j.i).J) (fun j=>(P j.i).d) (fun j=>(P j.i).a)

abbrev Resources (b:Bench m ι)(n:ι→Nat)(P:ι→Cargo):=Provision b n P (∀i,(P i).Fits (n i))

omit [Reflect] [Venue.Char0] in
theorem issue {c:Prop}
    (p:∀i,0<n i)(a:Provision b n P c)
    (m0:Small b.size fun i=>depth (n i))
    (given:b.Now axisDataTy fun i=>axisData (n i)):
    ∃f:ι→Nat→Festival,(∀i,(P i).Master (n i) (f i)) ∧ b.Computes (Ty.a rollTy) (fun i=>(P i).rolls (n i) (f i)):=by
  let Q i:=od (n i)
  let V i:=depth (n i)
  obtain ⟨v,_,w⟩:=axisData_words given m0 a.alphabet.cap p
  have q:b.FreeWord Q:=(v.sub (.wc 1)).congr fun _=>Nat.add_sub_cancel ..
  let I (j:During Q):During V:=⟨j.i,j.j,Nat.lt_succ_of_lt j.hj⟩
  have E:=FreeReads.scan b Q
  have U:=E.select (f:=I) (scanIndex q).toMoves
  let X (j:During Q):=batchChirps (n j.i) false j.j
  have givenX:(b.scan Q).Computes sc X:=((scanNow (t:=sc)
    (x:=fun i=>batchChirps (n i) false) given.snd.snd.snd.snd).transfer U).toPoly _
  have pos (i:During Q):0<radix (n i.i) i.j:=lt_of_lt_of_le (by decide)
    ((largeAxes_logSpec _ (p i.i)).square.isles.good _ (I i).hj)
  have hz (i:During Q):PrimRoot (X i^2) (radix (n i.i) i.j):=batchChirps_primitive _ (p i.i) false (I i).hj
  have xnz i:X i≠0:=fun e=>(hz i).ne_zero (ne_of_gt (pos i)) (by rw [pow_succ,e,mul_zero])
  have G:=(a.alphabet.move E).alphabet
  have Y:=Tone.base G.degree G.pos givenX (fun i=>norm (mul_pos (by decide:0<2) (pos i))
    (by rw [powStride];exact (hz i).pow_eq_one)) xnz
  obtain ⟨z,S,F,D,R⟩:=a.plates (w.transfer U) pos Y (fun i _ _=>hz i)
  let f (i:ι) (j:Nat):=if e:j<Q i then z ⟨i,j,e⟩ else Festival.tick Phase.idle
  have eq (i:ι)(j:Nat)(e:j<od (n i)):f i j=z ⟨i,j,e⟩:=dite_eq_left e
  refine ⟨f,?_,tab (t:=rollTy) (q.grain _) _ (S.rows.congr fun i=>by rw [eq _ _ i.hj])⟩
  intro i;constructor
  · intro j hj;rw [eq _ _ hj];exact ⟨F ⟨i,j,hj⟩,D ⟨i,j,hj⟩⟩
  intro j hj v hv x k hk
  rw [eq _ _ hj]
  refine (R ⟨i,j,hj⟩ v hv x x (fun _ _=>rfl) k hk).trans ?_
  dsimp only [X,key]
  rw [batchChirps_sq _ (p i),show orders (n i)=(largeModulusAxes (n i)).vol from
    (largeAxes_logSpec _ (p i)).square.agrees.symm]

end Parcel.Cargo
namespace Parcel.Cargo
variable {L:Nat} {P:Nat→Cargo}

def traffic (L:Nat)(P:Nat→Cargo)(rate:Nat→Nat)(n:Nat):=
  if L≤axisBudget n then (P n).fare rate n else 0
abbrev storage:=(p (Ty.a rollTy) (p sc (p w (p w (p w (p w (p w (Ty.a (Ty.a (p w sc))))))))))
def store (u:Cargo)(n:Nat)(f:Nat→Festival):Cell storage:=
  (u.rolls n f,Pro9.B10.Sparse.wheel u.t,u.J,u.d,u.t,Notch.count u.q u.g,2^u.g,taps u.t u.q u.g)

def Produce (L:Nat)(P:Nat→Cargo)(m:Bool):Prop:=
  ∀{ι:Type u}{b:Bench m ι}{n:ι→Nat}, Board b n → (∀i,L≤axisBudget (n i)) →
    (∀i,Open (n i)) ∧ ∃(τ:Ty)(state:ι→Cell τ),(tiny m n).Computes τ state ∧
      Resources ((tiny m n).extend τ state) n (fun i=>P (n i))

omit [Reflect] [Venue.Char0] in
theorem produceTicket {cond:Prop} (h:Board b n) (ok:cond→Gate P n)
    (made:∃(τ:Ty)(state:ι→Cell τ),(tiny m n).Computes τ state ∧
      Provision ((tiny m n).extend τ state) n (fun i=>P (n i)) cond):
    Ticket P b n:=by
  let T:=tiny m n
  have src:T.Now axisDataTy (fun i=>axisData (n i)):=Can.second
  have H:=h.dims.largeModulusAxes_in
  obtain ⟨τ,state,save,a⟩:=made
  let T':=T.extend τ state
  have enter:=FreeReads.extend T (t:=τ) state
  have bridge:T.Computes (p T.tray τ) (fun i=>(T.env i,state i)):=(Can.id.toPoly _).pair save
  obtain ⟨f,s,paid⟩:=issue h.dims.pos a H.countS (src.transfer enter)
  have G:=a.alphabet.alphabet
  have I:=((G.degree.logarithm G.degree.small).sub (.wc 2)).add (.wc 4)
  have collar:=a.alphabet.fetch I a.collar
  let y i:=store (P (n i)) (n i) (f i)
  have all:T'.Computes storage y:=(paid.pair (collar.pair (a.jobs.dry.pair (a.time.dry.pair
    (G.degree.dry.pair (a.chips.dry.pair (G.mask.dry.pair G.taps)))))))
  refine ⟨ok a.fits,f,storage,y,bridge.pipe all,?_⟩
  intro q e V
  have W:=V.snd.snd
  have hq:Small q.size (budget n):=h.dims.budgetFree.small.trans e.2
  exact ⟨s,V.fst,V.snd.fst,
    ⟨W.fst.toPoly _,a.jobs.small.trans hq⟩,
    ⟨W.snd.fst.toPoly _,a.time.small.trans hq⟩,
    ⟨W.snd.snd.fst.toPoly _,G.degree.small.trans hq⟩,
    ⟨W.snd.snd.snd.fst.toPoly _,a.chips.small.trans hq⟩,
    ⟨W.snd.snd.snd.snd.fst.toPoly _,G.mask.small.trans hq⟩,
    W.snd.snd.snd.snd.snd⟩

open Pro9.B10.LineWalsh
def method (L:Nat)(P:Nat→Cargo)(rate:Nat→Nat):FourierMethod:=batchPlan (traffic L P rate)
omit [Reflect] in
theorem kernel {rate:Nat→Nat} (made:Produce.{u} L P m)
    (run:Runs (fun k=>2^k*rate k)) (pos:∀k,0<rate k)
    (mono:Increasing rate):FourierKernel.{u} (method L P rate) m:=by
  refine supplyAt (P:=P) (policy:=traffic L P) L (fun _ h=>ite_eq_left h)
    ?_ mono (tables run pos mono)
  intro ι b n h big
  obtain ⟨o,r⟩:=made h big
  exact produceTicket h (fun good=>⟨o,good⟩) r
end Parcel.Cargo
end
end OAI.PowerSaving.RAM.Bench
end

section


open Nat (le_of_eq le_of_lt le_refl le_trans lt_of_le_of_lt lt_of_lt_of_le mul_le_mul
  mul_le_mul_left mul_le_mul_right mul_pos pow_le_pow_left pow_le_pow_right two_pow_pos)
open OAI.PowerSaving AxisTensor Modulus RAM Bench Parcel
open DigitArith ReelKit Ty Spectral SumRing Festival Venue PlainAxis Dual
set_option maxHeartbeats 1800000



namespace Pro9.B10.Q64.Grid63
section

def source (P:Nat):=2^(P-2)
def pool (P:Nat):=largeOddPart (source P)
def size (P:Nat):=(P-(Y P+12))/(Y P+2)
def pick (P j:Nat):Axes:=fun i=>
  if i<size P-j then (pool P).q i else (pool (16*P)).q (i-(size P-j))
def weight (P j:Nat):=extent (pick P j) (size P)
def Ready (P:Nat):Prop:=100≤P ∧ 64*(Y P+1)^2≤P

theorem ready:Tail Ready:=by
  refine ((far 100).and (log_growth.lift (exponential (64*4) 2))).mono ?_
  rintro P ⟨w,s⟩
  refine ⟨w,?_⟩
  have a:Y P+1≤2*(P.log2+1):=by unfold Y logK;omega
  apply le_trans (mul_le_mul_left _ (pow_le_pow_left a 2))
  rw [Nat.mul_pow,←Nat.mul_assoc]
  exact le_trans s (Nat.log2_self_le (by omega))

variable {P:Nat}
theorem source_positive (P:Nat):0<source P:=two_pow_pos _
theorem budget (h:100≤P):axisBudget (source P)=P:=by
  unfold source axisBudget
  rw [←Nat.pow_succ',Nat.log2_two_pow];omega
theorem heightE (h:100≤P):Modulus.height (source P)=2*P:=by
  unfold Modulus.height;rw [budget h,ite_eq_right (by omega)]
theorem deckAt (h:100≤P):DeckAt (source P) (2*P) (pool P):=by
  rw [←heightE h]
  exact deck_at (source_positive _) _
theorem oddPrime (h:100≤P) {i:Nat} (u:i<(pool P).l):
    Supply.Bare ((pool P).q i) ∧ P≤(pool P).q i ∧ (pool P).q i≤4*P:=by
  have t:=(deckAt h).vars i u
  rw [budget h] at t
  exact ⟨Notch.deck_prime _ i u,t.1,by omega⟩

theorem space (h:100≤P):2^(P-1)≤(pool P).vol*(16*P):=by
  let n:=source P
  have t:=largeAxes_logSpec _ (source_positive P)
  have a:2*n≤(pool P).vol*tailPower n:=by
    have z:=t.lower
    unfold largeModulusAxes at z
    rw [ite_eq_left (source_positive _)] at z
    exact z
  have b:tailPower n≤16*P:=by
    have u:=t.tight (pool P).l (Nat.lt_succ_self _)
    change (if (pool P).l=(pool P).l then (if 0<n then tailPower n else 1) else _)≤_ at u
    rw [ite_eq_left rfl,ite_eq_left (source_positive _),heightE h] at u
    omega
  have e:2^(P-1)=2*n:=by unfold n source;rw [←Nat.pow_succ',show (P-2).succ=P-1 by omega]
  rw [e]
  exact le_trans a (mul_le_mul_left _ b)

theorem sizes (h:Ready P):
    size P*(Y P+2)+Y P+12≤P ∧ P≤size P*(Y P+3) ∧ 0<size P:=by
  let v:=Y P
  let a:=size P
  have u:64*(v+1)^2≤P:=h.2
  have p:=Nat.le_self_pow (by decide:2≠0) (v+1)
  have w:a*(v+2)≤P-(v+12):=Nat.div_mul_le_self ..
  have z:P-(v+12)<(a+1)*(v+2):=(Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp (Nat.lt_succ_self _)
  have b:2*v+14≤a:=by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
    change (2*v+14)*(v+2)≤P-(v+12)
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_add v]
    rw [Nat.pow_two,Nat.succ_mul v,Nat.mul_succ v v] at u
    omega
  rw [Nat.succ_mul] at z
  change a*(v+2)+v+12≤P ∧ P≤a*(v+3) ∧ 0<a
  rw [Nat.mul_succ a (v+2)]
  omega

private theorem cap (r:Axes) (B l:Nat) (h:∀i<l,r i≤B):extent r l≤B^l:=by
  induction l with
  | zero=>exact le_refl _
  | succ l ih=>
    rw [extent,Nat.pow_succ]
    exact mul_le_mul (ih (fun i z=>h i (by omega))) (h l (by omega))

private theorem supply {Q L:Nat} (p:100≤Q) (h:Q≤2^L)
    (a:size P*(L+2)+L+12≤Q):
    size P≤(pool Q).l:=by
  apply Nat.le_of_not_lt; intro n
  have v:4*Q≤2^(L+2):=by
    rw [show L+2=2+L by omega,Nat.pow_add]
    exact mul_le_mul_left _ h
  have b:(pool Q).vol≤(2^(L+2))^(size P):=by
    rw [(deckAt p).square.agrees]
    exact le_trans (cap _ _ _ (fun _ x=>le_trans (oddPrime p x).2.2 v))
      (pow_le_pow_right (two_pow_pos _) (le_of_lt n))
  have u:=le_trans (space p) (mul_le_mul b (mul_le_mul_left 16 h))
  rw [←Nat.pow_mul,show 16=2^4 by rfl,←Nat.pow_add,←Nat.pow_add,Nat.mul_comm (L+2)] at u
  have:=(Nat.pow_le_pow_iff_right (by decide:1<2)).mp u;omega

theorem enough (h:Ready P):size P≤(pool P).l ∧ size P≤(pool (16*P)).l:=by
  have p:=h.1
  have a:=sizes h
  have q:P≤2^Y P:=le_of_lt Nat.lt_log2_self
  refine ⟨supply p q a.1,supply (L:=Y P+4) (by omega) ?_ ?_⟩
  · rw [Nat.pow_add,Nat.mul_comm];exact mul_le_mul_right _ q
  have r:size P≤P:=le_trans (Nat.div_le_self ..) (Nat.sub_le ..)
  rw [show Y P+4+2=Y P+2+4 by omega,Nat.mul_add]
  omega
end

section
theorem picked {P:Nat} (h:Ready P) {i:Nat} (u:i<size P) (j:Nat):
    Supply.Bare (pick P j i) ∧ P≤pick P j i ∧ pick P j i≤64*P:=by
  have z:=h.1
  rw [pick]
  split
  · have a:=oddPrime z (lt_of_lt_of_le u (enough h).1)
    exact ⟨a.1,a.2.1,by omega⟩
  have b:=oddPrime (by omega:100≤16*P)
    (lt_of_lt_of_le (by omega:i-(size P-j)<size P) (enough h).2)
  exact ⟨b.1,by omega,by omega⟩

def seek (P n:Nat) : Nat→Nat
  | 0=>0
  | j+1=>if weight P (j+1)*P≤2*n then j+1 else seek P n j
def choice (n:Nat):=seek (axisBudget n) n (size (axisBudget n))
def odd (n:Nat):PrimeList:=⟨size (axisBudget n),pick (axisBudget n) (choice n),
  weight (axisBudget n) (choice n)⟩
def exponent (n:Nat):=((2*n-1)/(odd n).vol).log2+1
def axes (n:Nat):=(odd n).pushQ (2^exponent n)

end

section
def glue (x y:PrimeList):Axes:=fun i=>if i<x.l then x.q i else y.q (i-x.l)
end

section
open Notch
variable {x y:PrimeList} {l:Nat}

theorem glued_first (h:l≤x.l):extent (glue x y) l=extent x.q l:=by
  apply PrimeList.extent_congr
  intro i u;rw [glue,ite_eq_left (by omega)]
theorem glued_both (x y:PrimeList) (l:Nat):
    extent (glue x y) (x.l+l)=extent x.q x.l*extent y.q l:=by
  rw [extent_append,glued_first (le_refl _)]
  apply congrArg (Nat.mul _)
  apply PrimeList.extent_congr
  intro a _
  rw [shiftedAxes,glue,ite_eq_right (by omega),Nat.add_sub_cancel_left]

end

section
variable {P j n:Nat}
theorem start (h:Ready P) (p:P=axisBudget n):weight P 0*P≤2*n:=by
  have z:=h.1
  have q:P≤2^Y P:=le_of_lt Nat.lt_log2_self
  have x:4*P≤2^(Y P+2):=by rw [Nat.pow_add,Nat.mul_comm];exact mul_le_mul_right _ q
  have a:weight P 0≤(2^(Y P+2))^(size P):=by
    unfold weight
    have v:∀i<size P,pick P 0 i≤2^(Y P+2):=by
      intro i u
      rw [pick,ite_eq_left (show i<size P-0 from u)]
      exact le_trans (oddPrime z (Nat.lt_of_lt_of_le u (enough h).1)).2.2 x
    exact cap _ _ _ v
  apply le_trans (mul_le_mul a q)
  rw [←Nat.pow_mul,←Nat.pow_add,Nat.mul_comm (Y P+2)]
  have u:=sizes h
  unfold axisBudget at p
  exact le_trans (pow_le_pow_right (by decide) (by omega:_≤(2*n).log2))
    (Nat.log2_self_le (by rintro e;rw [e] at p;change P=0+1 at p;omega))

theorem finish (h:Ready P) (p:P=axisBudget n):2*n<weight P (size P)*P:=by
  have z:=h.1
  have q:2^(Y P+3)≤16*P:=by
    change 2^(P.log2+1+3)≤16*P
    rw [show P.log2+1+3=4+P.log2 by omega,Nat.pow_add]
    exact mul_le_mul_left _ (Nat.log2_self_le (by omega))
  have v:∀i<size P,2^(Y P+3)≤pick P (size P) i:=by
    intro i u
    simp only [pick,Nat.sub_self,Nat.not_lt_zero,ite_false,Nat.sub_zero]
    exact le_trans q (oddPrime (by omega:100≤16*P) (lt_of_lt_of_le u (enough h).2)).2.1
  have b:=extent_lower_pow _ _ _ v
  rw [←Nat.pow_mul,Nat.mul_comm (Y P+3)] at b
  have a:=axisBudget_above n
  rw [←p] at a
  exact lt_of_lt_of_le a <| le_trans (pow_le_pow_right (by decide) (sizes h).2.1)
    <| le_trans b <| Nat.le_mul_of_pos_right _ (by omega)

theorem both (P j i:Nat):extent (pick P j) (size P-j+i)=
    extent (pool P).q (size P-j)*extent (pool (16*P)).q i:=
  glued_both ⟨size P-j,(pool P).q,0⟩ (pool (16*P)) i

theorem pieces (s:j≤size P):weight P j=
    extent (pool P).q (size P-j)*extent (pool (16*P)).q j:=by
  rw [←both, Nat.sub_add_cancel s];rfl

theorem step (h:Ready P) (s:j<size P):weight P (j+1)≤64*weight P j:=by
  have z:=h.1
  have a:=(oddPrime z (lt_of_lt_of_le (by omega:size P-(j+1)<size P) (enough h).1)).2.1
  have b:=(oddPrime (by omega:100≤16*P) (lt_of_lt_of_le s (enough h).2)).2.2
  have u:(pool (16*P)).q j≤64*(pool P).q (size P-(j+1)):=by omega
  rw [pieces s,pieces (le_of_lt s),show size P-j=size P-(j+1)+1 by omega,
    extent,extent]
  exact le_trans (mul_le_mul_left _ (mul_le_mul_left _ u)) (le_of_eq (by ac0))

theorem seek_spec (h:Ready P) (p:P=axisBudget n) (k:Nat):
    seek P n k ≤ k ∧ weight P (seek P n k)*P≤2*n ∧
    (seek P n k<k → 2*n < weight P (seek P n k+1)*P):=by
  induction k with
  | zero=>exact ⟨le_refl _,start h p,fun u=>False.elim (Nat.lt_irrefl 0 u)⟩
  | succ k ih=>
    rw [seek]
    split
    · rename_i u
      exact ⟨le_refl _,u,by omega⟩
    · refine ⟨by omega,ih.2.1,fun _=>?_⟩
      by_cases g:seek P n k<k
      · exact ih.2.2 g
      rw [show seek P n k=k by omega];omega

end


section
universe u
variable [F:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {P j i:ι→Nat}
theorem poolRead (p:b.PolyWord P) (cap:Small b.size fun i=>2^P i) (big:∀i,100≤P i)
    (q:b.PolyWord j) (fit:∀i,j i<(pool (P i)).l):
    b.PolyWord fun i=>(pool (P i)).q (j i):=by
  let N i:=source (P i)
  have s:b.PolyWord N:=(p.sub (.wc 2)).pow2
    (cap.mono fun _=>pow_le_pow_right (by decide) (Nat.sub_le ..))
  let e:=b.extend (Ty.p w w) fun i=>(N i,P i)
  have h:e.LenCtx P N:=⟨⟨Can.second.fst,s.small⟩,⟨Can.second.snd,p.small⟩,
    fun i=>budget (big i),fun _=>source_positive _⟩
  have pack:b.Computes primeListTy (fun i=>primeListT (largeModulusAxes (N i))):=
    (Can.id.pair (s.dry.pair p.dry)).pipe
      (PolyCan.weaken h.largeModulusAxes_in.tape (.self _) p.small)
  refine ⟨(Can.pick (t:=w) (n:=fun i=>depth (N i)) (fun i=>radix (N i)) pack.snd
    q.dry (fun i=>Nat.lt_succ_of_lt (fit i))).congr ?_,((Small.const _ 4).mul p.small).mono fun i=>
      (oddPrime (big i) (fit i)).2.2⟩
  intro i
  exact ite_eq_right (Nat.ne_of_lt (fit i))

theorem lengthRead (p:b.PolyWord P):b.PolyWord fun i=>size (P i):=by
  have v:=(p.logarithm p.small).add (.wc 1)
  exact (p.sub (v.add (.wc 12))).div (v.add (.wc 2))

theorem pickRead (p:b.PolyWord P) (cap:Small b.size fun i=>2^(16*P i))
    (good:∀i,Ready (P i)) (sel:b.PolyWord j) (idx:b.PolyWord i)
    (fit:∀v,i v<size (P v)):
    b.PolyWord fun v=>pick (P v) (j v) (i v):=by
  have w:=lengthRead p
  have left:=poolRead p (cap.mono fun _=>pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by decide:0<16)))
    (fun v=>(good v).1) idx (fun v=>lt_of_lt_of_le (fit v) (enough (good v)).1)
  have right:=poolRead ((WordIn.wc 16).mul p) cap (fun v=>by have:=(good v).1;omega)
    (idx.sub (w.sub sel)) (fun v=>lt_of_le_of_lt (Nat.sub_le ..) (lt_of_lt_of_le (fit v) (enough (good v)).2))
  exact iteN (Decides.lt idx (w.sub sel)) left right

omit F in
theorem pickHeight {P j k:Nat} (h:Ready P) (hk:k≤size P):
    extent (pick P j) k≤2^(16*P):=by
  have u:P≤2^Y P:=le_of_lt Nat.lt_log2_self
  have b:64*P≤2^(Y P+6):=by rw [Nat.pow_add,Nat.mul_comm];exact mul_le_mul_right _ u
  apply le_trans (cap _ _ _ fun i z=>le_trans (picked h (lt_of_lt_of_le z hk) j).2.2 b)
  rw [←Nat.pow_mul,Nat.mul_comm]
  apply pow_le_pow_right (by decide)
  apply le_trans (mul_le_mul_right _ hk)
  have a:=sizes h
  have t:size P≤P:=le_trans (Nat.div_le_self ..) (Nat.sub_le ..)
  rw [show Y P+6=Y P+2+4 by omega,Nat.mul_add]
  omega

theorem weightRead (p:b.PolyWord P) (cap:Small b.size fun i=>2^(16*P i))
    (good:∀i,Ready (P i)) (sel:b.PolyWord j):
    b.PolyWord fun v=>weight (P v) (j v):=by
  let f i:=extent (pick (P i) (j i))
  let l i:=size (P i)
  have w:=lengthRead p
  refine ⟨loop w (t:=Ty.w) f (.wc 1) ?_,cap.mono fun i=>pickHeight (good i) (le_refl _)⟩
  let E:=PolyReads.climbs (t:=Ty.w) b l f
  have old:(b.climbs l Ty.w f).PolyWord (fun i=>f i.i i.j):=
    ⟨PolyMoves.token (t:=Ty.w) b l b.size f,(cap.reindex During.i).mono fun i=>pickHeight (good _) (le_of_lt i.hj)⟩
  have u:=pickRead (draw E p) (cap.reindex During.i) (fun i=>good _) (draw E sel)
    (climbIndex (t:=Ty.w) w f) (fun i=>i.hj)
  exact (old.mul u).dry

variable {n:ι→Nat}
theorem evalChoice (d:b.PolyWord (fun i=>2*n i))
    (p:b.PolyWord fun i=>axisBudget (n i)) (u:Small b.size fun i=>2^(16*axisBudget (n i))) (good:∀i,Ready (axisBudget (n i))):
    b.PolyWord fun i=>choice (n i):=by
  let P i:=axisBudget (n i)
  let f i:=seek (P i) (n i)
  let l i:=size (P i)
  have w:=lengthRead p
  refine ⟨loop w (t:=Ty.w) f (.wc 0) ?_,w.small.mono fun i=>(seek_spec (good i) rfl _).1⟩
  let E:=PolyReads.climbs (t:=Ty.w) b l f
  have old:(b.climbs l Ty.w f).PolyWord (fun i=>f i.i i.j):=
    ⟨PolyMoves.token (t:=Ty.w) b l b.size f,w.small.during.mono fun i=>(seek_spec (good i.i) rfl _).1⟩
  have idx:=(climbIndex (t:=Ty.w) w f).add (.wc 1)
  have y:=weightRead (draw E p) (u.reindex During.i) (fun i=>good _) idx
  exact (iteN (Decides.lt (draw E d) (y.mul (draw E p))) old idx).dry.congr fun i=>by
    unfold f P;rw [seek];split <;> split <;> first | rfl | omega

theorem evalOdd (r:b.PolyWord n) (good:∀i,Ready (axisBudget (n i))):
    b.PrimeListIn b.size (fun i=>odd (n i)):=by
  have d:=(WordIn.wc 2).mul r
  have p:b.PolyWord (fun i=>axisBudget (n i)):=(d.logarithm d.small).add (.wc 1)
  have cap:Small b.size fun i=>2^(16*axisBudget (n i)):=
    (((Small.const _ 4).mul r.small).pow 16).mono fun i=>by
      rw [Nat.mul_comm 16,Nat.pow_mul]
      exact pow_le_pow_left (axisBudget_pow _ (by
        have a:=(good i).1;apply Nat.pos_of_ne_zero;intro h
        rw [h] at a;exact (by decide:¬100≤axisBudget 0) a)) _
  have w:=lengthRead p
  have q:=evalChoice d p cap good
  have z:=weightRead p cap good q
  refine ⟨(w.dry.pair z.dry).pair (tab (t:=Ty.w) w _ ?_),w.small,z.small,w.small⟩
  let E:=PolyReads.scan b (fun i=>size (axisBudget (n i)))
  exact (pickRead (draw E p) (cap.reindex During.i) (fun i=>good _) (draw E q)
    (scanIndex w) (fun i=>i.hj)).dry

theorem axesRead {x:ι→PrimeList} (A:b.PrimeListIn b.size x)
    (Z:b.Now primeListTy fun i=>primeListT (x i)) (sq:∀i,(x i).Square):
    b.AxisCtx (fun i=>(x i).l) (fun i=>(x i).q) ∧ b.FreeWord (fun i=>(x i).vol):=by
  have d:Small b.size (fun i=>extent (x i).q (x i).l):=
    A.volume.mono fun i=>le_of_eq (sq i).agrees.symm
  refine ⟨⟨⟨Z.fst.fst.toPoly _,A.countB⟩,fun i=>(sq i).isles.good,d,
    ⟨(scanNow (t:=Ty.w) (x:=fun i=>(x i).q) Z.snd).toPoly _,(d.reindex During.i).mono ?_⟩⟩,
    ⟨Z.fst.snd.toPoly _,A.volume⟩⟩
  intro i
  exact Nat.le_of_dvd (sq i.i).isles.good.extent_pos (split_axis (sq i.i).isles i.j i.hj).1

end

section
variable {P j n:Nat}
theorem window (h:Ready (axisBudget n)):
    (odd n).vol*axisBudget n≤2*n ∧ 2*n<64*((odd n).vol*axisBudget n):=by
  have a:=seek_spec h (n:=n) rfl (size (axisBudget n))
  have t:choice n<size (axisBudget n):=by
    apply Nat.lt_of_le_of_ne a.1
    intro e
    have u:=a.2.1
    rw [e] at u
    exact Nat.not_le_of_gt (finish h rfl) u
  refine ⟨a.2.1,lt_of_lt_of_le (a.2.2 t) ?_⟩
  rw [←Nat.mul_assoc]
  exact mul_le_mul_right _ (step h t)

open Notch


theorem glued_safe {x y:PrimeList} (hx:Safe x.q x.l) (hy:Safe y.q y.l)
    (s:∀i<x.l,∀j<y.l,(x.q i).R118Apart (y.q j)):
    Safe (glue x y) (x.l+y.l):=by
  have bounds (i:Nat) (h:i<x.l+y.l):4≤glue x y i ∧ Supply.Bare (glue x y i):=by
    rw [glue];split
    · exact ⟨hx.large _ (by omega),hx.prime _ (by omega)⟩
    exact ⟨hy.large _ (by omega),hy.prime _ (by omega)⟩
  refine ⟨⟨fun i t=>le_trans (by decide) (bounds i t).1,?_⟩,
    fun i t=>(bounds i t).1,fun i t=>(bounds i t).2⟩
  intro i h
  by_cases u:i<x.l
  · rw [glued_first (le_of_lt u),glue,ite_eq_left u];exact hx.split.apart i u
  have e:extent (glue x y) i=extent x.q x.l*extent y.q (i-x.l):=by
    rw [←glued_both,Nat.add_sub_of_le (by omega)]
  rw [e,glue,ite_eq_right u]
  refine Nat.R118Apart.mul_right ?_ (hy.split.apart _ (by omega))
  suffices ∀l≤x.l,(y.q (i-x.l)).R118Apart (extent x.q l) from this _ (le_refl _)
  intro l hl
  induction l with
  | zero=>exact Nat.gcd_one_right _
  | succ l ih=>exact (ih (by omega)).mul_right (s _ hl _ (by omega)).symm

theorem prefixSafe (p:100≤P) {l:Nat} (e:l≤(pool P).l):Safe (pool P).q l:=
  ⟨(deckAt p).square.isles.cut e,fun _ h=>le_trans (by omega) (oddPrime p (lt_of_lt_of_le h e)).2.1,
    fun _ h=>(oddPrime p (lt_of_lt_of_le h e)).1⟩

theorem safe (h:Ready P) (j:Nat):Safe (pick P j) (size P):=by
  let x:PrimeList:=⟨size P-j,(pool P).q,0⟩
  let y:PrimeList:=⟨size P-x.l,(pool (16*P)).q,0⟩
  have a:=h.1
  have b:100≤16*P:=by omega
  have u:x.l≤(pool P).l:=le_trans (Nat.sub_le ..) (enough h).1
  have v:y.l≤(pool (16*P)).l:=le_trans (Nat.sub_le ..) (enough h).2
  rw [←show x.l+y.l=size P from Nat.add_sub_of_le (Nat.sub_le ..)]
  refine glued_safe (x:=x) (y:=y) (prefixSafe a u) (prefixSafe b v) ?_
  intro i hi k hk
  have s:=oddPrime a (lt_of_lt_of_le hi u)
  have t:=oddPrime b (lt_of_lt_of_le hk v)
  exact (Supply.cop t.1 fun d=>by have:=Nat.le_of_dvd (by omega:0<(pool P).q i) d;omega).symm

theorem volume_odd (h:Ready (axisBudget n)):(odd n).vol%2=1:=by
  have t:=safe h (choice n)
  suffices ∀l≤(odd n).l,extent (odd n).q l%2=1 from this _ (le_refl _)
  intro l s
  induction l with
  | zero=>rfl
  | succ i ih=>
    have a:=t.large i s
    have b:=t.prime i s
    have q:(odd n).q i%2≠0:=fun e=>b.2 ⟨⟨2,by omega⟩,Nat.lt_succ_self 1,e⟩
    rw [extent,Nat.mul_mod,ih (by omega),show (odd n).q i%2=1 by omega]

structure Spec (n:Nat):Prop where
  pos:0<n
  core:Notch.Safe (odd n).q (odd n).l
  oddSquare:(odd n).Square
  parity:(odd n).vol%2=1
  oddBounds:∀ i<(odd n).l, axisBudget n≤(odd n).q i ∧ (odd n).q i≤64*axisBudget n
  tailBounds:axisBudget n≤2^exponent n ∧ 2^exponent n≤128*axisBudget n
  square:(axes n).Square
  lower:2*n≤(axes n).vol
  upper:(axes n).vol<4*n

theorem spec (h:Ready (axisBudget n)):Spec n:=by
  let x:=odd n
  let P:=axisBudget n
  have z:100≤P:=h.1
  have hn:0<n:=by
    apply Nat.pos_of_ne_zero;intro t
    unfold P at z;rw [t] at z;exact (by decide:¬100≤axisBudget 0) z
  have u:=safe h (choice n)
  have v:x.Square:=⟨rfl,u.split⟩
  have w:=window h
  have lo:x.vol<2*n:=lt_of_lt_of_le
    (by have a:=mul_le_mul_left x.vol (by omega:2≤P);have b:=v.pos;omega:x.vol<x.vol*P) w.1
  obtain ⟨sq,done,top,last⟩:=v.complete (volume_odd h) hn lo (bound:=64*P)
    (by rw [Nat.mul_left_comm];exact w.2)
  exact ⟨hn,u,v,volume_odd h,fun _ e=>(picked h e (choice n)).2,
    ⟨Nat.le_of_mul_le_mul_left (le_trans w.1 done) v.pos,
      le_trans last (by omega)⟩,sq,done,top⟩

end

section
def stepN (n:Nat):=64*axisBudget n
def over (d:Nat):=256*(18*(d+2)+49)
variable {n:Nat}

theorem band (h:Ready (axisBudget n)) (i:Nat) (u:i<(axes n).l):
    axisBudget n≤(axes n).q i ∧ (axes n).q i≤128*axisBudget n:=by
  have a:=spec h
  change i<(odd n).l+1 at u
  unfold axes PrimeList.pushQ
  dsimp only
  split
  · exact a.tailBounds
  have b:=a.oddBounds i (by omega);omega

theorem step_budget (n:Nat):axisBudget (stepN n)=Y (axisBudget n)+7:=by
  let P:=axisBudget n
  have plus (i:Nat):(2^i*P).log2=P.log2+i:=by
    induction i with
    | zero=>rw [Nat.pow_zero,Nat.one_mul];rfl
    | succ i ih=>
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.log2_two_mul (Nat.ne_of_gt (mul_pos
        (two_pow_pos _) (show 0<P from Nat.succ_pos _))),ih,Nat.add_assoc]
  change (2*(64*P)).log2+1=P.log2+1+7
  rw [←Nat.mul_assoc,show 2*64=2^7 by decide,plus]

end

section
open Notch
theorem glued_count (x y:PrimeList):
    count (glue x y) (x.l+y.l)=count x.q x.l*count y.q y.l:=by
  unfold Notch.count
  rw [extent_append]
  congr 1
  · apply PrimeList.extent_congr
    intro i u
    change glue x y i-1=x.q i-1;rw [glue,ite_eq_left u]
  · apply PrimeList.extent_congr
    intro i _
    change glue x y (x.l+i)-1=y.q i-1
    rw [glue,ite_eq_right (by omega),Nat.add_sub_cancel_left]


end
end Pro9.B10.Q64.Grid63

namespace Pro9.B10.Q64.Grid63.Chain
section
def level (n:Nat):=axisBudget (stepN n)
def span (n:Nat):=(axes (stepN n)).l
def width (n:Nat):Nat→Nat
  | 0=>1
  | j+1=>span n*width (stepN n) j
def bits (n:Nat):Nat→Nat
  | 0=>2
  | j+1=>8+bits (stepN n) j*span n
def time (n:Nat):Nat→Nat
  | 0=>groupDepth (level n+1)
  | j+1=>over (time (stepN n) j)
def last (n:Nat):Nat→Nat
  | 0=>level n
  | j+1=>last (stepN n) j
def Valid (n:Nat):Nat→Prop
  | 0=>1024≤level n
  | j+1=>Ready (level n) ∧ Valid (stepN n) j

variable {n r:Nat}
theorem slide (n:Nat):level (stepN n)=Y (level n)+7:=step_budget (stepN n)

theorem telescope (h:Ready (level n)):
    span n*(level (stepN n)-5)+10≤level n:=by
  rw [slide,show Y (level n)+7-5=Y (level n)+2 by omega]
  change (size (level n)+1)*(Y (level n)+2)+10≤_
  rw [Nat.succ_mul]
  have u:=sizes h;omega

theorem span_two (h:Ready (level n)):2≤span n:=Nat.succ_le_succ (sizes h).2.2

theorem fit_bits (h:Valid n r):64*bits n r+640≤level n:=by
  induction r generalizing n with
  | zero=>rw [Valid] at h;rw [bits];omega
  | succ r ih=>
    rw [Valid] at h
    have t:=telescope h.1
    have a:=le_trans (mul_le_mul_left (span n)
      (show 64*bits (stepN n) r+635≤level (stepN n)-5 by have:=ih h.2;omega)) (by omega:_≤level n-10)
    rw [Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm (span n) (bits ..)] at a
    rw [bits]
    have:=span_two h.1;omega

theorem bound (n r:Nat):time n r≤2^(13*r)*groupDepth (last n r+1):=by
  induction r generalizing n with
  | zero=>rw [time,last,Nat.mul_zero,Nat.pow_zero,Nat.one_mul];exact le_refl _
  | succ r ih=>
    rw [time,last,Nat.mul_succ,Nat.pow_add,Nat.mul_right_comm]
    have a:=ih (stepN n)
    have b:=Nat.le_mul_of_pos_left (groupDepth (last (stepN n) r+1)) (two_pow_pos (13*r))
    unfold groupDepth at *
    unfold over
    omega

end

section
def merge (x y:PrimeList):PrimeList:=⟨x.l+y.l,glue x y,x.vol*y.vol⟩
def deck (n:Nat):Nat→PrimeList
  | 0=>PrimeList.empty
  | j+1=>merge (odd (stepN n)) (deck (stepN n) j)
def cargo (n r:Nat):Cargo:=
  ⟨2^(bits n r),(deck n r).vol,time n r,width n r,(deck n r).l,(deck n r).q⟩

variable {n r:Nat}
def layer (n:Nat):Nat→Nat
  | 0=>n
  | j+1=>layer (stepN n) j
variable {i:Nat}
theorem layer_succ (n i:Nat):layer n (i+1)=stepN (layer n i):=by
  induction i generalizing n with
  | zero=>rfl
  | succ i ih=>exact ih (stepN n)
theorem layer_last (n r:Nat):level (layer n r)=last n r:=by
  induction r generalizing n with
  | zero=>rfl
  | succ i ih=>exact ih (stepN n)
theorem start_level (h:Valid n r):1024≤level n:=by
  induction r generalizing n with
  | zero=>exact h
  | succ r ih=>
    rw [Valid] at h
    have a:=mul_le_mul (span_two h.1) (show 1018≤level (stepN n)-5 by have:=ih h.2;omega)
    have:=telescope h.1;omega

theorem separate (h:Valid n (r+1)):256*level (stepN n)<level n:=by
  rw [Valid] at h
  have a:=start_level h.2
  rw [slide] at a ⊢
  have b:=h.1.2
  rw [Nat.pow_two] at b
  have e:=mul_le_mul_left (Y (level n)+1) (by omega:16≤Y (level n)+1)
  omega



theorem descend (h:Valid n r) (u:i≤r) :
    Valid (layer n i) (r-i) ∧ (deck (layer n i) (r-i)).vol∣(deck n r).vol ∧
    level (layer n i)≤level n:=by
  induction i generalizing n r with
  | zero=>exact ⟨h,Nat.dvd_refl _,le_refl _⟩
  | succ i ih=>
    cases r with
    | zero=>omega
    | succ r=>
      have a:=separate h
      rw [Valid] at h
      obtain ⟨v,d,t⟩:=ih h.2 (by omega:i≤r)
      rw [layer,Nat.succ_sub_succ,deck]
      exact ⟨v,Nat.dvd_trans d (Nat.dvd_mul_left ..),by omega⟩

theorem agrees (h:Valid n r):(deck n r).vol=extent (deck n r).q (deck n r).l:=by
  induction r generalizing n with
  | zero=>rfl
  | succ r ih=>
    rw [Valid] at h
    rw [deck,merge];dsimp only
    rw [glued_both,ih h.2,(spec (n:=stepN n) h.1).oddSquare.agrees]

theorem radixRange (h:Valid n r) (i:Nat) (u:i<(deck n r).l):
    0<(deck n r).q i ∧ (deck n r).q i≤64*level n:=by
  induction r generalizing n i with
  | zero=>exact False.elim (Nat.not_lt_zero _ u)
  | succ r ih=>
    have a:=separate h
    rw [Valid] at h
    rw [deck,merge] at u ⊢
    dsimp only [glue] at u ⊢
    split
    · rename_i g
      have x:=(spec (n:=stepN n) h.1).oddBounds i g
      exact ⟨le_trans (Nat.succ_pos _) x.1,x.2⟩
    have b:=ih h.2 (i-(odd (stepN n)).l) (by omega)
    omega

theorem safe (h:Valid n r):Notch.Safe (deck n r).q (deck n r).l:=by
  induction r generalizing n with
  | zero=>exact ⟨⟨fun _ e=>False.elim (Nat.not_lt_zero _ e),fun _ e=>False.elim (Nat.not_lt_zero _ e)⟩,
      fun _ e=>False.elim (Nat.not_lt_zero _ e),fun _ e=>False.elim (Nat.not_lt_zero _ e)⟩
  | succ r ih=>
    have a:=separate h
    rw [Valid] at h
    have g:=spec (n:=stepN n) h.1
    refine glued_safe (x:=odd (stepN n)) (y:=deck (stepN n) r) g.core (ih h.2) ?_
    intro i p j q
    have v:=radixRange h.2 j q
    have u:level n≤(odd (stepN n)).q i:=(g.oddBounds i p).1
    exact Supply.cop (g.core.prime i p) fun d=>by have:=Nat.le_of_dvd v.1 d;omega

open Notch
theorem raise_level (h:Valid n r):1024*2^r≤level n:=by
  induction r generalizing n with
  | zero=>exact start_level h
  | succ r ih=>
    have s:=separate h
    rw [Valid] at h
    rw [Nat.pow_succ,←Nat.mul_assoc]
    have a:=ih h.2;omega

theorem oneLoss (h:Valid n (r+1)):
    (2^(r+1)+2)*(odd (stepN n)).vol ≤
      (2^(r+1)+2)*count (odd (stepN n)).q (odd (stepN n)).l+(odd (stepN n)).vol:=by
  rw [Valid] at h
  have a:=raise_level h.2
  have b:=telescope h.1
  have c:=two_pow_pos r
  have d:2^(r+1)+2≤level (stepN n)-5:=by rw [Nat.pow_succ];omega
  have w:=le_trans (mul_le_mul_left (span n) d) (Nat.le_of_add_right_le b)
  have v:=le_trans (mul_le_mul_right _ (Nat.le_succ (odd (stepN n)).l)) w
  let x:=odd (stepN n)
  have g:=spec (n:=stepN n) h.1
  have y:=g.core.density (fun i z=>(g.oddBounds i z).1)
  rw [←g.oddSquare.agrees] at y
  apply Nat.le_of_mul_le_mul_left _ (show 0<level n by have:=h.1.1;omega)
  rw [Nat.mul_add,Nat.mul_left_comm,Nat.mul_left_comm (level n)]
  apply le_trans (mul_le_mul_left _ y)
  rw [Nat.mul_add]
  apply Nat.add_le_add_left
  rw [←Nat.mul_assoc,Nat.mul_comm _ x.l]
  exact mul_le_mul_right _ v

theorem loss (h:Valid n r):(2^r+1)*(deck n r).vol≤2*2^r*count (deck n r).q (deck n r).l:=by
  induction r generalizing n with
  | zero=>exact le_refl _
  | succ r ih=>
    have a:=oneLoss h
    rw [Nat.add_mul,Nat.add_mul] at a
    let x:=odd (stepN n)
    have b:(2^(r+1)+1)*x.vol≤2*(2^r+1)*count x.q x.l:=by
      rw [Nat.pow_succ,Nat.mul_add,Nat.add_mul,Nat.add_mul,Nat.mul_one,Nat.one_mul,
        Nat.mul_comm (2^r) 2]
      rw [Nat.pow_succ,Nat.mul_comm (2^r) 2] at a
      unfold x;omega
    rw [Valid] at h
    rw [deck,merge];dsimp only
    rw [glued_count,←Nat.mul_assoc]
    apply le_trans (mul_le_mul_right _ b)
    apply le_trans _ (le_trans (mul_le_mul_left (2*count x.q x.l) (ih h.2)) ?_)
    · exact le_of_eq (by ac0)
    exact le_of_eq (by unfold x;rw [Nat.pow_succ];ac0)

theorem half (h:Valid n r):(deck n r).vol≤2*count (deck n r).q (deck n r).l:=by
  apply Nat.le_of_mul_le_mul_left _ (two_pow_pos r)
  rw [←Nat.mul_assoc,Nat.mul_comm _ 2]
  exact le_trans (mul_le_mul_right _ (Nat.le_succ _)) (loss h)



theorem lengths (n r:Nat):(deck n r).l+1≤width n r ∧ width n r≤bits n r:=by
  induction r generalizing n with
  | zero=>exact ⟨le_refl _,Nat.le_succ _⟩
  | succ r ih=>
    rw [width,bits,Nat.mul_comm (bits ..)]
    have a:=ih (stepN n)
    refine ⟨?_,le_trans (mul_le_mul_left _ a.2) (Nat.le_add_left ..)⟩
    change (odd (stepN n)).l+(deck (stepN n) r).l+1≤((odd (stepN n)).l+1)*width (stepN n) r
    rw [Nat.succ_mul]
    have:=Nat.le_mul_of_pos_right (odd (stepN n)).l (show 0<width (stepN n) r by omega)
    omega

theorem count_bits (h:Valid n r) (z:1024≤(axisBudget n).log2):
    4*(cargo n r).g≤(axisBudget n).log2:=by
  have a:=lengths n r
  have v:=fit_bits h
  rw [level,step_budget] at v
  unfold Y logK at v
  change 4*(deck n r).l≤_;omega

theorem peak (h:Valid n r) (z:256*level n≤axisBudget n):
    (deck n r).vol≤(axisBudget n)^2:=by
  induction r generalizing n with
  | zero=>exact Nat.pow_pos (Nat.succ_pos _)
  | succ r ih=>
    have a:=separate h
    rw [Valid] at h
    have v:=(window (n:=stepN n) h.1).1
    have w:=ih h.2 (le_of_lt a)
    change (odd (stepN n)).vol*(deck (stepN n) r).vol≤_
    apply le_trans (mul_le_mul_left _ w)
    rw [Nat.pow_two,←Nat.mul_assoc,Nat.pow_two]
    apply le_trans (mul_le_mul_right _ v)
    rw [show 2*stepN n=128*axisBudget n by unfold stepN;omega, Nat.mul_right_comm]
    rw [Nat.mul_comm (128*axisBudget (stepN n))]
    exact mul_le_mul_left _ (by unfold level at z;omega)

theorem volume (h:Valid n r) (z:1024≤(axisBudget n).log2):
    (cargo n r).t≤(axisBudget n)^2:=by
  apply peak h
  rw [level,step_budget];unfold Y logK
  let g:=(axisBudget n).log2
  have H:4*(g+1)^2≤2^g:=power_volume (by unfold g;omega)
  have v:=mul_le_mul_left (g+1) (show 128≤g+1 by unfold g;omega)
  rw [Nat.pow_two] at H
  exact le_trans (by unfold g at *;omega:_≤2^g) (Nat.log2_self_le (Nat.ne_of_gt (Nat.succ_pos _)))

theorem odBits (p:0<n):od n*(axisBudget n).log2<axisBudget n:=by
  apply (Nat.pow_lt_pow_iff_right (by decide:1<2)).mp
  rw [Nat.mul_comm,Nat.pow_mul]
  have base:2^(axisBudget n).log2≤axisBudget n:=Nat.log2_self_le (Nat.ne_of_gt (Nat.succ_pos _))
  exact lt_of_le_of_lt ((pow_le_pow_left base _).via (largeAxes_logSpec _ p).seats) (axisBudget_above n)

theorem room {R:Nat} (h:Valid n R) (z0:1024≤(axisBudget n).log2) (p:0<n) {l:Nat} {r:Axes} (hl:l≤tail n)
    (j:∀i<l,r i≤4*axisBudget n):
    ((cargo n R).t*extent (lanes (2^(bits n R)) r) l)^3≤orders n^2:=by
  let L:=axisBudget n
  let g:=L.log2
  let u:=g+3
  let e:=bits n R
  have b:4*L≤2^u:=by
    have w:=logAbove L
    unfold u g;rw [show L.log2+3=L.log2+1+2 by omega,Nat.pow_add];omega
  have cap:extent (lanes (2^(bits n R)) r) l≤2^(l*(u+e)):=by
    rw [Nat.mul_comm,Nat.pow_mul,Nat.pow_add,Nat.mul_comm (2^u)]
    exact cap _ _ _ fun i z=>mul_le_mul_left _ (le_trans (j i z) b)
  have head:(cargo n R).t≤2^(2*(g+9)):=by
    apply le_trans (volume h z0)
    rw [Nat.mul_comm 2 (g+9),Nat.pow_mul]
    apply pow_le_pow_left
    have w:=logAbove L
    rw [show g+9=L.log2+1+8 by unfold g;omega,Nat.pow_add];exact le_trans (le_of_lt w) (Nat.le_mul_of_pos_right _ (two_pow_pos _))
  have lo:2^(L-1)≤2*n:=Nat.log2_self_le (Nat.ne_of_gt (mul_pos (by decide) p))
  have z:=pow_le_pow_left (le_trans lo (min_orders p)) 2
  rw [←Nat.pow_mul,Nat.mul_comm _ 2] at z
  have w:=pow_le_pow_left (mul_le_mul head cap) 3
  rw [←Nat.pow_add,←Nat.pow_mul,Nat.mul_comm _ 3] at w
  apply le_trans w
  apply le_trans _ z
  apply pow_le_pow_right (by decide)
  have base:2^g≤L:=Nat.log2_self_le (Nat.ne_of_gt (Nat.succ_pos _))
  have v:1024≤g:=z0
  have H:64*(g+1)^1≤2^g:=power_volume (by omega)
  rw [Nat.pow_one] at H
  have q:od n*g<L:=odBits p
  have b0:2*l≤od n+1:=by unfold tail lead at hl;omega
  have t:=mul_le_mul b0 (show 4*(u+e)≤5*g by
    have b1:=fit_bits h;rw [level,step_budget] at b1;unfold Y logK at b1; unfold e u g L;omega)
  have r0:8*(l*(u+e))≤5*(od n*g)+5*g:=by
    rw [show 8=2*4 from rfl,show 2*4*(l*(u+e))=2*l*(4*(u+e)) by ac0]
    exact t.via (by rw [Nat.succ_mul,Nat.mul_left_comm];exact le_refl _)
  omega

theorem fits (h:Valid n r) (z:1024≤(axisBudget n).log2) (p:0<n):(cargo n r).Fits n:=
  ⟨two_pow_pos _,agrees h,safe h,half h,le_trans (volume h z) (le_trans
    (pow_le_pow_left (Nat.le_add_right _ 2) 2)
    (pow_le_pow_right (by omega:0<axisBudget n+2) (by decide:2≤4))),room h z p⟩
end

section
variable {n r K:Nat}
def GoodCut (K:Nat):Prop:=∀p,K≤p→Ready p ∧ 1024≤Y p
def First (K n r:Nat):Prop:=last n r<K ∧ ∀j<r,K≤last n j
def scanK (K n:Nat):Nat→Nat
  | 0=>0
  | j+1=>let t:=scanK K n j
         if level (layer n t)<K then t else t+1
def fuel (K n:Nat):=scanK K n (axisBudget n)
theorem cutoff:∃K,GoodCut K:=by
  obtain ⟨K,z⟩:=ready.and ((log_growth 1024).mono
    (fun n e=>le_trans e (Nat.le_succ _):∀n,1024≤n.log2→1024≤Y n))
  exact ⟨K,fun _ e=>z e⟩

theorem prefix_valid (k:GoodCut K) (z:1024≤level n) (f:∀j<r,K≤last n j):
    Valid n r:=by
  induction r generalizing n with
  | zero=>exact z
  | succ r ih=>
    have a:=k (level n) (f 0 (Nat.succ_pos _))
    rw [Valid]
    exact ⟨a.1,ih (by rw [slide];omega) (fun j t=>f (j+1) (Nat.succ_lt_succ t))⟩

theorem scan_spec (K n j:Nat):
    scanK K n j≤j ∧ (∀i<scanK K n j,K≤last n i) ∧ (scanK K n j=j ∨ last n (scanK K n j)<K):=by
  induction j with
  | zero=>exact ⟨le_refl _,fun _ h=>False.elim (Nat.not_lt_zero _ h),Or.inl rfl⟩
  | succ j ih=>
    rw [scanK]
    rw [layer_last]
    split
    · exact ⟨by omega,ih.2.1,Or.inr (by assumption)⟩
    refine ⟨by omega,?_,Or.inl (by omega)⟩
    intro i u
    by_cases a:i=scanK K n j
    · rw [a];omega
    exact ih.2.1 i (by omega)
theorem firstFuel (k:GoodCut K) (z:1024≤level n):First K n (fuel K n):=by
  have t:=scan_spec K n (axisBudget n)
  refine ⟨?_,t.2.1⟩
  rcases t.2.2 with e|e
  · have a:=t.2.1
    rw [e] at a
    have d:=raise_level (prefix_valid k z a)
    have b:=Nat.lt_two_pow_self (n:=axisBudget n)
    rw [level,step_budget] at d
    unfold Y logK at d
    have v:=Nat.log2_le_self (axisBudget n);omega
  exact e
theorem valid (k:GoodCut K) (z:1024≤level n):Valid n (fuel K n):=
  prefix_valid k z (firstFuel k z).2
theorem positive (k:GoodCut K) (z:1024≤level n) (p:K≤level n):0<fuel K n:=by
  have a:=(firstFuel k z).1
  apply Nat.pos_of_ne_zero;intro u
  rw [u,last] at a;omega
end
end Pro9.B10.Q64.Grid63.Chain
end

section


open Nat (le_of_eq le_of_lt le_refl le_trans lt_of_le_of_lt lt_of_lt_of_le mul_le_mul
  mul_le_mul_left mul_le_mul_right mul_pos mul_two ne_of_gt pow_le_pow_left pow_le_pow_right
  two_pow_pos)
open OAI.PowerSaving AxisTensor Modulus RAM Bench Parcel
open DigitArith ReelKit Ty Spectral SumRing Festival Venue PlainAxis Dual
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000



namespace OAI.PowerSaving.RAM.Bench
noncomputable section
section
universe u
open Modulus Notch
open Lean.Grind Semiring CommSemiring Field
variable [F:Venue] {m:Bool}{ι:Type u}{b:Bench m ι}{l t n d a B s g:ι→Nat}{r o:ι→Axes}
variable [Quarter] [PhaseLaw] [Dual] [Reflect] [Venue.Char0]

namespace Grid
variable {K:ι→Nat} {κ:Type u} {c:Bench m κ} {f:κ→ι}

def root (t m d:Nat) (v:F.K):= v^(t/m)*knot (2^(d+1))

omit [Dual] [Reflect] [Venue.Char0] in
theorem rootPrim {t m d:Nat} {v:F.K} (pos:0<t) (odd:m%2=1) (sub:m∣t)
    (p:PrimRoot v t):PrimRoot (root t m d v) (m*2^d+m*2^d):=by
  have mp:0<m:=by omega
  have y:=p.pow_of_dvd (ne_of_gt (Nat.div_pos (Nat.le_of_dvd pos sub) mp)) (Nat.div_dvd_of_dvd sub)
  rw [Nat.div_div_self sub (ne_of_gt pos)] at y
  have b:Nat.R118Apart 2 m:=by unfold Nat.R118Apart;rw [Nat.gcd_rec,odd];rfl
  rw [←mul_two,Nat.mul_assoc,←Nat.pow_succ]
  exact coprime_mix y (knot_primitive _ (two_pow_pos _)) (b.pow_left _).symm

omit [Venue.Char0] in
theorem tone (j:b.Grid t g K o) (n0:b.PolyWord n) (d0:b.PolyWord d) (fit:∀i,d i+1≤K i):
    b.Tone t (fun i=>root (t i) (n i) (d i)):=by
  have y:=j.fetch (d0.add (.wc 1)) fit
  have G:=j.alphabet
  have z:=Tone.base G.degree G.pos y
    (fun _=>norm (two_pow_pos _) (knot_primitive _ (two_pow_pos _)).pow_eq_one)
    (fun _=>(knot_primitive _ (two_pow_pos _)).ne_zero (ne_of_gt (two_pow_pos _)))
  have x:=(Tone.letter G.degree G.pos).pow (G.degree.div n0)
  exact x.mul z
end Grid

end
end
end OAI.PowerSaving.RAM.Bench



namespace OAI.PowerSaving.RAM.Bench
section
universe u
variable [F:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {n:ι→Nat}

theorem witnessLoop {u:Ty} (h:b.PolyWord n)
    (σ:ι→Nat→Type) (enc:∀i j,σ i j→Cell u)
    (start:∃x:∀i,σ i 0,b.Computes u fun i=>enc i 0 (x i))
    (next:∀{κ:Type u} {c:Bench m κ} {f:κ→ι} {j:κ→Nat},c.FreeReads b f→c.FreeWord j→
      (∀k,j k<n (f k))→∀(x:∀k,σ (f k) (j k)),c.Now u (fun k=>enc (f k) (j k) (x k))→
      ∃y:∀k,σ (f k) (j k+1),c.Computes u (fun k=>enc (f k) (j k+1) (y k))):
    ∃z:∀i,σ i (n i),b.Computes u (fun i=>enc i (n i) (z i)):=by
  let α:=Σ d:During n,σ d.i d.j
  let p:α→ι:=fun a=>a.1.i
  let j:α→Nat:=fun a=>a.1.j
  let C:Bench m α:=(b.along p).extend (Ty.p w u) fun a=>(j a,enc (p a) (j a) a.2)
  have g:C.FreeReads b p:=⟨Can.first,Small.self _⟩
  have k:C.FreeWord j:=⟨Can.second.fst.toPoly _,h.small.during.reindex Sigma.fst⟩
  obtain ⟨x,X⟩:=start
  obtain ⟨y,Y⟩:=next g k (fun a=>a.1.hj) (fun a=>a.2) Can.second.snd
  let z (i:ι):∀d,d≤n i→σ i d:=fun d=>Nat.rec (motive:=fun r=>r≤n i→σ i r)
    (fun _=>x i) (fun r a ht=>y ⟨⟨i,r,ht⟩,a (Nat.le_of_lt ht)⟩) d
  let state i d:=if q:d≤n i then enc i d (z i d q) else u.pad
  have T i d (q:d≤n i):state i d=enc i d (z i d q):=dite_eq_left q
  have steps:(b.climbs n u state).Computes u (fun d=>state d.i (d.j+1)):=by
    let v:During n→α:=fun d=>⟨d,z d.i d.j (le_of_lt d.hj)⟩
    have e:(b.climbs n u state).FreeReads C v:=by
      refine ⟨Can.id.congr ?_,Small.self _⟩
      intro i
      exact congrArg (fun r=>(b.env i.i,i.j,r)) (T i.i i.j (le_of_lt i.hj))
    exact (Y.transfer e).congr fun i=>(T _ _ i.hj).symm
  exact ⟨fun i=>z i (n i) (le_refl _),(loop h state
    (X.congr fun i=>(T i 0 (Nat.zero_le _)).symm) steps).congr fun i=>T i _ (le_refl _)⟩
end
end OAI.PowerSaving.RAM.Bench



namespace Pro9.B10.Q64.Grid63
section
universe u
variable [F:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {n s d t K g:ι→Nat} {o:ι→Axes}
theorem budgetM (v:b.PolyWord n):b.PolyWord fun i=>axisBudget (n i):=by
  have w:=(WordIn.wc 2).mul v
  exact (w.logarithm w.small).add (.wc 1)
theorem overM (v:b.PolyWord n):b.PolyWord fun i=>over (n i):=
  (WordIn.wc 256).mul (((WordIn.wc 18).mul (v.add (.wc 2))).add (.wc 49))
theorem beatM (v:b.PolyWord n):b.PolyWord fun i=>groupDepth (n i):=
  (WordIn.wc 2).mul (((WordIn.wc 18).mul v).add (.wc 31))
theorem nextM (v:b.PolyWord n):b.PolyWord (fun i=>stepN (n i)):=(WordIn.wc 64).mul (budgetM v)
theorem widthM (v:b.PolyWord n):b.PolyWord (fun i=>(axes (n i)).l):=
  (lengthRead (budgetM v)).add (.wc 1)
omit F in
theorem slotFit {x s:Nat} (h:Ready (axisBudget (stepN x))) (p:axisBudget x≤s)
    (q:s≤128*axisBudget x):
    s≤(axes (stepN x)).vol ∧ (axes (stepN x)).vol≤256*s:=by
  have a:=(spec h).lower
  have b:=(spec h).upper
  unfold stepN at *
  omega

end
end Pro9.B10.Q64.Grid63

namespace Pro9.B10.Q64.Grid63.Chain
noncomputable section
section
universe u
variable [F:Venue] [Quarter] [PhaseLaw] {m:Bool} {ι:Type u} {b:Bench m ι} {n t r:ι→Nat}



abbrev partsTy:=Ty.p primeListTy (Ty.p Ty.w Ty.w)
def parts (n:Nat):Cell partsTy:=(primeListT (axes n),(odd n).vol,exponent n)

abbrev headerTy:=Ty.p partsTy (Ty.p (Ty.p Ty.w Ty.w) (Ty.p Ty.w Ty.w))
def head (n r:Nat):Cell headerTy:=
  (parts n,(bits n r,time n r),2^bits n r,(2^bits n r)^(axes n).l)

def range (n r:Nat):=extent (lanes (2^bits n r) (axes n).q) (axes n).l
def lamp (t n:Nat):=Grid.root t (odd n).vol (exponent n)
def lamps (t n:Nat) (v:F.K):Line:=
  let Y:=axes n
  fun j=>axisRoot (lamp t n v^2) (extent Y.q Y.l) (Y.q j)

structure Row (t n r:Nat) where
  f:Festival
  sound:Festival.sound (range n r) ((axes n).l*width n r) f
  beats:f.beats=time n r
  act:∀v,PrimRoot v t→∀x y:Line,(∀i<range n r,x i=y i)→∀i<range n r,
    f.go t v x i=grid (2^bits n r) (axes n).q (axes n).l (lamps t n v) y i

abbrev stateTy:=Ty.p headerTy rollTy
def packed {t n r:Nat} (x:Row t n r):Cell stateTy:=(head n r,roll t (range n r) x.f)

def Stored (b:Bench m ι) (t n r:ι→Nat):Prop:=
  ∃x:∀i,Row (t i) (n i) (r i),b.Computes stateTy fun i=>packed (x i)

omit [Quarter] [PhaseLaw] in
theorem partsM (v:b.PolyWord n) (good:∀i,Ready (axisBudget (n i))):
    b.Computes partsTy fun i=>parts (n i):=by
  have O:=evalOdd v good
  let c:=b.extend primeListTy fun i=>primeListT (odd (n i))
  have P:c.Now primeListTy (fun i=>primeListT (odd (n i))):=Can.second
  have N:c.PolyWord n:=v.transfer (.extend ..)
  have V:c.PolyWord (fun i=>(odd (n i)).vol):=⟨P.fst.snd.toPoly _,O.volume⟩
  have z:=(((WordIn.wc 2).mul N).sub (.wc 1)).div V
  have d:c.PolyWord (fun i=>exponent (n i)):=(z.logarithm z.small).add (.wc 1)
  have u:=d.pow2 (((WordIn.wc 128).mul (budgetM N)).small.mono fun i=>(spec (good i)).tailBounds.2)
  have A:=pushQ_moves (P.toPoly _) ⟨P.fst.fst.toPoly _,O.countB⟩ O.countB V u
  exact (Can.id.pair O.tape).pipe (A.pair (V.dry.pair d.dry))

omit F [Quarter] [PhaseLaw] in
theorem capacity {n r:Nat} (h:Ready (axisBudget n)) (v:Valid n r):
    (2^bits n r)^(axes n).l≤4*n:=by
  rw [←Nat.pow_mul]
  apply le_trans _ (axisBudget_pow _ (spec h).pos)
  apply pow_le_pow_right (by decide)
  have a:=fit_bits v
  rw [level,step_budget] at a
  rw [Nat.mul_comm]
  apply le_trans (mul_le_mul_left _ (show bits n r≤Y (axisBudget n)+2 by omega))
  change (size (axisBudget n)+1)*_≤_
  rw [Nat.succ_mul]
  have:=sizes h;omega

omit [Quarter] [PhaseLaw] in
theorem headM (v:b.PolyWord n) (good:∀i,Ready (axisBudget (n i))) (ok:∀i,Valid (n i) (r i))
    (d:b.PolyWord fun i=>bits (n i) (r i)) (w:b.PolyWord fun i=>time (n i) (r i)):
    b.Computes headerTy fun i=>head (n i) (r i):=by
  have S:=((WordIn.wc 4).mul v).small.mono fun i=>capacity (good i) (ok i)
  have B:=d.pow2 (S.mono fun _=>Nat.le_self_pow (Nat.ne_of_gt (Nat.succ_pos _)) _)
  have C:=((d.mul (widthM v)).pow2 (S.mono fun i=>le_of_eq (Nat.pow_mul ..))).congr
    fun i=>Nat.pow_mul ..
  exact (partsM v good).pair ((d.dry.pair w.dry).pair (B.dry.pair C.dry))

end
end

section
structure Slot (t K n:Nat):Prop where
  ready:Ready (axisBudget n)
  div:(odd n).vol∣t
  power:exponent n+1≤K
end

section
universe u
variable {n r i:Nat}

theorem top_level (n:Nat):level n+1≤batchOrder n:=by
  rw [level,step_budget,batchOrder,largeAxisLogBound]
  have s:=lmono (le_trans (show axisBudget n≤axisBudget n+2 from Nat.le_add_right ..)
    (Nat.le_self_pow (by decide:(2:Nat)≠0) _))
  unfold Y logK;omega

theorem slot (h:Valid n r) (j:i<r):
    Slot (deck n r).vol (batchOrder n) (stepN (layer n i)):=by
  obtain ⟨v,d,_⟩:=descend h (le_of_lt j)
  rw [show r-i=r-i-1+1 by omega] at v d
  rw [Valid] at v
  rw [deck] at d
  have a:=v.1
  refine ⟨a,Nat.dvd_trans (Nat.dvd_mul_right ..) d,?_⟩
  have b:=le_trans (spec (n:=stepN (layer n i)) a).tailBounds.2
      (show 128*level (layer n i)≤2*stepN (stepN (layer n i)) by unfold level stepN;omega)
  have e:=lmono b
  rw [Nat.log2_two_pow] at e
  have w:exponent (stepN (layer n i))+1≤level (layer n (i+1)):=by
    rw [layer_succ]
    exact Nat.succ_le_succ e
  exact le_trans w (le_trans (descend h j).2.2 (le_trans (Nat.le_succ _) (top_level _)))

end
end Pro9.B10.Q64.Grid63.Chain

namespace Pro9.B10.Q64.Grid63.Chain
noncomputable section
section
universe u
variable [F:Venue] [Quarter] [PhaseLaw] {m:Bool} {ι:Type u} {b:Bench m ι}
  {n t r K s g:ι→Nat} {o:ι→Axes}

omit [Quarter] [PhaseLaw] in
theorem metadataBounds (v:b.PolyWord fun i=>axisBudget (n i)) (ok:∀i,Valid (n i) (r i)):
    Small b.size (fun i=>2^bits (n i) (r i)) ∧ Small b.size (fun i=>time (n i) (r i)):=by
  have s:b.PolyWord (fun i=>stepN (n i)):=(WordIn.wc 64).mul v
  have a:b.PolyWord (fun i=>level (n i)):=budgetM s
  refine ⟨((Small.const _ 4).mul s.small).mono fun i=>?_,
    ((a.small.pow 13).mul (beatM (a.add (.wc 1))).small).mono fun i=>?_⟩
  · have u:=fit_bits (ok i)
    have p:0<stepN (n i):=Nat.mul_pos (by decide) (Nat.succ_pos _)
    exact le_trans (pow_le_pow_right (by decide:0<2) (show bits (n i) (r i)≤level (n i) by omega))
      (axisBudget_pow _ p)
  · have w:=raise_level (ok i)
    have y:=(descend (ok i) (le_refl _)).2.2
    rw [layer_last] at y
    apply le_trans (bound _ _)
    rw [Nat.mul_comm 13,Nat.pow_mul]
    exact mul_le_mul (pow_le_pow_left (by omega) _) (by unfold groupDepth;omega)

variable [Dual] [Reflect]
theorem access (j:b.Grid t g K o) (v:b.PolyWord n)
    (q:∀i,Slot (t i) (K i) (n i)) (ok:∀i,Valid (n i) (r i))
    (x:b.Now headerTy fun i=>head (n i) (r i)):
    b.PolyWord (fun i=>bits (n i) (r i)) ∧ b.PolyWord (fun i=>time (n i) (r i)) ∧
    b.FreeWord (fun i=>2^bits (n i) (r i)) ∧
    b.FreeWord (fun i=>(2^bits (n i) (r i))^(axes (n i)).l) ∧
    b.AxisCtx (fun i=>(axes (n i)).l) (fun i=>(axes (n i)).q) ∧
    b.PolyWord (fun i=>extent (axes (n i)).q (axes (n i)).l) ∧
    b.Tone t (fun i=>lamp (t i) (n i)) ∧
    (∀i u,PrimRoot u (t i)→PrimRoot (lamp (t i) (n i) u) ((axes (n i)).vol+(axes (n i)).vol)):=by
  let g i:=(q i).ready
  have h:=metadataBounds (budgetM v) ok
  have c:=(widthM v).small
  have u:=((WordIn.wc 4).mul v).small
  have P:b.PrimeListIn b.size fun i=>axes (n i):=
    ⟨x.fst.fst.toPoly _,c,u.mono fun i=>le_of_lt (spec (g i)).upper,c⟩
  have O:b.PolyWord fun i=>(odd (n i)).vol:=
    ⟨x.fst.snd.fst.toPoly _,u.mono fun i=>le_trans
      (Nat.le_mul_of_pos_right _ (two_pow_pos _)) (le_of_lt (spec (g i)).upper)⟩
  have D:b.PolyWord fun i=>exponent (n i):=
    ⟨x.fst.snd.snd.toPoly _,j.cap.mono fun i=>le_trans (Nat.le_of_succ_le (q i).power)
      (le_of_lt Nat.lt_two_pow_self)⟩
  obtain ⟨A,V⟩:=axesRead P x.fst.fst fun i=>(spec (g i)).square
  exact ⟨⟨x.snd.fst.fst.toPoly _,h.1.mono fun _=>le_of_lt Nat.lt_two_pow_self⟩,
    ⟨x.snd.fst.snd.toPoly _,h.2⟩,⟨x.snd.snd.fst.toPoly _,h.1⟩,
    ⟨x.snd.snd.snd.toPoly _,u.mono fun i=>capacity (g i) (ok i)⟩,
    A,(V.grain _).congr fun i=>(spec (g i)).square.agrees,
    j.tone O D (fun i=>(q i).power),
    fun i _ p=>Grid.rootPrim (j.alphabet.pos i) (spec (g i)).parity (q i).div p⟩

variable [Venue.Char0]



theorem advance (j:b.Grid t g K o) (v:b.PolyWord fun i=>axisBudget (n i))
    (q:∀i,Slot (t i) (K i) (stepN (n i))) (ok:∀i,Valid (stepN (n i)) (r i))
    (x:∀i,Row (t i) (stepN (n i)) (r i))
    (st:b.Now stateTy fun i=>packed (x i)):
    b.PolyWord (fun i=>bits (n i) (r i+1)) ∧ b.PolyWord (fun i=>time (n i) (r i+1)) ∧
    b.PolyWord (fun i=>2^bits (n i) (r i+1)) ∧
    ∀{κ:Type u} {c:Bench m κ} {f:κ→ι} {s:κ→Nat},c.FreeReads b f→c.FreeWord s→
      (∀i,axisBudget (n (f i))≤s i ∧ s i≤128*axisBudget (n (f i)))→
      c.Plates (fun i=>t (f i)) s (fun i=>2^bits (n (f i)) (r (f i)+1))
        (fun i=>time (n (f i)) (r (f i)+1)) (fun i=>width (n (f i)) (r (f i)+1)):=by
  let a i:=stepN (n i)
  let X i:=axes (a i)
  let l i:=(X i).l
  let W i:=bits (a i) (r i)
  have u:b.PolyWord a:=(WordIn.wc 64).mul v
  obtain ⟨d,D,B,C,A,TapeVol,Z,g⟩:=access j u q ok st.fst
  have E i:(2^W i)^l i*256=2^bits (n i) (r i+1):=by
    rw [bits,Nat.pow_add,Nat.pow_mul,Nat.mul_comm];rfl
  refine ⟨(WordIn.wc 8).add (d.mul (A.high.grain _)),overM D,
    ((C.grain _).mul (.wc 256)).congr E,?_⟩
  intro κ c f s T w band
  have R:c.PolyReads b f:=⟨T.1.toPoly _,T.2⟩
  have F:=j.move T
  have fit i:=slotFit (q (f i)).ready (band i).1 (band i).2
  have H i:=spec (q (f i)).ready
  have p i:0<l (f i):=Nat.succ_pos _
  have lo i:0<width (a (f i)) (r (f i)):=le_trans (Nat.succ_pos _) (lengths ..).1
  have hi i:=(lengths (a (f i)) (r (f i))).2

  let N i:=(2^W (f i))^l (f i)
  let M i:=extent (X (f i)).q (l (f i))
  let y i:=lamp (t (f i)) (a (f i))
  let Q i:=N i/2
  have e i:M i≤256*s i:=by unfold M;rw [←(H i).square.agrees];exact (fit i).2
  have sp i:0<s i:=le_trans (Nat.succ_pos _) (band i).1
  have root i v (h:PrimRoot v (t (f i))):PrimRoot (y i v) (M i+M i):=by
    unfold M;rw [←(H i).square.agrees];exact g (f i) v h
  have L:c.PolyWord M:=draw R TapeVol
  have K:=C.transfer T
  have V:=(WordIn.wc 256).mul w
  have J:c.Staged (fun i=>t (f i)) (fun i=>range (a (f i)) (r (f i)))
      (fun i=>time (a (f i)) (r (f i))) (fun i=>width (n (f i)) (r (f i)+1))
      (fun i v=>grid (2^W (f i)) (X (f i)).q (l (f i)) (lamps (t (f i)) (a (f i)) v)):=by
    let P i:=(x (f i)).f
    have U:c.PolyWord (fun i=>(P i).beats):=(draw R D).congr fun i=>(x _).beats.symm
    refine ⟨P,⟨U,((K.grain _).mul L).congr (fun _=>(lanes_extent ..).symm),?_⟩,
      fun i=>(x _).sound,fun i=>(x _).beats,fun i=>(x _).act⟩
    exact (scanNow (t:=Ty.a columnTy) (n:=fun i=>(P i).beats)
      (x:=fun i k=>Tape.tab (range (a (f i)) (r (f i))) (header (t (f i)) ((P i).atBeat k)))
      (Moves.transfer st.snd T)).toPoly _
  have gap i:=pow_le_pow_right (by decide:0<2) (hi i)
  have G (neg:Bool):=Staged.gather neg (z:=fun i v=>y i v^2)
    (B.transfer T) (fun _=>two_pow_pos _) gap (A.transfer T) (fun i=>(H i).square.isles)
    F.level F.alphabet.pos K V e (fun i v h=>even_prim (root i v h)) J
  have Eq i:N i*(256*s i)=Q i*(2*(256*s i)):=by
    unfold Q
    have even:2∣N i:=by
      unfold N;rw [←Nat.pow_mul]
      have h:0<W (f i)*l (f i):=mul_pos (le_trans (lo i) (hi i)) (p i)
      rw [←Nat.sub_add_cancel h,Nat.pow_succ'];exact Nat.dvd_mul_right ..
    rw [←Nat.mul_assoc (N i/2),Nat.mul_comm _ 2,Nat.mul_div_cancel' even]
  have deck:c.Hall (fun i=>t (f i)) Q (fun i=>256*s i) M
      (fun i=>time (a (f i)) (r (f i))+2) (fun i=>width (n (f i)) (r (f i)+1))
      (fun i v=>y i v^2):=by
    refine ⟨(K.div (.wc 2)).grain _,V.grain _,L,fun i=>(A.good _).extent_pos,e,
      fun i=>mul_pos (p i) (lo i),?_,Staged.twins _ ((G false).reframe Eq) e,
      Staged.twins _ ((G true).reframe Eq) e⟩
    intro i
    rw [←Eq,width,Nat.mul_comm (span _),Nat.pow_mul]
    exact (pow_le_pow_left (gap i) _).via (Nat.le_mul_of_pos_right _ (mul_pos (by decide) (sp i)))
  intro z Y hz
  have P:=deck.plates 256 (by decide) F.alphabet F.quarter (w.grain _) sp
    (fun i=>by unfold M;rw [←(H i).square.agrees];exact (fit i).1)
    ⟨Z.up.move R,Z.down.move R,fun i=>Z.mirror (f i)⟩ Y root hz
  exact P.reframe fun i=>by rw [←Eq,←Nat.mul_assoc,E]

omit [Venue.Char0] in
theorem forge (j:b.Grid t g K o) (v:b.PolyWord n) (q:∀i,Slot (t i) (K i) (n i))
    (ok:∀i,Valid (n i) (r i))
    (d:b.PolyWord fun i=>bits (n i) (r i)) (w:b.PolyWord fun i=>time (n i) (r i))
    (leaf:∀{c:Bench m ι},c.FreeReads b id→
      let l i:=(axes (n i)).l
      let s (i:During l):=(axes (n i.i)).q i.j
      (c.scan l).FreeWord s→
      (c.scan l).Plates (fun i=>t i.i) s (fun i=>2^bits (n i.i) (r i.i))
        (fun i=>time (n i.i) (r i.i)) (fun i=>width (n i.i) (r i.i))):
    Stored b t n r:=by
  let S i:=head (n i) (r i)
  let c:=b.extend headerTy S
  let E:=FreeReads.extend b (t:=headerTy) S
  have H:=headM v (fun i=>(q i).ready) ok d w
  have F:=j.move E
  obtain ⟨_,D,B,C,A,TapeVol,Z,g⟩:=access F (v.transfer E) q ok Can.second
  let L i:=(axes (n i)).l
  have J:=PolyReads.scan c L
  have V:(c.scan L).Tone (fun i=>t i.i) (fun i=>lamp (t i.i) (n i.i)):=
    ⟨Z.up.move J,Z.down.move J,fun i=>Z.mirror i.i⟩
  have idx:=(draw J TapeVol).div (A.part.grain _)
  have R:=V.pow (idx.mul idx)
  have u:=leaf E A.part R (fun i v hv=>by
    have H:=spec (q i.i).ready
    have y:=g i.i v hv
    rw [H.square.agrees] at y
    rw [←powStride,Nat.mul_comm _ 2,powStride]
    exact axisRoot_primitive H.square.isles (even_prim y) i.j i.hj)
  have G:=Staged.placeAll (z:=fun i=>lamps (t i) (n i)) (a:=fun i=>width (n i) (r i))
    B (fun _=>two_pow_pos _) A F.level F.alphabet.pos C.small D
    (u.rewrite (fun _=>rfl) (fun i v _ x k _=>by
      simp only [lamps,axisRoot,←powStride,Nat.mul_comm _ 2]))
  obtain ⟨x,X,s,p,a⟩:=G
  exact ⟨fun i=>⟨x i,s i,p i,a i⟩,(Can.id.pair H).pipe (Can.second.pair X.rows)⟩

theorem base (j:b.Grid t g K o) (v:b.PolyWord n)
    (q:∀i,Slot (t i) (K i) (n i)) (endcap:∀i,level (n i)+1≤K i)
    (ok:∀i,Valid (n i) 0):
    Stored b t n (fun _=>0):=by
  refine forge j v q ok (.wc 2) (beatM ((budgetM (nextM v)).add (.wc 1))) ?_
  intro c E l s w
  have f:=(FreeReads.scan c l).next E
  have F0:(c.scan l).PolyReads b During.i:=⟨f.1.toPoly _,f.2⟩
  have D:=draw F0 ((budgetM (nextM v)).add (.wc 1))
  have Z:=j.move f
  intro z T p
  refine Z.base (w.grain _) (fun i=>le_trans (Nat.succ_pos _) (band (q i.i).ready _ i.hj).1)
    D ?_ (fun i=>endcap _) T p
  intro i
  have w:=lmono (show s i≤2*stepN (n i.i) by
    have:=(band (q i.i).ready i.j i.hj).2
    unfold s stepN;omega)
  rw [axisBudget,Nat.log2_two_mul (Nat.ne_of_gt (show 0<s i from le_trans (Nat.succ_pos _) (band (q i.i).ready _ i.hj).1))]
  exact Nat.succ_le_succ (Nat.succ_le_succ w)

end
end

section



def stage (n r k:Nat):=stepN (layer n (r-k))
section
variable {n r k:Nat}
theorem stageSlot (h:Valid n (r+1)) (k:Nat):Slot (deck n (r+1)).vol (batchOrder n) (stage n r k):=
  slot h (by omega:r-k<r+1)
theorem stageEnd (h:Valid n (r+1)):level (stage n r 0)+1≤batchOrder n:=by
  rw [stage,Nat.sub_zero,←layer_succ]
  exact le_trans (Nat.succ_le_succ (descend h (le_refl _)).2.2) (top_level _)
theorem stageValid (h:Valid n (r+1)) (e:k≤r):Valid (stage n r k) k:=by
  have s:=(descend h (by omega:r-k+1≤r+1)).1
  rw [layer_succ,show r+1-(r-k+1)=k by omega] at s
  exact s
theorem stageNext (n:Nat) (e:k<r):stage n r k=stepN (stage n r (k+1)):=by
  unfold stage;rw [show r-k=r-(k+1)+1 by omega,layer_succ]
end

universe u
variable [F:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {n r k:ι→Nat}

end
end Pro9.B10.Q64.Grid63.Chain



namespace Pro9.B10.Q64.Grid63
section
universe u
variable [F:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {n:ι→Nat}

theorem mergeRead {x y:ι→PrimeList}
    (U:b.Now primeListTy fun i=>primeListT (x i))
    (V:b.Now primeListTy fun i=>primeListT (y i))
    (X:Small b.size (fun i=>(x i).l))
    (Y:Small b.size (fun i=>(y i).l))
    (room:Small b.size (fun i=>(x i).vol*(y i).vol)):
    b.Computes primeListTy fun i=>primeListT (Chain.merge (x i) (y i)):=by
  have h:b.FreeWord (fun i=>(x i).l):=⟨U.fst.fst.toPoly _,X⟩
  have k:b.FreeWord (fun i=>(y i).l):=⟨V.fst.fst.toPoly _,Y⟩
  have w:=(h.add k).grain b.size
  refine (w.dry.pair (Can.wmul (U.fst.snd.toPoly _) (V.fst.snd.toPoly _) room)).pair
    (tab (t:=Ty.w) w (fun i=>glue (x i) (y i)) ?_)
  let E:=FreeReads.scan b (fun i=>(x i).l+(y i).l)
  have a:=h.transfer E
  have j:=scanIndex (h.add k)
  have u:=pick_all (t:=Ty.w) (n:=fun i=>(x i.i).l) (fun i=>(x i.i).q) (Moves.transfer U.snd E) j
  have w:=pick_all (t:=Ty.w) (n:=fun i=>(y i.i).l) (fun i=>(y i.i).q) (Moves.transfer V.snd E) (j.sub a)
  refine ((Can.branch (j.cmp a).toMoves w u).congr ?_).toPoly _
  intro i
  have v:i.j<(x i.i).l+(y i.i).l:=i.hj
  by_cases z:i.j<(x i.i).l
  · simp [glue,z]
  · simp [glue,z,show i.j-(x i.i).l<(y i.i).l by omega]

end
end Pro9.B10.Q64.Grid63

namespace Pro9.B10.Q64.Grid63.Chain
section
universe u
variable [F:Venue] {m:Bool} {ι:Type u} {b:Bench m ι}
  {n r k:ι→Nat}

omit F in
theorem levelPlus (n j:Nat):axisBudget (layer n j)≤axisBudget n+9*j:=by
  induction j with
  | zero=>exact le_refl _
  | succ j ih=>
    rw [layer_succ,step_budget,Nat.mul_succ]
    have t:=Nat.log2_le_self (axisBudget (layer n j))
    unfold Y logK;omega

theorem layerRead (v:b.PolyWord fun i=>axisBudget (n i)) (p:b.PolyWord r):
    b.PolyWord fun i=>axisBudget (layer (n i) (r i)):=by
  let a i k:=axisBudget (layer (n i) k)
  have s:=v.small.add ((Small.const _ 9).mul p.small)
  refine ⟨loop (t:=Ty.w) p a v.dry ?_,s.mono fun i=>levelPlus _ _⟩
  let C:=b.climbs r Ty.w a
  have w:C.PolyWord (fun i=>a i.i i.j):=⟨Can.second.snd,(s.reindex During.i).mono fun i=>
    le_trans (levelPlus _ _) (Nat.add_le_add_left (mul_le_mul_left _ (le_of_lt i.hj)) _)⟩
  exact (budgetM ((WordIn.wc 64).mul w)).dry.congr fun i=>by
    unfold a;rw [layer_succ];rfl




theorem deckRead (v:b.PolyWord fun i=>axisBudget (n i)) (p:b.PolyWord r)
    (ok:∀i,Valid (n i) (r i)):b.Computes primeListTy (fun i=>primeListT (deck (n i) (r i))):=by
  let x n j:=primeListT (deck n j)
  let state i k:=x (layer (n i) (r i-k)) k
  have h i:state i (r i)=x (n i) (r i):=by unfold state;rw [Nat.sub_self];rfl
  refine (loop p (t:=primeListTy) state ?_ ?_).congr h
  · exact ((Can.wc 0).pair (Can.wc 1)).pair (tab (t:=Ty.w) (.wc 0) (fun _ _=>0) (Can.wc 0))
  let c:=b.climbs r primeListTy state
  let f:=PolyReads.climbs b r state
  let k (i:During r):=r i.i-(i.j+1)
  let a (i:During r):=layer (n i.i) (k i)
  have e (i:During r):r i.i-i.j=k i+1:=by have:=i.hj;unfold k;omega
  have U:c.PolyWord fun i=>axisBudget (a i):=
    layerRead (draw f v) ((draw f p).sub ((climbIndex p state).add (.wc 1)))
  have valid (i:During r):Valid (a i) (i.j+1):=by
    have b:=(descend (ok i.i) (Nat.sub_le (r i.i) (i.j+1))).1
    rw [Nat.sub_sub_self i.hj] at b
    exact b
  have q:c.Now primeListTy (fun i=>state i.i i.j):=Can.second.snd
  let d (i:During r):=i.j
  have B:c.Now primeListTy (fun i=>x (stepN (a i)) (d i)):=q.congr fun i=>by
    unfold state;rw [e,layer_succ]
  let x i:=odd (stepN (a i))
  let y i:=deck (stepN (a i)) (d i)
  have v0:c.PolyWord fun i=>stepN (a i):=(WordIn.wc 64).mul U
  have h i:Ready (level (a i)) ∧ Valid (stepN (a i)) (d i):=valid i
  have T:=evalOdd v0 (fun i=>(h i).1)
  have L:=budgetM v0
  have S:Small c.size fun i=>(y i).l:=L.small.mono fun i=>by
    have m:=lengths (stepN (a i)) (d i)
    have w:=fit_bits (h i).2
    have u:=separate (valid i)
    change (deck (stepN (a i)) (d i)).l≤level (a i)
    omega
  have V:Small c.size fun i=>(y i).vol:=(L.small.pow 2).mono fun i=>
    peak (h i).2 (le_of_lt (separate (valid i)))
  let state i:=primeListT (x i)
  let D:=c.extend primeListTy state
  let e:=FreeReads.extend c (t:=primeListTy) state
  have back:c.PolyReads D id:=⟨Can.id.pair T.tape,Small.self _⟩
  have A:D.Now primeListTy (fun i=>primeListT (x i)):=Can.second
  have Y:D.Now primeListTy (fun i=>primeListT (y i)):=Moves.transfer B e
  exact pull back (mergeRead A Y T.countB S (T.volume.mul V))

theorem fuelRead (K:Nat) (v:b.PolyWord fun i=>axisBudget (n i)):
    b.PolyWord fun i=>fuel K (n i):=by
  let p i:=axisBudget (n i)
  let a i j:=scanK K (n i) j
  refine ⟨loop (t:=Ty.w) v a (.wc 0) ?_,v.small.mono fun i=>(scan_spec ..).1⟩
  let C:=b.climbs p Ty.w a
  let f:=PolyReads.climbs (t:=Ty.w) b p a
  have w:C.PolyWord (fun i=>a i.i i.j):=⟨Can.second.snd,(v.small.reindex During.i).mono fun i=>
    le_trans (scan_spec ..).1 (le_of_lt i.hj)⟩
  have y:=budgetM ((WordIn.wc 64).mul (layerRead (draw f v) w))
  exact (iteN (Decides.lt y (.wc K)) w (w.add (.wc 1))).dry.congr fun i=>by
    unfold a;rw [scanK];rfl

theorem prepare (v:b.PolyWord fun i=>axisBudget (n i)) (len:b.PolyWord r)
    (good:∀i,Valid (n i) (r i+1)) (pos:∀i,0<n i)
    (lo:∀i,1024≤(axisBudget (n i)).log2):
    ∃ (τ:Ty) (state:ι→Cell τ), b.Computes τ state ∧
      (b.extend τ state).Alphabet (fun i=>(cargo (n i) (r i+1)).q) (fun i=>(cargo (n i) (r i+1)).g)
        (fun i=>(cargo (n i) (r i+1)).t) ∧
      (b.extend τ state).FreeWord (fun i=>(cargo (n i) (r i+1)).t) ∧
      (b.extend τ state).PolyWord (fun i=>Notch.count (cargo (n i) (r i+1)).q (cargo (n i) (r i+1)).g):=by
  let x i:=deck (n i) (r i+1)
  let state i:=primeListT (x i)
  let C:=b.extend primeListTy state
  have R:=deckRead v (len.add (.wc 1)) good
  have T:C.Now primeListTy fun i=>primeListT (x i):=Can.second
  have P i:=fits (good i) (lo i) (pos i)
  have d:= (v.small.pow 2).mono fun i=>volume (good i) (lo i)
  have H:C.FreeWord (fun i=>(x i).l):=
    ⟨T.fst.fst.toPoly _,v.small.mono fun i=>by
      have t:=count_bits (good i) (lo i)
      have a:=Nat.log2_le_self (axisBudget (n i))
      change 4*(x i).l≤_ at t;omega⟩
  have A:C.PrimeListIn C.size x:=⟨T.toPoly _,H.small,d,H.small⟩
  obtain ⟨G,V⟩:=axesRead A T (fun i=>⟨(P i).order,(P i).safe.split⟩)
  have W:=walk_paid (V.grain _) G (fun i=>(P i).safe)


  have M:=(H.grain C.size).pow2 (G.span.mono fun i=>width_mask (P i).safe)
  let s:=Ty.p (Ty.p w w) walkTy
  let saved i:Cell s:=(((x i).vol,2^(x i).l),walk (x i).vol (x i).q (x i).l)
  let D:=b.extend s saved
  have Z:D.Now s saved:=Can.second
  have deg:D.FreeWord (fun i=>(x i).vol):=⟨Z.fst.fst.toPoly _,d⟩
  exact ⟨s,saved,(Can.id.pair R).pipe (((V.grain _).dry.pair M.dry).pair W),
    ⟨fun i=>(P i).safe,fun i=>(P i).order,deg.grain _,
      ⟨Z.fst.snd.toPoly _,M.small⟩,Z.snd.snd.snd.toPoly _⟩,
    deg,⟨Z.snd.snd.fst.toPoly _,G.span.mono fun i=>(P i).safe.count_le⟩⟩
end

noncomputable section
section
universe u
variable [F:Venue] [Quarter] [PhaseLaw] {m:Bool} {ι:Type u} {b:Bench m ι}
  {n t r K s g:ι→Nat} {o:ι→Axes}
variable [Dual] [Reflect] [Venue.Char0]



theorem rows
    (grid:b.Grid (fun i=>(deck (n i) (r i+1)).vol) (fun i=>(deck (n i) (r i+1)).l)
      (fun i=>batchOrder (n i)) (fun i=>(deck (n i) (r i+1)).q))
    (v:b.PolyWord fun i=>axisBudget (n i)) (len:b.PolyWord r)
    (ok:∀i,Valid (n i) (r i+1)):
    Stored b (fun i=>(deck (n i) (r i+1)).vol) (fun i=>stepN (n i)) r:=by
  let a i k:=stage (n i) (r i) k
  let T i:=(deck (n i) (r i+1)).vol
  have w:b.PolyWord (fun i=>a i 0):=(WordIn.wc 64).mul (layerRead v len)
  have start:=base grid w (fun i=>stageSlot (ok i) 0) (fun i=>stageEnd (ok i))
    (fun i=>stageValid (ok i) (Nat.zero_le _))
  have endEq:(fun i=>a i (r i))=(fun i=>stepN (n i)):=by
    funext i;unfold a;rw [stage,Nat.sub_self];rfl
  rw [←endEq]
  refine witnessLoop (u:=stateTy) len (fun i j=>Row (T i) (a i j) j) (fun _ _=>packed) start ?_
  intro κ c f j E w p x u
  have h i:=ok (f i)
  have R:c.PolyReads b f:=⟨E.1.toPoly _,E.2⟩
  have y:c.PolyWord (fun i=>a (f i) (j i+1)):=(WordIn.wc 64).mul
    (layerRead (draw R v) ((draw R len).sub ((w.grain _).add (.wc 1))))
  have eq:(fun i=>a (f i) (j i))=(fun i=>stepN (a (f i) (j i+1))):=
    funext fun i=>stageNext _ (p i)
  let State (d:κ→Nat):=∃x:∀i,Row (T (f i)) (d i) (j i),c.Now stateTy fun i=>packed (x i)
  have old:State (fun i=>a (f i) (j i)):=⟨x,u⟩
  rw [eq] at old
  obtain ⟨z,Z⟩:=old
  have J:=grid.move E
  obtain ⟨d,D,_,make⟩:=advance J (budgetM y)
    (fun i=>by rw [←stageNext _ (p i)];exact stageSlot (h i) _)
    (fun i=>by rw [←stageNext _ (p i)];exact stageValid (h i) (le_of_lt (p i))) z Z
  refine forge J y (fun i=>stageSlot (h i) _) (fun i=>stageValid (h i) (p i)) d D ?_
  intro C e l s u
  exact make ((FreeReads.scan C l).next e) u (fun i=>band (stageSlot (h i.i) _).ready _ i.hj)
end
end
end Pro9.B10.Q64.Grid63.Chain

namespace OAI.PowerSaving.RAM.Bench.Parcel.Cargo
theorem collar {n t:Nat}(h:t≤1024*(axisBudget n+2)^2):
    Pro9.B10.Sparse.height t+4≤batchOrder n:=by
  let y:=(axisBudget n+2)^2
  have a:y≤2^(y.log2+1):=le_of_lt Nat.lt_log2_self
  have u:t≤2^(10+(y.log2+1)):=by
    rw [Nat.pow_add]
    exact le_trans h (mul_le_mul_left _ a)
  have v:=Pro9.B10.Q64.lmono u
  rw [Nat.log2_two_pow] at v
  change t.log2-2+4≤y.log2+13+2
  omega
end OAI.PowerSaving.RAM.Bench.Parcel.Cargo



namespace Pro9.B10.Q64.Grid63.Chain
section
universe u
variable [F:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {n r:ι→Nat}
variable [Quarter] [PhaseLaw] [Dual] [Venue.Char0] [Reflect]
theorem deliver (h:Board b n)
    (len:(tiny m n).PolyWord r) (big:∀i,Valid (n i) (r i+1))
    (lo:∀i,1024≤(axisBudget (n i)).log2) (go:∀i,Open (n i)):
    ∃(τ:Ty)(state:ι→Cell τ),(tiny m n).Computes τ state ∧
      Cargo.Resources ((tiny m n).extend τ state) n (fun i=>cargo (n i) (r i+1)):=by
  let T:=tiny m n
  have w:T.PolyWord (Parcel.budget n):=⟨Can.first.toPoly _,Small.self _⟩
  obtain ⟨τ,state,save,A,level,chips⟩:=prepare w len big h.dims.pos lo
  let E:=FreeReads.extend T (t:=τ) state
  let C:=T.extend τ state
  have src:C.Now axisDataTy (fun i=>axisData (n i)):=Can.first.snd
  have cap:Small C.size (fun i=>2^batchOrder (n i)):=h.dims.batchPowOrderS
  have grid:C.Grid (fun i=>(cargo (n i) (r i+1)).t) (fun i=>(cargo (n i) (r i+1)).g)
      (fun i=>batchOrder (n i)) (fun i=>(cargo (n i) (r i+1)).q):=
    ⟨A,level,cap,src.snd.snd.snd.fst.toPoly _,LineComputes.const (src.snd.snd.fst.toPoly _)⟩

  have W:C.PolyWord (Parcel.budget n):=w.transfer E
  have a:C.PolyWord r:=len.transfer E
  obtain ⟨x,X⟩:=rows grid W a big
  let R i:=packed (x i)
  let B:=T.extend (Ty.p τ stateTy) fun i=>(state i,R i)
  have Q:B.FreeReads C id:=⟨Can.first.pair Can.second.fst,Small.self _⟩
  have src:B.Now stateTy R:=Can.second.snd
  have O:=grid.move Q
  obtain ⟨_,L,D,make⟩:=advance (b:=B) O (W.transfer Q)
    (fun i=>slot (big i) (Nat.succ_pos _)) (fun i=>by have y:=big i;rw [Valid] at y;exact y.2) x src
  have collar i:Pro9.B10.Sparse.height (cargo (n i) (r i+1)).t+4≤batchOrder (n i):=
    Cargo.collar (le_trans (volume (big i) (lo i)) (le_trans (pow_le_pow_left (Nat.le_add_right _ 2) 2)
      (Nat.le_mul_of_pos_left _ (by decide))))
  have load:T.Computes (Ty.p τ stateTy) (fun i=>(state i,R i)):=
    (Can.id.pair save).pipe (Can.second.pair X)
  refine ⟨Ty.p τ stateTy,_,load,fun i=>fits (big i) (lo i) (h.dims.pos i),
    O,D,L,chips.transfer Q,collar,?_⟩
  intro q _
  exact make (FreeReads.scan B (fun i=>od (n i))) q (fun i=>by
    have h:=Parcel.allowance (h.dims.pos i.i) (go i.i) i.hj
    exact ⟨h.1,le_trans h.2 (mul_le_mul_right _ (by decide))⟩)
end

section
universe u
variable [F:Venue] [Quarter] [PhaseLaw] [Dual] [Venue.Char0] [Reflect]
theorem production {K:Nat} (k:GoodCut K):
    ∃L:Nat,∀m:Bool,Cargo.Produce.{u} L (fun n=>cargo n (fuel K n)) m:=by
  obtain ⟨U,ok⟩:=Parcel.admitted
  refine ⟨4*U+2^(K+1024),?_⟩
  intro m ι b n board big
  have go i:=ok (Nat.le_of_mul_le_mul_left
    (le_trans (le_trans (Nat.le_add_right ..) (big i)) (axisBudget_le _ (board.dims.pos i))) (by decide:0<4))
  have v i:K+1024≤(axisBudget (n i)).log2:=
    (Nat.le_log2 (by exact Nat.ne_of_gt (Nat.succ_pos _):axisBudget (n i)≠0)).mpr
      (le_trans (Nat.le_add_left ..) (big i))
  have a i:K+1024≤level (n i):=by rw [level,step_budget];unfold Y logK;have:=v i;omega
  have h i:=valid k (by have:=a i;omega:1024≤level (n i))
  have e i:fuel K (n i)-1+1=fuel K (n i):=Nat.sub_add_cancel
    (positive k (by have:=a i;omega) (by have:=a i;omega))
  have w:(tiny m n).PolyWord (fun i=>axisBudget (n i)):=⟨Can.first.toPoly _,Small.self _⟩
  have len:=(fuelRead K w).sub (.wc 1)
  have y:=deliver board len (fun i=>by rw [e];exact h i)
    (fun i=>by have:=v i;omega) go
  refine ⟨go,?_⟩
  simpa only [e] using y
end
end Pro9.B10.Q64.Grid63.Chain
end
end


section




open Nat (le_trans le_of_lt le_of_eq le_refl le_mul_of_pos_right mul_le_mul mul_le_mul_left
  mul_le_mul_right two_pow_pos pow_le_pow_left)
namespace Pro9.B10.Q64.Iterated
def lg (n:Nat):=if n≤1 then 0 else (n-1).log2+1
theorem lg_le {n a:Nat} : lg n≤a ↔ n≤2^a:=by
  unfold lg
  by_cases h:n≤1
  · rw [ite_eq_left h]
    exact ⟨fun _=>le_trans h (two_pow_pos _),fun _=>Nat.zero_le _⟩
  rw [ite_eq_right h]
  have u: n-1≠0:=by omega
  change (n-1).log2<a ↔ _
  rw [Nat.log2_lt u]
  omega

theorem sound (n:Nat):n≤2^lg n:=lg_le.mp (le_refl _)
theorem mono {m n:Nat} (h:m≤n):lg m≤lg n:=lg_le.mpr (le_trans h (sound n))
theorem descent {n:Nat} (h:1<n):lg n<n:=by
  have l:lg n≤n-1:=lg_le.mpr (by have:=Nat.lt_two_pow_self (n:=n-1);omega)
  omega
def star (n:Nat):Nat:=if n≤1 then 0 else star (lg n)+1
termination_by n
decreasing_by exact descent (by omega)
def prod (f:Nat→Nat) (n:Nat):Nat:=if n≤1 then 1 else f n*prod f (lg n)
termination_by n
decreasing_by exact descent (by omega)

def lower:=prod (fun n=>n-1)
theorem star_step {n:Nat} (h:1<n):star n=star (lg n)+1:=by
  rw [star,ite_eq_right (by omega)]
end Pro9.B10.Q64.Iterated
namespace Pro9.B10.Q64.Compact
set_option maxHeartbeats 1800000
export Pro9.B10.Q64.Iterated (lg lg_le sound mono descent star prod lower star_step)
theorem floor (x:Nat):x.log2≤lg x:=by
  have a:=lmono (sound x)
  rw [Nat.log2_two_pow] at a;exact a

theorem lower_step {x:Nat} (h:1<x):lower x=(x-1)*lower (lg x):=by
  unfold lower;rw [prod,ite_eq_right (by omega)]

def mass (x:Nat):=2^(66*star x)*lower x

theorem mass_step {x:Nat} (h:1<x):mass x=2^66*(x-1)*mass (lg x):=by
  rw [mass,star_step h,lower_step h,Nat.mul_succ,Nat.pow_add,mass]
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

private theorem bottom {x:Nat} (h:x≤1):mass x=1:=by
  unfold mass lower
  rw [star,prod,ite_eq_left h,ite_eq_left h]

theorem mass_pos (x:Nat):0<mass x:=by
  induction x using Nat.strongRecOn with
  | ind x ih=>
    by_cases h:1<x
    · rw [mass_step h]
      exact Nat.mul_pos (Nat.mul_pos (two_pow_pos _) (by omega)) (ih _ (descent h))
    rw [bottom (by omega)]
    decide

theorem mass_mono {x y:Nat} (h:x≤y):mass x≤mass y:=by
  induction y using Nat.strongRecOn generalizing x with
  | ind y ih=>
    by_cases p:1<x
    · have q:=Nat.lt_of_lt_of_le p h
      rw [mass_step p,mass_step q]
      exact mul_le_mul (mul_le_mul_left _ (Nat.sub_le_sub_right h 1)) (ih _ (descent q) (mono h))
    rw [bottom (by omega)]
    exact mass_pos _

theorem quadratic : ∃B:Nat,∀x,mass x≤B*(x+1)^2:=by
  obtain ⟨N,cap⟩:=(far 2).and (log_growth.lift (exponential (2^66*4) 2))
  refine ⟨mass N,fun x=>?_⟩
  induction x using Nat.strongRecOn with
  | ind x ih=>
    by_cases h:x≤N
    · exact le_trans (mass_mono h) (le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
    obtain ⟨p,b⟩:=cap (by omega:N≤x)
    have r:lg x≤x.log2+1:=lg_le.mpr (le_of_lt Nat.lt_log2_self)
    have a:2^66*(lg x+1)^2≤x:=by
      apply le_trans (mul_le_mul_left _ (pow_le_pow_left (by omega : lg x+1≤2*(x.log2+1)) 2))
      rw [Nat.mul_pow,←Nat.mul_assoc]
      exact le_trans b (Nat.log2_self_le (by omega))
    rw [mass_step p]
    apply le_trans (mul_le_mul_left _ (ih _ (descent p)))
    apply le_trans _ (le_trans (mul_le_mul_left (mass N*(x-1)) a) ?_)
    · exact le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm])
    rw [Nat.mul_assoc, Nat.pow_two]
    exact mul_le_mul_left _ (mul_le_mul (by omega) (by omega))

def density (k:Nat):=mass (Y (Y k)-26)
def invoice (k:Nat):=(k*Y k*density k).sqrt+1

def scaleBill (t:Nat):=t*mass (lg t)
def penalty (n:Nat):=2^(32*(star n+1))

theorem density_mono {i j:Nat} (h:i≤j):density i≤density j:=
  mass_mono (Nat.sub_le_sub_right (ymono (ymono h)) _)

theorem invoice_mono {i j:Nat} (h:i≤j):invoice i≤invoice j:=
  Nat.succ_le_succ (sqrt_mono (mul_le_mul (mul_le_mul h (ymono h)) (density_mono h)))

theorem density_small (D:Nat):Tail fun k=>D*density k≤Y k:=by
  obtain ⟨B,b⟩:=quadratic
  refine ((yg.next log_growth).lift (exponential (D*B) 2)).mono ?_
  intro k h
  have p:0<Y (Y k):=ypos _
  apply le_trans (mul_le_mul_left D (le_trans (b (Y (Y k)-26))
      (mul_le_mul_left B (pow_le_pow_left (by omega:Y (Y k)-26+1≤Y (Y k)) 2))))
  rw [←Nat.mul_assoc]
  exact le_trans h (Nat.log2_self_le (Nat.ne_of_gt (ypos _)))

theorem density_pos (k:Nat):0<density k:=mass_pos _



theorem growth {A:Nat} (fee:A*226≤2^66*199):
    Tail fun k=>∀L,L≤2^(77*(8*Y (Y k)))→A*Y (Y k)*density L≤density k:=by
  refine ((yg.next yg) 226).mono ?_
  intro k p L h
  change 226≤Y (Y k) at p
  let x:=Y (Y k)-26
  have hi:200≤x:=by unfold x;omega
  have r:Y (Y k)=226+(x-200):=by unfold x;omega
  have child:Y (Y L)-26≤lg x:=by
    have e:=lmono h
    rw [Nat.log2_two_pow] at e
    have a:Y L≤2^18*x:=by change L.log2+1≤_;omega
    have b:=lmono (le_trans a (mul_le_mul_left _ (sound _)))
    rw [←Nat.pow_add,Nat.log2_two_pow] at b
    change (Y L).log2+1-26≤_
    omega
  change _≤mass x
  rw [mass_step (by omega:1<x)]
  apply mul_le_mul _ (mass_mono child)
  rw [r, show x-1=199+(x-200) by omega,Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add fee (mul_le_mul_right _ (by omega))


theorem invoice_one : invoice 1=2:=by
  unfold invoice density
  rw [bottom (by decide:Y (Y 1)-26≤1)];decide


def budgetRoot (n:Nat) := (mass (lg n)).sqrt

theorem gridBudget {n:Nat} (h:1<n.log2) {x:Nat} (p:x^2≤2*n.log2) :
    x≤budgetRoot n:=by
  have a:=floor n
  have b:=mass_pos (lg (lg n))
  have c:2*n.log2≤mass (lg n):=by
    rw [mass_step (by omega:1<lg n)]
    exact le_trans (by omega) (le_mul_of_pos_right _ b)
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_left (by decide:2≠0)).mp
    (Nat.lt_of_le_of_lt (le_trans p c) (sq_h _)))

theorem invoiceBudget {k n:Nat} (h:1<n.log2.log2) (q:k≤n.log2) :
    invoice k≤budgetRoot n+1:=by
  have a:=floor n
  have b:=le_trans (floor n.log2) (mono a)
  have c:1<n.log2:=Nat.lt_of_lt_of_le h (Nat.log2_le_self _)
  have w:=le_trans (ymono q) (Nat.succ_le_succ b)
  have price:Y k*density k≤mass (lg (lg n)):=by
    rw [mass_step (by omega:1<lg (lg n))]
    apply mul_le_mul (by omega) (mass_mono _)
    have t:=lmono (show Y k ≤ 2*lg (lg n) by omega)
    rw [Nat.log2_two_mul (by omega)] at t
    have:=floor (lg (lg n))
    change (Y k).log2+1-26≤_
    omega
  apply Nat.succ_le_succ
  apply sqrt_mono
  rw [Nat.mul_assoc,mass_step (by omega:1<lg n)]
  exact mul_le_mul (by omega) price
end Pro9.B10.Q64.Compact
end


section



open Nat (le_trans le_of_lt le_of_eq le_refl le_mul_of_pos_left le_mul_of_pos_right
  mul_le_mul mul_le_mul_left mul_le_mul_right pow_le_pow_left pow_le_pow_right two_pow_pos)
open OAI.PowerSaving RAM Bench ReelKit Spectral Modulus
namespace Pro9.B10.Q64.Compact
set_option maxHeartbeats 1500000

def rate (n:Nat):=n*(lower (lg n)).sqrt*2^(46*star n)
def Within (W:Nat→Nat):Prop:=∃C:Nat,∀n,0<n→W n≤C*rate n

private theorem radical (x:Nat): 0<(lower x).sqrt ∧ lower x≤4*(lower x).sqrt^2:=by
  have h:=sq_h (lower x)
  have s:0<(lower x).sqrt:=by
    have p:=mass_pos x
    unfold mass at p
    apply Nat.pos_of_ne_zero
    intro e
    rw [e] at h
    have f:lower x=0:=by omega
    rw [f,Nat.mul_zero] at p
    omega
  refine ⟨s,le_trans (le_of_lt h) ?_⟩
  rw [show 4=2^2 by decide,←Nat.mul_pow]
  exact pow_le_pow_left (by omega) _

private theorem finite {W:Nat→Nat} {C:Nat}
    (h:Tail fun n=>W n≤C*rate n):Within W:=by
  obtain ⟨N,paid⟩:=h
  have cap (k:Nat):∃B:Nat,∀n<k,W n≤B:=by
    induction k with
    | zero=>exact ⟨0,by omega⟩
    | succ k ih=>
      obtain ⟨D,t⟩:=ih
      refine ⟨D+W k,fun n hn=>?_⟩
      by_cases a:n=k
      · subst n;exact Nat.le_add_left ..
      exact le_trans (t _ (by omega)) (Nat.le_add_right ..)
  obtain ⟨D,t⟩:=cap N
  refine ⟨C+D,fun n hn=>?_⟩
  by_cases a:N≤n
  · exact le_trans (paid a) (mul_le_mul_right _ (Nat.le_add_right ..))
  have pos:0<rate n:=Nat.mul_pos (Nat.mul_pos hn (radical _).1) (two_pow_pos _)
  exact le_trans (t _ (by omega)) (le_trans (Nat.le_add_left ..) (le_mul_of_pos_right _ pos))

theorem collect {W:Nat→Nat} {P:Nat}
    (h:Tail fun n=>W n≤P*n*(2^(13*star n)*budgetRoot n)):Within W:=by
  apply finite (C:=2*P)
  refine (h.and (far 2)).mono ?_
  rintro n ⟨paid,hn⟩
  have root:budgetRoot n≤2*2^(33*star n)*(lower (lg n)).sqrt:=by
    apply (Nat.pow_le_pow_iff_left (by decide:2≠0)).mp
    apply le_trans (sq_l _)
    rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm (2^2),Nat.mul_assoc]
    exact mul_le_mul (pow_le_pow_right (by decide) (by rw [star_step hn];omega))
      (radical _).2
  apply le_trans paid
  apply le_trans (mul_le_mul_left _ (mul_le_mul_left _ root))
  unfold rate
  rw [show 46*star n=13*star n+33*star n by omega,Nat.pow_add]
  exact le_of_eq (by ac0)

def Prices (d:Nat→Nat):Prop:=
  ∀{f:Nat→Nat}, (∀n,n≤f n ∧ f n≤2*n) → ∀a b:CostWitness, Within ((batchPlan d).total a b f)

private theorem dominated {n:Nat} (hn:0<n):rate n≤n*mass n:=by
  have s:(lower (lg n)).sqrt≤lower (lg n):=
    le_trans (Nat.le_self_pow (by decide:2≠0) _) (sq_l _)
  have u:lower (lg n)≤lower n:=by
    by_cases p:1<n
    · rw [lower_step p]
      exact le_mul_of_pos_left _ (by omega)
    rw [show n=1 by omega]
    unfold lower
    rw [prod,ite_eq_left (by decide : lg 1 ≤ 1),prod,ite_eq_left (by decide)]
    exact le_refl _
  unfold rate mass
  rw [Nat.mul_assoc,Nat.mul_comm _ (lower n)]
  exact mul_le_mul_left _ (mul_le_mul (le_trans s u) (pow_le_pow_right (by decide)
    (mul_le_mul_right _ (by decide))))

theorem prepare [E:Venue] [Venue.Char0] {d:Nat→Nat} (r:Prices d):
    (batchPlan d).Preparation where
  order {N} h g:=by
    have ord : (batchPlan d).modulus = batchWorkModulus := rfl
    rw [ord]
    exact (h.batchWorkModulus_moves g).mono fun _=>Nat.le_add_right ..
  small N hn:=by
    obtain ⟨C,c⟩:=r (f:=id) (by simp [id,Nat.two_mul]) 0 0
    obtain ⟨B,b⟩:=quadratic
    have s:=Small.self N
    refine ((Small.const _ C).mul (s.mul ((Small.const _ B).mul ((s.add (.const _ 1)).pow 2)))).mono ?_
    intro i
    have e:=c (N i) (hn i)
    simp only [Plan.total,Nat.zero_add,Nat.add_zero,Nat.one_mul,id] at e
    exact le_trans (Nat.le_succ _) (le_trans e (mul_le_mul_left _
      (le_trans (dominated (hn i)) (mul_le_mul_left _ (b _)))))
end Pro9.B10.Q64.Compact
end


section
section
open Nat (le_of_eq le_of_lt le_trans lt_of_le_of_lt lt_of_lt_of_le mul_le_mul mul_le_mul_left
  mul_le_mul_right mul_pos pow_le_pow_left pow_le_pow_right two_pow_pos)
open OAI.PowerSaving AxisTensor Modulus RAM Bench Parcel
open DigitArith ReelKit Ty Spectral SumRing Festival Venue PlainAxis Dual
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace Pro9.B10.Q64.Grid63.Chain
section
open Compact (star)
variable {n r K:Nat}

theorem steps (cut:∀p,K≤p→Ready p ∧ 1024≤Y p) {x:Nat}
    (p:1024≤level n) (u:level n≤2^5*x) (f:∀j<r,K≤last n j):r≤star x:=by
  induction r generalizing x n with
  | zero=>exact Nat.zero_le _
  | succ r ih=>
    have a:=cut (level n) (f 0 (Nat.succ_pos _))
    have b:1<x:=by omega
    rw [Compact.star_step b]
    apply Nat.succ_le_succ
    apply ih (n:=stepN n) (by rw [slide];omega) _ (fun j t=>f (j+1) (Nat.succ_lt_succ t))
    rw [slide]
    have cap:Compact.lg (level n)≤5+Compact.lg x:=by
      apply Compact.lg_le.mpr
      rw [Nat.pow_add]
      exact le_trans u (Nat.mul_le_mul_left _ (Compact.sound x))
    have live:0<Compact.lg x:=by unfold Compact.lg;rw [ite_eq_right (by omega)];omega
    have v:=Compact.floor (level n)
    unfold Y logK;omega

end

end Pro9.B10.Q64.Grid63.Chain



open Pro9.B10.LineWalsh
set_option maxHeartbeats 2000000

namespace Pro9.B10.Q64.Grid63
section
variable {n N:Nat}
structure HighBudget (N:Nat):Prop where
  pos:0<N
  low:1024≤(axisBudget N).log2

theorem bits (h:HighBudget N):tail N*(axisBudget N).log2≤axisBudget N:=by
  have q:=Chain.odBits h.pos
  exact le_trans (mul_le_mul_right _ (Nat.sub_le ..)) (le_of_lt q)

end
end Pro9.B10.Q64.Grid63

namespace Pro9.B10.Q64.Grid63.Chain.Bill
section
open Compact (star budgetRoot gridBudget invoiceBudget)
variable {K n N:Nat}
def tree (K n:Nat):=Chain.cargo n (fuel K n)
def size (K n:Nat):=tail n*(tree K n).a
theorem raise (h:HighBudget N):1024≤level N:=by
  rw [level,step_budget];unfold Y logK;have:=h.low;omega

theorem widthCut (k:GoodCut K) (h:HighBudget N):size K N≤axisBudget N/3:=by
  have V:=valid k (raise h)
  have b:=fit_bits V
  have u:=(lengths N (fuel K N)).2
  rw [level,step_budget] at b
  have p:=h.low
  have v:3*(tree K N).a≤(axisBudget N).log2:=by
    change 3*width N (fuel K N)≤_;unfold Y logK at b;omega
  have a:=le_trans (mul_le_mul_left (tail N) v) (Grid63.bits h)
  rw [Nat.mul_left_comm] at a
  unfold size;omega

theorem time_bound (k:GoodCut K) (h:HighBudget N) (hi:N≤2*n):
    (tree K N).d≤groupDepth K*2^(13*star n):=by
  have b:=firstFuel k (raise h)
  have q:level N≤2^5*n:=by
    rw [level,step_budget];unfold Y logK
    have:=Nat.log2_le_self (axisBudget N);have:=axisBudget_le N h.pos;have:=h.pos;omega
  have c:=steps k (raise h) q b.2
  rw [Nat.mul_comm]
  exact le_trans (bound N (fuel K N)) (mul_le_mul
    (pow_le_pow_right (by decide) (mul_le_mul_left 13 c))
    (by have:=b.1;unfold groupDepth;omega))

def meter (K N:Nat):=2+groupDepth (reduced (batchOrder N))*Compact.invoice 1+
  2^(tree K N).g+(tree K N).d*(10+Pro9.B10.Sparse.height (tree K N).t+Compact.invoice (size K N))

theorem fareMeter (K N:Nat):(tree K N).fare Compact.invoice N=orders N*meter K N:=by
  unfold Cargo.fare meter size invoice
  dsimp only
  simp only [Nat.mul_add,Nat.mul_two,Nat.add_assoc]
  ac0


theorem overhead (k:GoodCut K) (h:HighBudget N)
    (y:1024≤n.log2.log2) (clip:axisBudget N≤n.log2+3):
    10+Pro9.B10.Sparse.height (tree K N).t≤4*(n.log2.log2+1) ∧
    groupDepth (reduced (batchOrder N))≤37*n.log2.log2:=by
  have a:axisBudget N+2≤2^(n.log2.log2+2):=by
    rw [Nat.pow_succ]
    have:=Nat.lt_log2_self (n:=n.log2)
    have:=Nat.log2_le_self n.log2;omega
  have b:=lmono (pow_le_pow_left a 2)
  rw [←Nat.pow_mul,Nat.log2_two_pow] at b
  have c:(tree K N).t.log2≤((axisBudget N+2)^2).log2:=
    lmono (le_trans (volume (valid k (raise h)) h.low) (pow_le_pow_left (Nat.le_add_right _ 2) 2))
  unfold Pro9.B10.Sparse.height groupDepth reduced batchOrder largeAxisLogBound
  omega


theorem meterBound (k:GoodCut K) (h:HighBudget N) (hi:N≤2*n)
    (y:1024≤n.log2.log2):
    meter K N≤128*groupDepth K*(2^(13*star n)*budgetRoot n):=by
  have z:1024≤n.log2:=le_trans y (Nat.log2_le_self _)
  have clip:axisBudget N≤n.log2+3:=by
    have v:=lmono hi
    unfold axisBudget
    rw [Nat.log2_two_mul (Nat.ne_of_gt h.pos)]
    rw [Nat.log2_two_mul (by have:=h.pos;omega)] at v
    omega
  obtain ⟨height,dep⟩:=overhead k h y clip
  have base:n.log2.log2+1≤budgetRoot n:=by
    apply gridBudget (by omega:1<n.log2)
    have q:1*(n.log2.log2+1)^2≤2^n.log2.log2:=power_volume (by omega)
    have:=Nat.log2_self_le (by omega:n.log2≠0);omega
  have mask:2^(tree K N).g≤budgetRoot n:=by
    apply gridBudget (by omega:1<n.log2)
    rw [←Nat.pow_mul]
    have r:4*(tree K N).g≤(axisBudget N).log2:=count_bits (valid k (raise h)) h.low
    exact le_trans (pow_le_pow_right (by decide) (by omega:_≤(axisBudget N).log2))
      (le_trans (Nat.log2_self_le (Nat.ne_of_gt (Nat.succ_pos _))) (by omega))
  have child:=invoiceBudget (k:=size K N) (by omega:1<n.log2.log2)
    (by have:=widthCut k h;omega)
  let D:=groupDepth K*2^(13*star n)
  have pay:=mul_le_mul (time_bound k h hi)
    (show 10+Pro9.B10.Sparse.height (tree K N).t+Compact.invoice (size K N)≤6*budgetRoot n by omega)
  have positive:0<D:=mul_pos (by unfold groupDepth;omega) (two_pow_pos _)
  have room:=Nat.le_mul_of_pos_left (budgetRoot n) positive
  rw [show 128*groupDepth K*(2^(13*star n)*budgetRoot n)=128*(D*budgetRoot n) by unfold D;ac0]
  rw [Nat.mul_left_comm] at pay
  change _≤6*(D*budgetRoot n) at pay
  unfold meter
  rw [Compact.invoice_one]
  omega

theorem terminalPrice (L:Nat) (f:Nat→Nat)(a b:CostWitness)
    (large:L≤axisBudget (f n)) (p:0<n) (lo:n≤f n) (hi:f n≤2*n):
    (Cargo.method L (tree K) Compact.invoice).total a b f n≤((a+1+b)*11)*(n*meter K (f n)):=by
  let N:=f n
  have u:=largeAxes_logSpec N (lt_of_lt_of_le p lo)
  have q:orders N≤8*n:=by have zz:orders N<4*N:=lt_of_le_of_lt (le_of_eq u.square.agrees.symm) u.upper;unfold N at *;omega
  have v:0<meter K N:=Nat.add_pos_left (Nat.add_pos_right _ (Nat.two_pow_pos _)) _
  have w:=Nat.le_mul_of_pos_right n v
  have x:=mul_le_mul_right (meter K N) q
  rw [Nat.mul_assoc 8] at x
  change (a+1+b)*(N+Cargo.traffic L (tree K) Compact.invoice N+1)≤_
  rw [Cargo.traffic,ite_eq_left large,fareMeter,Nat.mul_assoc]
  apply mul_le_mul_left
  change N+orders N*meter K N+1≤11*(n*meter K N)
  change N≤_ at hi
  omega

theorem capped (L:Nat) (k:GoodCut K) {f:Nat→Nat}
    (hf:∀n,n≤f n ∧ f n≤2*n) (a b:CostWitness):
    Compact.Within ((Cargo.method L (tree K) Compact.invoice).total a b f):=by
  apply Compact.collect (P:=(a+1+b)*11*(128*groupDepth K))
  refine (((far 1).and (log_growth L)).and
    ((log_growth.next log_growth) 1024)).mono ?_
  rintro n ⟨⟨e,p⟩,y⟩
  obtain ⟨lo,hi⟩:=hf n
  have v:n.log2≤axisBudget (f n):=le_trans (lmono (by omega:n≤2*f n)) (Nat.le_succ _)
  have z:HighBudget (f n):=⟨by omega,le_trans y (lmono v)⟩
  apply le_trans (terminalPrice (K:=K) L f a b (le_trans p v) e lo hi)
  apply le_trans (mul_le_mul_left _ (mul_le_mul_left _ (meterBound k z hi y)))
  exact le_of_eq (by ac0)
end
end Pro9.B10.Q64.Grid63.Chain.Bill
end

section


open OAI.PowerSaving RAM Bench ReelKit Spectral Modulus
open Pro9.B10.LineWalsh
open Parcel (Cargo)
namespace Pro9.B10.Q64.Compact
open Grid63.Chain.Bill (tree)
variable [F:Venue] [Venue.Char0] [Quarter] [PhaseLaw] [Dual] [Reflect]

theorem outer (run:Runs (fun k=>2^k*invoice k)):
    ∃ d:Nat→Nat, (∀m:Bool, FourierKernel.{0} (batchPlan d) m) ∧ Prices d:=by
  obtain ⟨K,k⟩:=Grid63.Chain.cutoff
  obtain ⟨L,prod⟩:=Grid63.Chain.production k
  refine ⟨Cargo.traffic L (tree K) invoice, ?_, ?_⟩
  · intro m
    exact Cargo.kernel (rate:=invoice) (prod m) run (fun _=>Nat.succ_pos _)
      (fun _ _ a=>invoice_mono a)
  · intro f hf a b
    exact Grid63.Chain.Bill.capped L k hf a b
end Pro9.B10.Q64.Compact
end
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving RAM Bench Ty ReelKit Spectral Modulus SumRing
open OAI.PowerSaving.RAM.Venue
open Pro9.B10 LineWalsh
namespace Pro9.B10.Q64.Compact.Cyclic68
noncomputable section
variable [F:Venue]
abbrev Vec := Nat → F.K

def cyclic (n : Nat) (x y : Vec) (j : Nat) : F.K :=
  SumRing.S (fun r => SumRing.S (fun s => if (r+s)%n=j then x r*y s else 0) n) n

theorem fold {n j : Nat} (hj : j<n) (x y : Vec) :
    cyclic n x y j = linearCoeff n x y j + linearCoeff n x y (j+n) := by
  unfold cyclic linearCoeff
  rw [←S_add]
  refine S_congr fun r hr => ?_
  rw [←S_add]
  refine S_congr fun s hs => ?_
  by_cases h : r+s<n
  · rw [Nat.mod_eq_of_lt h, ite_eq_right (by omega : ¬r+s=j+n), add_zero]
  rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h), Nat.mod_eq_of_lt (by omega : r+s-n<n),
    ite_eq_right (by omega : ¬r+s=j), plus_zero]
  split <;> split <;> first | rfl | omega

theorem beyond {n j : Nat} (hj : convLen n≤j) (x y : Vec) :
    linearCoeff n x y j = 0 := by
  unfold convLen at hj
  unfold linearCoeff
  refine (S_congr fun r hr => ?_).trans (S_zero n)
  refine (S_congr fun s hs => ?_).trans (S_zero n)
  exact ite_eq_right (by omega)

theorem foldPaid {ι : Type} {b : Bench true ι} {n : ι→Nat} {x y : ι→Vec}
    (hn : b.FreeWord n)
    (data : b.Now (a (c .both)) (fun i => Tape.tab (convLen (n i)) (linearCoeff (n i) (x i) (y i)))) :
    b.Moves n (a (c .both)) (fun i => Tape.tab (n i) (cyclic (n i) (x i) (y i))) := by
  let z (i : During n) := linearCoeff (n i.i) (x i.i) (y i.i)
  have E := FreeReads.scan b n
  have low := Can.pick (t:=c .both) (n:=fun d : During n => convLen (n d.i))
    z (data.transfer E) (scanIndex hn).toMoves (fun d => by have := d.hj; unfold convLen; omega)
  have high := pick_all (t:=c .both) (n:=fun d : During n => convLen (n d.i))
    z (data.transfer E) ((scanIndex hn).add (hn.transfer E))
  refine arrayNow hn _ ((low.add high).congr fun d => ?_)
  change z d d.j+(if d.j+n d.i<convLen (n d.i) then z d (d.j+n d.i) else (0 : F.K))=_
  rw [fold d.hj]
  split
  · rfl
  next h => rw [beyond (Nat.le_of_not_lt h)]


variable [Quarter] [PhaseLaw]
abbrev Input := p w (p sc (p (a (c .left)) (a (c .right))))
abbrev Job := Sizes × Vec × Vec
def load (d:Nat→Nat) (i : Job) : Input.Cell :=
  (i.1.val,knot ((batchPlan d).modulus (convLen i.1.val)),Tape.tab i.1.val i.2.1,Tape.tab i.1.val i.2.2)

theorem folded {d:Nat→Nat}
    (h:(batchPlan d).Task true convLen convLen Input .both
      (fun n (x:Vec×Vec)=>(n,knot ((batchPlan d).modulus (convLen n)),Tape.tab n x.1,Tape.tab n x.2))
      (fun n x=>linearCoeff n x.1 x.2)):
    (batchPlan d).Task true convLen id Input .both
      (fun n (x:Vec×Vec)=>(n,knot ((batchPlan d).modulus (convLen n)),Tape.tab n x.1,Tape.tab n x.2))
      (fun n x=>cyclic n x.1 x.2):=by
  let n (i:Job):=i.1.val
  let B:Bench true Job:=⟨n,Input,load d⟩
  have w:B.FreeWord n:=⟨Can.first.toPoly _,Small.self _⟩
  refine Pro9.B10.Sparse.hold h (fun e data=>?_)
  exact (foldPaid (n:=n) (x:=fun i:Job=>i.2.1) (y:=fun i:Job=>i.2.2) (w.transfer e) data).mono
    (fun i=>by unfold Plan.budget convLen;dsimp [n];omega)
end
end Pro9.B10.Q64.Compact.Cyclic68
end


section

open Pro9.B10 LineWalsh

open Nat (le_trans)
open OAI.PowerSaving RAM Bench Ty Modulus ReelKit Spectral SumRing
open Venue hiding cat
namespace Pro9.B10.Q64
namespace Fixed.Wrap
variable [F:Venue]
abbrev Vec := Compact.Cyclic68.Vec (F:=F)
def cyclic (n:Nat) (x y:Vec) (j:Nat) := Compact.Cyclic68.cyclic n x y j
end Fixed.Wrap
namespace Iterated.Wrap
abbrev Input := Compact.Cyclic68.Input
end Iterated.Wrap
end Pro9.B10.Q64
namespace Pro9.B10.Q64.Iterated.Audit
open Fixed
def segment63 : Nat→Nat→Nat
  | 0,_=>1
  | k+1,m=>(m-1)*segment63 k (lg m)

theorem segment63_eq (m:Nat):segment63 (star m) m=lower m:=by
  induction m using Nat.strongRecOn with
  | ind m ih=>
    unfold lower
    rw [prod]
    split
    · rw [star,ite_eq_left (by assumption),segment63]
    rename_i q
    have e:1<m:=by omega
    rw [star_step e,segment63,ih _ (descent e)]
    rfl

def product63 (n:Nat):=segment63 (star n-1) (lg n)
theorem product63_eq (n:Nat):product63 n=lower (lg n):=by
  unfold product63
  by_cases h:1<n
  · rw [star_step h,Nat.add_sub_cancel,segment63_eq]
  have p:lg n=0:=by unfold lg;rw [ite_eq_left (by omega)]
  rw [p,star,ite_eq_left (by omega),segment63]
  unfold lower;rw [prod,ite_eq_left (by decide)]

def cost63 (C E n:Nat):=C*n*(product63 n).sqrt*2^(E*star n)
noncomputable section
variable [F:Venue]
def pairInput (n:Nat) (r:F.K) (x:Wrap.Vec×Wrap.Vec):Wrap.Input.Cell :=
  (n,r,Tape.tab n x.1,Tape.tab n x.2)
end
end Pro9.B10.Q64.Iterated.Audit
namespace Pro9.B10.Q64.Iterated.Explicit
open Fixed
open Compact (Prices Within prepare)
open Audit (cost63 product63_eq pairInput)
theorem oneRadical (P s:Nat):
    P.sqrt * 2^(69*s) ≤ (P * 2^(138*s)).sqrt := by
  have b:(P.sqrt * 2^(69*s))^2 ≤ P * 2^(138*s) := by
    rw [Nat.mul_pow,show 138*s=(69*s)*2 by omega,←Nat.pow_mul]
    exact Nat.mul_le_mul_right _ (sq_l P)
  apply Nat.le_of_not_lt
  intro h
  exact Nat.not_le_of_lt (sq_h _) (Nat.le_trans (Nat.pow_le_pow_left h 2) b)

noncomputable section
variable [F:Venue] [Quarter] [PhaseLaw]
omit F [Quarter] [PhaseLaw] in
private theorem length_dvd_modulus (d:Nat→Nat) (N:Nat):N∣(batchPlan d).modulus N := by
  unfold Plan.modulus
  split
  · exact ⟨2*(batchPlan d).volume N*2^(batchPlan d).order N,by ac0⟩
  · exact Nat.dvd_refl _
def OutputAt (E:Nat) (d:Nat→Nat) (mode:Bool) (N L:Nat→Nat) {X:Type} (t:Ty) (cl:Paint)
    (load:Nat→F.K→X→t.Cell) (out:Nat→X→(Nat→F.K)) : Prop :=
  ∃(o:Prog false w w) (s:Prog mode t (a (c cl))) (C p:Nat),
    ∀ n, 0<n →
      let v:=exec o n
      let m:=v.val
      v.valid ∧ v.peak≤(n+2)^p ∧ m=(batchPlan d).modulus (N n) ∧
      0<m ∧ m<8*N n^3 ∧ N n∣m ∧ PrimRoot (knot m) m ∧ knot m^(m/N n)=knot (N n) ∧
        ∀ x, let z:=exec s (load n (knot m) x)
             z.valid ∧ z.peak≤(n+2)^p ∧ z.val=Tape.tab (L n) (out n x) ∧
             v.work+1+z.work+10*(n+2)≤(n+2)^p ∧
             v.work+1+z.work≤cost63 C E n
def AllAt (E:Nat) (d:Nat→Nat):Prop :=
  OutputAt E d false id id (p w (p sc (a (c .left)))) .left
      (fun n r (x:Wrap.Vec)=>(n,r,Tape.tab n x))
      (fun n x=>freq n (knot n) x) ∧
  OutputAt E d true convLen convLen Wrap.Input .both pairInput
      (fun n x=>linearCoeff n x.1 x.2) ∧
  OutputAt E d true convLen id Wrap.Input .both pairInput
      (fun n x=>Wrap.cyclic n x.1 x.2)

variable {E:Nat} {d:Nat→Nat} {mode:Bool} {N L:Nat→Nat} {X:Type} {t:Ty} {cl:Paint}
  {load:Nat→F.K→X→t.Cell} {out:Nat→X→(Nat→F.K)}

private theorem wireAt [Venue.Char0] (he:46≤E) (bounds:Prices d) (span:∀n,n≤N n ∧ N n≤2*n)
    (hk:lengthOnly.FreeWord fun i=>N (entry i))
    (task:(batchPlan d).Task mode N L t cl
      (fun n x=>load n (knot ((batchPlan d).modulus (N n))) x) out):
    OutputAt E d mode N L t cl load out:=by
  have prep:=prepare bounds
  let M i:=N (entry i)
  have pos (i:Sizes):0<M i:=le_trans i.2 (span _).1
  obtain ⟨s,b,p,r⟩:=Can.unfold_bound task
  obtain ⟨o,a,q,ho⟩:=Can.unfold_bound (prep.order hk pos)
  obtain ⟨C,bill⟩:=bounds span a b
  let P:=batchPlan d
  have g:Small entry M:=((Small.const _ 2).mul (Small.self _)).mono fun i=>(span _).2
  have total:Small entry (fun i=>P.total a b N (entry i)):=
    (Small.const _ (a+1+b)).mul (((prep.small M pos).trans g).add (.const _ 1))
  have u:=(Small.self entry).add (Small.const _ 2)
  obtain ⟨degree,cap⟩:=((total.add ((Small.const _ 10).mul u)).max (u.pow q)).max (u.pow p)
  refine ⟨o,s,C,degree,fun n hn=>?_⟩
  have h:max (max (P.total a b N n+10*(n+2)) ((n+2)^q)) ((n+2)^p)≤(n+2)^degree:=cap ⟨n,hn⟩
  obtain ⟨pair,pb⟩:=Nat.max_le.mp h
  obtain ⟨poly,qb⟩:=Nat.max_le.mp pair
  have v:=ho ⟨n,hn⟩
  obtain ⟨positive,bound⟩:=P.modulusBound (N n) (le_trans hn (span _).1)
  have div:=length_dvd_modulus d (N n)
  dsimp only
  erw [show (exec o n).val=P.modulus (N n) from v.result]
  refine ⟨v.valid,le_trans v.bound qb,rfl,positive,bound,div,knot_primitive _ positive,
    knot_factor positive div,fun x=>?_⟩
  have z:=r (⟨n,hn⟩,x)
  have tim:=(Nat.add_le_add (Nat.add_le_add_right v.time 1) z.time)
  have fee:a*(P.budget (N n)+1)+1+b*(P.budget (N n)+1)≤P.total a b N n:=by
    unfold Plan.total
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul];omega
  have paid:=le_trans tim fee
  refine ⟨z.valid,le_trans z.bound pb,z.result,le_trans (Nat.add_le_add_right paid _) poly,?_⟩
  rw [cost63,product63_eq,Nat.mul_assoc C n,Nat.mul_assoc C]
  exact le_trans (le_trans paid (bill n hn)) (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide:0<2) (Nat.mul_le_mul_right (Compact.star n) he))))

end
variable [F:Venue] [Venue.Char0] [Quarter] [PhaseLaw]
theorem transferAt {E:Nat} (he:46≤E) {d:Nat→Nat}
    (engine:∀mode:Bool, FourierKernel.{0} (batchPlan d) mode) (bounds:Prices d):AllAt E d:=by
  have straight:∀n:Nat,n≤id n ∧ id n≤2*n:=by simp [id,Nat.two_mul]
  have padded:∀n:Nat,n≤convLen n ∧ convLen n≤2*n:=
    fun n=>⟨by cases n <;> simp [convLen,Nat.two_mul],Nat.sub_le ..⟩
  have length:lengthOnly.FreeWord fun i=>convLen (entry i):=
    ((WordIn.wc 2).mul lengthOnly_word).sub (WordIn.wc 1)
  have right:=(engine true).paired
  refine ⟨wireAt he bounds straight lengthOnly_word (engine false).deliver,
    wireAt he bounds padded length right,wireAt he bounds padded length (Compact.Cyclic68.folded right)⟩

theorem fromRuns [Dual] [Reflect] {E:Nat} (he:46≤E)
    (run:Runs (fun k=>2^k*Compact.invoice k)):∃d:Nat→Nat,AllAt E d :=by
  obtain ⟨d,engine,prices⟩:=Compact.outer run
  exact ⟨d,transferAt he engine prices⟩
#print axioms fromRuns
end Pro9.B10.Q64.Iterated.Explicit
end


section
open Nat (le_of_lt le_trans le_refl two_pow_pos)

set_option maxHeartbeats 3200000
section
open Nat (le_of_lt le_trans mul_le_mul_left mul_le_mul_right le_refl two_pow_pos
  pow_le_pow_left)
open Pro8 Pro8.ListCode64 Pro8.Label.Panel
namespace Pro9.B10.Q64.Fixed.Tight
open SquarePanel




theorem binomial (x e n:Nat):x*(x+e)^n≤x*x^n+n*(e*(x+e)^n):=by
  induction n with
  | zero=>simp
  | succ n ih=>
    have t:=mul_le_mul_right (x+e) ih
    rw [Nat.add_mul, Nat.mul_assoc x, Nat.mul_assoc n,Nat.mul_assoc e,←Nat.pow_succ,
      Nat.mul_add (x*x^n)] at t
    have a:x*x^n≤(x+e)^(n+1):=by
      rw [Nat.pow_succ,Nat.mul_comm]
      exact Nat.mul_le_mul (pow_le_pow_left (Nat.le_add_right ..) _) (Nat.le_add_right ..)
    have b:=mul_le_mul_left e a
    rw [Nat.mul_comm (x*x^n) e] at t
    rw [Nat.pow_succ x,Nat.succ_mul,←Nat.mul_assoc x]
    rw [Nat.succ_eq_add_one] at t
    omega

end Pro9.B10.Q64.Fixed.Tight
end

section
open Nat (mul_le_mul_left mul_le_mul_right le_trans le_of_lt pow_le_pow_left le_refl
  two_pow_pos)
open Pro8 Pro8.ListCode64 Pro8.Label
namespace Pro9.B10.Q64.Fixed
open SquarePanel



def repairB:Nat:=256^2

end Pro9.B10.Q64.Fixed
end

section
open OAI.PowerSaving hiding Line

section
open OAI.PowerSaving.RAM Bench Ty
open Venue hiding cat start
section
open Pro8 Pro8.JointSelector Pro8.JordanTape Pro8.MixedLifts
open Nat (le_of_lt le_refl le_trans two_pow_pos pow_le_pow_left)
namespace Pro9.B10.Q64.Fixed.Joint
open SquarePanel
noncomputable section


inductive Kind where | walsh | sign | pencil
open Kind
def label:Kind→Nat | walsh=>0 | sign=>1 | pencil=>2
abbrev Job:=Kind×Nat

variable [σ:Venue]

variable {mode:Bool} {cl:Paint} {ι:Type} {d:Nat} {valid:Nat→Prop}
open Dot.Weave
def fromJobs (act:Job→Op) : Call.Plan Kind :=
  ⟨label,fun n=>if n=0 then walsh else if n=1 then sign else pencil,
   fun j=>by cases j <;> decide,fun j=>by cases j <;> rfl,act⟩

end
end Pro9.B10.Q64.Fixed.Joint
end

end

section
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing
open Venue hiding cat start
open Pro8.JointSelector Pro8.Bare Pro8.ChargedChart Pro8.MixedLifts
namespace Pro8.Mark204
noncomputable section
section
variable [σ:Venue]


def horner (P U:Op) (c:Nat):Nat→Op
  | 0=>P
  | j+1=>P + (Nat.cast c - Nat.cast j:σ.K)⁻¹ • (P * U * horner P U c j)

def downHit (f i:Nat):Op:=(1-lamp (flag f i))*hit f i
def downSector (f q i:Nat):Op:=S (fun j=>downHit f (i*q+j)) q

def tail (f q i c t:Nat):Op:=horner (ball f q i (c-t)) (sector f q i) c (c-t)

def combo (f q i:Nat):Op:=across (fun j=>hit f (i*q+j)) q
def parityLow (f q i:Nat):Op:=diag fun x=>(-1)^(mass f q i x)

def cross (f q i c _t:Nat):Op:=
  let r:=q-c-1
  let P:=ball f q i r
  combo f q i * horner P (sector f q i) r r * parityLow f q i *
    horner P (downSector f q i) r r



theorem reverseHorner (P U:Op) (c n:Nat):
    P*U*horner P U c n = horner P U c n*U*P:=by
  induction n with
  |zero=>rw [horner]
  |succ n ih=>
    rw [horner,left_distrib,right_distrib,right_distrib,Op.mul_smul,Op.smul_mul,Op.smul_mul]
    rw [ih,←mul_assoc (P*U) _ P, ←mul_assoc (P*U) _ U,ih]

def term (U:Op) (j:Nat):Op := ShortMark.scale 0 j • U^j
def part (U:Op) (t n:Nat):Op:=S (fun j=>term U (t+j)) n
theorem termZero (U:Op):term U 0=1:=by
  rw [term,ShortMark.scale,pow_zero,Op.smul_one]
theorem stepR (U:Op) (t:Nat):
    (Nat.cast t+1:σ.K)⁻¹ • (term U t * U) = term U (t+1):=by
  rw [term,term,ShortMark.extendScale,Nat.zero_add,pow_succ,Op.smul_mul,←Op.smul_mul_smul,mul_comm _ (ShortMark.scale 0 t)]
theorem stepL (U:Op) (t:Nat):
    (Nat.cast t+1:σ.K)⁻¹ • (U * term U t) = term U (t+1):=by
  rw [←stepR,term,Op.smul_mul,Op.mul_smul,ShortMark.power,pow_succ]
theorem partNext (U:Op)(t n:Nat):part U t (n+1)=term U t+part U (t+1) n:=by
  unfold part
  rw [Nat.add_comm n 1,Venue.cat,Venue.next,Venue.start,plus_zero,Nat.add_zero]
  simp only [Nat.add_assoc]

theorem moveUp {P:Nat→Op}{U:Op} (slide:∀s,P (s+1)*U=U*P s) (s t:Nat):
    term U t*P s=P (s+t)*term U t:=by
  simp only [term,Op.smul_mul,Op.mul_smul]
  apply congrArg (fun v:Op=>ShortMark.scale 0 t • v)
  induction t generalizing s with
  |zero=>rw [pow_zero,one_mul,mul_one,Nat.add_zero]
  |succ t ih=>
    rw [pow_succ,mul_assoc,←slide,←mul_assoc,ih,mul_assoc,
        show s+1+t=s+(t+1) by omega]

theorem moveDown {P:Nat→Op}{V:Op} (slide:∀s,P s*V=V*P (s+1)) (s t:Nat):
    P s*term V t=term V t*P (s+t):=by
  simp only [term,Op.smul_mul,Op.mul_smul]
  apply congrArg (fun v:Op=>ShortMark.scale 0 t • v)
  induction t with
  |zero=>rw [pow_zero,one_mul,mul_one,Nat.add_zero]
  |succ t ih=>
    rw [pow_succ,←mul_assoc,ih,mul_assoc,slide,←mul_assoc,Nat.add_assoc]
theorem tailUp {P:Nat→Op} {U:Op} (slide:∀s,P (s+1)*U=U*P s)
    (nest:∀s,P s*P (s+1)=P s) (s t n:Nat):
    term U t * horner (P s) U (t+n) n=P (s+t)*part U t (n+1):=by
  induction n generalizing t with
  |zero=>
    rw [horner,moveUp slide,part,Venue.next,Venue.start,plus_zero,Nat.add_zero]
  |succ n ih=>
    rw [horner,left_distrib,Op.mul_smul,←mul_assoc,←mul_assoc,moveUp slide,
      ShortMark.stepCoeff,mul_assoc (P (s+t)) _ U,mul_assoc (P (s+t)) _ (horner ..),
      ←Op.mul_smul,←Op.smul_mul,stepR,show t+(n+1)=t+1+n by omega,ih,
      ←mul_assoc,←Nat.add_assoc s t 1,nest,←left_distrib,←partNext]
theorem tailDown {P:Nat→Op} {V:Op} (slide:∀s,P s*V=V*P (s+1))
    (nest:∀s,P (s+1)*P s=P s) (s t n:Nat):
    horner (P s) V (t+n) n * term V t=part V t (n+1)*P (s+t):=by
  induction n generalizing t with
  |zero=>
    rw [horner,moveDown slide,part,Venue.next,Venue.start,plus_zero,Nat.add_zero]
  |succ n ih=>
    rw [horner,reverseHorner,right_distrib,Op.smul_mul,mul_assoc,moveDown slide,
      ShortMark.stepCoeff,←mul_assoc,mul_assoc (horner ..) V (term ..),
      ←Op.smul_mul,←Op.mul_smul,stepL,show t+(n+1)=t+1+n by omega,ih,
      mul_assoc,←Nat.add_assoc s t 1,nest,←right_distrib,←partNext]

end

section
variable [σ:Venue] {f i j n:Nat} {A B C:Op}

theorem commuteAdd (h:Commute A B) (k:Commute A C):Commute A (B+C):=by
  rw [Commute,left_distrib,right_distrib,h.eq,k.eq]

theorem hitLamp (hf:1≤f) (i:Nat):
    hit f i*lamp (flag f i)=void (flag f i)*hit f i:=by
  rw [hit,←show flag f i=2*f*i+f-1 from rfl,mul_assoc,←(flagLow hf i i).eq,←mul_assoc,flipLamp (flag f i),mul_assoc]

theorem returnPair {H:Op} (a:H*lamp i=void i*H) (g:H*H=1):
    lamp i*H*(void i*H)=lamp i ∧ void i*H*(lamp i*H)=void i:=by
  have b: H*void i=lamp i*H:=(Path.turn g a.symm).symm
  rw [←mul_assoc,mul_assoc _ H,b,←mul_assoc,lampSq,mul_assoc,g,mul_one,
    ←mul_assoc,mul_assoc _ H,a,←mul_assoc,voidSq,mul_assoc,g,mul_one]
  exact ⟨rfl,rfl⟩

theorem bitLaw {H:Op} (a:H*lamp i=void i*H) (g:H*H=1):
    let L:=lamp i
    let D:=void i
    let R:=L*H
    let T:=D*H
    let J:=refl i
    (1+R)*J*(1+T)=H*(1+R) ∧ (1+R)*J*(1+R)=J:=by
  dsimp only
  let L:=lamp i
  let D:=void i
  let R:=L*H
  let T:=D*H
  let J:=refl i
  have e:=raising a
  have x:R*J=R:=by
    change lamp i*H*((1-lamp i)-lamp i)=_
    rw [Op.mul_sub,Op.mul_sub,mul_one,e.2,opZero,opZero]
  have y:J*R= -R:=by
    change (void i-lamp i)*(lamp i*H)=_
    rw [←mul_assoc,Op.sub_mul,(litVoid _).2,lampSq,zero_sub,neg_mul]
  have z:J*T=T:=by
    change (void i-lamp i)*(void i*H)=_
    rw [←mul_assoc,Op.sub_mul,voidSq,(litVoid _).1,opZero]
  have u:R*T=L:=(returnPair a g).1
  have nil:R*R=0:=by
    change lamp i*H*(lamp i*H)=_
    rw [←mul_assoc,e.2,zero_mul]
  have w:H*R=D:=by rw [show R=lamp i*H from rfl,←mul_assoc,a,mul_assoc,g,mul_one]
  have p:R+T=H:=by
    change lamp i*H+void i*H=_
    rw [←right_distrib,litPlus,one_mul]
  have d:J+L=D:=minus_plus ..
  change (1+R)*J*(1+T)=H*(1+R) ∧ (1+R)*J*(1+R)=J
  rw [right_distrib,one_mul,x,left_distrib,mul_one,right_distrib,z,u,left_distrib,mul_one,w,
    left_distrib,mul_one,right_distrib,y,nil,add_zero,add_assoc J R (-R),
    add_comm R (-R),neg_add_cancel,add_zero]
  exact ⟨by rw [←p,←d];ac0,rfl⟩
end

end

section
variable [σ:Venue]
def endProduct (m q f r:Nat):Op:=S (fun i=>K r (2*f*(m*q)+2*r*i)*across (fun j=>low f (2*f*(i*q+j))) q) m
end

noncomputable section
section
variable [σ:Venue] {f i j n a:Nat} {A B C:Op}



def Site (f i:Nat) (A:Op):Prop:=∀{C:Op},Commute C (lamp (flag f i))→
  Commute C (Match.flip (flag f i))→Commute C (hit f i)→Commute C A

theorem Site.separate (hf:1≤f) (ne:i≠j) (x:Site f i A) (y:Site f j B):Commute A B:=
  y (x (lampLamp ..) (flagFlip hf ne.symm) (flagHit hf ne.symm)).symm
    (x (flagFlip hf ne).symm (flipFlip ..)
      ((flipFlip ..).mul_right (flipLow ..))).symm
    (x (flagHit hf ne).symm ((flipFlip ..).mul_right (flipLow ..)).symm (hitHit ..)).symm

def along (k n:Nat) (x:Nat→Op):Op:=across (fun i=>x (k+i)) n
def Factor (f:Nat) (x:Nat→Op):Prop:=∀i,Site f i (x i)

variable {x y:Nat→Op}

theorem Factor.times (g:Factor f x) (h:Factor f y):Factor f (fun i=>x i*y i):=fun i _ l u v=>
  (g i l u v).mul_right (h i l u v)

theorem acrossComm (h:∀i<n,Commute A (x i)):Commute A (across x n):=by
  induction n with
  | zero=>exact .one_right _
  | succ n ih=>exact (h n (by omega)).mul_right (ih fun _ ht=>h _ (by omega))

theorem alongTimes (hf:1≤f) (g:Factor f x) (h:Factor f y) (a n:Nat):
    along a n x * along a n y=along a n (fun i=>x i*y i):=by
  unfold along
  induction n with
  | zero=>rw [across,across,across,one_mul]
  | succ n ih=>
    have e:Commute (y (a+n)) (across (fun i=>x (a+i)) n):=
      acrossComm fun i hi=>Site.separate hf (show a+n≠a+i by omega) (h _) (g _)
    rw [across,across,across,exchange _ _ e.symm,ih]

theorem alongCongr (a n:Nat) (h:∀i,x i=y i):along a n x=along a n y:=by rw [funext h]
theorem alongOne (a n:Nat):along a n (fun _=>1)=1:=by
  unfold along
  induction n with
  | zero=>rfl
  | succ n ih=>rw [across,ih,one_mul]

def rise (f i:Nat):Op:=1+up f i
def fall (f i:Nat):Op:=1+downHit f i
def invertBit (f i:Nat):Op:=Match.flip (flag f i)
def phaseBit (f i:Nat):Op:=refl (flag f i)
theorem facUp (f:Nat):Factor f (up f):=fun _ _ l _ h=>l.mul_right h
theorem facDown (f:Nat):Factor f (downHit f):=fun _ _ l _ h=>((Commute.one_right _).sub_right l).mul_right h
theorem facRise (f:Nat):Factor f (rise f):=fun _ _ l u h=>commuteAdd (.one_right _) (facUp f _ l u h)
theorem facFall (f:Nat):Factor f (fall f):=fun _ _ l u h=>commuteAdd (.one_right _) (facDown f _ l u h)
theorem facInv (f:Nat):Factor f (invertBit f):=fun _ _ _ u _=>u
theorem facPhase (f:Nat):Factor f (phaseBit f):=fun _ _ l _ _=>((Commute.one_right _).sub_right l).sub_right l
theorem facHit (f:Nat):Factor f (hit f):=fun _ _ _ _ h=>h
def zeta (f q i:Nat):Op:=along (i*q) q (rise f)
def zetaD (f q i:Nat):Op:=along (i*q) q (fall f)
def complement (f q i:Nat):Op:=along (i*q) q (invertBit f)
theorem complementInv (hf:1≤f) (q i:Nat):complement f q i*complement f q i=1:=by
  unfold complement
  rw [alongTimes hf (facInv f) (facInv f)]
  exact (alongCongr _ _ (y:=fun _=>1) (fun _=>flipInv _)).trans (alongOne _ _)

theorem invertUp (f i:Nat):invertBit f i*up f i*invertBit f i=downHit f i:=by
  have h:Commute (Match.flip (flag f i)) (hit f i):=(flipFlip ..).mul_right (flipLow ..)
  unfold up downHit invertBit
  rw [←mul_assoc,flipLamp,mul_assoc,←h.eq,←mul_assoc,mul_assoc (void ..),flipInv,mul_one]
  rfl

theorem invertRise (f i:Nat):invertBit f i*rise f i*invertBit f i=fall f i:=by
  rw [rise,fall,left_distrib,mul_one,right_distrib,invertUp]
  exact congrArg (·+_) (flipInv _)

theorem flipZeta (hf:1≤f) (q i:Nat):complement f q i*zeta f q i*complement f q i=zetaD f q i:=by
  unfold complement zeta zetaD
  rw [alongTimes hf (facInv f) (facRise f),alongTimes hf ((facInv f).times (facRise f)) (facInv f)]
  exact alongCongr _ _ (invertRise f)

theorem phaseValue (g:Nat→Nat) (n t:Nat) (v:Line):
    across (fun i=>refl (g i)) n v t=
    (-1:σ.K)^Bill.total (fun i=>if t.testBit (g i) then 1 else 0) n * v t:=by
  induction n with
  | zero=>rw [across,Op.one_apply,(show ∀f, Bill.total f 0=0 from fun _=>rfl),pow_zero,one_mul]
  | succ n ih=>
    rw [across,Op.mul_apply,refl,void,Op.sub_apply,Op.sub_apply,Op.one_apply,Pi.sub_apply,Pi.sub_apply,
      lamp,diag_apply,lit,ih,(show ∀f,Bill.total f (n+1)=Bill.total f n+f n from fun _=>rfl)]
    cases t.testBit (g n)
    · simp [zero_mul,opZero]
    simp [one_mul,diagonal,sub_eq_add_neg,plus_zero,neg_mul,pow_succ,mul_neg,mul_one]

theorem phaseAlong (f q i:Nat):along (i*q) q (phaseBit f)=parityLow f q i:=
  Op.point fun v t=>phaseValue (fun j=>flag f (i*q+j)) q t v
end

section
variable [σ:Venue]


theorem termNil (X:Op)(j:Nat)(e:X^j=0):term X j=0:=by
  rw [term,e]
  exact Op.point fun f t=>mul_zero _

private theorem insertPow {X Y:Op}(h:Commute X Y)(nil:Y*Y=0)(j:Nat):
    (X+Y)^(j+1)=X^(j+1)+(Nat.cast j+1:σ.K) • (Y*X^j):=by
  induction j with
  |zero=>rw [pow_succ,pow_succ,pow_zero,pow_zero,one_mul,one_mul,mul_one,natCast_zero,plus_zero,Op.smul_one]
  |succ j ih=>
    have s (d:Nat):X^d*Y=Y*X^d:=by
      induction d with
      |zero=>rw [pow_zero,mul_one,one_mul]
      |succ d g=>rw [pow_succ,mul_assoc,h.eq,←mul_assoc,g,mul_assoc]
    rw [pow_succ (X+Y) (j+1),ih,right_distrib,left_distrib,left_distrib,
        Op.smul_mul,Op.smul_mul,mul_assoc Y (X^j) Y,s j,←mul_assoc Y Y,nil,zero_mul,
        show (Nat.cast j+1:σ.K) • (0:Op)=0 from Op.point fun _ _=>mul_zero _,
        add_zero,s (j+1),mul_assoc Y (X^j) X,←pow_succ,←pow_succ,
        natCast_succ,Op.add_smul,Op.smul_one,add_assoc,add_comm (Y*_)]
    simp only [Op.add_smul,Op.smul_one]

theorem insertTerm [Venue.Char0] {X Y:Op}(h:Commute X Y)(nil:Y*Y=0)(j:Nat):
    term (X+Y) (j+1)=term X (j+1)+Y*term X j:=by
  simp only [term,insertPow h nil]
  rw [show ∀(z:σ.K)(A B:Op), z • (A+B)=z • A+z • B from
    fun _ _ _=>Op.point fun _ _=>left_distrib ..,←Op.smul_mul_smul,Op.mul_smul,
    ShortMark.extendScale,Nat.zero_add,mul_assoc,inv_mul_cancel (den j),mul_one]
theorem products [Venue.Char0] {x:Nat→Op}
    (nil:∀j,x j*x j=0) (comm:∀j l,j≠l→Commute (x j) (x l)) (q:Nat):
    (S x q)^(q+1)=0 ∧ part (S x q) 0 (q+1)=across (fun i=>1+x i) q:=by
  induction q with
  |zero=>
    rw [Venue.start,pow_succ,pow_zero,one_mul,part,Venue.next,Venue.start,plus_zero,termZero]
    exact ⟨rfl,rfl⟩
  |succ q ih=>
    have e:Commute (S x q) (x q):=(Commute.sum_right _ _ _ (fun j h=>comm _ _ (by omega))).symm
    rw [Venue.next,across,insertPow e (nil q),pow_succ (S x q) (q+1),ih.1,zero_mul,mul_zero,
      show (Nat.cast (q+1)+1:σ.K) • (0:Op)=0 from Op.point fun _ _=>mul_zero _,add_zero]
    refine ⟨rfl,?_⟩
    rw [partNext,termZero,←ih.2,right_distrib,one_mul]
    have m:part (S x q+x q) (0+1) (q+1)=part (S x q) 1 (q+1)+x q*part (S x q) 0 (q+1):=by
      unfold part
      rw [S_lmul,←S_add]
      refine S_congr fun j _=>?_
      simp only [Nat.zero_add,Nat.add_comm 1 j,insertTerm e (nil q)]
    have z:part (S x q) 1 (q+1)=part (S x q) 1 q:=by
      rw [part,Venue.next,Nat.add_comm 1 q,termNil _ _ ih.1,add_zero]
      rfl
    rw [m,z,←add_assoc]
    have p:=partNext (S x q) 0 q
    rw [termZero,Nat.zero_add] at p
    rw [←p]

theorem zetaExp [Venue.Char0] {f:Nat} (hf:1≤f) (q i:Nat):
    part (sector f q i) 0 (q+1)=zeta f q i:=by
  have u (j:Nat):up f j*up f j=0:=by
    rw [up,←mul_assoc,(raising (hitLamp hf j)).2,zero_mul]
  exact (products (x:=fun j=>up f (i*q+j)) (fun _=>u _) (fun _ _ e=>
    Site.separate hf (by omega) (facUp f _) (facUp f _)) q).2

end

section
variable [σ:Venue] [Venue.Char0] {f:Nat}


theorem comboInv (hf:1≤f) (q i:Nat):combo f q i*combo f q i=1:=by
  change along (i*q) q (hit f)*along (i*q) q (hit f)=1
  rw [alongTimes hf (facHit f) (facHit f)]
  exact (alongCongr _ _ (hitInv f)).trans (alongOne _ _)

theorem zetaCombo (hf:1≤f) (q i:Nat):
    zeta f q i*parityLow f q i*zetaD f q i=combo f q i*zeta f q i:=by
  unfold zeta zetaD
  rw [←phaseAlong,alongTimes hf (facRise f) (facPhase f),
    alongTimes hf ((facRise f).times (facPhase f)) (facFall f)]
  exact (alongCongr _ _ (x:=fun j=>rise f j*phaseBit f j*fall f j)
    (y:=fun j=>hit f j*rise f j) (fun j=>
      (bitLaw (hitLamp hf j) (hitInv f j)).1)).trans
        (alongTimes hf (facHit f) (facRise f) _ _).symm

theorem comboZeta (hf:1≤f) (q i:Nat):
    combo f q i*zeta f q i*parityLow f q i*zetaD f q i=zeta f q i:=by
  rw [mul_assoc,mul_assoc,←mul_assoc (zeta ..),zetaCombo hf,←mul_assoc,comboInv hf,one_mul]

theorem zetaCancel (hf:1≤f) (q i:Nat):
    zeta f q i*parityLow f q i*zeta f q i=parityLow f q i:=by
  unfold zeta
  rw [←phaseAlong,alongTimes hf (facRise f) (facPhase f),
    alongTimes hf ((facRise f).times (facPhase f)) (facRise f)]
  exact alongCongr _ _ fun j=>(bitLaw (hitLamp hf j) (hitInv f j)).2

omit [Venue.Char0] in
theorem phaseInv (f q i:Nat):parityLow f q i*parityLow f q i=1:=by
  refine Op.point fun v t=>?_
  rw [parityLow,Op.mul_apply,diag_apply,diag_apply,←mul_assoc,←mul_pow,
    mul_neg,neg_mul,mul_one,opp,one_pow,one_mul,Op.one_apply]

def middle (f q i:Nat):Op:=parityLow f q i*zetaD f q i*parityLow f q i
def garnish (f q i:Nat):Op:=parityLow f q i*complement f q i
def chunksOp (f q i:Nat):Op:=across (fun j=>low f (2*f*(i*q+j))) q

theorem triple (hf:1≤f) (q i:Nat):
    zeta f q i*middle f q i*zeta f q i=combo f q i*parityLow f q i:=by
  rw [middle,←mul_assoc,←mul_assoc,zetaCombo hf,mul_assoc,mul_assoc,←mul_assoc (zeta ..),zetaCancel hf]

omit [Venue.Char0] in
theorem unmask (hf:1≤f) (q i:Nat):complement f q i*combo f q i=chunksOp f q i:=by
  change along (i*q) q (invertBit f)*along (i*q) q (hit f)=along (i*q) q (fun j=>low f (2*f*j))
  rw [alongTimes hf (facInv f) (facHit f)]
  refine alongCongr _ _ fun j=>?_
  unfold hit invertBit flag
  rw [←mul_assoc,flipInv,one_mul]

omit [Venue.Char0] in
theorem fused (hf:1≤f) (q i:Nat):combo f q i=complement f q i*chunksOp f q i:=by
  rw [←unmask hf,←mul_assoc,complementInv hf,one_mul]

theorem finishTriple (hf:1≤f) (q i:Nat):
    zeta f q i*middle f q i*zeta f q i*garnish f q i=chunksOp f q i:=by
  have c:Commute (complement f q i) (chunksOp f q i):=
    acrossComm fun _ _=>(acrossComm fun _ _=>(flipLow ..).symm).symm
  rw [triple hf,garnish,mul_assoc,←mul_assoc (parityLow ..),phaseInv,one_mul,
    fused hf,c.eq,mul_assoc,complementInv hf,mul_one]
end

end

section
open Shear WeightedAdjacency
noncomputable section
variable {f q i j n h:Nat}
section
theorem uniqueFlag (hf:1≤f) {a b:Nat} (ne:a≠b):flag f a≠flag f b:=by
  have:=Match.block_gap ne f
  unfold flag
  omega

def bitN (x a:Nat):Nat:=if x.testBit a then 1 else 0

theorem replaceTotal {n r:Nat} (f g:Nat→Nat) (hr:r<n) (same:∀i,i≠r→f i=g i):
    Bill.total f n+g r=Bill.total g n+f r:=by
  let d (a:Nat) (i:Nat):=if i=r then a else 0
  have one (a:Nat):Bill.total (d a) n=a:=by
    rw [Bill.total,Ranges.pick hr];exact ite_eq_left rfl
    exact fun _ _ h=>ite_eq_right h
  rw [←one (g r),←one (f r),←Bill.add_total,←Bill.add_total]
  refine Bill.congr_total fun i _=>?_
  by_cases h:i=r
  · subst i; simp [d,Nat.add_comm]
  simp [d,h,same i h]

theorem massFlip (hf:1≤f) (hj:j<q) (x:Nat) (i:Nat):
    let a:=flag f (i*q+j)
    mass f q i (flip x a)+bitN x a=mass f q i x+bitN (flip x a) a:=by
  let b l:=flag f (i*q+l)
  let y:=flip x (b j)
  apply replaceTotal (fun l=>bitN y (b l)) (fun l=>bitN x (b l)) hj
  intro l ne
  rw [bitN,bitN,same_bit x (uniqueFlag hf (by omega: i*q+j≠i*q+l))]

variable [σ:Venue]
namespace Slot
def testMass (f q i n:Nat) (w:Nat→σ.K):Op:=
  diag fun x=>w (Bill.total (fun j=>if x.testBit (flag f (i*q+j)) then 1 else 0) n)
theorem testStep (f q i n:Nat) (w:Nat→σ.K):
    testMass f q i (n+1) w=
    (1-lamp (flag f (i*q+n)))*testMass f q i n w +
    lamp (flag f (i*q+n))*testMass f q i n (fun j=>w (j+1)):=by
  refine Op.point fun x t=>?_
  simp only [testMass,lamp,Op.add_apply,Op.mul_apply,Op.sub_apply,Op.one_apply,diag_apply,lit,
    Pi.add_apply,Pi.sub_apply,show ∀v,Bill.total v (n+1)=Bill.total v n+v n from fun _=>rfl]
  cases t.testBit (flag f (i*q+n)) <;>
    simp [zero_mul,one_mul,diagonal,opZero,plus_zero,add_zero]
theorem tests {H:Op} (g:∀j<q,Commute H (lamp (flag f (i*q+j)))) (l:n≤q) (w:Nat→σ.K):Commute H (testMass f q i n w):=by
  induction n generalizing w with
  | zero=>
    have e:testMass f q i 0 w=w 0 • (1:Op):=Op.point fun _ _=>rfl
    rw [e,Commute,Op.smul_mul,Op.mul_smul,mul_one,one_mul]
  | succ n ih=>
    rw [testStep]
    have lamp0:=g n l
    exact commuteAdd (((Commute.one_right _).sub_right lamp0).mul_right (ih (by omega) w))
      (lamp0.mul_right (ih (by omega) _))

end Slot

theorem ballLow (hf:1≤f) (q i s j:Nat):
    Commute (ball f q i s) (low f (2*f*j)):=
  (Slot.tests (f:=f) (i:=i) (fun _ _=>(flagLow hf _ j).symm) (Nat.le_refl q)
    (fun t=>if decide (t≤s) then 1 else 0)).symm



def clip (f q i s:Nat):Op:=diag (fun x=>if mass f q i x<s then 1 else 0)
theorem clipZero (f q i:Nat):clip f q i 0=0:=by
  refine Op.point fun v x=>?_
  simp [clip,diag_apply,zero_mul]
theorem clipNext (f q i s:Nat):clip f q i (s+1)=ball f q i s:=by
  simp only [clip,ball,keepBall,Nat.lt_succ_iff,decide_eq_true_eq]

theorem shiftPair (hf:1≤f) (q i s:Nat):
    clip f q i (s+1)*sector f q i=sector f q i*clip f q i s ∧
    downSector f q i*clip f q i (s+1)=clip f q i s*downSector f q i:=by
  let P:=clip f q i
  have quiet (j n:Nat):Commute (P n) (low f (2*f*j)):=by
    cases n with
    | zero=>rw [show P 0=0 from clipZero ..,Commute,zero_mul,mul_zero]
    | succ n=>rw [show P (n+1)=_ from clipNext ..];exact ballLow hf ..
  have step (j:Nat) (hj:j<q):
      P (s+1)*up f (i*q+j)=up f (i*q+j)*P s ∧
      downHit f (i*q+j)*P (s+1)=P s*downHit f (i*q+j):=by
    let a:=flag f (i*q+j)
    let X:=Match.flip a
    let L:=lamp a
    let Y:=low f (2*f*(i*q+j))
    have eq:downHit f (i*q+j)=X*L*Y:=by
      change void a*(X*Y)=_
      rw [←mul_assoc,←flipLamp]
    change P (s+1)*(L*(X*Y))=L*(X*Y)*P s ∧ _
    rw [eq,←mul_assoc L X Y,mul_assoc (L*X),mul_assoc (X*L),
        ←(quiet (i*q+j) s).eq,←(quiet (i*q+j) (s+1)).eq]
    simp only [←mul_assoc]
    constructor <;>apply congrArg (fun z=>z*Y) <;> refine Op.point fun v x=>?_
    all_goals
      have z:mass f q i (flip x a)+bitN x a=mass f q i x+bitN (flip x a) a:=massFlip hf hj x i
      have d:(flip x a).testBit a= !x.testBit a:=by simp [WeightedAdjacency.flip]
      simp only [P,L,X,clip,lamp,lit,Match.flip,pull,Op.mul_apply,diag_apply,d]
      cases h:x.testBit a <;>simp [bitN,d,h] at z <;>
        simp [z,one_mul,zero_mul,mul_zero]
    simp only [←z,Nat.succ_lt_succ_iff]
  rw [sector,downSector,S_lmul,S_mul,S_mul,S_lmul]
  exact ⟨S_congr (fun j hj=>(step j hj).1),S_congr (fun j hj=>(step j hj).2)⟩

theorem moveU (hf:1≤f)(q i s:Nat):
    ball f q i (s+1)*sector f q i=sector f q i*ball f q i s:=by
  simpa only [clipNext] using (shiftPair hf q i (s+1)).1

theorem moveV (hf:1≤f)(q i s:Nat):
    ball f q i s*downSector f q i=downSector f q i*ball f q i (s+1):=by
  simpa only [clipNext] using (shiftPair hf q i (s+1)).2.symm

theorem nestP (f q i a b:Nat)(p:a≤b):
    ball f q i a*ball f q i b=ball f q i a ∧ ball f q i b*ball f q i a=ball f q i a:=by
  constructor <;> refine Op.point fun u x=>?_
  all_goals
    by_cases e:mass f q i x≤a
    · simp [ball,keepBall,diag_apply,e,Nat.le_trans e p,one_mul]
    simp [ball,keepBall,diag_apply,e,zero_mul,mul_zero]

theorem vanishing (hf:1≤f)(q i:Nat) {s d:Nat} (le:s<d):
    ball f q i s*term (sector f q i) d=0 ∧ term (downSector f q i) d*ball f q i s=0:=by
  have u:=moveUp (fun n=>(shiftPair hf q i n).1) 0 d
  have v:=moveDown (fun n=>(shiftPair hf q i n).2.symm) 0 d
  rw [show 0+d=d-1+1 by omega,clipZero,clipNext,mul_zero] at u
  rw [show 0+d=d-1+1 by omega,clipZero,clipNext,zero_mul] at v
  obtain ⟨p,r⟩:=nestP f q i s (d-1) (by omega)
  rw [←p,mul_assoc,←u,mul_zero,p,←r,←mul_assoc,←v,zero_mul]
  exact ⟨rfl,rfl⟩

theorem partSplit (U:Op) {t q:Nat} (e:t≤q+1):
    part U 0 (q+1)=part U 0 t+part U t (q+1-t):=by
  unfold part
  simp only [Nat.zero_add]
  exact (congrArg (S (term U)) (Nat.add_sub_of_le e).symm).trans (Venue.cat ..)

theorem tailL (hf:1≤f) {s t:Nat} (e:s+t≤q) (i:Nat):
    term (sector f q i) t*horner (ball f q i s) (sector f q i) (t+s) s =
      ball f q i (s+t)*part (sector f q i) t (q+1-t):=by
  rw [tailUp (moveU hf q i) (fun j=>(nestP f q i j _ (Nat.le_succ _)).1)]
  rw [part,part,S_lmul,S_lmul]
  symm
  refine Eq.trans ?_ (S_prefix _ (show s+1≤q+1-t by omega))
  refine S_congr fun j _=>?_
  split
  · rfl
  exact (vanishing hf q i (by omega)).1

theorem tailR (hf:1≤f) {s t:Nat} (e:s+t≤q) (i:Nat):
    horner (ball f q i s) (downSector f q i) (t+s) s * term (downSector f q i) t =
      part (downSector f q i) t (q+1-t)*ball f q i (s+t):=by
  rw [tailDown (moveV hf q i) (fun j=>(nestP f q i j _ (Nat.le_succ _)).2)]
  rw [part,part,S_mul,S_mul]
  symm
  refine Eq.trans ?_ (S_prefix _ (show s+1≤q+1-t by omega))
  refine S_congr fun j _=>?_
  split
  · rfl
  exact (vanishing hf q i (by omega)).2
end

end
end

section
open Bench Ty
noncomputable section
variable [σ:Venue] {f q a m i j n:Nat} {X Y:Nat→Op} {H:Op}
def Guard (f q i:Nat) (H:Op):Prop:=
  ∀r<q,∀{A:Op},Site f (i*q+r) A→Commute H A
def Slot (f q:Nat) (X:Nat→Op):Prop:=
  ∀i,∀{H:Op},Guard f q i H→Commute H (X i)

namespace Slot
theorem localAt (x:Slot f q X) (hf:1≤f) (fit:2*f*(m*q)≤a):Local a m X:=by
  intro i hi j hj
  have u {r:Nat} (h:r<q):i*q+r<m*q:=by
    have:=Nat.mul_le_mul_right q hi;rw [Nat.succ_mul] at this;omega
  have l {r:Nat} (h:r<q):flag f (i*q+r)<j:=by
    have:=Nat.le_trans (Tree.block_fit (u h)) fit;unfold flag;omega
  constructor
  · refine (x _ (fun r h A site=>site (lampLamp ..)
      (lampFlip (Nat.ne_of_gt (l h))) ?_)).symm
    have e:=exteriorHit hf (u h) fit (j-a)
    rw [Nat.add_sub_of_le hj] at e
    exact e
  exact (x _ (fun r h _ site=>site (lampFlip (Nat.ne_of_lt (l h))).symm
    (flipFlip ..) ((flipFlip ..).mul_right (flipLow ..)))).symm

theorem apart (x:Slot f q X) (y:Slot f q Y) (hf:1≤f):Apart m X Y:=by
  intro i _ j _ ne
  apply y
  intro r hr A t
  apply Commute.symm
  apply x
  intro u hu B v
  refine Site.separate hf ?_ t v
  rcases Nat.lt_or_gt_of_ne ne with h|h
  · have z:=Nat.mul_le_mul_right q h;rw [Nat.succ_mul] at z;omega
  have z:=Nat.mul_le_mul_right q h;rw [Nat.succ_mul] at z;omega

theorem mul (x:Slot f q X) (y:Slot f q Y):Slot f q (fun i=>X i*Y i):=
  fun i _ h=>(x i h).mul_right (y i h)
theorem add (x:Slot f q X) (y:Slot f q Y):Slot f q (fun i=>X i+Y i):=
  fun i _ h=>commuteAdd (x i h) (y i h)
theorem scale (x:Slot f q X) (c:σ.K):Slot f q (fun i=>c • X i):=by
  intro i H h
  rw [Commute,Op.smul_mul,Op.mul_smul,(x i h).eq]
theorem pow (x:Slot f q X) (n:Nat):Slot f q (fun i=>X i^n):=by
  induction n with
  | zero=>intro i H h;dsimp only;rw [pow_zero];exact .one_right _
  | succ n ih=>simp only [pow_succ];exact ih.mul x

theorem sequence (z:Factor f X) (q:Nat):Slot f q (fun i=>along (i*q) q X):=
  fun _ _ h=>acrossComm fun _ l=>h _ l (z _)
theorem series (z:Factor f X) (q:Nat):Slot f q (fun i=>S (fun r=>X (i*q+r)) q):=
  fun _ _ h=>Commute.sum_right _ _ _ fun _ l=>h _ l (z _)

theorem sector (f q:Nat):Slot f q (fun i=>Mark204.sector f q i):=
  series (facUp f) q
theorem down (f q:Nat):Slot f q (fun i=>downSector f q i):=
  series (facDown f) q

theorem layer (f q t:Nat):Slot f q (fun i=>ShortMark.scale 0 t • (Mark204.sector f q i)^t):=
  ((sector f q).pow t).scale _

theorem zeta (f q:Nat):Slot f q (fun i=>Mark204.zeta f q i):=sequence (facRise f) q
theorem zetaD (f q:Nat):Slot f q (fun i=>Mark204.zetaD f q i):=sequence (facFall f) q
theorem complement (f q:Nat):Slot f q (fun i=>Mark204.complement f q i):=sequence (facInv f) q
theorem parity (f q:Nat):Slot f q (fun i=>parityLow f q i):=by
  simp only [←phaseAlong]
  exact sequence (facPhase f) q
theorem chunk (f q:Nat):Slot f q (fun i=>across (fun j=>low f (2*f*(i*q+j))) q):=by
  refine sequence (X:=fun i=>low f (2*f*i)) ?_ q
  intro i
  have e:Site f i (Match.flip (flag f i)*hit f i):=fun _ u h=>u.mul_right h
  change Site f i (Match.flip (flag f i)*(Match.flip (flag f i)*low f (2*f*i))) at e
  rw [←mul_assoc,flipInv,one_mul] at e
  exact @e

theorem ball (f q r:Nat):Slot f q (fun i=>Mark204.ball f q i r):=by
  intro i H g
  exact tests (fun _ h=>g _ h (fun l _ _=>l)) (Nat.le_refl q) (fun t=>if decide (t≤r) then 1 else 0)

theorem poly (x:Slot f q X) (y:Slot f q Y) (c n:Nat):
    Slot f q (fun i=>horner (X i) (Y i) c n):=by
  induction n with
  | zero=>exact x
  | succ n ih=>exact x.add (((x.mul y).mul ih).scale _)

theorem tail (f q c t:Nat):Slot f q (fun i=>Mark204.tail f q i c t):=
  (ball f q (c-t)).poly (sector f q) c (c-t)
theorem downTail (f q c t:Nat):
    Slot f q (fun i=>horner (Mark204.ball f q i (c-t)) (downSector f q i) c (c-t)):=
  (ball f q (c-t)).poly (down f q) c (c-t)

end Slot
end
end

section
open Bench Ty Shear
noncomputable section
universe u
variable [σ:Venue] {mode:Bool} {ι:Type u}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {k n a j:ι→Nat} {r:ι→Nat→Nat}


theorem acrossFlip (g:Nat→Nat) {n s:Nat} (h:n≤s) (x:Line) (t:Nat):
    across (fun i=>Match.flip (g i)) n x t=
      x (t ^^^ Hinge.comb (2^s-1) (fun i=>2^g i) n):=by
  induction n generalizing t with
  | zero=>simp [across,Hinge.comb]
  | succ n ih=>
    change across _ n x (t ^^^ 2^g n)=_
    rw [ih (by omega),Hinge.comb,Nat.testBit_two_pow_sub_one,decide_eq_true (by omega:n<s),ite_eq_left rfl,
      Nat.xor_assoc,Nat.xor_comm (2^g n)]

theorem maskFlip (g:SpinBlock.Ready (antimix mode bank head) k)
    (hn:(antimix mode bank head).FreeWord n)
    (bound:∀i,n i≤k i)
    (hr:((antimix mode bank head).scan n).FreeWord (fun i=>r i.i i.j))
    (ok:∀i j,j<n i→r i j<k i):
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>across (fun j=>Match.flip (r i j)) (n i)) (fun i=>2^k i) 0:=by
  let b:=antimix mode bank head
  have q:Shear.Ready b k (fun _=>0):=⟨g,fun _=>Nat.zero_le _,.wc 0⟩
  let W i j:=2^r i j
  let z i:=Hinge.comb (2^n i-1) (W i) (n i)
  have lim i j (h:j<n i):W i j<2^k i:=Nat.pow_lt_pow_right (by decide) (ok i j h)
  have cap i:z i<2^k i:=Hinge.combL (lim i) _
  have powers:=(g.transfer (FreeReads.scan b n)).power hr (fun i=>Nat.le_of_lt (ok _ _ i.hj))
  have t:=q.comb (W:=W) hn ((g.power hn bound).sub (.wc 1)) bound lim (powers.grain _).dry
  obtain ⟨d,paid⟩:=t
  have setup:b.Moves (fun i=>2^k i) w z:=by
    have c:=roomCost (n:=fun _=>0) (k:=k) d (fun _=>Nat.zero_le _)
    simp only [Nat.zero_add,Nat.one_mul] at c
    exact Can.weaken paid c
  let H i: (p hdr w).Cell := (head i,z i)
  let c:=antimix mode bank H
  let E:=FreeReads.scan c (fun i=>2^k i)
  let G:=E.next (FreeReads.extend (t:=w) b z)
  have j:(c.scan (fun i=>2^k i)).FreeWord During.j:=⟨Can.second,g.hw.during⟩
  have hz:c.FreeWord z:=⟨Can.second,g.hw.mono fun i=>Nat.le_of_lt (cap i)⟩
  have read:=(q.link G).xor j (hz.transfer E) (fun i=>i.hj) (fun i=>cap i.i)
  have x:=PathPaid.Turn.toE (cl:=cl) (head:=H) (mode:=mode) (bank:=bank)
    (A:=fun i=>pull (fun t=>t ^^^ z i)) g.hw
    (.pull (pos:=fun i t=>t ^^^ z i) read (fun i _ h=>Nat.xor_lt_two_pow h (cap i)))
  exact CubeReturn.sameTape (A:=fun i=>pull (fun t=>t ^^^ z i)) ((x.header (head:=head) (Can.id.pair setup)).weaken (Dom.two _)
    (fun _=>Nat.le_refl _)) (fun i y t _=>(acrossFlip (r i) (Nat.le_refl (n i)) y t).symm)

theorem phaseProduct (r:Nat→Nat) (n t:Nat):
    P (fun j=>sign (r j) t) n=
      (-1:σ.K)^Bill.total (fun i=>if t.testBit (r i) then 1 else 0) n:=by
  induction n with
  | zero=>rw [show Bill.total _ 0=0 from rfl,pow_zero];rfl
  | succ n ih=>
    rw [times,ih,(show ∀g,Bill.total g (n+1)=Bill.total g n+g n from fun _=>rfl),sign]
    cases t.testBit (r n) <;>simp [pow_succ,mul_one]

theorem lampPaid (g:SpinBlock.Ready (antimix mode bank head) k)
    (hj:(antimix mode bank head).FreeWord j) (fit:∀i,j i<k i):
    Executes mode cl bank (fun i=>2^k i) head (fun i=>lamp (j i)) (fun i=>2^k i) 0:=by
  let b:=antimix mode bank head
  let e:=FreeReads.scan b (fun i=>2^k i)
  have a:(b.scan (fun i=>2^k i)).FreeWord During.j:=⟨Can.second,g.hw.during⟩
  have u:=litNow (g.transfer e) a (hj.transfer e) (fun i=>Nat.le_of_lt (fit _))
  exact PathPaid.Turn.toE g.hw (.route (pos:=fun _=>id) (gain:=fun i=>lit (j i))
    (Can.second.pair u) (fun _ _ h=>h))

theorem voidPaid (g:SpinBlock.Ready (antimix mode bank head) k)
    (hj:(antimix mode bank head).FreeWord j) (fit:∀i,j i<k i):
    Executes mode cl bank (fun i=>2^k i) head (fun i=>void (j i)) (fun i=>2^k i) 0:=by
  have o:Executes mode cl bank (fun i=>2^k i) head (fun _=>1) (fun i=>2^k i) 0:=
    PathPaid.Turn.toE g.hw .skip
  exact (PathPaid.diff g.hw o (lampPaid g hj fit)).weaken ⟨3,fun _=>by dsimp;omega⟩
    (fun _=>Nat.le_refl _)

theorem gammaPaid (g:SpinBlock.Ready (antimix mode bank head) k)
    (ha:(antimix mode bank head).FreeWord a) (hj:(antimix mode bank head).FreeWord j)
    (fit:∀i,a i+j i<k i):
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>JordanWigner.generator (a i) (j i)) (fun i=>2^k i) 0:=by
  let b:=antimix mode bank head
  let e:=FreeReads.scan b (fun i=>2^k i)
  have l:(b.scan (fun i=>2^k i)).FreeWord During.j:=⟨Can.second,g.hw.during⟩
  have s:=(g.transfer e).phase (l.div ((g.power ha fun i=>by have:=fit i;omega).transfer e))
    (hj.transfer e) (fun i=>by have:=fit i.i;omega)
  have h:Executes mode cl bank (fun i=>2^k i) head
      (fun i=>diag (fun t=>WeightedAdjacency.signed (t/2^a i) (j i))) (fun i=>2^k i) 0:=
    PathPaid.Turn.toE g.hw (.route (pos:=fun _=>id)
      (gain:=fun i t=>WeightedAdjacency.signed (t/2^a i) (j i)) (Can.second.pair s) (fun _ _ y=>y))
  exact (Bare.chain h (GrayBank.flip_paid g (ha.add hj) fit)).weaken (Dom.two _) (fun _=>Nat.le_refl _)
end
end

section
open Bench Ty ShortMark
noncomputable section
section
variable [σ:Venue] {m a i j:Nat} {x y:Nat→Op} {A B:Op}


theorem lowerMark (i:Nat):lower i*mark i=void i:=(returnPair (flipLamp i) (flipInv i)).2
theorem markLower (i:Nat):mark i*lower i=lamp i:=(returnPair (flipLamp i) (flipInv i)).1

theorem voidMark (i:Nat):void i*mark i=0 ∧ mark i*void i=mark i:=by
  rw [void,Op.sub_mul,Op.mul_sub,(lampMark _).1,(lampMark _).2,one_mul,mul_one,diagonal,
    opZero]
  exact ⟨rfl,rfl⟩

theorem pairComm (ne:i≠j):Commute (mark i) (lamp j) ∧ Commute (mark i) (Match.flip j):=
  ⟨(lampLamp ..).mul_left (lampFlip ne.symm).symm,
    (lampFlip ne).mul_left (flipFlip ..)⟩

theorem gammaWord (a j:Nat):
    JordanWigner.generator a j=across (fun r=>refl (a+r)) j*Match.flip (a+j):=by
  refine Op.point fun v t=>?_
  rw [JordanWigner.apply,Op.mul_apply,phaseValue,WeightedAdjacency.signed]
  simp only [Nat.testBit_div_two_pow,Nat.add_comm a];rfl

theorem commGamma {s:Nat} (h:∀j,s≤j→Commute A (lamp j) ∧ Commute A (Match.flip j)) (i:Nat):
    Commute A (JordanWigner.generator s i):=by
  rw [gammaWord]
  exact (acrossComm fun j _=>((Commute.one_right _).sub_right
    (h _ (Nat.le_add_right s j)).1).sub_right (h _ (Nat.le_add_right s j)).1).mul_right
      (h _ (Nat.le_add_right s i)).2

theorem underGamma (hi:i<m) (j:Nat):Commute (lamp (a+i)) (JordanWigner.generator (a+m) j) ∧
    Commute (Match.flip (a+i)) (JordanWigner.generator (a+m) j):=
  ⟨commGamma (fun _ h=>⟨lampLamp ..,lampFlip (by omega)⟩) j,
   commGamma (fun _ h=>⟨(lampFlip (by omega)).symm,flipFlip ..⟩) j⟩

end

section
universe u
variable [σ:Venue] {mode:Bool} {ι:Type u}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {N W F G U m a k:ι→Nat} {x:ι→Nat→Op} {A B:ι→Op}



structure Budget (mode:Bool) (cl:Paint) (bank:Bank port ι) (N:ι→Nat)
    {hdr:Ty} (head:ι→hdr.Cell) (W:ι→Nat):Prop where
  hw:Small bank.B N
  fit:∀i,N i≤W i

def Budget.Paid (_:Budget mode cl bank N head W) (A:ι→Op) (F:ι→Nat):Prop:=
  Executes mode cl bank N head A W F

namespace Budget
variable {b:Budget mode cl bank N head W}

theorem take (b:Budget mode cl bank N head W)
    (h:Executes mode cl bank N head A U F) (l:∀i,U i≤W i): b.Paid A F:=
  h.mono (fun t=>l t.1) fun _=>Nat.le_refl _

theorem flat (b:Budget mode cl bank N head W)
    (h:Executes mode cl bank N head A N 0):b.Paid A 0:=b.take h b.fit

theorem Paid.program (p:b.Paid A F):Executes mode cl bank N head A W F:=p

theorem Paid.congr (p:b.Paid A F) (e:∀i,A i=B i):b.Paid B F:=by rw [←funext e];exact p

theorem Paid.fee (p:b.Paid A F) (e:∀i,F i≤G i):b.Paid A G:=
  p.program.mono (fun _=>Nat.le_refl _) (fun i=>e i.1)

theorem Paid.chain (p:b.Paid A F) (q:b.Paid B G):
    b.Paid (fun i=>A i*B i) (fun i=>G i+F i):=
  (Bare.chain p.program q.program).weaken (Dom.two _) (fun _=>Nat.le_refl _)

theorem Paid.joint (p:b.Paid A F) (q:b.Paid B G):
    b.Paid (fun i=>A i+B i) (fun i=>F i+G i):=
  (PathPaid.plus b.hw p.program q.program).weaken
    ⟨3,fun t=>by have:=b.fit t.1;dsimp;omega⟩ (fun _=>Nat.le_refl _)

theorem Paid.bracket (p:b.Paid A F) (q:b.Paid B G):
    b.Paid (fun i=>Path.ad (A i) (B i)) (fun i=>2*F i+2*G i):=
  (CubeReturn.adPaid b.hw p.program q.program).weaken
    ⟨5,fun t=>by have:=b.fit t.1;dsimp;omega⟩ (fun _=>Nat.le_refl _)

theorem Paid.wrap (p:b.Paid A 0) (q:b.Paid B G):b.Paid (fun i=>A i*B i*A i) G:=
  ((p.chain q).chain p).fee (fun _=>by simp)

theorem Paid.half [Venue.Char0] (p:b.Paid A F):
    b.Paid (fun i=>(2:σ.K)⁻¹ • A i) F:=by
  exact (PathPaid.scale b.hw p.program halfM).weaken
    ⟨2,fun t=>by have:=b.fit t.1;dsimp;omega⟩ (fun _=>Nat.le_refl _)

theorem fold (b:Budget mode cl bank N head W) (hm:(antimix mode bank head).FreeWord m)
    (u:∀i,1≤U i) (w:∀i,N i≤U i) (l:∀i,m i*U i≤W i)
    (run:Executes mode cl (bank.comap (During.i (n:=m))) (fun t=>N t.i)
      (hdr:=p hdr Ty.w) (fun t=>(head t.i,t.j)) (fun t=>x t.i t.j) (fun t=>U t.i) 0):
    b.Paid (fun i=>S (x i) (m i)) 0:=by
  have p:=Label.dynamic_sum (F:=x) (W:=U) (Z:=0) b.hw hm run
  refine p.weaken ⟨4,?_⟩ (fun _=>by simp)
  rintro ⟨i,_⟩
  have y:=Nat.mul_le_mul_left (m i) (show U i+N i+1≤3*U i by have:=u i;have:=w i;omega)
  rw [Nat.mul_left_comm _ 3] at y
  dsimp
  have:=b.fit i;have:=l i;omega

end Budget
end

end
end

section
open Path (ad)
noncomputable section
variable [σ:Venue] {a m i j:Nat} {x y r s:Nat→Op} {A B:Op}



theorem adMatch (h:Apart m x y):ad (S x m) (S y m)=S (fun i=>ad (x i) (y i)) m:=by
  rw [ad,S_mul,S_lmul,←S_sub]
  refine S_congr fun i hi=>?_
  rw [S_lmul,S_mul,←S_sub,S_pick hi]
  · rfl
  intro j hj ne
  rw [(h i hi j hj ne.symm).eq,diagonal]

theorem Apart.combo (xr:∀i<m,∀j<m,Commute (x i) (s j))
    (yr:∀i<m,∀j<m,Commute (y i) (r j)) (sep:Apart m r s) (h:Apart m x y):
    Apart m (fun i=>r i*x i) (fun i=>s i*y i):=by
  intro i hi j hj ne
  exact ((sep i hi j hj ne).mul_right (yr j hj i hi).symm).mul_left
    ((xr i hi j hj).mul_right (h i hi j hj ne))

theorem Local.lit (h:Local a m x) (hi:i<m) (j:Nat):Commute (x i) (lamp (a+j)):=
  (h i hi _ (Nat.le_add_right a j)).1
theorem Local.vac (h:Local a m x) (hi:i<m) (j:Nat):Commute (x i) (void (a+j)):=
  (Commute.one_right _).sub_right (h.lit hi j)
theorem Local.raised (h:Local a m x) (hi:i<m) (j:Nat):Commute (x i) (mark (a+j)):=
  (h.lit hi j).mul_right (h i hi _ (Nat.le_add_right a j)).2
theorem Local.fallen (h:Local a m x) (hi:i<m) (j:Nat):Commute (x i) (lower (a+j)):=
  (h.vac hi j).mul_right (h i hi _ (Nat.le_add_right a j)).2

def tracks (m q f a:Nat) (hf:1≤f) (fit:2*f*(m*q)≤a):ShortMark.Slots m where
  x:=machine a f q
  mark:=fun i=>mark (a+i)
  u:=sector f q
  hit i hi:=by
    have g:=((Slot.sector f q).localAt hf fit).raised hi i
    rw [Path.ad,machine,mul_assoc,g.eq,←mul_assoc,(lampMark _).1,
      ←mul_assoc,(lampMark _).2,zero_mul,opZero]
  away i _ j hj e:=((lampLamp ..).mul_right (lampFlip (by omega))).mul_left
    (((Slot.sector f q).localAt hf fit).raised hj i)
  unchanged i hi j hj:=by
    have z:=Slot.sector f q
    refine ((z.localAt hf fit).lit hi j).symm.mul_left ?_
    by_cases e:j=i
    · rw [e];rfl
    exact z.apart z hf j hj i hi e

def pre (a m:Nat) (y:Nat→Op):Op:=S (fun i=>lamp (a+i)*y i) m
def post (a m:Nat) (y:Nat→Op):Op:=S (fun i=>void (a+i)*y i) m
def dipped (a m:Nat) (y:Nat→Op):Op:=S (fun i=>lower (a+i)*y i) m

theorem inkPost (hx:Local a m x) (hy:Local a m y) (sep:Apart m x y):
    ad (ink a m x) (post a m y)=ink a m (fun i=>x i*y i):=by
  have s:Apart m (fun i=>mark (a+i)) (fun i=>void (a+i)):=
    fun i _ j _ ne=>(Commute.one_right _).sub_right (pairComm (by omega:a+i≠a+j)).1
  rw [ink,post,adMatch (s.combo (fun _ hi j _=>hx.vac hi j) (fun _ hi j _=>hy.raised hi j) sep)]
  refine S_congr fun i hi=>?_
  rw [ad,exchange _ _ (hx.vac hi i),exchange _ _ (hy.raised hi i),
    (voidMark _).1,(voidMark _).2,zero_mul,opZero]

theorem preInk (hx:Local a m x) (hy:Local a m y) (sep:Apart m x y):
    ad (pre a m x) (ink a m y)=ink a m (fun i=>x i*y i):=by
  have s:Apart m (fun i=>lamp (a+i)) (fun i=>mark (a+i)):=
    fun i _ j _ ne=>(pairComm (by omega:a+j≠a+i)).1.symm
  rw [pre,ink,adMatch (s.combo (fun _ hi j _=>hx.raised hi j) (fun _ hi j _=>hy.lit hi j) sep)]
  refine S_congr fun i hi=>?_
  rw [ad,exchange _ _ (hx.raised hi i),exchange _ _ (hy.lit hi i),
    (lampMark _).1,(lampMark _).2,zero_mul,opZero]

open JordanWigner (generator)
open ShortMark (oddSum)
theorem Local.gUp (h:Local a m x) (i:Nat) (hi:i<m) (j:Nat):
    Commute (mark (a+i)*x i) (generator (a+m) j):=by
  have p:=underGamma (a:=a) hi j
  exact (p.1.mul_left p.2).mul_left (commGamma (fun l hl=>h i hi l (by omega)) j)

theorem Local.gDown (h:Local a m x) (i:Nat) (hi:i<m) (j:Nat):
    Commute (lower (a+i)*x i) (generator (a+m) j):=by
  have p:=underGamma (a:=a) hi j
  exact ((((Commute.one_right _).sub_right p.1.symm).symm).mul_left p.2).mul_left
    (commGamma (fun l hl=>h i hi l (by omega)) j)

theorem Local.across (h:Local a m x) (k:Local a m y) (s:Apart m x y):
    Apart m (fun i=>mark (a+i)*x i) (fun i=>lower (a+i)*y i):=by
  refine Apart.combo (fun _ hi j _=>h.fallen hi j) (fun _ hi j _=>k.raised hi j) ?_ s
  intro i _ j _ ne
  have u:=pairComm (by omega:a+i≠a+j)
  exact ((Commute.one_right _).sub_right u.1).mul_right u.2

theorem oddAd (h:Apart m x y) (g:∀i<m,∀j,Commute (x i) (generator a j)):
    ad (S x m) (oddSum a m y)=oddSum a m (fun i=>ad (x i) (y i)):=by
  have quiet:Apart m x (fun j=>generator a j*y j):=
    fun i hi j hj ne=>(g i hi j).mul_right (h i hi j hj ne)
  rw [oddSum,adMatch quiet]
  exact S_congr fun i hi=>Label.ad_l (g i hi i) _

theorem tagMark (h:Local a m x):
    ad (ink a m x) (oddSum (a+m) m (fun i=>void (a+i)))=
      oddSum (a+m) m (fun i=>mark (a+i)*x i):=by
  rw [ink,oddAd _ h.gUp]
  · refine S_congr fun i hi=>congrArg (generator (a+m) i*·) ?_
    dsimp only
    rw [ad,mul_assoc,(h.vac hi i).eq,←mul_assoc,←mul_assoc (void ..),
      (voidMark _).2,(voidMark _).1,zero_mul]
    rw [opZero]
  exact fun i hi j _ ne=>(Commute.one_right _).sub_right
    ((pairComm (by omega:a+i≠a+j)).1.mul_left (h.lit hi j))

theorem oddLeft (h:Apart m x y) (g:∀i<m,∀j,Commute (y i) (generator a j)):
    ad (oddSum a m x) (S y m)=oddSum a m (fun i=>ad (x i) (y i)):=by
  have q:Apart m (fun i=>generator a i*x i) y:=
    fun i hi j hj ne=>(g j hj i).symm.mul_left (h i hi j hj ne)
  rw [oddSum,adMatch q]
  refine S_congr fun i hi=>?_
  rw [ad,mul_assoc,←mul_assoc (y i),(g i hi i).eq,mul_assoc,←Op.mul_sub];rfl


end
end

noncomputable section
variable [σ:Venue] {m i j f a:Nat} {g x y:Nat→Op} {A B:Op}

theorem acrossInv (h:Apart m g g) (z:∀j<m,g j*g j=1):
    across g m*across g m=1:=by
  induction m with
  | zero=>rw [across,one_mul]
  | succ m ih=>
    have u:=ih (fun i hi j hj=>h i (by omega) j (by omega)) (fun j hj=>z j (by omega))
    exact pairedInv (acrossComm fun j hj=>h m (by omega) j (by omega) (by omega))
      (z _ (by omega)) u

theorem around (h:Apart m g g) (z:∀j<m,g j*g j=1) (hi:i<m)
    (l:∀j<m,j≠i→Commute (g j) A):across g m*A*across g m=g i*A*g i:=by
  induction m with
  | zero=>omega
  | succ m ih=>
    have u:Apart m g g:=fun i hi j hj=>h i (by omega) j (by omega)
    have v:=fun j (hj:j<m)=>z j (by omega)
    have e:=z m (by omega)
    have t:Commute (g m) (across g m):=
      acrossComm fun j hj=>h m (by omega) j (by omega) (by omega)
    rw [across]
    by_cases eq:m=i
    · subst i
      have c:Commute (across g m) A:=(acrossComm fun j hj=>(l j (by omega) (by omega)).symm).symm
      rw [mul_assoc (g m) (across g m) A,c.eq,←mul_assoc (g m) A,exchange _ _ t.symm,acrossInv u v,mul_one]
    have c:=l m (by omega) eq
    rw [t.eq,mul_assoc _ (g m) A,c.eq,←mul_assoc,←mul_assoc,mul_assoc _ (g m) (across g m),t.eq,←mul_assoc,mul_assoc _ (g m) (g m),e,mul_one]
    exact ih u v (by omega) (fun j hj=>l j (by omega))

theorem mirrorSum (h:Apart m g g) (z:∀j<m,g j*g j=1) (sep:Apart m g x)
    (e:∀i<m,g i*x i*g i=y i):
    across g m*S x m*across g m=S y m:=by
  rw [S_lmul,S_mul]
  exact S_congr fun i hi=>(around h z hi fun j hj ne=>sep j hj i hi ne).trans (e i hi)

theorem mirrorInk (h:Apart m g g) (z:∀j<m,g j*g j=1) (out:Local a m g)
    (sep:Apart m g x) (e:∀i<m,g i*x i*g i=y i):
    across g m*ink a m x*across g m=ink a m y:=by
  unfold ink
  refine mirrorSum h z (fun i hi j hj ne=>(out.raised hi j).mul_right (sep i hi j hj ne)) ?_
  intro i hi
  rw [←mul_assoc,(out.raised hi i).eq,mul_assoc,mul_assoc,←mul_assoc (g i),e i hi]

theorem mirrorExt (h:Local a m x):
    let t:=across (fun j=>Match.flip (a+j)) m
    t*ink a m x*t=dipped a m x:=by
  unfold ink dipped
  dsimp only
  refine mirrorSum (fun _ _ _ _ _=>flipFlip ..) (fun _ _=>flipInv ..) ?_ ?_
  · intro i hi j hj ne
    exact (pairComm (by omega:a+j≠a+i)).2.symm.mul_right
      (h j hj _ (Nat.le_add_right a i)).2.symm
  intro i hi
  have t:=(h i hi _ (Nat.le_add_right a i)).2
  rw [←mul_assoc,mul_assoc,t.eq,←mul_assoc,mark,←mul_assoc,flipLamp,mul_assoc (void _),flipInv,mul_one]
  rfl

theorem acrossBlocks (x:Nat→Op) (m q:Nat):
    across (fun i=>along (i*q) q x) m=across x (m*q):=by
  have split (u v:Nat):across x (u+v)=along u v x*across x u:=by
    unfold along
    induction v with
    | zero=>rw [Nat.add_zero,across,one_mul]
    | succ v ih=>rw [←Nat.add_assoc,across,across,ih,mul_assoc]
  induction m with
  | zero=>rw [Nat.zero_mul];rfl
  | succ m ih=>rw [across,ih,Nat.succ_mul,split]
end

section
open Shear WeightedAdjacency
noncomputable section
variable {f q i j n h:Nat}
variable [σ:Venue]
section
def allSwitch (f q i x:Nat):=x ^^^ Hinge.comb (2^q-1) (fun l=>2^flag f (i*q+l)) q

omit σ in
theorem switchMass (hf:1≤f) (q i x:Nat):
    mass f q i x+mass f q i (allSwitch f q i x)=q:=by
  rw [mass,mass,←Bill.add_total]
  refine Eq.trans ?_ (show Bill.total (fun _=>1) q=q from (Bill.constant q 1).trans (Nat.mul_one _))
  refine Bill.congr_total fun j hj=>?_
  let g l:=flag f (i*q+l)
  have bit (n:Nat) (h:n≤q):
      (Hinge.comb (2^q-1) (fun l=>2^g l) n).testBit (g j)=decide (j<n):=by
    induction n with
    | zero=>simp [Hinge.comb]
    | succ n ih=>
      rw [Hinge.comb,Nat.testBit_two_pow_sub_one,decide_eq_true (show n<q from h),ite_eq_left rfl,
        Nat.testBit_xor,ih (by omega),Nat.testBit_two_pow]
      by_cases e:n=j
      · subst n;simp
      have ne:g n≠g j:=uniqueFlag hf (by omega)
      simp [ne,show j<n+1 ↔ j<n by omega]
  unfold allSwitch
  rw [Nat.testBit_xor,bit q (Nat.le_refl _),decide_eq_true hj]
  cases x.testBit (flag f (i*q+j)) <;>rfl

theorem switchValue (f q i:Nat) (u:JointSelector.Line) (x:Nat):
    complement f q i u x=u (allSwitch f q i x):=
  acrossFlip (fun j=>flag f (i*q+j)) (Nat.le_refl q) u x

theorem switchBall (hf:1≤f) {c r:Nat}(e:r+c+1=q) (i:Nat):
    complement f q i*ball f q i r=(1-ball f q i c)*complement f q i:=by
  refine Op.point fun u x=>?_
  have a:=switchMass hf q i x
  have z:mass f q i (allSwitch f q i x)≤r ↔ ¬mass f q i x≤c:=by omega
  simp only [Op.mul_apply,switchValue,ball,diag_apply,keepBall,Op.sub_apply,Pi.sub_apply,
    Op.one_apply,decide_eq_true_eq,z]
  by_cases g:mass f q i x≤c
  · simp [g,one_mul,zero_mul,diagonal]
  simp [g,one_mul,zero_mul,opZero]

theorem comboBall (hf:1≤f) {c r:Nat}(e:r+c+1=q) (i:Nat):
    combo f q i*ball f q i r=(1-ball f q i c)*combo f q i:=by
  have s:Commute (ball f q i r) (chunksOp f q i):=acrossComm fun _ _=>ballLow hf ..
  rw [fused hf,mul_assoc,←s.eq,←mul_assoc,switchBall hf e,mul_assoc]

theorem downByFlip (hf:1≤f)(q i:Nat):
    complement f q i * sector f q i * complement f q i = downSector f q i:=by
  apply mirrorSum (g:=fun j=>invertBit f (i*q+j))
  · exact fun _ _ _ _ _=>flipFlip ..
  · exact fun _ _=>flipInv _
  · intro j _ l _ e
    exact Site.separate hf (by omega) (facInv f (i*q+j)) (facUp f (i*q+l))
  exact fun _ _=>invertUp ..

theorem termMirror (hf:1≤f) (q i t:Nat):
    complement f q i*term (sector f q i) t*complement f q i=term (downSector f q i) t:=by
  let F:=complement f q i
  let X:=sector f q i
  let Y:=downSector f q i
  have u:F*F=1:=complementInv hf ..
  have a:F*X=Y*F:=by
    unfold Y;rw [←downByFlip hf]
    change F*X=F*X*F*F
    rw [mul_assoc,u,mul_one]
  have h (d:Nat):F*X^d=Y^d*F:=by
    induction d with
    | zero=>rw [pow_zero,pow_zero,one_mul,mul_one]
    | succ d ih=>rw [pow_succ,pow_succ,←mul_assoc,ih,mul_assoc,a,mul_assoc]
  change F*term X t*F=term Y t
  rw [term,term,Op.mul_smul,Op.smul_mul,h,mul_assoc,u,mul_one]

theorem partMirror (hf:1≤f)(q i t n:Nat):
    complement f q i*part (sector f q i) t n*complement f q i=part (downSector f q i) t n:=by
  rw [part,part,S_lmul,S_mul]
  exact S_congr fun j _=>termMirror hf q i (t+j)

theorem zetaDExp [Venue.Char0] (hf:1≤f) (q i:Nat):
    part (downSector f q i) 0 (q+1)=zetaD f q i:=by
  rw [←partMirror hf,zetaExp hf,flipZeta hf]

variable [Venue.Char0]
theorem crossValue (hf:1≤f) {c r:Nat}(e:r+c+1=q) (i t:Nat):
    cross f q i c t=(1-ball f q i c)*zeta f q i*ball f q i r:=by
  have a:=tailL (s:=r) (t:=0) hf (q:=q) (by omega) i
  have b:=tailR (s:=r) (t:=0) hf (q:=q) (by omega) i
  rw [termZero,one_mul,Nat.zero_add,Nat.add_zero,Nat.sub_zero,zetaExp hf] at a
  rw [termZero,mul_one,Nat.zero_add,Nat.add_zero,Nat.sub_zero,zetaDExp hf] at b
  dsimp only [cross]
  rw [show q-c-1=r by omega,a,b,←mul_assoc (combo ..),comboBall hf e,←mul_assoc,
      mul_assoc (1-ball ..) (combo ..),mul_assoc (1-ball ..),mul_assoc (1-ball ..)]
  simp only [←mul_assoc]
  rw [mul_assoc (1-ball ..) (combo ..),mul_assoc (1-ball ..) (_*zeta ..),
      mul_assoc (1-ball ..) (_*parityLow ..),comboZeta hf,Nat.add_zero]
end

theorem highValue (hf:1≤f) {c r t:Nat} (e:r+c+1=q) (p:r+t=c) (i:Nat):
    let F:=complement f q i
    let V:=downSector f q i
    F*horner (ball f q i r) V c r*term V t*F=
      part (sector f q i) t (q+1-t)*(1-ball f q i r):=by
  have v:=tailR (q:=q) (s:=r) (t:=t) hf (by omega) i
  rw [show t+r=c by omega,p] at v
  dsimp only
  rw [mul_assoc (complement ..) (horner ..),v,←mul_assoc (complement ..),
    mul_assoc (_*part ..),←partMirror hf q i t (q+1-t),←mul_assoc (complement ..),
    ←mul_assoc (complement ..),complementInv hf,one_mul]
  have a:ball f q i c*complement f q i=complement f q i*(1-ball f q i r):=by
    have b:=switchBall (q:=q) (c:=c) (r:=r) hf e i
    rw [Op.mul_sub,mul_one,b,Op.sub_mul,one_mul,minusminus]
  rw [a,←mul_assoc,mul_assoc (part ..),complementInv hf,mul_one]

theorem prefixBlock (hf:1≤f) {c r t:Nat} (p:r+t=c) (q i:Nat):
    ball f q i c*(part (sector f q i) 0 t * ball f q i r)=
      part (sector f q i) 0 t * ball f q i r:=by
  rw [part,S_mul,S_lmul]
  refine S_congr fun j hj=>?_
  rw [moveUp (moveU hf q i),←mul_assoc,(nestP _ _ _ _ c (by omega)).2]
theorem tailBlock (hf:1≤f) {c r t:Nat} (p:r+t=c) (q i n:Nat):
    ball f q i c*(part (sector f q i) t n * ball f q i r)=
      ball f q i c*part (sector f q i) t n:=by
  rw [part,S_mul,S_lmul,S_lmul]
  refine S_congr fun j _=>?_
  rw [moveUp (moveU hf q i),←mul_assoc,(nestP _ _ _ c _ (by omega)).1]

private theorem assemble (A T P R:Op) (a:P*(A*R)=A*R) (b:P*(T*R)=P*T):
    A+T=A+P*T+T*(1-R)+(1-P)*(A+T)*R:=by
  have c:(1-P)*(A+T)*R=T*R-P*T:=by
    rw [mul_assoc,right_distrib,Op.sub_mul,one_mul,left_distrib,a,b,add_comm (A*R),
      add_comm (A*R),add_cut]
  rw [c,Op.mul_sub,mul_one,add_assoc (A+_),add_assoc A]
  have h (x y z:Op):x+(y-z)+(z-x)=y:=by
    apply subnull
    simp only [sub_eq_add_neg]
    have r (v:Op):v+ -v=0:=by rw [←sub_eq_add_neg,diagonal]
    rw [show x+(y+ -z)+(z+ -x)+ -y=(x+ -x)+(y+ -y)+(z+ -z) by ac0,r,r,r,add_zero,add_zero]
  rw [←add_assoc (P*T),h]

theorem sweep [Venue.Char0] (hf:1≤f) {c r t:Nat} (e:r+c+1=q) (p:r+t=c) (i:Nat):
    let U:=sector f q i
    let V:=downSector f q i
    let F:=complement f q i
    zeta f q i=part U 0 t + term U t*tail f q i c t+
      F*horner (ball f q i r) V c r*term V t*F+cross f q i c t:=by
  have a:=tailL (s:=r) (t:=t) (q:=q) hf (by omega) i
  rw [show t+r=c by omega,p] at a
  dsimp only
  rw [tail,show c-t=r by omega,a,highValue hf e p i,crossValue hf e i t,←zetaExp hf,
    partSplit _ (show t≤q+1 by omega)]
  exact assemble _ _ _ _ (prefixBlock hf p q i) (tailBlock hf p q i _)

end
end

section
open Bench Ty
noncomputable section
universe u
variable [σ:Venue] {mode:Bool} {ι:Type u}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {k m q f a j h:ι→Nat}


theorem switches (g:SpinBlock.Ready (antimix mode bank head) k)
    (ha:(antimix mode bank head).FreeWord a)
    (hq:(antimix mode bank head).FreeWord q)
    (hf:(antimix mode bank head).FreeWord f)
    (hj:(antimix mode bank head).FreeWord j)
    (room:∀i,a i≤k i-k i/4) (pos:∀i,1≤f i)
    (ok:∀i,2*f i*(j i+q i)≤a i):
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>along (j i) (q i) (invertBit (f i))) (fun i=>2^k i) 0 ∧
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>along (j i) (q i) (phaseBit (f i))) (fun i=>2^k i) 0:=by
  let b:=antimix mode bank head
  let e:=FreeReads.scan b q
  let r i t:=flag (f i) (j i+t)
  have hr:(b.scan q).FreeWord (fun i=>r i.i i.j):=
    ((((WordIn.wc 2).mul (hf.transfer e)).mul ((hj.transfer e).add
      (scanIndex hq))).add (hf.transfer e)).sub (.wc 1)
  have cap i:a i≤k i:=Nat.le_trans (room i) (Nat.sub_le ..)
  have len i:q i≤k i:=Nat.le_trans (Nat.le_add_left _ (j i))
    (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide:0<2) (pos i)))
      (Nat.le_trans (ok i) (cap i)))
  have fit i t (ht:t<q i):r i t<a i:=by
    have p:=Nat.le_trans (Tree.block_fit (Nat.add_lt_add_left ht (j i))) (ok i)
    have:=pos i;unfold r flag;omega
  refine ⟨maskFlip (r:=r) g hq len hr (fun i t ht=>Nat.lt_of_lt_of_le (fit i t ht) (cap i)),
    CubeReturn.sameTape (readingsPaid (r:=r) (s:=r) g ha hq len room
      (hr.grain _) (hr.grain _) (fun i j h=>⟨fit i j h,fit i j h⟩)).2 ?_⟩
  intro i x t _
  exact (congrArg (fun z=>z*x t) (phaseProduct (r i) (q i) t)).trans
    (phaseValue (r i) (q i) t x).symm

def fullF (f q m:Nat):Op:=across (complement f q) m
def fullJ (f q m:Nat):Op:=across (parityLow f q) m
def fullE (a m:Nat):Op:=across (fun i=>Match.flip (a+i)) m

theorem Board.switches (v:Board (antimix mode bank head) k m q f a):
    Executes mode cl bank (fun i=>2^k i) head (fun i=>fullF (f i) (q i) (m i))
      (fun i=>2^k i) 0 ∧
    Executes mode cl bank (fun i=>2^k i) head (fun i=>fullJ (f i) (q i) (m i))
      (fun i=>2^k i) 0 ∧
    Executes mode cl bank (fun i=>2^k i) head (fun i=>fullE (a i) (m i))
      (fun i=>2^k i) 0:=by
  have e i:a i+m i≤k i:=Nat.le_trans (v.room i) (Nat.sub_le ..)
  have u:=Mark204.switches (cl:=cl) v.tools v.ha (v.hm.mul v.hq) v.hf (.wc 0)
    (fun i=>by have:=v.room i;omega) v.pos (fun i=>by rw [Nat.zero_add];exact v.fit i)
  have y:=maskFlip (cl:=cl) (r:=fun i j=>a i+j) v.tools v.hm (fun i=>by have:=e i;omega)
    ((v.ha.transfer (.scan _ m)).add (scanIndex v.hm)) (fun i j hj=>by have:=e i;omega)
  have h (f q m:Nat) :fullF f q m=along 0 (m*q) (invertBit f):=by
    rw [along];simp only [Nat.zero_add];exact acrossBlocks (invertBit f) m q
  have b (f q m:Nat) :fullJ f q m=along 0 (m*q) (phaseBit f):=by
    have e:=acrossBlocks (phaseBit f) m q
    simp only [phaseAlong] at e
    simpa [fullJ,along,Nat.zero_add] using e
  simp only [h,b];exact ⟨u.1,u.2,y⟩
end
end

end Pro8.Mark204

section
open Pro8.CounterSupport
namespace Pro8.Mark204
open Bench Ty GrayMask GrayBank
namespace Lot


def lim (s:Lot):Nat:=s.k+2^s.a

theorem qk (s:Lot):s.q≤s.k:=by
  have lo:=s.wide
  exact le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos s.i))
    (le_trans (Nat.le_mul_of_pos_left _ (by omega)) (le_trans s.fit s.cap))

universe u
structure Program [σ:Venue] {mode:Bool} {ι:Type u} (b:Bench mode ι) (s:ι→Lot):Prop where
  tools:SpinBlock.Ready b (fun i=>(s i).k)
  hk:b.FreeWord (fun i=>(s i).k)
  ha:b.FreeWord (fun i=>(s i).a)
  hf:b.FreeWord (fun i=>(s i).f)
  hq:b.FreeWord (fun i=>(s i).q)
  hi:b.FreeWord (fun i=>(s i).i)
  hh:b.FreeWord (fun i=>(s i).h)

namespace Program
variable [σ:Venue] {mode:Bool} {ι:Type u} {b:Bench mode ι} {s:ι→Lot}
  {x j:ι→Nat} (g:Program b s)
include g

theorem link {κ:Type u} {d:Bench mode κ} {φ:κ→ι} (e:d.FreeReads b φ):
    Program d (s ∘ φ):=
  ⟨g.tools.transfer e,g.hk.transfer e,g.ha.transfer e,g.hf.transfer e,g.hq.transfer e,
    g.hi.transfer e,g.hh.transfer e⟩

theorem localN:b.FreeWord (fun i=>2^(s i).a):=g.tools.power g.ha (fun i=>(s i).cap)

theorem labels (hj:b.FreeWord j):b.FreeWord (fun i=>flag (s i).f ((s i).i*(s i).q+j i)):=
  ((((WordIn.wc 2).mul g.hf).mul ((g.hi.mul g.hq).add hj)).add g.hf).sub (.wc 1)

theorem keepM (hx:b.FreeWord x):b.WordIn (fun i=>(s i).lim)
    (fun i=>bit ((s i).view.active (x i))):=by
  let k i:=(s i).k
  let E:=FreeReads.scan b (fun i=>(s i).q)
  have p:=(g.tools.transfer E).power ((g.link E).labels (scanIndex g.hq))
    (fun i=>le_trans (le_of_lt ((s i.i).label i.hj)) (s i.i).cap)
  have z:=bitValue ((hx.transfer E).div p)
  have m:b.WordIn k (fun i=>mass (s i).f (s i).q (s i).i (x i)):=
    sumWord (g.hq.grain _) ((Small.self k).mono fun i=>(s i).qk) _ (z.grain _)
  have t:=m.cmp ((g.hh.add (.wc 1)).grain k)
  refine WordIn.congr (x:=fun i=>if mass (s i).f (s i).q (s i).i (x i)<(s i).h+1 then 1 else 0)
    ⟨PolyCan.weaken t.dry (Small.self _) ((Small.self _).mono fun _=>Nat.le_add_right ..),t.small⟩
    fun _=>by simp [bit,view,keepBall,Nat.lt_succ_iff]

end Program
end Lot
end Pro8.Mark204

namespace Pro8.Mark204.Lot
open Bench Ty GrayBank GrayMask
universe u


def Thin {ι:Type u} (s:ι→Lot):Prop:=∀d:Nat,∃C:Nat,∀i,d*(s i).a≤(s i).k+C

private theorem scalarDom {ι:Type u} {f g:ι→Nat} (C:Nat) (h:∀i,f i≤C*g i):Dom g f:=by
  refine ⟨C+1,fun i=>?_⟩
  rw [Nat.succ_mul,Nat.mul_succ];have:=h i;omega

theorem price {ι:Type u} {v:ι→Lot} (narrow:Thin v) (d:Nat):
    Dom (fun i=>2^(v i).k) (fun i=>((v i).lim+2)^d):=by
  obtain ⟨C,h⟩:=narrow (2*d)
  let k i:=(v i).k
  have envelope:=roomCost (k:=k) (n:=fun i=>2^(k i-k i/4)) d (fun _=>Nat.le_refl _)
  refine Dom.trans envelope (scalarDom (2^C*2^d) fun i=>?_)
  let L:=2^(v i).a
  have base:(v i).lim+2≤L*(2*(k i+2)):=by
    have u:1≤L:=Nat.two_pow_pos _
    have e:=Nat.le_mul_of_pos_left (k i) u
    dsimp [lim]
    change k i+L+2≤_
    rw [Nat.mul_left_comm,Nat.mul_add,Nat.mul_two]
    omega
  have lim:(v i).a*d≤C+(k i-k i/4):=by
    have s:=h i
    rw [Nat.mul_assoc,Nat.mul_comm d] at s
    unfold k;omega
  have bound:L^d≤2^C*(2^(k i-k i/4)+1):=by
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
    rw [←Nat.pow_add]
    unfold L
    rw [←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) lim
  apply Nat.le_trans (Nat.pow_le_pow_left base _)
  rw [Nat.mul_pow,Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul_right _ bound)
  exact Nat.le_of_eq (by ac0)

end Pro8.Mark204.Lot
namespace Pro8.CounterSupport.Batch.EdgeFrame
universe u
open Bench Ty GrayBank GrayMask Bare
set_option maxHeartbeats 1000000


structure Catalog (mask:Bool) where
  k:Nat
  bits:Nat
  tags:Nat
  active:Nat→Bool
  anchor:Nat→Nat
  fit:tags+bits≤k
  twoBits:2≤bits
  cardPos:0<Rank.before active (2^bits)
  valid:mask=true→∀x,anchor x=bit (active x)
namespace Catalog
variable {mask:Bool}
section
variable (v:Catalog mask)
def card:=Rank.before v.active (2^v.bits)
def lim:=v.k+2^v.bits
theorem bits_le:v.bits≤v.k:=by have:=v.fit;omega
theorem tags_le:v.tags≤v.k:=by have:=v.fit;omega
theorem cardCap:v.card≤2^v.bits:=
  le_trans (Nat.le_add_right ..) (Nat.le_of_eq (Rank.splitCount v.active _))
end
noncomputable section
variable [σ:Venue] {mode:Bool} {ι:Type u} {b:Bench mode ι} {V:ι→Catalog mask}
structure Plan (b:Bench mode ι) (V:ι→Catalog mask):Prop where
  tools:SpinBlock.Ready b (fun i=>(V i).k)
  hb:b.FreeWord (fun i=>(V i).bits)
  ht:b.FreeWord (fun i=>(V i).tags)
  read:∀{κ:Type u}{d:Bench mode κ}{φ:κ→ι}{x:κ→Nat}, d.FreeReads b φ→d.FreeWord x→
    d.WordIn (fun i=>(V (φ i)).lim) (fun i=>bit ((V (φ i)).active (x i))) ∧
    d.WordIn (fun i=>(V (φ i)).lim) (fun i=>(V (φ i)).anchor (x i))
namespace Plan
variable {x j:ι→Nat} (g:Plan b V)
include g
theorem link {κ:Type u} {c:Bench mode κ} {φ:κ→ι} (e:c.FreeReads b φ):Plan c (V ∘ φ):=
  ⟨g.tools.transfer e,g.hb.transfer e,g.ht.transfer e,fun t y=>g.read (t.next e) y⟩
theorem kit:Shear.Ready b (fun i=>(V i).k) (fun _=>0):=⟨g.tools,fun _=>Nat.zero_le _,.wc 0⟩
theorem sizeM:b.FreeWord (fun i=>2^(V i).bits):=g.tools.power g.hb (fun i=>(V i).bits_le)
theorem beforeM (hx:b.FreeWord x) (l:∀i,x i≤2^(V i).bits):
    b.WordIn (fun i=>(V i).lim) (fun i=>Rank.before (V i).active (x i)):=
  sumWord (hx.grain _) ((Small.self _).mono fun i=>le_trans (l i) (Nat.le_add_left ..))
    _ (g.read (FreeReads.scan b x) (scanIndex hx)).1

theorem seekM (hj:b.FreeWord j):
    b.WordIn (fun i=>(V i).lim)
      (fun i=>Rank.seek (V i).active (2^(V i).bits) (j i)):=by
  let E:=FreeReads.scan b (fun i=>2^(V i).bits)
  have y:=g.link E
  have r:=scanIndex g.sizeM
  have f:=(g.read E r).1
  have m:=y.beforeM r (fun i=>le_of_lt i.hj)
  have hit:=bothM f (sameM m ((hj.transfer E).grain _))
  refine sumWord (g.sizeM.grain _) ((Small.self _).mono fun _=>Nat.le_add_left ..) _ ?_
  refine (hit.mul (r.grain _)).congr fun i=>?_
  simp only [Rank.hit,bit,Function.comp_apply]
  split <;>simp [*]
end Plan
end

def Thin {ι:Type u} (V:ι→Catalog mask):Prop:=∀d:Nat,∃C:Nat,∀i,d*(V i).bits≤(V i).k+C

private theorem price {ι:Type u} {V:ι→Catalog mask} (thin:Thin V) (d:Nat):
    Dom (fun i=>2^(V i).k) (fun i=>((V i).lim+2)^d):=by
  let row i:Mark204.Lot:=⟨(V i).k,(V i).bits,1,1,0,0,(V i).bits_le,by decide,by decide,(V i).twoBits⟩
  exact Mark204.Lot.price (v:=row) thin d
structure Book [σ:Venue] {mode:Bool} {ι:Type u} (b:Bench mode ι) (s:ι→Catalog mask):Prop extends Plan b s where
  card:b.FreeWord fun i=>(s i).card
  rank:b.Now (Ty.a w) (fun i=>Tape.tab (2^(s i).bits) (Rank.before (s i).active))
  seek:b.Now (Ty.a w) (fun i=>Tape.tab (2^(s i).bits) (Rank.seek (s i).active (2^(s i).bits)))
  anchors:b.Now (Ty.a w) (fun i=>Tape.tab (2^(s i).bits) (s i).anchor)

section
variable [σ:Venue] {mode:Bool} {ι:Type u} {b:Bench mode ι} {s:ι→Catalog mask}

theorem Plan.book {t:Ty} {x:ι→t.Cell}
    (g:Plan b s) (thin:Thin s)
    (go:∀{d:Bench mode ι},d.FreeReads b id→Book d s→d.Moves (fun i=>2^(s i).k) t x):
    b.Moves (fun i=>2^(s i).k) t x:=by
  let S i:=(s i).lim
  let T i:=2^(s i).bits
  let E:=FreeReads.scan b T
  have p:=g.link E
  have y:=scanIndex g.sizeM
  have table (r:ι→Nat→Nat) (u:(b.scan T).WordIn (fun i=>S i.i) (fun i=>r i.i i.j)):
      b.Moves (fun i=>2^(s i).k) (Ty.a w) (fun i=>Tape.tab (T i) (r i)):=by
    obtain ⟨d,z⟩:=tabPoly (t:=w) (g.sizeM.grain S)
      ((Small.self S).mono fun _=>Nat.le_add_left ..) r u.dry
    exact Can.weaken z (price thin d)
  have r:=table (fun i=>Rank.before (s i).active) (p.beforeM y (fun i=>le_of_lt i.hj))
  have q:=table (fun i=>Rank.seek (s i).active (T i)) (p.seekM y)
  have a:=table (fun i=>(s i).anchor) (g.read E y).2
  have c:=g.beforeM g.sizeM (fun _=>le_refl _)
  obtain ⟨d,e⟩:=c.dry
  refine Pro9.B10.Sparse.hold (b:=b) (((r.pair q).pair a).pair (Can.weaken e (price thin d))) ?_
  intro D H B
  exact go H ⟨g.link H,⟨B.snd.toPoly _,(c.small.reindex id).trans H.covers⟩,
    B.fst.fst.fst,B.fst.fst.snd,B.fst.snd⟩

namespace Book
variable {x:ι→Nat} (g:Book b s)
include g

theorem link {κ:Type u} {d:Bench mode κ} {φ:κ→ι} (e:d.FreeReads b φ):
    Book d (s ∘ φ):=
  ⟨g.toPlan.link e,g.card.transfer e,g.rank.transfer e,g.seek.transfer e,g.anchors.transfer e⟩

theorem seekM (h:b.FreeWord x) :
    b.FreeWord (fun i=>Rank.seek (s i).active (2^(s i).bits) (x i%(s i).card)):=by
  have v:=Can.pick (t:=w) (n:=fun i=>2^(s i).bits)
    (fun i=>Rank.seek (s i).active (2^(s i).bits)) g.seek (h.residue g.card).toMoves
    (fun i=>Nat.lt_of_lt_of_le (Nat.mod_lt _ (s i).cardPos) (s i).cardCap)
  exact ⟨v.toPoly _,g.toPlan.sizeM.small.mono fun i=>le_of_lt (Rank.seek_lt _ (two_pow_pos _) _)⟩

theorem rankM (h:b.FreeWord x) (l:∀i,x i<2^(s i).bits):
    b.FreeWord (fun i=>Rank.before (s i).active (x i)):=by
  have v:=Can.pick (t:=w) (n:=fun i=>2^(s i).bits)
    (fun i=>Rank.before (s i).active) g.rank h.toMoves l
  exact ⟨v.toPoly _,g.card.small.mono fun i=>Rank.mono _ (le_of_lt (l i))⟩

theorem maskM (a:mask=true) (h:b.FreeWord x) (l:∀i,x i<2^(s i).bits):
    b.FreeWord (fun i=>bit ((s i).active (x i))):=by
  have v:=Can.pick (t:=w) (n:=fun i=>2^(s i).bits)
    (fun i j=>bit ((s i).active j)) (g.anchors.congr fun i=>by rw [show (s i).anchor=fun j=>bit ((s i).active j) from funext ((s i).valid a)]) h.toMoves l
  exact ⟨v.toPoly _,(Small.const _ 1).mono fun i=>by unfold bit;split<;>decide⟩
end Book
end
end Catalog
end Pro8.CounterSupport.Batch.EdgeFrame
namespace Pro8.Mark204.Lot
universe u
open CounterSupport.Batch.EdgeFrame
open Bench Ty GrayBank GrayMask

def layout (s:Lot):Catalog true:=
  ⟨s.k,s.a,0,s.view.active,fun x=>bit (s.view.active x),by simpa using s.cap,
    by have:=s.bits s.nonzero;have:=s.wide;omega,s.view.pos,fun _ _=>rfl⟩
structure Book [σ:Venue] {mode:Bool} {ι:Type u} (b:Bench mode ι) (s:ι→Lot):Prop extends Program b s where
  index:Catalog.Book b (layout ∘ s)

variable [σ:Venue] {mode:Bool} {ι:Type u} {b:Bench mode ι} {s:ι→Lot}

theorem Program.book {t:Ty} {x:ι→t.Cell}
    (g:Program b s) (thin:Thin s)
    (go:∀{d:Bench mode ι},d.FreeReads b id→Book d s→d.Moves (fun i=>2^(s i).k) t x):
    b.Moves (fun i=>2^(s i).k) t x:=by
  have p:Catalog.Plan b (layout ∘ s):=
    ⟨g.tools,g.ha,.wc 0,fun e x=>let f:=(g.link e).keepM x;⟨f,f⟩⟩
  exact p.book thin (fun e z=>go e ⟨g.link e,z⟩)

namespace Book
variable {x:ι→Nat} (g:Book b s)
include g

theorem link {κ:Type u} {d:Bench mode κ} {φ:κ→ι} (e:d.FreeReads b φ):
    Book d (s ∘ φ):=
  ⟨g.toProgram.link e,g.index.link e⟩

theorem size:b.FreeWord (fun i=>(s i).view.slots):=
  (g.tools.power (g.hk.sub g.ha) (fun _=>Nat.sub_le ..)).mul g.index.card

theorem back (h:b.FreeWord x):b.FreeWord (fun i=>(s i).view.back (x i)):=by
  exact (g.index.seekM h).add (g.toProgram.localN.mul (h.div g.index.card))

theorem down (h:b.FreeWord x):b.FreeWord (fun i=>(s i).view.down (x i)):=by
  have z:=g.index.rankM (h.residue g.toProgram.localN) (fun _=>Nat.mod_lt _ (two_pow_pos _))
  exact (z.residue g.index.card).add (g.index.card.mul (h.div g.toProgram.localN))

theorem active (h:b.FreeWord x):b.Now sc (fun i=>if (s i).view.active (x i) then 1 else 0):=by
  have v:=(g.index.maskM rfl (h.residue g.toProgram.localN) (fun _=>Nat.mod_lt _ (two_pow_pos _))).toMoves
  exact (v.branch Can.zero Can.one).congr fun i=>by
    rw [show ((layout ∘ s) i).active (x i%2^(s i).a)=(s i).view.active (x i) from (s i).view.periodic _];cases (s i).view.active (x i) <;>rfl
end Book
end Pro8.Mark204.Lot

end

namespace Pro8.Mark204
open Bench Ty
noncomputable section
universe u


def Run [σ:Venue] {m:Bool} {ι:Type u} (b:Bench m ι) (cl:Paint)
    (M N:ι→Nat) (A:ι→Op) (W:ι→Nat):Prop:=
  ∀⦃κ:Type u⦄ ⦃d:Bench m κ⦄ ⦃φ:κ→ι⦄ ⦃x:κ→Line⦄,
    d.FreeReads b φ→d.Now (ary cl) (fun i=>Tape.tab (M (φ i)) (x i))→
    d.Moves (fun i=>W (φ i)) (ary cl) (fun i=>Tape.tab (N (φ i)) (A (φ i) (x i)))
namespace Run
variable [σ:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {cl:Paint}
  {M N L W V:ι→Nat} {A B:ι→Op}

theorem weak (p:Run b cl M N A W) (h:Dom V W):Run b cl M N A V:=by
  intro κ d φ x e hx
  exact Can.weaken (p e hx) (by obtain ⟨C,y⟩:=h;exact ⟨C,fun i=>y (φ i)⟩)

theorem mono (p:Run b cl M N A W) (h:∀i,W i≤V i):Run b cl M N A V:=
  p.weak (Dom.of_le h)

theorem congr (p:Run b cl M N A W) (h:∀i,A i=B i):Run b cl M N B W:=by
  cases funext h;exact p

theorem chain (p:Run b cl N L A W) (q:Run b cl M N B V):
    Run b cl M L (fun i=>A i*B i) (fun i=>V i+W i):=by
  intro κ d φ x e hx
  refine Pro9.B10.Sparse.holdSum (b:=d) (W':=fun i=>W (φ i)) (q e hx) ?_
  intro C r y
  exact p (r.next e) y

theorem times (p:Run b cl N L A W) (q:Run b cl M N B W):
    Run b cl M L (fun i=>A i*B i) W:=(p.chain q).weak (Dom.two _)

theorem one:Run b cl N N (fun _=>1) W:=fun _ _ _ _ _ h=>h.anyCost

theorem zero (n:b.FreeWord N):Run b cl M N (fun _=>0) N:=by
  intro κ d φ x e _
  exact arrayNow (t:=c cl) (n.transfer e) (fun _ _=>0) Can.zero

theorem add (n:b.FreeWord N) (p:Run b cl M N A N) (q:Run b cl M N B N):
    Run b cl M N (fun i=>A i+B i) N:=by
  intro κ d φ x e hx
  refine Pro9.B10.Sparse.hold (b:=d) ((p e hx).pair (q e hx)) ?_
  intro C r y
  exact arrayNow (t:=c cl) (n.transfer (r.next e)) _
    ((scanNow y.fst).add (scanNow y.snd))

theorem sub (n:b.FreeWord N) (p:Run b cl M N A N) (q:Run b cl M N B N):
    Run b cl M N (fun i=>A i-B i) N:=by
  intro κ d φ x e hx
  refine Pro9.B10.Sparse.hold (b:=d) ((p e hx).pair (q e hx)) ?_
  intro C r y
  exact arrayNow (t:=c cl) (n.transfer (r.next e)) _
    ((scanNow y.fst).sub (scanNow y.snd))

theorem scale {v:ι→σ.K} (n:b.FreeWord N) (p:Run b cl M N A N) (c0:b.Now sc v):
    Run b cl M N (fun i=>v i • A i) N:=by
  intro κ d φ x e hx
  refine Pro9.B10.Sparse.hold (b:=d) (p e hx) ?_
  intro C r y
  exact arrayNow (t:=c cl) (n.transfer (r.next e)) _
    ((c0.transfer ((FreeReads.scan C _).next (r.next e))).mul (scanNow y))

theorem execute {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
    (p:Run (antimix m bank head) cl N N A W):Executes m cl bank N head A W 0:=
  Able.of_can (p (d:=⟨fun i:ι×Line=>bank.B i.1,Ty.p hdr (ary cl),
    fun i=>(head i.1,Tape.tab (N i.1) i.2)⟩) (φ:=Prod.fst) (x:=Prod.snd)
      ⟨Can.first,Small.self _⟩ Can.second)
end Run
end
end Pro8.Mark204

end

end
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing
open Venue hiding cat start
open Pro8.JointSelector Pro8.Bare Pro8.ChargedChart Pro8.MixedLifts
universe u

set_option maxHeartbeats 3200000
section


open Nat (mul_le_mul_right le_trans le_of_lt le_refl le_mul_of_pos_left le_mul_of_pos_right
  pow_le_pow_right)
open Pro8 Pro8.Label Pro8.ListCode64
namespace Pro8.Label.Panel
structure Thin (c:Panel)(k:Nat):Prop where
 time:0<c.t
 dim:c.r*c.t≤256*c.a
 startK:c.start≤k
 label:c.r*c.t+c.a≤k/2
 mp:0<c.m
 key:2^c.a≤k
namespace Thin
variable {c:Panel}{k:Nat}(s:Thin c k)
include s
theorem bdM:c.m≤k:=le_trans (Nat.sub_le ..) s.key
theorem dimK:c.r*c.t≤k:=by have:=s.label;omega
theorem bdR:c.r≤k:=(le_mul_of_pos_right _ s.time).via s.dimK
theorem bdL:c.L≤c.r:=by have:=s.time;unfold Panel.r;omega
theorem bit:c.a≤k:=by have:=s.label;omega
end Thin
end Pro8.Label.Panel

end

section
open Nat (le_mul_of_pos_left le_mul_of_pos_right le_of_lt le_refl mul_le_mul_right
  pow_le_pow_right)
open Bench Ty
namespace Pro8.Label.Panel
open Pro8 JointSelector Bare Shear Resolver Motion MixedLifts PathPaid
noncomputable section
variable [σ:Venue]
section
universe v
variable {mode:Bool}{ι:Type u}{b:Bench mode ι}{κ:Type v}{o:Bench mode κ}{φ:κ→ι}
 {C:ι→Panel}{K X Y D:ι→Nat}


structure ThinStock (b:Bench mode ι)(K:ι→Nat)(C:ι→Panel):Prop where
 kit:Shear.Ready b K fun i=>(C i).f
 shape:∀i,Thin (C i) (K i)
 k:b.FreeWord K
 a:b.FreeWord fun i=>(C i).a
 H:b.FreeWord fun i=>(C i).H
 L:b.FreeWord fun i=>(C i).L
 depth:b.FreeWord fun i=>(C i).b

namespace ThinStock
variable (q:ThinStock b K C)
include q
theorem lift (e:o.FreeReads b φ):ThinStock o (fun i=>K (φ i)) (fun i=>C (φ i)):=
 ⟨q.kit.link e,fun _=>q.shape _,q.k.transfer e,q.a.transfer e,q.H.transfer e,q.L.transfer e,q.depth.transfer e⟩
theorem m:b.FreeWord fun i=>(C i).m:=(q.kit.tools.power q.a fun i=>(q.shape i).bit).sub (.wc 1)
theorem r:b.FreeWord fun i=>(C i).r:=(WordIn.wc 1).add (q.L.add (q.H.add (.wc 3)))
theorem P:b.FreeWord fun i=>(C i).P:=q.kit.tools.power q.r fun i=>(q.shape i).bdR
theorem pairs:b.FreeWord fun i=>(C i).q:=q.P.mul q.P
theorem d:b.FreeWord fun i=>(C i).d:=(q.kit.tools.power q.L fun i=>(q.shape i).bdL.via (q.shape i).bdR).sub (.wc 1)
theorem t:b.FreeWord fun i=>(C i).t:=(WordIn.wc 3).mul q.d
theorem start:b.FreeWord fun i=>(C i).start:=((((WordIn.wc 2).mul q.kit.f).mul q.m).add ((((WordIn.wc 2).mul q.depth).mul (q.t.mul q.pairs)).add (q.depth.mul (q.t.mul q.pairs)))).add (q.depth.mul (q.t.mul (q.P.add (.wc 1))))
theorem top:b.FreeWord fun i=>(C i).top:=q.start.add (q.r.mul q.t)
theorem vol:Small K fun i=>(C i).volume:=by
 refine ((Small.self _).pow 256).mono fun i=>?_
 exact (pow_le_pow_right (by decide:0<2) (q.shape i).dim).via (by
   rw [Nat.mul_comm 256,Nat.pow_mul];exact Nat.pow_le_pow_left (q.shape i).key _)
theorem run {τ:Ty}{f:ι→τ.Cell}(x:b.FreeWord X)(y:b.FreeWord Y)(z:b.FreeWord D)
 (l:Small K X)(m:Small K Y)(n:Small K D)
 (e:∀{o:Bench mode ι},Gear o C→o.PolyWord X→o.PolyWord Y→o.PolyWord D→o.Computes τ f):
 b.PolyMoves K τ f:=by
 let o:Bench mode ι:=⟨K,p Ty.w (p Ty.w (p Ty.w (p Ty.w (p Ty.w Ty.w)))), fun i=>((C i).a,(C i).H,(C i).L,X i,Y i,D i)⟩
 have R:Small K fun i=>(C i).r:=(Small.self _).mono fun i=>(q.shape i).bdR
 have B:o.PolyWord (fun i=>(C i).L):=⟨Can.second.snd.fst,R.mono fun i=>(q.shape i).bdL⟩
 have S:Small K fun i=>(C i).count:=q.vol.mono fun i=>pow_le_pow_right (by decide)
    (mul_le_mul_right _ (q.shape i).bdL)
 have g:Gear o C:=
   let d:=(B.pow2 (S.mono fun i=>pow_le_pow_right (by decide) (le_mul_of_pos_right _ (q.shape i).time))).sub (.wc 1)
   ⟨⟨Can.first,(Small.self K).mono fun i=>(q.shape i).bit⟩,
     ⟨Can.second.fst,R.mono fun i=>by unfold Panel.r J;omega⟩,⟨B,d,(WordIn.wc 3).mul d,fun i=>(C i).honest,S⟩,
     q.vol,q.vol.mono fun i=>pow_le_pow_right (by decide) (le_mul_of_pos_left _ (by unfold Panel.r;omega)),
     (Small.self K).mono fun i=>(q.shape i).key⟩
 have A:=e g ⟨Can.second.snd.snd.fst,l⟩ ⟨Can.second.snd.snd.snd.fst,m⟩ ⟨Can.second.snd.snd.snd.snd,n⟩
 exact ((q.a.toMoves.pair (q.H.toMoves.pair (q.L.toMoves.pair (x.toMoves.pair
   (y.toMoves.pair z.toMoves))))).toPoly K).pipe (PolyCan.weaken A q.k.small (Small.self _))

theorem arm (m:b.FreeWord D)(on:Bool)(j:b.FreeWord X)(y:b.FreeWord Y)(l:∀i,X i<(C i).m):
 b.Now sc fun i=>(C i).drive on (D i) (X i) (Y i):=by
 cases on
 · have bit:=q.kit.bit y j fun i=>(le_of_lt (l i)).via (q.shape i).bdM
   refine (bit.toMoves.branch (Can.neg Can.one) Can.one).congr fun i=>?_
   simp only [drive,Bool.false_eq_true,↓reduceIte,Slab.chi_trunc]
   rw [chi,P_pick (l i) (by intro a _ e;simp [Ne.symm e])]
   split <;> simp_all
 exact ((m.sub j).toMoves.branch Can.zero Can.one).congr fun _=>by
   simp only [drive,↓reduceIte,prefixGain];split <;>split <;>first|rfl|omega
end ThinStock
end

end
end Pro8.Label.Panel
end

namespace Pro8.Mark204
section
open Bench Ty
noncomputable section
namespace Run
variable [σ:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {cl:Paint}
  {M N L W:ι→Nat} {A:ι→Nat→Op}
theorem fold (hl:b.FreeWord L) (f:ι→Nat→Op)
    (seed:Run b cl M N (fun i=>f i 0) W)
    (step:∀{κ:Type u} {d:Bench m κ} {φ:κ→During L} {x:κ→Line},
      d.FreeReads (b.scan L) φ→
      d.Now (ary cl) (fun i=>Tape.tab (M (φ i).i) (x i))→
      d.Now (ary cl) (fun i=>Tape.tab (N (φ i).i) (f (φ i).i (φ i).j (x i)))→
      d.Moves (fun i=>W (φ i).i) (ary cl)
        (fun i=>Tape.tab (N (φ i).i) (f (φ i).i ((φ i).j+1) (x i)))):
    Run b cl M N (fun i=>f i (L i)) (fun i=>W i+L i+L i*W i):=by
  intro κ d φ x e hx
  let len:=L ∘ φ
  let state (i:κ) j:=Tape.tab (N (φ i)) (f (φ i) j (x i))
  let r:=FreeReads.climbs (t:=ary cl) d len state
  let ψ:During len→During L:=fun i=>⟨φ i.i,i.j,i.hj⟩
  have y:=step (FreeReads.select (f:=ψ) (r.next e) Can.second.fst) (hx.transfer r)
    (tokenNow (t:=ary cl) d len state)
  exact Can.mono (Can.loop (t:=ary cl) (v:=state) (uB:=fun i _=>W (φ i))
    (hl.transfer e).toMoves (seed e hx) y (hl.transfer e).small) fun _=>by
      simp only [Bill.constant,Nat.zero_add];exact Nat.le_refl _

theorem combine (hl:b.FreeWord L)
    (h:Run (b.scan L) cl (N ∘ During.i) (N ∘ During.i)
      (fun i=>A i.i i.j) (W ∘ During.i)):
    Run b cl N N (fun i=>across (A i) (L i)) (fun i=>W i+L i+L i*W i):=by
  refine fold hl (fun i=>across (A i)) one ?_
  intro κ d φ x e _ y
  exact h e y

theorem sum (hl:b.FreeWord L) (hn:b.FreeWord N) (w:∀i,N i≤W i)
    (h:Run (b.scan L) cl (M ∘ During.i) (N ∘ During.i)
      (fun i=>A i.i i.j) (W ∘ During.i)):
    Run b cl M N (fun i=>S (A i) (L i)) (fun i=>W i+L i+L i*W i):=by
  refine fold hl (fun i=>S (A i)) ((zero hn).mono w) ?_
  intro κ d φ x e u y
  refine Pro9.B10.Sparse.hold (b:=d) (h e u) ?_
  intro C r a
  have n:=hn.transfer ((r.next e).next (FreeReads.scan b L))
  exact Can.mono (arrayNow (t:=c cl) n _ ((scanNow (y.transfer r)).add (scanNow a)))
    (fun i=>w (φ i).i)

theorem hornerPaid [Venue.Char0] {c:ι→Nat} {T:ι→Op}
    (hl:b.FreeWord L) (hn:b.FreeWord N) (hc:b.FreeWord c)
    (valid:∀i,L i≤c i) (w:∀i,N i≤W i) (z:∀i,c i≤W i)
    (h:Run b cl N N T W):
    Run b cl N N (fun i=>horner 1 (T i) (c i) (L i)) (fun i=>W i+L i+L i*W i):=by
  refine fold hl (fun i=>horner 1 (T i) (c i)) one ?_
  intro κ d φ x e u y
  let E:=e.next (FreeReads.scan b L)
  have n:=hn.transfer E
  have C:=FreeWord.numeralM (hc.transfer E)
  have j:=(scanIndex hl).transfer e
  have low (i:κ):(φ i).j<c (φ i).i:=Nat.lt_of_lt_of_le (φ i).hj (valid _)
  have d0:=(C.sub (Can.mono (FreeWord.numeralM j) (fun i=>Nat.le_of_lt (low i)))).inv (fun i h=>
    Nat.ne_of_gt (low i) (cast_inj.mp (subnull h)))
  refine Pro9.B10.Sparse.hold (b:=d) ((h E y).pair (Can.mono d0 (fun i=>z (φ i).i))) ?_
  intro B r a
  have v:=PathPaid.scaledAdd (cl:=cl) (b:=B) (n.transfer r).small a.snd (u.transfer r) a.fst
  exact Can.mono (v.congr fun i=>by
    simp only [horner,one_mul,Op.add_apply,Op.one_apply,Op.smul_apply,Op.mul_apply];rfl) (fun i=>w (φ i).i)
end Run
end

section
set_option maxHeartbeats 1500000
noncomputable section
namespace ListView
variable [σ:Venue] (v:ListView)
def inside (X:Op):Op:=v.compress*X*v.expand
theorem insideOne:v.inside 1=1:=by rw [inside,mul_one,v.inverse]
theorem insideTimes {B:Op} (A:Op) (h:Commute v.proj B):
    v.inside (A*B)=v.inside A*v.inside B:=by
  have e:v.proj*v.expand=v.expand:=by rw [←v.project,mul_assoc,v.inverse,mul_one]
  rw [inside,inside,inside,←mul_assoc,←mul_assoc,←mul_assoc _ v.compress,mul_assoc _ v.expand,v.project,
    mul_assoc _ v.proj,h.eq]
  simp only [mul_assoc,e]
theorem insideSum (A:Nat→Op) (n:Nat):
    v.inside (S A n)=S (fun j=>v.inside (A j)) n:=by
  simp only [inside,S_lmul,S_mul]
theorem insideAdd (A B:Op):v.inside (A+B)=v.inside A+v.inside B:=by
  rw [inside,inside,inside,left_distrib,right_distrib]
theorem insideSub (A B:Op):v.inside (A-B)=v.inside A-v.inside B:=by
  rw [inside,inside,inside,Op.mul_sub,Op.sub_mul]
theorem insideScale (c:σ.K) (A:Op):v.inside (c • A)=c • v.inside A:=by
  rw [inside,inside,Op.mul_smul,Op.smul_mul]
theorem insideHorner (c j:Nat) (A:Op):
    v.expand*horner 1 (v.inside A) c j*v.compress=horner v.proj A c j:=by
  induction j with
  | zero=>rw [horner,horner,mul_one,v.project]
  | succ j ih=>
    rw [horner,horner,left_distrib,right_distrib,mul_one,v.project,one_mul,Op.mul_smul,
      Op.smul_mul,←ih,inside,←mul_assoc,←mul_assoc,←mul_assoc,v.project]
    simp only [mul_assoc]
end ListView

namespace Lot
def N (s:Lot):Nat:=2^s.k
def L (s:Lot):Nat:=s.view.slots
variable [σ:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {cl:Paint}
  {s:ι→Lot} {j:ι→Nat}

namespace Book
variable (g:Book b s)
include g
theorem full:b.FreeWord (N ∘ s):=g.tools.power g.hk (fun _=>Nat.le_refl _)
theorem compress:Run b cl (N ∘ s) (L ∘ s) (fun i=>(s i).view.compress) (L ∘ s):=by
  intro κ d φ x e y
  let z:=g.link e
  let E:=FreeReads.scan d (L ∘ s ∘ φ)
  exact arrayNow (t:=c cl) z.size _ (Can.pick (t:=c cl) (n:=fun i:During (L ∘ s ∘ φ)=>N (s (φ i.i)))
    (fun i=>x i.i) (y.transfer E) ((z.link E).back (scanIndex z.size)).toMoves
      (fun i=>(s (φ i.i)).view.back_lt i.hj))

theorem expand:Run b cl (L ∘ s) (N ∘ s) (fun i=>(s i).view.expand) (N ∘ s):=by
  intro κ d φ x e y
  let z:=g.link e
  let E:=FreeReads.scan d (N ∘ s ∘ φ)
  have r:=scanIndex z.full
  exact arrayNow (t:=c cl) z.full _ (((z.link E).active r).mul
    (Can.pick (t:=c cl) (n:=fun i:During (N ∘ s ∘ φ)=>L (s (φ i.i))) (fun i=>x i.i)
      (y.transfer E) ((z.link E).down r).toMoves (fun i=>(s (φ i.i)).view.down_lt i.hj)))

theorem flip (hj:b.FreeWord j) (lt:∀i,j i<(s i).k):
    Run b cl (L ∘ s) (L ∘ s) (fun i=>(s i).view.inside (Match.flip (j i))) (L ∘ s):=by
  intro κ d φ x e y
  let z:=g.link e
  let E:=FreeReads.scan d (L ∘ s ∘ φ)
  let p:=z.link E
  have u:=p.back (scanIndex z.size)
  have kit:Shear.Ready b (fun i=>(s i).k) (fun _=>0):=⟨g.tools,fun _=>Nat.zero_le _,.wc 0⟩
  have r:=g.tools.power hj fun i=>Nat.le_of_lt (lt i)
  have a i:=Nat.pow_lt_pow_right (by decide:1<2) (lt i)
  have v:=(kit.link (E.next e)).xor u (r.transfer (E.next e))
    (fun i=>(s (φ i.i)).view.back_lt i.hj) (fun i=>a _)
  exact arrayNow (t:=c cl) z.size _ ((p.active v).mul
    (Can.pick (t:=c cl) (n:=fun i:During (L ∘ s ∘ φ)=>L (s (φ i.i))) (fun i=>x i.i)
      (y.transfer E) (p.down v).toMoves (fun i=>(s (φ i.i)).view.down_lt
        (WeightedAdjacency.valid_flip ((s (φ i.i)).view.back_lt i.hj) (lt _)))))

theorem lampPaid (hj:b.FreeWord j) (lt:∀i,j i<(s i).k):
    Run b cl (L ∘ s) (L ∘ s) (fun i=>(s i).view.inside (lamp (j i))) (L ∘ s):=by
  intro κ d φ x e y
  let z:=g.link e
  let E:=FreeReads.scan d (L ∘ s ∘ φ)
  let p:=z.link E
  have u:=p.back (scanIndex z.size)
  have h:=litNow p.tools u (hj.transfer (E.next e)) (fun i=>Nat.le_of_lt (lt _))
  refine arrayNow (t:=c cl) z.size _ ((h.mul (scanNow y)).congr ?_)
  intro i
  change lit (j (φ i.i)) ((s (φ i.i)).view.back i.j)*x i.i i.j = lit (j (φ i.i)) ((s (φ i.i)).view.back i.j)*((s (φ i.i)).view.compress*(s (φ i.i)).view.expand) (x i.i) i.j
  rw [ListView.inverse,Op.one_apply]
end Book
end Lot
end

noncomputable section
variable [σ:Venue]
namespace ListView
variable (v:ListView)
theorem insideLeft {A:Op} (h:Commute v.proj A) (B:Op):
    v.inside (A*B)=v.inside A*v.inside B:=by
  rw [inside,inside,inside,←mul_assoc,←mul_assoc,←mul_assoc _ v.compress,
    mul_assoc _ v.expand,v.project, mul_assoc v.compress A v.proj,←h.eq,
    ←mul_assoc v.compress v.proj, v.fixed]
end ListView
namespace Lot
variable (s:Lot)
def group (s:Lot) (j:Nat):Nat:=s.i*s.q+j
def startBit (s:Lot) (j:Nat):Nat:=2*s.f*(s.group j)
def dataLow (s:Lot) (j:Nat):Op:=low s.f (s.startBit j)
def pairBit (s:Lot) (j:Nat):Nat→Op:=residueBit s.f (s.startBit j)

theorem untouched {j:Nat} (away:∀r<s.q,j≠flag s.f (s.group r)):
    Commute s.view.proj (Match.flip j):=
  (Slot.tests (f:=s.f) (i:=s.i) (fun _ h=>(lampFlip (away _ h).symm).symm)
    (Nat.le_refl s.q) (fun n=>if decide (n≤s.h) then 1 else 0)).symm

theorem quiet {j n:Nat} (hn:n<s.f-1):
    Commute s.view.proj (Match.flip (s.startBit j+n)) ∧
    Commute s.view.proj (Match.flip (s.startBit j+s.f+n)):=by
  have no (r:Nat):s.startBit j+n≠flag s.f (s.group r) ∧ s.startBit j+s.f+n≠flag s.f (s.group r):=by
    dsimp only [startBit,flag]
    by_cases e:s.group j=s.group r
    · rw [e];omega
    have:=Match.block_gap e s.f
    omega
  exact ⟨s.untouched fun r _=>(no r).1,s.untouched fun r _=>(no r).2⟩

theorem pairQuiet {j n:Nat} (hn:n<s.f-1):Commute s.view.proj (s.pairBit j n):=by
  obtain ⟨x,y⟩:=s.quiet (j:=j) hn
  exact pairCommutes x y

theorem lowQuiet (j:Nat):Commute s.view.proj (s.dataLow j):=
  ballLow s.wide s.q s.i s.h (s.group j)


theorem products (A:Nat→Op) (n:Nat) (h:∀j<n,Commute s.view.proj (A j)):
    s.view.inside (across A n)=across (fun j=>s.view.inside (A j)) n:=by
  induction n with
  | zero=>exact s.view.insideOne
  | succ n ih=>rw [across,across,s.view.insideLeft (h n (by omega)),ih (fun _ e=>h _ (by omega))]

theorem lampQuiet (j:Nat):Commute s.view.proj (lamp j):=by
  refine Op.point fun x t=>?_
  simp only [ListView.proj,lamp,Op.mul_apply,diag_apply,mul_left_comm]
end Lot
end
end

noncomputable section
section
variable [σ:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {cl:Paint}
theorem Run.shorter {M N W n p:ι→Nat} {A:ι→Op} (h:Run b cl M N A (fun i=>W i+n i+n i*W i))
    (pos:∀i,0<W i) (p0:∀i,0<p i) (lt:∀i,n i≤p i):
    Run b cl M N A (fun i=>W i*p i):=by
  refine h.weak ⟨3,fun i=>?_⟩
  have a:=Nat.le_mul_of_pos_right (W i) (p0 i)
  have y:=Nat.le_trans (lt i) (Nat.le_mul_of_pos_left (p i) (pos i))
  have z:=Nat.mul_le_mul_left (W i) (lt i)
  dsimp only
  rw [Nat.mul_comm (n i)]
  omega

theorem Run.butterfly [Venue.Char0] {N:ι→Nat} {A B:ι→Op} (n:b.FreeWord N)
    (x:Run b cl N N A N) (y:Run b cl N N B N):
    Run b cl N N (fun i=>(2:σ.K)⁻¹ • ((1:Op)+A i+B i-A i*B i)) N:=
  Run.scale n (Run.sub n (Run.add n (Run.add n .one x) y) (x.times y)) halfM

namespace Lot
def C (s:Lot):Nat:=s.L*s.f
def D (s:Lot):Nat:=s.C*s.q
def B (s:Lot):Nat:=s.D*s.q
omit σ in
theorem lpos (s:Lot):0<s.L:=Nat.mul_pos (Nat.two_pow_pos _) s.view.pos
omit σ in
theorem lc (s:Lot):s.L≤s.C:=Nat.le_mul_of_pos_right _ s.wide
omit σ in
theorem cd (s:Lot):s.C≤s.D:=Nat.le_mul_of_pos_right _ s.nonzero
omit σ in
theorem db (s:Lot):s.D≤s.B:=Nat.le_mul_of_pos_right _ s.nonzero

namespace Book
variable [Venue.Char0] {s:ι→Lot} {j n:ι→Nat}
  (g:Book b s)
include g

theorem pairPaid (hj:b.FreeWord j) (hn:b.FreeWord n)
    (lj:∀i,j i<(s i).q) (ln:∀i,n i<(s i).f-1):
    Run b cl (L ∘ s) (L ∘ s)
      (fun i=>(s i).view.inside ((s i).pairBit (j i) (n i))) (L ∘ s):=by
  have start:b.FreeWord (fun i=>(s i).startBit (j i)):=
    ((WordIn.wc 2).mul g.hf).mul ((g.hi.mul g.hq).add hj)
  have lim (i:ι):(s i).startBit (j i)+2*(s i).f≤(s i).k:=
    Nat.le_trans ((s i).bits (lj i)) (s i).cap
  have x:=g.flip (cl:=cl) (start.add hn) (fun i=>by have:=lim i;have:=ln i;omega)
  have y:=g.flip (cl:=cl) ((start.add g.hf).add hn) (fun i=>by have:=lim i;have:=ln i;omega)
  refine (Run.butterfly g.size x y).congr ?_
  intro i
  dsimp only [pairBit,residueBit]
  rw [ListView.insideScale,ListView.insideSub,ListView.insideAdd,ListView.insideAdd,ListView.insideOne,
    ListView.insideTimes _ _ ((s i).quiet (j:=j i) (ln i)).2]

theorem dataPaid (hj:b.FreeWord j) (lj:∀i,j i<(s i).q):
    Run b cl (L ∘ s) (L ∘ s)
      (fun i=>(s i).view.inside ((s i).dataLow (j i))) (C ∘ s):=by
  let n i:=(s i).f-1
  have hn:b.FreeWord n:=g.hf.sub (.wc 1)
  let E:=FreeReads.scan b n
  have p:=Run.combine (N:=L ∘ s) (W:=L ∘ s)
    (A:=fun i r=>(s i).view.inside ((s i).pairBit (j i) r)) hn
    ((g.link E).pairPaid (cl:=cl) (hj.transfer E) (scanIndex hn) (fun i=>lj i.i) (fun i=>i.hj))
  exact (p.shorter (fun i=>(s i).lpos) (fun i=>(s i).wide) (fun _=>Nat.sub_le ..)).congr
    fun i=>by
      rw [←(s i).products _ _ (fun _ h=>(s i).pairQuiet h),pairBit]
      rfl

theorem hitPaid (hj:b.FreeWord j) (lj:∀i,j i<(s i).q):
    Run b cl (L ∘ s) (L ∘ s)
      (fun i=>(s i).view.inside (hit (s i).f ((s i).group (j i)))) (C ∘ s):=by
  have x:=g.flip (cl:=cl) (g.toProgram.labels hj) (fun i=>Nat.lt_of_lt_of_le
    ((s i).label (lj i)) (s i).cap)
  exact ((x.mono (fun i=>(s i).lc)).times (g.dataPaid hj lj)).congr
    fun i=>((s i).view.insideTimes _ ((s i).lowQuiet (j i))).symm

theorem bothPaid (hj:b.FreeWord j) (lj:∀i,j i<(s i).q):
    Run b cl (L ∘ s) (L ∘ s)
      (fun i=>(s i).view.inside (up (s i).f ((s i).group (j i)))) (C ∘ s) ∧
    Run b cl (L ∘ s) (L ∘ s)
      (fun i=>(s i).view.inside (downHit (s i).f ((s i).group (j i)))) (C ∘ s):=by
  have x:=g.lampPaid (cl:=cl) (g.toProgram.labels hj) (fun i=>Nat.lt_of_lt_of_le
    ((s i).label (lj i)) (s i).cap)
  have y:=g.hitPaid (cl:=cl) hj lj
  constructor
  · exact ((x.mono (fun i=>(s i).lc)).times y).congr
      fun i=>((s i).view.insideLeft ((s i).lampQuiet _) _).symm
  refine ((((Run.sub g.size .one x).mono (fun i=>(s i).lc))).times y).congr ?_
  intro i
  rw [downHit,ListView.insideLeft _ ((Commute.one_right _).sub_right ((s i).lampQuiet _)),
    ListView.insideSub,ListView.insideOne];rfl
end Book
end Lot
end

namespace Lot
section
open Nat (le_of_lt le_trans le_refl)
def Budget (s:Lot):Prop:=
  Pro9.B10.Q64.SquarePanel.LowBall.ball s.q s.h * (s.q*s.f)^2 ≤ 4*2^s.q

theorem spend {s:Lot} (x:s.Budget):s.B≤4*s.N:=by
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos s.q)
  have p:s.q*s.f*s.q≤(s.q*s.f)^2:=by
    rw [Nat.pow_two];exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ s.wide)
  have h:=le_trans (Nat.mul_le_mul_left _ p) x
  dsimp only [B,D,C,L,N]
  rw [show s.view.slots*s.f*s.q*s.q*2^s.q=s.view.slots*2^s.q*(s.q*s.f*s.q) by ac0,
    s.scaled,Nat.mul_right_comm, Nat.mul_right_comm 4]
  exact Nat.mul_le_mul_right _ h

def shiftOp [σ:Venue] (s:Lot) (dn:Bool):Op:=
  if dn then downSector s.f s.q s.i else sector s.f s.q s.i

variable [σ:Venue] [Venue.Char0] {m:Bool} {ι:Type u} {b:Bench m ι} {cl:Paint}
    {s:ι→Lot} {c:ι→Nat}
namespace Book
variable (g:Book b s)
include g

theorem upDown (dn:Bool):
    Run b cl (L ∘ s) (L ∘ s)
      (fun i=>(s i).view.inside ((s i).shiftOp dn)) (D ∘ s):=by
  let E:=FreeReads.scan b (fun i=>(s i).q)
  have z:=(g.link E).bothPaid (cl:=cl) (scanIndex g.hq) (fun i=>i.hj)
  let A (i:ι) (r:Nat):=(s i).view.inside
    (if dn then downHit (s i).f ((s i).group r) else up (s i).f ((s i).group r))
  have u:Run (b.scan (fun i=>(s i).q)) cl (L ∘ s ∘ During.i) (L ∘ s ∘ During.i)
      (fun i=>A i.i i.j) (C ∘ s ∘ During.i):=by cases dn;exact z.1;exact z.2
  have p:=Run.sum (A:=A) (W:=C ∘ s) (M:=L ∘ s) g.hq g.size (fun i=>(s i).lc) u
  refine (p.shorter (fun i=>le_trans (s i).lpos (s i).lc) (fun i=>(s i).nonzero) (fun _=>le_refl _)).congr ?_
  intro i
  cases dn <;> exact ((s i).view.insideSum _ _).symm

theorem poly (hc:b.FreeWord c) (hc0:∀i,(s i).h≤c i) (h:∀i,c i≤(s i).q)
    (dn:Bool):
    Run b cl (L ∘ s) (L ∘ s)
      (fun i=>horner 1 ((s i).view.inside ((s i).shiftOp dn)) (c i) (s i).h) (B ∘ s):=by
  have ld (i:ι): (s i).L≤(s i).D:=le_trans (s i).lc (s i).cd
  have z (i:ι):c i≤(s i).D:=le_trans (h i)
    (Nat.le_mul_of_pos_left _ (le_trans (s i).lpos (s i).lc))
  have a:=Run.hornerPaid g.hh g.size hc hc0 ld z (g.upDown (cl:=cl) dn)
  exact a.shorter (fun i=>le_trans (s i).lpos (ld i)) (fun i=>(s i).nonzero)
    (fun i=>le_trans (hc0 i) (h i))

omit [Venue.Char0] in
theorem lift {A:ι→Op} (cost:∀i,(s i).Budget) (h:Run b cl (L ∘ s) (L ∘ s) A (B ∘ s)):
    Run b cl (N ∘ s) (N ∘ s)
      (fun i=>(s i).view.expand*A i*(s i).view.compress) (N ∘ s):=by
  have p:Run b cl (L ∘ s) (L ∘ s) A (N ∘ s):=h.weak ⟨4,fun i=>by
    have:=spend (cost i);dsimp only [Function.comp_apply];omega⟩
  exact (g.expand.times p).times (g.compress.mono fun i=>(s i).view.capSlots)

theorem polynomial (cost:∀i,(s i).Budget)
    (hc:b.FreeWord c) (hc0:∀i,(s i).h≤c i) (h:∀i,c i≤(s i).q)
    (dn:Bool):
    Run b cl (N ∘ s) (N ∘ s)
      (fun i=>horner (s i).view.proj ((s i).shiftOp dn) (c i) (s i).h) (N ∘ s):=
  (g.lift cost (g.poly hc hc0 h dn)).congr fun i=>(s i).view.insideHorner ..
end Book
end

section
variable [σ:Venue] (s:Lot)
def data (s:Lot):Op:=across s.dataLow s.q

theorem exitData:s.data*s.view.expand=s.view.expand*s.view.inside s.data:=by
  have comm:Commute s.view.proj s.data:=acrossComm fun j _=>s.lowQuiet j
  rw [ListView.inside,←mul_assoc,←mul_assoc,s.view.project,comm.eq,
    mul_assoc,←s.view.project,mul_assoc s.view.expand,s.view.inverse,mul_one]

def rectangle (s:Lot):Op:=
  s.view.inside s.data * horner 1 (s.view.inside (s.shiftOp false)) s.h s.h *
    s.view.inside (parityLow s.f s.q s.i) * horner 1 (s.view.inside (s.shiftOp true)) s.h s.h

theorem decode {c t:Nat} (h:s.h=s.q-c-1):
    complement s.f s.q s.i * (s.view.expand*s.rectangle*s.view.compress)=cross s.f s.q s.i c t:=by
  dsimp only [cross]
  rw [←h,fused s.wide]
  change _=complement s.f s.q s.i*s.data * horner s.view.proj (s.shiftOp false) s.h s.h *
    parityLow s.f s.q s.i * horner s.view.proj (s.shiftOp true) s.h s.h
  rw [←s.view.insideHorner,←s.view.insideHorner,rectangle]
  have p:∀X:Op,s.data*(s.view.expand*X)=s.view.expand*(s.view.inside s.data*X):=by
    intro X;rw [←mul_assoc,s.exitData,mul_assoc]
  simp only [mul_assoc,p]
  simp only [ListView.inside,mul_assoc]
namespace Book
variable [Venue.Char0] {m:Bool} {ι:Type u} {b:Bench m ι} {cl:Paint}
    {v:ι→Lot} (g:Book b v)
include g

theorem allData:
    Run b cl (L ∘ v) (L ∘ v) (fun i=>(v i).view.inside (v i).data) (D ∘ v):=by
  let E:=FreeReads.scan b (fun i=>(v i).q)
  have r:=(g.link E).dataPaid (cl:=cl) (scanIndex g.hq) (fun i=>i.hj)
  have z:=Run.combine (A:=fun i j=>(v i).view.inside ((v i).dataLow j))
    (N:=L ∘ v) (W:=C ∘ v) g.hq r
  exact (z.shorter (fun i=>Nat.le_trans (v i).lpos (v i).lc)
    (fun i=>(v i).nonzero) (fun _=>Nat.le_refl _)).congr fun i=>
      ((v i).products _ _ (fun j _=>(v i).lowQuiet j)).symm

omit [Venue.Char0] in
theorem signs:
    Run b cl (L ∘ v) (L ∘ v)
      (fun i=>(v i).view.inside (parityLow (v i).f (v i).q (v i).i)) (D ∘ v):=by
  let E:=FreeReads.scan b (fun i=>(v i).q)
  let z:=g.link E
  have r:=z.lampPaid (cl:=cl) (z.toProgram.labels (scanIndex g.hq))
    (fun i=>Nat.lt_of_lt_of_le ((v i.i).label i.hj) (v i.i).cap)
  let A (i:ι) (j:Nat):=phaseBit (v i).f ((v i).group j)
  have p:Run (b.scan (fun i=>(v i).q)) cl (L ∘ v ∘ During.i) (L ∘ v ∘ During.i)
      (fun i=>(v i.i).view.inside (A i.i i.j)) (C ∘ v ∘ During.i):=by
    refine ((Run.sub z.size (Run.sub z.size .one r) r).mono
      (fun i=>(v i.i).lc)).congr ?_
    intro i
    dsimp only [A,phaseBit,refl,void]
    rw [ListView.insideSub,ListView.insideSub,ListView.insideOne];rfl
  have u:=Run.combine (A:=fun i j=>(v i).view.inside (A i j))
    (N:=L ∘ v) (W:=C ∘ v) g.hq p
  refine (u.shorter (fun i=>Nat.le_trans (v i).lpos (v i).lc)
    (fun i=>(v i).nonzero) (fun _=>Nat.le_refl _)).congr ?_
  intro i
  rw [←phaseAlong]
  exact ((v i).products (A i) _ (fun j _=>((Commute.one_right _).sub_right ((v i).lampQuiet _)).sub_right
    ((v i).lampQuiet _))).symm

theorem core (h:∀i,(v i).h≤(v i).q):
    Run b cl (L ∘ v) (L ∘ v) (rectangle ∘ v) (B ∘ v):=
  (((g.allData.mono fun i=>(v i).db).times (g.poly g.hh (fun _=>Nat.le_refl _) h false)).times
    (g.signs.mono fun i=>(v i).db)).times (g.poly g.hh (fun _=>Nat.le_refl _) h true)
end Book
end

end Lot

section
variable [σ:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {cl:Paint}
theorem Run.closed {N W:ι→Nat} {A:ι→Op}
    (h:Executes m cl (Bank.closed b.size) N (hdr:=b.tray) b.env A W 0):
    Run b cl N N A W:=by
  intro κ d φ x e y
  let B:Bench m (ι×Line):=⟨fun i=>b.size i.1,Ty.p b.tray (ary cl),
    fun i=>(b.env i.1,Tape.tab (N i.1) i.2)⟩
  have p:B.Moves (fun i=>W i.1) (ary cl) (fun i=>Tape.tab (N i.1) (A i.1 i.2)):=h
  exact p.transfer (f:=fun i=>(φ i,x i)) ⟨e.prep.pair y,e.covers⟩

namespace Lot
variable {s:ι→Lot} {j c t:ι→Nat}
theorem Program.invert (g:Program b s):
    Run b cl (N ∘ s) (N ∘ s)
      (fun i=>complement (s i).f (s i).q (s i).i) (N ∘ s):=by
  let E:=FreeReads.scan b (fun i=>(s i).q)
  exact Run.closed (maskFlip (r:=fun i r=>flag (s i).f ((s i).group r))
    g.tools g.hq (fun i=>(s i).qk) ((g.link E).labels (scanIndex g.hq))
    (fun i _ h=>Nat.lt_of_lt_of_le ((s i).label h) (s i).cap))

theorem Book.crossPaid [Venue.Char0] (g:Book b s) (cost:∀i,(s i).Budget)
    (h:∀i,(s i).h=(s i).q-c i-1):
    Run b cl (N ∘ s) (N ∘ s)
      (fun i=>cross (s i).f (s i).q (s i).i (c i) (t i)) (N ∘ s):=
  (g.toProgram.invert.times (g.lift cost (g.core fun i=>by rw [h i];omega))).congr
    fun i=>(s i).decode (h i)

theorem Program.withBook {A:ι→Op} (g:Program b s) (thin:Thin s)
    (p:∀{κ:Type u} {d:Bench m κ} {φ:κ→ι},d.FreeReads b φ→Book d (s ∘ φ)→
      Run d cl (N ∘ s ∘ φ) (N ∘ s ∘ φ) (A ∘ φ) (N ∘ s ∘ φ)):
    Run b cl (N ∘ s) (N ∘ s) A (N ∘ s):=by
  intro κ d φ x e y
  have small:Thin (s ∘ φ):=fun z=>by obtain ⟨D,h⟩:=thin z;exact ⟨D,fun i=>h (φ i)⟩
  refine (g.link e).book small ?_
  intro B r v
  have H:=p (r.next e) v
  exact H (φ:=id) ⟨Can.id,Small.self _⟩ (y.transfer r)

theorem Program.tails [Venue.Char0] (g:Program b s) (thin:Thin s) (cost:∀i,(s i).Budget)
    (hc:b.FreeWord c) (hc0:∀i,(s i).h≤c i) (h:∀i,c i≤(s i).q) (dn:Bool):
    Run b cl (N ∘ s) (N ∘ s)
      (fun i=>horner (s i).view.proj ((s i).shiftOp dn) (c i) (s i).h) (N ∘ s):=by
  refine g.withBook thin ?_
  intro κ d φ e v
  exact v.polynomial (fun i=>cost (φ i)) (hc.transfer e) (fun i=>hc0 _) (fun i=>h _) dn

theorem Program.crossPaid [Venue.Char0] (g:Program b s) (thin:Thin s) (cost:∀i,(s i).Budget)
    (h:∀i,(s i).h=(s i).q-c i-1):
    Run b cl (N ∘ s) (N ∘ s)
      (fun i=>cross (s i).f (s i).q (s i).i (c i) (t i)) (N ∘ s):=by
  refine g.withBook thin ?_
  intro κ d φ e v
  exact v.crossPaid (c:=c ∘ φ) (t:=t ∘ φ) (fun i=>cost (φ i)) (fun i=>h _)

theorem Program.exterior (g:Program b s) (h:∀i,(s i).a+(s i).i<(s i).k):
    Run b cl (N ∘ s) (N ∘ s) (fun i=>lamp ((s i).a+(s i).i)) (N ∘ s) ∧
    Run b cl (N ∘ s) (N ∘ s) (fun i=>1-lamp ((s i).a+(s i).i)) (N ∘ s) ∧
    Run b cl (N ∘ s) (N ∘ s) (fun i=>mark ((s i).a+(s i).i)) (N ∘ s):=by
  have x:Run b cl (N ∘ s) (N ∘ s) (fun i=>lamp ((s i).a+(s i).i)) (N ∘ s):=
    Run.closed (lampPaid g.tools (g.ha.add g.hi) h)
  exact ⟨x,Run.closed (voidPaid g.tools (g.ha.add g.hi) h),
    x.times (Run.closed (GrayBank.flip_paid g.tools (g.ha.add g.hi) h))⟩
end Lot
end

section
variable [σ:Venue] [Venue.Char0] {mode:Bool} {ι:Type u}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {k m q f a c t:ι→Nat}
theorem Board.compact (g:Board (antimix mode bank head) k m q f a)
    (hk:(antimix mode bank head).FreeWord k)
    (hc:(antimix mode bank head).FreeWord c)
    (ht:(antimix mode bank head).FreeWord t)
    (hm:∀i,0<m i) (hq:∀i,0<q i)
    (le:∀i,c i≤q i)
    (radius:∀i,c i-t i=q i-c i-1)
    (narrow:∀d:Nat,∃C:Nat,∀i,d*a i≤k i+C)
    (cost:∀i,Pro9.B10.Q64.SquarePanel.LowBall.ball (q i) (c i-t i) * (q i*f i)^2 ≤ 4*2^q i):
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>S (fun j=>(1-lamp (a i+j))*tail (f i) (q i) j (c i) (t i)) (m i))
      (fun i=>2^k i*m i) 0 ∧
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>S (fun j=>lamp (a i+j)*horner (ball (f i) (q i) j (c i-t i))
        (downSector (f i) (q i) j) (c i) (c i-t i)) (m i))
      (fun i=>2^k i*m i) 0 ∧
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>ink (a i) (m i) (fun j=>cross (f i) (q i) j (c i) (t i)))
      (fun i=>2^k i*m i) 0:=by
  let b:=antimix mode bank head
  let N i:=2^k i
  let s (i:During m):Lot:=⟨k i.i,a i.i,f i.i,q i.i,i.j,c i.i-t i.i,
    by have:=g.room i.i;omega,g.pos _,hq _,Nat.le_trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ i.hj)) (g.fit _)⟩
  let E:=FreeReads.scan b m
  have u:Lot.Program (b.scan m) s:=⟨g.tools.transfer E,hk.transfer E,g.ha.transfer E,
    g.hf.transfer E,g.hq.transfer E,scanIndex g.hm,(hc.sub ht).transfer E⟩
  have th:Lot.Thin s:=fun d=>by obtain ⟨C,h⟩:=narrow d;exact ⟨C,fun i=>h i.i⟩
  have bd (i:During m):(s i).Budget:=cost i.i
  have z:=u.exterior (cl:=cl) (fun i=>by
    have:=g.room i.i;dsimp only [s];have:=i.hj;omega)
  have endSum (X:ι→Nat→Op) (r:Run (b.scan m) cl (N ∘ During.i) (N ∘ During.i)
      (fun i=>X i.i i.j) (N ∘ During.i)):
      Executes mode cl bank N head (fun i=>S (X i) (m i)) (fun i=>N i*m i) 0:=
    ((Run.sum (A:=X) (M:=N) (N:=N) (W:=N) g.hm (g.tools.power hk (fun _=>Nat.le_refl _))
      (fun _=>Nat.le_refl _) r).shorter (fun _=>Nat.two_pow_pos _) hm (fun _=>Nat.le_refl _)).execute
  have y:=u.tails (cl:=cl) th bd (hc.transfer E) (fun _=>Nat.sub_le ..) (fun i=>le i.i)
  exact ⟨endSum (fun i j=>(1-lamp (a i+j))*tail (f i) (q i) j (c i) (t i))
      (z.2.1.times (y false)),
    endSum (fun i j=>lamp (a i+j)*horner (ball (f i) (q i) j (c i-t i))
      (downSector (f i) (q i) j) (c i) (c i-t i)) (z.1.times (y true)),
    endSum (fun i j=>mark (a i+j)*cross (f i) (q i) j (c i) (t i))
      (z.2.2.times (u.crossPaid (c:=c ∘ During.i) (t:=t ∘ During.i) th bd (fun i=>radius i.i)))⟩
end

end

section
set_option maxHeartbeats 1500000
noncomputable section
variable [σ:Venue]
namespace Slot
theorem middle (f q:Nat):Slot f q (Mark204.middle f q):=
  ((parity f q).mul (zetaD f q)).mul (parity f q)
theorem garnish (f q:Nat):Slot f q (Mark204.garnish f q):=
  (parity f q).mul (complement f q)
theorem chunksOp (f q:Nat):Slot f q (Mark204.chunksOp f q):=chunk f q
end Slot

variable [Venue.Char0] {mode:Bool} {ι:Type u}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {k r f j:ι→Nat}

theorem Kpaid (g:SpinBlock.Ready (antimix mode bank head) k)
    (hk:(antimix mode bank head).FreeWord k)
    (hr:(antimix mode bank head).FreeWord r)
    (_hf:(antimix mode bank head).FreeWord f)
    (hj:(antimix mode bank head).FreeWord j)
    (p:∀i,0<f i) (lt:∀i,r i≤f i) (fit:∀i,j i+2*r i≤k i):
    Executes mode cl bank (fun i=>2^k i) head (fun i=>K (r i) (j i)) (fun i=>2^k i*f i) 0:=by
  let b:=antimix mode bank head
  let N i:=2^k i
  let E:=FreeReads.scan b r
  have n:b.FreeWord N:=g.power hk (fun _=>Nat.le_refl _)
  have flip {s:During r→Nat} (u:(b.scan r).FreeWord s) (h:∀i,s i<k i.i):
      Run (b.scan r) cl (N ∘ During.i) (N ∘ During.i) (fun i=>Match.flip (s i)) (N ∘ During.i):=
    Run.closed (GrayBank.flip_paid (g.transfer E) u h)
  have x:=flip ((hj.transfer E).add (scanIndex hr)) (fun i=>by have:=fit i.i;have:=i.hj;omega)
  have y:=flip (((hj.add hr).transfer E).add (scanIndex hr)) (fun i=>by have:=fit i.i;have:=i.hj;omega)
  have bit:=Run.butterfly (n.transfer E) x y
  have all:=Run.combine (A:=fun i=>residueBit (r i) (j i)) (N:=N) (W:=N) hr bit
  exact ((all.shorter (fun _=>Nat.two_pow_pos _) p lt).congr
    (B:=fun i=>K (r i) (j i)) (fun i=>sliceK ..)).execute
end
end

noncomputable section
section
variable [σ:Venue] {a m q f r i j h:Nat} {x:Nat→Op} {A:Op}


def rest (m q f r i:Nat):Op:=K r (2*f*(m*q)+2*r*i)
theorem localRest [Venue.Char0] (fit:2*f*(m*q)+2*r*m≤a):Local a m (rest m q f r):=by
  intro i hi j hj
  have t:=Nat.mul_le_mul_left (2*r) hi
  rw [Nat.mul_succ] at t
  exact ⟨(KComm (fun _ _ _=>lampFlip (by omega))).symm,(KComm (fun _ _ _=>flipFlip ..)).symm⟩
end

section
variable [σ:Venue] [Venue.Char0] {a m q f:Nat}


omit [Venue.Char0] in
theorem mirrorF (hf:1≤f) (fit:2*f*(m*q)≤a):
    fullF f q m*ink a m (zeta f q)*fullF f q m=ink a m (zetaD f q):=by
  have u:=Slot.complement f q
  exact mirrorInk (u.apart u hf) (fun _ _=>complementInv hf q _)
    (u.localAt hf fit) (u.apart (Slot.zeta f q) hf) (fun _ _=>flipZeta hf q _)

omit [Venue.Char0] in
theorem mirrorJ (hf:1≤f) (fit:2*f*(m*q)≤a):
    fullJ f q m*ink a m (zetaD f q)*fullJ f q m=ink a m (middle f q):=by
  have u:=Slot.parity f q
  exact mirrorInk (u.apart u hf) (fun _ _=>phaseInv f q _)
    (u.localAt hf fit) (u.apart (Slot.zetaD f q) hf) (fun _ _=>rfl)

end

section
variable [σ:Venue] {a m q f c t:Nat}


def downEnd (f q c t i:Nat):Op:=horner (ball f q i (c-t)) (downSector f q i) c (c-t)
def lowEnd (f q c t i:Nat):Op:=term (sector f q i) t*tail f q i c t
def highEnd (f q c t i:Nat):Op:=
  complement f q i*(downEnd f q c t i*term (downSector f q i) t)*complement f q i

theorem layerLow (hf:1≤f) (fit:2*f*(m*q)≤a) (c t:Nat):
    Path.ad (layer m q f a t) (post a m (fun i=>tail f q i c t))=
      ink a m (lowEnd f q c t):=by
  have x:=Slot.layer f q t
  have y:=Slot.tail f q c t
  exact inkPost (x.localAt hf fit) (y.localAt hf fit) (x.apart y hf)

theorem layerHigh (hf:1≤f) (fit:2*f*(m*q)≤a) (c t:Nat):
    let P:=fullF f q m
    P*Path.ad (pre a m (downEnd f q c t)) (P*layer m q f a t*P)*P=
      ink a m (highEnd f q c t):=by
  have x:=Slot.layer f q t
  have y:Slot f q (downEnd f q c t):=Slot.downTail f q c t
  have z:Slot f q (fun i=>term (downSector f q i) t):=((Slot.down f q).pow t).scale _
  have u:=Slot.complement f q
  have p:fullF f q m*layer m q f a t*fullF f q m=ink a m (fun i=>term (downSector f q i) t):=
    mirrorInk (u.apart u hf) (fun _ _=>complementInv hf q _)
      (u.localAt hf fit) (u.apart x hf) (fun i _=>termMirror hf q i t)
  dsimp only
  rw [p,preInk (y.localAt hf fit) (z.localAt hf fit) (y.apart z hf)]
  exact mirrorInk (u.apart u hf) (fun _ _=>complementInv hf q _)
    (u.localAt hf fit) (u.apart (y.mul z) hf) (fun _ _=>rfl)

theorem joinInk [Venue.Char0] (hf:1≤f) (e:c-t+c+1=q) (p:c-t+t=c) (a m:Nat):
    dense m q f a t + ink a m (lowEnd f q c t) + ink a m (highEnd f q c t) +
      ink a m (fun i=>cross f q i c t)=ink a m (zeta f q):=by
  unfold dense ink
  rw [←S_add,←S_add,←S_add]
  refine S_congr fun i _=>?_
  rw [sweep hf e p i]
  simp only [part,Nat.zero_add,term,lowEnd,highEnd,downEnd,left_distrib,mul_assoc]
end

end
end

section
open Bench Ty ShortMark
noncomputable section
variable [σ:Venue] [Venue.Char0] {mode:Bool} {ι:Type u}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {k m q f a t U F:ι→Nat}


theorem three (A X:Op):
    (2:σ.K)⁻¹ • (Path.ad A (Path.ad A X)+Path.ad A X)=
      (2:σ.K)⁻¹ • ((A*A+A)*X+X*(A*A-A))-A*X*A:=by
  have e:Path.ad A (Path.ad A X)+Path.ad A X=
      ((A*A+A)*X+X*(A*A-A))-(2:σ.K) • (A*X*A):=by
    simp only [Path.ad,Op.mul_sub,Op.sub_mul,right_distrib,Op.dbl ]
    simp only [sub_eq_add_neg,neg_plus,opp,mul_assoc]
    ac0
  rw [e,show ∀(u v:Op),(2:σ.K)⁻¹ • (u-v)= (2:σ.K)⁻¹ • u-(2:σ.K)⁻¹ • v from
    fun _ _=>Op.point fun _ _=>mminus ..,←Op.smul_mul_smul,inv_mul_cancel two_ne_zero,Op.smul_one]

theorem Board.economy (v:Board (antimix mode bank head) k m q f a)
    {p:ι→Nat} (ok:∀i,m i*q i≤p i ∧ 2*f i*p i≤a i)
    (h:Executes mode cl bank (fun i=>2^k i) head (fun i=>filtered (p i) (f i) (m i*q i)) U F):
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>S (machine (a i) (f i) (q i)) (m i))
      (fun i=>3*U i+12*2^k i) (fun i=>3*F i):=by
  let b:=antimix mode bank head
  let n i:=m i*q i
  have hn:b.FreeWord n:=v.hm.mul v.hq
  let E:=FreeReads.scan b n
  have x (i:ι) (j:Nat) (hj:j<n i):
      flag (f i) j<a i+m i ∧ a i+j/q i<a i+m i:=by
    have l:=Nat.le_trans (Tree.block_fit hj) (v.fit i)
    have z:=v.pos i
    have p:0<q i:=Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hj)
    exact ⟨by unfold flag;omega,Nat.add_lt_add_left ((Nat.div_lt_iff_lt_mul p).mpr hj) _⟩
  have bound (i:ι):n i≤k i:=Nat.le_trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide:0<2) (v.pos i)))
    (Nat.le_trans (v.fit i) (by have:=v.room i;omega))
  have hf:=(v.hf.grain k).transfer E
  have slot:=((v.ha.grain k).transfer E).add ((scanIndex (hn.grain k)).div ((v.hq.grain k).transfer E))
  have field:=((((WordIn.wc 2).mul hf).mul (scanIndex (hn.grain k))).add hf).sub (.wc 1)
  have c:=(readingsPaid (n:=n) (cl:=cl) (r:=fun i j=>a i+j/q i) (s:=fun i=>flag (f i))
    v.tools (v.ha.add v.hm) hn bound v.room slot field (fun i j hj=>(x i j hj).symm)).1
  have square:=Bare.chain c c
  have edge:=MarkerBits.halves v.tools.hw (Bare.chain (PathPaid.plus v.tools.hw square c) h)
    (Bare.chain h (PathPaid.diff v.tools.hw square c))
  have z:=PathPaid.diff v.tools.hw edge (Bare.chain (Bare.chain c h) c)
  have eq i:drive (m i) (q i) (f i) (a i) (p i)=S (machine (a i) (f i) (q i)) (m i):=
    driven (v.pos i) (ok i).1 (ok i).2
  rw [←funext eq]
  simp only [drive,three]
  exact z.mono (fun _=>by dsimp;omega) (fun _=>by dsimp;simp;omega)
end
end

section
open Bench Ty
noncomputable section
variable [σ:Venue] {a m q f:Nat}

theorem collect {P:Op} (inv:P*P=1) (X A B:Op):
    Path.ad X (A-P*B*P)=Path.ad X A+P*Path.ad B (P*X*P)*P:=by
  have a:P*(B*(P*X*P))*P=P*B*P*X:=by
    simp only [mul_assoc,inv,mul_one]
  have b:P*(P*X*P*B)*P=X*(P*B*P):=by
    simp only [←mul_assoc,inv,one_mul]
  rw [Path.ad,Path.ad,Path.ad,Op.mul_sub P,Op.sub_mul,Op.sub_mul,a,b,Op.mul_sub]
  simp only [sub_eq_add_neg,neg_plus,opp]
  ac0

theorem combined (hf:1≤f) (fit:2*f*(m*q)≤a) (c t:Nat):
    let P:=fullF f q m
    Path.ad (layer m q f a t) (post a m (fun i=>tail f q i c t)-P*pre a m (downEnd f q c t)*P)=
      ink a m (lowEnd f q c t)+ink a m (highEnd f q c t):=by
  have u:=Slot.complement f q
  have inv:fullF f q m*fullF f q m=1:=
    acrossInv (u.apart u hf) (fun _ _=>complementInv hf q _)
  dsimp only
  rw [collect inv,layerLow hf fit,layerHigh hf fit]

variable [Venue.Char0] {mode:Bool} {ι:Type u}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {k m q f a c t W U F:ι→Nat}

omit [Venue.Char0] in
theorem Budget.Paid.minus {N:ι→Nat} {A B:ι→Op} {b:Budget mode cl bank N head W}
    (p:b.Paid A 0) (q:b.Paid B 0):b.Paid (fun i=>A i-B i) 0:=
  (PathPaid.diff b.hw p.program q.program).weaken ⟨3,fun t=>by have:=b.fit t.1;dsimp;omega⟩
    (fun _=>by simp)
end
end

section
open ShortMark
noncomputable section
variable [σ:Venue] {m a i j q f r:Nat} {x y:Nat→Op}


open JordanWigner (generator square skew)
open Path (ad)

theorem wovenInk [Venue.Char0] (h:Local a m x) (k:Local a m y)
    (xx:Apart m x x) (xy:Apart m x y):
    (2:σ.K)⁻¹ • ad (ad (ad (ink a m x) (oddSum (a+m) m (fun i=>void (a+i))))
      (dipped a m y)) (ink a m x)=
      oddSum (a+m) m (fun i=>mark (a+i)*(x i*y i*x i)):=by
  let X i:=mark (a+i)*x i
  let Y i:=lower (a+i)*y i
  have s:Apart m X X:=by
    refine Apart.combo (fun _ hi j _=>h.raised hi j) (fun _ hi j _=>h.raised hi j) ?_ xx
    intro i _ j _ ne
    have u:=pairComm (by omega:a+i≠a+j)
    exact u.1.mul_right u.2
  have t:Apart m (fun i=>ad (X i) (Y i)) X:=by
    intro i hi j hj e
    have v:=s i hi j hj e
    have w:Commute (Y i) (X j):=(h.across k xy).rev i hi j hj e
    exact ((v.mul_left w).symm.sub_right (w.mul_left v).symm).symm
  rw [tagMark h,ink,dipped,oddLeft (h.across k xy) k.gDown,oddLeft t h.gUp,
    oddSum,oddSum,←Op.sum_smul]
  refine S_congr fun i hi=>?_
  have u:=h.lit hi i
  have v:=h.raised hi i
  have w:=k.raised hi i
  rw [←Op.mul_smul,ad,ad,exchange _ _ (h.fallen hi i),exchange _ _ w,markLower,lowerMark,
    Op.sub_mul,Op.mul_sub,exchange _ _ (v.mul_left w),exchange _ _ (w.mul_left v),
    exchange _ _ u,exchange _ _ (h.vac hi i),(lampMark _).1,(lampMark _).2,
    (voidMark _).1,(voidMark _).2,zero_mul,zero_mul,opZero,zero_sub,sub_eq_add_neg,
    opp,←mul_assoc (x i),←Op.dbl,←Op.smul_mul_smul,inv_mul_cancel two_ne_zero,Op.smul_one]

theorem erase {v z:Nat→Op}
    (h:Local a m x) (g:Local a m v) (s:Apart m x v)
    (l:∀i<m,x i*v i=z i) (r:∀i<m,v i*x i=z i):
    let X:=oddSum (a+m) m (fun i=>mark (a+i)*x i)
    let V:=oddSum (a+m) m (fun i=>lower (a+i)*v i)
    X*V+V*X=S z m:=by
  dsimp only
  rw [oddSum,S_mul,S_lmul,←S_add]
  refine S_congr fun i hi=>?_
  rw [oddSum,S_lmul,S_mul,←S_add,S_pick hi]
  · rw [exchange _ _ (h.gUp i hi i),exchange _ _ (g.gDown i hi i),square,one_mul,one_mul,
      exchange _ _ (h.fallen hi i),exchange _ _ (g.raised hi i),markLower,lowerMark,
      l i hi,r i hi,←right_distrib,litPlus,one_mul]
  intro j hj ne
  rw [exchange _ _ (h.gUp i hi j),exchange _ _ (g.gDown j hj i),skew (a+m) i j ne.symm,
    neg_mul,((h.across g s) i hi j hj ne.symm).eq,neg_add_cancel]

def woven (f q i:Nat):Op:=zeta f q i*middle f q i*zeta f q i
def finalLeaf (m q f r i:Nat):Op:=garnish f q i*rest m q f r i
def finalCell (m q f r i:Nat):Op:=rest m q f r i*chunksOp f q i

theorem allRest [Venue.Char0] (hf:1≤f) (z:Slot f q x) (hj:j<m) (r i:Nat):
    Commute (rest m q f r i) (x j):=by
  refine (KComm (fun l hl _=>Commute.symm (z j ?_))).symm
  intro t ht A e
  have eq:=Nat.mul_le_mul_right q hj
  rw [Nat.succ_mul] at eq
  have k:=Tree.block_fit (f:=f) (show j*q+t<m*q by omega)
  exact e (lampFlip (by unfold flag;omega)).symm
    (flipFlip ..) ((flipFlip ..).mul_right (flipLow ..))

theorem localLeaf [Venue.Char0] (hf:1≤f) (fit:2*f*(m*q)+2*r*m≤a):Local a m (finalLeaf m q f r):=
  ((Slot.garnish f q).localAt hf (by omega)).mul (localRest fit)

theorem apartLeaf [Venue.Char0] (hf:1≤f) (z:Slot f q x):Apart m x (finalLeaf m q f r):=by
  intro i hi j hj ne
  exact (z.apart (m:=m) (Slot.garnish f q) hf i hi j hj ne).mul_right
    (allRest hf z hi r j).symm
theorem phaseQuiet (hf:1≤f) (q i:Nat):
    Commute (chunksOp f q i) (parityLow f q i):=
  Slot.tests (f:=f) (i:=i) (fun _ _=>(acrossComm fun _ _=>flagLow hf _ _).symm)
    (Nat.le_refl q) (fun n=>(-1:σ.K)^n)

variable [Venue.Char0]
theorem forwardLeaf (hf:1≤f) (hi:i<m) (q r:Nat):
    woven f q i*finalLeaf m q f r i=finalCell m q f r i:=by
  rw [woven,finalLeaf,←mul_assoc,finishTriple hf,finalCell,(allRest hf (Slot.chunksOp f q) hi r i).eq]

theorem backwardLeaf (hf:1≤f) (hi:i<m) (q r:Nat):
    finalLeaf m q f r i*woven f q i=finalCell m q f r i:=by
  rw [finalLeaf,←(allRest hf (Slot.garnish f q) hi r i).eq,mul_assoc,woven,triple hf,
    garnish,mul_assoc,←mul_assoc (complement ..),unmask hf,(phaseQuiet hf q i).eq,←mul_assoc (parityLow ..),
    phaseInv,one_mul,finalCell]
end
end

section
open Bench Ty ShortMark
noncomputable section
variable [σ:Venue] [Venue.Char0] {a m q f:Nat}
variable {mode:Bool} {ι:Type u}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {k m q f a r W F:ι→Nat}

theorem Budget.economyFinish (b:Budget mode cl bank (fun i=>2^k i) head W)
    (v:Board (antimix mode bank head) k m q f a)
    (hk:(antimix mode bank head).FreeWord k) (hr:(antimix mode bank head).FreeWord r)
    (_hm:∀i,0<m i) (lt:∀i,r i≤f i)
    (fit:∀i,2*f i*(m i*q i)+2*r i*m i≤a i)
    (room:∀i,a i+2*m i≤k i)
    (l:∀i,m i*(2^k i*f i)≤W i)
    (main:b.Paid (fun i=>ink (a i) (m i) (zeta (f i) (q i))) F):
    b.Paid (fun i=>endProduct (m i) (q i) (f i) (r i)) (fun i=>28*F i):=by
  obtain ⟨fl,ph,ext⟩:=v.switches (cl:=cl)
  have le i:m i*2^k i≤W i:=Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (v.pos i))) (l i)
  have dv:=((b.flat fl).wrap main).congr (fun i=>mirrorF (v.pos i) (v.fit i))
  have zs:=((b.flat ph).wrap dv).congr (fun i=>mirrorJ (v.pos i) (v.fit i))
  have y:=((b.flat ext).wrap zs).congr
    (fun i=>mirrorExt ((Slot.middle (f i) (q i)).localAt (v.pos i) (v.fit i)))
  let d:=antimix mode bank head
  let e:=FreeReads.scan d m
  let c:=bank.comap (During.i (n:=m))
  let H (i:During m):(p hdr Ty.w).Cell:=(head i.i,i.j)
  let j i t:=2*f i*(m i*q i)+2*r i*t
  have u:(d.scan m).FreeWord (fun t=>j t.i t.j):=
    ((((WordIn.wc 2).mul v.hf).mul (v.hm.mul v.hq)).transfer e).add
      ((((WordIn.wc 2).mul hr).transfer e).mul (scanIndex v.hm))
  have p (t:During m):j t.i t.j+2*r t.i≤k t.i:=by
    have z:=Nat.mul_le_mul_left (2*r t.i) t.hj
    rw [Nat.mul_succ] at z
    have:=v.room t.i;have:=fit t.i;unfold j;omega
  have x:=Kpaid (cl:=cl) (bank:=c) (head:=H) (v.tools.transfer e) (hk.transfer e)
    (hr.transfer e) (v.hf.transfer e) u (fun t=>v.pos t.i) (fun t=>lt t.i) p
  have ld i:2^k i≤2^k i*f i:=Nat.le_mul_of_pos_right _ (v.pos i)
  have p:=Mark204.switches (cl:=cl) (bank:=c) (head:=H) (v.tools.transfer e)
    (v.ha.transfer e) (v.hq.transfer e) (v.hf.transfer e)
    ((scanIndex v.hm).mul (v.hq.transfer e))
    (fun t=>by have:=v.room t.i;omega) (fun t=>v.pos t.i)
    (fun t=>by
      rw [←Nat.succ_mul]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ t.hj)) (v.fit t.i))
  have rr (i:During m):a i.i+i.j<k i.i:=by have:=room i.i;have:=i.hj;omega
  have size (i:During m):a i.i+m i.i+i.j<k i.i:=by have:=room i.i;have:=i.hj;omega
  have gamma:=gammaPaid (cl:=cl) (bank:=c) (head:=H) (v.tools.transfer e)
    ((v.ha.add v.hm).transfer e) (scanIndex v.hm) size
  have vc:=voidPaid (cl:=cl) (bank:=c) (head:=H) (v.tools.transfer e)
    ((v.ha.transfer e).add (scanIndex v.hm)) rr
  have fx:=GrayBank.flip_paid (cl:=cl) (bank:=c) (head:=H) (v.tools.transfer e)
    ((v.ha.transfer e).add (scanIndex v.hm)) rr
  have D:b.Paid (fun i=>oddSum (a i+m i) (m i) (fun j=>void (a i+j))) 0:=
    b.fold (x:=fun i j=>JordanWigner.generator (a i+m i) j*void (a i+j)) (U:=fun i=>2^k i)
      v.hm (fun _=>Nat.two_pow_pos _) (fun _=>Nat.le_refl _) le
      ((Bare.chain gamma vc).weaken (Dom.two _) (fun _=>Nat.le_refl _))
  have V:b.Paid (fun i=>oddSum (a i+m i) (m i)
      (fun j=>lower (a i+j)*finalLeaf (m i) (q i) (f i) (r i) j)) 0:=by
    refine b.fold (x:=fun i j=>JordanWigner.generator (a i+m i) j*
      (lower (a i+j)*finalLeaf (m i) (q i) (f i) (r i) j))
      v.hm (fun i=>Nat.le_trans (Nat.two_pow_pos _) (ld i)) ld l ?_
    have k0:=Bare.chain gamma (Bare.chain (Bare.chain vc fx) (Bare.chain (Bare.chain p.2 p.1) x))
    simp only [phaseAlong] at k0
    exact k0.weaken ⟨6,fun t=>by have:=ld t.1.i;dsimp;omega⟩ (fun _=>Nat.le_refl _)
  have h:=((((main.bracket D).bracket y).bracket main).half).congr
    (B:=fun i=>oddSum (a i+m i) (m i) (fun j=>mark (a i+j)*woven (f i) (q i) j)) (fun i=>by
      have z:=Slot.zeta (f i) (q i)
      have w:=Slot.middle (f i) (q i)
      exact wovenInk (z.localAt (v.pos i) (v.fit i)) (w.localAt (v.pos i) (v.fit i))
        (z.apart z (v.pos i)) (z.apart w (v.pos i)))
  have done:=(h.chain V).joint (V.chain h)
  refine (done.congr (B:=fun i=>endProduct (m i) (q i) (f i) (r i)) ?_).fee (fun _=>by simp;omega)
  intro i
  have hf:=v.pos i
  have z:=Slot.zeta (f i) (q i)
  have w:Slot (f i) (q i) (woven (f i) (q i)):=(z.mul (Slot.middle (f i) (q i))).mul z
  exact erase (w.localAt hf (v.fit i)) (localLeaf hf (fit i)) (apartLeaf hf w)
    (z:=finalCell (m i) (q i) (f i) (r i))
    (fun _ h=>forwardLeaf hf h _ _) (fun _ h=>backwardLeaf hf h _ _)
end
end
end Pro8.Mark204
end


section
set_option maxHeartbeats 3200000

section
open Nat (le_of_lt le_trans mul_le_mul_left mul_le_mul_right le_refl two_pow_pos
  pow_le_pow_left)
section
open Pro8 Pro8.ListCode64

section
namespace Pro9.B10.Q64.Fixed.Inner
open SquarePanel
theorem sqSum (x y:Nat) {a b t:Nat} (p:0<x) (q:0<y) (u:a^2≤x^2*t) (v:b^2≤y^2*t):
    (a+b)^2≤(x+y)^2*t:=by
  have step {m n r s:Nat} (h:0<m) (e:m*s≤n*r) (g:r^2≤m^2*t):
      (r+s)^2≤(m+n)^2*t:=by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos h (n:=2))
    rw [←Nat.mul_pow]
    apply le_trans (pow_le_pow_left (show m*(r+s)≤(m+n)*r by rw [Nat.mul_add,Nat.add_mul];omega) _)
    rw [Nat.mul_pow,Nat.mul_left_comm (m^2)]
    exact mul_le_mul_left _ g
  rcases Nat.le_total (x*b) (y*a) with l|l
  · exact step p l u
  rw [Nat.add_comm a,Nat.add_comm x];exact step q l v
end Pro9.B10.Q64.Fixed.Inner
end

end

section
namespace Pro8.Mark204.Move





structure Grid where
  m:Nat
  q:Nat
  f:Nat
  r:Nat
  b:Nat
  wide:2≤f
  pos:0<q
  split:b=q*(f-1)+r

theorem unpack {x d:Nat} (u:Nat) (h:x<d):
    (u*d+x)/d=u ∧ (u*d+x)%d=x:=by
  rw [Nat.add_comm,Nat.mul_comm u,Nat.add_mul_div_left _ _ (by omega:0<d),
    Nat.div_eq_of_lt h,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  exact ⟨rfl,rfl⟩

theorem bound {u n x d:Nat} (h:u<n) (e:x<d):u*d+x<n*d:=by
  have a:=mul_le_mul_right d h
  rw [Nat.succ_mul] at a
  omega

theorem parts {x n d:Nat} (p:x<n*d) :
    x/d<n ∧ x%d<d ∧ x/d*d+x%d=x:=by
  have h:0<d:=Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) p)
  exact ⟨(Nat.div_lt_iff_lt_mul h).mpr p,Nat.mod_lt _ h,Nat.div_add_mod' ..⟩

namespace Grid
variable (g:Grid)
def payload:=2*g.m*g.b
def lanes:=2*(g.m*g.q)
def front:=g.lanes*g.f
def total:=g.front+2*g.m*g.r

def send (j:Nat):Nat:=
  if j<g.payload then
    let i:=j/g.b
    let x:=j%g.b
    if x<g.q*(g.f-1) then
      ((i/2*g.q+x/(g.f-1))*2+i%2)*g.f+x%(g.f-1)
    else g.front+(i*g.r+(x-g.q*(g.f-1)))
  else (j-g.payload)*g.f+(g.f-1)

def read (d:Nat):Nat:=
  if d<g.front then
    let y:=d/g.f
    let z:=d%g.f
    if z<g.f-1 then
      (y/2/g.q*2+y%2)*g.b+(y/2%g.q*(g.f-1)+z)
    else g.payload+y
  else
    let y:=d-g.front
    y/g.r*g.b+(g.q*(g.f-1)+y%g.r)

theorem size:g.total=g.payload+g.lanes:=by
  unfold total front payload lanes
  have a:g.f=(g.f-1)+1:=by have:=g.wide;omega
  rw [g.split]
  rw [Nat.mul_add,show 2*(g.m*g.q)*g.f=2*(g.m*g.q)*(g.f-1)+2*(g.m*g.q)
        by rw [←Nat.mul_succ,Nat.succ_eq_add_one,←a]]
  ac0

theorem span:g.total=2*g.f*(g.m*g.q)+2*g.r*g.m:=by
  unfold total front lanes;ac0

variable {i s j w:Nat}
def site (i s x:Nat):=(i*2+s)*g.b+x
def block (i s j w:Nat):=((i*g.q+j)*2+s)*g.f+w
def extra (i s w:Nat):=g.front+((i*2+s)*g.r+w)

theorem chunk (hi:i<g.m) (hs:s<2) (hj:j<g.q) (hw:w<g.f-1):
    let x:=g.site i s (j*(g.f-1)+w)
    let y:=g.block i s j w
    x<g.total ∧ g.send x=y ∧ g.read y=x ∧ y<g.total:=by
  have h:i*2+s<2*g.m:=by omega
  have u:=bound hj hw
  have a:j*(g.f-1)+w<g.b:=by have:=g.split;omega
  have b:(i*2+s)*g.b+(j*(g.f-1)+w)<g.payload:=bound h a
  have l:(i*g.q+j)*2+s<g.lanes:=by have:=bound hi hj;unfold lanes;omega
  have t:w<g.f:=by omega
  have e:((i*g.q+j)*2+s)*g.f+w<g.front:=bound l t
  dsimp only [site,block]
  refine ⟨by rw [g.size];omega,?_,?_,by unfold total;omega⟩
  · simp only [send,ite_eq_left b,(unpack _ a).1,(unpack _ a).2,ite_eq_left u,
      (unpack _ hs).1,(unpack _ hs).2,(unpack _ hw).1,(unpack _ hw).2]
  simp only [read,ite_eq_left e,(unpack _ t).1,(unpack _ t).2,ite_eq_left hw,
    (unpack _ hs).1,(unpack _ hs).2,(unpack _ hj).1,(unpack _ hj).2]

theorem last (hi:i<g.m) (hs:s<2) (hw:w<g.r):
    let x:=g.site i s (g.q*(g.f-1)+w)
    let y:=g.extra i s w
    x<g.total ∧ g.send x=y ∧ g.read y=x ∧ y<g.total:=by
  have h:i*2+s<2*g.m:=by omega
  have a:g.q*(g.f-1)+w<g.b:=by have:=g.split;omega
  have b:(i*2+s)*g.b+(g.q*(g.f-1)+w)<g.payload:=bound h a
  have z:=bound h hw
  dsimp only [site,extra]
  refine ⟨by rw [g.size];omega,?_,?_,by unfold total;omega⟩
  · simp only [send,ite_eq_left b,(unpack _ a).1,(unpack _ a).2,
      Nat.not_lt.mpr (Nat.le_add_right ..),↓reduceIte,Nat.add_sub_cancel_left]
  simp only [read,Nat.not_lt.mpr (Nat.le_add_right ..),↓reduceIte,Nat.add_sub_cancel_left,
    (unpack _ hw).1,(unpack _ hw).2]

theorem restores {v:Nat} (hv:v<g.total):g.read (g.send v)=v ∧ g.send v<g.total:=by
  by_cases h:v<g.payload
  · obtain ⟨u,t,d⟩:=parts (show v<2*g.m*g.b from h)
    obtain ⟨hi,hs,z⟩:=parts (show v/g.b<g.m*2 by omega)
    have sub {x y:Nat}(e:x=v)(w:x<g.total ∧ g.send x=y ∧ g.read y=x ∧ y<g.total):
        g.read (g.send v)=v ∧ g.send v<g.total:=by
      rw [←e,w.2.1,w.2.2.1]
      exact ⟨rfl,w.2.2.2⟩
    by_cases r:v%g.b<g.q*(g.f-1)
    · obtain ⟨hj,hw,a⟩:=parts r
      exact sub (by rw [site,z,a,d]) (g.chunk hi hs hj hw)
    have l:=g.split
    have w:v%g.b-g.q*(g.f-1)<g.r:=by omega
    exact sub (by rw [site,z,Nat.add_sub_of_le (Nat.le_of_not_gt r),d]) (g.last hi hs w)
  have j:v-g.payload<g.lanes:=by rw [g.size] at hv;omega
  have e:g.f-1<g.f:=by have:=g.wide;omega
  have t:(v-g.payload)*g.f+(g.f-1)<g.front:=bound j e
  rw [send,ite_eq_right h]
  refine ⟨?_,by unfold total;omega⟩
  simp only [read,ite_eq_left t,(unpack _ e).1,(unpack _ e).2,Nat.lt_irrefl,
    ↓reduceIte,Nat.add_sub_of_le (Nat.le_of_not_gt h)]

end Grid
end Pro8.Mark204.Move
end

end

section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing
open Venue hiding cat start
open Pro8 Pro8.JointSelector Pro8.Bare Pro8.ChargedChart Pro8.MixedLifts
section
open Nat (le_of_lt le_trans mul_le_mul_left mul_le_mul_right le_refl two_pow_pos)
namespace Pro8.Mark204.Move
section


def lowWord (n:Nat) (p:Nat→Nat) (x:Nat):Nat:=
  CubeReturn.word (fun i=>x.testBit (p i%n)) n
def word (n:Nat) (p:Nat→Nat) (x:Nat):Nat:=
  lowWord n p (x%2^n)+2^n*(x/2^n)
def bitAt (n:Nat) (p:Nat→Nat) (i:Nat):Nat:=if i<n then p i%n else i

variable {n k i j x:Nat} {p:Nat→Nat}
theorem lowBound (n:Nat) (p:Nat→Nat) (x:Nat):lowWord n p x<2^n:=CubeReturn.word_bound ..
theorem lowBit (h:i<n) (p:Nat→Nat) (x:Nat):
    (lowWord n p x).testBit i=x.testBit (p i%n):=by rw [lowWord,CubeReturn.bit_word,ite_eq_left h]

theorem wordBit (n:Nat) (p:Nat→Nat) (x i:Nat):
    (word n p x).testBit i=x.testBit (bitAt n p i):=by
  by_cases l:i<n
  · have t:=Nat.mod_lt (p i) (by omega:0<n)
    have e:(word n p x)%2^n=lowWord n p (x%2^n):=by
      rw [word,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (lowBound ..)]
    have a:=congrArg (fun z:Nat=>z.testBit i) e
    simpa only [bitAt,↓reduceIte,Nat.testBit_mod_two_pow,l,decide_true,Bool.true_and,
      lowBit l,t] using a
  have e:(word n p x)/2^n=x/2^n:=by
    rw [word,Nat.add_mul_div_left _ _ (two_pow_pos _),Nat.div_eq_of_lt (lowBound ..),Nat.zero_add]
  have a:=congrArg (fun z:Nat=>z.testBit (i-n)) e
  simpa only [bitAt,ite_eq_right l,Nat.testBit_div_two_pow,Nat.sub_add_cancel (Nat.le_of_not_gt l)] using a

theorem bounded (p:Nat→Nat) (h:n≤k) (hx:x<2^k):word n p x<2^k:=by
  have e:(word n p x)/2^n=x/2^n:=by
    rw [word,Nat.add_mul_div_left _ _ (two_pow_pos _),Nat.div_eq_of_lt (lowBound ..),Nat.zero_add]
  have a:2^k=2^(k-n)*2^n:=by rw [←Nat.pow_add,Nat.sub_add_cancel h]
  rw [a] at hx ⊢
  rw [←Nat.div_lt_iff_lt_mul (two_pow_pos _),e,Nat.div_lt_iff_lt_mul (two_pow_pos _)]
  exact hx

namespace Grid
variable (g:Grid)
theorem inverse (i:Nat):bitAt g.total g.read (bitAt g.total g.send i)=i:=by
  by_cases h:i<g.total
  · have e:=g.restores h
    simp only [bitAt,ite_eq_left h,Nat.mod_eq_of_lt e.2,ite_eq_left e.2,e.1,Nat.mod_eq_of_lt h]
  simp [bitAt,h]

theorem undo (x:Nat):word g.total g.send (word g.total g.read x)=x:=by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [wordBit,wordBit,g.inverse]

variable [σ:Venue]
def U:Op:=pull (word g.total g.send)
def V:Op:=pull (word g.total g.read)

theorem release:g.V*g.U=1:=by
  refine Op.point fun v x=>?_
  exact congrArg v (g.undo _)

theorem flip (h:i<g.total):Match.flip (g.send i)*g.U=g.U*Match.flip i:=by
  refine Op.point fun v y=>?_
  change v (word g.total g.send (WeightedAdjacency.flip y (g.send i)))=
    v (WeightedAdjacency.flip (word g.total g.send y) i)
  refine congrArg v (Nat.eq_of_testBit_eq fun j=>?_)
  have a:bitAt g.total g.send i=g.send i:=by
    rw [bitAt,ite_eq_left h,Nat.mod_eq_of_lt (g.restores h).2]
  have u:g.send i=bitAt g.total g.send j ↔ i=j:=by
    rw [←a]
    exact ⟨fun e=>by rw [←g.inverse i,e,g.inverse],congrArg _⟩
  simp [WeightedAdjacency.flip,wordBit,Nat.testBit_two_pow,u]
end Grid
end

section
open Bench Ty
universe u
variable [σ:Venue] {mode:Bool} {ι:Type u} {b:Bench mode ι} {k x y j n:ι→Nat}
theorem choose {u v:ι→Nat} (a:b.FreeWord x) (c:b.FreeWord y) (z:b.FreeWord u) (w:b.FreeWord v):
    b.FreeWord (fun i=>if x i<y i then u i else v i):=by
  refine ⟨((a.cmp c).dry.branch w.dry z.dry).congr (fun i=>?_), (z.small.add w.small).mono fun _=>?_⟩
  · split <;>simp
  split <;>omega

structure Words (b:Bench mode ι) (g:ι→Grid):Prop where
  hm:b.FreeWord fun i=>(g i).m
  hq:b.FreeWord fun i=>(g i).q
  hf:b.FreeWord fun i=>(g i).f
  hr:b.FreeWord fun i=>(g i).r
  hb:b.FreeWord fun i=>(g i).b

namespace Words
variable {g:ι→Grid} (h:Words b g)
include h

theorem link {κ:Type u} {d:Bench mode κ} {φ:κ→ι} (e:d.FreeReads b φ):
    Words d (g ∘ φ):=⟨h.hm.transfer e,h.hq.transfer e,h.hf.transfer e,h.hr.transfer e,h.hb.transfer e⟩

theorem total:b.FreeWord fun i=>(g i).total:=
  (((WordIn.wc 2).mul (h.hm.mul h.hq)).mul h.hf).add (((WordIn.wc 2).mul h.hm).mul h.hr)

theorem send (l:b.FreeWord j):b.FreeWord fun i=>(g i).send (j i):=by
  have two:b.FreeWord (fun _=>2):=.wc 2
  have pay:=(two.mul h.hm).mul h.hb
  have top:=(two.mul (h.hm.mul h.hq)).mul h.hf
  have d:=h.hf.sub (.wc 1)
  have i:=l.div h.hb
  have x:=l.residue h.hb
  have a:=(((i.div two).mul h.hq).add (x.div d)).mul two
  have y:=((a.add (i.residue two)).mul h.hf).add (x.residue d)
  have z:=top.add ((i.mul h.hr).add (x.sub (h.hq.mul d)))
  exact choose l pay (choose x (h.hq.mul d) y z) (((l.sub pay).mul h.hf).add d)

theorem read (l:b.FreeWord j):b.FreeWord fun i=>(g i).read (j i):=by
  have two:b.FreeWord (fun _=>2):=.wc 2
  have pay:=(two.mul h.hm).mul h.hb
  have top:=(two.mul (h.hm.mul h.hq)).mul h.hf
  have d:=h.hf.sub (.wc 1)
  have y:=l.div h.hf
  have z:=l.residue h.hf
  have a:=((((y.div two).div h.hq).mul two).add (y.residue two)).mul h.hb
  have v:=a.add ((((y.div two).residue h.hq).mul d).add z)
  have r:=l.sub top
  have u:=((r.div h.hr).mul h.hb).add ((h.hq.mul d).add (r.residue h.hr))
  exact choose l top (choose z d v (pay.add y)) u
end Words
end

end Pro8.Mark204.Move
end

section
namespace Pro8.Mark204.Move.Grid
variable [σ:Venue] (g:Grid) {i j n x y u v h t a:Nat}


def plane (x y:Nat):Op:=
  (2:σ.K)⁻¹ • ((1:Op)+Match.flip x+Match.flip y-Match.flip x*Match.flip y)

theorem one (hx:x<g.total) (hy:y<g.total) (ex:g.send x=u) (ey:g.send y=v):
    plane u v*g.U=g.U*plane x y:=by
  subst u v
  simp only [plane,Op.smul_mul,Op.mul_smul,Op.sub_mul,Op.mul_sub,right_distrib,left_distrib,
    one_mul,mul_one,mul_assoc,g.flip hx,g.flip hy]
  rw [←mul_assoc (Match.flip (g.send x)),g.flip hx,mul_assoc]

theorem grow
    (map:∀w<n,h+(a+w)<g.total ∧ h+g.b+(a+w)<g.total ∧
      g.send (h+(a+w))=u+w ∧ g.send (h+g.b+(a+w))=u+t+w):
    slice t u n*(g.U*slice g.b h a)=g.U*slice g.b h (a+n):=by
  induction n with
  | zero=>rw [sliceZero,one_mul,Nat.add_zero]
  | succ n ih=>
    have e:=map n (Nat.lt_succ_self _)
    rw [sliceStep,mul_assoc,ih (fun w hw=>map w (by omega)),←Nat.add_assoc,sliceStep _ _ (a+n)]
    change plane (u+n) (u+t+n)*(g.U*_)=g.U*(plane (h+(a+n)) (h+g.b+(a+n))*_)
    rw [←mul_assoc,g.one e.1 e.2.1 e.2.2.1 e.2.2.2,mul_assoc]

omit σ in
theorem position (i s a:Nat):g.site i s a=2*g.b*i+s*g.b+a:=by
  unfold site;rw [Nat.add_mul];ac0

theorem run (hi:i<g.m) (hj:j≤g.q):
    across (fun z=>low g.f (2*g.f*(i*g.q+z))) j*g.U=
      g.U*slice g.b (2*g.b*i) (j*(g.f-1)):=by
  induction j with
  | zero=>rw [across,one_mul,Nat.zero_mul,sliceZero,mul_one]
  | succ j ih=>
    rw [across,mul_assoc,ih (by omega),low,Nat.succ_mul j]
    refine g.grow (fun w hw=>?_)
    have e:=g.chunk hi (by decide:0<2) hj hw
    have l:=g.chunk hi (by decide:1<2) hj hw
    simp only [position,block,Nat.zero_mul,Nat.one_mul,Nat.add_zero,Nat.add_mul ((i*g.q+j)*2) 1 g.f] at e l
    rw [show 2*g.f*(i*g.q+j)=(i*g.q+j)*2*g.f by ac0]
    exact ⟨e.1,l.1,e.2.1,l.2.1⟩

theorem finish [Venue.Char0] (hi:i<g.m):
    (Bare.K g.r (2*g.f*(g.m*g.q)+2*g.r*i)*across (fun j=>low g.f (2*g.f*(i*g.q+j))) g.q)*g.U=
      g.U*Bare.K g.b (2*g.b*i):=by
  rw [mul_assoc,g.run hi (Nat.le_refl _)]
  rw [←sliceK,←sliceK]
  conv => rhs;arg 2;arg 3;rw [g.split]
  refine g.grow (fun w hw=>?_)
  have e:=g.last hi (by decide:0<2) hw
  have l:=g.last hi (by decide:1<2) hw
  simp only [position,extra,Nat.zero_mul,Nat.one_mul,Nat.add_zero,Nat.add_mul (i*2) 1 g.r] at e l
  have z:2*g.f*(g.m*g.q)+2*g.r*i=g.front+i*2*g.r:=by unfold front lanes;ac0
  rw [z,Nat.add_assoc g.front _ w,Nat.add_assoc g.front _ g.r,Nat.add_assoc g.front _ w]
  exact ⟨e.1,l.1,e.2.1,l.2.1⟩

theorem conjugate [Venue.Char0]:g.V*endProduct g.m g.q g.f g.r*g.U=Bare.T g.m g.b:=by
  rw [mul_assoc,endProduct,S_mul,S_lmul,T]
  refine S_congr (fun i hi=>?_)
  rw [g.finish hi,←mul_assoc,g.release,one_mul]
end Pro8.Mark204.Move.Grid
end

section
open Nat (le_of_lt le_trans mul_le_mul_left mul_le_mul_right le_refl two_pow_pos)
namespace Pro8.Mark204.Move
open Bench Ty
universe u
variable [σ:Venue] {mode:Bool} {ι:Type u} {cl:Paint} {port:Port} {bank:Bank port ι}
  {hdr:Ty} {head:ι→hdr.Cell} {k n:ι→Nat} {r:ι→Nat→Nat}



theorem move (q:SpinBlock.Ready (antimix mode bank head) k)
    (hn:(antimix mode bank head).FreeWord n)
    (room:∀i,n i≤k i-k i/4)
    (program:((antimix mode bank head).scan n).FreeWord fun i=>r i.i i.j):
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>Bare.pull (word (n i) (r i))) (fun i=>2^k i) 0:=by
  let b:=antimix mode bank head
  let T i:=2^n i
  have fit i:n i≤k i:=le_trans (room i) (Nat.sub_le ..)
  have count:b.FreeWord T:=q.power hn fit
  let E:=FreeReads.scan b T
  let F:=FreeReads.scan (b.scan T) (fun i=>n i.i)
  let Y:=F.next E
  let L:=FreeReads.select (n:=n) (f:=fun i:During (fun i:During T=>n i.i)=>⟨i.i.i,i.j,i.hj⟩) Y Can.second
  have i:=scanIndex (hn.transfer E)
  have r₀:=(program.transfer L).residue (hn.transfer Y)
  have ix:=(q.transfer Y).power r₀ (fun i=>le_trans (le_of_lt (Nat.mod_lt _
    (Nat.lt_of_le_of_lt (Nat.zero_le _) i.hj))) (fit _))
  have row:(b.scan T).WordIn (fun v=>k v.i)
      (fun v=>lowWord (n v.i) (r v.i) v.j):=
    CounterSupport.wordM (q.transfer E) ((hn.grain k).transfer E) (fun v=>fit v.i)
      (fun v j=>v.j.testBit (r v.i j%n v.i))
      (bitValue ((((scanIndex count).transfer F).div ix).grain _))
  let table i:=lowWord (n i) (r i)
  have prep:=Bare.table (t:=w) (count.grain k)
    (fun i=>Nat.pow_le_pow_right (by decide) (room i)) table row.dry
  let H i:(p hdr (Ty.a w)).Cell:=(head i,Tape.tab (T i) (table i))
  let c:=antimix mode bank H
  let D:=During (fun i=>2^k i)
  let M:=FreeReads.scan c (fun i=>2^k i)
  let G:=M.next (FreeReads.extend (t:=Ty.a w) b (fun i=>Tape.tab (T i) (table i)))
  let R:=c.scan (fun i=>2^k i)
  have j:R.FreeWord During.j:=⟨Can.second,q.hw.during⟩
  have t:=count.transfer G
  have key:=j.residue t
  have v:=Can.pick (t:=w) (n:=fun v:D=>T v.i) (fun v=>table v.i)
    Can.first.snd key.toMoves (fun _=>Nat.mod_lt _ (two_pow_pos _))
  have low:R.FreeWord (fun v=>table v.i (v.j%T v.i)):=
    ⟨v.toPoly _,t.small.mono fun _=>le_of_lt (lowBound ..)⟩
  have x:=PathPaid.Turn.toE (cl:=cl) (head:=H) (mode:=mode) (bank:=bank)
    (A:=fun i=>Bare.pull (word (n i) (r i))) q.hw
    (.pull (pos:=fun i=>word (n i) (r i)) (low.add (t.mul (j.div t)))
       (fun i _ h=>bounded _ (fit i) h))
  exact (x.header (head:=head) (Can.id.pair prep)).weaken (Dom.two _) (fun _=>le_refl _)

theorem restore [Venue.Char0] {g:ι→Grid} {W F:ι→Nat} (q:SpinBlock.Ready (antimix mode bank head) k)
    (h:Words (antimix mode bank head) g)
    (room:∀i,(g i).total≤k i-k i/4)
    (base:Executes mode cl bank (fun i=>2^k i) head
      (fun i=>endProduct (g i).m (g i).q (g i).f (g i).r) W F):
    Executes mode cl bank (fun i=>2^k i) head (fun i=>Bare.T (g i).m (g i).b)
      (fun i=>W i+2*2^k i) F:=by
  let E:=FreeReads.scan (antimix mode bank head) (fun i=>(g i).total)
  have left:=move (cl:=cl) (r:=fun i=>(g i).read) q h.total room
    ((h.link E).read (scanIndex h.total))
  have right:=move (cl:=cl) (r:=fun i=>(g i).send) q h.total room
    ((h.link E).send (scanIndex h.total))
  rw [←funext (fun i=>(g i).conjugate)]
  exact (CodedOrbit.compose (CodedOrbit.compose left base) right).mono
    (fun _=>by dsimp;omega) (fun _=>by dsimp;simp)
end Pro8.Mark204.Move
end

end

section


open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing
open Venue hiding cat start
open Pro8.JointSelector Pro8.Bare Pro8.ChargedChart Pro8.MixedLifts
namespace Pro8.Mark204
open Shear Slab Bench Ty
set_option maxHeartbeats 750000
noncomputable section
universe u
variable [σ:Venue] {mode:Bool} {ι:Type u}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {k m f n U F:ι→Nat}
theorem carryK {n f h:Nat} (fit:h+2*f≤n) (v:Line) (t:Nat):
    K f h (Slab.slice 0 n v (row 0 n t)) (col 0 n t) = K f h v t:=by
  rw [Label.foldedK,Label.foldedK]
  refine congrArg _ (S_congr fun u hu=>?_)
  have e:u*2^h<2^n:=by
    apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hu (Nat.two_pow_pos h))
    rw [←Nat.pow_add,Nat.add_comm]
    exact Nat.pow_le_pow_right (by decide) fit
  have a:update h u (col 0 n t)<2^n:=Nat.xor_lt_two_pow (col_lt ..) e
  rw [Slab.slice,same_index a]
  have id:field n 0 t=col 0 n t:=rfl
  rw [id]
  simp [update,←Nat.xor_assoc (col 0 n t)]

theorem carryT {n m f:Nat} (fit:2*f*m≤n) (v:Line) (t:Nat):
    T m f (Slab.slice 0 n v (row 0 n t)) (col 0 n t)=T m f v t:=by
  rw [T,Op.sum_apply,Op.sum_apply]
  exact S_congr fun i hi=>carryK (Nat.le_trans (Tree.block_fit hi) fit) v t

theorem batch (q:SpinBlock.Ready (antimix mode bank head) k)
    (hn:(antimix mode bank head).FreeWord n) (le:∀i,n i≤k i)
    (fit:∀i,2*f i*m i≤n i)
    (child:Executes mode cl bank (fun i=>2^n i) (hdr:=w) n
      (fun i=>T (m i) (f i)) U F):
    Executes mode cl bank (fun i=>2^k i) head (fun i=>T (m i) (f i))
      (fun i=>3*2^k i+rows (k i) (n i)*U i) (fun i=>rows (k i) (n i)*F i):=by
  have t:=rollingCharged (a:=fun _=>0) (n:=n) (head:=head) (work:=U) (fee:=F)
    (fun i x=>T (m i) (f i) x) (fun i x=>T (m i) (f i) x)
    (fun i=>carryT (fit i)) (fun i=>dyadic (show 0+n i≤k i by simpa using le i))
    (by simp only [Nat.pow_zero];exact .wc 1) hn (q.power hn le) child
  exact (emit q.hw t (h:=.skip) (q:=.skip)).mono (fun i=>by
    have:=rows_le (k i.1) (n i.1);dsimp;omega) (fun _=>Nat.le_refl _)
end
end Pro8.Mark204

open Pro8
end
end


section
open OAI.PowerSaving hiding Line
universe u
open Nat (le_trans le_of_lt le_refl lt_of_lt_of_le pow_le_pow_right two_pow_pos)
open Nat (le_trans le_of_lt le_refl pow_le_pow_right two_pow_pos)

namespace Pro8.CounterSupport.Batch
open Nat (le_trans pow_le_pow_right two_pow_pos)
section
set_option maxHeartbeats 2200000





def scale (u:Nat):=u.log2/11
def rows (a:Nat):=2^(7*a)
def widthCap (a:Nat):=2^(27+9*a)
def statusBits (a:Nat):=2*a+8
def copies (a:Nat):=2^(2*a+7)
def branches (L:Nat):=L^2
def controls (v:Node):=copies v.a*(v.q+v.t+statusBits v.a+branches v.l.L)

theorem span {u:Nat} (large:44≤scale u):
    2^(11*scale u)≤u ∧ u<2^(11*scale u+11):=by
  have e:u≠0:=by intro h;subst u;contradiction
  constructor
  · exact le_trans (pow_le_pow_right (by decide) (by unfold scale;omega)) (Nat.log2_self_le e)
  · exact Nat.lt_of_lt_of_le Nat.lt_log2_self (pow_le_pow_right (by decide) (by unfold scale;omega))

variable {u a n:Nat}
theorem helpers (hi:n<2^(11*a+11)):
    slots 4 7 a (rows a) n≤2^(18+7*a):=by
  have c:n/rows a<2^(4*a+11):=by
    apply (Nat.div_lt_iff_lt_mul (show 0<rows a from two_pow_pos _)).mpr
    rw [rows,←Nat.pow_add,show 4*a+11+7*a=11*a+11 by omega];exact hi
  unfold slots
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ c))
  rw [←Nat.pow_add,←Nat.pow_add]
  exact pow_le_pow_right (by decide) (by omega)

theorem count (a:Nat):branches (7*2^a+1)+2≤copies a:=by
  have p:=two_pow_pos a
  have t:(7*2^a+1)^2≤(8*2^a)^2:=Nat.pow_le_pow_left (by omega) 2
  rw [Nat.mul_pow,←Nat.pow_mul, Nat.mul_comm a 2] at t
  unfold branches copies
  rw [Nat.pow_add]
  have:=two_pow_pos (2*a)
  omega

def node (ha:44≤scale u) (fit:n+widthCap (scale u)≤u):Node where
  k:=u
  p:=4
  a:=scale u
  q:=rows (scale u)
  n:=n
  large:=by decide
  dyadic:=⟨2,rfl⟩
  hq:=two_pow_pos _
  cap:=pow_le_pow_right (by decide) (by omega)
  digits:=by have:=(span ha).1;have:=Nat.lt_two_pow_self (n:=11*scale u);omega
  nk:=by omega
  tk:=le_trans (helpers (Nat.lt_of_le_of_lt (by omega:n≤u) (span ha).2))
    (le_trans (pow_le_pow_right (by decide) (by omega)) (span ha).1)

theorem controls_le (a n:Nat) (hh:slots 4 7 a (rows a) n≤2^(18+7*a)):
    copies a*(rows a+slots 4 7 a (rows a) n+statusBits a+branches (7*2^a+1))≤widthCap a:=by
  have q:rows a≤2^(18+7*a):=pow_le_pow_right (by decide) (by omega)
  have bits:statusBits a≤2^(18+7*a):=le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (pow_le_pow_right (by decide) (by unfold statusBits;omega))
  have spanW:copies a≤2^(18+7*a):=pow_le_pow_right (by decide) (by omega)
  have w:=count a
  apply le_trans (Nat.mul_le_mul_left (copies a) (show rows a+slots 4 7 a (rows a) n+
    statusBits a+branches (7*2^a+1)≤4*2^(18+7*a) by omega))
  change 2^(2*a+7)*(2^2*2^(18+7*a))≤2^(27+9*a)
  rw [←Nat.pow_add,←Nat.pow_add]
  exact pow_le_pow_right (by decide) (by omega)

theorem batch (ha:44≤scale u) (fit:n+widthCap (scale u)≤u):
    controls (node ha fit)≤widthCap (scale u):=
  controls_le _ _ (helpers (Nat.lt_of_le_of_lt (by omega:n≤u) (span ha).2))
end
end Pro8.CounterSupport.Batch

section
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing Ty Bench
open Venue hiding cat start




namespace Pro8.CounterSupport.Batch
section
open JointSelector Bare ChargedChart MixedLifts GrayBank GrayMask MarkerBits
open WeightedAdjacency (flip)
set_option maxHeartbeats 800000

structure EdgeFrame where
  k : Nat
  p : Nat
  W : Nat
  positive : 0 < W
  codes : W + 2 ≤ 2^p
  large : 7 ≤ p
  room : (2^(p-1))*W + (2^(p-1))*p ≤ k-k/4

namespace EdgeFrame
variable (v:EdgeFrame)


def H:=2^(v.p-1)
def A:=2^v.p
def tags:=v.H*v.W
def bits:=v.H*v.p
def lane (j:Nat):=j/v.W
def choice (j:Nat):=j%v.W+2
def offset (i:Nat):=i*v.p
def shift (out:Bool) (j:Nat):=bit out ^^^ v.choice j
def displacement (out:Bool) (j:Nat):=2^v.offset (v.lane j)*v.shift out j
def shuffle (out:Bool) (x:Nat):=move v.tags (Hinge.comb x (v.displacement out) v.tags) x
def source (out:Bool) (j x:Nat):=move v.tags (v.displacement out j) (flip x j)
def status (x i:Nat):=x/2^(v.offset i)%v.A
def field (x:Nat):=Slab.col v.tags v.bits x
def atLane (x j:Nat):=v.status (v.field x) (v.lane j)
def entry (out:Bool) (x i:Nat):=bit (decide (v.status x i=bit out))
def tally (out:Bool) (x:Nat):=Bill.total (v.entry out x) v.H

theorem fit:v.tags+v.bits≤v.k:=le_trans v.room (Nat.sub_le ..)
theorem lane_lt {j:Nat} (hj:j<v.tags):v.lane j<v.H:=(Nat.div_lt_iff_lt_mul v.positive).mpr hj
theorem next {i:Nat} (hi:i<v.H):v.offset i+v.p≤v.bits:=by
  unfold offset bits;rw [←Nat.succ_mul];exact Nat.mul_le_mul_right _ hi
theorem shift_lt (out:Bool) (j:Nat):v.shift out j<v.A:=by
  have:=v.codes
  apply Nat.xor_lt_two_pow
  · have e:bit out≤1:=by cases out <;> decide
    omega
  · unfold choice;have:=Nat.mod_lt j v.positive;omega
theorem displacement_lt (out:Bool) {j:Nat} (hj:j<v.tags):v.displacement out j<2^v.bits:=
  lt_of_lt_of_le (CubeReturn.fits _ (v.shift_lt out j))
    (pow_le_pow_right (by decide) (v.next (v.lane_lt hj)))

theorem conjugate (out:Bool) (x:Nat) {j:Nat} (hj:j<v.tags):
    v.shuffle out (flip (v.shuffle out x) j)=v.source out j x:=by
  unfold shuffle source
  rw [crossed,MarkerBits.same,MarkerBits.toggle hj,MarkerBits.twice]



theorem stride {n y:Nat} (h:y<2^n) (a i j x:Nat):
    Slab.col (a+i*n) n (move (a+j*n) y x)=
    Slab.col (a+i*n) n x ^^^ (if i=j then y else 0):=by
  rw [move,Nat.mul_comm (2^_) y]
  by_cases e:i=j
  · subst i;rw [ite_eq_left rfl];exact Shear.change_here h _ _
  rw [ite_eq_right e,Nat.xor_zero]
  have ord (l r:Nat) (lt:l<r):a+l*n+n≤a+r*n:=by
    rw [Nat.add_assoc,←Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _
  exact Shear.change_other h ((Nat.lt_or_gt_of_ne e).elim
    (fun lt=>Or.inr (ord _ _ lt)) (fun gt=>Or.inl (ord _ _ gt))) x

theorem status_move {y:Nat} (h:y<v.A) (x i j:Nat):
    v.status (x ^^^ (2^v.offset j*y)) i=v.status x i ^^^ (if i=j then y else 0):=by
  have e:=stride (n:=v.p) h 0 i j x
  simp only [Nat.zero_add] at e
  exact e

theorem flip_update (x i:Nat):WeightedAdjacency.flip x i=Shear.update i 1 x:=by
  simp [WeightedAdjacency.flip,Shear.update]

theorem field_flip (x i:Nat) (h:v.tags+v.bits≤i):v.field (WeightedAdjacency.flip x i)=v.field x:=by
  rw [flip_update]
  exact Shear.change_other (show (1:Nat)<2^1 by decide) (Or.inr h) x

theorem status_source (out:Bool) (x i:Nat) {j:Nat} (hj:j<v.tags):
    v.status (v.field (v.source out j x)) i =
      v.status (v.field x) i ^^^ (if i=v.lane j then v.shift out j else 0):=by
  unfold source field Slab.col move
  rw [Nat.xor_div_two_pow,MarkerBits.top hj,Nat.mul_div_cancel_left _ (two_pow_pos _),
    Nat.xor_mod_two_pow,Nat.mod_eq_of_lt (v.displacement_lt out hj),displacement,v.status_move (v.shift_lt ..)]

theorem at_source (out:Bool) (x:Nat) {j:Nat} (hj:j<v.tags):
    v.atLane (v.source out j x) j=bit out ↔ v.atLane x j=v.choice j:=by
  unfold atLane
  rw [v.status_source out x _ hj,ite_eq_left rfl,shift]
  constructor
  · intro e
    have h:=congrArg (fun z=>z ^^^ (bit out ^^^ v.choice j)) e
    rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at h
    exact h
  intro e;rw [e,Nat.xor_comm (bit out),←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]


def accept (out:Bool) (x j:Nat):Prop:=v.atLane x j = if out then 1 else v.choice j
def residue (out:Bool) (x:Nat):=v.tally out (v.field x)%3
def step (out:Bool) (y:Nat):=(y+if out then 1 else 2)%3
theorem test (out:Bool) (x:Nat) {j:Nat} (hj:j<v.tags):
    v.residue out x=step out (v.residue out (v.source out j x)) ↔ v.accept out x j:=by
  have h:=Pro8.Mark204.replaceTotal (v.entry out (v.field x)) (v.entry out (v.field (v.source out j x)))
    (v.lane_lt hj) (by intro i hi; unfold entry;rw [v.status_source out x i hj,ite_eq_right hi,Nat.xor_zero])
  change v.tally out (v.field x)+bit (decide (v.atLane (v.source out j x) j=bit out))=
    v.tally out (v.field (v.source out j x))+bit (decide (v.atLane x j=bit out)) at h
  have b (x y:Nat):bit (decide (x=y))=(if x=y then 1 else 0):=by by_cases e:x=y <;>simp [bit,e]
  rw [b,b] at h
  have a:=v.at_source out x hj
  simp only [a] at h;unfold bit at h
  have l:2≤v.choice j:=by unfold choice;omega
  unfold residue step accept
  cases out <;> simp only [ite_true,Bool.false_eq_true,ite_false] at * <;> split at h <;> split at h <;> omega

theorem count_le:v.H≤v.k:=le_trans (Nat.le_mul_of_pos_right _ v.positive)
  (le_trans (Nat.le_add_right ..) v.fit)
theorem p_le:v.p≤v.k:=le_trans (Nat.le_mul_of_pos_left _ (two_pow_pos _))
  (le_trans (Nat.le_add_left ..) v.fit)
theorem tags_le:v.tags≤v.k:=le_trans (Nat.le_add_right ..) v.fit
theorem bits_le:v.bits≤v.k:=le_trans (Nat.le_add_left ..) v.fit
theorem off_le {i:Nat} (l:i<v.H):v.offset i≤v.k:=le_trans (Nat.le_add_right ..)
  (le_trans (v.next l) v.bits_le)
theorem comb_le (out:Bool) (x:Nat):
    Hinge.comb x (v.displacement out) v.tags < 2^v.bits :=
  Hinge.combL (fun _ h=>v.displacement_lt out h) _

noncomputable section
variable [σ:Venue] {mode:Bool} {ι:Type u} {cl:Paint} {r:Port} {bank:Bank r ι}
  {hdr:Ty} {head:ι→hdr.Cell} {U F:ι→Nat}
def turn (out:Bool):Op:=Bare.pull (v.shuffle out)
def lamp (out:Bool) (d:Nat):Op:=diag (fun x=>if v.residue out x=d then 1 else 0)

structure Plan (b:Bench mode ι) (V:ι→EdgeFrame):Prop where
  tools:SpinBlock.Ready b (fun i=>(V i).k)
  hp:b.FreeWord (fun i=>(V i).p)
  hw:b.FreeWord (fun i=>(V i).W)

namespace Plan
variable {V:ι→EdgeFrame} {b:Bench mode ι}
variable (g:Plan b V)
include g
theorem hH:b.FreeWord (fun i=>(V i).H):=g.tools.power (g.hp.sub (.wc 1))
  (fun i=>le_trans (Nat.sub_le ..) (V i).p_le)
theorem hA:b.FreeWord (fun i=>(V i).A):=g.tools.power g.hp (fun i=>(V i).p_le)
theorem ht:b.FreeWord (fun i=>(V i).tags):=g.hH.mul g.hw
theorem hb:b.FreeWord (fun i=>(V i).bits):=g.hH.mul g.hp
theorem kit:Shear.Ready b (fun i=>(V i).k) (fun _=>0):=⟨g.tools,fun _=>Nat.zero_le _,.wc 0⟩
theorem link {κ:Type u} {c:Bench mode κ} {φ:κ→ι} (e:c.FreeReads b φ):
    Plan c (V ∘ φ):=⟨g.tools.transfer e,g.hp.transfer e,g.hw.transfer e⟩

theorem sizeM:b.FreeWord (fun i=>2^(V i).bits):=g.tools.power g.hb (fun i=>(V i).bits_le)

theorem tallyM {x:ι→Nat} (out:Bool) (hx:b.FreeWord x) :
    b.WordIn (fun i=>(V i).k) (fun i=>(V i).tally out (x i)):=by
  let k i:=(V i).k
  let E:=FreeReads.scan b (fun i=>(V i).H)
  let G:=g.link E
  have j:=scanIndex g.hH
  have p:=G.tools.power (j.mul G.hp) (fun i=>(V i.i).off_le i.hj)
  have read:=((hx.transfer E).div p).residue G.hA
  exact sumWord (g.hH.grain k) ((Small.self k).mono (fun i=>(V i).count_le))
    _ ((sameM read (.wc (bit out))).grain _)

theorem maskM (out:Bool) {x:ι→Nat} (hx:b.FreeWord x):
    b.PolyMoves (fun i=>(V i).k) w
      (fun i=>Hinge.comb (x i) ((V i).displacement out) (V i).tags):=by
  let E:=FreeReads.scan b (fun i=>(V i).tags)
  let j:=scanIndex g.ht
  let P:=g.link E
  have d:=(j.residue P.hw).add (.wc 2)
  have low (a:During (fun i=>(V i).tags)): (V a.i).A≤2^(V a.i).k:=
    pow_le_pow_right (by decide) (V a.i).p_le
  have c:=P.kit.xor (.wc (bit out)) d (fun a=>by
    apply Nat.lt_of_lt_of_le _ (low a)
    have h:= (V a.i).codes
    have l:bit out≤1:=by cases out <;> decide
    unfold A;omega) (fun a=>by
      apply Nat.lt_of_lt_of_le _ (low a)
      have:=(V a.i).codes
      have:=Nat.mod_lt a.j (V a.i).positive
      simp only [Function.comp_apply,A];omega)
  have h:=P.tools.power ((j.div P.hw).mul P.hp) (fun a=>(V a.i).off_le ((V a.i).lane_lt a.hj))
  exact g.kit.comb g.ht hx (fun i=>(V i).tags_le)
    (fun i _ h=>lt_of_lt_of_le ((V i).displacement_lt out h) (pow_le_pow_right (by decide) (V i).bits_le))
    ((h.mul c).grain _).dry

end Plan

theorem tableShift {k t:ι→Nat} (kit:Shear.Ready (antimix mode bank head) k (fun _=>0))
    (M P:ι→Nat→Nat)
    (ht:(antimix mode bank head).FreeWord (fun i=>2^t i))
    (fit:∀i,t i≤k i-k i/4)
    (pay:((antimix mode bank head).scan (fun i=>2^t i)).PolyMoves
      (fun a=>k a.i) w (fun a=>M a.i a.j))
    (key:∀i x,M i (x%2^t i)=P i x)
    (cap:∀i x,2^t i*P i x<2^k i):
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>Bare.pull (fun x=>move (t i) (P i x) x)) (fun i=>2^k i) 0:=by
  let b:=antimix mode bank head
  let N i:=2^k i
  let T i:=2^t i
  have prep:=Bare.table (t:=w) (ht.grain k) (fun i=>pow_le_pow_right (by decide) (fit i)) M pay
  let z (i:ι):(Ty.p hdr (Ty.a w)).Cell:=(head i,Tape.tab (T i) (M i))
  let c:=antimix mode bank z
  let G:=(FreeReads.scan c N).next (FreeReads.extend (t:=Ty.a w) b (fun i=>(z i).2))
  let R:=c.scan N
  have hw:=kit.tools.hw
  have j:R.FreeWord During.j:=⟨Can.second,hw.during⟩
  have word:=ht.transfer G
  have access:R.Now w (fun a=>P a.i a.j):=
    (Can.pick (t:=w) (n:=fun a:During N=>T a.i) (fun a=>M a.i)
      Can.first.snd (j.residue word).toMoves (fun _=>Nat.mod_lt _ (two_pow_pos _))).congr
      (fun a=>key _ _)
  have lookup:R.FreeWord (fun a=>P a.i a.j):=⟨access.toPoly _,(hw.reindex During.i).mono
    fun a=>le_trans (Nat.le_mul_of_pos_left _ (two_pow_pos _)) (le_of_lt (cap a.i a.j))⟩
  have bound (a:During N):T a.i*P a.i a.j<N a.i:=cap _ _
  have read:=(kit.link G).xor j (word.mul lookup) (fun a=>a.hj) bound
  have y:=PathPaid.Turn.route (b:=c) (N:=N) (cl:=cl)
    (pos:=fun i=>fun x=>move (t i) (P i x) x) (gain:=fun _ _=>1)
    (read.toMoves.pair Can.one) (fun i x hx=>Nat.xor_lt_two_pow hx (bound ⟨i,x,hx⟩))
  simp only [one_mul] at y
  exact ((PathPaid.Turn.toE (A:=fun i=>Bare.pull (fun x=>move (t i) (P i x) x)) (head:=z) (cl:=cl) (mode:=mode) hw y).header (head:=head) (Can.id.pair prep)).weaken (Dom.two _) (fun _=>le_refl _)

namespace Plan
variable {V:ι→EdgeFrame} (g:Plan (antimix mode bank head) V)
include g

theorem turnPaid (out:Bool):
    Executes mode cl bank (fun i=>2^(V i).k) head (fun i=>(V i).turn out)
      (fun i=>2^(V i).k) 0:=by
  let b:=antimix mode bank head
  let T i:=2^(V i).tags
  let M i x:=Hinge.comb x ((V i).displacement out) (V i).tags
  have ht:b.FreeWord T:=g.tools.power g.ht (fun i=>(V i).tags_le)
  exact tableShift (t:=fun i=>(V i).tags) g.kit M M ht
    (fun i=>le_trans (Nat.le_add_right ..) (V i).room)
    ((g.link (FreeReads.scan b T)).maskM out (scanIndex ht))
    (fun _ _=>MarkerBits.markerOnly ..) (fun i x=>lt_of_lt_of_le
      (CubeReturn.fits _ ((V i).comb_le out x)) (pow_le_pow_right (by decide) (V i).fit))

theorem lampPaid (out:Bool) (d:Nat):
    Executes mode cl bank (fun i=>2^(V i).k) head (fun i=>(V i).lamp out d)
      (fun i=>2^(V i).k) 0:=by
  let k i:=(V i).k
  let b:=antimix mode bank head
  let T i:=2^(V i).bits
  let E:=FreeReads.scan b T
  let s (i:During T):=k i.i
  have tally:=(g.link E).tallyM out (scanIndex g.sizeM)
  have check:=sameM (tally.residue (.wc 3)) (.wc d)
  have one:(b.scan T).PolyMoves s sc (fun _=>1):=Can.one
  have zero:(b.scan T).PolyMoves s sc (fun _=>0):=Can.zero
  refine table_paid g.tools g.ht g.hb (fun i=>(V i).fit)
    (fun i=>le_trans (Nat.le_add_left ..) (V i).room)
    (fun i x=>if (V i).tally out x%3=d then 1 else 0) ?_
  refine (check.dry.branch zero one).congr fun i=>?_
  change (if bit (decide ((V i.i).tally out i.j%3=d))=0 then (0:σ.K) else 1) = _
  by_cases e:(V i.i).tally out i.j%3=d <;>simp [bit,e]
end Plan

def pass (out:Bool):Op:=v.turn out * Binary.cube 0 v.tags * v.turn out
def band (out:Bool) (d:Nat):Op:=v.lamp out (step out d) * v.pass out * v.lamp out d
def edge (out:Bool):Op:=
  S (fun j=>diag (fun x=>if v.atLane x j=(if out then 1 else v.choice j) then 1 else 0) *
    Bare.pull (v.source out j)) v.tags

theorem pass_eq (out:Bool):v.pass out=S (fun j=>Bare.pull (v.source out j)) v.tags:=by
  simp only [pass,Binary.cube,S_lmul,S_mul]
  refine S_congr fun j hj=>Op.point fun f x=>?_
  simp only [turn,Op.mul_apply,Bare.pull,Match.flip,Nat.zero_add,v.conjugate out x hj]

private theorem three (out:Bool) (a b:Nat) (hb:b<3) (z:σ.K):
    (if a=step out 0 then (1:σ.K) else 0)*((if b=0 then 1 else 0)*z)+
    (if a=step out 1 then 1 else 0)*((if b=1 then 1 else 0)*z)+
    (if a=step out 2 then 1 else 0)*((if b=2 then 1 else 0)*z)=
    (if a=step out b then 1 else 0)*z:=by
  have h:b=0 ∨ b=1 ∨ b=2:=by omega
  rcases h with rfl|rfl|rfl <;> simp [zero_mul,mul_zero,one_mul,add_zero,plus_zero]

theorem project (out:Bool):v.band out 0 + v.band out 1 + v.band out 2 = v.edge out:=by
  simp only [band,v.pass_eq,S_lmul,S_mul,←S_add,edge]
  refine S_congr fun j hj=>Op.point fun f x=>?_
  simp only [lamp,Op.add_apply,Pi.add_apply,Op.mul_apply,diag_apply,Bare.pull]
  rw [three out _ (v.residue out (v.source out j x)) (Nat.mod_lt _ (by decide:0<3))]
  simp only [v.test out x hj,accept]

theorem Plan.edgePaid {V:ι→EdgeFrame} (g:Plan (antimix mode bank head) V) (out:Bool)
    (child:Child mode cl bank (fun i=>(V i).tags) U F):
    Executes mode cl bank (fun i=>2^(V i).k) head (fun i=>(V i).edge out)
      (fun i=>23*2^(V i).k+3*(Slab.rows (V i).k (V i).tags*U i))
      (fun i=>3*(Slab.rows (V i).k (V i).tags*F i)):=by
  have c:=Binary.cube_paid g.tools (.wc 0) g.ht (fun i=>by rw [Nat.zero_add];exact (V i).tags_le) child
  have a:=g.turnPaid (cl:=cl) out
  have run:=Bare.chain (Bare.chain a c) a
  have branch (d:Nat):=Bare.chain (Bare.chain (g.lampPaid (cl:=cl) out (step out d)) run)
    (g.lampPaid (cl:=cl) out d)
  have hw:=g.tools.hw
  have pay:=PathPaid.plus hw (PathPaid.plus hw (branch 0) (branch 1)) (branch 2)
  simp only [←project]
  exact pay.mono (fun _=>by dsimp;omega) (fun _=>by dsimp;omega)
end
end EdgeFrame
end

section
open JointSelector MixedLifts GrayBank

def edges (v:Node) (space:controls v≤v.k/2)
    (h:branches v.l.L+2≤copies v.a):EdgeFrame where
  k:=v.k
  p:=statusBits v.a
  W:=branches v.l.L
  positive:=Nat.pow_pos (Nat.succ_pos _)
  codes:=le_trans h (pow_le_pow_right (by decide) (by unfold statusBits;omega))
  large:=by unfold statusBits;omega
  room:=by
    change copies v.a * branches v.l.L + copies v.a*statusBits v.a ≤ _
    rw [← Nat.mul_add]
    apply le_trans (Nat.mul_le_mul_left (copies v.a)
      (show branches v.l.L+statusBits v.a≤v.q+v.t+statusBits v.a+branches v.l.L by omega))
    exact le_trans space (by omega)

variable [σ:Venue] {mode:Bool} {ι:Type u} {V:ι→Node} {b:Bench mode ι}
theorem plan (g:Ready b V) (space:∀i,controls (V i)≤(V i).k/2)
    (h:∀i,branches (V i).l.L+2≤copies (V i).a):
    EdgeFrame.Plan b (fun i=>edges (V i) (space i) (h i)):=by
  refine ⟨g.tools,((WordIn.wc 2).mul g.ha).add (.wc 8),?_⟩
  exact (g.hL.mul g.hL).congr
    (fun _=>by simp only [edges,branches,Nat.pow_two])
end
end Pro8.CounterSupport.Batch
end

namespace Pro8.CounterSupport.Batch
section

def len (n:Nat) := n.log2+1


def grade (n:Nat):=max 1 (len n-150)
theorem grade_pos (n:Nat):0<grade n:=Nat.le_max_left ..

theorem shorter {a u r:Nat} (ha:44≤a) (lo:2^(11*a)≤u) (hr:r≤widthCap a):
    11*grade r≤9*grade u:=by
  have un:u≠0:=Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) lo)
  have large:11*a≤u.log2:=(Nat.le_log2 un).mpr lo
  have short:r.log2≤27+9*a:=by
    by_cases h:r=0
    · simp [h]
    exact (Nat.pow_le_pow_iff_right (by decide:1<2)).mp (le_trans (Nat.log2_self_le h) hr)
  unfold grade len;omega
end
end Pro8.CounterSupport.Batch

section
open Nat (le_refl le_trans le_of_lt mul_le_mul_left mul_le_mul_right two_pow_pos)
open Pro8 Pro8.CounterSupport.Batch



namespace Pro9.B10.Q64.CubePrice
def logBill (e k:Nat):=2^k*len k^e
theorem logCover (e k:Nat):
    64*Tree.depth k*logBill e k+(220*Tree.depth k+30)*2^k+6*Tree.depth k≤320*logBill (e+1) k:=by
  have wide:2^k≤logBill e k:=Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  have l:Tree.depth k≤len k:=Nat.div_le_self ..
  have x:len k*logBill e k=logBill (e+1) k:=by
    rw [logBill,logBill,Nat.pow_succ,Nat.mul_comm (len k),Nat.mul_assoc]
  have y:Tree.depth k*logBill e k≤logBill (e+1) k:=
    le_trans (mul_le_mul_right _ l) (Nat.le_of_eq x)
  have z:Tree.depth k*2^k≤logBill (e+1) k:=le_trans (mul_le_mul_left _ wide) y
  have h:Tree.depth k≤logBill (e+1) k:=le_trans (Nat.le_mul_of_pos_right _ (two_pow_pos k)) z
  have u:2^k≤logBill (e+1) k:=Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  rw [Nat.mul_assoc,Nat.add_mul,Nat.mul_assoc 220]
  omega
end Pro9.B10.Q64.CubePrice
section
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing
open Venue hiding cat start
open Pro8.JointSelector Pro8.Bare Pro8.ChargedChart Pro8.MixedLifts
section
open Pro8
namespace Pro9.B10.Q64.CubePrice
open Bench Ty GrayBank Pro8.JordanTape
noncomputable section
variable [σ:Venue] [Venue.Char0] {mode:Bool} {cl:Paint}


theorem liftPoly (e:Nat)
    (adj:Can mode (fun i:Nat×Line=>2^i.1) (Ty.p Ty.w (TapeTy cl)) (TapeTy cl)
      (fun i=>(i.1,Tape.tab (2^i.1) i.2))
      (fun i=>Tape.tab (2^i.1) (Match.Arc.cube i.1 i.2)) (fun i=>(logBill e) i.1)):
    Can mode (fun i:Nat×Line=>2^i.1) (Ty.p Ty.w (TapeTy cl)) (TapeTy cl)
      (fun i=>(i.1,Tape.tab (2^i.1) i.2))
      (fun i=>Tape.tab (2^i.1) (Orbit.standard i.1 i.2)) (fun i=>(logBill (e+1)) i.1):=by
  let B:=Bank.closed (fun i:Nat=>2^i)
  have test:Can mode B.B w w id (fun i=>8-i) (fun _=>0):=
    (Can.wc 8).wsub Can.id ((Small.const _ 8).mono fun _=>Nat.sub_le _ _)
  change Executes mode cl B (fun i=>2^i) (hdr:=w) id (fun i=>Orbit.standard i) (logBill (e+1)) 0
  refine Carries.test test.anyCost ?_ ?_
  · let I:={i:Nat//8-i=0}
    let bank:=B.comap (Subtype.val:I→Nat)
    let k (i:I):=i.val
    have hw:Small bank.B (fun i=>2^k i):=Small.self _
    have hk:(antimix mode bank (s:=w) k).FreeWord k:=
      ⟨Can.id,hw.mono fun _=>Nat.le_of_lt Nat.lt_two_pow_self⟩
    have child:Child mode cl bank k (fun i=>(logBill e) (k i)) 0:=
      Able.of_can (adj.reindex (Prod.map k id))
    have f:=Tree.ordinary_to_signed (fun i=>Nat.sub_eq_zero_iff_le.mp i.property) hk hw child
    refine Able.weaken f ⟨321,?_⟩ (fun _=>by simp)
    intro i
    have t:=logCover e (k i.1)
    change 64*Tree.depth (k i.1)*(logBill e) (k i.1)+(220*Tree.depth (k i.1)+30)*2^k i.1+6*Tree.depth (k i.1)+1≤321*((logBill (e+1)) (k i.1)+1)
    rw [Nat.mul_add]
    omega
  let I:={i:Nat//8-i≠0}
  let k (i:I):=i.val
  have low (i:I):k i<8:=by have:=i.property;unfold k;omega
  exact FiniteRows.orbit (L:=8) (k:=k) (fun i => Nat.le_of_lt (low i))
end
end Pro9.B10.Q64.CubePrice
end
end
end

section
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing Ty Bench
open Venue hiding cat start
namespace Pro8.CounterSupport.Batch
open JointSelector Bare ChargedChart MixedLifts GrayBank GrayMask MarkerBits
open WeightedAdjacency (flip)
set_option maxHeartbeats 800000


structure Deck where
  v : Node
  space : controls v≤v.k/2
  fit : controls v+v.n≤v.k
  margin : v.k≤(v.k-v.n)^2
  labels : branches v.l.L+2≤copies v.a

namespace Deck
variable (d:Deck)
def e:=edges d.v d.space d.labels
def low:=d.e.tags+d.e.bits
def rows:=d.e.H*d.v.q
def aux:=d.e.H*d.v.t
def middle:=d.low+d.rows
def width:=d.middle+d.aux
def code (x i:Nat):=d.e.status (d.e.field x) i
def lane (j:Nat):=j/d.v.q
def localRow (j:Nat):=j%d.v.q
theorem total:d.width=controls d.v:=by
    change copies d.v.a*branches d.v.l.L + copies d.v.a*statusBits d.v.a +
      copies d.v.a*d.v.q + copies d.v.a*d.v.t = _
    unfold controls;rw [Nat.mul_add,Nat.mul_add,Nat.mul_add];ac0
theorem span:d.width≤d.v.k/2:=le_trans (Nat.le_of_eq d.total) d.space
theorem bound:d.width≤d.v.k-d.v.k/4:=le_trans d.span (by omega)
theorem full:d.width+d.v.n≤d.v.k:=by rw [d.total];exact d.fit
theorem low_bound:d.low≤d.middle:=Nat.le_add_right ..
theorem middle_bound:d.middle≤d.width:=Nat.le_add_right ..
theorem mid:d.middle≤d.v.k-d.v.k/4:=le_trans d.middle_bound d.bound
theorem mid_k:d.middle≤d.v.k:=le_trans d.mid (Nat.sub_le ..)
theorem row_k:d.rows≤d.v.k:=le_trans (Nat.le_add_left ..) d.mid_k
theorem lane_lt {j:Nat} (hj:j<d.rows):d.lane j<d.e.H:=(Nat.div_lt_iff_lt_mul d.v.hq).mpr hj
theorem code_mod (x i:Nat):d.code (x%2^d.low) i=d.code x i:=by
  unfold code EdgeFrame.field Slab.col low
  rw [Nat.pow_add,Nat.mod_mul_right_div_self,Nat.mod_mod]
theorem code_short (x i:Nat):d.code (x%2^d.middle) i=d.code x i:=by
  rw [← d.code_mod (x%2^d.middle),Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 d.low_bound), d.code_mod]
theorem code_flip (x j i:Nat):d.code (flip x (d.low+j)) i=d.code x i:=by
  rw [code,d.e.field_flip x (d.low+j) (Nat.le_add_right d.low j)];rfl

noncomputable section
variable [σ:Venue]
def weight (f:Nat→Nat→σ.K) (x j:Nat):σ.K:=f (d.code x (d.lane j)) (d.localRow j)
def weighted (f:Nat→Nat→σ.K) (x:Nat):σ.K:=
  S (fun j=>if x.testBit (d.low+j) then d.weight f x j else 0) d.rows
def tagged (f:Nat→Nat→σ.K):Op:=S (fun j=>
  diag (fun x=>d.weight f x j) * Match.flip (d.low+j)) d.rows

theorem jump (f:Nat→Nat→σ.K) (x:Nat) {j:Nat} (hj:j<d.rows):
    d.weighted f x - d.weighted f (flip x (d.low+j))=
      if x.testBit (d.low+j) then d.weight f x j else -d.weight f x j:=by
  rw [weighted,weighted,←S_sub,S_pick hj]
  · simp only [weight,d.code_flip]
    simp only [WeightedAdjacency.flip,Nat.testBit_xor,Nat.testBit_two_pow,
      decide_true,Bool.xor_true]
    cases x.testBit (d.low+j) <;> simp [sub_eq_add_neg,Lean.Grind.AddCommGroup.neg_zero,plus_zero,add_zero]
  intro i _ ne
  rw [WeightedAdjacency.same_bit x (show d.low+j≠d.low+i by omega)]
  simp only [weight,d.code_flip,diagonal]

theorem bracket (a b:Line) (p:Nat→Nat):
    Path.ad (diag a) (diag b * Bare.pull p) =
      diag (fun x=>(a x-a (p x))*b x) * Bare.pull p:=by
  refine Op.point fun f x=>?_
  simp only [Path.ad,Op.sub_apply,Pi.sub_apply,Op.mul_apply,diag_apply,Bare.pull]
  rw [mul_comm (a (p x)),←mul_assoc (b x),mul_comm (a x),←mminus, mul_comm, mul_assoc]

theorem obtainRows [Venue.Char0] (f:Nat→Nat→σ.K):
    Path.ad (diag (d.weighted f)) (Binary.aim d.low d.rows)=d.tagged f:=by
  rw [Binary.pivots,Path.ad,S_lmul,S_mul,←S_sub,tagged]
  refine S_congr fun j hj=>?_
  have e:Binary.pivot (d.low+j)=diag (fun x=>if x.testBit (d.low+j) then 1 else -1) *
      Bare.pull (fun x=>flip x (d.low+j)):=by
    refine Op.point fun u x=>?_
    simp only [Binary.pivot,Match.flip,Op.mul_apply,diag_apply,Bare.pull,CubeReturn.Z,
      WeightedAdjacency.flip,Nat.testBit_xor,Nat.testBit_two_pow,decide_true,Bool.xor_true]
    cases x.testBit (d.low+j) <;>rfl
  rw [e,←Path.ad,bracket]
  refine Op.point fun u x=>?_
  simp only [Op.mul_apply,diag_apply,Match.flip,Bare.pull,d.jump f x hj]
  cases x.testBit (d.low+j) <;>simp [mul_neg,mul_one,opp]

variable {mode:Bool} {ι:Type u} {cl:Paint} {r:Port} {bank:Bank r ι}
  {hdr:Ty} {head:ι→hdr.Cell} {U F:ι→Nat}
abbrev Setup (b:Bench mode ι) (D:ι→Deck):Prop:=Ready b (fun i=>(D i).v)
def Callable (b:Bench mode ι) (D:ι→Deck) (f:ι→Nat→Nat→σ.K):Prop:=
  ∀ {κ:Type u} {c:Bench mode κ} {φ:κ→ι},c.FreeReads b φ →
    ∀ {x j:κ→Nat}, c.FreeWord x → c.FreeWord j →
    c.PolyMoves (fun i=>(D (φ i)).v.k) sc (fun i=>f (φ i) (x i) (j i))
namespace Setup
variable {D:ι→Deck} {b:Bench mode ι}
variable (g:Setup b D)
include g
theorem ed:EdgeFrame.Plan b (fun i=>(D i).e):=plan g (fun i=>(D i).space)
  (fun i=>(D i).labels)
theorem lowM:b.FreeWord (fun i=>(D i).low):=(ed g).ht.add (ed g).hb
theorem rowsM:b.FreeWord (fun i=>(D i).rows):=(ed g).hH.mul g.hq
theorem midM:b.FreeWord (fun i=>(D i).middle):=(lowM g).add (rowsM g)
theorem auxM:b.FreeWord (fun i=>(D i).aux):=(ed g).hH.mul g.ht
theorem widthM:b.FreeWord (fun i=>(D i).width):=(midM g).add (auxM g)
theorem codeM {x i:ι→Nat} (hx:b.FreeWord x) (hi:b.FreeWord i) (fit:∀t,i t<(D t).e.H):
    b.FreeWord (fun t=>(D t).code (x t) (i t)):=by
  have y:=ed g
  have offset:=g.tools.power (hi.mul y.hp) (fun t=>(D t).e.off_le (fit t))
  exact (((hx.div (g.tools.power y.ht (fun t=>(D t).e.tags_le))).residue
    (g.tools.power y.hb (fun t=>(D t).e.bits_le))).div offset).residue y.hA
theorem weightedM {f:ι→Nat→Nat→σ.K} (a:Callable b D f) {x:ι→Nat} (hx:b.FreeWord x):
    b.PolyMoves (fun i=>(D i).v.k) sc (fun i=>(D i).weighted (f i) (x i)):=by
  let k i:=(D i).v.k
  let L i:=(D i).rows
  let E:=FreeReads.scan b L
  have j:=scanIndex (rowsM g)
  have P:Setup (b.scan L) (D ∘ During.i):=g.link E
  have z:=codeM P (hx.transfer E) (j.div P.hq) (fun i=>(D i.i).lane_lt i.hj)
  have w:=a E z (j.residue P.hq)
  have p:=(g.tools.transfer E).power (((lowM g).transfer E).add j)
    (fun i=>le_trans (Nat.add_le_add_left (le_of_lt i.hj) _) (D i.i).mid_k)
  have hit:=bitValue ((hx.transfer E).div p)
  have zero:(b.scan L).PolyMoves (fun i=>k i.i) sc (fun _=>0):=Can.zero
  refine sumScalar (cl:=.scalar) ((rowsM g).grain k) ((Small.self _).mono (fun i=>(D i).row_k)) _
    (((hit.grain (fun i=>k i.i)).dry.branch zero w).congr fun i=>?_)
  cases (x i.i).testBit ((D i.i).low+i.j) <;>simp <;>rfl
end Setup

theorem weighted_short (f:Nat→Nat→σ.K) (x:Nat):
    d.weighted f (Slab.col 0 d.middle x)=d.weighted f x:=by
  apply S_congr
  intro j hj
  have h:d.low+j<d.middle:=Nat.add_lt_add_left hj _
  simp only [weight,Slab.col,Nat.pow_zero,Nat.div_one,d.code_short,Nat.testBit_mod_two_pow,
    decide_eq_true h,Bool.true_and]

namespace Setup
variable {D:ι→Deck} {f:ι→Nat→Nat→σ.K} (g:Setup (antimix mode bank head) D)
include g
theorem weightedPaid (a:Callable (antimix mode bank head) D f):
    Executes mode cl bank (fun i=>2^(D i).v.k) head (fun i=>diag ((D i).weighted (f i)))
      (fun i=>2^(D i).v.k) 0:=by
  let E:=FreeReads.scan (antimix mode bank head) (fun i=>2^(D i).middle)
  have z:Callable _ (D ∘ During.i) (f ∘ During.i):=
    fun H=>a (H.next E)
  have w:=table_paid (cl:=cl) g.tools (.wc 0) (midM g)
    (fun i=>by rw [Nat.zero_add];exact (D i).mid_k) (fun i=>(D i).mid)
    (fun i=>(D i).weighted (f i))
    (weightedM (D:=D ∘ During.i) (g.link E) z
      (scanIndex (g.tools.power (midM g) (fun i=>(D i).mid_k))))
  simp only [weighted_short] at w
  exact w

theorem taggedPaid [Venue.Char0] (a:Callable (antimix mode bank head) D f)
    (child:Child mode cl bank (fun i=>(D i).rows) U F):
    Executes mode cl bank (fun i=>2^(D i).v.k) head (fun i=>(D i).tagged (f i))
      (fun i=>13*2^(D i).v.k+2*(Slab.rows (D i).v.k (D i).rows*U i))
      (fun i=>2*(Slab.rows (D i).v.k (D i).rows*F i)):=by
  have h:=g.tools.hw
  have m:=Binary.aimPaid g.tools (lowM g) (rowsM g) (fun i=>(D i).mid_k)
    (fun i=>le_trans (Nat.le_add_left ..) (D i).mid) child
  have w:=CubeReturn.adPaid h (weightedPaid g a) m
  simp only [obtainRows] at w
  exact w.mono (fun _=>by dsimp;omega) (fun _=>by dsimp;omega)
end Setup

def helper (x i:Nat):=Slab.col (d.middle+i*d.v.t) d.v.t x
def mask (x j:Nat):=d.v.l.masks (d.localRow j) (d.helper x (d.lane j))
def joint (x:Nat):=Hinge.comb (x/2^d.low) (d.mask x) d.rows
def steer (x:Nat):=move d.width (d.joint (x%2^d.width)) x
def input (x j:Nat):=move d.width (d.mask (x%2^d.width) j) (flip x (d.low+j))
def route:Op:=Bare.pull d.steer
def rowLetter (f:Nat→Nat→σ.K):Op:=S (fun j=>
  diag (fun x=>d.weight f x j) * Bare.pull (fun x=>d.input x j)) d.rows

omit σ in
theorem joint_lt (x:Nat):d.joint x<2^d.v.n:=Hinge.combL (fun _ _=>d.v.l.capacity ..) _
omit σ in
theorem offset {i:Nat} (h:i<d.e.H):d.middle+i*d.v.t≤d.v.k:=
  le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_of_lt h)) _)
    (le_trans d.bound (Nat.sub_le ..))

omit σ in
theorem steer_code (x i:Nat):d.code (d.steer x) i=d.code x i:=by
  have h:d.low≤d.width:=le_trans d.low_bound d.middle_bound
  rw [←d.code_mod,←Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h),steer,MarkerBits.low,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h),d.code_mod]

omit σ in
theorem joint_toggle (x:Nat) {j:Nat} (hj:j<d.rows):
    d.joint (flip x (d.low+j))=d.joint x ^^^ d.mask x j:=by
  have h:d.mask (flip x (d.low+j))=d.mask x:=by
    funext i
    have z:d.low+j<d.middle+d.lane i*d.v.t:=Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left hj _) (Nat.le_add_right ..)
    unfold mask helper Slab.col
    rw [MarkerBits.top z]
  unfold joint
  rw [h,WeightedAdjacency.flip,Nat.xor_div_two_pow,Nat.pow_add,Nat.mul_div_cancel_left _ (two_pow_pos _)]
  exact MarkerBits.toggle hj _ _

omit σ in
theorem conjugate (x:Nat) {j:Nat} (hj:j<d.rows):
    d.steer (flip (d.steer x) (d.low+j))=d.input x j:=by
  have l:d.low+j<d.width:=Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) d.middle_bound
  have lowFlip (t:Nat):flip t (d.low+j)%2^d.width=flip (t%2^d.width) (d.low+j):=by
    rw [WeightedAdjacency.flip,Nat.xor_mod_two_pow,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) l)]
    rfl
  unfold steer input
  rw [lowFlip,MarkerBits.low,d.joint_toggle _ hj,crossed,MarkerBits.twice]

theorem attach (f:Nat→Nat→σ.K):d.route * d.tagged f * d.route=d.rowLetter f:=by
  rw [tagged,S_lmul,S_mul,rowLetter]
  refine S_congr fun j hj=>Op.point fun u x=>?_
  simp only [route,Op.mul_apply,Match.flip,diag_apply,Bare.pull,weight,d.steer_code,d.conjugate x hj]

namespace Setup
section
variable {D:ι→Deck} {b:Bench mode ι} (g:Setup b D)
include g
theorem jointM {x:ι→Nat} (hx:b.FreeWord x):
    b.PolyMoves (fun i=>(D i).v.k) w (fun i=>(D i).joint (x i)):=by
  let E:=FreeReads.scan b (fun i=>(D i).rows)
  have P:Setup _ (D ∘ During.i):=g.link E
  have j:=scanIndex (rowsM g)
  have lo:=g.tools.power (lowM g) (fun i=>le_trans (D i).low_bound (D i).mid_k)
  have span:=P.tools.power P.ht (fun i=>(D i.i).v.tk)
  have a:=P.tools.power ((midM P).add ((j.div P.hq).mul P.ht))
    (fun i=>(D i.i).offset ((D i.i).lane_lt i.hj))
  have q:=((hx.transfer E).div a).residue span
  have m:=masksM P.tools (P.hp.grain _) (P.ha.grain _) (P.hq.grain _) (P.hn.grain _)
    (q.grain _) ((j.residue P.hq).grain _)
    (fun i=>(D i.i).v.nk) (fun i=>(D i.i).v.mK) (fun i=>(D i.i).v.ak)
    (fun i=>(D i.i).v.digits) (fun i=>(D i.i).v.large)
    (fun i=>(D i.i).v.hq) (fun i=>(D i.i).v.tk)
  exact (ed g).kit.comb (W:=fun i=>(D i).mask (x i)) (rowsM g) (hx.div lo)
    (fun i=>(D i).row_k)
    (fun i _ _=>lt_of_lt_of_le ((D i).v.l.capacity ..) (pow_le_pow_right (by decide) (D i).v.nk))
    m.dry
end

section
variable {D:ι→Deck} (g:Setup (antimix mode bank head) D)
include g
theorem routePaid :
    Executes mode cl bank (fun i=>2^(D i).v.k) head (fun i=>(D i).route)
      (fun i=>2^(D i).v.k) 0:=by
  let b:=antimix mode bank head
  let T i:=2^(D i).width
  let M i:=(D i).joint
  have ht:b.FreeWord T:=g.tools.power (widthM g) (fun i=>le_trans (D i).bound (Nat.sub_le ..))
  exact EdgeFrame.tableShift (t:=fun i=>(D i).width) (ed g).kit M
    (fun i x=>M i (x%T i)) ht (fun i=>(D i).bound)
    (jointM (D:=D ∘ During.i) (g.link (FreeReads.scan b T)) (scanIndex ht))
    (fun _ _=>rfl) (fun i _=>lt_of_lt_of_le
      (CubeReturn.fits _ ((D i).joint_lt _)) (pow_le_pow_right (by decide) (D i).full))

theorem rowPaid [Venue.Char0] {f:ι→Nat→Nat→σ.K} (a:Callable (antimix mode bank head) D f)
    (child:Child mode cl bank (fun i=>(D i).rows) U F):
    Executes mode cl bank (fun i=>2^(D i).v.k) head (fun i=>(D i).rowLetter (f i))
      (fun i=>15*2^(D i).v.k+2*(Slab.rows (D i).v.k (D i).rows*U i))
      (fun i=>2*(Slab.rows (D i).v.k (D i).rows*F i)):=by
  have h:=routePaid (cl:=cl) g
  have w:=Bare.chain (Bare.chain h (taggedPaid g a child)) h
  simp only [attach] at w
  exact w.mono (fun _=>by dsimp;omega) (fun _=>by dsimp;omega)
end
end Setup
end
end Deck
end Pro8.CounterSupport.Batch
end

namespace Pro8.CounterSupport.Batch
section
open Nat (mul_le_mul_left mul_le_mul_right le_trans)




def deck7 {u n:Nat} (ha:44≤scale u) (fit:n+widthCap (scale u)≤u):Deck:=
  ⟨node ha fit,le_trans (batch ha fit) (by
    change 2^(27+9*scale u)≤u/2
    apply (Nat.le_div_iff_mul_le (by decide:0<2)).mpr
    rw [←Nat.pow_succ]
    exact le_trans (pow_le_pow_right (by decide) (by omega)) (span ha).1),
    by
      change controls (node ha fit)+n≤u
      have:=batch ha fit;omega,
    by
      change u≤(u-n)^2
      apply le_trans _ (Nat.pow_le_pow_left (by omega:widthCap (scale u)≤u-n) 2)
      rw [widthCap,←Nat.pow_mul]
      exact le_trans (Nat.le_of_lt (span ha).2) (pow_le_pow_right (by decide) (by omega)),
    count (scale u)⟩

theorem sevenThin {ι:Type u} {k n:ι→Nat} (ha:∀i,44≤scale (k i)) (fit:∀i,n i+widthCap (scale (k i))≤k i):
    ∀d:Nat,∃C:Nat,∀i,d*(deck7 (ha i) (fit i)).e.bits≤k i+C:=by
  intro d
  refine ⟨d^2,?_⟩
  intro i
  let v:=(deck7 (ha i) (fit i)).e
  by_cases e:d≤v.bits
  · apply le_trans (Nat.mul_le_mul_right v.bits e)
    have l:v.bits≤v.H*v.H:=mul_le_mul_left _ (show v.p≤v.H by
      have a:=Nat.lt_two_pow_self (n:=v.p-1);unfold EdgeFrame.H;omega)
    apply le_trans (Nat.mul_le_mul l l)
    apply le_trans _ (le_trans (span (ha i)).1 (Nat.le_add_right ..))
    change 2^(2*scale (k i)+7)*2^(2*scale (k i)+7)*(2^(2*scale (k i)+7)*2^(2*scale (k i)+7))≤_
    rw [←Nat.pow_add,←Nat.pow_add]
    exact pow_le_pow_right (by decide) (by have:=ha i;omega)
  rw [Nat.pow_two]
  exact le_trans (mul_le_mul_left d (by omega:v.bits≤d)) (Nat.le_add_left ..)

def charged (d:Deck) (p t r z:Nat):Nat:=
  8385*p*2^d.v.k + 18*(Slab.rows d.v.k d.e.tags*t) +
    48*(Slab.rows d.v.k d.rows*r) + 1120*(Slab.rows d.v.k d.aux*z)

theorem rowsBound {k n x U:Nat} (h:n≤k) (b:U≤2^n*x):Slab.rows k n*U≤2^k*x:=by
  apply le_trans (mul_le_mul_left _ b)
  unfold Slab.rows
  rw [←Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel h]
  exact Nat.le_refl _
end

section
open Nat (le_trans mul_le_mul_left mul_le_mul_right)

def rate128 (n:Nat):Nat:=(len n)^128

def rate46 (n:Nat):Nat:=(grade n)^46

theorem contract46 {x y:Nat} (h:11*grade x ≤ 9*grade y):
    10100*rate46 x≤rate46 y:=by
  have w:=Nat.pow_le_pow_left h 46
  rw [Nat.mul_pow,Nat.mul_pow] at w
  have c:9^46*10100≤11^46:=by decide
  apply Nat.le_of_mul_le_mul_left _ (by decide:0<9^46)
  rw [←Nat.mul_assoc]
  exact le_trans (mul_le_mul_right _ c) w

theorem entry46 {u n:Nat} (ha:44≤scale u) (fit:n+widthCap (scale u)≤u):
    let d:=deck7 ha fit
    let fits (s:Nat):=s<u ∧ 10100*rate46 s≤rate46 u
    fits d.e.tags ∧ fits d.rows ∧ fits d.aux ∧ fits (widthCap (scale u)):=by
  intro d fits
  have cap:widthCap (scale u)<u:=Nat.lt_of_lt_of_le
    (Nat.pow_lt_pow_right (by decide:1<2) (by omega:27+9*scale u<11*scale u)) (span ha).1
  have w:d.e.tags+d.e.bits+d.rows+d.aux≤widthCap (scale u):=
    le_trans (Nat.le_of_eq d.total) (batch ha fit)
  have cut {s:Nat} (e:s≤widthCap (scale u)):fits s:=
    ⟨Nat.lt_of_le_of_lt e cap,contract46 (shorter ha (span ha).1 e)⟩
  exact ⟨cut (by omega),cut (by omega),cut (by omega),cut (le_refl _)⟩
end
end Pro8.CounterSupport.Batch

namespace Pro9.B10.Q64.Fixed.Direct3



theorem status_density {p:Nat} (large:7≤p) :
    let A:=2^p
    let H:=2^(p-1)
    A^H ≤ 6*H*(A-2)^(H-1) := by
  intro A H
  let n:=2^(p-6)
  have big:128≤A:=Nat.pow_le_pow_right (by decide:0<2) large
  have hn:A=n*64:=by
    change 2^p=2^(p-6)*2^6
    rw [←Nat.pow_add,Nat.sub_add_cancel (by omega)]
  have hm:H=n*32:=by
    change 2^(p-1)=2^(p-6)*2^5
    rw [←Nat.pow_add,show p-6+5=p-1 by omega]
  have t:=Tight.binomial (A-2) 2 n
  rw [Nat.sub_add_cancel (by omega),←Nat.mul_assoc n] at t
  have w:61*(A-2)+63*(n*2)≤63*(A-2):=by omega
  have q:=Nat.mul_le_mul_right (A^n) w
  rw [Nat.add_mul, Nat.mul_assoc 61, Nat.mul_assoc 63, Nat.mul_assoc 63] at q
  have m:61*A^n≤63*(A-2)^n:=by
    apply Nat.le_of_mul_le_mul_left _ (show 0<A-2 by omega)
    rw [Nat.mul_left_comm (A-2), Nat.mul_left_comm (A-2) 63]
    omega
  have a:=Nat.pow_le_pow_left m 32
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul A n,←Nat.pow_mul (A-2) n,←hm] at a
  apply Nat.le_trans (m:=3*(A-2)^H)
  · apply Nat.le_of_mul_le_mul_left _ (show 0<61^32 by decide)
    rw [←Nat.mul_assoc (61^32)]
    exact Nat.le_trans a (Nat.mul_le_mul_right _ (by decide))
  rw [show (A-2)^H=(A-2)*(A-2)^(H-1) by
    rw [←Nat.pow_succ',Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)], ←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)
end Pro9.B10.Q64.Fixed.Direct3

section
open OAI.PowerSaving RAM
namespace Pro8.CounterSupport.Batch.EdgeFrame
open GrayMask

variable (v:EdgeFrame)
private theorem laneStep (out:Bool) (x i n:Nat) (hi:i<v.A) :
    Bill.total (v.entry out (x*v.A+i)) (n+1) =
    (if i = bit out then 1 else 0) + Bill.total (v.entry out x) n := by
  have low:v.status (x*v.A+i) 0=i:=by
    simp [status,offset,Nat.mod_eq_of_lt hi]
  have rest (j:Nat):v.status (x*v.A+i) (1+j)=v.status x j:=by
    unfold status offset
    rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, ←Nat.div_div_eq_div_mul]
    change (x*v.A+i)/v.A/2^(j*v.p)%v.A=_
    rw [Nat.add_comm (x*v.A),Nat.add_mul_div_right _ _ (show 0<v.A from Nat.two_pow_pos _),Nat.div_eq_of_lt hi,Nat.zero_add]
  have h:v.entry out (x*v.A+i) 0 = if i = bit out then 1 else 0:=by
    rw [entry,low];by_cases e:i=bit out <;> simp [e] <;> rfl
  rw [Nat.add_comm n 1, Bill.total,Ranges.cat,←h]
  simp only [Ranges.step,Ranges.first,Nat.zero_add]
  exact congrArg (_+·) (Bill.congr_total fun j _=>by rw [entry,rest];rfl)

private def statuses (n z x:Nat) : Nat :=
  if Bill.total (v.entry false x) n = z ∧ Bill.total (v.entry true x) n = 0 then 1 else 0
private theorem rowCount (n x z:Nat) :
    Bill.total (fun i=>v.statuses (n+1) z (x*v.A+i)) v.A =
    (if z=0 then 0 else v.statuses n (z-1) x) + v.statuses n z x*(v.A-2) := by
  let f (i:Nat):=v.statuses (n+1) z (x*v.A+i)
  have big:128≤v.A:=Nat.pow_le_pow_right (by decide:0<2) v.large
  have start:f 0=(if z=0 then 0 else v.statuses n (z-1) x):=by
    unfold f statuses
    rw [v.laneStep _ _ _ _ (by omega),v.laneStep _ _ _ _ (by omega)]
    change (if 1 + Bill.total (v.entry false x) n = z ∧ 0+Bill.total (v.entry true x) n = 0 then 1 else 0) = _
    by_cases e:z=0
    · simp [e]
    rw [ite_eq_right e]
    split <;> split <;> omega
  have stop:f 1=0:=by
    unfold f statuses
    rw [v.laneStep _ _ _ _ (by omega),v.laneStep _ _ _ _ (by omega)]
    simp [bit]
  have other (i:Nat) (l:i<v.A-2):f (2+i)=v.statuses n z x:=by
    unfold f statuses
    rw [v.laneStep _ _ _ _ (by omega),v.laneStep _ _ _ _ (by omega)]
    simp [bit,show 2+i≠1 by omega]
  have p:Bill.total (fun i=>f (2+i)) (v.A-2)=(v.A-2)*v.statuses n z x :=
    (Bill.congr_total other).trans (Bill.constant ..)
  change Bill.total f v.A=_
  rw [show v.A=2+(v.A-2) by omega, Bill.total,Ranges.cat]
  change 0+f 0+f 1+Bill.total (fun i=>f (2+i)) (v.A-2)=_
  rw [start,stop,p,Nat.zero_add,Nat.add_zero,Nat.mul_comm,Nat.add_sub_cancel_left]

private theorem count (n:Nat) :
    Bill.total (v.statuses n 0) (v.A^n)=(v.A-2)^n ∧
    Bill.total (v.statuses n 1) (v.A^n)=n*(v.A-2)^(n-1) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have group (z:Nat):Bill.total (v.statuses (n+1) z) (v.A^(n+1))=
        Bill.total (fun x=>if z=0 then 0 else v.statuses n (z-1) x) (v.A^n)
          + Bill.total (v.statuses n z) (v.A^n)*(v.A-2):=by
      rw [Nat.pow_succ v.A, ←Bill.total_mul,←Bill.add_total]
      refine Eq.trans (Ranges.blocks (e:=0) (m:=(·+·)) _ _ _) ?_
      exact Bill.congr_total fun i _=>v.rowCount n i z
    constructor
    · rw [group];simp [ih.1,Nat.pow_succ]
    rw [group,ih.2]
    simp only [show (1:Nat)≠0 by decide, ite_false, Nat.sub_self, ih.1, Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel, Nat.mul_assoc,←Nat.pow_succ, Nat.succ_mul (n+1)]
      exact Nat.add_comm ..

theorem statusCount :
    Rank.before (fun s=>decide (v.tally false s=1 ∧ v.tally true s=0)) (2^v.bits) =
      v.H*(v.A-2)^(v.H-1) := by
  rw [bits,Nat.mul_comm, Nat.pow_mul]
  refine Eq.trans ?_ (v.count v.H).2
  refine Bill.congr_total fun x _=>?_
  unfold statuses
  change (if decide (v.tally false x=1 ∧ v.tally true x=0) then 1 else 0) = if v.tally false x=1 ∧ v.tally true x=0 then 1 else 0
  by_cases h:v.tally false x=1 ∧ v.tally true x=0 <;> simp [h]

theorem statusCover :
    2^v.bits≤6*Rank.before (fun s=>decide (v.tally false s=1 ∧ v.tally true s=0)) (2^v.bits) := by
  rw [v.statusCount, bits,Nat.mul_comm v.H v.p, Nat.pow_mul, ←Nat.mul_assoc]
  exact Pro9.B10.Q64.Fixed.Direct3.status_density v.large
end Pro8.CounterSupport.Batch.EdgeFrame
end

section
open OAI.PowerSaving.RAM Ty Bench
namespace Pro8.CounterSupport.Batch.EdgeFrame
open GrayMask GrayBank Bare
set_option maxHeartbeats 900000




def active (v:EdgeFrame) (x:Nat):Bool:=decide (v.tally false x=1 ∧ v.tally true x=0)
def card (v:EdgeFrame):Nat:=Rank.before v.active (2^v.bits)


def anchor (v:EdgeFrame) (s:Nat):Nat:=Bill.total (fun i=>i*v.entry false s i) v.H%v.H
theorem anchor_lt (v:EdgeFrame) (s:Nat):v.anchor s<v.H:=Nat.mod_lt _ (two_pow_pos _)
def lim (v:EdgeFrame):Nat:=v.k+2^v.bits
theorem cardPos (v:EdgeFrame):0<v.card:=by
  have h:=v.statusCover
  change 2^v.bits≤6*v.card at h
  have:=two_pow_pos v.bits
  omega
noncomputable section
variable [σ:Venue] {mode:Bool} {ι:Type u} {b:Bench mode ι} {V:ι→EdgeFrame}
namespace Plan
variable {x j:ι→Nat} (g:Plan b V)
include g

theorem anchorM (hx:b.FreeWord x) :
    b.WordIn (fun i=>(V i).lim) (fun i=>(V i).anchor (x i)):=by
  let k i:=(V i).k
  let E:=FreeReads.scan b (fun i=>(V i).H)
  let G:=g.link E
  have j:=scanIndex g.hH
  have p:=G.tools.power (j.mul G.hp) (fun i=>(V i.i).off_le i.hj)
  have read:=((hx.transfer E).div p).residue G.hA
  have t:=sumWord (g.hH.grain k) ((Small.self k).mono (fun i=>(V i).count_le))
    (fun i r=>r*(V i).entry false (x i) r) ((j.mul (sameM read (.wc 0))).grain _)
  have y:=t.residue (g.hH.grain k)
  exact ⟨PolyCan.weaken y.dry (Small.self _) ((Small.self _).mono fun _=>Nat.le_add_right ..),y.small⟩

theorem keepM (hx:b.FreeWord x) :
    b.WordIn (fun i=>(V i).lim) (fun i=>bit ((V i).active (x i))):=by
  have f:=bothM (sameM (g.tallyM false hx) (.wc 1)) (sameM (g.tallyM true hx) (.wc 0))
  refine WordIn.congr ⟨PolyCan.weaken f.dry (Small.self _) ((Small.self _).mono fun _=>Nat.le_add_right ..),f.small⟩ ?_
  intro i; simp [active]
end Plan
end

def Thin {ι:Type u} (V:ι→EdgeFrame):Prop:=∀d:Nat,∃C:Nat,∀i,d*(V i).bits≤(V i).k+C

theorem twoBits (v:EdgeFrame): 2≤v.bits:=
  le_trans (show 2≤v.p by have:=v.large;omega) (Nat.le_mul_of_pos_left _ (two_pow_pos _))
end Pro8.CounterSupport.Batch.EdgeFrame
end
end
