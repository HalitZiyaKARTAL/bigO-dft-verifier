prelude
import Submission.TensorLanes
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
/- Grid transfer for arbitrary occupied multiplicities and active layers,
   as in §8 of the marked Walsh proposal. -/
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
/- The inverse transform uses the same child scripts. Reverse the
   frequency within each occupied lane in the final CRT lookup. -/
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
