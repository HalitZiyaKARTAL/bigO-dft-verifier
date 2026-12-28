prelude
import Submission.WeightedAdjacencyClosed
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

/- The last CRT axis was selected as a power of two. Run it directly
   with the same dyadic engine used for coefficient convolutions. -/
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
