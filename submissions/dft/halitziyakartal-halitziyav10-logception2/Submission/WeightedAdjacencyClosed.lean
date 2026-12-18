prelude
import Submission.GroupPrefix
import Submission.JointRate
namespace Pro9.B10.Sparse.Dyad
open OAI.PowerSaving RAM RAM.SumRing Bench Venue Ty Spectral ReelKit ReelKit.FourierReel ReelKit.Reel
open Nat (lt_of_lt_of_le le_of_lt mul_le_mul_left mul_le_mul_right pow_le_pow_right le_refl two_pow_pos)
noncomputable section
universe u
variable [F:Venue]
def P (d:Nat):=2^(d+4)
omit F in
theorem faceP (d:Nat):P d=Wd d+Wd d:=by rw [P,width_pow,Nat.pow_succ,Nat.mul_two]
def plane (d:Nat)(u:F.K)(x:Tape F.K):Nat→Tape F.K
 |0=>x
 |s+1=>Tape.tab (P d) (reach (FourierReel.sweep (d+4)) (ink (d+4) u) (fun j=>x.look j 0) (s+1))
theorem plane_read {d i:Nat}(hi:i<P d)(u:F.K)(x:Tape F.K)(s:Nat):
    (plane d u x s).look i 0=reach (FourierReel.sweep (d+4)) (ink (d+4) u) (fun j=>x.look j 0) s i:=by
  cases s
  · rfl
  rw [plane,Tape.look_tab,ite_eq_left hi]
theorem plane_row {d i s:Nat}(hi:i<P d)(hs:s<d+4)(u:F.K)(x:Tape F.K):
    let p:=Wd d
    let w:=2^(d+4-(s+1))
    let j:=i%p
    let a:=j/w*(w+w)+j%w
    let X k:=(plane d u x s).look k 0
    let y:=u^(w*(j/w))*X (a+w)
    reach (FourierReel.sweep (d+4)) (ink (d+4) u) (fun j=>x.look j 0) (s+1) i=
      if i<p then X a+y else X a-y:=by
  rw [width_pow]
  intro p w j a X y
  have h:i<p+p:=by rw [faceP,width_pow] at hi;exact hi
  have q:j<p:=Nat.mod_lt _ (two_pow_pos _)
  have t:=sound_sweep (d:=d+4) (le_refl _) hs
  have step (k:Nat)(hk:k<p+p):
      reach (FourierReel.sweep (d+4)) (ink (d+4) u) (fun j=>x.look j 0) s ((FourierReel.sweep (d+4) s).ix k)=X (route p w k):=by
    rw [←plane_read (d:=d) (t.bdix k (show k<P d by rw [faceP,width_pow];exact hk))]
    change X (if k<p+p then route p w k else k)=_
    rw [ite_eq_left hk]
  rw [Reel.reach]
  let Y k:=reach (FourierReel.sweep (d+4)) (ink (d+4) u) (fun j=>x.look j 0) s ((FourierReel.sweep (d+4) s).ix k)
  have g:=gate_read (le_refl p) false true (fun _=>(1:F.K)) (fun z=>(u^w)^(z/w)) Y q
  have h1:Y j=X a:=by unfold Y;rw [step j (by omega),route,ite_eq_left q,ite_eq_left q,Nat.add_zero]
  have h2:Y (p+j)=X (a+w):=by
    unfold Y;rw [step (p+j) (by omega),route,ite_eq_right (by omega),Nat.add_sub_cancel_left,ite_eq_right (by omega)]
  simp only [rail,mix,Bool.not_false,Bool.false_eq_true,↓reduceIte,q,one_mul,h1,h2] at g
  rw [←powStride] at g
  by_cases f:i<p
  · rw [ite_eq_left f,←(show j=i from Nat.mod_eq_of_lt f)];exact g.1
  rw [ite_eq_right f]
  have v:p+j=i:=by unfold j;rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega
  rw [←v];exact g.2
abbrev clockTy:=Ty.p w (Ty.p (Ty.a w) (Ty.a sc))
def clock (d:Nat)(u:F.K):Cell clockTy:=(d+4,Tape.tab (d+4) (2^·),Tape.tab (P d) (u^·))
variable {m:Bool}{ι:Type u}{b:Bench m ι}{d r n:ι→Nat}{z:ι→F.K}{x:ι→Tape F.K}{cl:Paint}
theorem heat (c:b.Now clockTy fun i=>clock (d i) (z i))(v:Small b.size (fun i=>P (d i)))
    (A:b.Now (vec cl) x):
    b.Moves (fun i=>charge (d i)) (vec cl) fun i=>plane (d i) (z i) (x i) (d i+4):=by
  let D i:=d i+4
  let X i:=plane (d i) (z i) (x i)
  have t:b.FreeWord D:=⟨c.fst.toPoly _,v.mono fun _=>le_of_lt Nat.lt_two_pow_self⟩
  have l:b.FreeWord (fun i=>P (d i)):=⟨(c.snd.snd.len v).toPoly _,v⟩
  refine Can.weaken (repeatM (t:=vec cl) (u:=fun i _=>P (d i)) t X A ?_) ?_
  · let G:=FreeReads.climbs b D (t:=vec cl) X
    refine arrayNow (l.transfer G) _ ?_
    let E:=FreeReads.scan (b.climbs D (vec cl) X) (fun j=>P (d j.i))
    let B:=E.next G
    let I:=scanIndex (l.transfer G)
    let J:=(climbIndex (t:=vec cl) t X).transfer E
    let W:=(t.transfer B).sub (J.add (.wc 1))
    have S:=c.transfer B
    have Y:=(tokenNow (t:=vec cl) b D X).transfer E
    have pw:=Can.pick _ S.snd.fst W.toMoves (fun j=>by change D j.i.i-(j.i.j+1)<D j.i.i;have:=j.i.hj;omega)
    have hp:(b.climbs D (vec cl) X).FreeWord (fun i=>Wd (d i.i)):=
      (((l.transfer G).div (.wc 2)).congr fun i=>by rw [faceP];omega)
    let f:=I.residue (hp.transfer E)
    have R:((b.climbs D (vec cl) X).scan fun j=>P (d j.i)).FreeWord (fun j=>2^(D j.i.i-(j.i.j+1))):=
      ⟨pw.toPoly _,(l.transfer B).small.mono fun _=>pow_le_pow_right (by decide) (Nat.sub_le _ _)⟩
    let K:=f.div R
    let a:=(K.mul (R.add R)).add (f.residue R)
    have m:=Y.look a.toMoves
    have n:=(Can.pick _ S.snd.snd (R.mul K).toMoves (fun j=>lt_of_lt_of_le
      (Nat.lt_of_le_of_lt (Nat.mul_div_le _ _) (Nat.lt_of_le_of_lt (Nat.mod_le _ _) j.hj)) (le_refl _))).mul
      (Y.look (a.add R).toMoves)
    refine (((I.cmp (hp.transfer E)).toMoves.branch (m.sub n) (m.add n))).congr fun j=>?_
    have h:=plane_row j.hj j.i.hj (z j.i.i) (x j.i.i)
    rw [h]
    by_cases u:j.j<Wd (d j.i.i) <;> simp only [u,↓reduceIte,Nat.one_ne_zero] <;> rfl
  refine ⟨36,fun i=>?_⟩
  dsimp only
  rw [Bill.constant]
  have z:d i<2^d i:=Nat.lt_two_pow_self
  rw [Nat.mul_comm (D i),faceP]
  simp only [charge,Wd,D,Nat.add_mul,Nat.mul_assoc,Nat.mul_add]
  omega
open Pro8.ListCode64
abbrev rotor (d:Nat)(u:F.K)(x:Tape F.K):=plane d u x (d+4)
theorem launch {cl:Paint}(c:b.Now clockTy fun i=>clock (d i) (z i))(v:Small b.size (fun i=>P (d i)))
    (A:b.Moves (fun i=>charge (d i)) (vec cl) x):
    b.Moves (fun i=>charge (d i)) (vec cl) fun i=>rotor (d i) (z i) (x i):=by
  exact hold A fun e g=>heat (c.transfer e) (v.trans e.covers) g
theorem turn {d i:Nat}{u:F.K}(r:PrimRoot u (P d))(x:Tape F.K)(h:i<P d):
    (rotor d u x).look i 0=freq (P d) u (fun j=>x.look j 0) i:=
  (plane_read h u x _).trans (fft_correct r _ h)
abbrev cellTy:=Ty.p clockTy (Ty.p (Ty.a sc) sc)
def strip (d:Nat)(H:Line):=Tape.tab (P d) fun j=>H (P d-1-j)
def serum (d:Nat)(u:F.K)(H:Line):Cell cellTy:=(clock d u,rotor d u (strip d H),(Nat.cast (P d):F.K)⁻¹)
variable [Venue.Char0] {H X:ι→Line}
theorem serum_paid (a:b.PolyWord d)(v:Small b.size (fun i=>P (d i)))(u:b.Computes sc z)(h:b.LineComputes H):
    b.Computes cellTy fun i=>serum (d i) (z i) (H i):=by
  have l:=a.add (.wc 4)
  have p:=l.pow2 v
  have g:b.Computes clockTy fun i=>clock (d i) (z i):=by
    refine l.dry.pair ((tab (t:=Ty.w) l (fun _ j=>2^j) ?_).pair (polyTable l v u))
    exact ((scanIndex l).pow2 ((v.reindex During.i).mono fun i=>pow_le_pow_right (by decide) (le_of_lt i.hj))).dry
  have j:b.Computes (Ty.a sc) fun i=>strip (d i) (H i):=
    tab p _ (h _ _ _ _ (.scan ..) (((draw (.scan ..) p).sub (.wc 1)).sub (scanIndex p)))
  have fee:Small b.size (fun i=>charge (d i)):=by
    have w:=v.mono (G:=fun i=>Wd (d i)) fun _=>by rw [faceP];omega
    exact w.add ((v.mono fun i=>pow_le_pow_right (by decide) (Nat.le_add_right (d i) 4)).mul a.small)
  refine g.pair (Can.pair ?_ ?_)
  · let B:Bench m ι:=⟨b.size,Ty.p clockTy (Ty.a sc),fun i=>(clock (d i) (z i),strip (d i) (H i))⟩
    exact (g.pair j).pipe (PolyCan.of_can (heat (b:=B) (cl:=.scalar) .first v .second) fee)
  exact (Computes.cast p).inv fun _=>cast_nz.2 (Nat.ne_of_gt (two_pow_pos _))
def mixTape (d:Nat)(x y:Tape F.K):=Tape.tab (P d) fun j=>x.look j 0*y.look j 0
theorem unpack {d i n:Nat}{u:F.K}(r:PrimRoot u (P d))(h x:Line)(hi:i<Wd d)(hn:n≤Wd d):
    let V:=rotor d u
    (Nat.cast (P d):F.K)⁻¹*(V (mixTape d (V (strip d h)) (V (Tape.tab n x)))).look (i+1) 0=
      hankel h n x i:=by
  have a:i+1<P d:=by rw [faceP];omega
  have b:n≤P d:=by rw [faceP];omega
  intro V
  rw [turn r _ a,←freq_inverse_flip r _ _ a,freq_congr (y:=fun j=>freq (P d) u (fun k=>(strip d h).look k 0) j*
    freq (P d) u (fun k=>(Tape.tab n x).look k 0) j) (fun j hj=>by
      rw [mixTape,Tape.look_tab,ite_eq_left hj,turn r _ hj,turn r _ hj]),cyc_formula r _ _ (negFiberIndex_lt a),
    cyclic,hankel,←range_pad _ _ b]
  refine S_congr fun j hj=>?_
  rw [Tape.look_tab]
  split
  next e=>
    have w:P d=Wd d+Wd d:=faceP d
    rw [strip,Tape.look_tab,negFiberIndex,ite_eq_right (show i+1≠0 by omega),predAt,ite_eq_left (show j≤P d-(i+1) by omega),ite_eq_left (by omega),
      show P d-1-(P d-(i+1)-j)=i+j by omega]
  rw [mul_zero]
theorem sample {n r:ι→Nat}
    (U:b.Now cellTy fun i=>serum (d i) (z i) (H i))(v:Small b.size (fun i=>P (d i)))
    (prim:∀i,PrimRoot (z i) (P (d i)))(hr:b.FreeWord r)(lim:∀i,r i≤Wd (d i))(inb:∀i,n i≤Wd (d i))
    (hp:b.Moves (fun i=>charge (d i)) (vec cl) (fun i=>Tape.tab (n i) (X i))):
    b.Moves (fun i=>charge (d i)) (vec cl) (fun i=>Tape.tab (r i) (hankel (H i) (n i) (X i))):=by
  have Y:=launch U.fst v hp
  let A i:=rotor (d i) (z i)
  have Z:b.Moves (fun i=>charge (d i)) (vec cl)
      (fun i=>mixTape (d i) (A i (strip (d i) (H i))) (A i (Tape.tab (n i) (X i)))):=by
    refine hold Y fun {q} g x=>?_
    have w:q.FreeWord (fun i=>P (d i)):=⟨(((U.transfer g).fst.snd.snd).len (v.trans g.covers)).toPoly _,v.trans g.covers⟩
    refine Can.weaken (arrayNow (t:=Ty.c cl) w _ ?_) ⟨2,fun i=>by dsimp;rw [faceP];have:=width_le_charge (d i);omega⟩
    let B:=FreeReads.scan q (fun i=>P (d i))
    exact (((U.transfer (B.next g)).snd.fst).look (scanIndex w).toMoves).mul ((x.transfer B).look (scanIndex w).toMoves)
  refine hold (launch U.fst v Z) fun {q} g y=>?_
  let B:=FreeReads.scan q r
  have p:=hr.transfer g
  refine Can.mono (arrayNow (t:=Ty.c cl) p _ ?_) fun i=>(lim i).via (width_le_charge _)
  exact (((U.transfer (B.next g)).snd.snd).mul ((y.transfer B).look ((scanIndex p).add (.wc 1)).toMoves)).congr fun i=>
    unpack (prim i.i) _ _ (lt_of_lt_of_le i.hj (lim i.i)) (inb i.i)
end
end Pro9.B10.Sparse.Dyad
namespace Pro9.B10.Sparse
open OAI.PowerSaving RAM Bench Venue Ty Spectral
open Nat (lt_of_lt_of_le le_of_lt mul_le_mul_left mul_le_mul_right pow_le_pow_right)
noncomputable section
universe u
variable [F:Venue]
def height (t:Nat):= t.log2-2
omit F in
theorem aperture (t:Nat)(p:0<t):
    t≤Wd (height t) ∧ Wd (height t)≤8*t ∧ charge (height t)≤t*(8+height t):=by
  have e:2^height t≤t:=(pow_le_pow_right (by decide) (Nat.sub_le _ _)).via (Nat.log2_self_le (Nat.ne_of_gt p))
  have f:Wd (height t)≤8*t:=mul_le_mul_left _ e
  refine ⟨?_,f,?_⟩
  · rw [width_pow]
    exact le_of_lt (lt_of_lt_of_le Nat.lt_log2_self (pow_le_pow_right (by decide) (by unfold height;omega)))
  rw [Nat.mul_add,Nat.mul_comm t 8]
  exact Nat.add_le_add f (mul_le_mul_right _ e)
def lag (t:Nat)(h:Line)(j:Nat):=h ((2*t-1-j)%t)
theorem lag_eq {t i:Nat}(hi:i<t)(h x:Line):
    hankel (lag t h) t x (t-1-i)=cyclic t h x i:=by
  refine S_congr fun j hj=>?_
  rw [lag,show 2*t-1-(t-1-i+j)=i+t-j by omega,predAt]
  split
  next e=>rw [show i+t-j=i-j+t by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  next e=>rw [Nat.mod_eq_of_lt (by omega)]
variable {m:Bool}{ι:Type u}{b:Bench m ι}{t L:ι→Nat}{h x:ι→Line}{cl:Paint}
variable [Quarter] [PhaseLaw]
abbrev wheel (t:Nat):=knot (Dyad.P (height t))
abbrev filterBook (t:Nat)(h:Line):=Dyad.serum (height t) (wheel t) (lag t h)
omit F [Quarter] [PhaseLaw] in
theorem smallWheel {n:ι→Nat} (p:∀i,0<t i)(k:Small n t):Small n (fun i=>Dyad.P (height (t i))):=
  ((Small.const _ 16).mul k).mono fun i=>by rw [Dyad.faceP];have:=(aperture _ (p i)).2.1;omega
theorem filter_paid [Venue.Char0] (p:∀i,0<t i)(k:b.WordIn L t)(s:Small L t)(z:b.Now sc fun i=>wheel (t i))
    (g:b.PolyMoves L (a sc) fun i=>Tape.tab (t i) (h i)):
    b.PolyMoves L Dyad.cellTy (fun i=>filterBook (t i) (h i)):=by
  let C:Bench m ι:=⟨t,Ty.p w (Ty.p sc (a sc)),fun i=>(t i,wheel (t i),Tape.tab (t i) (h i))⟩
  have y:C.PolyWord t:=⟨Can.first,.self _⟩
  have d:=(y.logarithm y.small).sub (.wc 2)
  have r:C.LineComputes fun i=>lag (t i) (h i):=by
    intro μ c f j e z
    have a:=draw e y
    have l:=((((WordIn.wc 2).mul a).sub (.wc 1)).sub z).residue a
    have w:C.Computes (Ty.a sc) (fun i=>Tape.tab (t i) (h i)):=Can.second.snd
    exact Can.pick (t:=sc) (n:=fun i=>t (f i)) (fun i=>h (f i)) (pull e w) l.dry fun i=>Nat.mod_lt _ (p _)
  exact (k.dry.pair ((z.toPoly _).pair g)).pipe (PolyCan.weaken (Dyad.serum_paid d (smallWheel p y.small) Can.second.fst r) k.small s)
theorem cyclic_paid [Venue.Char0] (p:∀i,0<t i)(k:b.FreeWord t)
    (a:b.Now Dyad.cellTy fun i=>filterBook (t i) (h i))
    (g:b.Moves (fun i=>charge (height (t i))) (vec cl) (fun i=>Tape.tab (t i) (x i))):
    b.Moves (fun i=>charge (height (t i))) (vec cl)
      (fun i=>Tape.tab (t i) (hankel (lag (t i) (h i)) (t i) (x i))):=by
  have l i:=(aperture _ (p i)).1
  exact Dyad.sample a (smallWheel p k.small) (fun _=>knot_primitive _ (Nat.two_pow_pos _)) k l l g
end
end Pro9.B10.Sparse

namespace OAI.PowerSaving.AxisTensor.PowBlock
open RAM DigitArith
variable {n r a b:Nat} {f g:Nat→PowBlock}
def single (i:Nat):PowBlock:=⟨i,0,0,1,fun _=>i⟩
theorem one (h:0<n):PowBlockCover n 0 single:=
  ⟨h,by simp only [single,Bill.constant,Nat.mul_one],fun _ p=>p,fun _ _=>Nat.one_pos,
   fun _ _=>Nat.le_refl _,fun _ _ _=>rfl,fun _ p _ _=>p⟩
def enlarge (n:Nat) (f:Nat→PowBlock) (i:Nat):=if i<n then f i else single i
theorem PowBlockCover.enlarge (h:PowBlockCover n a f)(w:n≤r):
    PowBlockCover r a (enlarge n f):=by
  refine ⟨h.volume.via w,?_,?_,?_,?_,?_,?_⟩
  · let F i:=(PowBlock.enlarge n f i).load
    change Bill.total F r=r
    rw [←Nat.add_sub_of_le w]
    refine Eq.trans (Ranges.cat (e:=0) (m:=(·+·)) _ _ _) ?_
    change Bill.total F n+Bill.total (fun j=>F (n+j)) (r-n)=_
    rw [Bill.congr_total (a:=F) (b:=fun i=>(f i).load) (fun i hi=>by simp only [F,PowBlock.enlarge,ite_eq_left hi]),
      h.total,Bill.congr_total (b:=fun _=>1) (fun i _=>by simp [F,PowBlock.enlarge,single,Nat.not_lt.mpr (Nat.le_add_right n i)]),Bill.constant,Nat.mul_one]
  · intro i hi;unfold PowBlock.enlarge;split
    next e=>exact Nat.lt_of_lt_of_le (h.leader _ e) w
    exact hi
  · intro i hi
    by_cases e:i<n
    · simpa only [PowBlock.enlarge,ite_eq_left e,ite_eq_left (h.leader i e)] using h.place i e
    simp [PowBlock.enlarge,e,single]
  · intro i hi;unfold PowBlock.enlarge;split
    next e=>exact h.tall _ e
    exact Nat.zero_le _
  · intro i hi;unfold PowBlock.enlarge;split
    next e=>exact h.size _ e
    exact fun _=>rfl
  · intro i hi;unfold PowBlock.enlarge;split
    next e=>exact fun j hj=>Nat.lt_of_lt_of_le (h.read _ e j hj) w
    exact fun _ _=>hi
def fuse (s u:PowBlock)(r v:Nat):PowBlock:=
  ⟨s.start*r+u.start,s.seat*v+u.seat,s.height+u.height,s.load*u.load,
   fun k=>s.row (k/u.load)*r+u.row (k%u.load)⟩
def tensor (r:Nat)(f g:Nat→PowBlock)(i:Nat):PowBlock:=
  (f (i/r)).fuse (g (i%r)) r (g (g (i%r)).start).load
theorem PowBlockCover.tensor (h:PowBlockCover n a f)(p:PowBlockCover r b g):
    PowBlockCover (n*r) (a+b) (tensor r f g):=by
  have e:0<r:=Nat.lt_of_lt_of_le (Nat.two_pow_pos _) p.volume
  have H {i}:i<n*r→i/r<n:=(Nat.div_lt_iff_lt_mul e).mpr
  have L i:=Nat.mod_lt i e
  refine ⟨by rw [Nat.pow_add];exact Nat.mul_le_mul h.volume p.volume,?_,?_,?_,?_,?_,?_⟩
  · refine Eq.trans (Ranges.blocks (e:=0) (m:=(·+·)) _ _ _) ?_
    refine Eq.trans (Bill.congr_total (b:=fun i=>(f i).load*r) ?_) ?_
    · intro i _
      refine Eq.trans (Bill.congr_total (b:=fun j=>(f i).load*(g j).load) ?_) ?_
      · intro j hj;simp only [PowBlock.tensor,div_join hj,mod_join hj,fuse]
      exact (Ranges.push ((f i).load*·) (Nat.mul_zero _) (Nat.mul_add _) _ _).symm.trans
        (congrArg ((f i).load*·) p.total)
    rw [Bill.total_mul,h.total]
  · exact fun i hi=>lt_join (h.leader _ (H hi)) (p.leader _ (L i))
  · intro i hi
    simp only [PowBlock.tensor,fuse,div_join (p.leader _ (L i)),mod_join (p.leader _ (L i))]
    exact lt_join (h.place _ (H hi)) (p.place _ (L i))
  · exact fun i hi=>Nat.add_le_add (h.tall _ (H hi)) (p.tall _ (L i))
  · intro i hi u
    simp only [PowBlock.tensor,fuse] at u ⊢
    rw [Nat.pow_add,h.size _ (H hi) (fun z=>u (by rw [z,Nat.zero_mul])),
      p.size _ (L i) (fun z=>u (by rw [z,Nat.mul_zero]))]
  · intro i hi k hk
    have u:=Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hk:
      0<(f (i/r)).load*(g (i%r)).load)
    exact lt_join (h.read _ (H hi) _ ((Nat.div_lt_iff_lt_mul u).mpr hk)) (p.read _ (L i) _ (Nat.mod_lt _ u))
end OAI.PowerSaving.AxisTensor.PowBlock
namespace OAI.PowerSaving.AxisTensor
open RAM RAM.SumRing Venue PowBlock DigitArith
noncomputable section
variable [F:Venue]
theorem crossRipple (a b i j:Nat){u v:Nat}(h:u<2^b)(p:v<2^b):
    blockRippleMat (a+b) (i*2^b+u) (j*2^b+v)=blockRippleMat a i j*blockRippleMat b u v:=by
  unfold blockRippleMat
  rw [Nat.add_comm a,Pro8.Slab.chi_div,div_join h,div_join p,←Pro8.Slab.chi_trunc,
    mod_join h,Pro8.Shear.chi_swap,←Pro8.Slab.chi_trunc,mod_join p,Pro8.Shear.chi_swap b v,mul_comm]
def act (f:Nat→PowBlock)(x:Line)(i:Nat):=sample (f i) (f (f i).start) x
theorem act_single (x:Line)(i:Nat):act single x i=x i:=by
  simp only [act,single,sample,blockRipple,idxApply,blockRippleMat,Pro8.Shear.chi,unit,Nat.pow_zero,next,Venue.start,one_mul,plus_zero]
theorem act_tensor {n r a b:Nat}{f g:Nat→PowBlock}(h:PowBlockCover n a f)(p:PowBlockCover r b g)
    {i j:Nat}(hi:i<n)(hj:j<r)(x y z:Line)(e:∀u<n,∀v<r,x (u*r+v)=y u*z v):
    act (tensor r f g) x (i*r+j)=act f y i*act g z j:=by
  have l:=h.leader _ hi
  have k:=p.leader _ hj
  have s:=h.place _ hi
  have t:=p.place _ hj
  have m:=h.size _ l (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) s))
  have d:=p.size _ k (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) t))
  rw [d] at t
  simp only [act,sample,blockRipple,idxApply,tensor,div_join hj,mod_join hj,fuse,div_join k,mod_join k,d]
  rw [Nat.pow_add,blocks,S_mul]
  refine S_congr fun u hu=>?_
  rw [S_lmul]
  refine S_congr fun v hv=>?_
  rw [crossRipple _ _ _ _ t hv,div_join hv,mod_join hv,e _ (h.read _ l _ (m.symm ▸ hu)) _ (p.read _ k _ (d.symm ▸ hv))]
  ac_rfl
end
end OAI.PowerSaving.AxisTensor
namespace OAI.PowerSaving.AxisTensor
open RAM RAM.SumRing Venue PowBlock DigitArith Spectral
noncomputable section
variable [F:Venue]
structure Phase where
  src:Nat→Nat
  dye:Nat→Line
  rows:Nat→PowBlock
namespace Phase
variable {n r t a b:Nat}{p q:Phase}{z:F.K}
def val (t:Nat)(z:F.K)(x:Line):=freq t z x 1
def unit (s:F.K)(j:Nat):=if j=0 then s else 0
theorem value (lt:0<t)(z s:F.K):val t z (unit s)=s:=by
  refine Eq.trans (S_congr ?_) ((S_delta (fun _=>s) 0 t).trans (ite_eq_left lt))
  intro i _
  by_cases e:i=0 <;> simp [unit,e,pow_zero,one_mul,mul_zero]
structure Bound (n a:Nat)(p:Phase):Prop where
  index : ∀i<n,p.src i<n
  cover : PowBlockCover n a p.rows
def raw (p:Phase)(t:Nat)(x:Nat→Line)(i j:Nat):=
  act p.rows (fun u=>cyclic t (p.dye u) (x (p.src u)) j) i
def touch (p:Phase)(t:Nat)(z:F.K)(x:Line):=
  act p.rows (fun u=>val t z (p.dye u)*x (p.src u))
theorem at_root (hz:z^t=1)(p:Phase)(x:Nat→Line)(i:Nat):
    val t z (p.raw t x i)=p.touch t z (fun j=>val t z (x j)) i:=by
  simp only [touch,act,sample,blockRipple,idxApply,val,←freq_cyclic hz]
  simp only [freq,raw,act,sample,blockRipple,idxApply,S_lmul]
  rw [S_comm]
  exact S_congr fun _ _=>S_congr fun _ _=>mul_left_comm ..
theorem read {i:Nat}(u:Bound n a p)(hi:i<n){k:Nat}(hk:k<2^(p.rows (p.rows i).start).height):
    (p.rows (p.rows i).start).row k<n:=by
  have h:=u.cover.leader i hi
  exact u.cover.read _ h k (by rw [u.cover.size _ h (Nat.ne_of_gt (Nat.lt_of_le_of_lt
     (Nat.zero_le _) (u.cover.place i hi)))];exact hk)
theorem congr {i:Nat}(u:Bound n a p)(hi:i<n){x y:Line}(e:∀j<n,x j=y j):
    p.touch t z x i=p.touch t z y i:=
  S_congr fun _ h=>by dsimp only;rw [e _ (u.index _ (read u hi h))]
def idle : Phase:=⟨id,fun _=>unit 1,single⟩
theorem hold (lt:0<t)(z:F.K)(x:Line)(i:Nat):idle.touch t z x i=x i:=by
  simp only [touch,idle,act_single,value lt,id_eq,one_mul]
def cross (t r:Nat)(p q:Phase):Phase:=
  ⟨fun i=>p.src (i/r)*r+q.src (i%r),fun i=>cyclic t (p.dye (i/r)) (q.dye (i%r)),tensor r p.rows q.rows⟩
theorem Bound.cross (h:Bound n a p)(k:Bound r b q)(t:Nat):
    Bound (n*r) (a+b) (cross t r p q):=by
  have e:=Nat.lt_of_lt_of_le (Nat.two_pow_pos _) k.cover.volume
  exact ⟨fun _ hi=>lt_join (h.index _ ((Nat.div_lt_iff_lt_mul e).mpr hi)) (k.index _ (Nat.mod_lt _ e)),
    h.cover.tensor k.cover⟩
theorem product (hz:z^t=1)(h:Bound n a p)(k:Bound r b q)
    {i j:Nat}(hi:i<n)(hj:j<r)(x y w:Line)(e:∀u<n,∀v<r,x (u*r+v)=y u*w v):
    (cross t r p q).touch t z x (i*r+j)=p.touch t z y i*q.touch t z w j:=by
  apply act_tensor h.cover k.cover hi hj
  intro u hu v hv
  simp only [cross,div_join hv,mod_join hv,e _ (h.index _ hu) _ (k.index _ hv),val,freq_cyclic hz]
  ac_rfl
def loom (t:Nat)(r:Axes)(p:Nat→Phase):Nat→Phase
  | 0=>idle
  | j+1=>cross t (r j) (loom t r p j) (p j)
theorem bounded (s:Axes)(x:Nat→Phase){l m:Nat}(t:Nat)(h:∀j<l,Bound (s j) m (x j)):
    Bound (extent s l) (l*m) (loom t s x l):=by
  induction l with
  | zero=>rw [Nat.zero_mul];exact ⟨fun _ e=>e,one Nat.one_pos⟩
  | succ l ih=>rw [Nat.succ_mul];exact (ih fun i e=>h _ (Nat.lt_succ_of_lt e)).cross (h _ (Nat.lt_succ_self _)) t
theorem column (lt:0<t)(hz:z^t=1){s:Axes}{x:Nat→Phase}{l m:Nat}(h:Splits s l)(g:∀j<l,Bound (s j) m (x j))
    (X:Nat→IdxMat){i:Nat}(hi:i<extent s l)(k:Nat):
    (loom t s x l).touch t z (fun j=>axisKron s X l j k) i=
      axisKron s (fun j a c=>(x j).touch t z (fun b=>X j b c) a) l i k:=by
  induction l generalizing i k with
  | zero=>simp only [loom,hold lt,axisKron]
  | succ l ih=>
    have a:=fun j e=>g j (Nat.lt_succ_of_lt (b:=l) e)
    simp only [loom,axisKron]
    rw [←ih (h.cut l.le_succ) a (h.div_lt hi)]
    have w:i=i/s l*s l+i%s l:=by rw [Nat.mul_comm];exact (Nat.div_add_mod ..).symm
    refine Eq.trans (congrArg ((loom t s x (l+1)).touch t z (fun j=>axisKron s X (l+1) j k)) w) ?_
    apply product hz (bounded _ _ _ a) (g _ (Nat.lt_succ_self _)) (h.div_lt hi) (h.mod_lt _)
    intro u _ v hv
    simp only [axisKron,div_join hv,mod_join hv]
theorem linear (p:Phase)(t:Nat)(z:F.K)(A:IdxMat)(v:Line)(i n:Nat):
    p.touch t z (idxApply n A v) i=
      S (fun k=>p.touch t z (fun j=>A j k) i*v k) n:=by
  simp only [touch,act,sample,blockRipple,idxApply,S_lmul,S_mul,mul_assoc]
  rw [S_comm]
theorem step (lt:0<t)(hz:z^t=1){s:Axes}{x:Nat→Phase}{l m:Nat}(h:Splits s l)(g:∀j<l,Bound (s j) m (x j))
    (X:Nat→IdxMat)(v:Line){i:Nat}(hi:i<extent s l):
    (loom t s x l).touch t z (idxApply (extent s l) (axisKron s X l) v) i=
    idxApply (extent s l) (axisKron s (fun j a c=>(x j).touch t z (fun b=>X j b c) a) l) v i:=by
  rw [linear]
  exact S_congr fun k _=>congrArg (·*v k) (column lt hz h g X hi k)
end Phase
end
end OAI.PowerSaving.AxisTensor
namespace OAI.PowerSaving.AxisTensor
open RAM RAM.SumRing Venue PowBlock DigitArith Spectral
noncomputable section
variable [F:Venue]
open Phase
structure Festival where
  beats:Nat
  atBeat:Nat→Phase
namespace Festival
variable {n r t a b:Nat}{p q:Festival}{z:F.K}
def sound (n a:Nat)(p:Festival):Prop:=∀j<p.beats,(p.atBeat j).Bound n a
def reach (p:Festival)(t:Nat)(z:F.K)(x:Line):Nat→Line
  |0=>x
  |d+1=>(p.atBeat d).touch t z (p.reach t z x d)
def go (p:Festival)(t:Nat)(z:F.K)(x:Line):=p.reach t z x p.beats
def tick (p:Phase):Festival:=⟨1,fun _=>p⟩
def stack (a b:Festival):Festival:=
  ⟨a.beats+b.beats,fun i=>if i<a.beats then a.atBeat i else b.atBeat (i-a.beats)⟩
theorem sound.stack (h:sound n a p)(g:sound n a q):sound n a (p.stack q):=by
  intro i hi
  simp only [Festival.stack] at hi ⊢
  split
  next e=>exact h _ e
  exact g _ (by omega)
theorem go_stack (a b:Festival)(t:Nat)(z:F.K)(x:Line):
    (a.stack b).go t z x=b.go t z (a.go t z x):=by
  have h:∀d≤a.beats,(a.stack b).reach t z x d=a.reach t z x d:=by
    intro d e
    induction d with
    | zero=>rfl
    | succ d ih=>rw [reach,reach,ih (Nat.le_of_succ_le e)];simp only [stack,ite_eq_left (show d<a.beats from e)]
  have g:∀d,(a.stack b).reach t z x (a.beats+d)=b.reach t z (a.go t z x) d:=by
    intro d
    induction d with
    | zero=>exact h _ (Nat.le_refl _)
    | succ d ih=>rw [Nat.add_succ,reach,reach,ih];simp [stack,Nat.not_lt.mpr (Nat.le_add_right a.beats d)]
  exact g b.beats
def weave (t:Nat)(s:Axes)(l d:Nat)(p:Nat→Festival):Festival:=
  ⟨d,fun u=>loom t s (fun j=>(p j).atBeat u) l⟩
def sync (s:Axes)(l d a:Nat)(p:Nat→Festival):Prop:=
  ∀j<l,sound (s j) a (p j) ∧ (p j).beats=d
theorem sync.atStep {s:Axes}{l d a:Nat}{p:Nat→Festival}(g:sync s l d a p){k:Nat}(h:k<d):
    ∀j<l,Bound (s j) a ((p j).atBeat k):=
  fun j hj=>(g j hj).1 k (by rw [(g j hj).2];exact h)
theorem sync.cover {s:Axes}{l d a:Nat}{p:Nat→Festival}(g:sync s l d a p)(t:Nat):
    sound (extent s l) (l*a) (weave t s l d p):=
  fun _ h=>bounded _ _ t (g.atStep h)
def sheet (p:Nat→Festival)(t:Nat)(z:F.K)(d j:Nat):IdxMat:=
  fun a c=>(p j).reach t z (fun b=>idxOne b c) d a
theorem columns (lt:0<t)(hz:z^t=1){s:Axes}{p:Nat→Festival}{l d k a:Nat}(h:Splits s l)(g:sync s l d a p)
    (hk:k≤d)(x:Line){i:Nat}(hi:i<extent s l):
    (weave t s l d p).reach t z x k i=idxApply (extent s l) (axisKron s (sheet p t z k) l) x i:=by
  induction k generalizing i with
  | zero=>
    refine Eq.trans (idxApply_idxOne x hi).symm ?_
    exact S_congr fun j hj=>congrArg (·*x j) (axisKron_idxOne h i hi j hj).symm
  | succ k ih=>
    rw [reach]
    exact (Phase.congr (g.cover t k hk) hi (fun _ e=>ih (Nat.le_of_succ_le hk) e)).trans
      (Phase.step lt hz h (g.atStep hk) _ _ hi)
def smear (p:Phase)(t:Nat)(x:Nat→Line)(e i:Nat):=
  cyclic t (p.dye i) (fun j=>x (e/t*t+j) (p.src i)) (e%t)
def play (p:Festival)(t:Nat)(x:Nat→Line):Nat→Nat→Line
  |0=>x
  |d+1=>fun e=>act (p.atBeat d).rows (smear (p.atBeat d) t (p.play t x d) e)
def atLane (t:Nat)(z:F.K)(x:Nat→Line)(q i:Nat):=val t z (fun j=>x (q*t+j) i)
theorem project (hz:z^t=1)(p:Festival)(x:Nat→Line)(q d:Nat):
    atLane t z (p.play t x d) q=p.reach t z (atLane t z x q) d:=by
  induction d with
  | zero=>rfl
  | succ d ih=>
    rw [reach,←ih]
    funext i
    refine Eq.trans ?_ (at_root hz (p.atBeat d) (fun u j=>p.play t x d (q*t+j) u) i)
    refine S_congr fun j hj=>?_
    simp only [play,smear,raw,act,sample,blockRipple,idxApply,div_join hj,mod_join hj]
end Festival
end
end OAI.PowerSaving.AxisTensor
namespace OAI.PowerSaving.RAM.Bench
open AxisTensor PowBlock Festival Ty DigitArith Pro9.B10.Sparse
open Nat (le_refl lt_of_lt_of_le le_of_lt le_add_right le_add_left mod_lt)
noncomputable section
universe u
section
variable [F:Venue] {m:Bool} {ι κ:Type u} {b:Bench m ι} {q:Bench m κ} {f:κ→ι}
  {cl:Paint} {n t P d l:ι→Nat} {p:ι→Phase} {x:ι→Nat→Line} {r:ι→Nat→Nat}
def Access (b:Bench m ι)(cl:Paint)(e n:ι→Nat)(x:ι→Nat→Line):Prop:=
  ∀{κ:Type u}{q:Bench m κ}{f:κ→ι}{u v:κ→Nat},q.FreeReads b f→q.FreeWord u→q.FreeWord v→
    (∀i,u i<e (f i))→(∀i,v i<n (f i))→q.Now (c cl) (fun i=>x (f i) (u i) (v i))
theorem Access.transfer {e:ι→Nat}(h:b.Access cl e n x)(r:q.FreeReads b f):
    q.Access cl (fun i=>e (f i)) (fun i=>n (f i)) (fun i=>x (f i)):=
  fun g=>h (g.next r)
abbrev columnTy:=Ty.p (Ty.p w (Ty.a sc)) blockCellTy
def header (t:Nat)(p:Phase)(j:Nat):Cell columnTy:=
  ((p.src j,Tape.tab t (p.dye j)),blockCell (p.rows j))
abbrev matrixTy:=Ty.p (Ty.p w Dyad.cellTy) blockCellTy
def liveCell [Quarter] [PhaseLaw] (t:Nat)(p:Phase)(i:Nat):Cell matrixTy:=
  ((p.src i,filterBook t (p.dye i)),blockCell (p.rows i))
def song (p:Phase)(n t:Nat)(x:Nat→Line)(i:Nat):Line:=
  hankel (lag t (p.dye (i%n))) t (fun j=>x (i/n*t+j) (p.src (i%n)))
theorem samples [Quarter] [PhaseLaw] [Venue.Char0] (ok:∀i,(p i).Bound (n i) (l i))
    (k:b.FreeWord t)(pos:∀i,0<t i)(w:b.FreeWord n)(u:b.FreeWord P)
    (ready:b.Now (a matrixTy) fun i=>Tape.tab (n i) (liveCell (t i) (p i)))
    (rd:b.Access cl (fun i=>P i*t i) n x):
    b.Moves (fun i=>P i*n i*(1+charge (height (t i)))) (a (vec cl))
      (fun i=>Tape.tab (P i*n i) fun j=>Tape.tab (t i) (song (p i) (n i) (t i) (x i) j)):=by
  let M i:=P i*n i
  have plus i:=Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (ok i).cover.volume
  let E:=FreeReads.scan b M
  have v:=scanIndex (u.mul w)
  have a:=(ready.transfer E).pick (n:=fun j=>n j.i) _ (v.residue (w.transfer E)).toMoves (fun _=>mod_lt _ (plus _))
  have row:(b.scan M).FreeWord (fun j=>(p j.i).src (j.j%n j.i)):=
    ⟨a.fst.fst.toPoly _,(w.transfer E).small.mono fun j=>le_of_lt ((ok _).index _ (mod_lt _ (plus _)))⟩
  have f:=k.transfer E
  refine Can.mono (arrayM (t:=vec cl) (u:=fun i _=>charge (height (t i))) (u.mul w) _ ?_) ?_
  · refine cyclic_paid (b:=b.scan M) (cl:=cl) (h:=fun j:During M=>(p j.i).dye (j.j%n j.i))
      (x:=fun (j:During M) c=>x j.i (j.j/n j.i*t j.i+c) ((p j.i).src (j.j%n j.i)))
      (fun _=>pos _) f a.fst.snd ?_
    refine Can.mono (arrayNow f _ ?_) fun i=>((aperture _ (pos _)).1.via (width_le_charge _))
    let R:=FreeReads.scan (b.scan M) (fun i=>t i.i)
    exact rd (R.next E) (((v.div (w.transfer E)).mul f).transfer R |>.add (scanIndex f))
      (row.transfer R) (fun j=>lt_join ((Nat.div_lt_iff_lt_mul (plus _)).mpr j.i.hj) j.hj)
      (fun _=>(ok _).index _ (mod_lt _ (plus _)))
  intro i
  rw [Bill.constant,Nat.mul_add,Nat.mul_one]
  exact le_refl _
def showRows (cl:Paint)(p:Phase)(n t:Nat)(x:Nat→Line)(e:Nat):Cell (FrameTy cl):=
  ((if e=0 then Tape.tab n fun j=>((p.rows j).start,(p.rows j).seat) else (a (Ty.p w w)).pad),
   Tape.tab n (headRun blockRipple p.rows (smear p t x e) (a (c cl)).pad))
theorem physical (ok:∀i,(p i).Bound (n i) (l i))

    (k:b.FreeWord t)(w:b.FreeWord n)(u:b.FreeWord P)
    (data:((b.scan (fun i=>P i*t i)).scan fun j=>n j.i).Now (Ty.p blockCellTy (c cl))
      fun j=>(blockCell ((p j.i.i).rows j.j),smear (p j.i.i) (t j.i.i) (x j.i.i) j.i.j j.j))
    (e:b.RateTableEngine r):
    b.Moves (fun i=>P i*t i*(1+blockFee (r i) (n i) (p i).rows)) (a (FrameTy cl))
      (fun i=>Tape.tab (P i*t i) (showRows cl (p i) (n i) (t i) (x i))):=by
  let D i:=P i*t i
  let E:=FreeReads.scan b D
  refine Can.mono (arrayM (t:=FrameTy cl) (u:=fun i _=>blockFee (r i) (n i) (p i).rows) (u.mul k) _ ?_) ?_
  · have addr:=arrayNow (t:=Ty.p Ty.w Ty.w) (w.transfer E)
      (fun i j=>(((p i.i).rows j).start,((p i.i).rows j).seat)) data.fst.fst
    refine (Can.branch (scanIndex (u.mul k)).toMoves.anyCost
      (addr.mono fun i=>blockFee_ge (e.1 i.i) (ok i.i).cover)
      (padNow (b.scan D) _).anyCost).pair ?_
    refine coverRows (b:=b.scan D) (s:=c cl) (t:=c cl) (f:=fun i:During D=>(p i.i).rows)
      (x:=fun i:During D=>smear (p i.i) (t i.i) (x i.i) i.j) (fun _=>blockRipple) (e.transfer E).1 ?_
      (w.transfer E) (fun i=>(ok i.i).cover) data.fst data.snd
    · intro κ q g access k width y hpow len exp source
      exact e.2 (access.next E) (cl:=cl) (k:=k) (l:=k) (y:=y) hpow (fun _=>le_refl _) len exp source
  intro i
  rw [Bill.constant,Nat.mul_add,Nat.mul_one]
  exact le_refl _
end
section
variable [F:Venue] {m:Bool} {ι κ:Type u} {b:Bench m ι} {q:Bench m κ} {f:κ→ι}
  {cl:Paint} {n t P d l N:ι→Nat} {p:ι→Phase} {x:ι→Nat→Line} {r:ι→Nat→Nat}

variable {plain:Bool}
def phasePrice (plain:Bool)(n t P:Nat)(p:Phase)(r:Nat→Nat):=
  let H:=P*t*(1+blockFee r n p.rows)
  if plain then H else P*n*(1+charge (height t))+H
theorem phasePrice_le {n t P l:Nat}{p:Phase}{r:Nat→Nat}(u:0<t)(h:p.Bound n l)
    (mono:∀⦃i j⦄,i≤j→r i≤r j):
    phasePrice plain n t P p r≤P*t*n*(10+height t+r l):=by
  have a:=Nat.mul_le_mul_left (P*n) ((aperture _ u).2.2)
  have v:=Nat.le_mul_of_pos_right (P*n) u
  have w:=Nat.le_mul_of_pos_right (P*t) (lt_of_lt_of_le (Nat.two_pow_pos _) h.cover.volume)
  have g:=Nat.mul_le_mul_left (P*t) (blockFee_le mono h.cover)
  rw [←Nat.mul_assoc,Nat.mul_right_comm P n t,Nat.mul_add,Nat.mul_comm _ 8] at a
  rw [Nat.mul_right_comm] at v
  rw [←Nat.mul_assoc] at g
  dsimp only [phasePrice]
  refine Nat.le_trans (?_ : _≤P*n*(1+charge (height t))+P*t*(1+blockFee r n p.rows)) ?_
  · split;exact le_add_left ..;exact le_refl _
  rw [Nat.mul_add (P*n),Nat.mul_add (P*t),Nat.mul_one,Nat.mul_one,
    Nat.mul_add (P*t*n),Nat.mul_add (P*t*n),Nat.mul_comm _ 10]
  omega


def Forms [Quarter] [PhaseLaw] (b:Bench m ι)(plain:Bool)(N n t:ι→Nat)(p:ι→Phase):Prop:=
  (b.Moves N (a columnTy) fun i=>Tape.tab (n i) (header (t i) (p i))) ∧
  (plain=false→b.Moves N (a matrixTy) fun i=>Tape.tab (n i) (liveCell (t i) (p i)))
theorem beat [Quarter] [PhaseLaw] [Venue.Char0] (ok:∀i,(p i).Bound (n i) (l i))
    (k:b.FreeWord t)(pos:∀i,0<t i)(w:b.FreeWord n)(u:b.FreeWord P)
    (ready:b.Forms plain N n t p)(low:plain=true→∀i,t i=1)
    (rd:b.Access cl (fun i=>P i*t i) n x)(e:b.RateTableEngine r):
    b.Moves (fun i=>N i+phasePrice plain (n i) (t i) (P i) (p i) (r i)) (a (FrameTy cl))
      (fun i=>Tape.tab (P i*t i) (showRows cl (p i) (n i) (t i) (x i))):=by

  let D i:=P i*t i
  cases plain
  case true=>
    let X i:=Tape.tab (n i) (header (t i) (p i))
    let B:=b.extend (a columnTy) X
    let A:=FreeReads.extend b (t:=a columnTy) X
    refine Can.save ready.1 (physical (x:=x) ok (k.transfer A) (w.transfer A) (u.transfer A) ?_ (e.transfer A))
    let E:=FreeReads.scan B D
    let R:=FreeReads.scan (B.scan D) (fun j=>n j.i)
    let G:=R.next E
    have z:=(scanIndex ((u.mul k).transfer A)).transfer R
    have j:=scanIndex (w.transfer (E.next A))
    have m:=((newestMoves b (t:=a columnTy) (W:=fun _=>0) X).transfer G).pick _ j.toMoves (fun i=>i.hj)
    let src (i:During (fun j:During D=>n j.i)):=(p i.i.i).src i.j
    have bd (i:During (fun j:During D=>n j.i)):src i<n i.i.i:=(ok _).index _ i.hj
    have a:=rd (G.next A) z (v:=src) ⟨m.fst.fst.toPoly _,
      (w.transfer (G.next A)).small.mono fun i=>le_of_lt (bd i)⟩ (fun i=>i.i.hj) bd
    have y:=Can.pick (t:=sc) (n:=fun i:During (fun j:During D=>n j.i)=>t i.i.i)
      (k:=fun _=>0) _ m.fst.snd (Can.wc 0) (fun i=>pos _)
    refine m.snd.pair ((y.mul a).congr fun i=>?_)
    simp only [smear,low rfl,Spectral.cyclic,Spectral.predAt,Nat.div_one,Nat.mod_one,Nat.mul_one,
      Nat.add_zero,Venue.next,Venue.start,SumRing.plus_zero,Nat.zero_le,ite_true,Nat.sub_zero]
    rfl
  let Y i:=Tape.tab (n i) (liveCell (t i) (p i))
  let A:=FreeReads.extend b (t:=a matrixTy) Y
  have c:=newestMoves b (t:=a matrixTy) (W:=fun _=>0) Y
  refine Can.save (ready.2 rfl) (Can.save (samples ok (k.transfer A) pos (w.transfer A) (u.transfer A) c (rd.transfer A)) ?_)
  let Z i:=Tape.tab (P i*n i) fun j=>Tape.tab (t i) (song (p i) (n i) (t i) (x i) j)
  let B:=b.extend (a matrixTy) Y

  let H:=FreeReads.extend B (t:=a (vec cl)) Z
  let U:=H.next A
  let J:=B.extend (a (vec cl)) Z
  refine physical (x:=x) ok (k.transfer U) (w.transfer U) (u.transfer U) ?_ (e.transfer U)
  have s:=newestMoves B (t:=a (vec cl)) (W:=fun _=>0) Z
  let E:=FreeReads.scan J D
  let R:=FreeReads.scan (J.scan D) (fun j=>n j.i)
  let G:=R.next E
  have z:=(scanIndex ((u.mul k).transfer U)).transfer R
  have a:=scanIndex (w.transfer (E.next U))
  have h:=w.transfer (G.next U)
  have y:=k.transfer (G.next U)
  have j:=((z.div y).mul h).add a
  have v:=(y.sub (.wc 1)).sub (z.residue y)
  have m:=(c.transfer (G.next H)).pick _ a.toMoves (fun i=>i.hj)
  have hit:=fun i:During (fun d:During D=>n d.i)=>mod_lt i.i.j (pos i.i.i)
  have tape:=(s.transfer G).pick _ j.toMoves
    (fun i=>lt_join ((Nat.div_lt_iff_lt_mul (pos _)).mpr i.i.hj) i.hj)
  refine m.snd.pair ?_
  refine (Can.pick _ tape v.toMoves (fun i=>by simp only [id_eq];have:=hit i;omega)).congr fun i=>?_
  simp only [song,id_eq,div_join i.hj,mod_join i.hj,smear,lag_eq (hit i)]

abbrev Rooms (cl:Paint):=a (FrameTy cl)
def stage (cl:Paint)(n E t:Nat)(p:Festival)(x:Nat→Line):Nat→Cell (Rooms cl)
  | 0=>(Rooms cl).pad
  | j+1=>Tape.tab E (showRows cl (p.atBeat j) n t (p.play t x j))
variable {pV:ι→Festival} {E:ι→Nat}
theorem stage_read (ok:∀i,sound (n i) (l i) (pV i))
    (k:b.FreeWord d)(le:∀i,d i≤(pV i).beats)
    (rd:b.Access cl E n x)
    (done:b.Now (Rooms cl) fun i=>stage cl (n i) (E i) (t i) (pV i) (x i) (d i)):
    b.Access cl E n (fun i=>(pV i).play (t i) (x i) (d i)):=by
  intro κ q f u v g a y ha hy
  have table:=(done.transfer g).look a.toMoves
  have tag:=((done.transfer g).look (Can.wc 0)).fst.look y.toMoves
  exact ((k.transfer g).toMoves.branch (rd g a y ha hy)
    ((table.snd.look tag.fst).look tag.snd)).congr fun i=>by
    dsimp only
    generalize z:d (f i)=j
    cases j with
    |zero=>rfl
    |succ j=>
      have h:j<(pV (f i)).beats:=Nat.le_trans (Nat.le_of_eq z.symm) (le _)
      have zE:0<E (f i):=Nat.zero_lt_of_lt (ha i)
      simp only [stage,Tape.look_tab,ite_eq_left zE,ite_eq_left (ha i),showRows,ite_eq_left (hy i),Nat.succ_ne_zero,↓reduceIte]
      exact seat_read (s:=c cl) (t:=c cl) blockRipple _ (ok _ _ h).cover (hy i)
def programFee (plain:Bool)(N n t P:Nat)(r:Nat→Nat)(p:Festival):=
  p.beats+Bill.total (fun j=>N+phasePrice plain n t P (p.atBeat j) r) p.beats
theorem programFee_le {N n t P l:Nat}{p:Festival}{r:Nat→Nat}(u:0<t)(h:sound n l p)
    (mono:∀⦃i j⦄,i≤j→r i≤r j):
    programFee plain N n t P r p≤p.beats+p.beats*(N+P*t*n*(10+height t+r l)):=by
  rw [←Bill.constant]
  exact Nat.add_le_add_left (Bill.total_le fun j hj=>Nat.add_le_add_left (phasePrice_le (plain:=plain) u (h j hj) mono) _) _
theorem direct [Quarter] [PhaseLaw] [Venue.Char0] (ok:∀i,sound (n i) (l i) (pV i))
    (k:b.FreeWord t)(pos:∀i,0<t i)(w:b.FreeWord n)(u:b.FreeWord P)(d:b.FreeWord fun i=>(pV i).beats)

    (ready:(b.scan fun i=>(pV i).beats).Forms plain (fun j=>N j.i) (fun j=>n j.i) (fun j=>t j.i)
      (fun j=>(pV j.i).atBeat j.j))(low:plain=true→∀i,t i=1)
    (rd:b.Access cl (fun i=>P i*t i) n x)(e:b.RateTableEngine r):
    b.Moves (fun i=>programFee plain (N i) (n i) (t i) (P i) (r i) (pV i)) (Rooms cl)
      (fun i=>stage cl (n i) (P i*t i) (t i) (pV i) (x i) (pV i).beats):=by
  let D i:=(pV i).beats
  let S i:=stage cl (n i) (P i*t i) (t i) (pV i) (x i)
  let A:=FreeReads.climbs b D (t:=Rooms cl) S
  have j:=climbIndex (t:=Rooms cl) d S
  let q:=b.climbs D (Rooms cl) S
  have g:q.FreeReads (b.scan D) id:=⟨Can.first.pair Can.second.fst,Small.self _⟩
  have h:q.Access cl (fun i=>P i.i*t i.i) (fun i=>n i.i) (fun i=>(pV i.i).play (t i.i) (x i.i) i.j):=
    stage_read (t:=fun i:During D=>t i.i) (fun i:During D=>ok i.i) j (fun i=>le_of_lt i.hj)
      (rd.transfer A) (tokenNow (t:=Rooms cl) b D S)
  refine repeatM (u:=fun i j=>N i+phasePrice plain (n i) (t i) (P i) ((pV i).atBeat j) (r i))
    d S (b.padNow (Rooms cl)) ?_
  exact beat (plain:=plain) (fun i:During D=>ok i.i i.j i.hj) (k.transfer A) (fun i=>pos i.i)
    (w.transfer A) (u.transfer A) ⟨ready.1.transfer g,fun e=>(ready.2 e).transfer g⟩ (fun j i=>low j i.i) h (e.transfer A)
end
end
end OAI.PowerSaving.RAM.Bench
namespace OAI.PowerSaving.RAM.Bench
open AxisTensor PowBlock Festival Ty DigitArith Spectral Pro9.B10.Sparse
noncomputable section
universe u
section
open Nat (le_refl lt_of_lt_of_le le_of_lt le_add_right le_add_left mod_lt)
variable [F:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {n t L:ι→Nat}
theorem wrapM {x y:ι→Line} (k:b.WordIn L t)(s:Small L t)
    (f:b.PolyMoves L (a sc) fun i=>Tape.tab (t i) (x i))
    (g:b.PolyMoves L (a sc) fun i=>Tape.tab (t i) (y i)):
    b.PolyMoves L (a sc) (fun i=>Tape.tab (t i) (cyclic (t i) (x i) (y i))):=by
  refine tabPoly k s _ ?_
  let E:=FreeReads.scan b t
  let D:=FreeReads.scan (b.scan t) (fun i=>t i.i)
  let G:=D.next E
  have j:=(scanIndex k).transfer D
  have v:=scanIndex (k.transfer E)
  have idx:=((j.add (k.transfer G)).sub v).residue (k.transfer G)
  have u:=(f.transfer G).pick _ idx.dry fun i=>mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.hj)
  have z:=(g.transfer G).pick _ v.dry fun i=>i.hj
  refine Pro8.Bare.sumScalar (k.transfer E) (s.reindex During.i)
    (fun i j=>x i.i (predAt (t i.i) i.j j)*y i.i j) ((u.mul z).congr ?_)
  intro i
  have l:=i.i.hj
  have h:=i.hj
  rw [predAt]
  split
  next e=>rw [show i.i.j+t i.i.i-i.j=i.i.j-i.j+t i.i.i by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  next e=>rw [Nat.mod_eq_of_lt (by omega)]
theorem fields {X:ι→Nat}{f:ι→Nat→PowBlock}
    (h:∀i,PowBlockCover (n i) (L i) (f i))(j:∀i,X i<n i)(cap:Small b.size n)
    (data:b.Now blockCellTy fun i=>blockCell (f i (X i))):
    b.FreeWord (fun i=>(f i (X i)).start) ∧ b.FreeWord (fun i=>(f i (X i)).seat) ∧
    b.FreeWord (fun i=>(f i (X i)).height) ∧ b.FreeWord (fun i=>(f i (X i)).load):=by
  have v:=cap.mono (G:=fun i=>(f i (X i)).load) fun i=>(h _).width (j i)
  exact ⟨⟨data.fst.fst.toPoly _,cap.mono fun i=>le_of_lt ((h i).leader _ (j i))⟩,
    ⟨data.fst.snd.toPoly _,cap.mono fun i=>(le_of_lt ((h i).place _ (j i))).via ((h i).width ((h i).leader _ (j i)))⟩,
    ⟨data.snd.fst.toPoly _,cap.mono fun i=>((h i).tall _ (j i)).via ((le_of_lt Nat.lt_two_pow_self).via (h i).volume)⟩,
    ⟨(data.snd.snd.len v).toPoly _,v⟩⟩
theorem mergeCells {X Y D r:ι→Nat}{f g:ι→Nat→PowBlock}
    (h:∀i,PowBlockCover (n i) (L i) (f i))(j:∀i,X i<n i)(cap:Small b.size n)
    (data:b.Now blockCellTy fun i=>blockCell (f i (X i)))
    (u:∀i,PowBlockCover (r i) (D i) (g i))(v:∀i,Y i<r i)(w:b.FreeWord r)
    (leaf:b.Now blockCellTy fun i=>blockCell (g i (Y i)))
    (lead:b.Now blockCellTy fun i=>blockCell (g i (g i (Y i)).start)):
    let z i:=(f i (X i)).fuse (g i (Y i)) (r i) (g i (g i (Y i)).start).load
    b.Moves (fun i=>(z i).load) blockCellTy fun i=>blockCell (z i):=by
  intro z
  obtain ⟨a,c,d,e⟩:=fields h j cap data
  obtain ⟨A,C,H,U⟩:=fields u v w.small leaf
  have B:=(fields u (fun i=>(u i).leader _ (v i)) w.small lead).2.2.2
  have m:b.FreeWord (fun i=>(z i).load):=e.mul U
  refine (((a.mul w).add A).toMoves.anyCost.pair ((c.mul B).add C).toMoves.anyCost).pair
    ((d.add H).toMoves.anyCost.pair (arrayNow (t:=Ty.w) m (fun i=>(z i).row) ?_))
  let R:=FreeReads.scan b (fun i=>(z i).load)
  have a:=scanIndex m
  have s:=U.transfer R
  have p (i:During (fun i=>(z i).load)):0<(g i.i (Y i.i)).load:=
    Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) i.hj:0<(f i.i (X i.i)).load*(g i.i (Y i.i)).load)
  have x i:=(Nat.div_lt_iff_lt_mul (p i)).mpr (show i.j<(f i.i (X i.i)).load*(g i.i (Y i.i)).load from i.hj)
  have y i:=mod_lt i.j (p i)
  have f':=(Moves.transfer data.snd.snd R).pick _ (a.div s).toMoves x
  have g':=(Moves.transfer leaf.snd.snd R).pick _ (a.residue s).toMoves y
  have P:=(cap.reindex During.i).mono fun i=>le_of_lt ((h i.i).read _ (j i.i) _ (x i))
  have Q:=(w.small.reindex During.i).mono fun i=>le_of_lt ((u i.i).read _ (v i.i) _ (y i))
  exact (f'.wmul (w.transfer R).toMoves (P.mul (w.transfer R).small)).wadd g' ((P.mul (w.transfer R).small).add Q)
end
section
open AxisCtx AxisStep
open Nat (le_refl lt_of_lt_of_le le_of_lt le_add_right le_add_left mod_lt)
variable [F:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {n t d N l a:ι→Nat}
  {r:ι→Axes} {p:ι→Phase} {q:ι→Nat→Phase}
def Margin (N n t:ι→Nat):Prop:=∀j:Nat,Dom N (fun i=>n i*(t i+2)^j)
omit F in
theorem Margin.span (h:Margin N n t):Dom N n:=by simpa only [Nat.pow_zero,Nat.mul_one] using h 0
omit F in
theorem Margin.array (h:Margin N n t)(j:Nat):
    Dom N (fun i=>n i+Bill.total (fun _=>(t i+2)^j) (n i)):=by
  simpa only [Bill.constant] using h.span.add (h j)
theorem bookAll [Quarter] [PhaseLaw] [Venue.Char0] (u:b.FreeWord n)(k:b.FreeWord t)(pos:∀i,0<t i)(room:Margin N n t)
    (z:b.Now sc fun i=>wheel (t i))
    (g:b.Now (Ty.a columnTy) fun i=>Tape.tab (n i) (header (t i) (p i))):
    b.Moves N (Ty.a matrixTy) fun i=>Tape.tab (n i) (liveCell (t i) (p i)):=by
  let E:=FreeReads.scan b n
  have s:=scanNow (t:=columnTy) (x:=fun i=>header (t i) (p i)) g
  obtain ⟨j,z⟩:=filter_paid (h:=fun v:During n=>(p v.i).dye v.j)
    (fun _=>pos _) ((k.transfer E).grain _) (Small.self _) (z.transfer E) (s.fst.snd.toPoly _)
  exact (arrayM (u:=fun i _=>(t i+2)^j) u _ ((s.fst.fst.anyCost.pair z).pair s.snd.anyCost)).weaken (room.array _)
def loomRows (t:Nat)(r:Axes)(q:Nat→Phase)(j:Nat):Nat→Cell columnTy:=
  header t (Phase.loom t r q j)
theorem fillCost (axis:b.AxisCtx l r)(ok:∀i j,j<l i→Phase.Bound (r i j) (a i) (q i j))
    (k:b.FreeWord t)
    (localData:(b.scan l).Now (Ty.a columnTy) fun d=>Tape.tab (r d.i d.j) (header (t d.i) (q d.i d.j)))
    (seed:b.Now columnTy fun i=>header (t i) Phase.idle 0): 
    ∃j:Nat,b.Moves (fun i=>extent (r i) (l i)+extent (r i) (l i)*(t i+2)^j) (Ty.a columnTy) fun i=>Tape.tab (extent (r i) (l i)) (loomRows (t i) (r i) (q i) (l i)):=by
  let S i:=loomRows (t i) (r i) (q i)
  let U i j v:=((Phase.loom (t i) (r i) (q i) (j+1)).rows v).load
  have H i j (h:j≤l i):=Phase.bounded (r i) (q i) (l:=j) (t i) (fun v e=>ok i v (lt_of_lt_of_le e h))
  let B:=stepBench b l r columnTy S
  let R:=stepBench_reads b l r columnTy S
  let E:=R.next (FreeReads.scan b l)
  have T:=axis.part.transfer R
  have leaf:=axis.low (s:=columnTy) (t:=columnTy) S (F:=fun i j=>header (t i) (q i j)) localData
  have old:=(axis.stepBench_words (s:=columnTy) S).2.2
  have chief:=(localData.transfer R).pick _ leaf.snd.fst.fst
    (fun d=>(ok _ _ d.i.hj).cover.leader _ (axis.lower d))
  let L (d:AxisStep l r):=Phase.loom (t d.i.i) (r d.i.i) (q d.i.i) d.i.j
  have f (d:AxisStep l r):=(H d.i.i _ (le_of_lt d.i.hj))
  have g (d:AxisStep l r):=ok _ _ d.i.hj
  have x:B.FreeWord fun i=>(L i).src (stepHigh i):=⟨old.fst.fst.toPoly _,
    (axis.extent_small.reindex During.i).mono fun i=>le_of_lt ((f i).index _ (axis.smaller i))⟩
  have y:B.FreeWord fun i=>(q i.i.i i.i.j).src (stepLow i):=⟨leaf.fst.fst.toPoly _,
    T.small.mono fun i=>le_of_lt ((g i).index _ (axis.lower i))⟩
  have costs:=mergeCells (b:=B) (X:=stepHigh) (Y:=stepLow) (fun i=>(f i).cover) axis.smaller
    (axis.extent_small.reindex During.i) old.snd (fun i=>(g i).cover) axis.lower T leaf.snd chief.snd
  have ht:=k.transfer E
  obtain ⟨j,c⟩:=wrapM (x:=fun i=>(L i).dye (stepHigh i)) (y:=fun i=>(q i.i.i i.i.j).dye (stepLow i))
    (ht.grain _) (Small.self _) (old.fst.snd.toPoly _) (leaf.fst.snd.toPoly _)
  refine ⟨j,axis.climbPaid 1 (s:=columnTy) (W:=fun i=>(t i+2)^j) (U:=U) S seed
    (fun i v e=>Nat.le_of_eq ((H i _ e).cover.total.trans (Nat.one_mul _).symm)) ?_⟩
  exact ((((x.mul T).add y).toMoves.anyCost.pair c).fork costs)
theorem fill (axis:b.AxisCtx l r)(ok:∀i j,j<l i→Phase.Bound (r i j) (a i) (q i j))
    (k:b.FreeWord t)
    (localData:(b.scan l).Now (Ty.a columnTy) fun d=>Tape.tab (r d.i d.j) (header (t d.i) (q d.i d.j)))
    (seed:b.Now columnTy fun i=>header (t i) Phase.idle 0)
    (room:Margin N (fun i=>extent (r i) (l i)) t):
    b.Moves N (Ty.a columnTy) fun i=>Tape.tab (extent (r i) (l i)) (loomRows (t i) (r i) (q i) (l i)):=by
  obtain ⟨j,c⟩:=fillCost axis ok k localData seed
  exact c.weaken (room.span.add (room j))
end
section
open AxisCtx
open Nat (le_refl lt_of_lt_of_le le_of_lt le_add_right le_add_left mod_lt)
variable [F:Venue] {m:Bool} {ι κ:Type u} {b:Bench m ι} {n t d N l a:ι→Nat}
  {r:ι→Axes} {p:ι→Nat→Festival} {q:ι→Nat→Phase} {P:ι→Nat} {cl:Paint} {x:ι→Nat→Line} {rt:ι→Nat→Nat}
theorem startHeader (k:b.FreeWord t):
    b.Moves t columnTy fun i=>header (t i) Phase.idle 0:=by
  have h:b.Moves t (Ty.a sc) (fun i=>Tape.tab (t i) (Phase.unit 1)):=
    arrayNow k _ (Can.branch Can.second Can.one Can.zero)
  have g:b.Now (Ty.a w) (fun _=>Tape.tab 1 (fun _=>0)):=
    (arrayNow (t:=w) (.wc 1) (fun _ _=>0) (Can.wc 0)).weaken (Dom.const _ _)
  exact ((Can.wc 0).pair h).pair (((Can.wc 0).pair (Can.wc 0)).pair ((Can.wc 0).pair g.anyCost))
theorem booked [Quarter] [PhaseLaw] [Venue.Char0] (axis:b.AxisCtx l r)(w:b.FreeWord fun i=>extent (r i) (l i))
    (ok:∀i j,j<l i→Phase.Bound (r i j) (a i) (q i j))
    (k:b.FreeWord t)(pos:∀i,0<t i)
    (localData:(b.scan l).Now (Ty.a columnTy) fun d=>Tape.tab (r d.i d.j) (header (t d.i) (q d.i d.j)))
    (room:Margin N (fun i=>extent (r i) (l i)) t){plain:Bool}(spin:plain=false→b.Now sc fun i=>wheel (t i)):
    b.Forms plain N (fun i=>extent (r i) (l i)) t (fun i=>Phase.loom (t i) (r i) (q i) (l i)):=by
  let Y i:=header (t i) Phase.idle 0
  let E:=FreeReads.extend b (t:=columnTy) Y
  have ht:Dom N t:=(room 1).trans (Dom.of_le fun i=>
    (le_add_right _ _).via (by rw [Nat.pow_one];exact Nat.le_mul_of_pos_left _ (axis.good i).extent_pos))
  have h:=fill (axis.transfer E) ok (k.transfer E) (localData.transfer (scanInstant E))
    (newestMoves b (t:=columnTy) Y) room
  have a:=Can.bind ((startHeader k).weaken ht) h
  let X i:=Tape.tab (extent (r i) (l i)) (loomRows (t i) (r i) (q i) (l i))
  let G:=FreeReads.extend b (t:=Ty.a columnTy) X
  exact ⟨a,fun e=>Can.bind a (bookAll (p:=fun i=>Phase.loom (t i) (r i) (q i) (l i)) (w.transfer G) (k.transfer G)
    pos room ((spin e).transfer G) (newestMoves b (t:=Ty.a columnTy) X))⟩
abbrev rollTy:=Ty.a (Ty.a columnTy)
def roll (t n:Nat)(p:Festival):Cell rollTy:=Tape.tab p.beats fun j=>Tape.tab n (header t (p.atBeat j))
structure Band (b:Bench m ι)(t l d a:ι→Nat)(r:ι→Axes)(p:ι→Nat→Festival):Prop where
  axis:b.AxisCtx l r
  length:b.FreeWord d
  side:b.FreeWord t
  pos:∀i,0<t i
  sound:∀i,sync (r i) (l i) (d i) (a i) (p i)
  stock:(b.scan l).Now rollTy fun j=>roll (t j.i) (r j.i j.j) (p j.i j.j)
theorem Band.transfer {c:Bench m κ} {f:κ→ι}(h:b.Band t l d a r p)(e:c.FreeReads b f):
    c.Band (t∘f) (l∘f) (d∘f) (a∘f) (r∘f) (p∘f):=
  ⟨h.axis.transfer e,h.length.transfer e,h.side.transfer e,fun _=>h.pos _,fun _=>h.sound _,
   h.stock.transfer (scanInstant e)⟩
theorem Band.program [Quarter] [PhaseLaw] [Venue.Char0](h:b.Band t l d a r p)
    (room:Margin N (fun i=>extent (r i) (l i)) t)(w:b.FreeWord fun i=>extent (r i) (l i))
    (u:b.FreeWord P)(rd:b.Access cl (fun i=>P i*t i) (fun i=>extent (r i) (l i)) x)
    (e:b.RateTableEngine rt){plain:Bool}(low:plain=true→∀i,t i=1)(spin:plain=false→b.Now sc fun i=>wheel (t i)):
    let Q i:=weave (t i) (r i) (l i) (d i) (p i)
    b.Moves (fun i=>programFee plain (N i) (extent (r i) (l i)) (t i) (P i) (rt i) (Q i)) (Rooms cl)
      (fun i=>stage cl (extent (r i) (l i)) (P i*t i) (t i) (Q i) (x i) (d i)):=by
  intro Q
  let E:=FreeReads.scan b d
  let R:=FreeReads.scan (b.scan d) (fun i=>l i.i)
  have hb:=h.transfer E
  refine direct (plain:=plain) (pV:=Q) (fun i=>(h.sound i).cover _) h.side h.pos w u h.length ?_ low rd e
  have g:(b.scan d).FreeWord (fun i=>extent (r i.i) (l i.i)):=w.transfer E
  refine booked (q:=fun i:During d=>fun j=>(p i.i j).atBeat i.j) hb.axis g
    (fun i=>(h.sound i.i).atStep i.hj) hb.side hb.pos ?_ ?_ (fun e=>(spin e).transfer E)
  · exact Can.pick (t:=Ty.a columnTy) (n:=fun i:During (fun i:During d=>l i.i)=>(p i.i.i i.j).beats)
      (fun i j=>Tape.tab (r i.i.i i.j) (header (t i.i.i) ((p i.i.i i.j).atBeat j)))
      hb.stock ((scanIndex h.length).transfer R).toMoves (fun i=>by rw [(h.sound _ _ i.hj).2];exact i.i.hj)
  intro j;obtain ⟨c,h⟩:=room j;exact ⟨c,fun _=>h _⟩
end
end
end OAI.PowerSaving.RAM.Bench

namespace OAI.PowerSaving.AxisTensor.Notch
open RAM DigitArith Modulus
open Nat (le_refl lt_of_lt_of_le le_of_lt le_add_right le_add_left mod_lt mul_pos
  two_pow_pos ne_of_gt lt_succ_self sub_add_cancel)
def reduced (r:Axes):Axes:=fun i=>r i-1
def count (r:Axes)(l:Nat):=extent (reduced r) l
def slot (q d k:Nat):=if k%2=0 then d%(q-1) else q-1
def tap (r:Axes):Nat→Nat→Nat→Nat
  |0,_,_=>0
  |l+1,d,k=>crtJoin (extent r l) (r l) (tap r l (d/(r l-1)) (k/2)) (slot (r l) d k)
structure Safe (r:Axes)(l:Nat):Prop where
  split:CoprimeAxes r l
  large:∀i<l,4≤r i
  prime:∀i<l,Supply.Bare (r i)
variable {r:Axes}{l d k:Nat}
theorem Safe.cut (h:Safe r (l+1)):Safe r l:=
  ⟨h.split.cut (Nat.le_succ _),fun _ e=>h.large _ (Nat.lt_succ_of_lt e),fun _ e=>h.prime _ (Nat.lt_succ_of_lt e)⟩
theorem Safe.labels (h:Safe r l):Splits (reduced r) l:=by
  intro i e;have:=h.large _ e;unfold reduced;omega
theorem Safe.power (h:Safe r l):4^l≤extent r l:=by
  induction l with
  |zero=>exact le_refl _
  |succ l ih=>rw [Nat.pow_succ,extent];exact Nat.mul_le_mul (ih h.cut) (h.large _ (lt_succ_self _))
theorem Safe.count_le (_h:Safe r l):count r l≤extent r l:=
  extent_mono_axes _ fun _ _=>Nat.sub_le _ _
theorem Safe.density (h:Safe r l){K:Nat}(a:∀i<l,K≤r i):
    K*extent r l≤K*count r l+l*extent r l:=by
  induction l with
  |zero=>simp [count,extent]
  |succ l ih=>
    have y:=Nat.mul_le_mul_right (r l) (ih h.cut fun i e=>a _ (Nat.lt_succ_of_lt e))
    have u:=Nat.mul_le_mul (a l (lt_succ_self _)) h.cut.count_le
    rw [Nat.mul_comm (r l)] at u
    have p:r l=r l-1+1:=(sub_add_cancel (le_of_lt (h.prime l (lt_succ_self _)).1)).symm
    have e:K*count r l*r l=K*(count r l*(r l-1))+K*count r l:=by
      rw [←Nat.mul_assoc,←Nat.mul_succ];exact congrArg (K*count r l*·) p
    rw [Nat.add_mul,e,Nat.mul_assoc K,Nat.mul_assoc l] at y
    change K*(extent r l*r l)≤K*(count r l*(r l-1))+(l+1)*(extent r l*r l)
    rw [Nat.succ_mul];omega
theorem Safe.bd (h:Safe r l)(d k:Nat):tap r l d k<extent r l:=by
  cases l with
  | zero=>exact Nat.one_pos
  | succ=>exact mod_lt _ h.split.good.extent_pos
theorem enter_zero (r:Axes)(l:Nat):tap r l 0 0=0:=by
  induction l with
  | zero=>rfl
  | succ l ih=>simp [tap,slot,crtJoin,ih]
theorem slot_bd {q:Nat}(h:1<q)(d k:Nat):slot q d k<q:=by
  unfold slot;have:=mod_lt d (show 0<q-1 by omega);split <;>omega
theorem Safe.isolate (h:Safe r l){e:Nat}(i:d<count r l)(j:e<count r l)(b:k<2^l)
    (u:tap r l d k=tap r l e 0):d=e ∧ k=0:=by
  induction l generalizing d e k with
  | zero=>exact ⟨(Nat.lt_one_iff.mp i).trans (Nat.lt_one_iff.mp j).symm,Nat.lt_one_iff.mp b⟩
  | succ l ih=>
    have w:1<r l:=(h.prime _ (lt_succ_self _)).1
    rw [tap,tap] at u
    obtain ⟨x,y⟩:=crtJoin_inj (h.split.apart _ (lt_succ_self _)).symm
      (h.cut.bd _ _) (h.cut.bd _ _) (slot_bd w _ _) (slot_bd w _ _) u
    have a:k%2=0 ∧ d%(r l-1)=e%(r l-1):=by
      have:=mod_lt e (show 0<r l-1 by omega);simp only [slot,Nat.zero_mod,↓reduceIte] at y
      split at y <;>omega
    rw [Nat.pow_succ] at b
    obtain ⟨z,v⟩:=ih h.cut (h.labels.div_lt i) (h.labels.div_lt j)
      ((Nat.div_lt_iff_lt_mul (by decide)).mpr b) x
    change d/(r l-1)=e/(r l-1) at z
    exact ⟨by rw [←Nat.div_add_mod d (r l-1),←Nat.div_add_mod e (r l-1),z,a.2],by omega⟩
end OAI.PowerSaving.AxisTensor.Notch
namespace OAI.PowerSaving.AxisTensor.Notch
open RAM RAM.SumRing Venue DigitArith Spectral Modulus
noncomputable section
variable [F:Venue] {r:Axes}{l d k m:Nat}{z:F.K}
def sign : Nat→Nat→F.K
  |0,_=>1
  |j+1,k=>sign j (k/2)*(if k%2=0 then 1 else -1)
theorem sign0 (l:Nat):sign (F:=F) l 0=1:=by
  induction l with
  |zero=>rfl
  |succ l ih=>simp [sign,ih,mul_one]
def decode (r:Axes)(l:Nat)(x:Line)(d:Nat):=
  S (fun k=>sign l k*x (tap r l d k)) (2^l)
theorem clean {x:Line}(h:∀k<2^l,k≠0→x (tap r l d k)=0):
    decode r l x d=x (tap r l d 0):=by
  rw [decode,S_pick (Nat.two_pow_pos l) (fun k a b=>by rw [h _ a b,mul_zero]),sign0,one_mul]
theorem Safe.head (h:Safe r l)(c:F.K):decode r l (Phase.unit c) 0=c:=by
  have e:0<count r l:=h.labels.extent_pos
  rw [clean (x:=Phase.unit c) (fun k a b=>ite_eq_right (fun w=>b
    (h.isolate e e a (w.trans (enter_zero _ _).symm)).2)),enter_zero]
  exact ite_eq_left rfl
def weight (r:Axes)(l:Nat)(z:F.K)(m d:Nat):=
  S (fun k=>sign l k*z^(tap r l d k*m)) (2^l)
theorem join {n q:Nat}(hz:z^(n*q)=1)(a b m:Nat):
    z^(crtJoin n q a b*m)=(z^q)^(a*m)*(z^n)^(b*m):=by
  rw [crtJoin,powStride,power_mod hz,←powStride,Nat.add_mul,pow_add,
    Nat.mul_comm a q,Nat.mul_comm b n,Nat.mul_assoc,Nat.mul_assoc,powStride z q,powStride z n]
theorem next_weight (hz:z^extent r (l+1)=1)(m d:Nat):
    weight r (l+1) z m d=weight r l (z^r l) m (d/(r l-1))*
    ((z^extent r l)^(d%(r l-1)*m)-(z^extent r l)^((r l-1)*m)):=by
  rw [weight,weight,Nat.pow_succ,blocks,S_mul]
  refine S_congr fun k _=>?_
  rw [show 2=1+1 from rfl,next,show 1=0+1 from rfl,next,start,add_comm 0,add_zero]
  simp only [sign,tap,slot,div_join (by decide:0<2),mod_join (by decide:0<2),
    div_join (by decide:1<2),mod_join (by decide:1<2),join hz,show ¬(1:Nat)=0 by decide,↓reduceIte,Nat.zero_add,
    sub_eq_add_neg,left_distrib,mul_one,mul_neg,neg_mul,mul_assoc]
theorem Safe.live (h:Safe r l)(hz:z^extent r l=1)(w:weight r l z m d≠0):
    m.Coprime (extent r l):=by
  induction l generalizing z d with
  |zero=>exact Nat.coprime_one_right _
  |succ l ih=>
    rw [next_weight hz] at w
    have a:=ih (z:=z^r l) (d:=d/(r l-1)) h.cut
      (by rw [←powStride,Nat.mul_comm];exact hz) (by intro e;rw [e,zero_mul] at w;contradiction)
    refine a.mul_right (Supply.cop (h.prime _ (Nat.lt_succ_self _)) ?_).symm
    rintro ⟨u,e⟩
    have s (j:Nat):(z^extent r l)^(j*m)=1:=by
      rw [e,Nat.mul_left_comm,powStride,←powStride z]
      change (z^extent r (l+1))^(j*u)=1
      rw [hz,one_pow]
    rw [s,s,diagonal,mul_zero] at w
    contradiction
end
end OAI.PowerSaving.AxisTensor.Notch
namespace OAI.PowerSaving.AxisTensor.Notch
open RAM RAM.SumRing Venue DigitArith Spectral
noncomputable section
variable [F:Venue] [Venue.Char0] {r:Axes}{l d:Nat}{z:F.K}
theorem Safe.restore (h:Safe r l)(hz:PrimRoot z (extent r l))(x:Line)(d:Nat):
    decode r l x d=(Nat.cast (extent r l):F.K)⁻¹*
      S (fun m=>weight r l z⁻¹ m d*freq (extent r l) z x m) (extent r l):=by
  simp only [weight,decode,S_mul]
  rw [S_comm,S_lmul]
  refine S_congr fun j _=>?_
  have e:=freq_inv hz x _ (h.bd d j)
  rw [←e,mul_left_comm]
  exact congrArg ((Nat.cast (extent r l):F.K)⁻¹*·)
    (by rw [freq,S_lmul];exact S_congr fun _ _=>(mul_assoc ..).symm)
theorem Safe.preserves (h:Safe r l)(hz:PrimRoot z (extent r l)){x y:Line}
    (u:∀v,PrimRoot v (extent r l)→Phase.val (extent r l) v x=Phase.val (extent r l) v y)(d:Nat):
    decode r l x d=decode r l y d:=by
  rw [h.restore hz,h.restore hz]
  apply congrArg ((Nat.cast (extent r l):F.K)⁻¹*·)
  refine S_congr fun m _=>?_
  by_cases b:weight r l z⁻¹ m d=0
  · rw [b,zero_mul,zero_mul]
  have t:=u _ (prim_pow_coprime hz (h.live hz.inv.pow_eq_one b))
  simp only [Phase.val,freq,Nat.one_mul,←powStride] at t
  exact congrArg (weight r l z⁻¹ m d*·) t
end
end OAI.PowerSaving.AxisTensor.Notch
namespace OAI.PowerSaving.AxisTensor.Notch
open RAM RAM.SumRing Venue DigitArith Spectral Modulus PrimeList
theorem deck_prime {n:Nat}(j:Nat):∀i<(deck n j).l, Supply.Bare ((deck n j).q i):=by
  induction j with
  | zero=>exact fun _ h=>absurd h (Nat.not_lt_zero _)
  | succ j ih=>
    rw [deck];generalize deck n j=x at ih;split
    next h=>
      intro i hi
      change i<x.l+1 at hi
      change Supply.Bare (if i=x.l then j*2+1 else x.q i)
      split
      · exact ⟨Nat.le_of_succ_le h.1.2.1,h.1.2.2⟩
      next e=>exact ih _ (by omega)
    · exact ih
theorem safe_deck {n:Nat}(h:0<n)(k:4≤axisBudget n)(j:Nat):
    Safe (deck n j).q (deck n j).l:=
  ⟨(deck_at h j).square.isles,fun _ a=>Nat.le_trans k ((deck_at h j).vars _ a).1,deck_prime _⟩
theorem half {n:Nat}(h:0<n)(k:4≤axisBudget n)(j:Nat):
    (deck n j).vol≤2*count (deck n j).q (deck n j).l:=by
  let K:=axisBudget n
  let x:=deck n j
  have p:=safe_deck h k j
  have z:=deck_at h j
  have d:=p.density (K:=K) fun _ a=>(z.vars _ a).1
  rw [←z.square.agrees] at d
  have w:2^(2*x.l)<2^K:=by
    rw [Nat.pow_mul]
    exact Nat.lt_of_le_of_lt (Nat.le_trans p.power (Nat.le_trans (Nat.le_of_eq z.square.agrees.symm) z.top)) (axisBudget_above n)
  have u:2*x.l≤K:=Nat.le_of_lt (Nat.lt_of_not_le fun e=>Nat.not_le.mpr w (Nat.pow_le_pow_right (by decide) e))
  have v:=Nat.mul_le_mul_right x.vol u
  rw [Nat.mul_assoc] at v
  apply Nat.le_of_mul_le_mul_left _ (show 0<K by unfold K;omega)
  rw [Nat.mul_left_comm]
  change K*x.vol≤K*count x.q x.l+x.l*x.vol at d
  change K*x.vol≤2*(K*count x.q x.l)
  omega
end OAI.PowerSaving.AxisTensor.Notch
namespace OAI.PowerSaving.RAM.Bench
open AxisTensor Notch DigitArith Ty
noncomputable section
universe u
section
open Nat (le_refl lt_of_lt_of_le le_of_lt le_add_right le_add_left mod_lt)
variable [F:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {l t:ι→Nat}{r:ι→Axes}
def chip (r:Axes)(l d k:Nat):Cell (p w sc):=(tap r l d k,sign l k)
def taps (t:Nat)(r:Axes)(l:Nat):=Tape.tab t fun d=>Tape.tab t (chip r l d)
def walkTy:=p w (p w (a (a (p w sc))))
def walk (t:Nat)(r:Axes)(l:Nat):Cell walkTy:=(extent r l,count r l,taps t r l)
theorem walk_paid (k:b.PolyWord t)(h:b.AxisCtx l r)(u:∀i,Safe (r i) (l i)):
    b.Computes walkTy (fun i=>walk (t i) (r i) (l i)):=by
  let X:=fun i=>walk (t i) (r i)
  refine loop (h.high.grain _) X ?_ ?_
  · refine (Can.wc 1).pair ((Can.wc 1).pair ?_)
    refine tab (t:=a (p w sc)) k (fun i d=>Tape.tab (t i) (chip (r i) 0 d)) ?_
    exact tab (b:=b.scan t) (t:=p w sc) (k.transfer (FreeReads.scan b t)) (fun i=>chip (r i.i) 0 i.j) ((Can.wc 0).pair Can.one)
  let B:=b.climbs l walkTy X
  let E:=FreeReads.climbs b l X
  let A:B.FreeReads (b.scan l) id:=Pro8.Bare.scanStep ..
  have q:=(h.part.transfer A).grain B.size
  have ext:B.PolyWord fun i=>extent (r i.i) i.j:=⟨Can.second.snd.fst,h.extent_small⟩
  have c:B.PolyWord fun i=>count (r i.i) i.j:=
    ⟨Can.second.snd.snd.fst,h.extent_small.mono fun i=>extent_mono_axes _ fun _ _=>Nat.sub_le _ _⟩
  let v:=k.transfer E
  refine (ext.mul q).dry.pair (((c.mul (q.sub (.wc 1))).dry).pair ?_)
  refine tab (t:=a (p w sc)) v (fun i d=>Tape.tab (t i.i) (chip (r i.i) (i.j+1) d)) ?_
  let R:=FreeReads.scan B (fun i=>t i.i)
  let G:=FreeReads.scan (B.scan (fun i=>t i.i)) (fun i=>t i.i.i)
  let Z:=G.next R
  let Q:=q.transfer Z
  have d:=(scanIndex v).transfer G
  have f:=scanIndex (v.transfer R)
  have prev:B.Computes (a (a (p w sc))) fun i=>taps (t i.i) (r i.i) i.j:=Can.second.snd.snd.snd
  have D:=d.div (Q.sub (.wc 1))
  have y:=Can.pick (graded:=true) (t:=a (p w sc)) (fun i d=>Tape.tab (t i.i.i.i) (chip (r i.i.i.i) i.i.i.j d)) (prev.transfer Z) D.dry
    (fun i=>Nat.lt_of_le_of_lt (Nat.div_le_self ..) i.i.hj)
  have m0:=Can.pick (graded:=true) (t:=p w sc) _ y (f.div (.wc 2)).dry fun i=>Nat.lt_of_le_of_lt (Nat.div_le_self ..) i.hj
  have s:=(ext.transfer Z)
  have j:=f.residue (.wc 2)
  have g:=(Q.sub (.wc 1))
  have e:((B.scan fun i=>t i.i).scan fun i=>t i.i.i).PolyWord
      (fun i=>slot (r i.i.i.i i.i.i.j) i.i.j i.j):=
    ⟨PolyCan.branch j.dry (d.residue g).dry g.dry,Q.small.mono fun i=>le_of_lt (slot_bd
      ((u _).prime _ i.i.i.hj).1 _ _)⟩
  have prevW:((B.scan fun i=>t i.i).scan fun i=>t i.i.i).PolyWord
      (fun i=>tap (r i.i.i.i) i.i.i.j (i.i.j/(r i.i.i.i i.i.i.j-1)) (i.j/2)):=
    ⟨m0.fst,s.small.mono fun i=>le_of_lt (Safe.bd
      ⟨(u _).split.cut (le_of_lt i.i.i.hj),fun _ b=>(u _).large _ (lt_of_lt_of_le b (le_of_lt i.i.i.hj)),
       fun _ b=>(u _).prime _ (lt_of_lt_of_le b (le_of_lt i.i.i.hj))⟩ _ _)⟩
  exact tab (b:=B.scan fun i=>t i.i) (t:=p w sc) (v.transfer R) (fun i=>chip (r i.i.i) (i.i.j+1) i.j) ((((prevW.mul Q).add (e.mul s)).residue (s.mul Q)).dry.pair
    (m0.snd.mul (PolyCan.branch j.dry Can.one (PolyCan.neg Can.one))))
end
section
open SumRing
open Nat (le_refl lt_of_lt_of_le le_of_lt le_add_right le_add_left mod_lt)
variable [F:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {l t d n k:ι→Nat}{r:ι→Axes}
omit F in
theorem width_mask {r:Axes}{l:Nat}(z:Safe r l):2^l≤extent r l:=
  Nat.le_trans (Nat.pow_le_pow_left (by decide:2≤4) _) z.power
theorem chip_paid {W:ι→Nat}{g:Bool}
    (H:Can m b.size b.tray (a (a (p w sc))) b.env (fun i=>taps (t i) (r i) (l i)) W g)
    (D:Can m b.size b.tray w b.env d W g) (K:Can m b.size b.tray w b.env k W g)
    (hd:∀i,d i<t i)(hk:∀i,k i<t i):
    Can m b.size b.tray (p w sc) b.env (fun i=>chip (r i) (l i) (d i) (k i)) W g:=
  Can.pick _ (Can.pick (t:=a (p w sc)) (n:=t) (fun i j=>Tape.tab (t i) (chip (r i) (l i) j)) H D hd) K hk
theorem restore_paid {x:ι→Line} {cl:Paint}
    (G:∀i,Safe (r i) (l i)) (T:∀i,t i=extent (r i) (l i))
    (H:b.Computes (a (a (p w sc))) fun i=>taps (t i) (r i) (l i))
    (D:b.PolyWord d)(hd:∀i,d i<t i)(M:b.PolyWord fun i=>2^l i)
    (X:b.Computes (a (c cl)) fun i=>Tape.tab (t i) (x i)):
    b.Computes (c cl) (fun i=>decode (r i) (l i) (x i) (d i)):=by
  let E:=FreeReads.scan b (fun i=>2^l i)
  have j:=chip_paid (b:=b.scan (fun i=>2^l i)) (H.transfer E) (D.transfer E).dry (scanIndex M).dry
    (fun _=>hd _) (fun i=>lt_of_lt_of_le i.hj ((width_mask (G _)).via (Nat.le_of_eq (T _).symm)))
  exact Pro8.Bare.sumScalar M M.small _ (j.snd.mul ((X.transfer E).pick _ j.fst fun i=>by rw [T];exact (G _).bd _ _))
theorem restore_live {cl:Paint}{P p0 j:ι→Nat}{x:ι→Nat→Line}
    (G:∀i,Safe (r i) (l i)) (T:∀i,t i=extent (r i) (l i))(K:b.FreeWord t)
    (H:b.Now (a (a (p w sc))) fun i=>taps (t i) (r i) (l i))
    (D:b.FreeWord d)(hd:∀i,d i<t i)(M:b.FreeWord fun i=>2^l i)
    (R:b.FreeWord p0)(iR:∀i,p0 i<P i)(J:b.FreeWord j)(iJ:∀i,j i<n i)
    (X:b.Access cl (fun i=>P i*t i) n x):
    b.Moves (fun i=>2^l i) (c cl) (fun i=>decode (r i) (l i) (fun v=>x i (p0 i*t i+v) (j i)) (d i)):=by
  refine sweep M (fun i=>S (fun k=>sign (l i) k*x i (p0 i*t i+tap (r i) (l i) (d i) k) (j i))) Can.zero ?_
  intro C E _ k old
  have y:=chip_paid (b:=C) (H.transfer E) (D.transfer E).toMoves k.toMoves
    (fun _=>hd _) (fun i=>lt_of_lt_of_le i.hj ((width_mask (G _)).via (Nat.le_of_eq (T _).symm)))
  have v (i:During fun i=>2^l i):tap (r i.i) (l i.i) (d i.i) i.j<t i.i:=by rw [T];exact (G _).bd _ _
  have a:C.FreeWord (fun i=>tap (r i.i) (l i.i) (d i.i) i.j):=
    ⟨y.fst.toPoly _,(K.transfer E).small.mono fun i=>le_of_lt (v i)⟩
  exact old.add (y.snd.mul (X E (((R.mul K).transfer E).add a) (J.transfer E) (fun i=>lt_join (iR _) (v i)) (fun _=>iJ _)))
end
end
end OAI.PowerSaving.RAM.Bench

namespace OAI.PowerSaving.AxisTensor.Sheet
open RAM RAM.SumRing Venue Spectral Phase Notch DigitArith ReelKit
open Nat (le_refl le_of_lt mod_lt lt_of_lt_of_le two_pow_pos)
noncomputable section
variable [F:Venue] {t l:Nat}{r:Axes}{z w:F.K}
theorem roots [Venue.Char0] (p:0<t)(h:PrimRoot z t)(e:w^t=1):
    ∃j,j<t ∧ z^j=w:=by
  apply Classical.byContradiction
  intro a
  have y (i:Nat)(u:i<t):freq t z⁻¹ (fun j=>w^j) i=0:=by
    exact (S_congr (f:=fun j=>z⁻¹^(i*j)*w^j) (fun j _=>by rw [powStride,←mul_pow])).trans
      (off_grid h u (fun v=>a ⟨i,u,v⟩) e)
  have i:=freq_inv h.inv (fun j=>w^j) 0 p
  have f:=freq_congr (y:=fun _=>0) y (z⁻¹)⁻¹
  rw [f,pow_zero,freq,S_null (fun _ _=>mul_zero _),mul_zero] at i
  exact zero_ne_one i
theorem invariant [Venue.Char0] (p:0<t)(h:PrimRoot z t)(e:PrimRoot w t)(x:F.K→F.K):
    P (fun j=>x (w^j)) t=P (fun j=>x (z^j)) t:=by
  obtain ⟨m,_,rfl⟩:=roots p h e.pow_eq_one
  let f i:=m*i%t
  have u i:z^(f i)=(z^m)^i:=(power_mod h.pow_eq_one _).trans (powStride ..)
  have a:Port t t f:=⟨fun _ _=>mod_lt _ p,fun i b j c d=>e.pow_inj b c
    (by rw [←u,d,u])⟩
  exact (P_congr fun _ _=>congrArg x (u _).symm).trans (a.reorder fun j=>x (z^j))
end
end OAI.PowerSaving.AxisTensor.Sheet
namespace OAI.PowerSaving.AxisTensor.Sheet
open RAM RAM.SumRing Venue Spectral Notch DigitArith ReelKit
open Nat (le_refl le_of_lt mod_lt lt_of_lt_of_le two_pow_pos)
noncomputable section
variable [F:Venue] {t l:Nat}{r:Axes}{z:F.K}
def mono (t i:Nat)(c:F.K):Line:=fun j=>if j=i%t then c else 0
def add (x y:Line):Line:=fun j=>x j+y j
def scale (a:F.K)(x:Line):Line:=fun j=>a*x j
def collect (n:Nat)(x:Nat→Line):Line:=fun j=>S (fun i=>x i j) n
def fold (t:Nat)(x:Nat→Line):Nat→Line
  |0=>Phase.unit 1
  |n+1=>cyclic t (fold t x n) (x n)
def scramble (t d:Nat)(x:Line):Line:=collect t fun j=>mono t (d*j) (x j)
def rest (t:Nat)(x:Line):Line:=fold t (fun j=>scramble t (j+2) x) (t-1)
def rem (r:Axes)(l:Nat)(t:Nat)(x:Line):F.K:=decode r l (cyclic t x (rest t x)) 0
def reciprocal (r:Axes)(l:Nat)(t:Nat)(x:Line):Line:=scale (rem r l t x)⁻¹ (rest t x)
open Phase
theorem monomial (p:0<t)(h:z^t=1)(j:Nat)(c:F.K):val t z (mono t j c)=z^j*c:=by
  rw [val,freq,S_pick (mod_lt j p) (fun k _ e=>by rw [mono,ite_eq_right e,mul_zero]),Nat.one_mul,power_mod h,
      mono,ite_eq_left rfl]
theorem plus (t:Nat)(z:F.K)(x y:Line):val t z (add x y)=val t z x+val t z y:=by
  simp only [val,freq,add,left_distrib,S_add]
theorem scalar (t:Nat)(z a:F.K)(x:Line):val t z (scale a x)=a*val t z x:=by
  simp only [val,freq,scale,S_lmul]
  exact S_congr fun _ _=>mul_left_comm ..
theorem timesC (h:z^t=1)(x y:Line):val t z (cyclic t x y)=val t z x*val t z y:=freq_cyclic h x y _
theorem collected (t:Nat)(z:F.K)(n:Nat)(x:Nat→Line):val t z (collect n x)=S (fun i=>val t z (x i)) n:=by
  simp only [val,freq,collect,S_lmul]
  exact S_comm _ _ _
theorem folded (p:0<t)(h:z^t=1)(x:Nat→Line)(n:Nat):
    val t z (fold t x n)=P (fun i=>val t z (x i)) n:=by
  induction n with
  | zero=>exact value p z 1
  | succ n ih=>rw [fold,timesC h,ih];rfl
theorem scrambled (p:0<t)(h:z^t=1)(x:Line)(d:Nat):
    val t z (scramble t d x)=val t (z^d) x:=by
  rw [scramble,collected,val,freq]
  exact S_congr fun j _=>by rw [monomial p h,Nat.one_mul,powStride]
theorem full (p:0<t)(h:z^t=1)(x:Line):
    val t z (cyclic t x (rest t x))=P (fun j=>val t (z^j) x) t:=by
  cases t with
  | zero=>contradiction
  | succ k=>
    rw [timesC h,rest,folded p h,P_front]
    simp only [Nat.succ_sub_one,scrambled p h,pow_zero]
    have v:=P_front (fun j=>val (k+1) (z^(j+1)) x) k
    rw [times,h,pow_one,mul_comm] at v
    exact v.symm
end
end OAI.PowerSaving.AxisTensor.Sheet
namespace OAI.PowerSaving.AxisTensor.Sheet
open RAM RAM.SumRing Venue Spectral Notch DigitArith ReelKit Phase
noncomputable section
variable [F:Venue] [Venue.Char0] {t l:Nat}{r:Axes}{z:F.K}
def Regular (t:Nat)(x:Line):Prop:=∀v:F.K,v^t=1→val t v x≠0
theorem reduced (a:Safe r l)(e:t=extent r l)(h:PrimRoot z t)(x:Line):
    rem r l t x=val t z (cyclic t x (rest t x)):=by
  subst t
  let p:=a.split.good.extent_pos
  let c:=val (extent r l) z (cyclic (extent r l) x (rest (extent r l) x))
  exact (a.preserves h (y:=Phase.unit c) (fun v u=>by
    rw [value p]
    unfold c
    rw [full p h.pow_eq_one,full p u.pow_eq_one]
    exact invariant p h u (fun w=>val (extent r l) w x)) 0).trans (a.head c)
theorem rem_nz (a:Safe r l)(e:t=extent r l)(h:PrimRoot z t){x:Line}(q:Regular t x):
    rem r l t x≠0:=by
  have p:0<t:=e.symm ▸ a.split.good.extent_pos
  rw [reduced a e h,full p h.pow_eq_one]
  exact P_nz fun j _=>q _ (by rw [←powStride,Nat.mul_comm,powStride,h.pow_eq_one,one_pow])
theorem inverted (a:Safe r l)(e:t=extent r l)(h:PrimRoot z t){x:Line}(q:Regular t x):
    val t z (reciprocal r l t x)=(val t z x)⁻¹:=by
  apply cancel (q z h.pow_eq_one)
  rw [mul_inv_cancel (q z h.pow_eq_one),reciprocal,scalar,mul_left_comm,←timesC h.pow_eq_one,
    ←reduced a e h,inv_mul_cancel (rem_nz a e h q)]
end
end OAI.PowerSaving.AxisTensor.Sheet
namespace OAI.PowerSaving.RAM.Bench
open AxisTensor Notch Sheet Ty Spectral ReelKit
noncomputable section
universe u
section
open Nat (le_refl le_of_lt lt_of_lt_of_le le_add_right)
variable [F:Venue] {m:Bool} {ι κ:Type u} {b:Bench m ι} {q:Bench m κ}{f:κ→ι}
  {l t n d:ι→Nat}{r:ι→Axes}{x y:ι→Line}{a0:ι→F.K}
def Ink (b:Bench m ι)(t:ι→Nat)(x:ι→Line):Prop:=b.Computes (a sc) fun i=>Tape.tab (t i) (x i)
namespace Ink
theorem move (u:b.Ink t x)(g:q.PolyReads b f):q.Ink (fun i=>t (f i)) (fun i=>x (f i)):=pull g u
theorem pluck (u:b.Ink t x)(j:b.PolyWord d)(p:∀i,d i<t i):b.Computes sc (fun i=>x i (d i)):=
  Can.pick (n:=t) (t:=sc) (graded:=true) x (show b.Computes (a sc) _ from u) j.dry p
theorem cell (u:b.Ink t x)(k:b.PolyWord t):(b.scan t).Computes sc (fun i=>x i.i i.j):=
  (u.move (.scan ..)).pluck (scanIndex k) During.hj
theorem atom (k:b.PolyWord t)(u:b.Computes sc a0):b.Ink t fun i=>Phase.unit (a0 i):=
  tab k _ (Computes.ite (Decides.eq (scanIndex k) (.wc 0)) (pull (.scan ..) u) Can.zero)
theorem point (k:b.PolyWord t)(j:b.PolyWord d)(u:b.Computes sc a0):b.Ink t fun i=>mono (t i) (d i) (a0 i):=
  tab k _ (Computes.ite (Decides.eq (scanIndex k) (draw (.scan ..) (j.residue k))) (pull (.scan ..) u) Can.zero)
theorem plus (u:b.Ink t x)(k:b.PolyWord t)(v:b.Ink t y):b.Ink t fun i=>Sheet.add (x i) (y i):=
  tab k _ ((u.cell k).add (v.cell k))
theorem times (u:b.Ink t x)(k:b.PolyWord t)(v:b.Ink t y):b.Ink t fun i=>cyclic (t i) (x i) (y i):=
  wrapM k k.small u v
theorem scaled (u:b.Ink t x)(k:b.PolyWord t)(v:b.Computes sc a0):b.Ink t fun i=>scale (a0 i) (x i):=
  tab k _ ((pull (.scan ..) v).mul (u.cell k))
theorem sum (k:b.PolyWord t)(j:b.PolyWord n)(X:ι→Nat→Line)
    (u:(b.scan n).Ink (fun i=>t i.i) fun i=>X i.i i.j):b.Ink t fun i=>collect (n i) (X i):=by
  refine tab k _ ?_
  let g:=FreeReads.scan b t
  let e:=FreeReads.scan (b.scan t) (fun i=>n i.i)
  let ix (d:During (fun i:During t=>n i.i)):During n:=⟨d.i.i,d.j,d.hj⟩
  have h:((b.scan t).scan (fun i=>n i.i)).PolyReads (b.scan n) ix:=
    ⟨(Can.first.fst).pair Can.second,Small.self _⟩
  exact Pro8.Bare.sumScalar (j.transfer g) (j.small.reindex During.i) (fun i v=>X i.i v i.j)
    ((u.move h).pluck ((scanIndex k).transfer e) fun i=>i.i.hj)
theorem prod (k:b.PolyWord t)(j:b.PolyWord n)(X:ι→Nat→Line)
    (u:(b.scan n).Ink (fun i=>t i.i) fun i=>X i.i i.j):
    b.Ink t fun i=>fold (t i) (X i) (n i):=by
  let Z i a:=Tape.tab (t i) (fold (t i) (X i) a)
  refine loop (t:=a sc) j Z (atom k (a0:=fun _=>1) Can.one) ?_
  let h:=(PolyReads.climbs (t:=a sc) b n Z)
  have e:(b.climbs n (a sc) Z).PolyReads (b.scan n) id:=⟨Can.first.pair Can.second.fst,Small.self _⟩
  exact wrapM (draw h k) (draw h k).small (tokenNow (t:=a sc) b n Z |>.toPoly _) (u.move e)
theorem choose {P:ι→Prop}[DecidablePred P] (h:b.Decides P)(u:b.Ink t x)(v:b.Ink t y):
    b.Ink t (fun i=>if P i then x i else y i):=
  Can.congr (Computes.ite h (show b.Computes (a sc) _ from u) (show b.Computes (a sc) _ from v))
    fun i=>by dsimp;split <;>rfl
theorem relabel (u:b.Ink t x)(k:b.PolyWord t)(j:b.PolyWord d):
    b.Ink t fun i=>scramble (t i) (d i) (x i):=
  sum k k _ (point (draw (.scan ..) k) ((draw (.scan ..) j).mul (scanIndex k)) (u.cell k))
theorem other (u:b.Ink t x)(k:b.PolyWord t):b.Ink t fun i=>rest (t i) (x i):=by
  refine prod k (k.sub (.wc 1)) (fun i j=>scramble (t i) (j+2) (x i)) ?_
  exact (u.move (.scan ..)).relabel (draw (.scan ..) k) ((scanIndex (k.sub (.wc 1))).add (.wc 2))
end Ink
end
section
open Nat (le_refl le_of_lt lt_of_lt_of_le le_add_right)
variable [F:Venue] {m:Bool} {ι κ:Type u} {b:Bench m ι} {q:Bench m κ}{f:κ→ι}
  {l t n d:ι→Nat}{r:ι→Axes}{x y:ι→Line}
structure Alphabet (b:Bench m ι)(r:ι→Axes)(l t:ι→Nat):Prop where
  safe:∀i,Safe (r i) (l i)
  order:∀i,t i=extent (r i) (l i)
  degree:b.PolyWord t
  mask:b.PolyWord fun i=>2^l i
  taps:b.Computes (a (a (p w sc))) fun i=>Bench.taps (t i) (r i) (l i)
theorem Alphabet.pos (h:b.Alphabet r l t)(i:ι):0<t i:=by rw [h.order];exact (h.safe i).split.good.extent_pos
theorem Alphabet.move (h:b.Alphabet r l t)(g:q.PolyReads b f):
    q.Alphabet (fun i=>r (f i)) (fun i=>l (f i)) (fun i=>t (f i)):=
  ⟨fun _=>h.safe _,fun _=>h.order _,draw g h.degree,draw g h.mask,pull g h.taps⟩
theorem Ink.inverted [Venue.Char0] [Quarter] [PhaseLaw] (u:b.Ink t x)(h:b.Alphabet r l t)
    (s:∀i,Regular (t i) (x i)):b.Ink t fun i=>reciprocal (r i) (l i) (t i) (x i):=by
  have y:=u.other h.degree
  have v:b.Computes sc (fun i=>Sheet.rem (r i) (l i) (t i) (x i)):=
    restore_paid h.safe h.order h.taps (.wc 0) h.pos h.mask (u.times h.degree y)
  exact y.scaled h.degree (v.inv fun i=>rem_nz (h.safe i) (h.order i) (knot_primitive _ (h.pos i)) (s i))
end

section
open SumRing Venue
variable [F:Venue] {m e:Bool} {ι κ:Type u} {b:Bench m ι} {q:Bench m κ}{f:κ→ι}
  {l t n d:ι→Nat}{r:ι→Axes}{x y:ι→F.K→F.K}
def Range (e:Bool)(v:F.K)(t:Nat):Prop:=if e then PrimRoot v t else v^t=1
theorem Range.root {v:F.K}{t:Nat}(h:Range e v t):v^t=1:=by
  cases e
  · exact h
  · exact PrimRoot.pow_eq_one h
structure Spot (b:Bench m ι)(t:ι→Nat)(e:Bool)(x:ι→F.K→F.K):Prop where
  degree:b.PolyWord t
  pos:∀i,0<t i
  supply:∃A:ι→Line,b.Ink t A ∧ ∀i v,Range e v (t i)→Phase.val (t i) v (A i)=x i v
namespace Spot
theorem move (a:b.Spot t e x)(g:q.PolyReads b f):q.Spot (fun i=>t (f i)) e (fun i=>x (f i)):=
  let ⟨_,u,h⟩:=a.supply;⟨draw g a.degree,fun _=>a.pos _,_,u.move g,fun _=>h _⟩
theorem congr (a:b.Spot t e x)(d:∀i v,Range e v (t i)→x i v=y i v):b.Spot t e y:=
  let ⟨_,u,h⟩:=a.supply;⟨a.degree,a.pos,_,u,fun _ _ l=>(h _ _ l).trans (d _ _ l)⟩
theorem restrict (a:b.Spot t false x):b.Spot t true x:=
  let ⟨_,u,h⟩:=a.supply;⟨a.degree,a.pos,_,u,fun _ _ l=>h _ _ l.root⟩
theorem constant (k:b.PolyWord t)(p:∀i,0<t i){c:ι→F.K}(u:b.Computes sc c):b.Spot t e (fun i _=>c i):=
  ⟨k,p,_,Ink.atom k u,fun i v _=>Phase.value (p i) v _⟩
theorem atPower (k:b.PolyWord t)(p:∀i,0<t i)(d:b.PolyWord n):b.Spot t e (fun i v=>v^n i):=
  ⟨k,p,_,Ink.point k d (a0:=fun _=>1) Can.one,fun i _ h=>(monomial (p i) h.root _ _).trans (mul_one _)⟩
theorem add (a:b.Spot t e x)(c:b.Spot t e y):b.Spot t e fun i v=>x i v+y i v:=by
  obtain ⟨_,u,h⟩:=a.supply;obtain ⟨_,w,j⟩:=c.supply
  exact ⟨a.degree,a.pos,_,u.plus a.degree w,fun i v b=>by rw [Sheet.plus,h _ _ b,j _ _ b]⟩
theorem neg (a:b.Spot t e x):b.Spot t e fun i v=> -x i v:=by
  obtain ⟨_,u,h⟩:=a.supply
  exact ⟨a.degree,a.pos,_,u.scaled a.degree (a0:=fun _=> -1) (PolyCan.neg Can.one),
    fun i v b=>by rw [scalar,h _ _ b,neg_mul,one_mul]⟩
theorem sub (a:b.Spot t e x)(c:b.Spot t e y):b.Spot t e fun i v=>x i v-y i v:=
  (a.add c.neg).congr fun _ _ _=>(sub_eq_add_neg ..).symm
theorem mul (a:b.Spot t e x)(c:b.Spot t e y):b.Spot t e fun i v=>x i v*y i v:=by
  obtain ⟨_,u,h⟩:=a.supply;obtain ⟨_,w,j⟩:=c.supply
  exact ⟨a.degree,a.pos,_,u.times a.degree w,fun i v b=>by rw [timesC b.root,h _ _ b,j _ _ b]⟩
theorem ite {P:ι→Prop}[DecidablePred P](z:b.Decides P)(a:b.Spot t e x)(c:b.Spot t e y):
    b.Spot t e fun i v=>if P i then x i v else y i v:=by
  obtain ⟨_,u,h⟩:=a.supply;obtain ⟨_,w,j⟩:=c.supply
  exact ⟨a.degree,a.pos,_,Ink.choose z u w,fun i v b=>by split;exact h _ _ b;exact j _ _ b⟩
theorem sum (k:b.PolyWord t)(p:∀i,0<t i)(d:b.PolyWord n)(X:ι→F.K→Line)
    (a:(b.scan n).Spot (fun i=>t i.i) e fun i v=>X i.i v i.j):
    b.Spot t e fun i v=>S (X i v) (n i):=by
  obtain ⟨x,u,h⟩:=a.supply
  let y i j:=if l:j<n i then x ⟨i,j,l⟩ else fun _=>0
  have w:(b.scan n).Ink (fun i=>t i.i) (fun i=>y i.i i.j):=by
    have e:(fun i:During n=>y i.i i.j)=x:=funext fun i=>dite_eq_left i.hj
    rw [e];exact u
  refine ⟨k,p,_,Ink.sum k d y w,fun i v b=>?_⟩
  rw [collected]
  exact S_congr fun j u=>by rw [show y i j=x ⟨i,j,u⟩ from dite_eq_left u];exact h _ _ b
theorem pow (a:b.Spot t e x)(j:b.PolyWord d):b.Spot t e fun i v=>(x i v)^d i:=by
  obtain ⟨A,u,h⟩:=a.supply
  refine ⟨a.degree,a.pos,_,Ink.prod a.degree j (fun i _=>A i) (u.move (PolyReads.scan b d)),fun i v b=>?_⟩
  rw [folded (a.pos i) b.root]
  have g (l:Nat):P (fun _=>Phase.val (t i) v (A i)) l=x i v^l:=by
    induction l with
    | zero=>rw [unit,pow_zero]
    | succ l ih=>rw [times,ih,h _ _ b,pow_succ]
  exact g _
theorem inv [Quarter] [PhaseLaw] [Venue.Char0] (a:b.Spot t false x)(H:b.Alphabet r l t)
    (nz:∀i v,v^t i=1→x i v≠0):b.Spot t true fun i v=>(x i v)⁻¹:=by
  obtain ⟨A,u,h⟩:=a.supply
  have reg i:Regular (t i) (A i):=fun v w=>by rw [h _ _ w];exact nz _ _ w
  exact ⟨a.degree,a.pos,_,u.inverted H reg,fun i v b=>by rw [Sheet.inverted (H.safe i) (H.order i) b (reg i),h _ _ b.root]⟩
end Spot
end
section
open Dual SumRing Venue
variable [F:Venue] {m e:Bool} {ι κ:Type u} {b:Bench m ι} {q:Bench m κ}{f:κ→ι}
  {l t n d:ι→Nat}{r:ι→Axes}{x y:ι→F.K→Line}{z:ι→F.K→F.K}
def Rays (b:Bench m ι)(t:ι→Nat)(e:Bool)(X:ι→F.K→Line):Prop:=
  ∀⦃κ:Type u⦄⦃q:Bench m κ⦄⦃f:κ→ι⦄⦃j:κ→Nat⦄,q.PolyReads b f→q.PolyWord j→
    q.Spot (fun i=>t (f i)) e (fun i v=>X (f i) v (j i))
namespace Rays
theorem constant (a:b.Spot t e z):b.Rays t e fun i v _=>z i v:=fun _ _ _ _ g _=>a.move g
theorem scalars (k:b.PolyWord t)(p:∀i,0<t i){c:ι→Line}(a:b.LineComputes c):
    b.Rays t e fun i _=>c i:=fun _ _ _ _ g j=>Spot.constant (draw g k) (fun _=>p _) (a _ _ _ _ g j)
theorem one (k:b.PolyWord t)(p:∀i,0<t i):b.Rays t e fun _ _ _=>1:=constant (Spot.constant k p Can.one)
theorem move (a:b.Rays t e x)(g:q.PolyReads b f):q.Rays (fun i=>t (f i)) e (fun i=>x (f i)):=
  fun _ _ _ _ h=>a (h.next g)
theorem add (a:b.Rays t e x)(c:b.Rays t e y):b.Rays t e fun i v j=>x i v j+y i v j:=
  fun _ _ _ _ g j=>(a g j).add (c g j)
theorem sub (a:b.Rays t e x)(c:b.Rays t e y):b.Rays t e fun i v j=>x i v j-y i v j:=
  fun _ _ _ _ g j=>(a g j).sub (c g j)
theorem mul (a:b.Rays t e x)(c:b.Rays t e y):b.Rays t e fun i v j=>x i v j*y i v j:=
  fun _ _ _ _ g j=>(a g j).mul (c g j)
theorem neg (a:b.Rays t e x):b.Rays t e fun i v j=> -x i v j:=fun _ _ _ _ g j=>(a g j).neg
theorem restrict (a:b.Rays t false x):b.Rays t true x:=fun _ _ _ _ g j=>(a g j).restrict
theorem inv [Quarter] [PhaseLaw] [Venue.Char0] (a:b.Rays t false x)(H:b.Alphabet r l t)
    (nz:∀i v,v^t i=1→∀j,x i v j≠0):b.Rays t true fun i v j=>(x i v j)⁻¹:=
  fun _ _ _ _ g j=>(a g j).inv (H.move g) fun _ _ h=>nz _ _ h _
theorem reword (a:b.Rays t false x) (h:∀i v,v^t i=1→∀j,x i v j=y i v j):b.Rays t false y:=
  fun _ _ _ _ g j=>(a g j).congr fun _ _ l=>h _ _ l _
theorem powers (a:b.Spot t e z):b.Rays t e fun i v j=>z i v^j:=fun _ _ _ _ g j=>(a.move g).pow j
theorem chirp (a:b.Spot t e z):b.Rays t e fun i v=>Spectral.chirp (z i v):=
  fun _ _ _ _ g j=>(a.move g).pow (j.mul j)
theorem freq (a:b.Rays t false x)(d:b.PolyWord n)(y:b.Spot t false z):
    b.Rays t false fun i v=>Spectral.freq (n i) (z i v) (x i v):=by
  intro κ q f j g h
  let p:=PolyReads.scan q (fun i=>n (f i))
  let e:=p.next g
  have k:=draw g d
  have w:=scanIndex k
  exact Spot.sum (draw g y.degree) (fun _=>y.pos _) k _
    (((y.move e).pow ((draw p h).mul w)).mul (a e w))
end Rays
end
end
end OAI.PowerSaving.RAM.Bench

namespace OAI.PowerSaving.AxisTensor
open RAM DigitArith ReelKit PowBlock SumRing Venue Spectral
open Nat (le_refl le_of_lt le_trans lt_of_lt_of_le mod_lt two_pow_pos)
noncomputable section
variable [F:Venue]
def mates (_n:Nat)(s:Stroke)(i:Nat):PowBlock:=
  let j:=s.partner i
  ⟨min i j,less j i,extra i j,seats i j,fun k=>if k=0 then i else j⟩
omit F in
theorem mates_safe {n d:Nat}{s:Stroke}(p:2^d≤n)(u:1≤d)(a:s.Sound n):PowBlockCover n d (mates n s):=by
  refine ⟨p,mass a.bdp a.pair,fun i h=>Nat.lt_of_le_of_lt (Nat.min_le_left ..) h,?_,?_,?_,?_⟩
  · intro i _
    rcases Nat.lt_trichotomy i (s.partner i) with e|e|e
    · simp [mates,less,seats,Nat.min_eq_left (le_of_lt e),e,Nat.not_lt.mpr (le_of_lt e)]
    · simp [mates,less,seats,←e]
    · simp [mates,less,seats,Nat.min_eq_right (le_of_lt e),e,a.pair,Nat.not_lt.mpr (le_of_lt e)]
  · intro i _
    simp only [mates,extra,less]
    split <;> split <;> omega
  · intro i _
    simp only [mates,extra,seats,less]
    split <;> split <;> first|decide|omega
  · intro i h k _
    simp only [mates];split;exact h;exact a.bdp _ h
theorem mate_action {n i:Nat}{s:Stroke}(p:s.Sound n)(_h:i<n)(x:Line):
    act (mates n s) x i=s.applyC x i:=by
  have q (y:Line):
      blockRipple 1 y 0=y 0+y 1 ∧ blockRipple 1 y 1=y 0-y 1:=by
    simp [blockRipple,idxApply,next,Venue.start,plus_zero,blockRippleMat,Pro8.Shear.chi,Venue.times,Venue.unit,
      one_mul,neg_mul,Lean.Grind.Ring.sub_eq_add_neg]
  rcases Nat.lt_trichotomy i (s.partner i) with e|e|e
  · simp [act,mates,sample,less,extra,Stroke.applyC,Nat.min_eq_left (le_of_lt e),e,Ne.symm (Nat.ne_of_lt e),
      Nat.not_lt.mpr (le_of_lt e),fun y=>(q y).1]
  · simp [act,mates,sample,less,extra,Stroke.applyC,←e,blockRipple,idxApply,next,Venue.start,
      plus_zero,blockRippleMat,Pro8.Shear.chi,Venue.unit,one_mul]
  · simp [act,mates,sample,less,extra,Stroke.applyC,p.pair,Nat.min_eq_right (le_of_lt e),e,(Nat.ne_of_lt e),
      Nat.not_lt.mpr (le_of_lt e),fun y=>(q y).2]
end
end OAI.PowerSaving.AxisTensor
namespace OAI.PowerSaving.RAM.Bench
open AxisTensor DigitArith ReelKit PowBlock SumRing Venue Spectral Festival Ty
open Nat (le_refl le_of_lt le_trans lt_of_lt_of_le mod_lt two_pow_pos)
noncomputable section
universe u
section
variable [F:Venue] {m:Bool} {ι κ:Type u} {b:Bench m ι} {q:Bench m κ}{f:κ→ι}
  {l t n d a j k:ι→Nat}{w v:ι→Festival}{x y:ι→F.K→Line→Line}
structure Stock (b:Bench m ι)(t n:ι→Nat)(w:ι→Festival):Prop where
  time:b.PolyWord fun i=>(w i).beats
  span:b.PolyWord n
  row:(b.scan (fun i=>(w i).beats)).Computes (Ty.a columnTy) fun i=>
    Tape.tab (n i.i) (header (t i.i) ((w i.i).atBeat i.j))
namespace Stock
theorem rows (h:b.Stock t n w):b.Computes rollTy fun i=>roll (t i) (n i) (w i):=
  tab (t:=Ty.a columnTy) h.time (fun i j=>Tape.tab (n i) (header (t i) ((w i).atBeat j))) h.row
theorem read {j:κ→Nat}(h:b.Stock t n w)(g:q.PolyReads b f)(p:q.PolyWord j)(e:∀i,j i<(w (f i)).beats):
    q.Computes (Ty.a columnTy) fun i=>Tape.tab (n (f i)) (header (t (f i)) ((w (f i)).atBeat (j i))):=
  pull (g.select (f:=fun i=>⟨f i,j i,e i⟩) p.dry) h.row
theorem stack (h:b.Stock t n w)(g:b.Stock t n v):
    b.Stock t n (fun i=>(w i).stack (v i)):=by
  have L:=h.time.add g.time
  refine ⟨L,h.span,?_⟩
  let E:=PolyReads.scan b (fun i=>(w i).beats+(v i).beats)
  have p:=scanIndex L
  have d:=Decides.lt p (draw E h.time)
  refine (branchM (t:=Ty.a columnTy)
    (x:=fun i=>Tape.tab (n i.i) (header (t i.i) ((w i.i).atBeat i.j)))
    (y:=fun i=>Tape.tab (n i.i) (header (t i.i) ((v i.i).atBeat (i.j-(w i.i).beats)))) d
    (h.read E.res (draw (restricted _ _) p) fun i=>i.2)
    (g.read E.res (draw (restricted _ _) (p.sub (draw E h.time))) fun i=>
      Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt i.2) i.val.hj)).congr ?_
  intro i
  simp only [Festival.stack]
  split <;>rfl
end Stock
def Staged (b:Bench m ι)(t n d a:ι→Nat)(X:ι→F.K→Line→Line):Prop:=
  ∃w:ι→Festival,b.Stock t n w ∧ (∀i,Festival.sound (n i) (a i) (w i)) ∧ (∀i,(w i).beats=d i) ∧
    ∀i v,PrimRoot v (t i)→∀x y:Line,(∀j<n i,x j=y j)→∀j<n i,(w i).go (t i) v x j=X i v y j
theorem Staged.stack (h:b.Staged t n d a x)(g:b.Staged t n l a y):
    b.Staged t n (fun i=>d i+l i) a fun i v r=>y i v (x i v r):=by
  obtain ⟨p,u,F,H,A⟩:=h;obtain ⟨q,w,G,J,B⟩:=g
  refine ⟨_,u.stack w,fun i=>(F i).stack (G i),fun i=>by simp only [Festival.stack,H,J],?_⟩
  intro i v e X Y k j s;rw [go_stack];exact B _ _ e _ _ (A _ _ e _ _ k) j s
theorem Staged.rewrite (h:b.Staged t n d a x)(e:∀i,d i=l i)
    (r:∀i v,PrimRoot v (t i)→∀X j,j<n i→x i v X j=y i v X j):b.Staged t n l a y:=by
  obtain ⟨p,u,F,H,A⟩:=h
  exact ⟨p,u,F,fun i=>(H i).trans (e i),fun i v g X Y y j w=>(A _ _ g _ _ y j w).trans (r i v g Y j w)⟩
end
section
variable [F:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {s:ι→Stroke}
  {l t n d a j k:ι→Nat}
theorem mates_paid (_w:b.PolyWord n)(x:b.PolyWord j)(y:b.PolyWord fun i=>(s i).partner (j i))
    (_q:∀i,j i<n i):b.Computes blockCellTy fun i=>blockCell (mates (n i) (s i) (j i)):=by
  have p:=x.cmp y
  have r:=y.cmp x
  have l:=((WordIn.wc 1).add p).sub r
  let g:=PolyReads.scan b (fun i=>seats (j i) ((s i).partner (j i)))
  have v:=tab (t:=Ty.w) l (fun i k=>if k=0 then j i else (s i).partner (j i))
    (iteN (Decides.eq (scanIndex l) (.wc 0)) (draw g x) (draw g y)).dry
  exact ((x.minimum y).dry.pair r.dry).pair ((p.add r).dry.pair v)
end
end
end OAI.PowerSaving.RAM.Bench

open Nat (add_le_add div_le_self div_lt_iff_lt_mul le_add_left le_add_right le_of_eq le_of_lt
  le_of_lt_succ le_refl le_trans log2_self_le lt_of_le_of_lt lt_of_lt_of_le mod_lt mul_le_mul_left
  mul_le_mul_right mul_pos mul_two ne_of_gt pow_le_pow_left sub_add_cancel sub_le two_pow_pos
  zero_le)
section
open OAI.PowerSaving.RAM.SumRing
section
open OAI.PowerSaving.RAM Venue Lean.Grind Semiring CommSemiring Field

namespace OAI.PowerSaving.ReelKit.PlainAxis
open ReelKit Reel Stroke Spectral
noncomputable section
variable [F:Venue]
section
set_option maxHeartbeats 1200000
variable {m n d:Nat} {r z c:F.K}
variable {w i j:Nat}
def mark (n i:Nat):F.K:=if i<n then -1 else 1
def heel (n:Nat) (z:F.K):Line:=fun i=>if i<n then (chirp z i)⁻¹ else 0
def wing (w n:Nat) (z:F.K):Line:=fun i=>heel n z (w-i)
def seam (w n:Nat) (r z:F.K):Line:=fun i=>(r^i)⁻¹*(wing w n z i-heel n z i)
def amp (c:F.K) (h:Line):Line:=fun i=>(2:F.K)⁻¹*c*h i
theorem slip (hr:PrimRoot r (w+w)) (hj:j<w) (i:Nat):
    r^i*((r^(predAt w i j))⁻¹*(r⁻¹)^j)=if j≤i then 1 else -1:=by
  have nz:=hr.ne_zero (by omega)
  rw [invPower,←inv_mul,←pow_add,predAt]
  split
  next p=> rw [sub_add_cancel p,mul_inv_cancel (pow_nz nz _)]
  next=>
    have u:=hr.pow_of_dvd (show w≠0 by omega) ⟨2,(mul_two w).symm⟩
    rw [←Nat.two_mul,Nat.mul_div_cancel 2 (by omega:0<w)] at u
    rw [sub_add_cancel (by omega:j≤i+w)]
    apply cancel (pow_nz nz (i+w))
    rw [mul_comm (r^(i+w)),mul_assoc,inv_mul_cancel (pow_nz nz _),mul_one,pow_add,
      u.eq_neg_one_of_two_right,mul_neg,mul_one,mul_neg,mul_one,opp]

theorem trace (hr:PrimRoot r (w+w)) (hn:n≤w) (hi:i<w) (hj:j<w) (z:F.K) :
    let u:=predAt w i j
    heel n z u+mark n i*(r^i*(seam w n r z u*r⁻¹^j))+mark n i*(wing w n z u*mark n j)=
      if i<n ∧ j<n then 2*chirpFilter n (w+w) z (predAt (w+w) i j) else 0:=by
  intro u
  have l (a b:F.K):a+(b-a)=b:=(add_comm ..).trans (minus_plus ..)
  have h (a b:F.K):a+ -(b-a)+b=2*a:=by rw [oppminus,add_assoc,minus_plus,twomul]
  rw [seam,mul_assoc ((r^u)⁻¹),mul_comm (_-_) (r⁻¹^j),←mul_assoc ((r^u)⁻¹),←mul_assoc (r^i),slip hr hj]
  by_cases a:i<n <;> by_cases b:j<n <;> by_cases p:j≤i <;> first | omega |
    simp only [mark,a,b,p,and_self,true_and,false_and,↓reduceIte,neg_mul,mul_neg,one_mul,mul_one,
      opp,h,l,←twomul,AddCommGroup.add_neg_cancel]
  · simp only [u,predAt,ite_eq_left p,heel,chirpFilter,chirpDist,ite_eq_left (by omega:i-j<n)]
  · simp only [u,predAt,ite_eq_right p,wing,heel,chirpFilter,chirpDist,
      ite_eq_right (by omega:¬i+(w+w)-j<n),show w+w-(i+(w+w)-j)=w-(i+w-j) by omega,ite_eq_left (by omega:w-(i+w-j)<n)]
  · simp only [u,predAt,ite_eq_left p,wing,heel,ite_eq_right (by omega:¬w-(i-j)<n),mul_zero]
  · simp only [u,predAt,ite_eq_right p,heel,ite_eq_right (by omega:¬i+w-j<n),mul_zero]
theorem braid [Venue.Char0] (hr:PrimRoot r (w+w)) (hn:n≤w) (hi:i<w) (z c:F.K) (x:Line) :
    cyclic w (amp c (heel n z)) x i+
      mark n i*(r^i*cyclic w (amp c (seam w n r z)) (fun j=>r⁻¹^j*x j) i)+
      mark n i*cyclic w (amp c (wing w n z)) (fun j=>mark n j*x j) i=
    if i<n then c*S (fun j=>chirpFilter n (w+w) z (predAt (w+w) i j)*x j) n else 0:=by
  simp only [cyclic,amp,S_lmul,←S_add]
  let q j:=c*(chirpFilter n (w+w) z (predAt (w+w) i j)*x j)
  let T:=fun j=>if i<n ∧ j<n then q j else 0
  apply Eq.trans (b:=S T w)
  · refine S_congr ?_
    intro j hj
    let u:=predAt w i j
    let G:=heel n z u+mark n i*(r^i*(seam w n r z u*r⁻¹^j))+mark n i*(wing w n z u*mark n j)
    refine Eq.trans (b:=(2:F.K)⁻¹*c*G*x j) ?_ ?_
    · simp only [G,u,left_distrib,right_distrib];congr 1
      · congr 1 <;> ac_rfl
      · ac_rfl
    · have e:G=_:=trace hr hn hi hj z
      rw [e]
      unfold T q;split
      next=>rw [mul_assoc (2⁻¹:F.K),mul_left_comm c,←mul_assoc,inv_mul_cancel two_ne_zero,one_mul,mul_assoc]
      next=>rw [mul_zero,zero_mul]
  · split
    next a=>simpa only [T,a,true_and] using range_pad n w hn q
    next a=>simpa only [T,a,false_and,↓reduceIte] using S_zero w

variable [Quarter] [Dual]
def Layer (m w:Nat)(o:Bool)(T:Line→Line→Line):Prop:=∀f x,∀{k},k<m→
    rail m o (T f x) k=rail m o x k ∧
    (rail m (!o) (T f x) k=if k<w then rail m (!o) x k+cyclic w f (rail m o x) k else rail m (!o) x k)
def sendSail (w:Nat)(r z c:F.K)(m n:Nat)(o:Bool)(A B:Line→Line→Line)(x:Line):Line:=
  let t:=gate m w o false (fun i=>r⁻¹^i) (fun i=>mark n i*r⁻¹^i)
  let u:=gate m w o false (fun i=>mark n i*r^i) (fun i=>r^i)
  B (amp c (wing w n z)) (u (A (amp c (seam w n r z)) (t (A (amp c (heel n z)) x))))
omit [Quarter] [Dual] in
theorem sail_read [Venue.Char0] (hr:PrimRoot r (w+w)) (hn:n≤w)(fit:w≤m)(hx:0<w)
    {D U:Line→Line→Line} {o:Bool} (C:Layer m w o D) (tail:Layer m w o U)
    (z c:F.K)(x:Line)(hi:i<m) :
    let y:=sendSail w r z c m n o D U x
    rail m o y i=mark n i*rail m o x i ∧
    rail m (!o) y i=mark n i*(rail m (!o) x i+
      if i<n then c*S (fun j=>chirpFilter n (w+w) z (predAt (w+w) i j)*rail m o x j) n else 0):=by
  have P (f g X:Line) {k:Nat} (e:k<m):=gate_read fit o false f g X e
  have E (j:Nat):r^j*r⁻¹^j=1:=by
    rw [invPower,mul_inv_cancel (pow_nz (hr.ne_zero (by omega)) _)]
  have A (j:Nat):mark n j*(mark n j:F.K)=1:=by
    unfold mark;split <;>simp only [neg_mul,mul_neg,one_mul,opp]
  simp only [sendSail,(tail _ _ hi).1,(tail _ _ hi).2,(C _ _ hi).1,(C _ _ hi).2,(P _ _ _ hi).1,(P _ _ _ hi).2,mix,Bool.false_eq_true,↓reduceIte]
  by_cases h:i<w
  · rw [←braid hr hn h z c (rail m o x)]
    have u (j:Nat):mark n j*r^j*r⁻¹^j=mark n j:=by rw [mul_assoc,E,mul_one]
    have v:r^i*mark n i*r⁻¹^i=mark n i:=by rw [mul_comm (r^i),u]
    have e {a b f:Line} (g:∀k<w,a k=b k):cyclic (w) f a i=cyclic (w) f b i:=
      S_congr fun k hk=>congrArg (_ * ·) (g _ hk)
    have q (j:Nat) (hj:j<w):=lt_of_lt_of_le hj fit
    simp only [ite_eq_left h,left_distrib,←mul_assoc,u,v,A,one_mul,true_and,←add_assoc]
    congr 1
    · congr 1
      congr 1
      apply e;intro j hj
      simp only [(P _ _ _ (q _ hj)).1,ite_eq_left hj,mix,Bool.false_eq_true,↓reduceIte,(C _ _ (q _ hj)).1]
    · apply e;intro j hj
      simp only [(P _ _ _ (q _ hj)).1,ite_eq_left hj,mix,Bool.false_eq_true,↓reduceIte,(C _ _ (q _ hj)).1,←mul_assoc,u]
  · have v:¬i<n:=by omega
    simp only [h,v,↓reduceIte,mark,one_mul,add_zero,and_self]
def Adds (m n:Nat) (o:Bool) (A:Line→Line) (f:Line→Line):Prop:=∀x k,k<m→
    let y:=A x
    rail m o y k=rail m o x k ∧
    (rail m (!o) y k=if k<n then rail m (!o) x k+f (rail m o x) k else rail m (!o) x k)

def sendPlait (w:Nat)(r z c:F.K)(m n:Nat)(o:Bool)(A B:Line→Line→Line)(x:Line):Line:=
  (gate m n o false (fun i=> -chirp z⁻¹ i) (fun i=> -chirp z i))
    (sendSail w r z c m n o A B ((gate m n o false (chirp z) (chirp z⁻¹)) x))
omit [Quarter] [Dual] in
theorem send_adds [Venue.Char0] (hr:PrimRoot r (w+w)) (hn:n≤w) (fit:w≤m)
    (hx:0<w)(hz:z≠0){o:Bool}{A B:Line→Line→Line}(C:Layer m w o A)(T:Layer m w o B):
    Adds m n o (sendPlait w r z c m n o A B) (fun x i=>c*freq n (z^2) x i):=by
  intro x j hj
  let X:=(gate m n o false (chirp z) (chirp z⁻¹)) x
  have g (f a y:Line) {k:Nat} (e:k<m):=gate_read (le_trans hn fit) o false f a y e
  have t:=sail_read hr hn fit hx C T z c X hj
  unfold X at t
  simp only [sendPlait,(g _ _ _ hj).1,(g _ _ _ hj).2,t.1,t.2,mark,mix,Bool.false_eq_true,↓reduceIte]
  by_cases a:j<n
  · have nz:chirp z j≠0:=pow_nz hz _
    have q:chirp z⁻¹ j=(chirp z j)⁻¹:=invPower ..
    have E : chirp z j * S (fun k=>chirpFilter n (w+w) z (predAt (w+w) j k)*rail m o X k) n=
        freq n (z^2) (rail m o x) j:=by
      rw [S_lmul]
      refine S_congr fun k hk=>?_
      unfold X
      rw [(g _ _ _ (lt_of_lt_of_le hk (le_trans hn fit))).1,ite_eq_left hk,←chirp_pair hz
        (show 2*n≤w+w by omega) a hk]
      simp only [mix,Bool.false_eq_true,↓reduceIte,mul_assoc]
    simp only [a,↓reduceIte,neg_mul,mul_neg,opp,one_mul,q]
    rw [←mul_assoc,inv_mul_cancel nz,one_mul,left_distrib,←mul_assoc,mul_inv_cancel nz,one_mul,mul_left_comm _ c,E]
    exact ⟨rfl,rfl⟩
  · simp only [a,↓reduceIte,one_mul,add_zero,and_self]
def exitIx (m n j:Nat) :=
  if j<n then m+negFiberIndex n j else if m≤j ∧ j<m+n then j-m else j
def exitGain (n j:Nat) : F.K := if j<n then -(Nat.cast n:F.K) else 1
def unwind (m n:Nat) (x:Line) : Line := fun i=>exitGain n i*x (exitIx m n i)

def Pairing (m n:Nat) (z:F.K) (A:Line→Line):Prop:=∀x {b k:Nat},b<2→k<m→
    unwind m n (A x) (b*m+k)=if k<n then freq n (z^2) (fun i=>x (b*m+i)) k else x (b*m+k)

omit [Dual] [Quarter] in
theorem drive_pair [Venue.Char0] {T G:Line→Line}
    (hw:PrimRoot (z^2) n) (fit:n≤m)
    (ff:Adds m n true T (fun x i=>1*freq n (z^2) x i))
    (gg:Adds m n false G (fun x i=>-(Nat.cast n:F.K)⁻¹*freq n (z⁻¹^2) x i)) :
    Pairing m n z (fun x=>T (G (T x))) := by
  intro x b k hb hk
  dsimp only [Adds] at ff gg
  have first (i:Nat) (hi:i<n) :
      rail m false (T x) i=rail m false x i+freq n (z^2) (rail m true x) i := by
    simpa only [Bool.not_true,hi,↓reduceIte,one_mul] using (ff x i (lt_of_lt_of_le hi fit)).2
  have second (i:Nat) (hi:i<n) :
      rail m true (G (T x)) i=-(Nat.cast n:F.K)⁻¹*freq n (z^2)⁻¹ (rail m false x) i := by
    have l:=lt_of_lt_of_le hi fit
    have E:=(gg (T x) i l).2
    rw [Bool.not_false,ite_eq_left hi,(ff x i l).1,invPower,freq_congr first,freq_add'] at E
    simp only [E,left_distrib,Ring.neg_mul,freq_inv hw (rail m true x) i hi]
    rw [add_comm,add_assoc,Ring.neg_add_cancel,add_zero]
  have u:¬m+k<n:=by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (le_of_lt_succ hb) with h|h
  · simp only [h,Nat.zero_mul,Nat.zero_add,unwind,exitGain,exitIx,Nat.not_le.mpr hk,false_and,↓reduceIte]
    split
    next p=>
      have r:=negFiberIndex_lt p
      rw [show (T (G (T x))) (m+negFiberIndex n k)=_ from
        (ff _ _ (lt_of_lt_of_le r fit)).1,second _ r,freq_inverse_flip hw _ _ p]
      have nz:(Nat.cast n:F.K)≠0:=cast_nz.mpr (Nat.ne_zero_of_lt p)
      rw [←mul_assoc,Ring.neg_mul,Ring.mul_neg,AddCommGroup.neg_neg,mul_inv_cancel nz,one_mul];rfl
    next p=>
      exact (one_mul _).trans (((ff _ k hk).2.trans (ite_eq_right p)).trans
        ((gg _ k hk).1.trans ((ff _ k hk).2.trans (ite_eq_right p))))
  simp only [h,Nat.one_mul,unwind,exitGain,exitIx,u,le_add_right,Nat.add_lt_add_iff_left,
    true_and,↓reduceIte,one_mul,Nat.add_sub_cancel_left]
  split
  next p=>
    have inv:=freq_inv hw.inv (rail m false x) k p
    rw [inv_inv] at inv
    have E:=(ff (G (T x)) k hk).2
    rw [Bool.not_true,ite_eq_left p,freq_congr second,freq_const_mul,(gg _ k hk).1,first k p,
      one_mul,Ring.neg_mul,inv,add_comm (rail m false x k),add_assoc,AddCommGroup.add_neg_cancel,add_zero] at E
    exact E
  next p=>exact (ff _ k hk).1.trans (((gg _ k hk).2.trans (ite_eq_right p)).trans (ff _ k hk).1)
end

section

def rowPull (a s j:Nat) := let m:=a*s; j/m*m+(j%m+s)%m

def pulley (a s n:Nat):Stroke:=⟨exitIx (a*s) n ∘ rowPull a s,id⟩
def motor (a s n:Nat):Line→Line:=(pulley a s n).send (exitGain n ∘ rowPull a s)
omit F in
theorem motor_sound {a s n:Nat} (h:n≤s) :
    (pulley a s n).Sound (2*a*s) := by
  refine ⟨?_,fun _ e=>e,fun _=>rfl⟩
  intro j hj
  rw [Nat.mul_assoc] at hj ⊢
  have hm:=Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hj)
  have hn:=le_trans h (Nat.le_mul_of_pos_left s (Nat.pos_of_mul_pos_right hm))
  have t:rowPull a s j<2*(a*s) :=
    DigitArith.lt_join ((div_lt_iff_lt_mul hm).2 hj) (mod_lt _ hm)
  simp only [pulley,Function.comp_apply,exitIx]
  split
  next p => have e:=negFiberIndex_lt p;omega
  split <;> omega
theorem motor_go {a s n j:Nat} (x:Line) (_hj:j<2*a*s) :
    motor a s n x j=unwind (a*s) n x (rowPull a s j) := by
  simp only [motor,pulley,send,applyC,id_eq,↓reduceIte,Function.comp_apply]; rfl

end
end
end OAI.PowerSaving.ReelKit.PlainAxis

namespace OAI.PowerSaving.AxisTensor
open ReelKit ReelKit.Reel Spectral
noncomputable section
variable [F:Venue]

def groupDepth (D : Nat) := 2*(18*D+31)
open DigitArith
def turn (r:Axes) (l s:Nat) (z x:Line) : Line := fun i=>
  idxApply (extent r l) (axisKron r (fun j=>powMat (z j)) l)
    (fun j=>x (i%s*extent r l+j)) (i/s)
theorem turns (r:Axes) (a b:Nat) (z x:Line) (i:Nat):
    turn r a (extent (shiftedAxes r a) b) z
      (turn (shiftedAxes r a) b (extent r a) (fun j=>z (a+j)) x) i =
    idxApply (extent r (a+b)) (axisKron r (fun j=>powMat (z j)) (a+b)) x i := by
  simp only [turn,idxApply]
  rw [extent_append,Venue.blocks]
  refine S_congr fun j hj=>?_
  simp only [div_join hj,mod_join hj,S_lmul]
  exact S_congr fun k hk=>by simp only [axisKron_split,div_join hk,mod_join hk,mul_assoc]
end
end OAI.PowerSaving.AxisTensor


namespace OAI.PowerSaving.RAM.Bench
open ReelKit ReelKit.Reel ReelKit.Stroke Spectral  Ty
noncomputable section
universe U
section
open Dual
variable [F:Venue]
variable {ι : Type U} {m : Bool} {c : Bench m ι}

open PlainAxis
theorem RootData.flip {D:ι→Nat} {r:ι→F.K} (hr:c.RootData D r):
    c.RootData D fun i=>(r i)⁻¹:=
  ⟨hr.1,hr.2.1,(hr.2.2.1.inv fun i _=>pow_nz (hr.2.2.2 i) _).congr fun _ _=>(invPower ..).symm,
    fun i e=>hr.2.2.2 i (inv_eq_zero_iff.mp e)⟩
theorem RootData.double {D:ι→Nat} {r:ι→F.K} (hr:c.RootData D r):
    c.RootData D fun i=>(r i)^2:=
  ⟨hr.1,hr.2.1,(hr.2.2.1.mul hr.2.2.1).congr fun _ _=>by simp only [pow_two,mul_pow],
    fun i=>pow_nz (hr.2.2.2 i) _⟩
end
end
end OAI.PowerSaving.RAM.Bench
end
end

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
  have e:0<t i:=p i
  have nz:v≠0:=by
    generalize t i=a at e w
    cases a with
    | zero=>contradiction
    | succ a=>intro u;rw [pow_succ,u,mul_zero] at w;exact zero_ne_one w
  apply cancel nz
  rw [mul_inv_cancel nz,mul_comm,←pow_succ,Nat.sub_add_cancel e,w]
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
open Nat (ne_of_gt le_refl le_of_lt le_trans lt_of_lt_of_le mod_lt two_pow_pos)
variable [F:Venue] [Quarter] [Dual] [Reflect] [PhaseLaw] [Venue.Char0]
  {m:Bool} {ι:Type u} {b:Bench m ι} {l t n d s:ι→Nat}{r:ι→Axes}{z:ι→F.K→F.K}
  {root:ι→F.K}
def Hall.allLanes (n:Nat)(z:F.K)(x:Line):Line:=fun j=>freq n z (fun k=>x (j/n*n+k)) (j%n)
end

section
open DigitArith ReelKit Ty Spectral SumRing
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
    have splitJ {a b c d p:Nat} (hc:c<p) (hd:d<p) (e:a*p+c=b*p+d):a=b ∧ c=d:=by
      simpa only [div_join hc,div_join hd,mod_join hc,mod_join hd] using
        And.intro (congrArg (·/p) e) (congrArg (·%p) e)
    simp only [groove,Prod.mk.injEq,lanes] at e
    have d (i:Nat):=(mod_lt (groove J r i k (x/r k)).1 p)
    obtain ⟨a,b⟩:=splitJ (lt_join (d y) (h.mod_lt x))
      (lt_join (mod_lt _ p) (h.mod_lt u)) e.2
    obtain ⟨c,d⟩:=splitJ (h.mod_lt x) (h.mod_lt u) b
    obtain ⟨f,g⟩:=ih (h.cut k.le_succ) (y:=y) (v:=v) (h.div_lt hx) (h.div_lt hu)
      (Prod.ext (by rw [←Nat.div_add_mod (groove J r y k (x/r k)).1 J,←Nat.div_add_mod (groove J r v k (u/r k)).1 J,e.1,c]) a)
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
def ray4 (r:Axes)(l:Nat)(z x:Line):Line:=idxApply (extent (Parcel.lanes 4 r) l) (axisKron (Parcel.lanes 4 r) (sheet4 r z) l) x
theorem chart_change {r:Axes}{l:Nat}(h:Splits r l) {u v:Nat→IdxMat}
    (e:∀j<l,∀i<r j,∀k<r j,u j i k=v j i k) (i k:Nat) (hi:i<extent r l)(hk:k<extent r l):
    axisKron r u l i k=axisKron r v l i k:=by
  induction l generalizing i k with
  | zero=>rfl
  | succ m ih=>
    simp only [axisKron,ih (h.cut m.le_succ) (fun j hj=>e j (Nat.lt_succ_of_lt hj)) _ _
      (h.div_lt hi) (h.div_lt hk),e _ m.lt_succ_self _ (h.mod_lt i) _ (h.mod_lt k)]
end
theorem AxisCtx.wide (h:b.AxisCtx l r)(k:Small b.size (fun i=>4^l i)):
    b.AxisCtx l (fun i=>Parcel.lanes 4 (r i)):=
  ⟨h.high,fun i j u=>(h.good i j u).via (Nat.le_mul_of_pos_left _ (by decide)),
   (k.mul h.span).mono fun i=>le_of_eq (Parcel.lanes_extent ..), (WordIn.wc 4).mul h.part⟩
theorem Staged.rays {z:ι→F.K→Line} (h:b.AxisCtx l r) (k:b.FreeWord t)(pt:∀i,0<t i)
    (C:Small b.size (fun i=>4^l i))(D:b.PolyWord d)
    (leaf:(b.scan l).Staged (fun i=>t i.i) (fun i=>4*r i.i i.j) (fun i=>d i.i) (fun _=>1)
      (fun i v=>Hall.allLanes (r i.i i.j) (z i.i v i.j))):
    b.Staged t (fun i=>extent (Parcel.lanes 4 (r i)) (l i)) d l (fun i v=>ray4 (r i) (l i) (z i v)):=by
  obtain ⟨u,s,g,j,e⟩:=leaf
  let f i y:=if p:y<l i then u ⟨i,y,p⟩ else Festival.tick Phase.idle
  have E i y (p:y<l i):f i y=u ⟨i,y,p⟩:=by simp [f,p]
  have B i:sync (Parcel.lanes 4 (r i)) (l i) (d i) 1 (f i):=by
    intro y hy;rw [E i y hy];exact ⟨g _,j _⟩
  have t0:(b.scan l).Stock (fun i=>t i.i) (fun i=>Parcel.lanes 4 (r i.i) i.j) (fun i=>f i.i i.j):=by
    rw [show (fun i:During l=>f i.i i.j)=u by funext i;exact E _ _ i.hj];exact s
  have H:=h.wide C
  refine ⟨_,Stock.weave H k D B t0,fun i=>by simpa only [Nat.mul_one] using (B i).cover (t i),fun _=>rfl,?_⟩
  intro i v hv x y xy a ha
  refine Eq.trans (columns (pt i) hv.pow_eq_one (H.good i) (B i) (le_refl _) x ha) ?_
  refine S_congr fun c hc=>?_ 
  rw [xy c hc];refine congrArg (· * y c) (chart_change (H.good _) ?_ a c ha hc)
  intro p hp w hw q _
  rw [Festival.sheet,E _ _ hp,←show (u ⟨i,p,hp⟩).beats=d i from j _]
  exact e ⟨i,p,hp⟩ v hv (fun b=>idxOne b q) (fun b=>idxOne b q) (fun _ _=>rfl) w hw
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
def slot (Q:Axes)(k u j:Nat):=if j%u<extent Q k then
  (groove 4 Q (j/u) k (back (extent Q k) (crtIndex Q k) (j%u))).2 else j%u*4^k+j/u
section
omit F
variable {Q:Axes}{k u:Nat} (H:CoprimeAxes Q k)
include H
theorem slot_low {q:Nat}(c:Nat)(hq:q<extent Q k)(e:extent Q k≤u):
    slot Q k u (c*u+crtIndex Q k q)=(groove 4 Q c k q).2:=by
  have A:=crtIndex_reloc H
  have h:=lt_of_lt_of_le (A.bd _ hq) e
  rw [slot,mod_join h,div_join h,ite_eq_left (A.bd _ hq),back_at A hq]
theorem slot_port (e:extent Q k≤u):AxisTensor.Port (4^k*u) (4^k*u) (slot Q k u):=by
  let M:=extent Q k
  let R:=4^k
  have p:=lt_of_lt_of_le H.good.extent_pos e
  have A:=crtIndex_reloc H
  have z:0<4:=by decide
  have a (i:Nat)(hi:i<R*u):i/u<R:=(div_lt_iff_lt_mul p).mpr hi
  have d (i:Nat)(hi:i<R*u):slot Q k u i<R*u ∧ (slot Q k u i<R*M ↔ i%u<M):=by
    unfold slot
    by_cases h:i%u<M
    · have L:=sit H.good z (i/u) (back_small A h)
      rw [lanes_extent] at L
      rw [ite_eq_left h]
      exact ⟨lt_of_lt_of_le L (mul_le_mul_left _ e),⟨fun _=>h,fun _=>L⟩⟩
    rw [ite_eq_right h,Nat.mul_comm R u,Nat.mul_comm R M]
    exact ⟨lt_join (mod_lt _ p) (a _ hi),iff_of_false
      (Nat.not_lt.mpr ((mul_le_mul_right _ (Nat.le_of_not_lt h)).via (le_add_right ..))) h⟩
  refine ⟨fun i h=>(d _ h).1,fun i hi j hj g=>?_⟩
  have t:i%u<M ↔ j%u<M:=by rw [←(d _ hi).2,←(d _ hj).2,g]
  have E:i/u=j/u ∧ i%u=j%u:=by
    unfold slot at g
    by_cases h:i%u<M
    · rw [ite_eq_left h,ite_eq_left (t.mp h)] at g
      obtain ⟨x,b,r⟩:=A.image h
      obtain ⟨y,c,s⟩:=A.image (t.mp h)
      rw [←r,←s,back_at A b,back_at A c] at g
      obtain ⟨q,f⟩:=apart H.good z b c (y:=i/u) (v:=j/u) (Prod.ext
        (by rw [carry,carry,Nat.div_eq_of_lt (a _ hi),Nat.div_eq_of_lt (a _ hj)]) g)
      exact ⟨q,by rw [←r,←s,f]⟩
    rw [ite_eq_right h,ite_eq_right (mt t.mpr h)] at g
    change i%u*R+i/u=j%u*R+j/u at g
    simpa only [mod_join (a _ hi),mod_join (a _ hj),div_join (a _ hi),div_join (a _ hj)] using
      And.intro (congrArg (·%R) g) (congrArg (·/R) g)
  rw [←Nat.div_add_mod i u,←Nat.div_add_mod j u,E.1,E.2]
end
theorem slotM (h:b.AxisCtx l r)(hc:∀i,CoprimeAxes (r i) (l i))
    (C:b.FreeWord (fun i=>4^l i))(W:b.FreeWord n)(e:∀i,extent (r i) (l i)≤n i):
    b.Computes (Ty.a Ty.w) fun i=>Tape.tab (4^l i*n i) (slot (r i) (l i) (n i)):=by
  let M i:=extent (r i) (l i)
  let V i:=4^l i*n i
  have m:b.PolyWord M:=⟨PolyCan.of_can h.width h.high.small,h.span⟩
  have U:=h.wide C.small
  let E0:=FreeReads.scan b (fun i=>4^l i)
  let L i y:=groove 4 (r i) y (l i)
  let A i y:=Tape.tab (M i) (L i y)
  let I i:=back (M i) (crtIndex (r i) (l i))
  let Z i:Cell (Ty.p (Ty.a (Ty.a (p Ty.w Ty.w))) (Ty.a Ty.w)):=(Tape.tab (4^l i) (A i),Tape.tab (M i) (I i))
  have f:=arrayM (t:=Ty.a (p Ty.w Ty.w)) (u:=fun i _=>M i) C A
    (grooveM (.wc 4) (fun _=>by decide) (h.transfer E0) (U.transfer E0) (scanIndex C))
  have G:=PolyCan.of_can f ((C.small.add (C.small.mul h.span)).mono fun i=>by rw [Bill.constant];exact le_refl _)
  have H:=backM m (PolyCan.of_can (h.crt_moves hc) h.span)
  let E:=FreeReads.extend b Z
  let T:=FreeReads.scan (b.extend _ Z) V
  let B:=T.next E
  have d:=((C.mul W).transfer E).grain b.size
  have x:=scanIndex d
  have j:=x.div ((W.transfer B).grain _)
  have y:=x.residue ((W.transfer B).grain _)
  have N:(b.extend _ Z).FreeWord M:=⟨(Can.second.snd.len m.small).toPoly _,m.small⟩
  have m':=(N.transfer T).grain (fun i=>b.size i.i)
  refine (Can.id.pair (G.pair H)).pipe (tab (t:=Ty.w) d _ (branchM (Decides.lt y m') ?_
    (pull (restricted _ _) ((y.mul ((C.transfer B).grain _)).add j).dry)))
  let P:=restricted ((b.extend _ Z).scan V) (fun i=>i.j%n i.i<M i.i)
  let J:={i:During V // i.j%n i.i<M i.i}
  have a:=Can.pick (ι:=J) (t:=Ty.w) (n:=fun i=>M i.val.i) (fun i=>I i.val.i)
    Can.first.snd.snd (draw P y).dry (fun i=>i.2)
  have c:=Can.pick (ι:=J) (t:=Ty.a (p Ty.w Ty.w)) (n:=fun i=>4^l i.val.i) (fun i=>A i.val.i)
    Can.first.snd.fst (draw P j).dry
    (fun i=>(div_lt_iff_lt_mul (lt_of_lt_of_le (h.good _).extent_pos (e _))).mpr i.val.hj)
  exact (Can.pick (ι:=J) (t:=p Ty.w Ty.w) (n:=fun i=>M i.val.i) (fun i=>L i.val.i (i.val.j/n i.val.i))
    c a (fun i=>back_small (crtIndex_reloc (hc _)) i.2)).snd
end
end
section
def multiple (m M:Nat)(z:F.K)(x:Line):Line:=fun j=>
  if j%m<M then freq M z (fun k=>x (j/m*m+k)) (j%m) else x j
theorem Staged.bunch {z:ι→F.K→F.K} (h:b.AxisCtx l r) (hc:∀i,CoprimeAxes (r i) (l i))
    (k:b.FreeWord t)(pt:∀i,0<t i)(C:b.FreeWord (fun i=>4^l i))(D:b.PolyWord d)
    (U:b.FreeWord n)(e:∀i,extent (r i) (l i)≤n i)
    (hz:∀i v,PrimRoot v (t i)→PrimRoot (z i v) (extent (r i) (l i)))
    (leaf:(b.scan l).Staged (fun i=>t i.i) (fun i=>4*r i.i i.j) (fun i=>d i.i) (fun _=>1)
      (fun i v=>Hall.allLanes (r i.i i.j) (axisRoot (z i.i v) (extent (r i.i) (l i.i)) (r i.i i.j)))):
    b.Staged t (fun i=>4^l i*n i) (fun i=>d i+2) l
      (fun i v=>multiple (n i) (extent (r i) (l i)) (z i v)):=by
  let M i:=extent (r i) (l i)
  let R i:=4^l i
  let V i:=R i*n i
  let f i:=slot (r i) (l i) (n i)
  have p i:0<n i:=lt_of_lt_of_le (h.good i).extent_pos (e i)
  have u i:2^l i≤V i:=(Nat.pow_le_pow_left (by decide:2≤4) (l i)).via (Nat.le_mul_of_pos_right _ (p i))
  have g i:=slot_port (hc i) (e i)
  have w:=(C.mul U).grain b.size
  have z0:=slotM h hc C U e
  have x:=Staged.map (k.grain _) pt w u (fun i _ h=>back_small (g i) h) (backM w z0)
  have y:=Staged.map (k.grain _) pt w u (fun i=>(g i).bd) z0
  let A i v j:=axisRoot (z i v) (M i) (r i j)
  have J:=(Staged.rays (z:=A) h k pt C.small D leaf).pad (k.grain _) pt ((C.mul U).grain _)
    (fun i=>by rw [Parcel.lanes_extent];exact mul_le_mul_left _ (e i))
  refine ((x.stack J).stack y).rewrite (fun i=>by omega) ?_
  intro i v hv X j hj
  let B:=j/n i
  let b:=j%n i
  have lB:B<R i:=(div_lt_iff_lt_mul (p i)).mpr hj
  have lb:b<n i:=mod_lt _ (p i)
  have L:B*n i+b=j:=Nat.div_add_mod' ..
  let Y j:=X (back (V i) (f i) j)
  change (if f i j<extent (Parcel.lanes 4 (r i)) (l i) then ray4 (r i) (l i) (A i v) Y (f i j) else Y (f i j))=
    (if b<M i then freq (M i) (z i v) (fun k=>X (B*n i+k)) b else X j)
  by_cases w:b<M i
  · obtain ⟨q,hq,qb⟩:=(crtIndex_reloc (hc i)).image w
    have Q (q:Nat)(d:q<M i):Y (Parcel.groove 4 (r i) B (l i) q).2=X (B*n i+crtIndex (r i) (l i) q):=by
      unfold Y
      rw [←slot_low (hc i) B d (e i)]
      exact congrArg X (back_at (g i) (lt_join lB (lt_of_lt_of_le ((crtIndex_reloc (hc i)).bd _ d) (e i))))
    have r:f i j=(Parcel.groove 4 (r i) B (l i) q).2:=by
      have y:=slot_low (hc i) B hq (e i);rw [qb,L] at y;exact y
    rw [r,ite_eq_left (Parcel.sit (h.good i) (by decide:0<4) B hq),ite_eq_left w,ray4]
    refine (Parcel.skimK (h.good i) (by decide:0<4) (A i v) B Y hq).trans ?_
    rw [idxApply_congr _ Q _]
    exact (crt_freq (hc i) (hz i _ hv) (fun k=>X (B*n i+k)) q hq).trans (by rw [qb])
  have H:f i j=b*R i+B:=ite_eq_right w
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
      (f:b.Rays t true p)(g:b.Rays t true q):
      b.Copies t c (fun i=>2*s i) (fun _=>1) a
        (fun i v=>ReelKit.gate (s i) (n0 i) o false (p i v) (q i v)):=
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
def strokes (d:Nat):=144*d+680
def jobs (l:Nat):=8*4^l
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
open Nat (ne_of_gt le_refl le_of_lt le_trans lt_of_lt_of_le mod_lt two_pow_pos)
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
