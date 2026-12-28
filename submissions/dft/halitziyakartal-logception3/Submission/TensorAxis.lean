prelude
import Submission.GroupPrefix
import Submission.JointRate
namespace Pro9.B10.Sparse.Dyad
open OAI.PowerSaving RAM RAM.SumRing Bench Venue Ty Spectral ReelKit ReelKit.FourierReel ReelKit.Reel
open Nat (lt_of_lt_of_le le_of_lt pow_le_pow_right le_refl two_pow_pos)
noncomputable section
universe u
variable [F:Venue]
/- One iterative dyadic engine handles the final tensor axis and the
   larger padded transforms used by the coefficient filters. -/
def plane (d:Nat)(u:F.K)(x:Tape F.K):Nat→Tape F.K
 |0=>x
 |s+1=>Tape.tab (2^(d+1)) (reach (FourierReel.sweep (d+1)) (ink (d+1) u) (fun j=>x.look j 0) (s+1))
theorem plane_read {d i:Nat}(hi:i<2^(d+1))(u:F.K)(x:Tape F.K)(s:Nat):
    (plane d u x s).look i 0=reach (FourierReel.sweep (d+1)) (ink (d+1) u) (fun j=>x.look j 0) s i:=by
  cases s
  · rfl
  rw [plane,Tape.look_tab,ite_eq_left hi]
theorem plane_row {d i s:Nat}(hi:i<2^(d+1))(hs:s<d+1)(u:F.K)(x:Tape F.K):
    let p:=2^d
    let w:=2^(d+1-(s+1))
    let j:=i%p
    let a:=j/w*(w+w)+j%w
    let X k:=(plane d u x s).look k 0
    let y:=u^(w*(j/w))*X (a+w)
    reach (FourierReel.sweep (d+1)) (ink (d+1) u) (fun j=>x.look j 0) (s+1) i=
      if i<p then X a+y else X a-y:=by
  intro p w j a X y
  have h:i<p+p:=by rw [Nat.pow_succ,Nat.mul_two] at hi;exact hi
  have q:j<p:=Nat.mod_lt _ (two_pow_pos _)
  have t:=sound_sweep (d:=d+1) (le_refl _) hs
  have step (k:Nat)(hk:k<p+p):
      reach (FourierReel.sweep (d+1)) (ink (d+1) u) (fun j=>x.look j 0) s ((FourierReel.sweep (d+1) s).ix k)=X (route p w k):=by
    rw [←plane_read (d:=d) (t.bdix k (show k<2^(d+1) by rw [Nat.pow_succ,Nat.mul_two];exact hk))]
    change X (if k<p+p then route p w k else k)=_
    rw [ite_eq_left hk]
  rw [Reel.reach]
  let Y k:=reach (FourierReel.sweep (d+1)) (ink (d+1) u) (fun j=>x.look j 0) s ((FourierReel.sweep (d+1) s).ix k)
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
def clock (d:Nat)(u:F.K):Cell clockTy:=(d+1,Tape.tab (d+1) (2^·),Tape.tab (2^(d+1)) (u^·))
variable {m:Bool}{ι:Type u}{b:Bench m ι}{d r n:ι→Nat}{z:ι→F.K}{x:ι→Tape F.K}{cl:Paint}
theorem heat (c:b.Now clockTy fun i=>clock (d i) (z i))(v:Small b.size (fun i=>2^(d i+1)))
    (A:b.Now (vec cl) x):
    b.Moves (fun i=>2^(d i+1)*(d i+2)) (vec cl) fun i=>plane (d i) (z i) (x i) (d i+1):=by
  let D i:=d i+1
  let X i:=plane (d i) (z i) (x i)
  have t:b.FreeWord D:=⟨c.fst.toPoly _,v.mono fun _=>le_of_lt Nat.lt_two_pow_self⟩
  have l:b.FreeWord (fun i=>2^(d i+1)):=⟨(c.snd.snd.len v).toPoly _,v⟩
  refine Can.weaken (repeatM (t:=vec cl) (u:=fun i _=>2^(d i+1)) t X A ?_) ?_
  · let G:=FreeReads.climbs b D (t:=vec cl) X
    refine arrayNow (l.transfer G) _ ?_
    let E:=FreeReads.scan (b.climbs D (vec cl) X) (fun j=>2^(d j.i+1))
    let B:=E.next G
    let I:=scanIndex (l.transfer G)
    let J:=(climbIndex (t:=vec cl) t X).transfer E
    let W:=(t.transfer B).sub (J.add (.wc 1))
    have S:=c.transfer B
    have Y:=(tokenNow (t:=vec cl) b D X).transfer E
    have pw:=Can.pick _ S.snd.fst W.toMoves (fun j=>by change D j.i.i-(j.i.j+1)<D j.i.i;have:=j.i.hj;omega)
    have hp:(b.climbs D (vec cl) X).FreeWord (fun i=>2^d i.i):=
      (((l.transfer G).div (.wc 2)).congr fun i=>by rw [Nat.pow_succ,Nat.mul_two];omega)
    let f:=I.residue (hp.transfer E)
    have R:((b.climbs D (vec cl) X).scan fun j=>2^(d j.i+1)).FreeWord (fun j=>2^(D j.i.i-(j.i.j+1))):=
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
    by_cases u:j.j<2^d j.i.i <;> simp only [u,↓reduceIte,Nat.one_ne_zero] <;> rfl
  refine Dom.of_le fun i=>?_
  dsimp only [D]
  rw [Bill.constant,Nat.mul_comm (d i+1),Nat.mul_succ _ (d i+1),Nat.add_comm (d i+1)]
  exact Nat.add_le_add_left (le_of_lt Nat.lt_two_pow_self) _

theorem clock_paid (a:b.PolyWord d)(v:Small b.size (fun i=>2^(d i+1)))(u:b.Computes sc z):
    b.Computes clockTy fun i=>clock (d i) (z i):=by
  have l:=a.add (.wc 1)
  refine l.dry.pair ((tab (t:=Ty.w) l (fun _ j=>2^j) ?_).pair (polyTable l v u))
  exact ((scanIndex l).pow2 ((v.reindex During.i).mono fun i=>pow_le_pow_right (by decide) (le_of_lt i.hj))).dry
abbrev cellTy:=Ty.p clockTy (Ty.p (Ty.a sc) sc)
end
end Pro9.B10.Sparse.Dyad

namespace Pro9.B10.Sparse
open OAI.PowerSaving RAM RAM.SumRing Bench Venue Ty Spectral ReelKit Dyad
open Nat (lt_of_lt_of_le le_of_lt mul_le_mul_left pow_le_pow_right two_pow_pos)
noncomputable section
universe u
variable [F:Venue]
def height (t:Nat):= t.log2-2
def span (t:Nat):=2^(height t+4)
omit F in
theorem aperture (t:Nat)(p:0<t):2*t≤span t ∧ span t≤16*t:=by
  have e:2^height t≤t:=(pow_le_pow_right (by decide) (Nat.sub_le _ _)).via (Nat.log2_self_le (Nat.ne_of_gt p))
  constructor
  · rw [span,Nat.pow_succ']
    exact mul_le_mul_left _ (le_of_lt (lt_of_lt_of_le Nat.lt_log2_self
      (pow_le_pow_right (by decide) (by unfold height;omega))))
  rw [span,Nat.pow_add,Nat.mul_comm]
  exact mul_le_mul_left _ e
variable {m:Bool}{ι:Type u}{b:Bench m ι}{t L:ι→Nat}{h x:ι→Line}{cl:Paint}
variable [Quarter] [PhaseLaw]
abbrev wheel (t:Nat):=knot (span t)
abbrev rotor (t:Nat)(x:Tape F.K):=plane (height t+3) (wheel t) x (height t+4)
/- The last two periods of the padded filter contain all lags that
   contribute to the requested outputs. Read them at inverse offsets. -/
def strip (t:Nat)(h:Line):=Tape.tab (span t) fun j=>h ((j+2*t-span t)%t)
def filterBook (t:Nat)(h:Line):Cell cellTy:=
  (clock (height t+3) (wheel t),rotor t (strip t h),(Nat.cast (span t):F.K)⁻¹)
omit F [Quarter] [PhaseLaw] in
theorem smallWheel {n:ι→Nat} (p:∀i,0<t i)(k:Small n t):Small n (fun i=>span (t i)):=
  ((Small.const _ 16).mul k).mono fun i=>(aperture _ (p i)).2
variable [Venue.Char0]
theorem filter_paid (p:∀i,0<t i)(k:b.WordIn L t)(s:Small L t)(z:b.Now sc fun i=>wheel (t i))
    (g:b.PolyMoves L (a sc) fun i=>Tape.tab (t i) (h i)):
    b.PolyMoves L cellTy (fun i=>filterBook (t i) (h i)):=by
  let C:Bench m ι:=⟨t,Ty.p w (Ty.p sc (a sc)),fun i=>(t i,wheel (t i),Tape.tab (t i) (h i))⟩
  have y:C.PolyWord t:=⟨Can.first,.self _⟩
  have d:=(y.logarithm y.small).sub (.wc 2)
  have v:=smallWheel p y.small
  have n:C.PolyWord (fun i=>span (t i)):=(d.add (.wc 4)).pow2 v
  let R:=PolyReads.scan C (fun i=>span (t i))
  have j:=(((scanIndex n).add (draw R ((WordIn.wc 2).mul y))).sub (draw R n)).residue (draw R y)
  have a:C.Computes (Ty.a sc) fun i=>strip (t i) (h i):=tab n _
    (Can.pick (t:=sc) (n:=fun i=>t i.i) (fun i=>h i.i) Can.first.snd.snd j.dry (fun _=>Nat.mod_lt _ (p _)))
  have c:=clock_paid (d.add (.wc 3)) v (z:=fun i=>wheel (t i)) Can.second.fst
  let B:Bench m ι:=⟨t,Ty.p clockTy (Ty.a sc),fun i=>(clock (height (t i)+3) (wheel (t i)),strip (t i) (h i))⟩
  have u:=(c.pair a).pipe (PolyCan.of_can (heat (b:=B) (cl:=.scalar)
    (d:=fun i=>height (t i)+3) (z:=fun i=>wheel (t i)) (x:=fun i=>strip (t i) (h i)) .first v .second)
    (v.mul (d.small.add (.const _ 5))))
  have r:=(Computes.cast n).inv fun _=>cast_nz.2 (Nat.ne_of_gt (two_pow_pos _))
  exact (k.dry.pair ((z.toPoly _).pair g)).pipe (PolyCan.weaken (c.pair (u.pair r)) k.small s)
def mixTape (t:Nat)(h x:Line):=Tape.tab (span t) fun j=>
  (rotor t (strip t h)).look j 0*(rotor t (Tape.tab t x)).look j 0
theorem unpack {t i:Nat}(h x:Line)(hi:i<t):
    (Nat.cast (span t):F.K)⁻¹*(rotor t (mixTape t h x)).look (t-i) 0=cyclic t h x i:=by
  have p:=(aperture _ (Nat.zero_lt_of_lt hi)).1
  have a:t-i<span t:=by omega
  have r:=knot_primitive (span t) (two_pow_pos _)
  have read (v:Tape F.K){j:Nat}(hj:j<span t):
      (rotor t v).look j 0=freq (span t) (wheel t) (fun k=>v.look k 0) j:=
    (plane_read (d:=height t+3) hj (wheel t) v _).trans (ReelKit.FourierReel.fft_correct r _ hj)
  rw [read _ a,←freq_inverse_flip r _ _ a,freq_congr
    (y:=fun j=>freq (span t) (wheel t) (fun k=>(strip t h).look k 0) j*
      freq (span t) (wheel t) (fun k=>(Tape.tab t x).look k 0) j) (fun j hj=>by
      rw [mixTape,Tape.look_tab,ite_eq_left hj,read _ hj,read _ hj]),
    cyc_formula r _ _ (negFiberIndex_lt a),cyclic,cyclic,←range_pad _ _ (show t≤span t by omega)]
  refine S_congr fun j hj=>?_
  rw [Tape.look_tab]
  split
  next e=>
    rw [strip,Tape.look_tab,negFiberIndex,ite_eq_right (show t-i≠0 by omega),predAt,
      ite_eq_left (show j≤span t-(t-i) by omega),ite_eq_left (by omega),
      show span t-(t-i)-j+2*t-span t=i+t-j by omega,predAt]
    split
    next e=>rw [show i+t-j=i-j+t by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    next e=>rw [Nat.mod_eq_of_lt (by omega)]
  rw [mul_zero]
theorem cyclic_paid (p:∀i,0<t i)(k:b.FreeWord t)
    (U:b.Now cellTy fun i=>filterBook (t i) (h i))
    (g:b.Moves t (vec cl) (fun i=>Tape.tab (t i) (x i))):
    b.Moves (fun i=>t i*(8+height (t i))) (vec cl)
      (fun i=>Tape.tab (t i) (cyclic (t i) (h i) (x i))):=by
  let N i:=span (t i)
  let W i:=t i*(8+height (t i))
  have v:=smallWheel p k.small
  have l:b.FreeWord N:=⟨(U.fst.snd.snd.len v).toPoly _,v⟩
  have u:Dom W t:=Dom.of_le fun _=>Nat.le_mul_of_pos_right _ (by omega)
  have launch {y:ι→Tape F.K}(a:b.Moves W (vec cl) y):b.Moves W (vec cl) fun i=>rotor (t i) (y i):=by
    refine hold a fun e z=>(heat (d:=fun i=>height (t i)+3) (z:=fun i=>wheel (t i))
      (U.transfer e).fst (v.trans e.covers) z).weaken ⟨16,fun i=>?_⟩
    have a:=Nat.mul_le_mul (aperture _ (p i)).2 (show height (t i)+5≤8+height (t i) by omega)
    rw [Nat.mul_assoc] at a
    change span (t i)*(height (t i)+5)+1≤16*(W i+1)
    unfold W;omega
  have Z:b.Moves W (vec cl) (fun i=>mixTape (t i) (h i) (x i)):=by
    refine hold (launch (g.weaken u)) fun {q} e y=>?_
    let B:=FreeReads.scan q N
    have j:=(scanIndex (l.transfer e)).toMoves
    refine Can.weaken (arrayNow (t:=Ty.c cl) (l.transfer e) _ (((U.transfer (B.next e)).snd.fst.look j).mul
      ((y.transfer B).look j))) (u.trans ⟨16,fun i=>?_⟩)
    have a:=(aperture _ (p i)).2
    dsimp only [N,id_eq];omega
  refine hold (launch Z) fun {q} e y=>?_
  let B:=FreeReads.scan q t
  have j:=((k.transfer (B.next e)).sub (scanIndex (k.transfer e))).toMoves
  refine (arrayNow (k.transfer e) _ ?_).weaken u
  exact (((U.transfer (B.next e)).snd.snd).mul ((y.transfer B).look j)).congr fun i=>unpack _ _ i.hj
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
    rw [←Nat.add_sub_of_le w,Bill.append_total]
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
      refine (Bill.congr_total (b:=fun j=>(g j).load*(f i).load) ?_).trans ?_
      · intro j hj;simp only [PowBlock.tensor,div_join hj,mod_join hj,fuse]
        exact Nat.mul_comm ..
      rw [Bill.total_mul,p.total,Nat.mul_comm r]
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
  ac0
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
  ac0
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
def stack (a b : Festival) : Festival where
  beats := a.beats + b.beats
  atBeat j := if j < a.beats then a.atBeat j else b.atBeat (j - a.beats)

theorem sound.stack (h : sound n a p) (g : sound n a q) : sound n a (p.stack q) := by
  intro j hj
  simp only [Festival.stack] at hj ⊢
  split <;> rename_i hi
  · exact h j hi
  · exact g _ (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) hj)

private theorem reach_segment (q : Festival) {x : Line}
    (agree : ∀ i < b, p.atBeat (a + i) = q.atBeat i) :
    p.reach t z x (a + b) = q.reach t z (p.reach t z x a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ, reach, reach, agree b (Nat.lt_succ_self _),
      ih (fun i hi => agree i (Nat.lt_succ_of_lt hi))]

theorem go_stack (a b : Festival) (t : Nat) (z : F.K) (x : Line) :
    (a.stack b).go t z x = b.go t z (a.go t z x) := by
  simp only [go, stack]
  rw [reach_segment b, ← Nat.zero_add a.beats, reach_segment a]
  · simp [reach]
  · intro i hi
    simp [hi]
  · intro i _
    simp [Nat.not_lt_of_ge (Nat.le_add_right a.beats i)]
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
open Nat (le_refl lt_of_lt_of_le le_of_lt le_add_left mod_lt)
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
  Spectral.cyclic t (p.dye (i%n)) (fun j=>x (i/n*t+j) (p.src (i%n)))
theorem samples [Quarter] [PhaseLaw] [Venue.Char0] (ok:∀i,(p i).Bound (n i) (l i))
    (k:b.FreeWord t)(pos:∀i,0<t i)(w:b.FreeWord n)(u:b.FreeWord P)
    (ready:b.Now (a matrixTy) fun i=>Tape.tab (n i) (liveCell (t i) (p i)))
    (rd:b.Access cl (fun i=>P i*t i) n x):
    b.Moves (fun i=>P i*n i*(1+t i*(8+height (t i)))) (a (vec cl))
      (fun i=>Tape.tab (P i*n i) fun j=>Tape.tab (t i) (song (p i) (n i) (t i) (x i) j)):=by
  let M i:=P i*n i
  have plus i:=Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (ok i).cover.volume
  let E:=FreeReads.scan b M
  have v:=scanIndex (u.mul w)
  have a:=(ready.transfer E).pick (n:=fun j=>n j.i) _ (v.residue (w.transfer E)).toMoves (fun _=>mod_lt _ (plus _))
  have row:(b.scan M).FreeWord (fun j=>(p j.i).src (j.j%n j.i)):=
    ⟨a.fst.fst.toPoly _,(w.transfer E).small.mono fun j=>le_of_lt ((ok _).index _ (mod_lt _ (plus _)))⟩
  have f:=k.transfer E
  refine Can.mono (arrayM (t:=vec cl) (u:=fun i _=>t i*(8+height (t i))) (u.mul w) _ ?_) ?_
  · refine cyclic_paid (b:=b.scan M) (cl:=cl) (h:=fun j:During M=>(p j.i).dye (j.j%n j.i))
      (x:=fun (j:During M) c=>x j.i (j.j/n j.i*t j.i+c) ((p j.i).src (j.j%n j.i)))
      (fun _=>pos _) f a.fst.snd ?_
    refine arrayNow f _ ?_
    let R:=FreeReads.scan (b.scan M) (fun i=>t i.i)
    exact rd (R.next E) (((v.div (w.transfer E)).mul f).transfer R |>.add (scanIndex f))
      (row.transfer R) (fun j=>lt_join ((Nat.div_lt_iff_lt_mul (plus _)).mpr j.i.hj) j.hj)
      (fun _=>(ok _).index _ (mod_lt _ (plus _)))
  intro i
  rw [Bill.constant,Nat.mul_add (P i*n i),Nat.mul_one]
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

def phasePrice(n t P:Nat)(p:Phase)(r:Nat→Nat):=
  P*n*(1+t*(8+height t))+P*t*(1+blockFee r n p.rows)
theorem phasePrice_le {n t P l:Nat}{p:Phase}{r:Nat→Nat}(u:0<t)(h:p.Bound n l)
    (mono:∀⦃i j⦄,i≤j→r i≤r j):
    phasePrice n t P p r≤P*t*n*(10+height t+r l):=by
  have v:=Nat.le_mul_of_pos_right (P*n) u
  have w:=Nat.le_mul_of_pos_right (P*t) (lt_of_lt_of_le (Nat.two_pow_pos _) h.cover.volume)
  have g:=Nat.mul_le_mul_left (P*t) (blockFee_le mono h.cover)
  rw [Nat.mul_right_comm] at v
  rw [←Nat.mul_assoc] at g
  dsimp only [phasePrice]
  rw [Nat.mul_add (P*n),Nat.mul_add (P*t),Nat.mul_one,Nat.mul_one,
    ←Nat.mul_assoc (P*n),Nat.mul_right_comm P n t,Nat.mul_add (P*t*n),Nat.mul_add (P*t*n),Nat.mul_add (P*t*n),Nat.mul_comm _ 10,Nat.mul_comm _ 8]
  omega


def Forms [Quarter] [PhaseLaw] (b:Bench m ι)(N n t:ι→Nat)(p:ι→Phase):Prop:=
  (b.Moves N (a columnTy) fun i=>Tape.tab (n i) (header (t i) (p i))) ∧
  b.Moves N (a matrixTy) fun i=>Tape.tab (n i) (liveCell (t i) (p i))
theorem beat [Quarter] [PhaseLaw] [Venue.Char0] (ok:∀i,(p i).Bound (n i) (l i))
    (k:b.FreeWord t)(pos:∀i,0<t i)(w:b.FreeWord n)(u:b.FreeWord P)
    (ready:b.Forms N n t p)
    (rd:b.Access cl (fun i=>P i*t i) n x)(e:b.RateTableEngine r):
    b.Moves (fun i=>N i+phasePrice (n i) (t i) (P i) (p i) (r i)) (a (FrameTy cl))
      (fun i=>Tape.tab (P i*t i) (showRows cl (p i) (n i) (t i) (x i))):=by

  let D i:=P i*t i
  /- A single-symbol alphabet uses the scalar header directly. The
     coefficient FFT is reserved for the general alphabet. -/
  by_cases low:∀i,t i=1
  · refine holdSum ready.1 ?_
    intro B A cols
    refine Can.mono (physical (x:=x) ok (k.transfer A) (w.transfer A) (u.transfer A) ?_ (e.transfer A)) (fun i=>le_add_left ..)
    let E:=FreeReads.scan B D
    let R:=FreeReads.scan (B.scan D) (fun j=>n j.i)
    let G:=R.next E
    have z:=(scanIndex ((u.mul k).transfer A)).transfer R
    have j:=scanIndex (w.transfer (E.next A))
    have m:=(cols.transfer G).pick _ j.toMoves (fun i=>i.hj)
    let src (i:During (fun j:During D=>n j.i)):=(p i.i.i).src i.j
    have bd (i:During (fun j:During D=>n j.i)):src i<n i.i.i:=(ok _).index _ i.hj
    have a:=rd (G.next A) z (v:=src) ⟨m.fst.fst.toPoly _,
      (w.transfer (G.next A)).small.mono fun i=>le_of_lt (bd i)⟩ (fun i=>i.i.hj) bd
    have y:=Can.pick (t:=sc) (n:=fun i:During (fun j:During D=>n j.i)=>t i.i.i)
      (k:=fun _=>0) _ m.fst.snd (Can.wc 0) (fun i=>pos _)
    refine m.snd.pair ((y.mul a).congr fun i=>?_)
    simp only [smear,low,Spectral.cyclic,Spectral.predAt,Nat.div_one,Nat.mod_one,Nat.mul_one,
      Nat.add_zero,Venue.next,Venue.start,SumRing.plus_zero,Nat.zero_le,ite_true,Nat.sub_zero]
    rfl
  refine holdSum ready.2 ?_
  intro B A c
  refine holdSum (samples ok (k.transfer A) pos (w.transfer A) (u.transfer A) c (rd.transfer A)) ?_
  intro J H s
  let U:=H.next A
  refine physical (x:=x) ok (k.transfer U) (w.transfer U) (u.transfer U) ?_ (e.transfer U)
  let E:=FreeReads.scan J D
  let R:=FreeReads.scan (J.scan D) (fun j=>n j.i)
  let G:=R.next E
  have z:=(scanIndex ((u.mul k).transfer U)).transfer R
  have a:=scanIndex (w.transfer (E.next U))
  have h:=w.transfer (G.next U)
  have y:=k.transfer (G.next U)
  have j:=((z.div y).mul h).add a
  have v:=z.residue y
  have m:=(c.transfer (G.next H)).pick _ a.toMoves (fun i=>i.hj)
  have hit:=fun i:During (fun d:During D=>n d.i)=>mod_lt i.i.j (pos i.i.i)
  have tape:=(s.transfer G).pick _ j.toMoves
    (fun i=>lt_join ((Nat.div_lt_iff_lt_mul (pos _)).mpr i.i.hj) i.hj)
  refine m.snd.pair ?_
  refine (Can.pick _ tape v.toMoves hit).congr fun i=>?_
  simp only [song,id_eq,div_join i.hj,mod_join i.hj,smear]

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
def programFee(N n t P:Nat)(r:Nat→Nat)(p:Festival):=
  p.beats+Bill.total (fun j=>N+phasePrice n t P (p.atBeat j) r) p.beats
theorem programFee_le {N n t P l:Nat}{p:Festival}{r:Nat→Nat}(u:0<t)(h:sound n l p)
    (mono:∀⦃i j⦄,i≤j→r i≤r j):
    programFee N n t P r p≤p.beats+p.beats*(N+P*t*n*(10+height t+r l)):=by
  rw [←Bill.constant]
  exact Nat.add_le_add_left (Bill.total_le fun j hj=>Nat.add_le_add_left (phasePrice_le u (h j hj) mono) _) _
theorem direct [Quarter] [PhaseLaw] [Venue.Char0] (ok:∀i,sound (n i) (l i) (pV i))
    (k:b.FreeWord t)(pos:∀i,0<t i)(w:b.FreeWord n)(u:b.FreeWord P)(d:b.FreeWord fun i=>(pV i).beats)

    (ready:(b.scan fun i=>(pV i).beats).Forms (fun j=>N j.i) (fun j=>n j.i) (fun j=>t j.i)
      (fun j=>(pV j.i).atBeat j.j))
    (rd:b.Access cl (fun i=>P i*t i) n x)(e:b.RateTableEngine r):
    b.Moves (fun i=>programFee (N i) (n i) (t i) (P i) (r i) (pV i)) (Rooms cl)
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
  refine repeatM (u:=fun i j=>N i+phasePrice (n i) (t i) (P i) ((pV i).atBeat j) (r i))
    d S (b.padNow (Rooms cl)) ?_
  exact beat (fun i:During D=>ok i.i i.j i.hj) (k.transfer A) (fun i=>pos i.i)
    (w.transfer A) (u.transfer A) ⟨ready.1.transfer g,ready.2.transfer g⟩ h (e.transfer A)
end
end
end OAI.PowerSaving.RAM.Bench
namespace OAI.PowerSaving.RAM.Bench
open AxisTensor PowBlock Festival Ty DigitArith Spectral Pro9.B10.Sparse
noncomputable section
universe u
section
open Nat (le_of_lt mod_lt)
variable [F:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {n t L:ι→Nat}
theorem wrapM {x y:ι→Line} (k:b.WordIn L t)(s:Small L t)
    (f:b.PolyMoves L (a sc) fun i=>Tape.tab (t i) (x i))
    (g:b.PolyMoves L (a sc) fun i=>Tape.tab (t i) (y i)):
    b.PolyMoves L (a sc) (fun i=>Tape.tab (t i) (cyclic (t i) (x i) (y i))):=by
  /- Generate both coefficient tapes once, before the convolution loops. -/
  let b:Bench m ι:=⟨b.size,p w (p (a sc) (a sc)),fun i=>
    (t i,Tape.tab (t i) (x i),Tape.tab (t i) (y i))⟩
  refine (k.dry.pair (f.pair g)).pipe ?_
  have k:b.WordIn L t:=⟨Can.first,k.small⟩
  have f:b.PolyMoves L (a sc) (fun i=>Tape.tab (t i) (x i)):=Can.second.fst
  have g:b.PolyMoves L (a sc) (fun i=>Tape.tab (t i) (y i)):=Can.second.snd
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
open Nat (lt_of_lt_of_le le_of_lt)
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
end
section
open AxisCtx
open Nat (le_add_right)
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
    (room:Margin N (fun i=>extent (r i) (l i)) t)(spin:b.Now sc fun i=>wheel (t i)):
    b.Forms N (fun i=>extent (r i) (l i)) t (fun i=>Phase.loom (t i) (r i) (q i) (l i)):=by
  let Y i:=header (t i) Phase.idle 0
  let E:=FreeReads.extend b (t:=columnTy) Y
  have ht:Dom N t:=(room 1).trans (Dom.of_le fun i=>
    (le_add_right _ _).via (by rw [Nat.pow_one];exact Nat.le_mul_of_pos_left _ (axis.good i).extent_pos))
  obtain ⟨j,h⟩:=fillCost (axis.transfer E) ok (k.transfer E) (localData.transfer (scanInstant E))
    (newestMoves b (t:=columnTy) Y)
  have a:=Can.bind ((startHeader k).weaken ht) (h.weaken (room.span.add (room j)))
  let X i:=Tape.tab (extent (r i) (l i)) (loomRows (t i) (r i) (q i) (l i))
  let G:=FreeReads.extend b (t:=Ty.a columnTy) X
  exact ⟨a,Can.bind a (bookAll (p:=fun i=>Phase.loom (t i) (r i) (q i) (l i)) (w.transfer G) (k.transfer G)
    pos room (spin.transfer G) (newestMoves b (t:=Ty.a columnTy) X))⟩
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
    (e:b.RateTableEngine rt)(spin:b.Now sc fun i=>wheel (t i)):
    let Q i:=weave (t i) (r i) (l i) (d i) (p i)
    b.Moves (fun i=>programFee (N i) (extent (r i) (l i)) (t i) (P i) (rt i) (Q i)) (Rooms cl)
      (fun i=>stage cl (extent (r i) (l i)) (P i*t i) (t i) (Q i) (x i) (d i)):=by
  intro Q
  let E:=FreeReads.scan b d
  let R:=FreeReads.scan (b.scan d) (fun i=>l i.i)
  have hb:=h.transfer E
  refine direct (pV:=Q) (fun i=>(h.sound i).cover _) h.side h.pos w u h.length ?_ rd e
  have g:(b.scan d).FreeWord (fun i=>extent (r i.i) (l i.i)):=w.transfer E
  refine booked (q:=fun i:During d=>fun j=>(p i.i j).atBeat i.j) hb.axis g
    (fun i=>(h.sound i.i).atStep i.hj) hb.side hb.pos ?_ ?_ (spin.transfer E)
  · exact Can.pick (t:=Ty.a columnTy) (n:=fun i:During (fun i:During d=>l i.i)=>(p i.i.i i.j).beats)
      (fun i j=>Tape.tab (r i.i.i i.j) (header (t i.i.i) ((p i.i.i i.j).atBeat j)))
      hb.stock ((scanIndex h.length).transfer R).toMoves (fun i=>by rw [(h.sound _ _ i.hj).2];exact i.i.hj)
  intro j;obtain ⟨c,h⟩:=room j;exact ⟨c,fun _=>h _⟩
end
end
end OAI.PowerSaving.RAM.Bench

