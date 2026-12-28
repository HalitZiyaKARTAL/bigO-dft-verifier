prelude
import Submission.TensorAxis
namespace OAI.PowerSaving.AxisTensor.Notch
open RAM DigitArith Modulus
open Nat (le_refl le_of_lt mod_lt lt_succ_self sub_add_cancel)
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
    m.R118Apart (extent r l):=by
  induction l generalizing z d with
  |zero=>exact Nat.r118Apart_one_right _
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
end OAI.PowerSaving.AxisTensor.Notch
namespace OAI.PowerSaving.RAM.Bench
open AxisTensor Notch DigitArith Ty
noncomputable section
universe u
section
open Nat (lt_of_lt_of_le le_of_lt)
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
open Nat (lt_of_lt_of_le le_of_lt)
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
open Nat (mod_lt)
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
open Nat (mod_lt)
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
end
end OAI.PowerSaving.AxisTensor.Sheet
namespace OAI.PowerSaving.RAM.Bench
open AxisTensor Notch Sheet Ty Spectral ReelKit
noncomputable section
universe u
section
variable [F:Venue] {m:Bool} {ι κ:Type u} {b:Bench m ι} {q:Bench m κ}{f:κ→ι}
  {l t n d:ι→Nat}{r:ι→Axes}{x y:ι→Line}{a0:ι→F.K}
def Ink (b:Bench m ι)(t:ι→Nat)(x:ι→Line):Prop:=b.Computes (a sc) fun i=>Tape.tab (t i) (x i)
namespace Ink
theorem keep {s:Ty}{X:ι→Cell s}(u:b.Computes s X)
    (g:∀{c:Bench m ι},c.PolyReads b id→c.Computes s X→c.Ink t y):b.Ink t y:=
  (Can.id.pair u).pipe (g (c:=b.extend s X) ⟨Can.first,Small.self _⟩ Can.second)
theorem move (u:b.Ink t x)(g:q.PolyReads b f):q.Ink (fun i=>t (f i)) (fun i=>x (f i)):=pull g u
theorem cell (u:b.Ink t x)(k:b.PolyWord t):(b.scan t).Computes sc (fun i=>x i.i i.j):=
  Can.pick (n:=fun i:During t=>t i.i) (t:=sc) (fun i=>x i.i) (show (b.scan t).Computes (a sc) _ from u.move (.scan ..)) (scanIndex k).dry During.hj
theorem atom (k:b.PolyWord t)(u:b.Computes sc a0):b.Ink t fun i=>Phase.unit (a0 i):=
  tab k _ (Computes.ite (Decides.eq (scanIndex k) (.wc 0)) (pull (.scan ..) u) Can.zero)
theorem point (k:b.PolyWord t)(j:b.PolyWord d)(u:b.Computes sc a0):b.Ink t fun i=>mono (t i) (d i) (a0 i):=
  tab k _ (Computes.ite (Decides.eq (scanIndex k) (draw (.scan ..) (j.residue k))) (pull (.scan ..) u) Can.zero)
theorem plus (u:b.Ink t x)(k:b.PolyWord t)(v:b.Ink t y):b.Ink t fun i=>Sheet.add (x i) (y i):=by
  refine keep (Can.pair u v) ?_
  intro c E z
  have h:=draw E k
  exact tab h _ ((cell z.fst h).add (cell z.snd h))
theorem times (u:b.Ink t x)(k:b.PolyWord t)(v:b.Ink t y):b.Ink t fun i=>cyclic (t i) (x i) (y i):=
  wrapM k k.small u v
theorem scaled (u:b.Ink t x)(k:b.PolyWord t)(v:b.Computes sc a0):b.Ink t fun i=>scale (a0 i) (x i):=by
  refine keep (Can.pair u v) ?_
  intro c E z
  have h:=draw E k
  exact tab h _ ((pull (.scan ..) z.snd).mul (cell z.fst h))
/- Sum and product both fold whole tapes, visiting each summand once. -/
theorem reduce (k:b.PolyWord t)(j:b.PolyWord n)(X Y:ι→Nat→Line)
    (u:(b.scan n).Ink (fun i=>t i.i) fun i=>X i.i i.j)
    (start:b.Ink t (fun i=>Y i 0))
    (step:∀{c:Bench m (During n)},c.PolyWord (fun i=>t i.i)→
      c.Ink (fun i=>t i.i) (fun i=>Y i.i i.j)→c.Ink (fun i=>t i.i) (fun i=>X i.i i.j)→
      c.Ink (fun i=>t i.i) (fun i=>Y i.i (i.j+1))):
    b.Ink t fun i=>Y i (n i):=by
  let Z i a:=Tape.tab (t i) (Y i a)
  refine loop (t:=a sc) j Z start ?_
  let h:=PolyReads.climbs (t:=a sc) b n Z
  have e:(b.climbs n (a sc) Z).PolyReads (b.scan n) id:=⟨Can.first.pair Can.second.fst,Small.self _⟩
  exact step (draw h k) (tokenNow (t:=a sc) b n Z |>.toPoly _) (u.move e)
theorem sum (k:b.PolyWord t)(j:b.PolyWord n)(X:ι→Nat→Line)
    (u:(b.scan n).Ink (fun i=>t i.i) fun i=>X i.i i.j):b.Ink t fun i=>collect (n i) (X i):=
  reduce k j X (fun i l=>collect l (X i)) u
    (tab (t:=sc) k (fun _ _=>0) Can.zero) (fun h a b=>a.plus h b)
theorem prod (k:b.PolyWord t)(j:b.PolyWord n)(X:ι→Nat→Line)
    (u:(b.scan n).Ink (fun i=>t i.i) fun i=>X i.i i.j):
    b.Ink t fun i=>fold (t i) (X i) (n i):=
  reduce k j X (fun i=>fold (t i) (X i)) u
    (atom k (a0:=fun _=>1) Can.one) (fun h a b=>a.times h b)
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
  have tape:b.Ink t (fun i=>fold (t i) (fun _=>A i) (d i)):=by
    refine Ink.keep u ?_
    intro c G r
    exact Ink.prod (draw G a.degree) (draw G j) (fun i _=>A i) (Ink.move r (PolyReads.scan c d))
  refine ⟨a.degree,a.pos,_,tape,fun i v b=>?_⟩
  rw [folded (a.pos i) b.root]
  have g (l:Nat):P (fun _=>Phase.val (t i) v (A i)) l=x i v^l:=by
    induction l with
    | zero=>rw [unit,pow_zero]
    | succ l ih=>rw [times,ih,h _ _ b,pow_succ]
  exact g _
theorem inv [Quarter] [PhaseLaw] [Venue.Char0] (a:b.Spot t false x)(H:b.Alphabet r l t)
    (nz:∀i v,v^t i=1→x i v≠0):b.Spot t true fun i v=>(x i v)⁻¹:=by
  obtain ⟨A,u,h⟩:=a.supply
  /- The product over all conjugates is a scalar. Cache the original
     polynomial and the omitted-factor product before decoding it. -/
  let Y i:=rest (t i) (A i)
  let C i:=Sheet.rem (r i) (l i) (t i) (A i)
  have live i:C i≠0:=by
    have p:=a.pos i
    have z:=knot_primitive _ p
    unfold C
    rw [reduced (H.safe i) (H.order i) z,full p z.pow_eq_one]
    refine P_nz fun j _=>?_
    have w:(knot (t i)^j)^(t i)=1:=by rw [←powStride,Nat.mul_comm,powStride,z.pow_eq_one,one_pow]
    rw [h _ _ w]
    exact nz _ _ w
  refine ⟨a.degree,a.pos,fun i=>scale (C i)⁻¹ (Y i),Ink.keep u ?_,?_⟩
  · intro c E z
    refine Ink.keep (Ink.other z (draw E H.degree)) ?_
    intro D e y
    have B:=H.move (e.next E)
    refine Ink.keep (Ink.times (Ink.move z e) B.degree y) ?_
    intro U G X
    have R:U.Alphabet r l t:=B.move G
    have v:U.Computes sc C:=by
      let E:=FreeReads.scan U (fun i=>2^l i)
      have j:=chip_paid (b:=U.scan (fun i=>2^l i)) (R.taps.transfer E) (Can.wc 0) (scanIndex R.mask).dry
        (fun _=>R.pos _) (fun i=>Nat.lt_of_lt_of_le i.hj ((width_mask (R.safe _)).via (Nat.le_of_eq (R.order _).symm)))
      exact Pro8.Bare.sumScalar R.mask R.mask.small _ (j.snd.mul
        ((X.transfer E).pick _ j.fst fun i=>by rw [H.order];exact (R.safe _).bd _ _))
    exact Ink.scaled (Ink.move y G) R.degree (v.inv live)
  intro i v p
  apply Lean.Grind.Field.eq_inv_of_mul_eq_one
  rw [mul_comm,scalar,←h _ _ p.root,mul_left_comm,←timesC p.root]
  unfold Y
  rw [←reduced (H.safe i) (H.order i) p]
  exact inv_mul_cancel (live i)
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
open Nat (le_of_lt)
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

open Nat (div_lt_iff_lt_mul le_add_right le_of_lt le_of_lt_succ le_refl le_trans lt_of_lt_of_le
  mod_lt mul_two sub_add_cancel)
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
    rw [pow_add,inv_mul,←mul_assoc,mul_inv_cancel (pow_nz nz _),one_mul,
      u.eq_neg_one_of_two_right,Lean.Grind.Field.inv_neg,inv_one]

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
      · congr 1 <;> ac0
      · ac0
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
