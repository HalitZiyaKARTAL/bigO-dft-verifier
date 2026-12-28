prelude
import Submission.ShortMark

open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing
open Venue hiding cat start
open Pro8.JointSelector Pro8.Bare Pro8.ChargedChart Pro8.MixedLifts
universe u

set_option maxHeartbeats 3200000
section
open Bench Ty
section
open Nat (le_add_right)
namespace Pro8.Label.Panel
open Pro8 JointSelector Bare Shear JordanProduct Resolver DigitArith

section
open MixedLifts Motion
variable [σ:Venue] [Venue.Char0] {c:Panel} {n m:Nat}

def routeWork (t v u:Nat):Nat :=
 let h:=2*t*u+(t+1)*(3*v)+t*(v+2)
 h+11*v+(11*v+h)+(t+1)+v

variable {ι:Type u} {mode:Bool} {cl:Paint} {r:Port} {bank:Bank r ι}
 {hdr:Ty} {head:ι→hdr.Cell} {C:ι→Panel} {K M D F U B sf:ι→Nat}
end

end Pro8.Label.Panel
end

namespace Pro8.Label.Panel
open Pro8 JointSelector Bare Shear JordanProduct Resolver DigitArith Motion Path
open Nat (le_add_right)
variable [σ:Venue] [Venue.Char0] {s:Loom} {u:Pin} {c:Panel} {m:Nat}
omit [Venue.Char0] in
theorem leftSteer (K X:Op)(h:Commute K X)(g:Op):
 Scheme.steer K (X*g)=X*Scheme.steer K g:=by
  change X*g-(2:σ.K)⁻¹ • ad K (ad K (X*g))=_
  rw [ad_l h,ad_l h,Scheme.steer,Op.mul_sub,Op.mul_smul];rfl

theorem focusOne {R:Rack} (hu:R.safe u):R.whorl (R.raw u)=R.placed u:=by
  have X:=Path.pencil R.m R.tile 1 (fun _=>R.raw u) (fun _=>u.p) (fun _ _=>hu.2.2)
    (fun _ _=>K_square ..) (fun _ _ _ _ _=>K_commute ..) (fun _ b _ _ ne=>Rack.other hu b ne)
  have one (f:Nat→Op):S f 1=f 0:=S_pick (by decide :0<1) (by intro i hi hn;omega)
  rw [one,one] at X
  exact X

theorem reassemble (hu:s.R.safe u) (A:Op) (a:∀ X, Below s.e X→Commute X A):
 s.shuttle.couple (s.R.whorl (A*s.R.raw u*s.B u.p))
    (s.R.whorl (((Nat.cast u.p:σ.K) • A)*s.R.raw u*s.B u.p)) =
 A*(s.doc.showAt u.p u*s.B u.p):=by
  have r:=hu.2.2
  have ka:Commute s.R.base A:=Commute.sum_left _ _ _ fun _ h=>a _
    (below_K ((Rack.first h).via ((show s.R.n+s.R.block≤s.R.cap from Nat.add_le_add_left (le_add_right ..) _).via (s.room.via s.top))))
  have kw:Commute s.R.base ((Nat.cast u.p:σ.K) • A):=by
    unfold Commute; rw [Op.mul_smul,Op.smul_mul,ka.eq]
  have E (q)(t:q<s.R.m):Below s.e (s.doc.E q):=(s.doc.below t).mono s.top
  have other (q)(t:q<s.R.m)(n:u.p≠q):Commute (A*s.R.placed u*s.B u.p) (s.doc.E q):=
    ((a _ (E q t)).symm.mul_left (s.doc.other t hu n.symm).symm).mul_left
      (s.free u.p r _ (s.doc.below t)).symm
  have reduce (Y:Op) (h:Commute s.R.base Y):s.R.whorl (Y*s.R.raw u)=Y*s.R.placed u:=
    (leftSteer _ _ h _).trans (congrArg (Y * ·) (focusOne hu))
  rw [Loom.whirl (s:=s) r,Loom.whirl (s:=s) r,reduce A ka,reduce _ kw,Op.smul_mul,Op.smul_mul,
    s.shuttle.extract (X:=A*s.R.placed u*s.B u.p) r (s.doc.square r) other]
  change s.doc.E u.p*(A*s.R.placed u*s.B u.p)*s.doc.E u.p=_
  rw [←mul_assoc,←mul_assoc,(a _ (E u.p r)).eq,mul_assoc A (s.doc.E u.p),s.doc.send r hu rfl,
    mul_assoc,mul_assoc,(s.free u.p r _ (s.doc.below r)).symm.eq,mul_assoc (s.doc.showAt ..),
    ←mul_assoc (s.doc.E u.p),s.doc.square r,one_mul]
end Pro8.Label.Panel

end

namespace Pro8.CounterSupport
section
open Bench Ty GrayMask
section
variable [σ:Venue] {mode:Bool} {ι:Type u} {B:Bench mode ι}
    {k p m a q n j s c:ι→Nat}
theorem observeM (ready:SpinBlock.Ready B k) (hp:B.WordIn k p) (hm:B.WordIn k m)
    (ha:B.WordIn k a) (hq:B.WordIn k q) (hj:B.WordIn k j) (hs:B.WordIn k s)
    (cm:∀i,m i≤k i) (ca:∀i,a i≤k i) (cam:∀i,a i*m i≤k i)
    (cap:∀i,a i*(p i-1)≤k i):
    B.WordIn k (fun i=>observe (p i) (m i) (a i) (q i) (j i) (s i)):=by
  have z:=ready.power (ha.mul (hp.sub (.wc 1))) cap
  have w:=ready.power hm cm
  have v:=hs.div z
  have r:=v.residue w
  have h:=packedM ready hm ha (hj.residue hq) r cm ca cam
  have c:=GrayBank.sameM ((countM ready hm r cm).add (.wc 1)) hp
  have t:=GrayBank.sameM h (hs.residue z)
  have y:=GrayBank.sameM (v.div w) (hj.div hq)
  refine (GrayBank.bothM y (GrayBank.bothM c t)).congr fun i=>?_
  simp [observe,bit]

theorem massM (ready:SpinBlock.Ready B k) (hp:B.WordIn k p) (hm:B.WordIn k m)
    (ha:B.WordIn k a) (hq:B.WordIn k q) (hn:B.WordIn k n)
    (hc:B.WordIn k c) (hj:B.WordIn k j)
    (cm:∀i,m i≤k i) (ca:∀i,a i≤k i) (cam:∀i,a i*m i≤k i)
    (cap:∀i,a i*(p i-1)≤k i)
    (fit:∀i,slots (p i) (m i) (a i) (q i) (n i)≤k i):
    B.WordIn k (fun i=>mass (p i) (m i) (a i) (q i) (n i) (c i) (j i)):=by
  let t (i:ι):=slots (p i) (m i) (a i) (q i) (n i)
  have ht:B.WordIn k t:=(((hn.div hq).add (.wc 1)).mul (ready.power hm cm)).mul
    (ready.power (ha.mul (hp.sub (.wc 1))) cap)
  let E:=FreeReads.scan B t
  have s:=scanIndex ht
  have o:=observeM (ready.transfer E) (hp.transfer E) (hm.transfer E) (ha.transfer E)
    (hq.transfer E) (hj.transfer E) s (fun _=>cm _) (fun _=>ca _) (fun _=>cam _) (fun _=>cap _)
  have off:=(ready.transfer E).power s fun i=>Nat.le_trans (Nat.le_of_lt i.hj) (fit _)
  have r:=bitValue ((hc.transfer E).div off)
  exact sumWord ht ((Small.self k).mono fit)
    (fun i z=>observe (p i) (m i) (a i) (q i) (j i) z * bit ((c i).testBit z)) (o.mul r)
end

section
/- Occupied marker masks are generated
   in time polynomial in the width, for the actual row labels. -/
variable [σ:Venue] {mode:Bool} {ι:Type u} {B:Bench mode ι}
    {k p m a q n j s c A:ι→Nat}

theorem wordM (ready:SpinBlock.Ready B k) (hn:B.WordIn k n) (cn:∀i,n i≤k i)
    (v:ι→Nat→Bool) (get:(B.scan n).WordIn (fun i=>k i.i) (fun i=>bit (v i.i i.j))):
    B.WordIn k (fun i=>CubeReturn.word (v i) (n i)):=by
  have power:=(ready.transfer (FreeReads.scan B n)).power (scanIndex hn) fun i=>
    Nat.le_trans (Nat.le_of_lt i.hj) (cn _)
  simp only [CubeReturn.word,Hinge.pack,Nat.one_mul]
  exact sumWord hn ((Small.self _).mono cn) _ (power.mul get)

theorem masksM (ready:SpinBlock.Ready B k) (hp:B.WordIn k p) (ha:B.WordIn k a)
    (hq:B.WordIn k q) (hn:B.WordIn k n)
    (hc:B.WordIn k c) (hj:B.WordIn k j)
    (cn:∀i,n i≤k i) (cm:∀i,2*p i-1≤k i) (ca:∀i,a i≤k i)
    (cam:∀i,a i*(2*p i-1)≤k i) (large:∀i,1<p i)
    (pos:∀i,0<q i)
    (fit:∀i,slots (p i) (2*p i-1) (a i) (q i) (n i)≤k i):
    B.WordIn k (fun i=>(layout (a i) (n i) (large i) (pos i)).masks (j i) (c i)):=by
  let E:=FreeReads.scan B n
  have z:=scanIndex hn
  have b:=GrayBank.sameM (z.residue (hq.transfer E)) (hj.transfer E)
  have r:=massM (ready.transfer E) (hp.transfer E)
    ((((WordIn.wc 2).mul hp).sub (.wc 1)).transfer E)
    (ha.transfer E) (hq.transfer E) (hn.transfer E) (hc.transfer E) z
    (fun _=>cm _) (fun _=>ca _) (fun _=>cam _)
    (fun i=>Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (cam i.i))
    (fun _=>fit _)
  have v:=GrayBank.sameM ((r.residue (.wc 2)).residue (.wc 2)) (.wc 1)
  exact wordM ready hn cn _ (GrayBank.bothM b v)
end

end

structure Node where
  k:Nat
  p:Nat
  a:Nat
  q:Nat
  n:Nat
  large:1<p
  dyadic:∃s:Nat,p=2^s
  hq:0<q
  cap:q≤2^(a*(2*p-1))
  digits:a*(2*p-1)≤k
  nk:n≤k
  tk:slots p (2*p-1) a q n≤k

namespace Node
variable (v:Node)
def m:=2*v.p-1
def J:=2^v.m
def t:=slots v.p v.m v.a v.q v.n
def l:=layout v.a v.n v.large v.hq
def h:=site v.p v.m v.a v.q
def toggle (j:Nat):=CounterSupport.toggle v.p v.m v.a v.q j v.J
def T (j c:Nat):=c ^^^ v.toggle j

theorem hits (j:Nat) (hj:j<v.n):∀r<v.J,v.h j r<v.t:=fun _ hr=>site_lt hj hr

theorem Jk:v.J≤v.k:=Nat.le_trans (Nat.le_trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos (v.n/v.q)))
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))) v.tk
theorem mK:v.m≤v.k:=Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self)) v.Jk
theorem ak:v.a≤v.k:=Nat.le_trans (Nat.le_mul_of_pos_right _ (show 0<v.m by
    have:=v.large;unfold m;omega)) v.digits
theorem ck:v.a*(v.p-1)≤v.k:=Nat.le_trans (Nat.mul_le_mul_left v.a
    (show v.p-1≤v.m by unfold m;omega)) v.digits
end Node
end Pro8.CounterSupport

section
section
open OAI.PowerSaving.Modulus
namespace Pro8.CounterSupport
open GrayBank Bench
noncomputable section
universe v
variable [σ:Venue] {mode:Bool} {ι:Type v} {B:Bench mode ι}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {V:ι→Node} {A D U F:ι→Nat}
/- The indexed contract supports arbitrary reindexing and both dynamically
   supplied selector indices. All code words and supports are computed. -/
structure Ready (B:Bench mode ι) (V:ι→Node):Prop where
  tools:SpinBlock.Ready B (fun i=>(V i).k)
  hp:B.FreeWord (fun i=>(V i).p)
  ha:B.FreeWord (fun i=>(V i).a)
  hq:B.FreeWord (fun i=>(V i).q)
  hn:B.FreeWord (fun i=>(V i).n)

namespace Ready
variable (g:Ready B V)
include g

theorem link {κ:Type v} {C:Bench mode κ} {f:κ→ι} (e:C.FreeReads B f):Ready C (V ∘ f):=
  ⟨g.tools.transfer e,g.hp.transfer e,g.ha.transfer e,g.hq.transfer e,
    g.hn.transfer e⟩
theorem hm:B.FreeWord (fun i=>(V i).m):=((WordIn.wc 2).mul g.hp).sub (.wc 1)
theorem hJ:B.FreeWord (fun i=>(V i).J):=g.tools.power g.hm fun i=>(V i).mK
theorem ht:B.FreeWord (fun i=>(V i).t):=
  ((((g.hn.div g.hq).add (.wc 1)).mul g.hJ).mul
    (g.tools.power (g.ha.mul (g.hp.sub (.wc 1))) (fun i=>(V i).ck)))
theorem hL:B.FreeWord (fun i=>(V i).l.L):=
  (g.hm.mul (g.tools.power g.ha (fun i=>(V i).ak))).add (.wc 1)

end Ready
end
end Pro8.CounterSupport
end

namespace Pro8.GrayBank
open WeightedAdjacency (flip)
open Bench GrayMask
variable [σ:Venue] {mode:Bool} {ι:Type u} {B:Bench mode ι}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {k a b d p e r x u₀ U F:ι→Nat}
abbrev Child (mode:Bool) (cl:Paint) (bank:Bank port ι) (b U F:ι→Nat) :=
  Executes mode cl bank (fun i=>2^b i) (hdr:=Ty.w) b (fun i=>Match.Arc.cube (b i)) U F

theorem table_paid (q:SpinBlock.Ready (antimix mode bank head) k)
    (ha:(antimix mode bank head).FreeWord a) (hb:(antimix mode bank head).FreeWord b)
    (fit:∀i,a i+b i≤k i) (room:∀i,b i≤k i-k i/4) (f:ι→Line)
    (make:((antimix mode bank head).scan fun i=>2^b i).PolyMoves
      (fun i=>k i.i) sc (fun i=>f i.i i.j)) :
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>diag (fun x=>f i (Slab.col (a i) (b i) x))) (fun i=>2^k i) 0 := by
  let ctx:=antimix mode bank head
  let len i:=2^b i
  let N i:=2^k i
  have L:ctx.FreeWord len:=q.power hb (fun i=>by have:=fit i;omega)
  have prep:=Bare.table (t:=sc) (L.grain k)
    (fun i=>Nat.pow_le_pow_right (by decide) (room i)) f make
  let H:=Ty.p hdr (Ty.a sc)
  let h (i:ι):H.Cell:=(head i,Tape.tab (len i) (f i))
  let C:=antimix mode bank h
  let G:=(FreeReads.scan C N).next (FreeReads.extend (t:=Ty.a sc) ctx (fun i=>(h i).2))
  let R:=C.scan N
  have j:R.FreeWord During.j:=⟨Can.second,q.hw.during⟩
  have A:=q.power ha (fun i=>by have:=fit i;omega)
  have get:R.Now sc (fun t=>f t.i (Slab.col (a t.i) (b t.i) t.j)):=
    Can.pick (t:=sc) (n:=fun t:During N=>len t.i) (fun t=>f t.i) Can.first.snd
      ((j.div (A.transfer G)).residue (L.transfer G)).toMoves (fun _=>Slab.col_lt ..)
  let w i y:=f i (Slab.col (a i) (b i) y)
  have run:Executes mode cl bank N h (fun i=>diag (w i)) N 0:=
    PathPaid.Turn.toE q.hw (.route (pos:=fun _=>id) (gain:=w)
      (Can.second.pair get) (fun _ _ a=>a))
  exact (run.header (head:=head) (Can.id.pair prep)).weaken (Dom.two _) (fun _=>Nat.le_refl _)

theorem flip_paid (q:SpinBlock.Ready (antimix mode bank head) b)
    (hj:(antimix mode bank head).FreeWord r) (fit:∀i,r i<b i) :
    Executes mode cl bank (fun i=>2^b i) head (fun i=>Match.flip (r i)) (fun i=>2^b i) 0 := by
  have Q:Shear.Ready (antimix mode bank head) b (fun _=>0):=⟨q,fun _=>by simp,.wc 0⟩
  let E:=FreeReads.scan (antimix mode bank head) (fun i=>2^b i)
  have j:((antimix mode bank head).scan (fun i=>2^b i)).FreeWord During.j:=
    ⟨Can.second,q.hw.during⟩
  have lim i:2^r i<2^b i:=Nat.pow_lt_pow_right (by decide) (fit i)
  have pos:=(Q.link E).xor j ((q.power hj (fun i=>Nat.le_of_lt (fit i))).transfer E)
    (fun i=>i.hj) (fun _=>lim _)
  exact PathPaid.Turn.toE q.hw (.pull (pos:=fun i x=>flip x (r i)) pos
    (fun i _ h=>Nat.xor_lt_two_pow h (lim i)))

end Pro8.GrayBank

namespace Pro8.CounterSupport
open GrayBank Bench GrayMask
noncomputable section
variable [σ:Venue] {mode:Bool} {ι:Type u} {B:Bench mode ι}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {V:ι→Node} {A D x j:ι→Nat}
/- Binary phase table on the helper bits. Each live mask reads one
   bit, so the table can be compiled before touching the payload. -/
def s (v:Node) (j x:Nat) : Nat→σ.K
 | 0=>1
 | r+1=>s v j x r * (if GrayMask.count r.testBit v.m+1=v.p then if x.testBit (v.h j r) then -1 else 1 else 1)

theorem Ready.signM (g:Ready B V)
    (hx:B.WordIn (fun i=>(V i).k) x) (hj:B.WordIn (fun i=>(V i).k) j)
    (cj:∀i,j i<(V i).n):
    B.PolyMoves (fun i=>(V i).k) sc (fun i=>s (V i) (j i) (x i) (V i).J):=by
  let k i:=(V i).k
  let J i:=(V i).J
  let v (i:ι):=s (V i) (j i) (x i)
  refine loopPoly (t:=sc) (g.hJ.grain k) ((Small.self k).mono (fun i=>(V i).Jk)) v Can.one ?_
  let E:=FreeReads.climbs (t:=sc) B J v
  let C:=B.climbs J sc v
  let r:=climbIndex (t:=sc) (g.hJ.grain k) v
  have ready:=g.tools.transfer E
  have hp:=(g.hp.grain k).transfer E
  have hm:=(g.hm.grain k).transfer E
  have live:=GrayBank.sameM ((countM ready hm r (fun i=>(V i.i).mK)).add (.wc 1)) hp
  have h:=siteM ready hp hm ((g.ha.grain k).transfer E) ((g.hq.grain k).transfer E)
    (hj.transfer E) r (fun i=>(V i.i).mK) (fun i=>(V i.i).ak)
    (fun i=>(V i.i).digits) (fun i=>(V i.i).ck)
  have p:=ready.power h fun i=>Nat.le_trans (Nat.le_of_lt ((V i.i).hits _ (cj i.i) _ i.hj)) (V i.i).tk
  have z:=bitValue ((hx.transfer E).div p)
  have one:C.PolyMoves (fun i=>k i.i) sc (fun _=>1):=Can.one
  have val:=live.dry.branch one (z.dry.branch one one.neg)
  refine ((PolyMoves.token (t:=sc) B J k v).mul val).congr fun i=>?_
  simp only [v,s,Node.h,GrayMask.bit,decide_eq_true_eq]
  split <;>simp [*]
  split <;>simp [*] <;>rfl

end
end Pro8.CounterSupport

namespace Pro8.Binary
open GrayBank Bench CounterSupport
open WeightedAdjacency (flip subset unity)
noncomputable section
variable [σ:Venue] {mode:Bool} {ι:Type u} {B:Bench mode ι}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {V:ι→Node} {k a b U F:ι→Nat}
def cube (a b:Nat) : Op := S (fun j=>Match.flip (a+j)) b
theorem cube_row (a b:Nat) (v:Line) (y:Nat) :
    Match.Arc.cube b (Slab.slice a b v (Slab.row a b y)) (Slab.col a b y) = cube a b v y := by
  simp only [cube,Match.Arc.cube,Op.sum_apply]
  refine S_congr fun j hj=>?_
  have t:=(Slab.move a b (Slab.row a b y) _ (Slab.col_lt a b y) j hj).1
  rw [Slab.cell_eq] at t
  exact congrArg v t.symm

theorem cube_paid (q:SpinBlock.Ready (antimix mode bank head) k)
    (ha:(antimix mode bank head).FreeWord a) (hb:(antimix mode bank head).FreeWord b)
    (fit:∀i,a i+b i≤k i) (child:Child mode cl bank b U F) :
    Executes mode cl bank (fun i=>2^k i) head (fun i=>cube (a i) (b i))
      (fun i=>3*2^k i+Slab.rows (k i) (b i)*U i) (fun i=>Slab.rows (k i) (b i)*F i) := by
  have t:=Slab.rollingCharged (a:=a) (n:=b) (head:=head) (work:=U) (fee:=F)
    (fun i x=>Match.Arc.cube (b i) x) (fun i x=>cube (a i) (b i) x)
    (fun i=>cube_row (a i) (b i)) (fun i=>Slab.dyadic (fit i))
    (q.power ha (fun i=>by have:=fit i;omega)) hb
    (q.power hb (fun i=>by have:=fit i;omega)) child
  exact (Slab.emit q.hw t (h:=.skip) (q:=.skip)).mono (fun i=>by
    have:=Slab.rows_le (k i.1) (b i.1);dsimp;omega) (fun _=>Nat.le_refl _)

/- The oriented cube is a single ordinary cube flanked by signs. The
   period-four sequence +,+,−,− evaluates each sign from Hamming weight.
   This works over the base field without adjoining a fourth root. -/
def tone (r b x:Nat):σ.K:=Match.phase (Match.countBits x b+r)
theorem oriented [Venue.Char0] {b j:Nat} (hj:j<b) (a x:Nat):
    tone 3 b (Slab.col a b x) * tone 0 b (Slab.col a b (flip x (a+j)))=
      if x.testBit (a+j) then (1:σ.K) else -1:=by
  have e:Slab.col a b (flip x (a+j))=flip (Slab.col a b x) j:=by
    simp only [Slab.col,WeightedAdjacency.flip,Nat.xor_div_two_pow,Nat.xor_mod_two_pow,
      Nat.pow_add,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide:1<2) hj)]
  have q:(Slab.col a b x).testBit j=x.testBit (a+j):=by
    simp [Slab.col,Nat.testBit_mod_two_pow,hj,Nat.testBit_div_two_pow,Nat.add_comm]
  have shift (n:Nat):Match.phase (n+3) = -Match.phase (n+1):=by
    rw [show n+3=n+1+2 by omega,Match.phase,Match.phase,Nat.add_div_right _ (by decide:0<2),
      pow_succ,mul_neg,mul_one]
  rw [e,tone,tone,shift,Nat.add_zero (Match.countBits _ _),neg_mul,Match.phase_flip hj,q]
  split <;> simp [opp]

def aim (a b:Nat):Op:=diag (fun x=>tone 3 b (Slab.col a b x))*
  (cube a b*diag (fun x=>tone 0 b (Slab.col a b x)))

theorem aimPaid (g:SpinBlock.Ready (antimix mode bank head) k)
    (ha:(antimix mode bank head).FreeWord a) (hb:(antimix mode bank head).FreeWord b)
    (fit:∀i,a i+b i≤k i) (room:∀i,b i≤k i-k i/4) (child:Child mode cl bank b U F):
    Executes mode cl bank (fun i=>2^k i) head (fun i=>aim (a i) (b i))
      (fun i=>5*2^k i+Slab.rows (k i) (b i)*U i) (fun i=>Slab.rows (k i) (b i)*F i):=by
  let ctx:=antimix mode bank head
  let T i:=2^b i
  have lim (i:ι):b i≤k i:=Nat.le_trans (room i) (Nat.sub_le ..)
  have size:ctx.FreeWord T:=g.power hb lim
  let E:=FreeReads.scan ctx T
  have p:=countM (g.transfer E) ((hb.grain k).transfer E) (scanIndex (size.grain k)) (fun i=>lim i.i)
  have w (r:Nat):=table_paid (cl:=cl) g ha hb fit room (fun i=>tone r (b i))
    (Tree.sign_at ((p.add (.wc r)).div (.wc 2)))
  have t:=Bare.chain (w 3) (Bare.chain (cube_paid g ha hb fit child) (w 0))
  exact t.mono (fun _=>by dsimp;omega) (fun _=>by dsimp;simp)
end
end Pro8.Binary

section
open Pro8 JointSelector Bare ChargedChart MixedLifts ShortMark
namespace Pro8.Binary
variable [σ:Venue]
section
open Pro8.CubeReturn (Z)
open Pro8.WeightedAdjacency (flip same_bit)
noncomputable section

def spin (a b:Nat):Op:=(2:σ.K)⁻¹ • aim a b
def pivot (i:Nat):Op:=Match.flip i * Z i

omit σ in
private theorem changed (x i:Nat):(flip x i).testBit i= !(x.testBit i):=by
  simp [WeightedAdjacency.flip,Nat.testBit_xor]

theorem pivots [Venue.Char0] (a b:Nat):
    aim a b=S (fun i=>pivot (a+i)) b:=by
  rw [aim,cube,S_mul,S_lmul]
  refine S_congr fun i hi=>Op.point fun f x=>?_
  simp only [pivot,Op.mul_apply,Match.flip,Z,Bare.pull,diag_apply,changed]
  rw [←mul_assoc,oriented hi]
  cases x.testBit (a+i) <;>rfl

private theorem rotateAt [Venue.Char0] (a:Nat) {b i:Nat} (hi:i<b) (u v:Op)
    (other:∀j,j≠a+i→Commute (pivot j) u)
    (near:Path.ad (pivot (a+i)) u=v+v):Path.ad (spin a b) u=v:=by
  have h:Path.ad (S (fun j=>pivot (a+j)) b) u=v+v:=by
    rw [Path.ad,S_mul,S_lmul,←S_sub,S_pick hi]
    · exact near
    intro j _ n;rw [(other (a+j) (by omega)).eq,diagonal]
  rw [spin,pivots,CubeReturn.scaleL,h,←Op.dbl,←Op.smul_mul_smul,inv_mul_cancel two_ne_zero,Op.smul_one]

theorem rotateZ [Venue.Char0] (a:Nat) {b i:Nat} (hi:i<b):
    Path.ad (spin a b) (Z (a+i))=Match.flip (a+i):=by
  refine rotateAt a hi _ _ ?_ ?_
  · intro j h
    refine Op.point fun f x=>?_
    simp only [pivot,Z,Op.mul_apply,Match.flip,pull,diag_apply,same_bit x h]
    rw [mul_left_comm]
  refine Op.point fun f x=>?_
  cases e:x.testBit (a+i) <;>
    simp [Path.ad,pivot,Z,Match.flip,pull,diag_apply,changed,e,one_mul,neg_mul,sub_eq_add_neg,opp]

theorem rotateX [Venue.Char0] (a:Nat) {b i:Nat} (hi:i<b):
    Path.ad (spin a b) (Match.flip (a+i))= -Z (a+i):=by
  refine rotateAt a hi _ _ ?_ ?_
  · intro j h
    refine Op.point fun f x=>?_
    simp only [pivot,Z,Op.mul_apply,Match.flip,pull,diag_apply,changed,same_bit x h.symm,
      CliffordCNOT.flip_comm x j (a+i)]
  refine Op.point fun f x=>?_
  have t:flip (flip x (a+i)) (a+i)=x:=by simp [WeightedAdjacency.flip,Nat.xor_assoc]
  cases e:x.testBit (a+i) <;>
    simp [Path.ad,pivot,Z,Match.flip,pull,diag_apply,changed,e,t,one_mul,neg_mul,sub_eq_add_neg,opp]
end

def degree (p m:Nat):Nat→Nat
  | 0=>0
  | n+1=>if GrayMask.count n.testBit m+1=p then degree p m n+1 else degree p m n

omit σ in
set_option maxRecDepth 4000 in
theorem live:degree 4 7 128=35:=by decide

noncomputable section
def translate (a u:Nat):Op:=Bare.pull (fun x=>MarkerBits.move a u x)
theorem translate_zero (a:Nat):translate a 0=1:=by
  refine Op.point fun f x=>congrArg f ?_
  simp [MarkerBits.move]
theorem translate_xor (a u i:Nat):
    translate a (u ^^^ 2^i)=translate a u*Match.flip (a+i):=by
  refine Op.point fun f x=>congrArg f ?_
  simp only [MarkerBits.move,MarkerBits.shiftXor,WeightedAdjacency.flip,Nat.pow_add,Nat.xor_assoc]

end
end

end Pro8.Binary
end

section
/- One occupied bit at every physical site. The parity response only
   depends on the XOR displacement, so every helper row is usable. -/
open OAI.PowerSaving.Modulus
namespace Pro8.CounterSupport
open GrayMask
set_option maxHeartbeats 1200000

private theorem totalMod {n:Nat} {f g:Nat→Nat} (h:∀s<n,f s%2=g s%2):
    Bill.total f n%2=Bill.total g n%2:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [Bill.Prefix.step,Bill.Prefix.step,Nat.add_mod,Nat.add_mod (Bill.total g n),
      ih (fun s hs=>h s (by omega)),h n (by omega)]

variable {p m a q n c i j y:Nat}
theorem flip_mass (c j:Nat) (hy:y<slots p m a q n):
    mass p m a q n (c ^^^ 2^y) j%2=(mass p m a q n c j+observe p m a q j y)%2:=by
  let f (s:Nat):=if s=y then observe p m a q j s else 0
  have e:Bill.total f (slots p m a q n)=observe p m a q j y:=by
    rw [Bill.total,Ranges.pick (f:=f) hy]
    · simp [f]
    intro s _ ne
    simp [f,ne]
  rw [←e,mass,mass,←Bill.add_total]
  refine totalMod fun s _=>?_
  by_cases h:s=y
  · subst s
    cases z:c.testBit y <;>simp [f,bit,z] <;>omega
  simp [f,h,Ne.symm h]

theorem apply_move (hi:i<n) (c j:Nat):
    mass p m a q n (c ^^^ toggle p m a q i (2^m)) j%2=
    (mass p m a q n c j+response p m a q i j)%2:=by
  unfold response
  suffices h:∀r≤2^m,mass p m a q n (c ^^^ toggle p m a q i r) j%2=
      (mass p m a q n c j+Bill.total (fun u=>if count u.testBit m+1=p then
        observe p m a q j (site p m a q i u) else 0) r)%2 from h _ (Nat.le_refl _)
  intro r hr
  induction r with
  | zero=>simp [toggle,Bill.Prefix.start]
  | succ r ih=>
    rw [toggle,Bill.Prefix.step,←Nat.xor_assoc]
    by_cases h:count r.testBit m+1=p
    · rw [ite_eq_left h,ite_eq_left h,flip_mass _ _ (site_lt hi hr),←Nat.add_assoc,
        Nat.add_mod,ih (by omega),←Nat.add_mod]
    simp [h,ih (by omega)]

theorem rowLaw (v:Node) (hi:i<v.n) (c:Nat):v.l.RowLaw v.T i c:=by
  constructor
  · intro j _ ne ok
    have z:=off_response v.dyadic rfl v.cap v.hq ne ok
    simp only [Node.l,layout,Node.T,Node.toggle,Node.J,Node.m,apply_move hi,
      Nat.add_mod _ (response _ _ _ _ _ _) _,z,Nat.add_zero,Nat.mod_mod]
  simp only [Node.l,layout,Node.T,Node.toggle,Node.J,Node.m,apply_move hi,
    Nat.add_mod _ (response _ _ _ _ _ _) _,on_response _ _ _ v.dyadic]

end Pro8.CounterSupport

end

namespace Pro8.CounterSupport
open GrayBank Bench CubeReturn
namespace Slide
/- Transfer the payload from any consecutive field of the wire address
to any other, preserving all unrelated wires as a reversible reindexing.
The two rotations in each direction are fused into one scalar pull. -/
open Slab
def perm (n q r x:Nat):=atCell q n (row r n x) (col r n x)
theorem restore (n q r y:Nat) {t:Nat} (ht:t<2^n):
    perm n r q (atCell q n y t)=atCell r n y t:=by
  have h:=Nat.mod_lt y (Nat.two_pow_pos q)
  simp only [perm,row,col,atCell,cat_div h,cat_mod h,cat_div ht,cat_mod ht,rebuild]

noncomputable section
variable [σ:Venue]
theorem slide (n q r:Nat):Bare.pull (perm n q r) * Binary.cube q n * Bare.pull (perm n r q) = Binary.cube r n:=by
  rw [Binary.cube,Binary.cube,S_lmul,S_mul]
  refine S_congr fun j hj=>Op.point fun f x=>congrArg f ?_
  let y:=row r n x
  let t:=col r n x
  have ht:t<2^n:=col_lt ..
  have h:=(Slab.move r n (row r n x) _ (col_lt r n x) j hj).1
  rw [cell_eq] at h
  change perm n r q (WeightedAdjacency.flip (atCell q n y t) (q+j)) = WeightedAdjacency.flip x (r+j)
  rw [(Slab.move q n y t ht j hj).1,restore _ _ _ _ (WeightedAdjacency.valid_flip ht hj)]
  exact h.symm

variable {mode:Bool} {ι:Type u} {cl:Paint} {port:Port} {bank:Bank port ι}
  {hdr:Ty} {head:ι→hdr.Cell} {k q n r U F:ι→Nat}

theorem route (h:SpinBlock.Ready (antimix mode bank head) k)
    (hq:(antimix mode bank head).FreeWord q)
    (hr:(antimix mode bank head).FreeWord r)
    (hn:(antimix mode bank head).FreeWord n)
    (a:∀i,q i+n i≤k i) (c:∀i,r i+n i≤k i) :
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>Bare.pull (perm (n i) (q i) (r i))) (fun i=>2^k i) 0:=by
  let E:=FreeReads.scan (antimix mode bank head) (fun i=>2^k i)
  have j:((antimix mode bank head).scan (fun i=>2^k i)).FreeWord During.j:=
    ⟨Can.second,h.hw.during⟩
  have xq:=(h.power hq (fun i=>by have:=a i;omega)).transfer E
  have xr:=(h.power hr (fun i=>by have:=c i;omega)).transfer E
  have xn:=(h.power hn (fun i=>by have:=c i;omega)).transfer E
  have y:=(((j.div xr).div xn).mul xr).add (j.residue xr)
  exact PathPaid.Turn.toE h.hw (.pull (pos:=fun i=>perm (n i) (q i) (r i))
    (((((y.div xq).mul xn).add ((j.div xr).residue xn)).mul xq).add (y.residue xq))
    (fun i _ ht=>cell_lt (dyadic (a i)) (row_lt (dyadic (c i)) ht) (col_lt ..)))

theorem move (h:SpinBlock.Ready (antimix mode bank head) k)
    (hq:(antimix mode bank head).FreeWord q)
    (hr:(antimix mode bank head).FreeWord r)
    (hn:(antimix mode bank head).FreeWord n)
    (a:∀i,q i+n i≤k i) (c:∀i,r i+n i≤k i)
    (z:Executes mode cl bank (fun i=>2^k i) head
      (fun i=>Binary.cube (q i) (n i)) U F):
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>Binary.cube (r i) (n i)) (fun i=>U i+2*2^k i) F:=by
  have p:=Bare.chain (Bare.chain (route h hq hr hn a c) z) (route h hr hq hn c a)
  simp only [slide] at p
  exact p.mono (fun _=>by dsimp;omega) (fun _=>by dsimp;simp)


end
end Slide
end Pro8.CounterSupport

section
namespace Pro8.CounterSupport
namespace Rank
def before (f:Nat→Bool) (x:Nat):Nat:=Bill.total (fun i=>if f i then 1 else 0) x
def hit (f:Nat→Bool) (j i:Nat):Bool:=f i && decide (before f i=j)
def seek (f:Nat→Bool) (N j:Nat):Nat:=Bill.total (fun i=>if hit f j i then i else 0) N

variable {f:Nat→Bool} {x y N j:Nat}
theorem step (f:Nat→Bool) (x:Nat):before f (x+1)=before f x+if f x then 1 else 0:=rfl
theorem mono (f:Nat→Bool) (h:x≤y):before f x≤before f y:=by
  induction y with
  | zero=>rw [show x=0 by omega];exact Nat.le_refl _
  | succ y ih=>
    by_cases e:x=y+1
    · rw [e];exact Nat.le_refl _
    rw [step];exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)

theorem lt (h:x<y) (e:f x=true):before f x<before f y:=by
  have z:=mono f h
  rw [step,ite_eq_left e] at z
  exact z

theorem splitCount (f:Nat→Bool) (x:Nat):before f x+before (fun i=>!(f i)) x=x:=by
  induction x with
  | zero=>rfl
  | succ x ih=>rw [step,step];cases h:f x <;>simp only [Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_true,ite_false] <;> omega

theorem unique (hx:f x=true) (hy:f y=true) (eq:before f x=before f y):x=y:=by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (fun e=>Nat.ne_of_lt (lt e hy) eq.symm)
  exact Nat.le_of_not_gt (fun e=>Nat.ne_of_lt (lt e hx) eq)

theorem recover (h:x<N) (hx:f x=true):seek f N (before f x)=x:=by
  unfold seek
  rw [Bill.total,Ranges.pick h]
  · simp [hit,hx]
  intro y _ ne
  refine ite_eq_right ?_
  intro u
  rw [hit,Bool.and_eq_true,decide_eq_true_eq] at u
  exact ne (unique u.1 hx u.2)

theorem reached (h:j<before f N):∃x<N,f x=true ∧ before f x=j:=by
  induction N with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ N ih=>
    rw [step] at h
    by_cases e:j<before f N
    · obtain ⟨x,hx,hf,hj⟩:=ih e
      exact ⟨x,by omega,hf,hj⟩
    split at h
    next z=>exact ⟨N,Nat.lt_succ_self _,z,by omega⟩
    omega

theorem seek_lt (f:Nat→Bool) (pos:0<N) (j:Nat):seek f N j<N:=by
  by_cases e:j<before f N
  · obtain ⟨x,hx,hf,hj⟩:=reached e
    rw [←hj,recover hx hf];exact hx
  suffices seek f N j=0 by rw [this];exact pos
  rw [seek];apply Eq.trans _ (Bill.empty N)
  refine Bill.congr_total fun i hi=>ite_eq_right ?_
  intro u
  rw [hit,Bool.and_eq_true,decide_eq_true_eq] at u
  exact e (u.2 ▸ lt hi u.1)
end Rank
end Pro8.CounterSupport
end

section
open Nat (mul_le_mul_left mul_le_mul_right le_trans le_add_right ne_of_gt)
open Pro8 Pro8.Label Pro8.ListCode64
namespace Pro9.B10.Q64.SquarePanel
def root (k:Nat):=(logK k).sqrt+1

structure Ready (k:Nat):Prop where
 lo:128≤root k
 wide:128*root k≤logK k
 size:256*logK k≤k

theorem eventually:Tail Ready:=by
 refine ((log_growth.lift (far (256^2))).and (log_growth.lift (exponential 256 1))).mono ?_
 intro k ⟨a,b⟩
 have r:256≤(logK k).sqrt:=belowSqrt a
 have s:=sq_l (logK k)
 rw [Nat.pow_two] at s
 have t:=le_trans (mul_le_mul_right _ r) s
 rw [Nat.pow_one] at b
 refine ⟨by unfold root;omega,by unfold root;omega,?_⟩
 have p:0<k:=by by_cases h:k=0;subst k;exact False.elim (by contradiction);omega
 exact le_trans (mul_le_mul_left 256 (Nat.le_succ _)) (le_trans b (Nat.log2_self_le (ne_of_gt p)))

variable {k:Nat} (h:Ready k)
include h

end Pro9.B10.Q64.SquarePanel
end
