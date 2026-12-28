prelude
import Submission.DensePanel

namespace Pro9.B10.Q64.Fixed.StreamRoot
section
open SquarePanel Pro8 Pro8.Label Pro8.ListCode64 Pro8.Stream238
open Nat (le_trans le_of_lt le_of_eq le_refl mul_le_mul mul_le_mul_left mul_le_mul_right mul_pos
          le_mul_of_pos_left le_mul_of_pos_right pow_le_pow_left pow_le_pow_right two_pow_pos)
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1024
-- StreamSchedule
/- An integer schedule for the first streamed panel. -/

def z (k:Nat):=Y (Y k)
def J (k:Nat):=8*z k
def L (k:Nat):=Y (Y k/J k)
def order (k:Nat):=logK k - 64*(8*(1+logK (Y k)))
theorem order_eq (k:Nat):order k=logK k-64*J k:=by unfold order;rw [Nat.add_comm 1];rfl
def d (k:Nat):=2^L k-1
def home (k:Nat):Dense:=⟨L k,J k⟩
def tile (k:Nat):=4*((255*k)/(2048*queries (order k)*d k))
def panel (k:Nat):Panel:=⟨order k,J k+L k-1,L k,tile k⟩
def Good (k:Nat):Prop:=Ready k ∧ 8192*J k≤logK k
theorem eventual:Tail Good:=by
  have g:=(yg.next log_growth).lift (exponential (8192*8*2) 1)
  refine (eventually.and g).mono ?_
  rintro k ⟨r,e⟩
  rw [Nat.pow_one] at e
  have b:=le_trans e (Nat.log2_self_le (Nat.ne_of_gt (ypos k)))
  have l:0<Y (Y k):=ypos _
  change 8192*8*2*Y (Y k)≤Y k at b
  have t:Y k=logK k+1:=rfl
  have a:8192*J k≤logK k:=by unfold J z;omega
  exact ⟨r,a⟩

variable {k:Nat}
theorem positive (k:Nat):0<J k:=mul_pos (by decide) (ypos _)
theorem radix (k:Nat):(panel k).r=(home k).r:=by
  change 1+(L k+(J k+L k-1+3))=2*L k+3+J k
  have:=positive k;omega
theorem reach (k:Nat):order k≤(d k+1)*J k:=by
  have x:Y k/J k<2^L k:=Nat.lt_log2_self
  have b:0<2^L k:=two_pow_pos _
  unfold d
  rw [Nat.sub_add_cancel b]
  apply le_trans (Nat.sub_le ..)
  exact le_of_lt (Nat.lt_trans (Nat.lt_succ_self _) ((Nat.div_lt_iff_lt_mul (positive k)).mp x))
theorem smallL (k:Nat):L k≤z k:=ymono (Nat.div_le_self _ _)
theorem active (k:Nat):0<d k:=by
  have w:=pow_le_pow_right (by decide:0<2) (show 1≤L k from ypos _)
  unfold d;omega
theorem count (k:Nat):d k+1≤2^z k:=by
  unfold d
  rw [Nat.sub_add_cancel (two_pow_pos _)]
  exact pow_le_pow_right (by decide) (smallL k)
theorem thin (g:Good k):d k*J k≤2*Y k:=by
  have p:0<Y k/J k:=(Nat.le_div_iff_mul_le (positive k)).mpr
    (by rw [Nat.one_mul];have:=g.2;unfold Y;omega)
  have a:=mul_le_mul_right (J k) (le_trans (Nat.sub_le _ 1) (boundP p).2)
  rw [Nat.mul_assoc] at a
  exact le_trans a (mul_le_mul_left _ (Nat.div_mul_le_self ..))

theorem parameters (g:Good k):
    3≤order k ∧ order k+64*J k=logK k ∧ 128≤J k ∧ z k≤J k ∧ 0<k:=by
  have a:=g.2
  have l:0<z k:=ypos _
  have m:=g.1.size
  have u:=lmono (show 2^15≤Y k by unfold J at a;unfold Y;omega)
  rw [Nat.log2_two_pow] at u
  have h:16≤z k:=Nat.succ_le_succ u
  simp only [order_eq,J] at *
  omega

theorem packLimit (g:Good k):2048*queries (order k)*d k≤k:=by
  obtain ⟨_,a,h,v,p⟩:=parameters g
  have s:=le_trans (Nat.le_succ _) (count k)
  apply le_trans (mul_le_mul (mul_le_mul_left _ (Nat.sub_le (2^order k) 1)) s)
  rw [show (2048:Nat)=2^11 by rfl,←Nat.pow_add,←Nat.pow_add]
  exact le_trans (pow_le_pow_right (by decide) (show 11+order k+z k≤logK k by omega))
    (Nat.log2_self_le (Nat.ne_of_gt p))

/- The elementary area bound is unconditional, including all small jobs. -/
theorem layout (k : Nat) :
    let D := 2048*queries (order k)*d k
    256*foot (order k) (panel k).f=D*(255*k/D) := by
  intro D
  change 256*(2*(d k*(4*(255*k/D)))*queries (order k))=(2048*queries (order k)*d k)*(255*k/D)
  rw [show (2048:Nat)=256*2*4 by decide]
  ac0

theorem footprint (k : Nat) : 2*(panel k).f*(panel k).m ≤ k := by
  change foot (order k) (panel k).f ≤ k
  have h := le_trans (Nat.le_of_eq (layout k)) (Nat.mul_div_le _ _)
  omega

theorem fits (h:Good k):Fits k (order k) (panel k).f ∧ 128*(k-(panel k).n)≤k:=by
 let a:=order k
 let f:=(panel k).f
 let G:=d k
 have s:3≤a:=(parameters h).1
 have l:0<G:=active k
 have D0:0<queries a:=by have:=pow_le_pow_right (by decide:0<2) s;unfold queries;omega
 let D:=2048*queries a*G
 have U:D≤k:=packLimit h
 have p:0<D:=mul_pos (mul_pos (by decide) D0) l
 have v:1≤255*k/D:=(Nat.le_div_iff_mul_le p).mpr (by rw [Nat.one_mul];omega)
 have E:256*foot a f=D*(255*k/D):=layout k
 have y:=Nat.mod_add_div (255*k) D
 have z:=Nat.mod_lt (255*k) p
 rw [←E] at y
 have u:4≤f:=(le_mul_of_pos_right 4 v).via (le_mul_of_pos_left _ l)
 have small:256*a≤k:=le_trans (mul_le_mul_left _ (Nat.sub_le ..)) h.1.size
 change Fits k a f ∧ 128*(k-foot a f)≤k
 exact ⟨⟨s,u,Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right 4 _) _,by omega,by omega⟩,by omega⟩

theorem breadthUpper (h:Good k):(panel k).f≤2^(64*J k+2):=by
 have e:=(parameters h).2.1
 have a:2^order k≤2*queries (order k):=by have:=(fits h).1.count;unfold queries at *;omega
 apply Nat.le_of_mul_le_mul_left _ (two_pow_pos (order k))
 apply le_trans (mul_le_mul_right _ a)
 rw [Nat.mul_assoc,←Nat.pow_add,←Nat.add_assoc,e,Nat.add_assoc (logK k) 1 1,←Nat.add_assoc]
 apply le_trans (mul_le_mul_left 2 (fits h).1.use)
 rw [Nat.pow_succ']
 exact mul_le_mul_left _ (le_of_lt Nat.lt_log2_self)

theorem broad (h:Good k):2^(60*J k)≤(panel k).b:=by
  obtain ⟨_,e,lo,r,_⟩:=parameters h
  have s:d k≤2^(2*J k):=le_trans (Nat.le_succ _) (le_trans (count k)
    (pow_le_pow_right (by decide) (by omega)))
  have a:0<d k:=active k
  have z:0<queries (order k):=Nat.lt_of_lt_of_le (by decide:0<2) (fits h).1.two
  have p:0<2048*queries (order k)*d k:=Nat.mul_pos (Nat.mul_pos (by decide) z) a
  apply le_trans _ (le_mul_of_pos_left _ (by decide:0<4))
  apply (Nat.le_div_iff_mul_le p).mpr
  apply le_trans (mul_le_mul_left _ (Nat.mul_le_mul
    (mul_le_mul_left 2048 (Nat.sub_le (2^order k) 1)) s))
  rw [show 2048=2^11 by rfl,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
  have kp:0<k:=by have:=h.1.size;have:=h.1.wide;omega
  exact le_trans (pow_le_pow_right (by decide) (by omega:60*J k+(11+order k+2*J k)≤logK k))
    (le_trans (Nat.log2_self_le (Nat.ne_of_gt kp)) (le_mul_of_pos_left _ (by decide)))
theorem rowWidth (k:Nat):(panel k).r≤2*J k:=by
    rw [radix]
    change 2*L k+3+J k≤_
    have:=smallL k;have l:0<z k:=ypos _
    unfold J;omega
theorem chartBounds (k:Nat):(panel k).t+3≤2^J k ∧ Wire.g (panel k)≤2^J k:=by
  let B:=2^(z k+3)
  have x:=count k
  have e: (panel k).t+3≤B ∧ 2*(panel k).t+1≤B:=by
    change 3*d k+3≤2^(z k+3) ∧ 2*(3*d k)+1≤2^(z k+3)
    rw [Nat.pow_add];omega
  have l:0<z k:=ypos _
  have f:(panel k).t+1≤2^(z k+2):=by
    change 3*d k+1≤_;rw [Nat.pow_add];omega
  refine ⟨le_trans e.1 (pow_le_pow_right (by decide) (by unfold J;omega)),?_⟩
  apply le_trans (mul_le_mul x (mul_le_mul e.2 f))
  unfold B
  rw [←Nat.pow_add,←Nat.pow_add]
  exact pow_le_pow_right (by decide) (by unfold J;omega)

theorem pilots (_g:Good k):(panel k).M≤2^(5*J k):=by
  have t:(panel k).t≤2^J k:=le_trans (Nat.le_add_right ..) (chartBounds k).1
  have a:=pow_le_pow_right (by decide:0<2) (rowWidth k)
  apply le_trans (mul_le_mul t (mul_le_mul a a))
  rw [←Nat.pow_add,←Nat.pow_add,show J k+(2*J k+2*J k)=5*J k by omega]
  exact le_refl _

theorem area (g:Good k):steps (order k)^2*(panel k).f≤4*k:=by
  have a:2^order k≤2*queries (order k):=by have:=(fits g).1.two;unfold queries at *;omega
  apply le_trans (mul_le_mul_right _ (le_trans (root_size _) (mul_le_mul_left 2 a)))
  rw [←Nat.mul_assoc,Nat.mul_assoc (2*2)]
  exact mul_le_mul_left 4 (fits g).1.use

def localPrice (k q:Nat):=(panel k).t*q+64*(W 0 (panel k).f+2^(30*J k))
end

section
open SquarePanel Pro8 Pro8.Label Pro8.ListCode64
open Pro8.Stream238 (states)
open Nat (le_trans le_of_lt le_of_eq le_refl mul_le_mul mul_le_mul_left mul_le_mul_right mul_pos
          le_mul_of_pos_left le_mul_of_pos_right pow_le_pow_left pow_le_pow_right two_pow_pos)
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1024
-- StreamRoom
/- The streamed layout has to fit alongside every occupied data cell. -/
variable {k:Nat}

def rackSpace (k:Nat):=(panel k).b*(panel k).M
def chartSpace (k:Nat):=states (d k) (panel k).t*(panel k).m

theorem matched (k:Nat):Stream238.Arm.Match (panel k) (home k):=⟨radix k,rfl⟩

theorem ledger (g:Good k):4096*(chartSpace k*((panel k).t+3))≤k:=by
  have u:(panel k).m≤2^order k:=Nat.sub_le _ _
  obtain ⟨t,w⟩:=chartBounds k
  apply le_trans (mul_le_mul_left _ (mul_le_mul (mul_le_mul w u) t))
  rw [show 4096=2^12 by rfl,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
  obtain ⟨_,a,b,c,p⟩:=parameters g
  unfold logK at a
  exact le_trans (pow_le_pow_right (by decide) (by omega)) (Nat.log2_self_le (Nat.ne_of_gt p))

theorem rackFit (g:Good k):4096*rackSpace k≤k:=by
  have u:(panel k).b≤(panel k).f:=le_mul_of_pos_left _ (active k)
  apply le_trans (mul_le_mul_left _ (mul_le_mul (le_trans u (breadthUpper g)) (pilots g)))
  rw [show (4096:Nat)=2^12 by rfl,←Nat.pow_add,←Nat.pow_add]
  have m:=g.2
  obtain ⟨_,_,b,_,p⟩:=parameters g
  unfold logK at m
  exact le_trans (pow_le_pow_right (by decide) (by omega)) (Nat.log2_self_le (Nat.ne_of_gt p))

theorem key (g:Good k):4096*256*2^order k≤k:=by
  rw [show 4096*256=2^20 by rfl,←Nat.pow_add]
  obtain ⟨_,a,b,_,p⟩:=parameters g
  unfold logK at a
  exact le_trans (pow_le_pow_right (by decide) (by omega)) (Nat.log2_self_le (Nat.ne_of_gt p))

theorem labelSize (g:Good k):(panel k).r*(panel k).t≤256*(panel k).a:=by
  apply le_trans (mul_le_mul_right _ (rowWidth k))
  change 2*J k*(3*d k)≤256*order k
  rw [show 2*J k*(3*d k)=6*(d k*J k) by rw [show (6:Nat)=2*3 by rfl];ac0]
  have a:=thin g
  have:=g.2
  have b:=(parameters g).2.1
  have p:=positive k
  unfold Y at a
  omega

theorem labels (g:Good k):4096*((panel k).r*(panel k).t)≤k:=by
  apply le_trans (mul_le_mul_left _ (labelSize g))
  rw [←Nat.mul_assoc]
  exact le_trans (mul_le_mul_left _ (le_of_lt Nat.lt_two_pow_self)) (key g)

theorem extra (g:Good k):
    (panel k).top+chartSpace k*((panel k).t+3)+(panel k).m≤k:=by
  let c:=panel k
  have h:=rackFit g
  change 4096*(c.b*c.M)≤k at h
  have x:4096*c.rack.span≤3*k:=by
    change 4096*(2*c.b*c.M+c.b*c.M)≤_
    rw [Nat.mul_assoc 2];omega
  have v:4096*(c.b*(c.t*(c.P+1)))≤4*k:=by
    have t:c.P+1≤4*c.q:=by
      have:c.P≤c.q:=le_mul_of_pos_left _ c.pp
      have:=c.pp;omega
    apply le_trans (mul_le_mul_left _ (mul_le_mul_left _ (mul_le_mul_left _ t)))
    apply le_trans _ (mul_le_mul_left 4 h)
    unfold Panel.M;exact le_of_eq (by ac0)
  have l:=labels g
  have w:=ledger g
  have m:4096*256*c.m≤k:=le_trans (mul_le_mul_left _ (Nat.sub_le ..)) (key g)
  have y:256*c.n+k≤256*k:=(fits g).1.space
  have a:c.rack.cap=c.n+c.rack.span:=rfl
  change 4096*(c.r*c.t)≤k at l
  change 4096*(chartSpace k*(c.t+3))≤k at w
  change c.top+chartSpace k*(c.t+3)+c.m≤k
  rw [Panel.top,Panel.start,a]
  omega

theorem usable (g:Good k):Panel.Thin (panel k) k:=by
  have t:0<(panel k).t:=mul_pos (by decide:0<3) (active k)
  have l:=labels g
  have y:=key g
  have w:=extra g
  have q:order k≤2^order k:=le_of_lt Nat.lt_two_pow_self
  have a:(panel k).a=order k:=rfl
  rw [Panel.top] at w
  refine ⟨t,labelSize g,by omega,by omega,(fits g).1.count,?_⟩
  rw [a];omega
end
end Pro9.B10.Q64.Fixed.StreamRoot

section
open Nat (le_of_lt le_trans pow_le_pow_right lt_two_pow_self)
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing
open Venue hiding cat start
open Pro8 Pro8.SpinBlock Pro8.ListCode64 Pro8.JointSelector Pro8.MixedLifts
open Pro8.Label (Panel)
namespace Pro9.B10.Q64.Fixed.StreamRoot
-- StreamStock
/- Compute the integer schedule on the RAM. -/
def wing (k:Nat):=3*steps (order k)/2
open Bench Ty
noncomputable section
variable [σ:Venue] {mode:Bool} {ι:Type} {b:Bench mode ι} {k:ι→Nat}
  {r:Port} {bank:Bank r ι}
/- Compute the compact header directly. -/
theorem formulas (hk:b.PolyWord k) (h:∀i,Good (k i)):
    b.Computes tupleTy (fun i=>tuple (panel (k i))) ∧ b.PolyWord (fun i=>wing (k i)):=by
  have l:=hk.logarithm hk.small
  have y:=yWord hk
  have x:b.PolyWord fun i=>J (k i):=(WordIn.wc 8).mul (yWord y)
  have u:=y.div x
  have hbit:=(x.add (yWord u)).sub (.wc 1)
  have a:b.PolyWord fun i=>order (k i):=by simp only [order_eq];exact l.sub ((WordIn.wc 64).mul x)
  have m:=(a.pow2 (hk.small.mono fun i=>(usable (h i)).key)).sub (.wc 1)
  have z:=(yPower u).sub (.wc 1)
  have t:=(WordIn.wc 4).mul (((WordIn.wc 255).mul hk).div (((WordIn.wc 2048).mul m).mul z))
  have j:=((a.add (.wc 1)).div (.wc 2)).pow2 (hk.small.mono fun i=>
    le_trans (pow_le_pow_right (by decide:0<2) (show (order (k i)+1)/2≤order (k i) by have:=(parameters (h i)).1;omega))
      (usable (h i)).key)
  exact ⟨(a.dry.pair hbit.dry).pair ((yWord u).dry.pair t.dry),((WordIn.wc 3).mul j).div (.wc 2)⟩

theorem mountWing (mode:Bool) (hw:Small bank.B fun i=>2^k i) (h:∀i,Good (k i)):
    ∃s H,(antimix mode bank (s:=w) k).Moves (fun i=>2^k i) s H ∧
    let b:=antimix mode bank (s:=s) H
    Panel.ThinStock b k (fun i=>panel (k i)) ∧ b.FreeWord (fun i=>wing (k i)):=by
  let b:Bench mode ι:=⟨k,w,k⟩
  have hk:b.PolyWord k:=⟨Can.id,Small.self _⟩
  obtain ⟨T,x⟩:=formulas hk h
  have data:=(hk.dry.pair x.dry).pair T
  have l:Small bank.B k:=hw.mono fun _=>le_of_lt lt_two_pow_self
  have tool:(antimix mode bank (s:=w) k).Moves (fun i=>2^k i) toolsTy (fun i=>tools (k i)):=
    SpinBlock.prepare ⟨Can.id,l⟩ hw
  refine ⟨_,_,tool.pair (Can.ambient (linear data) hw),?_⟩
  let C i:=panel (k i)
  let β:=antimix mode bank (s:=p toolsTy (p (p w w) tupleTy)) fun i=>(tools (k i),(k i,wing (k i)),tuple (C i))
  have K:β.FreeWord k:=⟨Can.second.fst.fst,l⟩
  have z:SpinBlock.Ready β k:=⟨hw,Can.first⟩
  have f i:Panel.Thin (C i) (k i):=usable (h i)
  have r:β.Now tupleTy (fun i=>tuple (C i)):=Can.second.snd
  have L:β.FreeWord (fun i=>(C i).L):=⟨r.snd.fst.toPoly _,l.mono fun i=>(f i).bdL.via (f i).bdR⟩
  have a:β.FreeWord (fun i=>(C i).b):=⟨r.snd.snd.toPoly _,l.mono fun i=>by
    have u:(C i).d>0:=by have:=(f i).time;unfold Panel.t at this;omega
    exact le_trans (Nat.le_mul_of_pos_left _ u) (Nat.le_of_mul_le_mul_left
      (le_trans (fits (h i)).1.fit (Nat.le_mul_of_pos_left (k i) (by decide:0<4))) (by decide:0<4))⟩
  have D:β.FreeWord (fun i=>(C i).d):=(z.power L fun i=>(f i).bdL.via (f i).bdR).sub (.wc 1)
  exact ⟨⟨⟨z,fun i=>(fits (h i)).1.fit,D.mul a⟩,f,K,⟨r.fst.fst.toPoly _,l.mono fun i=>(f i).bit⟩,
    ⟨r.fst.snd.toPoly _,l.mono fun i=>by change (C i).H≤k i;have:=(f i).bdR;unfold Panel.r Panel.J at this;omega⟩,L,a⟩,
    ⟨Can.second.fst.snd,x.small.trans l⟩⟩

end
end Pro9.B10.Q64.Fixed.StreamRoot
end

section
open Nat (le_trans le_of_lt le_refl mul_le_mul_left mul_le_mul_right le_mul_of_pos_left
  le_mul_of_pos_right two_pow_pos pow_le_pow_right pow_le_pow_left)
open Pro8 Pro8.ListCode64 Pro8.Label
namespace Pro9.B10.Q64.Fixed.StreamPilot
open SquarePanel
open StreamRoot hiding L
open Ambient.Pilot
set_option maxHeartbeats 1600000
-- StreamPilot

variable {k:Nat} (h:Good k)
include h
theorem dimensions :
    0<(panel k).M ∧ (panel k).b≤(panel k).M^32 ∧
    2^(60*J k)≤L (panel k) ∧ L (panel k)≤2^(77*J k):=by
  let c:=panel k
  have t:=active k
  have u:0<c.t:=Nat.mul_pos (by decide:0<3) t
  have z:0<c.M:=Nat.mul_pos u (Nat.mul_pos (two_pow_pos _) (two_pow_pos _))
  have hr:J k+1≤c.r:=by
    unfold c
    rw [radix]
    change J k+1≤2*StreamRoot.L k+3+J k
    omega
  have b:c.b≤2^(64*J k+2):=le_trans (le_mul_of_pos_left _ t) (breadthUpper h)
  have m:2^(2*c.r)≤c.M:=by
    rw [Nat.two_mul,Nat.pow_add]
    exact le_mul_of_pos_left _ u
  refine ⟨z,?_,le_trans (broad h) (le_mul_of_pos_left _ (Nat.mul_pos (by decide) z)),?_⟩
  · apply le_trans b
    apply le_trans _ (pow_le_pow_left m 32)
    rw [←Nat.pow_mul]
    exact pow_le_pow_right (by decide) (by omega)
  apply le_trans (Nat.mul_le_mul (mul_le_mul_left 32 (pilots h)) b)
  rw [show 32=2^5 by rfl,←Nat.pow_add,←Nat.pow_add]
  exact pow_le_pow_right (by decide) (by have:=(parameters h).2.2.1;omega)
theorem small (u:Nat) (v:u≤2^J k):u*L (panel k)≤k:=by
  apply le_trans (Nat.mul_le_mul v (dimensions h).2.2.2)
  rw [←Nat.pow_add]
  exact le_trans (pow_le_pow_right (by decide) (by have w:=h.2;unfold logK at w;omega))
    (Nat.log2_self_le (Nat.ne_of_gt (parameters h).2.2.2.2))
omit h in
theorem narrow {ι:Type} {K:ι→Nat} (g:∀i,Good (K i)) (u:Nat):
    ∃D:Nat,∀i,u*L (panel (K i))≤K i+D:=by
  refine ⟨u*2^(77*u),fun i=>?_⟩
  by_cases x:u≤J (K i)
  · exact le_trans (small (g i) _ (le_trans x (le_of_lt Nat.lt_two_pow_self))) (Nat.le_add_right ..)
  exact le_trans (mul_le_mul_left _ (le_trans (dimensions (g i)).2.2.2
    (pow_le_pow_right (by decide) (mul_le_mul_left _ (by omega))))) (Nat.le_add_left ..)

theorem logBound:logK (L (panel k))≤77*J k:=by
  have hi:=lmono (dimensions h).2.2.2
  rwa [Nat.log2_two_pow] at hi
end Pro9.B10.Q64.Fixed.StreamPilot
end

section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty
open Venue hiding cat start
open Pro8 JointSelector MixedLifts Label Label.Panel JordanTape
open Nat (mul_le_mul_left mul_le_mul_right le_of_lt le_of_eq le_refl le_trans two_pow_pos)
namespace Pro9.B10.Q64.Fixed.StreamRoot
set_option maxHeartbeats 2200000
-- StreamNeed
variable [σ:Venue]
theorem stock {mode:Bool} {ι:Type} {b:Bench mode ι} {k:ι→Nat} (e:∀i,Good (k i))
    (w:ThinStock b k (fun i=>panel (k i))):
    Stream238.Wire.Stock b k (fun i=>panel (k i)) (fun i=>home (k i)):=by
  refine ⟨w,fun _=>matched _,fun i=>extra (e i),?_,?_,?_⟩
  · intro i
    change 8*chartSpace (k i)≤k i
    have h:=ledger (e i)
    have a:=Nat.le_mul_of_pos_right (chartSpace (k i)) (show 0<(panel (k i)).t+3 by omega)
    omega
  · intro i
    have h:=rackFit (e i)
    unfold rackSpace at h
    let c:=panel (k i)
    change 4096*(c.b*c.M)≤_ at h
    change 4*(2*c.b*c.M+c.b*c.M)≤_
    rw [Nat.mul_assoc 2];omega
  · intro i
    have h:=rackFit (e i)
    have p:=Nat.lt_of_lt_of_le (two_pow_pos _) (broad (e i))
    exact le_trans (Nat.le_mul_of_pos_left _ p) (le_trans (Nat.le_mul_of_pos_left _ (by decide:0<4096)) h)
end Pro9.B10.Q64.Fixed.StreamRoot
end

section
open Nat (le_trans le_of_lt le_of_eq le_refl mul_le_mul mul_le_mul_left mul_le_mul_right mul_pos
          le_mul_of_pos_left le_mul_of_pos_right pow_le_pow_left pow_le_pow_right two_pow_pos)
open Pro8 Pro8.Label Pro8.Label.Panel Pro8.ListCode64 Pro8.Stream238
namespace Pro9.B10.Q64.Fixed.StreamRoot
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
-- StreamInvoice
variable {k:Nat}

def units (c:Panel):=((((c.t*Wire.g c)*Wire.g c)*2^c.L)*c.P)*c.P
def block (k:Nat):=2^(29*J k)
def signedRate (k:Nat):=Y k^129
theorem smallWork (g:Good k):
    let c:=panel k
    units c*signedRate k ≤ block k ∧ c.M*c.M≤block k ∧
    signedRate k≤block k ∧ c.t*block k≤2^(30*J k):=by
  let c:=panel k
  obtain ⟨time,w⟩:=chartBounds k
  have t:c.t≤2^J k:=le_trans (Nat.le_add_right ..) time
  have l:2^c.L≤2^J k:=pow_le_pow_right (by decide) (le_trans (smallL k) ((parameters g).2.2.2.1))
  have p:c.P≤2^(2*J k):=pow_le_pow_right (by decide) (rowWidth k)
  have s:signedRate k≤2^(17*J k):=by
    apply le_trans (pow_le_pow_left (show Y k≤2^z k from le_of_lt Nat.lt_log2_self) 129)
    rw [←Nat.pow_mul]
    exact pow_le_pow_right (by decide) (by unfold J;omega)
  unfold block
  refine ⟨?_,?_,le_trans s (pow_le_pow_right (by decide) (by omega)),?_⟩
  · apply le_trans (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul t w) w) l) p) p) s)
    simp only [←Nat.pow_add]
    exact pow_le_pow_right (by decide) (by omega)
  · apply le_trans (mul_le_mul (pilots g) (pilots g))
    rw [←Nat.pow_add]
    exact pow_le_pow_right (by decide) (by omega)
  · apply le_trans (mul_le_mul_right _ t)
    rw [←Nat.pow_add]
    exact pow_le_pow_right (by decide) (by omega)

def linkWork (c:Panel) (v q:Nat):=
  allWork v c.M (v*q+2*v) (v+units c*(40*v+v+1))
def linkFee (c:Panel) (k u q:Nat):=
  5*(4*(u*(2^k*q))+3*(units c*(6*(u*(2^k*signedRate k)))))
end Pro9.B10.Q64.Fixed.StreamRoot
end

section
open OAI.PowerSaving hiding Line
section
open OAI.PowerSaving.RAM Bench Ty
open Venue hiding cat start
open Pro8 JointSelector MixedLifts Label Label.Panel JordanTape Stream238
open Nat (mul_le_mul_left le_of_lt le_refl le_trans two_pow_pos pow_le_pow_right)
namespace Pro9.B10.Q64.Fixed.StreamRoot
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
-- StreamSupply
theorem wide (k:Nat):(home k).Wide (panel k).m:=by
  have h:=reach k
  have e:0<2^L k:=two_pow_pos _
  unfold d at h
  rw [Nat.sub_add_cancel e,Nat.mul_comm] at h
  exact le_trans (Nat.sub_le (2^order k) 1) (pow_le_pow_right (by decide:0<2) h)

theorem room {k:Nat} (g:Good k):(panel k).top≤k-(panel k).m:=by
  have:=extra g
  omega

theorem fdown {k:Nat} (g:Good k):(panel k).f<k:=by
  have a:=(fits g).1.fit
  have b:=(fits g).1.nonzero
  omega
end Pro9.B10.Q64.Fixed.StreamRoot
end

section
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing
open Venue hiding cat start
open Nat (le_trans le_of_lt le_refl pow_le_pow_right two_pow_pos)
namespace Pro8.Stream238
open JointSelector Bare ChargedChart MixedLifts JordanProduct Shear
open Hinge (chunk)
set_option maxHeartbeats 1800000
noncomputable section
-- StreamLeg
variable [σ:Venue]
open Bench Ty Label Label.Panel Label.Motion

open Resolver DigitArith 
namespace Wire
open Nat (le_mul_of_pos_left mul_le_mul_left)
universe u
variable {mode:Bool} {ι κ:Type u} {b:Bench mode ι} {o:Bench mode κ}
 {φ:κ→ι} {K:ι→Nat} {C:ι→Panel} {V:ι→Dense}

open CounterSupport.Batch (len)
namespace Stock
variable (q:Stock b K C V)
include q
theorem position:b.FreeWord fun i=>Stream238.home (C i).m (C i).d (C i).t:=
 (q.slots.mul q.t).add ((q.d.mul ((((WordIn.wc 2).mul q.t).add (.wc 1)).mul (q.t.add (.wc 1)))).mul q.m)

theorem limit (i:ι):(C i).top+g (C i)*(C i).m*((C i).t+1)≤K i-(C i).m:=by
 have l:=q.space i
 have y:=Nat.mul_le_mul_left (g (C i)*(C i).m) (show (C i).t+1≤(C i).t+3 by omega)
 omega

theorem smaller (i:ι): (C i).m≤g (C i)*(C i).m ∧ g (C i)*(C i).m<K i ∧ (C i).m+(C i).m≤K i/2:=by
 have l:=q.small i
 have y:=(q.shape i).mp
 have a:=Nat.le_mul_of_pos_left (C i).m (count_pos (C i))
 omega

theorem weight (plain:Bool) (p:Route):
 Signal b (fun i=>(C i).m) (fun i=>(C i).m) K
    (fun i=>Arm.lamp (C i) p (Arm.tune plain (C i))):=by
 intro κ d φ j t E a z hj _
 cases p with
 |free=>
   refine (((q.move E).arm (q.move E).m plain a z hj).toPoly _).congr fun i=>?_
   simp only [Arm.lamp,Arm.tune,ite_true,ite_eq_left (hj i)]
 |coded r=>
    refine (Can.one.toPoly _).congr fun i=>?_
    simp only [Arm.lamp,prefixGain,reduceCtorEq,ite_false,ite_eq_left (hj i)]

end Stock

def legWork (c:Panel)(k u:Nat):=routeWork c.t (2^k)
 (allWork (2^k) c.M (u+2*2^k) (work c k))
def legFee (c:Panel)(k r f:Nat):=Stream238.fee c.t
 (Slab.rows k (g c*c.m)*(r*(2^(g c*c.m)*len k^129)))
 (Slab.rows k c.m*(r*(2^c.m*len k^129))) (5*(4*f+3*cost c k r))

namespace Stock
variable {cl:Paint}{r:Port}{bank:Bank r ι}{hdr:Ty}{head:ι→hdr.Cell}{R U F:ι→Nat}

theorem leg_paid [Venue.Char0] (plain:Bool) (q:Stock (antimix mode bank head) K C V)
 (sigma:Supply mode cl bank K R)
 (pilot:Executes mode cl bank (fun i=>2^K i) head (fun i=>Bare.T (C i).M (C i).b) U F)
 (p:Route):
 Executes mode cl bank (fun i=>2^K i) head
  (fun i=>Arm.leg (C i) (V i) p (K i-(C i).m) (Arm.tune plain (C i)))
  (fun i=>legWork (C i) (K i) (U i)) (fun i=>legFee (C i) (K i) (R i) (F i)):=by
 have init:=sigma id (fun i=>g (C i)*(C i).m) (fun i=>(q.smaller i).2.1)
 have last:=sigma id (fun i=>(C i).m) (fun i=>Nat.lt_of_le_of_lt (q.smaller i).1 (q.smaller i).2.1)
 have links:=q.links_paid sigma pilot p (Arm.style p)
 let A i:=orient (Arm.style p) (Arm.letters (C i) (V i) p)
 let B i:=Arm.lamp (C i) p (Arm.tune plain (C i))
 have zero (i:ι)(j y:Nat)(h:(C i).m≤j):B i j y=0:=by
   unfold B Arm.lamp
   split <;> exact ite_eq_right (Nat.not_lt_of_ge h)
 have sep (i:ι):Apart (A i) (gain (K i-(C i).m) (B i)) (C i).m (C i).d (C i).L (C i).t (C i).top:=
   (Arm.splitGain (V i) p _ (B i) (q.limit i)).oriented _
 exact pathPaid (letters:=A) (pay:=B) (R:=fun i=>(C i).d) (H:=fun i=>(C i).L)
   (sf:=fun i=>R i*(2^(g (C i)*(C i).m)*len (K i)^129))
   (ef:=fun i=>R i*(2^(C i).m*len (K i)^129))
   (Arm.style p) q.kit q.top q.m q.t q.m q.k q.slots q.position
   (fun i=>(q.shape i).time) sep q.limit (fun i=>(q.smaller i).2.2) zero
   (fun e x y a b=>q.weight plain p e x y a b) init last links
end Stock
end Wire
end
end Pro8.Stream238
end

section
open OAI.PowerSaving.RAM Bench Ty
open Venue hiding cat start
open Pro8 JointSelector MixedLifts Label Label.Panel JordanTape Stream238
namespace Pro9.B10.Q64.Fixed.StreamRoot
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
-- RootStream
/- Streamed outer panel with polynomial state. The reconstruction, machine and accounting
   here all use Native2's characteristic-zero exact RAM interface. -/
variable [σ:Venue] [Venue.Char0]

theorem assemble (plain:Bool) {mode:Bool} {cl:Paint} {ι:Type} {hdr:Ty} {head:ι→hdr.Cell}
    {r:Port} {bank:Bank r ι} {k R U V W A B:ι→Nat} {C:ι→Panel} {D:ι→Dense}
    (stock:Wire.Stock (antimix mode bank head) k C D)
    (w:∀i,(D i).Wide (C i).m) (rm:∀i,(C i).top≤k i-(C i).m)
    (sign:Wire.Supply mode cl bank k R)
    (center:Slab.Walsh mode cl bank (fun i=>(C i).f) W)
    (pilot:Executes mode cl bank (fun i=>2^k i) head (fun i=>Bare.T (C i).M (C i).b) U V)
    (work:∀i,triWork (k i) (Wire.legWork (C i) (k i) (U i))≤A i)
    (fee:∀i,triFee (k i) (C i).f (W i) (Wire.legFee (C i) (k i) (R i) (V i))≤B i):
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>Arm.readout plain (C i) (k i)) A B:=by
  have legs:=stock.leg_paid plain (U:=U) (F:=V) sign pilot
  have run:=stock.toThinStock.denseReadout (plain:=plain) (E:=D)
    (U:=fun i=>Wire.legWork (C i) (k i) (U i))
    (F:=fun i=>Wire.legFee (C i) (k i) (R i) (V i))
    (wf:=W) stock.matchD w rm center legs
  exact run.mono (fun i=>work i.1) (fun i=>fee i.1)
end Pro9.B10.Q64.Fixed.StreamRoot
end
end

