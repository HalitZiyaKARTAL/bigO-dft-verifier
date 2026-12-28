prelude
import Submission.StreamRoute

namespace Pro9.B10.Q64.Fixed.Fine
open SquarePanel
open StreamRoot Pro8 Pro8.Label Pro8.ListCode64 Pro8.Stream238
open Nat (le_trans le_of_lt mul_le_mul mul_le_mul_left mul_le_mul_right mul_pos
  le_mul_of_pos_left le_mul_of_pos_right pow_le_pow_left two_pow_pos)
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1024
-- FineBudget
/- Refinement of StreamSchedule. The existing signed and center terms
   incur no power of z after the outer wing is included. -/
variable {k:Nat}

theorem cheap:Tail fun k=>(65*J k)^2≤Y k:=by
  refine ((yg.next log_growth).lift (exponential ((65*8)^2) 2)).mono ?_
  intro k a
  rw [J,←Nat.mul_assoc,Nat.mul_pow]
  exact le_trans a (Nat.log2_self_le (Nat.ne_of_gt (ypos k)))

theorem pilot {P q G:Nat} (g:Good k) (qprice:q^2≤P*(panel k).b*J k*G) :
    ((panel k).t*q)^2≤(18*P)*((panel k).f*Y k*G):=by
  rw [Nat.mul_pow]
  apply le_trans (mul_le_mul_left _ qprice)
  let b:=(panel k).b
  change (3*d k)^2*(P*b*J k*G)≤_
  calc
    _ = (9*P)*((d k*b)*(d k*J k)*G):=by
      rw [Nat.pow_two (3*d k),show 9=3*3 by rfl]
      ac0
    _ ≤ (9*P)*((d k*b)*(2*Y k)*G):=mul_le_mul_left _ (mul_le_mul_right _ (mul_le_mul_left _ (thin g)))
    _ = (18*P)*((d k*b)*Y k*G):=by
      rw [show 18=9*2 by rfl];ac0


theorem center (g:Good k) (cost:(65*J k)^2≤Y k):
    W 0 (panel k).f ^ 2≤8*((panel k).f*Y k):=by
  let f:=(panel k).f
  have a:=ymono (breadthUpper g)
  have h: Y f≤65*J k:=by
    have l:=(parameters g).2.2.1
    unfold Y logK at *
    rw [Nat.log2_two_pow] at a
    unfold f;omega
  have p:0<f*Y f^2:=mul_pos (fits g).1.nonzero (Nat.pow_pos (ypos _))
  have s: W 0 f^2≤8*(f*Y f^2):=by
    unfold W fixedPower
    rw [Nat.pow_zero,Nat.mul_one]
    have l:=sq_l (f*Y f^2)
    apply le_trans (Inner.sqSum 1 1 (t:=f*Y f^2) (by decide) (by decide) (by omega) (by omega))
    omega
  exact le_trans s (mul_le_mul_left _ (mul_le_mul_left _ (le_trans (pow_le_pow_left h 2) cost)))

theorem signed (g:Good k):(2^(30*J k))^2≤(panel k).f:=by
  rw [←Nat.pow_mul,show 30*J k*2=60*J k by omega]
  exact le_trans (broad g) (le_mul_of_pos_left _ (active k))

def power (G:Nat→Nat) (k:Nat):=k*Y k*G k

end Pro9.B10.Q64.Fixed.Fine

section
open Pro8 Pro8.JointSelector Pro8.JordanTape
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Ty
namespace Pro9.B10.Q64.Fixed.Fine
-- FinePlan
/- A variable Walsh rate for the streamed root. -/
def W (G:Nat→Nat) (k:Nat):=(power G k).sqrt+1
def bill (G:Nat→Nat) (k:Nat):=2^k*W G k
def Solved [σ:Venue] (G:Nat→Nat):Prop:=
  ∀(mode:Bool) (cl:Paint),
  Can mode (fun i:Nat×Line=>2^i.1) (p w (TapeTy cl)) (TapeTy cl)
    (fun i=>(i.1,Tape.tab (2^i.1) i.2))
    (fun i=>Tape.tab (2^i.1) (WHT.walshLine i.1 i.2)) (fun i=>bill G i.1)

open SquarePanel
open Nat (le_trans le_of_lt mul_pos mul_le_mul mul_le_mul_left mul_le_mul_right le_mul_of_pos_right)
structure Factor (G:Nat→Nat):Prop where
  pos:∀k,0<G k
  mono:∀{a b},a≤b→G a≤G b
  small:∀D:Nat,Tail (fun k=>D*G k≤Y k)

structure Plan where
  G:Nat→Nat
  good:Factor G
  D:Nat
  live:0<D

namespace Plan
variable (d:Plan)
def scale (k:Nat):=d.D*Y k*d.G k
def pow (k:Nat):=k*d.scale k
def cost (k:Nat):=(d.pow k).sqrt+1
def due (k:Nat):=2^k*d.cost k
theorem eq (k:Nat):d.pow k=d.D*power d.G k:=by unfold pow scale power;ac0
theorem pos (k:Nat):0<d.scale k:=mul_pos (mul_pos d.live (ypos _)) (d.good.pos _)
theorem gain (k:Nat):k≤d.pow k:=le_mul_of_pos_right _ (d.pos k)
theorem lower (k:Nat):d.pow k≤d.cost k^2:=le_of_lt (sq_h _)
theorem rise {r k:Nat} (h:r≤k):d.scale r≤d.scale k:=
  mul_le_mul (mul_le_mul_left _ (ymono h)) (d.good.mono h)
theorem grow {r k:Nat} (h:r≤k):d.cost r≤d.cost k:=
  Nat.succ_le_succ (sqrt_mono (mul_le_mul h (d.rise h)))
theorem smallPrice:Tail fun k=>d.due k≤Fixed.bill 0 k:=by
  refine (d.good.small d.D).mono ?_
  intro k a
  apply mul_le_mul_left
  apply Nat.succ_le_succ
  apply sqrt_mono
  rw [fixedPower,Nat.pow_zero,Nat.mul_one,pow];apply mul_le_mul_left
  rw [scale,Nat.pow_two (Y k),Nat.mul_comm d.D,Nat.mul_assoc]
  exact mul_le_mul_left _ a
theorem toRate (k:Nat):d.due k≤d.D*bill d.G k:=by
  rw [due,bill,Nat.mul_left_comm]
  apply mul_le_mul_left
  have b:power d.G k<W d.G k^2:=sq_h _
  have s:d.D*power d.G k<(d.D*W d.G k)^2:=by
    rw [Nat.mul_pow]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left b d.live) (mul_le_mul_right _ (by rw [Nat.pow_two];exact Nat.le_mul_self _))
  rw [cost,d.eq]
  exact sqrt_hi s

end Plan
end Pro9.B10.Q64.Fixed.Fine
end

section
open Nat (le_trans le_of_lt mul_le_mul mul_le_mul_left mul_le_mul_right mul_pos
  le_mul_of_pos_left le_mul_of_pos_right pow_le_pow_left two_pow_pos)
open Pro8 Pro8.Label Pro8.Label.Panel Pro8.ListCode64 Pro8.Stream238
namespace Pro9.B10.Q64.Fixed.Fine
open StreamRoot
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
-- FineInvoice
/- Generic StreamInvoice with variable pilot charge. -/
variable {k:Nat}

def price (k q:Nat):=480*localPrice k q
private theorem localWorkBound {c:Panel} {v b m q w:Nat}
    (vt:0<v) (bt:0<b) (tt:0<c.t) (n:units c≤b) (r:c.M*c.M≤b) (pb:c.t*b≤m):
    2*(3*routeWork c.t v (linkWork c v q)+16*v)≤v*(480*(c.t*q+64*(w+m))):=by
  have bv:v≤b*v:=le_mul_of_pos_left _ bt
  have l:v+units c*(40*v+v+1)≤43*(b*v):=by
    have a:=mul_le_mul n (by omega:40*v+v+1≤42*v)
    rw [Nat.mul_left_comm b 42] at a
    omega
  have z:c.M*(c.M*v)≤b*v:=by rw [←Nat.mul_assoc];exact mul_le_mul_right _ r
  have u:linkWork c v q≤20*(v*q)+1000*(b*v):=by
    unfold linkWork allWork Shuttle.meter
    omega
  have a:=mul_le_mul_left c.t u
  rw [Nat.mul_add,Nat.mul_left_comm c.t 20,Nat.mul_left_comm c.t 1000] at a
  have t:c.t*(b*v)≤v*m:=by rw [←Nat.mul_assoc,Nat.mul_comm];exact mul_le_mul_left _ pb
  have t':c.t*v≤c.t*(b*v):=mul_le_mul_left _ bv
  have d:v≤c.t*v:=le_mul_of_pos_left _ tt
  have e:c.t≤c.t*v:=le_mul_of_pos_right _ vt
  unfold routeWork;dsimp only
  rw [Nat.mul_assoc 2 c.t,Nat.add_mul,Nat.one_mul,Nat.mul_left_comm c.t 3,
    Nat.mul_add c.t v,Nat.mul_comm c.t 2,Nat.mul_left_comm v 480,Nat.mul_add v,Nat.mul_left_comm v 64,
    Nat.mul_add v,Nat.mul_left_comm v c.t]
  omega

private theorem feeArithmetic {t s b q w v n d:Nat} (tt:0<t)
    (ss:s≤b) (ns:n*s≤b) (dt:t*b≤d):
    2*(3*Stream238.fee t (v*s) (v*s) (5*(4*(v*q)+3*(n*(6*(v*s)))))+2*(v*w))≤
      v*(480*(t*q+64*(w+d))):=by
  have e: t*(v*s)≤v*d:=by
    rw [Nat.mul_left_comm]
    exact mul_le_mul_left _ (le_trans (mul_le_mul_left _ ss) dt)
  have r: v*s≤t*(v*s):=le_mul_of_pos_left _ tt
  have a:t*(n*(v*s))≤v*d:=by
    rw [Nat.mul_left_comm n v,Nat.mul_left_comm t v]
    exact mul_le_mul_left _ (le_trans (mul_le_mul_left _ ns) dt)
  unfold Stream238.fee
  dsimp only
  rw [Nat.mul_assoc 2 t,Nat.mul_left_comm t 5,Nat.mul_add t,Nat.mul_left_comm t 4,
      Nat.mul_left_comm t 3,Nat.mul_left_comm n 6,Nat.mul_left_comm t 6,
      Nat.add_mul,Nat.one_mul,Nat.mul_left_comm v 480,Nat.mul_add v,Nat.mul_left_comm v 64,Nat.mul_add v,
      Nat.mul_left_comm v t]
  omega

def legWork (k q:Nat):=routeWork (panel k).t (2^k) (linkWork (panel k) (2^k) q)

theorem workCap (g:Good k)(q:Nat):
    triWork k (legWork k q)≤2^k*price k q:=by
  obtain ⟨u,m,_,r⟩:=smallWork g
  have s:0<signedRate k:=Nat.pow_pos (ypos _)
  exact localWorkBound (two_pow_pos _) (two_pow_pos _) (usable g).time
    (le_trans (le_mul_of_pos_right _ s) u) m r

def legFee (k u q:Nat):=
  let c:=panel k
  let x:=Wire.g c*c.m
  Stream238.fee c.t (Slab.rows k x*(u*(2^x*signedRate k)))
    (Slab.rows k c.m*(u*(2^c.m*signedRate k))) (linkFee c k u q)
theorem feeCap (g:Good k) (u q:Nat):
    triFee k (panel k).f (u*Fixed.bill 0 (panel k).f) (legFee k u q)≤u*2^k*price k q:=by
  let c:=panel k
  have x:Wire.g c*c.m≤k:=by
    change chartSpace k≤k
    exact le_trans (le_mul_of_pos_right _ (Nat.succ_pos _))
      (le_trans (le_mul_of_pos_left _ (by decide:0<4096)) (ledger g))
  have a:c.m≤k:=by have:=StreamRoot.extra g;unfold c;omega
  have b:c.f≤k:=le_trans (le_mul_of_pos_left _ (Nat.lt_of_lt_of_le (by decide:0<2) (fits g).1.two)) (fits g).1.use
  have row {m:Nat} (h:m≤k) (y:Nat):Slab.rows k m*(u*(2^m*y))=u*2^k*y:=by
    rw [Nat.mul_left_comm,←Nat.mul_assoc (Slab.rows ..),Slab.rows,←Nat.pow_add,Nat.sub_add_cancel h, Nat.mul_assoc]
  obtain ⟨n,_,s,z⟩:=smallWork g
  unfold triFee legFee linkFee Fixed.bill
  dsimp only
  rw [row x,row a,row b,←Nat.mul_assoc u,←Nat.mul_assoc u]
  exact feeArithmetic (usable g).time s n z
end Pro9.B10.Q64.Fixed.Fine
end
