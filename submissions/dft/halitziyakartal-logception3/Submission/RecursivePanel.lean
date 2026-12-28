prelude
import Submission.PanelLayout
import Submission.StreamCosts

set_option maxRecDepth 12000

section
open Nat (le_of_eq le_of_lt le_trans mul_le_mul mul_le_mul_left mul_le_mul_right le_refl
  le_mul_of_pos_left le_mul_of_pos_right two_pow_pos pow_le_pow_right pow_le_pow_left)
open Pro8 Pro8.ListCode64 Pro8.Label
namespace Pro9.B10.Q64.Fixed.Nested
open SquarePanel
open StreamRoot hiding L
open Pro8.CounterSupport.Batch (rate128)
section
-- NestedCap
/- A streamed core inside the compact pilot. Charge the actual inner full
   sum and the marker transform before scaling the ticks. -/

variable {k:Nat} (h:Good k) (d:Deep k)
include h d
local notation "c" => panel k

omit d in
theorem logs : Y (L c)≤78*J k ∧ Y (c).M≤3*J k:=by
  have a:logK (L c)≤77*J k:=StreamPilot.logBound h
  have b: (c).M≤2^(3*J k-1):=by
    have x:(c).t≤2^(2+z k):=by
      rw [Nat.pow_add]
      exact mul_le_mul (by decide:3≤2^2) (le_trans (Nat.le_succ _) (count k))
    apply le_trans (mul_le_mul x (le_refl ((c).P*(c).P)))
    unfold Panel.P
    rw [←Nat.pow_add,←Nat.pow_add,radix]
    apply pow_le_pow_right (by decide)
    change 2+z k+(2*StreamRoot.L k+3+J k+(2*StreamRoot.L k+3+J k))≤_
    have:=smallL k
    have:=(parameters h).2.2.1
    unfold J at *
    omega
  have b:=lmono b
  rw [Nat.log2_two_pow] at b
  have v:=positive k
  unfold Y logK at *
  omega
end

section
section
-- RestartCap
/- Arbitrary smaller plain panel. The scale argument g absorbs both
   the local coefficient and the smaller recurrence. -/

def gateC:=(9+1)^2
def tickC:=37^2*3*gateC*2
def C:=672^2*(1+912)^2
variable {k:Nat} (h:Good k) (d:Deep k) (p:Nat→Nat) (g:Nat)
include h d
local notation "c" => panel k

theorem advance (pos:0<g) (small:p (L c)^2≤f c*Y (L c)*g):
    (3+p (L c)+rate128 (c).M)^2≤gateC*(f c*J k*g):=by
  have v:p (L c)^2≤78*(f c*J k*g):=by
    apply le_trans small
    apply le_trans (mul_le_mul_right _ (mul_le_mul_left _ (logs h).1))
    exact le_of_eq (by ac0)
  have u:0<f c*g:=Nat.mul_pos (by have:=(setup h d).fwide;omega) pos
  have a: (3+rate128 (c).M)^2≤(3+1)^2*(f c*g):=
    Inner.sqSum 3 1 (by decide) (by decide)
      (le_mul_of_pos_right _ u) (by rw [Nat.one_pow,Nat.one_mul];exact le_trans (meterRate h d) (le_mul_of_pos_right _ pos))
  rw [Nat.add_right_comm,Nat.add_comm (3+_)]
  refine Inner.sqSum 9 1 (by decide) (by decide) (by omega) ?_
  rw [Nat.one_pow,Nat.one_mul,Nat.mul_right_comm (f c),Nat.mul_comm (f c*g)]
  exact le_trans a (mul_le_mul_right _ (by have:=(parameters h).2.2.1;omega))

theorem runTicks (pos:0<g) (small:p (L c)^2≤f c*Y (L c)*g):
    (ticks c*(3+p (L c)+rate128 (c).M))^2≤tickC*((c).b*J k^2*g):=by
  rw [Nat.mul_pow]
  apply le_trans (mul_le_mul (tickCost h d) (advance h d p g pos small))
  apply le_trans (mul_le_mul_right _ (mul_le_mul_left _
    (mul_le_mul_left _ (logs h).2)))
  apply le_trans _ (le_trans (mul_le_mul_left (37^2*3*gateC)
    (mul_le_mul_right g (mul_le_mul_right (J k^2) (setup h d).data))) ?_)
  · exact le_of_eq (by rw [Nat.pow_two (J k)];ac0)
  exact le_of_eq (by unfold tickC;ac0)

theorem capped (pos:0<g) (small:p (L c)^2≤f c*Y (L c)*g):
    cost p (panel k)^2≤C*(panel k).b*J k^2*g:=by
  have w:((c).M*f c)^2≤(c).b*J k^2*g:=le_trans (restRate h d)
    (le_trans (le_mul_of_pos_right _ (Nat.pow_pos (positive k))) (le_mul_of_pos_right _ pos))
  unfold cost
  rw [Nat.mul_pow]
  have t:=runTicks h d p g pos small
  rw [C,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc]
  apply mul_le_mul_left
  apply Inner.sqSum 1 912 (by decide) (by decide)
  · simp only [Nat.mul_assoc] at w ⊢;omega
  simp only [Nat.mul_assoc] at t
  unfold tickC gateC at t;omega
end

section
-- RestartPrice
/- A single sufficient growth inequality covers the ordinary and fee
   estimates, including the work needed to wrap the inner stream. -/
def price (G:Nat→Nat) (k:Nat):=Nat.sqrt ((panel k).f * Y k * G k)
def directC:=(2800000+64*4)^2
def A:=(2*480)^2*directC*8
variable {k:Nat} {G:Nat→Nat}

theorem leg {q r:Nat} (g:Good k) (cheap:(65*J k)^2≤Y k) (pos:0<r)
    (input:q^2≤C*(panel k).b*J k*r):
    (2*Fine.price k q)^2≤(2*480)^2*directC*((panel k).f*Y k*r):=by
  let a:=(panel k).t*q
  let b:=W 0 (panel k).f
  let x:=2^(30*J k)
  let y:=(panel k).f*Y k*r
  have s:b^2≤8*y:=le_trans (Fine.center g cheap) (mul_le_mul_left _ (le_mul_of_pos_right _ pos))
  have t:x^2≤y:=le_trans (Fine.signed g) (le_trans (le_mul_of_pos_right _ (ypos k)) (le_mul_of_pos_right _ pos))
  rw [Fine.price,←Nat.mul_assoc,Nat.mul_pow,Nat.mul_assoc]
  apply mul_le_mul_left
  change (a+64*(b+x))^2≤directC*y
  apply Inner.sqSum 2800000 (64*4) (by decide) (by decide)
  · exact le_trans (Fine.pilot g input) (mul_le_mul_right _ (by decide))
  rw [Nat.mul_pow,Nat.mul_pow 64 4,Nat.mul_assoc]
  exact mul_le_mul_left _ (Inner.sqSum 3 1 (by decide) (by decide) (by omega) (by omega))

variable (p:∀k,0<G k) (grow:Tail fun k=>A*z k*G (L (panel k)) ≤G k)
local notation "c" => panel k
include p
theorem fit (h:Good k) (d:Deep k):
    cost (price G) c ^2≤C*(c).b*J k*(J k*G (L c)):=by
  have v:=capped h d (price G) (G (L c)) (p _) (sq_l _)
  rw [Nat.pow_two (J k)] at v
  exact le_trans v (le_of_eq (by ac0))

include grow
theorem close:Tail fun k=>2*Fine.price k (cost (price G) (panel k)) ≤ price G k:=by
  refine ((eventual.and Fine.cheap).and grow).mono ?_
  rintro k ⟨⟨⟨h,d⟩,cheap⟩,b⟩
  apply belowSqrt
  apply le_trans (leg h cheap (Nat.mul_pos (positive _) (p _)) (fit p h d))
  apply le_trans _ (mul_le_mul_left _ b)
  exact le_of_eq (by unfold A J;ac0)

omit grow in
theorem live {k:Nat} (h:Good k):1≤price G k:=by
  apply belowSqrt
  exact Nat.mul_pos (Nat.mul_pos (fits h).1.nonzero (ypos _)) (p _)
end
end
end Pro9.B10.Q64.Fixed.Nested
end

section
section
open Nat (mul_le_mul mul_le_mul_left mul_le_mul_right le_trans le_of_lt
  le_mul_of_pos_right le_mul_of_pos_left pow_le_pow_right pow_le_pow_left
  le_refl two_pow_pos mul_pos)
open Pro8 Pro8.ListCode64 Pro8.Label
namespace Pro9.B10.Q64.Fixed.Fine
open StreamRoot
open SquarePanel
open Fine.Plan (pow cost due lower rise grow)
-- FineRepair
/- No auxiliary powers of z are used. -/
private theorem smaller {r k a:Nat}(d:Fine.Plan)(h:r≤k)(e:a^2*4*(r+1)≤k):a*d.cost r≤d.cost k:=by
  let z:=d.scale r
  have p:0<z:=d.pos r
  have u:d.cost r^2≤4*((r+1)*z):=by
    have l:=Native2Sqrt.sqrt_le (d.pow r)
    have j:=Nat.le_mul_self (d.pow r).sqrt
    have f:d.pow r=r*z:=rfl 
    rw [cost,Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.succ_mul r z]
    omega
  apply (Nat.pow_le_pow_iff_left (by decide:(2:Nat)≠0)).mp
  rw [Nat.mul_pow]
  apply le_trans (mul_le_mul_left _ u)
  rw [←Nat.mul_assoc,←Nat.mul_assoc]
  apply le_trans _ (d.lower k)
  rw [pow]
  exact mul_le_mul e (d.rise h)

private theorem spread {k:Nat} (r:Good k):2^24*2^order k≤k:=by
  rw [←Nat.pow_add]
  have:=r.2
  have:=(parameters r).2.2.1
  have:=(parameters r).2.2.2.2
  apply le_trans (pow_le_pow_right (by decide) (show 24+order k≤logK k by rw [order_eq];omega))
  exact Nat.log2_self_le (by omega)

private theorem stepBudget {k:Nat}(r:Good k)(d:Fine.Plan):1024*steps (order k)≤d.cost k:=by
  apply (Nat.pow_le_pow_iff_left (by decide:(2:Nat)≠0)).mp
  rw [Nat.mul_pow]
  apply le_trans (mul_le_mul_left _ (root_size _))
  rw [←Nat.mul_assoc]
  apply le_trans (mul_le_mul_right _ (by decide:1024^2*2≤2^24))
  apply le_trans (spread r)
  apply le_trans _ (d.lower k)
  exact d.gain k

private theorem space {A k:Nat} (pos:1≤A) (r:Good k) (g:A≤J k):
    Halo.Room A (panel k).m (panel k).f (StreamRoot.wing k) k:=by
  have q:=r.2
  have t:=(parameters r).2.2.1
  have s:=(parameters r).2.2.2.2
  have large:16≤order k:=by rw [order_eq];omega
  have p:=fits r
  have m:1024*A*queries (order k)≤k:=by
    apply le_trans (mul_le_mul (mul_le_mul_left _ (le_of_lt Nat.lt_two_pow_self)) (Nat.sub_le (2^order k) 1))
    rw [show (1024:Nat)=2^10 by decide,←Nat.pow_add,←Nat.pow_add]
    exact le_trans (pow_le_pow_right (by decide) (show 10+A+order k≤logK k by rw [order_eq];omega))
      (Nat.log2_self_le (by omega))
  have y:1024*A≤queries (order k):=by
    have y₁:=pow_le_pow_right (by decide:0<2) (show 10+A≤order k by rw [order_eq];omega)
    rw [Nat.pow_add] at y₁
    have:=Nat.lt_two_pow_self (n:=A)
    unfold queries
    omega
  have f:=le_trans (mul_le_mul_right _ y) p.1.use
  have L:=Wing large
  refine ⟨pos,?_,L.2.1,L.2.2,?_⟩
  · change A*(queries (order k)+(panel k).f+2)+foot (order k) (panel k).f≤k
    have b:1024*A≤k:=le_trans (le_mul_of_pos_right _ p.1.nonzero) f
    have l:=p.1.space
    rw [Nat.mul_assoc] at m f
    simp only [Nat.mul_add]
    omega
  · have h:0<steps (order k):=two_pow_pos _
    exact (show ∀x:Nat,0<x→0<3*x/2 from by intro x v;omega) _ h

/- The same readout serves both jobs. Its factor two reserve cancels
   the four in the square-area bound before either charge is scaled. -/
private theorem readout {k q:Nat} (d:Fine.Plan) (h:Good k)
    (reserve:repairB≤d.D) (cap:2*q≤Nested.price d.G k):
    256*(steps (order k)*q)≤d.cost k:=by
  apply (Nat.pow_le_pow_iff_left (by decide:(2:Nat)≠0)).mp
  apply le_trans _ (d.lower k)
  rw [Nat.mul_pow,d.eq]
  apply mul_le_mul reserve
  have a:(2*q)^2≤(panel k).f*Y k*d.G k:=le_trans (pow_le_pow_left cap 2) (sq_l _)
  rw [Nat.mul_pow] at a
  apply Nat.le_of_mul_le_mul_left _ (by decide:0<4)
  rw [Nat.mul_pow,Nat.mul_left_comm]
  apply le_trans (mul_le_mul_left _ a)
  rw [←Nat.mul_assoc,←Nat.mul_assoc]
  apply le_trans (mul_le_mul_right _ (mul_le_mul_right _ (area h)))
  exact Nat.le_of_eq (by unfold power;ac0)

private theorem billLocal {x u s k c:Nat} (t:0<s) (a:2*u=3*s)
    (b:2^k*(1024*s)≤2^k*c) (v:256*(s*x)≤2^k*c):
    2^k+2^k+Halo.invoice u k x≤2^k*c:=by
  rw [Nat.mul_left_comm _ 1024,Nat.mul_comm (2^k) s] at b
  have z:=le_mul_of_pos_right s (two_pow_pos k)
  have w:=le_mul_of_pos_left (2^k) t
  simp only [Halo.invoice,Sparse.Paid.work,a,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_assoc]
  omega

private theorem localCover {x k:Nat} {d:Fine.Plan} (r:Good k)
    (e:256*(steps (order k)*x)≤2^k*d.cost k):
    2^k+2^k+Halo.invoice (StreamRoot.wing k) k x≤d.due k:=by
  have t:0<steps (order k):=two_pow_pos _
  have a:2*StreamRoot.wing k=3*steps (order k):=(Wing
    (show 16≤order k by have:=(parameters r).2.2.1;have:=r.2;rw [order_eq];omega)).1
  have b:=mul_le_mul_left (2^k) (stepBudget r d)
  exact billLocal t a b e

private theorem recursiveCover {A k y p:Nat} {d:Fine.Plan} (r:Good k)
    (tg:Halo.Room A (panel k).m (panel k).f (StreamRoot.wing k) k)
    (a:256*(steps (order k)*y)≤p*2^k*d.cost k):
    let c:=panel k
    Halo.tariff c.m c.f (StreamRoot.wing k) k y (p*d.due c.n) (p*d.due c.m) (p*d.due (k-c.n))≤p*(3*d.due k/4):=by
  let c:=panel k
  have l:c.n+c.m≤k:=tg.fits
  have v:c.n≤k:=by omega
  have w:c.m≤k:=by omega
  have normal:2*StreamRoot.wing k=3*steps (order k):=(Wing
    (show 16≤order k by have:=(parameters r).2.2.1;have:=r.2;rw [order_eq];omega)).1
  have tail:= (fits r).2
  have large:=r.1.lo
  have huge:=r.1.wide
  have size:=r.1.size
  have zz:1024^2*4*(c.m+1)≤k:=by
    change 1024^2*4*(2^order k-1+1)≤k
    have:=spread r
    have:=two_pow_pos (order k)
    omega
  have g:=smaller d w zz
  have gr:=smaller (a:=4) d (Nat.sub_le k c.n) (by unfold c;omega)
  let D:=Halo.card c.m (Halo.radius c.m (StreamRoot.wing k))
  have m:9*(D*2^(k-c.m-c.n)*d.due c.n)≤d.due k:=by
    rw [due,←Nat.mul_assoc (D*_),Nat.mul_assoc D,←Nat.pow_add,Nat.sub_add_cancel (by omega),
      ←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm 9 D]
    apply le_trans (mul_le_mul (mul_le_mul_right _ tg.rare) (d.grow v))
    change 2^c.m*2^(k-c.m)*d.cost k≤_
    rw [←Nat.pow_add,Nat.add_sub_of_le w]
    exact le_refl _
  have m₁:1024*(2^(k-c.m)*d.due c.m)≤d.due k:=by
    rw [due,←Nat.mul_assoc (2^(k-c.m)),←Nat.pow_add,Nat.sub_add_cancel w,Nat.mul_left_comm 1024]
    exact mul_le_mul_left _ g
  have m₂:4*(2^c.n*d.due (k-c.n))≤d.due k:=by
    rw [due,←Nat.mul_assoc (2^c.n),←Nat.pow_add,Nat.add_sub_of_le v,Nat.mul_left_comm 4]
    exact mul_le_mul_left _ gr
  rw [Nat.mul_assoc p] at a
  change 256*(steps (order k)*y)≤p*d.due k at a
  change 2*(2*StreamRoot.wing k)*y+(8*(2^(k-c.m)*(p*d.due c.m))+
    2*(D*2^(k-c.m-c.n)*(p*d.due c.n)))+2^c.n*(p*d.due (k-c.n))≤_
  have shift (x z:Nat):x*(p*z)=p*(x*z):=Nat.mul_left_comm ..
  simp only [shift,←Nat.mul_add p,normal]
  have b:1024≤d.due k:=le_trans (le_mul_of_pos_right _ (two_pow_pos _ : 0<steps (order k)))
    (le_trans (stepBudget r d) (le_mul_of_pos_left _ (two_pow_pos k)))
  have excess:8*(2^(k-c.m)*d.due c.m)+2*(D*2^(k-c.m-c.n)*d.due c.n)+
      2^c.n*d.due (k-c.n)+d.due k/8≤3*d.due k/4:=by omega
  have q:=mul_le_mul_left p excess
  rw [Nat.mul_add p] at q
  have t:=Nat.div_add_mod (d.due k) 8
  have t':=Nat.mod_lt (d.due k) (by decide:0<8)
  have le:d.due k≤16*(d.due k/8):=by omega
  have o:=mul_le_mul_left p le
  rw [Nat.mul_left_comm p 16] at o
  rw [←Nat.mul_assoc 2 3, Nat.mul_assoc (2*3)]
  simp only [Nat.mul_add p] at q ⊢
  omega

theorem repairCost (A:Nat)(pos:1≤A)(d:Fine.Plan) (reserve:repairB≤d.D):Tail fun k=>
    let c:=panel k
    let u:=StreamRoot.wing k
    let v:=2^k
    Halo.Room A c.m c.f u k ∧
    ∀p q:Nat, 2*q≤Nested.price d.G k →
      v+v+Halo.invoice u k (v*q)≤d.due k ∧
      Halo.tariff c.m c.f u k (p*v*q) (p*d.due c.n) (p*d.due c.m) (p*d.due (k-c.n))≤p*(3*d.due k/4):=by
  have big:Tail fun k=>A≤J k:=((yg.next yg) A).mono fun _ a=>le_trans a
    (le_mul_of_pos_left _ (by decide:0<8))
  refine (eventual.and big).mono ?_
  intro k ⟨r,h⟩
  have tg:=space pos r h
  refine ⟨tg,?_⟩
  intro p q cap
  have scale (v:Nat):256*(steps (order k)*(v*q))≤v*d.cost k:=by
    rw [Nat.mul_left_comm (steps _),Nat.mul_left_comm 256]
    exact mul_le_mul_left _ (readout d r reserve cap)
  exact ⟨localCover r (scale _),recursiveCover r tg (scale _)⟩
end Pro9.B10.Q64.Fixed.Fine
end
end

section
open Nat (le_add_right le_mul_of_pos_left le_mul_of_pos_right le_of_add_left_le
  le_of_add_right_le le_of_eq le_of_lt le_refl le_trans lt_of_lt_of_le
  mul_le_mul mul_le_mul_left mul_le_mul_right mul_succ pow_le_pow_right two_pow_pos)
open OAI.PowerSaving.RAM.SumRing
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty
open Venue hiding cat start
open Pro8 Pro8.JointSelector Pro8.Bare Pro8.Shear Pro8.Label Pro8.Label.Panel
open Pro8.MixedLifts Pro8.PathPaid
namespace Pro9.B10.Q64.Fixed.Plain
open StreamRoot (panel Good)
noncomputable section
theorem workOK {k f r:Nat} (p:1≤r) (h:2*f≤r) : 2^k+2^k*f≤2^k*r:=by
  rw [show 2^k+2^k*f=2^k*(1+f) by rw [Nat.mul_add,Nat.mul_one]]
  exact mul_le_mul_left _ (by omega)

theorem feeOK {k f r:Nat} (h:2*f≤r) (a:Nat) : a*2^k*f≤a*(3*(2^k*r)/4):=by
  rw [Nat.mul_assoc]
  have b:=mul_le_mul_left (2^k) h
  rw [Nat.mul_left_comm] at b
  exact mul_le_mul_left _ (by omega)

end
end Pro9.B10.Q64.Fixed.Plain
end
