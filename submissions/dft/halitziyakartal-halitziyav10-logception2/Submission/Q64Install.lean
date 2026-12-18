prelude
import Submission.PencilData
import Submission.SpinPlan
import Submission.FivePrograms

section
open Nat (add_le_add_left add_le_add_right add_pos_left le_add_right le_max_left le_max_right
  le_mul_of_pos_left le_mul_of_pos_right le_of_eq le_of_lt le_refl le_trans log2_self_le
  lt_log2_self lt_of_le_of_lt mul_le_mul mul_le_mul_left mul_le_mul_right mul_pos mul_pow ne_of_gt
  pow_le_pow_left pow_le_pow_right pow_one pow_pos pow_two sub_add_cancel succ_pos two_pow_pos)
namespace Pro9.B10.Q64
open Nat Pro8.SpinBlock Pro8.ListCode64
open Pro8.Label (Panel foot)
noncomputable section
set_option maxHeartbeats 1450000

section
def span (k:Nat):=(D k+Y (Y k)-1)/Y (Y k)
def height (k a:Nat):=16+Y a+a/span k
def letters (k a:Nat):=Y (a/height k a)
def chip (k a b:Nat):Panel:=⟨a,height k a,letters k a,b⟩
def leap (k a:Nat):=2*(chip k a 0).r+Y ((chip k a 0).t+1)
def chain (k:Nat):Nat→Nat
 |0=>degree k
 |i+1=>leap k (chain k i)
def nest (k i:Nat):=chip k (chain k i) 0
def acres (k:Nat):Nat→Nat
 |0=>1
 |i+1=>acres k i*(nest k i).d
def batch (k:Nat):=4*((255*k)/(2048*queries (degree k)*acres k 5))
def breadth (k:Nat):=acres k 5*batch k
def reach (k i:Nat):=breadth k/acres k i
def board (k i:Nat):=chip k (chain k i) (reach k (i+1))
def path (k:Nat):Nat→Nat
 |0=>1
 |i+1=>path k i*(nest k i).t

variable {k a b i:Nat}
theorem boundP {n:Nat} (p:0<n):n<2^Y n ∧ 2^Y n≤2*n:=by
 refine ⟨lt_log2_self,?_⟩
 rw [Y,Nat.pow_succ']
 exact mul_le_mul_left _ (log2_self_le (ne_of_gt p))
theorem ySmall (p:0<a):Y a≤a:=(Nat.log2_lt (ne_of_gt p)).mpr Nat.lt_two_pow_self
theorem ypow {a b:Nat}(p:0<a)(h:a<2^b):Y a≤b:=(Nat.log2_lt (ne_of_gt p)).mpr h

theorem dP (k a:Nat):0<(chip k a 0).d:=by
 have:=Nat.one_lt_two_pow (ne_of_gt (ypos (a/height k a)))
 change 0<2^Y (a/height k a)-1;omega
theorem tP (k a:Nat):0<(chip k a 0).t:=mul_pos (by decide) (dP k a)
theorem ap (k i:Nat):0<acres k i:=by
 induction i with
 |zero=>exact Nat.zero_lt_one
 |succ i ih=>exact mul_pos ih (dP _ _)
theorem pp (k i:Nat):0<path k i:=by
 induction i with
 |zero=>exact Nat.zero_lt_one
 |succ i ih=>exact mul_pos ih (tP _ _)
theorem wide (k a b:Nat):(chip k a b).Wide:=by
 let u:=a/height k a
 let d:=2^Y u-1
 have h:0<height k a:=by unfold height;have:=Nat.zero_le (a/span k);omega
 have e:u≤d:=by have l:u<2^Y u:=Nat.lt_log2_self;unfold d;omega
 have z:=Nat.div_add_mod a (height k a)
 have v:=Nat.mod_lt a h
 have j:=mul_le_mul_right (height k a) e
 change a+3*d≤(d+1)*(height k a+3)
 rw [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.one_mul,Nat.mul_comm d 3]
 rw [Nat.mul_comm (height k a)] at z
 unfold u d at *; omega

structure Local (k a:Nat):Prop where
 low:16≤a
 pos:0<span k
namespace Local
variable (h:Local k a)
include h
theorem clamps:
 let d:=(chip k a 0).d
 d≤2*span k ∧ d≤a ∧ d*height k a≤3*a:=by
 have b:=h.low
 have e:=h.pos
 let u:=a/height k a
 have p:16≤height k a:=by unfold height;have:=Nat.zero_le (a/span k);omega
 have g:height k a≤3*a:=by
   have:=ySmall (show 0<a by omega)
   have:=Nat.div_le_self a (span k);unfold height;have:=Nat.zero_le (a/span k);omega
 have n:=mul_div_le a (height k a)
 rw [Nat.mul_comm] at n
 have s:u<span k:=by
   rw [div_lt_iff_lt_mul (show 0<height k a by omega)]
   have:=Nat.mod_lt a e
   have:=Nat.div_add_mod a (span k)
   unfold height;rw [Nat.mul_add]
   have:=le_mul_of_pos_right (span k) (show 0<16+Y a by omega);omega
 change 2^Y u-1≤_ ∧ 2^Y u-1≤_ ∧ (2^Y u-1)*height k a≤_
 by_cases z:u=0
 · rw [z]; change 1≤_ ∧ 1≤_ ∧ 1*height k a≤_
   rw [Nat.one_mul];omega
 have l:2^Y u-1≤2*u:=(sub_le ..).via (boundP (Nat.pos_of_ne_zero z)).2
 have j:=mul_le_mul_left u p
 rw [Nat.mul_comm u 16] at j
 change u*height k a≤a at n
 refine ⟨by omega,by omega,(mul_le_mul_right _ l).via ?_⟩
 rw [Nat.mul_assoc];omega
omit h in
theorem bits:letters k a≤Y a:=ymono (div_le_self ..)
theorem dimension:
 let r:=(chip k a 0)
 r.t*(1+r.L)≤9*a ∧ r.r*r.t≤18*a ∧ r.t*leap k a≤45*a:=by
 let s:=chip k a 0
 have l:=(bits (k:=k) (a:=a))
 have j:1+s.L≤height k a:=by change 1+letters k a≤_;unfold height;have:=Nat.zero_le (a/span k);omega
 have e:s.t*height k a≤9*a:=by
   have v:s.d*height k a≤3*a:=h.clamps.2.2
   change 3*s.d*height k a≤_
   rw [Nat.mul_assoc];omega
 have m:s.r≤2*height k a:=by
   change 1+(letters k a+(height k a+3))≤_; unfold height;have:=Nat.zero_le (a/span k);omega
 have t:Y (s.t+1)≤2+s.L:=by
   apply ypow (succ_pos _)
   change 3*(2^s.L-1)+1<_
   have v:0<2^s.L:=two_pow_pos _
   rw [Nat.pow_add];omega
 have y:leap k a≤5*height k a:=by
   change 2*(1+(s.L+(height k a+3)))+Y (s.t+1)≤_
   have g:s.L≤Y a:=l
   unfold height;have:=Nat.zero_le (a/span k);omega
 change s.t*(1+s.L)≤9*a ∧ s.r*s.t≤18*a ∧ s.t*leap k a≤45*a
 refine ⟨(mul_le_mul_left _ j).via e,(mul_le_mul_right _ m).via ?_,(mul_le_mul_left _ y).via ?_⟩
 · rw [Nat.mul_assoc,Nat.mul_comm (height k a)];omega
 rw [Nat.mul_left_comm];omega
omit h in
theorem rise:16≤leap k a ∧ leap k a≤42+5*Y a+2*(a/span k):=by
 let s:=chip k a 0
 have t:Y (s.t+1)≤2+s.L:=by
   apply ypow (succ_pos _)
   change 3*(2^s.L-1)+1<_
   rw [Nat.pow_add];have:=two_pow_pos s.L;omega
 have l:s.L≤Y a:=(bits (k:=k) (a:=a))
 change 16≤2*(1+(s.L+(height k a+3)))+Y (s.t+1) ∧ 2*(1+(s.L+(height k a+3)))+Y (s.t+1)≤_
 unfold height;have:=Nat.zero_le (a/span k);omega
end Local

structure Zone (k:Nat):Prop where
 fat:128≤Y (Y k)
 eq:degree k+16*D k=logK k
 raw:32*D k≤logK k
 deep:16*Y (Y k)^2≤D k

theorem zones:Tail Zone:=by
 refine (((yg.next yg) 128).and ((rank_eq 16 (by decide)).and
    ((log_growth.lift (scale_small 32)).and (lg.lift (exponential 257 3))))).mono ?_
 intro k ⟨z,h,e,l⟩
 refine ⟨z,h.1,e,?_⟩
 let r:=Y (Y k)
 have b:257*r^3≤logK k+1:=l.via (log2_self_le (ne_of_gt (ypos _)))
 have c:0<r^3:=pow_pos (ypos _)
 have v:256*r^3≤logK k:=by omega
 apply (Nat.pow_le_pow_iff_left (by decide:(2:Nat)≠0)).mp
 apply le_trans _ (scale_square (logK k)).1
 rw [mul_pow,←Nat.pow_mul]
 apply le_trans _ (mul_le_mul_right r v)
 change 256*r^4≤256*r^3*r
 rw [Nat.pow_succ r 3,Nat.mul_assoc];exact le_refl _

namespace Zone
variable (g:Zone k)
include g
theorem high:16*Y (Y k)≤D k:=
 (mul_le_mul_left 16 ((le_mul_self _).viaEq (pow_two _).symm)).via g.deep
theorem tightSpan:D k≤span k*Y (Y k) ∧ span k*Y (Y k)≤D k+Y (Y k):=by
 let u:=D k+Y (Y k)-1
 have x:=Nat.mod_lt u (ypos (Y k))
 have y:=Nat.div_add_mod u (Y (Y k))
 rw [Nat.mul_comm] at y
 have:=g.high
 change D k≤u/Y (Y k)*Y (Y k) ∧ _
 unfold span u at *;omega
theorem increase:12*Y (Y k)<span k:=by
 have v:=g.deep.via g.tightSpan.1
 rw [pow_two,←Nat.mul_assoc] at v
 have h:=Nat.le_of_mul_le_mul_right v (ypos _)
 have:=g.fat;omega
theorem localP (a:Nat)(q:16≤a):Local k a:=⟨q,Nat.zero_lt_of_lt g.increase⟩
theorem smallRank:16≤degree k ∧ degree k≤Y k:=by
 have:=g.eq;have:=g.raw;have:=g.high;have:=g.fat;unfold Y;omega
theorem step {a:Nat} (l:a≤degree k):leap k a<3*D k:=by
 have p:a/span k≤D k:=by
   apply Nat.le_of_lt_succ
   rw [Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt g.increase),Nat.succ_mul]
   have e:=mul_le_mul_left (D k) g.tightSpan.1
   rw [←Nat.mul_assoc] at e
   have u:logK k*Y (Y k)≤D k*D k:=(scale_square (logK k)).1.viaEq (pow_two _)
   have:=Nat.le_of_mul_le_mul_right (u.via e) (ypos _)
   have:=g.eq;have:=g.increase;omega
 have u:=ymono (l.via g.smallRank.2)
 have t:=Local.rise (k:=k) (a:=a)
 have:=g.fat;have:=g.high;omega
theorem range (i:Nat):16≤chain k i ∧ chain k i≤degree k:=by
 induction i with
 |zero=>exact ⟨g.smallRank.1,le_refl _⟩
 |succ i ih=>
    have:=g.raw;have:=g.eq
    exact ⟨Local.rise.1,(le_of_lt (g.step ih.2)).via (by omega)⟩
theorem frame (i:Nat):Local k (chain k i):=g.localP _ (g.range i).1
theorem load (i:Nat):path k i*chain k i≤45^i*Y k:=by
 induction i with
 |zero=>simpa only [path,chain,Nat.pow_zero] using mul_le_mul_left 1 g.smallRank.2
 |succ i ih=>
   rw [path,chain,Nat.mul_assoc,Nat.pow_succ',Nat.mul_assoc 45]
   exact (mul_le_mul_left (path k i) (g.frame i).dimension.2.2).via
     (by rw [Nat.mul_left_comm];exact mul_le_mul_left 45 ih)
theorem bound (l:i≤5):path k i≤2^28*Y k:=
 (le_mul_of_pos_right _ (show 0<chain k i by have:=(g.range i).1;omega)).via
 ((g.load i).via (mul_le_mul_right _ ((pow_le_pow_right (by decide:0<45) l).via (by decide))))
end Zone

theorem covers (k i:Nat):(board k i).M≤queries (chain k (i+1)):=by
 let c:=board k i
 change c.t*(2^c.r*2^c.r)≤2^(2*c.r+Y (c.t+1))-1
 rw [Nat.pow_add,Nat.mul_comm 2,Nat.pow_mul,pow_two,Nat.mul_comm c.t]
 have:=Nat.mul_lt_mul_of_pos_left (Nat.lt_of_succ_lt (show c.t+1<2^Y (c.t+1) from lt_log2_self)) (mul_pos (two_pow_pos c.r) (two_pow_pos c.r))
 omega

theorem acres_dvd {l:Nat}(h:i≤l):acres k i∣acres k l:=by
 induction h with
 | refl=>exact Nat.dvd_refl _
 | step _ ih=>exact Nat.dvd_mul_right_of_dvd ih _
theorem acres_use (h:i≤5):acres k i*reach k i=breadth k:=
 Nat.mul_div_cancel' (Nat.dvd_mul_right_of_dvd (acres_dvd h) _)
theorem areaBound (k i:Nat):acres k i≤path k i:=by
 induction i with
 | zero=>exact le_refl _
 | succ i ih=>exact mul_le_mul ih (le_mul_of_pos_left _ (by decide:0<3))
theorem working (h:i<5):(board k i).f=reach k i:=by
 apply Nat.eq_of_mul_eq_mul_left (ap k i)
 rw [acres_use (le_of_lt h),←acres_use (k:=k) h,acres,Nat.mul_assoc]
 rfl
theorem countPos (k i:Nat):0<(board k i).M:=mul_pos (tP _ _) (Panel.pQ _)
theorem guard (k i:Nat):(board k i).t*1≤(board k i).M:=mul_le_mul_left _ (Panel.pQ _)

namespace Zone
variable (g:Zone k)
include g
theorem floors (i:Nat):(board k i).M≤2^(3*D k):=
 (covers k i).via ((Nat.sub_le ..).via (pow_le_pow_right (by decide) (le_of_lt (g.step (g.range i).2))))
theorem mark (i:Nat):
 let c:=board k i
 c.t*(1+c.L)<7*D k:=by
 let z:=Y (Y k)
 let c:=board k i
 have l:c.L≤z:=(Local.bits (k:=k) (a:=chain k i)).via (ymono ((g.range i).2.via g.smallRank.2))
 have d:c.t≤6*span k:=(mul_le_mul_left 3 (g.frame i).clamps.1).viaEq (by rw [←Nat.mul_assoc])
 have u:span k*z≤D k+z:=g.tightSpan.2
 have v:16*z≤D k:=g.high
 have e:128≤z:=g.fat
 have a:128*(1+c.L)≤129*z:=by omega
 have t:=mul_le_mul d a
 rw [Nat.mul_left_comm c.t 128,Nat.mul_mul_mul_comm] at t
 change c.t*(1+c.L)<_
 omega
theorem cover (i:Nat):
 let c:=board k i
 c.N*(c.t+1)≤2^(logK k-6*D k) ∧ logK c.N+6*D k<logK k:=by
 let c:=board k i
 let e:=2*c.r+Y (c.t+1)+c.t*(1+c.L)+c.a
 have l:e+6*D k<logK k:=by
    have x:=g.eq
    have d:c.a≤degree k:=(g.range i).2
    have a:2*c.r+Y (c.t+1)<3*D k:=g.step (g.range i).2
    have b:c.t*(1+c.L)<7*D k:=g.mark i
    unfold e;omega
 have h:c.N*(c.t+1)≤2^e:=by
    change ((2^c.r*2^c.r)*(2^c.t*2^(c.L*c.t)*c.m))*(c.t+1)≤_
    apply (mul_le_mul (mul_le_mul_left _ (mul_le_mul_left _ (Nat.sub_le (2^c.a) 1)))
      (le_of_lt (show c.t+1<2^Y (c.t+1) from lt_log2_self))).via
    rw [←Nat.pow_add,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
    exact pow_le_pow_right (by decide) (by unfold e;rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm c.t c.L];omega)
 have y:=lmono ((le_mul_of_pos_right _ (succ_pos _)).via h)
 rw [Nat.log2_two_pow] at y
 change _ ∧ logK c.N+6*D k<_
 exact ⟨h.via (pow_le_pow_right (by decide) (by omega)),by unfold logK at *;omega⟩
end Zone

def last (k:Nat):=Y (Y (Y (Y k)))
def demand (k i:Nat):=path k i*(if i=5 then queries (chain k i) else 1)
def gainC:Nat:=2^200
def gain (k:Nat):=gainC*Y k*last k^10

theorem y_mul {x y p:Nat}(l:x≤2^p*y):Y x≤p+Y y:=by
 by_cases z:x=0
 · rw [z];exact (ypos y).via (le_add_left ..)
 apply ypow (Nat.pos_of_ne_zero z)
 rw [Nat.pow_add]
 exact lt_of_le_of_lt l (Nat.mul_lt_mul_of_pos_left lt_log2_self (two_pow_pos _))
theorem path_eq (k i:Nat):path k i=3^i*acres k i:=by
 induction i with
 |zero=>exact rfl
 |succ i ih=>rw [path,ih,acres,Nat.pow_succ,Panel.t];ac_rfl

namespace Zone
variable (g:Zone k)
include g
theorem tailBound:chain k 5≤82+5*logK (last k):=by
 let z:=Y (Y k)
 let u:=Y z
 let v:=Y u
 have e:128≤z:=g.fat
 have c:12*z<span k:=g.increase
 have h:chain k 1<3*D k:=g.step (le_refl _)
 have p:chain k 1/span k≤3*z:=by
   apply Nat.le_of_lt_succ
   rw [div_lt_iff_lt_mul (Nat.zero_lt_of_lt c),succ_mul,Nat.mul_assoc,Nat.mul_comm z]
   have a:D k≤span k*z:=g.tightSpan.1
   omega
 have r (i:Nat):chain k (i+1)≤42+5*Y (chain k i)+2*(chain k i/span k):=
   (Local.rise (k:=k) (a:=chain k i)).2
 have j (i:Nat)(h:chain k i≤12*z):chain k (i+1)≤42+5*Y (chain k i):=by
   have b:=r i
   rw [div_eq_of_lt (lt_of_le_of_lt h c)] at b;omega
 have m:chain k 2≤12*z:=by
    have y:Y (chain k 1)≤z:=ymono ((g.range _).2.via g.smallRank.2)
    have:=r 1;simp only [Nat.reduceAdd] at this;omega
 have d:chain k 3≤62+5*u:=by
    have y:Y (chain k 2)≤4+u:=y_mul (m.via (mul_le_mul_right _ (by decide:12≤2^4)))
    have:=j 2 m;simp only [Nat.reduceAdd] at this;omega
 have l:u≤z:=ySmall (by omega)
 have a:0<u:=ypos _
 have b:0<v:=ypos _
 have f:v≤u:=ySmall a
 have n:chain k 4≤77+5*v:=by
    have y:Y (chain k 3)≤7+v:=y_mul (show chain k 3≤2^7*u by omega)
    have:=j 3 (by omega);simp only [Nat.reduceAdd] at this;omega
 have y:Y (chain k 4)≤7+Y v:=y_mul (show chain k 4≤2^7*v by omega)
 have:=j 4 (by omega);simp only [Nat.reduceAdd] at this
 change Y (chain k 4)≤7+(logK v+1) at y;change chain k 5≤82+5*logK v;omega
theorem spend (l:i≤5):demand k i^2*reach k i≤gain k*breadth k:=by
 have a:(if i=5 then queries (chain k i) else 1)≤2^82*last k^5:=by
    split
    · next e=>
       subst i
       apply le_trans (Nat.sub_le ..)
       apply (pow_le_pow_right (by decide:0<2) g.tailBound).via
       rw [Nat.pow_add,Nat.mul_comm 5,Nat.pow_mul]
       exact mul_le_mul_left _ (pow_le_pow_left (log2_self_le (ne_of_gt (ypos _))) _)
    exact mul_pos (two_pow_pos _) (pow_pos (ypos _))
 have j:path k i*reach k i=3^i*breadth k:=by
    rw [path_eq,Nat.mul_assoc,acres_use l]
 have u:path k i*3^i≤2^36*Y k:=(mul_le_mul (g.bound l) (pow_le_pow_right (by decide:0<3) l)).via (by
    rw [Nat.mul_right_comm];exact mul_le_mul_right _ (by decide))
 rw [demand,mul_pow,pow_two (path k i),Nat.mul_right_comm _ (_^2),Nat.mul_assoc (path k i) (path k i),j,←Nat.mul_assoc]
 apply (mul_le_mul (mul_le_mul_right _ u) (pow_le_pow_left a 2)).via
 rw [mul_pow,←Nat.pow_mul,←Nat.pow_mul]
 unfold gain gainC
 have e:(2:Nat)^200=2^36*2^(82*2):=(Nat.pow_add 2 36 (82*2))
 rw [e]
 exact le_of_eq (by simp only [show (2:Nat)*5=10 by rfl,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm])
end Zone
end

section
structure Fits (k a f:Nat):Prop where
 large:3≤a
 first:4≤f
 four:4∣f
 active:foot a f+a≤k
 space:256*foot a f+k≤256*k
namespace Fits
variable {k a f:Nat}(g:Fits k a f)
include g
theorem positive : 0<a := Nat.lt_of_lt_of_le (by decide:0<3) g.large
theorem nonzero : 0<f := Nat.lt_of_lt_of_le (by decide:0<4) g.first
theorem two : 2≤queries a := by
  have := pow_le_pow_right (by decide : 0<2) g.large
  unfold queries
  omega
theorem count : 0<queries a := Nat.lt_of_lt_of_le (by decide) g.two
theorem fit : 4*f≤k := by
  rw [show 4=2*2 from rfl,Nat.mul_assoc,Nat.mul_comm 2 (2*f)]
  exact (mul_le_mul_left (2*f) g.two).via (Nat.le_of_add_right_le g.active)
theorem f_lt : f<k := by have := g.fit; have := g.first; omega
theorem use : queries a*f≤k := by
  have := g.active
  rw [foot,Nat.mul_assoc,Nat.mul_comm f] at this
  omega
theorem taken : foot a f<k := by have := g.active; have := g.large; omega
theorem leftover : k-foot a f<k := by
  have : 0<foot a f := mul_pos (mul_pos (by decide) g.nonzero) g.count
  have := g.taken
  omega

end Fits
def low (k : Nat) := foot (degree k) (breadth k)
def rest (k : Nat) := k-low k
def wing (k:Nat):=3*steps (degree k)/2
theorem Wing {a:Nat}(b:16≤a):
 let m:=queries a
 let h:=3*steps a/2
 2*h=3*steps a ∧ Pro8.Halo.Law m (Pro8.Halo.radius m h) h ∧
 Pro8.Halo.card m (Pro8.Halo.radius m h)*9≤2^m:=by
 have h₁:=pow_le_pow_right (by decide:0<2) (by omega:2+(a+1)/2≤a)
 rw [Nat.pow_add] at h₁
 have h₂:∀j:Nat,2≤j→∃v,2^j=4*v:=by
    intro j e;exact ⟨2^(j-2),by rw [show 4=2^2 by rfl,←Nat.pow_add,Nat.add_sub_of_le e]⟩
 obtain ⟨v,hv⟩:=h₂ a (by omega)
 obtain ⟨u,hu⟩:=h₂ ((a+1)/2) (by omega)
 have hv':0<2^a:=two_pow_pos _
 dsimp only [steps,queries,Pro8.Halo.radius]
 refine ⟨by omega,⟨by omega,by omega⟩,Pro8.Halo.countRare (h:=2^((a+1)/2)) (l:=3*2^((a+1)/2)) (by omega) ?_ (by omega)⟩
 rw [←Nat.pow_add]
 exact (Nat.sub_le ..).via (pow_le_pow_right (by decide) (by omega))
structure WalshShape (k : Nat) : Prop where
  base : 64≤k
  fits : Fits k (degree k) (breadth k)
  zone : Zone k
  rank : degree k+16*D k=logK k
  reserve : 128*rest k ≤ k

def count (k:Nat):=queries (degree k)
theorem reserved:Tail fun k=>2048*count k*acres k 5≤k:=by
 refine (zones.and (reserve 16 (by decide) (2^39) 1)).mono ?_
 intro k ⟨z,h⟩
 have e:acres k 5≤2^28*Y k:=(areaBound _ _).via (z.bound (le_refl _))
 apply (mul_le_mul (mul_le_mul_left 2048 (Nat.sub_le (2^degree k) 1)) e).via
 rw [Nat.mul_mul_mul_comm,Nat.mul_comm (2^degree k),←Nat.mul_assoc]
 rw [pow_one] at h
 exact h
abbrev Tag (d k:Nat):=Pro8.Halo.Room d (count k) (breadth k) (wing k) k
theorem walsh_tail (d:Nat) (hd:1≤d):Tail fun k=>WalshShape k ∧ Tag d k:=by
 refine (zones.and ((far 64).and (reserved.and ((reserve 16 (by decide) (1024*d) 0).and
      ((rank_growth 16 (by decide)).lift (exponential (1024*d+1) 1)))))).mono ?_
 intro k ⟨g,B,U,s₀,r⟩
 let a:=degree k
 let f:=breadth k
 let A:=acres k 5
 have s:3≤a:=(by decide:3≤16).via g.smallRank.1
 have l:0<A:=ap _ _
 let D:=2048*queries a*A
 change D≤k at U
 have p:0<D:=mul_pos (mul_pos (by decide) (mpos _ _)) l
 have v:1≤255*k/D:=(Nat.le_div_iff_mul_le p).mpr (by rw [Nat.one_mul];omega)
 have E:256*foot a f=D*(255*k/D):=by
   change 256*(2*(A*(4*(255*k/D)))*queries a)=(2048*queries a*A)*(255*k/D)
   rw [show (2048:Nat)=256*2*4 by decide];ac_rfl
 have y:=Nat.mod_add_div (255*k) D
 have z:=Nat.mod_lt (255*k) p
 rw [←E] at y
 have u:4≤f:=(le_mul_of_pos_right 4 v).via (le_mul_of_pos_left _ l)
 have r1:1024*d*(a+1)≤queries a:=by
    change (1024*d+1)*(a+1)^1≤2^a at r
    rw [pow_one,Nat.add_mul] at r;unfold queries;omega
 have r0:256*a≤queries a:=by
    have:=mul_le_mul_right (a+1) hd;rw [Nat.mul_assoc] at r1;omega
 have w:=r0.via (le_mul_of_pos_left (queries a) (by omega:0<2*f))
 change 256*a≤foot a f at w
 have h:Fits k a f:=⟨s,u,Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right 4 _) _,by omega,by omega⟩
 rw [Nat.pow_zero,Nat.mul_one] at s₀
 have x:1024*d*queries a≤k:=(mul_le_mul_left _ (Nat.sub_le (2^a) 1)).via s₀
 have v:1024*d*f≤k:=(mul_le_mul_right _ ((le_mul_of_pos_right _ (succ_pos a)).via r1)).via h.use
 have L:=Wing g.smallRank.1
 refine ⟨⟨B,h,g,g.eq,by change 128*(k-foot a f)≤k;omega⟩,hd,?_,L.2.1,L.2.2,?_⟩
 · change d*(queries a+f+2)+foot a f≤k
   simp only [Nat.mul_add] 
   have b:1024*d≤k:=(le_mul_of_pos_right _ h.nonzero).via v
   rw [Nat.mul_assoc] at x v
   have:=h.space;omega
 have:=L.1
 have:0<steps (degree k):=two_pow_pos _
 unfold wing;omega

def spare (k:Nat):=2^(logK k-12)
namespace WalshShape
variable {k i:Nat}(h:WalshShape k)
include h
theorem top_width:breadth k≤2^(16*D k+2) ∧ 2^(8*D k-2)≤W (breadth k):=by
 let a:=degree k
 let m:=queries a
 let f:=breadth k
 have y:=h.fits.use
 have v:128*(k-2*f*m)≤k:=h.reserve
 have l:0<2^a:=two_pow_pos _
 have b:2^a≤2*m:=by
    have u:0<m:=h.fits.count;unfold m queries at *;omega
 have t:m≤2^a:=Nat.sub_le ..
 have e:a+16*D k=logK k:=h.rank
 have z:0<k:=Nat.lt_of_lt_of_le (by decide) h.base
 constructor
 · apply Nat.le_of_mul_le_mul_left _ l
   apply (mul_le_mul_right f b).via
   rw [Nat.mul_assoc,←Nat.pow_add,←Nat.add_assoc,e,Nat.pow_succ',Nat.pow_succ']
   have r:k<2^(logK k+1):=lt_log2_self
   rw [Nat.pow_succ'] at r
   exact (mul_le_mul_left 2 y).via (mul_le_mul_left 2 (le_of_lt r))
 have r:k≤8*2^a*f:=by
   have u:=mul_le_mul_right f t
   rw [Nat.mul_comm m f] at u
   rw [Nat.mul_assoc] at v ⊢;omega
 apply (Nat.pow_le_pow_iff_left (by decide:(2:Nat)≠0)).mp
 apply le_trans _ (wsize f).1
 apply Nat.le_of_mul_le_mul_left _ (show 0<8*2^a from mul_pos (by decide) l)
 apply le_trans _ ((log2_self_le (ne_of_gt z)).via r)
 rw [show 8=2^3 by rfl,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add]
 exact pow_le_pow_right (by decide) (by have:=dpos k;change _≤logK k;omega)
omit h in
theorem reachL (l:i≤5):reach k i≤breadth k:=
 (le_mul_of_pos_left _ (ap _ _)).viaEq (acres_use l)
theorem reachP (l:i≤5):0<reach k i:=by
 have e:=h.fits.nonzero;rw [←acres_use (k:=k) l] at e
 exact Nat.pos_of_mul_pos_left e
theorem widthY (l:i≤5):Y (reach k i)≤42*D k:=by
 have s:=lmono ((reachL l).via h.top_width.1)
 rw [Nat.log2_two_pow] at s
 have:=dpos k;unfold Y logK;omega
theorem spine:low k+16*spare k≤k:=by
 have v:=h.fits.space
 have w:256*(16*spare k)≤k:=by
    rw [←Nat.mul_assoc,show 256*16=2^12 by rfl,spare,←Nat.pow_add,Nat.add_sub_of_le]
    · exact log2_self_le (ne_of_gt (Nat.lt_of_lt_of_le (by decide) h.base))
    have:=h.zone.raw;have:=dpos k;omega
 unfold low;omega
theorem areaM (l:i<5):4*(board k i).b*(board k i).M≤spare k:=by
 have b:4*(board k i).b*(board k i).M≤4*2^(16*D k+2)*2^(3*D k):=
   mul_le_mul (mul_le_mul_left _ ((reachL l).via h.top_width.1)) (h.zone.floors i)
 apply b.via
 rw [show 4=2^2 by rfl,←Nat.pow_add,←Nat.pow_add,spare]
 exact pow_le_pow_right (by decide) (by have:=h.zone.raw;have:=h.zone.high;have:=h.zone.fat;omega)
theorem liveWord:18*Y k≤spare k:=by
 have e:Y k≤2^Y (Y k):=le_of_lt lt_log2_self
 apply (mul_le_mul (by decide:18≤2^5) e).via
 rw [←Nat.pow_add,spare]
 exact pow_le_pow_right (by decide) (by have:=h.zone.raw;have:=h.zone.high;have:=h.zone.fat;omega)
theorem occupied (l:i<5):Panel.Space (board k i) k:=by
 let c:=board k i
 have a:16≤c.a:=(h.zone.range i).1
 have e:c.a≤Y k:=(h.zone.range i).2.via h.zone.smallRank.2
 have j:c.r*c.t≤18*c.a:=(h.zone.frame i).dimension.2.1
 have m:c.n≤low k:=by
   change 2*c.f*queries c.a≤_
   have f:c.f≤breadth k:=(le_of_eq (working l)).via (reachL (le_of_lt l))
   exact mul_le_mul (mul_le_mul_left _ f) (Nat.sub_le_sub_right
     (pow_le_pow_right (by decide) (h.zone.range i).2) _)
 have z:4*c.b*c.M≤spare k:=h.areaM l
 have x:c.rack.span≤spare k:=by
   change 2*c.b*c.M+c.b*c.M≤_
   rw [Nat.mul_assoc 4] at z;rw [Nat.mul_assoc];omega
 have p:c.b*(c.t*(c.P+1))≤spare k:=by
   have g:c.P+1≤4*c.q:=by
     have:c.P≤c.q:=le_mul_of_pos_left _ c.pp;have:=c.pp;omega
   apply (mul_le_mul_left _ (mul_le_mul_left _ g)).via
   apply le_trans _ z
   unfold Panel.M;exact le_of_eq (by ac_rfl)
 have u:c.N*(c.t+1)≤spare k:=(h.zone.cover i).1.via
    (pow_le_pow_right (by decide) (by have:=h.zone.high;have:=h.zone.fat;omega))
 have v:c.N≤c.N*(c.t+1):=le_mul_of_pos_right _ (succ_pos _)
 have d:=h.liveWord
 have t:=h.spine
 have g:c.rack.cap=c.n+c.rack.span:=rfl
 change Panel.Space c k
 refine ⟨by omega,tP _ _,wide _ _ _,j,?_,?_,by omega,by omega,by omega⟩
 · change c.start+c.r*c.t+c.N*(c.t+1)≤k-c.m
   have:=Panel.Space.bdM c;rw [Panel.start,g];omega
 have z:c.f≤breadth k:=(le_of_eq (working l)).via (reachL (le_of_lt l))
 exact (mul_le_mul_left _ z).via h.fits.fit
end WalshShape
end

section
theorem gapTier (z:Nat):tier z≤logK z ∧ logK z≤tier z+1 ∧ z<2^(tier z+1)+64*(tier z+1):=by
 have l:z<2^(logK z+1):=lt_log2_self
 dsimp only [tier]
 split
 · omega
 by_cases v:logK z=0
 · simp only [v] at l ⊢;omega
 rw [Nat.sub_add_cancel (by omega)];omega
theorem cross {x y:Nat}(h:y<2^x+64*x)(b:64*x≤2^x)(l:0<x):tier y<x:=by
 have q:logK y<x+1:=by
   by_cases e:y=0
   · simp [e,logK]
   apply (Nat.log2_lt e).mpr
   rw [Nat.pow_succ];omega
 dsimp only [tier];split
 · by_cases e:logK y=x
   · subst x;omega
   omega
 omega
theorem pure {y:Nat}(l:226*(logK (Y y)+1)^4≤2^logK (Y y)):
 extra y=2^surge (tier (Y y)):=by
 let u:=tier (Y y)
 let w:=Y (Y y)
 have a:u≤w:=(gapTier (Y y)).1.via (Nat.le_succ _)
 have b:Y u≤w:=by
   have l:=Nat.lt_two_pow_self (n:=u)
   by_cases e:u=0
   · rw [e];exact ypos _
   have m:=Nat.succ_le_of_lt ((Nat.log2_lt e).mpr l)
   exact m.via a
 have q:surge u≤15*w^2:=by
   unfold surge
   apply (Nat.div_le_self _ _).via
   apply (mul_le_mul a (show u-8+Y u≤15*w by omega)).via
   rw [pow_two,Nat.mul_left_comm];exact le_refl _
 have s:surge u ^2≤y.log2:=by
   apply (pow_le_pow_left q 2).via
   rw [mul_pow,←Nat.pow_mul,show (2:Nat)*2=4 by decide]
   have h:226*w^4≤y.log2+1:=l.via (log2_self_le (ne_of_gt (ypos _)))
   have t:0<w^4:=pow_pos (ypos _)
   omega
 have p:surge u≤y.log2.sqrt:=Nat.le_of_lt_succ
     ((Nat.pow_lt_pow_iff_left (by decide:(2:Nat)≠0)).mp (lt_of_le_of_lt s (sq_h _)))
 exact congrArg (fun n:Nat=>2^n) (Nat.min_eq_right p)
theorem twoDrop {k j:Nat}(h:Y j≤42*D k):2*Y (Y j)≤Y (Y k)+Y (Y (Y k))+16:=by
 let z:=Y (Y k)
 have b:2^logK (Y j)≤42*D k:=(log2_self_le (ne_of_gt (ypos _))).via h
 have a:2*logK (Y j)≤14+z+Y z:=by
   apply (Nat.pow_le_pow_iff_right (by decide:1<2)).mp
   rw [Nat.mul_comm 2,Nat.pow_mul,Nat.pow_add,Nat.pow_add]
   apply (pow_le_pow_left b 2).via
   rw [mul_pow]
   apply (mul_le_mul_left _ (dUpper _)).via
   rw [←Nat.mul_assoc,←Nat.mul_assoc]
   exact mul_le_mul (mul_le_mul (by decide) (le_of_lt lt_log2_self)) (le_of_lt lt_log2_self)
 change 2*(logK (Y j)+1)≤z+Y z+16
 omega
theorem ratioStep {C z v:Nat} (h:2*v≤z+Y z+16)
   (p:64*tier z≤2^tier z)(a:9≤tier z)
   (m:(40+2*Y C)*Y (Y (tier z)+1)≤Y (tier z)+1):
 C*z*Y (Y z)^10*2^surge (tier v)≤2^surge (tier z):=by
 let u:=tier z
 have l:=gapTier z
 have w:Y z≤u+2:=Nat.succ_le_succ l.2.1
 rw [Nat.pow_succ] at l
 have x:tier v≤u-1:=Nat.le_sub_one_of_lt (cross (by unfold u;omega) p (by omega))
 have b:z≤2^(u+2):=by
    rw [Nat.pow_succ,Nat.pow_succ]
    unfold u;omega

 have c:C≤2^Y C:=le_of_lt lt_log2_self
 have e:Y z≤2^1*u:=by unfold u at *;omega
 have d:Y (Y z)≤2^Y (Y u+1):=(y_mul e).via (by rw [Nat.add_comm];exact le_of_lt lt_log2_self)
 apply (mul_le_mul (mul_le_mul (mul_le_mul c b)
   (pow_le_pow_left d 10)) (pow_le_pow_right (by decide) (surge_mono x))).via
 rw [←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
 apply pow_le_pow_right (by decide)
 let r:=u-8+Y u
 have j:2*surge (u-1)≤(u-1)*(r-1):=
   (Nat.mul_div_le ..).via (mul_le_mul_left _ (by
       have:=ymono (Nat.sub_le u 1)
       unfold r u at *;omega))
 change 9≤u at a
 have g:(u-1)*(r-1)=(u*r-r)-(u-1):=by
    rw [Nat.mul_sub,Nat.mul_one,Nat.sub_mul,Nat.one_mul]
 rw [g] at j
 have q:r≤u*r:=Nat.le_mul_of_pos_left _ (by omega)
 have f:=le_mul_of_pos_right (u-1) (show 0<r by unfold r;omega)
 rw [Nat.sub_mul,Nat.one_mul] at f
 change (40+2*Y C)*Y (Y u+1)≤Y u+1 at m
 have l':=le_mul_of_pos_right (2*Y C) (ypos (Y u+1))
 rw [Nat.add_mul] at m
 change _≤u*r/2
 apply (Nat.le_div_iff_mul_le (by decide:0<2)).mpr
 have:=ypos (Y u+1)
 unfold r at *;omega
theorem discount (C:Nat):Tail fun k=>∀j,Y j≤42*D k→
 C*Y (Y k)*last k^10*extra (Y j)≤extra (Y k):=by
 have z:=yg.next yg
 have u:Grows (fun i=>tier (Y (Y i))):=fun n=>((z.next log_growth) (n+1)).mono fun i e=>by
   change n+1≤logK (Y (Y i)) at e
   change n≤tier (Y (Y i));have l:=gapTier (Y (Y i));omega

 have r:Grows (fun i=>Y (tier (Y (Y i)))+1):=fun n=>((u.next yg) n).mono fun _ h=>Nat.le_succ_of_le h
 refine (((z.next log_growth).lift (exponential 226 4)).and
   ((u.lift (exponential 64 1)).and ((u 9).and ((r.next log_growth).lift (exponential (40+2*Y C) 1))))).mono ?_
 intro k ⟨l,x,a,t⟩ j e
 rw [pure l]
 refine le_trans (mul_le_mul_left _ (pow_le_pow_right (by decide) (Nat.min_le_right ..)))
   (ratioStep (twoDrop e) ?_ a ?_)
 · rw [Nat.pow_one] at x
   exact (mul_le_mul_left _ (Nat.le_succ _)).via x
 rw [Nat.pow_one] at t
 exact t.via (log2_self_le (Nat.succ_ne_zero _))
theorem packed {k a f j A C:Nat}(h:Fits k a f)(p:0<j)(b:Y j≤42*D k)
 (l:A^2*j≤gain k*f)
 (z:(32*C^2*gainC*42^2*5)*Y (Y k)*last k^10*extra (Y j)≤extra (Y k)):
 C*steps a*A*W j≤W k:=by
 have t:steps a^2≤4*queries a:=(root_size a).via (by
    have:=h.count;unfold queries at *;omega)
 have r:ratio (Y j)≤42^2*(5*Y k*Y (Y k))*extra (Y j):=by
   apply mul_le_mul_right
   apply (pow_le_pow_left b 2).via
   rw [mul_pow];exact mul_le_mul_left _ (dUpper k)
 have v:W j^2≤4*(2*j*(42^2*(5*Y k*Y (Y k))*extra (Y j))):=
   (tight j).2.via (mul_le_mul_left _ (mul_le_mul (by omega) r))
 apply (Nat.pow_le_pow_iff_left (by decide:(2:Nat)≠0)).mp
 simp only [mul_pow]
 apply (mul_le_mul (mul_le_mul_right _ (mul_le_mul_left _ t)) v).via
 let R:=42^2*(5*Y k*Y (Y k))*extra (Y j)
 calc
   _ = 32*C^2*queries a*(A^2*j)*R:=by
     unfold R
     rw [show (32:Nat)=4*4*2 from rfl];ac_rfl
   _ ≤ 32*C^2*queries a*(gain k*f)*R:=mul_le_mul_right _ (mul_le_mul_left _ l)
   _ = (queries a*f)*(Y k)^2*((32*C^2*gainC*42^2*5)*Y (Y k)*last k^10*extra (Y j)):=by
     unfold R gain
     rw [pow_two (Y k)]
     simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
   _ ≤ (k+1)*Y k^2*extra (Y k):=mul_le_mul (mul_le_mul_right _ (Nat.le_succ_of_le h.use)) z
   _ ≤ _:=by rw [Nat.mul_assoc];exact (tight _).1
end

section
open Pro8.Slab (rows)
def pen (k:Nat):=W k/(2^228*steps (degree k))
def walshTerm (k:Nat):=steps (degree k)*pen k
def credit (k i:Nat):=pen k/path k i
def Funded (k:Nat):Prop:=∀i,i≤5→demand k i*W (reach k i)≤pen k
def room (k:Nat):=∀ n r:Nat,n≤k→128*r≤k→
  4*(2^226*walshTerm k+W r)+W n≤3*W k

theorem expense (k:Nat):2^228*walshTerm k≤W k:=by
 rw [walshTerm,←Nat.mul_assoc];exact Nat.mul_div_le ..
theorem spare_gain {r k : Nat} (hk : 128≤k) (h : 128*r≤k) : 4*W r ≤ W k := by
  apply (Nat.pow_le_pow_iff_left (by decide : (2:Nat)≠0)).mp
  rw [mul_pow]
  apply (mul_le_mul_left _ (tight r).2).via
  rw [←Nat.mul_assoc,←Nat.mul_assoc]
  exact (mul_le_mul (by omega) (rising (ymono (by omega)))).via (tight k).1


theorem coverAll {d:Nat}(hd:1≤d):
 Tail fun k=>WalshShape k ∧ Funded k ∧ Tag d k ∧ 2^226*(Y k*pen k)≤S k ∧ room k:=by
 refine ((walsh_tail d hd).and ((discount (32*(2^228)^2*gainC*42^2*5)).and (far 128))).mono ?_
 intro k ⟨⟨h,tg⟩,y,b⟩
 have z:=expense k
 refine ⟨h,?_,tg,?_,?_⟩
 · intro i l
   rw [pen,Nat.le_div_iff_mul_le (show 0<2^228*steps (degree k) from mul_pos (two_pow_pos _) (two_pow_pos _)),Nat.mul_comm _ (2^228*_),
      ←Nat.mul_assoc _ (demand k i)]
   exact packed h.fits (h.reachP l) (h.widthY l) (h.zone.spend l) (y _ (h.widthY l))
 · apply Nat.le_of_mul_le_mul_left _ (show 0<steps (degree k) from two_pow_pos _)
   rw [Nat.mul_left_comm (steps _) (2^226),Nat.mul_left_comm (steps _) (Y k),Nat.mul_left_comm (2^226) (Y k)]
   exact (mul_le_mul_left _ ((mul_le_mul_right _ (by decide:2^226≤(2:Nat)^228)).via z)).via
     (bridge h.rank ((by decide:3≤128).via h.zone.fat))
 intro n r hn hr
 rw [Nat.mul_add]
 have:=spare_gain b hr
 have:=wmono hn
 omega

def effort (k:Nat):=2^210*(2^k*pen k)

theorem normalize {k j:Nat} (h:j≤k)(v p:Nat):
 rows k j*(p*(2^j*v))=p*(2^k*v):=by
 rw [Nat.mul_left_comm,←Nat.mul_assoc (rows ..),Pro8.Slab.rows,←Nat.pow_add,sub_add_cancel h]


variable {k i:Nat}
theorem topPay (h:Funded k):W (breadth k)≤pen k:=by
 have e:=h 0 (by decide)
 simp only [demand,path,reach,acres,Nat.div_one,reduceCtorEq,↓reduceIte,Nat.one_mul] at e
 exact e
theorem startPay (k:Nat):credit k 0=pen k:=Nat.div_one _
theorem tollL (k i:Nat):(board k i).t*credit k (i+1)≤credit k i:=by
 unfold credit
 rw [Nat.le_div_iff_mul_le (pp k i),Nat.mul_comm _ (path k i),←Nat.mul_assoc]
 exact Nat.mul_div_le _ _
theorem reward (h:Funded k)(l:i<5):W (board k i).f≤credit k i:=by
 rw [working l,credit,Nat.le_div_iff_mul_le (pp k i),Nat.mul_comm]
 have e:=h i (le_of_lt l)
 rw [demand,ite_eq_right (Nat.ne_of_lt l),Nat.mul_one] at e
 exact e
theorem terminal (h:Funded k):(board k 4).M*W (board k 4).b≤credit k 5:=by
 rw [credit,Nat.le_div_iff_mul_le (pp k 5),Nat.mul_comm _ (path k 5),←Nat.mul_assoc]
 have e:=h 5 (le_refl _)
 rw [demand,ite_eq_left rfl] at e
 exact (mul_le_mul_right _ (mul_le_mul_left _ (covers _ 4))).via e
theorem directCosts (h:WalshShape k)(a:Funded k)(l:i<5):
 let c:=board k i
 c.t*(c.M*c.M)≤credit k i ∧ c.t*(c.t*S c.N)≤credit k i:=by
 let c:=board k i
 let z:=Y (Y k)
 have p:path k i*c.t≤2^(28+z):=by
   rw [Nat.pow_add]
   exact (h.zone.bound l).via (mul_le_mul_left _ (le_of_lt lt_log2_self))
 have R:2^(8*D k-2)≤pen k:=h.top_width.2.via (topPay a)
 have f:128≤z:=h.zone.fat
 have b:16*z≤D k:=h.zone.high
 change c.t*(c.M*c.M)≤credit k i ∧ c.t*(c.t*S c.N)≤credit k i
 constructor
 · have u:c.M≤2^(3*D k):=h.zone.floors i
   rw [credit,Nat.le_div_iff_mul_le (pp k i),Nat.mul_comm _ (path k i),←Nat.mul_assoc]
   apply (mul_le_mul p (mul_le_mul u u)).via
   rw [←Nat.pow_add,←Nat.pow_add]
   exact (pow_le_pow_right (by decide) (by omega)).via R
 have u:c.t≤2^(28+z):=(le_mul_of_pos_left _ (pp _ _)).via p
 have l:logK c.N+6*D k<logK k:=(h.zone.cover i).2
 have x:=gap (p:=6) l
 have y:Y (Y c.N)≤z:=ymono (Nat.add_le_add_right ((Nat.le_add_right ..).via (le_of_lt l)) _)
 rw [credit,Nat.le_div_iff_mul_le (pp k i),Nat.mul_comm _ (path k i),←Nat.mul_assoc]
 apply (mul_le_mul p (mul_le_mul u (le_refl _))).via
 rw [S,←Nat.pow_add,←Nat.pow_add]
 exact (pow_le_pow_right (by decide) (by omega)).via R
end

section
def coeff (i:Nat):=2^(210-40*i)
def limit (k i:Nat):=coeff i*(2^k*credit k i)
theorem balance {t m X B D P Q i:Nat} (pm:0<m)
 (x:t*(m*m)≤B)(y:t*(t*Q)≤B)(p:P≤B)(b:t*D≤B)(l:i<5)(s:Nat):
 2^30*(t*((coeff (i+1)*(X*D)+2*X)+m*(m*X))) ≤ coeff i*(X*B) ∧
 2^30*(t*(s*(coeff (i+1)*(X*D))+t*(s*(X*Q)))+s*(X*P))≤s*(coeff i*(X*B)):=by
 have e:coeff i=2^40*coeff (i+1):=by
   rw [coeff,coeff,←Nat.pow_add];congr 1;omega
 have a:t*(coeff (i+1)*(X*D))≤coeff (i+1)*(X*B):=by
   rw [Nat.mul_left_comm,Nat.mul_left_comm t X];exact mul_le_mul_left _ (mul_le_mul_left _ b)
 have h:t*(m*(m*X))≤X*B:=by
   rw [show t*(m*(m*X))=X*(t*(m*m)) by ac_rfl];exact mul_le_mul_left _ x
 have u:t*X≤X*B:=(Nat.le_mul_of_pos_right _ pm).via ((le_mul_of_pos_right _ pm).via (by
    rw [show t*X*m*m=X*(t*(m*m)) by ac_rfl];exact mul_le_mul_left _ x))
 have g:t*(t*(X*Q))≤X*B:=by
   rw [show t*(t*(X*Q))=X*(t*(t*Q)) by ac_rfl];exact mul_le_mul_left _ y
 have :=mul_le_mul_left X p
 have v:X*B≤coeff (i+1)*(X*B):=le_mul_of_pos_left _ (two_pow_pos _)
 rw [e,Nat.mul_assoc (2^40)]
 constructor
 · rw [Nat.mul_add t,Nat.mul_add t,Nat.mul_left_comm t 2]
   omega
 rw [Nat.mul_left_comm t s,←Nat.mul_add s,Nat.mul_left_comm t s,←Nat.mul_add s,Nat.mul_left_comm (2^30) s]
 exact mul_le_mul_left _ (by rw [Nat.mul_add t];omega)

theorem payLevel {k i:Nat} (h:WalshShape k)(a:Funded k)(l:i<5)(s:Nat):
 let c:=board k i
 2^30*c.routeW (limit k (i+1)+2*2^k) (2^k)≤limit k i ∧
 2^30*(c.toll (s*limit k (i+1)) (c.scale k (s*signedBill c.N))+
    Pro8.Slab.rows k c.f*(s*walshBill c.f))≤s*limit k i:=by
 have y:=h.occupied l
 have e:=directCosts h a l
 dsimp only [Panel.scale,signedBill,walshBill]
 rw [normalize y.bdN,normalize (show (board k i).f≤k from by have:=y.small;omega)]
 exact balance (mul_pos y.time (board k i).pQ) e.1 e.2 (reward a l) (tollL k i) l s
theorem payEnd {k:Nat} (h:WalshShape k)(a:Funded k)(s:Nat):
 let c:=board k 4
 9*(c.M*2^k)≤limit k 5 ∧
 2*(c.M*(Pro8.Slab.rows k c.b*(s*walshBill c.b)))≤s*limit k 5:=by
 have y:=h.occupied (by decide:4<5)
 let c:=board k 4
 have b:c.b≤k:=y.bdB.via (by have:=y.small;omega)
 have u:c.M*2^k≤2^k*credit k 5:=(Nat.le_of_eq (Nat.mul_comm ..)).via (mul_le_mul_left _ ((le_mul_of_pos_right _ (wpos c.b)).via (terminal a)))
 dsimp only [walshBill,limit,show coeff 5=1024 from rfl]
 rw [normalize b,Nat.mul_left_comm c.M s,Nat.mul_left_comm 2 s,Nat.mul_left_comm c.M (2^k)]
 exact ⟨mul_le_mul (by decide) u,mul_le_mul_left _ (mul_le_mul (by decide) (mul_le_mul_left _ (terminal a)))⟩
end

end
end Pro9.B10.Q64
end

section
open Nat (div_le_self div_lt_iff_lt_mul le_add_right le_mul_of_pos_left le_mul_of_pos_right
  le_of_add_left_le le_of_add_right_le le_of_eq le_of_lt le_refl le_trans lt_of_lt_of_le
  lt_succ_of_lt lt_succ_self mod_lt mul_le_mul mul_le_mul_left mul_le_mul_right mul_succ ne_of_gt
  pow_le_pow_right sub_le succ_mul testBit_xor two_mul two_pow_pos zero_le)
section
open OAI.PowerSaving.RAM.SumRing
noncomputable section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty
open Venue hiding cat start
variable [σ:Venue]
universe u
namespace Pro8
open JointSelector Bare Shear

namespace Label.Panel

open Resolver Motion MixedLifts PathPaid
open Nat (le_add_left)
set_option maxHeartbeats 1450000

variable {ι:Type u}{mode:Bool}{C:ι→Panel}{K U V Z sf wf:ι→Nat}
 {cl:Paint}{r:Port}{bank:Bank r ι}{hdr:Ty}{head:ι→hdr.Cell}
namespace Stock
variable [Char0] (q:Stock (antimix mode bank head) K C)
include q
theorem direct (wa:Slab.Walsh mode cl bank (fun i=>(C i).b) wf):
 Executes mode cl bank (fun i=>2^K i) head (fun i=>Bare.T ((C i).M) (C i).b)
    (fun i=>9*((C i).M*2^K i)) (fun i=>2*((C i).M*(Slab.rows (K i) (C i).b*wf i))):=by
 let D i:=(C i).M
 let E:=FreeReads.scan (antimix mode bank head) D
 let b:=bank.comap (During.i (n:=D))
 have r:Stock (antimix mode b (s:=Ty.p hdr Ty.w) (fun t=>(head t.i,t.j))) (fun t=>K t.i) (fun t=>C t.i):=q.lift E
 have w:Slab.Walsh mode cl b (fun t=>(C t.i).b) (fun t=>wf t.i):=by
    exact Able.reindex wa (fun i : During D × JointSelector.Line=>(i.1.i,i.2))
 let P (t:During D) (_:Nat):=2*(C t.i).b*t.j
 have pos:=((WordIn.wc 2).mul r.rig.kit.f).mul (scanIndex q.rig.m)
 have L (t:During D):Choice (2*(C t.i).b) (K t.i) (P t):=by
   refine ⟨fun _=>?_,fun _ _ _=>rfl⟩
   unfold P
   rw [←mul_succ]
   have h:=(q.shape t.i).home
   have a:(C t.i).rack.block≤K t.i:=by unfold Rack.cap Rack.span at h;omega
   exact (mul_le_mul_left _ t.hj).via a
 have J:=chosen_ready (P:=P) (G:=fun _ _=>1) r.rig.kit (fun _=>le_refl _)
    (pos.transfer (FreeReads.scan _ _)) Can.one L w
 simp only [ChargedChart.diag_one,one_mul] at J
 have g:=dynamic_sum (F:=fun i j=>Bare.K (C i).b (2*(C i).b*j))
   (W:=fun i=>6*2^K i) (Z:=fun i=>2*(Slab.rows (K i) (C i).b*wf i))
    q.kit.hw q.rig.m J
 simp only [Bare.T]
 refine g.mono (fun i=>?_) (fun _=>by dsimp;exact le_of_eq (Nat.mul_left_comm ..))
 have :=le_mul_of_pos_left (2^K i.1) (Nat.mul_pos (q.shape i.1).time (C i.1).pQ)
 change 2^K i.1≤(C i.1).M*2^K i.1 at this
 have :=le_mul_of_pos_right ((C i.1).M) (two_pow_pos (K i.1))
 dsimp only
 change 2^K i.1+(C i.1).M*(6*2^K i.1+2^K i.1+1)≤_
 rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm _ 6,Nat.mul_one];omega

end Stock
end Label.Panel
end Pro8
namespace Pro9.B10.Q64
open Pro8 JointSelector Label.Panel MixedLifts

variable {ι:Type u}{mode:Bool}{K p:ι→Nat}
 {cl:Paint}{r:Port}{bank:Bank r ι}{hdr:Ty}{head:ι→hdr.Cell}
variable [Char0]
def Boards (b:Bench mode ι)(k:ι→Nat):Prop:=
 ∀j,j<5→Stock b k (fun i=>board (k i) j)
theorem stairs (shape:∀i,WalshShape (K i))(fund:∀i,Funded (K i))
 (stock:Boards (antimix mode bank head) K)
 (signed:∀n:ι→Nat,(∀i,n i<K i)→CliffordCNOT.Signed mode cl bank n (fun i _=>p i*signedBill (n i)))
 (walsh:∀n:ι→Nat,(∀i,n i<K i)→Slab.Walsh mode cl bank n (fun i=>p i*walshBill (n i)))
 (n j:Nat)(l:j<5)(height:j+n=4)(on:Bool){Z:ι→Nat}
 (w:(antimix mode bank head).FreeWord Z)(bound:∀i,Z i≤(board (K i) j).m):
 Executes mode cl bank (fun i=>2^K i) head
   (fun i=>if on then Bare.T (Z i) (board (K i) j).f else Bare.weighted (board (K i) j).m (board (K i) j).f
      (Halo.tune (board (K i) j).m (K i-(board (K i) j).m)))
   (fun i=>limit (K i) j) (fun i=>p i*limit (K i) j):=by
 induction n generalizing j Z on
 all_goals
   let C i:=board (K i) j
   have q:=stock j l
   have F i: (C i).f<K i:=by
     rw [show (C i).f=reach (K i) j from working l]
     exact Nat.lt_of_le_of_lt (WalshShape.reachL (le_of_lt l)) (shape i).fits.f_lt
   have R:=signed (fun i=>(C i).N) (fun i=>by
     have x:=(q.shape i).slots
     have y:=(q.shape i).np
     unfold C;omega)
   have H:=walsh (fun i=>(C i).f) F
   let X:=Executes mode cl bank (fun i=>2^K i) head (fun i=>Bare.T (C i).M (C i).b)
     (fun i=>limit (K i) (j+1)) (fun i=>p i*limit (K i) (j+1))
   suffices V:X from (q.invoice R (q.mount V) w bound on H).mono
     (fun i=>(payLevel (shape i.1) (fund i.1) l (p i.1)).1)
     (fun i=>(payLevel (shape i.1) (fund i.1) l (p i.1)).2)
 case zero =>
   have e:j=4:=by omega
   have f:=walsh (fun i=>(C i).b) (fun i=>Nat.lt_of_le_of_lt (q.shape i).bdB (F i))
   apply (q.direct f).mono
   · intro v;subst j;exact (payEnd (shape v.1) (fund v.1) (p v.1)).1
   intro v;subst j;exact (payEnd (shape v.1) (fund v.1) (p v.1)).2
 case succ n ih =>
   have a:j+1<5:=by omega
   have r:=ih (j+1) a (by omega) true q.rig.m (fun i=>covers _ _)
   simp only [ite_true,working a] at r
   exact r
end Pro9.B10.Q64
end
end
end

section
open Nat (add_le_add_left add_le_add_right add_pos_left le_add_right le_max_left le_max_right
  le_mul_of_pos_left le_mul_of_pos_right le_of_eq le_of_lt le_refl le_trans log2_self_le
  lt_log2_self lt_of_le_of_lt mul_le_mul mul_le_mul_left mul_le_mul_right mul_pos mul_pow ne_of_gt
  pow_le_pow_left pow_le_pow_right pow_one pow_pos pow_two sub_add_cancel succ_pos two_pow_pos)

section
namespace Pro9.B10.Q64
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty
open Pro8.SpinBlock Pro8.ListCode64 Pro8.JointSelector Pro8.MixedLifts
noncomputable section
set_option maxHeartbeats 1300000
universe u
variable [σ:Venue] {mode : Bool} {ι : Type u} {b : Bench mode ι} {k : ι → Nat}
  {cl : Paint} {r : Port} {bank : Bank r ι}

open Pro8.Label (Panel)

theorem roll {n:Nat}{t:Ty}{X:ι→Nat→t.Cell}
 (go:∀j,j<n→b.Computes t (fun i=>X i j)):
 ∃(s:Ty)(y:ι→s.Cell),b.Computes s y ∧ ∀j,j<n→
   Can mode b.size s t y (fun i=>X i j) (fun _=>0):=by
 induction n with
 |zero=>exact ⟨w,_,(WordIn.wc 0:b.PolyWord fun _=>0).dry,fun _ e=>False.elim (by omega)⟩
 |succ n ih=>
   obtain ⟨s,y,h,g⟩:=ih fun j a=>go j (Nat.lt_succ_of_lt a)
   refine ⟨p s t,_,h.pair (go n (Nat.lt_succ_self n)),?_⟩
   intro j e
   by_cases a:j=n
   · subst j;exact Can.second
   exact Can.first.then_do (g j (by omega))

theorem yWord {a:ι→Nat} (x:b.PolyWord a):b.PolyWord (fun i=>Y (a i)):=
 (x.logarithm x.small).add (.wc 1)
theorem yPower {a:ι→Nat} (x:b.PolyWord a):b.PolyWord (fun i=>2^Y (a i)):=
 (yWord x).pow2 (((Small.const _ 2).mul (x.small.add (Small.const _ 1))).mono fun i=>
    (pow_le_pow_right (by decide) (ymono (Nat.le_succ _))).via (boundP (Nat.succ_pos _)).2)

theorem formulas (hk:b.PolyWord k)(base:∀i,64≤k i):
 b.PolyWord (fun i=>span (k i)) ∧ b.PolyWord (fun i=>depthOf (k i)) ∧
 b.PolyWord (fun i=>breadth (k i)) ∧ ∀j,
    b.PolyWord (fun i=>chain (k i) j) ∧ b.PolyWord (fun i=>acres (k i) j):=by
 obtain ⟨a,m,x⟩:=program 16 1 hk base
 have l:=hk.logarithm hk.small
 have z:=yWord (yWord hk)
 have d0:b.PolyWord fun i=>D (k i):=(Pro8.SpinBlock.sqrt ((l.mul z).sub (.wc 1))).add (.wc 1)
 have s:b.PolyWord (fun i=>span (k i)):=((d0.add z).sub (.wc 1)).div z
 have r (j:Nat):b.PolyWord (fun i=>chain (k i) j) ∧ b.PolyWord (fun i=>acres (k i) j):=by
   induction j with
   |zero=>exact ⟨a,.wc 1⟩
   |succ j ih=>
     have h:=((WordIn.wc 16).add (yWord ih.1)).add (ih.1.div s)
     have u:=ih.1.div h
     have w:=(yPower u).sub (.wc 1)
     exact ⟨((WordIn.wc 2).mul ((WordIn.wc 1).add ((yWord u).add (h.add (.wc 3))))).add
        (yWord (((WordIn.wc 3).mul w).add (.wc 1))),ih.2.mul w⟩
 have A:=(r 5).2
 exact ⟨s,x,A.mul ((WordIn.wc 4).mul (((WordIn.wc 255).mul hk).div (((WordIn.wc 2048).mul m).mul A))),r⟩

abbrev tupleTy:=p (p w w) (p w w)
def tuple (c:Panel):tupleTy.Cell:=((c.a,c.H),(c.L,c.b))

theorem mount (mode:Bool)(hw:Small bank.B fun i=>2^k i)(h:∀i,WalshShape (k i)):
 ∃s H,(antimix mode bank (s:=w) k).Moves (fun i=>2^k i+2^k i) s H ∧
    let b:=antimix mode bank (s:=s) H
    Boards b k ∧ b.FreeWord (fun i=>depthOf (k i)):=by
 let b:Bench mode ι:=⟨k,w,k⟩
 have hk:b.PolyWord k:=⟨Can.id,Small.self _⟩
 obtain ⟨s,x,u,r⟩:=formulas hk (fun i=>(h i).base)
 have g (j:Nat):b.Computes tupleTy fun i=>tuple (board (k i) j):=by
   have a:=(r j).1
   have v:=((WordIn.wc 16).add (yWord a)).add (a.div s)
   exact (a.dry.pair v.dry).pair ((yWord (a.div v)).dry.pair (u.div (r (j+1)).2).dry)
 obtain ⟨R,Y,A,T⟩:=roll (b:=b) (n:=5) (X:=fun i j=>tuple (board (k i) j)) (t:=tupleTy) fun j _=>g j
 have data:=(hk.dry.pair x.dry).pair A
 have l:Small bank.B k:=hw.mono fun _=>le_of_lt Nat.lt_two_pow_self
 have tool:(antimix mode bank (s:=w) k).Moves (fun i=>2^k i) toolsTy (fun i=>tools (k i)):=
    Pro8.SpinBlock.prepare ⟨Can.id,l⟩ hw
 refine ⟨_,_,tool.fork (Can.ambient (linear data) hw),?_⟩
 let β:=antimix mode bank (s:=p toolsTy (p (p w w) R)) fun i=>(tools (k i),(k i,depthOf (k i)),Y i)
 have K:β.FreeWord k:=⟨Can.second.fst.fst,l⟩
 have z:Ready β k:=⟨hw,Can.first⟩
 refine ⟨?_,⟨Can.second.fst.snd,x.small.trans l⟩⟩
 intro j e
 let C i:=board (k i) j
 have f i:Panel.Space (C i) (k i):=(h i).occupied e
 have r:β.Now tupleTy (fun i=>tuple (C i)):=Can.second.snd.then_do ((T j e).ambient l)
 have L:β.FreeWord (fun i=>(C i).L):=⟨r.snd.fst.toPoly _,l.mono fun i=>(f i).bdL.via (f i).bdR⟩
 have a:β.FreeWord (fun i=>(C i).b):=⟨r.snd.snd.toPoly _,l.mono fun i=>(f i).bdB.via (by have:=(f i).small;omega)⟩
 have D:β.FreeWord (fun i=>(C i).d):=(z.power L fun i=>(f i).bdL.via (f i).bdR).sub (.wc 1)
 exact ⟨⟨z,fun i=>(f i).small,D.mul a⟩,f,K,⟨r.fst.fst.toPoly _,l.mono fun i=>(f i).bit⟩,
   ⟨r.fst.snd.toPoly _,l.mono fun i=>by change (C i).H≤k i;have:=(f i).bdR;unfold Panel.r Panel.J at this;omega⟩,L,a⟩
end
end Pro9.B10.Q64
end
end

section
open Nat (add_le_add_left add_le_add_right add_pos_left le_add_right le_max_left le_max_right
  le_mul_of_pos_left le_mul_of_pos_right le_of_eq le_of_lt le_refl le_trans log2_self_le
  lt_log2_self lt_of_le_of_lt mul_le_mul mul_le_mul_left mul_le_mul_right mul_pos mul_pow ne_of_gt
  pow_le_pow_left pow_le_pow_right pow_one pow_pos pow_two sub_add_cancel succ_pos two_pow_pos)
namespace Pro9.B10.Q64
open Nat Pro8.SpinBlock Pro8.ListCode64
section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty
open Pro8.JordanTape Pro8.WeightedAdjacency Pro8.JordanWigner Pro8.Slab
open Pro8.CliffordCNOT (Row)
noncomputable section
set_option maxHeartbeats 1200000

variable [σ:Venue]
abbrev Form := Bool × Nat
abbrev tagTy := p w w
def label (on : Bool) : Nat := if on then 1 else 0
def tag (u : Form) : tagTy.Cell := (label u.1,u.2)
def task (u : Form) : Op := if u.1 then Pro8.Orbit.standard u.2 else H u.2 0
def line (u : Form) : Row → Row :=
  if u.1 then adj u.2 signed else WHT.walshLine u.2

theorem walsh_image (k : Nat) (x : Row) :
    Tape.tab (2^k) (H k 0 x) = Tape.tab (2^k) (WHT.walshLine k x) := by
  refine Tape.ext_look rfl 0 fun j hj => ?_
  change j<2^k at hj
  rw [Tape.look_tab,Tape.look_tab,ite_eq_left hj,ite_eq_left hj,H_apply,WHT.walshLine]
  simp [Pro8.Shear.field,Pro8.Shear.chi,Pro8.Shear.update,Nat.mod_eq_of_lt hj,←Nat.xor_assoc]

theorem image (u : Form) (x : Row) :
    Tape.tab (2^u.2) (task u x) = Tape.tab (2^u.2) (line u x) := by
  unfold task line
  split
  · rw [Pro8.Orbit.standard,Pro8.JordanWigner.sum_eq]
  · exact walsh_image _ _

abbrev socket (cl : Paint) := some (p tagTy (TapeTy cl),TapeTy cl)

end
end
open Pro8.Slab (rows)
noncomputable section
set_option maxHeartbeats 2400000

def total (u:Form):=if u.1 then signedBill u.2 else walshBill u.2

structure Cat (k:Nat) : Prop where
 pos : 0<trunk k
 lt : trunk k<k
 depth : depthOf k+4≤Y k
 hi : depthOf k+1≤k
 pool : 4*breadth k≤k
 span : (k+3)/4≤2*breadth k*(count k/2)
 window : 2*breadth k*(count k/2)≤k/2
 even : trunk k%2=0
 lower : 4^((depthOf k+5)/2-1)*trunk k≤k
 fill : k≤4^((depthOf k+5)/2)*trunk k
 high : S (trunk k)≤W (breadth k)

theorem WalshShape.cat {k:Nat}(h:WalshShape k): Cat k:=by
 have x:=h.rank
 have kp:=h.base
 have dp:=dpos k
 have de:depthOf k+1=D k:=by unfold depthOf;omega
 let L:=2^(depthOf k+1)
 let r:=trunk k
 let m:=count k
 let f:=breadth k
 have kl:64*L≤k:=by
   rw [show 64=2^6 by rfl,←Nat.pow_add]
   exact (pow_le_pow_right (by decide) (show 6+(depthOf k+1)≤logK k by omega)).via (log2_self_le (by omega))
 have div:6*L*r+k%(12*L)=k:=by
   rw [show r=2*(k/(12*L)) from rfl,←Nat.mul_assoc,show 6*L*2=12*L by omega]
   exact Nat.div_add_mod ..
 have z:=Nat.mod_lt k (show 0<12*L from mul_pos (by decide) (two_pow_pos _))
 rw [Nat.mul_assoc] at div
 have :=le_mul_of_pos_left r (show 0<L from two_pow_pos _)
 have fill:k≤8*(L*r):=by omega
 have pos:0<r:=by apply Nat.pos_of_ne_zero;intro e;rw [e,Nat.mul_zero] at fill;omega
 have lt:r<k:=by omega
 have mm:7≤m:=by
   have:=pow_le_pow_right (by decide:0<2) h.fits.large
   unfold m count queries;omega
 have fl:128*(k-2*f*m)≤k:=h.reserve
 have fh:256*(2*f*m)+k≤256*k:=h.fits.space
 have b:=mul_le_mul_right f (show m≤3*(m/2) by omega)
 have a:=mul_le_mul_right f (show 2*(m/2)≤m by omega)
 rw [Nat.mul_assoc,Nat.mul_comm m f,Nat.mul_comm (m/2) f] at b a
 rw [Nat.mul_assoc] at fl fh
 have t:=mul_le_mul_right f mm
 rw [Nat.mul_comm m f] at t
 refine ⟨pos,lt,by unfold Y;omega,by have:logK k≤k:=Nat.log2_le_self _;omega,?_,?_,?_,?_,?_,?_,?_⟩
 · change 4*f≤k;omega
 · change (k+3)/4≤2*f*(m/2);rw [Nat.mul_assoc];omega
 · change 2*f*(m/2)≤k/2;rw [Nat.mul_assoc];omega
 · unfold trunk;omega
 · rw [show 4=2^2 by rfl,←Nat.pow_mul]
   refine le_trans (mul_le_mul_right _ (pow_le_pow_right (by decide) (show 2*((depthOf k+5)/2-1)≤2+(depthOf k+1) by omega))) ?_
   rw [Nat.pow_add,Nat.mul_assoc];change 4*(L*r)≤k;omega
 · rw [show 4=2^2 by rfl,←Nat.pow_mul]
   refine le_trans fill ((le_of_eq ?_).via (mul_le_mul_right r (pow_le_pow_right (by decide)
      (show 3+(depthOf k+1)≤2*((depthOf k+5)/2) by omega))))
   rw [Nat.pow_add,Nat.mul_assoc]
 have g:D r+1*Y (Y k)/2≤D k:=by
   apply gap
   apply (Nat.le_log2 (by omega)).mpr
   rw [Nat.pow_succ, Nat.pow_add,show 1*D k=depthOf k+1 by omega]
   have :=mul_le_mul_left L (log2_self_le (ne_of_gt pos))
   change 2^logK r*L*2≤k
   rw [Nat.mul_comm _ L];unfold logK;omega
 have bnd:k≤8*2^degree k*f:=by
    have u:=mul_le_mul_right f (show m≤2^degree k from Nat.sub_le ..)
    rw [Nat.mul_comm m f] at u
    rw [Nat.mul_assoc];omega
 apply (Nat.pow_le_pow_iff_left (by decide : (2:Nat)≠0)).mp
 apply le_trans _ (wsize f).1
 apply Nat.le_of_mul_le_mul_left _ (show 0<8*2^degree k from mul_pos (by decide) (two_pow_pos _))
 apply le_trans _ ((log2_self_le (by omega:k≠0)).via bnd)
 change 8*2^degree k*S r^2≤2^logK k
 rw [S,show 8=2^3 by rfl,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add]
 exact pow_le_pow_right (by decide) (by have:=ymono (ymono (le_of_lt lt));have:=h.zone.fat;omega)

open Pro8.Tree (miniWork miniFee)
theorem signedPay {k:Nat}(g:Cat k)(u:Funded k)
 (pay:2^226*(Y k*pen k)≤S k)(p:Nat):
 let v:=2^k
 let d:=(depthOf k+5)/2
 let U:=effort k
 let j:=trunk k
 v+v+miniWork v d U≤signedBill k ∧
 miniFee d (p*U) (rows k j*(p*signedBill j))≤p*(3*signedBill k/4):=by
 dsimp only
 unfold signedBill
 rw [normalize (j:=trunk k) (le_of_lt g.lt)]
 have shift (x y:Nat):x*(p*y)=p*(x*y):=Nat.mul_left_comm ..
 simp only [miniFee,shift,←Nat.mul_add p]
 have aux {v d s x m y:Nat} (vp:0<v) (vh:v≤x) (mh:m≤x) (dh:d≤y) (hy:0<y)
    (bill:2^226*(y*x)≤s):
    v+v+miniWork v d (2^210*x)≤s ∧
    128*d*(2^210*x)+4*(d+1)*m≤3*s/4:=by
   have:=mul_le_mul_left d mh
   have:=mul_le_mul_left d vh
   have:=le_mul_of_pos_right d vp
   have b:=mul_le_mul_right x dh
   have:=Nat.le_mul_of_pos_left x hy
   simp only [miniWork,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one,
      Nat.mul_left_comm d (2^210)]
   omega
 have high:S (trunk k)≤pen k:=g.high.via (topPay u)
 have b:2^226*(Y k*(2^k*pen k))≤signedBill k:=by
   rw [Nat.mul_left_comm (Y k),Nat.mul_left_comm]
   apply mul_le_mul_left
   exact pay
 have result:=aux (two_pow_pos k) (le_mul_of_pos_right _ ((two_pow_pos _).via high))
    (mul_le_mul_left _ high) (show (depthOf k+5)/2≤Y k by have:=g.depth;omega) (by unfold Y;omega) b
 exact ⟨result.1,mul_le_mul_left _ result.2⟩
end
end Pro9.B10.Q64
namespace Pro9.B10.LineWalsh
open OAI.PowerSaving.RAM
abbrev price := Q64.W

theorem positive : ∀ k, 0 < price k := Q64.wpos
theorem increasing : ∀ ⦃i j:Nat⦄, i≤j → price i ≤ price j := Q64.wmono


theorem words : Small id price := by
  have m := (Small.self (id : Nat → Nat)).add (Small.const _ 1)
  refine ((Small.const _ 4).mul (m.mul (m.pow 3))).mono fun k=>?_
  exact (Nat.le_self_pow (by decide:(2:Nat)≠0) _).via ((Q64.wsize3 k).2.via (mul_le_mul_left _
    (mul_le_mul_left _ (pow_le_pow_left (add_le_add_right (Nat.log2_le_self k) 1) 3))))
end Pro9.B10.LineWalsh
section
open OAI.PowerSaving.RAM.SumRing
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty
variable [σ:Venue]
namespace Pro9.B10.Q64
open Pro8.JordanTape Pro8.MixedLifts
section
open Pro8.WeightedAdjacency
open Pro8.CliffordCNOT (Row)
noncomputable section
variable {mode : Bool} {ι : Type} {cl : Paint} {k : ι → Nat} {L : Nat}

open Venue Pro8.Slab Pro8.Shear
open Pro8.JointSelector (Op)
private theorem initial (x:σ.K):0+x=x:=by rw [add_comm,add_zero]
theorem highStep (j r:Nat) : H r j*H j 0=H (j+r) 0 := by
  refine Op.point fun x t=>?_
  rw [Op.mul_apply,H_window,H_floor,unroll]
  refine S_congr fun v _=>?_
  rw [H_floor,S_lmul]
  refine S_congr fun u hu=>?_
  rw [←chi_trunc j (_+_),Nat.add_mul_mod_self_left,Nat.mod_mod,chi_trunc,chi_cut _ _ _ _ hu,Nat.add_mul_div_left _ _ (two_pow_pos _),
    Nat.div_eq_of_lt (Nat.mod_lt _ (two_pow_pos _)),Nat.zero_add,Nat.div_div_eq_div_mul,Nat.pow_add,
    Nat.mul_add,←Nat.mul_assoc,←Nat.add_assoc,mul_assoc,mul_left_comm]
theorem oneStep (j:Nat) (x:Row) (t:Nat):
    H 1 j x t = (if t/2^j%2=0 then x t else -x t)+x (Pro8.WeightedAdjacency.flip t j):=by
  rw [H_delta,show 2^1=1+1 by decide,Venue.next,Venue.next,Venue.start]
  rcases Nat.mod_two_eq_zero_or_one (t/2^j) with h|h <;>
    simp [chi,Pro8.Shear.field,h,update,Pro8.WeightedAdjacency.flip,Venue.times,unit,one_mul,neg_mul,initial]
theorem baseH (x:Row):H 0 0 x=x:=by
  funext t
  simp [H_floor,chi,Venue.next,Venue.start,unit,one_mul,initial]
theorem walsh_direct (mode : Bool) (cl : Paint) :
    Can mode (fun i : Base => 2^i.1) (p w (ary cl)) (ary cl) basic
      (fun i => Tape.tab (2^i.1) (H i.1 0 i.2))
      (fun i => directFee i.1) := by
  let k (i:Base):=i.1
  let N (i:Base):=2^k i
  let b : Bench mode Base := ⟨N,p w (ary cl),basic⟩
  have hk:b.FreeWord k:=⟨Can.first,(Small.self N).mono fun _=>le_of_lt Nat.lt_two_pow_self⟩
  let v (i:Base) (j:Nat):=((2^j:Nat),Tape.tab (N i) (H j 0 i.2))
  let T:=p w (ary cl)
  let C:=b.climbs k T v
  have seed : b.Now T (fun i=>v i 0):=
    ((Can.wc 1).pair Can.second).congr fun i=>by dsimp only [v];rw [baseH];rfl
  suffices h:b.Moves (fun i=>k i+Bill.total (fun _=>N i) (k i)) T (fun i=>v i (k i)) by
    refine h.snd.mono fun i=>?_
    rw [Bill.constant,directFee,Nat.succ_mul,Nat.add_comm]
    exact add_le_add_left (le_of_lt Nat.lt_two_pow_self) _
  refine repeatM (t:=T) (u:=fun i _=>N i) hk v seed ?_
  have tk:=tokenNow (t:=T) b k v
  let L (d:During k):=N d.i
  have vol:Small C.size L:=Small.self _
  have u:C.FreeWord (fun d=>2^d.j):=⟨tk.fst.toPoly _,vol.mono fun d=>pow_le_pow_right (by decide) (le_of_lt d.hj)⟩
  have len : C.FreeWord L:=⟨(Can.len tk.snd vol).toPoly _,vol⟩
  refine ((u.mul (.wc 2)).toMoves.congr (y:=fun d:During k=>2^(d.j+1)) (fun _=>(Nat.pow_succ ..).symm)).anyCost.pair ?_
  let E:=FreeReads.scan C L
  let f (d:During k):=H d.j 0 d.i.2
  refine arrayNow (t:=c cl) len (fun d=>H (d.j+1) 0 d.i.2) ?_
  have data:C.Now (ary cl) (fun d=>Tape.tab (L d) (f d)):=tk.snd
  obtain ⟨r,read⟩:=edge (scanIndex len) (u.transfer E) (data.transfer E) (fun d=>valid_flip d.hj d.i.hj)
  have z:=scanNow data
  refine ((r.toMoves.branch z z.neg).add read).congr fun d=>?_
  rw [←highStep,Op.mul_apply,oneStep]

theorem finite_body {r : Port} {bank : Bank r ι} (on : Bool) (le : ∀ i, k i≤L)
    (hw : Small bank.B (fun i => 2^k i)) :
    Executes mode cl bank (fun i => 2^k i) (hdr:=w) k (fun i => task (on,k i))
      (fun i=>2^k i) (fun _ => 0) := by
  apply Able.of_can
  refine Can.ambient ?_ (hw.reindex Prod.fst)
  refine Can.weaken (W:=fun i=>directFee (k i.1)) ?_
    ⟨L+1, fun i=>by
      have z:=mul_le_mul_right (2^k i.1) (add_le_add_right (le i.1) 1)
      change (k i.1+1)*2^k i.1+1≤(L+1)*(2^k i.1+1)
      rw [Nat.mul_add (L+1),Nat.mul_one];omega⟩
  cases on
  · exact (walsh_direct mode cl).reindex (Prod.map k id)
  · simp only [task,ite_true,Pro8.Orbit.standard,Pro8.JordanWigner.sum_eq]
    exact (signed_direct mode cl).reindex (Prod.map k id)

end
end
open Pro8.JointSelector
open Pro8.Slab (Walsh H)
noncomputable section

def pencilOp (on : Bool) (k : Nat) :=
  if on then Pro8.Bare.T (count k/2) (breadth k)
  else Pro8.Bare.weighted (count k) (breadth k) (Pro8.Halo.tune (count k) (k-count k))

end
end Pro9.B10.Q64
end

section ScaledStem
namespace Dot.Weave.Stem
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty
open Pro8.JointSelector (Line)
variable [σ:Venue]
open Pro8.JordanTape Pro9.B10 Pro9.B10.Q64 Pro8.MixedLifts
noncomputable section


structure Frame (cl : Paint) (P : Form → Nat) where
  job : Form
  handle : HandlerV (socket cl)
  scalar : Nat
  room : Nat
  ok : ∀ u : Form, u.2 < job.2 → ∀ x : Line,
    (handle (tag u,Tape.tab (2^u.2) x)).OK (Tape.tab (2^u.2) (line u x)) (scalar * P u) room

variable {mode : Bool} {cl : Paint} {ι : Type} {P : Form → Nat} {valid : Bool → Nat → Prop}

def branch (cl : Paint) (P : Form → Nat) : Bank (socket cl) (Frame cl P) :=
  ⟨fun t => 2^t.job.2, Frame.room, Frame.handle⟩

theorem use (on : Bool) (f : ι → Frame cl P) (k : ι → Nat)
    (down : ∀ i, k i < (f i).job.2) :
    Pro8.Slab.Performs mode cl ((branch cl P).comap f) k (fun i => line (on,k i))
      (fun i _ => (f i).scalar * P (on,k i)) := by
  refine ⟨.comp (.fork (.fork (.atom (.lit (label on))) (.atom .fst)) (.atom .snd)) .call,7,0,?_⟩
  rintro ⟨i,x⟩
  let q:=(f i).handle
  let a:=(tag (on,k i),Tape.tab (2^k i) x)
  let F:=(f i).scalar*P (on,k i)
  obtain ⟨e,t,b,v⟩ := (f i).ok (on,k i) (down i) x
  constructor
  · exact e
  · change (q a).work ≤ F at t
    change 5+((q a).work+1)+1 ≤ 7+F;omega
  · change (q a).peak ≤ (f i).room at b
    change max (max (max (max (label on) 0) 0) (max (q a).peak 0)) 0 ≤ max 1 (f i).room
    simp only [Nat.max_zero]
    have l:label on≤1:=by cases on <;> decide
    exact Nat.max_le.mpr ⟨le_trans l (le_max_left ..),le_trans b (le_max_right ..)⟩
  · exact ⟨⟨⟨trivial,trivial,trivial⟩,trivial,trivial⟩,v⟩

def Body (mode : Bool) (cl : Paint) (P : Form → Nat) (valid : Bool → Nat → Prop) : Prop :=
  ∀ {ι : Type} {on : Bool} (f : ι → Frame cl P),
    let k i := (f i).job.2
    (∀ i, valid on (k i)) →
    Executes mode cl ((branch cl P).comap f) (fun i => 2^k i) (hdr:=w) k
      (fun i => task (on,k i)) (fun i => P (on,k i))
      (fun i => (f i).scalar * (3*P (on,k i)/4))

theorem byKind (wide:∀u,2^u.2≤P u) (run : Body mode cl P valid)
    (on : Bool) (good:Tail fun k=>valid on k) (f : ι → Frame cl P) (e : ∀ i, (f i).job.1=on) :
    Executes mode cl ((branch cl P).comap f) (fun i => 2^(f i).job.2) (hdr:=tagTy)
      (fun i => tag (f i).job)
      (fun i => task (f i).job) (fun i => P (f i).job)
      (fun i => (f i).scalar*(3*P (f i).job/4)) := by
  obtain ⟨L,ok⟩ := good
  let B := (branch cl P).comap f
  let k i := (f i).job.2
  have hw : Small B.B (fun i => 2^k i) := Small.self _
  have get : Can mode B.B tagTy w (fun i => tag (f i).job) k (fun _ => 0) := Can.second
  have eq (i : ι) : (f i).job = (on,k i) := Prod.ext (e i) rfl
  have test : Can mode B.B w w k (fun i => L-k i) (fun _ => 0) :=
    (Can.wc L).wsub Can.id ((Small.const _ L).mono fun _ => Nat.sub_le _ _)
  have action : Executes mode cl B (fun i => 2^k i) (hdr:=w) k (fun i => task (on,k i))
      (fun i => P (on,k i)) (fun i => (f i).scalar*(3*P (on,k i)/4)) := by
    refine Carries.test test.anyCost ?_ ?_
    · exact run (on:=on) (fun j : {i // L-k i=0} => f j.val)
        (fun j => ok (Nat.sub_eq_zero_iff_le.mp j.property))
    · let J := {i // L-k i≠0}
      have below (j : J) : k j.val ≤ L := by have := j.property; omega
      exact Able.mono (finite_body (mode:=mode) (cl:=cl) (bank:=B.comap (Subtype.val : J → ι))
        on below (hw.reindex Subtype.val)) (fun j=>wide (on,k j.1.val)) (fun _ => Nat.zero_le _)
  simp only [eq] at get ⊢
  exact Able.mono (Executes.header (hdr:=tagTy) (head:=fun i=>tag (on,k i)) action get)
    (fun _=>by simp) (fun _=>(le_refl _))

theorem dispatch (wide:∀u,2^u.2≤P u) (run : Body mode cl P valid) (good : ∀ on, Tail fun k=>valid on k) :
    Executes mode cl (branch cl P) (fun i => 2^i.job.2) (hdr:=tagTy)
      (fun i => tag i.job) (fun i => task i.job) (fun i => P i.job)
      (fun i => i.scalar*(3*P i.job/4)) := by
  have test : Can mode (branch cl P).B tagTy w (fun i => tag i.job)
      (fun i => label i.job.1) (fun _ => 0) := Can.first
  refine Carries.test test.anyCost ?_ ?_
  · apply byKind wide run false (good false) Subtype.val
    intro i
    simpa [Q64.label] using i.property
  · apply byKind wide run true (good true) Subtype.val
    intro i
    simpa [Q64.label] using i.property

omit σ in
theorem reserve {p : Nat} (hp : 0<p) (C : Nat) :
    C*(p+1)+(8*(C+1))*(3*p/4)+1 ≤ 8*(C+1)*p := by
  have h := mul_le_mul_left (8*(C+1)) (Nat.div_mul_le_self (3*p) 4)
  have g := le_mul_of_pos_right C hp
  rw [Nat.mul_comm _ 4] at h
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm C 4,Nat.mul_left_comm C 3,Nat.mul_one] at h ⊢
  omega

theorem solve (P : Form → Nat) (wide:∀u,2^u.2≤P u)
    (good : ∀ on, Tail fun k=>valid on k) (pay : Body mode cl P valid) (on : Bool) :
    Can mode (fun i : Nat × Line => 2^i.1) (p w (TapeTy cl)) (TapeTy cl)
      (fun i => (i.1,Tape.tab (2^i.1) i.2))
      (fun i => Tape.tab (2^i.1) (line (on,i.1) i.2)) (fun i => P (on,i.1)) := by
  obtain ⟨code,C,d,ok⟩ := dispatch wide pay good
  let S := p tagTy (TapeTy cl)
  let idle := Code.inert (r:=none) (m:=mode) S (TapeTy cl)
  let tree := depthRun (idle.eval ()) code.eval
  let a := 8*(C+1)
  have deep : ∀ N (u : Form), u.2<N → ∀ x : Line,
      (tree N (tag u,Tape.tab (2^u.2) x)).OK (Tape.tab (2^u.2) (line u x))
        (a*P u) (max ((2^u.2+2)^d) N) := by
    intro N
    induction N with
    | zero => intro u h;exact absurd h (Nat.not_lt_zero _)
    | succ N ih =>
      intro u h x
      let t : Frame cl P := ⟨u,tree N,a,max ((2^u.2+2)^d) N,fun v hv y =>
        (ih v (by omega) y).mono (le_refl _) (Nat.max_le_of_le_of_le (le_trans (pow_le_pow_left (add_le_add_right
            (pow_le_pow_right (by decide) (le_of_lt hv)) _) _) (le_max_left ..)) (le_max_right ..))⟩
      rw [←image u x]
      refine (((ok (t,x)).mono (le_refl _) ?_).pay (t:=1) (le_max_right _ _)).mono
        (reserve (Nat.lt_of_lt_of_le (two_pow_pos _) (wide u)) C) (le_refl _)
      show max ((2^u.2+2)^d) (max ((2^u.2+2)^d) N) ≤ max ((2^u.2+2)^d) (N+1)
      omega
  let I := Nat × Line
  let B (i:I) := 2^i.1
  let input (i:I) := (i.1,Tape.tab (2^i.1) i.2)
  have fuel : Small B (fun i => i.1+1) := (Small.self B).mono fun _ => Nat.lt_two_pow_self
  have get : Can mode B (p w (TapeTy cl)) (p w S) input
      (fun i => (i.1+1,tag (on,i.1),Tape.tab (2^i.1) i.2)) (fun i => P (on,i.1)) :=
    (Can.first.wadd (Can.wc 1) fuel).pair (((Can.wc (label on)).pair Can.first).pair Can.second)
  obtain ⟨e,he⟩ := fuel
  refine get.then_do ⟨Code.descend idle code,a+1,d+e,fun i => ?_⟩
  have h := deep (i.1+1) (on,i.1) (Nat.lt_succ_self _) i.2
  refine ((h.mono (le_refl _) (le_refl _)).pay
    (t:=1) (le_max_right _ _)).mono ?_ ?_
  · show a*P (on,i.1)+1 ≤ (a+1)*(P (on,i.1)+1)+0
    rw [Nat.succ_mul,Nat.mul_succ];omega
  · show max ((B i+2)^d) (i.1+1)≤max ((B i+2)^(d+e)) 0
    exact le_trans (Nat.max_le_of_le_of_le
      (pow_le_pow_right (by omega) (le_add_right _ _))
      (le_trans (he i) (pow_le_pow_right (by omega) (Nat.le_add_left _ _)))) (le_max_left ..)

end
end Dot.Weave.Stem
end ScaledStem
section
namespace Pro9.B10.Q64
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty
open Pro8.JordanTape Pro8.MixedLifts
noncomputable section

variable {mode : Bool} {cl : Paint} {ι : Type} {k : ι → Nat}
  {C : Nat} {on : Bool}

open Dot.Weave


def Valid (d:Nat)(on:Bool)(k:Nat):Prop:=
 WalshShape k ∧ Funded k ∧ Tag d k ∧ if on then 2^226*(Y k*pen k)≤S k else room k

theorem valid_large {d:Nat} (hd:1≤d) (on:Bool):Tail fun k=>Valid d on k:=by
 apply (coverAll hd).mono
 rintro k ⟨h,a,g,x,y⟩
 exact ⟨h,a,g,by cases on;exact y;exact x⟩
theorem tagroom {k:Nat}(h:WalshShape k): 
 count k<k ∧ 1024*W (count k)≤W k:=by
 have v:128^5*count k≤k:=by
   apply (mul_le_mul_left _ (Nat.sub_le (2^degree k) 1)).via
   rw [show 128^5=2^35 by rfl,←Nat.pow_add]
   exact (pow_le_pow_right (by decide) (show _≤logK k by have:=h.rank;have:=h.zone.high;have:=h.zone.fat;omega)).via
       (log2_self_le (by have:=h.base;omega))
 have p:0<count k:=h.fits.count
 refine ⟨by omega,?_⟩
 suffices t:∀i n,128^i*count k≤n→4^i*W (count k)≤W n from t 5 k v
 intro i
 induction i with
 |zero=>simp only [Nat.pow_zero,Nat.one_mul];exact fun _ l=>wmono l
 |succ i ih=>
   intro n l
   rw [Nat.pow_succ',Nat.mul_assoc] at l ⊢
   exact (mul_le_mul_left _ (ih _ (le_refl _))).via
      (spare_gain ((le_mul_of_pos_right _ (mul_pos (show 0<128^i from pow_pos (by decide)) p)).via l) l)
theorem walshPay {z k:Nat}(h:WalshShape k)(a:Funded k)(tg:Tag z k)(pay:room k)(p:Nat):
  let v:=2^k
  let U:=effort k
  v+v+Pro8.Halo.invoice (wing k) k U≤walshBill k ∧
  Pro8.Halo.tariff (count k) (breadth k) (wing k) k (p*U) (p*walshBill (low k))
     (p*walshBill (count k)) (p*walshBill (rest k))≤p*(3*walshBill k/4):=by
  dsimp only
  have n:low k≤k:=le_of_lt h.fits.taken
  have m:=mul_le_mul_left (2^k) (pay _ _ (le_refl k) h.reserve)
  rw [Nat.mul_add,Nat.mul_left_comm _ 4,Nat.mul_add,Nat.mul_left_comm (2^k) (2^226),
     walshTerm,Nat.mul_left_comm (2^k) (steps _),Nat.mul_left_comm (2^k) 3] at m
  have base:2^k≤2^k*pen k:=le_mul_of_pos_right _ ((wpos _).via (topPay a))
  have t:0<steps (degree k):=two_pow_pos _
  have span:2*wing k=3*steps (degree k):=(Wing h.zone.smallRank.1).1
  constructor
  · have:=mul_le_mul_left (steps (degree k)) base
    have:=le_mul_of_pos_left (2^k) t
    have:=le_mul_of_pos_right (steps (degree k)) (two_pow_pos k)
    simp only [Pro8.Halo.invoice,Sparse.Paid.work,span,effort,
      walshBill,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm (steps _) (2^210)]
    omega
  obtain ⟨mk,g⟩:=tagroom h
  let c:=Pro8.Halo.card (count k) (Pro8.Halo.radius (count k) (wing k))
  have l:low k+count k≤k:=Pro8.Halo.Room.fits tg
  have r:9*(c*2^(k-count k-low k)*walshBill (low k))≤2^k*W k:=by
    rw [walshBill,←Nat.mul_assoc (c*_), Nat.mul_assoc c,←Nat.pow_add,Nat.sub_add_cancel (by omega),
      ←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm 9 c]
    apply (mul_le_mul (mul_le_mul_right _ (Pro8.Halo.Room.rare tg)) (wmono n)).via
    change 2^count k*2^(k-count k)*W k≤_
    rw [←Nat.pow_add,Nat.add_sub_of_le (le_of_lt mk)]
    exact le_refl _
  have g':=mul_le_mul_left (2^k) g
  rw [Nat.mul_left_comm _ 1024] at g'
  have g₀:2^(k-count k)*walshBill (count k)=2^k*W (count k):=by
    rw [walshBill,←Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel (le_of_lt mk)]
  have r₀:2^low k*walshBill (rest k)=2^k*W (rest k):=by
    rw [walshBill,←Nat.mul_assoc,←Nat.pow_add,rest,Nat.add_sub_of_le n]
  change 2*(2*wing k)*(p*effort k)+(8*(2^(k-count k)*(p*walshBill (count k)))+
    2*(c*2^(k-count k-low k)*(p*walshBill (low k))))+2^low k*(p*walshBill (rest k))≤_
  have shift (x y:Nat):x*(p*y)=p*(x*y):=Nat.mul_left_comm ..
  simp only [shift,←Nat.mul_add p,r₀,g₀]
  apply mul_le_mul_left
  rw [span,effort,←Nat.mul_assoc 2,Nat.mul_assoc 6,Nat.mul_left_comm (steps _) (2^210)]
  unfold walshBill at *
  omega
theorem breadthL (u:Form):2^u.2≤total u:=by
 rcases u with ⟨on,k⟩
 cases on
 · exact le_mul_of_pos_right _ (wpos _)
 exact le_mul_of_pos_right _ (two_pow_pos _)
open Pro8.JointSelector (Line)
variable [σ:Venue] [Venue.Char0]
open Pro8.JointSelector (antimix)
set_option maxHeartbeats 2000000
theorem solver (mode : Bool) (cl : Paint) (on : Bool) :
    Can mode (fun i : Nat × Line => 2^i.1) (p w (TapeTy cl)) (TapeTy cl)
      (fun i => (i.1,Tape.tab (2^i.1) i.2))
      (fun i => Tape.tab (2^i.1) (line (on,i.1) i.2)) (fun i => total (on,i.1)) := by
  obtain ⟨z,hz,repair⟩ := Pro8.Halo.repair.{0} mode cl

  refine Stem.solve total breadthL (valid_large hz) ?_ on
  intro ι on frame k joint
  have hw:Small ((Stem.branch cl total).comap frame).B (fun i=>2^k i):=Small.self _
  have shape := fun i => (joint i).1
  have h := fun i => (shape i).fits
  let P i u := (frame i).scalar * total u
  have lower (tag : Bool) (n : ι → Nat) (g : ∀ i, n i < k i) :=
    Stem.use (mode:=mode) tag frame n g


  let B:=(Stem.branch cl total).comap frame
  obtain ⟨s,H,load,ready⟩:=mount mode hw shape
  let f i:=breadth (k i)
  have funds:=fun i=>(joint i).2.1
  have x:=ready.1 0 (by decide)
  have init (n:Nat):(board n 0).f=breadth n:=by
    rw [working (by decide:0<5)];exact Nat.div_one _
  have charged:Executes mode cl B (fun i=>2^k i) (hdr:=s) H
      (fun i=>pencilOp on (k i)) (fun i=>effort (k i)) (fun i=>(frame i).scalar*effort (k i)):=by
    have g:=stairs (p:=fun i=>(frame i).scalar) (cl:=cl) shape funds ready.1 (lower true) (lower false)
      4 0 (by decide) rfl on (x.m.div (.wc 2)) (fun _=>by omega)
    simp only [init,limit,startPay] at g
    exact g
  cases on
  · have q : ∀ i, WalshShape (k i) := shape
    have short := lower false (fun i => low (k i)) (fun i => (h i).taken)
    have spare := lower false (fun i => rest (k i)) (fun i => (h i).leftover)
    have high:=lower false (fun i=>count (k i)) (fun i=>(tagroom (q i)).1)
    have hh:=((WordIn.wc 3).mul (x.kit.tools.power ((x.a.add (.wc 1)).div (.wc 2))
      (fun i=>by have:degree (k i)≤k i:=(x.shape i).bit;change (degree (k i)+1)/2≤_;omega))).div (.wc 2)
    have hf:=x.kit.f.congr fun _=>init ..
    have v:=repair (m:=fun i=>count (k i)) (h:=fun i=>wing (k i)) (f:=f)
      (rf:=fun i=>P i (false,low (k i))) (rg:=fun i=>P i (false,count (k i))) (rs:=fun i=>P i (false,rest (k i)))
      x.m hh x.k ⟨x.kit.tools,fun i=>(h i).fit,hf⟩ (fun i=>(joint i).2.2.1) charged short high spare
    have u i:=walshPay (q i) (funds i) (joint i).2.2.1 (joint i).2.2.2 (frame i).scalar
    exact (v.header load).mono (fun i=>(u i.1).1) (fun i=>(u i.1).2)
  · have q:=fun i=>(shape i).cat
    have root:=lower true (fun i=>trunk (k i)) (fun i=>(q i).lt)
    have hd:=ready.2
    have hf:=x.kit.f.congr fun _=>init ..
    have stride:=x.kit.tools.power (hd.add (.wc 1)) (fun i=>(q i).hi)
    have hr:=(WordIn.wc 2).mul (x.k.div ((WordIn.wc 12).mul stride))
    have v:=Pro8.Tree.child x.k hr ((hd.add (.wc 5)).div (.wc 2)) (x.m.div (.wc 2)) hf
      (fun i=>(h i).nonzero) (fun i=>(q i).pool) (fun i=>(q i).span) (fun i=>(q i).window)
      (fun i=>(q i).even) (fun i=>(q i).lower) (fun i=>(q i).fill) x.kit.tools charged root
    have u i:=signedPay (q i) (funds i) (joint i).2.2.2 (frame i).scalar
    exact (v.header load).mono
      (fun i=>(u i.1).1) (fun i=>(u i.1).2)

end
end Pro9.B10.Q64

end
section
namespace Pro9.B10.LineWalsh
open OAI.PowerSaving OAI.PowerSaving.RAM Bench
open AxisTensor ReelKit Modulus
noncomputable section
def Radial (W:Nat→Nat):Prop:=
 ∃ B T:Nat,∀n:Nat,T≤n→(W n)^2≤B*n^2*n.log2*(n.log2.log2^3*Q64.stretch n.log2.log2)
def Fractional (W:Nat→Nat):Prop:=
 ∀q:Nat,0<q→∃B T:Nat,∀n:Nat,T≤n→(W n)^(2*q)≤B*(n^2*n.log2)^q*n.log2.log2^(3*q+1)
def Sharp (W:Nat→Nat):Prop:=Radial W ∧ Fractional W
theorem soften {W:Nat→Nat}(x:Radial W):Sharp W:=by
 refine ⟨x,?_⟩
 obtain ⟨B,T,h⟩:=x
 intro q p
 obtain ⟨N,g⟩:=((Q64.log_growth.next Q64.log_growth).next Q64.log_growth) (q^2)
 refine ⟨B^q,max N T,?_⟩
 intro n l
 let y:=n.log2.log2
 have a:q^2≤y.log2:=g ((le_max_left ..).via l)
 have u:Q64.stretch y^q≤y:=by
   have z:y≠0:=by intro e;rw [e] at a;change q^2≤0 at a;have:=pow_pos (n:=2) p;omega
   unfold Q64.stretch
   rw [←Nat.pow_mul]
   apply le_trans _ (log2_self_le z)
   apply pow_le_pow_right (by decide)
   have e:q≤y.log2.sqrt:=by
      apply Nat.le_of_lt_succ
      exact (Nat.pow_lt_pow_iff_left (by decide:(2:Nat)≠0)).mp (lt_of_le_of_lt a (Q64.sq_h _))
   exact (mul_le_mul_left _ e).via (Nat.sqrt_le _)
 rw [Nat.pow_mul]
 apply (pow_le_pow_left (h n ((le_max_right ..).via l)) q).via
 rw [Nat.mul_assoc B,mul_pow,mul_pow B,mul_pow (_^3),Nat.pow_succ _ (3*q),Nat.pow_mul]
 exact mul_le_mul_left _ (mul_le_mul_left _ u)
theorem sharp {f:Nat→Nat}(l:∀n,n≤f n ∧ f n≤2*n)(a b:CostWitness):
 Sharp ((method price).total a b f):=by
 apply soften
 refine invoice (R:=fun t=>t^3*Q64.stretch t) positive increasing ⟨4,0,?_⟩ l a b
 intro k t _ h
 apply (mul_le_mul_right t (Q64.tight k).2).via
 rw [Nat.mul_assoc,Nat.mul_assoc]
 apply mul_le_mul_left
 apply mul_le_mul_left
 apply (mul_le_mul_right _ (Q64.rising h)).via
 unfold Q64.ratio
 rw [Nat.pow_succ t 2,Nat.mul_right_comm];exact mul_le_mul_left _ (Q64.extraL t)
end
end Pro9.B10.LineWalsh

end

open Nat (add_le_add div_le_self div_lt_iff_lt_mul le_add_left le_add_right le_of_eq le_of_lt
  le_of_lt_succ le_refl le_trans log2_self_le lt_of_le_of_lt lt_of_lt_of_le mod_lt mul_le_mul_left
  mul_le_mul_right mul_pos mul_two ne_of_gt pow_le_pow_left pow_le_pow_right sub_add_cancel sub_le two_pow_pos
  zero_le)
section
open OAI.PowerSaving.RAM.SumRing
namespace Pro9.B10.LineWalsh
open OAI.PowerSaving OAI.PowerSaving.RAM Bench
open AxisTensor ReelKit Modulus
noncomputable section
universe U
set_option maxHeartbeats 900000

open Q64
def fourth (n:Nat):=n.log2.log2.log2.log2
def weight (n:Nat):=n^2*n.log2*n.log2.log2^2
def Stop (W:Nat→Nat):Prop:=
  ∃B T:Nat,∀n:Nat,T≤n→W n^2≤B*weight n*n.log2.log2.log2^(2*fourth n)
theorem ladder : Grows fourth :=
  ((log_growth.next log_growth).next log_growth).next log_growth
private theorem descend (z:Nat):tier (z+1)≤z.log2:=by
 have a:=logAbove z
 have u:(z+1).log2≤z.log2+1:=(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
     ((log2_self_le (Nat.succ_ne_zero z)).via (show z+1≤2^(z.log2+1) by omega))
 change (if 2^(z+1).log2+64*(z+1).log2≤z+1 then (z+1).log2 else (z+1).log2-1)≤_
 split
 · rename_i e
   by_cases l:(z+1).log2≤z.log2
   · exact l
   rw [show (z+1).log2=z.log2+1 by omega] at e
   omega
 · omega
private theorem gridBound (k:Nat) (h:8≤k.log2.log2) :
    (k.log2+1)^2*extra k≤2^(2*(k.log2.log2)^2):=by
 let v:=k.log2.log2
 have z:k.log2+1≤2^(v+1):=logAbove _
 apply (Nat.mul_le_mul (pow_le_pow_left z 2) (pow_le_pow_right (by decide : 0<2)
   ((Nat.min_le_right ..).via (surge_mono (descend k.log2))))).via
 rw [←Nat.pow_mul,←Nat.pow_add]
 apply pow_le_pow_right (by decide)
 have hp:0<v:=by change 0<k.log2.log2;omega
 have hv:8≤v:=h
 have hy:Y v≤v:=ySmall hp
 change (v+1)*2+surge v≤2*v^2
 unfold surge
 calc
  _ ≤ v*4+v*(v-8+Y v):=Nat.add_le_add (by omega) (Nat.div_le_self ..)
  _ = v*(4+(v-8+Y v)):=(Nat.mul_add ..).symm
  _ ≤ v*(2*v):=Nat.mul_le_mul_left _ (by omega)
  _ = 2*v^2:=by rw [Nat.pow_two];ac_rfl
theorem stops {f:Nat→Nat}(l:∀n,n≤f n ∧ f n≤2*n)(a b:CostWitness):
 Stop ((method price).total a b f):=by
 obtain ⟨B,T,x⟩:=invoiceFast (R:=fun t=>(t.log2+1)^2*ratio t) positive increasing
   ⟨4,0,fun k t _ h=>by
     apply (mul_le_mul_right _ (tight k).2).via
     apply le_trans _ (mul_le_mul_left 4 (mul_le_mul_left (k+1)
       (mul_le_mul_left ((t.log2+1)^2) (rising h))))
     exact le_of_eq (by ac_rfl)⟩ l a b
 obtain ⟨N,y⟩:=ladder 8
 refine ⟨B,T+N,fun n h=>(x n (by omega)).via ?_⟩
 let v:=fourth n
 have hv:8≤v:=y (by omega)
 have nz:n.log2.log2.log2≠0:=by
   intro e
   change 8≤n.log2.log2.log2.log2 at hv
   rw [e] at hv
   contradiction
 have z:2^(2*v^2)≤n.log2.log2.log2^(2*v):=by
   rw [show 2*v^2=v*(2*v) by rw [Nat.pow_two];ac_rfl,Nat.pow_mul]
   exact pow_le_pow_left (log2_self_le nz) _
 unfold weight ratio
 apply le_trans _ (mul_le_mul_left (B*(n^2*n.log2*n.log2.log2^2))
   (le_trans (gridBound n.log2.log2 hv) z))
 exact le_of_eq (by ac_rfl)

end
end Pro9.B10.LineWalsh
end
end
