prelude
import Submission.EngineCost
open Nat (add_le_add_right div_one le_log2 le_mul_of_pos_left le_mul_self le_succ le_succ_of_le
  le_trans log2_self_le lt_log2_self lt_of_le_of_lt mul_le_mul mul_le_mul_left
  mul_le_mul_right mul_pos mul_pow ne_of_gt pow_le_pow_iff_left pow_le_pow_left pow_le_pow_right
  pow_two sub_self succ_pos two_mul two_pow_pos)
namespace Nat
@[reducible] def R118Apart (k n : Nat) : Prop := gcd k n = 1
theorem r118Apart_one_right (n : Nat) : n.R118Apart 1 := gcd_one_right n
namespace R118Apart
variable {k m n : Nat}
theorem symm (h : k.R118Apart n) : n.R118Apart k := (gcd_comm n k).trans h
theorem pow_left (p : Nat) (h : k.R118Apart n) : (k^p).R118Apart n := gcd_pow_left_of_gcd_eq_one h
theorem mul_right (h : k.R118Apart m) (g : k.R118Apart n) : k.R118Apart (m*n) :=
  (gcd_mul_right_right_of_gcd_eq_one h).trans g
theorem coprime_dvd_right (h : k.R118Apart m) (q : n∣m) : k.R118Apart n := by
  apply eq_one_of_dvd_one
  simpa only [show gcd k m=1 from h] using gcd_dvd_gcd_of_dvd_right k q
theorem dvd_of_dvd_mul_right (h : k.R118Apart n) (q : k∣m*n) : k∣m := by
  simpa only [show gcd k n=1 from h,Nat.mul_one] using (dvd_mul_gcd_iff_dvd_mul.mpr q)
end R118Apart
end Nat
namespace OAI.PowerSaving.Modulus
def OddPrime (p:Nat) := 2<p ∧ ¬∃ j:Fin p,1<j.val ∧ p%j.val=0
instance (p:Nat) : Decidable (OddPrime p) := inferInstanceAs (Decidable (_∧_))
def LargePrime (B p : Nat) := B ≤ p ∧ OddPrime p

instance (B p : Nat) : Decidable (LargePrime B p) := inferInstanceAs (Decidable (_ ∧ _))

open Nat (succ_pos succ_add mul_pos pow_add le_trans mul_le_mul_left mul_le_mul_right mul_assoc
  mul_comm mul_le_mul le_refl le_of_dvd dvd_trans le_of_lt one_dvd pow_succ not_lt_of_ge
  dvd_mul_right dvd_mul_left)
def spanBin (a b:Nat):=(a+b+1)*C a b
theorem spanStep (a b:Nat) : (a+1)*spanBin (a+1) b=(a+b+2)*spanBin a b ∧
    (b+1)*spanBin a (b+1)=(a+b+2)*spanBin a b := by
  have := stepBin a b
  unfold spanBin
  rw [Nat.add_right_comm a 1 b,Nat.mul_left_comm (a+1),this.1,Nat.mul_left_comm (b+1),this.2]
  exact ⟨rfl,rfl⟩

theorem spanDiv {N L:Nat} (m:∀d:Nat,0<d→d≤N→d∣L) (a b:Nat) (hab:a+b+1≤N) :
    spanBin a b ∣ L := by
    induction b generalizing a with
    | zero =>
      cases a <;> simp [spanBin,C]
      exact m _ (succ_pos _) hab
    | succ b ih =>
      have h₁ := Nat.mul_dvd_mul_left (a+1) (ih (a+1) (by rw [succ_add]; exact hab))
      rw [(spanStep a b).1] at h₁
      apply (Nat.mul_dvd_mul_iff_left (succ_pos b)).mp
      rw [(spanStep a b).2, Nat.dvd_add_iff_right h₁, ←Nat.add_mul,succ_add]
      exact Nat.mul_dvd_mul_left _ (ih a (Nat.le_of_succ_le hab))
theorem multiple {n L:Nat} (h:0<L) (m:∀d:Nat,0<d→d≤2*n+1→d∣L) : 2^(2*n)≤L := by
  have lower (j:Nat) : 2^(2*j)≤spanBin j j := by
    induction j with
    | zero => simp [spanBin,C]
    | succ j ih =>
      have grow {a x y:Nat} (h:(j+1)*y=a*x) (e:j+j+2≤a) : x*2≤y := by
        apply Nat.le_of_mul_le_mul_left _ (succ_pos j)
        rw [h,mul_comm x,←mul_assoc,mul_comm _ 2,two_mul,succ_add]
        exact mul_le_mul_right _ e
      rw [Nat.mul_succ 2,pow_succ,pow_succ]
      exact le_trans (mul_le_mul_right _ (le_trans (mul_le_mul_right _ ih)
        (grow (spanStep j j).1 (le_refl _)))) (grow (spanStep (j+1) j).2 (by rw [succ_add];exact le_succ _))
  exact le_trans (lower n) (le_of_dvd h (spanDiv m n n (by rw [two_mul];exact le_refl _)))
namespace Supply
def Bare (p:Nat):=1<p ∧ ¬∃j:Fin p,1<j.val ∧ p%j.val=0
theorem cop {p x:Nat} (h:Bare p) (g:¬p∣x) : p.R118Apart x := by
  have hp:0<p:=le_of_lt h.1
  have u:=Nat.gcd_dvd_left p x
  have t:=Nat.lt_of_le_of_ne (le_of_dvd hp u) fun q=>g (q▸Nat.gcd_dvd_right p x)
  exact Nat.le_antisymm (Nat.le_of_not_gt fun e=>h.2 ⟨⟨_,t⟩,e,Nat.mod_eq_zero_of_dvd u⟩)
    (Nat.gcd_pos_of_pos_left _ hp)

theorem hill (a b:Nat) : 0<C a b ∧ C a b≤2^(a+b-1) := by
  induction a generalizing b with
  | zero => rw [C];exact ⟨by decide,two_pow_pos _⟩
  | succ a ih =>
    induction b with
    | zero => rw [C];exact ⟨by decide,two_pow_pos _⟩
    | succ b j =>
      rw [C,succ_add] at *
      have h:=ih (b+1)
      change 0<_ ∧ _≤2^(a+b+1)
      rw [pow_succ,Nat.mul_two]
      exact ⟨Nat.add_pos_left j.1 _,Nat.add_le_add j.2 h.2⟩

theorem window (a j u:Nat) :
    spanBin a j*C (a+j+1) u=C a (j+u+1)*spanBin j u := by
  induction u with
  | zero =>
    have t (n):C n 0=1:=by cases n <;> rw [C]
    simp only [spanBin,t,Nat.mul_one,Nat.add_zero]
    rw [mul_comm (C _ _),(stepBin ..).2]
  | succ u ih =>
    apply Nat.eq_of_mul_eq_mul_left (succ_pos u)
    rw [Nat.mul_left_comm,(stepBin ..).2,←mul_assoc,mul_comm (spanBin _ _),mul_assoc,ih,
      Nat.mul_left_comm (u+1),(spanStep ..).2,Nat.mul_left_comm (C _ _),←mul_assoc (j+u+2),
      ←Nat.add_assoc j u 1,(stepBin a (j+u+1)).2,mul_assoc (a+(j+u+1)+1)]
    rw [Nat.add_right_comm (a+j) 1 u,Nat.add_assoc a j u,Nat.add_assoc a (j+u) 1]

theorem census (k:Nat) : ∃A,0<A ∧ A≤2^(2*k) ∧ ∀p,0<p→p≤k→p∣A := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases t:k<2
    · exact ⟨1,by decide,two_pow_pos _,fun p e f=>by rw [show p=1 by omega];exact one_dvd _⟩
    let a:=(k+1)/2
    let b:=k-a
    have ⟨ha,hb,hc⟩ : a<k ∧ b≤a ∧ 2*a+(a+b-1)≤2*k:=by unfold b a; omega
    obtain ⟨x,h,u,w⟩:=ih a ha
    obtain ⟨l,r⟩:=hill a b
    refine ⟨x*C a b,mul_pos h l,le_trans (mul_le_mul u r) ?_,?_⟩
    · rw [←pow_add];exact pow_le_pow_right (by decide) hc
    intro p e hp
    by_cases v:p≤a
    · exact dvd_trans (w _ e v) (dvd_mul_right ..)
    let j:=p-a-1
    let u:=b-(j+1)
    have s:a+j+1=p:=by unfold j;omega
    have t:j+u+1=b:=by
      rw [Nat.add_right_comm]
      refine Nat.add_sub_of_le (Nat.le_sub_of_add_le' ?_)
      rwa [←Nat.add_assoc,s]
    apply dvd_trans _ (Nat.mul_dvd_mul_right (spanDiv w j u (t ▸ hb)) (C a b))
    rw [mul_comm,←t,←window,spanBin,s,mul_assoc]
    exact dvd_mul_right ..

theorem bare_of {x q:Nat} (v:1<x) (u:x<(q+1)*(q+1))
    (bound:∀p,1<p→p∣x→q<p) : Bare x := by
  refine ⟨v,?_⟩
  rintro ⟨⟨p,hp⟩,s,m⟩
  change p<x at hp
  obtain ⟨a,z⟩:=Nat.dvd_of_mod_eq_zero m
  change x=p*a at z
  have r:1<a:=Nat.lt_of_mul_lt_mul_left (by rw [Nat.mul_one,←z];exact hp)
  exact not_lt_of_ge (le_trans (mul_le_mul (bound p s ⟨a,z⟩)
    (bound a r ⟨p,by rw [mul_comm];exact z⟩)) (Nat.le_of_eq z.symm)) u

theorem dense {k B Z:Nat} (hk:100≤k) (hb:B≤k) (hZ:0<Z)
    (dZ:∀p<4*k+1,LargePrime B p→p∣Z) : 2^k<Z := by
  let q:=(4*k).sqrt
  have q1:q*q≤4*k:=Native2Sqrt.sqrt_le _
  have q2:4*k<(q+1)*(q+1):=Native2Sqrt.lt_succ_sqrt _
  have q3:20≤q:=Nat.le_of_not_gt fun h=>not_lt_of_ge
    (le_trans (mul_le_mul h h) (mul_le_mul_left 4 hk)) q2
  obtain ⟨A,hA,bA,dA⟩:=census k
  obtain ⟨G,hG,bG,dG⟩:=census q
  have lift {n L:Nat} (s:k≤n) (e:n≤2*k) (z:Z∣L) (cover:∀d,0<d→d≤n→d∣L) :
      ∀d,0<d→d≤2*n→d∣L*G := by
    intro d h u
    by_cases l:d≤n
    · exact dvd_trans (cover d h l) (dvd_mul_right ..)
    by_cases small:∃p,1<p ∧ p∣d ∧ p≤q
    · obtain ⟨p,t,⟨r,rfl⟩,y⟩:=small
      rw [mul_comm p]
      exact Nat.mul_dvd_mul (cover r (Nat.pos_of_mul_pos_left h)
        (Nat.le_of_mul_le_mul_left (le_trans (mul_le_mul_right r t) u) (by decide))) (dG p (by omega) y)
    have v:=bare_of (by omega:1<d) (lt_of_le_of_lt (by omega) q2)
      (fun p t x=>Nat.lt_of_not_ge fun y=>small ⟨p,t,x,y⟩)
    exact dvd_trans (dZ d (by omega) ⟨by omega,by omega,v.2⟩) (dvd_trans z (dvd_mul_right ..))
  have first:=lift (n:=k) (le_refl _) (by omega) (dvd_mul_left Z A)
    (fun d h u=>dvd_trans (dA d h u) (dvd_mul_right ..))
  have second:=lift (by omega) (le_refl (2*k)) (dvd_trans (dvd_mul_left Z A) (dvd_mul_right ..)) first
  have lo:=multiple (n:=2*k-1) (mul_pos (mul_pos (mul_pos hA hZ) hG) hG)
    (fun d h e=>second d h (by omega))
  apply Nat.lt_of_not_ge;intro h
  have a:=le_trans lo (mul_le_mul (mul_le_mul (mul_le_mul bA h) bG) bG)
  rw [←pow_add,←pow_add,←pow_add,Nat.pow_le_pow_iff_right (by decide:1<2)] at a
  have :=le_trans (mul_le_mul_right q q3) q1
  omega
end Supply
section
open OAI.PowerSaving.RAM
open Nat (mul_succ le_add_right)
theorem _root_.Pro8.SpinBlock.poly_bound (d k : Nat) : (k+2)^d ≤ (d+2)^d*2^k := by
  by_cases hd : d=0
  · subst d
    rw [Nat.pow_zero,Nat.pow_zero,Nat.one_mul]
    have := two_pow_pos k
    omega
  have f : k+2≤(d+2)*2^(k/d) := by
    have h := Nat.lt_mul_div_succ k (show 0<d by omega)
    have q : k/d+1≤2^(k/d) := Nat.lt_two_pow_self (n := k/d)
    have hp := two_pow_pos (k/d)
    have v := mul_le_mul_left d q
    rw [Nat.add_mul]
    omega
  exact le_trans (Nat.pow_le_pow_left f d) (by
    rw [Nat.mul_pow,←Nat.pow_mul]
    exact mul_le_mul_left _ (pow_le_pow_right (by decide) (Nat.div_mul_le_self ..)))
variable [Scalar] {mode : Bool} {ι : Type _} {k:ι→Nat}
theorem _root_.Pro8.Bare.poly_under {A:ι→Nat} {s t:Ty} {u:ι→s.Cell} {v:ι→t.Cell}
    (h:PolyCan mode A k s t u v) : Can mode A s t u v (fun i=>2^k i) := by
  obtain ⟨d,h⟩:=h
  refine Can.weaken h ⟨(d+2)^d+1,fun i=>?_⟩
  rw [mul_succ,Nat.succ_mul]
  exact Nat.add_le_add (le_trans (Pro8.SpinBlock.poly_bound _ _) (le_add_right ..)) (Nat.succ_pos _)
end
end OAI.PowerSaving.Modulus
namespace Pro8.ListCode64
def queries (a : Nat) := 2^a-1
end Pro8.ListCode64
namespace Pro8.SpinBlock
def scale (x : Nat) := Nat.sqrt (x*(Nat.log2 (x+1)+1)-1)+1
def raw (p q x : Nat) := x-((p*scale x + (q-1))/q)
def bits (p q k : Nat) :=
  let x := Nat.log2 k
  min (x-5) (raw p q x) - 1 + 1
def blocks (p q k : Nat) := 2^bits p q k - 1

section
variable {k : Nat} (p q : Nat)

theorem blocks_pos (k : Nat) : 0<blocks p q k := by
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide:1<2) (succ_pos _))

theorem available (hk : 64≤k) : 2^bits p q k * 32 ≤ k := by
  have h:=ne_of_gt (Nat.lt_of_lt_of_le (by decide:0<64) hk)
  have hl : 6≤Nat.log2 k := (le_log2 h).mpr hk
  rw [show 32=2^5 from rfl,←Nat.pow_add]
  apply le_trans (pow_le_pow_right (by decide:0<2) _) (log2_self_le h)
  dsimp only [bits];omega

end
end Pro8.SpinBlock
namespace Pro9.B10.Q64
def Tail (P: Nat→Prop) : Prop := ∃ N, ∀ ⦃k⦄, N≤k → P k
def Grows (f:Nat→Nat) := ∀ n, Tail fun k=> n ≤ f k
theorem Tail.mono {P Q} (p:Tail P) (f:∀ k, P k → Q k) : Tail Q :=
  let ⟨n,h⟩:=p;⟨n,fun {_} k=>f _ (h k)⟩
theorem Tail.and {P Q} (p:Tail P) (q:Tail Q) : Tail fun k=>P k ∧ Q k :=
  let ⟨n,h⟩:=p;let ⟨m,g⟩:=q;⟨n+m,fun {_} k=>⟨h (by omega),g (by omega)⟩⟩
theorem far (n:Nat) : Tail fun k=>n≤k := ⟨n, fun {_} k=>k⟩
theorem Grows.lift {f P} (p:Grows f) (u:Tail P) : Tail fun k=>P (f k) :=
  let ⟨n,h⟩:=u;(p n).mono fun _ z=>h z
theorem Grows.next {f g} (p:Grows f) (u:Grows g) : Grows (fun x=>g (f x)) := fun n=>p.lift (u n)
theorem _root_.Nat.le.via {a b c : Nat} (h : a≤b) (j : b≤c) : a≤c := le_trans h j
theorem _root_.Nat.le.viaEq {a b c : Nat} (h : a≤b) (j : b=c) : a≤c := j ▸ h
theorem lmono {x y:Nat} (h:x≤y): x.log2 ≤ y.log2 := by
  by_cases e:x=0
  · simp [e]
  exact (le_log2 (by omega)).mpr ((log2_self_le e).via h)
theorem sqrt_hi {x y:Nat} (h:x<y^2): x.sqrt<y := by
  apply Nat.lt_of_not_ge
  intro n
  rw [pow_two] at h
  exact Nat.not_lt_of_ge ((mul_le_mul n n).via (Native2Sqrt.sqrt_le _)) h
theorem sqrt_mono {x y:Nat} (h:x≤y): x.sqrt ≤ y.sqrt := by
  apply Nat.le_of_lt_succ
  exact sqrt_hi (by rw [pow_two];exact lt_of_le_of_lt h (Native2Sqrt.lt_succ_sqrt _))
theorem sq_l (x:Nat) : x.sqrt^2≤x := by rw [pow_two];exact Native2Sqrt.sqrt_le _
theorem sq_h (x:Nat) : x<(x.sqrt+1)^2 := by rw [pow_two];exact Native2Sqrt.lt_succ_sqrt _
theorem log_growth : Grows Nat.log2 :=
  fun c=>⟨2^c,fun {_} h => (le_log2 (by have:=two_pow_pos c;omega)).mpr h⟩
theorem _root_.OAI.PowerSaving.Modulus.power_volume {C d k:Nat} (h:C*(d+3)^(d+1)≤k) : C*(k+1)^d≤2^k:=by
    apply Nat.le_of_mul_le_mul_right _ (succ_pos k)
    rw [Nat.mul_assoc,←Nat.pow_succ]
    apply (mul_le_mul_left C (pow_le_pow_left (Nat.le_succ _) (d+1))).via
    apply (mul_le_mul_left C (Pro8.SpinBlock.poly_bound (d+1) k)).via
    rw [←Nat.mul_assoc,Nat.mul_comm _ (2^k)]
    exact mul_le_mul_left _ (le_succ_of_le h)
theorem exponential (C d:Nat) : Tail fun k=>C*(k+1)^d≤2^k :=
  ⟨C*(d+3)^(d+1),fun {_} h=>OAI.PowerSaving.Modulus.power_volume h⟩
open Nat Pro8.SpinBlock Pro8.ListCode64
noncomputable section
set_option maxHeartbeats 1200000
private theorem sqrtBand (x:Nat):x<(x.sqrt+1)^2 ∧ (x.sqrt+1)^2≤3*x+1:=by
  refine ⟨sq_h _,?_⟩
  have h:=Native2Sqrt.sqrt_le x
  have j:=le_mul_self x.sqrt
  rw [pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one];omega

theorem scale_square (x : Nat) : x*(Nat.log2 (x+1)+1) ≤ (scale x)^2 ∧
    (scale x)^2 ≤ 4*x*(Nat.log2 (x+1)+1)+1 := by
  let y:=x*(Nat.log2 (x+1)+1)
  obtain ⟨l,u⟩:=sqrtBand (y-1)
  rw [Nat.mul_assoc]
  change y≤((y-1).sqrt+1)^2 ∧ ((y-1).sqrt+1)^2≤4*y+1
  constructor <;> omega

theorem scale_lower (x : Nat) : x ≤ (scale x)^2 :=
  (Nat.le_mul_of_pos_right _ (succ_pos _)).via (scale_square x).1

theorem scale_small (p : Nat) : Tail fun x=> p*scale x ≤ x := by
  obtain ⟨n,h⟩:=exponential (3*p^2+1) 1
  refine ⟨2^n,fun {x} hx=>?_⟩
  have z:=h ((le_log2 (Nat.succ_ne_zero x)).mpr (hx.via (le_succ x)))
  have c:=z.via (log2_self_le (Nat.succ_ne_zero x))
  rw [Nat.pow_one,Nat.add_mul,Nat.one_mul] at c
  let L:=Nat.log2 x.succ+1
  have l:3*p^2*L≤x:=by dsimp only [L];omega
  have px:0<x*L:=mul_pos (Nat.lt_of_lt_of_le (two_pow_pos n) hx) (succ_pos _)
  have u:scale x^2≤3*(x*L):=by
    exact (sqrtBand (x*L-1)).2.via (by omega)
  apply (pow_le_pow_iff_left (by decide : (2:Nat)≠0)).mp
  rw [mul_pow,pow_two x]
  apply (mul_le_mul_left _ u).via
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using mul_le_mul_right x l

abbrev rank (p k : Nat) := bits p 1 k
abbrev logK (k : Nat) := Nat.log2 k

theorem rank_eq (p : Nat) (hp : 0<p) :
    Tail fun k=> rank p k + p*scale (logK k) = logK k ∧ logK k ≤ 2*rank p k := by
  refine Tail.mono (Tail.and (log_growth.lift (scale_small (2*p))) (log_growth 25)) ?_
  intro k ⟨hs,hl⟩
  let x := logK k
  have h : 5 ≤ scale x := by
    exact (pow_le_pow_iff_left (by decide : (2:Nat)≠0)).mp
      ((show 5^2 ≤ x from hl).via (scale_lower x))
  have hm := h.via (le_mul_of_pos_left _ hp)
  change 2*p*scale x ≤ x at hs
  rw [Nat.mul_assoc] at hs
  simp only [rank,bits,Pro8.SpinBlock.raw,sub_self,Nat.add_zero,div_one,logK]
  unfold x logK at hm hs;omega

theorem rank_growth (p : Nat) (hp : 0<p) : Grows (rank p) := by
  intro n
  refine Tail.mono (Tail.and (rank_eq p hp) (log_growth (2*n))) ?_
  intro k ⟨h,g⟩
  change 2*n ≤ logK k at g
  omega

def Y (k : Nat) := logK k + 1
def D (k : Nat) := scale (logK k)
def S (k : Nat) := 2^(8*D k+3*Y (Y k))

def stretch (y:Nat):=2^y.log2.sqrt
def tier (z:Nat):=
 let j:=logK z
 if 2^j+64*j≤z then j else j-1
-- The first iterate at most one is counted, then the sum stops.
def stopped (v:Nat) : Nat :=
 if v≤1 then v else v+stopped v.log2
termination_by v
decreasing_by exact (Nat.log2_lt (by omega)).mpr Nat.lt_two_pow_self
def tuned (u:Nat):=2*(u-1)*stopped u
def extra (y:Nat):=2^(min y.log2.sqrt (tuned (tier (Y y))))
def ratio (y:Nat):=y^2*extra y
def W (k:Nat):=Nat.sqrt ((k+1)*ratio (Y k))+1
def steps (a : Nat) := 2^((a+1)/2)
def walshBill (k : Nat) := 2^k * W k
def signedBill (k : Nat) := 2^k * S k

theorem ypos (k : Nat) : 0<Y k := succ_pos _
theorem dpos (k : Nat) : 0<D k := succ_pos _
theorem wpos (k : Nat) : 0<W k := succ_pos _
theorem ymono : ∀ ⦃i j:Nat⦄, i≤j → Y i ≤ Y j := fun _ _ h => add_le_add_right (lmono h) _

theorem stretch_mono {x y:Nat}(h:x≤y):stretch x≤stretch y:=pow_le_pow_right (by decide) (sqrt_mono (lmono h))
theorem live (y:Nat)(p:0<y):0<ratio y:=mul_pos (Nat.pow_pos p) (two_pow_pos _)
theorem tier_mono {x y:Nat}(h:x≤y):tier x≤tier y:=by
 have l:logK x≤logK y:=lmono h
 dsimp only [tier]
 by_cases e:logK x=logK y
 · rw [e];split<;>split<;>omega
 split<;>split<;>omega
theorem stopped_lower (x:Nat):x≤stopped x:=by
 rw [stopped];split <;> omega
theorem stopped_mono {x y:Nat}(h:x≤y):stopped x≤stopped y:=by
 induction y using Nat.strongRecOn generalizing x with
 | ind y ih=>
   by_cases e:x≤1
   · rw [stopped,ite_eq_left e]
     exact h.via (stopped_lower _)
   have f:¬y≤1:=by omega
   rw [stopped,ite_eq_right e,stopped.eq_1 y,ite_eq_right f]
   exact Nat.add_le_add h (ih y.log2 ((Nat.log2_lt (by omega)).mpr Nat.lt_two_pow_self) (lmono h))
theorem stopped_upper (v:Nat):stopped v≤2*v:=by
 induction v using Nat.strongRecOn with
 | ind v ih=>
   rw [stopped]
   split
   · omega
   have d:v.log2<v:=(Nat.log2_lt (by omega)).mpr Nat.lt_two_pow_self
   have g (w:Nat) : 2*w≤2^w:=by
     induction w with
     | zero=>decide
     | succ w j=>
       cases w with
       | zero=>decide
       | succ w=>rw [Nat.pow_succ];omega
   have:= (g v.log2).via (log2_self_le (by omega))
   have:=ih _ d
   omega
theorem tuned_mono {x y:Nat}(h:x≤y):tuned x≤tuned y:=
 mul_le_mul (mul_le_mul_left _ (Nat.sub_le_sub_right h _)) (stopped_mono h)
theorem extraL (x:Nat):extra x≤stretch x:=pow_le_pow_right (by decide) (Nat.min_le_left ..)
theorem rising {x y:Nat}(h:x≤y):ratio x≤ratio y:=mul_le_mul (pow_le_pow_left h _)
 (pow_le_pow_right (by decide) (Nat.le_min.mpr ⟨((Nat.min_le_left ..).via (sqrt_mono (lmono h))),
    ((Nat.min_le_right ..).via (tuned_mono (tier_mono (ymono h))))⟩))
theorem wmono : ∀ ⦃i j:Nat⦄, i≤j → W i ≤ W j := fun _ _ h => add_le_add_right
  (sqrt_mono (mul_le_mul (add_le_add_right h 1) (rising (ymono h)))) _
theorem smono : ∀ ⦃i j:Nat⦄, i≤j → S i ≤ S j := by
  intro j k h
  have l := lmono h
  have m := lmono (add_le_add_right l 1)
  exact pow_le_pow_right (by decide) (Nat.add_le_add (mul_le_mul_left 8 (add_le_add_right
    (sqrt_mono (Nat.sub_le_sub_right (mul_le_mul l (add_le_add_right m 1)) 1)) 1)) (mul_le_mul_left _ (ymono (ymono h))))

theorem tight (k : Nat) : (k+1)*ratio (Y k) ≤ W k^2 ∧ W k^2 ≤ 4*((k+1)*ratio (Y k)) := by
  let x:=(k+1)*ratio (Y k)
  have px:0<x:=mul_pos (succ_pos _) (live _ (ypos _))
  obtain ⟨l,u⟩:=sqrtBand x
  exact ⟨Nat.le_of_lt l,u.via (show 3*x+1≤4*x by omega)⟩


theorem wsize3 (k:Nat):k≤W k^2 ∧ W k^2≤4*((k+1)*Y k^3):=by
 obtain ⟨p,q⟩:=tight k
 refine ⟨(le_succ _).via ((Nat.le_mul_of_pos_right _ (live _ (ypos _))).via p),q.via ?_⟩
 apply mul_le_mul_left
 apply mul_le_mul_left
 have s:stretch (Y k)≤Y k:=by
   apply le_trans _ (log2_self_le (ne_of_gt (ypos k)))
   apply pow_le_pow_right (by decide)
   have h:=Native2Sqrt.sqrt_le (Nat.log2 (Y k))
   exact (le_mul_self _).via h
 exact mul_le_mul_left _ ((extraL _).via s)
theorem wsize (k:Nat):k≤W k^2 ∧ W k^2≤4*((k+1)*Y k^9):=
 ⟨(wsize3 k).1,(wsize3 k).2.via (mul_le_mul_left _ (mul_le_mul_left _ (pow_le_pow_right (ypos _) (by decide))))⟩
theorem growth : Grows D := by
  intro n
  refine Tail.mono (log_growth (n^2)) ?_
  intro k h
  exact (pow_le_pow_iff_left (by decide : (2:Nat)≠0)).mp (h.via (scale_lower (logK k)))

theorem absorbs (C d : Nat) : Tail fun k=> C*Y k^d ≤ 2^D k := by
  refine Tail.mono (growth.lift (exponential C (2*d))) ?_
  intro k h
  have w : Y k ≤ (D k+1)^2 := (add_le_add_right (scale_lower (logK k)) 1).via (by
    change D k^2 + 1 ≤ _
    rw [pow_two,pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one];omega)
  rw [Nat.pow_mul] at h
  exact (mul_le_mul_left _ (pow_le_pow_left w d)).via h

theorem reserve (p:Nat)(hp:0<p)(C d:Nat):Tail fun k=>C*(logK k+1)^d*2^rank p k ≤ k:=by
  refine ((absorbs C d).and ((rank_eq p hp).and (far 1))).mono ?_
  intro k ⟨h,e,l⟩
  apply (mul_le_mul_right _ h).via
  rw [←Nat.pow_add]
  apply le_trans _ (log2_self_le (ne_of_gt l))
  exact pow_le_pow_right (by decide) (by
    have:=le_mul_of_pos_left (scale (logK k)) hp
    change _≤logK k;unfold D;omega)
theorem yg:Grows Y:=fun n=>(log_growth n).mono fun _ h=>le_succ_of_le h
theorem lg:Grows (fun k=>log2 (Y k)):=yg.next log_growth
theorem dUpper (k:Nat):D k^2 ≤ 5*Y k*Y (Y k):=by
 have h := (scale_square (logK k)).2
 change (scale (logK k))^2≤5*(logK k+1)*(log2 (logK k+1)+1)
 rw [Nat.mul_assoc 4] at h
 rw [Nat.mul_assoc 5,Nat.add_mul (logK k) 1,Nat.one_mul];omega
theorem root_size (a : Nat) : steps a^2 ≤ 2*2^a := by
  rw [steps,←Nat.pow_mul,←Nat.pow_succ']
  exact pow_le_pow_right (by decide) (by omega)


theorem shrink {m s u:Nat}(h:m+2*s*u<u*u):m.sqrt+1+s≤u:=by
  have a:m.sqrt<u:=sqrt_hi (by rw [pow_two];omega)
  apply Nat.le_of_not_lt
  intro c
  have j:u≤m.sqrt+s:=by omega
  have b:=mul_le_mul_right u j
  have d:=mul_le_mul_left m.sqrt j
  have e:=mul_le_mul_left s (Nat.le_of_lt a)
  rw [Nat.add_mul] at b
  rw [Nat.mul_add,Nat.mul_comm _ s] at d
  rw [Nat.mul_assoc] at h
  have:=Native2Sqrt.sqrt_le m
  omega
theorem gap {j k p : Nat} (h : logK j+p*D k<logK k) :
    D j + p*Y (Y k)/2 ≤ D k := by
  let L := Nat.log2 (Y k)+1
  have main : logK k*L ≤ D k^2 := (scale_square (logK k)).1
  have h₁ := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (show 0<L from succ_pos _)) main
  have hz : logK j*(Nat.log2 (Y j)+1) ≤ logK j*L :=
    mul_le_mul_left _ (add_le_add_right
      (lmono (add_le_add_right (by omega : logK j ≤ logK k) 1)) _)
  rw [Nat.add_mul,Nat.mul_assoc,pow_two] at h₁
  change Nat.sqrt (logK j*(Nat.log2 (Y j)+1)-1)+1+p*L/2≤D k
  apply shrink
  have l:=mul_le_mul_right (D k) (Nat.div_mul_le_self (p*L) 2)
  rw [Nat.mul_comm _ 2,Nat.mul_assoc p,Nat.mul_comm L (D k)] at l
  omega
abbrev degree := rank 16

theorem bridge {k:Nat}(e:degree k+16*D k=logK k)(b:3≤Y (Y k)):
 Y k*W k≤steps (degree k)*S k:=by
 apply (pow_le_pow_iff_left (by decide : (2:Nat)≠0)).mp
 rw [mul_pow,mul_pow]
 have t:Y k≤2^Y (Y k):=Nat.le_of_lt lt_log2_self
 have z:k+1≤2^(logK k+1):=lt_log2_self
 apply (mul_le_mul (pow_le_pow_left t 2) ((wsize3 k).2.via (mul_le_mul_left 4 (mul_le_mul z (pow_le_pow_left t 3))))).via
 rw [show 4=2^2 by rfl,S,steps,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,
    ←Nat.pow_add,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
 exact pow_le_pow_right (by decide) (by omega)

theorem mpos (p k : Nat) : 0 < queries (rank p k) := blocks_pos p 1 k

def depthOf (k:Nat):=D k-1
def trunk (k:Nat):=2*(k/(12*2^(depthOf k+1)))
end
end Pro9.B10.Q64
