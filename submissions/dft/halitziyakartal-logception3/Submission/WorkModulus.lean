prelude
import Submission.EngineCost
open Nat (add_le_add_right le_log2 le_succ le_succ_of_le le_trans log2_self_le lt_of_le_of_lt
  mul_le_mul mul_le_mul_left mul_le_mul_right mul_pos pow_le_pow_left pow_le_pow_right pow_two
  succ_pos two_mul two_pow_pos)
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

abbrev logK (k : Nat) := Nat.log2 k

def Y (k : Nat) := logK k + 1

def steps (a : Nat) := 2^((a+1)/2)

theorem ypos (k : Nat) : 0<Y k := succ_pos _
theorem ymono : ∀ ⦃i j:Nat⦄, i≤j → Y i ≤ Y j := fun _ _ h => add_le_add_right (lmono h) _




theorem yg:Grows Y:=fun n=>(log_growth n).mono fun _ h=>le_succ_of_le h
theorem root_size (a : Nat) : steps a^2 ≤ 2*2^a := by
  rw [steps,←Nat.pow_mul,←Nat.pow_succ']
  exact pow_le_pow_right (by decide) (by omega)

end
end Pro9.B10.Q64
