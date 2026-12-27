prelude
import Submission.CostCalculus
import Submission.WorkModulus
open Nat (div_add_mod le_add_right le_antisymm le_of_dvd le_of_eq le_of_lt le_of_lt_succ
  le_of_not_lt le_of_succ_le le_refl le_succ le_trans lt_of_le_of_lt lt_of_le_of_ne lt_of_lt_of_le
  lt_of_not_ge lt_succ_self mod_lt mul_le_mul_left mul_pos mul_succ mul_two ne_of_gt ne_of_lt
  not_lt_zero one_pos sub_add_cancel sub_le succ_pos two_mul zero_le)
open OAI.PowerSaving.RAM.SumRing
namespace OAI.PowerSaving.RAM
@[reducible] instance fieldRepeated [F:Venue] : Repeated :=
  ⟨fun x n=>(x:F.K)^n,pow_zero,pow_one,pow_add⟩
end OAI.PowerSaving.RAM

namespace OAI.PowerSaving
open RAM Venue

private theorem plus_cancel [F:Venue] {x y z:F.K} (h:x+y=x+z) : y=z := by
  have e:=congrArg (fun t=> -x+t) h
  simpa only [←add_assoc,neg_add_cancel,add_comm (0:F.K),add_zero] using e
private theorem eq_negative [F:Venue] {x y:F.K} (h:x+y=0) : y= -x :=
  plus_cancel (h.trans (by rw [add_comm,neg_add_cancel]))
private theorem mul_drop [F:Venue] {x y:F.K} (hx:x≠0) (h:x*y=0) : y=0 :=
  cancel hx (h.trans (mul_zero _).symm)
private theorem diff_nz [F:Venue] {x y:F.K} (h:x≠y) : x-y≠0 := fun e=>h (subnull e)
private theorem addNeg [F:Venue] (x:F.K) : x+ -x=0 := by rw [add_comm,neg_add_cancel]
private theorem diff_prod [F:Venue] (B T:F.K) : (B-T)*(B+T)=B*B-T*T := by
  calc
    _ = (-(T*B)+T*B)+(B*B+ -(T*T)) := by
      simp only [sub_eq_add_neg,left_distrib,right_distrib,neg_mul]
      ac0
    _ = _ := by rw [neg_add_cancel,plus_zero,sub_eq_add_neg]
namespace Spectral
variable [F:Venue]
theorem powStride (x:F.K) (m n:Nat) : x^(m*n)=(x^m)^n := by
  induction n with
  | zero => rw [Nat.mul_zero,pow_zero,pow_zero]
  | succ n ih => rw [mul_succ,pow_add,ih,pow_succ]
theorem pow_nz {x:F.K} (hx:x≠0) (n:Nat) : x^n≠0 := by
  induction n with
  | zero=>rw [pow_zero];exact fun e=>zero_ne_one e.symm
  | succ n ih=>rw [pow_succ];exact nonz ih hx
def PrimRoot (z:F.K) (n:Nat) : Prop := ∀ k:Nat,z^k=1 ↔ n∣k
namespace PrimRoot
variable {z:F.K} {n i j:Nat} (h:PrimRoot z n)
include h
theorem pow_eq_one : z^n=1 := (h n).2 (Nat.dvd_refl _)
theorem ne_zero (hn:n≠0) : z≠0 := by
  have t:=h.pow_eq_one
  cases n with
  | zero => contradiction
  | succ n => intro e;rw [pow_succ,e,mul_zero] at t;exact zero_ne_one t
theorem inv : PrimRoot z⁻¹ n := by
  intro k
  rw [invPower,←h,Lean.Grind.Field.inv_eq_iff_eq_iff,inv_one]
theorem pow_inj (hi:i<n) (hj:j<n) (e:z^i=z^j) : i=j := by
  have a {i j:Nat}(hj:j<n)(e:z^i=z^j):j≤i:=by
    have d:n∣n-j+i:=(h _).mp (by rw [pow_add,e,←pow_add,sub_add_cancel (le_of_lt hj),h.pow_eq_one])
    have p:=le_of_dvd (by omega:0<n-j+i) d
    omega
  exact le_antisymm (a hi e.symm) (a hj e)
theorem pow_of_dvd (hi:i≠0) (d:i∣n) : PrimRoot (z^i) (n/i) := by
  intro k;rw [←powStride,h,←Nat.mul_dvd_mul_iff_left (b:=n/i) (Nat.pos_of_ne_zero hi),Nat.mul_div_cancel' d]
omit h in
theorem eq_neg_one_of_two_right {x:F.K} (q:PrimRoot x 2) : x = -1 := by
  have a:=q.pow_eq_one
  rw [pow_two] at a
  have d:x≠1:=fun e=>(by decide:¬2∣1) ((q 1).mp (by rw [pow_one,e]))
  have h:(x-1)*(x+1)=0:=by rw [diff_prod,mul_one,a,diagonal]
  exact eq_negative ((add_comm (1:F.K) x).trans (mul_drop (diff_nz d) h))
end PrimRoot
theorem power_mod {u:F.K} {n:Nat} (hu:u^n=1) (i:Nat) : u^(i%n)=u^i := by
  calc _ = (u^n)^(i/n)*u^(i%n) := by rw [hu,one_pow,one_mul]
       _ = _ := by rw [←powStride,←pow_add,div_add_mod]
def freq (n:Nat) (u:F.K) (x:Line) : Line := fun i=>S (fun j=>u^(i*j)*x j) n
def front (n:Nat) (x:Line) : Fin n→F.K := fun i=>x i.val
theorem freq_congr {n:Nat} {x y:Line} (h:∀i<n,x i=y i) (u:F.K) :
    freq n u x=freq n u y :=
  funext fun i=>S_congr fun j hj=>congrArg (u^(i*j)*·) (h j hj)
theorem off_grid {n i:Nat}{u v:F.K}(hu:PrimRoot u n)(hi:i<n)(e:u^i≠v)(h:v^n=1):
    S (fun j=>(u⁻¹^i*v)^j) n=0:=by
  let w:=u⁻¹^i*v
  have a:w≠1:=by
    intro q
    have d:=pow_nz (hu.ne_zero (Nat.ne_zero_of_lt hi)) i
    rw [show w=u⁻¹^i*v from rfl,invPower] at q
    exact e (by rw [←mul_one (u^i),←q,←mul_assoc,mul_inv_cancel d,one_mul])
  have b:w^n=1:=by
    unfold w;rw [mul_pow,h,mul_one,←powStride,Nat.mul_comm,powStride,hu.inv.pow_eq_one,one_pow]
  have q:=cat (fun j=>w^j) 1 n
  rw [Nat.add_comm 1,next,b,show (1:Nat)=0+1 from rfl,next,start,pow_zero,add_comm 0,add_zero] at q
  simp only [Nat.zero_add,pow_add,pow_one,←S_lmul] at q
  let T := S (fun j=>w^j) n
  have d:T=w*T:=plus_cancel ((add_comm (1:F.K) T).trans q)
  apply mul_drop (diff_nz a)
  rw [sub_eq_add_neg,right_distrib,neg_mul,one_mul,←d,addNeg]
theorem char_orth {n:Nat} {u:F.K} (hu:PrimRoot u n) {i k:Nat} (hi:i<n) (hk:k<n) :
    S (fun j=>(u⁻¹^i*u^k)^j) n=if k=i then Nat.cast n else 0 := by
  have h:=pow_nz (hu.ne_zero (Nat.ne_zero_of_lt hi)) i
  split
  next e =>
    subst k
    rw [invPower,inv_mul_cancel h]
    simpa only [one_pow,natCast_one,Bill.constant,Nat.mul_one] using
      (Pro8.Hinge.liftS (fun _=>1) n).symm
  next e =>
    apply off_grid hu hi (fun a=>e (hu.pow_inj hk hi a.symm))
    rw [←powStride,Nat.mul_comm,powStride,hu.pow_eq_one,one_pow]
theorem freq_inv [Venue.Char0] {n:Nat} {u:F.K} (hu:PrimRoot u n) (x:Line)
    (i:Nat) (hi:i<n) : (Nat.cast n:F.K)⁻¹*freq n u⁻¹ (freq n u x) i=x i := by
  have swap : freq n u⁻¹ (freq n u x) i =
      S (fun k=>if k=i then x k*Nat.cast n else 0) n := by
    simp only [freq,S_lmul,S_comm (fun j k=>u⁻¹^(i*j)*(u^(j*k)*x k)) n n]
    refine S_congr fun k hk=>?_
    have t:S (fun j=>u⁻¹^(i*j)*(u^(j*k)*x k)) n =
      x k*S (fun j=>(u⁻¹^i*u^k)^j) n := by
      rw [S_lmul]
      exact S_congr fun j _=>by rw [mul_pow,←powStride,←powStride,Nat.mul_comm k j]; ac0
    rw [t,char_orth hu hi hk]; split; rfl; rw [mul_zero]
  rw [swap,S_delta,ite_eq_left hi,mul_comm (x i),←mul_assoc,
    inv_mul_cancel (cast_nz.mpr (Nat.ne_zero_of_lt hi)),one_mul]
end Spectral

noncomputable section
namespace AxisTensor
structure Port (n m : Nat) (q : Nat → Nat) : Prop where
  bd : ∀ j<n, q j<m
  inj : ∀ i<n, ∀ j<n, q i=q j → i=j

namespace Port
variable {n m:Nat} {q:Nat→Nat}
theorem read {α:Type} (h:Port n m q) (z:α) (f:Nat→α) {j:Nat} (hj:j<n) :
    (Tape.sow m n z (fun i=>(q i,f i))).look (q j) z=f j :=
  Tape.sow_look_written (h.bd _ hj) hj rfl fun k e g a=>ne_of_gt e (h.inj k g j hj a)

theorem image (h:Port n n q) {i:Nat} (hi:i<n) : ∃ j,j<n ∧ q j=i := by
  induction n generalizing i q with
  | zero=>omega
  | succ n ih=>
    by_cases s:i=q n
    · exact ⟨n,lt_succ_self _,s.symm⟩
    let g x:=if x=n then q n else x
    have b:=h.bd n (lt_succ_self n)
    have d x (a:x<n+1) (c:x≠q n):g x<n:=by unfold g;split <;> omega
    have u x y (e:x≠q n)(f:y≠q n)(w:g x=g y):x=y:=by
      unfold g at w;split at w <;> split at w <;> omega
    have a j (v:j<n):q j≠q n:=fun t=>ne_of_lt v (h.inj _ (Nat.lt_succ_of_lt v) _ (lt_succ_self _) t)
    have p:Port n n (g ∘ q):=
      ⟨fun j v=>d _ (h.bd j (Nat.lt_succ_of_lt v)) (a j v),fun j v k w t=>
        h.inj _ (Nat.lt_succ_of_lt v) _ (Nat.lt_succ_of_lt w) (u _ _ (a j v) (a k w) t)⟩
    obtain ⟨j,v,w⟩:=ih p (d _ hi s)
    exact ⟨j,Nat.lt_succ_of_lt v,u _ _ (a j v) s w⟩
theorem reorder {X:Type}{e:X}{op:X→X→X}[Ranges.Law e op](a:Port n n q)(x:Nat→X):
    Ranges.fold e op (fun i=>x (q i)) n=Ranges.fold e op x n:=by
  let g i j:=if j=q i then x j else e
  refine Eq.trans ?_ ((Ranges.flip (e:=e) (m:=op) g n n).trans (Ranges.congr fun j hj=>?_))
  · exact Ranges.congr fun i hi=>((Ranges.delta x (q i) n).trans (ite_eq_left (a.bd _ hi))).symm
  obtain ⟨i,hi,rfl⟩:=a.image hj
  exact (Ranges.pick (f:=fun k=>g k (q i)) hi fun _ b d=>ite_eq_right
    (fun w=>d (a.inj _ b _ hi w.symm))).trans (ite_eq_left rfl)
theorem sum [F:Venue] (h:Port n n q) (f:Line) : S (fun i=>f (q i)) n=S f n := h.reorder f
end Port
end AxisTensor
end

namespace Spectral
theorem pad_cut {n N:Nat} (h:2*n-1≤N) : n≤N ∧ ∀ i j:Nat,j<n→¬i+N-j<n := by
  rw [two_mul] at h
  exact ⟨by omega,fun _ _ _=>by omega⟩
variable [F:Venue]
def predAt (n i j:Nat) := if j≤i then i-j else i+n-j
def cyclic (n:Nat) (h x:Line) : Line := fun i=>S (fun j=>h (predAt n i j)*x j) n
theorem cyc_reindex (n j:Nat) (hj:j<n) (f:Line) :
    S (fun i=>f (predAt n i j)) n=S f n := by
  have g (i:Nat) (hi:i<n) : predAt n i j<n ∧ (predAt n i j+j)%n=i := by
    unfold predAt
    split
    · have t : i-j+j=i := by omega
      rw [t,Nat.mod_eq_of_lt hi]; omega
    · have t : i+n-j+j=i+n := by omega
      rw [t,Nat.add_mod_right,Nat.mod_eq_of_lt hi]; omega
  exact AxisTensor.Port.sum (q:=fun i=>predAt n i j)
    ⟨fun i h=>(g i h).1,fun i hi k hk e=>by rw [←(g i hi).2,e,(g k hk).2]⟩ f
theorem pow_predAt {n:Nat} {u:F.K} (hu:u^n=1) (k i j:Nat) (hj:j<n) :
    u^(k*i)=u^(k*predAt n i j)*u^(k*j) := by
  rw [←pow_add,←Nat.mul_add]
  unfold predAt
  split
  · rw [sub_add_cancel ‹_›]
  rw [show i+n-j+j=i+n by omega,Nat.mul_add,pow_add,Nat.mul_comm k n,powStride u n,hu,one_pow,mul_one]
theorem freq_cyclic {n:Nat} {u:F.K} (hu:u^n=1) (h x:Line) (k:Nat) :
    freq n u (cyclic n h x) k=freq n u h k*freq n u x k := by
  simp only [freq,cyclic,S_lmul]
  rw [S_comm]
  refine S_congr fun j hj=>?_
  rw [S_mul,←cyc_reindex n j hj (fun m=>u^(k*m)*h m*(u^(k*j)*x j))]
  exact S_congr fun i _=>by rw [pow_predAt hu k i j hj,mul_assoc,mul_assoc, mul_left_comm (u^(k*j))]
theorem cyc_formula [Venue.Char0] {u:F.K} {n:Nat} (hu:PrimRoot u n) (x h:Line) {i} (hi:i<n) :
    (Nat.cast n:F.K)⁻¹*freq n u⁻¹ (fun j=>freq n u h j*freq n u x j) i=cyclic n h x i := by
  rw [show (fun j=>freq n u h j*freq n u x j)=freq n u (cyclic n h x) from
    funext fun j=>(freq_cyclic hu.pow_eq_one h x j).symm,freq_inv hu _ i hi]
theorem sum_range_pairs (f:Line) (n:Nat) :
    S f (n+n)=S (fun j=>f (2*j)+f (2*j+1)) n := by
  rw [←mul_two,blocks]
  refine S_congr fun j _=>?_
  rw [next _ 1,next _ 0,start,Nat.mul_comm j,Nat.add_zero,add_comm 0,add_zero]
theorem freq_eo (n:Nat) (u:F.K) (i:Nat) (x:Line) :
    freq (n+n) u x i=freq n (u^2) (fun j=>x (2*j)) i+u^i*freq n (u^2) (fun j=>x (2*j+1)) i := by
  unfold freq
  rw [sum_range_pairs,S_lmul,←S_add]
  exact S_congr fun j _=>by
    rw [Nat.mul_add,Nat.mul_one,pow_add,←powStride,Nat.mul_left_comm i 2,
      mul_comm _ (u^i),mul_assoc (u^i)]
theorem even_prim {n:Nat} {u:F.K} (hu:PrimRoot u (n+n)) : PrimRoot (u^2) n := by
  have q:=hu.pow_of_dvd (i:=2) (by decide) ⟨n,(two_mul n).symm⟩
  rw [←two_mul,Nat.mul_div_cancel_left n (by decide)] at q;exact q
theorem freq_period {n:Nat} {v:F.K} (hv:v^n=1) (y:Line) (i:Nat) :
    freq n v y (n+i)=freq n v y i :=
  S_congr fun j _=>by rw [Nat.add_mul,pow_add,powStride,hv,one_pow,one_mul]
theorem freq_eo' {n:Nat} {u:F.K} (hn:0<n) (hu:PrimRoot u (n+n)) (i:Nat) (x:Line) :
    freq (n+n) u x (n+i)=freq n (u^2) (fun j=>x (2*j)) i-u^i*freq n (u^2) (fun j=>x (2*j+1)) i := by
  have q:=hu.pow_of_dvd (ne_of_gt hn) ⟨2,(mul_two n).symm⟩
  rw [←two_mul,Nat.mul_div_cancel 2 hn] at q
  have h2:=(even_prim hu).pow_eq_one
  rw [freq_eo,freq_period h2,freq_period h2,pow_add,q.eq_neg_one_of_two_right,
    neg_mul,one_mul,neg_mul,sub_eq_add_neg]
theorem range_pad (n N:Nat) (h:n≤N) (x:Line) :
    S (fun i=>if i<n then x i else 0) N=S x n := by
  exact S_prefix x h
def chirp (z:F.K) : Line := fun i=>z^(i*i)
def chirpSeed (n:Nat) (z:F.K) (x:Line) : Line := fun i=>if i<n then chirp z i*x i else 0
def chirpDist (n N i:Nat) := if i<n then i else N-i
def chirpFilter (n N:Nat) (z:F.K) : Line := fun i=>(chirp z (chirpDist n N i))⁻¹
theorem chirp_pair {z:F.K} (hz:z≠0) {n N i j:Nat} (hN:2*n≤N) (hi:i<n) (hj:j<n) :
    chirp z i*chirpFilter n N z (predAt N i j)*chirp z j=(z^2)^(i*j) := by
  let d:=chirpDist n N (predAt N i j)
  have t:i*i+j*j=d*d+2*(i*j) := by
    have s (a b:Nat) : (a+b)*(a+b)+a*a=b*b+2*((a+b)*a) := by
      rw [two_mul,Nat.mul_add,Nat.add_mul,Nat.add_mul]; ac0
    have e:j+d=i ∨ i+d=j := by
      unfold d chirpDist predAt
      split <;> split <;> omega
    rcases e with e|e
    · rw [←e]; exact s _ _
    rw [←e,Nat.add_comm (i*i),Nat.mul_comm i (i+d)]; exact s _ _
  change z^(i*i)*(z^(d*d))⁻¹*z^(j*j)=_
  rw [mul_comm (z^(i*i)),mul_assoc,←pow_add,t,pow_add,powStride z 2,
      ←mul_assoc,inv_mul_cancel (pow_nz hz _),one_mul]
theorem chirp_cyclic (z:F.K) (h:z≠0) (x:Line) {n N:Nat} (hn:2*n≤N) (i:Nat) (hi:i<n) :
    chirp z i*cyclic N (chirpFilter n N z) (chirpSeed n z x) i=freq n (z^2) x i := by
  unfold cyclic freq
  rw [S_lmul,←range_pad n N (le_trans (Nat.le_mul_of_pos_left n (by decide)) hn) (fun j=>(z^2)^(i*j)*x j)]
  refine S_congr fun j _=>?_
  unfold chirpSeed
  split
  next hj=>rw [←chirp_pair h hn hi hj,mul_assoc,mul_assoc]
  next=>rw [mul_zero,mul_zero]
def pointC (n:Nat) (u:F.K) (h x:Line) : Line := fun i=>freq n u h i*freq n u x i
def fetchC (n:Nat) (u:F.K) (h x:Line) : Line := freq n u⁻¹ (pointC n u h x)

end Spectral

open Spectral
namespace AxisTensor
structure CoprimeAxes (r : Axes) (l : Nat) : Prop where
  good : Splits r l
  apart : ∀ i<l, (r i).R118Apart (extent r i)

theorem CoprimeAxes.cut {r : Axes} {l : Nat} (h : CoprimeAxes r l) {i : Nat} (hi : i ≤ l) :
    CoprimeAxes r i := ⟨h.good.cut hi, fun j hj => h.apart j (lt_of_lt_of_le hj hi)⟩

def crtJoin (p r a b : Nat) := (a*r+b*p)%(p*r)

def crtIndex (r : Axes) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | l+1 => fun i =>
    crtJoin (extent r l) (r l) (crtIndex r l (i/r l)) (i%r l)

theorem split_axis {r : Axes} {l : Nat} (h : CoprimeAxes r l) :
    ∀ i < l, r i ∣ extent r l ∧ (r i).R118Apart (extent r l / r i) := by
  induction l with
  | zero=>intro i hi; omega
  | succ l ih=>
    intro i hi
    have c:=h.apart l (lt_succ_self _)
    rcases Nat.lt_or_eq_of_le (le_of_lt_succ hi) with p|rfl
    · obtain ⟨d,g⟩:=ih (h.cut (le_succ l)) i p
      refine ⟨Nat.dvd_mul_right_of_dvd d _,?_⟩
      rw [extent,←Nat.div_mul_right_comm d]
      exact g.mul_right (c.coprime_dvd_right d).symm
    exact ⟨Nat.dvd_mul_left _ _,by
      rw [extent,Nat.mul_div_cancel _ (le_of_succ_le (h.good _ (lt_succ_self _)))]; exact c⟩

theorem crtJoin_inj {p r a b a' b' : Nat} (hc : p.R118Apart r) (ha : a < p) (ha' : a' < p) (hb : b < r)
    (hb' : b' < r) (e : crtJoin p r a b = crtJoin p r a' b') : a = a' ∧ b = b' := by
  have one {p r a b a' b':Nat} (h:p.R118Apart r) (ha:a<p) (ha':a'<p)
      (e:crtJoin p r a b=crtJoin p r a' b') : a=a' := by

    have d {x y:Nat} (e:x%p=y%p):p∣x-y := by
      rw [←div_add_mod x p,←div_add_mod y p,e,Nat.add_sub_add_right,←Nat.mul_sub]
      exact Nat.dvd_mul_right ..
    have t:=congrArg (·%p) e
    simp only [crtJoin,Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right p r),Nat.add_mul_mod_self_right] at t
    have u:=d t
    have v:=d t.symm
    rw [←Nat.sub_mul] at u v
    have lt {i j:Nat} (a:i<p) (w:p∣(i-j)*r) := Nat.le_of_sub_eq_zero (Nat.eq_zero_of_dvd_of_lt (h.dvd_of_dvd_mul_right w) (lt_of_le_of_lt (sub_le ..) a))
    exact le_antisymm (lt ha u) (lt ha' v)
  exact ⟨one hc ha ha' e,one hc.symm hb hb' (by
    unfold crtJoin at *
    rw [Nat.mul_comm r p,Nat.add_comm (b*p),Nat.add_comm (b'*p),e])⟩

theorem crtIndex_reloc {r : Axes} {l : Nat} (h : CoprimeAxes r l) :
    Port (extent r l) (extent r l) (crtIndex r l) := by
  induction l with
  | zero=>exact ⟨fun _ _=>one_pos,fun _ a _ b _=>by change _<1 at a b; omega⟩
  | succ l ih=>
    let g:=h.good
    have C:=h.cut (le_succ l)
    have R:=ih C
    have pos:=mul_pos C.good.extent_pos (le_of_succ_le (g l (lt_succ_self _)))
    refine ⟨fun _ _=>mod_lt _ pos,fun i hi j hj e=>?_⟩
    have x:=g.div_lt hi
    have y:=g.div_lt hj
    obtain ⟨a,b⟩:=crtJoin_inj (h.apart l (lt_succ_self _)).symm
      (R.bd _ x) (R.bd _ y) (g.mod_lt i) (g.mod_lt j) e
    exact (div_add_mod i (r l)).symm.trans (by rw [R.inj _ x _ y a,b,div_add_mod])

variable [F:Venue]
def axisRoot (Z : F.K) (N q : Nat) := Z^((N/q)*(N/q))

def powMat (Z : F.K) : IdxMat := fun i j => Z^(i*j)

theorem prim_pow_coprime {ζ : F.K} {k m : Nat} (h : PrimRoot ζ k) (hc : m.R118Apart k) :
    PrimRoot (ζ^m) k := by

  intro j
  rw [←powStride,h,Nat.mul_comm]
  exact ⟨hc.symm.dvd_of_dvd_mul_right,fun d=>Nat.dvd_mul_right_of_dvd d _⟩
theorem axisRoot_primitive {Z : F.K} {r : Axes} {l : Nat} (h : CoprimeAxes r l)
    (hh : Spectral.PrimRoot Z (extent r l)) :
    ∀ i<l, Spectral.PrimRoot (axisRoot Z (extent r l) (r i)) (r i) := fun i hi => by
  obtain ⟨d, c⟩ := split_axis h i hi
  have hE := h.good.extent_pos
  have hri : 0 < r i := le_of_succ_le (h.good i hi)
  have hp : 0 < extent r l / r i := Nat.div_pos (le_of_dvd hE d) hri
  have h1 := hh.pow_of_dvd (ne_of_gt hp) (Nat.div_dvd_of_dvd d)
  rw [Nat.div_div_self d (ne_of_gt hE)] at h1
  unfold axisRoot; rw [powStride]
  exact prim_pow_coprime h1 c.symm

theorem pow_eq_of_mod {z : F.K} {N a b : Nat} (hz : z^N = 1) (h : a % N = b % N) : z^a = z^b := by
  rw [← power_mod hz a, h, power_mod hz]

theorem axisKron_powMat {r : Axes} {E : Nat} {z : F.K} (hz : z^E = 1) : ∀ l Q, E = Q * extent r l →
    (∀ j < l, 0 < r j) → ∀ i k, axisKron r (fun j => powMat (axisRoot z E (r j))) l i k =
      z^(Q*Q*(crtIndex r l i * crtIndex r l k)) := by
  intro l Q hE hp i k
  induction l generalizing Q i k with
  | zero=>simp [axisKron,crtIndex,pow_zero]
  | succ l ih=>
    simp only [axisKron,crtIndex]
    have e:E=Q * extent r l * r l:=by simpa only [extent,←Nat.mul_assoc] using hE
    rw [ih (Q*r l) (by rw [e];ac0) (fun j hj=>hp j (by omega))]
    simp only [powMat,axisRoot,crtJoin,show E/r l=Q*extent r l by
      rw [e,Nat.mul_div_cancel _ (hp l (Nat.lt_succ_self l))],←powStride,←pow_add]
    generalize crtIndex r l (i/r l)=a, crtIndex r l (k/r l)=b
    generalize i%r l=c, k%r l=f
    generalize extent r l=P at e ⊢
    generalize r l=R at e ⊢
    have h:(z^(Q*Q))^(P*R)=1:=by rw [←powStride,show Q*Q*(P*R)=E*Q by rw [e];ac0,powStride,hz,one_pow]
    have g (x y:Nat):z^(Q*Q*(x%(P*R)*(y%(P*R))))=z^(Q*Q*(x*y)):=by
      simp only [powStride z (Q*Q)]
      exact pow_eq_of_mod h (Nat.mul_mod ..).symm
    rw [g,show Q*Q*((a*R+c*P)*(b*R+f*P))=Q*R*(Q*R)*(a*b)+Q*P*(Q*P)*(c*f)+E*(Q*(a*f+b*c)) by
      rw [e]; simp only [Nat.add_mul,Nat.mul_add]; ac0,pow_add z _ (E*_),powStride z E,hz,one_pow,mul_one]
theorem crt_freq {r : Axes} {l : Nat} {z : F.K} (h : CoprimeAxes r l)
    (hh : Spectral.PrimRoot z (extent r l)) (x : Line) (i : Nat) (_hi : i<extent r l) :
    idxApply (extent r l) (axisKron r (fun i => powMat (axisRoot z (extent r l) (r i))) l)
      (fun j => x (crtIndex r l j)) i =
    freq (extent r l) z x (crtIndex r l i) := by
  simp only [idxApply, axisKron_powMat hh.pow_eq_one l 1 (Nat.one_mul _).symm fun j hj => le_of_succ_le (h.good j hj), Nat.one_mul]
  exact (crtIndex_reloc h).sum (fun m => z^(crtIndex r l i * m) * x m)

end AxisTensor
variable [F:Venue]

namespace ReelKit
theorem freq_inverse_flip {n:Nat} {w:F.K} (hw:PrimRoot w n) (x:Line)
    (k:Nat) (hk:k<n) : freq n w⁻¹ x (negFiberIndex n k)=freq n w x k := by
  unfold freq
  refine S_congr fun j _=>congrArg (·*x j) ?_
  by_cases h:k=0
  · simp [negFiberIndex,h,pow_zero]
  rw [negFiberIndex,ite_eq_right h,invPower]
  symm
  apply Lean.Grind.Field.eq_inv_of_mul_eq_one
  rw [mul_comm,←pow_add,←Nat.add_mul,sub_add_cancel (le_of_lt hk),powStride,hw.pow_eq_one,one_pow]
theorem freq_add' (n:Nat) (u:F.K) (a b:Line) (i:Nat) :
    freq n u (fun m=>a m+b m) i=freq n u a i+freq n u b i := by
  simp only [freq,left_distrib,S_add]
theorem freq_const_mul (n:Nat) (w c:F.K) (x:Line) (i:Nat) :
    freq n w (fun j=>c*x j) i=c*freq n w x i := by
  rw [freq,freq,S_lmul]
  exact S_congr fun _ _=>mul_left_comm ..
end ReelKit
namespace AxisTensor
structure BatchAxisData (s n d:Nat) (r z:F.K) : Prop where
  size : n≤s
  lower : 2*n≤2^d
  upper : 2^d≤4*s
  root : PrimRoot r (2^d)
  chirp_ne : z≠0
  chirp_root : PrimRoot (z^2) n
end AxisTensor

section
class Quarter where
  I : F.K
  sq : I*I= -1
open Quarter
variable [Quarter]
instance phaseButterfly : ReelKit.Butterfly := ⟨fun _=>one_mul _⟩
end

section
class PhaseLaw [Quarter] where
  knot : Nat→F.K
  knot_primitive : ∀n,0<n→Spectral.PrimRoot (knot n) n
  knot_four : knot 4=Quarter.I
  knot_factor : ∀{n m:Nat},0<n→m∣n→(knot n)^(n/m)=knot m
export PhaseLaw (knot knot_primitive knot_four knot_factor)
namespace Spectral
variable [Quarter] [PhaseLaw]
def signedRoot (r:Bool) (n:Nat) : F.K := bif r then (knot n)⁻¹ else knot n
theorem primitive_pr (n:Nat) (hn:0<n) (r:Bool) : PrimRoot (signedRoot r n) n := by
  cases r
  · exact knot_primitive n hn
  · exact (knot_primitive n hn).inv
theorem signedRoot_sq (n:Nat) (hn:0<n) (r:Bool) : signedRoot r (2*n)^2=signedRoot r n := by
  have e : knot (2*n)^2=knot n := by
    simpa [Nat.mul_div_cancel _ hn] using knot_factor (n:=2*n) (m:=n) (mul_pos (by decide) hn) (Nat.dvd_mul_left n 2)
  cases r
  · exact e
  · exact (invPower _ _).trans (congrArg _ e)
theorem bluestein_freq [Venue.Char0] (n N:Nat) (hn:0<n) (hh:2*n≤N) (ret:Bool) (x:Line)
    (i:Nat) (hi:i<n) :
    let z:=signedRoot ret (2*n)
    chirp z i*((Nat.cast N:F.K)⁻¹*fetchC N (signedRoot false N) (chirpFilter n N z) (chirpSeed n z x) i)
      =freq n (signedRoot ret n) x i := by
  dsimp only
  have h2:=mul_pos (show 0<2 by decide) hn
  have hz:=(primitive_pr (2*n) h2 ret).ne_zero (ne_of_gt h2)
  have conv:=cyc_formula (primitive_pr N (lt_of_lt_of_le h2 hh) false) (chirpSeed n (signedRoot ret (2*n)) x)
    (chirpFilter n N (signedRoot ret (2*n))) (i:=i) (lt_of_lt_of_le hi (le_trans (Nat.le_mul_of_pos_left _ (by decide)) hh))
  rw [←signedRoot_sq n hn ret,←chirp_cyclic _ hz x hh i hi,←conv]
  rfl
end Spectral
end

namespace ReelKit
open Quarter Reel Stroke
variable [Quarter]
private theorem shear_calc [Venue.Char0] (z a x y t:F.K) :
    let b:=I*t+z;let d:=b*t;let g:=b+I*t
    let u:=g*x+2*d*y
    let v:=g*x-2*d*y
    let r:=(b+t)*u+(b-t)*v
    let s:=(b+t)*u-(b-t)*v
    d*g≠0 → d*((b+t)*(b-t))≠0 →
      (a*(2*2*(d*g))⁻¹*(t*r+b*s),
       -(a*(2*2*(d*((b+t)*(b-t))))⁻¹)*(t*r-b*s))=(a*(x+z*y),a*y) := by
  intro b d g u v r s p q
  have cut (c x:F.K) (h:c≠0):a*c⁻¹*(c*x)=a*x:=by rw [←mul_assoc,mul_assoc a,inv_mul_cancel h,mul_one]
  have mix (c e p q:F.K):(c+e)*(p+q)+(c-e)*(p-q)=2*(c*p+e*q):=by
    have lin (a b:F.K):a*(p+q)+b*(p-q)=(a+b)*p+(a-b)*q:=by
      simp only [sub_eq_add_neg,left_distrib,right_distrib,mul_neg,neg_mul]
      ac0
    rw [lin,sub_eq_add_neg c e,rotate,addNeg,add_zero,spread,diagonal,plus_zero,
      sub_eq_add_neg e (-e),opp,←twomul,←twomul,left_distrib,mul_assoc,mul_assoc]
  have r0:r=2*(b*(g*x)+t*(2*d*y)):=mix ..
  have s0:s=2*(t*(g*x)+b*(2*d*y)):=by
    rw [←mix,add_comm t b,←oppminus b t,neg_mul,←sub_eq_add_neg]
  have hi:(I*t)*(I*t)= -(t*t):=by
    rw [mul_assoc,mul_left_comm t I,←mul_assoc,Quarter.sq,neg_mul,one_mul]
  have hbg:b*b+t*t=z*g:=by
    have e:b-I*t=z:=(apart (add_comm z (I*t))).symm
    rw [←e,show g=b+I*t from rfl,diff_prod,hi,sub_eq_add_neg,opp]
  have s1:t*r+b*s=2*2*(d*g)*(x+z*y):=by
    rw [r0,s0,mul_left_comm t 2,mul_left_comm b 2,←left_distrib 2,
      left_distrib t,left_distrib b,rotate,mul_left_comm t b,←twomul,
      ←mul_assoc t t,←mul_assoc b b,←right_distrib,add_comm (t*t),hbg]
    dsimp only [d]
    simp only [left_distrib]
    ac0
  have s2:t*r-b*s= -(2*2*(d*((b+t)*(b-t)))*y):=by
    rw [r0,s0,mul_comm (b+t) (b-t),diff_prod]
    rw [mul_left_comm t 2,mul_left_comm b 2,←mminus 2,left_distrib t,left_distrib b,
      spread,mul_left_comm t b,diagonal,plus_zero,←mul_assoc t t,←mul_assoc b b,
      ←mul_comm (2*d*y) (t*t),←mul_comm (2*d*y) (b*b),←mminus,←oppminus,mul_neg,mul_neg]
    congr 1 <;> ac0
  have nz:=nonz two_ne_zero two_ne_zero
  rw [s1,s2,neg_mul,mul_neg,opp,cut _ _ (nonz nz p),cut _ _ (nonz nz q)]
namespace FourierReel

def wing (p w : Nat) (u : F.K) :=
  gate p p false true (fun _=>(1:F.K)) (fun i=>(u^w)^(i/w))
def ink (d:Nat) (u:F.K):=gloss d (fun _ _=>1) (fun w i=>(u^w)^(i/w))
def fft (d:Nat) (u:F.K) (x:Line):=reach (sweep d) (ink d u) x d
omit [Quarter] in
theorem rows {d : Nat} {u : F.K} (x : Line) {s w k b : Nat} (hs : s≤d)
    (e : w=2^(d-s)) (hu : PrimRoot (u^w) (2^s)) (hk : k<2^s) (hb : b<w) :
    reach (sweep d) (ink d u) x s (k*w+b) =
      freq (2^s) (u^w) (fun j=>x (j*w+b)) k := by
  induction s generalizing w k b with
  | zero =>
    obtain rfl:=Nat.lt_one_iff.mp hk
    simp [reach,freq,next,start,pow_zero,one_mul,add_comm (0:F.K),add_zero]
  | succ s ih =>
    let p:=2^(d-1)
    have ep:p=2^s*w:=by unfold p; rw [e,←Nat.pow_add]; congr 1; omega
    have ws:w+w=2^(d-s):=by rw [←mul_two,e,←Nat.pow_succ]; congr 1; omega
    rw [Nat.pow_succ,mul_two] at hu hk ⊢
    let Y j := reach (sweep d) (ink d u) x s (if j<p+p then route p w j else j)
    rw [show reach (sweep d) (ink d u) x (s+1)=(wing p w u) Y by subst w; rfl]
    have pair (l:Nat) (h:l<2^s) :
        (wing p w u) Y (l*w+b)=freq (2^s+2^s) (u^w) (fun j=>x (j*w+b)) l ∧
        (wing p w u) Y (p+(l*w+b))=freq (2^s+2^s) (u^w) (fun j=>x (j*w+b)) (2^s+l) := by
      have t:l*w+b<p:=ep.symm ▸ DigitArith.lt_join h hb
      have g (j:Nat) (hj:j<w+w) := ih (le_of_succ_le hs) ws
        (by rw [pow_add,←pow_two]; exact even_prim hu) h hj
      have e : Y (l*w+b)=freq (2^s) ((u^w)^2) (fun j=>x (2*j*w+b)) l := by
        simpa only [Y,route,ite_eq_left (by omega:l*w+b<p+p),ite_eq_left t,
          DigitArith.div_join hb,DigitArith.mod_join hb,Nat.add_zero,pow_add,pow_two,
          Nat.mul_add,two_mul,Nat.add_mul] using g b (by omega)
      have o : Y (p+(l*w+b))=freq (2^s) ((u^w)^2) (fun j=>x ((2*j+1)*w+b)) l := by
        simpa only [Y,route,ite_eq_left (by omega:p+(l*w+b)<p+p),
          ite_eq_right (by omega:¬p+(l*w+b)<p),Nat.add_sub_cancel_left,
          DigitArith.div_join hb,DigitArith.mod_join hb,Nat.add_assoc,Nat.add_comm b w,
          pow_add,pow_two,Nat.mul_add,two_mul,Nat.add_mul,Nat.one_mul] using g (w+b) (by omega)
      have q:=gate_read (le_refl p) false true (fun _=>(1:F.K)) (fun i=>(u^w)^(i/w)) Y t
      simp [rail,mix,t,DigitArith.div_join hb,one_mul] at q
      unfold wing
      rw [q.1,q.2,freq_eo' (Nat.two_pow_pos _) hu,freq_eo,e,o]
      exact ⟨rfl,rfl⟩
    by_cases c:k<2^s
    · exact (pair k c).1
    obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le (le_of_not_lt c)
    rw [Nat.add_mul,←ep,Nat.add_assoc]
    exact (pair l (by omega)).2
omit [Quarter] in
theorem fft_correct {d : Nat} {u : F.K} (hu : PrimRoot u (2^d)) (x : Line) {i : Nat} (hi : i < 2^d) :
    fft d u x i = freq (2^d) u x i := by
  simpa [fft,pow_one] using rows (d:=d) (u:=u) x (le_refl _) (w:=1) (by simp) (by simpa [pow_one]) hi one_pos
end FourierReel

class Dual where
  bar : F.K→F.K
  norm : ∀{n:Nat} {u:F.K},0<n→u^n=1→bar u=u⁻¹
  sound : ∀ z:F.K,let t:=1+z*bar z; let b:=I*t+z; let x:=b*t
    x*(b+I*t)≠0 ∧ x*((b+t)*(b-t))≠0
variable [Dual]
def shearT (z:F.K) := 1+z*Dual.bar z
def shearB (z:F.K) := I*shearT z+z
theorem shear_factors_ne (z:F.K) :
    let b:=shearB z;let t:=shearT z;let x:=b*t
    x*(b+I*t)≠0 ∧ x*((b+t)*(b-t))≠0 := Dual.sound z
def side (o:Bool) (x:F.K):=if o then -x else x
omit [Quarter] [Dual] in
private theorem face (o:Bool) (x y:F.K):
    mix o true (side o x) y=x+y ∧ mix (!o) true y (side o x)=side o (x-y) ∧
    side o (x*side o y)=x*y ∧ side o x*y=side o (x*y) := by
  cases o <;>simp [side,mix,sub_eq_add_neg,neg_plus,opp,neg_mul,mul_neg,add_comm]
def addScaledReel (m n:Nat) (o:Bool) (f:Line) (a:Line):Line→Line:=
  let b i:=shearB (f i)
  let t i:=shearT (f i)
  let x i:=b i*t i
  let g i:=b i+I*t i
  let p j y:=(gate m n o true (fun i=>side o (j i)) y)
  (gate m n o false (fun i=>a i*(2*2*(x i*g i))⁻¹)
      (fun i=>side o (-(a i*(2*2*(x i*((b i+t i)*(b i-t i))))⁻¹)))) ∘
    p t (fun i=>side o (b i)) ∘
    p (fun i=>b i+t i) (fun i=>side o (b i-t i)) ∘ p g (fun i=>2*x i)
variable {m n k : Nat}
theorem gain_read [Venue.Char0] (fit:n≤m) (o:Bool) (f a x:Line) (hk:k<m) :
    let y:=(addScaledReel m n o f a) x
    let u:=rail m o x k
    let v:=rail m (!o) x k
    (rail m o y k=if k<n then a k*(u+f k*v) else u) ∧
    (rail m (!o) y k=if k<n then a k*v else v) := by
  have H (r f g x):=gate_read fit o r f g x hk
  by_cases b:k<n <;> simp only [addScaledReel,Function.comp_apply,(H ..).1,(H ..).2,b,show ∀u v:F.K,mix o false u v=u from fun _ _=>rfl,show ∀u v:F.K,mix (!o) false u v=u from fun _ _=>rfl,↓reduceIte,and_self]
  simp only [face]
  obtain ⟨p,q⟩:=shear_factors_ne (f k)
  exact Prod.mk.inj (shear_calc (f k) (a k) (rail m o x k) (rail m (!o) x k) (shearT (f k)) p q)

end ReelKit

namespace RAM.Bench
def padLine (n:Nat) (x:Line) : Line := fun j=>if j<n then x j else 0
theorem freq_mul (n:Nat) (u c:F.K) (f g:Line) (i:Nat) :
    freq n u (fun j=>c*(f j*g j)) i=c*freq n u (fun j=>g j*f j) i := by
  rw [freq,freq,S_lmul];exact S_congr fun j _=>by rw [mul_left_comm,mul_comm (f j)]
theorem freq_pad_sum [Quarter] [PhaseLaw] [Venue.Char0] {n N:Nat} (hN:2*n-1≤N) (x y:Line)
    (k:Nat) (hk:k<N) :
    freq N (signedRoot true N) (fun j=>(Nat.cast N:F.K)⁻¹*
      (freq N (signedRoot false N) (padLine n x) j*freq N (signedRoot false N) (padLine n y) j)) k=
    S (fun r=>S (fun s=>if r+s=k then x r*y s else 0) n) n := by
  have cut:=pad_cut hN
  refine ((freq_mul ..).trans (cyc_formula (primitive_pr _ (Nat.zero_lt_of_lt hk) false) _ _ hk)).trans ?_
  rw [cyclic,←range_pad n N cut.1]
  refine S_congr fun r _=>?_
  by_cases p:r<n
  · by_cases h:r≤k
    · simp only [p,h,S_antidiag,padLine,predAt,true_and,↓reduceIte]
      split <;> simp [mul_comm,mul_zero]
    simp [p,h,S_antidiag,padLine,predAt,cut.2 k r p,zero_mul]
  simp [padLine,p,mul_zero]
end RAM.Bench

namespace ReelKit
open Dual
variable [Quarter] [Dual]
class Reflect : Prop where
  plus : ∀x y:F.K,bar (x+y)=bar x+bar y
  times : ∀x y:F.K,bar (x*y)=bar x*bar y
namespace Dual
@[simp] theorem bar_one : bar 1=1 := by rw [norm (n:=1) (by decide) (one_pow _),inv_one]
variable [Reflect]
@[simp] theorem bar_mul (x y:F.K) : bar (x*y)=bar x*bar y := Reflect.times _ _
@[simp] theorem bar_add (x y:F.K) : bar (x+y)=bar x+bar y := Reflect.plus _ _
@[simp] theorem bar_zero : bar 0=0 := by
  have h:=bar_add 0 0;rw [add_zero] at h
  exact plus_cancel (h.symm.trans (add_zero _).symm)
@[simp] theorem bar_neg (z:F.K) : bar (-z)= -bar z := by
  have h:=bar_add z (-z);rw [addNeg,bar_zero] at h
  exact eq_negative h.symm
theorem bar_ne {z:F.K} (h:z≠0) : bar z≠0 := by
  intro e;have b:=bar_mul z z⁻¹;rw [mul_inv_cancel h,bar_one,e,zero_mul] at b;exact zero_ne_one b.symm
@[simp] theorem bar_inv (z:F.K) : bar z⁻¹=(bar z)⁻¹ := by
  by_cases h:z=0
  · rw [h,inv_zero,bar_zero,inv_zero]
  apply Lean.Grind.Field.eq_inv_of_mul_eq_one
  rw [←bar_mul,inv_mul_cancel h,bar_one]
@[simp] theorem bar_pow (z:F.K) (n:Nat) : bar (z^n)=bar z^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,bar_one]
  | succ n h => rw [pow_succ,bar_mul,h,pow_succ]
@[simp] theorem bar_cast (n:Nat) : bar (Nat.cast n)=Nat.cast n := by
  induction n with
  | zero => rw [natCast_zero,bar_zero]
  | succ n h => rw [natCast_succ,bar_add,h,bar_one]
end Dual
end ReelKit
namespace RAM.Bench
open Ty Spectral
universe U
variable {ι:Type U} {m:Bool} {b:Bench m ι} {n k:ι→Nat}
theorem square_pow {z : ι→F.K} {u : ι→Nat}
    (g : b.Now (a sc) fun i => tablePow (z i) (k i)) (hk : b.FreeWord n)
    (hn : ∀ i,0<n i ∧ n i≤2^k i) (hz : ∀ i, z i^n i=1) (hu : b.FreeWord u) :
    b.Now sc fun i => chirp (z i) (u i) :=
  (Can.pick (fun i r => z i ^ r) g ((hu.mul hu).residue hk).toMoves fun i =>
    lt_of_lt_of_le (mod_lt _ (hn i).1) (hn i).2).congr fun i => power_mod (hz i) _

end RAM.Bench
open ReelKit
namespace RAM
open Ty AxisTensor PowBlock
universe U V
namespace Bench
variable {cl : Paint} {m : Bool} {ι : Type U} {b : Bench m ι}

abbrev Tables (b : Bench m ι) (W : ι → Nat) (cl : Paint) (N : ι → Nat) (v : ι → Line) : Prop :=
  b.Moves W (a (c cl)) (fun i => Tape.tab (N i) (v i))

def RateTableEngine (b : Bench m ι) (rate : ι → Nat → Nat) : Prop :=
  (∀ i k, 0 < rate i k) ∧ ∀ {κ : Type U} {q : Bench m κ} {f : κ → ι}, q.FreeReads b f →
    ∀ {cl : Paint} {k l n : κ → Nat} {y : κ → Line},
      (∀ i, n i = 2^k i) → (∀ i, k i ≤ l i) → q.FreeWord n → q.FreeWord k →
      ((q.scan n).Now (c cl) fun d=>y d.i d.j) →
      q.Tables (fun i => n i * rate (f i) (l i)) cl n
        (fun i => blockRipple (k i) (y i))

theorem RateTableEngine.transfer {rate : ι → Nat → Nat} {κ : Type U} {q : Bench m κ} {f : κ → ι}
    (engine : b.RateTableEngine rate) (read : q.FreeReads b f) :
    q.RateTableEngine (fun i => rate (f i)) :=
  ⟨fun i => engine.1 (f i), fun access => engine.2 (access.next read)⟩

end Bench
namespace Bench
variable {cl : Paint} {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {rt : ι → Nat → Nat}
variable {l d : ι → Nat} {r : ι → Axes} {x : ι → Line}
abbrev FrameTy (cl:Paint):=p (a (p w w)) (a (a (c cl)))
end Bench
end RAM
end OAI.PowerSaving
namespace OAI.PowerSaving.ReelKit.Dual
open RAM Venue
variable [v:Venue] [Quarter] [Dual] [Reflect]
theorem bar_S (f:Nat→v.K) (n:Nat) : bar (S f n)=S (fun i=>bar (f i)) n := by
  induction n with
  | zero => rw [start,start,bar_zero]
  | succ n ih => rw [next,next,bar_add,ih]
end OAI.PowerSaving.ReelKit.Dual

namespace OAI.PowerSaving.RAM.Bench
open ReelKit ReelKit.Stroke ReelKit.Reel Spectral Ty Quarter Dual Venue
universe U V
variable [v:Venue]
variable {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {q : Bench m κ}
variable {ν : Type U} {c : Bench m ι} {d : Bench m ν} {x y : ι → Nat} {F G : ι → Line}
namespace LineComputes
theorem congr (h : c.LineComputes F) (e : ∀ k i, F k i = G k i) : c.LineComputes G := fun _ _ _ _ hf hj => (h _ _ _ _ hf hj).congr fun _ => e _ _
theorem const {z : ι → v.K} (h : c.Computes sc z) : c.LineComputes fun k _ => z k := fun _ _ _ _ hf _ => pull hf h
theorem nat (n:Nat) : c.LineComputes fun _ _=>(Nat.cast n:v.K) := fun _ _ _ _ _ _=>⟨0, Can.natC n⟩
theorem on (h : c.LineComputes F) {f : ν → ι} (hf : d.PolyReads c f) : d.LineComputes fun k => F (f k) := fun _ _ _ _ hg => h _ _ _ _ (hg.next hf)
theorem one : c.LineComputes fun _ _ => 1 := fun _ _ _ _ _ _ => Can.one
theorem lift (o : v.K → v.K → v.K) (p : ∀ {ν : Type U} {d : Bench m ν} {x y}, d.Computes sc x → d.Computes sc y → d.Computes sc fun k => o (x k) (y k))
    (h : c.LineComputes F) (g : c.LineComputes G) : c.LineComputes fun k i => o (F k i) (G k i) := fun _ _ _ _ hf hj => p (h _ _ _ _ hf hj) (g _ _ _ _ hf hj)
theorem add : c.LineComputes F → c.LineComputes G → c.LineComputes fun k i => F k i + G k i := lift _ Can.add
theorem mul : c.LineComputes F → c.LineComputes G → c.LineComputes fun k i => F k i * G k i := lift _ Can.mul
theorem inv (h : c.LineComputes F) (nz : ∀ k i, F k i ≠ 0) : c.LineComputes fun k i => (F k i)⁻¹ := fun _ _ _ _ hf hj => (h _ _ _ _ hf hj).inv fun _ => nz _ _
end LineComputes
theorem polyTable {D:ι→Nat} {Z:ι→v.K}
    (d:c.PolyWord D) (w:Small c.size fun i=>2^D i) (z:c.Computes sc Z) :
    c.Computes (a sc) fun i=>tablePow (Z i) (D i) :=
  (d.dry.pair z).pipe (PolyCan.of_can (powTable_moves
    (b:=⟨c.size,p Ty.w sc,fun i=>(D i,Z i)⟩) ⟨.first,d.small⟩ w Can.second) w)
variable [Quarter]
abbrev HasIConst (c : Bench m ι) := c.LineComputes fun _ _ => I

def RootData (c:Bench m ι) (D:ι→Nat) (z:ι→v.K):Prop:=
  c.PolyWord D ∧ c.PolyWord (fun i=>2^D i) ∧ (c.LineComputes fun i j=>z i^j) ∧ ∀i,z i≠0
end OAI.PowerSaving.RAM.Bench
namespace OAI.PowerSaving.Modulus
open AxisTensor
def axisBudget (n:Nat) := (2*n).log2+1
theorem logAbove (a:Nat) : a<2^(a.log2+1) := Nat.lt_log2_self
theorem axisBudget_above (n:Nat) : 2*n<2^axisBudget n := logAbove _
theorem axisBudget_pow (n:Nat) (hn:0<n) : 2^axisBudget n≤4*n := by
  unfold axisBudget
  rw [Nat.pow_succ,Nat.mul_comm _ 2,show 4*n=2*(2*n) from Nat.mul_assoc 2 2 n]
  exact mul_le_mul_left _ (Nat.log2_self_le (ne_of_gt (mul_pos (by decide) hn)))
theorem axisBudget_le (n:Nat) (hn:0<n) : axisBudget n≤4*n :=
  le_trans (le_of_lt Nat.lt_two_pow_self) (axisBudget_pow n hn)
structure PrimeList where
  l : Nat
  q : Axes
  vol : Nat

namespace PrimeList

def empty : PrimeList := ⟨0,fun _ => 0,1⟩

def pushQ (x : PrimeList) (p : Nat) : PrimeList :=
  ⟨x.l+1,fun i => if i=x.l then p else x.q i, x.vol*p⟩

structure Square (x : PrimeList) : Prop where
  agrees : x.vol=extent x.q x.l
  isles : CoprimeAxes x.q x.l

variable {x : PrimeList}

theorem extent_congr {r r' : Axes} {l : Nat} (h : ∀ i < l, r i = r' i) : extent r l = extent r' l :=
  le_antisymm (extent_mono_axes _ fun i hi => le_of_eq (h i hi)) (extent_mono_axes _ fun i hi => le_of_eq (h i hi).symm)

theorem Square.pos (h:x.Square) : 0<x.vol := h.agrees.symm ▸ h.isles.good.extent_pos
theorem Square.push (h : x.Square) {p : Nat} (hp : 2 ≤ p) (hc : p.R118Apart x.vol) :
    (x.pushQ p).Square := by
  have e {j:Nat}(h:j≤x.l):extent (x.pushQ p).q j=extent x.q j:=
    extent_congr fun _ ht=>ite_eq_right (ne_of_lt (lt_of_lt_of_le ht h))
  refine ⟨?_,⟨?_,?_⟩⟩
  · change _=extent (x.pushQ p).q x.l*(if x.l=x.l then p else _)
    rw [e (le_refl _),←h.agrees,ite_eq_left rfl]; rfl
  · intro i hi
    change 2≤if i=x.l then p else _
    split
    · exact hp
    exact h.isles.good _ (by change i<x.l+1 at hi; omega)
  · intro i hi
    have hi':i≤x.l:=le_of_lt_succ hi
    rw [e hi']
    change (if i=x.l then p else _).R118Apart _
    split
    · subst i; exact h.agrees ▸ hc
    exact h.isles.apart _ (by omega)

end PrimeList
open PrimeList

def height (n:Nat) := 2*(if axisBudget n<100 then 100 else axisBudget n)
def deck (n:Nat) : Nat→PrimeList
  | 0=>empty
  | i+1=>
    let x:=deck n i
    let p:=i*2+1
    if LargePrime (axisBudget n) p ∧ x.vol*p≤2*n then x.pushQ p else x

structure DeckAt (n j:Nat) (x:PrimeList) : Prop where
  square : x.Square
  odd : x.vol%2=1
  top : x.vol≤2*n
  vars : ∀i<x.l,axisBudget n≤x.q i ∧ x.q i<j*2+1
  more : ∀p,j*2<p→Supply.Bare p→p.R118Apart x.vol
  seen : x.l≤j
  hit : x.vol*(j*2+1)≤2*n→∀i<j,LargePrime (axisBudget n) (i*2+1)→i*2+1∣x.vol

theorem deck_at {n:Nat} (hn:0<n) (j:Nat) : DeckAt n j (deck n j) := by
  induction j with
  | zero =>
    exact ⟨⟨rfl,fun _ h=>absurd h (not_lt_zero _),fun _ h=>absurd h (not_lt_zero _)⟩,
      rfl,mul_pos (by decide) hn,fun _ h=>absurd h (not_lt_zero _),fun q _ _=>q.r118Apart_one_right,
      zero_le _,fun _ _ h=>absurd h (not_lt_zero _)⟩
  | succ j ih =>
    rw [deck]
    generalize deck n j=x at ih
    split <;> rename_i hc
    · obtain ⟨⟨a,d,r⟩,l⟩:=hc
      have t:=le_of_succ_le d
      refine ⟨ih.square.push t (ih.more _ (lt_succ_self _) ⟨t,r⟩),?_,l,?_,?_,
        Nat.succ_le_succ ih.seen,?_⟩
      · change x.vol*(j*2+1)%2=1;rw [Nat.mul_mod,ih.odd];simp [Nat.add_mod]
      · intro i hi
        change axisBudget n≤(if i=x.l then _ else x.q i) ∧ (if i=x.l then _ else x.q i)<_
        split
        · exact ⟨a,by omega⟩
        next e=>
          have u:=ih.vars i (lt_of_le_of_ne (le_of_lt_succ hi) e)
          exact ⟨u.1,by omega⟩
      · intro p hp v
        exact (ih.more p (by omega) v).mul_right (Supply.cop v fun e=>
          Nat.not_le_of_gt (by omega:j*2+1<p) (le_of_dvd (succ_pos _) e))
      · intro _ i h s
        rcases Nat.lt_or_eq_of_le (le_of_lt_succ h) with h|rfl
        · exact Nat.dvd_trans (ih.hit l i h s) (Nat.dvd_mul_right ..)
        exact Nat.dvd_mul_left ..
    refine ⟨ih.square,ih.odd,ih.top,fun i h=>⟨(ih.vars i h).1,by have :=(ih.vars i h).2;omega⟩,
      fun p e=>ih.more p (by omega),Nat.le_succ_of_le ih.seen,?_⟩
    intro e i h s
    have l:=le_trans (mul_le_mul_left _ (show j*2+1≤(j+1)*2+1 by omega)) e
    rcases Nat.lt_or_eq_of_le (le_of_lt_succ h) with h|rfl
    · exact ih.hit l i h s
    exact (hc ⟨s,l⟩).elim

def largeOddPart (n:Nat):=deck n (height n)
def tailPower (n:Nat):=2^(((2*n-1)/(largeOddPart n).vol).log2+1)
def largeModulusAxes (n:Nat):=(largeOddPart n).pushQ (if 0<n then tailPower n else 1)
def largeAxisLogBound (n:Nat):=((axisBudget n+2)^2).log2+13
def batchOrder (n:Nat):=largeAxisLogBound n+2
theorem batchOrder_bound (n:Nat) : 2^batchOrder n≤32768*(axisBudget n+2)^2 := by
  rw [batchOrder,largeAxisLogBound,Nat.add_assoc,Nat.pow_add,Nat.mul_comm]
  exact mul_le_mul_left _ (Nat.log2_self_le (ne_of_gt (Nat.pow_pos (succ_pos _))))

structure AxesSpec (n cap:Nat) (x:PrimeList) : Prop where
  square : x.Square
  lower : 2*n≤x.vol
  upper : x.vol<4*n
  count : x.l≤axisBudget n
  sizes : ∀i<x.l,x.q i≤cap
structure DeckSpec (n:Nat) : Prop extends AxesSpec n (2^largeAxisLogBound n) (largeModulusAxes n) where
  seats : (axisBudget n)^(largeOddPart n).l≤2*n
  broad : ∀i<(largeOddPart n).l,axisBudget n≤(largeModulusAxes n).q i
  last : tailPower n≤2^largeAxisLogBound n
  tight : ∀i<(largeModulusAxes n).l,(largeModulusAxes n).q i≤2*(height n*2+1)

theorem largeAxes_logSpec (n:Nat) (hn:0<n) : DeckSpec n := by
  let x:=largeOddPart n
  let B:=axisBudget n
  let k:=if B<100 then 100 else B
  have spec:DeckAt n (height n) x:=deck_at hn _
  have g:100≤k ∧ B≤k:=by unfold k;split <;>omega
  have stop:2*n<x.vol*(height n*2+1):=by
    apply lt_of_not_ge;intro u
    apply Nat.not_lt_of_ge (le_trans spec.top (le_trans (le_of_lt (axisBudget_above n))
      (Nat.pow_le_pow_right (by decide) g.2)))
    apply Supply.dense g.1 g.2 spec.square.pos
    intro p h s
    have e:p%2≠0:=fun z=>s.2.2 ⟨⟨2,s.2.1⟩,lt_succ_self 1,z⟩
    have t:=spec.hit u (p/2) (show p/2<2*k by omega)
    rw [show p/2*2+1=p by omega] at t
    exact t s
  have cut:2*(height n*2+1)≤2^largeAxisLogBound n:=by
    have e (t:Nat):t+13=t+1+12:=by omega
    rw [largeAxisLogBound,e,Nat.pow_add]
    change 2*(2*k*2+1)≤_
    have h:=logAbove ((axisBudget n+2)^2)
    have v:=Nat.le_mul_self (axisBudget n+2)
    rw [←Nat.pow_two] at v
    unfold k B;split <;>omega
  have lo:x.vol<2*n:=lt_of_le_of_ne spec.top fun e=>by
    have h:=spec.odd;rw [e,Nat.mul_mod_right] at h;exact Nat.noConfusion h
  let r:=(2*n-1)/x.vol
  have z:=mul_pos (by decide:0<2) hn
  have p:r≠0:=ne_of_gt (Nat.div_pos (Nat.le_pred_of_lt lo) spec.square.pos)
  have low {s:Nat}:x.vol*s<2*n ↔ s≤r:=by
    rw [Nat.mul_comm,←Nat.le_sub_one_iff_lt z,←Nat.le_div_iff_mul_le spec.square.pos]
  obtain ⟨a,b⟩:=(Nat.log2_eq_iff p).1 rfl
  have near:=low.2 a
  have done:2*n≤x.vol*tailPower n:=Nat.le_of_not_gt fun h=>Nat.not_le_of_gt b (low.1 h)
  have top:x.vol*tailPower n<4*n:=by
    rw [tailPower,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ 2,show 4*n=2*(2*n) from Nat.mul_assoc 2 2 n]
    exact Nat.mul_lt_mul_of_pos_left near (by decide)
  have last:tailPower n≤2*(height n*2+1):=by
    apply Nat.le_of_mul_le_mul_left _ spec.square.pos
    rw [Nat.mul_left_comm x.vol 2,tailPower,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ 2]
    exact mul_le_mul_left _ (le_of_lt (Nat.lt_trans near stop))
  have odd : Nat.R118Apart 2 x.vol:=by unfold Nat.R118Apart;rw [Nat.gcd_rec,spec.odd];rfl
  have tight (i:Nat)(hi:i<(largeModulusAxes n).l):(largeModulusAxes n).q i≤2*(height n*2+1):=by
    unfold largeModulusAxes at *
    rw [ite_eq_left hn] at *
    change (if i=x.l then _ else x.q i)≤_
    split
    · exact last
    next e=>exact (le_of_lt (spec.vars i (lt_of_le_of_ne (le_of_lt_succ hi) e)).2).via (Nat.le_mul_of_pos_left _ (by decide:0<2))
  refine ⟨?_,?_,?_,last.via cut,tight⟩
  · unfold largeModulusAxes;rw [ite_eq_left hn]
    refine ⟨spec.square.push (Nat.le_pow (succ_pos _)) (odd.pow_left _),done,top,
      Nat.succ_le_succ ((Nat.le_log2 (ne_of_gt z)).2 (le_trans (extent_lower_pow _ _ _ spec.square.isles.good)
        (le_trans (le_of_eq spec.square.agrees.symm) spec.top))),fun i hi=>by simpa only [largeModulusAxes,ite_eq_left hn] using le_trans (tight i hi) cut⟩
  · exact le_trans (extent_lower_pow x.q B _ (fun i h=>(spec.vars i h).1))
      (le_trans (le_of_eq spec.square.agrees.symm) spec.top)
  · intro i hi
    simpa only [largeModulusAxes,PrimeList.pushQ,ite_eq_right (ne_of_lt hi)] using (spec.vars i hi).1

def IsBatchLargeLen (n : Nat) : Prop := 2^batchOrder n≤n
theorem wideAt {n:Nat}(e:IsBatchLargeLen n):16≤axisBudget n:=by
  have t:2^15≤n:=Nat.le_trans (Nat.pow_le_pow_right (by decide) (show 15≤batchOrder n by
    unfold batchOrder largeAxisLogBound;omega)) e
  exact Nat.le_trans ((Nat.le_log2 (by omega:2*n≠0)).mpr (by omega)) (Nat.le_succ _)
def reduced (s:Nat):=(s-27)/2+11
private theorem debt {j k:Nat} (h:j<11 ∨ 2*j<8+(k+1)):
    j+1≤reduced (k+13+2):=by unfold reduced;omega
theorem roomAt {n j:Nat} (q:0<j)(h:j≤2*(height n*2+1)):
    axisBudget j≤reduced (batchOrder n):=by
  unfold height at h
  unfold batchOrder largeAxisLogBound
  generalize axisBudget n=k at *
  refine debt ?_
  have p:2*j≠0:=by omega
  by_cases c:2*j<2^11
  · exact .inl ((Nat.log2_lt p).2 c)
  have v:=Nat.log2_self_le p
  have l:2*j≤16*(k+2):=by split at h <;> omega
  have u:=Nat.pow_le_pow_left l 2
  rw [Nat.mul_pow 16] at u
  have z:=Nat.pow_le_pow_left v 2
  have w:=logAbove ((k+2)^2)
  rw [←Nat.pow_mul] at z
  have E:(2^((2*j).log2*2))<2^(8+(((k+2)^2).log2+1)):=by
    rw [Nat.pow_add];exact Nat.lt_of_le_of_lt (Nat.le_trans z u) (by omega)
  have:=(Nat.pow_lt_pow_iff_right (by decide:1<2)).mp E
  exact .inr (by omega)
instance (n : Nat) : Decidable (IsBatchLargeLen n) := inferInstanceAs (Decidable (_≤_))
def batchLargeWorkModulus (n : Nat) : Nat :=
  (2*n)*(largeModulusAxes n).vol*2^batchOrder n
def batchWorkModulus (n : Nat) : Nat :=
  if IsBatchLargeLen n then batchLargeWorkModulus n else n

def batchPlan (fee:Nat→Nat) : RAM.Bench.Plan axisBudget :=
  ⟨fun n=>(largeModulusAxes n).vol,batchOrder,fee,
   fun n hn=>⟨(largeAxes_logSpec n hn).lower,(largeAxes_logSpec n hn).upper⟩⟩
theorem batchWorkModulus_bound (n:Nat) (hn:0<n) :
    0<batchWorkModulus n ∧ batchWorkModulus n<8*n^3 :=
  (batchPlan (fun _=>0)).modulusBound n hn
def batchDepths (n : Nat) : Axes := fun i => axisBudget ((largeModulusAxes n).q i)
theorem batchDepths_bound (n : Nat) (hn : 0<n) {i : Nat}
    (hi : i<(largeModulusAxes n).l) :
    batchDepths n i≤largeAxisLogBound n+2 := by
  have H:=largeAxes_logSpec n hn
  have p:=lt_of_lt_of_le (by decide:0<2) (H.square.isles.good i hi)
  apply (Nat.pow_le_pow_iff_right (by decide:1<2)).mp
  rw [Nat.pow_add,Nat.mul_comm _ (2^2)]
  exact le_trans (axisBudget_pow _ p) (mul_le_mul_left 4 (H.sizes i hi))

open RAM Spectral
variable [F:Venue] [Quarter] [PhaseLaw]
def batchRoots (n : Nat) : Line := fun i => knot (2^batchDepths n i)
def batchChirps (n : Nat) (ret : Bool) : Line := fun i =>
  axisRoot (signedRoot ret (2*(largeModulusAxes n).vol))
    (largeModulusAxes n).vol ((largeModulusAxes n).q i)
theorem batchChirps_sq (n : Nat) (hn : 0<n) (ret : Bool) (i : Nat) :
    (batchChirps n ret i)^2=
      axisRoot (signedRoot ret (largeModulusAxes n).vol) (largeModulusAxes n).vol ((largeModulusAxes n).q i) := by
  unfold batchChirps axisRoot
  rw [←powStride,Nat.mul_comm _ 2,powStride,signedRoot_sq _ (largeAxes_logSpec n hn).square.pos ret]
theorem actualBatchAxisData (n : Nat) (hn : 0<n) (ret : Bool) {i : Nat}
    (hi : i<(largeModulusAxes n).l) :
    BatchAxisData ((largeModulusAxes n).q i) ((largeModulusAxes n).q i)
      (batchDepths n i) (batchRoots n i) (batchChirps n ret i) := by
  let A:=largeModulusAxes n
  have H:DeckSpec n:=largeAxes_logSpec n hn
  have p:0<A.q i:=le_of_succ_le (H.square.isles.good i hi)
  have e:=axisRoot_primitive H.square.isles
    (H.square.agrees ▸ primitive_pr A.vol H.square.pos ret) i hi
  rw [←H.square.agrees,←batchChirps_sq n hn ret i] at e
  refine ⟨le_refl _,le_of_lt (axisBudget_above _),axisBudget_pow _ p,
    knot_primitive _ (Nat.two_pow_pos _),?_,e⟩
  intro a
  have z:=e.ne_zero (ne_of_gt p)
  rw [a,pow_two,zero_mul] at z
  exact z rfl
end OAI.PowerSaving.Modulus

namespace OAI.PowerSaving.RAM.Bench
open Ty Modulus AxisTensor
noncomputable section
universe U V
variable [Scalar] {ι : Type U} {κ : Type V} {m : Bool} {b : Bench m ι} {q : Bench m κ}
  {N k S : ι→Nat}

def primeListTy := p (p w w) (a w)

def primeListT (x : PrimeList) : Cell primeListTy := ((x.l,x.vol),Tape.tab x.l x.q)

structure PrimeListIn (b : Bench m ι) (S : ι→Nat) (x : ι→PrimeList) : Prop where
  tape : b.PolyMoves S primeListTy fun i => primeListT (x i)
  countB : Small b.size fun i => (x i).l
  volume : Small b.size fun i => (x i).vol
  countS : Small S fun i => (x i).l

namespace PrimeListIn
variable {x : ι→PrimeList}

theorem volL (h : b.PrimeListIn S x) : b.WordIn S fun i => (x i).vol := ⟨h.tape.fst.snd, h.volume⟩

end PrimeListIn

theorem pushQ_kept {x:ι→PrimeList} {r:ι→Nat}
    (hx:b.Now primeListTy fun i=>primeListT (x i)) (hl:Small b.size fun i=>(x i).l)
    (hv:Small b.size fun i=>(x i).vol) (hr:b.FreeWord r) :
    b.Moves (fun i=>(x i).l+1) primeListTy fun i=>primeListT ((x i).pushQ (r i)) := by
  have h:b.FreeWord (fun i=>(x i).l):=⟨hx.fst.fst.toPoly _,hl⟩
  have v:b.FreeWord (fun i=>(x i).vol):=⟨hx.fst.snd.toPoly _,hv⟩
  have l:=h.add (.wc 1)
  refine (l.toMoves.pair (v.mul hr).toMoves).anyCost.pair (arrayNow l _ ?_)
  let I:=FreeReads.scan b fun i=>(x i).l+1
  have j:=scanIndex l
  refine (Can.branch (j.cmp (h.transfer I)).toMoves (hr.transfer I).toMoves
    ((Moves.transfer hx.snd I).look j.toMoves)).congr fun d=>?_
  rcases Nat.lt_or_eq_of_le (le_of_lt_succ d.hj) with u|u
  · simp [u,ne_of_lt u,primeListT,PrimeList.pushQ,Tape.look_tab]
  simp [u,PrimeList.pushQ]

theorem pushQ_moves {c : Bench m ι} {S' : ι → Nat} {x : ι → PrimeList} {r : ι → Nat}
    (hx : c.PolyMoves S' primeListTy fun i => primeListT (x i)) (hl : c.WordIn S' fun i => (x i).l)
    (hlS : Small S' fun i => (x i).l) (hv : c.WordIn S' fun i => (x i).vol) (hr : c.WordIn S' r) :
    c.PolyMoves S' primeListTy fun i => primeListT ((x i).pushQ (r i)) := by
  let B:=Bench.mk (m:=m) c.size (p primeListTy w) fun i=>(primeListT (x i),r i)
  exact (hx.pair hr.dry).pipe (PolyCan.of_can (pushQ_kept (b:=B) .first hl.small hv.small
    ⟨.second,hr.small⟩) (hlS.add (.const _ 1)))

omit [Scalar] in
theorem primeTest {p:Nat} (odd:p%2≠0) :
    OddPrime p ↔ 2<p ∧ ¬∃d:Fin ((p.sqrt+1-2)/2),p%(d.val*2+3)=0 := by
  constructor
  · rintro ⟨a,b⟩
    have t:p.sqrt<p:=Nat.mul_self_lt_mul_self_iff.mp (lt_of_le_of_lt
      (Native2Sqrt.sqrt_le _) (Nat.lt_mul_self_iff.mpr (le_of_succ_le a)))
    refine ⟨a,?_⟩
    rintro ⟨d,e⟩
    exact b ⟨⟨d.val*2+3,by omega⟩,by dsimp only;omega,e⟩
  rintro ⟨a,b⟩
  refine ⟨a,(Supply.bare_of (le_of_succ_le a) (Native2Sqrt.lt_succ_sqrt _) ?_).2⟩
  intro q h u
  have no:q%2≠0:=fun v=>odd (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero v) u))
  apply lt_of_not_ge;intro l
  apply b
  refine ⟨⟨(q-3)/2,by omega⟩,?_⟩
  dsimp only;rw [show (q-3)/2*2+3=q by omega]
  exact Nat.mod_eq_zero_of_dvd u

theorem oddSlots {B p : ι→Nat}
    (hB : b.WordIn S B) (hp : b.WordIn S p) (hs : Small S p)
    (hk:b.WordIn S (fun i=>((p i).sqrt+1-2)/2))
    (notEven:∀i,p i%2≠0) :
    b.WordIn S fun i => if LargePrime (B i) (p i) then 1 else 0 := by
  let k i:=((p i).sqrt+1-2)/2
  let t:Bench m ι:= ⟨p,Ty.p w w,fun i=>(p i,k i)⟩
  have x:t.PolyWord p:=⟨.first,.self _⟩
  have l:t.PolyWord k:=⟨.second,((x.small.mono fun _=>le_trans (Nat.le_mul_self _) (Native2Sqrt.sqrt_le _)).add (.const _ 1)).sub.div⟩
  let J:=scanIndex l
  have bad:=Pro9.B10.Sparse.anyP l (fun i j=>p i%(j.val*2+3)=0)
    (Decides.eq ((x.transfer (.scan t k)).residue ((J.mul (.wc 2)).add (.wc 3))) (.wc 0))
  have y:=iteN ((Decides.lt (.wc 2) x).both bad.neg) (.wc 1) (.wc 0)
  have odd:=(hp.dry.pair hk.dry).pipe (PolyCan.weaken y.dry hp.small hs)
  refine ⟨(PolyCan.branch (hp.cmp hB).dry odd (.wc 0)).congr ?_,
    (Small.const _ 1).mono fun _=>by split <;> decide⟩
  intro i
  rcases Nat.lt_or_ge (p i) (B i) with u|u
  · simp [u,LargePrime,Nat.not_le.mpr u]
  simp [u,LargePrime,primeTest (notEven i),k]

structure LenCtx (b : Bench m ι) (S n : ι→Nat) : Prop where
  num : b.FreeWord n
  budgetFree : b.FreeWord S
  budget_eq : ∀ i, axisBudget (n i)=S i
  pos : ∀ i, 0<n i

namespace LenCtx
variable {n : ι→Nat} {f : ι→κ}

theorem transfer {S n : κ→Nat} (h : q.LenCtx S n) (g : b.FreeReads q f) :
    b.LenCtx (fun i => S (f i)) fun i => n (f i) :=
  ⟨h.num.transfer g, h.budgetFree.transfer g, fun _ => h.budget_eq _, fun _ => h.pos _⟩

theorem budgetPow_small (h : b.LenCtx S n) : Small b.size fun i => 2^S i :=
  (h.num.small.mul (Small.const _ 4)).mono fun i => by
    rw [← h.budget_eq,Nat.mul_comm (n i)]; exact axisBudget_pow (n i) (h.pos i)

theorem batchPowOrderS (h:b.LenCtx S n) : Small S fun i=>2^batchOrder (n i) :=
  ((Small.const S 32768).mul (((Small.self S).add (.const _ 2)).pow 2)).mono fun i=>by
    rw [←h.budget_eq];exact batchOrder_bound _
theorem batchOrderS (h:b.LenCtx S n) : Small S fun i=>batchOrder (n i) :=
  h.batchPowOrderS.mono fun _=>le_of_lt Nat.lt_two_pow_self
theorem batchOrderG (h:b.LenCtx S n) : b.WordIn S fun i=>batchOrder (n i) := by
  have a:=(h.budgetFree.grain S).add (.wc 2)
  have g:=(Small.self S).add (.const _ 2)
  exact (((a.mul a).logarithm (g.mul g)).add (.wc 15)).congr fun i=>by
    rw [batchOrder,largeAxisLogBound,h.budget_eq,Nat.pow_two,Nat.add_assoc]
theorem batchPowOrderG (h : b.LenCtx S n) : b.WordIn S fun i => 2^batchOrder (n i) :=
  WordIn.twoPow h.batchOrderG h.batchOrderS (h.batchPowOrderS.trans h.budgetFree.small)

theorem largeModulusAxes_in (h : b.LenCtx S n) : b.PrimeListIn S fun i => largeModulusAxes (n i) := by
  let H i:=height (n i)
  let X i := largeOddPart (n i)
  let Y i:=tailPower (n i)
  have NG := (WordIn.wc 2).mul (h.num.grain S)
  have bytes := h.budgetFree.congr (fun i => (h.budget_eq i).symm)
  have trialWord := WordIn.branch (bytes.cmp (.wc 100)) bytes (.wc 100)
  have HG:b.WordIn S H:=((WordIn.wc 2).mul trialWord).grain S |>.congr
    fun i=>by unfold H height;split <;>simp_all
  have HS:Small S H:=((Small.const S 2).mul ((Small.self S).max (.const S 100))).mono fun i=>by
    unfold H height;rw [h.budget_eq];split <;>omega
  have stage i j:=deck_at (h.pos i) j
  let gx : ι → Nat → Cell (p primeListTy w) := fun i j =>
    (primeListT (deck (n i) j),(j*2+1).sqrt+1)
  have odd : b.PolyMoves S primeListTy fun i => primeListT (X i) := by
    refine (loopPoly HG HS gx ((((Can.wc 0).pair (Can.wc 1)).pair
      (tabPoly (t:=w) (.wc 0) (.const S 0) (fun _ _=>0) (.wc 0))).pair
      (Can.wc 2)) ?_).fst
    have st:=PolyMoves.token b H S gx
    have jG:=((climbIndex HG gx).mul (.wc 2)).add (.wc 1)
    have eS:=HS.during.mul (.const _ 2)
    let U:=b.climbs H (p primeListTy w) gx
    let E:=FreeReads.climbs b H gx
    have cap:U.WordIn (fun d=>S d.i) (fun d=>(d.j*2+1).sqrt+1):=
      ⟨st.snd,(jG.small.mono fun _=>le_trans (Nat.le_mul_self _) (Native2Sqrt.sqrt_le _)).add (.const _ 1)⟩
    have inc:=(cap.add ((cap.mul cap).cmp (jG.add (.wc 3)))).dry
    have pick:=oddSlots ((bytes.grain S).transfer E) jG (eS.add (.const _ 1))
      ((cap.sub (.wc 2)).div (.wc 2)) (fun _=>by simp [Nat.add_mod])
    have jc:=HS.during.mono fun d=>(stage d.i d.j).seen
    have vG:U.WordIn (fun d=>S d.i) fun d=>(deck (n d.i) d.j).vol :=
      ⟨st.fst.fst.snd, (NG.small.reindex During.i).mono fun d => (stage _ _).top⟩
    have fit:=((vG.mul jG).cmp ((NG.transfer E).add (.wc 1))).dry
    refine ((PolyCan.branch (PolyCan.branch fit (.wc 0) pick.dry) st.fst
      (pushQ_moves st.fst ⟨st.fst.fst.fst,jc.trans (h.budgetFree.small.reindex _)⟩ jc vG jG)).pair inc).congr fun d=>?_
    refine Prod.rEq ?_ (by simp only [gx,Nat.succ_mul d.j 2];exact ProResearch.PaidMetadata.rootBeat (le_add_right _ 2) (le_refl _))
    simp only [gx,deck,Nat.lt_succ_iff]
    split <;> rename_i p <;> simp [p]
    split <;> rfl
  have spec i:=largeAxes_logSpec _ (h.pos i)
  have count:Small S (fun i=>(X i).l+1):=(Small.self S).mono fun i=>h.budget_eq i ▸ (spec i).count
  have span:=count.mono fun _=>le_succ _
  let T i:=primeListT (X i)
  let A:=b.extend primeListTy T
  have ovG:A.WordIn S (fun i=>(X i).vol):=⟨.snd (.fst .second),NG.small.mono fun i=>(stage i _).top⟩
  have bs:Small S Y:=h.batchPowOrderS.mono fun i=>le_trans (spec i).last
    (Nat.pow_le_pow_right (by decide) (le_add_right _ 2))
  have rs:Small S (fun i=>(2*n i-1)/(X i).vol):=bs.mono fun _=>le_of_lt (logAbove _)
  have twoG:A.WordIn S Y:=WordIn.twoPow
    (((((NG.transfer (.extend b T)).sub (.wc 1)).div ovG).logarithm rs).add (.wc 1))
    ((rs.mono fun i=>Nat.log2_le_self _).add (.const _ 1)) (bs.trans h.budgetFree.small)
  have tp:b.PolyMoves S primeListTy fun i=>primeListT ((X i).pushQ (Y i)):=
    PolyCan.lift2 odd (pushQ_moves (c:=A) .second
      ⟨.fst (.fst .second),span.trans h.budgetFree.small⟩
      span ovG twoG) Can.bind
  exact ⟨tp.congr (fun i=>by rw [largeModulusAxes,ite_eq_left (h.pos i)]),count.trans h.budgetFree.small,
    ((Small.const _ 4).mul h.num.small).mono fun i=>le_of_lt (spec i).upper,count⟩

private theorem thresholdWord {t : ι → Nat} (h : b.LenCtx S n) (ht : b.WordIn S t) :
    b.WordIn S fun i => if t i ≤ n i then 0 else 1 :=
  ((h.num.grain S).cmp ht).congr fun i => by split <;> rename_i c <;> simp_all

theorem batchLargeLen_word (h : b.LenCtx S n) :
    b.WordIn S fun i => if IsBatchLargeLen (n i) then 0 else 1 :=
  h.thresholdWord h.batchPowOrderG

theorem chosenModulus_word {v t : ι → Nat} (h : b.LenCtx S n) (vol : b.WordIn S v) (ht : b.WordIn S t) :
    b.WordIn S fun i => if t i ≤ n i then 2*n i*v i*t i else n i := by
  have len := h.num.grain S
  have big := (((WordIn.wc 2).mul len).mul vol).mul ht
  refine ⟨(PolyCan.branch (h.thresholdWord ht).dry big.dry len.dry).congr fun i => ?_,
    (big.small.max len.small).mono fun i => ?_⟩
  · by_cases c : t i ≤ n i <;> simp [c]
  · split
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _

theorem batchWorkModulus_grain (h : b.LenCtx S n) :
    b.WordIn S fun i => batchWorkModulus (n i) :=
  h.chosenModulus_word h.largeModulusAxes_in.volL h.batchPowOrderG
theorem lower {t:Ty} {x:ι→t.Cell} (h:b.LenCtx S n) (p:b.PolyMoves S t x) : b.Moves n t x :=
  (Pro8.Bare.poly_under p).weaken ⟨4, fun i=>by
    dsimp only;rw [←h.budget_eq];have:=axisBudget_pow (n i) (h.pos i);omega⟩
end LenCtx

theorem FreeWord.axisBudget_moves (h : b.FreeWord N) (g : ∀ i, 0<N i) :
    b.Moves N w (fun i => axisBudget (N i)) ∧
    (b.extend w (fun i => axisBudget (N i))).LenCtx (fun i => axisBudget (N i)) N := by
  have hs : Small b.size fun i => axisBudget (N i) :=
    (h.small.mul (Small.const _ 4)).mono fun i => by rw [Nat.mul_comm (N i)]; exact axisBudget_le (N i) (g i)
  have h2 : b.FreeWord fun i => 2 * N i := (WordIn.wc 2).mul h
  have lm : b.Moves N w fun i => (2*N i).log2 :=
    (FreeWord.logarithmM h2).weaken ⟨2, fun i => show 2 * N i + 1 ≤ 2 * (N i + 1) by rw [mul_succ];exact Nat.add_le_add_left (by decide:1≤2) _⟩
  have mv : b.Moves N w fun i => axisBudget (N i) :=
    Can.wadd lm (Can.wc 1) hs
  refine ⟨mv, ⟨h.transfer (FreeReads.extend b _), ⟨(newestMoves b _).toPoly _, hs⟩, fun _ => rfl, g⟩⟩

theorem FreeWord.batchWorkModulus_moves {N : ι→Nat} (h : b.FreeWord N) (g : ∀ i,0<N i) :
    b.Moves N w fun i => batchWorkModulus (N i) := by
  obtain ⟨mv,ctx⟩ := h.axisBudget_moves g
  exact mv.bind (ctx.lower ctx.batchWorkModulus_grain.dry)

end
end OAI.PowerSaving.RAM.Bench
namespace OAI.PowerSaving
open RAM RAM.Ty RAM.Venue Quarter AxisTensor ReelKit
namespace RAM
abbrev bundle := fun cl => a (c cl)
end RAM
end OAI.PowerSaving

