prelude
import Submission.Receiver
import Submission.SharedCalls

section
open OAI.PowerSaving RAM Bench Ty ReelKit Spectral Modulus
open Pro9.B10 LineWalsh
namespace Pro9.B10.Q64.Compact
open Fixed
set_option maxHeartbeats 2400000

variable [F:Venue] [Venue.Char0]
theorem inner : Runs (fun k=>2^k*invoice k) := by
  have q:Fine.Factor density:=⟨density_pos,fun h=>density_mono h,density_small⟩
  have go:Tail fun k=>Nested.A*StreamRoot.z k*density (Nested.L (StreamRoot.panel k))≤density k:=
    ((growth (A:=Nested.A) (by decide)).and StreamRoot.eventual).mono
      fun _ v=>v.1 _ (StreamPilot.dimensions v.2).2.2.2
  have sol:=Fine.joined q go
  exact fun cl v=>sol v cl

end Pro9.B10.Q64.Compact

namespace Pro9.B10.Q64
open Iterated.Explicit Iterated.Audit
theorem Iterated.Explicit.all_positive69 [F:Venue] [Venue.Char0] [Quarter] [PhaseLaw] [Dual] [Reflect] : ∃ d : Nat → Nat, AllAt (F:=F) 69 d :=
  fromRuns Compact.inner

namespace Compact
theorem cost69_eq (C n:Nat) :
    cost63 C 69 n=C*n*(lower (lg n)).sqrt*2^(69*star n):=by
  rw [cost63,product63_eq]

theorem native [F:Venue] [Venue.Char0] [Quarter] [PhaseLaw] [Dual] [Reflect] :
    ∃ d:Nat→Nat, (∀ m:Bool, FourierKernel.{0} (batchPlan d) m) ∧ Prices d :=
  outer inner

variable [F:Venue] [Quarter] [PhaseLaw] {d:Nat→Nat}

/-- Program and output guarantees shared by the three cost presentations. -/
def ExactWith (work:Nat→Nat→Nat) (mode:Bool) (N:Nat→Nat) {X:Type} (t:Ty) (cl:Paint)
    (load:Nat→F.K→X→t.Cell) (out:Nat→X→Line):Prop:=
  ∃ (o:Prog false w w) (s:Prog mode t (a (c cl))) (C p:Nat),
  ∀ n:Nat, 0<n →
    let v:=exec o n
    let m:=v.val
    v.valid ∧ v.peak≤(n+2)^p ∧ 0<m ∧ m<8*N n^3 ∧ N n∣m ∧
    PrimRoot (knot m) m ∧ knot m^(m/N n)=knot (N n) ∧
    ∀ x:X, let z:=exec s (load n (knot m) x)
      z.valid ∧ z.peak≤(n+2)^p ∧ z.val=Tape.tab (N n) (out n x) ∧
      v.work+1+z.work+10*(n+2)≤(n+2)^p ∧
      v.work+1+z.work≤work C n

def Exact := ExactWith (F:=F) (fun C n => C*n*(lower (lg n)).sqrt*2^(69*star n))

private theorem forgetPlan {mode:Bool} {N:Nat→Nat} {X:Type} {t:Ty} {cl:Paint}
    {load:Nat→F.K→X→t.Cell} {out:Nat→X→Line}
    (h:OutputAt 69 d mode N N t cl load out):Exact mode N t cl load out:=by
  obtain ⟨o,s,C,p,h⟩:=h
  refine ⟨o,s,C,p,fun n hn=>?_⟩
  obtain ⟨v,l,_,m,u,w,r,q,run⟩:=h n hn
  exact ⟨v,l,m,u,w,r,q,by simpa only [cost69_eq] using run⟩

variable [Venue.Char0] [Dual] [Reflect]

theorem exact_dft63_69 :
    Exact false id (p w (p sc (a (c .left)))) .left
      (fun n r (x:Line)=>(n,r,Tape.tab n x)) (fun n=>freq n (knot n)):=by
  obtain ⟨_,h,_,_⟩:=all_positive69 (F:=F)
  exact forgetPlan h

theorem exact_conv63_69 :
    Exact true convLen Iterated.Wrap.Input .both pairInput
      (fun n x=>linearCoeff n x.1 x.2):=by
  obtain ⟨_,_,h,_⟩:=all_positive69 (F:=F)
  exact forgetPlan h

end Compact

namespace Iterated.Explicit
variable [F:Venue] [Venue.Char0] [Quarter] [PhaseLaw] [Dual] [Reflect]

abbrev DFTWith (work:Nat→Nat→Nat) : Prop :=
  Compact.ExactWith work false id (p w (p sc (a (c .left)))) .left
    (fun n r (x:Line)=>(n,r,Tape.tab n x)) (fun n=>freq n (knot n))

theorem exact_dft63_69 :
    DFTWith (fun C n => C*n*(Audit.product63 n).sqrt*2^(69*star n)) := by
  simp only [Audit.product63_eq]
  exact Compact.exact_dft63_69

theorem exact_dft63_one_radical :
    DFTWith (fun C n => C*n*(Audit.product63 n*2^(138*star n)).sqrt) := by
  obtain ⟨o,s,C,p,h⟩:=exact_dft63_69 (F:=F)
  refine ⟨o,s,C,p,fun n hn=>?_⟩
  obtain ⟨v,l,m,u,w,r,q,run⟩:=h n hn
  refine ⟨v,l,m,u,w,r,q,fun x=>?_⟩
  obtain ⟨ok,peak,value,total,work⟩:=run x
  refine ⟨ok,peak,value,total,Nat.le_trans work ?_⟩
  simp only [Nat.mul_assoc (C*n)]
  exact Nat.mul_le_mul_left _ (oneRadical _ _)

end Iterated.Explicit
end Pro9.B10.Q64
end

namespace NativeTarget
open OAI.PowerSaving RAM Ty ReelKit Pro9.B10.Q64.Iterated

/-- The Logception3 cost of one program at every positive length. -/
def Logception3 (W : Nat → Nat) : Prop :=
  ∃ C : Nat, ∀ n : Nat, 0 < n →
    W n ≤ C * n * (Audit.product63 n).sqrt * 2^(69 * star n)

/-- Integer comparison for the verifier. The work function is fixed before q. -/
def HalfPlus (W : Nat → Nat) : Prop :=
  ∀ q : Nat, 0 < q → ∃ B T : Nat, ∀ n : Nat, T ≤ n →
    W n ^ (2*q) ≤ B * (n^2 * n.log2)^q * n.log2.log2^(q+2)

section
variable [F : Venue] [Quarter] [PhaseLaw]
abbrev Vec (n : Nat) := Fin n → F.K
def atIndex {n : Nat} (x : Vec n) (j : Nat) : F.K :=
  if hj : j < n then x ⟨j,hj⟩ else 0
def sum (n : Nat) (f : Nat → F.K) : F.K :=
  Nat.rec (motive := fun _ => F.K) 0 (fun i acc => acc + f i) n
def dft (n : Nat) (x : Vec n) : Vec n := fun j =>
  sum n fun k => (knot n)^(j.val*k) * atIndex x k

def DFTProgram (o : Prog false w w)
    (s : Prog false (p w (p (c .scalar) (a (c .left)))) (a (c .left)))
    (W : Nat → Nat) : Prop :=
  ∃ d : Nat, ∀ n : Nat, 0 < n →
    let cap := (n+2)^d
    let m := o.eval () n
    W n + 10*(n+2) ≤ cap ∧ m.peak ≤ cap ∧ m.valid ∧
    0 < m.val ∧ m.val < 1024*n^3 ∧ m.val ≤ cap ∧
    ∀ x : Vec n,
      let r := s.eval () (n, knot m.val, (⟨n,x⟩ : Tape F.K))
      r.valid ∧ r.peak ≤ cap ∧ m.work + 1 + r.work ≤ W n ∧
      r.val = (⟨n,dft n x⟩ : Tape F.K)
end
end NativeTarget

section
open Nat (le_trans mul_le_mul mul_le_mul_left mul_le_mul_right pow_le_pow_left)
open Pro9.B10.Q64 Pro9.B10.Q64.Compact
namespace NativeTarget

-- Squaring the coefficient-69 allowance contributes 138 bits per level.
private def weight (x : Nat) := 2^(138*star x) * lower x

private theorem nextWeight {x : Nat} (h : 1 < x) :
    weight x = 2^138 * (x-1) * weight (lg x) := by
  rw [weight, star_step h, lower_step h, Nat.mul_succ, Nat.pow_add, weight]
  ac0

-- Charge the first factor x once. At every fixed q, all remaining factors
-- including the exponential in the number of levels fit in x^(2/q).
private theorem bounded (q : Nat) : Tail fun x => weight x ^ q ≤ x^(q+2) := by
  obtain ⟨B,b⟩ := quadratic
  refine ((far 2).and (log_growth.lift (exponential ((2^69*B^2*2^4)^q) (4*q)))).mono ?_
  rintro x ⟨p,m⟩
  have r : lg x ≤ x.log2+1 := lg_le.mpr (Nat.le_of_lt Nat.lt_log2_self)
  have u : (2^69 * mass (lg x)^2)^q ≤ x := by
    apply le_trans (pow_le_pow_left (mul_le_mul_left _ (pow_le_pow_left (le_trans (b _)
      (mul_le_mul_left _ (pow_le_pow_left (by omega : lg x+1 ≤ 2*(x.log2+1)) 2))) 2)) q)
    rw [Nat.mul_pow B, ←Nat.pow_mul _ 2 2, Nat.mul_pow 2 (x.log2+1), ←Nat.mul_assoc (B^2), ←Nat.mul_assoc (2^69),
      ←Nat.mul_assoc (2^69), Nat.mul_pow _ _ q, ←Nat.pow_mul]
    exact le_trans m (Nat.log2_self_le (by omega))
  have v : weight x ≤ x * (2^69 * mass (lg x)^2)^2 := by
    rw [nextWeight p, Nat.mul_right_comm, Nat.mul_comm _ (x-1)]
    apply mul_le_mul (Nat.sub_le ..)
    rw [Nat.mul_pow (2^69), ←Nat.pow_mul, show 69*2=138 by decide]
    apply mul_le_mul_left
    rw [←Nat.pow_mul, mass, Nat.mul_pow, ←Nat.pow_mul, weight]
    exact mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.le_self_pow (by decide) _)
  apply le_trans (pow_le_pow_left v q)
  rw [Nat.mul_pow x, Nat.pow_right_comm _ 2 q, Nat.pow_add]
  exact mul_le_mul_left _ (pow_le_pow_left u 2)

theorem halfPlus_of_logception3 {W : Nat → Nat} (hw : Logception3 W) : HalfPlus W := by
  obtain ⟨C,c⟩ := hw
  intro q _
  have g : Grows lg := fun t => (log_growth t).mono fun n p => le_trans p (floor n)
  obtain ⟨T,b⟩ := ((log_growth.next log_growth 2).and ((g.next g).lift (bounded q)))
  refine ⟨(C^2*2^138*2^138)^q * 2^(q+2),T,fun n hn => ?_⟩
  obtain ⟨p,w⟩ := b hn
  change 2 ≤ n.log2.log2 at p
  have r : 1 < n.log2 := le_trans p (Nat.log2_le_self _)
  have s : 1 < n := le_trans r (Nat.log2_le_self _)
  have l : lg n ≤ n.log2+1 := lg_le.mpr (Nat.le_of_lt Nat.lt_log2_self)
  have v : lg (lg n) ≤ 2*n.log2.log2 := by
    apply le_trans (lg_le.mpr (le_trans l Nat.lt_log2_self))
    omega
  have a : weight (lg n) ≤ 2^138*n.log2*weight (lg (lg n)) := by
    rw [nextWeight (le_trans r (floor n))]
    exact mul_le_mul_right _ (mul_le_mul_left _ (by omega))
  have j : W n ^ 2 ≤ (C^2*2^138*2^138) * (n^2*n.log2) * weight (lg (lg n)) := by
    apply le_trans (pow_le_pow_left (c n (by omega)) 2)
    rw [Iterated.Audit.product63_eq, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ←Nat.pow_mul,
      show 69*star n*2=138*star n by omega, star_step s, Nat.mul_succ, Nat.pow_add]
    apply le_trans (mul_le_mul_right _ (mul_le_mul_left _ (sq_l _)))
    apply le_trans _ (le_trans (mul_le_mul_left (C^2*n^2*2^138) a) ?_)
    · unfold weight
      exact Nat.le_of_eq (by ac0)
    exact Nat.le_of_eq (by ac0)
  rw [Nat.pow_mul]
  apply le_trans (pow_le_pow_left j q)
  rw [Nat.mul_pow _ (weight _) q, Nat.mul_pow _ (n^2*n.log2) q]
  apply le_trans (mul_le_mul_left _ (le_trans w (pow_le_pow_left v (q+2))))
  rw [Nat.mul_pow 2 n.log2.log2]
  exact Nat.le_of_eq (by ac0)

end NativeTarget
end

namespace NativeTarget
open OAI.PowerSaving RAM Ty ReelKit Pro9.B10.Q64.Iterated

/-- Cap the full-chain allowance by the proved polynomial budget. Neither
    the work function nor either program depends on a choice of ε. -/
theorem logception3 [F : Venue] [Venue.Char0] [Quarter] [PhaseLaw] [Dual] [Reflect] :
    ∃ order solve W, DFTProgram (F := F) order solve W ∧ Logception3 W := by
  obtain ⟨o,s,C,p,run⟩ := Explicit.exact_dft63_69 (F:=F)
  let W := fun n : Nat => min (C * n * (Audit.product63 n).sqrt * 2^(69 * star n))
                               ((n+2)^p - 10*(n+2))
  refine ⟨o,s,W,⟨p+6,fun n hn => ?_⟩,⟨C,fun _ _ => Nat.min_le_left ..⟩⟩
  obtain ⟨valid,peak,pos,small,_,_,_,evaluate⟩ := run n hn
  have cap : (n+2)^p ≤ (n+2)^(p+6) := Nat.pow_le_pow_right (by omega) (by omega)
  have ord : (exec o n).val ≤ (n+2)^(p+6) := by
    apply Nat.le_trans (Nat.le_of_lt small)
    have first : 8*n^3 ≤ (n+2)^3*(n+2)^3 := Nat.mul_le_mul
      (Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 3) (Nat.pow_le_pow_left (by omega) _)
    rw [← Nat.pow_add] at first
    exact Nat.le_trans first (Nat.pow_le_pow_right (by omega) (by omega))
  have wcap : W n + 10*(n+2) ≤ (n+2)^(p+6) := by
    have paid := (evaluate (fun _ => 0)).2.2.2.1
    have bounded : W n ≤ (n+2)^p - 10*(n+2) := Nat.min_le_right ..
    omega
  refine ⟨wcap,Nat.le_trans peak cap,valid,pos,Nat.lt_of_lt_of_le small
    (Nat.mul_le_mul_right _ (by decide : 8 ≤ (1024 : Nat))),ord,fun x => ?_⟩
  have load : Tape.tab n (atIndex x) = (⟨n,x⟩ : Tape F.K) := by
    exact congrArg (fun v : Fin n → F.K => (⟨n,v⟩ : Tape F.K))
      (show (fun j : Fin n => atIndex x j.val) = x from funext fun j => dite_eq_left j.isLt)
  have result := evaluate (atIndex x)
  simp only [load] at result
  obtain ⟨ok,pk,out,poly,bill⟩ := result
  exact ⟨ok,Nat.le_trans pk cap,Nat.le_min.mpr ⟨bill,Nat.le_sub_of_add_le poly⟩,out⟩

end NativeTarget
