prelude
import Submission.JointRate
open Nat (add_mod div_eq_of_lt le_add_right le_of_lt le_refl le_trans lt_of_lt_of_le min_eq_right
  mod_eq_of_lt mod_lt mul_le_mul_left mul_succ pow_le_pow_right two_pow_pos xor_assoc xor_comm
  xor_lt_two_pow xor_self zero_xor)
open OAI.PowerSaving.RAM.SumRing
section
open OAI.PowerSaving.RAM Venue
variable [F:Venue]
namespace OAI.PowerSaving.RAM.Venue
theorem P_delta (f:Nat→F.K) (k n:Nat) :
    P (fun j=>if j=k then f j else 1) n=if k<n then f k else 1 := Ranges.delta f k n
theorem S_power (n:Nat) : S (fun _=>1) (2^n)=(2:F.K)^n := by
  induction n with
  | zero => rw [Nat.pow_zero,pow_zero,next,start,add_comm,add_zero]
  | succ n ih=>rw [Nat.pow_succ,Nat.mul_two,cat,ih,pow_succ,two_add,left_distrib,mul_one]
end OAI.PowerSaving.RAM.Venue
namespace Pro8
namespace Shear
section
omit F
theorem field_trunc {f j a : Nat} (fit : j+f≤a) (x : Nat) :
    field f j (x%2^a) = field f j x := by
  rw [field_cut,field_cut f j x,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 fit)]
theorem nest {a b p h:Nat} (e:p+h≤a) (x:Nat):
    field h p (field a b x)=field h (b+p) x:=by
  change field h p (x/2^b%2^a)=_
  rw [field_trunc e,field,field,Nat.div_div_eq_div_mul,Nat.pow_add]
end
theorem chi_xor (f x y z:Nat) : chi f x (y ^^^ z)=chi f x y*chi f x z := by
  rw [chi,chi,chi,←P_mul]
  refine P_congr fun i _=>?_
  rw [Nat.testBit_xor]
  have e:(-1:F.K)* -1=1:=by
    rw [neg_mul,one_mul,opp]
  cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> simp [e,mul_one,one_mul]
@[simp] theorem chi_zero (f x:Nat) : chi f x 0=1 := by simp [chi,P_one]
theorem chi_unit (f x y:Nat) : chi f x y*chi f x y=1 := by rw [←chi_xor,xor_self,chi_zero]
end Shear
namespace Bare
open JointSelector Shear
variable {f j u v : Nat}
theorem xor_sum (hu:u<2^f) (g:Nat→F.K) :
    S (fun x=>g (x ^^^ u)) (2^f)=S g (2^f) := by
  have r (x:Nat) (h:x<2^f) : x ^^^ u<2^f ∧ (x ^^^ u) ^^^ u=x :=
    ⟨xor_lt_two_pow h hu,by simp [xor_assoc]⟩
  simpa using (S_lens g (· ^^^ u) (· ^^^ u) (fun _=>True)
    (fun i hi=>⟨(r i hi).1,trivial,(r i hi).2⟩) (fun i hi _=>r i hi)).symm
theorem sum_chi [Venue.Char0] (hu:u<2^f) :
    S (chi f u) (2^f)=if u=0 then (2:F.K)^f else 0 := by
  by_cases h:u=0
  · rw [ite_eq_left h,h,←S_power];exact S_congr fun i _=>by rw [chi_swap,chi_zero]
  have p : ∃ i, i<f ∧ u.testBit i=true := by
    apply Classical.byContradiction;intro z;apply h;apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi:i<f
    · simp;exact Bool.eq_false_iff.mpr fun t=>z ⟨i,hi,t⟩
    · simp [Nat.testBit_lt_two_pow (lt_of_lt_of_le hu
        (pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)))]
  obtain ⟨i,hi,hit⟩:=p
  have b:chi f u (2^i)= -1:=by
    refine Eq.trans ?_ ((P_delta (fun _=> -1) i f).trans (ite_eq_left hi))
    refine P_congr fun j _=>?_
    by_cases t:j=i
    · subst j;simp [hit]
    · simp [t,Ne.symm t]
  have e:=xor_sum (Nat.pow_lt_pow_right (by decide:1<2) hi) (chi f u)
  simp only [chi_xor,b,←S_mul] at e
  rw [ite_eq_right h]
  rw [mul_neg,mul_one] at e
  generalize S (chi f u) (2^f)=z at *
  have g : z+z=0:=by simpa only [e] using neg_add_cancel z
  apply cancel two_ne_zero
  rw [twomul,g,mul_zero]
theorem orthogonal [Venue.Char0] (hu:u<2^f) (hv:v<2^f) :
    S (fun x=>chi f u x*chi f v x) (2^f)=if u=v then (2:F.K)^f else 0 := by
  have a:=sum_chi (xor_lt_two_pow hu hv)
  simp only [ListCode64.zero_iff] at a
  rw [←a]
  exact S_congr fun _ _=>by rw [chi_swap f u,chi_swap f v,←chi_xor,chi_swap]
def shift (j u:Nat) : Op := Bare.pull (update j u)
def K (f j:Nat) : Op :=
  ((2:F.K)^f)⁻¹ • S (fun u=>S (fun v=>
    chi f u v • (shift j u * shift (j+f) v)) (2^f)) (2^f)
def T (m f:Nat) := S (fun i=>K f (2*f*i)) m
theorem K_apply (f j:Nat) (x:Line) (t:Nat) :
    K f j x t=((2:F.K)^f)⁻¹ * S (fun u=>S (fun v=>
      chi f u v*x (update (j+f) v (update j u t))) (2^f)) (2^f) := by
  simp only [K,Op.smul_apply,Pi.smul_apply,Op.sum_apply];rfl
def weighted (m f:Nat) (lam:Nat→Nat→F.K) : Op :=
  S (fun i=>ChargedChart.diag (lam i)*K f (2*f*i)) m
end Bare
end Pro8
namespace Pro8.Slab
open Pro8.JointSelector Pro8.Shear
def H (f j:Nat) : Op := S (fun v=>ChargedChart.diag
  (fun t=>chi f (field f j t) (field f j t ^^^ v))*Bare.shift j v) (2^f)
theorem H_delta (f j:Nat) (x:Line) (t:Nat) :
    H f j x t=S (fun v=>chi f (field f j t) (field f j t ^^^ v)*x (update j v t)) (2^f) := by rw [H,Op.sum_apply];rfl
theorem H_apply (f j:Nat) (x:Line) (t:Nat) :
    H f j x t=S (fun v=>chi f (field f j t) v*x (update j (field f j t ^^^ v) t)) (2^f) := by
  rw [H_delta,←Bare.xor_sum (field_lt f j t)
    (fun v => chi f (field f j t) (field f j t ^^^ v) * x (update j v t))]
  refine S_congr fun v _ => ?_
  rw [xor_comm v (field f j t),←xor_assoc,xor_self,zero_xor]
omit F in
theorem field_change {f j t v : Nat} (hv : v<2^f) :
    field f j (update j (field f j t ^^^ v) t) = v := by
  rw [change_here (xor_lt_two_pow (field_lt f j t) hv),
    ←xor_assoc,xor_self,zero_xor]
theorem duplex (f j:Nat) (p:Nat→Nat) (A:Nat→Nat) (x:Line) (t:Nat)
    (leg : ∀ u < 2^f, p (update j (field f j t ^^^ u) t) =
      update j (field f j t ^^^ u) (A u))
    (hold : ∀ u < 2^f, field f j (A u) = field f j t) :
    H f j (fun y=>H f j x (p y)) t =
      S (fun u=>S (fun v=>chi f u v*x (update j v (A u))) (2^f)) (2^f) := by
  rw [H_apply]
  refine S_congr fun u hu => ?_
  rw [leg u (hu),H_apply,change_here
    (xor_lt_two_pow (field_lt ..) (hu)),hold u (hu),
    ←xor_assoc,xor_self,zero_xor,S_lmul,
    ←Bare.xor_sum (field_lt f j t) (fun v => chi f u v * x (update j v (A u)))]
  refine S_congr fun v _ => ?_
  rw [Bare.change_join,xor_comm u v,xor_assoc v u,xor_comm (field f j t) u,
    ←xor_assoc u,
    xor_self,zero_xor,chi_xor,chi_swap f (field f j t),←mul_assoc,
    mul_comm (chi f u (field f j t))]
theorem H_square [Venue.Char0] (f j:Nat) : H f j*H f j=((2:F.K)^f) • (1:Op) := by
  refine Op.point fun x t=>?_
  change H f j (fun y=>H f j x (id y)) t=(2:F.K)^f*x t
  rw [duplex f j id (fun _=>t) x t (fun _ _=>rfl) (fun _ _=>rfl),S_comm]
  have p (v:Nat) (h:v<2^f) :
      S (fun u=>chi f u v*x (update j v t)) (2^f)=(if v=0 then (2:F.K)^f else 0)*x (update j v t) := by
    rw [←S_mul,←Bare.sum_chi h]
    exact congrArg (· * x (update j v t)) (S_congr fun _ _=>chi_swap ..)
  rw [S_congr p,S_pick (k:=0) (two_pow_pos _)]
  · simp [update]
  · intro v _ e;rw [ite_eq_right e,zero_mul]
theorem chi_cut (n r x v : Nat) {u : Nat} (hu : u<2^n) :
    chi (n+r) x (u+2^n*v) = chi n x u * chi r (x/2^n) v := by
  rw [chi_div,Nat.add_mul_div_left _ _ (two_pow_pos _),div_eq_of_lt hu,
    Nat.zero_add,chi_swap n,←chi_trunc,Nat.add_mul_mod_self_left,chi_trunc,chi_swap n]
theorem H_window (n a:Nat) (x:Line) (t:Nat) :
    H n a x t=S (fun i=>chi n (t/2^a) i*
      x (t%2^a+2^a*(i+2^n*(t/2^a/2^n)))) (2^n) := by
  rw [H_apply]
  refine S_congr fun i hi => ?_
  rw [change_formula (xor_lt_two_pow (field_lt ..) hi),
    ←xor_assoc,xor_self,zero_xor,field,chi_trunc]
theorem H_floor (n:Nat) (x:Line) (t:Nat) :
    H n 0 x t=S (fun i=>chi n t i*x (i+2^n*(t/2^n))) (2^n) := by
  simp [H_window,Nat.mod_one]
theorem unroll (n r:Nat) (g:Nat→F.K) :
    S g (2^(n+r))=S (fun v=>S (fun u=>g (u+2^n*v)) (2^n)) (2^r) := by
  rw [Nat.pow_add,Nat.mul_comm,blocks]
  exact S_congr fun _ _=>S_congr fun _ _=>by rw [Nat.mul_comm,Nat.add_comm]
theorem H_below (n r:Nat) : H n 0*H r n=H (n+r) 0 := by
  refine Op.point fun x t=>?_
  rw [Op.mul_apply,H_floor,H_floor,unroll,S_comm (n:=2^r)]
  refine S_congr fun u hu=>?_
  rw [H_window,S_lmul]
  refine S_congr fun v _=>?_
  rw [chi_cut _ _ _ _ hu,Nat.add_mul_div_left _ _ (two_pow_pos _),
    div_eq_of_lt hu,Nat.zero_add,Nat.add_mul_mod_self_left,
    mod_eq_of_lt hu,Nat.div_div_eq_div_mul,Nat.pow_add,mul_assoc]
  rw [Nat.mul_add,←Nat.mul_assoc,←Nat.add_assoc]
end Pro8.Slab
namespace Pro8.JointSelector.Op
theorem sum_map (A:Op) (a:Nat→Op) (n:Nat) (x:Line) (t:Nat) :
    A (S a n x) t=S (fun i=>A (a i x) t) n := (congrArg (fun U:Op=>U x t) (S_lmul A a n)).trans (sum_apply _ _ x t)
end Pro8.JointSelector.Op
namespace Pro9.B10.Sparse
open Pro8 Pro8.Shear Pro8.Slab Pro8.JointSelector
variable {n f j u:Nat}
theorem project (hu : u<2^f) (fit : j+f ≤ n) (t : Nat) :
    chi n (field n 0 t) (u*2^j) = chi f (field f j t) u := by
  rw [field,Nat.pow_zero,Nat.div_one,chi_trunc,field,chi_trunc,
    show n=j+(f+(n-(j+f))) by omega,chi_div,chi_div,
    Nat.mul_div_cancel _ (two_pow_pos _),div_eq_of_lt hu,
    chi_swap j,←chi_trunc j,Nat.mul_mod_left]
  simp [chi,P_one,one_mul,mul_one]

theorem shift_read (hu : u<2^f) (fit : j+f ≤ n) (x : Line) (t : Nat) :
    H n 0 (Bare.shift j u x) t = chi f (field f j t) u * H n 0 x t := by
  have hu' := mask_below hu fit
  rw [H_delta,H_delta,←Bare.xor_sum hu' (fun v => chi n (field n 0 t)
    (field n 0 t ^^^ v) * Bare.shift j u x (update 0 v t)),S_lmul]
  refine S_congr fun v _ => ?_
  have undo : Bare.shift j u x (update 0 (v ^^^ (u*2^j)) t) = x (update 0 v t) := by
    change x (update j u (update 0 (v ^^^ (u*2^j)) t)) = _
    simp [update,xor_assoc]
  rw [undo,←xor_assoc,chi_xor,project hu fit]
  rw [mul_assoc,mul_left_comm]

def frequency (f j t : Nat) := chi f (field f j t) (field f (j+f) t)

variable [Venue.Char0]
theorem square_nz (f:Nat) : (2:F.K)^f≠0 := by
  induction f with
  | zero=>rw [pow_zero];exact Ne.symm zero_ne_one
  | succ f ih=>rw [pow_succ];exact nonz ih two_ne_zero

theorem K_read (fit:j+2*f≤n) (x:Line) (t:Nat) :
    H n 0 (Bare.K f j x) t=frequency f j t*H n 0 x t := by
  simp only [Bare.K,Op.smul_apply,Op.map_smul,Pi.smul_apply,Op.sum_map,Op.mul_apply]
  have aux (u:Nat) (hu:u<2^f) :
      S (fun v=>chi f u v * H n 0 (Bare.shift j u (Bare.shift (j+f) v x)) t) (2^f) =
      (if u=field f (j+f) t then (2:F.K)^f else 0) * (chi f (field f j t) u * H n 0 x t) := by
    rw [←Bare.orthogonal hu (field_lt ..),S_mul]
    refine S_congr fun v hv=>?_
    rw [shift_read hu (by omega),shift_read hv (by omega)]
    rw [mul_assoc,mul_left_comm (chi f (field f j t) u)]
  rw [S_congr aux,S_pick (field_lt f (j+f) t)]
  · rw [ite_eq_left rfl,←mul_assoc,inv_mul_cancel (square_nz f),one_mul];rfl
  · intro u _ h;rw [ite_eq_right h,zero_mul]
def eigen (m f:Nat) (lam:Nat→Nat→F.K) (t:Nat) :=
  S (fun i=>lam i t*frequency f (2*f*i) t) m
theorem weighted_read {m : Nat} (fit : 2*f*m≤n) (lam : Nat → Nat → F.K)
    (outside : ∀ i<m,∀ t v,v<2^n → lam i (update 0 v t)=lam i t)
    (x : Line) (t : Nat) :
    H n 0 (Bare.weighted m f lam x) t = eigen m f lam t * H n 0 x t := by
  simp only [Bare.weighted,Op.sum_map,Op.mul_apply,eigen,S_mul]
  refine S_congr fun i hi=>?_
  have sub : 2*f*i+2*f ≤ n := by rw [←mul_succ];exact le_trans (mul_le_mul_left _ hi) fit
  rw [mul_assoc (lam i t),←K_read sub x t,H_delta,H_delta,S_lmul]
  refine S_congr fun v hv=>?_
  rw [ChargedChart.diag_apply,outside i hi t v hv]
  exact mul_left_comm ..
end Pro9.B10.Sparse
namespace Pro8.Bare
open Pro8.Slab Pro8.Shear Pro8.JointSelector Pro9.B10.Sparse
variable [Venue.Char0]
private theorem H_cancel {n j:Nat}{x y:Line}(h:H n j x=H n j y):x=y:=by
  funext t
  have e:(H n j*H n j) x t=(H n j*H n j) y t:=congrFun (congrArg (H n j) h) t
  simp only [H_square,Op.smul_apply,Op.one_apply,Pi.smul_apply] at e
  exact cancel (square_nz n) e
theorem H_compare {A B:Op} (n:Nat) (h:∀x,H n 0 (A x)=H n 0 (B x)) : A=B := Op.ext fun x=>H_cancel (h x)
theorem K_square (f j : Nat) : K f j * K f j = 1 := by
  refine H_compare (j+2*f) fun x => funext fun t => ?_
  rw [Op.mul_apply,K_read (le_refl _),K_read (le_refl _),←mul_assoc,
    frequency,chi_unit,one_mul,Op.one_apply]

theorem K_commute (f j k : Nat) : Commute (K f j) (K f k) := by
  let n := j+k+2*f
  have a : j+2*f≤n := by omega
  have b : k+2*f≤n := by omega
  refine H_compare n fun x => funext fun t => ?_
  rw [Op.mul_apply,Op.mul_apply,K_read a,K_read b,K_read b,K_read a,mul_left_comm]

end Pro8.Bare
end
section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Ty
open Venue hiding cat
section
variable [E:Venue]
namespace Pro8.CliffordCNOT
open OAI.PowerSaving Bench
open Pro8.WeightedAdjacency
set_option maxHeartbeats 1800000
universe U

variable {ι : Type U} {r : Port}
abbrev matrix (cl : Paint) := a (ary cl)

abbrev Row := WeightedAdjacency.Line

def _root_.Pro8.Slab.Performs (mode : Bool) (cl : Paint) (bank : Bank r ι) (n : ι → Nat)
    (task : ι → Row → Row) (fee : ι → Tape E.K → Nat) :=
  Able mode (bank.comap (Prod.fst : ι × Row → ι)) (p w (ary cl)) (ary cl)
    (fun i=>(n i.1,Tape.tab (2^n i.1) i.2)) (fun i=>Tape.tab (2^n i.1) (task i.1 i.2))
    (fun _=>0) (fun i=>fee i.1 (Tape.tab (2^n i.1) i.2))
def Signed (mode : Bool) (cl : Paint) (bank : Bank r ι) (n : ι → Nat) :=
  Slab.Performs mode cl bank n (fun i => adj (n i) signed)

end Pro8.CliffordCNOT
namespace Pro8.Slab
open OAI.PowerSaving Pro8.WeightedAdjacency Pro8.CliffordCNOT
set_option maxHeartbeats 1500000
universe u

def slice (a n : Nat) (f : Row) (r t : Nat) := f (atCell a n r t)
def answer (a n : Nat) (f : Row) (r : Nat) := adj n signed (slice a n f r)

variable {a n k r t j : Nat}

theorem trunc (j n x : Nat) (hj : j<n) : signed (x%2^n) j = signed x j := by
  unfold signed
  congr 1
  refine Bill.congr_total fun i hi=>?_
  simp [Nat.testBit_mod_two_pow,Nat.lt_trans hi hj]
theorem move (a n r t : Nat) (ht : t<2^n) (j : Nat) (hj : j<n) :
    WeightedAdjacency.flip (atCell a n r t) (a+j) =
      atCell a n r (WeightedAdjacency.flip t j) ∧
      signed (atCell a n r t/2^a) j = signed t j := by
  constructor
  · rw [atCell,high (mod_lt _ (two_pow_pos _)),low ht hj]; rfl
  · rw [atCell,cat_div (mod_lt _ (two_pow_pos _)),←trunc j n _ hj,
      cat,DigitArith.mod_join ht]

def slab (a n : Nat) := S (JordanWigner.generator a) n
theorem on_cell (a r n : Nat) (f : Row) (ht : t<2^n) :
    slab a n f (atCell a n r t) = answer a n f r t := by
  rw [slab,JointSelector.Op.sum_apply,answer,adj]
  refine S_congr fun j hj=>?_
  have h := move a n r t ht j hj
  rw [JordanWigner.apply,h.1,h.2]; rfl
theorem restore (a n : Nat) (f : Row) (j : Nat) :
    answer a n f (row a n j) (col a n j) = slab a n f j := by
  rw [←on_cell a _ n f (col_lt ..),cell_eq]
end Pro8.Slab
namespace Pro8.Orbit
open Pro8.WeightedAdjacency
abbrev Vec := WeightedAdjacency.Line
theorem prefix_mul (x a j : Nat) : signed x a * signed (x/2^a) j = signed x (a+j) := by
  simp only [signed,Bill.append_total,pow_add,Nat.testBit_div_two_pow,Nat.add_comm]
end Pro8.Orbit
namespace Pro8.Slab
open Pro8.CliffordCNOT Shear WeightedAdjacency
omit E in
theorem same_index {f j t v : Nat} (hv : v<2^f) :
    atCell j f (row j f t) v = update j (field f j t ^^^ v) t := by
  have w := mod_lt t (two_pow_pos j)
  rw [change_formula (xor_lt_two_pow (field_lt f j t) hv),←xor_assoc,
    xor_self,zero_xor,atCell,row,cat_div w,cat_mod w,cat,cat]
  ac0
theorem H_row (f j : Nat) (x : Row) (t : Nat) :
    WHT.walshLine f (slice j f x (row j f t)) (col j f t) = H f j x t := by
  rw [WHT.walshLine,H_apply]
  refine S_congr fun v hv => ?_
  rw [slice,same_index hv]
  rfl
variable {ι:Type _} {r:Port}

def Walsh (mode : Bool) (cl : Paint) (bank : Bank r ι) (n fee : ι → Nat) :=
  Performs mode cl bank n (fun i => WHT.walshLine (n i)) (fun i _ => fee i)
end Pro8.Slab
namespace Pro8.PathPaid
open JointSelector Bench
open Pro9.B10.Sparse (Feed Now)
set_option maxHeartbeats 1600000
universe u
variable {ι:Type u} {mode:Bool} {cl:Paint} {r:Port} {bank:Bank r ι}
  {hdr:Ty} {head:ι→hdr.Cell} {N W Z U V:ι→Nat} {A B:ι→Line→Line}

instance (priority := low) : OfNat (ι→Nat) 0 := ⟨fun _=>0⟩
omit E in
@[simp] theorem nil_nat (i:ι) : (0:ι→Nat) i = 0 := rfl

def Stream (mode:Bool) (cl:Paint) (bank:Bank r ι) {hdr:Ty} (head:ι→hdr.Cell)
    (N:ι→Nat) (A:ι→Line→Line) (W Z:ι→Nat) :=
  ∀ ⦃s:Ty⦄ ⦃v:ι×Line→s.Cell⦄ ⦃x:ι×Line→Line⦄ ⦃w z:ι×Line→Nat⦄,
    (antimix mode (bank.comap Prod.fst) (s:=s) v).FreeReads (antimix mode bank head) Prod.fst →
    Feed mode cl (bank.comap Prod.fst) (hdr:=s) v (N ∘ Prod.fst) x w z →
    Feed mode cl (bank.comap Prod.fst) (hdr:=s) v (N ∘ Prod.fst) (fun i=>A i.1 (x i))
      (fun i=>w i+W i.1) (fun i=>z i+Z i.1)
theorem Stream.wire (q:Turn (antimix mode bank head) N cl A) : Stream mode cl bank head N A 0 0 := by
  intro s v x _ _ e f
  obtain ⟨n,k,u,pay,rd⟩:=f
  exact ⟨n,k,u,pay,q (x:=x) ((FreeReads.extend (t:=k) _ u).next e) rd⟩
end Pro8.PathPaid

namespace Pro8.Slab
open Bench
open Pro8.WeightedAdjacency Pro8.CliffordCNOT
set_option maxHeartbeats 1800000
universe u v

variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {k n a : ι → Nat} {fee : ι → Nat}
  {hdr : Ty} {head : ι → hdr.Cell}

open Pro9.B10.Sparse (Feed)
open Pro8.PathPaid (Turn)
open JointSelector (antimix)


theorem rolling {G V:ι→Nat} (task : ι → Row → Row) (dest : ι → Row → Row)
    (eq : ∀ i (x : Row) t, task i (slice (a i) (n i) x (row (a i) (n i) t)) (col (a i) (n i) t) = dest i x t)
    (fit:∀i, SpanFit (a i) (n i) (G i) (V i))
    (ha : (antimix mode bank head).FreeWord fun i=>2^a i)
    (hn : (antimix mode bank head).FreeWord n)
    (hd : (antimix mode bank head).FreeWord fun i=>2^n i)
    (h : Performs mode cl bank n task (fun i _ => fee i))
    : PathPaid.Stream mode cl bank head (fun i=>V i) dest
      (fun i=>V i+G i) (fun i=>G i*fee i) := by
  intro s t v _ _ e input
  obtain ⟨l0,r,y,pay,get⟩:=input
  let a0:=antimix mode (bank.comap Prod.fst) (s:=s) t
  let g0:=FreeReads.extend (t:=r) a0 y
  let b:=a0.extend r y
  let E:=g0.next e
  let len:=l0.transfer g0
  let I := ι × Row
  let F := bank.comap (Prod.fst : I → ι)
  let R (t : I) := G t.1
  let S := FreeReads.scan b R
  let L := ha.transfer E
  let D := hd.transfer E
  have size : b.FreeWord R := (len.div D).congr fun t => by
    rw [Function.comp_apply,id_eq,←(fit t.1).vol,Nat.mul_div_cancel _ (two_pow_pos _)]
  let B := F.comap (During.i (n := R))
  let x (t:I) := slice (a t.1) (n t.1) (v t)
  let y (t:I) j := task t.1 (x t j)
  let out (t:I) j := Tape.tab (2^n t.1) (y t j)
  let panel (t:I) := Tape.tab (R t) (out t)
  let H := FreeReads.scan (b.scan R) (fun e => 2^n e.i.1)
  let rs := size
  let r := scanIndex rs
  let l := L.transfer S
  let d := D.transfer S
  let index := (((r.div l).mul d).transfer H).add (scanIndex d)
  let g := (index.mul (l.transfer H)).add ((r.residue l).transfer H)
  have tab := arrayNow (t := c cl) d (fun e => x e.i e.j)
    (get.transfer (FreeReads.select (f:=fun t:During (fun e : During R => 2^n e.i.1)=>
      ⟨t.i.i,_,cell_lt (fit t.i.i.1) t.i.hj t.hj⟩) (H.next S) g.toMoves))
  have run:=Able.reindex h (fun e : During R=>(e.i.1,x e.i e.j))
  have req := Able.of_can (b := B) (((hn.transfer E).toMoves.transfer S).anyCost.pair tab)
  have done := Able.tab (t := ary cl) (v := out)
    (Wb := fun t _ => 2^n t.1+0) (Zb := fun t _ => 0 + fee t.1)
    (Able.of_can (b := F) rs.toMoves) (req.comp run) rs.small
  let J := FreeReads.extend (t := matrix cl) a0 panel
  let Q := FreeReads.scan (a0.extend (matrix cl) panel) (fun t => V t.1)
  let j := scanIndex (l0.transfer J)
  let lo := ha.transfer (Q.next (J.next e))
  let mid := hd.transfer (Q.next (J.next e))
  let z := j.div lo
  have rd := Can.pick (t := ary cl) (n := fun t : During (fun i : I => V i.1) => R t.i)
    (fun t => out t.i) Can.first.snd
    (((z.div mid).mul lo).add (j.residue lo)).toMoves fun t => row_lt (fit t.i.1) t.hj
  have v := Can.pick (t := c cl) (n := fun t : During (fun i : I => V i.1) => 2^n t.i.1)
    (fun t => y t.i (row (a t.i.1) (n t.i.1) t.j)) rd (z.residue mid).toMoves
    fun t => col_lt (a t.i.1) (n t.i.1) t.j
  refine ⟨l0,matrix cl,panel,pay.save (done.mono (fun t=>?_) (fun _=>by simp [R,Bill.constant])),
    Can.congr v (fun t=>eq _ _ _)⟩
  simp only [Nat.zero_add,Nat.add_zero,Bill.constant,R,
    (fit t.1).vol]
  omega

theorem emit {N W Z:ι→Nat} {A:ι→Row→Row} (hw : Small bank.B N)
    (f : PathPaid.Stream mode cl bank head N A W Z)
    (exit entry : ι→Row→Row:=fun _ x=>x)
    (h:Turn (antimix mode bank head) N cl exit:=by exact .skip)
    (q:Turn (antimix mode bank head) N cl entry:=by exact .skip) :
    MixedLifts.Carries mode cl bank N (hdr:=hdr) head (fun i x=>exit i (A i (entry i x)))
      (fun i=>W i+N i) Z := by
  let F:=bank.comap (Prod.fst : ι×Row→ι)
  let x (i:ι×Row):=Tape.tab (N i.1) i.2
  let v i:=(head i.1,x i)
  let b:=antimix mode F (s:=p hdr (ary cl)) v
  have n:b.FreeWord (N ∘ Prod.fst):=⟨(Can.len Can.second (hw.reindex Prod.fst)).toPoly _,hw.reindex Prod.fst⟩
  have e:b.FreeReads (antimix mode bank head) Prod.fst:=⟨Can.first,Small.self _⟩
  have u:=FreeReads.extend (t:=ary cl) b x
  obtain ⟨_,s,t,pay,rd⟩:=f (s:=p hdr (ary cl)) (v:=v) (w:=0) (z:=0)
    (x:=fun i=>entry i.1 i.2) e ⟨n,ary cl,x,Able.of_can Can.second,q (x:=Prod.snd) (u.next e)
      (PathPaid.lane (x:=Prod.snd) (n.transfer u) Can.second)⟩
  have j:=FreeReads.extend (t:=s) b t
  have g:=h (f:=Prod.fst) (x:=fun i=>A i.1 (entry i.1 i.2)) (j.next e) rd
  exact (pay.save (Able.of_can
    (arrayNow (t:=Ty.c cl) (n.transfer j) (fun i=>exit i.1 (A i.1 (entry i.1 i.2))) g))).mono
      (fun _=>by simp) (fun _=>by simp)

theorem signing (fit : ∀ i, a i+n i≤k i)
    (power : ∀ {j}, (antimix mode bank head).FreeWord j → (∀ i,j i≤k i) →
      (antimix mode bank head).FreeWord fun i=>2^j i)
    (ha : (antimix mode bank head).FreeWord a)
    (hn : (antimix mode bank head).FreeWord n)
    (h : Signed mode cl bank n (fun i _ => fee i))
    : PathPaid.Stream mode cl bank head (fun i=>2^k i)
      (fun i x=>slab (a i) (n i) x) (fun i=>2^k i+rows (k i) (n i)) (fun i=>rows (k i) (n i)*fee i) :=
  rolling (hdr:=hdr) (fun i => adj (n i) WeightedAdjacency.signed) (fun i x => slab (a i) (n i) x)
    (fun i => restore (a i) (n i)) (fun i=>dyadic (fit i)) (power ha fun i=>le_trans (le_add_right ..) (fit i))
    hn (power hn fun i=>le_trans (Nat.le_add_left ..) (fit i)) h

theorem signed (fit : ∀ i, a i+n i≤k i)
    (hw : Small bank.B fun i => 2^k i)
    (power : ∀ {j}, (antimix mode bank head).FreeWord j → (∀ i,j i≤k i) →
      (antimix mode bank head).FreeWord fun i=>2^j i)
    (ha : (antimix mode bank head).FreeWord a)
    (hn : (antimix mode bank head).FreeWord n)
    (h : Signed mode cl bank n (fun i _ => fee i))
    (tail:ι→JointSelector.Op:=fun _=>1)
    (wire:Turn (antimix mode bank head) (fun i=>2^k i) cl (fun i x=>tail i x):=by exact .skip) :
    MixedLifts.Executes mode cl bank (fun i => 2^k i) (hdr := hdr) head
      (fun i => tail i * slab (a i) (n i)) (fun i => 3*2^k i) (fun i => rows (k i) (n i)*fee i) :=
  (emit hw (signing fit power ha hn h) (fun i x=>tail i x) (h:=wire) (q:=.skip)).mono
    (fun i=>by have:=rows_le (k i.1) (n i.1);dsimp;omega) (fun _=>(le_refl _))

end Pro8.Slab

namespace Pro8.PathPaid
open JointSelector Bench
set_option maxHeartbeats 1600000
universe u
variable {ι:Type u} {mode:Bool} {cl:Paint} {r:Port} {bank:Bank r ι}
  {hdr:Ty} {head:ι→hdr.Cell} {N C U W Z:ι→Nat} {A B:ι→Op}

open MixedLifts
variable {V:ι→Nat}
def Page (mode:Bool)(cl:Paint)(bank:Bank r ι){hdr:Ty}(head:ι→hdr.Cell)
    (N:ι→Nat)(A:ι→Op)(C W Z:ι→Nat):Prop:=
  ∃t y,(antimix mode bank head).Moves C t y ∧
    Executes mode cl bank (hdr:=p hdr t) N (fun i=>(head i,y i)) A W Z

theorem Page.emit (x:Page mode cl bank head N A C W Z):
 Executes mode cl bank N head A (fun i=>C i+W i) Z:=
 let ⟨_,_,prep,run⟩:=x
 run.header (Can.id.pair prep)

theorem Turn.toE (len:Small bank.B N) (q:Turn (antimix mode bank head) N cl (fun i x=>A i x)):
 Executes mode cl bank N head A N 0:=
 (Slab.emit len (Stream.wire (bank:=bank) (head:=head) q) (h:=.skip) (q:=.skip)).mono
   (fun _=>by simp) (fun _=>le_refl _)

theorem diff (l:Small bank.B N)(x:Executes mode cl bank N head A U V)
 (y:Executes mode cl bank N head B W Z):
 Executes mode cl bank N head (fun i=>A i-B i) (fun i=>U i+W i+N i) (fun i=>V i+Z i):=by
 have t:=(x.fork y).comp (Able.of_can (scaledAdd (cl:=cl) (b:=⟨_,_,_⟩) (l.reindex Prod.fst)
   Can.one.neg Can.first Can.second))
 refine (t.cong (fun _=>rfl) (fun i=>?_)).mono (fun _=>le_refl _) (fun _=>by simp)
 apply congrArg (Tape.tab _)
 funext j
 change _ + -(1:E.K)*_= _ - _
 rw [sub_eq_add_neg,neg_mul,one_mul]

theorem scale {q:ι→E.K} (l:Small bank.B N) (x:Executes mode cl bank N head A U V)
 (h:(antimix mode bank head).Moves W sc q):
 Executes mode cl bank N head (fun i=>q i • A i) (fun i=>U i+W i+N i) V:=by
 let f:=Prod.fst (α:=ι) (β:=Line)
 let R (i:ι×Line):=(Tape.tab (N i.1) (A i.1 i.2),q i.1)
 let b:=antimix mode (bank.comap f) (s:=p (ary cl) sc) R
 have m:b.FreeWord (N ∘ f):=⟨(Can.len Can.first (l.reindex f)).toPoly _,l.reindex f⟩
 have a:=x.fork (Able.of_can (Can.first.then_do (h.reindex f)))
 have g:=arrayNow (t:=c cl) m (fun i=>q i.1 • A i.1 i.2)
   (Can.first.snd.mul (lane (cl:=cl) (x:=fun i:ι×Line=>A i.1 i.2) m Can.first))
 exact (a.comp (Able.of_can g)).mono (fun _=>le_refl _) (fun _=>by simp)

theorem steerMTurn [Venue.Char0] {Q:ι→Op} (l:Small bank.B N)
 (x:Executes mode cl bank N head A U V) (y:Executes mode cl bank N head B W Z)
 (q:Turn (antimix mode bank head) N cl (fun i x=>Q i x)):
 Executes mode cl bank N head (fun i=>Q i*(B i-(2:E.K)⁻¹ • Path.iter (A i) 2 (B i)))
 (fun i=>4*U i+3*W i+3*N i+4) (fun i=>4*V i+3*Z i):=by
 let F:=bank.comap (Prod.fst : ι×Line→ι)
 let m (i:ι×Line):=N i.1
 let L (i:ι×Line):=B i.1 i.2
 let R (i:ι×Line):=Path.iter (A i.1) 2 (B i.1) i.2
 let s (i:ι×Line):=((head i.1,Tape.tab (m i) i.2),(Tape.tab (m i) (L i),Tape.tab (m i) (R i)))
 let b:=antimix mode F (s:=p (p hdr (ary cl)) (p (ary cl) (ary cl))) s
 have len:b.FreeWord m:=⟨(Can.len Can.second.fst (l.reindex Prod.fst)).toPoly _,l.reindex Prod.fst⟩
 have e:b.FreeReads (antimix mode bank head) Prod.fst:=⟨Can.first.fst,Small.self _⟩
 have t:(b.scan m).Now sc (fun _=> -(2:E.K)⁻¹):=by
   rw [ofNat_eq_natCast 2];exact ((Can.natC 2).inv fun _=>cast_nz.2 (by decide:2≠0)).neg
 let M (i:ι×Line):=(B i.1-(2:E.K)⁻¹ • Path.iter (A i.1) 2 (B i.1)) i.2
 have laneM:(b.scan m).Now (c cl) (fun d=>M d.i d.j):=
   ((lane (x:=L) len Can.second.fst).add (t.mul (lane (x:=R) len Can.second.snd))).congr fun d=>by
     change L d.i d.j + -(2:E.K)⁻¹ * R d.i d.j = L d.i d.j - (2:E.K)⁻¹ * R d.i d.j
     rw [neg_mul,←sub_eq_add_neg]
 have out:=arrayNow (t:=c cl) len (fun i j=>Q i.1 (M i) j) (q (x:=M) e laneM)
 have ev:Executes mode cl bank N head (fun i=>Q i*(B i-(2:E.K)⁻¹ • Path.iter (A i) 2 (B i)))
   (fun i=>2*2*U i+(2+1)*W i+2*(N i+2)+N i) (fun i=>2*2*V i+(2+1)*Z i):=
   (executePair l (WordIn.wc 2) x y).save (Able.of_can out)
 exact ev.mono (fun _=>by dsimp;omega) (fun _=>by dsimp;omega)

theorem steerM [Venue.Char0] (l:Small bank.B N)(x:Executes mode cl bank N head A U V)
 (y:Executes mode cl bank N head B W Z):
 Executes mode cl bank N head (fun i=>B i-(2:E.K)⁻¹ • Path.iter (A i) 2 (B i))
 (fun i=>4*U i+3*W i+3*N i+4) (fun i=>4*V i+3*Z i):=by
 simpa only [one_mul] using
   (steerMTurn (Q:=fun _=>1) l x y (by exact .skip))
end Pro8.PathPaid
end
open OAI.PowerSaving.RAM.Bench
universe u v
section
open Venue
variable [σ:Venue]
namespace Pro8.Bare
open Pro8.JointSelector Pro8.Shear
open Pro8.Slab (H H_apply H_square field_change)
open Pro9.B10.Sparse (square_nz)
noncomputable section

def box (f j : Nat) (A : Op) : Op :=
  ((2:σ.K)^f)⁻¹ • (H f j * A * H f j)

theorem box_read [Venue.Char0] (f j:Nat)(A:Op)(x:Line):
    H f j (box f j A x)=A (H f j x):=by
  funext t
  have u (y:Line):H f j (H f j y) t=(2:σ.K)^f*y t:=by rw [←Op.mul_apply,H_square];rfl
  rw [box,Op.smul_apply,Op.map_smul,Pi.smul_apply,Op.mul_apply,Op.mul_apply,u,←mul_assoc,
      inv_mul_cancel (square_nz f),one_mul]

theorem box_mul [Venue.Char0] (f j : Nat) (A B : Op) :
    box f j A * box f j B = box f j (A*B) := 
  Op.ext fun x=>H_cancel (n:=f) (j:=j) (by simp only [Op.mul_apply,box_read])

theorem box_one [Venue.Char0] (f j : Nat) : box f j 1 = 1 := 
  Op.ext fun x=>H_cancel (n:=f) (j:=j) (by simp only [box_read,Op.one_apply])

theorem box_entry (f j : Nat) (p : Nat → Nat) (A : Nat → Nat) (x : Line) (t : Nat)
    (leg : ∀ u < 2^f, p (update j (field f j t ^^^ u) t) =
      update j (field f j t ^^^ u) (A u))
    (hold : ∀ u < 2^f, field f j (A u) = field f j t) :
    box f j (pull p) x t =
      ((2:σ.K)^f)⁻¹ * S (fun u=>S (fun v=>
        chi f u v * x (update j v (A u))) (2^f)) (2^f) := by
  exact congrArg (((2:σ.K)^f)⁻¹ * ·) (Slab.duplex f j p A x t leg hold)

def cnot (f a b t : Nat) := update a (field f b t) t

theorem K_box (f j : Nat) : K f j = box f (j+f) (pull (cnot f j (j+f))) := by
  refine Op.point fun x t=>?_
  rw [K_apply]
  symm
  refine box_entry f (j+f) _ (fun u => update j u t) x t ?_ ?_
  · intro u hu
    rw [cnot,field_change hu,change_commute]
  · intro u hu
    exact change_other hu (Or.inl (le_refl _)) t

end
end Pro8.Bare
end
namespace Pro8.Bare
noncomputable section

variable [σ:Venue] {mode : Bool} {ι : Type u} {b : Bench mode ι} {k n x y j : ι → Nat}
  {t : Ty}

omit σ in
theorem roomCost (d : Nat) (fit : ∀ i, n i ≤ 2^(k i-k i/4)) :
    Dom (fun i => 2^k i) (fun i => (n i+1)*(k i+2)^d) := by
  let C:=4^d*(d+2)^d
  refine ⟨2*C+1,fun i => ?_⟩
  have h : (k i+2)^d ≤ C*2^(k i/4) := by
    have u:=Nat.pow_le_pow_left (show k i+2 ≤ 4*(k i/4+2) by omega) d
    rw [Nat.mul_pow] at u
    exact le_trans u (by unfold C;rw [Nat.mul_assoc];exact mul_le_mul_left _ (SpinBlock.poly_bound ..))
  have w:=two_pow_pos (k i-k i/4)
  rw [mul_succ,Nat.succ_mul]
  refine Nat.add_le_add (le_trans ?_ (le_add_right ..)) (Nat.succ_pos _)
  calc
    _ ≤ (2*2^(k i-k i/4)) * (C*2^(k i/4)) := Nat.mul_le_mul (by have:=fit i;omega) h
    _ = 2*C*2^(k i-k i/4+k i/4) := by rw [Nat.pow_add];ac0
    _ ≤ 2*C*2^k i := mul_le_mul_left _ (pow_le_pow_right (by decide) (by omega))

theorem pedestal (hn : b.WordIn k n) (f : ι → Nat → t.Cell)
    (cell : (b.scan n).PolyMoves (fun d => k d.i) t fun d => f d.i d.j) :
    ∃ e,b.Moves (fun i=>(n i+1)*(k i+2)^e) (a t) (fun i=>Tape.tab (n i) (f i)) := by
  obtain ⟨d,g⟩ := hn.dry
  obtain ⟨e,q⟩ := cell
  have mk := Can.tab (t := t) (v := f) (uB := fun i _ => (k i+2)^(d+e))
    (PolyCan.up g (le_add_right _ e)) (PolyCan.up q (Nat.le_add_left _ d)) hn.small
  refine ⟨d+e,mk.weaken ⟨2,fun i=>?_⟩⟩
  dsimp only
  rw [Bill.constant,Nat.add_mul,Nat.one_mul]
  have w : 1 ≤ (k i+2)^(d+e) := Nat.pow_pos (by omega)
  have l := mul_le_mul_left (n i) w
  rw [Nat.mul_one] at l
  omega

theorem table (hn : b.WordIn k n) (fit : ∀ i, n i ≤ 2^(k i-k i/4))
    (f : ι → Nat → t.Cell)
    (cell : (b.scan n).PolyMoves (fun d => k d.i) t fun d => f d.i d.j) :
    b.Moves (fun i => 2^k i) (a t) (fun i => Tape.tab (n i) (f i)) := by
  obtain ⟨e,pay⟩ := pedestal (t:=t) hn f cell
  exact pay.weaken (roomCost e fit)

theorem compact (hk : Small b.size (fun i => 2^k i)) (hn : b.WordIn k n)
    (fit : ∀ i, n i≤k i) : b.WordIn k (fun i => 2^n i) :=
  hn.twoPow ((Small.self k).mono fit)
    (hk.mono fun i => pow_le_pow_right (by decide) (fit i))

theorem bitValue (u:b.WordIn k fun i=>x i/2^j i) :
    b.WordIn k (fun i=>if (x i).testBit (j i) then 1 else 0) := by
  exact (u.residue (.wc 2)).congr fun i => by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_true_eq]
    split <;> omega

end
end Pro8.Bare

namespace Pro9.B10.Sparse
open Pro8.Shear
def common (a x y : Nat) := Bill.total (fun j=> if x.testBit j && y.testBit j then 1 else 0) a
theorem chi_common [σ:Venue] (a x y : Nat) : chi a x y = (-1:σ.K)^common a x y := by
  unfold chi common
  induction a with
  | zero=> rw [unit,Bill.Prefix.start,pow_zero]
  | succ a ih=>
    rw [times,ih,Bill.Prefix.step,pow_add]
    split <;> simp [pow_zero,pow_one]
theorem bitBound (p:Nat→Bool) (n:Nat) : Bill.total (fun j=>if p j then 1 else 0) n≤n := by
  induction n with
  | zero=>rw [Bill.Prefix.start]; exact le_refl _
  | succ n ih=>rw [Bill.Prefix.step];split <;> omega

variable [σ:Venue] {mode : Bool} {ι : Type _} {b : Bench mode ι} {a x y : ι → Nat}

theorem commonM {S : ι → Nat} (ha : b.WordIn S a) (hx : b.WordIn S x) (hy : b.WordIn S y)
    (small : Small S a) :
    b.WordIn S (fun i => (common (a i) (x i) (y i))) := by
  let t i j := (x i/2^j,y i/2^j,(common j (x i) (y i)))
  have u (i j) : (t i j).2.2≤j := bitBound _ _
  let T:=p w (p w w)
  refine ⟨(loopPoly (t:=T) ha small t
    ((hx.dry.pair (hy.dry.pair (Can.wc 0))).congr fun _=>by simp [t,common,Bill.Prefix.start]) ?_).snd.snd,
    ha.small.mono fun i=>u i _⟩
  have z:=PolyMoves.token (t:=T) b a S t
  let L:=(b.climbs a T t).WordIn (fun i=>S i.i)
  have l:L (fun i=>x i.i/2^i.j):=⟨z.fst,(hx.small.reindex During.i).div⟩
  have r:L (fun i=>y i.i/2^i.j):=⟨z.snd.fst,(hy.small.reindex During.i).div⟩
  have c:L (fun i=>(t i.i i.j).2.2):=⟨z.snd.snd,(ha.small.reindex During.i).mono fun i=>le_trans (u _ _) (le_of_lt i.hj)⟩
  have v:=(Pro8.Bare.bitValue l).mul (Pro8.Bare.bitValue r)
  exact ((l.div (.wc 2)).dry.pair ((r.div (.wc 2)).dry.pair (c.add v).dry)).congr fun i=>by
    simp only [t,Nat.pow_succ,Nat.div_div_eq_div_mul,common,Bill.Prefix.step]
    cases (x i.i).testBit i.j <;> cases (y i.i).testBit i.j <;> rfl
end Pro9.B10.Sparse

namespace Pro8
open Pro8.WeightedAdjacency Pro8.Match Pro8.Bare
noncomputable section

variable [σ:Venue] {mode : Bool} {ι : Type u} {b : Bench mode ι} {H F k n x y j : ι → Nat}

namespace Tree

theorem sign_at (hn : b.WordIn k n) : b.PolyMoves k sc (fun i => (-1)^(n i)) := by
  refine (PolyCan.branch (hn.residue (.wc 2)).dry Can.one (PolyCan.neg Can.one)).congr fun i=>?_
  rw [←Match.parity]
  rcases Nat.mod_two_eq_zero_or_one (n i) with e|e <;> simp [e,pow_one,pow_zero]
omit σ in
theorem count_div (x p d:Nat) : countBits x p + countBits (x/2^p) d = countBits x (p+d) := by
  simp only [countBits,Bill.append_total,Nat.testBit_div_two_pow,Nat.add_comm]
omit σ in
theorem count_mod (x p a:Nat) : countBits (x%2^a) p = countBits x (min p a) := by
  unfold countBits
  induction p with
  | zero=>rw [Nat.zero_min,Bill.Prefix.start,Bill.Prefix.start]
  | succ p ih=>
    rw [Bill.Prefix.step,ih,Nat.testBit_mod_two_pow]
    by_cases h:p<a
    · rw [Nat.min_eq_left (le_of_lt h),Nat.min_eq_left h,Bill.Prefix.step];simp [h]
    · have y:=Nat.le_of_not_lt h
      rw [min_eq_right y,min_eq_right (by omega)];simp [h]
theorem phase_at (hn : b.WordIn k n) : b.PolyMoves k sc (fun i => phase (n i)) :=
  sign_at (hn.div (.wc 2))
end Tree
theorem Bare.doubling {f:ι→Nat} (hf:b.FreeWord f) :
    b.Moves f sc (fun i=>(2:σ.K)^f i) := by
  refine sweep (t:=sc) hf (fun _ j=>(2:σ.K)^j) (Can.one.congr fun _=>(pow_zero _).symm) ?_
  intro _ _ _ _ v
  exact (v.add v).congr fun _=>by rw [pow_succ,mul_comm,twomul]

theorem Bare.ratio [Venue.Char0] {f:ι→Nat} (hf:b.FreeWord f) :
    b.Moves f sc (fun i=>((2:σ.K)^f i)⁻¹) :=
  (doubling hf).inv fun _=>Pro9.B10.Sparse.square_nz _

namespace SpinBlock
open Pro8.Tree
def part (k : Nat) := (k+3)/4
def window (k : Nat) := part k + part k
omit σ in
theorem cover (k:Nat):part k≤k ∧ k≤window k+window k ∧ window k≤k+1:=by
  unfold window part;omega
abbrev toolsTy := p w (p (a w) (a (p w w)))
def item (d n z:Nat) := (countBits z n,(z/d ^^^ z)%d)
def tools (k : Nat) : toolsTy.Cell :=
  (2^part k,Tape.tab (k+1) (2^·),Tape.tab (2^window k) (item (2^part k) (window k)))

theorem prepare (hk : b.FreeWord k) (hw : Small b.size (fun i => 2^k i)) :
    b.Moves (fun i => 2^k i) toolsTy (fun i => tools (k i)) := by
  let K i:=k i+1
  have a1:b.WordIn k K:=(hk.add (.wc 1)).grain _
  have s:Small b.size (fun i=>2^K i):=by simp only [K,Nat.pow_succ];exact hw.mul (Small.const _ 2)
  have pay:=poly_under (tabPoly (t:=w) a1 ((Small.self _).add (.const _ 1)) (fun _ j=>2^j)
    (compact (hw.reindex During.i) (scanIndex a1) fun i=>Nat.le_of_lt_succ i.hj).dry)
  have m:b.FreeWord (fun i=>part (k i)):=(hk.add (.wc 3)).div (.wc 4)
  have l i:=(cover (k i)).1
  let W i:=2^part (k i)
  let V (i:ι):=Tape.tab (K i) (2^·)
  let c:=b.extend (a w) V
  have E:=FreeReads.extend (t:=a w) b V
  have v:c.FreeWord W:=⟨Can.pick (t:=w) (n:=K) (fun _ j=>2^j) Can.second (m.transfer E).dry
    (fun i=>Nat.lt_succ_of_le (l i)),hw.mono fun i=>pow_le_pow_right (by decide) (l i)⟩
  have e:=(FreeReads.extend (t:=w) c W).next E
  have u:(c.extend w W).FreeWord W:=⟨Can.second.toPoly _,v.small⟩
  refine pay.bind (v.toMoves.anyCost.bind (Can.second.pair (Can.first.snd.pair ?_)))
  have z:=(m.add m).transfer e
  have fit i:=(cover (k i)).2.2
  have cost : Dom (fun i=>2^k i) (fun i=>2^K i):=⟨2,fun i=>by dsimp [K]; rw [Nat.pow_succ];omega⟩

  refine (doublingTable (t:=p w w) (f:=fun i=>item (W i)) z
    (s.mono fun i=>pow_le_pow_right (by decide) (fit i))
    ((Can.wc 0).pair (Can.wc 0) |>.congr fun _=>by simp [item,countBits,Bill.Prefix.start]) ?_).weaken
      (Dom.trans cost (Dom.of_le fun i=>pow_le_pow_right (by decide) (fit i)))
  intro κ q v g j r t x y
  have D:=u.transfer g
  have C:q.FreeWord (fun i=>countBits (r i/2) (j i)):=
    ⟨y.fst.toPoly _,t.small.mono fun i=>Pro9.B10.Sparse.bitBound _ _⟩
  have X:q.FreeWord (fun i=>((r i/2/W (v i)) ^^^ (r i/2))%W (v i)):=
    ⟨y.snd.toPoly _,D.small.mono fun _=>le_of_lt (mod_lt _ (two_pow_pos _))⟩
  have Y:=(((x.div D).add x).residue (.wc 2)).add ((WordIn.wc 2).mul X)
  refine ((C.add (x.residue (.wc 2))).toMoves.pair (Y.residue D).toMoves).congr fun i=>?_
  apply Prod.rEq
  · change countBits (r i/2) (j i)+r i%2=countBits (r i) (j i+1)
    rw [Nat.add_comm (j i) 1,←count_div,Nat.add_comm]
    congr 1
    simp [countBits,Bill.Prefix.start,Bill.Prefix.step,Nat.testBit_eq_decide_div_mod_eq]
    split <;> omega
  change _ = (r i/W (v i) ^^^ r i)%W (v i)
  rw [CodedWalsh.xor_bit (r i/W (v i)) (r i),←add_mod, Nat.div_div_eq_div_mul,
    Nat.div_div_eq_div_mul, Nat.mul_comm 2 (W (v i))]
  rw [add_mod, Nat.mul_mod, Nat.mod_mod,←Nat.mul_mod,←add_mod]

variable {κ : Type v} {d : Bench mode κ} {φ : κ → ι}
structure Ready (b : Bench mode ι) (k : ι → Nat) : Prop where
  hw : Small b.size (fun i => 2^k i)
  data : b.Now toolsTy (fun i => tools (k i))

namespace Ready
variable (q : Ready b k)
include q

theorem transfer (read : d.FreeReads b φ) : Ready d (fun t => k (φ t)) :=
  ⟨(q.hw.reindex φ).trans read.covers,q.data.transfer read⟩

theorem pair {S} (hx : b.WordIn S x) (h : ∀ i, x i<2^window (k i)) :
    b.PolyMoves S (p w w) (fun i=>item (2^part (k i)) (window (k i)) (x i)) :=
  Can.pick (t:=p w w) (n:=fun i=>2^window (k i)) (fun i=>item (2^part (k i)) (window (k i))) (q.data.snd.snd.toPoly S) hx.dry h

theorem power {S} (hj : b.WordIn S j) (lt : ∀ i, j i≤k i) : b.WordIn S (fun i => 2^j i) :=
  ⟨((q.data.snd.fst.toPoly S).look hj.dry).congr fun i=>by
    simp [tools,Tape.look_tab,Nat.lt_succ_of_le (lt i)],q.hw.mono fun i=>pow_le_pow_right (by decide) (lt i)⟩

theorem clip {S} (hx : b.WordIn S x) (h : ∀ i,x i<2^window (k i)) :
    b.WordIn S (fun i=>countBits (x i) (window (k i))) :=
  ⟨(q.pair hx h).fst,q.hw.mono fun i=>by
    exact le_trans (Pro9.B10.Sparse.bitBound _ _) (le_trans
      (cover _).2.2 Nat.lt_two_pow_self)⟩

theorem interval {l r : ι→Nat} (hx:b.WordIn k x)
    (p:b.WordIn k fun i=>2^l i) (z:b.WordIn k fun i=>2^r i)
    (lt:∀i,l i≤r i) (d:∀i,r i≤window (k i)) :
    b.WordIn k (fun i=>flag (l i) (r i) (x i)) := by
  have a:=q.clip ((hx.residue z).div p) fun i=>Nat.lt_of_le_of_lt (Nat.div_le_self ..)
    (lt_of_lt_of_le (mod_lt _ (two_pow_pos _)) (pow_le_pow_right (by decide) (d i)))
  refine (a.residue (.wc 2)).congr fun i=>?_
  have u:=count_div (x i%2^r i) (l i) (window (k i))
  rw [count_mod,count_mod,Nat.min_eq_left (lt i),min_eq_right (le_trans (d i) (Nat.le_add_left ..))] at u
  rw [flag,←u,←Nat.add_assoc,←Nat.two_mul,Nat.add_comm (2*_),
    Nat.add_mul_mod_self_left]

theorem stripe : b.FreeWord (fun i=>2^part (k i)) :=
  ⟨q.data.fst.toPoly _,q.hw.mono fun _=>pow_le_pow_right (by decide) (cover _).1⟩

theorem population (hx : b.FreeWord x) (hj : b.FreeWord j) (lt : ∀ i, j i≤k i) :
    b.FreeWord (fun i => countBits (x i) (j i)) := by
  let d i := window (k i)
  have u : b.FreeWord (fun i=>2^d i) :=
    (q.stripe.mul q.stripe).congr fun i=>(Nat.pow_add ..).symm
  have r := hx.residue (q.power hj lt)
  have lim i:=le_trans (lt i) (cover (k i)).2.1
  have a := q.clip (r.residue u) fun _ => mod_lt _ (two_pow_pos _)
  have c := q.clip (r.div u) fun i => by
    rw [Nat.div_lt_iff_lt_mul (two_pow_pos _),←Nat.pow_add]
    exact lt_of_lt_of_le (mod_lt _ (two_pow_pos _))
      (pow_le_pow_right (by decide) (lim i))
  exact (a.add c).congr fun i=>by
    rw [count_mod,Nat.min_self,count_div,count_mod,min_eq_right (lim i)]

theorem phase (hx : b.FreeWord x) (hj : b.FreeWord j) (lt : ∀ i, j i≤k i) :
    b.Now sc (fun i => signed (x i) (j i)) := by
  obtain ⟨_,h⟩ := sign_at (q.population hx hj lt)
  exact Can.weaken h (Dom.const _ _)
end Ready
end SpinBlock
end
end Pro8
namespace Pro8.Hinge
section
variable {h n:Nat}{X:Nat→Nat}
def comb (a:Nat) (X:Nat→Nat):Nat→Nat
 |0=>0
 |n+1=>comb a X n ^^^ (if a.testBit n then X n else 0)
theorem combL (u:∀i<n,X i<2^h) (x:Nat):comb x X n<2^h:=by
 induction n with
 |zero=>exact two_pow_pos _
 |succ n ih=>
   rw [comb]
   exact Nat.xor_lt_two_pow (ih fun i l=>u i (by omega)) (by split;exact u n (by omega);exact two_pow_pos _)
end
end Pro8.Hinge
namespace Pro8.Label.Motion
open Nat (lt_succ_of_lt ne_of_gt testBit_xor)
open WeightedAdjacency renaming flip → tog
abbrev pulse (v:Nat→Nat) (s:Nat):=Hinge.comb s v

section
theorem toggle (v : Nat → Nat) (s j n : Nat) :
    pulse v (tog s j) n = pulse v s n ^^^ if j<n then v j else 0 := by
  induction n with
  | zero => simp [pulse,Hinge.comb]
  | succ d ih =>
    unfold pulse at *
    rw [Hinge.comb,Hinge.comb,ih]
    rcases Nat.lt_trichotomy j d with a|rfl|a
    · simp only [WeightedAdjacency.flip,testBit_xor,Nat.testBit_two_pow,
        Nat.ne_of_lt a,decide_false,Bool.xor_false,ite_eq_left a,ite_eq_left (lt_succ_of_lt a)]
      ac0
    · cases hs : s.testBit j <;> simp [WeightedAdjacency.flip,testBit_xor,hs,Nat.xor_assoc]
    · simp [WeightedAdjacency.flip,testBit_xor,ne_of_gt a,Nat.not_lt.mpr (le_of_lt a),
        Nat.not_lt.mpr a]
end
end Pro8.Label.Motion
namespace Pro8.Shear
noncomputable section

variable [σ:Venue] {mode : Bool} {ι : Type u} {κ : Type v} {b : Bench mode ι} {d : Bench mode κ}
  {H F x y : ι → Nat} {φ : κ → ι}

omit σ in
private theorem carry (x y : Nat) : x+y = (x ^^^ y) + 2*(x &&& y) := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    by_cases a : x=0
    · simp [a]
    have r := ih (x/2) (by omega) (y/2)
    have e := Nat.mod_add_div (x &&& y) (2^1)
    rw [Nat.and_mod_two_pow,Nat.and_div_two_pow,Nat.pow_one] at e
    rw [CodedWalsh.xor_bit]
    have z : (x%2+y%2)%2+2*(x%2 &&& y%2)=x%2+y%2:=by
      rcases Nat.mod_two_eq_zero_or_one x with u|u <;>
        rcases Nat.mod_two_eq_zero_or_one y with v|v <;> rw [u,v] <;> decide
    omega

private def Grid (b : Bench mode ι) (d : ι → Nat) := ∀ {x y : ι → Nat},
  b.FreeWord x → b.FreeWord y → (∀ i, x i<2^d i) → (∀ i, y i<2^d i) →
  b.FreeWord (fun i => x i ^^^ y i)

private theorem doubleGrid (d : b.FreeWord (fun i => 2^F i)) (s : Grid b F) :
    Grid b (fun i => F i+F i) := by
  intro x y a c hx hy
  have high {z : ι → Nat} (h : ∀ i, z i < 2^(F i+F i)) (i : ι) :
      z i/2^F i<2^F i := Nat.div_lt_of_lt_mul (by rw [←Nat.pow_add];exact h i)
  have u := s (a.residue d) (c.residue d) (fun _ => mod_lt _ (two_pow_pos _))
    (fun _ => mod_lt _ (two_pow_pos _))
  have v := s (a.div d) (c.div d) (high hx) (high hy)
  exact (u.add (d.mul v)).congr fun i => by
    rw [←Nat.xor_mod_two_pow,←Nat.xor_div_two_pow,Nat.mod_add_div]

structure Ready (b : Bench mode ι) (H F : ι → Nat) : Prop extends tools : SpinBlock.Ready b H where
  fit : ∀ i, 4*F i ≤ H i
  f : b.FreeWord F

theorem dock {S z : ι→Nat} (r:SpinBlock.Ready b H) (a:b.WordIn S x) (c:b.WordIn S y)
    (step:∀ {B:Bench mode ι}, B.FreeWord (fun i=>2^SpinBlock.part (H i)) →
      Grid B (fun i=>SpinBlock.window (H i)) → B.FreeWord x → B.FreeWord y → B.FreeWord z) :
    b.WordIn S z := by
  let d i := SpinBlock.part (H i)
  let u i:=(x i,y i)
  let B:=b.extend (p w w) u
  have z:SpinBlock.Ready B H:=r.transfer (FreeReads.extend (t:=p w w) b u)
  have size:=z.stripe
  have one : Grid B d := by
    intro X Y u v p r
    have ix := (u.mul size).add v
    have z := z.pair ix fun i=>by
      rw [SpinBlock.window,Nat.pow_add]
      exact DigitArith.lt_join (p i) (r i)
    exact ⟨(z.snd.congr fun i=>by
      dsimp only [SpinBlock.item]; rw [Nat.xor_mod_two_pow, DigitArith.div_join (r i),DigitArith.mod_join (r i),mod_eq_of_lt (p i)]),
      size.small.mono fun i => le_of_lt (xor_lt_two_pow (p i) (r i))⟩
  have g:=step size (doubleGrid size one) ⟨Can.second.fst,a.small⟩ ⟨Can.second.snd,c.small⟩
  exact ⟨(Can.id.pair (a.dry.pair c.dry)).pipe (g.grain S).dry,g.small⟩

variable (q : Ready b H F)
include q

theorem Ready.link (E : d.FreeReads b φ) :
    Ready d (fun i => H (φ i)) (fun i => F (φ i)) :=
  ⟨q.tools.transfer E,fun i => q.fit (φ i),q.f.transfer E⟩

theorem Ready.power : b.FreeWord (fun i => 2^F i) :=
  q.tools.power q.f fun i => by have := q.fit i; omega

theorem Ready.xor {S:ι→Nat} (a : b.WordIn S x) (c : b.WordIn S y)
    (hx : ∀ i, x i < 2^H i) (hy : ∀ i, y i < 2^H i) :
    b.WordIn S (fun i => x i ^^^ y i) := by
  let d i := SpinBlock.part (H i)
  refine dock q.tools a c fun size h u v=>?_
  have D := (size.mul size).congr fun i => (Nat.pow_add 2 (d i) (d i)).symm
  have fit (i : ι) := pow_le_pow_right (by decide : 0<2)
    (SpinBlock.cover (H i)).2.1
  exact doubleGrid D h u v (fun i => lt_of_lt_of_le (hx i) (fit i))
    (fun i => lt_of_lt_of_le (hy i) (fit i))

theorem Ready.read {N J:ι→Nat} (n:b.FreeWord N) (j:b.FreeWord J)
    (h:∀i,N i≤H i) (p:∀i,J i≤H i) (a:b.FreeWord x) :
    b.FreeWord (fun i=>field (N i) (J i) (x i)) :=
  (a.div (q.tools.power j p)).residue (q.tools.power n h)
theorem Ready.bit {J:ι→Nat} (a:b.FreeWord x) (j:b.FreeWord J)
    (h:∀i,J i≤H i) : b.FreeWord (fun i=>if (x i).testBit (J i) then 0 else 1) :=
  ((WordIn.wc 1).sub (Bare.bitValue (a.div (q.tools.power j h)))).congr fun _=>by split <;> rfl
theorem Ready.chiNow {J:ι→Nat} (a:b.FreeWord x) (c:b.FreeWord y) (j:b.FreeWord J)
    (p:∀i,x i<2^J i) (r:∀i,y i<2^J i) (fit:∀i,J i≤H i) :
    b.Now sc (fun i=>chi (J i) (x i) (y i)) := by
  have h i:=pow_le_pow_right (by decide:0<2) (fit i)
  have t:=q.xor a c (fun i=>lt_of_lt_of_le (p i) (h i)) (fun i=>lt_of_lt_of_le (r i) (h i))
  refine (q.tools.phase (((a.add c).sub t).div (.wc 2)) j fit).congr fun i=>?_
  rw [carry,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide),WeightedAdjacency.signed,
    Pro9.B10.Sparse.chi_common,Pro9.B10.Sparse.common]
  simp only [Nat.testBit_and]
theorem Ready.comb {N:ι→Nat} {W:ι→Nat→Nat} (n:b.FreeWord N) (s:b.FreeWord x)
    (u:∀i,N i≤H i) (bound:∀i j,j<N i→W i j<2^H i)
    (mask:(b.scan N).PolyMoves (fun i=>H i.i) w fun i=>W i.i i.j):
    b.PolyMoves H w (fun i=>Hinge.comb (x i) (W i) (N i)):=by
  let X i:=Hinge.comb (x i) (W i)
  refine loopPoly (t:=w) (n.grain _) ((Small.self _).mono u) X ((Can.wc 0).toPoly _) ?_
  let E:=FreeReads.climbs (t:=w) b N X
  have z:=q.link E
  have j:=climbIndex (t:=w) n X
  have l (t:During N):X t.i t.j<2^H t.i:=
    Hinge.combL (fun i h=>bound _ i (Nat.lt_trans h t.hj)) _
  have y (t:During N):W t.i t.j<2^H t.i:=bound _ _ t.hj
  have sum:=(tokenNow (t:=w) b N X).toPoly (fun i=>H i.i)
  have hit:=(z.bit (s.transfer E) j (fun t=>le_trans (le_of_lt t.hj) (u _))).grain (fun t=>H t.i)
  have step:=z.xor (S:=fun t=>H t.i) (x:=fun t=>X t.i t.j) (y:=fun t=>W t.i t.j)
    ⟨sum,z.hw.mono fun t=>le_of_lt (l t)⟩
    ⟨mask.transfer (E.select (f:=id) j.toMoves),z.hw.mono fun t=>le_of_lt (y t)⟩ l y
  exact (hit.dry.branch step.dry sum).congr fun t=>by
    unfold X;conv=>rhs;rw [Hinge.comb]
    cases (x t.i).testBit t.j <;> simp
end
end Pro8.Shear

namespace Pro8.Bare
open Pro8.JointSelector Pro8.Shear
open Pro8.MixedLifts (Executes)
noncomputable section

variable [σ:Venue] {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.Cell} {N : ι → Nat} {A B : ι → Op}
  {f g : ι → Nat} {pos : ι → Nat → Nat} {gain : ι → JointSelector.Line}
  {b : Bench mode ι} {j x y : ι → Nat}

theorem rebase {v : ι → Nat × σ.K} (l : b.FreeWord y) (j : b.FreeWord x)
    (pick : b.Now (p w sc) v) (low : ∀ i,(v i).1<y i) :
    b.Now (p w sc) (fun i=>((v i).1+y i*(x i/y i),(v i).2)) :=
  let h := l.mul (j.div l)
  (pick.pair h.toMoves).then_do ((Can.first.fst.wadd Can.second
    ((l.small.mono fun i=>le_of_lt (low i)).add h.small)).pair Can.first.snd)

abbrev chain := @CodedOrbit.compose

theorem cnot_read {a b' : ι → Nat} (q : Ready b g f)
    (ha : b.FreeWord a) (hb : b.FreeWord b') (ax : ∀ i, a i+f i≤g i) (bx : ∀ i, b' i≤g i)
    (hx : b.FreeWord x) (lt : ∀ i,x i<2^g i) : b.FreeWord (fun i => cnot (f i) (a i) (b' i) (x i)) :=
  q.xor hx ((q.read q.f hb (fun i=>by have:=q.fit i;omega) bx hx).mul (q.tools.power ha fun i=>Nat.le_of_add_right_le (ax i)))
    lt fun i=>mask_below (field_lt ..) (ax i)

end
end Pro8.Bare
namespace Pro8.Orbit
noncomputable section
def standard [σ:Venue] (n:Nat) := S JordanWigner.gamma n
end
end Pro8.Orbit
section
variable [σ:Venue]
open Pro8.JointSelector Pro8.Bare Pro8.Shear Pro8.ChargedChart
namespace Pro8.Hinge
open Nat Slab
section
omit σ
def chunk (h x i:Nat):=field h (h*i) x
def pack (h n:Nat) (X:Nat→Nat):=Bill.total (fun i=>2^(h*i)*X i) n
variable {h n j:Nat} {X:Nat→Nat}
theorem bound (u:∀i,X i<2^h) (n:Nat):pack h n X<2^(h*n):=by
 induction n with
 |zero=>simp [pack,Bill.Prefix.start]
 |succ n ih=>
  rw [pack,Bill.Prefix.step,←pack,mul_succ,Nat.add_comm (h*n),Nat.pow_add,←div_lt_iff_lt_mul (two_pow_pos _),
   add_mul_div_left _ _ (two_pow_pos _),div_eq_of_lt ih,Nat.zero_add]
  exact u _
theorem take (u:∀i,X i<2^h) (e:j<n):chunk h (pack h n X) j=X j:=by
 induction n with
 |zero=>omega
 |succ n ih=>
  rw [pack,Bill.Prefix.step,←pack]
  by_cases v:j=n
  · subst j
    rw [chunk,field,add_mul_div_left _ _ (two_pow_pos _),div_eq_of_lt (bound u n),Nat.zero_add,mod_eq_of_lt (u n)]
  have p:j<n:=by omega
  have t:=mul_le_mul_left h p
  rw [mul_succ] at t
  rw [chunk,←field_trunc t,add_mul_mod_self_left,mod_eq_of_lt (bound u n)]
  exact ih p
end
theorem splitChi (a w x y:Nat):chi (a*w) x y=P (fun i=>chi a (chunk a x i) (chunk a y i)) w:=by
 induction w with
 |zero=>rw [Nat.mul_zero];rfl
 |succ w ih=>rw [mul_succ,chi_div,times,ih,chunk,chunk,field,field,chi_trunc,chi_swap a _ (_%_),chi_trunc,chi_swap a]
section
omit σ
variable {i j h x L:Nat}
theorem _root_.Pro8.Walk.low (p:x<2^(L*h)) (i:Nat) (l:j<h) :
 chunk L (i*2^(L*h)+x) j=chunk L x j:=by
 have u:=mul_le_mul_left L l
 rw [mul_succ] at u
 rw [chunk,←field_trunc u,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt p];rfl

theorem _root_.Pro8.Walk.high (p:x<2^(L*h)) (hi:i<2^L) :
 chunk L (i*2^(L*h)+x) h=i:=by
 rw [chunk,field,DigitArith.div_join p,Nat.mod_eq_of_lt hi]
end
theorem tensor (h n:Nat)(f:Nat→Nat→σ.K):
 S (fun x=>P (fun j=>f j (chunk h x j)) n) (2^(h*n))=P (fun j=>S (f j) (2^h)) n:=by
 induction n with
 |zero=>simp [Nat.mul_zero,unit,next,start,plus_zero]
 |succ n ih=>
  rw [mul_succ,Nat.add_comm (h*n),Nat.pow_add,blocks,times,←ih,S_lmul]
  refine S_congr fun x hx=>?_
  rw [S_mul]
  refine S_congr fun y hy=>?_
  rw [times,Pro8.Walk.high hy hx]
  apply congrArg (·*_)
  exact P_congr fun j hj=>congrArg _ (Pro8.Walk.low hy x hj)
end Pro8.Hinge
set_option maxRecDepth 4096
namespace Pro9.B10.Sparse.Rails

def cross (f x j:Nat):=field f (2*f*j+f) x + 2^f*field f (2*f*j) x
def swap (f m x:Nat):=Pro8.Hinge.pack (2*f) m (cross f x)
def wave (f m x:Nat):=P (fun j=>frequency f (2*f*j) x) m
end Pro9.B10.Sparse.Rails
namespace Pro8.Label
open Pro9.B10.Sparse.Rails
theorem foldedK (g a : Nat) (x : Line) (t : Nat) :
    K g a x t = ((2:σ.K)^g)⁻¹ * S (fun v=>wave g 1 v * x (update a v t)) (2^(2*g)) := by
  rw [K_apply,Nat.two_mul,Slab.unroll,S_comm]
  refine congrArg _ (S_congr fun v hv => S_congr fun u hu => ?_)
  have join : update a (u+2^g*v) t = update (a+g) v (update a u t) := by
    have e : u+2^g*v=v*2^g ^^^ u := by
      simpa [update,field,Nat.mod_one,Nat.mul_div_cancel v (two_pow_pos g)] using
        (change_formula hu 0 (v*2^g)).symm
    rw [e,←change_join]
    simp only [update,Nat.pow_add,Nat.mul_comm (2^a) (2^g),Nat.mul_assoc]
  simp [join,wave,times,unit,Pro9.B10.Sparse.frequency,field,one_mul,
    Nat.add_mul_mod_self_left,mod_eq_of_lt hu,
    mod_eq_of_lt hv,Nat.add_mul_div_left _ _ (two_pow_pos _),
    div_eq_of_lt hu]

end Pro8.Label
section
open Nat (add_mul_div_left add_mul_mod_self_left div_one mod_add_div two_mul xor_zero)
set_option maxRecDepth 4096
namespace Pro8.Match
def sheet (m f x : Nat) := P (fun i=>Pro9.B10.Sparse.frequency f (2*f*i) x) m

variable {f j k p q m i u v : Nat}

omit σ in
theorem bit_eq (j p x : Nat) : WeightedAdjacency.flip x (j+p) = update j (2^p) x := by
  rw [WeightedAdjacency.flip, Nat.add_comm j, Nat.pow_add, update]

omit σ in
theorem block_gap {i b : Nat} (h : i ≠ b) (f : Nat) :
    2*f*i + 2*f ≤ 2*f*b ∨ 2*f*b + 2*f ≤ 2*f*i := by
  rw [←mul_succ, ←mul_succ]
  exact (show i<b ∨ b<i by omega).imp (mul_le_mul_left _) (mul_le_mul_left _)

theorem sheet_unit (m f x : Nat) : sheet m f x * sheet m f x = 1 := by
  rw [sheet,←P_mul]
  exact Eq.trans (P_congr fun _ _=>chi_unit ..) (P_one m)

end Pro8.Match
namespace Pro8.Tree
omit σ in
theorem block_fit {m f i : Nat} (hi : i<m) : 2*f*i+2*f ≤ 2*f*m := by
  rw [←mul_succ]
  exact mul_le_mul_left _ hi

end Pro8.Tree
namespace Pro9.B10.Sparse
theorem frequency_low {n j f : Nat} (fit : j+2*f≤n) (t : Nat) :
    frequency f j (t%2^n) = frequency f j t := by
  rw [frequency,frequency,Pro8.Shear.field_trunc (by omega),Pro8.Shear.field_trunc (by omega)]

end Pro9.B10.Sparse

namespace Pro9.B10.Sparse.Rails
open Pro8.Hinge Pro8.Slab
omit σ in
theorem cross_lt (f x j:Nat):cross f x j<2^(2*f):=by
  rw [cross,Nat.two_mul f,Nat.pow_add,Nat.add_comm,Nat.mul_comm (2^f)]
  exact DigitArith.lt_join (field_lt ..) (field_lt ..)
omit σ in
theorem swap_lt (f m t:Nat):swap f m t<2^(2*f*m):=bound (cross_lt f t) _
theorem centered (f m x y:Nat):
    wave f m (swap f m x ^^^ y)=wave f m x*wave f m y*chi (2*f*m) x y:=by
  rw [wave,wave,wave,splitChi,←P_mul,←P_mul]
  refine P_congr fun j hj=>?_
  let k:=2*f*j
  have e:=take (cross_lt f x) hj
  change field (2*f) k (swap f m x)=_ at e
  have l:=congrArg (field f 0) e
  have h:=congrArg (field f f) e
  have d:=field_lt f (2*f*j+f) x
  rw [nest (by omega),Nat.add_zero,cross] at l
  rw [nest (by omega),cross] at h
  conv at l => rhs; rw [field,Nat.pow_zero,div_one,add_mul_mod_self_left,mod_eq_of_lt d]
  conv at h => rhs; rw [field,add_mul_div_left _ _ (two_pow_pos _),div_eq_of_lt d,Nat.zero_add,mod_eq_of_lt (field_lt ..)]
  have g (a b:Nat):chi a (x/2^b%2^a) (y/2^b%2^a)=chi a (x/2^b) (y/2^b):=by
    rw [chi_trunc,chi_swap,chi_trunc,chi_swap]
  have c:chi (2*f) (chunk (2*f) x j) (chunk (2*f) y j)=
      chi f (field f k x) (field f k y)*chi f (field f (k+f) x) (field f (k+f) y):=by
    unfold chunk field k
    rw [g,g,g,Nat.pow_add,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,Nat.two_mul,chi_div]
  have X (a b j:Nat):field f j (a^^^b)=field f j a^^^field f j b:=by
    rw [field,Nat.xor_div_two_pow,Nat.xor_mod_two_pow];rfl
  rw [c,frequency,frequency,frequency,X,X,l,h,chi_xor,chi_swap _ (_^^^_),chi_swap _ (_^^^_),chi_xor,chi_xor,
    chi_swap f (field f (k+f) y) (field f k y),chi_swap f (field f (k+f) y) (field f (k+f) x)]
  unfold k
  ac0
theorem wave_sq (f m t : Nat) : wave f m t * wave f m t=1 := by
  exact Pro8.Match.sheet_unit ..

end Pro9.B10.Sparse.Rails
namespace Pro8.Label
open Pro9.B10.Sparse (frequency frequency_low)
open Pro9.B10.Sparse.Rails
def railSign (m g l : Nat) (t : Nat) := wave g m (field (2*g*m) l t)

def mirror (D y : Nat) := y / 2^(D/2) % 2^(D/2) + 2^(D/2)*(y % 2^(D/2))

omit σ in
private theorem mirror_eq (g y : Nat) : mirror (2*g) y = swap g 1 y := by
  simp [mirror,swap,Hinge.pack,Bill.Prefix.step,Bill.Prefix.start,cross,field]

omit σ in
theorem mirror_twice {g y : Nat} (h : y<2^(2*g)) : mirror (2*g) (mirror (2*g) y) = y := by
  have l := mod_lt y (two_pow_pos g)
  have d : y/2^g < 2^g := by
    rw [Nat.div_lt_iff_lt_mul (two_pow_pos _),←Nat.pow_add,←two_mul]
    exact h
  simp only [mirror,Nat.mul_div_cancel_left _ (by decide : 0<2),
    mod_eq_of_lt d,add_mul_div_left _ _ (two_pow_pos _),
    div_eq_of_lt d,add_mul_mod_self_left,Nat.zero_add,mod_eq_of_lt l,
    mod_add_div]

theorem spin_sign (g w v y : Nat) :
    wave g 1 y * wave g 1 (y ^^^ w) *
      (wave g 1 (mirror (2*g) v ^^^ y) * wave g 1 ((mirror (2*g) v ^^^ y) ^^^ w)) =
        chi (2*g) v w := by
  rw [mirror_eq,xor_assoc,centered,centered,chi_xor,
    Nat.mul_one]
  calc
    _ = wave g 1 y * wave g 1 y * (wave g 1 (y ^^^ w) * wave g 1 (y ^^^ w)) *
      (wave g 1 v * wave g 1 v) * (chi (2*g) v y * chi (2*g) v y) * chi (2*g) v w := by ac0
    _ = _ := by rw [wave_sq,wave_sq,wave_sq,chi_unit,one_mul,one_mul,one_mul,one_mul]

theorem rail_product (m g l x : Nat) : railSign m g l x = P (fun i=>frequency g (l+2*g*i) x) m := by
  rw [railSign,wave,field]
  refine P_congr fun i hi => ?_
  rw [frequency_low (Tree.block_fit hi),frequency,frequency]
  simp only [field,Nat.div_div_eq_div_mul,Nat.pow_add,Nat.mul_assoc]

theorem P_pick {f:Nat→σ.K} {k n:Nat} (h:k<n) (p:∀j<n,j≠k→f j=1) : P f n=f k := by
  refine Eq.trans ?_ ((P_delta f k n).trans (ite_eq_left h))
  exact P_congr fun j hj=>by split <;> first|rfl|exact p j hj (by assumption)
theorem rail_cut {m r g : Nat} (hr : r<m) {l a u : Nat}
    (ha : a=l+2*g*r) (hu : u<2^(2*g)) (t : Nat) :
    railSign m g l t * railSign m g l (update a u t) =
    wave g 1 (field (2*g) a t) * wave g 1 (field (2*g) a t ^^^ u) := by
  have e (x) : frequency g a x = wave g 1 (field (2*g) a x) := by
    simpa only [railSign,Nat.mul_one,times,unit,one_mul,Nat.mul_zero,Nat.add_zero] using
      (rail_product 1 g a x).symm
  rw [rail_product,rail_product,←P_mul]
  refine Eq.trans (P_pick hr ?_) (by rw [←ha,e,e,change_here hu])
  intro i _ h
  have := Match.block_gap h g
  unfold frequency
  rw [change_other hu (by omega : a+2*g≤l+2*g*i ∨ l+2*g*i+g≤a),
      change_other hu (by omega : a+2*g≤l+2*g*i+g ∨ l+2*g*i+g+g≤a),chi_unit]

theorem orbit {m i f l a t u:Nat} (hi:i<m) (p:a=l+2*f*i) (hu:u<2^(2*f)) (x y:Line) (z:σ.K)
 (eq:∀v,v<2^(2*f)→x (update a v t)=z*(chi (2*f) (mirror (2*f) (field (2*f) a (update a v t))) u*y (update a v t))):
 railSign m f l t * K f a x t=z*(railSign m f l (update a u t)*K f a y (update a u t)):=by
 rw [foldedK,foldedK,←xor_sum hu (fun v=>wave f 1 v*y (update a v (update a u t)))]
 simp only [S_lmul]
 refine S_congr fun v hv=>?_
 have e:=spin_sign f u (mirror (2*f) (field (2*f) a (update a v t))) v
 rw [mirror_twice (field_lt ..),change_here hv,xor_assoc,xor_self,xor_zero,←rail_cut hi p hu] at e
 rw [eq v hv,change_here hv,←e,change_join,xor_assoc,xor_self,xor_zero]
 have g:railSign m f l t*railSign m f l t=1:=wave_sq ..
 conv=>rhs;rw [←one_mul (_*_ : σ.K),←g,←one_mul (_*_ : σ.K),←wave_sq f 1 v]
 ac0
end Pro8.Label
end
end
namespace Pro8.Tree
end Pro8.Tree
namespace Pro8.SpinBlock
noncomputable section

variable [σ:Venue] {mode : Bool} {ι : Type u} {b : Bench mode ι} {x k : ι → Nat}

theorem Ready.waveM {u f:ι→Nat} (q:Ready b k)(hu:b.FreeWord u)(hf:b.FreeWord f)(hx:b.FreeWord x)
 (room:∀i,2*f i*u i≤k i)(count:∀i,u i≤k i):
 b.PolyMoves k sc fun i=>Pro9.B10.Sparse.Rails.wave (f i) (u i) (x i):=by
 let E:=FreeReads.scan b u
 have F:=hf.transfer E
 have y:=hx.transfer E
 have h (d:During u):2*f d.i*d.j+2*f d.i≤k d.i:=
   (Tree.block_fit d.hj).via (room d.i)
 have Q:Shear.Ready (b.scan u) (fun d=>k d.i) (fun _=>0):=
   ⟨q.transfer E,fun _=>Nat.zero_le _,.wc 0⟩
 have r (d:During u):f d.i≤k d.i:=by have:=h d;omega
 have a:=((WordIn.wc 2).mul F).mul (scanIndex hu)
 have l:=Q.read F a r (fun d=>by have:=h d;omega) y
 have z:=Q.read F (a.add F) r (fun d=>by have:=h d;omega) y
 exact Bare.prodScalar (hu.grain _) ((Small.self _).mono count)
   (fun i j=>Pro9.B10.Sparse.frequency (f i) (2*f i*j) (x i))
   ((Q.chiNow l z F (fun _=>Shear.field_lt ..) (fun _=>Shear.field_lt ..) r).toPoly _)

theorem linear {s t : Ty} {u : ι → s.Cell} {v : ι → t.Cell}
    (h : PolyCan mode k k s t u v) :
    Can mode (fun i => 2^k i) s t u v (fun i => 2^k i) := by
  exact (Bare.poly_under h).ambient ((Small.self _).mono fun _=>le_of_lt Nat.lt_two_pow_self)

theorem sqrt (hx : b.PolyWord x) : b.PolyWord fun i => Nat.sqrt (x i) := by
  let C : Bench mode ι := ⟨b.size,w,x⟩
  have v : C.FreeWord x := ⟨Can.id,hx.small⟩
  have run := ProResearch.PaidMetadata.integer_sqrt_moves v
  exact ⟨hx.dry.pipe (PolyCan.of_can run hx.small),hx.small.mono fun _ => le_trans (Nat.le_mul_self _) (Native2Sqrt.sqrt_le _)⟩

theorem program (a c : Nat) (hk : b.PolyWord k) (base : ∀ i, 64≤k i) :
    b.PolyWord (fun i => bits a c (k i)) ∧ b.PolyWord (fun i => blocks a c (k i)) ∧
    b.PolyWord (fun i => Pro9.B10.Q64.depthOf (k i)) := by
  have x := hk.logarithm hk.small
  have y := x.add (.wc 1)
  have z := (y.logarithm y.small).add (.wc 1)
  have D := (sqrt ((x.mul z).sub (.wc 1))).add (.wc 1)
  have A := x.sub ((((WordIn.wc a).mul D).add (.wc (c-1))).div (.wc c))
  have bitsWord : b.PolyWord (fun i => bits a c (k i)) :=
    ((((x.sub (.wc 5)).minimum A).sub (.wc 1)).add (.wc 1))
  have M : Small b.size (fun i => 2^bits a c (k i)) :=
    hk.small.mono fun i => by have := available a c (base i); omega
  have m := (bitsWord.twoPow bitsWord.small M).sub (.wc 1)
  exact ⟨bitsWord,m,D.sub (.wc 1)⟩

end
end Pro8.SpinBlock
end
namespace Pro8.Label
open Pro8.ListCode64 Pro8.ChargedChart
def foot (a f : Nat) := 2*f*queries a
end Pro8.Label

namespace Pro8.Halo
noncomputable def tune [F:OAI.PowerSaving.RAM.Venue] (m b i t:Nat):F.K:=Shear.chi m (Shear.field m b t) (2^i)
end Pro8.Halo
