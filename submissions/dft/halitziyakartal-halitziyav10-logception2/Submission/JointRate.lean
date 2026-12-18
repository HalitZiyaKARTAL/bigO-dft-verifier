prelude
import Submission.CostCalculus
import Submission.WorkModulus
section
open Nat (le_add_right le_of_eq le_of_lt le_refl le_trans lt_irrefl lt_of_lt_of_le mod_add_div
  mul_succ ne_of_gt not_lt_of_ge pow_le_pow_right pow_pos two_pow_pos xor_assoc)
open OAI.PowerSaving.RAM.SumRing
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Bench Ty
set_option maxHeartbeats 1500000
namespace Pro8.ListCode64
theorem zero_iff (x y : Nat) : x ^^^ y = 0 ↔ x=y := by
  constructor
  · intro h
    have := congrArg (fun z => z ^^^ y) h
    simpa [xor_assoc] using this
  · rintro rfl
    exact Nat.xor_self _
noncomputable section
variable [F:Venue]
universe U
variable {mode : Bool} {ι : Type U} {b : Bench mode ι} {A x : ι → Nat}
theorem scalarWord (hx : b.PolyWord x) : b.Computes sc fun i => (Nat.cast (x i):F.K) := Computes.cast hx
end
private theorem next_cut {i k:Nat} (h:k≠i):i<k+1 ↔ i<k:=
  ⟨fun p=>Nat.lt_of_le_of_ne (Nat.le_of_lt_succ p) (Ne.symm h),Nat.lt_succ_of_lt⟩
end Pro8.ListCode64
noncomputable section
variable [F:Venue]
namespace Pro8.WeightedAdjacency
abbrev Line := Nat→F.K
abbrev Edges := Nat→Nat→F.K
def unity : Line := fun _=>1
abbrev ary (cl : Paint) := a (c cl)
universe U
variable {ι:Type U}
def subset (n:Nat) (w:Line) (x:Nat) := S (fun i=>if x.testBit i then w i else 0) n
def adj (n:Nat) (edge:Edges) (f:Line) (x:Nat) := S (fun j=>edge x j*f (flip x j)) n
omit F in
theorem same_bit {i j:Nat} (x:Nat) (h:i≠j) : (flip x i).testBit j=x.testBit j := by
  simp [flip,Nat.testBit_xor,h]
theorem delta {n j : Nat} (hj : j<n) (w : Line) (x : Nat) :
    subset n w x - subset n w (flip x j) =
      if x.testBit j then w j else -w j := by
  suffices subset n w x=(if x.testBit j then w j else -w j)+subset n w (flip x j) by
    rw [this,sub_eq_add_neg,add_assoc,add_comm (subset _ _ _),neg_add_cancel,add_zero]
  have e:=S_delta (fun _=>if x.testBit j then w j else -w j) j n
  rw [ite_eq_left hj] at e
  rw [subset,subset,←e,←S_add]
  refine S_congr fun i _=>?_
  by_cases h:i=j
  · subst i
    simp only [ite_true,flip,Nat.testBit_xor,Nat.testBit_two_pow,decide_true,Bool.xor_true]
    cases x.testBit j <;>simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false,neg_add_cancel,add_zero]
  rw [ite_eq_right h,same_bit _ (Ne.symm h),add_comm 0,add_zero]
def signed : Edges := fun x j=>(-1)^Bill.total (fun i=>if x.testBit i then 1 else 0) j
theorem signed_push (x j:Nat) : signed x (j+1)=signed x j * (if x.testBit j then -1 else 1) := by
  rw [signed,signed,Bill.Prefix.step,pow_add]
  split <;> simp only [pow_zero,pow_one]
abbrev stateTy (cl : Paint) := p w (p sc (c cl))
variable {mode : Bool} {cl : Paint} {b : Bench mode ι} {n x : ι → Nat}
  {f : ι → Line}
theorem edge {j:ι→Nat} (a:b.FreeWord x) (p:b.FreeWord fun i=>2^j i)
    (h:b.Now (ary cl) fun i=>Tape.tab (n i) (f i)) (ok:∀i,flip (x i) (j i)<n i):
    b.FreeWord (fun i=>x i/2^j i%2) ∧ b.Now (c cl) (fun i=>f i (flip (x i) (j i))) := by
  let q:=a.div p
  let r:=q.residue (.wc 2)
  have k:=(a.residue p).add (p.mul (((WordIn.wc 1).sub r).add ((WordIn.wc 2).mul (q.div (.wc 2)))))
  exact ⟨r,Can.pick (t:=c cl) f h (k.congr fun _=>changed_eq ..).toMoves ok⟩
theorem signed_cell (hn : b.FreeWord n)
    (hw : Small b.size fun i => 2^n i)
    (hx : b.FreeWord x) (hxlt : ∀ i, x i<2^n i)
    (hf : b.Now (ary cl) fun i => Tape.tab (2^n i) (f i)) :
    b.Moves n (c cl) fun i => adj (n i) signed (f i) (x i) := by
  let v i := fun j:Nat=>((2^j:Nat),signed (x i) j,adj j signed (f i) (x i))
  have init : b.Now (stateTy cl) (fun i => v i 0) := by
    exact ((Can.wc 1).pair (Can.one.pair (Can.zero (cl := cl)))).congr
      fun i => by simp [v,signed,adj,Bill.Prefix.start,pow_zero,start]
  refine (sweep (t:=stateTy cl) hn v init ?_).snd.snd
  intro C E _ _ tk
  have size : Small C.size (fun d => 2^d.j) :=
    ((hw.reindex During.i).trans E.covers).mono fun d => pow_le_pow_right (by decide) (le_of_lt d.hj)
  have p0 : C.FreeWord (fun d => 2^d.j) := ⟨tk.fst.toPoly _,size⟩
  obtain ⟨r,data⟩:=edge (hx.transfer E) p0 (hf.transfer E) (fun d=>valid_flip (hxlt _) d.hj)
  have next:C.Now sc (fun d=>signed (x d.i) (d.j+1)):=
    (r.toMoves.branch tk.snd.fst tk.snd.fst.neg).congr fun d=>by
      rw [signed_push,Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (x d.i/2^d.j) with a|a <;>simp [a,v,mul_neg,mul_one]
  exact ((p0.mul (.wc 2)).toMoves.congr fun _ => (Nat.pow_succ ..).symm).pair
    (next.pair (tk.snd.snd.add (tk.snd.fst.mul data)))
abbrev Base := Nat × Line
def basic (i : Base) := (i.1,Tape.tab (2^i.1) i.2)
theorem signed_direct (mode : Bool) (cl : Paint) :
    Can mode (fun i : Base => 2^i.1) (p w (ary cl)) (ary cl) basic
      (fun i => Tape.tab (2^i.1) (adj i.1 signed i.2))
      (fun i => directFee i.1) := by
  let b : Bench mode Base := ⟨fun i => 2^i.1,p w (ary cl),basic⟩
  let N (i : Base) := 2^i.1
  let E := FreeReads.scan b N
  have hw : Small b.size N := Small.self _
  have n : b.FreeWord Prod.fst :=
    ⟨Can.first.toPoly _,hw.mono fun _ => le_of_lt Nat.lt_two_pow_self⟩
  have f : b.Now (ary cl) (fun i => Tape.tab (N i) i.2) := Can.second
  have len : b.FreeWord N := ⟨(Can.len f hw).toPoly _,hw⟩
  have cell := signed_cell (b := b.scan N) (cl := cl) (f := fun d => d.i.2)
    (n.transfer E) (hw.reindex During.i) (scanIndex len) (fun d => d.hj) (f.transfer E)
  exact (arrayM (t := c cl) (u := fun i _ => i.1) len
    (fun i => adj i.1 signed i.2) cell).mono fun i => by
      simp [N,directFee,Bill.constant,Nat.succ_mul,Nat.mul_comm,Nat.add_comm]
end Pro8.WeightedAdjacency
end
namespace Pro8.CliffordCNOT
open Pro8.WeightedAdjacency
variable [F:Venue]
theorem signs (x i j : Nat) :
    signed (WeightedAdjacency.flip x i) j = if i<j then -signed x j else signed x j := by
  induction j with
  | zero=>simp [signed,Bill.Prefix.start]
  | succ j ih=>
    rw [signed_push,signed_push,ih]
    by_cases h:i=j
    · subst i
      simp only [WeightedAdjacency.flip,Nat.testBit_xor,Nat.testBit_two_pow,decide_true,Bool.xor_true]
      rw [ite_eq_right (lt_irrefl _), ite_eq_left (Nat.lt_succ_self _)]
      cases x.testBit j <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false,
        mul_neg,mul_one,opp]
    · rw [same_bit x h]
      simp only [Pro8.ListCode64.next_cut (Ne.symm h)]
      split <;> simp only [neg_mul]
theorem sign_square (x j:Nat) : signed x j * signed x j = 1 := by
  induction j with
  | zero=>rw [signed,Bill.Prefix.start,pow_zero,one_mul]
  | succ j ih=>rw [signed_push];split <;>simp only [mul_neg,mul_one,
      neg_mul,ih,opp]
theorem clifford (x j k : Nat) :
    signed x j * signed (WeightedAdjacency.flip x j) k + signed x k * signed (WeightedAdjacency.flip x k) j =
      if j=k then 2 else 0 := by
  rw [signs,signs]
  by_cases h:j=k
  · subst k
    rw [ite_eq_right (lt_irrefl _),sign_square,ite_eq_left rfl,ofNat_eq_natCast 2,natCast_succ 1,natCast_one]
  · rw [ite_eq_right h]
    have pair (u v:F.K):u*(-v)+v*u=0:=by
      rw [mul_neg,mul_comm u v,neg_add_cancel]
    rcases Nat.lt_or_gt_of_ne h with e|e
    · rw [ite_eq_left e,ite_eq_right (not_lt_of_ge (le_of_lt e)),pair]
    · rw [ite_eq_left e,ite_eq_right (not_lt_of_ge (le_of_lt e)),add_comm,pair]
end Pro8.CliffordCNOT
namespace Pro8.JordanWigner
open Pro8.WeightedAdjacency Pro8.CliffordCNOT
theorem shift (x a i : Nat) :
    WeightedAdjacency.flip x (a+i) / 2^a = WeightedAdjacency.flip (x/2^a) i := by
  rw [WeightedAdjacency.flip,Nat.xor_div_two_pow,Nat.pow_add,Nat.mul_div_cancel_left _ (two_pow_pos _)]
  rfl
variable [F:Venue]
def actGen (a j:Nat) (f:Line) (x:Nat) :=
  signed (x / 2^a) j * f (WeightedAdjacency.flip x (a+j))
theorem act_square (a j:Nat) (f:Line) (x:Nat) : actGen a j (actGen a j f) x=f x := by
  rw [actGen,actGen,shift,signs,ite_eq_right (lt_irrefl _),←mul_assoc,sign_square,one_mul]
  simp [WeightedAdjacency.flip,xor_assoc]
theorem act_skew (a i j:Nat) (h:i≠j) (f:Line) (x:Nat) :
    actGen a i (actGen a j f) x = -actGen a j (actGen a i f) x := by
  simp only [actGen,shift]
  rw [flip_comm]
  have hh:=clifford (x / 2^a) i j
  rw [ite_eq_right h] at hh
  rw [←mul_assoc,←mul_assoc,apart hh,zero_sub,neg_mul]
theorem act_separate {a b i:Nat} (j:Nat) (h:a+i<b) (f:Line) (x:Nat) :
    actGen a i (actGen b j f) x=actGen b j (actGen a i f) x := by
  have lo : WeightedAdjacency.flip x (a+i) / 2^b = x / 2^b := by
    rw [WeightedAdjacency.flip,Nat.xor_div_two_pow,Nat.div_eq_of_lt
      (Nat.pow_lt_pow_right (by decide) h),Nat.xor_zero]
  have hi : signed (WeightedAdjacency.flip x (b+j) / 2^a) i = signed (x/2^a) i := by
    have e:=le_trans (le_of_lt h) (le_add_right b j)
    have l:=le_trans (le_add_right ..) e
    rw [←Nat.add_sub_of_le l,shift,signs,ite_eq_right (not_lt_of_ge
      (Nat.le_sub_of_add_le (by rw [Nat.add_comm];exact e)))]
  simp only [actGen,lo,hi]
  rw [flip_comm,mul_left_comm]
theorem act_sum (m:Nat) (f:Line) (x:Nat) :
    S (fun j=>actGen 0 j f x) m=adj m signed f x := by simp [actGen,adj]
end Pro8.JordanWigner
namespace Pro8.CodedWalsh
theorem xor_bit (x y : Nat) : x ^^^ y = (x%2+y%2)%2 + 2*((x/2) ^^^ (y/2)) := by
  have e := mod_add_div (x ^^^ y) (2^1)
  rw [Nat.xor_mod_two_pow,Nat.xor_div_two_pow,Nat.pow_one] at e
  rw [←e]
  rcases Nat.mod_two_eq_zero_or_one x with h|h <;>
    rcases Nat.mod_two_eq_zero_or_one y with g|g <;> rw [h,g] <;> rfl
end Pro8.CodedWalsh
end
open Nat (le_add_right le_of_lt le_refl le_trans lt_of_lt_of_le lt_of_succ_lt lt_succ_of_lt
  lt_succ_self lt_trans mul_le_mul_right mul_pos ne_of_gt ne_of_lt not_le_of_lt not_lt_of_ge
  two_mul two_pow_pos)
open OAI.PowerSaving.RAM.SumRing
section
open OAI.PowerSaving.RAM
variable [F:Venue]
namespace Pro8.JointSelector
open OAI.PowerSaving Ty
namespace Pi
variable {ι:Type _}
instance (priority := low) : OfNat (ι→F.K) 0 := ⟨fun _=>0⟩
instance (priority := low) : Add (ι→F.K) := ⟨fun f g i=>f i+g i⟩
instance (priority := low) : Sub (ι→F.K) := ⟨fun f g i=>f i-g i⟩
instance (priority := low) : Neg (ι→F.K) := ⟨fun f i=> -f i⟩
instance (priority := low) : Mul (ι→F.K) := ⟨fun f g i=>f i*g i⟩
instance (priority := low) : SMul F.K (ι→F.K) := ⟨fun c f i=>c*f i⟩
variable (f g:ι→F.K) (i:ι)
@[simp] theorem zero_apply : (0:ι→F.K) i=0 := rfl
@[simp] theorem add_apply : (f+g) i=f i+g i := rfl
@[simp] theorem mul_apply : (f*g) i=f i*g i := rfl
@[simp] theorem sub_apply : (f-g) i=f i-g i := rfl
@[simp] theorem neg_apply : (-f) i= -f i := rfl
@[simp] theorem smul_apply (c:F.K) : (c • f) i=c*f i := rfl
end Pi
abbrev Line:=Nat→F.K
abbrev ary (cl : Paint) := a (c cl)
abbrev antimix {r : Port} {ι : Type _} (mode : Bool) (bank : Bank r ι) {s : Ty} (u : ι → s.Cell) :
    Bench mode ι := ⟨bank.B,s,u⟩
structure Op where
  toFun : Line→Line
  map_add : ∀ f g, toFun (f+g)=toFun f+toFun g
  map_smul : ∀ (c:F.K) f, toFun (c • f)=c • toFun f
instance : CoeFun Op fun _=>Line→Line := ⟨Op.toFun⟩
namespace Op
theorem ext {A B:Op} (h:∀f,A f=B f) : A=B := by
  cases A;cases B;congr;exact funext h
theorem point {A B:Op} (h:∀f i,A f i=B f i) : A=B := ext fun f=>funext (h f)
instance : OfNat Op 0 := ⟨⟨fun _=>0,fun _ _=>by funext;simp [add_zero],fun _ _=>by funext;simp [mul_zero]⟩⟩
instance : OfNat Op 1 := ⟨⟨id,fun _ _=>rfl,fun _ _=>rfl⟩⟩
instance : Mul Op := ⟨fun A B=>⟨fun f=>A (B f),
  fun f g=>by rw [B.map_add,A.map_add],fun c f=>by rw [B.map_smul,A.map_smul]⟩⟩
instance : Add Op := ⟨fun A B=>⟨fun f=>A f+B f,
  fun f g=>by rw [B.map_add,A.map_add];funext;simp;exact rotate ..,
  fun c f=>by rw [A.map_smul,B.map_smul];funext;simp;exact (left_distrib ..).symm⟩⟩
instance : Sub Op := ⟨fun A B=>⟨fun f=>A f-B f,
  fun f g=>by rw [B.map_add,A.map_add];funext;simp;exact spread ..,
  fun c f=>by rw [A.map_smul,B.map_smul];funext;simp;exact (mminus ..).symm⟩⟩
instance : Neg Op := ⟨fun A=>⟨fun f=> -A f,
  fun f g=>by rw [A.map_add];funext;simp;exact neg_plus ..,
  fun c f=>by rw [A.map_smul];funext;simp;exact (mul_neg ..).symm⟩⟩
instance : SMul F.K Op := ⟨fun r A=>⟨fun f=> r • A f,
  fun f g=>by rw [A.map_add];funext;simp;exact left_distrib ..,
  fun c f=>by rw [A.map_smul];funext;simp;exact mul_left_comm ..⟩⟩
variable (A B:Op) (f g:Line) (c:F.K)
@[simp] theorem mul_apply : (A*B) f=A (B f) := rfl
@[simp] theorem one_apply : (1:Op) f=f := rfl
@[simp] theorem zero_apply : (0:Op) f=0 := rfl
@[simp] theorem add_apply : (A+B) f=A f+B f := rfl
@[simp] theorem sub_apply : (A-B) f=A f-B f := rfl
@[simp] theorem neg_apply : (-A) f= -A f := rfl
@[simp] theorem smul_apply : (c • A) f=c • A f := rfl
attribute [simp] map_add map_smul
@[simp] theorem map_zero : A 0=0 := by
  have h:=A.map_smul 0 0
  have z (f:Line):(0:F.K) • f=0:=by funext;simp [zero_mul]
  rw [z,z] at h;exact h
instance : HPow Op Nat Op := ⟨fun a=>Nat.rec 1 (fun _ t=>t*a)⟩
instance : NatCast Op := ⟨fun n=>match n with
  | 0=>0
  | k+1=>Nat.rec 1 (fun _ a=>a+1) k⟩
instance : IntCast Op := ⟨fun i=>match i with
  | .ofNat n=>Nat.cast n
  | .negSucc n=> -Nat.cast (n+1)⟩
instance : SMul Nat Op := ⟨fun n a=>(Nat.cast n:Op)*a⟩
instance : SMul Int Op := ⟨fun n a=>(Int.cast n:Op)*a⟩
private theorem int_neg (i:Int) : (Int.cast (-i):Op)= -Int.cast i:=by
  match i with
  | .ofNat 0=>exact point fun _ _=>(diagonal (0:F.K)).symm.trans (zero_sub _)
  | .ofNat (_+1)=>rfl
  | .negSucc _=>exact point fun _ _=>(opp _).symm
instance : Lean.Grind.Ring Op where
  ofNat := fun n=>⟨Nat.cast n⟩
  add_zero a:=point fun f i=>add_zero _
  add_comm a b:=point fun _ _=>add_comm _ _
  add_assoc a b c:=point fun _ _=>add_assoc _ _ _
  mul_assoc _ _ _:=rfl
  mul_one _:=rfl
  one_mul _:=rfl
  left_distrib a b c:=ext fun f=>a.map_add _ _
  right_distrib _ _ _:=rfl
  zero_mul _:=rfl
  mul_zero a:=ext fun _=>a.map_zero
  pow_zero _:=rfl
  pow_succ _ _:=rfl
  ofNat_succ n:=by cases n with
    | zero=>exact point fun _ _=>(plus_zero _).symm
    | succ _=>rfl
  neg_add_cancel a:=point fun f i=>neg_add_cancel _
  sub_eq_add_neg a b:=point fun _ _=>sub_eq_add_neg _ _
  neg_zsmul i a:=congrArg (·*a) (int_neg i)
  intCast_neg:=int_neg
@[simp] theorem map_sub (a:Op) (f g:Line) : a (f-g)=a f-a g := by
  have e:=a.map_add (f-g) g
  rw [show f-g+g=f from funext fun _=>minus_plus _ _] at e
  exact funext fun i=>apart (congrFun e.symm i)
theorem smul_mul (z:F.K) (a b:Op) : (z • a)*b=z • (a*b) := rfl
theorem mul_smul (z:F.K) (a b:Op) : a*(z • b)=z • (a*b) := ext fun _=>a.map_smul _ _
open Venue
@[simp] theorem sum_apply (a:Nat→Op) (n:Nat) (x:Line) (t:Nat) :
    S a n x t=S (fun i=>a i x t) n := Ranges.push (fun B:Op=>B x t) rfl (fun _ _=>rfl) a n
end Op
def Commute (A B:Op) := A*B=B*A
theorem Commute.eq {A B:Op} (h:Commute A B) : A*B=B*A := h
theorem Commute.symm {A B:Op} (h:Commute A B) : Commute B A := h.eq.symm
theorem exchange {x z:Op} (g h:Op) (hz:Commute x h) :
    g*x*(h*z)=g*h*(x*z) := Op.ext fun f=>congrArg g.toFun (congrArg (fun A:Op=>A (z f)) hz.eq)
end Pro8.JointSelector
namespace Pro8.ChargedChart
open Pro8.JointSelector
def _root_.Pro8.Bare.pull (g : Nat → Nat) : Op where
  toFun x t := x (g t)
  map_add _ _ := rfl
  map_smul _ _ := rfl

def diag (z:Line) : Op where
  toFun f t:=z t*f t
  map_add f g:=by funext t;exact left_distrib _ _ _
  map_smul r f:=by funext t;exact mul_left_comm _ r _
theorem diag_apply (u f:Line) (t:Nat) : diag u f t=u t*f t := rfl
theorem diag_mul (u v:Line) : diag (fun t=>u t*v t)=diag u*diag v :=
  Op.point fun _ _=>mul_assoc _ _ _
theorem diag_one : diag (fun _=>1)=1 := Op.point fun _ _=>one_mul _
end Pro8.ChargedChart
namespace Pro8.JordanWigner
open Pro8.WeightedAdjacency
open JointSelector (Commute)
abbrev Op:=JointSelector.Op
def generator (a j:Nat) : Op := ChargedChart.diag (fun x=>signed (x/2^a) j) * Bare.pull (fun x=>WeightedAdjacency.flip x (a+j))
def gamma:=generator 0
theorem apply (a j:Nat) (f:Line) (x:Nat) :
    generator a j f x=signed (x/2^a) j*f (WeightedAdjacency.flip x (a+j)) := rfl
theorem square (a j:Nat) : generator a j * generator a j=1 :=
  JointSelector.Op.point (act_square a j)
theorem skew (a i j:Nat) (h:i≠j) :
    generator a i * generator a j = -(generator a j * generator a i) :=
  JointSelector.Op.point (act_skew a i j h)
theorem separate {a b i:Nat} (j:Nat) (h:a+i<b) : Commute (generator a i) (generator b j) :=
  JointSelector.Op.point (act_separate j h)
theorem sum_eq (m:Nat) (f:Line) :
    S gamma m f=adj m signed f := by
  funext i;rw [JointSelector.Op.sum_apply];exact act_sum m f i
end Pro8.JordanWigner
end
section
namespace OAI.PowerSaving.Modulus
def triangle (n j:Nat) := if j≤n then C j (n-j) else 0
@[simp] theorem triangle_zero (n:Nat) : triangle n 0=1 := by simp [triangle,C]
theorem triangle_above {n j:Nat} (h:n<j) : triangle n j=0 := ite_eq_right (not_le_of_lt h)
private theorem triangle_drop {n j:Nat} (h:j<n):n-j=n-(j+1)+1:=by
  rw [←Nat.sub_sub,Nat.sub_add_cancel (Nat.sub_pos_of_lt h)]
theorem pascal (n j:Nat) :
    triangle (n+1) (j+1)=triangle n (j+1)+triangle n j ∧
    triangle n (j+1)*(j+1)=triangle n j*(n-j) := by
  by_cases h:j<n
  · have e:=triangle_drop h
    have d:=stepBin j (n-(j+1))
    simp [triangle,show j+1≤n from h,le_of_lt h,Nat.succ_sub_succ,e,C,Nat.mul_comm (C _ _),d.1,d.2]
  have g:=Nat.le_of_not_gt h
  simp [Nat.succ_sub_succ,Nat.sub_eq_zero_of_le g,triangle,not_le_of_lt (Nat.lt_succ_of_le g)]
  cases j<;>simp [C]
end OAI.PowerSaving.Modulus
namespace Pro8.Path
open OAI.PowerSaving.Modulus OAI.PowerSaving.RAM Venue Pro8.JointSelector
variable [F:Venue]
def coeff (n j:Nat) : F.K := (-1)^j * Nat.cast (triangle n j)
theorem coeff_zero (n:Nat) : coeff n 0=1 := by rw [coeff,triangle_zero,natCast_one,pow_zero,one_mul]
theorem coeff_over (n:Nat) : coeff n (n+1)=0 := by rw [coeff,triangle_above (lt_succ_self _),natCast_zero,mul_zero]
theorem coeff_next (n j:Nat) : coeff (n+1) (j+1)=coeff n (j+1)-coeff n j := by
  unfold coeff;rw [(pascal n j).1,natCast_add,left_distrib,pow_succ,mul_neg,mul_one,sub_eq_add_neg,neg_mul,neg_mul]
theorem coeff_step [Char0] (n j:Nat) :
    coeff n (j+1)= -coeff n j*(Nat.cast n-Nat.cast j)*(Nat.cast j+1)⁻¹ := by
  by_cases h:j≤n
  · have q:(Nat.cast n:F.K)-Nat.cast j=Nat.cast (n-j):=by
      have e:=congrArg (fun v:Nat=>(Nat.cast v:F.K)) (Nat.sub_add_cancel h)
      rw [natCast_add] at e;exact (apart e).symm
    have z:(Nat.cast (triangle n (j+1)):F.K)=Nat.cast (triangle n j)*(Nat.cast n-Nat.cast j)*(Nat.cast j+1)⁻¹:=by
      rw [q,←natCast_mul,←(pascal n j).2,natCast_mul,natCast_succ,mul_assoc,
        mul_comm (Nat.cast j+1) _,inv_mul_cancel (den j),mul_one]
    unfold coeff;rw [pow_succ,z,mul_neg,mul_one,←mul_assoc,←mul_assoc,neg_mul]
  have t:=Nat.lt_of_not_ge h
  unfold coeff;rw [triangle_above (lt_succ_of_lt t),triangle_above t,natCast_zero,mul_zero,mul_zero,
    show -(0:F.K)=0 by simpa only [add_zero] using neg_add_cancel (0:F.K),zero_mul,zero_mul]
end Pro8.Path
end
section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue
namespace Pro9.B10.Sparse
section
open Pro8.Path OAI.PowerSaving.Modulus
variable [F:Venue]
private def mass (i j:Nat):F.K:=2^j*coeff i j
private theorem high {i j:Nat}(h:i<j):mass i j=0:=by
  rw [mass,coeff,triangle_above h,natCast_zero,mul_zero,mul_zero]
private theorem fold_mass (i n:Nat):
    S (mass (i+1)) (n+1)=S (mass i) (n+1)-2*S (mass i) n:=by
  induction n with
  | zero =>
    rw [next,next,start,start,mass,mass,coeff_zero,coeff_zero,mul_zero]
    exact apart (add_zero _)
  | succ n ih =>
    rw [next _ (n+1),next _ (n+1),ih,next _ n,left_distrib,spread]
    congr 1
    rw [mass,mass,mass,coeff_next,mminus,pow_succ,mul_comm (2^n) 2,mul_assoc,mul_assoc]
theorem predict_at [Char0] {L i:Nat} (h:i<L) : predict L (root L i)=(-1:F.K)^i:=by
  have e (j:Nat):term L (root L i) j=mass i j:=by
    induction j with
    | zero=>rw [term,mass,pow_zero,coeff_zero,mul_one]
    | succ j ih=>
      rw [term,ih,gain,root,gain_num,div_eq_mul_inv,←oppminus (Nat.cast i) (Nat.cast j)]
      unfold mass
      rw [coeff_step,pow_succ]
      simp only [mul_neg,neg_mul]
      congr 1;ac_rfl
  refine (S_congr (fun j _=>e j)).trans ?_
  clear e
  induction i generalizing L with
  | zero=>rw [S_pick h (fun j _ ne=>high (Nat.pos_of_ne_zero ne)),mass,coeff_zero,pow_zero,mul_one,pow_zero]
  | succ i ih=>
    cases L with
    | zero=>exact False.elim (Nat.not_lt_zero _ h)
    | succ k=>
      have p:i<k:=Nat.lt_of_succ_lt_succ h
      rw [fold_mass,next,high p,ih p,pow_succ,add_zero,mul_neg,mul_one,twomul]
      symm;apply apart;rw [←add_assoc,neg_add_cancel,add_comm 0,add_zero]
end
section
open OAI.PowerSaving.RAM.Bench Ty
universe u
variable {mode : Bool} {ι : Type u}
export OAI.PowerSaving.RAM.Bench (Now)
abbrev vec (cl:Paint):=a (c cl)
variable [v:Venue] {b:Bench mode ι} {t:Ty} {W:ι→Nat}
theorem hold {s : Ty} {x : ι → Cell t} {y : ι → Cell s} (h : b.Moves W t x)
    (go : ∀ {q : Bench mode ι}, q.FreeReads b id → Now q t x → q.Moves W s y) :
    b.Moves W s y := Can.bind h (go (FreeReads.extend (t:=t) b x) Can.second)
end
open Pro8.JointSelector Ty
variable [σ:Venue] {ι:Type _} {r:Port}
def Feed (mode:Bool) (cl:Paint) (bank:Bank r ι) {hdr:Ty} (head:ι→Cell hdr)
    (n:ι→Nat) (x:ι→Line) (W F:ι→Nat) : Prop :=
  let b:=antimix mode bank head
  b.FreeWord n ∧ ∃ s y, Able mode bank hdr s head y W F ∧
    Now ((b.extend s y).scan n) (c cl) (fun d=>x d.i d.j)
end Pro9.B10.Sparse
open Bench Ty Pro8.JointSelector
section
namespace Pro8.MixedLifts
noncomputable section
set_option maxHeartbeats 1800000
universe u v w
variable [σ:Venue]
def Carries {ι : Type u} {r : Port} (mode : Bool) (cl : Paint) (bank : Bank r ι)
    (N : ι → Nat) {hdr : Ty} (head : ι → hdr.Cell) (a : ι → Line → Line) (work fee : ι → Nat) :=
  Able mode (bank.comap (Prod.fst : ι × Line → ι)) (p hdr (ary cl)) (ary cl)
    (fun t => (head t.1,Tape.tab (N t.1) t.2)) (fun t => Tape.tab (N t.1) (a t.1 t.2))
    (fun t => work t.1) (fun t => fee t.1)
abbrev Executes {ι : Type u} {r : Port} (mode : Bool) (cl : Paint) (bank : Bank r ι)
    (N : ι → Nat) {hdr : Ty} (head : ι → hdr.Cell) (a : ι → Op) (work fee : ι → Nat) :=
  Carries mode cl bank N head (fun i x => a i x) work fee
end
end Pro8.MixedLifts
end
section
namespace Pro8.PathPaid
open Pro8.MixedLifts
noncomputable section
set_option maxHeartbeats 2400000
universe u v
variable [σ:Venue]
theorem lane {κ:Type v} {m:Bool} {cl:Paint} {b:Bench m κ} {N:κ→Nat} {x:κ→Line}
    (_h:b.FreeWord N)
    (r:b.Now (ary cl) (fun i=>Tape.tab (N i) (x i))) :
    (b.scan N).Now (Ty.c cl) (fun d=>x d.i d.j) :=
  scanNow r
section
variable {m:Bool} {ι:Type u} {b:Bench m ι} {N:ι→Nat} {cl:Paint}
def Turn (b:Bench m ι) (N:ι→Nat) (cl:Paint) (q:ι→Line→Line) :=
  ∀ ⦃κ:Type u⦄ ⦃a:Bench m κ⦄ ⦃f:κ→ι⦄ ⦃x:κ→Line⦄, a.FreeReads b f →
   (a.scan (fun i=>N (f i))).Now (Ty.c cl) (fun d=>x d.i d.j) →
   (a.scan (fun i=>N (f i))).Now (Ty.c cl) (fun d=>q (f d.i) (x d.i) d.j)
theorem Turn.skip : Turn b N cl (fun _ x=>x) := fun _ _ _ _ _ h=>h
theorem Turn.route {pos:ι→Nat→Nat} {gain:ι→Line}
    (pick : (b.scan N).Now (p w sc) (fun d=>(pos d.i d.j,gain d.i d.j)))
    (inside : ∀ i t,t<N i → pos i t<N i) : Turn b N cl (fun i x t=>gain i t*x (pos i t)) := by
  intro κ a f x e r
  let n (i:κ):=N (f i)
  have g:=pick.transfer (FreeReads.select (f:=fun d:During n=>⟨f d.i,d.j,d.hj⟩)
    ((FreeReads.scan a n).next e) Can.second)
  exact g.bind (Can.second.snd.mul ((Can.first.fst.pair Can.second.fst).then_do
    (Can.reindex r fun d:During n=>⟨d.i,pos (f d.i) d.j,inside _ _ d.hj⟩)))
end
theorem scaledAdd {κ : Type v} {m : Bool} {cl : Paint} {b : Bench m κ}
    {N : κ → Nat} {c : κ → σ.K} {x y : κ → Line}
    (len : Small b.size N)
    (hc : b.Now sc c)
    (hx : b.Now (ary cl) (fun i => Tape.tab (N i) (x i)))
    (hy : b.Now (ary cl) (fun i => Tape.tab (N i) (y i))) (post:Bool:=false) :
    b.Moves N (ary cl) (fun i => Tape.tab (N i) (if post then c i • (x i+y i) else x i+c i • y i)) := by
  have h:b.FreeWord N:=⟨(Can.len hx len).toPoly _,len⟩
  have k:=hc.transfer (.scan b N)
  cases post
  · exact arrayNow h _ ((lane h hx).add (k.mul (lane h hy)))
  · exact arrayNow h _ (k.mul ((lane h hx).add (lane h hy)))
end
end Pro8.PathPaid
end
end
section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Bench Ty Pro8.JointSelector
universe u
namespace Pro9.B10.Sparse
section
variable [v:Venue]
def hankel (h:Line) (n:Nat) (x:Line) (i:Nat):=S (fun j=>h (i+j)*x j) n
omit v
def charge (d : Nat) := Wd d + 2^d*d
theorem width_le_charge (d : Nat) : Wd d ≤ charge d := le_add_right _ _
end
variable [σ:Venue]
open Pro8.MixedLifts
set_option maxHeartbeats 1300000
def column (V:Nat)(x:Line)(j i:Nat):=x (j+V*i)
def weave (V:Nat)(f:Nat→Line→Line)(x:Line)(t:Nat):=
 f (t%V) (column V x (t%V)) (t/V)
theorem unweave {V p:Nat} (hp:p<V) (f:Nat→Line→Line) (x:Line):
 column V (weave V f x) p=f p (column V x p):=by
 funext i
 rw [column,weave,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hp,
   Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hp),Nat.div_eq_of_lt hp,Nat.zero_add]
end Pro9.B10.Sparse
section
variable [σ:Venue]
namespace Pro8
open Pro8.MixedLifts (Executes)
noncomputable section
set_option maxHeartbeats 2300000
variable {mode : Bool} {cl : Paint} {ι : Type u} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.Cell} {W P : ι → Nat}
theorem MixedLifts.Executes.header {hdr' : Ty} {head' : ι → hdr'.Cell}
    {N U : ι → Nat} {a : ι → Op}
    (run : Executes mode cl bank N (hdr := hdr') head' a W P)
    (make : (antimix mode bank head).Moves U hdr' head') :
    Executes mode cl bank N (hdr := hdr) head a (fun i => U i + W i) P := by
  refine Able.mono (Able.comp (W:=fun i:ι×Line=>U i.1) (Z:=fun _=>0) ?_ run)
    (fun _=>le_refl _) (fun _=>by simp)
  exact Able.of_can ((Can.first.then_do (Can.reindex make Prod.fst)).pair Can.second)
open MixedLifts (Carries)
theorem MixedLifts.Carries.test {D N : ι → Nat} {a : ι → JointSelector.Line → JointSelector.Line}
    (get : Can mode bank.B hdr w head D W)
    (z : Carries mode cl (bank.comap (fun i : {i // D i = 0} => i.val))
      (N ∘ Subtype.val) (head ∘ Subtype.val) (a ∘ Subtype.val) (W ∘ Subtype.val) (P ∘ Subtype.val))
    (nz : Carries mode cl (bank.comap (fun i : {i // D i ≠ 0} => i.val))
      (N ∘ Subtype.val) (head ∘ Subtype.val) (a ∘ Subtype.val) (W ∘ Subtype.val) (P ∘ Subtype.val)) :
    Carries mode cl bank N head a W P := by
  refine Able.weaken (Able.ifz (n:=fun i:ι×JointSelector.Line => D i.1)
    (W':=fun i=>W i.1) (Z':=fun _=>0) (W:=fun i=>W i.1) (Z:=fun i=>P i.1)
    ?_ ?_ ?_) (Dom.two _) (fun _=>by simp)
  · exact Able.of_can (Can.first.then_do (get.reindex Prod.fst))
  · exact Able.reindex z (fun i:{i:ι×JointSelector.Line // D i.1=0}=> (⟨i.val.1,i.property⟩,i.val.2))
  · exact Able.reindex nz (fun i:{i:ι×JointSelector.Line // D i.1≠0}=> (⟨i.val.1,i.property⟩,i.val.2))
namespace CodedOrbit
variable {N : ι → Nat} {f g : ι → Op} {U V F G : ι → Nat}
theorem follow {a z : ι → JointSelector.Line → JointSelector.Line}
    (left : Carries mode cl bank N head a U F) (right : Carries mode cl bank N head z V G) :
    Carries mode cl bank N head (fun i x => a i (z i x)) (fun i => V i+U i) (fun i => G i+F i) := by
  exact (((Able.first (W:=fun _=>0) (Z:=fun _=>0)).fork right).comp
    (Able.reindex left (fun t:ι×JointSelector.Line=>(t.1,z t.1 t.2)))).mono
      (by simp) (by simp)
theorem compose (left : Executes mode cl bank N head f U F) (right : Executes mode cl bank N head g V G) :
    Executes mode cl bank N head (fun i => f i * g i) (fun i => V i+U i) (fun i => G i+F i) :=
  follow (a:=fun i x => f i x) (z:=fun i x => g i x) left right
end CodedOrbit
end
end Pro8
namespace Pro8.JointSelector
variable {a b c:Op}
theorem Commute.one_right (a:Op) : Commute a 1:=rfl
theorem Commute.mul_right (h:Commute a b) (k:Commute a c) : Commute a (b*c):=by rw [Commute,←mul_assoc,h.eq,mul_assoc,k.eq,mul_assoc]
theorem Commute.mul_left (h:Commute a c) (k:Commute b c) : Commute (a*b) c:=(h.symm.mul_right k.symm).symm
theorem Commute.neg_left (h:Commute a b) : Commute (-a) b:=by rw [Commute,neg_mul,mul_neg,h.eq]
theorem Op.mul_sub (a b c:Op) : a*(b-c)=a*b-a*c:=mminus ..
theorem Op.sub_mul (a b c:Op) : (a-b)*c=a*c-b*c:=rfl
theorem Commute.sub_right (h:Commute a b) (k:Commute a c) : Commute a (b-c):=by rw [Commute,Op.mul_sub,Op.sub_mul,h.eq,k.eq]

theorem Commute.neg_right (h:Commute a b) : Commute a (-b):=h.symm.neg_left.symm
theorem Op.dbl (a:Op) : (2:σ.K) • a=a+a:=point fun _ _=>twomul _

theorem Op.smul_mul_smul (x y:σ.K) (a:Op) : (x*y) • a=x • (y • a):=point fun _ _=>mul_assoc ..
theorem Op.smul_one (a:Op) : (1:σ.K) • a=a:=point fun _ _=>one_mul _
namespace Op
theorem sum_smul (f:Nat→Op) (n:Nat) (c:σ.K) : S (fun i=>c • f i) n=c • S f n:=by
  apply point;intro x t;simp only [sum_apply,smul_apply,Pi.smul_apply,S_lmul]
end Op
theorem Commute.sum_left (f:Nat→Op) (n:Nat) (x:Op) (h:∀i<n,Commute (f i) x):Commute (S f n) x:=by
  rw [Commute,S_mul,S_lmul];exact S_congr h
theorem Commute.sum_right (f:Nat→Op) (n:Nat) (x:Op) (h:∀i<n,Commute x (f i)):Commute x (S f n):=
  (Commute.sum_left _ _ _ fun i e=>(h i e).symm).symm
end Pro8.JointSelector
namespace Pro8.Path
set_option maxHeartbeats 920000
def ad (x y:Op):Op:=x*y-y*x
def jaw (u v z:Op):Op:=u*z-z*v
def iter (a:Op):Nat→Op→Op
  | 0,z=>z
  | n+1,z=>ad a (iter a n z)
theorem jaw_mute {u v x z:Op} (g:Commute u x) (h:Commute v x) (r:jaw u v z=0) :
    jaw u v (ad x z)=0 := by
  have t:u*z=z*v:=subnull r
  unfold jaw ad
  rw [Op.mul_sub,Op.sub_mul,←mul_assoc,g.eq,mul_assoc,t,←mul_assoc u z,t,mul_assoc z v,h.eq,←mul_assoc x z,mul_assoc z x]
  exact diagonal _
theorem turn {x u v:Op}(a:x*x=1)(h:u*x=x*v):v*x=x*u:=by
  rw [←one_mul v,←a,mul_assoc x x v,←h,mul_assoc,mul_assoc,a,mul_one]
theorem skewed (x y:Op):jaw x (-x) y=x*y+y*x:=by rw [jaw,mul_neg,sub_eq_add_neg,opp]
theorem jaw_smul (u v:Op) (a:σ.K) (x:Op) : jaw u v (a • x)=a • jaw u v x:=
  Op.point fun f i=>by simp [jaw,mminus]
theorem jaw_zero (u v:Op) : jaw u v 0=0:=by rw [jaw,mul_zero,zero_mul,diagonal]
theorem jaw_sum (u v:Op) (a:Nat→Op) (n:Nat) :
    jaw u v (S a n)=S (fun i=>jaw u v (a i)) n:=by
  rw [jaw,S_lmul,S_mul,←S_sub];rfl
variable (A Z:Op)
def sweep (n : Nat) (x : Line) : Nat → Line
  | 0 => Z x
  | k+1 => A (sweep n x k) + coeff n (k+1) • Z ((A^(k+1)) x)
private theorem shift (n k : Nat) (x : Line) :
    sweep A Z (n+1) x (k+1) = sweep A Z n x (k+1) - sweep A Z n (A x) k := by
  induction k with
  | zero =>
    funext i
    simp only [sweep,coeff_next n 0,coeff_zero,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,pow_succ,pow_zero,one_mul]
    rw [sub_eq_add_neg,right_distrib,neg_mul,one_mul,←add_assoc,sub_eq_add_neg]
  | succ k ih =>
    conv => rhs;lhs;rw [sweep]
    conv => rhs;rhs;rw [sweep]
    rw [sweep,ih,coeff_next,
      Op.map_sub,pow_succ A (k+1),Op.mul_apply]
    funext i;simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply]
    rw [spread,sub_eq_add_neg (coeff n (k+1+1)),right_distrib,neg_mul,sub_eq_add_neg (coeff n (k+1+1)*_)]
theorem sweep_end (x:Line) (n:Nat):sweep A Z n x n=iter A n Z x:=by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>
    rw [shift,sweep,coeff_over,ih,ih,iter]
    funext i;simp [ad,zero_mul,add_zero]
end Pro8.Path
namespace Pro8.PathPaid
open Pro8.MixedLifts
section
set_option maxHeartbeats 2400000
universe v
theorem runAt {ι : Type u} {κ : Type v} {m : Bool} {cl : Paint} {r : Port}
    {bank : Bank r ι} {N W F : ι → Nat} {hdr s : Ty}
    {head : ι → hdr.Cell} {A : ι → Line → Line}
    (h : Carries m cl bank N head A W F) (f : κ → ι)
    {input : κ → s.Cell} {x : κ → Line}
    (hh : (antimix m (bank.comap f) input).Now hdr (fun i => head (f i)))
    (hx : (antimix m (bank.comap f) input).Now (ary cl)
      (fun i => Tape.tab (N (f i)) (x i))) :
    Able m (bank.comap f) s (ary cl) input
      (fun i => Tape.tab (N (f i)) (A (f i) (x i)))
      (fun i => W (f i)) (fun i => F (f i)) :=
  ((Able.of_can (b:=bank.comap f) (hh.pair hx)).comp (Able.reindex h (fun i => (f i,x i)))).mono
    (fun _=>by simp) (fun _=>by simp)
variable {ι : Type u} {m : Bool} {cl : Paint} {r : Port}
    {bank : Bank r ι} {N n WA WZ FA FZ : ι → Nat} {hdr : Ty}
    {head : ι → hdr.Cell} {A Z : ι → Op}
abbrev Clock (t:Ty) := p t (p sc sc)
def mark {t:Ty} (n:ι→Nat) (y:ι→Nat→t.Cell) (i:ι) (j:Nat) : (Clock t).Cell :=
  (y i j,Nat.cast (n i)-Nat.cast j,Nat.cast j+1)
theorem timed {t:Ty} {W F U G:ι→Nat}
    (h:(antimix m bank head).FreeWord n) (y:ι→Nat→t.Cell)
    (z:Able m bank hdr t head (fun i=>y i 0) W F)
    (step:Able m (bank.comap (During.i (n:=n))) (p hdr (p w (Clock t))) t
      (fun d=>(head d.i,d.j,mark n y d.i d.j)) (fun d=>y d.i (d.j+1))
      (fun d=>U d.i) (fun d=>G d.i)) :
    Able m bank hdr t head (fun i=>y i (n i)) (fun i=>W i+n i*(U i+2)) (fun i=>F i+n i*G i) := by
  let b:=(antimix m bank head).climbs n (Clock t) (mark n y)
  have base:(antimix m bank head).Moves n (p sc sc) (fun i=>(mark n y i 0).2) :=
    (h.numeralM.pair Can.one).congr fun i=>by
      simp only [mark,natCast_zero,plus_zero,show ∀x:σ.K,x-0=x from fun x=>(apart (add_zero x)).symm]
  have a:b.Now (p sc sc) (fun d=>(mark n y d.i d.j).2) := Can.second.snd.snd
  have q:b.Now (p sc sc) (fun d=>(mark n y d.i (d.j+1)).2) :=
    ((a.fst.sub Can.one).pair (a.snd.add Can.one)).congr fun d=>by
      simp only [mark,natCast_succ];congr 1
      apply apart;rw [add_comm (Nat.cast d.j),←add_assoc,minus_plus,minus_plus]
  have run:=Able.loop (v:=mark n y) (Wb:=fun i _=>U i+0) (Zb:=fun i _=>G i+0)
    (Able.of_can (b:=bank) h.toMoves) (z.fork (Able.of_can base)) (step.fork (Able.of_can q)) h.small
  exact run.fst.mono (fun _=>by simp [Bill.constant,Nat.mul_add];omega) (fun _=>by simp [Bill.constant])
private theorem pow_flip (A:Op) (k:Nat): A^(k+1)=A*A^k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [pow_succ A (k+1),ih,mul_assoc,←pow_succ,ih]
variable [Venue.Char0]
open Pro9.B10.Sparse (Now)
abbrev held {ι:Type u} {m:Bool} {r} {k:Bank r ι} {s t} {x y w z}
    (_:Able m k s t x y w z) := (antimix m k x).extend t y
theorem executePair
    (len : Small bank.B N)
    (degree : (Bench.mk bank.B hdr head : Bench m ι).FreeWord n)
    (ha : Executes m cl bank N head A WA FA)
    (hz : Executes m cl bank N head Z WZ FZ) :
    Able m (bank.comap (Prod.fst : ι × Line → ι)) (p hdr (ary cl)) (p (ary cl) (ary cl))
      (fun i=>(head i.1,Tape.tab (N i.1) i.2))
      (fun i=>(Tape.tab (N i.1) (Z i.1 i.2),Tape.tab (N i.1) (Path.iter (A i.1) (n i.1) (Z i.1) i.2)))
      (fun i => 2*n i.1*WA i.1+(n i.1+1)*WZ i.1+n i.1*(N i.1+2))
      (fun i => 2*n i.1*FA i.1+(n i.1+1)*FZ i.1) := by
  let K := bank.comap (Prod.fst : ι × Line → ι)
  let src (i:ι×Line) := (head i.1,Tape.tab (N i.1) i.2)
  let b := antimix (s:=p hdr (ary cl)) m K src
  have hn : b.FreeWord (fun i=>n i.1) :=
    degree.transfer (f:=Prod.fst) ⟨Can.first,Small.self _⟩
  let S := p (p (ary cl) (ary cl)) (p (ary cl) sc)
  let u (i:ι×Line) (j:Nat) := (A i.1^j) i.2
  let v (i:ι×Line) := Path.sweep (A i.1) (Z i.1) (n i.1) i.2
  let state (i:ι×Line) (j:Nat) : S.Cell :=
    ((Tape.tab (N i.1) (Z i.1 i.2),Tape.tab (N i.1) (v i j)),
      Tape.tab (N i.1) (u i j),Path.coeff (n i.1) j)
  have init : Able m K (p hdr (ary cl)) S src (fun i=>state i 0)
      (fun i=>WZ i.1+0) (fun i=>FZ i.1+0) := by
    refine Able.save hz (Able.of_can ?_)
    refine ((Can.second.pair Can.second).pair (Can.first.snd.pair Can.one)).congr ?_
    intro i
    simp only [state,Path.coeff_zero,u,v,Path.sweep,pow_zero,Op.one_apply];rfl
  let D := During (fun i:ι×Line=>n i.1)
  let f (d:D) := d.i.1
  let a := b.climbs (fun i=>n i.1) (Clock S) (mark (fun i=>n i.1) state)
  have tile : Now a _ _ := Can.second.snd
  have h : Now a _ _ := Can.first.fst
  have ch:=((tile.fst.snd.snd.neg.mul tile.snd.fst).mul (tile.snd.snd.inv fun d=>den d.j)).congr
    fun d=>(Path.coeff_step _ _).symm
  have ax:=(runAt ha f h tile.fst.snd.fst).cong (fun _=>rfl)
    (y':=fun d=>Tape.tab (N (f d)) (u d.i (d.j+1))) (fun d=>by simp only [u,f,pow_flip,Op.mul_apply])
  have load := ax.fork ((runAt ha f h tile.fst.fst.snd).fork (Able.of_can ch))
  let q:=held load
  have z:=runAt (s:=q.tray) (input:=q.env) hz f Can.first.fst.fst Can.second.fst
  let a':=held z
  have add := scaledAdd (cl:=cl) (b:=a') (len.reindex f)
    Can.first.snd.snd.snd Can.first.snd.snd.fst Can.second
  have fin : a'.Moves (fun d=>N (f d)) S (fun d=>state d.i (d.j+1)) := by
    exact (Can.first.fst.snd.snd.fst.fst.fst.pair add).pair (Can.first.snd.fst.pair Can.first.snd.snd.snd)
  have step:=load.save (z.save (Able.of_can fin))
  have run := timed (bank:=K) (hdr:=p hdr (ary cl)) hn state init
    (U:=fun i=>WA i.1+WA i.1+(WZ i.1+N i.1)) (G:=fun i=>FA i.1+FA i.1+FZ i.1) step
  have done := run.fst
  simp only [state,v,Path.sweep_end] at done
  exact done.mono (fun _=>by simp [Nat.mul_add,Nat.add_mul,Nat.mul_assoc];omega)
    (fun _=>by simp [Nat.mul_add,Nat.add_mul,Nat.mul_assoc];omega)
theorem execute
    (len : Small bank.B N)
    (degree : (Bench.mk bank.B hdr head : Bench m ι).FreeWord n)
    (ha : Executes m cl bank N head A WA FA)
    (hz : Executes m cl bank N head Z WZ FZ) :
    Executes m cl bank N head (fun i => Path.iter (A i) (n i) (Z i))
      (fun i => 2*n i*WA i+(n i+1)*WZ i+n i*(N i+2))
      (fun i => 2*n i*FA i+(n i+1)*FZ i) := by
  exact (executePair len degree ha hz).snd
end
variable {mode : Bool} {cl : Paint} {ι : Type u} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.Cell} {N n U V W F G J : ι → Nat} {A B Z : ι → Op}
theorem _root_.Pro8.Label.zero_paid (hw : Small bank.B N) :
    Executes mode cl bank N head (fun _ => 0) N (fun _ => 0) := by
  refine Able.of_can (arrayNow (t:=c cl) (b:=⟨fun t:ι×JointSelector.Line=>bank.B t.1,_,_⟩)
    (n:=fun t=>N t.1) ?_ (fun _ _=>0) Can.zero)
  exact ⟨(Can.len Can.second (hw.reindex Prod.fst)).toPoly _,hw.reindex Prod.fst⟩

theorem collapse {κ:Type u} {B N:κ→Nat} {x y:κ→Line}
    (len:Small B N) :
    Can mode B (p (ary cl) (ary cl)) (ary cl)
      (fun i=>(Tape.tab (N i) (x i),Tape.tab (N i) (y i)))
      (fun i=>Tape.tab (N i) (x i+(1:σ.K) • y i)) N :=
  scaledAdd (cl:=cl) (b:=⟨B,_,_⟩) (x:=x) (y:=y) len Can.one Can.first Can.second
theorem plus (len : Small bank.B N) (a : Executes mode cl bank N head A U F) (b : Executes mode cl bank N head B V G) :
    Executes mode cl bank N head (fun i => A i + B i) (fun i => U i+V i+N i) (fun i => F i+G i) := by
  have go := (Able.fork a b).comp (Able.of_can (collapse (len.reindex Prod.fst)))
  refine (go.cong (fun _ => rfl) (fun t => ?_)).mono (fun _ => le_refl _) (fun _ => by simp)
  apply congrArg (Tape.tab _);funext i;simp [one_mul]
end Pro8.PathPaid
namespace Pro9.B10.Sparse
set_option maxHeartbeats 1500000
def foldRow (L : Nat) (T : Op) (b z : Line) : Nat → Line
  | 0 => z
  | j+1 =>
    let y := foldRow L T b z j
    b + ((Nat.cast L:σ.K)-Nat.cast j)⁻¹ • (T y + ((Nat.cast L:σ.K)-Nat.cast j-(Nat.cast j+1)) • y)
def residueOp (L : Nat) (T : Op) (x : Line) := foldRow L T 0 x L
def correctedOp (L : Nat) (T : Op) (R : Line → Line) (c : σ.K) (x : Line) :=
  foldRow L T x (x + c • R (residueOp L T x)) L
private theorem fold_dot (a b d e f g h:σ.K):a*b+d*(b+e*(f*h+g*h))=(a+d)*b+((f+g)*e*d)*h:=by
  rw [right_distrib a,←right_distrib f,left_distrib d,add_assoc]
  ac_rfl
theorem fold_read (L : Nat) (T H : Op) (s : σ.K) (t : Nat)
    (eig : ∀ x,H (T x) t = s * H x t) (b z : Line) :
    H (foldRow L T b z L) t = predict L s * H b t + residue L s * H z t := by
  have cut (k j : Nat) (hj : k+j=L) :
      (S (term L s) j) * H b t + term L s j * H (foldRow L T b z k) t =
      predict L s * H b t + residue L s * H z t := by
    induction k generalizing j with
    | zero => simp [←hj,foldRow,predict,residue]
    | succ k ih =>
      have h:(Nat.cast L:σ.K)-Nat.cast k=Nat.cast j+1:=by
        symm;apply apart;rw [←hj,natCast_add,natCast_succ,add_comm,←add_assoc,add_comm _ (1:σ.K),←add_assoc,add_comm (1:σ.K)]
      rw [←ih (j+1) (by rw [←hj,Nat.succ_add,Nat.add_succ]),Venue.next,foldRow,term,gain,div_eq_mul_inv]
      simp only [Op.map_add,Op.map_smul,Pi.smul_apply,Pi.add_apply,eig,h]
      rw [show (2*Nat.cast j+1-Nat.cast L:σ.K)=Nat.cast j+1-(Nat.cast k+1) by
        rw [←hj,natCast_add,natCast_succ,twomul,add_assoc];symm;apply apart
        rw [←add_assoc,minus_plus,add_comm]]
      exact fold_dot ..
  simpa only [start,term,zero_mul,one_mul,plus_zero] using cut L 0 (Nat.add_zero _)
namespace Paid
open Pro8.MixedLifts Pro8.PathPaid
variable [Venue.Char0]
set_option maxHeartbeats 2100000
variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port}
    {bank : Bank r ι} {N L U F : ι → Nat} {hdr : Ty}
    {head : ι → hdr.Cell} {T : ι → Op}
private theorem gap {a b:Nat} (h:a<b):(Nat.cast b:σ.K)-Nat.cast a≠0:=by
  have k:(Nat.cast b:σ.K)≠Nat.cast a:=fun e=>ne_of_gt h (cast_inj.mp e)
  exact fun e=>k (subnull e)
theorem fold_paid {V G : ι → Nat} {Z : ι → Line → Line} (inject : Bool)
    {D:ι→Line→Line} (out:Turn (antimix mode bank head) N cl D) (pos:∀i,0<L i)
    (len : Small bank.B N)
    (degree : (antimix mode bank head).FreeWord L)
    (ht : Executes mode cl bank N head T U F) (seed : Carries mode cl bank N head Z V G) :
    Carries mode cl bank N head (fun i x => D i (foldRow (L i) (T i) (if inject then x else 0) (Z i x) (L i)))
      (fun i=>V i+L i*(U i+N i+2)) (fun i=>G i+L i*F i) := by
  let K := bank.comap (Prod.fst : ι × Line → ι)
  let src (i : ι × Line) := (head i.1,Tape.tab (N i.1) i.2)
  let b : Bench mode (ι × Line) := ⟨K.B,p hdr (ary cl),src⟩
  have l : b.FreeWord (fun i=>L i.1) := degree.transfer (b:=b) (f:=Prod.fst) ⟨Can.first,Small.self _⟩
  let S := p (ary cl) (p sc sc)
  let y (i:ι×Line) := foldRow (L i.1) (T i.1) (if inject then i.2 else 0) (Z i.1 i.2)
  let state (i:ι×Line) (j:Nat) : (ary cl).Cell :=
    if L i.1-j=0 then Tape.tab (N i.1) (D i.1 (y i j)) else Tape.tab (N i.1) (y i j)
  let Step := During (fun i:ι×Line=>L i.1)
  let f (d:Step) := d.i.1
  let a := b.climbs (fun i=>L i.1) S (mark (fun i=>L i.1) state)
  have tile : Now a _ _ := Can.second.snd
  have live : a.Now (ary cl) (fun d=>Tape.tab (N (f d)) (y d.i d.j)) :=
    tile.fst.congr fun d=>by change state d.i d.j=_;exact ite_eq_right (ne_of_gt (Nat.sub_pos_of_lt d.hj))
  have den:=tile.snd.fst.inv fun d=>gap d.hj
  have pre:=(runAt ht f Can.first.fst live).fork
    (Able.of_can (den.pair (tile.snd.fst.sub tile.snd.snd)))
  let r:=held pre
  have ax:Now r _ _:=Can.second.fst
  have w : r.FreeWord (fun d=>N (f d)) := ⟨(Can.len ax (len.reindex f)).toPoly _,len.reindex f⟩
  have E : r.FreeReads a id := ⟨Can.first,Small.self _⟩
  have bias : Now (r.scan (fun d=>N (f d))) (c cl)
      (fun t=>(if inject then t.i.i.2 else (0:Line)) t.j) := by
    cases inject
    · exact Can.zero
    · exact lane (x:=fun d=>d.i.2) w Can.first.fst.snd
  let X (d:Step):=y d.i (d.j+1)
  have read:(r.scan (fun d=>N (f d))).Now (c cl) (fun t=>X t.i t.j) :=
    bias.add (Can.first.snd.snd.fst.mul
      ((lane w ax).add (Can.first.snd.snd.snd.mul (lane w (live.transfer E)))))
  have j:a.FreeWord During.j:=⟨Can.second.fst,l.small.during⟩
  have rem:=(l.transfer (FreeReads.climbs b _ (mark (fun i=>L i.1) state))).sub (j.add (.wc 1))
  have finish:=out (x:=X) (f:=f) ⟨Can.first.fst.fst,Small.self _⟩ read
  have step:r.Moves (fun d=>N (f d)) (ary cl) (fun d=>state d.i (d.j+1)) :=
    ((rem.transfer E).toMoves.anyCost.branch
      (arrayNow (t:=c cl) w (fun d=>D (f d) (X d)) finish)
      (arrayNow (t:=c cl) w X read))
  have run:=timed (bank:=K) (hdr:=p hdr (ary cl)) (t:=ary cl)
    (U:=fun i=>U i.1+N i.1) (G:=fun i=>F i.1) l state (seed.cong (fun _=>rfl)
    (fun i=>by unfold state;rw [Nat.sub_zero,ite_eq_right (ne_of_gt (pos _))];rfl)) (pre.save (Able.of_can step))
  exact run.cong (fun _=>rfl) (fun i=>by unfold state;rw [Nat.sub_self,ite_eq_left rfl])
def work (L N U : Nat) := 2*(L*U+2*L)+(2*L+1)*N
def Release (mode : Bool) (cl : Paint) (bank : Bank r ι)
    (N : ι → Nat) {hdr:Ty} (head:ι→hdr.Cell) (a:ι→Line→Line) (W Z:ι→Nat) :=
  ∀ ⦃x C J⦄, Carries mode cl bank N head x C J →
    Feed mode cl (bank.comap Prod.fst) (hdr:=p hdr (ary cl))
      (fun t:ι×Line=>(head t.1,Tape.tab (N t.1) t.2)) (fun t=>N t.1)
      (fun t=>a t.1 (x t.1 t.2)) (fun t=>C t.1+W t.1) (fun t=>J t.1+Z t.1)
theorem corrected {V G : ι → Nat} {R : ι → Line → Line} {scale : ι → σ.K}
    {D : ι → Line → Line}
    (len : Small bank.B N)
    (degree : (antimix mode bank head).FreeWord L)
    (factor : (antimix mode bank head).Now sc scale)
    (ht : Executes mode cl bank N head T U F)
    (repair : Release mode cl bank N head R V G)
    (pos:∀i,0<L i) (out : Turn (antimix mode bank head) N cl D) :
    Carries mode cl bank N head (fun i x => D i (correctedOp (L i) (T i) (R i) (scale i) x))
      (fun i=>work (L i) (N i) (U i)+V i)
      (fun i=>2*L i*F i+G i) := by
  let K := bank.comap (Prod.fst : ι × Line → ι)
  let b := antimix (s:=p hdr (ary cl)) mode K (fun i=>(head i.1,Tape.tab (N i.1) i.2))
  have E : b.FreeReads (antimix mode bank head) Prod.fst := ⟨Can.first,Small.self _⟩
  let q i := residueOp (L i) (T i)
  have Q := fold_paid (V:=fun _=>0) (G:=fun _=>0) (Z:=fun _ x=>x) false .skip pos len degree ht (Able.of_can Can.second)
  obtain ⟨n,s,y,v,get⟩:=repair Q
  let t:=b.extend s y
  have e:=FreeReads.extend (t:=s) b y
  let z i x := x + scale i • R i (q i x)
  have seed : Carries mode cl bank N head z (fun i=>0+L i*(U i+N i+2)+V i+N i) (fun i=>0+L i*F i+G i+0) :=
    v.save (Able.of_can (arrayNow (t:=Ty.c cl) (n.transfer e) (fun i=>z i.1 i.2)
      ((lane (x:=Prod.snd) (n.transfer e) Can.first.snd).add
        ((factor.transfer ((FreeReads.scan t _).next (e.next E))).mul get))))
  refine (fold_paid true out pos len degree ht seed).mono (fun i=>?_) (fun i=>?_)
  · simp only [work,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_assoc];omega
  · simp only [Nat.mul_assoc];omega
end Paid
end Pro9.B10.Sparse
namespace Pro8.JordanPath
theorem wedge {x z:Op} (y:Op) (h:x*z= -(z*x)) :
    x*y*z-z*(x*y)=x*(y*z+z*y) := by
  rw [left_distrib,←mul_assoc,←mul_assoc,←mul_assoc,h,neg_mul,sub_eq_add_neg]
end Pro8.JordanPath
namespace Pro8.JordanProduct
theorem restore [Venue.Char0] (k : Nat) (v : Line) :
    ((2:σ.K)⁻¹)^k • ((2:σ.K)^k • v) = v := by
  have h:((2:σ.K)⁻¹)^k * (2:σ.K)^k=1:=by
    induction k with
    | zero=>rw [pow_zero,pow_zero,one_mul]
    | succ k ih=>
      rw [pow_succ,pow_succ,mul_assoc,mul_left_comm ((2:σ.K)⁻¹),←mul_assoc,ih,one_mul]
      exact inv_mul_cancel two_ne_zero
  funext i;rw [Pi.smul_apply,Pi.smul_apply,←mul_assoc,h,one_mul]
end Pro8.JordanProduct
namespace Pro8.JordanTape
abbrev TapeTy (cl : Paint) := a (c cl)
end Pro8.JordanTape
end
section
namespace Pro8.Tree
open Pro8.JordanWigner (gamma skew square)
open Pro8.JordanPath
set_option maxHeartbeats 1000000
variable [σ:Venue] {k r i j:Nat}
def twist (i:Nat) (x:Op):=if i%2=1 then -x else x
def edge (k:Nat) (B:Nat→Op) (i j:Nat) :=
 if 0<j ∧ j<k then twist i (B j*B i) else 0
def bank (k:Nat) (B:Nat→Op) :=
 S (fun i=>edge k B (i/2) (2*i)+edge k B (i/2) (2*i+1)) (((k+3)/4)*2)
structure Laws (k:Nat) (B:Nat→Op) : Prop where
 sq : ∀ i<k,B i*B i=twist i 1
 skew : ∀ i<k,∀ j<k,i≠j→B i*B j= -(B j*B i)
variable {B:Nat→Op} (q:Laws k B)
include q
theorem walk (hr:r≤k) (even:r%2=0) : Path.ad (bank k B) (S B r)=(2:σ.K) • S B (min (4*r) k):=by
 let X:=S B r
 let f j:=if j<min (4*r) k then B j else 0
 have e {i}(hi:i<k):B i*X+X*B i=if i<r then twist i (1+1) else 0:=by
  unfold X
  rw [S_lmul,S_mul,←S_add,←S_delta (fun i=>twist i (1+1))]
  refine S_congr fun j hj=>?_
  split
  · subst j; rw [q.sq i hi]; unfold twist;split;rw [neg_plus];rfl
  · rw [q.skew i hi j (lt_of_lt_of_le hj hr) (by omega),neg_add_cancel]
 have a {i j}(hi:i<k)(l:4*i≤j)(u:j≤4*i+3):
     edge k B i j*X-X*edge k B i j=
       (f j+f j)-(if j<r then twist i (twist j (B i+B i)) else 0):=by
  unfold edge f
  by_cases z:j=0
  · subst j;have :i=0:=by omega
    subst i;by_cases h:0<r <;> simp [h,twist,zero_mul,mul_zero,diagonal,add_zero,show (0<min (4*r) k)↔(0<r) by omega]
  by_cases h:j<k
  · rw [ite_eq_left ⟨by omega,h⟩]; simp only [show (j<min (4*r) k)↔(i<r) by omega]
    have v:B j*B i*X-X*(B j*B i)=B j*(B i*X+X*B i)-(B j*X+X*B j)*B i:=by
     rw [left_distrib,right_distrib,←mul_assoc,←mul_assoc,←mul_assoc (B j),add_comm (B j*X*B i),add_cut]
    rw [e (i:=i) (by omega),e h] at v
    rw [show twist i (B j*B i)*X-X*twist i (B j*B i)=twist i (B j*B i*X-X*(B j*B i)) by unfold twist;split;rw [neg_mul,mul_neg,sub_eq_add_neg,sub_eq_add_neg,neg_plus];rfl,v]
    by_cases g:i%2=1 <;> by_cases m:j<r <;> by_cases b:i<r <;> by_cases c:j%2=1 <;>
      simp only [twist,g,m,b,c,ite_false,ite_true,zero_mul,mul_zero,mul_neg,neg_mul,
        left_distrib,right_distrib,mul_one,one_mul,sub_eq_add_neg,neg_plus,opp,plus_zero,show -(0:Op)=0 by rw [←zero_sub,diagonal]]
  · simp [h,mul_zero,zero_mul,add_zero,show ¬j<r by omega,show ¬j<min (4*r) k by omega,diagonal]
 have lens:S f ((((k+3)/4)*2)*2)=S B (min (4*r) k):=
  S_lens B id id (fun j=>j<min (4*r) k) (fun j h=>⟨by simp;omega,h,rfl⟩) (fun j _ h=>⟨h,rfl⟩)
 rw [Path.ad,bank,S_mul,S_lmul,←S_sub,Op.dbl,←lens,blocks f,←S_add]
 refine S_congr fun i hi=>?_
 rw [right_distrib,left_distrib,spread,a (i:=i/2) (by omega) (by omega) (by omega),a (i:=i/2) (by omega) (by omega) (by omega),
  ←spread]
 simp only [show (2*i+1<r)↔(2*i<r) by omega]
 have t (v:Op):twist (i/2) (twist (2*i) v)+twist (i/2) (twist (2*i+1) v)=0:=by
  simp only [twist,show (2*i)%2=0 by omega,show (2*i+1)%2=1 by omega]
  split <;> simp [opp,add_comm] <;> exact (add_comm ..).trans (neg_add_cancel _)
 rw [show (if 2*i<r then twist (i/2) (twist (2*i) (B (i/2)+B (i/2))) else 0)+
          (if 2*i<r then twist (i/2) (twist (2*i+1) (B (i/2)+B (i/2))) else 0)=0 from by split;exact t _;exact add_zero _]
 rw [rotate,sub_eq_add_neg,show -(0:Op)=0 by rw [←zero_sub,diagonal],add_zero,Nat.mul_comm i]
 simp only [Venue.next,start,Nat.add_zero,plus_zero]
theorem tree {h:Nat} (even:r%2=0)(lower:4^(h-1)*r≤k)(top:k≤4^h*r):
    Path.iter (bank k B) h (S B r)=(2:σ.K)^h • S B k:=by
 have u (j:Nat)(l:j≤h):Path.iter (bank k B) j (S B r)=(2:σ.K)^j • S B (min (4^j*r) k):=by
  induction j with
  | zero=>rw [Path.iter,pow_zero,Nat.pow_zero,Nat.one_mul,Nat.min_eq_left
     ((Nat.le_mul_of_pos_left _ (Nat.pow_pos (n:=h-1) (by decide))).via lower),Op.smul_one]
  | succ j ih=>
    have s:4^j*r≤k:=(Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (show j≤h-1 by omega))).via lower
    rw [Path.iter,ih (by omega),Nat.min_eq_left s,←show ∀ a b, Path.jaw a a b=Path.ad a b from fun _ _=>rfl,
     Path.jaw_smul,show Path.jaw (bank k B) (bank k B) (S B (4^j*r))=_ from walk q s (by rw [Nat.mul_mod,even];simp),
     pow_succ,Op.smul_mul_smul,Nat.pow_succ,show 4^j*4*r=4*(4^j*r) by ac_rfl]
 rw [u h (le_refl _),Nat.min_eq_right top]
end Pro8.Tree
namespace Pro8.Path
variable [σ:Venue]
theorem pencil [Venue.Char0] (m:Nat) (T:Nat→Op) (n:Nat) (D:Nat→Op) (g:Nat→Nat)
    (inside:∀j<n,g j<m) (unit:∀i<m,T i*T i=1)
    (apart:∀i<m,∀j<m,i≠j→Commute (T i) (T j))
    (away:∀i<m,∀j<n,i≠g j→Commute (T i) (D j)):
    S D n - (2:σ.K)⁻¹ • iter (S T m) 2 (S D n)=
      S (fun j=>T (g j)*D j*T (g j)) n:=by
  let A:=S T m
  have spread (X:Nat→Op):ad A (S X n)=S (fun j=>ad A (X j)) n:=jaw_sum A A X n
  change S D n-(2:σ.K)⁻¹ • ad A (ad A (S D n))=_
  rw [spread,spread,←Op.sum_smul,←S_sub]
  refine S_congr fun j h=>?_
  have u:=inside j h
  have e (B:Op) (p:∀i<m,i≠g j→Commute (T i) B):ad A B=ad (T (g j)) B:=by
    rw [ad,show A=S T m from rfl,S_mul,S_lmul,←S_sub]
    refine S_pick u ?_
    intro i hi ne;rw [(p i hi ne).eq,diagonal]
  rw [e _ (fun i hi=>away i hi j h),e _ (fun i hi ne=>by
    have c:=apart i hi _ u ne
    have d:=away i hi j h ne
    exact (c.mul_right d).sub_right (d.mul_right c))]
  have sq:=unit _ u
  rw [show ad (T (g j)) (ad (T (g j)) (D j))=(2:σ.K) • (D j - T (g j)*D j*T (g j)) by
        rw [ad,ad,Op.mul_sub,Op.sub_mul,←mul_assoc,sq,one_mul,mul_assoc (D j),sq,
          mul_one,←mul_assoc,Op.dbl,sub_eq_add_neg _ (_-_),oppminus],
      ←Op.smul_mul_smul,inv_mul_cancel two_ne_zero,Op.smul_one,minusminus]
end Pro8.Path
namespace Pro8.Match
variable [σ:Venue]
open Pro8.WeightedAdjacency (signed)
def sign (p q x : Nat) := signed x p * signed x q
def countBits (x n : Nat) := Bill.total (fun i=>if x.testBit i then 1 else 0) n
def flag (p q x : Nat) := (countBits x p + countBits x q) % 2
theorem parity (n : Nat) : (-1:σ.K)^(n%2) = (-1:σ.K)^n := by
  have h (m:Nat):(-1:σ.K)^(2*m)=1:=by
    induction m with
    | zero=>rw [Nat.mul_zero,pow_zero]
    | succ m ih=>rw [Nat.mul_succ,pow_add,ih,pow_succ,pow_one,one_mul,neg_mul,mul_neg,opp,one_mul]
  conv => rhs; rw [←Nat.mod_add_div n 2, pow_add,h,mul_one]
theorem signed_flag (p q x : Nat) : (-1:σ.K)^(flag p q x) = sign p q x := by
  rw [flag, parity, pow_add]
  rfl
def phase (n : Nat) : σ.K := (-1)^(n/2)
private theorem phase_unit (n : Nat) : phase n * phase n = 1 := by
  rw [phase,←pow_add,←two_mul,←parity,Nat.mul_mod_right,pow_zero]
private theorem phase_neg (n : Nat) : phase (n+2) * phase n = -1 := by
  have h : phase (n+2) = -phase n := by
    rw [phase,phase,show (n+2)/2=n/2+1 from Nat.add_mul_div_right n 1 (by decide : 0<2),pow_succ,mul_neg,mul_one]
  rw [h, neg_mul, phase_unit]
theorem phase_flip [Venue.Char0] {n i : Nat} (hi : i<n) (x : Nat) :
    phase (countBits x n+1) * phase (countBits (WeightedAdjacency.flip x i) n)=
      if x.testBit i then -1 else 1 := by
  have c (s n:Nat):(Nat.cast (countBits s n):σ.K)=WeightedAdjacency.subset n WeightedAdjacency.unity s:=by
    unfold countBits WeightedAdjacency.subset WeightedAdjacency.unity
    induction n with
    | zero=>rw [Bill.Prefix.start,start,natCast_zero]
    | succ n ih=>rw [Bill.Prefix.step,Venue.next,natCast_add,ih];split <;> simp only [natCast_one,natCast_zero]
  have e:=WeightedAdjacency.delta hi WeightedAdjacency.unity x
  rw [←c,←c] at e
  cases q:x.testBit i <;>simp [q,WeightedAdjacency.unity] at e
  · have a:=congrArg Neg.neg e
    rw [oppminus,opp] at a
    have h:countBits (WeightedAdjacency.flip x i) n=countBits x n+1:=cast_inj.mp ((reverse_eq a).trans (natCast_succ _).symm)
    rw [h,phase_unit];rfl
  · have h:countBits x n=countBits (WeightedAdjacency.flip x i) n+1:=cast_inj.mp ((reverse_eq e).trans (natCast_succ _).symm)
    rw [h,phase_neg];rfl

theorem edge_phase [Venue.Char0] {n i : Nat} (hi : i<n) (w : WeightedAdjacency.Line) (x : Nat) :
    phase (countBits x n+1) * phase (countBits (WeightedAdjacency.flip x i) n) *
      (WeightedAdjacency.subset n w (WeightedAdjacency.flip x i)-WeightedAdjacency.subset n w x) = w i := by
  rw [phase_flip hi,←oppminus,WeightedAdjacency.delta hi]
  cases x.testBit i <;>simp [neg_mul,opp,one_mul]
end Pro8.Match
end
section
namespace Pro8.JordanProduct
open Pro8.JordanWigner (generator square skew)
open Pro8.JordanPath
set_option maxHeartbeats 1350000
variable {m a n i j : Nat}
def bit (m d i:Nat):=m*d+i
theorem different (j:Nat) {d e:Nat} (hi:i<m) (h:d<e) : bit m d i<bit m e j:=by
  have l:=Nat.add_lt_add_left hi (m*d)
  rw [←Nat.mul_succ] at l
  exact lt_of_lt_of_le l (le_trans (Nat.mul_le_mul_left m h) (le_add_right ..))
variable [σ:Venue]
def sign (m a d i:Nat):=generator a (bit m d i)
structure Chart (m a n:Nat) where
 factor : Nat→Nat→Nat→Op
 weight : Nat→Op
 ff : ∀ d e i j k l,d<e→e<n→i<m→j<m→k<m→l<m→Commute (factor d i j) (factor e k l)
 fw : ∀ d i j k,d<n→i<m→j<m→k<m→Commute (factor d i j) (weight k)
 tf : ∀ d e i j k,d≤n→e<n→i<m→j<m→k<m→Commute (sign m a d i) (factor e j k)
 tw : ∀ d i j,d≤n→i<m→j<m→Commute (sign m a d i) (weight j)
variable (c:Chart m a n)
def word:Nat→Nat→Op
 |0,_=>1
 |d+1,i=>S (fun j=>c.factor d i j*word d j) m
theorem word_comm {x:Op} (d:Nat) (i:Nat)(hi:i<m) (f:∀r<d,∀j<m,∀k<m,Commute x (c.factor r j k)):
 Commute x (word c d i):=by
 induction d generalizing i with
 |zero=>exact Commute.one_right _
 |succ d ih=>exact Commute.sum_right _ _ _ fun k hk=>(f d (lt_succ_self _) i hi k hk).mul_right (ih k hk fun r p=>f r (lt_succ_of_lt p))
def link (d i k:Nat):=sign m a (d+1) i*sign m a d k*c.factor d i k
def stage (d:Nat):=S (fun i=>S (link c d i) m) m
def layer (d:Nat):=S (fun i=>sign m a d i * word c d i) m
def finish:=S (fun i=>c.weight i*sign m a n i) m
def Chart.earlier:=S (stage c) n
def Chart.marker:=layer c 0
def Chart.output:=S (fun i=>word c n i*c.weight i) m
open Path
theorem hit {d e i j k:Nat}(hd:d≤e)(h:e<n)(p:i<m)(q:j<m)(r:k<m):
 jaw (link c e i j) (link c e i j) (sign m a d k)=if d=e ∧ j=k
 then (2:σ.K) • (sign m a (e+1) i*c.factor e i j) else 0:=by
 have t:=c.tf d e k i j (Nat.le_trans hd (le_of_lt h)) h r p q
 rw [link,jaw,mul_assoc _ (c.factor ..),←t.eq,←mul_assoc,←mul_assoc (sign m a d k),
   ←Op.sub_mul]
 unfold sign
 rw [wedge _ (skew a (bit m (e+1) i) (bit m d k) (ne_of_gt (different i r (show d<e+1 by omega))))]
 split
 · next u=>obtain ⟨rfl,rfl⟩:=u;rw [square,left_distrib,mul_one,right_distrib,Op.dbl]
 next u=>
 have z:bit m e j≠bit m d k:=by
   by_cases b:d=e
   · subst e;exact fun v=>u ⟨rfl,Nat.add_left_cancel v⟩
   exact ne_of_gt (different j r (by omega))
 rw [skew a _ _ z,neg_add_cancel,mul_zero,zero_mul]
theorem pulse {d:Nat}(h:d≤n){u v:Op}
 (l:∀e<d,∀i<m,u*sign m a e i=sign m a e i*v)
 (f:∀e<d,∀i<m,∀j<m,Commute u (c.factor e i j)∧Commute v (c.factor e i j)):
 jaw u v (iter c.earlier d c.marker)=(2:σ.K)^d •
   S (fun i=>jaw u v (sign m a d i)*word c d i) m:=by
 induction d generalizing u v with
 |zero=>simp only [iter,Chart.marker,layer,word,mul_one,jaw_sum,pow_zero,Op.smul_one]
 |succ d ih=>
  let Y:=iter c.earlier d c.marker
  have b:=le_of_lt (show d<n from h)
  have z:jaw u v Y=0:=by
    rw [show Y=iter _ _ _ from rfl,ih b (fun _ a=>l _ (lt_succ_of_lt a)) (fun _ a=>f _ (lt_succ_of_lt a)),S_null (fun i hi=>by rw [jaw,l d (lt_succ_self _) i hi,diagonal,zero_mul])]
    exact Op.point fun _ _=>mul_zero _
  have g (e:Nat)(t:e<n)(i:Nat)(p:i<m)(j:Nat)(q:j<m):
      jaw u v (ad (link c e i j) Y)=if e=d then
       (2:σ.K)^(d+1) • (jaw u v (sign m a (d+1) i)*(c.factor d i j*word c d j)) else 0:=by
    by_cases w:e<d
    · have m:=l _ (Nat.succ_lt_succ w) i p
      have a:=l _ (lt_succ_of_lt w) j q
      have r:=f _ (lt_succ_of_lt w) i p j q
      rw [ite_eq_right (ne_of_lt w)]
      exact jaw_mute (Commute.mul_right (by rw [Commute,←mul_assoc,m,mul_assoc,turn (by exact square ..) a,mul_assoc]) r.1)
        (Commute.mul_right (by rw [Commute,←mul_assoc,turn (by exact square ..) m,mul_assoc,a,mul_assoc]) r.2) z
    have G (s:Nat)(a:s<d)(x:Nat)(r:x<m)(y:Nat)(v:y<m):Commute (link c e i j) (c.factor s x y):=
      ((c.tf _ _ _ _ _ t (lt_of_lt_of_le a b) p r v).mul_left
       (c.tf _ _ _ _ _ (le_of_lt t) (lt_of_lt_of_le a b) q r v)).mul_left
       (c.ff _ _ _ _ _ _ (by omega) t r v p q).symm
    have H:=ih b (u:=link c e i j) (v:=link c e i j)
     (fun s a x r=>subnull ((hit c (by omega) t p q r).trans (ite_eq_right (by omega))))
     (fun s a x r y v=>⟨G s a x r y v,G s a x r y v⟩)
    change jaw u v (jaw _ _ _)=_
    rw [H,S_pick q (fun k r h=>by rw [hit c (by omega) t p q r,ite_eq_right (by omega),zero_mul]),hit c (by omega) t p q q]
    split
    · next a =>
      obtain ⟨rfl,_⟩:=a
      have m:Commute v (c.factor d i j*word c d j):=(f d (lt_succ_self _) i p j q).2.mul_right
        (word_comm c d j q fun s a x r y b=>(f s (lt_succ_of_lt a) x r y b).2)
      rw [ite_eq_left rfl,Op.smul_mul,←Op.smul_mul_smul,←pow_succ,jaw_smul,mul_assoc,jaw,
        mul_assoc _ _ v,←m.eq,←mul_assoc u,←mul_assoc _ v,←Op.sub_mul];rfl
    rw [ite_eq_right (by omega),zero_mul,jaw_smul,jaw_zero]
    exact Op.point fun _ _=>mul_zero _
  change jaw u v (ad (S (stage c) n) Y)=_
  simp only [stage,ad,S_lmul,S_mul,←S_sub,jaw_sum] at g ⊢
  rw [S_pick h (fun e t w=>S_null fun i p=>S_null fun j q=>(g e t i p j q).trans (ite_eq_right w)),←Op.sum_smul]
  refine S_congr fun i p=>?_
  rw [word,S_lmul,←Op.sum_smul]
  exact S_congr fun j q=>(g d h i p j q).trans (ite_eq_left rfl)
theorem charge :
    let W:=finish c
    let B:=Path.iter c.earlier n c.marker
    W*B+B*W=(2:σ.K)^(n+1) • c.output:=by
  intro W B
  unfold W finish
  rw [S_lmul,S_mul,←S_add,Chart.output,←Op.sum_smul]
  refine S_congr fun i p=>?_
  have r (d:Nat)(t:d≤n)(j:Nat)(q:j<m):
      jaw (c.weight i*sign m a n i) (-(c.weight i*sign m a n i)) (sign m a d j)=
      if d=n ∧ j=i then (2:σ.K) • c.weight i else 0:=by
    rw [skewed,←mul_assoc (sign m a d j),(c.tw d j i t q p).eq,mul_assoc,mul_assoc,←left_distrib]
    split
    · next h=>obtain ⟨rfl,rfl⟩:=h;unfold sign;rw [square,left_distrib,mul_one,Op.dbl]
    next h=>
    have z:bit m n i≠bit m d j:=by
       by_cases b:d=n
       · subst d;exact fun v=>h ⟨rfl,(Nat.add_left_cancel v).symm⟩
       exact ne_of_gt (different i q (by omega))
    unfold sign;rw [skew a _ _ z,neg_add_cancel,mul_zero]
  have f d t j q k v:=((c.fw d j k i t q v p).symm.mul_left (c.tf n d i j k (le_refl _) t p q v))
  rw [←skewed,pulse c (le_refl _)
    (fun d t j q=>subnull ((r d (le_of_lt t) j q).trans (ite_eq_right (by omega))))
    (fun d t j q k v=>⟨f d t j q k v,(f d t j q k v).neg_left⟩),
    S_pick p (fun j q h=>by rw [r n (le_refl _) j q,ite_eq_right (by omega),zero_mul]),
    r n (le_refl _) i p,ite_eq_left ⟨rfl,rfl⟩,Op.smul_mul,←Op.smul_mul_smul,←pow_succ,
    (word_comm c n i p fun d t j q k v=>(c.fw d j k i t q v p).symm).eq]

end Pro8.JordanProduct
end
end
