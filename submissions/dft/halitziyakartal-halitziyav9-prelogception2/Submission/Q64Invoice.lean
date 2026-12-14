import Submission.BareRadial
import Submission.JointRate
import Submission.SparseWalsh
import Submission.SpinPlan
import Submission.WeightedAdjacencyClosed

section

namespace Pro9.B10.Q64
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JordanTape Pro8.WeightedAdjacency Pro8.JordanWigner Pro8.Slab
open Pro8.CliffordCNOT (Row)
noncomputable section
set_option maxHeartbeats 1200000

abbrev Form := Bool × ℕ
abbrev tagTy := p w w
def label (on : Bool) : ℕ := if on then 1 else 0
def tag (u : Form) : tagTy.T := (label u.1,u.2)
def task (u : Form) : Op := if u.1 then Pro8.Orbit.standard u.2 else H u.2 0
def line (u : Form) : Row → Row :=
  if u.1 then adj u.2 signed else WHT.walshLine u.2

theorem walsh_image (k : ℕ) (x : Row) :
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

def master (requests : Form → Multiset Form) : Family Form tagTy where
  data := tag
  width u := 2^u.2
  bound u := 2^u.2
  op := task
  requests := requests

variable {mode : Bool} {cl : Paint}
abbrev socket (cl : Paint) := some (p tagTy (TapeTy cl),TapeTy cl)

def invoke (mode : Bool) (cl : Paint) (on : Bool) :
    Code mode (socket cl) (p w (ary cl)) (ary cl) :=
  .comp (.fork (.fork (.atom (.lit (label on))) (.atom .fst)) (.atom .snd)) .call

theorem invoke_ok (mode : Bool) {q : Handler (socket cl)} {k fee room : ℕ} {on : Bool}
    {x y : Tape ℂ} (h : (q (tag (on,k),x)).OK y fee room) :
    ((invoke mode cl on).run q (k,x)).OK y (fee+6+1) (max 1 room) := by
  have le : label on ≤ 1 := by cases on <;> decide
  obtain ⟨e,t,b,v⟩ := h
  change (q ((label on,k),x)).work ≤ fee at t
  change (q ((label on,k),x)).peak ≤ room at b
  constructor
  · exact e
  · simp only [invoke,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.word,Bill.one]
    omega
  · simp only [invoke,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.word,Bill.one]
    omega
  · exact ⟨⟨⟨trivial,trivial,trivial⟩,trivial,trivial⟩,v⟩

variable {req : Form → Multiset Form} {ι : Type}
theorem available (on : Bool) (frame : ι → (master req).Frame cl) (k : ι → ℕ)
    (allow : ∀ i, (on,k i) ∈ req (frame i).job.1) :
    Performs mode cl (((master req).bank cl).comap frame) k (fun i => line (on,k i))
      (fun i _ => (frame i).price (on,k i)+6) := by
  refine ⟨invoke mode cl on,0,fun i x => ?_⟩
  have call := (frame i).ok ((on,k i),x) (allow i)
  have v := invoke_ok mode (cl := cl) (on := on) (k := k i) (x := Tape.tab (2^k i) x)
    (q := (frame i).run) (y := Tape.tab (2^k i) (task (on,k i) x)) call
  rw [show Tape.tab (2^k i) _ = _ from image (on,k i) x] at v
  exact v.mono le_rfl (by simp only [Bank.cap,pow_zero]; exact le_rfl)

theorem spend {r : Port} {b : Bank r ι} {s t : Ty} {x : ι → s.T} {y : ι → t.T}
    {U F Z : ι → ℕ} (h : Able mode b s t x y U (fun i => F i+6*Z i)) :
    Able mode b s t x y (fun i => U i + Z i) F := by
  obtain ⟨code,C,d,ok⟩ := h
  refine ⟨code,C+6,d,fun i => (ok i).mono ?_ le_rfl⟩
  dsimp only
  nlinarith

end
end Pro9.B10.Q64

end

section


namespace Pro8.CodedOrbit
open Finset Pro8.ListCode64 Pro8.JointSelector Pro8.ChargedChart Pro8.CodedWalsh
noncomputable section
set_option maxHeartbeats 2400000

def shuffle (a r δ t : ℕ) := if r<slots a then move r δ t else t

def score (a r δ : ℕ) (moment : Bool) (q t : ℕ) :=
  let s := q/queries a
  let j := q%queries a+1
  let w := coefficient (slots a) (3*a) s * if moment then (j:ℂ) else 1
  (if r=0 then w else 1) *
    if r<slots a then
      pulse s (frequency a (move r δ t%volume a) j) r * gain a r j δ true t
    else if δ=0 then 1 else 0


variable {a r δ H k : ℕ}














end
end Pro8.CodedOrbit

end

section

namespace Pro8.PackedTags
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.Orbit Pro8.ChargedChart
noncomputable section
set_option maxHeartbeats 1600000
universe u

abbrev deckTy := p w (a (a moveTy))
def size (a k : ℕ) := 2^offset a k
def deck (a k : ℕ) : deckTy.T :=
  (size a k,Tape.tab (width a) fun j => Tape.tab (size a k) (effect a k j))

variable {mode : Bool} {ι : Type u} {b : Bench mode ι} {A K H : ι → ℕ}


end
end Pro8.PackedTags

end

section


namespace Pro8.CodedOrbit
open Finset Pro8.ListCode64 Pro8.JointSelector Pro8.ChargedChart Pro8.CodedWalsh
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 2300000
universe u

abbrev tileTy := p w (p w (p w (p (a w) (a (a sc)))))
def tile (a r δ : ℕ) (moment : Bool) : tileTy.T :=
  (volume a,6*slots a,width a,Tape.tab (volume a) (shuffle a r δ),
    Tape.tab (width a) fun q => Tape.tab (volume a) (score a r δ moment q))

variable {mode : Bool} {cl : Paint} {ι : Type u} {b : Bench mode ι}
    {A P D Q T H : ι → ℕ}







variable {moment : Bool}



end
end Pro8.CodedOrbit

end

section


namespace Pro8.CodedOrbit
open Finset Pro8.ListCode64 Pro8.JointSelector Pro8.ChargedChart
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.MixedLifts (Executes)
noncomputable section
set_option maxHeartbeats 3000000
universe u

def raised (k : ℕ) := if k%2=0 then k+1 else k


variable {mode : Bool} {cl : Paint} {ι : Type u} {r : Port} {bank : Bank r ι}
    {hdr : Ty} {head : ι → hdr.T} {A P D K H N price : ι → ℕ}
    {f g : ι → Op} {U V F G : ι → ℕ} {moment : Bool}
local notation "Run" => Executes mode cl bank N (hdr := hdr) head


local notation "env" => antimix mode bank head
local notation "Vol" => (fun i => 2^H i)
local notation "Signed" => CliffordCNOT.Signed mode cl bank (fun i => width (A i)) (fun i _ => price i)







end
end Pro8.CodedOrbit

end

section


namespace Pro8.CodedOrbit
open Finset Pro8.ListCode64 Pro8.JointSelector Pro8.ChargedChart Pro8.CodedWalsh
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.MixedLifts (Executes)
noncomputable section
set_option maxHeartbeats 3000000
universe u

abbrev packageTy := p (p w w) (p (a tileTy) PackedTags.deckTy)
def package (a p k : ℕ) (moment : Bool) : packageTy.T :=
  ((k%2,offset a k),Tape.tab 64 (fun δ => tile a p δ moment),PackedTags.deck a (raised k))



variable {mode : Bool} {cl : Paint} {ι : Type u} {r : Port} {bank : Bank r ι}
    {A P K H price : ι → ℕ} {moment : Bool}
local notation "label" => (fun i => package (A i) (P i) (K i) moment)
local notation "Vol" => (fun i => 2^H i)
local notation "Run" => Executes mode cl bank Vol (hdr := packageTy) label
local notation "Signed" => CliffordCNOT.Signed mode cl bank (fun i => width (A i)) (fun i _ => price i)



end
end Pro8.CodedOrbit

end

section


namespace Pro8.CodedOrbit
open Finset Pro8.ListCode64 Pro8.JointSelector Pro8.ChargedChart
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 3100000
universe u

def tagBits (a : ℕ) := offset a (depth a + 1)
def auxiliary (a : ℕ) := 2^tagBits a + depth a
structure Size where
  a : ℕ
  H : ℕ
  fit : tagBits a ≤ H




def volumeN (s : Size) := 2^s.H


variable {ι : Type u} {cl : Paint} {mode : Bool} {B : ℕ → ℕ}









end
end Pro8.CodedOrbit

end

section


namespace Pro8.CodedOrbit
open Finset Pro8.ListCode64 Pro8.JointSelector Pro8.ChargedChart
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 2300000



theorem local_bound (a : ℕ) :
    volume a ≤ auxiliary a ∧ auxiliary a + 2 ≤ 2^(tagBits a + 2) := by
  have h : volume a ≤ 2^tagBits a := by
    rw [volume_binary]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)
  have hl : depth a ≤ slots a :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
  have hs : slots a ≤ volume a := by
    rw [volume_binary]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hp := Nat.two_pow_pos (tagBits a)
  rw [auxiliary,pow_add,show 2^2=4 by decide]
  omega

theorem local_absorbed {s : Size} {d D : ℕ} (hd : d≤D)
    (h : D*(tagBits s.a+2) ≤ s.H) : (auxiliary s.a+2)^d ≤ volumeN s := by
  calc
    _ ≤ (2^(tagBits s.a+2))^d := Nat.pow_le_pow_left (local_bound s.a).2 _
    _ ≤ _ := by
      rw [←pow_mul,Nat.mul_comm (tagBits s.a+2)]
      exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_right _ hd).trans h)



variable {mode : Bool} {cl : Paint} {B : ℕ → ℕ}





end
end Pro8.CodedOrbit

end

section


namespace Pro9.B10.Q64
open Filter Pro8.SpinBlock Pro8.ListCode64 Pro8.ChargedChart Pro8.CodedOrbit
noncomputable section
set_option maxHeartbeats 600000

lemma log_growth : Tendsto (Nat.log 2) atTop atTop :=
  tendsto_atTop.2 fun c => (eventually_ge_atTop (2^c)).mono fun _ h =>
    Nat.le_log_of_pow_le (by decide) h

lemma exponential (C d : ℕ) : ∀ᶠ k : ℕ in atTop, C*(k+1)^d ≤ 2^k := by
  filter_upwards [JointRate.polynomial_volume ((C*2^d : ℕ):ℝ) d,
    eventually_ge_atTop 1] with k h hk
  calc
    _ ≤ C*(2*k)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = C*2^d*k^d := by rw [mul_pow,mul_assoc]
    _ ≤ _ := by exact_mod_cast h

theorem scale_square (x : ℕ) : x*(Nat.log 2 (x+1)+1) ≤ (scale x)^2 ∧
    (scale x)^2 ≤ 4*x*(Nat.log 2 (x+1)+1)+1 := by
  let y := x*(Nat.log 2 (x+1)+1)
  have a := Nat.lt_succ_sqrt' (y-1)
  rw [Nat.succ_eq_add_one] at a
  have b := Nat.sqrt_le' (y-1)
  change y ≤ (Nat.sqrt (y-1)+1)^2 ∧ (Nat.sqrt (y-1)+1)^2 ≤ _
  constructor
  · omega
  rw [mul_assoc]
  change _ ≤ 4*y+1
  nlinarith [Nat.sub_le y 1, Nat.le_mul_self (Nat.sqrt (y-1))]

theorem scale_lower (x : ℕ) : x ≤ (scale x)^2 :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (scale_square x).1

theorem scale_small (p : ℕ) : ∀ᶠ x : ℕ in atTop, p*scale x ≤ x := by
  have growth : Tendsto (fun x : ℕ => Nat.log 2 (x+1)) atTop atTop :=
    log_growth.comp (tendsto_atTop_mono (fun x : ℕ => Nat.le_succ x) tendsto_id)
  filter_upwards [growth.eventually (exponential (16*p^2) 1),
    eventually_ge_atTop (p^2+1)] with x h hx
  have a : 16*p^2*(Nat.log 2 (x+1)+1) ≤ x+1 := by
    rw [pow_one] at h
    exact h.trans (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))
  have b : 8*p^2*(Nat.log 2 (x+1)+1) ≤ x := by
    rw [show (16:ℕ)=2*8 by decide,mul_assoc,mul_assoc] at a
    rw [mul_assoc]
    omega
  have e := Nat.mul_le_mul_right x b
  have f := Nat.mul_le_mul_left (p^2) (scale_square x).2
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  rw [mul_pow]
  nlinarith [Nat.le_mul_self x]

abbrev rank (p k : ℕ) := bits p 1 k
abbrev logK (k : ℕ) := Nat.log 2 k

theorem rank_eq (p : ℕ) (hp : 0<p) :
    ∀ᶠ k : ℕ in atTop, rank p k + p*scale (logK k) = logK k ∧ logK k ≤ 2*rank p k := by
  filter_upwards [log_growth.eventually (scale_small (2*p)), log_growth.eventually_ge_atTop 25]
    with k hs hl
  let x := logK k
  have h : 5 ≤ scale x := by
    exact (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
      ((show 5^2 ≤ x from hl).trans (scale_lower x))
  have hm := h.trans (Nat.le_mul_of_pos_left _ hp)
  change 2*p*scale x ≤ x at hs
  rw [mul_assoc] at hs
  have l : 1 ≤ Pro8.SpinBlock.raw p 1 (logK k) := by
    simp only [Pro8.SpinBlock.raw,Nat.sub_self,Nat.add_zero,Nat.div_one]
    change 1 ≤ x - p*scale x
    omega
  have u : Pro8.SpinBlock.raw p 1 (logK k) + 5 ≤ logK k := by
    simp only [Pro8.SpinBlock.raw,Nat.sub_self,Nat.add_zero,Nat.div_one]
    change x-p*scale x+5 ≤ x
    omega
  simp only [rank,unclamped p 1 l u,Pro8.SpinBlock.raw,Nat.sub_self,Nat.add_zero,Nat.div_one]
  change x-p*scale x + p*scale x = x ∧ x ≤ 2*(x-p*scale x)
  omega

theorem rank_growth (p : ℕ) (hp : 0<p) : Tendsto (rank p) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [rank_eq p hp, log_growth.eventually_ge_atTop (2*n)] with k h g
  change 2*n ≤ logK k at g
  omega

theorem reserve (p : ℕ) (hp : 0<p) (C d : ℕ) :
    ∀ᶠ k : ℕ in atTop, C*(logK k+1)^d * 2^rank p k ≤ k := by
  have growth : Tendsto (fun k => scale (logK k)) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [log_growth.eventually_ge_atTop (n^2)] with k h
    exact (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
      (h.trans (scale_lower (logK k)))
  filter_upwards [growth.eventually (exponential C (2*d)), rank_eq p hp,
    eventually_gt_atTop (0:ℕ)] with k h e hk
  have hpow : logK k+1 ≤ (scale (logK k)+1)^2 := by nlinarith [scale_lower (logK k)]
  rw [pow_mul] at h
  have main := (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hpow d)).trans h
  calc
    _ ≤ 2^scale (logK k) * 2^rank p k := Nat.mul_le_mul_right _ main
    _ ≤ 2^logK k := by
      rw [←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by
        have := Nat.le_mul_of_pos_left (scale (logK k)) hp
        omega)
    _ ≤ _ := Nat.pow_log_le_self _ hk.ne'

lemma tag_upper (a : ℕ) : tagBits a + 2 ≤ 100*(a+1)^2 * 2^a := by
  have hd : depth a ≤ slots a :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
  have m : queries a ≤ 2^a := Nat.sub_le _ _
  have h : width a * (depth a+1) ≤ (slots a + 1) * 2^a * (slots a+1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ m) (Nat.add_le_add_right hd _)
  have h0 : 1 ≤ (2:ℕ)^a := Nat.two_pow_pos _
  unfold tagBits offset
  apply (Nat.add_le_add_right (Nat.add_le_add_left h _) 2).trans
  unfold slots
  nlinarith [Nat.mul_le_mul_left a h0]

lemma width_fit (a : ℕ) : width a ≤ tagBits a :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos (depth a))).trans (Nat.le_add_left ..)

theorem tag_room (p : ℕ) (hp : 0<p) (D : ℕ) :
    ∀ᶠ k : ℕ in atTop, D*(tagBits (rank p k)+2) ≤ k := by
  filter_upwards [reserve p hp (D*100) 2,rank_eq p hp] with k h e
  have le : rank p k ≤ logK k := by omega
  apply (Nat.mul_le_mul_left D (tag_upper (rank p k))).trans
  rw [←mul_assoc,←mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right le 1) 2))).trans h

theorem strict_signed_child (p : ℕ) (hp : 0<p) :
    ∀ᶠ k : ℕ in atTop, width (rank p k) < k := by
  filter_upwards [tag_room p hp 1] with k h
  have := width_fit (rank p k)
  omega

theorem setups (p : ℕ) (hp : 0<p) (D : ℕ) :
    ∀ᶠ k : ℕ in atTop, (volume (rank p k)+2)^D ≤ 2^k ∧
      (auxiliary (rank p k)+2)^D ≤ 2^k := by
  filter_upwards [tag_room p hp 1,tag_room p hp D] with k fit h
  let s : Size := ⟨rank p k,k,by omega⟩
  have bound : (auxiliary (rank p k)+2)^D ≤ 2^k := local_absorbed (s:=s) le_rfl h
  exact ⟨(Nat.pow_le_pow_left (Nat.add_le_add_right (local_bound _).1 2) D).trans bound,
    bound⟩


end
end Pro9.B10.Q64

end

section

namespace Pro9.B10.Q64
open Filter Pro8.SpinBlock Pro8.ListCode64
open Pro8.ChargedChart (width)
noncomputable section
set_option maxHeartbeats 850000

def Y (k : ℕ) := logK k + 1
def D (k : ℕ) := scale (logK k)
def S (k : ℕ) := 2^(8*D k)
def bonus (y : ℕ) := Nat.sqrt (logK y)
def rateSq (y : ℕ) := y^4*2^bonus y

theorem rate_mono : Monotone rateSq := fun _ _ h =>
  Nat.mul_le_mul (Nat.pow_le_pow_left h 4)
    (Nat.pow_le_pow_right (by decide) (Nat.sqrt_le_sqrt (Nat.log_mono_right h)))
theorem rate_pos {y : ℕ} (hy : 0<y) : 0<rateSq y :=
  Nat.mul_pos (pow_pos hy _) (Nat.two_pow_pos _)
theorem rate_old {y : ℕ} (hy : 0<y) : rateSq y ≤ y^9 := by
  rw [rateSq,pow_succ y 8]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hy (by decide : (4:ℕ)≤8)) ((Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.sqrt_le_self (logK y))).trans (Nat.pow_log_le_self _ hy.ne'))
def W (k : ℕ) := Nat.sqrt ((k+1)*rateSq (Y k))+1
def steps (a : ℕ) := 2^((a+1)/2)
def walshBill (k : ℕ) := 2^k * W k
def signedBill (k : ℕ) := 2^k * S k

theorem ypos (k : ℕ) : 0<Y k := Nat.succ_pos _
theorem dpos (k : ℕ) : 0<D k := Nat.succ_pos _
theorem wpos (k : ℕ) : 0<W k := Nat.succ_pos _
theorem ymono : Monotone Y := fun _ _ h => Nat.add_le_add_right (Nat.log_mono_right h) _
theorem wmono : Monotone W := fun _ _ h => Nat.add_le_add_right
  (Nat.sqrt_le_sqrt (Nat.mul_le_mul (Nat.add_le_add_right h 1) (rate_mono (ymono h)))) _
theorem smono : Monotone S := by
  intro j k h
  have l := Nat.log_mono_right (b := 2) h
  have m := Nat.log_mono_right (b := 2) (Nat.add_le_add_right l 1)
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 8 (Nat.add_le_add_right
    (Nat.sqrt_le_sqrt (Nat.sub_le_sub_right (Nat.mul_le_mul l (Nat.add_le_add_right m 1)) 1)) 1))

theorem wsize (k : ℕ) : (k+1)*rateSq (Y k) ≤ W k^2 ∧ W k^2 ≤ 4*((k+1)*rateSq (Y k)) := by
  let x := (k+1)*rateSq (Y k)
  have px : 0 < x := Nat.mul_pos (Nat.succ_pos _) (rate_pos (ypos _))
  have h := Nat.sqrt_le' x
  change x ≤ (x.sqrt+1)^2 ∧ (x.sqrt+1)^2 ≤ 4*x
  exact ⟨(Nat.lt_succ_sqrt' x).le,by nlinarith [Nat.le_mul_self x.sqrt]⟩

theorem rough (k : ℕ) : W k^2 ≤ 4*((k+1)*Y k^9) :=
  (wsize k).2.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (rate_old (ypos k))))

theorem growth : Tendsto D atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [log_growth.eventually_ge_atTop (n^2)] with k h
  exact (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp (h.trans (scale_lower (logK k)))

theorem absorbs (C d : ℕ) : ∀ᶠ k : ℕ in atTop, C*Y k^d ≤ 2^D k := by
  filter_upwards [growth.eventually (exponential C (2*d))] with k h
  have w : Y k ≤ (D k+1)^2 := (Nat.add_le_add_right (scale_lower (logK k)) 1).trans (by
    change D k^2 + 1 ≤ _
    rw [add_sq,one_pow]
    omega)
  rw [pow_mul] at h
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w d)).trans h

theorem ample (C : ℕ) :
    ∀ᶠ t : ℕ in atTop, C*(t+1)^5 ≤ 2^(Nat.sqrt t/16) := by
  have strong : Tendsto (fun t : ℕ => Nat.sqrt t/16) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop ((16*b)^2)] with t h
    have m : 16*b ≤ Nat.sqrt t := Nat.le_sqrt'.mpr h
    omega
  filter_upwards [strong.eventually (exponential (C*16^10) 10)] with t h
  have a : t+1 ≤ (16*(Nat.sqrt t/16+1))^2 := by
    have u : Nat.sqrt t+1 ≤ 16*(Nat.sqrt t/16+1) := by omega
    exact (Nat.lt_succ_sqrt' t).trans_le (Nat.pow_le_pow_left u 2)
  exact (Nat.mul_le_mul_left C (Nat.pow_le_pow_left a 5)).trans
    ((le_of_eq (show C*((16*(Nat.sqrt t/16+1))^2)^5 =
      C*16^10*(Nat.sqrt t/16+1)^10 by ring)).trans h)

theorem contract (C : ℕ) : ∀ᶠ k : ℕ in atTop,
    C*rateSq (43*D k)*Y k^2*Y (Y k)^3 ≤ rateSq (Y k) := by
  let A : ℕ := 43^2*5
  have g : Tendsto (fun k => logK (Y k)) atTop atTop :=
    log_growth.comp (tendsto_atTop_mono (fun k : ℕ => Nat.le_succ (logK k)) log_growth)
  filter_upwards [g.eventually (ample (C*A^2)), g.eventually (exponential (4*A^2) 2),
    g.eventually_ge_atTop 256] with k h j big
  let t := logK (Y k)
  have y : Y k ≤ 2*2^t := by
    rw [←pow_succ']
    exact (Nat.lt_pow_succ_log_self (by decide) _).le
  have u : (43*D k)^2 ≤ A*Y k*(t+1) := by
    have b : D k^2 ≤ 5*Y k*(t+1) := by
      have h := (scale_square (logK k)).2
      dsimp only [D,t,Y,logK]
      nlinarith
    rw [mul_pow]
    exact (Nat.mul_le_mul_left _ b).trans_eq (by unfold A; ring)
  have zz : 4*logK (43*D k) ≤ 3*t := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [mul_comm 4,pow_mul]
    have p : 0<43*D k := Nat.mul_pos (by decide) (dpos _)
    calc
      _ ≤ (43*D k)^4 := Nat.pow_le_pow_left (Nat.pow_log_le_self _ p.ne') 4
      _ = ((43*D k)^2)^2 := by ring
      _ ≤ (A*(2*2^t)*(t+1))^2 := Nat.pow_le_pow_left (u.trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ y))) 2
      _ = (4*A^2*(t+1)^2)*(2^t)^2 := by ring
      _ ≤ 2^t*(2^t)^2 := Nat.mul_le_mul_right _ j
      _ = _ := by rw [mul_comm 3,pow_mul]; ring
  have hp : 16 ≤ Nat.sqrt t := Nat.le_sqrt'.mpr big
  have gap : Nat.sqrt t/16 + bonus (43*D k) ≤ Nat.sqrt t := by
    have v : 8*bonus (43*D k) ≤ 7*(Nat.sqrt t+1) := by
      apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
      have m : bonus (43*D k)^2 ≤ logK (43*D k) := Nat.sqrt_le' _
      nlinarith [Nat.lt_succ_sqrt' t]
    omega
  calc
    _ = C*(((43*D k)^2)^2*2^bonus (43*D k))*Y k^2*(t+1)^3 := by unfold rateSq; change C*((43*D k)^4*2^bonus (43*D k))*Y k^2*(t+1)^3 = _; ring
    _ ≤ C*((A*Y k*(t+1))^2*2^bonus (43*D k))*Y k^2*(t+1)^3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left u 2))))
    _ = Y k^4*(C*A^2*(t+1)^5*2^bonus (43*D k)) := by ring
    _ ≤ Y k^4*(2^(Nat.sqrt t/16)*2^bonus (43*D k)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
    _ ≤ _ := by rw [←pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) gap)

theorem root_size (a : ℕ) : steps a^2 ≤ 2*2^a := by
  rw [steps,←pow_mul,←pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem rank_width (p : ℕ) (hp : 0<p) :
    ∀ᶠ k : ℕ in atTop, width (rank p k) ≤ 7*Y k*2^(rank p k) := by
  filter_upwards [rank_eq p hp] with k he
  apply Nat.mul_le_mul _ (Nat.sub_le _ _)
  unfold Y slots
  omega

theorem rank_small (p : ℕ) (hp : 0<p) :
    ∀ᶠ k : ℕ in atTop, let a := rank p k
      0<queries a ∧ queries a ≤ width a ∧ width a < k ∧
      (∀ f : ℕ, queries a * f ≤ k → Y f ≤ p*D k+2) := by
  filter_upwards [rank_eq p hp,strict_signed_child p hp] with k he smaller
  let a := rank p k
  have pos : 0<queries a := blocks_pos p 1 k
  refine ⟨pos,Nat.le_mul_of_pos_left _ (Nat.succ_pos _),smaller,?_⟩
  intro f h
  have q : 2^a ≤ 2*queries a := by unfold queries at *; omega
  have lo : 2^a*f ≤ 2*k := (Nat.mul_le_mul_right f q).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ h)
  have hi : 2*k < 2^a*2^(p*D k+2) := by
    rw [←pow_add,←add_assoc,show a+p*D k=logK k from he.1,pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide)
  have hf : f < 2^(p*D k+2) := lt_of_mul_lt_mul_left (lo.trans_lt hi) (Nat.zero_le _)
  by_cases e : f=0
  · simp [Y,logK,e]
  exact Nat.log_lt_of_lt_pow e hf

end
end Pro9.B10.Q64

end

section

namespace Pro9.B10.Q64
open Filter Pro8.SpinBlock Pro8.ListCode64
open Pro8.ChargedChart (width)
noncomputable section
set_option maxHeartbeats 1200000

theorem gap {j k : ℕ} (h : logK j+7*D k≤logK k) :
    D j + (Nat.log 2 (Y k)+1) ≤ D k := by
  let L := Nat.log 2 (Y k)+1
  have d := dpos k
  have main : logK k*L ≤ D k^2 := (scale_square (logK k)).1
  have h₁ := (Nat.mul_le_mul_right L h).trans main
  have h₂ : 7*L ≤ D k := Nat.le_of_mul_le_mul_left (c := D k) (by
    rw [←mul_assoc,mul_comm (D k) 7]
    exact ((Nat.mul_le_mul_right L (Nat.le_add_left ..)).trans h₁).trans_eq (pow_two _)) d
  have hz : logK j*(Nat.log 2 (Y j)+1) ≤ logK j*L :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.log_mono_right (Nat.add_le_add_right (by omega : logK j ≤ logK k) 1)) _)
  have sq : logK j*L < (D k-L)^2 := by
    have r : D k = D k-L+L := (Nat.sub_add_cancel (by omega : L≤D k)).symm
    have p : 0<L := Nat.succ_pos _
    rw [r] at h₁
    nlinarith [Nat.mul_pos p p]
  have l : Nat.sqrt (logK j*(Nat.log 2 (Y j)+1)-1) < D k-L :=
    Nat.sqrt_lt'.mpr ((Nat.sub_le ..).trans_lt (hz.trans_lt sq))
  change Nat.sqrt (logK j*(Nat.log 2 (Y j)+1)-1)+1+L ≤ D k
  omega

theorem signed_gain :
    ∀ᶠ k : ℕ in atTop, Y k^8 * S (width (rank 8 k)) ≤ S k := by
  filter_upwards [rank_eq 8 (by decide),rank_width 8 (by decide),absorbs 7 1]
    with k e hw h
  rw [pow_one] at h
  have cmp : width (rank 8 k) ≤ 2^(D k + rank 8 k) := by
    rw [pow_add]
    exact hw.trans (Nat.mul_le_mul_right _ h)
  have l := Nat.log_mono_right (b := 2) cmp
  rw [Nat.log_pow (by decide)] at l
  have he : rank 8 k + 8*D k = logK k := e.1
  have g := gap (j := width (rank 8 k)) (k := k) (by unfold logK at *; omega)
  have lt := Nat.lt_pow_succ_log_self (b:=2) (by decide) (Y k)
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lt.le 8)).trans
  rw [S,S,←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem signed_child (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, C*Y k^3*S (width (rank 8 k)) ≤ S k := by
  filter_upwards [signed_gain,log_growth.eventually_ge_atTop C] with k h hc
  apply le_trans _ h
  apply Nat.mul_le_mul_right
  have a : C ≤ Y k := hc.trans (Nat.le_succ _)
  apply (Nat.mul_le_mul_right _ a).trans
  rw [←pow_succ']
  exact Nat.pow_le_pow_right (ypos _) (by decide)

def inner (a : ℕ) := Y (slots a)
def stripe (a f : ℕ) := slots (inner a)*(f/2)

theorem wmon : Monotone width := by
  intro a b h
  exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)
    (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) h) 1)

theorem inner_room : ∀ᶠ a : ℕ in atTop, slots a ≤ queries a ∧
    inner a ≤ a ∧ (inner a+1)^2≤64*(a+1) := by
  have gp : Tendsto (fun a => logK (slots a)) atTop atTop :=
    log_growth.comp (tendsto_atTop_mono (fun a : ℕ => show a≤slots a by unfold slots; omega)
      tendsto_id)
  filter_upwards [exponential 6 1,gp.eventually (exponential 4 2),eventually_gt_atTop (0:ℕ)]
    with a h q ha
  rw [pow_one] at h
  have p : 0<slots a := Nat.mul_pos (by decide) ha
  have r := Nat.pow_log_le_self 2 p.ne'
  have w : slots a<2^a := by unfold slots; omega
  have old : inner a≤a := Nat.log_lt_of_lt_pow p.ne' w
  refine ⟨by unfold queries; omega,old,?_⟩
  have e : (inner a+1)^2≤4*(logK (slots a)+1)^2 := by
    have t : inner a + 1 ≤ 2*(logK (slots a)+1) := by unfold inner Y; omega
    exact (Nat.pow_le_pow_left t 2).trans_eq (by ring)
  have v : 2^logK (slots a) ≤ 6*a := r
  exact (e.trans q).trans (v.trans (by omega))

theorem inner_bound {a k : ℕ} (ha : a≤Y k) : inner a+1≤5*Y (Y k) := by
  have x : slots a < 2^(3+Y (Y k)) := by
    rw [pow_add]
    have y : Y k < 2^Y (Y k) := Nat.lt_pow_succ_log_self (by decide) _
    unfold slots
    omega
  by_cases e : slots a=0
  · simp only [inner,Y,e,logK,Nat.log_zero_right]
    omega
  have l : inner a ≤ 3+Y (Y k) := Nat.log_lt_of_lt_pow e x
  have := ypos (Y k)
  omega

theorem stripe_le {a f : ℕ} (h : inner a≤a) : stripe a f ≤ slots a*f :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (Nat.div_le_self ..)

theorem column_log (p : ℕ) (hp : 0<p) :
    ∀ᶠ k : ℕ in atTop, let a := rank p k
      ∀ f : ℕ, queries a*f≤k →
        Y f ≤ (p+3)*D k ∧ Y (slots a*f) ≤ (p+3)*D k ∧ slots a≤6*Y k := by
  filter_upwards [rank_eq p hp,rank_small p hp,absorbs 6 1] with k he h y
  intro a f fit
  have e : a + p*D k = logK k := he.1
  have fa : Y f ≤ p*D k+2 := h.2.2.2 f fit
  have d := dpos k
  have sa : slots a ≤ 6*Y k := by unfold Y slots; omega
  rw [pow_one] at y
  refine ⟨by nlinarith,?_,sa⟩
  by_cases eq : slots a*f = 0
  · simp only [eq,Y,logK,Nat.log_zero_right]
    nlinarith
  have hlt : slots a*f < 2^(D k+Y f) := by
    rw [pow_add]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (sa.trans y))
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide) _) (Nat.two_pow_pos _))
  exact (show Y (slots a*f) ≤ D k+Y f from Nat.log_lt_of_lt_pow eq hlt).trans (by nlinarith)

theorem short_walsh (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ f : ℕ, Y f ≤ 11*D k → C*Y k^3*W f ≤ S k := by
  filter_upwards [log_growth.eventually (scale_small 11),absorbs (4*C^2) 15] with k h hs
  intro f hf
  have fy : Y f ≤ Y k := (hf.trans h).trans (Nat.le_succ _)
  have ff : f+1 ≤ 2^(11*D k) := by
    have t : f+1≤2^Y f := Nat.lt_pow_succ_log_self (by decide) _
    exact t.trans (Nat.pow_le_pow_right (by decide) hf)
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  rw [mul_pow]
  calc
    _ ≤ (C*Y k^3)^2 * (4*((f+1)*Y f^9)) := Nat.mul_le_mul_left _ (rough f)
    _ ≤ (C*Y k^3)^2 * (4*(2^(11*D k)*Y k^9)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul ff (Nat.pow_le_pow_left fy 9)))
    _ = (4*C^2*Y k^15)*2^(11*D k) := by ring
    _ ≤ 2^D k*2^(11*D k) := Nat.mul_le_mul_right _ hs
    _ ≤ S k^2 := by
      rw [S,←pow_mul,←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

def rails (a f : ℕ) := W f+W (f/2)+W (stripe a f)
def taxes (a : ℕ) := 1 + (S (width a) + S (width (inner a)))

def signedTerm (k f : ℕ) := let a := rank 8 k
  Y k^3 * (rails a f + taxes a + S (queries a))

theorem signed_margin (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ f : ℕ, queries (rank 8 k)*f≤k → C*signedTerm k f ≤ S k := by
  filter_upwards [signed_child (7*C),short_walsh (7*C),rank_small 8 (by decide),
    column_log 8 (by decide),(rank_growth 8 (by decide)).eventually inner_room] with k a b h j u
  intro f hf
  have d := Nat.mul_le_mul_left (C*Y k^3) (smono h.2.1)
  have d' := Nat.mul_le_mul_left (C*Y k^3) (smono (wmon u.2.1))
  have e : C*Y k^3 ≤ C*Y k^3*W f := Nat.le_mul_of_pos_right _ (wpos _)
  have y := b _ (j f hf).1
  have z := b (stripe (rank 8 k) f) ((ymono (stripe_le u.2.1)).trans (j f hf).2.1)
  have m := Nat.mul_le_mul_left (C*Y k^3) (wmono (Nat.div_le_self f 2))
  rw [mul_assoc 7, mul_assoc 7] at a y z
  dsimp only [signedTerm,rails,taxes]
  simp only [←mul_assoc,mul_add,mul_one]
  omega

end
end Pro9.B10.Q64

end

section


namespace Pro8.Label
open Finset Pro8.JointSelector Pro8.ListCode64 Pro8.CodedWalsh
noncomputable section
set_option maxHeartbeats 1000000

inductive Route
  | coded (back : Bool)
  | free

def start : Route → ℕ → ℕ → ℕ
  | .coded _, _, _ => 64
  | .free, d, _ => d

def stop : Route → ℕ → ℕ → ℕ
  | .coded true, d, _ => d
  | _, _, c => c

def spark (s x : ℕ) : ℂ := if x=0 then 1 else node s

def codedDigit (a i r d : ℕ) := d ^^^ digit (row a (i+1)) r

def letter (a s i r d c : ℕ) : Route → ℂ
  | .coded back =>
    let k := codedDigit a i r (if back then c else d)
    spark s k * character k (if back then d else c)
  | .free => spark s (d ^^^ c)

def tiles (a f s i : ℕ) (u : Route) : Entries := fun r d c =>
  letter a s i r d c u • direction a f i r (start u d c) (stop u d c)

variable {a f i j s v w d c r t q : ℕ} {u z : Route}

theorem limits (u : Route) (hd : d<64) (hc : c<64) :
    start u d c ≤ 64 ∧ stop u d c ≤ 64 := by
  cases u with
  | free => exact ⟨hd.le,hc.le⟩
  | coded b =>
    cases b
    · exact ⟨le_rfl,hc.le⟩
    · exact ⟨le_rfl,hd.le⟩

theorem tiles_below (hi : i < queries a) (hr : r < slots a) (hd : d<64) (hc : c<64) :
    Below (base a f) (tiles a f s i u r d c) :=
  (dir_below hi hr (limits _ hd hc).1 (limits _ hd hc).2).smul _

theorem matrix (hi : i < queries a) (f s : ℕ) (u : Route) :
    Matrix a (base a f) (tiles a f s i u) :=
  fun _ hr _ hd _ hc => (tiles_below hi hr hd hc).stable _

theorem letter_slot (hi : i < queries a) (hr : r < slots a) :
    Below (ceiling a f) (slot a (base a f) r (tiles a f s i u)) :=
  below_slot (fun _ hd _ hc => tiles_below hi hr hd hc) hr

theorem letter_commute (hi : i < queries a) (hj : j < queries a)
    (hr : r < slots a) (hq : q < slots a) (h : r ≠ q) :
    Commute (slot a (base a f) r (tiles a f s i u))
      (slot a (base a f) q (tiles a f t j z)) := by
  refine slots_commute (matrix hi f s u) (matrix hj f t z) hr hq h ?_
  intro d hd c hc x hx y hy
  have e := dir_other (f := f) (d:=start u d c) (c:=stop u d c) (h:=start z x y) (l:=stop z x y) hi hj h hr hq
  unfold Commute SemiconjBy tiles
  rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,e.eq,smul_comm]

theorem coded_digit (a i r w : ℕ) :
    codedDigit a i r (digit w r) = digit (frequency a w (i+1)) r := by
  rw [frequency,digit_xor,codedDigit]

theorem spark_product (s k l : ℕ) :
    ∏ r ∈ range l, spark s (digit k r) = node s ^ weight l k := pulse_product ..

theorem coded_entry (a f s i w v n : ℕ) (back : Bool) :
    entry (tiles a f s i (.coded back)) (if back then v else w) (if back then w else v) n =
      (∏ r ∈ range n, spark s (digit (frequency a w (i+1)) r) *
        character (digit (frequency a w (i+1)) r) (digit v r)) • arm a f i v n := by
  induction n with
  | zero => simp [entry,arm]
  | succ n ih =>
    rw [entry,ih,prod_range_succ,arm,tiles,smul_mul_assoc,mul_smul_comm,←mul_smul,mul_comm]
    cases back <;> simp only [letter,start,stop,spoke,coded_digit,ite_true,
      Bool.false_eq_true,ite_false]

theorem code_body (a f s i w v : ℕ) (back : Bool) :
    entry (tiles a f s i (.coded back)) (if back then v else w) (if back then w else v)
      (slots a) =
      (node s ^ weight (slots a) (frequency a w (i+1)) *
        phase a (frequency a w (i+1)) v) • arm a f i v (slots a) := by
  rw [coded_entry,prod_mul_distrib,spark_product,characters]

theorem free_entry (a f s i w v n : ℕ) :
    entry (tiles a f s i .free) w v n =
      (∏ r ∈ range n, spark s (digit (w ^^^ v) r)) • bridge a f i w v n := by
  induction n with
  | zero => simp [entry,bridge]
  | succ n ih =>
    rw [entry,ih,prod_range_succ,bridge,digit_xor]
    simp only [tiles,letter,start,stop,smul_mul_assoc,mul_smul_comm,←mul_smul]

theorem free_body (a f s i w v : ℕ) :
    entry (tiles a f s i .free) w v (slots a) =
      node s ^ weight (slots a) (w ^^^ v) • bridge a f i w v (slots a) := by
  rw [free_entry,spark_product]

end
end Pro8.Label

end

section


namespace Pro8.Label
open Finset Pro8.JointSelector Pro8.ListCode64
open Pro8.ChargedChart (Index width diag)
open Pro8.JordanProduct (Chart word sign)
open Pro8.PackedTags (numbering)
noncomputable section
set_option maxHeartbeats 1300000

abbrev Gains := ℕ → Line
abbrev Coeff := ℕ → ℕ → ℂ

def roof (a f : ℕ) := ceiling a f + width a*(slots a+1)
def gain (c : ℕ) (lam : Gains) (i : ℕ) := diag (fun t => lam i (t/2^c))

def tensor (a f : ℕ) (u : Route) (s i : ℕ) :=
  chain a (base a f) (tiles a f s i u) (slots a)

def select (a f c : ℕ) (u : Route) (l : Coeff) (lam : Gains) :=
  ∑ s ∈ range (slots a+1), ∑ i ∈ range (queries a), tensor a f u s i *
    (l s i • gain c lam i)

variable {a f c n m j : ℕ} {u : Route} {l : Coeff} {lam : Gains}

theorem tag_gain (fit : m+j<c) (z : Line) :
    Commute (JordanWigner.generator m j) (diag (fun t => z (t/2^c))) := by
  unfold Commute SemiconjBy
  apply LinearMap.ext
  intro x
  funext t
  have p : 2^(m+j)<2^c := Nat.pow_lt_pow_right (by decide) fit
  simp only [Module.End.mul_apply,JordanWigner.apply,ChargedChart.diag_apply,
    WeightedAdjacency.flip,Nat.xor_div_two_pow,Nat.div_eq_of_lt p,Nat.xor_zero]
  exact mul_left_comm ..

theorem scalar_right {A B : Op} (h : Commute A B) (z : ℂ) : Commute A (z • B) := by
  unfold Commute SemiconjBy
  rw [mul_smul_comm,smul_mul_assoc,h.eq]

def chart (hn : n+1 = slots a) (hc : roof a f ≤ c) (u : Route) (l : Coeff) (lam : Gains) :
    Chart (numbering a) (ceiling a f) n where
  factor r p := slot a (base a f) r (tiles a f p.1.val p.2.val u)
  weight p := l p.1.val p.2.val • gain c lam p.2.val
  ff d e i j h he := letter_commute i.2.isLt j.2.isLt (by omega) (by omega) h.ne
  fw d i j hd := scalar_right ((letter_slot i.2.isLt (by omega : d<slots a)).gain
    ((Nat.le_add_right _ _).trans hc) (lam j.2.val)) _
  tf d e i j _ he := ((letter_slot j.2.isLt (by omega : e<slots a)).tag le_rfl _).symm
  tw d i j _ := scalar_right (tag_gain (by
    have h := JordanProduct.address (numbering a) (ceiling a f) n d i
    have e : n+2=slots a+1 := by omega
    rw [e] at h
    exact h.trans_le hc) (lam j.2.val)) _

def path (hn : n+1 = slots a) (hc : roof a f ≤ c) (u : Route) (l : Coeff) (lam : Gains) :
    JordanTape.PathData where
  labels := Index a
  finite := inferInstanceAs (Fintype (Index a))
  count := width a
  offset := ceiling a f
  depth := n
  order := numbering a
  chart := chart hn hc u l lam

theorem word_chain (hn : n+1 = slots a) (hc : roof a f ≤ c) (u : Route) (l : Coeff)
    (lam : Gains) (p : Index a) (r : ℕ) :
    word (chart hn hc u l lam) r p =
      chain a (base a f) (tiles a f p.1.val p.2.val u) r *
        (l p.1.val p.2.val • gain c lam p.2.val) := by
  induction r with
  | zero => rw [word,chain,one_mul]; rfl
  | succ r ih => rw [word,ih,chain,←mul_assoc]; rfl

theorem path_output (hn : n+1 = slots a) (hc : roof a f ≤ c) (u : Route) (l : Coeff)
    (lam : Gains) :
    (path hn hc u l lam).output = select a f c u l lam := by
  change (∑ p : Index a, word (chart hn hc u l lam) (n+1) p) = _
  simp only [word_chain,hn,Fintype.sum_prod_type,select,tensor]
  rw [←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun s _ => ?_
  rw [←Fin.sum_univ_eq_sum_range]

def block (a f : ℕ) (u : Route) (l : Coeff) (i w v : ℕ) :=
  ∑ s ∈ range (slots a+1), l s i • entry (tiles a f s i u) w v (slots a)

theorem select_read {w : ℕ} (hw : w<volume a) (f c : ℕ) (u : Route) (l : Coeff) (lam : Gains) :
    read a (base a f) w * select a f c u l lam =
      ∑ i ∈ range (queries a), ∑ v ∈ range (volume a),
        block a f u l i w v * read a (base a f) v * gain c lam i := by
  simp only [select,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  simp only [block,sum_mul]
  rw [sum_comm (s := range (volume a))]
  refine sum_congr rfl fun s _ => ?_
  rw [←mul_assoc,tensor,expansion (matrix (mem_range.mp hi) f s u) hw,sum_mul]
  exact sum_congr rfl fun v _ => by rw [mul_smul_comm,smul_mul_assoc,smul_mul_assoc]

end
end Pro8.Label

end

section


namespace Pro9.B10.Q64
open Filter Pro8.SpinBlock Pro8.ListCode64 Pro8.ChargedChart Pro8.CodedOrbit
noncomputable section
set_option maxHeartbeats 650000

def outside (D a : ℕ) := D*(a+1)^2*2^a
def axes (a : ℕ) := 4*queries a + 130*slots a
def field (D a k : ℕ) := 2*((k-outside D a)/(2*axes a))
def inside (a f : ℕ) := 4*queries a * f
def spare (D a k : ℕ) := k - inside a (field D a k)

theorem tags (D a : ℕ) (lo : 100≤D) : tagBits a + 2 ≤ outside D a :=
  (tag_upper a).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lo))

lemma positive_rank (p k : ℕ) : 0<rank p k := Nat.succ_pos _

lemma mpos (p k : ℕ) : 0 < queries (rank p k) := blocks_pos p 1 k

lemma axes_pos (p k : ℕ) : 0 < axes (rank p k) := by
  have h := mpos p k
  unfold axes
  omega

lemma axis_bound (a : ℕ) : axes a ≤ 784 * 2^a := by
  have : a < 2^a := Nat.lt_two_pow_self
  unfold axes queries slots
  omega

theorem low_room (p D C : ℕ) (hp : 0<p) :
    ∀ᶠ k : ℕ in atTop, C*(outside D (rank p k) + 2*axes (rank p k)) ≤ k := by
  filter_upwards [reserve p hp (C*(D+1568)) 2,rank_eq p hp] with k bound e
  let a := rank p k
  have le : a+1 ≤ logK k+1 := by unfold a; omega
  have upper : 2*axes a ≤ 1568*(a+1)^2*2^a := by
    have h : (1568:ℕ) ≤ 1568*(a+1)^2 := Nat.le_mul_of_pos_right _ (by positivity)
    exact (Nat.mul_le_mul_left 2 (axis_bound a)).trans
      ((show 2*(784*2^a) = 1568*2^a by ring).le.trans (Nat.mul_le_mul_right _ h))
  have both : outside D a + 2*axes a ≤ (D+1568)*(a+1)^2*2^a := by
    rw [add_mul,add_mul]
    exact Nat.add_le_add_left upper _
  apply (Nat.mul_le_mul_left _ both).trans
  rw [←mul_assoc,←mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left le 2))).trans bound

theorem aux_room (p C : ℕ) (hp : 0<p) :
    ∀ᶠ k : ℕ in atTop, C*(130*slots (rank p k)) ≤ queries (rank p k) := by
  filter_upwards [(rank_growth p hp).eventually (exponential (C*780+1) 1)] with k h
  rw [pow_one] at h
  unfold slots queries
  have : C*(130*(6*rank p k))+1 ≤ (C*780+1)*(rank p k+1) := by nlinarith
  omega

theorem control {a f b k : ℕ} (ha : 0<a) (h : b + axes a * f ≤ k) :
    (b + 4*f*queries a) + 4*f ≤ k := by
  have h4 : 4 ≤ 130*slots a := by unfold slots; omega
  unfold axes at h
  nlinarith [Nat.mul_le_mul_right f h4]

theorem exact_field {a k D : ℕ} (hp : 0<axes a) (h : outside D a + 2*axes a ≤ k) :
    2 ≤ field D a k ∧ 2 ∣ field D a k ∧
    outside D a + axes a * field D a k ≤ k ∧
    k < outside D a + axes a * (field D a k+2) := by
  let q := (k-outside D a)/(2*axes a)
  have hq : 0<q := Nat.div_pos (by omega) (by omega)
  have le : 2*axes a*q ≤ k-outside D a := Nat.mul_div_le _ _
  have lt : k-outside D a < 2*axes a*(q+1) := Nat.lt_mul_div_succ _ (by omega)
  change 2≤2*q ∧ 2 ∣ 2*q ∧ outside D a + axes a * (2*q) ≤ k ∧
    k < outside D a + axes a * (2*q+2)
  refine ⟨by omega,dvd_mul_right ..,?_,?_⟩
  · nlinarith [Nat.sub_add_cancel (by omega : outside D a ≤ k)]
  · nlinarith [Nat.sub_add_cancel (by omega : outside D a ≤ k)]

theorem packed_children (p D : ℕ) (hp : 0<p) (hD : 100≤D) :
    ∀ᶠ k : ℕ in atTop, let a := rank p k; let f := field D a k
      2 ≤ f ∧ 2 ∣ f ∧ tagBits a ≤ outside D a ∧
      (outside D a + 4*f*queries a) + 4*f ≤ k ∧
      outside D a + 130*slots a * f ≤ spare D a k ∧
      inside a f < k ∧ 2*f < k ∧ spare D a k < k ∧
      2*queries a*(2*f) ≤ k := by
  filter_upwards [low_room p D 1 hp] with k h
  rw [one_mul] at h
  let a := rank p k
  let f := field D a k
  have htag := tags D a hD
  have hm := mpos p k
  obtain ⟨lo,even,fit,_⟩ := exact_field (axes_pos p k) h
  have hcontrol := control (positive_rank p k) fit
  change 2 ≤ f at lo
  change 0 < queries a at hm
  change outside D a + axes a * f ≤ k at fit
  have hinside : 0 < inside a f := by unfold inside; positivity
  have hm1 : 4*f ≤ inside a f := by
    unfold inside
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hm)
  rw [axes, add_mul] at fit
  change outside D a + (inside a f + 130*slots a * f) ≤ k at fit
  have dense : 2*queries a*(2*f) = inside a f := by unfold inside; ring
  refine ⟨lo,even,?_,hcontrol,?_,?_,?_,?_,?_⟩ <;>
    simp only [a,f,spare] at * <;> omega

theorem spare_small (p D C : ℕ) (hp : 0<p) :
    ∀ᶠ k : ℕ in atTop, C*spare D (rank p k) k ≤ k := by
  filter_upwards [low_room p D (2*C+1) hp,aux_room p C hp] with k low aux
  let a := rank p k
  let f := field D a k
  let rest := outside D a + 2 * axes a
  change (2*C+1)*rest ≤ k at low
  rw [add_mul,one_mul,mul_assoc] at low
  have r : outside D a + 2 * axes a ≤ k := by change rest ≤ k; omega
  obtain ⟨_,_,fit,hi⟩ := exact_field (axes_pos p k) r
  change outside D a + axes a * f ≤ k at fit
  change k < outside D a + axes a * (f+2) at hi
  have upper : spare D a k ≤ rest + 130*slots a * f := by
    unfold spare
    change k - inside a f ≤ _
    apply Nat.sub_le_iff_le_add.mpr
    rw [mul_add,axes,add_mul] at hi
    unfold inside rest axes
    nlinarith
  have ma : queries a*f*4 ≤ k := by
    rw [axes,add_mul] at fit
    nlinarith
  apply (Nat.mul_le_mul_left C upper).trans
  rw [mul_add,←mul_assoc C]
  have u := Nat.mul_le_mul_right f aux
  change C*(130*slots a)*f ≤ queries a*f at u
  omega




end
end Pro9.B10.Q64

end

section

namespace Pro9.B10.Q64
open Filter Pro8.SpinBlock Pro8.ListCode64
open Pro8.ChargedChart (width)
open Pro8.Label (foot roof)
noncomputable section
set_option maxHeartbeats 1500000

def slope (signed : Bool) := if signed then 8 else 40
def degree (signed : Bool) (k : ℕ) := rank (slope signed) k
def breadth (signed : Bool) (k : ℕ) :=
  if signed then block 8 1 k else 2*field 256 (rank 40 k) k
def depthOf (signed : Bool) (k : ℕ) :=
  if signed then level 8 1 k-1 else 0

theorem slope_pos (signed : Bool) : 0<slope signed := by cases signed <;> decide

theorem roof_bound (a f : ℕ) :
    roof a f + 2*width a + a ≤ outside 256 a + (2*queries a+65*slots a)*f := by
  have w : width a ≤ (slots a+1)*2^a := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have v := Nat.mul_le_mul_right (slots a + 3) w
  have p : 1≤(2:ℕ)^a := Nat.two_pow_pos _
  have q := Nat.mul_le_mul_left a p
  unfold roof Pro8.Label.ceiling Pro8.Label.base Pro8.Label.cell foot outside
  unfold slots at *
  nlinarith [Nat.mul_le_mul_left (a^2) p]

structure Fits (k a f : ℕ) : Prop where
  large : 3≤a
  sub : slots a ≤ queries a ∧ inner a ≤ a ∧ (inner a+1)^2≤64*(a+1)
  first : 4≤f
  four : 4∣f
  fit : 4*f≤k
  room : roof a f + 2*width a + a ≤ k

namespace Fits
variable {k a f : ℕ} (g : Fits k a f)
include g

theorem positive : 0<a := (show 0<3 by decide).trans_le g.large
theorem nonzero : 0<f := (show 0<4 by decide).trans_le g.first
theorem count : 0<queries a := by
  have u := Nat.pow_le_pow_right (by decide : 0<2) g.large
  unfold queries
  omega

theorem pencil : roof a f + 2*width a ≤ k-a := Nat.le_sub_of_add_le g.room
theorem active : foot a f + a ≤ k := by
  have h := g.room
  unfold roof Pro8.Label.ceiling Pro8.Label.base Pro8.Label.cell at h
  omega
theorem column_lt : slots a*f<k := by
  have h : Pro8.Label.base a f + a ≤ k := by
    have hh := g.room
    unfold roof Pro8.Label.ceiling at hh
    omega
  have hh : Pro8.Label.cell a f 0 0+slots a*f ≤ Pro8.Label.base a f :=
    Pro8.Label.column_fit (by decide) f
  have := g.positive
  omega
theorem width_lt : width a<k := by have := g.room; have := g.large; omega
theorem half_lt : f/2<k := (Nat.div_le_self ..).trans_lt (by have := g.fit; have := g.first; omega)
theorem stripe_lt : stripe a f<k := (stripe_le g.sub.2.1).trans_lt g.column_lt
theorem small_width : width (inner a)<k := (wmon g.sub.2.1).trans_lt g.width_lt
theorem inner_pos : 0 < inner a := by
  have : 0<a := g.positive
  exact ypos _
theorem stripe_count : slots a≤queries (inner a) := by
  have := g.large
  have z : slots a<2^inner a := Nat.lt_pow_succ_log_self (by decide) _
  unfold queries
  omega
theorem half_eq : f=2*(f/2) := (Nat.mul_div_cancel' (dvd_trans (by decide) g.four)).symm
theorem strip_fit : slots a*f≤foot a f :=
  (Nat.mul_le_mul_right f g.sub.1).trans (by unfold foot; rw [mul_comm]; nlinarith)
theorem subdeck : roof (inner a) (f/2)+2*width (inner a) ≤ k-inner a := by
  have z := g.sub.2.1
  have w := wmon z
  have hq : queries (inner a)≤queries a :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) z) 1
  have h := g.room
  have hf := Nat.div_le_self f 2
  apply Nat.le_sub_of_add_le
  apply le_trans _ h
  unfold roof Pro8.Label.ceiling Pro8.Label.base Pro8.Label.cell foot slots
  gcongr
theorem m_lt : queries a<k :=
  lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) g.width_lt
theorem f_lt : f<k := by have := g.fit; have := g.first; omega
theorem use : queries a*f≤k := by
  have := g.active
  rw [foot,Nat.mul_assoc,Nat.mul_comm f] at this
  omega
theorem taken : foot a f<k := by have := g.active; have := g.large; omega
theorem leftover : k-foot a f<k := by
  have : 0<foot a f := Nat.mul_pos (Nat.mul_pos (by decide) g.nonzero) g.count
  have := g.taken
  omega
end Fits

theorem signed_fits :
    ∀ᶠ k : ℕ in atTop, let a := degree true k; let f := breadth true k
      Fits k a f ∧ f=2^(depthOf true k+1) ∧ 4*f*queries a≤k ∧ k≤16*(queries a*f) := by
  filter_upwards [low_room 8 256 2 (by decide), aux_room 8 1 (by decide),
    (rank_growth 8 (by decide)).eventually_ge_atTop 3,eventually_ge_atTop 64,(rank_growth 8 (by decide)).eventually inner_room]
    with k low aux rank3 hk rs
  intro a f
  have hf : f = 2^(depthOf true k+1) :=
    congrArg (fun j => 2^j) (Nat.sub_add_cancel (show 1≤level 8 1 k by
      have := level_two 8 1 hk; omega)).symm
  have hfour : 4∣f := block_four 8 1 hk
  have lo : 4≤f := Nat.le_of_dvd (Nat.two_pow_pos _) hfour
  have main : 8*(queries a*f) ≤ k := (bounded 8 1 hk).1
  have pos : 0<queries a := mpos 8 k
  have small : f≤queries a*f := Nat.le_mul_of_pos_left _ pos
  have h : 2*outside 256 a ≤ k := (Nat.mul_le_mul_left 2 (Nat.le_add_right ..)).trans low
  have w : 65*slots a ≤ queries a := by change 1*(130*slots a) ≤ queries a at aux; omega
  have e : (2*queries a+65*slots a)*f ≤ 3*(queries a*f) := by
    rw [←Nat.mul_assoc 3]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨⟨rank3,rs,lo,hfour,by omega,(roof_bound _ _).trans (by omega)⟩,hf,?_,(bounded 8 1 hk).2.le⟩
  rw [Nat.mul_assoc,Nat.mul_comm f]
  omega

theorem walsh_fits :
    ∀ᶠ k : ℕ in atTop, let a := degree false k; let f := breadth false k
      Fits k a f ∧ 128*(k-foot a f) ≤ k := by
  filter_upwards [low_room 40 256 1 (by decide),packed_children 40 256 (by decide) (by decide),
    spare_small 40 256 128 (by decide),(rank_growth 40 (by decide)).eventually_ge_atTop 3,(rank_growth 40 (by decide)).eventually inner_room]
    with k low children spare rank3 rs
  intro a f
  let v := field 256 a k
  have eq : f=2*v := rfl
  have lo : 2≤v := children.1
  have hv : 2∣v := children.2.1
  have ample : outside 256 a + 2*axes a ≤ k := by rw [one_mul] at low; exact low
  have h := (exact_field (axes_pos 40 k) ample).2.2.1
  have fit : outside 256 a + (2*queries a+65*slots a)*f≤k := by
    rw [eq,show (2*queries a+65*slots a)*(2*v) = axes a*v by unfold axes; ring]
    exact h
  have mg : 4≤queries a := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤a from rank3)
    unfold queries
    omega
  have size := Nat.mul_le_mul_right f (show 4≤2*queries a+65*slots a by omega)
  have d : 4∣f := eq.symm ▸ Nat.mul_dvd_mul (dvd_refl 2) hv
  refine ⟨⟨rank3,rs,by omega,d,by omega,(roof_bound _ _).trans fit⟩,?_⟩
  rw [show foot a f=inside a v by rw [foot,eq,inside]; ring]
  exact spare

end
end Pro9.B10.Q64

end

section

namespace Pro9.B10.Q64
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.SpinBlock Pro8.ListCode64 Pro8.JointSelector Pro8.MixedLifts
noncomputable section
set_option maxHeartbeats 1300000
universe u
variable {mode : Bool} {ι : Type u} {b : Bench mode ι} {k : ι → ℕ}
  {cl : Paint} {r : Port} {bank : Bank r ι}

abbrev headerTy := p w (p w (p w (p w (p w w))))
def header (on : Bool) (k : ℕ) : headerTy.T :=
  (k,degree on k,queries (degree on k),breadth on k,depthOf on k,inner (degree on k))

theorem rank_read (a : ℕ) : Nat.log 2 (queries a + 1) = a := by
  rw [queries,Nat.sub_add_cancel (Nat.two_pow_pos _),Nat.log_pow (by decide)]

theorem header_poly (on : Bool) (hk : b.PolyWord k) (base : ∀ i, 64≤k i) :
    b.Computes headerTy (fun i => header on (k i)) := by
  let c := slope on
  have ready := Pro8.SpinBlock.program c 1 hk base
  have hm : b.PolyWord (fun i => queries (degree on (k i))) := by
    refine ⟨ready.snd.fst,hk.small.mono fun i => ?_⟩
    have h := Pro8.SpinBlock.available c 1 (base i)
    change 2^bits c 1 (k i)-1≤k i
    omega
  have pair := hm.add (.wc 1)
  have ha : b.PolyWord (fun i => degree on (k i)) :=
    (pair.logtwo pair.small).congr fun _ => rank_read _
  have finish : b.Computes (p w w) (fun i => (breadth on (k i),depthOf on (k i))) := by
    cases on
    · have size := ha.add (.wc 1)
      have space := ((((WordIn.wc 256).mul (size.mul size)).mul pair))
      have rails := ((WordIn.wc 4).mul hm).add ((WordIn.wc 130).mul ((WordIn.wc 6).mul ha))
      have f := (WordIn.wc 2).mul ((hk.sub space).div ((WordIn.wc 2).mul rails))
      have w := (WordIn.wc 2).mul f
      refine w.dry.pair (PolyCan.wc 0) |>.congr ?_
      intro i
      dsimp only [breadth,degree,slope,depthOf,Bool.false_eq_true,ite_false,field,outside,axes,slots]
      rw [sq,queries,Nat.sub_add_cancel (Nat.two_pow_pos _)]
      rfl
    · have d : b.PolyWord (fun i => block 8 1 (k i)) :=
        ⟨ready.snd.snd,hk.small.mono fun i =>
          (small_block 8 1 (base i)).trans (Nat.div_le_self ..)⟩
      have h := (d.logtwo d.small).sub (.wc 1)
      exact d.dry.pair (h.dry.congr fun i => by
        change Nat.log 2 (2^level 8 1 (k i))-1 = level 8 1 (k i)-1
        rw [Nat.log_pow (by decide)])
  have length := (WordIn.wc 6).mul ha
  have ib : b.PolyWord (fun i => inner (degree on (k i))) :=
    (length.logtwo length.small).add (.wc 1)
  exact hk.dry.pair (ha.dry.pair (hm.dry.pair (finish.fst.pair (finish.snd.pair ib.dry))))

theorem make_header (mode : Bool) (on : Bool) (base : ∀ i, 64≤k i) :
    Can mode (fun i => 2^k i) w headerTy k (fun i => header on (k i)) (fun i => 2^k i) :=
  linear (header_poly (b := (⟨k,w,k⟩ : Bench mode ι)) on ⟨PolyCan.id,Small.self _⟩ base)

theorem read_header (on : Bool) (base : ∀ i, 64≤k i)
    (hw : Small bank.B (fun i => 2^k i)) :
    let c := antimix mode bank (s := headerTy) (fun i => header on (k i))
    c.FreeWord k ∧ c.FreeWord (fun i => degree on (k i)) ∧
    c.FreeWord (fun i => queries (degree on (k i))) ∧
    c.FreeWord (fun i => breadth on (k i)) ∧ c.FreeWord (fun i => depthOf on (k i)) ∧
    c.FreeWord (fun i => inner (degree on (k i))) := by
  intro c
  have small : Small c.size k := hw.mono fun _ => Nat.lt_two_pow_self.le
  have a : Small c.size (fun i => degree on (k i)) := small.mono fun i => by
    have h := Pro8.SpinBlock.available (slope on) 1 (base i)
    have p := Nat.lt_two_pow_self (n := bits (slope on) 1 (k i))
    unfold degree rank
    omega
  have m : Small c.size (fun i => queries (degree on (k i))) := small.mono fun i => by
    have h := Pro8.SpinBlock.available (slope on) 1 (base i)
    unfold queries degree rank
    omega
  have f : Small c.size (fun i => breadth on (k i)) :=
    ((Small.const _ 4).mul small).mono fun i => by
      cases on
      · change 2*(2*((k i-outside _ _)/_))≤4*k i
        have x := Nat.div_le_self (k i-outside 256 (rank 40 (k i))) (2*axes (rank 40 (k i)))
        omega
      · have x := (small_block 8 1 (base i)).trans (Nat.div_le_self ..)
        change block 8 1 (k i) ≤ 4*k i
        omega
  have d : Small c.size (fun i => depthOf on (k i)) := small.mono fun i => by
    cases on
    · exact Nat.zero_le _
    · exact (Nat.sub_le _ _).trans ((Nat.log_le_self _ _).trans (Nat.div_le_self ..))
  exact ⟨⟨PolyCan.first,small⟩,⟨PolyCan.second.fst,a⟩,⟨PolyCan.second.snd.fst,m⟩,
    ⟨PolyCan.second.snd.snd.fst,f⟩,⟨PolyCan.second.snd.snd.snd.fst,d⟩,
    ⟨PolyCan.second.snd.snd.snd.snd,((((Small.const _ 6).mul a).add (Small.const _ 1))).mono fun i =>
      Nat.add_le_add_right (Nat.log_le_self ..) 1⟩⟩

theorem install_header (on : Bool) (base : ∀ i, 64≤k i)
    (hw : Small bank.B (fun i => 2^k i)) {A : ι → Pro8.JointSelector.Op} {U P : ι → ℕ}
    (run : Executes mode cl bank (fun i => 2^k i) (hdr := headerTy)
      (fun i => header on (k i)) A U P) :
    Executes mode cl bank (fun i => 2^k i) (hdr := w) k A (fun i => 2^k i+U i) P :=
  run.header (Can.ambient (make_header mode on base) hw)

end
end Pro9.B10.Q64

end

section

namespace Pro9.B10.Q64
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.ListCode64 Pro8.JointSelector Pro8.MixedLifts Filter
noncomputable section
set_option maxHeartbeats 1500000
universe u

def count (on : Bool) (k : ℕ) := queries (degree on k)
def signedWork (k U : ℕ) :=
  2^k + Pro8.Tree.coverWork 16 (2^k) (Pro8.Tree.blockWork (2^k) (depthOf true k) U (4*2^k))
def signedFee (k F G : ℕ) :=
  Pro8.Tree.coverFee 16 (Pro8.Tree.fee (depthOf true k) F (Pro8.Slab.rows k (count true k)*G))

structure SignedShape (k : ℕ) : Prop where
  base : 64≤k
  fits : Fits k (degree true k) (breadth true k)
  power : breadth true k=2^(depthOf true k+1)
  room : 4*breadth true k*count true k≤k
  fill : k≤16*(count true k*breadth true k)

theorem signed_tail : ∀ᶠ k : ℕ in atTop, SignedShape k := by
  filter_upwards [eventually_ge_atTop 64,signed_fits] with k hk h
  exact ⟨hk,h.1,h.2.1,h.2.2.1,h.2.2.2⟩

variable {mode : Bool} {ι : Type u} {cl : Paint} {r : Port} {bank : Bank r ι}
  {k U F G : ι → ℕ}

theorem signed_node (shape : ∀ i, SignedShape (k i)) (hw : Small bank.B (fun i => 2^k i))
    (pencil : Executes mode cl bank (fun i => 2^k i) (hdr := headerTy)
      (fun i => header true (k i)) (fun i => Pro8.Bare.T (count true (k i)) (breadth true (k i))) U F)
    (root : Pro8.CliffordCNOT.Signed mode cl bank (fun i => count true (k i)) (fun i _ => G i)) :
    Executes mode cl bank (fun i => 2^k i) (hdr := w) k
      (fun i => Pro8.Orbit.standard (k i))
      (fun i => signedWork (k i) (U i)) (fun i => signedFee (k i) (F i) (G i)) := by
  have base (i : ι) := (shape i).base
  obtain ⟨hk,_,hm,_,hn,_⟩ := read_header (mode := mode) true base hw
  have power := funext fun i => congrArg (Pro8.Bare.T (count true (k i))) (shape i).power
  rw [power] at pencil
  have v := Pro8.Tree.child 16 hk hm hn (fun i => (shape i).fits.count)
    (fun i => by rw [←(shape i).power]; exact (shape i).room)
    (fun i => by rw [←(shape i).power]; exact (shape i).fill) hw pencil root
  exact install_header true base hw v

end
end Pro9.B10.Q64

end

section

namespace Pro9.B10.Q64
open Filter Pro8.ListCode64 Pro8.SpinBlock
open Pro8.ChargedChart (width)
noncomputable section
set_option maxHeartbeats 1200000

def pencilBill (k a f : ℕ) := 2^k*(a+1)*((inner a+1)*rails a f+(a+1)*taxes a)

theorem copy_fee {m k : ℕ} (h : m≤k) : Pro8.Slab.rows k m * signedBill m = 2^k*S m := by
  rw [Pro8.Slab.rows,signedBill,←mul_assoc,←pow_add,Nat.sub_add_cancel h]

theorem signed_gross (k U F G : ℕ) :
    signedWork k U + signedFee k F G + 1 ≤
      8192*(depthOf true k+1)*(2^k+U+F+Pro8.Slab.rows k (count true k)*G) := by
  let q := depthOf true k
  let z := Pro8.Slab.rows k (count true k)*G
  let v := 2^k
  have pv : 1≤v := Nat.two_pow_pos _
  have pq : q≤q*v := Nat.le_mul_of_pos_right _ pv
  change v + Pro8.Tree.coverWork 16 v (Pro8.Tree.blockWork v q U (4*v)) +
      Pro8.Tree.coverFee 16 (Pro8.Tree.fee q F z) + 1 ≤ 8192*(q+1)*(v+U+F+z)
  unfold Pro8.Tree.coverWork Pro8.Tree.blockWork Pro8.Tree.work Pro8.Tree.coverFee Pro8.Tree.fee
  nlinarith

theorem signed_room (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ U F : ℕ,
      U+F ≤ C*pencilBill k (degree true k) (breadth true k) →
      4*(signedWork k U + signedFee k F (signedBill (count true k)) + 1) ≤ signedBill k := by
  filter_upwards [signed_tail,rank_eq 8 (by decide),signed_margin (4*8192*(C+1))] with k h e g
  intro U F p
  let a := degree true k
  let f := breadth true k
  let m := count true k
  let J := rails a f+taxes a+S m
  have hm : m≤k := h.fits.m_lt.le
  have ha : a+1 ≤ Y k := Nat.add_le_add_right ((Nat.le_add_right ..).trans_eq e.1) 1
  have hn : depthOf true k+1 ≤ Y k := by
    have eq : depthOf true k+1 = level 8 1 k :=
      Nat.sub_add_cancel ((show 1≤2 by decide).trans (level_two 8 1 h.base))
    rw [eq]
    exact (Nat.log_mono_right (Nat.div_le_self ..)).trans (Nat.le_succ _)
  have prior : U+F ≤ C*(2^k*Y k^2*J) := by
    apply p.trans
    apply Nat.mul_le_mul_left
    change 2^k*(a+1)*((inner a+1)*rails a f+(a+1)*taxes a) ≤ _
    have b : (inner a+1)*rails a f+(a+1)*taxes a ≤ Y k*J := by
      unfold J
      rw [mul_add,mul_add]
      apply le_trans _ (Nat.le_add_right ..)
      exact Nat.add_le_add (Nat.mul_le_mul_right _ ((Nat.add_le_add_right h.fits.sub.2.1 1).trans ha))
        (Nat.mul_le_mul_right _ ha)
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) b).trans_eq (by ring)
  have high : 2^k+2^k*S m ≤ 2^k*Y k^2*J := by
    have j : 1+S m≤J := by unfold J taxes; omega
    exact (show 2^k+2^k*S m=2^k*(1+S m) by ring).le.trans
      (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (pow_pos (ypos _) _)) j)
  have total : 2^k+U+F+Pro8.Slab.rows k m*signedBill m ≤ (C+1)*(2^k*Y k^2*J) := by
    rw [copy_fee hm,add_mul,one_mul]
    omega
  apply (Nat.mul_le_mul_left _ (signed_gross k U F (signedBill m))).trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) total)).trans
  calc
    _ = 2^k*(4*8192*(C+1)*(Y k^3*J)) := by ring
    _ ≤ signedBill k := Nat.mul_le_mul_left _ (g f h.fits.use)

end
end Pro9.B10.Q64

end

section

namespace Pro9.B10.Q64
open Filter Pro8.ListCode64 Pro8.Label
noncomputable section
set_option maxHeartbeats 1200000

theorem fits_tail (on : Bool) : ∀ᶠ k : ℕ in atTop, Fits k (degree on k) (breadth on k) := by
  cases on
  · exact walsh_fits.mono fun _ h => h.1
  · exact signed_fits.mono fun _ h => h.1

theorem rank_setup (on : Bool) (C d : ℕ) :
    ∀ᶠ k : ℕ in atTop, C*(degree on k+1)^d*2^degree on k≤k := by
  filter_upwards [reserve _ (slope_pos on) C d,rank_eq _ (slope_pos on)] with k h e
  have l : degree on k + 1 ≤ logK k+1 :=
    Nat.add_le_add_right ((Nat.le_add_right ..).trans_eq e.1) _
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l d))).trans h

theorem query_growth (on : Bool) :
    Tendsto (fun k => queries (degree on k)) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [(rank_growth _ (slope_pos on)).eventually_ge_atTop n] with k h
  exact h.trans (show degree on k ≤ 2^degree on k - 1 by
    have := Nat.lt_two_pow_self (n := degree on k); omega)

theorem pair_setup (on : Bool) (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, C*(2*breadth on k+2)≤k := by
  filter_upwards [fits_tail on,(query_growth on).eventually_ge_atTop (4*C)] with k h c
  have first := h.first
  have cmp := Nat.mul_le_mul_left C (show 2*breadth on k+2≤4*breadth on k by omega)
  rw [←mul_assoc,mul_comm C 4] at cmp
  exact cmp.trans ((Nat.mul_le_mul_right _ c).trans h.use)

theorem board_setup (on : Bool) (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, let d := degree on k-3
      C*((d+1)*((8*2^d)*8)+breadth on k+2)≤k := by
  filter_upwards [fits_tail on,rank_setup on (16*C) 1,pair_setup on (2*C)] with k h v f
  intro d
  have eq : 8*2^d = 2^degree on k := by
    rw [show (8:ℕ)=2^3 by decide,←pow_add,Nat.add_sub_of_le h.large]
  rw [pow_one] at v
  have bound := (Nat.mul_le_mul_right (2^degree on k) (Nat.mul_le_mul_left (16*C)
    (Nat.add_le_add_right (show d≤degree on k from Nat.sub_le _ _) 1))).trans v
  have q : 2*(C*((d+1)*(8*2^d*8)))≤k := by
    rw [eq]
    exact le_trans (le_of_eq (by ring)) bound
  have w : 2*(C*(breadth on k+2))≤k := by
    rw [←mul_assoc]
    exact (Nat.mul_le_mul_left _ (by omega)).trans f
  rw [add_assoc, mul_add]
  omega

theorem volume_setup (on : Bool) (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, (volume (degree on k)+2)^d ≤ 2^k ∧ (k+2)^d ≤ 2^k := by
  filter_upwards [setups _ (slope_pos on) d,exponential (2^d) d] with k h e
  refine ⟨h.1,?_⟩
  rw [←mul_pow] at e
  exact (Nat.pow_le_pow_left (by omega) d).trans e

namespace Fits
variable {k a f : ℕ} (h : Fits k a f)
include h

theorem rows : 8*2^(a-3)=2^a := by
  rw [show (8:ℕ)=2^3 by decide,←pow_add,Nat.add_sub_of_le h.large]

theorem volume_eq : 8*2^(a-3) * (2^(k-a-foot a f) * 2^foot a f) = 2^k := by
  rw [h.rows,←pow_add,←pow_add]
  exact congrArg (fun j => 2^j) (by have := h.active; omega)

theorem quarter (w : ℕ) :
    4*((2*2^(a-3)*2^(k-a-foot a f))*(2^foot a f*w)) = 2^k*w := by
  exact (show _=8*2^(a-3) * (2^(k-a-foot a f) * 2^foot a f)*w by ring).trans
    (congrArg (· * w) h.volume_eq)
end Fits

end
end Pro9.B10.Q64

end

section

namespace Pro9.B10.Q64
open Filter Pro8.JordanTape Pro8.ListCode64
open Pro8.ChargedChart (width)
open Pro8.Slab (rows)
open Pro8.Label (foot)
noncomputable section
set_option maxHeartbeats 1800000

def low (k : ℕ) := foot (degree false k) (breadth false k)
def rest (k : ℕ) := k-low k
def panel (k : ℕ) := degree false k - 3
def copies (k : ℕ) := 2*2^panel k*2^(k-degree false k-low k)
def rounds (k : ℕ) := 512*steps (degree false k)

def pencilCalls (C : ℕ) (on : Bool) (k : ℕ) : Multiset Form :=
  let a := degree on k
  let f := breadth on k
  let b := inner a
  let g := f/2
  let u := stripe a f
  (C*(a+1)) • ((b+1) • (rows k f • {(false,f)} + rows k g • {(false,g)} +
    rows k u • {(false,u)}) +
    (a+1) • (rows k (width a) • {(true,width a)} + rows k (width b) • {(true,width b)}))

def calls (C : ℕ) (u : Form) : Multiset Form :=
  let k := u.2
  if u.1 then
    let j := depthOf true k
    let m := count true k
    32 • ((64*j+16) • pencilCalls C true k + (2*(j+1)) • (rows k m • {(true,m)}))
  else
    rounds k • pencilCalls C false k +
      copies k • {(false,low k)} + 2^low k • {(false,rest k)}

def pencilCost (C d : ℕ) (on : Bool) (k : ℕ) :=
  (volume (degree on k)+2)^d + C*(degree on k+1)^2 * 2^k

def work (C d : ℕ) (u : Form) :=
  let k := u.2
  if u.1 then signedWork k (pencilCost C d true k)
  else 2^k + (Sparse.invoice (panel k) (breadth false k) k (pencilCost C d false k) 0 + 4*2^k)

def total (u : Form) := if u.1 then signedBill u.2 else walshBill u.2

def pencilFee (C : ℕ) (on : Bool) (k : ℕ) (P : Form → ℕ) :=
  let a := degree on k
  let f := breadth on k
  let b := inner a
  let g := f/2
  let u := stripe a f
  C*(a+1)*((b+1)*(rows k f*P (false,f) + rows k g*P (false,g) + rows k u*P (false,u)) +
    (a+1)*(rows k (width a)*P (true,width a)+rows k (width b)*P (true,width b)))

theorem pencil_bill (C : ℕ) (on : Bool) (k : ℕ) (P : Form → ℕ) :
    bill P (pencilCalls C on k) = pencilFee C on k P := by
  simp [pencilCalls,pencilFee,bill,Multiset.map_nsmul,Multiset.sum_nsmul]
  ring

theorem signed_bill (C k : ℕ) (P : Form → ℕ) :
    bill P (calls C (true,k)) =
      signedFee k (pencilFee C true k P) (P (true,count true k)) := by
  rw [←pencil_bill]
  simp [calls,bill,Multiset.map_nsmul,Multiset.sum_nsmul,signedFee,
    Pro8.Tree.coverFee,Pro8.Tree.fee,mul_assoc]
  ring

theorem walsh_bill (C k : ℕ) (P : Form → ℕ) :
    bill P (calls C (false,k)) =
      rounds k * pencilFee C false k P + copies k * P (false,low k) +
      2^low k * P (false,rest k) := by
  rw [←pencil_bill]
  simp [calls,bill,Multiset.map_nsmul,Multiset.sum_nsmul]

theorem header_bill (P : Form → ℕ) (r : Multiset Form) :
    bill (fun j => P j + 6) r = bill P r + 6*r.card := by
  rw [bill,bill,Multiset.sum_map_add]
  simp [mul_comm]

theorem pencil_perm {C k : ℕ} (hc : 0<C) (on : Bool) :
    (false,breadth on k) ∈ calls C (on,k) ∧
    (false,breadth on k/2) ∈ calls C (on,k) ∧
    (false,stripe (degree on k) (breadth on k)) ∈ calls C (on,k) ∧
    (true,width (degree on k)) ∈ calls C (on,k) ∧
    (true,width (inner (degree on k))) ∈ calls C (on,k) := by
  have inside : ∀ j, j∈pencilCalls C on k → j∈calls C (on,k) := by
    intro j h
    cases on
    · have p : 0<rounds k := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
        (Or.inl (Multiset.mem_nsmul.mpr ⟨p.ne',h⟩))))
    · exact Multiset.mem_nsmul.mpr ⟨by decide,Multiset.mem_add.mpr
        (Or.inl (Multiset.mem_nsmul.mpr ⟨by omega,h⟩))⟩
  have pos (j : ℕ) : rows k j ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
  have z : C*(degree on k+1) ≠ 0 := by positivity
  refine ⟨inside _ ?_,inside _ ?_,inside _ ?_,inside _ ?_,inside _ ?_⟩ <;>
    simp [pencilCalls,Multiset.mem_nsmul, z,pos]

theorem root_perm (C k : ℕ) : (true,count true k) ∈ calls C (true,k) :=
  Multiset.mem_nsmul.mpr ⟨by decide,Multiset.mem_add.mpr (Or.inr
    (Multiset.mem_nsmul.mpr ⟨by omega,Multiset.mem_nsmul.mpr
      ⟨(Nat.two_pow_pos _).ne',Multiset.mem_singleton_self _⟩⟩))⟩

theorem rows_perm (C k : ℕ) :
    (false,low k) ∈ calls C (false,k) ∧ (false,rest k) ∈ calls C (false,k) := by
  have p : 0<copies k := by unfold copies; positivity
  exact ⟨Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr
    (Multiset.mem_nsmul.mpr ⟨p.ne',Multiset.mem_singleton_self _⟩)))),
    Multiset.mem_add.mpr (Or.inr (Multiset.mem_nsmul.mpr
      ⟨(Nat.two_pow_pos _).ne',Multiset.mem_singleton_self _⟩))⟩

theorem smaller {k C : ℕ} {on : Bool} {u : Form} (h : Fits k (degree on k) (breadth on k))
    (hu : u∈calls C (on,k)) : u.2<k := by
  have short (v : Form) (hv : v∈pencilCalls C on k) : v.2<k := by
    rcases Multiset.mem_add.mp (Multiset.mem_nsmul.mp hv).2 with l|l
    · rcases Multiset.mem_add.mp (Multiset.mem_nsmul.mp l).2 with m|m
      · rcases Multiset.mem_add.mp m with x|x
        · rw [Multiset.mem_singleton.mp (Multiset.mem_nsmul.mp x).2]
          exact h.f_lt
        · rw [Multiset.mem_singleton.mp (Multiset.mem_nsmul.mp x).2]
          exact h.half_lt
      · rw [Multiset.mem_singleton.mp (Multiset.mem_nsmul.mp m).2]
        exact h.stripe_lt
    · rcases Multiset.mem_add.mp (Multiset.mem_nsmul.mp l).2 with x|x
      · rw [Multiset.mem_singleton.mp (Multiset.mem_nsmul.mp x).2]
        exact h.width_lt
      · rw [Multiset.mem_singleton.mp (Multiset.mem_nsmul.mp x).2]
        exact h.small_width
  cases on
  · rcases Multiset.mem_add.mp hu with l|l
    · rcases Multiset.mem_add.mp l with x|x
      · exact short _ (Multiset.mem_nsmul.mp x).2
      · rw [Multiset.mem_singleton.mp (Multiset.mem_nsmul.mp x).2]
        exact h.taken
    · rw [Multiset.mem_singleton.mp (Multiset.mem_nsmul.mp l).2]
      exact h.leftover
  · rcases Multiset.mem_add.mp (Multiset.mem_nsmul.mp hu).2 with l|l
    · exact short _ (Multiset.mem_nsmul.mp l).2
    · rw [Multiset.mem_singleton.mp (Multiset.mem_nsmul.mp (Multiset.mem_nsmul.mp l).2).2]
      exact h.m_lt

end
end Pro9.B10.Q64

end

section

namespace Pro9.B10.Q64
open Filter Pro8.JordanTape Pro8.ListCode64
open Pro8.ChargedChart (width)
open Pro8.Slab (rows)
open Pro8.Label (foot)
noncomputable section
set_option maxHeartbeats 1500000

structure WalshShape (d k : ℕ) : Prop where
  base : 64≤k
  fits : Fits k (degree false k) (breadth false k)
  reserve : 128*rest k ≤ k
  sparse : Sparse.Fit d (panel k) (breadth false k) k

namespace Fits
variable {k a f : ℕ} (h : Fits k a f)
include h

theorem private_eq : Sparse.privateBits (a-3) f = foot a f := by
  rw [Sparse.privateBits,Sparse.queries,Sparse.Wd,h.rows]
  rfl
end Fits

theorem walsh_tail (d : ℕ) (hd : 1≤d) : ∀ᶠ k : ℕ in atTop, WalshShape d k := by
  filter_upwards [eventually_ge_atTop 64,walsh_fits,board_setup false d] with k base p b
  refine ⟨base,p.1,p.2,hd,?_,b⟩
  rw [panel,p.1.private_eq,Nat.sub_add_cancel p.1.large]
  exact p.1.active

namespace WalshShape
variable {k d : ℕ} (h : WalshShape d k)
include h

theorem active : Sparse.privateBits (panel k) (breadth false k) = low k := h.fits.private_eq
theorem high : Sparse.batches (panel k) (breadth false k) k = copies k := by
  rw [Sparse.batches,Sparse.spectators,h.active,panel,Nat.sub_add_cancel h.fits.large]
  rfl
theorem iter : 2*Sparse.span (panel k) = rounds k := by
  rw [Sparse.span,panel,Nat.sub_add_cancel h.fits.large,rounds,steps,←mul_assoc]
  rfl
theorem quarters (x : ℕ) : 4*(copies k*(2^low k*x)) = 2^k*x := h.fits.quarter _
theorem rep : copies k≤2^k := by
  have u := h.quarters 1
  have p : copies k ≤ copies k*(2^low k*1) := Nat.le_mul_of_pos_right _ (by positivity)
  omega
theorem short : 2^low k ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) h.fits.taken.le
end WalshShape

theorem card_fee (s : Multiset Form) : s.card = bill (fun _ => 1) s := by
  simp [bill]

theorem pencil_count (C d : ℕ) (on : Bool) (k : ℕ) :
    pencilFee C on k (fun _ => 1) ≤ 23*pencilCost C d on k := by
  let a := degree on k
  let f := breadth on k
  have sb : inner a+1 ≤ 7*(a+1) := by
    have h := Nat.log_le_self 2 (6*a)
    unfold inner Y logK slots
    omega
  have low : rows k f + rows k (f/2) + rows k (stripe a f) ≤ 3*2^k := by
    have := Pro8.Slab.rows_le k f
    have := Pro8.Slab.rows_le k (f/2)
    have := Pro8.Slab.rows_le k (stripe a f)
    omega
  have high : rows k (width a) + rows k (width (inner a)) ≤ 2*2^k := by
    have := Pro8.Slab.rows_le k (width a)
    have := Pro8.Slab.rows_le k (width (inner a))
    omega
  have e := Nat.mul_le_mul_left (C*(a+1)) (Nat.add_le_add
    (Nat.mul_le_mul sb low) (Nat.mul_le_mul_left (a+1) high))
  simp only [pencilFee,mul_one,pencilCost]
  exact e.trans (by unfold a; linarith only [Nat.zero_le ((volume (degree on k)+2)^d)])

theorem signed_count (C d k : ℕ) :
    (calls C (true,k)).card ≤ 23*work C d (true,k) := by
  rw [card_fee,signed_bill]
  let n := depthOf true k
  let m := count true k
  let v := 2^k
  let t := pencilCost C d true k
  have h := Nat.mul_le_mul_left (64*n+16) (pencil_count C d true k)
  have r := Nat.mul_le_mul_left (2*(n+1)) (Pro8.Slab.rows_le k m)
  change Pro8.Tree.coverFee 16 (Pro8.Tree.fee n _ (rows k m*1)) ≤
    23*(v+Pro8.Tree.coverWork 16 v (Pro8.Tree.blockWork v n t (4*v)))
  dsimp only [t,v,Pro8.Tree.coverFee,Pro8.Tree.fee,Pro8.Tree.coverWork,Pro8.Tree.work,
    Pro8.Tree.blockWork]
  linarith only [h,r,Nat.zero_le n,Nat.zero_le (n*2^k),Nat.zero_le (2^k)]

theorem walsh_count {z k : ℕ} (h : WalshShape z k) (C d : ℕ) :
    (calls C (false,k)).card ≤ 23*work C d (false,k) := by
  rw [card_fee,walsh_bill]
  simp only [work,Bool.false_eq_true,ite_false,mul_one,Sparse.invoice,Sparse.Paid.work,
    mul_zero,add_zero]
  rw [←h.iter]
  have y := Nat.mul_le_mul_left (2*Sparse.span (panel k)) (pencil_count C d false k)
  have l := h.rep
  have x := h.short
  nlinarith

end
end Pro9.B10.Q64

end

section

namespace Pro9.B10.Q64
open Filter Pro8.SpinBlock Pro8.ListCode64
open Pro8.ChargedChart (width)
noncomputable section
set_option maxHeartbeats 1200000

theorem dense_child (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, let a := rank 40 k
      ∀ f w : ℕ, queries a*f≤k → w≤30*Y (Y k)*f → Y w≤43*D k →
        C*steps a*Y k*(inner a+1)*W w ≤ W k := by
  filter_upwards [rank_small 40 (by decide),contract (24000*C^2),rank_eq 40 (by decide)] with k h hn he
  intro a
  have pos : 0<queries a := h.1
  have cnt : queries a ≤ k := h.2.1.trans h.2.2.1.le
  intro f w hf hw z
  have m : steps a^2 ≤ 4*queries a := (root_size a).trans (by unfold queries at *; omega)
  have j : inner a+1 ≤ 5*Y (Y k) := inner_bound ((Nat.le_add_right ..).trans
    (he.1.le.trans (Nat.le_succ _)))
  have n : queries a*(f+1) ≤ 2*k := by rw [Nat.mul_succ]; omega
  have u : queries a*(w+1) ≤ 60*Y (Y k)*k := by
    have e : w+1 ≤ 30*Y (Y k)*(f+1) := by rw [Nat.mul_succ]; have := ypos (Y k); omega
    apply (Nat.mul_le_mul_left _ e).trans
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ n).trans_eq (by ring)
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  calc
    _ = C^2*steps a^2*Y k^2*(inner a+1)^2*W w^2 := by ring
    _ ≤ C^2*(4*queries a)*Y k^2*(5*Y (Y k))^2*(4*((w+1)*rateSq (43*D k))) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ m))
        (Nat.pow_le_pow_left j 2))
        ((wsize w).2.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (rate_mono z))))
    _ = (400*C^2*rateSq (43*D k))*(queries a*(w+1))*Y k^2*Y (Y k)^2 := by ring
    _ ≤ (400*C^2*rateSq (43*D k))*(60*Y (Y k)*k)*Y k^2*Y (Y k)^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ u))
    _ = k*(24000*C^2*rateSq (43*D k)*Y k^2*Y (Y k)^3) := by ring
    _ ≤ (k+1)*rateSq (Y k) := Nat.mul_le_mul (Nat.le_succ _) hn
    _ ≤ W k^2 := (wsize k).1

theorem signed_at_walsh (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, let a := rank 40 k
      C*steps a*Y k^2*S (width a) ≤ W k := by
  filter_upwards [rank_eq 40 (by decide),strict_signed_child 40 (by decide),
    absorbs (2*C^2) 4,eventually_gt_atTop (0:ℕ)] with k e h l pos
  let a := rank 40 k
  have r : a + 40*D k = logK k := e.1
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  calc
    _ = C^2*steps a^2*Y k^4*S (width a)^2 := by ring
    _ ≤ C^2*(2*2^a)*Y k^4*S k^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (root_size a)))
        (Nat.pow_le_pow_left (smono h.le) _)
    _ = (2*C^2*Y k^4)*2^a*S k^2 := by ring
    _ ≤ 2^D k*2^a*S k^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ l)
    _ ≤ 2^logK k := by
      rw [S,←pow_mul,←pow_add,←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ k := Nat.pow_log_le_self _ pos.ne'
    _ ≤ (k+1)*rateSq (Y k) := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (rate_pos (ypos _)))
    _ ≤ W k^2 := (wsize k).1

def walshTerm (k f : ℕ) := let a := rank 40 k
  steps a*Y k*((inner a+1)*rails a f+Y k*taxes a)

theorem walsh_gain (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ f : ℕ, queries (rank 40 k)*f≤k → C*walshTerm k f ≤ W k := by
  filter_upwards [dense_child (6*C),signed_at_walsh (6*C),column_log 40 (by decide),
    rank_eq 40 (by decide),(rank_growth 40 (by decide)).eventually inner_room] with k h j c he sub
  intro f hf
  obtain ⟨lo,hi,t⟩ := c f hf
  let a := rank 40 k
  have hw : f ≤ 30*Y (Y k)*f := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (ypos _))
  have b : inner a+1≤5*Y (Y k) :=
    inner_bound ((Nat.le_add_right ..).trans (he.1.le.trans (Nat.le_succ _)))
  have u := h f f hf hw lo
  have r := h f (f/2) hf ((Nat.div_le_self ..).trans hw) ((ymono (Nat.div_le_self ..)).trans lo)
  have v := h f (stripe a f) hf (Nat.mul_le_mul (show slots (inner a)≤30*Y (Y k) by unfold slots; omega)
    (Nat.div_le_self ..)) ((ymono (stripe_le sub.2.1)).trans hi)
  have e : C*steps a*Y k^2 ≤ C*steps a*Y k^2*S (width a) :=
    Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have e' := Nat.mul_le_mul_left (C*steps a*Y k^2) (smono (wmon sub.2.1))
  dsimp only at j
  dsimp only [walshTerm,rails,taxes]
  unfold a at e v
  linarith only [u,r,v,j,e,e']

theorem spare_gain {r k : ℕ} (hk : 128≤k) (h : 128*r≤k) : 4*W r ≤ W k := by
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ (wsize r).2).trans
  rw [←mul_assoc,←mul_assoc]
  exact (Nat.mul_le_mul (by omega) (rate_mono (ymono (by omega)))).trans (wsize k).1

theorem walsh_margin (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ f n r : ℕ, queries (rank 40 k)*f≤k → n≤k → 128*r≤k →
      4*(C*walshTerm k f + W r) + W n ≤ 3*W k := by
  filter_upwards [walsh_gain (4*C),eventually_ge_atTop (128:ℕ)] with k h hk
  intro f n r hf hn hr
  have v := h f hf
  rw [mul_assoc] at v
  rw [mul_add]
  have := spare_gain hk hr
  have := wmono hn
  omega

end
end Pro9.B10.Q64

end

section

namespace Pro9.B10.Q64
open Filter Pro8.JordanTape Pro8.ListCode64
open Pro8.ChargedChart (width)
open Pro8.Slab (rows)
noncomputable section
set_option maxHeartbeats 900000

private theorem pencil_min (k a f : ℕ) : (a+1)*2^k ≤ pencilBill k a f := by
  rw [mul_comm,pencilBill]
  apply Nat.le_mul_of_pos_right
  unfold rails
  exact Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos _) (Nat.add_pos_left
    (Nat.add_pos_left (wpos _) _) _)) _

theorem pencil_envelope (C d : ℕ) (on : Bool) :
    ∀ᶠ k : ℕ in atTop, pencilCost C d on k + pencilFee C on k total ≤
      (C+1)*pencilBill k (degree on k) (breadth on k) := by
  filter_upwards [volume_setup on d, fits_tail on] with k h g
  let a := degree on k
  let f := breadth on k
  have w (u : ℕ) (hu : u<k) : rows k u * walshBill u = 2^k*W u := by
    rw [Pro8.Slab.rows,walshBill,←mul_assoc,←pow_add,Nat.sub_add_cancel hu.le]
  have e : pencilCost C d on k + pencilFee C on k total =
      (volume a+2)^d + C*pencilBill k a f := by
    change (volume a+2)^d + C*(a+1)^2*2^k +
      C*(a+1)*((inner a+1)*(rows k f*walshBill f + rows k (f/2)*walshBill (f/2) +
        rows k (stripe a f)*walshBill (stripe a f)) +
        (a+1)*(rows k (width a)*signedBill (width a) +
          rows k (width (inner a))*signedBill (width (inner a)))) = _
    rw [w _ g.f_lt,w _ g.half_lt,w _ g.stripe_lt,copy_fee g.width_lt.le,copy_fee g.small_width.le,
      pencilBill,rails,taxes]
    ring
  have v : 2^k ≤ pencilBill k a f := (Nat.le_mul_of_pos_left _ (Nat.succ_pos a)).trans
    (pencil_min k a f)
  rw [e,add_mul,one_mul,add_comm]
  exact Nat.add_le_add_left (h.1.trans v) _

theorem signed_invoice (C d : ℕ) :
    ∀ᶠ k : ℕ in atTop, 4*(work C d (true,k) + bill total (calls C (true,k)) + 1) ≤
      3*total (true,k) := by
  filter_upwards [signed_room (C+1),pencil_envelope C d true] with k h e
  rw [signed_bill]
  exact (h _ _ e).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem walsh_gross {z k C d : ℕ} (h : WalshShape z k) (ha : degree false k+1≤Y k)
    (p : pencilCost C d false k + pencilFee C false k total ≤
      (C+1)*pencilBill k (degree false k) (breadth false k)) :
    work C d (false,k) + rounds k*pencilFee C false k total + 1 ≤
      2^k*((512*(C+1)+4096)*walshTerm k (breadth false k)) := by
  let a := degree false k
  let f := breadth false k
  let U := pencilCost C d false k
  let F := pencilFee C false k total
  let L := Sparse.span (panel k)
  let V := 2^k
  let t := steps a
  let J := V*walshTerm k f
  have tp : 0<t := Nat.two_pow_pos _
  have vp : 0<V := Nat.two_pow_pos _
  have ix : 2*L=512*t := h.iter
  have eq : panel k + 4 = a+1 := by
    have q := h.fits.large
    unfold panel a
    omega
  have bounded : t*pencilBill k a f ≤ J := by
    let pet (b : ℕ) := (inner a+1)*rails a f+b*taxes a
    have e : pet (a+1) ≤ pet (Y k) := Nat.add_le_add_left (Nat.mul_le_mul_right _ ha) _
    change t*(V*(a+1)*pet (a+1)) ≤ V*(t*Y k*pet (Y k))
    exact (Nat.mul_le_mul_left t (Nat.mul_le_mul (Nat.mul_le_mul_left V ha) e)).trans_eq (by ring)
  have x : 2*L*(U+F) ≤ 512*(C+1)*J := by
    rw [ix,mul_assoc 512 t,mul_assoc 512 (C+1)]
    apply Nat.mul_le_mul_left
    apply (Nat.mul_le_mul_left _ p).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ bounded
  have base : (a+1)*V ≤ pencilBill k a f := pencil_min k a f
  have high := base.trans ((Nat.le_mul_of_pos_left _ tp).trans bounded)
  have le : V ≤ (a+1)*V := Nat.le_mul_of_pos_left _ (Nat.succ_pos a)
  have low := (Nat.mul_le_mul_left t (le.trans base)).trans bounded
  have tick : t ≤ t*V := Nat.le_mul_of_pos_right _ vp
  have inside : Sparse.U (panel k) f ≤ V := by
    unfold Sparse.U f
    rw [h.active]
    exact h.short
  change V + (Sparse.invoice (panel k) f k U 0 + 4*V) + rounds k*F + 1 ≤
    V*((512*(C+1)+4096)*walshTerm k f)
  rw [←h.iter]
  unfold Sparse.invoice Sparse.Paid.work
  rw [eq,mul_zero,add_zero,mul_left_comm V,add_mul (512*(C+1))]
  change V + (V + (2*(L*U+(2*L+1)*V+2*L)+(12*(a+1)*V)+Sparse.U (panel k) f+V)+4*V)
      + 2*L*F + 1 ≤ 512*(C+1)*J+4096*J
  have i := congrArg (fun r => r*V) ix
  linarith only [i,ix,x,high,le,low,tick,inside,vp,Nat.zero_le J]

theorem walsh_invoice (C d z : ℕ) (hz : 1≤z) :
    ∀ᶠ k : ℕ in atTop, 4*(work C d (false,k) + bill total (calls C (false,k)) + 1) ≤
      3*total (false,k) := by
  let E := 512*(C+1)+4096
  filter_upwards [walsh_tail z hz,pencil_envelope C d false,walsh_margin E,
    rank_eq 40 (by decide)] with k h p margin e
  let f := breadth false k
  have n : low k ≤ k := h.fits.taken.le
  have a : degree false k + 1 ≤ Y k := Nat.add_le_add_right ((Nat.le_add_right ..).trans_eq e.1) _
  have g := walsh_gross h a p
  have m := Nat.mul_le_mul_left (2^k) (margin f (low k) (rest k) h.fits.use n h.reserve)
  have s : 2^low k * walshBill (rest k) = 2^k*W (rest k) := by
    rw [walshBill,←mul_assoc,←pow_add,rest,Nat.add_sub_of_le n]
  rw [walsh_bill]
  change 4*(work C d (false,k) + (rounds k*pencilFee C false k total +
    copies k*(2^low k*W (low k)) + 2^low k*walshBill (rest k))+1) ≤ 3*(2^k*W k)
  rw [s]
  have q := h.quarters (W (low k))
  unfold f E at *
  linarith only [g,m,q]

end
end Pro9.B10.Q64

end
