import Submission.BareChoosePaid
import Submission.BareRadial
import Submission.FivePrograms
import Submission.Q64Invoice
import Submission.SparseWalsh
import Submission.SpinPlan
import Submission.WeightedAdjacencyClosed

section


namespace Pro8.Label
open Finset Pro8.JointSelector Pro8.ListCode64
noncomputable section
set_option maxHeartbeats 1300000

def weightCode (a : ℕ) (moment : Bool) : Coeff := fun s i =>
  coefficient (slots a) (3*a) s * (if moment then ((i+1:ℕ):ℂ) else 1)

def freeCode (a : ℕ) : Coeff := fun s _ => interpolation a s

def unitGain : Gains := fun _ _ => 1

def codePath (a f c : ℕ) (back moment : Bool) : Op :=
  select a f c (.coded back) (weightCode a moment) unitGain

def complement (a f c : ℕ) (lam : Gains) : Op :=
  select a f c .free (freeCode a) lam

def kept (a w i : ℕ) := weight (slots a) (frequency a w (i+1)) ≤ 3*a

def stamp (m : Bool) (i : ℕ) : ℂ := if m then ((i+1:ℕ):ℂ) else 1

def beacon (a f i w v : ℕ) : Op :=
  phase a (frequency a w (i+1)) v • arm a f i v (slots a)

def rowData (a f i w : ℕ) : Op :=
  ∑ v ∈ range (volume a), beacon a f i w v * read a (base a f) v

def source (a f w : ℕ) (x : Line) (t j : ℕ) :=
  rowData a f (j-1) w x t

open scoped Classical

variable {a f c w v i : ℕ}

theorem kept_iff (hi : i<queries a) (w : ℕ) : kept a w i ↔ Candidate a w (i+1) := by
  rw [candidate_iff,kept]
  exact ⟨fun h => ⟨Nat.succ_pos _,hi,h⟩,fun h => h.2.2⟩

theorem block_coded (a f i w v : ℕ) (back moment : Bool) :
    block a f (.coded back) (weightCode a moment) i
      (if back then v else w) (if back then w else v) =
      if kept a w i then stamp moment i • beacon a f i w v else 0 := by
  let k := frequency a w (i+1)
  let z := stamp moment i • beacon a f i w v
  have e (s : ℕ) :
      weightCode a moment s i • entry (tiles a f s i (.coded back))
        (if back then v else w) (if back then w else v) (slots a) =
      (coefficient (slots a) (3*a) s * node s ^ weight (slots a) k) • z := by
    rw [code_body]
    dsimp only [weightCode,z,beacon,stamp,k]
    simp only [←mul_smul]
    congr 1
    ring
  rw [block]
  simp_rw [e]
  rw [←sum_smul,threshold _ _ _ (by unfold slots; omega) (weight_limit ..)]
  unfold kept
  by_cases h : weight (slots a) k ≤ 3*a <;> simp [h,z,←show k = frequency a w (i+1) from rfl]

theorem block_free (a f i w v : ℕ) :
    block a f .free (freeCode a) i w v =
      residual a (weight (slots a) (w ^^^ v)) • bridge a f i w v (slots a) := by
  simp only [block,freeCode,free_body,←mul_smul,←sum_smul,interpolate (weight_limit ..)]

theorem unit_gain (c i : ℕ) : gain c unitGain i = 1 := ChargedChart.diag_one

theorem code_read (hw : w<volume a) (f c : ℕ) (moment : Bool) :
    read a (base a f) w * codePath a f c false moment =
      ∑ i ∈ range (queries a), if kept a w i then stamp moment i • rowData a f i w else 0 := by
  rw [codePath,select_read hw]
  refine sum_congr rfl fun i _ => ?_
  have h (v : ℕ) :
      block a f (.coded false) (weightCode a moment) i w v =
        if kept a w i then stamp moment i • beacon a f i w v else 0 :=
    block_coded a f i w v false moment
  by_cases p : kept a w i <;> simp [h,p,unit_gain,rowData,smul_sum]

theorem read_moments (hw : w<volume a) (f c : ℕ) (x : Line) (t : ℕ) :
    ((read a (base a f) w * codePath a f c false false) x t,
      (read a (base a f) w * codePath a f c false true) x t) = moments a w (source a f w x t) := by
  rw [code_read hw,code_read hw,moments,retained,retained,sum_range_succ',sum_range_succ']
  have p : ¬Candidate a w 0 := by simp [Candidate]
  simp only [ite_eq_right p,add_zero,LinearMap.sum_apply,Finset.sum_apply]
  apply Prod.ext <;> dsimp only <;> refine sum_congr rfl fun i hi => ?_ <;>
    by_cases e : Candidate a w (i+1) <;>
    simp [kept_iff (mem_range.mp hi) w,e,stamp,source]

theorem back_read (hv : v<volume a) (f c : ℕ) (moment : Bool) :
    read a (base a f) v * codePath a f c true moment =
      ∑ i ∈ range (queries a), ∑ w ∈ range (volume a),
        if kept a w i then stamp moment i • (beacon a f i w v * read a (base a f) w)
          else 0 := by
  rw [codePath,select_read hv]
  refine sum_congr rfl fun i _ => sum_congr rfl fun w _ => ?_
  have e : block a f (.coded true) (weightCode a moment) i v w =
        if kept a w i then stamp moment i • beacon a f i w v else 0 :=
    block_coded a f i w v true moment
  by_cases p : kept a w i <;> simp [e,p,unit_gain]

end
end Pro8.Label

end

section


namespace Pro8.Label
open Finset Pro8.JointSelector Pro8.ListCode64 Pro8.ChargedChart
noncomputable section
set_option maxHeartbeats 1400000

def pick {α : Type} (q : Bool) (p : α × α) := if q then p.2 else p.1

def wanted (a w : ℕ) (q : Bool) := pick q (ids a w)

def matrixAt (a w : ℕ) (back : Bool) := direct back (decoder a w)

def combine (a b : ℕ) (back : Bool) (Z : Bool → Op) (q : Bool) : Op :=
  diag (fun t => (pick q (matrixAt a (label a b t) back)).1) * Z false +
  diag (fun t => (pick q (matrixAt a (label a b t) back)).2) * Z true

def forward (a f c : ℕ) := combine a (base a f) false (codePath a f c false)
def returned (a f : ℕ) := combine a (base a f) true

variable {a f c w j b : ℕ}

theorem wanted_le (a w : ℕ) (q : Bool) : wanted a w q ≤ queries a := by
  have h := high_le a w
  have e := low_le a w
  cases q
  · exact h
  · exact (e.trans (Nat.sub_le ..)).trans h

theorem combine_at (a b : ℕ) (back : Bool) (Z : Bool → Op) (q : Bool)
    (x : Line) (t : ℕ) :
    combine a b back Z q x t =
      pick q (action (matrixAt a (label a b t) back) (Z false x t,Z true x t)) := by
  cases q <;> rfl

theorem read_combine (hw : w<volume a) (b : ℕ) (back : Bool) (Z : Bool → Op)
    (q : Bool) (x : Line) (t : ℕ) :
    (read a b w * combine a b back Z q) x t =
      pick q (action (matrixAt a w back)
        ((read a b w * Z false) x t,(read a b w * Z true) x t)) := by
  rw [Module.End.mul_apply,read_at,combine_at,set_eq hw]
  rfl

theorem forward_read (hw : w<volume a) (f c : ℕ) (q : Bool) :
    read a (base a f) w * forward a f c q =
      if wanted a w q = 0 then 0 else rowData a f (wanted a w q - 1) w := by
  apply LinearMap.ext
  intro x
  funext t
  rw [forward,read_combine hw,read_moments hw]
  change pick q (action (decoder a w) (moments a w (source a f w x t))) = _
  rw [decode]
  cases q <;> simp only [pick,values,wanted,ids,atLabel,source,Bool.false_eq_true,ite_false,ite_true]
    <;> split <;> rfl

theorem atom (h : Candidate a w j) :
    moments a w (fun r => if r=j then (1:ℂ) else 0) = (1,(j:ℂ)) := by
  have m : j ∈ range (queries a+1) := mem_range.mpr (Nat.lt_succ_of_le h.2.1)
  unfold moments retained
  rw [sum_eq_single_of_mem j m,sum_eq_single_of_mem j m]
  · simp [h]
  · intro r _ p
    simp [p]
  · intro r _ p
    simp [p]

theorem transpose_pick (h : Candidate a w j) (z : Pair) :
    let u := action (transpose (decoder a w)) z
    u.1 + (j:ℂ) * u.2 = if j=high a w then z.1 else z.2 := by
  have e := return_law a w (fun r => if r=j then (1:ℂ) else 0) z
  rw [atom h,dot,one_mul] at e
  dsimp only
  rw [e]
  have p := h.1
  have b := low_le a w
  rcases complete h with h'|h'
  · subst j
    simp [dot,values,atLabel,p.ne',show low a w ≠ high a w by omega]
  · subst j
    have := low_lt p
    simp [dot,values,atLabel,p.ne',this.ne,this.ne']

theorem return_row (hw : w<volume a) (h : Candidate a w j) (f : ℕ) (Z : Bool → Op) :
    read a (base a f) w * returned a f Z false +
      (j:ℂ) • (read a (base a f) w * returned a f Z true) =
        read a (base a f) w * (if j = high a w then Z false else Z true) := by
  apply LinearMap.ext
  intro x
  funext t
  rw [LinearMap.add_apply,Pi.add_apply,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,
    returned,read_combine hw,read_combine hw]
  have e := transpose_pick h
    ((read a (base a f) w * Z false) x t,(read a (base a f) w * Z true) x t)
  dsimp only at e
  change (action (transpose (decoder a w)) _).1 + _ * (action (transpose (decoder a w)) _).2 = _
  rw [e]
  split <;> rfl

end
end Pro8.Label

end

section


namespace Pro8.Label
open Finset Pro8.JointSelector Pro8.ListCode64 Pro8.Bare
open Pro8.ChargedChart (diag diag_apply)
noncomputable section
set_option maxHeartbeats 1400000

def position (a f : ℕ) (q : Bool) (t : ℕ) :=
  2*f*(wanted a (label a (base a f) t) q - 1)

def amount (a f c : ℕ) (lam : Gains) (q : Bool) (t : ℕ) :=
  let w := label a (base a f) t
  let j := wanted a w q
  multiplier a (frequency a w j) * lam (j-1) (t/2^c)

def middle (a f c : ℕ) (lam : Gains) (q : Bool) :=
  diag (amount a f c lam q) * (selectK f (position a f q) * forward a f c q)

def answer (a f c : ℕ) (lam : Gains) (w i : ℕ) :=
  multiplier a (frequency a w (i+1)) •
    (gain c lam i * (K f (2*f*i) * rowData a f i w))

def back (a f c : ℕ) (lam : Gains) := returned a f (middle a f c lam)

def charge (a f c : ℕ) (lam : Gains) :=
  codePath a f c true false * back a f c lam false +
  codePath a f c true true * back a f c lam true

variable {a f c i w j : ℕ} {q : Bool}

theorem private_fit (hi : i<queries a) (f : ℕ) : 2*f*i+2*f ≤ base a f :=
  before hi f _ _

theorem chosen_fit (ha : 0<a) (f : ℕ) (q : Bool) :
    Choice f (foot a f) (position a f q) := by
  have hq : 0<queries a := by
    have h := Nat.one_lt_two_pow ha.ne'
    unfold queries
    omega
  have hr : 0<slots a := by unfold slots; omega
  have bp : foot a f + f ≤ base a f := by
    simpa [cell] using cell_fit hr (d := 0) (by decide) f
  constructor
  · intro t
    have p := wanted_le a (label a (base a f) t) q
    rw [position,←Nat.mul_succ]
    exact Nat.mul_le_mul_left (2*f) (by omega)
  · intro t s h
    have e := congrArg (fun x => x/2^(base a f-(foot a f+f))) h
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,←pow_add,Nat.add_sub_of_le bp] at e
    rw [position,position,label,label,Shear.field,Shear.field,e]

theorem position_read (hw : w<volume a) (h : wanted a w q=i+1)
    (hi : i<queries a) (f : ℕ) :
    read a (base a f) w * selectK f (position a f q) =
      K f (2*f*i) * read a (base a f) w := by
  rw [←((below_K (private_fit hi f)).stable a _ hw).eq]
  apply LinearMap.ext
  intro x
  funext t
  change K f (position a f q (setLabel a (base a f) w t)) x _ = _
  rw [position,set_eq hw,h,Nat.add_sub_cancel]
  rfl

theorem amount_read (hw : w<volume a) (h : wanted a w q=i+1)
    (hc : ceiling a f ≤ c) (lam : Gains) :
    read a (base a f) w * diag (amount a f c lam q) =
      multiplier a (frequency a w (i+1)) • (gain c lam i * read a (base a f) w) := by
  rw [gain,←(gain_stable hc (lam i) w hw).eq]
  apply LinearMap.ext
  intro x
  funext t
  simp only [Module.End.mul_apply,read_at,diag_apply,amount,set_eq hw,h,Nat.add_sub_cancel,
    LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem middle_read (hw : w < volume a) (h : wanted a w q=i+1)
    (hc : ceiling a f ≤ c) (lam : Gains) :
    read a (base a f) w * middle a f c lam q = answer a f c lam w i := by
  have hi : i<queries a := by have := wanted_le a w q; omega
  rw [middle,←mul_assoc,amount_read hw h hc,smul_mul_assoc,mul_assoc (gain c lam i),
    ←mul_assoc (read ..),position_read hw h hi,mul_assoc (K ..),forward_read hw,h]
  simp only [answer,Nat.add_sub_cancel,Nat.succ_ne_zero,ite_false]

theorem answer_row (hw : w < volume a) (h : Candidate a w (i+1))
    (hc : ceiling a f ≤ c) (lam : Gains) :
    read a (base a f) w * back a f c lam false +
      ((i+1:ℕ):ℂ) • (read a (base a f) w * back a f c lam true) =
      answer a f c lam w i := by
  unfold back
  rw [return_row hw h]
  by_cases e : i+1=high a w
  · rw [ite_eq_left e]
    exact middle_read (q := false) (i := i) hw e.symm hc _
  · rw [ite_eq_right e]
    exact middle_read (q := true) (i := i) hw ((complete h).resolve_left e).symm hc _

end
end Pro8.Label

end

section


namespace Pro8.Label
open Finset Pro8.JointSelector Pro8.ListCode64 Pro8.Bare
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

def image (a f c : ℕ) (lam : Gains) (i w v : ℕ) :=
  gain c lam i *
    (arm a f i w (slots a) * K f (2*f*i) * arm a f i v (slots a) * read a (base a f) v)

variable {a f c i d w v : ℕ}

theorem paired_moment (hi : i < queries a) (hd : d<volume a)
    (hc : ceiling a f ≤ c) (lam : Gains) (w : ℕ) :
    (if kept a d i then stamp false i • (beacon a f i d w * read a (base a f) d) else 0) *
        back a f c lam false +
    (if kept a d i then stamp true i • (beacon a f i d w * read a (base a f) d) else 0) *
        back a f c lam true =
    beacon a f i d w * answer a f c lam d i := by
  by_cases h : kept a d i
  · rw [ite_eq_left h,ite_eq_left h,smul_mul_assoc,smul_mul_assoc,mul_assoc,mul_assoc,stamp,stamp]
    simp only [Bool.false_eq_true,ite_false,ite_true,one_smul]
    rw [←mul_smul_comm,←mul_add,answer_row hd ((kept_iff hi d).mp h) hc]
  · have e := support (address_lt (i+1) hd) (lt_of_not_ge h)
    simp only [ite_eq_right h,zero_mul,add_zero,answer,frequency,e,zero_smul,mul_zero]

theorem paired_read (hw : w<volume a) (hc : ceiling a f ≤ c) (lam : Gains) :
    read a (base a f) w * charge a f c lam =
      ∑ i ∈ range (queries a), ∑ d ∈ range (volume a), beacon a f i d w * answer a f c lam d i := by
  rw [charge,mul_add,←mul_assoc,←mul_assoc,back_read hw,back_read hw]
  simp only [sum_mul,←sum_add_distrib]
  exact sum_congr rfl fun i hi => sum_congr rfl fun d hd =>
    paired_moment (mem_range.mp hi) (mem_range.mp hd) hc lam w

theorem one_frequency (hi : i < queries a) (hc : ceiling a f ≤ c) (lam : Gains) (w d : ℕ) :
    beacon a f i d w * answer a f c lam d i =
      ∑ v ∈ range (volume a),
        (multiplier a (frequency a d (i+1)) * phase a (frequency a d (i+1)) (w ^^^ v)) •
          image a f c lam i w v := by
  have h := (arm_below hi (le_refl (slots a)) f w).gain
    (show base a f ≤ c by unfold ceiling at hc; omega) (lam i)
  rw [answer,mul_smul_comm,beacon,smul_mul_assoc,←mul_assoc]
  rw [show arm a f i w (slots a) * gain c lam i = gain c lam i * arm a f i w (slots a) from h.eq]
  simp only [rowData,mul_sum,smul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [beacon,image,smul_mul_assoc,mul_smul_comm,←mul_smul,phase_add,mul_assoc]

theorem shift_sum {α : Type} [AddCommMonoid α] (a j : ℕ) (F : ℕ → α) :
    ∑ d ∈ range (volume a), F (frequency a d j) = ∑ k ∈ range (volume a), F k := by
  have h (x : ℕ) (hx : x ∈ range (volume a)) : frequency a x j ∈ range (volume a) :=
    mem_range.mpr (address_lt j (mem_range.mp hx))
  exact sum_nbij' (fun x => frequency a x j) (fun x => frequency a x j) h h
    (fun x _ => invert_address a x j) (fun x _ => invert_address a x j) (fun _ _ => rfl)

theorem charge_read (hw : w<volume a) (hc : ceiling a f ≤ c) (lam : Gains) :
    read a (base a f) w * charge a f c lam =
      ∑ i ∈ range (queries a), ∑ v ∈ range (volume a),
        kernel a (weight (slots a) (w ^^^ v)) • image a f c lam i w v := by
  rw [paired_read hw hc]
  refine sum_congr rfl fun i hi => ?_
  simp_rw [one_frequency (mem_range.mp hi) hc lam w]
  rw [sum_comm]
  refine sum_congr rfl fun v hv => ?_
  rw [←sum_smul,shift_sum a (i+1) (fun k => multiplier a k * phase a k (w ^^^ v)),
    inversion (xor_lt hw (mem_range.mp hv))]

end
end Pro8.Label

end

section


namespace Pro8.Label
open Finset Pro8.JointSelector Pro8.ListCode64 Pro8.Bare
noncomputable section
set_option maxHeartbeats 1400000

variable {a f c i d w v : ℕ}

theorem bridge_below (hi : i < queries a) (hd : d ≤ slots a) (f w v : ℕ) :
    Below (base a f) (bridge a f i w v d) := by
  induction d with
  | zero => exact below_one _
  | succ d ih =>
    exact (dir_below hi hd (digit_lt w d).le (digit_lt v d).le).mul (ih (by omega))

theorem K_even (h : d%2 ≠ 0) (f j : ℕ) : K f j ^ (d+1) = 1 := by
  rw [show d+1=2*(d/2+1) by omega,pow_mul,pow_two,K_square,one_pow]

theorem residual_image (hi : i<queries a) (hv : v<volume a)
    (hc : ceiling a f ≤ c) (lam : Gains) (w : ℕ) :
    block a f .free (freeCode a) i w v * read a (base a f) v * gain c lam i =
      residual a (weight (slots a) (w ^^^ v)) • image a f c lam i w v := by
  rw [block_free,image,arm_pair hi _ _ _ _ le_rfl]
  by_cases e : weight (slots a) (w ^^^ v)%2=0
  · rw [residual_even (weight_limit ..) e,zero_smul,zero_smul,zero_mul,zero_mul]
  have h := ((bridge_below hi (le_refl (slots a)) f w v).mono
    (b := base a f) (c := ceiling a f) (Nat.le_add_right ..)).mul (read_below a (base a f) hv)
  rw [K_even e,mul_one,smul_mul_assoc,smul_mul_assoc]
  exact congrArg (fun X : Op => residual a (weight (slots a) (w ^^^ v)) • X)
    (h.gain hc (lam i)).eq

theorem complement_read (hw : w<volume a) (hc : ceiling a f ≤ c) (lam : Gains) :
    read a (base a f) w * complement a f c lam =
      ∑ i ∈ range (queries a), ∑ v ∈ range (volume a),
        residual a (weight (slots a) (w ^^^ v)) • image a f c lam i w v := by
  rw [complement,select_read hw]
  exact sum_congr rfl fun i hi => sum_congr rfl fun v hv =>
    residual_image (mem_range.mp hi) (mem_range.mp hv) hc lam w

theorem diagonal (hi : i<queries a) (f c w : ℕ) (lam : Gains) :
    image a f c lam i w w = gain c lam i * (K f (2*f*i) * read a (base a f) w) := by
  have e : weight (slots a) (w ^^^ w) = 0 := by simp [weight,digit]
  rw [image,arm_pair hi _ _ _ _ le_rfl,bridge_self,e,zero_add,pow_one,one_mul]

theorem total_read (hw : w<volume a) (hc : ceiling a f ≤ c) (lam : Gains) :
    read a (base a f) w * (charge a f c lam + complement a f c lam) =
      read a (base a f) w * weighted (queries a) f (fun i t => lam i (t/2^c)) := by
  rw [mul_add,charge_read hw hc,complement_read hw hc,←sum_add_distrib,weighted,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  have e (v : ℕ) (hv : v ∈ range (volume a)) :
      kernel a (weight (slots a) (w ^^^ v)) + residual a (weight (slots a) (w ^^^ v)) =
        if w=v then 1 else 0 := by
    simp only [residual,weight_zero (xor_lt hw (mem_range.mp hv)),xor_zero,add_sub_cancel]
  rw [←sum_add_distrib,sum_eq_single_of_mem _ (mem_range.mpr hw)]
  · rw [←add_smul,e _ (mem_range.mpr hw),ite_eq_left rfl,one_smul,diagonal h,
      ←mul_assoc (read ..),(gain_stable hc (lam i) w hw).eq,mul_assoc (ChargedChart.diag _),
      ((below_K (private_fit h f)).stable a w hw).eq]
    rfl
  · intro v hv ne
    rw [←add_smul,e _ hv,ite_eq_right ne.symm,zero_smul]

theorem balance (hc : ceiling a f ≤ c) (lam : Gains) :
    charge a f c lam + complement a f c lam =
      weighted (queries a) f (fun i t => lam i (t/2^c)) :=
  read_ext a (base a f) fun _ hw => total_read hw hc lam

def masksAt (a : ℕ) : Gains := fun i x => Shear.chi a (x%2^a) (i+1)

def prefixGain (m : ℕ) : Gains := fun i _ => if i<m then 1 else 0

theorem masked_balance {k : ℕ} (hc : ceiling a f ≤ k-a) :
    charge a f (k-a) (masksAt a) + complement a f (k-a) (masksAt a) = masked a k f :=
  balance hc (masksAt a)

theorem plain_balance {m : ℕ} (hc : ceiling a f ≤ c) (hm : m≤queries a) :
    charge a f c (prefixGain m) + complement a f c (prefixGain m) = T m f := by
  rw [balance hc,weighted,T]
  have z : ChargedChart.diag (fun _ => 0) = 0 := by
    apply LinearMap.ext
    intro x
    funext t
    exact zero_mul _
  rw [←sum_subset (range_mono hm) (f := fun i => ChargedChart.diag
    (fun t => prefixGain m i (t/2^c)) * K f (2*f*i))]
  · refine sum_congr rfl fun i hi => ?_
    simp only [prefixGain,ite_eq_left (mem_range.mp hi),ChargedChart.diag_one,one_mul]
  · intro i _ hi
    simp only [prefixGain,ite_eq_right (mt mem_range.mpr hi),z,zero_mul]

end
end Pro8.Label

end

section


namespace Pro8.Label
open Finset Pro8.ListCode64 Pro8.CodedWalsh
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 1800000
universe u
variable {mode : Bool} {ι : Type u} {b : Bench mode ι} {A n d j x y : ι → ℕ}

theorem radial_paid (hn : b.PolyWord n) (hd : b.PolyWord d) :
    b.Computes sc (fun i => radial (n i) (d i)) := by
  let E := PolyReads.scan b n
  have ix := scanIndex hn
  have den := (PolyCan.one.add PolyCan.one).mul ((scalarWord ix).add PolyCan.one)
  have ne : ∀ e : During n, (2:ℂ)*((e.j:ℂ)+1) ≠ 0 := fun e =>
    mul_ne_zero (by norm_num) (by exact_mod_cast Nat.succ_ne_zero e.j)
  have cell := PolyCan.one.sub ((scalarWord (draw E hd)).mul
    (den.inv (by simpa only [one_add_one_eq_two] using ne)))
  exact Bare.prodScalar hn hn.small
    (fun i t => 1-(d i:ℂ)/(2*((t:ℂ)+1)))
    (cell.congr fun _ => by norm_num only; rw [div_eq_mul_inv])

theorem phase_paid (h : Params b A) (hx : b.PolyWord x) (hy : b.PolyWord y) :
    b.Computes sc (fun i => phase (A i) (x i) (y i)) := by
  let E := PolyReads.scan b (fun i => slots (A i))
  have q := h.lift E
  have ix := scanIndex h.length
  have pow := power_digit q ix (fun e => e.hj)
  have cell := character_paid (digit_paid pow (draw E hx)) (digit_paid pow (draw E hy))
  exact (Bare.prodScalar h.length h.length.small
    (fun i t => character (digit (x i) t) (digit (y i) t)) cell).congr
    fun _ => characters ..

theorem weight_paid (h : Params b A) (hx : b.PolyWord x) :
    b.PolyWord (fun i => weight (slots (A i)) (x i)) := by
  refine (h.length.sub (h.agreement hx (.wc 0))).congr fun i => ?_
  have e := match_count (slots (A i)) (x i) 0
  rw [Nat.xor_zero] at e
  omega

theorem interpolation_paid (h : Params b A) (hj : b.PolyWord j) :
    b.Computes sc (fun i => interpolation (A i) (j i)) := by
  let len i := slots (A i)+1
  let E := PolyReads.scan b len
  have q := h.lift E
  have hn := h.length.add (.wc 1)
  have ix := scanIndex hn
  have rad := radial_paid ((WordIn.wc 3).mul q.param) ix
  have delta := ix.dry.branch PolyCan.one PolyCan.zero
  have rest := delta.sub rad
  have lag := ((strip_paid ix (draw E hn)).look (draw E hj).dry).congr
    fun _ => strip_look ..
  exact sum_cells hn (fun i t => residual (A i) t * lagrange t (slots (A i)+1) (j i))
    (rest.mul lag)

theorem shifted_multiplier_paid (h : Params b A) (hx : b.PolyWord x)
    (hy : b.PolyWord y) :
    b.Computes sc (fun i => multiplier (A i) (x i ^^^ y i)) := by
  let E := PolyReads.scan b (fun i => volume (A i))
  have q := h.lift E
  have ix := scanIndex h.width
  have px := phase_paid q (draw E hx) ix
  have py := phase_paid q (draw E hy) ix
  have rad := radial_paid ((WordIn.wc 3).mul q.param) (weight_paid q ix)
  have s := sum_cells h.width
    (fun i t => phase (A i) (x i) t * phase (A i) (y i) t *
      radial (3*A i) (weight (slots (A i)) t)) ((px.mul py).mul rad)
  have inv := (scalarWord h.width).inv fun i =>
    Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide) : 0<volume (A i)).ne'
  refine (s.mul inv).congr fun i => ?_
  rw [multiplier,mass,div_eq_mul_inv]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [phase_swap _ (x i ^^^ y i),phase_add,phase_swap _ t (x i),phase_swap _ t (y i)]

abbrev menuTy := p (a sc) (a (p sc sc))
def menu (a : ℕ) : menuTy.T :=
  (Tape.tab (slots a+1) (interpolation a), Tape.tab (volume a) fun d =>
    (multiplier a (frequency a d (wanted a d false)),
      multiplier a (frequency a d (wanted a d true))))

theorem menu_all (h : Params b A) :
    b.Computes menuTy (fun i => menu (A i)) := by
  have coeff : b.Computes (a sc)
      (fun i => Tape.tab (slots (A i)+1) (interpolation (A i))) := by
    let E := PolyReads.scan b (fun i => slots (A i)+1)
    exact tab (t := sc) (h.length.add (.wc 1)) (fun i => interpolation (A i))
      (interpolation_paid (h.lift E) (scanIndex (h.length.add (.wc 1))))
  let C := b.extend (a w) (fun i => code (A i))
  have R : C.PolyReads b id := ⟨PolyCan.first,Small.self _⟩
  have q := h.lift R
  have saved : C.Computes (a w) (fun i => code (A i)) := PolyCan.second
  let len i := volume (A i)
  let E := PolyReads.scan C len
  have q' := q.lift E
  have ix := scanIndex q.width
  have ids := q'.candidates (pull E saved) ix
  have hi : (C.scan len).PolyWord (fun e => high (A e.i) e.j) :=
    ⟨ids.fst,q'.count.small.mono fun _ => high_le ..⟩
  have lo : (C.scan len).PolyWord (fun e => low (A e.i) e.j) :=
    ⟨ids.snd,hi.small.mono fun _ => (low_le ..).trans (Nat.sub_le ..)⟩
  have left := shifted_multiplier_paid q' ix (row_paid q' (pull E saved) hi)
  have right := shifted_multiplier_paid q' ix (row_paid q' (pull E saved) lo)
  have result := tab (t := p sc sc) q.width
    (fun i d => (multiplier (A i) (frequency (A i) d (wanted (A i) d false)),
      multiplier (A i) (frequency (A i) d (wanted (A i) d true)))) (left.pair right)
  exact coeff.pair ((PolyCan.id.pair h.generate).pipe result)

theorem menu_paid (mode : Bool) : PolyCan mode volume volume w menuTy id menu := by
  let b : Bench mode ℕ := ⟨volume,w,id⟩
  have q : Params b id :=
    ⟨⟨PolyCan.id,(Small.self volume).mono param_bound⟩,Small.self volume⟩
  exact menu_all q

theorem menu_interpolation (hm : b.Moves (fun _ => 0) menuTy (fun i => menu (A i)))
    (hj : b.FreeWord j) (bound : ∀ i, j i ≤ slots (A i)) :
    b.Moves (fun _ => 0) sc (fun i => interpolation (A i) (j i)) :=
  Can.pick (t := sc) (n := fun i => slots (A i)+1)
    (fun i => interpolation (A i)) hm.fst hj.toMoves (fun i => by have := bound i; omega)

theorem menu_multiplier (hm : b.Moves (fun _ => 0) menuTy (fun i => menu (A i)))
    (hd : b.FreeWord d) (bound : ∀ i, d i < volume (A i)) (q : Bool) :
    b.Moves (fun _ => 0) sc
      (fun i => multiplier (A i) (frequency (A i) (d i) (wanted (A i) (d i) q))) := by
  have cell := Can.pick (t := p sc sc) (n := fun i => volume (A i))
    (fun i d => (multiplier (A i) (frequency (A i) d (wanted (A i) d false)),
      multiplier (A i) (frequency (A i) d (wanted (A i) d true)))) hm.snd hd.toMoves bound
  cases q
  · exact cell.fst
  · exact cell.snd

end
end Pro8.Label

end

section


namespace Pro8.Label
open Finset Pro8.ListCode64 Pro8.CodedWalsh
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 1200000
universe u
variable {mode : Bool} {ι : Type u} {b : Bench mode ι} {A n j x y : ι → ℕ}

theorem character_loop (hn : b.PolyWord n) (room : Small b.size (fun i => 2^n i))
    (hx : b.PolyWord x) (hy : b.PolyWord y) :
    b.Computes sc (fun i => Shear.chi (n i) (x i) (y i)) := by
  let E := PolyReads.scan b n
  have ix := scanIndex hn
  have bits := ix.twoPow ix.small ((room.reindex During.i).mono fun e =>
    Nat.pow_le_pow_right (by decide) e.hj.le)
  have xbit := ((draw E hx).div bits).residue (.wc 2)
  have ybit := ((draw E hy).div bits).residue (.wc 2)
  have cell := (xbit.mul ybit).dry.branch PolyCan.one PolyCan.one.neg
  refine Bare.prodScalar hn hn.small
    (fun i r => if (x i).testBit r && (y i).testBit r then -1 else 1) ?_
  refine cell.congr fun e => ?_
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq]
  have a : x e.i / 2^e.j % 2 = 0 ∨ x e.i / 2^e.j % 2 = 1 := by omega
  have c : y e.i / 2^e.j % 2 = 0 ∨ y e.i / 2^e.j % 2 = 1 := by omega
  rcases a with a|a <;> rcases c with c|c <;> simp [a,c]

abbrev masksTy := a (a sc)
def masksTable (a : ℕ) : masksTy.T :=
  Tape.tab (queries a) fun i => Tape.tab (2^a) (masksAt a i)

theorem masks_all (h : Params b A) :
    b.Computes masksTy (fun i => masksTable (A i)) := by
  have room : Small b.size (fun i => 2^A i) := h.room.mono fun i => by
    rw [volume_binary]
    exact Nat.pow_le_pow_right (by decide) (by unfold slots; omega)
  have width := h.param.twoPow h.param.small room
  let E := PolyReads.scan b (fun i => queries (A i))
  have q := h.lift E
  have j := scanIndex h.count
  let F := PolyReads.scan (b.scan (fun i => queries (A i))) (fun e => 2^A e.i)
  have x := scanIndex (draw E width)
  have ap := draw (F.next E) h.param
  have w := draw (F.next E) width
  have sign := character_loop ap w.small (x.residue w) ((draw F j).add (.wc 1))
  have row := tab (t := sc) (draw E width)
    (fun e x => masksAt (A e.i) e.j x) sign
  exact tab (t := a sc) h.count (fun i j => Tape.tab (2^A i) (masksAt (A i) j)) row

theorem masks_paid (mode : Bool) : PolyCan mode volume volume w masksTy id masksTable := by
  let b : Bench mode ℕ := ⟨volume,w,id⟩
  have q : Params b id :=
    ⟨⟨PolyCan.id,(Small.self volume).mono param_bound⟩,Small.self volume⟩
  exact masks_all q

theorem masks_read (hm : b.Moves (fun _ => 0) masksTy (fun i => masksTable (A i)))
    (hj : b.FreeWord j) (hx : b.FreeWord x)
    (bj : ∀ i, j i < queries (A i)) (bx : ∀ i, x i < 2^A i) :
    b.Moves (fun _ => 0) sc (fun i => masksAt (A i) (j i) (x i)) := by
  have row := Can.pick (t := a sc) (n := fun i => queries (A i))
    (fun i j => Tape.tab (2^A i) (masksAt (A i) j)) hm hj.toMoves bj
  exact Can.pick (t := sc) (n := fun i => 2^A i) (fun i => masksAt (A i) (j i))
    row hx.toMoves bx

end
end Pro8.Label

end

section


namespace Pro8.Label
open Finset Pro8.JointSelector Pro8.ListCode64 Pro8.Bare Pro8.Shear
noncomputable section
set_option maxHeartbeats 1000000

structure Motion (b n : ℕ) where
  step : ℕ → ℕ → ℕ
  high : ∀ i, i<n → ∀ x, step i x / 2^b = x / 2^b
  slide : ∀ i, i<n → ∀ c, b≤c → ∀ v x, step i (update c v x) = update c v (step i x)
  twice : ∀ i, i<n → ∀ x, step i (step i x) = x
  swap : ∀ i, i<n → ∀ j, j<n → ∀ x, step i (step j x) = step j (step i x)

variable {b n f l h j c k : ℕ} {p : ℕ → ℕ}

theorem div_extend {x y b c : ℕ} (h : x/2^b=y/2^b) (e : b≤c) : x/2^c=y/2^c := by
  have r := congrArg (fun u => u/2^(c-b)) h
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,←pow_add,Nat.add_sub_of_le e] at r
  exact r

namespace Motion
variable (g : Motion b n)

def idle (b n : ℕ) : Motion b n where
  step _ t := t
  high _ _ _ := rfl
  slide _ _ _ _ _ _ := rfl
  twice _ _ _ := rfl
  swap _ _ _ _ _ := rfl

theorem upper (hi : j<n) (e : b≤c) (x : ℕ) :
    g.step j x/2^c = x/2^c := div_extend (g.high j hi x) e


theorem below (hi : j<n) : Below b (pull (g.step j)) :=
  below_move (fun _ h => g.upper hi h) (g.slide j hi)

theorem unit (hi : j<n) : pull (g.step j) * pull (g.step j) = 1 := by
  apply LinearMap.ext
  intro x
  funext t
  exact congrArg x (g.twice j hi t)

theorem commute {i : ℕ} (hi : i<n) (hj : j<n) : Commute (pull (g.step i)) (pull (g.step j)) := by
  unfold Commute SemiconjBy
  apply LinearMap.ext
  intro x
  funext t
  exact congrArg x (g.swap j hj i hi t)

theorem stay {c : ℕ} (hc : j+2*f≤c) (t : ℕ) :
    field f c (translate f j l h t) = field f c t := by
  rw [translate,change_other (field_lt ..) (Or.inl (by omega : j+f+f≤c)),
    change_other (field_lt ..) (Or.inl (by omega : j+f≤c))]

def active (left : ∀ i, i<n → p i+2*f≤l) (right : ∀ i, i<n → p i+2*f≤h)
    (ul : l+f≤b) (uh : h+f≤b) : Motion b n where
  step i := translate f (p i) l h
  high i hi t := by
    have := left i hi
    rw [translate,change_high (field_lt ..) (by omega : p i+f+f≤b),
      change_high (field_lt ..) (by omega : p i+f≤b)]
  slide i _ c hc v t := by
    rw [translate,low_field _ (ul.trans hc),low_field _ (uh.trans hc),translate,
      change_commute (p i) c,change_commute (p i+f) c]
  twice i hi t := by
    have L := left i hi
    have H := right i hi
    rw [translate,stay (l:=l) (h:=h) L,stay (l:=l) (h:=h) H,translate,change_commute (p i) (p i+f),
      change_twice,change_twice]
  swap i hi j hj t := by
    have L := left i hi
    have H := right i hi
    have L' := left j hj
    have H' := right j hj
    rw [translate,stay (l:=l) (h:=h) L',stay (l:=l) (h:=h) H',translate,translate,stay (l:=l) (h:=h) L,stay (l:=l) (h:=h) H]
    simp only [translate,update,Nat.xor_assoc]
    ac_rfl

end Motion
end
end Pro8.Label

end

section


namespace Pro8.Label.Motion
open Finset Pro8.JointSelector Pro8.Bare
open Pro8.JordanWigner (generator square skew separate)
noncomputable section
set_option maxHeartbeats 1100000

variable {b n i j : ℕ}

theorem skew_product {G H : ℕ → Op}
    (hg : Orbit.Laws n G) (hs : ∀ i, i<n → H i * H i = 1)
    (hc : ∀ i j, i<n → j<n → Commute (G i) (H j))
    (hp : ∀ i j, i<n → j<n → i≠j → Commute (H i) (H j)) :
    Orbit.Laws n (fun i => G i * H i) where
  unit i hi := by rw [exchange _ _ (hc i i hi hi).symm,hg.unit _ hi,hs _ hi,one_mul]
  skew i j hi hj h := by
    rw [exchange _ _ (hc j i hj hi).symm,exchange _ _ (hc i j hi hj).symm,
      hg.skew _ _ hi hj h,(hp i j hi hj h).eq]
    exact neg_mul (G j * G i) (H j * H i)

theorem signed_law (b n : ℕ) : Orbit.Laws n (generator b) :=
  ⟨fun _ _ => square ..,fun _ _ _ _ h => skew _ _ _ h⟩

def slabTag (b n : ℕ) (dual : Bool) (i : ℕ) : Op :=
  if dual then generator b i * generator (b+n) i else generator b i

def aux (b n : ℕ) := b+n+n

def lifted (b n : ℕ) (dual : Bool) (i : ℕ) : Op :=
  if dual then generator (aux b n) i * slabTag b n dual i else slabTag b n dual i

theorem tag_unit (hi : i<n) (b : ℕ) (dual : Bool) : slabTag b n dual i * slabTag b n dual i = 1 := by
  cases dual
  · exact square ..
  change (generator b i * generator (b+n) i) * (generator b i * generator (b+n) i) = _
  rw [exchange _ _ (separate i (Nat.add_lt_add_left hi b)).symm,square,square,one_mul]

theorem twin_commute (hi : i<n) (hj : j<n) (e : i≠j) (b : ℕ) :
    Commute (slabTag b n true i) (slabTag b n true j) := by
  unfold Commute SemiconjBy
  simp only [slabTag,ite_true]
  rw [exchange _ _ (separate i (Nat.add_lt_add_left hj b)).symm,
    exchange _ _ (separate j (Nat.add_lt_add_left hi b)).symm,skew b i j e,
    skew (b+n) i j e]
  exact neg_mul_neg (generator b j * generator b i) (generator (b+n) j * generator (b+n) i)

theorem independent (hi : i<n) (b j : ℕ) (dual : Bool) :
    Commute (slabTag b n dual i) (generator (aux b n) j) := by
  have x := separate (i := i) (a := b) (b := aux b n) j (by unfold aux; omega)
  cases dual
  · exact x
  · exact x.mul_left (separate j (Nat.add_lt_add_left hi _))

theorem lifted_law (b n : ℕ) (dual : Bool) : Orbit.Laws n (lifted b n dual) := by
  cases dual
  · exact signed_law b n
  · exact skew_product (signed_law (aux b n) n) (H := slabTag b n true)
      (fun _ hi => tag_unit hi b true) (fun _ _ _ hj => (independent hj b _ true).symm)
      (fun _ _ hi hj h => twin_commute hi hj h b)

variable (g : Motion b n)

def element (dual : Bool) (i : ℕ) := slabTag b n dual i * pull (g.step i)
def generatorAt (dual : Bool) (i : ℕ) := lifted b n dual i * pull (g.step i)

theorem base_commute (hj : j<n) (i : ℕ) (dual : Bool) :
    Commute (slabTag b n dual i) (pull (g.step j)) := by
  have x := ((g.below hj).tag le_rfl i).symm
  cases dual
  · exact x
  · exact x.mul_left ((g.below hj).tag (Nat.le_add_right ..) _).symm

theorem lift_commute (hj : j<n) (i : ℕ) (dual : Bool) :
    Commute (lifted b n dual i) (pull (g.step j)) := by
  cases dual
  · exact g.base_commute hj i false
  · exact ((g.below hj).tag (by unfold aux; omega : b≤aux b n) i).symm.mul_left
      (g.base_commute hj i true)

theorem laws (dual : Bool) : Orbit.Laws n (g.generatorAt dual) :=
  skew_product (lifted_law b n dual) (H := fun j => pull (g.step j))
    (fun _ hi => g.unit hi) (fun i _ _ hj => g.lift_commute hj i dual)
    (fun _ _ hi hj _ => g.commute hi hj)

theorem fresh (hi : i<n) (j : ℕ) :
    Commute (g.element true i) (generator (aux b n) j) :=
  (independent hi b j true).mul_left ((g.below hi).tag (by unfold aux; omega) j)

theorem generator_eq (dual : Bool) (i : ℕ) :
    g.generatorAt dual i = if dual then generator (aux b n) i * g.element dual i else g.element dual i := by
  cases dual <;> simp [generatorAt,lifted,element,mul_assoc]

end
end Pro8.Label.Motion

end

section


namespace Pro8.Label.Motion
open Finset Pro8.JointSelector Pro8.WeightedAdjacency Pro8.Orbit
open Pro8.JordanWigner (generator)
noncomputable section
set_option maxHeartbeats 1200000

def hit (b j : ℕ) (x : Move) : Move :=
  (WeightedAdjacency.flip x.1 (b+j), x.2 * signed (x.1/2^b) j)

def strike (b n : ℕ) (dual : Bool) (j t : ℕ) : Move :=
  if dual then hit (b+n) j (hit b j (hit (aux b n) j (t,1))) else hit b j (t,1)

variable {b n c j k t : ℕ} {x : Move}


theorem hit_high (fit : b+j<c) (x : Move) : (hit b j x).1/2^c = x.1/2^c := by
  rw [hit,WeightedAdjacency.flip,Nat.xor_div_two_pow,
    Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) fit),Nat.xor_zero]

theorem hit_col (hj : j<n) (b : ℕ) (x : Move) :
    Slab.col b n (hit b j x).1 = WeightedAdjacency.flip (Slab.col b n x.1) j := by
  change (WeightedAdjacency.flip x.1 (b+j)/2^b)%2^n = _
  rw [JordanWigner.shift,WeightedAdjacency.flip,Nat.xor_mod_two_pow,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hj)]
  rfl

theorem hit_low (h : b+n≤c) (j : ℕ) (x : Move) : Slab.col b n (hit c j x).1 = Slab.col b n x.1 := by
  change Shear.field n b (x.1 ^^^ 2^(c+j)) = _
  rw [pow_add,Nat.mul_comm]
  exact low_field n h (2^j) x.1

theorem strike_high (fit : aux b n+n ≤ c) (hj : j<n) (dual : Bool) (t : ℕ) :
    (strike b n dual j t).1/2^c=t/2^c := by
  have h : b+n+j<c := by unfold aux at fit; omega
  cases dual
  · exact hit_high (by omega : b+j<c) (t,1)
  · rw [strike,ite_eq_left rfl,hit_high h,hit_high (by omega : b+j<c),
      hit_high (by omega : aux b n+j<c)]

theorem strike_col (hj : j<n) (b : ℕ) (dual : Bool) (t : ℕ) :
    Slab.col b n (strike b n dual j t).1 = WeightedAdjacency.flip (Slab.col b n t) j := by
  cases dual
  · exact hit_col hj b (t,1)
  · rw [strike,ite_eq_left rfl,hit_low le_rfl,hit_col hj,hit_low (show b+n≤aux b n from Nat.le_add_right ..)]

variable (g : Motion b n)

def move (dual : Bool) (j t : ℕ) : Move :=
  let m := strike b n dual j t
  (g.step j m.1,m.2)

theorem move_apply (dual : Bool) (j : ℕ) (f : JointSelector.Line) (t : ℕ) :
    g.generatorAt dual j f t = (g.move dual j t).2 * f (g.move dual j t).1 := by
  cases dual <;> simp only [generatorAt,lifted,slabTag,Module.End.mul_apply,JordanWigner.apply,
    move,strike,hit,Bool.false_eq_true,ite_false,ite_true,one_mul,mul_assoc] <;> rfl

theorem move_high (fit : aux b n+n≤c) (hj : j<n) (dual : Bool) (t : ℕ) :
    (g.move dual j t).1/2^c = t/2^c := by
  have h : b≤c := by unfold aux at fit; omega
  exact (g.upper hj h _).trans (strike_high fit hj dual t)

def frame (fit : aux b n+n≤k) (dual : Bool) : Frame b n k where
  g := g.generatorAt dual
  step := g.move dual
  fit := by unfold aux at fit; omega
  laws := g.laws dual
  apply j _ f t _ := g.move_apply dual j f t
  bound j hj t ht := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp
    ((g.move_high fit hj dual t).trans (Nat.div_eq_of_lt ht))
  pivot j hj t _ := by
    change g.step j (strike b n dual j t).1 / 2^b % 2^n = _
    rw [g.high j hj]
    exact strike_col hj b dual t

theorem frozen (fit : aux b n+n≤k) (e : aux b n+n≤c) (dual : Bool) (z : Gains) :
    (g.frame fit dual).Frozen (fun i t => z i (t/2^c)) := by
  intro i hi j _ t _
  exact congrArg (z j) (g.move_high e hi dual t)

end
end Pro8.Label.Motion

end

section


namespace Pro8.Label.Motion
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.Orbit Pro8.Bare
noncomputable section
set_option maxHeartbeats 1500000
universe u

variable {ι : Type u} {mode : Bool} {b : Bench mode ι}
  {K F M N L H J U : ι → ℕ} {X : ι → Move}

def HasMove (b : Bench mode ι) (x : ι → Move) :=
  b.FreeWord (fun i => (x i).1) ∧ b.Moves (fun _ => 0) sc (fun i => (x i).2)

theorem hit_paid (r : SpinBlock.Ready b K) (hx : HasMove b X) (hm : b.FreeWord M)
    (hj : b.FreeWord J) (h : ∀ i, M i+J i<K i) :
    HasMove b (fun i => hit (M i) (J i) (X i)) :=
  ⟨r.flip hx.1 (hm.add hj) (fun i => (h i).le),
   hx.2.mul (r.phase (hx.1.div (r.power hm (fun i => by have := h i; omega)))
     hj (fun i => by have := h i; omega))⟩

theorem strike_paid (r : SpinBlock.Ready b K) (hu : b.FreeWord U) (hm : b.FreeWord M)
    (hn : b.FreeWord N) (hj : b.FreeWord J) (fit : ∀ i, aux (M i) (N i)+N i≤K i)
    (lt : ∀ i, J i<N i) (dual : Bool) :
    HasMove b (fun i => strike (M i) (N i) dual (J i) (U i)) := by
  have x : HasMove b (fun i => (U i,1)) := ⟨hu,Can.one⟩
  have e (i : ι) : M i+J i<K i ∧ M i+N i+J i<K i ∧ aux (M i) (N i)+J i<K i := by
    have := fit i
    have := lt i
    unfold aux at *
    omega
  cases dual
  · exact hit_paid r x hm hj (fun i => (e i).1)
  · have f := hit_paid r x ((hm.add hn).add hn) hj (fun i => (e i).2.2)
    exact hit_paid r (hit_paid r f hm hj (fun i => (e i).1)) (hm.add hn) hj (fun i => (e i).2.1)

def probe (b : Bench mode ι) (N K : ι → ℕ) : Bench mode (Query N K) :=
  ⟨fun t => b.size t.1.1, p b.tray (p w w),fun t => (b.env t.1.1,t.1.2)⟩

theorem probe_reads (b : Bench mode ι) (N K : ι → ℕ) :
    (probe b N K).FreeReads b (fun t => t.1.1) := ⟨Can.first,Small.self _⟩

theorem probe_index (hn : b.FreeWord N) (K : ι → ℕ) :
    (probe b N K).FreeWord (fun t => t.1.2.1) :=
  ⟨Can.second.fst.toPoly _,(hn.small.reindex (fun t : Query N K => t.1.1)).mono fun t => t.2.1.le⟩

theorem probe_input (N : ι → ℕ) (hw : Small b.size fun i => 2^K i) :
    (probe b N K).FreeWord (fun t => t.1.2.2) :=
  ⟨Can.second.snd.toPoly _,(hw.reindex (fun t : Query N K => t.1.1)).mono fun t => t.2.2.le⟩

theorem move_paid {g : ∀ i, Motion (M i) (N i)}
    (r : SpinBlock.Ready b K) (hm : b.FreeWord M) (hn : b.FreeWord N)
    (fit : ∀ i, aux (M i) (N i)+N i≤K i)
    (step : Lookup b N K w (fun i => (g i).step)) (dual : Bool) :
    Lookup b N K moveTy (fun i => (g i).move dual) := by
  let E := probe_reads b N K
  have hp := strike_paid (r.transfer E) (probe_input N r.hw) (hm.transfer E) (hn.transfer E)
    (probe_index hn K) (fun t => fit t.1.1) (fun t => t.2.1) dual
  have inside (t : Query N K) : (strike (M t.1.1) (N t.1.1) dual t.1.2.1 t.1.2.2).1 < 2^K t.1.1 :=
    (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp
      ((strike_high (fit _) t.2.1 dual _).trans (Nat.div_eq_of_lt t.2.2))
  exact (step.get E (probe_index hn K) hp.1 (fun t => t.2.1) inside).pair hp.2

theorem idle_paid (b : Bench mode ι) (M N K : ι → ℕ) :
    Lookup b N K w (fun i => (idle (M i) (N i)).step) := Can.second.snd

theorem active_paid {P : ι → ℕ → ℕ} (r : Shear.Ready b K F)
    (hl : b.FreeWord L) (hh : b.FreeWord H)
    (hp : (probe b N K).FreeWord (fun t => P t.1.1 t.1.2.1))
    (left : ∀ i j, j<N i → P i j+2*F i≤L i)
    (right : ∀ i j, j<N i → P i j+2*F i≤H i)
    (ul : ∀ i, L i+F i≤M i) (uh : ∀ i, H i+F i≤M i) (fit : ∀ i, M i≤K i) :
    Lookup b N K w (fun i => (active (left i) (right i) (ul i) (uh i)).step) := by
  let E := probe_reads b N K
  have x := probe_input N r.hw
  have z := r.link E
  have l := readField z (hl.transfer E) (fun t => (Nat.le_add_right ..).trans
    ((ul _).trans (fit _))) x
  have h := readField z (hh.transfer E) (fun t => (Nat.le_add_right ..).trans
    ((uh _).trans (fit _))) x
  have pos (t : Query N K) : P t.1.1 t.1.2.1+2*F t.1.1≤K t.1.1 :=
    (left _ _ t.2.1).trans ((Nat.le_add_right ..).trans ((ul _).trans (fit _)))
  have y := updateField z hp (fun t => by have := pos t; omega) h (fun _ => Shear.field_lt ..) x
  exact (updateField z (hp.add z.f) (fun t => by have := pos t; omega) l
    (fun _ => Shear.field_lt ..) y).toMoves

end
end Pro8.Label.Motion

end

section


namespace Pro8.Label.Motion
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector Pro8.Orbit
open Pro8.MixedLifts (Executes)
noncomputable section
set_option maxHeartbeats 1500000
universe u

variable {m n k c' : ℕ} (g : Motion m n)

def total (dual : Bool) (c : ℕ) (z : Gains) :=
  ∑ i ∈ range n, gain c z i * g.element dual i


theorem strip (fit : aux m n+n ≤ k) (e : aux m n+n ≤ c') (z : Gains) :
    let A := Slab.slab (aux m n) (Equiv.refl (Fin n))
    let B := (g.frame fit true).action (fun i t => z i (t/2^c'))
    A * B + B * A = g.total true c' z + g.total true c' z := by
  let S (i : Fin n) := JordanWigner.generator (aux m n) i.val
  let X (i : Fin n) := gain c' z i.val * g.element true i.val
  have h (i j : Fin n) : Commute (S i) (X j) :=
    (tag_gain (show aux m n+i.val<c' from (Nat.add_lt_add_left i.isLt _).trans_le e) _).mul_right
      (g.fresh j.isLt _).symm
  have p := MixedLifts.strip (MixedLifts.concrete (Equiv.refl (Fin n)) (aux m n)) id X h
  have eq : (g.frame fit true).action (fun i t => z i (t/2^c')) =
      ∑ i, MixedLifts.marked true S id X i := by
    change ∑ i ∈ range n, gain c' z i * g.generatorAt true i = _
    rw [←Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ => ?_
    have t : Commute (S i) (gain c' z i.val) :=
      tag_gain ((Nat.add_lt_add_left i.isLt _).trans_le e) _
    rw [generator_eq,ite_eq_left rfl,←mul_assoc,←t.eq,mul_assoc]
    rfl
  dsimp only
  rw [eq,total,←Fin.sum_univ_eq_sum_range]
  exact p

variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.T} {K M N C fee : ι → ℕ}
  {G : ∀ i, Motion (M i) (N i)} {Z : ι → Gains}

local notation "B0" => antimix mode bank head
local notation "Run" => Executes mode cl bank (fun i => 2^K i) (hdr := hdr) head

theorem paid (kit : SpinBlock.Ready B0 K) (hm : (B0).FreeWord M) (hn : (B0).FreeWord N)
    (fit : ∀ i, aux (M i) (N i)+N i ≤ C i) (cap : ∀ i, C i≤K i)
    (step : Lookup B0 N K w (fun i => (G i).step))
    (weights : Lookup B0 N K sc (fun i j t => Z i j (t/2^C i)))
    (signed : CliffordCNOT.Signed mode cl bank N (fun i _ => fee i)) (dual : Bool) :
    Run (fun i => (G i).total dual (C i) (Z i))
      (fun i => (if dual then 39 else 15)*2^K i)
      (fun i => (if dual then 10 else 4)*(Slab.rows (K i) (N i)*fee i)) := by
  have room (i : ι) := (fit i).trans (cap i)
  have orbit := Orbit.execute (F := fun i => (G i).frame (room i) dual) (head := head)
    kit.hw hm hn (move_paid kit hm hn room step dual) weights
    (fun i => (G i).frozen (room i) (fit i) dual (Z i)) signed
  cases dual
  · exact orbit.mono (fun _ => le_rfl) (fun _ => le_of_eq (mul_assoc ..))
  · have fresh := Slab.signed (head := head) (a := fun i => aux (M i) (N i))
      (fun i => Equiv.refl (Fin (N i))) room kit.hw ((hm.add hn).add hn) hn signed
    exact (MixedLifts.paired kit.hw fresh orbit
      (fun i => (G i).strip (room i) (fit i) (Z i))).mono
        (fun i => le_of_eq (by dsimp; ring)) (fun i => le_of_eq (by dsimp; ring))

end
end Pro8.Label.Motion

end

section


namespace Pro8.Label
open Finset Pro8.JointSelector Pro8.Bare Pro8.Shear
open Pro8.ChargedChart (diag)
noncomputable section
set_option maxHeartbeats 1500000

variable {m n f l h : ℕ} {p : ℕ → ℕ}

theorem below_H (fit : l+f≤m) : Below m (Slab.H f l) := by
  intro c hc z u
  unfold Commute SemiconjBy
  apply LinearMap.ext
  intro x
  funext t
  rw [Module.End.mul_apply,Slab.H_delta,Module.End.mul_apply]
  change (∑ v ∈ range (2^f), chi f (field f l t) (field f l t ^^^ v) *
    (z (update l v t/2^c) * x (update c (u (update l v t/2^c)) (update l v t)))) =
    z (t/2^c) * Slab.H f l x (update c (u (t/2^c)) t)
  rw [Slab.H_delta,mul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [low_field f (fit.trans hc),change_high (mem_range.mp hv) (fit.trans hc),
    change_commute,mul_left_comm]

theorem below_cnot (left : l+f≤m) (right : h+f≤m) : Below m (pull (cnot f h l)) := by
  refine below_move ?_ ?_
  · intro c hc t
    exact change_high (field_lt ..) (right.trans hc) t
  · intro c hc v t
    rw [cnot,low_field f (left.trans hc),cnot,change_commute]

theorem Below.slab {A : Op} (low : Below m A) (n i : ℕ) (dual : Bool) :
    Commute A (Motion.slabTag m n dual i) := by
  cases dual
  · exact low.tag le_rfl i
  · exact (low.tag le_rfl i).mul_right (low.tag (Nat.le_add_right ..) _)

def poles (m n : ℕ) (dual : Bool) (z : Line) (D : ℕ → Op) :=
  ∑ i ∈ range n, z i • (Motion.slabTag m n dual i * D i)

def sandwich (f l h : ℕ) (A : Op) :=
  pull (cnot f h l) * box f l A * pull (cnot f h l)

theorem sandwich_sum (f l h n : ℕ) (A : ℕ → Op) :
    sandwich f l h (∑ i ∈ range n, A i) = ∑ i ∈ range n, sandwich f l h (A i) := by
  simp only [sandwich,box,mul_sum,sum_mul,smul_sum]

theorem sandwich_tag (left : l+f≤m) (right : h+f≤m) (n i : ℕ) (dual : Bool)
    (z : ℂ) (A : Op) :
    sandwich f l h (z • (Motion.slabTag m n dual i * A)) =
      z • (Motion.slabTag m n dual i * sandwich f l h A) := by
  let G := Motion.slabTag m n dual i
  have H := (below_H left).slab n i dual
  have P := (below_cnot left right).slab n i dual
  have e : box f l (G*A) = G * box f l A := by
    rw [box,box,mul_smul_comm,←mul_assoc,H.eq,mul_assoc,mul_assoc,mul_assoc (Slab.H f l)]
  have s : box f l (z • (G*A)) = z • box f l (G*A) := by
    rw [box,box,mul_smul_comm,smul_mul_assoc,smul_comm]
  rw [sandwich,sandwich,s,e,mul_smul_comm,smul_mul_assoc,←mul_assoc,P.eq]
  simp only [mul_assoc]

theorem gain_const (z : ℂ) (A : Op) : diag (fun _ => z) * A = z • A := by
  apply LinearMap.ext
  intro x
  rfl

theorem total_const (g : Motion m n) (dual : Bool) (c : ℕ) (z : Line) :
    g.total dual c (fun i _ => z i) = poles m n dual z (fun i => pull (g.step i)) := by
  unfold Motion.total poles
  exact sum_congr rfl fun i _ => gain_const _ _

theorem idle_const (dual : Bool) (m n c : ℕ) (z : Line) :
    (Motion.idle m n).total dual c (fun i _ => z i) = poles m n dual z (fun _ => 1) := by
  rw [total_const]
  rfl

end
end Pro8.Label

end

section


namespace Pro8.Label
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector Pro8.Orbit Pro8.Bare
open Pro8.MixedLifts (Executes)
noncomputable section
set_option maxHeartbeats 1500000
universe u

def family (m n f l h : ℕ) (dual on : Bool) (z : JointSelector.Line) (p : ℕ → ℕ) : Op :=
  poles m n dual z (fun i => if on then R f (p i) l h else 1)

def rawFamily (m n f l h : ℕ) (dual on : Bool) (z : JointSelector.Line) (p : ℕ → ℕ) : Op :=
  poles m n dual z (fun i => if on then Bare.pull (Bare.translate f (p i) l h) else 1)

variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.T} {K M N C F L H wf sf : ι → ℕ}
  {P : ι → ℕ → ℕ} {Z : ι → JointSelector.Line}

local notation "B0" => antimix mode bank head
local notation "Run" => Executes mode cl bank (fun i => 2^K i) (hdr := hdr) head

theorem raw_paid (kit : Shear.Ready B0 K F)
    (hm : (B0).FreeWord M) (hn : (B0).FreeWord N)
    (hl : (B0).FreeWord L) (hh : (B0).FreeWord H)
    (hp : (Motion.probe B0 N K).FreeWord (fun t => P t.1.1 t.1.2.1))
    (left : ∀ i j, j<N i → P i j+2*F i≤L i)
    (right : ∀ i j, j<N i → P i j+2*F i≤H i)
    (ul : ∀ i, L i+F i≤M i) (uh : ∀ i, H i+F i≤M i)
    (fit : ∀ i, Motion.aux (M i) (N i)+N i≤C i) (cap : ∀ i, C i≤K i)
    (weights : Lookup B0 N K sc (fun i j _ => Z i j))
    (signed : CliffordCNOT.Signed mode cl bank N (fun i _ => sf i))
    (dual on : Bool) :
    Run (fun i => rawFamily (M i) (N i) (F i) (L i) (H i) dual on (Z i) (P i))
      (fun i => 39*2^K i) (fun i => 10*(Slab.rows (K i) (N i)*sf i)) := by
  have mk (i : ι) : M i≤K i := by
    have p := (fit i).trans (cap i)
    unfold Motion.aux at p
    omega
  have use (G : ∀ i, Motion (M i) (N i))
      (step : Lookup B0 N K w (fun i => (G i).step)) :
      Run (fun i => (G i).total dual (C i) (fun j _ => Z i j))
        (fun i => 39*2^K i) (fun i => 10*(Slab.rows (K i) (N i)*sf i)) := by
    have run := Motion.paid (Z := fun i j _ => Z i j) kit.tools hm hn fit cap step weights signed dual
    exact run.mono (fun i => Nat.mul_le_mul_right _ (by split <;> decide))
      (fun i => Nat.mul_le_mul_right _ (by split <;> decide))
  cases on
  · have act := use (fun i => Motion.idle (M i) (N i)) (Motion.idle_paid B0 M N K)
    simp only [idle_const] at act
    exact act
  · let G i := Motion.active (left i) (right i) (ul i) (uh i)
    have act := use G (Motion.active_paid kit hl hh hp left right ul uh mk)
    simp only [total_const] at act
    exact act

end
end Pro8.Label

end

section


namespace Pro8.Label
open Finset Pro8.JointSelector Pro8.ListCode64
open Pro8.ChargedChart (Index width diag place)
open Pro8.JordanWigner (generator)
open Pro8.WeightedAdjacency (signed)
noncomputable section
set_option maxHeartbeats 1400000

def prefixSign (e d : ℕ) := diag (fun t => signed (t/2^e) d)

def prior (a r : ℕ) (dual : Bool) :=
  width a * (slots a - (if dual then r+1 else r))

def plane (a f r : ℕ) (dual : Bool) := ceiling a f + prior a r dual

def bias (a f r : ℕ) (dual : Bool) :=
  if dual then prefixSign (ceiling a f) (prior a r true) *
    prefixSign (ceiling a f) (prior a r true+width a)
  else prefixSign (ceiling a f) (prior a r false)

variable {a f r n d e b c : ℕ}

theorem sign_split (x e b j : ℕ) :
    signed (x/2^e) (b+j) = signed (x/2^(e+b)) j * signed (x/2^e) b := by
  rw [signed,signed,signed,sum_range_add,pow_add,mul_comm,pow_add (2:ℕ),←Nat.div_div_eq_div_mul]
  simp only [Nat.testBit_div_two_pow,Nat.add_comm b]

theorem sign_prefix (h : e+b≤c) (j t : ℕ) :
    signed (WeightedAdjacency.flip t (c+j)/2^e) b = signed (t/2^e) b := by
  rw [←Orbit.trunc_sign b,←Orbit.trunc_sign b (t/2^e)]
  change signed (Shear.field b e (t ^^^ 2^(c+j))) b = _
  rw [pow_add,Nat.mul_comm,←show Shear.update c (2^j) t=t ^^^ (2^j*2^c) from rfl,
    low_field b h]
  rfl

theorem prefix_commute (h : e+b≤c) (j : ℕ) :
    Commute (prefixSign e b) (generator c j) := by
  unfold Commute SemiconjBy
  apply LinearMap.ext
  intro x
  funext t
  simp only [prefixSign,Module.End.mul_apply,ChargedChart.diag_apply,JordanWigner.apply,
    sign_prefix h]
  exact mul_left_comm ..

theorem prefix_factor (e b j : ℕ) :
    generator e (b+j) = generator (e+b) j * prefixSign e b := by
  apply LinearMap.ext
  intro x
  funext t
  simp only [prefixSign,Module.End.mul_apply,ChargedChart.diag_apply,JordanWigner.apply,
    sign_prefix le_rfl,sign_split t e b j,mul_assoc]
  rw [Nat.add_assoc]

def original (e L N r : ℕ) (dual : Bool) (j : ℕ) :=
  if dual then generator e (N*(L-(r+1))+j) * generator e (N*(L-r)+j)
  else generator e (N*(L-r)+j)

theorem rectify (hr : r<slots a) (f j : ℕ) (dual : Bool) :
    original (ceiling a f) (slots a) (width a) r dual j =
      Motion.slabTag (plane a f r dual) (width a) dual j * bias a f r dual := by
  cases dual
  · exact prefix_factor _ _ _
  have e : width a*(slots a-r) = width a*(slots a-(r+1))+width a := by
    rw [←Nat.mul_succ,Nat.succ_eq_add_one,show slots a-(r+1)+1=slots a-r by omega]
  simp only [original,Motion.slabTag,bias,plane,prior,ite_true]
  rw [e,prefix_factor,prefix_factor,exchange _ _ (prefix_commute (Nat.add_le_add_left
    (Nat.le_add_right ..) _) j),Nat.add_assoc]

theorem bias_low {A : Op} (h : Below (ceiling a f) A) (r : ℕ) (dual : Bool) :
    Commute A (bias a f r dual) := by
  have p (b : ℕ) : Commute A (prefixSign (ceiling a f) b) :=
    h.gain le_rfl (fun t => signed t b)
  cases dual
  · exact p _
  · exact (p _).mul_right (p _)

theorem plane_low (a f r : ℕ) (dual : Bool) : ceiling a f ≤ plane a f r dual :=
  Nat.le_add_right .. 

theorem plane_fit (hc : roof a f + 2*width a ≤ c) (r : ℕ) (dual : Bool) :
    Motion.aux (plane a f r dual) (width a)+width a ≤ c := by
  have h : prior a r dual ≤ width a*slots a :=
    Nat.mul_le_mul_left _ (Nat.sub_le ..)
  unfold Motion.aux plane
  rw [roof,Nat.mul_succ] at hc
  omega

end
end Pro8.Label

end

section


namespace Pro8.Label
open Finset Pro8.JointSelector Pro8.ListCode64 Pro8.CodedWalsh
open Pro8.Bare (shift)
open Pro8.ChargedChart (diag)
noncomputable section
set_option maxHeartbeats 1400000

def enabled (a b r d t : ℕ) : ℂ := if digit (label a b t) r = d then 1 else 0

def gate (a b r d δ : ℕ) := diag (enabled a b r d) * shift b (mask r δ)

variable {a b r d δ w : ℕ}

theorem gate_apply (a b r d δ : ℕ) (x : Line) (t : ℕ) :
    gate a b r d δ x t = enabled a b r d t * x (Shear.update b (mask r δ) t) := rfl

theorem gate_below (hr : r < slots a) (hd : δ<64) (b d : ℕ) :
    Below (b+6*slots a) (gate a b r d δ) := by
  have h : mask r δ<2^(6*slots a) := (mask_lt hr hd).trans_eq (volume_binary a)
  intro c hc z u
  unfold Commute SemiconjBy
  apply LinearMap.ext
  intro x
  funext t
  change enabled a b r d t * (z (Shear.update b (mask r δ) t/2^c) *
    x (Shear.update c (u (Shear.update b (mask r δ) t/2^c)) (Shear.update b (mask r δ) t))) =
    z (t/2^c) * (enabled a b r d (Shear.update c (u (t/2^c)) t) *
      x (Shear.update b (mask r δ) (Shear.update c (u (t/2^c)) t)))
  rw [Shear.change_high h hc,Shear.change_commute]
  simp only [enabled,label,low_field _ hc,mul_left_comm]
  rfl

theorem read_gate (hw : w < volume a) (b r d δ : ℕ) :
    read a b w * gate a b r d δ =
      if digit w r = d then read a b (move r δ w) else 0 := by
  apply LinearMap.ext
  intro x
  funext t
  have e : Shear.update b (mask r δ) (setLabel a b w t) =
      setLabel a b (move r δ w) t := by
    rw [setLabel,setLabel,Bare.change_join,move,Nat.xor_comm (mask r δ),Nat.xor_assoc]
  rw [Module.End.mul_apply,read_at,gate_apply,e,enabled,set_eq hw]
  split <;> simp [read_at]

theorem gates (a b r : ℕ) (F : Entries) :
    slot a b r F = ∑ d ∈ range 64, ∑ δ ∈ range 64, gate a b r d δ * F r d (d ^^^ δ) := by
  apply read_ext a b
  intro w hw
  symm
  rw [read_slot_raw _ _ _ hw,mul_sum,sum_eq_single_of_mem _ (mem_range.mpr (digit_lt w r))]
  · rw [mul_sum]
    exact sum_congr rfl fun δ _ => by rw [←mul_assoc,read_gate hw,ite_eq_left rfl]
  · intro d _ ne
    rw [mul_sum]
    exact sum_eq_zero fun δ _ => by rw [←mul_assoc,read_gate hw,ite_eq_right ne.symm,zero_mul]

end
end Pro8.Label

end

section


namespace Pro8.Label
open Finset Pro8.JointSelector Pro8.ListCode64
open Pro8.ChargedChart (Index width diag place)
open Pro8.PackedTags (numbering)
noncomputable section
set_option maxHeartbeats 1800000

def home (a f j : ℕ) := 2*f*(j%queries a)

def tone (a r d δ : ℕ) (u : Route) (j : ℕ) :=
  letter a (j/queries a) (j%queries a) r d (d ^^^ δ) u

def linkGate (a f r d δ : ℕ) (u : Route) (dual : Bool) :=
  let l := start u d (d ^^^ δ)
  let h := stop u d (d ^^^ δ)
  family (plane a f r dual) (width a) f (cell a f r l) (cell a f r h)
    dual (decide (l≠h)) (tone a r d δ u) (home a f)

def bulk (a f r : ℕ) (u : Route) (dual : Bool) :=
  ∑ d ∈ range 64, ∑ δ ∈ range 64, gate a (base a f) r d δ * linkGate a f r d δ u dual

def group (a f r : ℕ) (u : Route) (dual : Bool) :=
  ∑ i : Index a, original (ceiling a f) (slots a) (width a) r dual (place i) *
    slot a (base a f) r (tiles a f i.1.val i.2.val u)

variable {a f r n c : ℕ}

theorem place_div (i : Index a) : place i / queries a = i.1.val := by
  rw [place,Nat.add_comm,Nat.add_mul_div_right _ _ (Nat.zero_le _ |>.trans_lt i.2.isLt),
    Nat.div_eq_of_lt i.2.isLt,zero_add]

theorem place_mod (i : Index a) : place i % queries a = i.2.val := by
  rw [place,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt i.2.isLt]

theorem family_sum (a f r d δ : ℕ) (u : Route) (dual : Bool) :
    linkGate a f r d δ u dual =
      ∑ i : Index a, Motion.slabTag (plane a f r dual) (width a) dual (place i) *
        tiles a f i.1.val i.2.val u r d (d ^^^ δ) := by
  rw [linkGate]
  rw [family,poles,←Fin.sum_univ_eq_sum_range,←(numbering a).sum_comp]
  refine sum_congr rfl fun i _ => ?_
  have h : ((numbering a) i).val = place i := rfl
  simp only [h,tone,home,place_mod,place_div,tiles,direction,mul_smul_comm]
  by_cases e : start u d (d ^^^ δ) = stop u d (d ^^^ δ) <;> simp [e]

theorem bulk_sum (hr : r<slots a) (f : ℕ) (u : Route) (dual : Bool) :
    bulk a f r u dual =
      ∑ i : Index a, Motion.slabTag (plane a f r dual) (width a) dual (place i) *
        slot a (base a f) r (tiles a f i.1.val i.2.val u) := by
  simp only [bulk,family_sum,gates,mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun δ hδ => sum_congr rfl fun i _ => ?_
  have e := ((gate_below hr (mem_range.mp hδ) (base a f) d).mono
    (plane_low a f r dual)).slab (width a) (place i) dual
  rw [←mul_assoc,←mul_assoc,e.eq]

theorem group_eq (hr : r<slots a) (f : ℕ) (u : Route) (dual : Bool) :
    group a f r u dual = bulk a f r u dual * bias a f r dual := by
  rw [group,bulk_sum hr,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [rectify hr,mul_assoc,mul_assoc,
    (bias_low (letter_slot (s := i.1.val) (f := f) (u := u) i.2.isLt hr) r dual).eq]

theorem group_stage (hn : n+1=slots a) (hc : roof a f ≤ c)
    (r : ℕ) (u : Route) (l : Coeff) (lam : Gains) :
    JordanProduct.stage (chart hn hc u l lam) r = group a f r u true := by
  rw [JordanProduct.stage,group]
  refine sum_congr rfl fun i _ => ?_
  change original _ (n+1) _ r true (place i) * slot _ _ _ _ = _
  rw [hn]

theorem group_finish (hn : n+1=slots a) (hc : roof a f ≤ c)
    (u : Route) (l : Coeff) (lam : Gains) :
    JordanProduct.finish (chart hn hc u l lam) = group a f n u false := by
  rw [JordanProduct.finish,group]
  refine sum_congr rfl fun i _ => ?_
  change original _ (n+1) _ n false (place i) * slot _ _ _ _ = _
  rw [hn]

end
end Pro8.Label

end

section


namespace Pro8.Label
open Finset Pro8.JointSelector Pro8.ListCode64
open Pro8.ChargedChart (Index width diag place)
open Pro8.PackedTags (numbering)
noncomputable section
set_option maxHeartbeats 1300000

def markerGain (a : ℕ) (l : Coeff) (lam : Gains) : Gains := fun j x =>
  l (j / queries a) (j % queries a) * lam (j % queries a) x

def signal (a f c : ℕ) (l : Coeff) (lam : Gains) :=
  (Motion.idle (plane a f 0 false) (width a)).total false c (markerGain a l lam)

variable {a f c n : ℕ}

theorem marker_entry (i : Index a) (l : Coeff) (lam : Gains) (c : ℕ) :
    gain c (markerGain a l lam) (place i) =
      l i.1.val i.2.val • gain c lam i.2.val := by
  apply LinearMap.ext
  intro x
  funext t
  simp only [gain,markerGain,place_div,place_mod,ChargedChart.diag_apply,
    LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem signal_sum (a f c : ℕ) (l : Coeff) (lam : Gains) :
    signal a f c l lam =
      ∑ i : Index a, (l i.1.val i.2.val • gain c lam i.2.val) *
        Motion.slabTag (plane a f 0 false) (width a) false (place i) := by
  rw [signal,Motion.total,←Fin.sum_univ_eq_sum_range,←(numbering a).sum_comp]
  refine sum_congr rfl fun i _ => ?_
  rw [show (numbering a i).val = place i from rfl,marker_entry,Motion.element]
  change _ * (_ * (1:Op)) = _
  rw [mul_one]

theorem signal_eq (hn : n+1=slots a) (hc : roof a f ≤ c) (l : Coeff) (lam : Gains) (u : Route) :
    (path hn hc u l lam).marker = signal a f c l lam * bias a f 0 false := by
  change JordanProduct.layer (chart hn hc u l lam) 0 = _
  rw [JordanProduct.layer,signal_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have fit := (JordanProduct.address (numbering a) (ceiling a f) n 0 i)
  rw [show n+2=slots a+1 by omega] at fit
  have comm : Commute (JordanProduct.sign (numbering a) (ceiling a f) n 0 i)
      (l i.1.val i.2.val • gain c lam i.2.val) := scalar_right (tag_gain (fit.trans_le hc) _) _
  rw [JordanProduct.word]
  change JordanProduct.sign (numbering a) (ceiling a f) n 0 i *
    (l i.1.val i.2.val • gain c lam i.2.val) = _
  rw [comm.eq,mul_assoc]
  change _ * original _ (n+1) _ 0 false (place i) = _
  rw [hn,rectify (show 0<slots a by omega)]

end
end Pro8.Label

end

section


namespace Pro8.Label
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector
open Pro8.MixedLifts (Executes)
noncomputable section
set_option maxHeartbeats 1600000
universe u
variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.T} {N W Z U V D : ι → ℕ} {A B : ι → Op}
  {F : ι → ℕ → Op}

local notation "Run" => Executes mode cl bank N (hdr := hdr) head

theorem add_paid (hw : Small bank.B N) (left : Run A W Z) (right : Run B U V) :
    Run (fun i => A i+B i) (fun i => W i+U i+N i) (fun i => Z i+V i) :=
  JordanTape.Acts.mix left right hw false

theorem zero_paid (hw : Small bank.B N) :
    Run (fun _ => 0) N (fun _ => 0) := by
  have z := Bare.scale (mode := mode) (cl := cl) (head := head) (hdr := hdr)
    (bank := bank) hw (fun _ => 0) Can.zero
  simpa only [zero_smul] using z

theorem fixed_sum (hw : Small bank.B N) (k : ℕ)
    (h : ∀ j, j<k → Run (fun i => F i j) W Z) :
    Run (fun i => ∑ j ∈ range k, F i j) (fun i => N i+k*(W i+N i)) (fun i => k*Z i) := by
  induction k with
  | zero => simpa using (zero_paid (mode := mode) (cl := cl) (head := head) (hdr := hdr)
      (bank := bank) hw)
  | succ k ih =>
    simp only [sum_range_succ]
    exact (add_paid hw (ih fun j hj => h j (Nat.lt_succ_of_lt hj)) (h _ (Nat.lt_succ_self _))).mono
      (fun _ => le_of_eq (by dsimp; ring)) (fun _ => le_of_eq (by dsimp; ring))

theorem dynamic_sum (hw : Small bank.B N) (hd : (antimix mode bank head).FreeWord D)
    (h : Executes mode cl (bank.comap (During.i (n := D))) (fun t => N t.i)
      (hdr := p hdr w) (fun t => (head t.i,t.j)) (fun t => F t.i t.j)
      (fun t => W t.i) (fun t => Z t.i)) :
    Run (fun i => ∑ j ∈ range (D i), F i j)
      (fun i => N i+D i*(W i+N i+1)) (fun i => D i*Z i) := by
  let K := bank.comap (Prod.fst : ι × JointSelector.Line → ι)
  let src (t : ι × JointSelector.Line) := (head t.1,Tape.tab (N t.1) t.2)
  let b := antimix mode K (s := p hdr (ary cl)) src
  let n (t : ι × JointSelector.Line) := D t.1
  have E : b.FreeReads (antimix mode bank head) Prod.fst := ⟨Can.first,Small.self _⟩
  have hn : b.FreeWord n := hd.transfer E
  let v (t : ι × JointSelector.Line) (j : ℕ) : (ary cl).T :=
    Tape.tab (N t.1) ((∑ i ∈ range j, F t.1 i) t.2)
  have start : Able mode K (p hdr (ary cl)) (ary cl) src (fun t => v t 0)
      (fun t => N t.1) (fun _ => 0) := by
    simp only [v,range_zero,sum_empty]
    exact zero_paid (mode := mode) (cl := cl) (head := head) (hdr := hdr) (bank := bank) hw
  let idx (d : During n) : During D := ⟨d.i.1,d.j,d.hj⟩
  let T := p (p hdr (ary cl)) (p w (ary cl))
  let y (d : During n) := (src d.i,d.j,v d.i d.j)
  have body : Able mode (K.comap (During.i (n := n))) T (ary cl) y
      (fun d => v d.i (d.j+1)) (fun d => W d.i.1+N d.i.1) (fun d => Z d.i.1) := by
    have run := PathPaid.runAt h idx (s := T) (input := y) (x := fun d => d.i.2)
      (Can.first.fst.pair Can.second.fst) Can.first.snd
    have old : Can mode (fun d : During n => bank.B d.i.1) T (ary cl) y
        (fun d => v d.i d.j) (fun _ => 0) := Can.second.snd
    have add := ChargedChart.add_lines (mode := mode) (cl := cl)
      (hw.reindex (fun d : During n => d.i.1))
      (fun d => (∑ i ∈ range d.j, F d.i.1 i) d.i.2) (fun d => F d.i.1 d.j d.i.2)
    have out := ((Able.of_can old).fork run).comp (Able.of_can add)
    refine (out.cong (fun _ => rfl) (fun d => ?_)).mono (fun _ => by simp [idx]) (fun _ => by simp [idx])
    simp only [v,sum_range_succ,LinearMap.add_apply]
  have full := Able.loop (v := v) (Wb := fun i _ => W i.1+N i.1) (Zb := fun i _ => Z i.1)
    (Able.of_can hn.toMoves) start body hn.small
  refine full.mono (fun i => ?_) (fun i => ?_) <;>
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_id,n] <;> exact le_of_eq (by ring)

end
end Pro8.Label

end

section


namespace Pro8.Label
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector Pro8.ListCode64 Pro8.CodedWalsh
noncomputable section
set_option maxHeartbeats 1400000
universe u
variable {ι : Type u} {mode : Bool} {b : Bench mode ι}
  {K X Y B A R : ι → ℕ}

theorem six (hx : b.FreeWord X) (hy : b.FreeWord Y) (x : ∀ i, X i<64) (y : ∀ i, Y i<64) :
    b.FreeWord (fun i => X i ^^^ Y i) ∧
      b.Moves (fun _ => 0) sc (fun i => character (X i) (Y i)) := by
  let s : Bench mode ι := ⟨fun _ => 0,p w w,fun i => (X i,Y i)⟩
  have u : s.PolyWord X := ⟨PolyCan.first,(Small.const _ 64).mono fun i => (x i).le⟩
  have v : s.PolyWord Y := ⟨PolyCan.second,(Small.const _ 64).mono fun i => (y i).le⟩
  have E : b.FreeReads s id := ⟨hx.toMoves.pair hy.toMoves,Small.const _ 0⟩
  have bit := xor_small 6 u v x y
  obtain ⟨d,h⟩ := character_paid u v
  have z : s.Moves (fun _ => 0) sc (fun i => character (X i) (Y i)) :=
    h.weaken (Dom.const _ (2^d))
  exact ⟨bit.transfer E,z.transfer E⟩

theorem label_word (r : SpinBlock.Ready b K) (ha : b.FreeWord A) (hb : b.FreeWord B)
    (fit : ∀ i, B i+6*slots (A i)≤K i) (hx : b.FreeWord X) :
    b.FreeWord (fun i => label (A i) (B i) (X i)) :=
  (hx.div (r.power hb (fun i => by have := fit i; omega))).residue
    (r.power ((WordIn.wc 6).mul ((WordIn.wc 6).mul ha)) (fun i =>
      (Nat.le_add_left ..).trans (fit _)))

theorem digit_word (r : SpinBlock.Ready b K) (hr : b.FreeWord R)
    (fit : ∀ i, 6*R i≤K i) (hx : b.FreeWord X) :
    b.FreeWord (fun i => digit (X i) (R i)) := by
  have p := r.power ((WordIn.wc 6).mul hr) fit
  have d : b.FreeWord (fun i => 64^R i) := p.congr fun _ => by rw [pow_mul]; rfl
  exact (hx.div d).residue (.wc 64)

theorem letter_shift (b r δ t : ℕ) :
    Shear.update b (mask r δ) t = Shear.update (b+6*r) δ t := by
  rw [Shear.update,Shear.update,mask,pow_add,pow_mul]
  rw [show (2:ℕ)^6=64 by decide,Nat.mul_comm (2^b),Nat.mul_assoc]

theorem shifted_word {δ : ℕ} (r : SpinBlock.Ready b K) (hb : b.FreeWord B) (hr : b.FreeWord R)
    (fit : ∀ i, B i+6*R i ≤ K i) (hδ : δ<64) (hx : b.FreeWord X) :
    b.FreeWord (fun i => Shear.update (B i) (mask (R i) δ) (X i)) := by
  have p := r.power (hb.add ((WordIn.wc 6).mul hr)) fit
  have h := (hx.div p).residue (.wc 64)
  have bit := (six h (WordIn.wc δ) (fun _ => Nat.mod_lt _ (by decide)) (fun _ => hδ)).1
  exact ((hx.residue p).add (p.mul (bit.add ((WordIn.wc 64).mul ((hx.div p).div (.wc 64)))))).congr
    fun i => by rw [letter_shift,Shear.change_formula (n := 6) hδ]; rfl

theorem test_equal (hx : b.FreeWord X) (hy : b.FreeWord Y) :
    b.Moves (fun _ => 0) sc (fun i => if X i=Y i then 1 else 0) := by
  have t := (hx.sub hy).add (hy.sub hx)
  exact (t.toMoves.branch Can.one Can.zero).congr fun i => by
    by_cases h : X i=Y i
    · simp [h]
    · rw [ite_eq_right h,ite_eq_right (by omega)]

variable {cl : Paint} {r : Port} {bank : Bank r ι} {hdr : Ty} {head : ι → hdr.T}
local notation "B0" => antimix mode bank head
local notation "Run" => MixedLifts.Executes mode cl bank (fun i => 2^K i) (hdr := hdr) head

theorem gate_paid (kit : SpinBlock.Ready B0 K) (ha : (B0).FreeWord A)
    (hb : (B0).FreeWord B) (hr : (B0).FreeWord R)
    (fit : ∀ i, B i+6*slots (A i)≤K i) (lt : ∀ i, R i<slots (A i))
    (d δ : ℕ) (hδ : δ<64) :
    Run (fun i => gate (A i) (B i) (R i) d δ) (fun i => 2^K i) (fun _ => 0) := by
  let N i := 2^K i
  let E := FreeReads.scan B0 N
  have x : ((B0).scan N).FreeWord During.j := ⟨PolyCan.second,kit.hw.during⟩
  have z := kit.transfer E
  have le (i : ι) : B i+6*R i+6≤K i := by have := fit i; have := lt i; omega
  have pos := shifted_word z (hb.transfer E) (hr.transfer E)
    (fun t => by have := le t.i; omega) hδ x
  have u := label_word z (ha.transfer E) (hb.transfer E) (fun t => fit t.i) x
  have e := digit_word z (hr.transfer E) (fun t => by have := le t.i; omega) u
  exact Bare.onePass (pos := fun i t => Shear.update (B i) (mask (R i) δ) t)
    (gain := fun i => enabled (A i) (B i) (R i) d) kit.hw pos (test_equal e (WordIn.wc d))
    (fun i t h => by rw [letter_shift]; exact Shear.change_lt h (n := 6) hδ (le i))
    (fun _ _ _ => rfl)

end
end Pro8.Label

end

section


namespace Pro8.Label
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector Pro8.ListCode64
open Pro8.ChargedChart (width)
noncomputable section
set_option maxHeartbeats 1400000
universe u v

structure Cache {mode : Bool} {ι : Type u} (b : Bench mode ι) (A K F : ι → ℕ) : Prop where
  kit : Shear.Ready b K F
  scalar : b.Moves (fun _ => 0) sc (fun i => ((2:ℂ)^F i)⁻¹)
  wide : b.Moves (fun _ => 0) Bare.cacheTy (fun i => Bare.cache (K i) (slots (A i)*F i))
  packet : b.Moves (fun _ => 0) packetTy (fun i => ListCode64.packet (A i))
  degree : b.FreeWord A
  height : b.FreeWord K
  positive : ∀ i, 0<A i
  room : ∀ i, roof (A i) (F i)+2*width (A i)≤K i-A i

variable {ι : Type u} {κ : Type v} {mode : Bool} {b : Bench mode ι}
  {A K F R J X S : ι → ℕ} {d : Bench mode κ} {φ : κ → ι}

theorem bits_fit {a f k : ℕ} (h : roof a f+2*width a ≤ k-a) :
    6*slots a ≤ ceiling a f ∧ ceiling a f ≤ roof a f ∧ roof a f ≤ k-a ∧ a≤k := by
  unfold roof ceiling slots at *
  omega

theorem query_pos {a : ℕ} (h : 0<a) : 0<queries a := by
  have := Nat.one_lt_two_pow h.ne'
  unfold queries
  omega

namespace Cache
variable (q : Cache b A K F)
include q

theorem lift (E : d.FreeReads b φ) :
    Cache d (fun i => A (φ i)) (fun i => K (φ i)) (fun i => F (φ i)) :=
  ⟨q.kit.link E,q.scalar.transfer E,q.wide.transfer E,q.packet.transfer E,q.degree.transfer E,q.height.transfer E,
    fun _ => q.positive _,fun _ => q.room _⟩

theorem label_fit (i : ι) : ceiling (A i) (F i) ≤ K i-A i :=
  (bits_fit (q.room i)).2.1.trans (bits_fit (q.room i)).2.2.1

theorem bit_fit (i : ι) : 6*slots (A i)≤K i :=
  (bits_fit (q.room i)).1.trans ((q.label_fit i).trans (Nat.sub_le ..))

theorem codes : Small b.size (fun i => volume (A i)) :=
  q.kit.hw.mono fun i => by rw [volume_binary]; exact Nat.pow_le_pow_right (by decide) (q.bit_fit i)

theorem count : b.FreeWord (fun i => queries (A i)) :=
  (q.kit.tools.power q.degree (fun i => (bits_fit (q.room i)).2.2.2)).sub (.wc 1)

theorem length : b.FreeWord (fun i => slots (A i)) := (WordIn.wc 6).mul q.degree

theorem extent : b.FreeWord (fun i => width (A i)) := (q.length.add (.wc 1)).mul q.count

theorem tail : b.FreeWord (fun i => K i-A i) := q.height.sub q.degree

theorem feet : b.FreeWord (fun i => foot (A i) (F i)) :=
  ((WordIn.wc 2).mul q.kit.f).mul q.count

theorem cell_at (hr : b.FreeWord R) (x : ℕ) : b.FreeWord (fun i => cell (A i) (F i) (R i) x) :=
  q.feet.add (q.kit.f.mul ((q.length.mul (.wc x)).add hr))

theorem offset : b.FreeWord (fun i => base (A i) (F i)) := q.cell_at (.wc 0) 65

theorem ceiling_word : b.FreeWord (fun i => ceiling (A i) (F i)) :=
  q.offset.add ((WordIn.wc 6).mul q.length)

theorem prior_word (hr : b.FreeWord R) (dual : Bool) :
    b.FreeWord (fun i => prior (A i) (R i) dual) := by
  cases dual
  · exact q.extent.mul (q.length.sub hr)
  · exact q.extent.mul (q.length.sub (hr.add (.wc 1)))

theorem plane_word (hr : b.FreeWord R) (dual : Bool) :
    b.FreeWord (fun i => plane (A i) (F i) (R i) dual) := q.ceiling_word.add (q.prior_word hr dual)

theorem read_label (hx : b.FreeWord X) :
    b.FreeWord (fun i => label (A i) (base (A i) (F i)) (X i)) :=
  label_word q.kit.tools q.degree q.offset (fun i => (q.label_fit i).trans (Nat.sub_le ..)) hx

theorem metadata (hx : b.FreeWord X) (h : ∀ i, X i<volume (A i)) :
    b.Moves (fun _ => 0) metaTy (fun i => ListCode64.entry (A i) (X i)) :=
  Can.pick (t := metaTy) (n := fun i => volume (A i))
    (fun i => ListCode64.entry (A i)) q.packet.fst.snd.snd hx.toMoves h

theorem id_word (hx : b.FreeWord X) (h : ∀ i, X i<volume (A i)) (lane : Bool) :
    b.FreeWord (fun i => wanted (A i) (X i) lane) := by
  have e := (q.metadata hx h).fst
  refine ⟨?_,q.count.small.mono (fun _ => wanted_le ..)⟩
  cases lane
  · exact e.fst.toPoly _
  · exact e.snd.toPoly _

theorem filter (hs : b.FreeWord S) (h : ∀ i, S i<slots (A i)+1) :
    b.Moves (fun _ => 0) (pairTy .scalar)
      (fun i => (node (S i),coefficient (slots (A i)) (3*A i) (S i))) :=
  Can.pick (t := pairTy .scalar) (n := fun i => slots (A i)+1)
    (fun i s => (node s,coefficient (slots (A i)) (3*A i) s)) q.packet.snd hs.toMoves h

theorem code_row (hj : b.FreeWord J) :
    b.FreeWord (fun i => row (A i) (J i)) :=
  ⟨(Can.look q.packet.fst.snd.fst (hj.sub (.wc 1)).toMoves).toPoly _,
    q.codes.mono fun _ => (row_lt ..).le⟩

theorem power_bound (h : ∀ i, R i < slots (A i)) (i : ι) : 6*R i≤K i :=
  (Nat.mul_le_mul_left _ (h i).le).trans (q.bit_fit i)

end Cache
end
end Pro8.Label

end

section


namespace Pro8.Label
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector Pro8.ListCode64 Pro8.Orbit
open Pro8.ChargedChart (width)
noncomputable section
set_option maxHeartbeats 1600000
universe u

theorem slot_rank {j a : ℕ} (h : j<width a) : j / queries a < slots a + 1 := by
  have e : 0<queries a := by
    by_contra! p
    rw [width,Nat.eq_zero_of_le_zero p,mul_zero] at h
    omega
  exact (Nat.div_lt_iff_lt_mul e).mpr h

variable {ι : Type u} {mode : Bool} {b : Bench mode ι}
  {A K F R J S X : ι → ℕ} {d δ : ℕ}

namespace Cache
variable (q : Cache b A K F)
include q

theorem spark_free (hs : b.FreeWord S) (h : ∀ i, S i<slots (A i)+1) (hx : b.FreeWord X) :
    b.Moves (fun _ => 0) sc (fun i => spark (S i) (X i)) :=
  hx.toMoves.branch Can.one (q.filter hs h).fst

theorem tone_free (hr : b.FreeWord R) (lt : ∀ i, R i<slots (A i))
    (hj : b.FreeWord J) (bound : ∀ i, J i<width (A i))
    (hd : d<64) (hδ : δ<64) (u : Route) :
    b.Moves (fun _ => 0) sc (fun i => tone (A i) (R i) d δ u (J i)) := by
  have hs := hj.div q.count
  have hb (i : ι) := slot_rank (bound i)
  have hc := small_xor hd hδ
  have z := q.code_row ((hj.residue q.count).add (.wc 1))
  have bit := digit_word q.kit.tools hr (q.power_bound lt) z
  have t (x y : ℕ) (hx : x<64) (hy : y<64) :
      b.Moves (fun _ => 0) sc (fun i =>
        let k := codedDigit (A i) (J i%queries (A i)) (R i) x
        spark (J i/queries (A i)) k * CodedWalsh.character k y) := by
    have k := (six (WordIn.wc x) bit (fun _ => hx) (fun _ => digit_lt ..)).1
    exact (q.spark_free hs hb k).mul (six k (.wc y)
      (fun _ => small_xor hx (digit_lt ..)) (fun _ => hy)).2
  cases u with
  | free => exact q.spark_free hs hb (.wc (d ^^^ (d ^^^ δ)))
  | coded back =>
    cases back
    · exact t d _ hd hc
    · exact t _ d hc hd

theorem tone_lookup (hr : b.FreeWord R) (lt : ∀ i, R i<slots (A i))
    (hd : d<64) (hδ : δ<64) (u : Route) :
    Lookup b (fun i => width (A i)) K sc (fun i j _ => tone (A i) (R i) d δ u j) := by
  let E := Motion.probe_reads b (fun i => width (A i)) K
  exact (q.lift E).tone_free (hr.transfer E) (fun t => lt _) (Motion.probe_index q.extent K)
    (fun t => t.2.1) hd hδ u

theorem home_word :
    (Motion.probe b (fun i => width (A i)) K).FreeWord
      (fun t => home (A t.1.1) (F t.1.1) t.1.2.1) := by
  let E := Motion.probe_reads b (fun i => width (A i)) K
  exact ((WordIn.wc 2).mul (q.kit.f.transfer E)).mul
    ((Motion.probe_index q.extent K).residue (q.count.transfer E))

end Cache

variable {cl : Paint} {r : Port} {bank : Bank r ι} {hdr : Ty} {head : ι → hdr.T}
  {wf sf : ι → ℕ}
local notation "B0" => antimix mode bank head
local notation "Run" => MixedLifts.Executes mode cl bank (fun i => 2^K i) (hdr := hdr) head

def rawLink (a f r d δ : ℕ) (u : Route) (dual : Bool) :=
  let l := start u d (d ^^^ δ)
  let h := stop u d (d ^^^ δ)
  rawFamily (plane a f r dual) (width a) f (cell a f r l) (cell a f r h)
    dual (decide (l≠h)) (tone a r d δ u) (home a f)

theorem raw_link_paid (q : Cache B0 A K F) (hr : (B0).FreeWord R) (lt : ∀ i, R i<slots (A i))
    (hd : d<64) (hδ : δ<64) (u : Route) (dual : Bool)
    (signed : CliffordCNOT.Signed mode cl bank (fun i => width (A i)) (fun i _ => sf i)) :
    Run (fun i => rawLink (A i) (F i) (R i) d δ u dual)
      (fun i => 39*2^K i) (fun i => 10*(Slab.rows (K i) (width (A i))*sf i)) := by
  let l := start u d (d ^^^ δ)
  let h := stop u d (d ^^^ δ)
  have e := limits u hd (small_xor hd hδ)
  have fit (i : ι) : base (A i) (F i) ≤ plane (A i) (F i) (R i) dual :=
    (Nat.le_add_right ..).trans (plane_low ..)
  have small (i : ι) (j : ℕ) : j%queries (A i) < queries (A i) :=
    Nat.mod_lt _ (query_pos (q.positive i))
  exact raw_paid (P := fun i => home (A i) (F i)) (Z := fun i => tone (A i) (R i) d δ u)
    q.kit (q.plane_word hr dual) q.extent (q.cell_at hr l) (q.cell_at hr h) q.home_word
    (fun i j _ => before (small i j) ..) (fun i j _ => before (small i j) ..)
    (fun i => (cell_fit (lt i) e.1 _).trans (fit i))
    (fun i => (cell_fit (lt i) e.2 _).trans (fit i))
    (fun i => plane_fit (q.room i) (R i) dual) (fun _ => Nat.sub_le ..)
    (q.tone_lookup hr lt hd hδ u) signed dual (decide (l≠h))

end
end Pro8.Label

end

section


namespace Pro8.Label
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector Pro8.ListCode64
open Pro8.ChargedChart (width)
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
universe u
variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.T} {K A F R B D wf sf : ι → ℕ}

local notation "B0" => antimix mode bank head
local notation "Run" => MixedLifts.Executes mode cl bank (fun i => 2^K i) (hdr := hdr) head
theorem prefix_paid (q : SpinBlock.Ready B0 K)
    (hb : (B0).FreeWord B) (hd : (B0).FreeWord D) (fit : ∀ i, B i+D i≤K i) :
    Run (fun i => prefixSign (B i) (D i)) (fun i => 2^K i) (fun _ => 0) := by
  let N i := 2^K i
  let E := FreeReads.scan B0 N
  have x : ((B0).scan N).FreeWord During.j := ⟨PolyCan.second,q.hw.during⟩
  have p := q.power hb (fun i => by have := fit i; omega)
  have h := (q.transfer E).phase (x.div (p.transfer E)) (hd.transfer E)
    (fun t => (Nat.le_add_left ..).trans (fit _))
  exact Bare.onePass (pos := fun _ t => t)
    (gain := fun i t => WeightedAdjacency.signed (t/2^B i) (D i)) q.hw x h
    (fun _ _ ht => ht) (fun _ _ _ => rfl)

theorem bias_paid (q : Cache B0 A K F) (hr : (B0).FreeWord R) (dual : Bool) :
    Run (fun i => bias (A i) (F i) (R i) dual)
      (fun i => 2*2^K i) (fun _ => 0) := by
  have cap (i : ι) : plane (A i) (F i) (R i) dual+width (A i)≤K i := by
    have h := (plane_fit (q.room i) (R i) dual).trans (Nat.sub_le ..)
    unfold Motion.aux at h
    omega
  have lo := prefix_paid (cl := cl) q.kit.tools q.ceiling_word (q.prior_word hr dual)
    (fun i => (Nat.le_add_right ..).trans (cap i))
  cases dual
  · exact lo.mono (fun _ => by dsimp; omega) (fun _ => le_rfl)
  · have hi := prefix_paid (cl := cl) q.kit.tools q.ceiling_word ((q.prior_word hr true).add q.extent)
      (fun i => by rw [←Nat.add_assoc]; exact cap i)
    exact (CodedOrbit.compose lo hi).mono (fun _ => by dsimp; omega) (fun _ => le_rfl)

theorem wide_fit {a f k : ℕ} (h : roof a f+2*width a ≤ k-a) : 4*(slots a*f) ≤ k := by
  have e : base a f ≤ k := (Nat.le_add_right ..).trans ((bits_fit h).2.1.trans
    ((bits_fit h).2.2.1.trans (Nat.sub_le ..)))
  have s := (column_fit (a:=a) (d:=3) (by decide) f).trans e
  unfold cell at s
  ring_nf at s ⊢
  omega

theorem gate_commute {x y i d δ : ℕ} {T : Op} (low : Below y T) :
    Commute T (gate x y i d δ) :=
  low y le_rfl (fun t => if digit (t%2^(6*slots x)) i=d then 1 else 0) (fun _ => CodedWalsh.mask i δ)

theorem cover_outer {a f l h n : ℕ} (ul : l+n ≤ base a f) (uh : h+n ≤ base a f)
    (i d δ : ℕ) (dual : Bool) (X : Op) :
    sandwich n l h (gate a (base a f) i d δ * X * bias a f i dual) =
      gate a (base a f) i d δ * sandwich n l h X * bias a f i dual := by
  let C := Bare.pull (Bare.cnot n h l)
  let H := Slab.H n l
  have he (Y : Op) : sandwich n l h Y = ((2:ℂ)^n)⁻¹ • (C*H*Y*(H*C)) := by
    simp only [sandwich,Bare.box,C,H,mul_smul_comm,smul_mul_assoc,mul_assoc]
  have ga : Commute (C*H) (gate a (base a f) i d δ) :=
    gate_commute ((below_cnot ul uh).mul (below_H ul))
  have bi : Commute (H*C) (bias a f i dual) :=
    bias_low (((below_H ul).mul (below_cnot ul uh)).mono (Nat.le_add_right ..)) _ _
  rw [he,he,mul_smul_comm,smul_mul_assoc,
    ←mul_assoc (C*H) _ (bias ..),←mul_assoc (C*H) _ X,ga.eq,mul_assoc _ (bias ..) _,←bi.eq]
  simp only [mul_assoc]

end
end Pro8.Label

end




namespace Pro8.Label
open Finset Pro8.JointSelector Pro8.Bare Pro8.Shear
open Pro8.Slab (H H_delta H_square)
noncomputable section
set_option maxHeartbeats 1000000

private theorem col_H (l n a : ℕ) {c : ℕ} (hc : c < 2^l) (x : Line) :
    (fun t => H n (l+a) x (c+2^l*t)) = H n a (fun t => x (c+2^l*t)) := by
  funext t
  have q : (c+2^l*t)/2^l = t := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hc,zero_add]
  have e : field n (l+a) (c+2^l*t) = field n a t := by
    rw [field,pow_add,←Nat.div_div_eq_div_mul,q,field]
  rw [H_delta,H_delta,e]
  refine sum_congr rfl fun v _ => ?_
  have p := (Nat.mod_add_div (update (l+a) v (c+2^l*t)) (2^l)).symm
  rw [change_low (Nat.le_add_right ..),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc,
    update,Nat.xor_div_two_pow,q,pow_add,mul_comm (2^l) (2^a),←mul_assoc v,
    Nat.mul_div_cancel _ (Nat.two_pow_pos _),mul_assoc v,mul_comm (2^a) (2^l),←pow_add] at p
  exact congrArg (fun z => chi n (field n a t) (field n a t ^^^ v) * x z) p

private theorem col_join (l n r : ℕ) :
    H r (l+n) * H n l = H (n+r) l := by
  apply LinearMap.ext
  intro x
  funext t
  have hc := Nat.mod_lt t (Nat.two_pow_pos l)
  have h := congrFun (congrArg (fun A : Op => A (fun u => x (t%2^l+2^l*u)))
    (Slab.H_join n r)) (t/2^l)
  change H r n (H n 0 (fun u => x (t%2^l+2^l*u))) (t/2^l) =
    H (n+r) 0 (fun u => x (t%2^l+2^l*u)) (t/2^l) at h
  rw [←col_H l n 0 hc x,←col_H l r n hc,←col_H l (n+r) 0 hc x] at h
  simpa only [Nat.mod_add_div,Nat.add_zero,Module.End.mul_apply] using h

private theorem col_join' (l n r : ℕ) :
    H n l * H r (l+n) = H (n+r) l := by
  rw [←col_join]
  apply LinearMap.ext
  intro x
  funext t
  rw [Module.End.mul_apply,Module.End.mul_apply,H_delta,H_delta]
  simp only [H_delta,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v hv => sum_congr rfl fun u hu => ?_
  rw [change_other (mem_range.mp hu) (Or.inl le_rfl),
    change_other (mem_range.mp hv) (Or.inr le_rfl),change_commute,mul_left_comm]

private theorem col_strip {l n a b p q : ℕ} {A : Op} (e : n = q+p)
    (front : H p a * H q b = H n l) (back : H q b * H p a = H n l)
    (drop : box q b A = A) : box n l A = box p a A := by
  have h := congrArg (fun Z => box p a Z) drop
  change box p a (box q b A) = box p a A at h
  rw [box,box,mul_smul_comm,smul_mul_assoc,←mul_smul,←mul_inv_rev,←pow_add,←e,
    ←mul_assoc,←mul_assoc,front,mul_assoc (_ * A),back] at h
  exact h

private theorem col_drop {f j a b n l : ℕ} (low : j+2*f ≤ l)
    (da : l+n ≤ a ∨ a+f ≤ l) (db : l+n ≤ b ∨ b+f ≤ l) :
    box n l (pull (translate f j a b)) = pull (translate f j a b) := by
  have c : H n l * pull (translate f j a b) = pull (translate f j a b) * H n l := by
    apply LinearMap.ext
    intro x
    funext t
    rw [Module.End.mul_apply,Module.End.mul_apply,H_delta]
    change (∑ u ∈ range (2^n), chi n (field n l t) (field n l t ^^^ u) *
      x (translate f j a b (update l u t))) = H n l x (translate f j a b t)
    rw [H_delta]
    refine sum_congr rfl fun u hu => ?_
    rw [translate,change_other (mem_range.mp hu) da,change_other (mem_range.mp hu) db,
      translate,change_other (field_lt ..) (Or.inl (by omega : j+f+f≤l)),
      change_other (field_lt ..) (Or.inl (by omega : j+f≤l)),
      change_commute j l,change_commute (j+f) l]
  rw [box,c,mul_assoc,H_square,mul_smul_comm,mul_one,←mul_smul,
    inv_mul_cancel₀ (by exact pow_ne_zero _ (by norm_num)),one_smul]

private theorem col_local {W L K d f j : ℕ} (fit : d+f ≤ W)
    (low : j+2*f ≤ L) (sep : Apart W L K) :
    box W L (pull (translate f j (L+d) (K+d))) =
      box f (L+d) (pull (translate f j (L+d) (K+d))) := by
  unfold Apart at sep
  let N := W-d
  let t := N-f
  have hn : d + N = W := by unfold N; omega
  have ht : f + t = N := by unfold t N; omega
  have front : H N (L+d) * H d L = H W L := (col_join L d N).trans (by rw [hn])
  have back : H d L * H N (L+d) = H W L := (col_join' L d N).trans (by rw [hn])
  have tail : H f (L+d) * H t (L+d+f) = H N (L+d) :=
    (col_join' (L+d) f t).trans (by rw [ht])
  have head : H t (L+d+f) * H f (L+d) = H N (L+d) :=
    (col_join (L+d) f t).trans (by rw [ht])
  rw [col_strip hn.symm front back (col_drop low (Or.inl le_rfl) (by omega :
        L+d≤K+d ∨ K+d+f≤L))]
  exact col_strip (by omega) tail head (col_drop (by omega) (by omega) (by omega))

private theorem col_read {W d f : ℕ} (fit : d+f ≤ W) (L K t : ℕ) :
    field f (K+d) (cnot W K L t) = field f (K+d) t ^^^ field f (L+d) t := by
  have e (a x : ℕ) : field f (a+d) x = field f d (x/2^a) := by
    rw [field,pow_add,←Nat.div_div_eq_div_mul,field]
  rw [e,e K t,e L t,cnot,update,Nat.xor_div_two_pow,
    Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have q (x y : ℕ) : field f d (x ^^^ y) = field f d x ^^^ field f d y := by
    rw [field,Nat.xor_div_two_pow,Nat.xor_mod_two_pow,field,field]
  rw [q]
  exact congrArg (_ ^^^ ·) (Tree.field_trunc fit _)

private theorem col_push {W d f u : ℕ} (fit : d+f ≤ W) (hu : u<2^f)
    (L K t : ℕ) :
    cnot W K L (update (L+d) u t) =
      update (K+d) u (update (L+d) u (cnot W K L t)) := by
  have p (a x : ℕ) : update (a+d) u x = update a (u*2^d) x := by
    rw [update,update,pow_add,mul_comm (2^a) (2^d),mul_assoc]
  rw [cnot,cnot,p L,p L,p K,change_here (mask_below hu fit),←change_join,
    change_commute L K,change_commute K K]

private theorem col_low {W L j f u : ℕ} (low : j+f ≤ L) (hu : u<2^f) (K t : ℕ) :
    cnot W K L (update j u t) = update j u (cnot W K L t) := by
  rw [cnot,cnot,change_other hu (Or.inl low),change_commute]

theorem sandwich_pull_row {W L H slots f r j : ℕ}
    (hw : W = slots * f) (hr : r < slots) (hL : j + 2*f ≤ L)
    (hH : j + 2*f ≤ H) (hap : Apart W L H) :
    sandwich W L H (pull (translate f j (L+r*f) (H+r*f))) =
      R f j (L+r*f) (H+r*f) := by
  have fit : r*f+f ≤ W := by
    rw [hw,←Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hr
  let a := L+r*f
  let b := H+r*f
  have ha : j+2*f ≤ a := hL.trans (Nat.le_add_right ..)
  have hb : j+2*f ≤ b := hH.trans (Nat.le_add_right ..)
  have sep : Apart f a b := by unfold Apart a b; unfold Apart at hap; omega
  rw [sandwich,col_local fit hL hap]
  symm
  apply LinearMap.ext
  intro x
  funext t
  let w := cnot W H L t
  let z := field f a t ^^^ field f b t
  have Wb : field f b w = z := (col_read fit L H t).trans (Nat.xor_comm ..)
  have P (u : ℕ) (hu : u<2^f) :
      translate f j a b (update a (field f a w ^^^ u) w) =
        update a (field f a w ^^^ u) (update (j+f) u (update j z w)) := by
    rw [translate,Slab.field_change hu,change_other
      (Nat.xor_lt_two_pow (field_lt ..) hu) sep,Wb,change_commute j a,change_commute (j+f) a]
  have V (u : ℕ) (hu : u<2^f) :
      field f a (update (j+f) u (update j z w)) = field f a w := by
    rw [change_other hu (Or.inl (by omega : j+f+f≤a)),
      change_other (Nat.xor_lt_two_pow (field_lt ..) (field_lt ..)) (Or.inl (by omega : j+f≤a))]
  change R f j a b x t = box f a (pull (translate f j a b)) (pull (cnot W H L) x) w
  rw [R_kernel ha hb,box_entry _ _ _ _ _ _ P V,sum_comm]
  refine congrArg _ (sum_congr rfl fun v hv => sum_congr rfl fun u hu => ?_)
  rw [chi_swap f v u]
  change _ * x _ = _ * x (cnot W H L (update (L+r*f) u (update (j+f) v (update j z w))))
  have cw : cnot W H L w = t := by
    unfold w cnot
    rw [change_other (field_lt ..) hap.symm,change_twice]
  have hz : z < 2^f := Nat.xor_lt_two_pow (field_lt ..) (field_lt ..)
  rw [col_push fit (mem_range.mp hu),col_low (by omega : j+f+f≤L) (mem_range.mp hv),
    col_low (by omega : j+f≤L) hz,cw]
  change _ * x _ = _ * x (update b u (update a u (update (j+f) v (update j z t))))
  rw [change_commute b a,change_commute b (j+f),change_commute a (j+f)]

end
end Pro8.Label

namespace Pro8.Label
open Finset Pro8.JointSelector Pro8.ListCode64 Pro8.Bare
open Pro8.ChargedChart (width)
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
universe u

def spread (a f o n d δ : ℕ) (u : Route) (dual raw : Bool) : Op :=
  ∑ j ∈ range n, gate a (base a f) (o+j) d δ *
    (if raw then rawLink a f (o+j) d δ u dual else linkGate a f (o+j) d δ u dual) *
    bias a f (o+j) dual

theorem spread_groups {a o n : ℕ} (h : o+n≤slots a) (f : ℕ) (u : Route) (dual : Bool) :
    ∑ j ∈ range n, group a f (o+j) u dual =
      ∑ d ∈ range 64, ∑ δ ∈ range 64, spread a f o n d δ u dual false := by
  calc
    _ = ∑ j ∈ range n, bulk a f (o+j) u dual * bias a f (o+j) dual :=
      sum_congr rfl fun j hj => group_eq ((Nat.add_lt_add_left (mem_range.mp hj) _).trans_le h) f u dual
    _ = _ := by
      simp only [bulk,sum_mul,spread,Bool.false_eq_true,ite_false]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

theorem covered_link {a j d δ : ℕ} (ha : 0<a) (hj : j<slots a)
    (f : ℕ) (u : Route) (dual : Bool) (hd : d<64) (hδ : δ<64)
    (ne : start u d (d ^^^ δ) ≠ stop u d (d ^^^ δ)) :
    sandwich (slots a*f) (cell a f 0 (start u d (d ^^^ δ))) (cell a f 0 (stop u d (d ^^^ δ)))
      (rawLink a f j d δ u dual) = linkGate a f j d δ u dual := by
  have fit : base a f ≤ plane a f j dual := (Nat.le_add_right ..).trans (plane_low ..)
  have e := limits u hd (small_xor hd hδ)
  simp only [rawLink,rawFamily,linkGate,family,poles,decide_eq_true ne,ite_true,sandwich_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sandwich_tag ((column_fit e.1 f).trans fit) ((column_fit e.2 f).trans fit),
    cell_shift a f j (start ..),cell_shift a f j (stop ..)]
  have sm := Nat.mod_lt i (query_pos ha)
  rw [home,sandwich_pull_row rfl hj (before sm f 0 _) (before sm f 0 _) (columns a f
    (Nat.zero_lt_of_lt hj) ne)]

variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.T} {K A F O D wu sf : ι → ℕ} {d δ : ℕ}
local notation "B0" => antimix mode bank head
local notation "Run" => MixedLifts.Executes mode cl bank (fun i => 2^K i) (hdr := hdr) head
local notation "Signed" => CliffordCNOT.Signed mode cl bank (fun i => width (A i)) (fun i _ => sf i)
local notation "Wide" => Slab.Walsh mode cl bank (fun i => slots (A i)*F i) wu
local notation "Y" => (fun i => Slab.rows (K i) (width (A i))*sf i)
local notation "X" => (fun i => Slab.rows (K i) (slots (A i)*F i)*wu i)

theorem spread_raw (q : Cache B0 A K F) (ho : (B0).FreeWord O) (hn : (B0).FreeWord D)
    (fit : ∀ i, O i+D i≤slots (A i)) (u : Route) (dual : Bool)
    (hd : d<64) (hδ : δ<64) (signed : Signed) :
    Run (fun i => spread (A i) (F i) (O i) (D i) d δ u dual true)
      (fun i => 2^K i+D i*(42*2^K i+2^K i+1)) (fun i => D i*(10*Y i)) := by
  let E := FreeReads.scan B0 D
  let K' := bank.comap (During.i (n := D))
  let y (t : During D) := (head t.i,t.j)
  have q' : Cache (antimix mode K' (s := p hdr w) y)
      (fun t => A t.i) (fun t => K t.i) (fun t => F t.i) := q.lift E
  have hs : CliffordCNOT.Signed mode cl K' (fun t => width (A t.i)) (fun t _ => sf t.i) := by
    obtain ⟨code,m,h⟩ := signed
    exact ⟨code,m,fun t => h t.i⟩
  have hr := (ho.transfer E).add (scanIndex hn)
  have h (t : During D) : O t.i+t.j<slots (A t.i) :=
    (Nat.add_lt_add_left t.hj _).trans_le (fit t.i)
  have link := raw_link_paid q' hr h hd hδ u dual hs
  have bit := gate_paid (cl := cl) q'.kit.tools q'.degree q'.offset hr
    (fun i => (q'.label_fit i).trans (Nat.sub_le ..)) h d δ hδ
  have b := bias_paid (cl := cl) q' hr dual
  have out := CodedOrbit.compose (CodedOrbit.compose bit link) b
  exact dynamic_sum (F := fun i j => gate (A i) (base (A i) (F i)) (O i+j) d δ *
      rawLink (A i) (F i) (O i+j) d δ u dual * bias (A i) (F i) (O i+j) dual)
    (W := fun i => 42*2^K i) (Z := fun i => 10*Y i) q.kit.hw hn
    (out.mono (fun _ => by dsimp; omega) (fun _ => by simp))

theorem spread_paid (q : Cache B0 A K F) (ho : (B0).FreeWord O) (hn : (B0).FreeWord D)
    (fit : ∀ i, O i+D i≤slots (A i)) (u : Route) (dual : Bool)
    (wide : Wide) (signed : Signed) (hd : d<64) (hδ : δ<64) :
    Run (fun i => spread (A i) (F i) (O i) (D i) d δ u dual false)
      (fun i => 56*(D i+1)*2^K i) (fun i => 10*(D i*Y i+X i)) := by
  have act := spread_raw q ho hn fit u dual hd hδ signed
  have bill (i : ι) : 11*2^K i+(2^K i+D i*(42*2^K i+2^K i+1)) ≤ 56*(D i+1)*2^K i := by
    have h : D i ≤ D i*2^K i := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    ring_nf at h ⊢
    omega
  by_cases ne : start u d (d ^^^ δ) = stop u d (d ^^^ δ)
  · have e (i : ι) :
        spread (A i) (F i) (O i) (D i) d δ u dual false =
        spread (A i) (F i) (O i) (D i) d δ u dual true := by
      simp [spread,rawLink,linkGate,rawFamily,family,ne]
    simp only [e]
    exact act.mono (fun i => (Nat.le_add_left ..).trans (bill _)) (fun _ => by dsimp; ring_nf; omega)
  have kit : Shear.Ready B0 K (fun i => slots (A i)*F i) :=
    ⟨q.kit.hw,fun i => wide_fit (q.room i),q.length.mul q.kit.f,q.wide.fst⟩
  have e := limits u hd (small_xor hd hδ)
  have bound (i : ι) : base (A i) (F i) ≤ K i :=
    (Nat.le_add_right ..).trans ((q.label_fit i).trans (Nat.sub_le ..))
  have run := Bare.chart_paid kit q.wide.snd (q.cell_at (.wc 0) (start u d (d ^^^ δ)))
    (q.cell_at (.wc 0) (stop u d (d ^^^ δ))) (fun i => (column_fit e.1 _).trans (bound i))
    (fun i => (column_fit e.2 _).trans (bound i)) wide act
  have eq (i : ι) :
      spread (A i) (F i) (O i) (D i) d δ u dual false =
        sandwich (slots (A i)*F i) (cell (A i) (F i) 0 (start u d (d ^^^ δ)))
          (cell (A i) (F i) 0 (stop u d (d ^^^ δ)))
          (spread (A i) (F i) (O i) (D i) d δ u dual true) := by
    simp only [spread,Bool.false_eq_true,ite_false,ite_true,sandwich_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [cover_outer (column_fit e.1 _) (column_fit e.2 _),
      covered_link (q.positive i) ((Nat.add_lt_add_left (mem_range.mp hj) _).trans_le (fit i))
        (F i) u dual hd hδ ne]
  simp only [eq]
  exact run.mono (fun _ => bill _) (fun _ => by dsimp; ring_nf; omega)

end
end Pro8.Label

namespace Pro8.Label
open Finset Pro8.JointSelector Pro8.ListCode64
open Pro8.ChargedChart (width)
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
universe u

def sheet (a N U : ℕ) := 2^20*((slots a+1)*N+U)

def Panel (mode : Bool) (cl : Paint) {ι : Type u} {r : Port} (bank : Bank r ι)
    {hdr : Ty} (head : ι → hdr.T) (A K F U V sf : ι → ℕ) : Prop :=
  ∀ {O D : ι → ℕ}, (antimix mode bank head).FreeWord O → (antimix mode bank head).FreeWord D →
    (∀ i, O i+D i≤slots (A i)) → ∀ (u : Route) (dual : Bool) (d δ : ℕ), d<64 → δ<64 →
      MixedLifts.Executes mode cl bank (fun i => 2^K i) (hdr := hdr) head
        (fun i => spread (A i) (F i) (O i) (D i) d δ u dual false)
        (fun i => 4*U i+200*(slots (A i)+1)*2^K i)
        (fun i => 10*V i+30*D i*(Slab.rows (K i) (width (A i))*sf i))

variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.T} {K A F O D U V wu sf : ι → ℕ}
local notation "B0" => antimix mode bank head
local notation "Run" => MixedLifts.Executes mode cl bank (fun i => 2^K i) (hdr := hdr) head
local notation "Signed" => CliffordCNOT.Signed mode cl bank (fun i => width (A i)) (fun i _ => sf i)
local notation "Wide" => Slab.Walsh mode cl bank (fun i => slots (A i)*F i) wu
local notation "Y" => (fun i => Slab.rows (K i) (width (A i))*sf i)
local notation "X" => (fun i => Slab.rows (K i) (slots (A i)*F i)*wu i)

theorem panel_wide (q : Cache B0 A K F) (wide : Wide) (signed : Signed) :
    Panel mode cl bank head A K F (fun _ => 0) X sf := by
  intro O D ho hn fit u dual d δ hd hδ
  refine (spread_paid q ho hn fit u dual wide signed hd hδ).mono ?_ ?_
  · intro i
    simp only [mul_zero,zero_add]
    have h : D i.1 ≤ slots (A i.1) := (Nat.le_add_left ..).trans (fit i.1)
    gcongr; decide
  · intro i
    dsimp
    ring_nf
    omega

theorem sheet_work (a N U : ℕ) :
    N+64*(N+64*(4*U+200*(slots a+1)*N+N)+N) ≤ sheet a N U := by
  unfold sheet
  ring_nf
  omega

theorem sheet_fee {a d : ℕ} (hd : d≤slots a) (y V : ℕ) :
    64*(64*(10*V+30*d*y)) ≤ sheet a y V := by
  have h := Nat.mul_le_mul_right y hd
  unfold sheet
  ring_nf at h ⊢
  omega

theorem column_interval (q : Cache B0 A K F) (ho : (B0).FreeWord O) (hn : (B0).FreeWord D)
    (fit : ∀ i, O i+D i≤slots (A i)) (u : Route) (dual : Bool)
    (panel : Panel mode cl bank head A K F U V sf) :
    Run (fun i => ∑ j ∈ range (D i), group (A i) (F i) (O i+j) u dual)
      (fun i => sheet (A i) (2^K i) (U i)) (fun i => sheet (A i) (Y i) (V i)) := by
  have row (d : ℕ) (hd : d<64) :=
    fixed_sum (F := fun i δ => spread (A i) (F i) (O i) (D i) d δ u dual false) q.kit.hw 64
      (fun δ hδ => panel ho hn fit u dual d δ hd hδ)
  have res := fixed_sum (F := fun i d => ∑ δ ∈ range 64, spread (A i) (F i) (O i) (D i) d δ u dual false) q.kit.hw 64 row
  simp only [fun i => spread_groups (fit i) (F i) u dual]
  exact res.mono (fun _ => sheet_work ..)
    (fun i => sheet_fee ((Nat.le_add_left ..).trans (fit i.1)) _ _)

end
end Pro8.Label


section


namespace Pro8.Label
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector Pro8.ListCode64 Pro8.Orbit
open Pro8.ChargedChart (width)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
universe u

def count (a : ℕ) := slots a-1

theorem count_eq {a : ℕ} (ha : 0<a) : count a+1=slots a := by
  unfold count slots
  omega

variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.T} {K A F U V sf : ι → ℕ}
  {L : ι → Coeff} {Z : ι → Gains}

local notation "B0" => antimix mode bank head
local notation "Run" => MixedLifts.Executes mode cl bank (fun i => 2^K i) (hdr := hdr) head
local notation "Signed" => CliffordCNOT.Signed mode cl bank (fun i => width (A i)) (fun i _ => sf i)
local notation "RunPanel" => Panel mode cl bank head A K F U V sf
local notation "Y" => (fun i => Slab.rows (K i) (width (A i))*sf i)
local notation "Lam" => (fun i => K i-A i)

def Source (b : Bench mode ι) (A K : ι → ℕ) (L : ι → Coeff) (Z : ι → Gains) :=
  Lookup b (fun i => width (A i)) K sc
    (fun i j t => markerGain (A i) (L i) (Z i) j (t/2^(K i-A i)))

theorem Cache.fits {b : Bench mode ι} (q : Cache b A K F) (i : ι) :
    roof (A i) (F i)≤K i-A i := (bits_fit (q.room i)).2.2.1

def routePath (q : Cache B0 A K F) (u : Route) (L : ι → Coeff) (Z : ι → Gains) (i : ι) :=
  path (count_eq (q.positive i)) (q.fits i) u (L i) (Z i)

theorem marker_paid (q : Cache B0 A K F) (u : Route)
    (src : Source B0 A K L Z) (signed : Signed) :
    Run (fun i => (routePath q u L Z i).marker)
      (fun i => 17*2^K i) (fun i => 4*(Slab.rows (K i) (width (A i))*sf i)) := by
  let M i := plane (A i) (F i) 0 false
  let N i := width (A i)
  have hi := Motion.paid (G := fun i => Motion.idle (M i) (N i))
    (Z := fun i => markerGain (A i) (L i) (Z i)) q.kit.tools
    (q.plane_word (.wc 0) false) q.extent (fun i => plane_fit (q.room i) 0 false)
    (fun _ => Nat.sub_le ..) (Motion.idle_paid B0 M N K) src signed false
  have lo := bias_paid (cl := cl) q (.wc 0) false
  have e (i : ι) := signal_eq (count_eq (q.positive i)) (q.fits i) (L i) (Z i) u
  simp only [routePath,e]
  exact (CodedOrbit.compose hi lo).mono (fun _ => by dsimp; omega) (fun _ => by simp [N])

theorem finish_paid (q : Cache B0 A K F) (u : Route) (L : ι → Coeff) (Z : ι → Gains)
    (panel : RunPanel) :
    Run (fun i => JordanProduct.finish (routePath q u L Z i).chart)
      (fun i => sheet (A i) (2^K i) (U i)) (fun i => sheet (A i) (Y i) (V i)) := by
  have e (i : ι) : JordanProduct.finish (routePath q u L Z i).chart =
      group (A i) (F i) (count (A i)) u false :=
    group_finish (count_eq (q.positive i)) (q.fits i) u (L i) (Z i)
  have h := column_interval q (O:=fun i => count (A i)) (q.length.sub (.wc 1))
    (.wc 1) (fun i => (count_eq (q.positive i)).le) u false panel
  simpa only [e,sum_range_one,Nat.add_zero] using h

theorem earlier_paid (q : Cache B0 A K F) (u : Route) (L : ι → Coeff) (Z : ι → Gains)
    (panel : RunPanel) :
    Run (fun i => (routePath q u L Z i).earlier)
      (fun i => sheet (A i) (2^K i) (U i)) (fun i => sheet (A i) (Y i) (V i)) := by
  have e (i : ι) : (routePath q u L Z i).earlier =
      ∑ r ∈ range (count (A i)), group (A i) (F i) r u true := by
    exact sum_congr rfl fun r _ => group_stage (count_eq (q.positive i)) (q.fits i) r u (L i) (Z i)
  have h := column_interval q (.wc 0) (D:=fun i => count (A i)) (q.length.sub (.wc 1))
    (fun i => by rw [Nat.zero_add]; exact Nat.sub_le ..) u true panel
  simpa only [e,Nat.zero_add] using h

end
end Pro8.Label

end

section


namespace Pro8.Label
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector Pro8.ListCode64 Pro8.JordanTape
open Pro8.ChargedChart (width)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
universe u

def allowance (a N U : ℕ) := 2^29*(a+1)*((a+1)*N+U)

theorem account_work (a d N U : ℕ) (hd : d≤6*a) (hN : 0<N) :
    pairWork d N (sheet a N U) (17*N) (sheet a N U) + (d+1) + N ≤
      allowance a N U := by
  have h : pairWork d N (sheet a N U) (17*N) (sheet a N U) + (d+1) + N ≤
      pairWork (6*a) N (sheet a N U) (17*N) (sheet a N U) + (6*a+1) + N := by
    unfold pairWork scanWork
    gcongr
  apply h.trans
  cases N with
  | zero => omega
  | succ m =>
    unfold pairWork scanWork allowance sheet slots
    ring_nf
    omega

theorem account_fee (a d Y V : ℕ) (hd : d≤6*a) :
    pairFee d (sheet a Y V) (4*Y) (sheet a Y V) ≤ allowance a Y V := by
  have p : pairFee d (sheet a Y V) (4*Y) (sheet a Y V) ≤
      pairFee (6*a) (sheet a Y V) (4*Y) (sheet a Y V) := by unfold pairFee; gcongr
  apply p.trans
  unfold pairFee allowance sheet slots
  ring_nf
  omega

variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.T} {K A F U V sf : ι → ℕ}
  {L : ι → Coeff} {Z : ι → Gains}

local notation "B0" => antimix mode bank head
local notation "Run" => MixedLifts.Executes mode cl bank (fun i => 2^K i) (hdr := hdr) head
local notation "Signed" => CliffordCNOT.Signed mode cl bank (fun i => width (A i)) (fun i _ => sf i)
local notation "RunPanel" => Panel mode cl bank head A K F U V sf
local notation "Y" => (fun i => Slab.rows (K i) (width (A i))*sf i)

theorem select_paid (q : Cache B0 A K F) (u : Route) (src : Source B0 A K L Z)
    (panel : RunPanel) (signed : Signed) :
    Run (fun i => select (A i) (F i) (K i-A i) u (L i) (Z i))
      (fun i => allowance (A i) (2^K i) (U i)) (fun i => allowance (A i) (Y i) (V i)) := by
  let t := routePath q u L Z
  have depth : (B0).FreeWord (fun i => (t i).depth) := q.length.sub (.wc 1)
  have h := chargeProgram t (earlier_paid q u L Z panel)
    (marker_paid q u src signed) (finish_paid q u L Z panel) q.kit.hw depth.small
  have head' : (B0).Moves (fun _ => 0) (p w hdr) (fun i => ((t i).depth,head i)) :=
    depth.toMoves.pair Can.id
  have z := MixedLifts.Executes.header h head'
  have e (i : ι) : (t i).output = select (A i) (F i) (K i-A i) u (L i) (Z i) :=
    path_output (count_eq (q.positive i)) (q.fits i) u (L i) (Z i)
  simp only [e,zero_add] at z
  refine z.mono (fun i => ?_) (fun i => ?_)
  · exact account_work (A i.1) (count (A i.1)) _ _ (Nat.sub_le ..) (Nat.two_pow_pos _)
  · exact account_fee (A i.1) (count (A i.1)) _ _ (Nat.sub_le ..)

end
end Pro8.Label

end

section


namespace Pro8.Label
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector Pro8.ListCode64 Pro8.Orbit
open Pro8.ChargedChart (width)
noncomputable section
set_option maxHeartbeats 1700000
universe u v

def stamps (a : ℕ) := Tape.tab (queries a) fun i => ((i+1:ℕ):ℂ)
abbrev catalogTy := p packetTy (p menuTy (p masksTy (a sc)))
def catalog (a : ℕ) : catalogTy.T := (packet a,menu a,masksTable a,stamps a)

theorem catalog_paid (mode : Bool) : PolyCan mode volume volume w catalogTy id catalog := by
  let b : Bench mode ℕ := ⟨volume,w,id⟩
  have q : Params b id :=
    ⟨⟨PolyCan.id,(Small.self volume).mono param_bound⟩,Small.self volume⟩
  have z : b.Computes (a sc) stamps :=
    tab (t := sc) q.count (fun _ i => ((i+1:ℕ):ℂ))
      (scalarWord ((scanIndex q.count).add (.wc 1)))
  exact (packet_paid mode).pair ((menu_paid mode).pair ((masks_paid mode).pair z))

def driver (on : Bool) (a m : ℕ) : Gains := if on then prefixGain m else masksAt a

variable {ι : Type u} {κ : Type v} {mode : Bool} {b : Bench mode ι}
  {A K F M X J : ι → ℕ} {d : Bench mode κ} {φ : κ → ι}

structure Installed (b : Bench mode ι) (A K F M : ι → ℕ) : Prop extends Cache b A K F where
  size : b.FreeWord M
  tables : b.Moves (fun _ => 0) catalogTy (fun i => catalog (A i))

theorem top_bound {a k t : ℕ} (ha : a≤k) (ht : t<2^k) : t/2^(k-a)<2^a := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),←pow_add,Nat.add_sub_of_le ha]
  exact ht

namespace Installed
variable (q : Installed b A K F M)
include q

theorem reindex (E : d.FreeReads b φ) :
    Installed d (fun i => A (φ i)) (fun i => K (φ i)) (fun i => F (φ i)) (fun i => M (φ i)) :=
  ⟨q.toCache.lift E,q.size.transfer E,q.tables.transfer E⟩

theorem gain_read (hj : b.FreeWord J) (hx : b.FreeWord X)
    (bj : ∀ i, J i<queries (A i)) (bx : ∀ i, X i<2^A i) (on : Bool) :
    b.Moves (fun _ => 0) sc (fun i => driver on (A i) (M i) (J i) (X i)) := by
  cases on
  · exact masks_read q.tables.snd.snd.fst hj hx bj bx
  · exact ((hj.cmp q.size).toMoves.branch Can.zero Can.one).congr fun i => by
      by_cases p : J i<M i <;> simp [driver,prefixGain,p]

theorem stamp_read (hj : b.FreeWord J) (bj : ∀ i, J i<queries (A i)) (m : Bool) :
    b.Moves (fun _ => 0) sc (fun i => stamp m (J i)) := by
  cases m
  · exact Can.one
  · exact Can.pick (t := sc) (n := fun i => queries (A i))
      (fun _ j => ((j+1:ℕ):ℂ)) q.tables.snd.snd.snd hj.toMoves bj

theorem coded_source (m : Bool) :
    Source b A K (fun i => weightCode (A i) m) (fun _ => unitGain) := by
  let W i := width (A i)
  let d := Motion.probe b W K
  let E := Motion.probe_reads b W K
  have p := q.reindex E
  have j := Motion.probe_index q.extent K
  have z := p.stamp_read (j.residue p.count) (fun _ => Nat.mod_lt _ (query_pos (p.positive _))) m
  have x := p.filter (j.div p.count) (fun t => slot_rank t.2.1)
  exact ((x.snd.mul z).mul Can.one).congr fun _ => rfl

theorem free_source (on : Bool) :
    Source b A K (fun i => freeCode (A i)) (fun i => driver on (A i) (M i)) := by
  let W i := width (A i)
  let E := Motion.probe_reads b W K
  have p := q.reindex E
  have j := Motion.probe_index q.extent K
  have h := menu_interpolation p.tables.snd.fst (j.div p.count)
    (fun t => Nat.le_of_lt_succ (slot_rank t.2.1))
  have x := (Motion.probe_input W q.kit.hw).div
    (p.kit.tools.power p.tail (fun _ => Nat.sub_le ..))
  have z := p.gain_read (j.residue p.count) x (fun _ => Nat.mod_lt _ (query_pos (p.positive _)))
    (fun t => top_bound (bits_fit (p.room t)).2.2.2 t.2.2) on
  exact h.mul z

end Installed
end
end Pro8.Label

end

section


namespace Pro8.Label
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector Pro8.ListCode64
open Pro8.ChargedChart (width diag)
noncomputable section
set_option maxHeartbeats 1600000
universe u

variable {ι : Type u} {mode : Bool} {b : Bench mode ι}
  {K A F M X : ι → ℕ}

theorem pick_read {t : Ty} {z : ι → t.T × t.T}
    (h : b.Moves (fun _ => 0) (p t t) z) (q : Bool) :
    b.Moves (fun _ => 0) t (fun i => pick q (z i)) := by
  cases q
  · exact h.fst
  · exact h.snd

def coefficientAt (a f : ℕ) (back lane side : Bool) (t : ℕ) :=
  pick side (pick lane (matrixAt a (label a (base a f) t) back))

theorem Cache.decoder_read (q : Cache b A K F) (hx : b.FreeWord X) (back lane side : Bool) :
    b.Moves (fun _ => 0) sc (fun i => coefficientAt (A i) (F i) back lane side (X i)) := by
  have h := (q.metadata (q.read_label hx) (fun _ => bounded ..)).snd
  have m : b.Moves (fun _ => 0) matTy
      (fun i => matrixAt (A i) (label (A i) (base (A i) (F i)) (X i)) back) := by
    cases back
    · exact h
    · exact (h.fst.fst.pair h.snd.fst).pair (h.fst.snd.pair h.snd.snd)
  exact pick_read (pick_read m lane) side

theorem Installed.middle_gain (q : Installed b A K F M)
    (hx : b.FreeWord X) (h : ∀ i, X i<2^K i) (on lane : Bool) :
    b.Moves (fun _ => 0) sc
      (fun i => amount (A i) (F i) (K i-A i) (driver on (A i) (M i)) lane (X i)) := by
  have y := q.read_label hx
  have j := (q.id_word y (fun _ => bounded ..) lane).sub (.wc 1)
  have a := menu_multiplier q.tables.snd.fst y (fun _ => bounded ..) lane
  have t := hx.div (q.kit.tools.power q.tail (fun _ => Nat.sub_le ..))
  have p (i : ι) :
      wanted (A i) (label (A i) (base (A i) (F i)) (X i)) lane-1<queries (A i) := by
    have := wanted_le (A i) (label (A i) (base (A i) (F i)) (X i)) lane
    have := query_pos (q.positive i)
    omega
  exact a.mul (q.gain_read j t p (fun i => top_bound (bits_fit (q.room i)).2.2.2 (h i)) on)

theorem Cache.position_word (q : Cache b A K F)
    (hx : b.FreeWord X) (lane : Bool) :
    b.FreeWord (fun i => position (A i) (F i) lane (X i)) :=
  ((WordIn.wc 2).mul q.kit.f).mul ((q.id_word (q.read_label hx) (fun _ => bounded ..) lane).sub (.wc 1))

variable {cl : Paint} {r : Port} {bank : Bank r ι} {hdr : Ty} {head : ι → hdr.T}
  {wf sf W Z : ι → ℕ} {P : ι → Bool → Op} {G : ι → JointSelector.Line}

local notation "B0" => antimix mode bank head
local notation "N" => (fun i => 2^K i)
local notation "Run" => MixedLifts.Executes mode cl bank N (hdr := hdr) head

theorem column_pass (hw : Small bank.B N)
    (h : ((B0).scan N).Moves (fun _ => 0) sc (fun t => G t.i t.j)) :
    Run (fun i => diag (G i)) N (fun _ => 0) := by
  have x : ((B0).scan N).FreeWord During.j := ⟨PolyCan.second,hw.during⟩
  exact Bare.onePass (pos := fun _ t => t) (gain := G) hw x h (fun _ _ ht => ht)
    (fun _ _ _ => rfl)

theorem combine_paid (q : Cache B0 A K F) (back lane : Bool)
    (h : ∀ s, Run (fun i => P i s) W Z) :
    Run (fun i => combine (A i) (base (A i) (F i)) back (P i) lane)
      (fun i => 2*W i+3*2^K i) (fun i => 2*Z i) := by
  have x : ((B0).scan N).FreeWord During.j := ⟨PolyCan.second,q.kit.hw.during⟩
  have d := q.lift (FreeReads.scan B0 N)
  have z (s : Bool) := CodedOrbit.compose
    (column_pass (cl := cl) (G := fun i => coefficientAt (A i) (F i) back lane s)
      q.kit.hw (d.decoder_read x back lane s)) (h s)
  exact (add_paid q.kit.hw (z false) (z true)).mono
    (fun _ => by dsimp; omega) (fun _ => by dsimp; omega)

theorem private_paid (q : Cache B0 A K F) (lane : Bool)
    (walsh : Slab.Walsh mode cl bank F wf) :
    Run (fun i => Bare.selectK (F i) (position (A i) (F i) lane))
      (fun i => 12*2^K i) (fun i => 2*(Slab.rows (K i) (F i)*wf i)) := by
  have x : ((B0).scan N).FreeWord During.j := ⟨PolyCan.second,q.kit.hw.during⟩
  have small (i : ι) : foot (A i) (F i) + F i ≤ K i := by
    have h := cell_fit (show 0<slots (A i) by have := q.positive i; unfold slots; omega)
      (d := 0) (by decide) (F i)
    have e : base (A i) (F i) ≤ K i := (Nat.le_add_right ..).trans
      ((q.label_fit i).trans (Nat.sub_le ..))
    simpa [cell] using h.trans e
  exact Bare.chosen_ready q.kit q.scalar q.feet small
    ((q.lift (FreeReads.scan B0 N)).position_word x lane)
    (fun i => chosen_fit (q.positive i) (F i) lane) walsh

theorem amount_paid (q : Installed B0 A K F M) (on lane : Bool) :
    Run (fun i => diag (amount (A i) (F i) (K i-A i) (driver on (A i) (M i)) lane))
      N (fun _ => 0) := by
  have x : ((B0).scan N).FreeWord During.j := ⟨PolyCan.second,q.kit.hw.during⟩
  exact column_pass (G := fun i => amount (A i) (F i) (K i-A i) (driver on (A i) (M i)) lane)
    q.kit.hw ((q.reindex (FreeReads.scan B0 N)).middle_gain x (fun t => t.hj) on lane)

end
end Pro8.Label

end

section


namespace Pro8.Label
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector Pro8.ListCode64
open Pro8.ChargedChart (width)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
universe u

variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.T} {K A F M wf U V sf : ι → ℕ}

local notation "B0" => antimix mode bank head
local notation "Run" => MixedLifts.Executes mode cl bank (fun i => 2^K i) (hdr := hdr) head
local notation "Signed" => CliffordCNOT.Signed mode cl bank (fun i => width (A i)) (fun (i : ι) (_ : Tape ℂ) => sf i)
local notation "Walsh" => Slab.Walsh mode cl bank F wf
local notation "RunPanel" => Panel mode cl bank head A K F U V sf
local notation "Y" => (fun i => Slab.rows (K i) (width (A i))*sf i)
local notation "Dense" => (fun i => Slab.rows (K i) (F i)*wf i)
local notation "PathWork" => (fun i => allowance (A i) (2^K i) (U i))
local notation "Toll" => (fun i => allowance (A i) (Y i) (V i))

theorem code_paid (q : Installed B0 A K F M) (panel : RunPanel) (signed : Signed)
    (back moment : Bool) :
    Run (fun i => codePath (A i) (F i) (K i-A i) back moment) PathWork Toll :=
  select_paid q.toCache (.coded back) (q.coded_source moment) panel signed

theorem complement_paid (q : Installed B0 A K F M) (panel : RunPanel) (signed : Signed)
    (on : Bool) :
    Run (fun i => complement (A i) (F i) (K i-A i) (driver on (A i) (M i))) PathWork Toll :=
  select_paid q.toCache .free (q.free_source on) panel signed

theorem forward_paid (q : Installed B0 A K F M) (panel : RunPanel) (signed : Signed)
    (lane : Bool) :
    Run (fun i => forward (A i) (F i) (K i-A i) lane)
      (fun i => 2*PathWork i+3*2^K i) (fun i => 2*Toll i) :=
  combine_paid (P := fun i => codePath (A i) (F i) (K i-A i) false)
    q.toCache false lane (code_paid q panel signed false)

theorem middle_paid (q : Installed B0 A K F M) (walsh : Walsh) (panel : RunPanel) (signed : Signed)
    (on lane : Bool) :
    Run (fun i => middle (A i) (F i) (K i-A i) (driver on (A i) (M i)) lane)
      (fun i => 2*PathWork i+16*2^K i) (fun i => 2*Toll i+2*Dense i) := by
  have x := forward_paid q panel signed lane
  have y := private_paid q.toCache lane walsh
  have z := amount_paid (cl := cl) q on lane
  exact (CodedOrbit.compose z (CodedOrbit.compose y x)).mono
    (fun _ => by dsimp; omega) (fun _ => by simp)

theorem back_paid (q : Installed B0 A K F M) (walsh : Walsh) (panel : RunPanel) (signed : Signed)
    (on lane : Bool) :
    Run (fun i => back (A i) (F i) (K i-A i) (driver on (A i) (M i)) lane)
      (fun i => 4*PathWork i+35*2^K i) (fun i => 4*Toll i+4*Dense i) := by
  have h := combine_paid
    (P := fun i => middle (A i) (F i) (K i-A i) (driver on (A i) (M i)))
    q.toCache true lane (middle_paid q walsh panel signed on)
  exact h.mono (fun _ => by dsimp; omega) (fun _ => by dsimp; omega)

theorem charge_paid (q : Installed B0 A K F M) (walsh : Walsh) (panel : RunPanel) (signed : Signed)
    (on : Bool) :
    Run (fun i => charge (A i) (F i) (K i-A i) (driver on (A i) (M i)))
      (fun i => 10*PathWork i+71*2^K i) (fun i => 10*Toll i+8*Dense i) := by
  have lane (m : Bool) := CodedOrbit.compose (code_paid q panel signed true m)
    (back_paid q walsh panel signed on m)
  exact (add_paid q.kit.hw (lane false) (lane true)).mono
    (fun _ => by dsimp; omega) (fun _ => by dsimp; omega)

theorem invoice (q : Installed B0 A K F M) (walsh : Walsh) (panel : RunPanel) (signed : Signed)
    (on : Bool) (bound : ∀ i, M i≤queries (A i)) :
    Run (fun i => if on then Bare.T (M i) (F i) else Bare.masked (A i) (K i) (F i))
      (fun i => 11*PathWork i+72*2^K i) (fun i => 11*Toll i+8*Dense i) := by
  have e (i : ι) :
      (if on then Bare.T (M i) (F i) else Bare.masked (A i) (K i) (F i)) =
        charge (A i) (F i) (K i-A i) (driver on (A i) (M i)) +
          complement (A i) (F i) (K i-A i) (driver on (A i) (M i)) := by
    cases on
    · exact (masked_balance (q.label_fit i)).symm
    · exact (plain_balance (q.label_fit i) (bound i)).symm
  simp only [e]
  exact (add_paid q.kit.hw (charge_paid q walsh panel signed on) (complement_paid q panel signed on)).mono
    (fun _ => by dsimp; omega) (fun _ => by dsimp; omega)

end
end Pro8.Label

end

section

namespace Pro8.Label
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.ListCode64
open Pro8.ChargedChart (width)
noncomputable section
universe u

theorem precompute (mode : Bool) :
    ∃ D : ℕ, 1≤D ∧ ∀ {ι : Type u} {b : Bench mode ι} (A K F M : ι → ℕ),
      Small b.size (fun i => 2^K i) → b.FreeWord A → b.FreeWord K → b.FreeWord F →
      b.FreeWord M → (∀ i, 0<A i) → (∀ i, 4*F i≤K i) →
      (∀ i, roof (A i) (F i)+2*width (A i)≤K i-A i) →
      ∃ (s : Ty) (h : ι → s.T), b.Moves (fun i => 2^K i + (volume (A i)+2)^D) s h ∧
        (Bench.mk b.size s h : Bench mode ι).FreeReads b id ∧
        Installed (Bench.mk b.size s h : Bench mode ι) A K F M := by
  obtain ⟨d,make⟩ := catalog_paid mode
  refine ⟨d+1,Nat.succ_pos _,?_⟩
  intro ι b A K F M hw ha hk hf hm pos fit room
  have hv : Small b.size (fun i => volume (A i)) :=
    hw.mono fun i => by
      rw [volume_binary]
      have h := bits_fit (room i)
      exact Nat.pow_le_pow_right (by decide) (by omega)
  let S := p (p Bare.cacheTy Bare.cacheTy) catalogTy
  let H (i : ι) : S.T := ((Bare.cache (K i) (F i),Bare.cache (K i) (slots (A i)*F i)),catalog (A i))
  let B := b.extend S H
  have E := FreeReads.extend (t:=S) b H
  have data : B.Moves (fun _ => 0) S H := Can.second
  have kit : Shear.Ready B K F := ⟨hw,fit,hf.transfer E,data.fst.fst.fst⟩
  have q : Cache B A K F :=
    ⟨kit,data.fst.fst.snd,data.fst.snd,data.snd.fst,ha.transfer E,hk.transfer E,pos,room⟩
  refine ⟨B.tray,B.env,?_,E,q,hm.transfer E,data.snd⟩
  have left := (Bare.cache_paid hk hf hw fit).pair
    (Bare.cache_paid hk (((WordIn.wc 6).mul ha).mul hf) hw (fun i => wide_fit (room i)))
  have right := ha.toMoves.anyCost.then_do ((make.reindex A).ambient hv)
  exact Can.id.pair ((left.mono (fun _ => Nat.le_add_right ..)).pair
    (right.mono fun i => (Small.pow_mono_degree (volume (A i)) (Nat.le_succ d)).trans
      (Nat.le_add_left ..)))

end
end Pro8.Label

end



namespace Pro8.Label
open Finset hiding diag
open Pro8.JointSelector Pro8.Shear Pro8.Bare Pro8.ListCode64
open Pro8.ChargedChart (diag width)
local notation "rswap" => Pro9.B10.Sparse.Rails.swap
open Pro9.B10.Sparse.Rails (wave wave_sq wave_swap swap_lt swap_twice polar wave_product)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

private theorem unroll (n r : ℕ) (g : ℕ → ℂ) :
    ∑ i ∈ range (2^(n+r)), g i = ∑ v ∈ range (2^r), ∑ u ∈ range (2^n), g (u+2^n*v) := by
  rw [pow_add,mul_comm]
  generalize 2^r = s
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]
    exact congrArg (_ + ·) (sum_congr rfl fun i _ => by rw [mul_comm s,add_comm])

private theorem update_join {n u : ℕ} (hu : u<2^n) (l v t : ℕ) :
    update l (u+2^n*v) t = update (l+n) v (update l u t) := by
  have e := Nat.mod_add_div (v*2^n ^^^ u) (2^n)
  rw [Nat.xor_mod_two_pow,Nat.xor_div_two_pow,Nat.mul_mod_left,Nat.mod_eq_of_lt hu,
    Nat.mul_div_cancel _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hu,Nat.zero_xor,Nat.xor_zero] at e
  rw [e,←change_join]
  simp only [update,pow_add,mul_comm (2^l) (2^n),mul_assoc]

private theorem wave_join {g m u v w : ℕ}
    (hu : u<2^(2*g*m)) (hv : v<2^g) (hw : w<2^g) :
    wave g (m+1) (u+2^(2*g*m)*(v+2^g*w)) = wave g m u * chi g v w := by
  rw [wave_product,prod_range_succ,wave_product]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    have e := Pro9.B10.Sparse.frequency_low (Tree.block_fit (f:=g) (mem_range.mp hi))
      (u+2^(2*g*m)*(v+2^g*w))
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu] at e
    exact e.symm
  · rw [Pro9.B10.Sparse.frequency,field,field,pow_add,←Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hu,zero_add,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hv,zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hw]

private def roll (m g l : ℕ) : Op :=
  ((2:ℂ)^(g*m))⁻¹ • ∑ u ∈ range (2^(2*g*m)), wave g m u • shift l u

private theorem roll_at (m g l : ℕ) (x : Line) (t : ℕ) :
    roll m g l x t =
      ((2:ℂ)^(g*m))⁻¹ * ∑ u ∈ range (2^(2*g*m)), wave g m u * x (update l u t) := by
  simp only [roll,LinearMap.smul_apply,LinearMap.sum_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

private theorem roll_next (m g l : ℕ) : roll (m+1) g l = K g (l+2*g*m) * roll m g l := by
  apply LinearMap.ext
  intro x
  funext t
  rw [roll_at,Module.End.mul_apply,K_apply,Nat.mul_succ,Nat.mul_succ,
    show 2*g*m+2*g = 2*g*m+(g+g) by omega,unroll,unroll,sum_comm]
  simp only [roll_at,pow_add,mul_inv_rev]
  rw [mul_assoc]
  refine congrArg _ ?_
  rw [mul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [mul_left_comm (chi g v w),mul_sum _ _ (chi g v w)]
  refine congrArg _ (sum_congr rfl fun u hu => ?_)
  rw [wave_join (mem_range.mp hu) (mem_range.mp hv) (mem_range.mp hw),
    update_join (mem_range.mp hu),update_join (mem_range.mp hv),
    change_commute l _,change_commute l _,mul_comm (wave ..),mul_assoc]


private def railSign (m g l : ℕ) (t : ℕ) := wave g m (field (2*g*m) l t)
private def railTurn (m g l : ℕ) (t : ℕ) :=
  let y := field (2*g*m) l t
  update l (y ^^^ rswap g m y) t
def railB (m g l : ℕ) := diag (railSign m g l) * pull (railTurn m g l)

private theorem rail_sq (m g l : ℕ) : railB m g l * railB m g l = 1 := by
  apply LinearMap.ext
  intro x
  funext t
  change railSign m g l t * (railSign m g l (railTurn m g l t) *
    x (railTurn m g l (railTurn m g l t))) = x t
  simp only [railSign,railTurn,Slab.field_change (swap_lt ..),wave_swap,
    swap_twice g m _ (field_lt ..)]
  rw [Nat.xor_comm (rswap g m _),change_twice,←mul_assoc,wave_sq,one_mul]

private theorem rail_half (m g l : ℕ) :
    railB m g l * roll m g l * diag (railSign m g l) = ((2:ℂ)^(g*m))⁻¹ • Slab.H (2*g*m) l := by
  apply LinearMap.ext
  intro x
  funext t
  change railSign m g l t * roll m g l (diag (railSign m g l) x) (railTurn m g l t) =
    ((2:ℂ)^(g*m))⁻¹ * Slab.H (2*g*m) l x t
  let y := field (2*g*m) l t
  have hy : y<2^(2*g*m) := field_lt ..
  rw [roll_at,Slab.H_apply,←xor_sum (swap_lt g m y) (fun u => wave g m u *
    diag (railSign m g l) x (update l u (railTurn m g l t))),mul_left_comm]
  refine congrArg _ ?_
  rw [mul_sum]
  refine sum_congr rfl fun v hv => ?_
  have eq : update l (v ^^^ rswap g m y) (railTurn m g l t) = update l (y ^^^ v) t := by
    change update l (v ^^^ rswap g m y) (update l (y ^^^ rswap g m y) t) = _
    rw [change_join,Nat.xor_comm y (rswap g m y),←Nat.xor_assoc,Nat.xor_assoc v,
      Nat.xor_self,Nat.xor_zero,Nat.xor_comm v y]
  rw [eq,ChargedChart.diag_apply,railSign,railSign,Slab.field_change (mem_range.mp hv),
    Nat.xor_comm v (rswap g m y),polar,wave_swap,swap_twice g m y hy]
  change wave g m y * (wave g m y * wave g m v * chi (2*g*m) y v *
    (wave g m v * x _)) = chi (2*g*m) y v * x _
  calc
    _ = wave g m y * wave g m y * (wave g m v * wave g m v) *
          chi (2*g*m) y v * x (update l (y ^^^ v) t) := by ring
    _ = _ := by rw [wave_sq,wave_sq,one_mul,one_mul]

private theorem roll_nil (g l : ℕ) : roll 0 g l = 1 := by
  apply LinearMap.ext
  intro x
  funext t
  simp [roll_at,wave,update]

private theorem roll_comm {m g l : ℕ} {A : Op}
    (away : ∀ j<m, Commute (K g (l+2*g*j)) A) : Commute (roll m g l) A := by
  induction m with
  | zero => rw [roll_nil]; exact Commute.one_left _
  | succ m ih =>
    rw [roll_next]
    exact (away _ (Nat.lt_succ_self _)).mul_left (ih fun j h => away _ (Nat.lt_succ_of_lt h))

private theorem roll_sq (m g l : ℕ) : roll m g l * roll m g l = 1 := by
  induction m with
  | zero => rw [roll_nil,one_mul]
  | succ m ih =>
    have h : Commute (roll m g l) (K g (l+2*g*m)) := roll_comm fun _ _ => K_commute ..
    rw [roll_next,←mul_assoc,mul_assoc (K ..) (roll ..),h.eq,←mul_assoc,K_square,one_mul,ih]

private theorem roll_one {m g l r : ℕ} {A : Op} (hr : r<m)
    (away : ∀ j<m, j≠r → Commute (K g (l+2*g*j)) A) :
    roll m g l * A * roll m g l = K g (l+2*g*r) * A * K g (l+2*g*r) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [roll_next]
    have c : Commute (roll m g l) (K g (l+2*g*m)) := roll_comm fun _ _ => K_commute ..
    conv_lhs => rhs; rw [←c.eq]
    rw [←mul_assoc,mul_assoc (K ..) (roll ..) A,mul_assoc (K ..)]
    by_cases h : m=r
    · subst r
      have q : Commute (roll m g l) A := roll_comm fun j hj => away _ (by omega) (by omega)
      rw [q.eq,mul_assoc A,roll_sq,mul_one]
    · have e := K_commute g (l+2*g*m) (l+2*g*r)
      rw [ih (by omega) (fun j hj => away _ (by omega)),
        ((e.mul_right (away m (by omega) h)).mul_right e).eq,mul_assoc _ (K ..) (K ..),
        K_square,mul_one]

def spine (m g l : ℕ) := ∑ j ∈ range m, K g (l+2*g*j)

private theorem one_ad {m g l r : ℕ} {A : Op} (hr : r<m)
    (away : ∀ j<m, j≠r → Commute (K g (l+2*g*j)) A) :
    Path.ad (spine m g l) A = Path.ad (K g (l+2*g*r)) A := by
  rw [Path.ad,spine,sum_mul,mul_sum,←sum_sub_distrib]
  exact sum_eq_single_of_mem r (mem_range.mpr hr)
    fun j hj h => sub_eq_zero.mpr (away j (mem_range.mp hj) h).eq

def twice (T A : Op) := A - (2:ℂ)⁻¹ • (Path.ad T)^[2] A

private theorem twice_one {m g l r : ℕ} {A : Op} (hr : r<m)
    (away : ∀ j<m, j≠r → Commute (K g (l+2*g*j)) A) :
    twice (spine m g l) A = roll m g l * A * roll m g l := by
  have e : ∀ j<m, j≠r → Commute (K g (l+2*g*j)) (Path.ad (K g (l+2*g*r)) A) := by
    intro j hj h
    have c := K_commute g (l+2*g*j) (l+2*g*r)
    have p := away j hj h
    exact (c.mul_right p).sub_right (p.mul_right c)
  rw [twice,Function.iterate_succ_apply,Function.iterate_one,one_ad hr away,one_ad hr e,
    roll_one hr away]
  have p := Path.pencil ({r} : Finset ℕ) (fun j => K g (l+2*g*j)) (fun _ => A)
    (fun _ _ => K_square ..) (fun _ _ _ _ _ => K_commute ..)
    (fun j hj i hi h => False.elim (h (by rw [mem_singleton.mp hj,mem_singleton.mp hi])))
  rw [sum_singleton,sum_singleton,sum_singleton,Function.iterate_succ_apply,Function.iterate_one,
      two_nsmul,←two_smul ℂ] at p
  rw [p,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0),sub_sub_cancel]

private theorem rail_box (m g l : ℕ) (A : Op)
    (same : Commute (diag (railSign m g l)) A)
    (locality : twice (spine m g l) A = roll m g l * A * roll m g l) :
    box (2*g*m) l A = railB m g l * twice (spine m g l) A * railB m g l := by
  let Q := ((2:ℂ)^(g*m))⁻¹ • Slab.H (2*g*m) l
  have p (Y : Op) : Q * Y * Q = box (2*g*m) l Y := by
    unfold Q
    rw [smul_mul_assoc,smul_mul_assoc,mul_smul_comm,←mul_smul,←mul_inv_rev,box]
    congr 2
    rw [←pow_add,←two_mul,←mul_assoc]
  have u : Q * Q = 1 := by simpa only [mul_one,box_one] using p 1
  have v : diag (railSign m g l) * diag (railSign m g l) = 1 := by
    apply LinearMap.ext
    intro x
    funext t
    change railSign m g l t * (railSign m g l t * x t) = x t
    rw [railSign,←mul_assoc,wave_sq,one_mul]
  have w : Q = diag (railSign m g l) * roll m g l * railB m g l := by
    calc
      _ = diag (railSign m g l) * roll m g l * railB m g l * Q * Q := by
        conv_rhs => lhs; rhs; rw [show Q = _ from (rail_half m g l).symm]
        rw [←mul_assoc,←mul_assoc,mul_assoc _ (railB ..) (railB ..),rail_sq,mul_one,
          mul_assoc _ (roll ..) (roll ..),roll_sq,mul_one,v,one_mul]
      _ = _ := by rw [mul_assoc,u,mul_one]
  rw [←p]
  conv_lhs => rhs; rw [w]
  rw [show Q = _ from (rail_half m g l).symm,locality,
    mul_assoc _ (diag ..) A,same.eq,←mul_assoc,←mul_assoc,←mul_assoc,
    mul_assoc _ (diag ..) (diag ..),v,mul_one]
  simp only [mul_assoc]

private theorem twice_sum (T : Op) (Y : ℕ → Op) (n : ℕ) :
    twice T (∑ j ∈ range n, Y j) = ∑ j ∈ range n, twice T (Y j) := by
  have e (Z : ℕ → Op) : Path.ad T (∑ j ∈ range n, Z j) = ∑ j ∈ range n, Path.ad T (Z j) := by
    simp only [Path.ad,sum_mul,mul_sum,sum_sub_distrib]
  simp only [twice,Function.iterate_succ_apply,Function.iterate_zero,
    id_eq,e,smul_sum,sum_sub_distrib]

private theorem row_comm {a f r d δ : ℕ} (u : Route) (dual : Bool) {T : Op}
    (low : Below (base a f) T)
    (step : ∀ i, Commute T (pull (translate f (home a f i)
      (cell a f r (start u d (d ^^^ δ))) (cell a f r (stop u d (d ^^^ δ)))))) :
    Commute T (gate a (base a f) r d δ * rawLink a f r d δ u dual * bias a f r dual) := by
  have h : Below (ceiling a f) T := low.mono (Nat.le_add_right ..)
  refine ((gate_commute low).mul_right ?_).mul_right (bias_low h _ _)
  unfold rawLink rawFamily poles
  refine Commute.sum_right _ _ _ fun i _ => Commute.smul_right
    (((h.mono (plane_low ..)).slab _ _ _).mul_right ?_) _
  split
  · exact step i
  · exact Commute.one_right _

private theorem avoid {g L a b : ℕ} (j : ℕ)
    (ga : L+2*g≤a ∨ a+2*g≤L) (gb : L+2*g≤b ∨ b+2*g≤L) :
    Commute (K g L) (pull (translate (2*g) j a b)) := by
  rw [packet_K]
  refine packet_left fun u hu v hv => ?_
  unfold Commute SemiconjBy
  apply LinearMap.ext
  intro x
  funext t
  refine congrArg x (show translate (2*g) j a b (privateStep g L u v t) =
    privateStep g L u v (translate (2*g) j a b t) from ?_)
  have e (c : ℕ) (w : L+2*g≤c ∨ c+2*g≤L) :
      field (2*g) c (privateStep g L u v t) = field (2*g) c t := by
    rw [privateStep,change_other hv (by omega : L+g+g≤c ∨ c+2*g≤L+g),
      change_other hu (by omega : L+g≤c ∨ c+2*g≤L)]
  rw [translate,e a ga,e b gb,privateStep,privateStep,translate,
    change_commute j (L+g),change_commute j L,
    change_commute (j+2*g) (L+g),change_commute (j+2*g) L]

private theorem outside {a g r k d δ : ℕ} (u : Route) (dual : Bool)
    (hr : r<slots a) (hk : k<slots a) (hd : d<64) (hδ : δ<64)
    (ne : start u d (d ^^^ δ) ≠ stop u d (d ^^^ δ)) (nr : k≠r) :
    Commute (K g (cell a (2*g) 0 (start u d (d ^^^ δ))+2*g*k))
      (gate a (base a (2*g)) r d δ * rawLink a (2*g) r d δ u dual * bias a (2*g) r dual) := by
  let L := cell a (2*g) 0 (start u d (d ^^^ δ))
  have col : L+slots a*(2*g)≤base a (2*g) := column_fit (limits u hd (small_xor hd hδ)).1 _
  have e : 2*g*k+2*g≤slots a*(2*g) := by rw [mul_comm (slots a)];exact Tree.block_fit hk
  change Commute (K g (L+2*g*k)) _
  refine row_comm u dual (below_K (by omega)) fun i => ?_
  rw [cell_shift a (2*g) r (start ..),cell_shift a (2*g) r (stop ..),mul_comm r]
  apply avoid
  · have h := Match.block_gap nr g
    unfold L
    omega
  · have h := columns a (2*g) (Nat.zero_lt_of_lt hr) ne
    unfold Apart at h
    have v := Tree.block_fit (f:=g) hr
    rw [mul_comm (slots a) (2*g)] at h
    unfold L
    rw [mul_comm (slots a) (2*g)] at e
    omega

private theorem dclear {a g r d δ : ℕ} (u : Route) (dual : Bool)
    (ha : 0<a) (hd : d<64) (hδ : δ<64) :
    Commute (diag (railSign (slots a) g (cell a (2*g) 0 (start u d (d ^^^ δ)))))
      (gate a (base a (2*g)) r d δ * rawLink a (2*g) r d δ u dual * bias a (2*g) r dual) := by
  let L := cell a (2*g) 0 (start u d (d ^^^ δ))
  have col : L+2*g*slots a≤base a (2*g) := by
    rw [mul_comm (2*g) (slots a)]
    exact column_fit (limits u hd (small_xor hd hδ)).1 _
  change Commute (diag (railSign (slots a) g L)) _
  apply row_comm
  · intro c hc z w
    unfold Commute SemiconjBy
    apply LinearMap.ext
    intro x
    funext t
    change railSign (slots a) g L t * (z (t/2^c) * x (update c (w (t/2^c)) t)) =
      z (t/2^c) * (railSign (slots a) g L (update c (w (t/2^c)) t) * x _)
    rw [railSign,railSign,low_field _ (col.trans hc),mul_left_comm]
  · intro i
    have v : home a (2*g) i+2*(2*g) ≤ L :=
      before (Nat.mod_lt i (query_pos ha)) _ _ _
    unfold Commute SemiconjBy
    apply LinearMap.ext
    intro x
    funext t
    let s := translate (2*g) (home a (2*g) i) (cell a (2*g) r (start u d (d ^^^ δ)))
      (cell a (2*g) r (stop u d (d ^^^ δ))) t
    change railSign (slots a) g L t * x s = railSign (slots a) g L s * x s
    unfold s
    rw [railSign,railSign,translate,
      change_other (field_lt ..) (Or.inl (by omega : home a (2*g) i+2*g+2*g≤L)),
      change_other (field_lt ..) (Or.inl (by omega : home a (2*g) i+2*g≤L))]

theorem native_spread {a f o n d δ g : ℕ} (u : Route) (dual : Bool) (ha : 0<a)
    (fit : o+n≤slots a) (hf : f=2*g) (hd : d<64) (hδ : δ<64)
    (ne : start u d (d ^^^ δ) ≠ stop u d (d ^^^ δ)) :
    let L := cell a f 0 (start u d (d ^^^ δ))
    let H := cell a f 0 (stop u d (d ^^^ δ))
    let C := pull (cnot (slots a*f) H L)
    spread a f o n d δ u dual false =
      C * (railB (slots a) g L * twice (spine (slots a) g L)
        (spread a f o n d δ u dual true) * railB (slots a) g L) * C := by
  subst f
  intro L H C
  have e := limits u hd (small_xor hd hδ)
  have eq : spread a (2*g) o n d δ u dual false =
      sandwich (slots a*(2*g)) L H (spread a (2*g) o n d δ u dual true) := by
    simp only [spread,Bool.false_eq_true,ite_false,ite_true,sandwich_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [cover_outer (column_fit e.1 _) (column_fit e.2 _),
      covered_link ha ((Nat.add_lt_add_left (mem_range.mp hj) _).trans_le fit)
        (2*g) u dual hd hδ ne]
  rw [eq,sandwich]
  have h : box (slots a*(2*g)) L (spread a (2*g) o n d δ u dual true) =
      railB (slots a) g L * twice (spine (slots a) g L)
        (spread a (2*g) o n d δ u dual true) * railB (slots a) g L := by
    rw [mul_comm (slots a)]
    apply rail_box
    · simp only [spread,ite_true]
      exact Commute.sum_right _ _ _ fun _ _ => dclear u dual ha hd hδ
    · simp only [spread,ite_true,twice_sum,mul_sum,sum_mul]
      refine sum_congr rfl fun j hj => ?_
      have p := (Nat.add_lt_add_left (mem_range.mp hj) _).trans_le fit
      exact twice_one p fun k hk => outside u dual p hk hd hδ ne
  rw [h]

theorem spine_move {f g m L : ℕ} (hf : f=2*g) (room : m*f≤L) :
    spine m g L = pull (swap (m*f) L 0) * T m g * pull (swap (m*f) L 0) := by
  subst f
  have sep : Apart (m*(2*g)) L 0 := Or.inr (by omega)
  have push {d v : ℕ} (h : d+g≤m*(2*g)) (hv : v<2^g) (t : ℕ) :
      swap (m*(2*g)) L 0 (update d v t) = update (L+d) v (swap (m*(2*g)) L 0 t) := by
    have p := swap_push sep (mask_below hv h) t
    simp only [update,pow_zero,mul_one,pow_add] at p ⊢
    rw [p,mul_assoc,mul_comm (2^d) (2^L)]
  rw [spine,T,mul_sum,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have z := Tree.block_fit (f:=g) (mem_range.mp hi)
  rw [mul_comm (2*g) m] at z
  apply LinearMap.ext
  intro x
  funext t
  change K g (L+2*g*i) x t =
    K g (2*g*i) (pull (swap (m*(2*g)) L 0) x) (swap (m*(2*g)) L 0 t)
  rw [K_apply,K_apply]
  refine congrArg _ (sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_)
  change _ = _ * x (swap (m*(2*g)) L 0 (update (2*g*i+g) v (update (2*g*i) u
    (swap (m*(2*g)) L 0 t))))
  rw [push (by omega) (mem_range.mp hv),push (by omega) (mem_range.mp hu),swap_unit sep,
    Nat.add_assoc L]

end
end Pro8.Label


namespace Pro8.Label
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector Pro8.Shear Pro8.Bare Pro8.ListCode64
open Pro8.ChargedChart (width)
open Pro9.B10.Sparse.Rails (wave wave_product swap_lt field_tail)
local notation "rswap" => Pro9.B10.Sparse.Rails.swap
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
universe u

private def digitTurn (g t i : ℕ) := 2^(2*g*i) *
  (field g (2*g*i+g) t + 2^g * field g (2*g*i) t)

private theorem sum_turn (m g t : ℕ) :
    rswap g m t = ∑ i ∈ range m, digitTurn g t i := by
  induction m generalizing t with
  | zero => simp [Pro9.B10.Sparse.Rails.swap]
  | succ m ih =>
    rw [Pro9.B10.Sparse.Rails.swap,sum_range_succ']
    have h (i : ℕ) : digitTurn g t (i+1) =
        2^(2*g) * digitTurn g (Pro9.B10.Sparse.Rails.tail g t) i := by
      rw [digitTurn,digitTurn,Nat.mul_succ,Nat.add_comm (2*g*i) (2*g),Nat.add_assoc,
        field_tail,field_tail,pow_add,mul_assoc]
    simp only [h,←mul_sum,←ih]
    simp only [digitTurn,Pro9.B10.Sparse.Rails.join,Pro9.B10.Sparse.Rails.high,
      Pro9.B10.Sparse.Rails.low,Pro9.B10.Sparse.Rails.rest,field,mul_zero,pow_zero,
      Nat.div_one,zero_add,two_mul,pow_add]
    ring

variable {ι : Type u} {mode : Bool} {b : Bench mode ι} {K X S G : ι → ℕ}

private theorem rail_at (hw : Small b.size (fun i => 2^K i)) (hx : b.WordIn K X)
    (hm : b.WordIn K S) (hg : b.WordIn K G) (short : ∀ i,S i≤K i)
    (fit : ∀ i,2*G i*S i≤K i) :
    b.PolyMoves K (p w sc) (fun i => (rswap (G i) (S i) (X i),wave (G i) (S i) (X i))) := by
  have z := Tree.sheet_at hw hx hm hg short fit
  have e : b.WordIn K (fun i => ∑ j ∈ range (S i),digitTurn (G i) (X i) j) := by
    refine sumWord hm ((Small.self _).mono short) (fun i => digitTurn (G i) (X i)) ?_
    let E := FreeReads.scan b S
    have n := hg.transfer E
    have j := ((WordIn.wc 2).mul n).mul (scanIndex hm)
    have h (d : During S) : 2*G d.i*d.j+2*G d.i ≤ K d.i :=
      (Tree.block_fit d.hj).trans (fit d.i)
    have w := hw.reindex (During.i (n:=S))
    obtain ⟨l,r⟩ := Tree.fields w (hx.transfer E) n j h
    exact (compact w j fun d => (Nat.le_add_right ..).trans (h d)).mul
      (r.add ((compact w n fun d => by have := h d;omega).mul l))
  exact (e.dry.pair z).congr fun i => by rw [sum_turn,wave_product];rfl

variable {cl : Paint} {r : Port} {bank : Bank r ι} {hdr : Ty} {head : ι → hdr.T}
  {A F O D sf L U V : ι → ℕ} {d δ : ℕ}
local notation "B0" => antimix mode bank head
local notation "N" => (fun i => 2^K i)
local notation "Run" => MixedLifts.Executes mode cl bank N (hdr:=hdr) head
local notation "Signed" => CliffordCNOT.Signed mode cl bank (fun i => width (A i)) (fun i _ => sf i)
local notation "Y" => (fun i => Slab.rows (K i) (width (A i))*sf i)

private theorem rail_paid (q : Ready B0 K (fun i => 2*G i*S i)) (hm : (B0).FreeWord S)
    (hg : (B0).FreeWord G) (short : ∀ i,S i≤K i) (hl : (B0).FreeWord L)
    (bound : ∀ i,L i+2*G i*S i≤K i) :
    Run (fun i => railB (S i) (G i) (L i)) (fun i => N i+N i) (fun _ => 0) := by
  let M i := 2*G i*S i
  let v i t := (rswap (G i) (S i) t,wave (G i) (S i) t)
  have len := q.power.grain K
  have make : (B0).Moves N (a (p w sc)) (fun i => Tape.tab (2^M i) (v i)) := by
    refine table (t:=p w sc) len (fun i => Nat.pow_le_pow_right (by decide)
      (by have := q.fit i;omega)) v ?_
    let E := FreeReads.scan B0 (fun i => 2^M i)
    exact rail_at (q.hw.reindex During.i) (scanIndex len) ((hm.grain K).transfer E)
      ((hg.grain K).transfer E) (fun d => short d.i)
      (fun d => (Nat.le_add_left ..).trans (bound d.i))
  let B := (B0).extend (a (p w sc)) (fun i => Tape.tab (2^M i) (v i))
  have E := FreeReads.extend (t:=a (p w sc)) B0 (fun i => Tape.tab (2^M i) (v i))
  let R := FreeReads.scan B N
  let P := R.next E
  have data : B.Moves (fun _ => 0) (a (p w sc)) (fun i => Tape.tab (2^M i) (v i)) := Can.second
  have ix : (B.scan N).FreeWord During.j := ⟨PolyCan.second,q.hw.during⟩
  have fit (d : During N) : L d.i ≤ K d.i := (Nat.le_add_right ..).trans (bound d.i)
  have col := readField (q.link P) (hl.transfer P) fit ix
  have row := Can.pick (t:=p w sc) (n:=fun d : During N => 2^M d.i)
    (fun d => v d.i) (data.transfer R) col.toMoves (fun _ => field_lt ..)
  have tar : (B.scan N).FreeWord
      (fun d => rswap (G d.i) (S d.i) (field (M d.i) (L d.i) d.j)) :=
    ⟨row.fst.toPoly _,(q.power.small.reindex During.i).mono fun d => (swap_lt ..).le⟩
  have cap (d : During N) : 2^M d.i ≤ Shear.cap (M d.i) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have delta := (q.link P).xor col tar (fun d => (field_lt ..).trans_le (cap d))
    (fun d => (swap_lt ..).trans_le (cap d))
  have pos := updateField (q.link P) (hl.transfer P) fit delta
    (fun _ => Nat.xor_lt_two_pow (field_lt ..) (swap_lt ..)) ix
  let addr i t := update (L i) (field (M i) (L i) t ^^^ rswap (G i) (S i) (field (M i) (L i) t)) t
  have read := onePass (cl:=cl) (bank:=bank) (head:=B.env) (hdr:=B.tray)
    (A:=fun i => railB (S i) (G i) (L i))
    (pos:=addr) (gain:=fun i t => wave (G i) (S i) (field (M i) (L i) t)) q.hw pos row.snd
    (fun i t ht => change_lt ht (Nat.xor_lt_two_pow (field_lt ..) (swap_lt ..)) (bound i))
    (fun _ _ _ => rfl)
  exact MixedLifts.Executes.header read (Can.id.pair make)

theorem spread_t_paid (q : Cache B0 A K F) (ho : (B0).FreeWord O) (hn : (B0).FreeWord D)
    (fit : ∀ i,O i+D i≤slots (A i)) (u : Route) (dual : Bool)
    (even : ∀ i,F i=2*(F i/2)) (room : ∀ i,slots (A i)*F i≤foot (A i) (F i))
    (child : Run (fun i => T (slots (A i)) (F i/2)) U V)
    (signed : Signed) (hd : d<64) (hδ : δ<64) :
    Run (fun i => spread (A i) (F i) (O i) (D i) d δ u dual false)
      (fun i => 4*U i+200*(slots (A i)+1)*N i) (fun i => 4*V i+30*D i*Y i) := by
  have act := spread_raw q ho hn fit u dual hd hδ signed
  have big (i : ι) : D i*N i≤slots (A i)*N i :=
    Nat.mul_le_mul_right _ ((Nat.le_add_left ..).trans (fit i))
  have ok (i : ι) : D i≤D i*N i := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  by_cases ne : start u d (d ^^^ δ) = stop u d (d ^^^ δ)
  · have e (i : ι) :
        spread (A i) (F i) (O i) (D i) d δ u dual false =
        spread (A i) (F i) (O i) (D i) d δ u dual true := by
      simp [spread,rawLink,linkGate,rawFamily,family,ne]
    simp only [e]
    exact act.mono (fun i => by
      have h := big i.1
      have z := ok i.1
      dsimp at h z ⊢
      ring_nf at h z ⊢
      omega) (fun _ => by dsimp;ring_nf;omega)
  let W i := slots (A i)*F i
  let G i := F i/2
  let L i := cell (A i) (F i) 0 (start u d (d ^^^ δ))
  let H i := cell (A i) (F i) 0 (stop u d (d ^^^ δ))
  have kit : Ready B0 K W :=
    ⟨q.kit.hw,fun i => wide_fit (q.room i),q.length.mul q.kit.f,q.wide.fst⟩
  have hW (i : ι) : 2*G i*slots (A i) = W i := by
    unfold G W
    rw [←even i,mul_comm]
  have kit' : Ready B0 K (fun i => 2*G i*slots (A i)) := by
    rw [show (fun i => 2*G i*slots (A i))=W from funext hW]
    exact kit
  have lim := limits u hd (small_xor hd hδ)
  have bound (i : ι) : base (A i) (F i) ≤ K i :=
    (Nat.le_add_right ..).trans ((q.label_fit i).trans (Nat.sub_le ..))
  have short (i : ι) : slots (A i)≤K i := by
    have e := bits_fit (q.room i)
    omega
  have lw : (B0).FreeWord L := q.cell_at (.wc 0) _
  have hw : (B0).FreeWord H := q.cell_at (.wc 0) _
  have fl (i : ι) : L i+W i≤K i := (column_fit lim.1 _).trans (bound i)
  have fh (i : ι) : H i+W i≤K i := (column_fit lim.2 _).trans (bound i)
  have lk (i : ι) : L i≤K i := (Nat.le_add_right ..).trans (fl i)
  have C := cnot_paid (cl:=cl) kit hw lw fh lk
  have B := rail_paid (cl:=cl) kit' q.length (q.kit.f.div (.wc 2)) short lw
    (fun i => by rw [hW];exact fl i)
  let E := FreeReads.scan B0 N
  have ix : ((B0).scan N).FreeWord During.j := ⟨PolyCan.second,q.kit.hw.during⟩
  have J := permute (cl:=cl) (pos:=fun i => swap (W i) (L i) 0) q.kit.hw
    (read_swap (kit.link E) (lw.transfer E) (.wc 0) (fun t => lk t.i)
      (fun _ => Nat.zero_le _) ix)
    (fun i _ => swap_inside (fl i) (by have := fl i;omega))
  have pencil : Run (fun i => spine (slots (A i)) (G i) (L i))
      (fun i => N i+U i+N i) V := by
    have change (i : ι) := spine_move (m:=slots (A i)) (L:=L i) (even i)
      ((room i).trans (Nat.le_add_right ..))
    simp only [change,G]
    exact (Bare.chain (Bare.chain J child) J).mono (fun _ => by dsimp;omega) (fun _ => by simp)
  have m := PathPaid.second q.kit.hw pencil act
  have run := Bare.chain (Bare.chain C (Bare.chain (Bare.chain B m) B)) C
  have eq (i : ι) := native_spread u dual (q.positive i) (fit i) (even i) hd hδ ne
  simp only [eq]
  refine run.mono (fun i => ?_) (fun i => ?_)
  · have h := big i.1
    have z := ok i.1
    have p := Nat.two_pow_pos (K i.1)
    dsimp at h z ⊢
    ring_nf at h z ⊢
    omega
  · dsimp
    ring_nf
    exact le_rfl

end
end Pro8.Label

namespace Pro8.Label
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector Pro8.ListCode64
open Pro8.ChargedChart (width)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
universe u

private theorem top_setup {a b : ℕ} (hb : b≤a) (d : ℕ) :
    (volume a+2)^d+(volume b+2)^d ≤ (volume a+2)^(d+1) := by
  have h : volume b+2 ≤ volume a+2 := by
    rw [volume_binary,volume_binary,slots,slots]
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb))) _
  rw [pow_succ]
  exact (Nat.add_le_add_left (Nat.pow_le_pow_left h d) _).trans
    ((le_of_eq (mul_two _).symm).trans (Nat.mul_le_mul_left _ (Nat.le_add_left ..)))

private theorem top_work {a b R P Q : ℕ} (h : (b+1)^2≤64*(a+1))
    (p : P+Q≤R) (N : ℕ) :
    N+P+(N+Q+(11*allowance a N (11*allowance b N 0+72*N)+72*N)) ≤
      2^90*(a+1)^2*N+R := by
  have bound : 11*allowance b N 0+72*N ≤ 2^34*(64*(a+1))*N := by
    refine le_trans (b:=2^34*(b+1)^2*N) ?_ ?_
    · unfold allowance; ring_nf; omega
    gcongr
  refine le_trans (b:=N+P+(N+Q+(11*allowance a N (2^34*(64*(a+1))*N)+72*N))) ?_ ?_
  · unfold allowance at *; gcongr
  unfold allowance
  ring_nf
  omega

private theorem top_fee {a b : ℕ} (h : (b+1)^2≤64*(a+1)) (X G U Y H : ℕ) :
    11*allowance a Y (11*allowance b H U+8*G)+8*X ≤
      2^90*(a+1)*((b+1)*(X+G+U)+(a+1)*(Y+H)) := by
  have z := Nat.mul_le_mul_right ((a+1)*H) h
  unfold allowance
  ring_nf at z ⊢
  omega

def SmallPanel (mode : Bool) : Prop :=
  ∀ {ι : Type u} {cl : Paint} {r : Port} {bank : Bank r ι} {hdr : Ty} {head : ι → hdr.T}
    {A K F U V sf : ι → ℕ}, Cache (antimix mode bank head) A K F →
    (∀ i, F i=2*(F i/2)) → (∀ i, slots (A i)*F i≤foot (A i) (F i)) →
    MixedLifts.Executes mode cl bank (fun i => 2^K i) (hdr:=hdr) head
      (fun i => Bare.T (slots (A i)) (F i/2)) U V →
    CliffordCNOT.Signed mode cl bank (fun i => width (A i)) (fun i _ => sf i) →
    Panel mode cl bank head A K F U V sf

private theorem panel_t {mode : Bool} : SmallPanel.{u} mode := by
  intro ι cl r bank hdr head A K F U V sf q even room child signed O D ho hn fit u dual d δ hd hδ
  exact (spread_t_paid q ho hn fit u dual even room child signed hd hδ).mono
    (fun _ => le_rfl) (fun _ => by dsimp; ring_nf; omega)


theorem top_paid (mode : Bool) :
    ∃ D : ℕ, 1≤D ∧ ∀ {ι : Type u} {cl : Paint} {r : Port} {bank : Bank r ι}
    {hdr : Ty} (head : ι → hdr.T) (A K F M B wf wg wu sf sb : ι → ℕ) (on : Bool),
    Small bank.B (fun i => 2^K i) →
    (antimix mode bank head).FreeWord A → (antimix mode bank head).FreeWord K →
    (antimix mode bank head).FreeWord F → (antimix mode bank head).FreeWord M →
    (∀ i,M i≤queries (A i)) → (∀ i,0<A i) → (∀ i,4*F i≤K i) →
    (∀ i,roof (A i) (F i)+2*width (A i)≤K i-A i) →
    (antimix mode bank head).FreeWord B →
    (antimix mode bank head).FreeWord (fun i => F i/2) →
    (∀ i,0<B i) → (∀ i,B i≤A i) → (∀ i,(B i+1)^2≤64*(A i+1)) →
    (∀ i,slots (A i)≤queries (B i)) → (∀ i,4*(F i/2)≤K i) →
    (∀ i,roof (B i) (F i/2)+2*width (B i)≤K i-B i) →
    (∀ i,F i=2*(F i/2)) → (∀ i,slots (A i)*F i≤foot (A i) (F i)) →
    Slab.Walsh mode cl bank F wf → Slab.Walsh mode cl bank (fun i => F i/2) wg →
    Slab.Walsh mode cl bank (fun i => slots (B i)*(F i/2)) wu →
    CliffordCNOT.Signed mode cl bank (fun i => width (A i)) (fun i _ => sf i) →
    CliffordCNOT.Signed mode cl bank (fun i => width (B i)) (fun i _ => sb i) →
    MixedLifts.Executes mode cl bank (fun i => 2^K i) (hdr:=hdr) head
      (fun i => if on then Bare.T (M i) (F i) else Bare.masked (A i) (K i) (F i))
      (fun i => 2^90*(A i+1)^2*2^K i + (volume (A i)+2)^D)
      (fun i => 2^90*(A i+1)*((B i+1)*
        (Slab.rows (K i) (F i)*wf i + Slab.rows (K i) (F i/2)*wg i +
          Slab.rows (K i) (slots (B i)*(F i/2))*wu i) + (A i+1)*
        (Slab.rows (K i) (width (A i))*sf i + Slab.rows (K i) (width (B i))*sb i))) := by
  obtain ⟨d,_,build⟩ := precompute.{u} mode
  refine ⟨d+1,Nat.succ_pos _,?_⟩
  intro ι cl r bank hdr head A K F M B wf wg wu sf sb on hw ha hk hf hm limit pos four fit
    hb hg bp ba bs hit gf deck even room walsh half wide signed low
  obtain ⟨s,h,p,E,q⟩ := build (b:=antimix mode bank head) A K F M hw ha hk hf hm pos four fit
  obtain ⟨t,j,p',E',c⟩ := build (b:=antimix (s:=s) mode bank h) B K
    (fun i => F i/2) (fun i => slots (A i)) hw (hb.transfer E) q.height (hg.transfer E)
    q.toCache.length bp gf deck
  have child := invoice (hdr:=t) (head:=j) c half (panel_wide c.toCache wide low) low true hit
  have Q : Installed (antimix (s:=t) mode bank j) A K F M := q.reindex E'
  have task := invoice (hdr:=t) (head:=j) Q walsh
    (panel_t (hdr:=t) (head:=j) Q.toCache even room child signed) signed on limit
  have run := MixedLifts.Executes.header (hdr:=s) (head:=h) task p'
  have done := MixedLifts.Executes.header (hdr:=hdr) (head:=head) run p
  exact done.mono (fun t => top_work (bs t.1) (top_setup (ba t.1) d) _)
    (fun t => top_fee (bs t.1) _ _ _ _ _)

end
end Pro8.Label


section

namespace Pro9.B10.Q64
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JordanTape Pro8.WeightedAdjacency Pro8.MixedLifts
open Pro8.CliffordCNOT (Row)
noncomputable section
set_option maxHeartbeats 1000000
variable {mode : Bool} {ι : Type} {b : Bench mode ι} {cl : Paint} {k x : ι → ℕ}
  {f : ι → Row} {L : ℕ}

theorem finite_cell (le : ∀ i, k i≤L) (hk : b.FreeWord k)
    (hx : b.FreeWord x) (len : b.FreeWord (fun i => 2^k i))
    (arr : b.Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (2^k i) (f i))) :
    b.Moves (fun _ => 0) (c cl) (fun i => WHT.walshLine (k i) (f i) (x i)) := by
  let N i := 2^k i
  let g i n := ∑ t ∈ range n, Pro8.Shear.chi (k i) (x i) t * f i t
  let C := b.climbs N (c cl) g
  let E := FreeReads.climbs (t := c cl) b N g
  let S (d : During N) := k d.i
  have ix : C.FreeWord During.j := climbIndex (t:=c cl) len g
  have ker := Pro8.Bare.character (b:=C) (k:=S) (len.small.reindex During.i)
    ((hk.transfer E).grain S) (fun _ => le_rfl) ((hx.transfer E).grain S) (ix.grain S)
  obtain ⟨d,a⟩ := ker
  have m : C.Moves (fun _ => 0) sc (fun j => Pro8.Shear.chi (k j.i) (x j.i) j.j) :=
    a.weaken ((Dom.const _ ((L+2)^d)).trans
      (Dom.of_le fun j => Nat.pow_le_pow_left (Nat.add_le_add_right (le j.i) _) _))
  have v := Can.pick (t := c cl) (n := fun j : During N => N j.i) (fun j => f j.i)
    (arr.transfer E) ix.toMoves (fun j => j.hj)
  have last := (tokenNow (t:=c cl) b N g).add (m.mul v)
  have step : C.Moves (fun _ => 0) (c cl) (fun j => g j.i (j.j+1)) :=
    last.congr fun _ => (sum_range_succ _ _).symm
  have start : b.Moves (fun _ => 0) (c cl) (fun i => g i 0) :=
    Can.zero.congr fun _ => by simp [g]
  have z := repeatM (t := c cl) (u := fun _ _ => 0) len g start step
  exact z.weaken ((Dom.const _ (2^L)).trans (Dom.of_le fun j => by
    simp only [sum_const_zero,add_zero]
    exact Nat.pow_le_pow_right (by decide) (le j)))

theorem finite_walsh (mode : Bool) (cl : Paint) (le : ∀ i, k i≤L) (f : ι → Row) :
    Can mode (fun i => 2^k i) (p w (ary cl)) (ary cl)
      (fun i => (k i,Tape.tab (2^k i) (f i)))
      (fun i => Tape.tab (2^k i) (WHT.walshLine (k i) (f i))) (fun _ => 0) := by
  let N i := 2^k i
  let b : Bench mode ι := ⟨N,p w (ary cl),fun i => (k i,Tape.tab (N i) (f i))⟩
  let E := FreeReads.scan b N
  have hw : Small b.size N := Small.self _
  have hk : b.FreeWord k := ⟨Can.first.toPoly _,hw.mono fun _ => Nat.lt_two_pow_self.le⟩
  have arr : b.Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (N i) (f i)) := Can.second
  have len : b.FreeWord N := ⟨(Can.len arr hw).toPoly _,hw⟩
  have cell := finite_cell (b:=b.scan N) (cl:=cl) (f:=fun j => f j.i)
    (fun j => le j.i) (hk.transfer E) (scanIndex len) (len.transfer E) (arr.transfer E)
  exact (arrayNow (t:=c cl) len (fun i => WHT.walshLine (k i) (f i)) cell).weaken
    ((Dom.const _ (2^L)).trans (Dom.of_le fun i => Nat.pow_le_pow_right (by decide) (le i)))

theorem finite_job (mode : Bool) (cl : Paint) (on : Bool) (le : ∀ i, k i≤L) (f : ι → Row) :
    Can mode (fun i => 2^k i) (p w (ary cl)) (ary cl)
      (fun i => (k i,Tape.tab (2^k i) (f i)))
      (fun i => Tape.tab (2^k i) (line (on,k i) (f i))) (fun _ => 0) := by
  cases on
  · exact finite_walsh mode cl le f
  · exact ((signed_direct mode cl).reindex (fun i => (k i,f i))).weaken
      ((Dom.const _ (directFee L)).trans (Dom.of_le fun i =>
        Nat.mul_le_mul (Nat.add_le_add_right (le i) _) (Nat.pow_le_pow_right (by decide) (le i))))

theorem finite_body {r : Port} {bank : Bank r ι} (on : Bool) (le : ∀ i, k i≤L)
    (hw : Small bank.B (fun i => 2^k i)) :
    Executes mode cl bank (fun i => 2^k i) (hdr:=w) k (fun i => task (on,k i))
      (fun _ => 0) (fun _ => 0) := by
  have run := finite_job mode cl on (k:=fun i : ι × Row => k i.1)
    (fun i => le i.1) (fun i => i.2)
  exact Able.of_can ((run.ambient (hw.reindex Prod.fst)).congr
    (fun i => (image (on,k i.1) i.2).symm))

end
end Pro9.B10.Q64

end

section

namespace Pro9.B10.Q64
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JordanTape Pro8.JointSelector Pro8.MixedLifts
open Pro8.ChargedChart (width)
open Pro8.Slab (Walsh H)
noncomputable section
set_option maxHeartbeats 1400000

def pencilOp (on : Bool) (k : ℕ) :=
  if on then Pro8.Bare.T (count on k) (breadth on k)
  else Pro8.Bare.masked (degree on k) k (breadth on k)

def Pencils (mode : Bool) (cl : Paint) (C d : ℕ) : Prop :=
  ∀ {ι : Type} {r : Port} {bank : Bank r ι} (on : Bool) (k : ι → ℕ) (P : ι → Form → ℕ),
    (∀ i,64≤k i) → (∀ i,Fits (k i) (degree on (k i)) (breadth on (k i))) →
    Small bank.B (fun i => 2^k i) →
    Walsh mode cl bank (fun i => breadth on (k i))
      (fun i => P i (false,breadth on (k i))) →
    Walsh mode cl bank (fun i => breadth on (k i)/2)
      (fun i => P i (false,breadth on (k i)/2)) →
    Walsh mode cl bank (fun i => stripe (degree on (k i)) (breadth on (k i)))
      (fun i => P i (false,stripe (degree on (k i)) (breadth on (k i)))) →
    Pro8.CliffordCNOT.Signed mode cl bank (fun i => width (degree on (k i)))
      (fun i _ => P i (true,width (degree on (k i)))) →
    Pro8.CliffordCNOT.Signed mode cl bank (fun i => width (inner (degree on (k i))))
      (fun i _ => P i (true,width (inner (degree on (k i))))) →
    Executes mode cl bank (fun i => 2^k i) (hdr:=headerTy) (fun i => header on (k i))
      (fun i => pencilOp on (k i)) (fun i => pencilCost C d on (k i))
      (fun i => pencilFee C on (k i) (P i))

def Repair (mode : Bool) (cl : Paint) (z : ℕ) : Prop :=
  ∀ {ι : Type} {r : Port} {bank : Bank r ι} {hdr : Ty} {head : ι → T hdr}
    {d f k tw tf rf : ι → ℕ},
    (antimix mode bank head).FreeWord d → (antimix mode bank head).FreeWord f →
    (antimix mode bank head).FreeWord k → Small bank.B (fun i => 2^k i) →
    (∀ i,Sparse.Fit z (d i) (f i) (k i)) →
    Executes mode cl bank (fun i => 2^k i) (hdr:=hdr) head
      (fun i => Sparse.pencil (d i) (f i) (k i)) tw tf →
    Executes mode cl bank (fun i => Sparse.U (d i) (f i)) (hdr:=hdr) head
      (fun i => Sparse.child (d i) (f i)) (fun _ => 0) rf →
    Executes mode cl bank (fun i => 2^k i) (hdr:=hdr) head
      (fun i => Sparse.child (d i) (f i))
      (fun i => Sparse.invoice (d i) (f i) (k i) (tw i) 0)
      (fun i => Sparse.tariff (d i) (f i) (k i) (tf i) (rf i))

variable {mode : Bool} {cl : Paint} {ι : Type} {r : Port} {bank : Bank r ι}
  {k n F : ι → ℕ} {hdr : Ty} {head : ι → T hdr} {C d z : ℕ}

theorem repair_available (mode : Bool) (cl : Paint) : ∃ z : ℕ, 1≤z ∧ Repair mode cl z := by
  obtain ⟨z,hz,h⟩ := Sparse.privateWalsh.{0} mode
  exact ⟨z,hz,fun hd hf hk hw fit ht hr => h hd hf hk hw fit ht hr⟩

theorem direct_row (hn : (antimix mode bank head).FreeWord n)
    (h : Walsh mode cl bank n F) :
    Executes mode cl bank (fun i => 2^n i) (hdr:=hdr) head (fun i => H (n i) 0)
      (fun _ => 0) F := by
  have one : Executes mode cl bank (fun i => 2^n i) (hdr:=w) n (fun i => H (n i) 0)
      (fun _ => 0) F := by
    obtain ⟨code,e,ok⟩ := h
    refine ⟨code,1,e,fun i => ?_⟩
    change (code.run (bank.use i.1) (n i.1,Tape.tab (2^n i.1) i.2)).OK
      (Tape.tab (2^n i.1) (H (n i.1) 0 i.2)) (1*(0+1)+F i.1) (bank.cap e i.1)
    rw [walsh_image,Nat.add_comm]
    exact ok i.1 i.2
  exact one.header hn.toMoves

theorem walsh_node (repair : Repair mode cl z) (shape : ∀ i,WalshShape z (k i))
    (hw : Small bank.B (fun i => 2^k i)) (P : ι → Form → ℕ)
    (pencil : Executes mode cl bank (fun i => 2^k i) (hdr:=headerTy)
      (fun i => header false (k i)) (fun i => pencilOp false (k i))
      (fun i => pencilCost C d false (k i)) (fun i => pencilFee C false (k i) (P i)))
    (short : Walsh mode cl bank (fun i => low (k i)) (fun i => P i (false,low (k i))))
    (spare : Walsh mode cl bank (fun i => rest (k i)) (fun i => P i (false,rest (k i)))) :
    Executes mode cl bank (fun i => 2^k i) (hdr:=w) k (fun i => H (k i) 0)
      (fun i => work C d (false,k i)) (fun i => bill (P i) (calls C (false,k i))) := by
  have base (i : ι) := (shape i).base
  obtain ⟨hk,ha,hm,hf,_⟩ := read_header (mode:=mode) false base hw
  have hd := ha.sub (.wc 3)
  have hn := ((WordIn.wc 2).mul hf).mul hm
  let b i := panel (k i)
  let f i := breadth false (k i)
  have act (i : ι) : Sparse.privateBits (b i) (f i) = low (k i) := (shape i).active
  have eq : (fun i => pencilOp false (k i)) = fun i => Sparse.pencil (b i) (f i) (k i) := by
    funext i
    dsimp only [b]
    rw [Sparse.pencil,panel,Nat.sub_add_cancel (shape i).fits.large]
    rfl
  rw [eq] at pencil
  have leaf := direct_row hn short
  have q := repair (d:=b) (f:=f) hd hf hk hw (fun i => (shape i).sparse) pencil
    (rf:=fun i => P i (false,low (k i))) (by
      simp only [Sparse.U,Sparse.child,act]
      exact leaf)
  have op : (fun i => Sparse.child (b i) (f i)) = fun i => H (low (k i)) 0 :=
    funext fun i => by rw [Sparse.child,act]
  rw [op] at q
  have all := Pro8.Slab.finish (n:=fun i => low (k i)) hw (fun i => (shape i).fits.taken.le)
    hk hn q spare
  have done := install_header false base hw all
  refine Acts.cast done (fun _ => rfl) (fun _ => rfl) (fun _ => le_rfl) (fun i => ?_)
  rw [walsh_bill,Sparse.tariff,(shape i).iter,(shape i).high]

end
end Pro9.B10.Q64

end

section

namespace Pro9.B10.Q64
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JordanTape Pro8.MixedLifts
noncomputable section
set_option maxHeartbeats 1400000

def Ready (z : ℕ) (on : Bool) (k : ℕ) : Prop :=
  if on then SignedShape k else WalshShape z k

variable {mode : Bool} {cl : Paint} {ι : Type} {k : ι → ℕ}
  {C d z : ℕ} {req : Form → Multiset Form} {on : Bool}

namespace Ready
variable {k : ℕ} (h : Ready z on k)
include h

theorem base : 64≤k := by
  cases on
  · exact WalshShape.base h
  · exact SignedShape.base h

theorem fits : Fits k (degree on k) (breadth on k) := by
  cases on
  · exact WalshShape.fits h
  · exact SignedShape.fits h

theorem count (C d : ℕ) : (calls C (on,k)).card ≤ 23*work C d (on,k) := by
  cases on
  · exact walsh_count h _ _
  · exact signed_count _ _ _
end Ready

theorem local_body (hc : 0<C) (power : Pencils mode cl C d) (repair : Repair mode cl z)
    (frame : ι → (master req).Frame cl)
    (hw : Small (((master req).bank cl).comap frame).B (fun i => 2^k i))
    (shape : ∀ i,Ready z on (k i)) (use : ∀ i,req (frame i).job.1 = calls C (on,k i)) :
    Acts mode cl (((master req).bank cl).comap frame) (header:=w) k
      (fun i => 2^k i) (fun i => task (on,k i)) (fun i => work C d (on,k i))
      (fun i => bill (fun u => (frame i).price u + 6) (calls C (on,k i))) := by
  let P := fun i u => (frame i).price u + 6
  have left := available (mode:=mode) false frame (fun i => breadth on (k i))
    (fun i => (use i).symm ▸ (pencil_perm hc on).1)
  have half := available (mode:=mode) false frame (fun i => breadth on (k i)/2)
    (fun i => (use i).symm ▸ (pencil_perm hc on).2.1)
  have broad := available (mode:=mode) false frame
    (fun i => stripe (degree on (k i)) (breadth on (k i)))
    (fun i => (use i).symm ▸ (pencil_perm hc on).2.2.1)
  have right := available (mode:=mode) true frame
    (fun i => Pro8.ChargedChart.width (degree on (k i)))
    (fun i => (use i).symm ▸ (pencil_perm hc on).2.2.2.1)
  have small := available (mode:=mode) true frame
    (fun i => Pro8.ChargedChart.width (inner (degree on (k i))))
    (fun i => (use i).symm ▸ (pencil_perm hc on).2.2.2.2)
  have go := power on k P (fun i => (shape i).base) (fun i => (shape i).fits) hw left half broad right small
  cases on
  · have short := available (mode:=mode) false frame (fun i => low (k i))
      (fun i => (use i).symm ▸ (rows_perm C (k i)).1)
    have spare := available (mode:=mode) false frame (fun i => rest (k i))
      (fun i => (use i).symm ▸ (rows_perm C (k i)).2)
    exact walsh_node repair shape hw P go short spare
  · have root := available (mode:=mode) true frame (fun i => count true (k i))
      (fun i => (use i).symm ▸ root_perm C (k i))
    have run := signed_node (G:=fun i => P i (true,count true (k i))) shape hw go root
    refine Acts.cast run (fun _ => rfl) (fun _ => rfl) (fun _ => le_rfl) (fun i => ?_)
    rw [signed_bill]

theorem large_body (hc : 0<C) (power : Pencils mode cl C d) (repair : Repair mode cl z)
    (frame : ι → (master req).Frame cl)
    (hw : Small (((master req).bank cl).comap frame).B (fun i => 2^k i))
    (shape : ∀ i,Ready z on (k i)) (use : ∀ i,req (frame i).job.1 = calls C (on,k i)) :
    Acts mode cl (((master req).bank cl).comap frame) (header:=w) k
      (fun i => 2^k i) (fun i => task (on,k i)) (fun i => work C d (on,k i))
      (fun i => bill (frame i).price (calls C (on,k i))) := by
  have run := local_body hc power repair frame hw shape use
  simp only [header_bill] at run
  have taken := spend (Z:=fun i : ι × Line => (calls C (on,k i.1)).card) run
  refine Able.weaken taken ⟨24,fun i => ?_⟩ (fun _ => le_rfl)
  have bound := (shape i.1).count C d
  dsimp only
  omega

end
end Pro9.B10.Q64

end

section

namespace Pro9.B10.Q64
open Filter Pro8.JordanTape
noncomputable section
set_option maxHeartbeats 700000

def pending (C L : ℕ) (u : Form) := if L≤u.2 then calls C u else 0
def localWork (C d L : ℕ) (u : Form) := if L≤u.2 then work C d u else 0

structure Cut (C d z L : ℕ) : Prop where
  ready : ∀ u : Form,L≤u.2 → Ready z u.1 u.2
  pay : ∀ u : Form,L≤u.2 → work C d u + bill total (calls C u) + 1 ≤ total u

theorem cut (C d z : ℕ) (hz : 1≤z) : ∃ L : ℕ, Cut C d z L := by
  obtain ⟨L,h⟩ := eventually_atTop.1
    (((signed_tail.and (walsh_tail z hz)).and (signed_invoice C d)).and (walsh_invoice C d z hz))
  refine ⟨L,?_,?_⟩
  · rintro ⟨on,k⟩ hd
    cases on
    · exact (h k hd).1.1.2
    · exact (h k hd).1.1.1
  · rintro ⟨on,k⟩ hd
    have g : 4*(work C d (on,k) + bill total (calls C (on,k)) + 1) ≤ 3*total (on,k) := by
      cases on
      · exact (h k hd).2
      · exact (h k hd).1.2
    omega

theorem total_pos (u : Form) : 0<total u := by
  rcases u with ⟨on,k⟩
  cases on
  · exact Nat.mul_pos (Nat.two_pow_pos _) (wpos _)
  · exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)

namespace Cut
variable {C d z L : ℕ} (h : Cut C d z L)
include h

theorem down (i j : Form) (hij : j∈pending C L i) : j.2 < i.2 ∧ 2^j.2 ≤ (2:ℕ)^i.2 := by
  unfold pending at hij
  split at hij
  · rename_i he
    have p := smaller (h.ready i he).fits hij
    exact ⟨p,Nat.pow_le_pow_right (by decide) p.le⟩
  · simp at hij

theorem room (i : Form) : localWork C d L i + 1 + bill total (pending C L i) ≤ total i := by
  by_cases he : L ≤ i.2
  · rw [localWork,pending,ite_eq_left he,ite_eq_left he,add_right_comm]
    exact h.pay i he
  · simpa only [localWork,pending,ite_eq_right he,bill,Multiset.map_zero,Multiset.sum_zero,Nat.zero_add,
      Nat.add_zero] using (show 1≤total i from total_pos i)
end Cut

end
end Pro9.B10.Q64

end

section

namespace Pro9.B10.Q64
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JordanTape
noncomputable section
set_option maxHeartbeats 1300000
variable {mode : Bool} {cl : Paint} {ι : Type} {C d z L : ℕ}

abbrev family (C L : ℕ) := master (pending C L)
abbrev live (C L : ℕ) (cl : Paint) := (family C L).Frame cl

theorem by_height (hc : 0<C) (power : Pencils mode cl C d) (repair : Repair mode cl z)
    (cutoff : Cut C d z L) (on : Bool) (frm : ι → live C L cl) (k : ι → ℕ)
    (eq : ∀ i, (frm i).job.1=(on,k i)) :
    Acts mode cl (((family C L).bank cl).comap frm) (header:=w) k (fun i => 2^k i)
      (fun i => task (on,k i)) (fun i => localWork C d L (on,k i))
      (fun i => bill (frm i).price (pending C L (on,k i))) := by
  let B := ((family C L).bank cl).comap frm
  have hw : Small B.B (fun i => 2^k i) := (Small.self B.B).mono fun i => by
    change 2^k i ≤ (2:ℕ)^(frm i).job.1.2
    rw [eq]
  have test : Can mode B.B w w k (fun i => L-k i) (fun _ => 0) :=
    (Can.wc L).wsub Can.id ((Small.const _ L).mono fun _ => Nat.sub_le _ _)
  refine Able.mono (Acts.ifz (b:=B) (cl:=cl)
    (W:=fun i => localWork C d L (on,k i)) (N:=fun i => 2^k i)
    (X:=fun i => task (on,k i)) (Z:=fun i => bill (frm i).price (pending C L (on,k i)))
    test ?_ ?_) (fun _ => by simp) (fun _ => le_rfl)
  · let J := {i // L-k i=0}
    have ge (j : J) : L≤k j.val := Nat.sub_eq_zero_iff_le.mp j.property
    have ready (j : J) : Ready z on (k j.val) := cutoff.ready (on,k j.val) (ge j)
    have onlist (j : J) : pending C L (frm j.val).job.1=calls C (on,k j.val) := by
      rw [eq,pending,ite_eq_left (ge j)]
    have go := large_body hc power repair (fun j : J => frm j.val)
      (hw.reindex Subtype.val) ready onlist
    refine Acts.cast go (fun _ => rfl) (fun _ => rfl) (fun j => ?_) (fun j => ?_)
    · rw [localWork,ite_eq_left (ge j)]
    · rw [pending,ite_eq_left (ge j)]
  · let J := {i // L-k i≠0}
    have below (j : J) : k j.val ≤ L := by have := j.property; omega
    have go := finite_body (mode:=mode) (cl:=cl) (bank:=B.comap (Subtype.val : J → ι))
      on below (hw.reindex Subtype.val)
    exact Acts.cast go (fun _ => rfl) (fun _ => rfl)
      (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)

theorem by_kind (hc : 0<C) (power : Pencils mode cl C d) (repair : Repair mode cl z)
    (cutoff : Cut C d z L) (on : Bool) (frm : ι → live C L cl)
    (eq : ∀ i, (frm i).job.1.1=on) :
    Acts mode cl (((family C L).bank cl).comap frm) (header:=tagTy)
      (fun i => tag (frm i).job.1) (fun i => 2^(frm i).job.1.2)
      (fun i => task (frm i).job.1) (fun i => localWork C d L (frm i).job.1)
      (fun i => bill (frm i).price (pending C L (frm i).job.1)) := by
  let k i := (frm i).job.1.2
  have e (i : ι) : (frm i).job.1=(on,k i) := Prod.ext (eq i) rfl
  have go := by_height hc power repair cutoff on frm k e
  have get : Can mode (((family C L).bank cl).comap frm).B tagTy w
      (fun i => tag (frm i).job.1) k (fun _ => 0) := Can.second
  refine Acts.cast (Acts.prepare go get) (fun _ => rfl) (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · rw [e]
  · rw [e,zero_add]
  · rw [e]

theorem dispatch (hc : 0<C) (power : Pencils mode cl C d) (repair : Repair mode cl z)
    (cutoff : Cut C d z L) :
    Acts mode cl ((family C L).bank cl) (header:=tagTy)
      (fun i => tag i.job.1) (fun i => 2^i.job.1.2) (fun i => task i.job.1)
      (fun i => localWork C d L i.job.1) (fun i => bill i.price (pending C L i.job.1)) := by
  let F := family C L
  have test : Can mode (F.bank cl).B tagTy w (fun i => tag i.job.1)
      (fun i => label i.job.1.1) (fun _ => 0) := Can.first
  refine Able.mono (Acts.ifz (b:=F.bank cl) (cl:=cl)
    (W:=fun i => localWork C d L i.job.1) (N:=fun i => 2^i.job.1.2)
    (X:=fun i => task i.job.1) (Z:=fun i => bill i.price (pending C L i.job.1))
    test ?_ ?_) (fun _ => by simp) (fun _ => le_rfl)
  · apply by_kind hc power repair cutoff false Subtype.val
    intro i
    simpa [label] using i.property
  · apply by_kind hc power repair cutoff true Subtype.val
    intro i
    simpa [label] using i.property

end
end Pro9.B10.Q64

end

section

namespace Pro9.B10.Q64
open OAI.PowerSaving OAI.PowerSaving.RAM Ty
open Pro8.JordanTape
noncomputable section
set_option maxHeartbeats 1100000
variable {mode : Bool} {cl : Paint} {C d : ℕ}

theorem closed (hc : 0<C) (power : Pencils mode cl C d) :
    Acts mode cl (Bank.closed (fun u : Form => 2^u.2)) (header:=tagTy) tag (fun u => 2^u.2)
      task total (fun _ => 0) := by
  obtain ⟨z,hz,repair⟩ := repair_available mode cl
  obtain ⟨L,cutoff⟩ := cut C d z hz
  let F := family C L
  let fuel (u : Form) := u.2+1
  have small : Small F.bound fuel :=
    (Small.self F.bound).mono fun _ => Nat.lt_two_pow_self
  have get : Can mode F.bound tagTy w F.data fuel total :=
    Can.second.wadd (Can.wc 1) small
  exact F.close (localWork C d L) Prod.snd total fuel (dispatch hc power repair cutoff)
    cutoff.down cutoff.room get (fun _ => Nat.lt_succ_self _) small

theorem solver (hc : 0<C) (power : Pencils mode cl C d) (on : Bool) :
    Can mode (fun i : ℕ × Line => 2^i.1) (p w (TapeTy cl)) (TapeTy cl)
      (fun i => (i.1,Tape.tab (2^i.1) i.2))
      (fun i => Tape.tab (2^i.1) (line (on,i.1) i.2)) (fun i => total (on,i.1)) := by
  have op := Acts.reindex (closed hc power) (fun k : ℕ => (on,k))
  have mk : Can mode (fun k : ℕ => 2^k) w tagTy id (fun k => tag (on,k)) (fun _ => 0) :=
    (Can.wc (label on)).pair Can.id
  have run := Acts.prepare op mk
  exact Able.mono (Able.cong run (fun _ => rfl) (fun i => image (on,i.1) i.2))
    (fun _ => Nat.zero_add _ |>.le) (fun _ => le_rfl)

end
end Pro9.B10.Q64

end

section

namespace Pro9.B10.Q64
open OAI.PowerSaving OAI.PowerSaving.RAM Modulus Timing Pro9.B10.LineWalsh
open OAI.PowerSaving.RAM.Bench Pro9.Rate
noncomputable section
set_option maxHeartbeats 900000

def Supply : Prop :=
  ∀ (mode : Bool) (cl : Paint), ∃ C d : ℕ, 0<C ∧ Pencils mode cl C d

theorem runs (power : Supply) : Runs walshBill := by
  apply without_i
  intro cl mode
  obtain ⟨C,d,hc,op⟩ := power mode cl
  exact solver hc op false

theorem production (power : Supply) :
    (∃ order engine a b,
      DFTProgram order engine ((method price).total 0 a b id) ∧
      Bounds ((method price).total 0 a b id) ∧
      ∀ n, 0<n → (run order n).val = batchWorkModulus n) ∧
    (∃ order engine a b,
      ConvProgram order engine ((method price).total 0 a b convLen) ∧
      Bounds ((method price).total 0 a b convLen) ∧
      ∀ n, 0<n → (run order n).val = batchWorkModulus (convLen n)) :=
  programs (runs power)

end
end Pro9.B10.Q64

end

section

namespace Pro9.B10.Q64
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Modulus Timing Pro9.B10.LineWalsh
open Pro8.ChargedChart (width)
noncomputable section
set_option maxHeartbeats 900000

theorem supply : Supply := by
  intro mode cl
  obtain ⟨d,_,pay⟩ := Pro8.Label.top_paid.{0} mode
  refine ⟨2^90,d,Nat.two_pow_pos _,?_⟩
  intro ι r bank on k P base g hw ws wg wu ss sb
  obtain ⟨hk,ha,hm,hf,_,hb⟩ := read_header (mode:=mode) on base hw
  have run := pay (hdr:=headerTy) (fun i => header on (k i)) _ _ _ _
    (fun i => inner (degree on (k i)))
    (fun i => P i (false,breadth on (k i)))
    (fun i => P i (false,breadth on (k i)/2))
    (fun i => P i (false,stripe (degree on (k i)) (breadth on (k i))))
    (fun i => P i (true,width (degree on (k i))))
    (fun i => P i (true,width (inner (degree on (k i))))) on
    hw ha hk hf hm (fun _ => le_rfl) (fun i => (g i).positive) (fun i => (g i).fit)
    (fun i => (g i).pencil) hb (hf.div (.wc 2)) (fun i => (g i).inner_pos)
    (fun i => (g i).sub.2.1) (fun i => (g i).sub.2.2)
    (fun i => (g i).stripe_count) (fun i =>
      (Nat.mul_le_mul_left _ (Nat.div_le_self ..)).trans (g i).fit)
    (fun i => (g i).subdeck) (fun i => (g i).half_eq) (fun i => (g i).strip_fit)
    ws wg wu ss sb
  exact Pro8.JordanTape.Acts.cast run (fun _ => rfl) (fun _ => rfl)
    (fun _ => (Nat.add_comm _ _).le) (fun _ => le_rfl)


theorem programs :
    (∃ order engine a b,
      DFTProgram order engine ((method price).total 0 a b id) ∧
      Bounds ((method price).total 0 a b id) ∧
      ∀ n, 0<n → (run order n).val = batchWorkModulus n) ∧
    (∃ order engine a b,
      ConvProgram order engine ((method price).total 0 a b convLen) ∧
      Bounds ((method price).total 0 a b convLen) ∧
      ∀ n, 0<n → (run order n).val = batchWorkModulus (convLen n)) :=
  production supply

open Asymptotics in
theorem fiveHalf :
    (∃ order engine a b,
      DFTProgram order engine ((method price).total 0 a b id) ∧
      ((fun n => ((method price).total 0 a b id n:ℝ)) =O[Filter.atTop] Pro9.Rate.sharp) ∧
      (∀ e : ℝ, 0<e → ((fun n => ((method price).total 0 a b id n:ℝ)) =O[Filter.atTop]
        (fun n : ℕ => (n:ℝ)*Real.sqrt (logN n)*(logLogN n)^(5/2+e:ℝ)))) ∧
      Bounds ((method price).total 0 a b id) ∧
      ∀ n, 0<n → (run order n).val = batchWorkModulus n) ∧
    (∃ order engine a b,
      ConvProgram order engine ((method price).total 0 a b convLen) ∧
      ((fun n => ((method price).total 0 a b convLen n:ℝ)) =O[Filter.atTop] Pro9.Rate.sharp) ∧
      (∀ e : ℝ, 0<e → ((fun n => ((method price).total 0 a b convLen n:ℝ)) =O[Filter.atTop]
        (fun n : ℕ => (n:ℝ)*Real.sqrt (logN n)*(logLogN n)^(5/2+e:ℝ)))) ∧
      Bounds ((method price).total 0 a b convLen) ∧
      ∀ n, 0<n → (run order n).val = batchWorkModulus (convLen n)) :=
  by
  obtain ⟨⟨o,s,a,b,h,r,f⟩,⟨o',s',a',b',h',r',f'⟩⟩ := programs
  have u := LineWalsh.total (N:=id) (fun n => ⟨le_rfl,by change n ≤ 2*n; omega⟩) a b
  have v := LineWalsh.total (N:=convLen) (fun n => by unfold convLen; omega) a' b'
  exact ⟨⟨o,s,a,b,h,u,fun e he => u.trans (Pro9.Rate.sharp_to_power e he),r,f⟩,
    ⟨o',s',a',b',h',v,fun e he => v.trans (Pro9.Rate.sharp_to_power e he),r',f'⟩⟩

end
end Pro9.B10.Q64

end
