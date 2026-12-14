import Submission.BareChoosePaid
import Submission.JointRate
import Submission.SparseWalsh
import Submission.SpinPlan
import Submission.WeightedAdjacencyClosed

section

namespace Pro8.Slab
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.Shear Pro8.JointSelector Pro8.MixedLifts
open Pro8.CliffordCNOT (Row)
noncomputable section
set_option maxHeartbeats 1200000
universe u

theorem chi_trunc (n x y : ℕ) : chi n (x%2^n) y = chi n x y := by
  refine prod_congr rfl fun i hi => ?_
  simp [Nat.testBit_mod_two_pow,mem_range.mp hi]

theorem chi_cut (n r x v : ℕ) {u : ℕ} (hu : u<2^n) :
    chi (n+r) x (u+2^n*v) = chi n x u * chi r (x/2^n) v := by
  unfold chi
  rw [prod_range_add]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    rw [Register.low hu (mem_range.mp hi)]
  · refine prod_congr rfl fun i _ => ?_
    rw [Nat.add_comm n i,Register.high hu (Nat.le_add_left n i),Nat.add_sub_cancel,
      Nat.testBit_div_two_pow]

private theorem rowsum (n r : ℕ) (g : ℕ → ℂ) :
    ∑ i ∈ range (r*2^n), g i = ∑ v ∈ range r, ∑ u ∈ range (2^n), g (u+2^n*v) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]
    refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
    rw [mul_comm r,add_comm]

theorem H_window (n a : ℕ) (x : Row) (t : ℕ) :
    H n a x t = ∑ i ∈ range (2^n), chi n (t/2^a) i *
      x (t%2^a+2^a*(i+2^n*(t/2^a/2^n))) := by
  rw [H_apply]
  refine sum_congr rfl fun i hi => ?_
  rw [change_formula (Nat.xor_lt_two_pow (field_lt ..) (mem_range.mp hi)),
    ←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,field,chi_trunc]

theorem H_low (n : ℕ) (x : Row) (t : ℕ) :
    H n 0 x t = ∑ i ∈ range (2^n), chi n t i * x (i+2^n*(t/2^n)) := by
  simp [H_window,Nat.mod_one]

theorem H_join (n r : ℕ) : H r n * H n 0 = H (n+r) 0 := by
  apply LinearMap.ext
  intro x
  funext t
  rw [Module.End.mul_apply,H_window,H_low,pow_add,mul_comm (2^n) (2^r),rowsum]
  refine sum_congr rfl fun v _ => ?_
  rw [H_low,mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [chi_cut _ _ _ _ (mem_range.mp hu),Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (Nat.mod_lt t (Nat.two_pow_pos n)),zero_add]
  rw [←chi_trunc n (t%2^n + 2^n * _) u,Nat.add_mul_mod_self_left,chi_trunc,chi_trunc]
  rw [Nat.div_div_eq_div_mul,mul_comm (2^r) (2^n)]
  rw [mul_left_comm,←mul_assoc]
  congr 2
  ring

variable {mode : Bool} {ι : Type u} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.T} {k n U F G : ι → ℕ}

theorem finish (hw : Small bank.B (fun i => 2^k i)) (fit : ∀ i,n i≤k i)
    (hk : (antimix mode bank head).FreeWord k) (hn : (antimix mode bank head).FreeWord n)
    (given : Executes mode cl bank (fun i => 2^k i) (hdr := hdr) head
      (fun i => H (n i) 0) U F)
    (spare : Walsh mode cl bank (fun i => k i-n i) G) :
    Executes mode cl bank (fun i => 2^k i) (hdr := hdr) head (fun i => H (k i) 0)
      (fun i => U i + 4*2^k i) (fun i => F i + 2^n i*G i) := by
  have pass := walsh (a := n) (head := head) (fun i => (Nat.add_sub_of_le (fit i)).le)
    hw hn (hk.sub hn) spare
  have go := CodedOrbit.compose pass given
  have eq : (fun i => H (k i-n i) (n i) * H (n i) 0) = fun i => H (k i) 0 :=
    funext fun i => by rw [H_join,Nat.add_sub_of_le (fit i)]
  have count : (fun i => rows (k i) (k i-n i)) = fun i => 2^n i :=
    funext fun i => by rw [rows,Nat.sub_sub_self (fit i)]
  rw [eq] at go
  simpa only [congrFun count] using go

end
end Pro8.Slab

end

section


namespace Pro8.Label
open Finset Pro8.JointSelector Pro8.ListCode64 Pro8.Bare
noncomputable section
set_option maxHeartbeats 1100000

def foot (a f : ℕ) := 2*f*queries a
def cell (a f r x : ℕ) := foot a f + f*(slots a*x+r)
def base (a f : ℕ) := cell a f 0 65
def ceiling (a f : ℕ) := base a f + 6*slots a

def direction (a f i : ℕ) : Entries := fun r d c =>
  if d=c then 1 else R f (2*f*i) (cell a f r d) (cell a f r c)
def spoke (a f i r x : ℕ) := direction a f i r 64 x

variable {a f i j r s d c h l : ℕ}

theorem before (hi : i < queries a) (f r x : ℕ) : 2*f*i+2*f ≤ cell a f r x := by
  rw [←Nat.mul_succ]
  exact (Nat.mul_le_mul_left (2*f) hi).trans (Nat.le_add_right ..)

theorem cell_shift (a f r d : ℕ) : cell a f r d = cell a f 0 d + r*f := by
  unfold cell
  ring

theorem column_fit (hd : d≤64) (f : ℕ) : cell a f 0 d+slots a*f ≤ base a f := by
  rw [base,cell,cell,Nat.add_zero,Nat.add_zero,Nat.add_assoc,Nat.mul_comm (slots a) f,
    ←Nat.mul_add,←Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (slots a) (Nat.succ_le_succ hd))) _

theorem cell_fit (hr : r<slots a) (hd : d≤64) (f : ℕ) : cell a f r d + f ≤ base a f := by
  rw [cell_shift,Nat.add_assoc,←Nat.succ_mul]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right f hr) _).trans (column_fit hd f)

theorem columns (a f : ℕ) (_pos : 0<slots a) (ne : d≠c) :
    Apart (slots a*f) (cell a f 0 d) (cell a f 0 c) := by
  have forward (x y : ℕ) (lt : x<y) :
      cell a f 0 x + slots a*f ≤ cell a f 0 y := by
    rw [cell,cell,Nat.add_zero,Nat.add_zero,Nat.add_assoc,Nat.mul_comm (slots a) f,
      ←Nat.mul_add,←Nat.mul_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lt)) _
  exact (lt_or_gt_of_ne ne).imp (forward _ _) (forward _ _)

theorem letters (a f r : ℕ) (pos : 0<slots a) (ne : d ≠ c) :
    Apart f (cell a f r d) (cell a f r c) := by
  have l := Nat.le_mul_of_pos_left f pos
  rw [cell_shift,cell_shift a f r c]
  rcases columns a f pos ne with h|h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem rooms (a f : ℕ) (ne : r ≠ s) (hr : r<slots a) (hs : s<slots a) (d c : ℕ) :
    Apart f (cell a f r d) (cell a f s c) := by
  rw [cell_shift,cell_shift a f s c]
  by_cases u : d=c
  · subst c
    rcases lt_or_gt_of_ne ne with h|h
    · exact Or.inl (by rw [Nat.add_assoc,←Nat.succ_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_right f h) _)
    · exact Or.inr (by rw [Nat.add_assoc,←Nat.succ_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_right f h) _)
  have x := Nat.mul_le_mul_right f hr
  have y := Nat.mul_le_mul_right f hs
  rw [Nat.succ_mul] at x y
  rcases columns a f (by omega) u with h|h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem dir_below (hi : i < queries a) (hr : r < slots a) (hd : d≤64) (hc : c≤64) :
    Below (base a f) (direction a f i r d c) := by
  unfold direction
  split
  · exact below_one _
  · exact below_R (before hi ..) (before hi ..) (cell_fit hr hd _) (cell_fit hr hc _)

theorem dir_private (hi : i < queries a) (hj : j < queries a) (f r d c : ℕ) :
    Commute (direction a f i r d c) (K f (2*f*j)) := by
  unfold direction
  split
  · exact Commute.one_left _
  · exact R_K (before hi ..) (before hi ..) (before hj ..) (before hj ..)

theorem dir_other (hi : i < queries a) (hj : j < queries a) (ne : r ≠ s)
    (hr : r<slots a) (hs : s<slots a) :
    Commute (direction a f i r d c) (direction a f j s h l) := by
  unfold direction
  split
  · exact Commute.one_left _
  split
  · exact Commute.one_right _
  exact R_commute (before hi ..) (before hi ..) (before hj ..) (before hj ..)
    (before hj ..) (before hj ..) (before hi ..) (before hi ..)
    (rooms _ _ ne hr hs _ _) (rooms _ _ ne hr hs _ _) (rooms _ _ ne hr hs _ _) (rooms _ _ ne hr hs _ _)

theorem spoke_mul (hi : i < queries a) (hd : d<64) (hc : c<64) (r f : ℕ) :
    spoke a f i r d * spoke a f i r c =
      direction a f i r d c * K f (2*f*i) ^ (if d=c then 0 else 1 : ℕ) := by
  have pos : 0<slots a := by
    by_cases h : a=0
    · simp [queries,h] at hi
    unfold slots; omega
  unfold spoke direction
  rw [ite_eq_right hd.ne',ite_eq_right hc.ne']
  by_cases e : d=c
  · subst c
    simp only [ite_true,pow_zero,mul_one]
    exact R_square (before hi ..) (before hi ..) (letters _ _ _ pos hd.ne')
  rw [ite_eq_right e,ite_eq_right e,pow_one]
  exact R_cross (before hi ..) (before hi ..) (before hi ..)
    (letters _ _ _ pos hd.ne') (letters _ _ _ pos hc.ne') (letters _ _ _ pos e)

def arm (a f i w : ℕ) : ℕ → Op
  | 0 => 1
  | d+1 => spoke a f i d (digit w d) * arm a f i w d

def bridge (a f i w v : ℕ) : ℕ → Op
  | 0 => 1
  | d+1 => direction a f i d (digit w d) (digit v d) * bridge a f i w v d

theorem arm_below (hi : i < queries a) (hr : r≤slots a) (f w : ℕ) :
    Below (base a f) (arm a f i w r) := by
  induction r with
  | zero => exact below_one _
  | succ r ih =>
    exact (dir_below hi hr le_rfl (digit_lt w r).le).mul (ih (by omega))

theorem arm_K (hi : i < queries a) (hj : j < queries a) (f w d : ℕ) :
    Commute (arm a f i w d) (K f (2*f*j)) := by
  induction d with
  | zero => exact Commute.one_left _
  | succ d ih => exact (dir_private hi hj f d 64 _).mul_left ih

theorem bridge_K (hi : i < queries a) (hj : j < queries a) (f w v d : ℕ) :
    Commute (bridge a f i w v d) (K f (2*f*j)) := by
  induction d with
  | zero => exact Commute.one_left _
  | succ d ih => exact (dir_private hi hj f d _ _).mul_left ih

theorem arm_spoke (hi : i < queries a) (h : r≤s) (hs : s<slots a) (f w : ℕ) :
    Commute (arm a f i w r) (spoke a f i s c) := by
  induction r with
  | zero => exact Commute.one_left _
  | succ r ih =>
    exact (dir_other hi hi (by omega : r≠s) (by omega) hs).mul_left
      (ih (by omega))

theorem xor_zero (x y : ℕ) : x ^^^ y = 0 ↔ x=y := by
  constructor
  · intro h
    have := congrArg (fun t => t ^^^ y) h
    simpa [Nat.xor_assoc] using this
  · rintro rfl
    exact Nat.xor_self _

theorem arms (hi : i < queries a) (f w v d : ℕ) (hd : d≤slots a) :
    arm a f i w d * arm a f i v d =
      bridge a f i w v d * K f (2*f*i) ^ weight d (w ^^^ v) := by
  induction d with
  | zero => simp [arm,bridge,weight]
  | succ d ih =>
    rw [arm,arm,JointSelector.exchange _ _ (arm_spoke (c := digit v d) hi le_rfl hd f w),
      ih (by omega),spoke_mul hi (digit_lt ..) (digit_lt ..)]
    have h : weight (d+1) (w ^^^ v) =
        (if digit w d = digit v d then 0 else 1) + weight d (w ^^^ v) := by
      rw [weight,weight,sum_range_succ,digit_xor,Nat.add_comm]
      simp only [xor_zero]
    rw [h,pow_add,bridge]
    exact JointSelector.exchange _ _ ((bridge_K hi hi f w v d).symm.pow_left _)

theorem bridge_self (a f i w d : ℕ) : bridge a f i w w d = 1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [bridge,direction,ih]

theorem arm_pair (hi : i < queries a) (f w v d : ℕ) (hd : d≤slots a) :
    arm a f i w d * K f (2*f*i) * arm a f i v d =
      bridge a f i w v d * K f (2*f*i) ^ (weight d (w ^^^ v)+1) := by
  rw [mul_assoc,←(arm_K hi hi f v d).eq,←mul_assoc,arms hi _ _ _ _ hd,pow_succ,mul_assoc]

end
end Pro8.Label

end

section


namespace Pro8.Label
open Finset Pro8.JointSelector Pro8.ListCode64 Pro8.CodedWalsh
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

def chain (a b : ℕ) (F : Entries) : ℕ → Op
  | 0 => 1
  | r+1 => slot a b r F * chain a b F r

def entry (F : Entries) (w v : ℕ) : ℕ → Op
  | 0 => 1
  | r+1 => F r (digit w r) (digit v r) * entry F w v r

def Suffix (a d w v : ℕ) := ∀ r, d ≤ r → r < slots a → digit w r = digit v r

variable {a b w v d δ : ℕ} {F : Entries}

theorem suffix_zero (hw : w < volume a) (hv : v < volume a) :
    Suffix a 0 w v ↔ w=v := by
  exact ⟨fun e => same_word hw hv (fun r hr => e r (Nat.zero_le r) hr),by rintro rfl; exact fun _ _ _ => rfl⟩

theorem suffix_next (hd : d < slots a) (he : δ < 64) :
    Suffix a d (move d δ w) v ↔ Suffix a (d+1) w v ∧ digit w d ^^^ δ = digit v d := by
  constructor
  · intro h
    refine ⟨fun r hr hu => ?_,(changed d w he).symm.trans (h d (le_refl d) hd)⟩
    rw [←same w he (show d ≠ r by omega)]
    exact h r (by omega) hu
  · rintro ⟨h,p⟩ r hr hu
    by_cases e : d=r
    · subst r; exact (changed _ _ he).trans p
    rw [same w he e]
    exact h r (by omega) hu

theorem entry_move (F : Entries) (w v : ℕ) (he : δ < 64) {r : ℕ} (h : r ≤ d) :
    entry F (move d δ w) v r = entry F w v r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [entry,same w he (show d ≠ r by omega),ih (by omega),entry]

theorem one_entry (F : Entries) (w v b : ℕ) (hd : d < slots a) :
    ∑ δ ∈ range 64, F d (digit w d) (digit w d ^^^ δ) *
      (if Suffix a d (move d δ w) v then entry F (move d δ w) v d * read a b v else 0) =
    if Suffix a (d+1) w v then entry F w v (d+1) * read a b v else 0 := by
  have hm := small_xor (digit_lt w d) (digit_lt v d)
  rw [sum_eq_single_of_mem _ (mem_range.mpr hm)]
  · rw [suffix_next hd hm,entry_move _ _ _ hm (le_refl d),entry]
    have e : digit w d ^^^ (digit w d ^^^ digit v d) = digit v d := by
      simp [←Nat.xor_assoc]
    rw [e]
    by_cases p : Suffix a (d+1) w v <;> simp [p,mul_assoc]
  · intro δ hδ ne
    have no : digit w d ^^^ δ ≠ digit v d := by
      intro p
      apply ne
      rw [←p]
      simp [←Nat.xor_assoc]
    simp [suffix_next hd (mem_range.mp hδ),no]

theorem partial_read (hf : Matrix a b F) (hd : d ≤ slots a) (hw : w < volume a) :
    read a b w * chain a b F d =
      ∑ v ∈ range (volume a), if Suffix a d w v then entry F w v d * read a b v else 0 := by
  induction d generalizing w with
  | zero =>
    rw [sum_eq_single_of_mem _ (mem_range.mpr hw)]
    · simp [chain,suffix_zero hw hw,entry]
    · intro v hv n
      simp [suffix_zero hw (mem_range.mp hv),Ne.symm n]
  | succ d ih =>
    rw [chain,←mul_assoc,read_slot hf hd hw,sum_mul]
    have e : ∀ δ ∈ range 64,
        F d (digit w d) (digit w d ^^^ δ) * read a b (move d δ w) * chain a b F d =
        ∑ v ∈ range (volume a), F d (digit w d) (digit w d ^^^ δ) *
          (if Suffix a d (move d δ w) v then entry F (move d δ w) v d * read a b v else 0) := by
      intro δ hδ
      rw [mul_assoc,ih (by omega) (move_bound hd (mem_range.mp hδ) hw),mul_sum]
    rw [sum_congr rfl e,sum_comm]
    exact sum_congr rfl fun v _ => one_entry F w v b hd

theorem expansion (hf : Matrix a b F) (hw : w < volume a) :
    read a b w * chain a b F (slots a) =
      ∑ v ∈ range (volume a), entry F w v (slots a) * read a b v := by
  have h (v : ℕ) : Suffix a (slots a) w v := fun r hr hu => by omega
  simp only [partial_read hf (le_refl (slots a)) hw,h,ite_true]

end
end Pro8.Label

end

section


namespace Pro8.Label
open Finset Pro8.ListCode64 Pro8.CodedWalsh Pro8.Shear
noncomputable section
set_option maxHeartbeats 1000000

def phase (a k x : ℕ) := chi (6*slots a) k x

variable {a d r k t : ℕ}

theorem digit_test (x r : ℕ) (h : t < 6) :
    (digit x r).testBit t = x.testBit (6*r+t) := by
  rw [digit,show (64:ℕ)=2^6 by decide,←pow_mul,Nat.testBit_mod_two_pow,
    decide_eq_true h,Bool.true_and,Nat.testBit_div_two_pow]
  ac_rfl

theorem chi_digit (k x : ℕ) : character k x = chi 6 k x := by
  unfold character chi
  refine prod_congr rfl fun i _ => ?_
  cases k.testBit i <;> cases x.testBit i <;> rfl

theorem split_chi (k x n : ℕ) :
    (∏ r ∈ range n, character (digit k r) (digit x r)) = chi (6*n) k x := by
  induction n with
  | zero => simp [chi]
  | succ n ih =>
    rw [prod_range_succ,ih,chi_digit,Nat.mul_succ,chi,chi,chi,prod_range_add]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    rw [digit_test _ _ (mem_range.mp hi),digit_test _ _ (mem_range.mp hi)]

theorem characters (a k x : ℕ) :
    (∏ r ∈ range (slots a), character (digit k r) (digit x r)) = phase a k x :=
  split_chi ..

theorem mask_phase (hr : r<slots a) (ht : t<64) (x : ℕ) :
    phase a (mask r t) x = chi 6 t (digit x r) := by
  rw [←characters,prod_eq_single_of_mem _ (mem_range.mpr hr)]
  · have e : digit (mask r t) r = t := by
      rw [digit,mask,Nat.mul_div_cancel _ (Nat.pow_pos (by decide)),Nat.mod_eq_of_lt ht]
    rw [e,chi_digit]
  · intro q _ hq
    simp [other_mask hq.symm ht,character]

theorem projector (hr : r < slots a) (x : ℕ) :
    ∑ t ∈ range 64, phase a (mask r t) x = if digit x r = 0 then 64 else 0 := by
  have e := Bare.sum_chi (f := 6) (digit_lt x r)
  have p (t : ℕ) (ht : t ∈ range 64) : phase a (mask r t) x = chi 6 (digit x r) t :=
    (mask_phase hr (mem_range.mp ht) _).trans (chi_swap ..)
  rw [sum_congr rfl p]
  norm_num at e
  exact e

theorem phase_zero (hk : k < volume a) :
    ∑ x ∈ range (volume a), phase a k x = if k=0 then (volume a : ℂ) else 0 := by
  rw [volume_binary] at *
  simpa only [phase,Nat.cast_pow,Nat.cast_ofNat] using Bare.sum_chi hk

theorem phase_swap (a k x : ℕ) : phase a k x = phase a x k := chi_swap ..

theorem phase_add (a k x y : ℕ) :
    phase a k (x ^^^ y) = phase a k x * phase a k y := chi_xor ..

theorem phase_orthogonal {x y : ℕ} (hx : x<volume a) (hy : y<volume a) :
    ∑ k ∈ range (volume a), phase a k x * phase a k y =
      if x=y then (volume a : ℂ) else 0 := by
  simp_rw [←phase_add,phase_swap _ _ (x ^^^ y)]
  rw [phase_zero (xor_lt hx hy)]
  simp only [xor_zero]

theorem weight_limit (d k : ℕ) : weight d k ≤ d := by
  unfold weight
  simpa only [sum_const,card_range,smul_eq_mul,mul_one] using
    (sum_le_sum (s := range d) (f := fun r => if digit k r = 0 then (0:ℕ) else 1)
      (g := fun _ => (1:ℕ)) (fun _ _ => by split <;> decide))

theorem weight_zero (hk : k < volume a) : weight (slots a) k = 0 ↔ k=0 := by
  constructor
  · intro p
    refine same_word hk (show 0<64^slots a from Nat.pow_pos (by decide)) fun r hr => ?_
    have e := Finset.sum_eq_zero_iff_of_nonneg (f := fun j => if digit k j = 0 then (0:ℕ) else 1)
      (s := range (slots a)) (fun _ _ => Nat.zero_le _)
    have z := e.mp p r (mem_range.mpr hr)
    simp [digit] at z ⊢
    by_contra h
    simp [h] at z
  · rintro rfl
    simp [weight,digit]

theorem weight_move (hr : r < d) (ht : t<64) (k : ℕ) :
    weight d k ≤ weight d (move r t k)+1 := by
  unfold weight
  rw [←add_sum_erase _ _ (mem_range.mpr hr),←add_sum_erase (range d)
    (fun i => if digit (move r t k) i=0 then 0 else 1) (mem_range.mpr hr)]
  have e : (∑ i ∈ (range d).erase r, if digit (move r t k) i = 0 then (0:ℕ) else 1) =
      ∑ i ∈ (range d).erase r, if digit k i = 0 then 0 else 1 := by
    refine sum_congr rfl fun i hi => ?_
    rw [same k ht (mem_erase.mp hi).1.symm]
  rw [e]
  split <;> omega

end
end Pro8.Label

end

section


namespace Pro8.Label
open Finset Pro8.ListCode64 Pro8.CodedWalsh
noncomputable section
set_option maxHeartbeats 1400000

def radial (n d : ℕ) : ℂ := ∏ i ∈ range n, (1 - (d:ℂ) / (2*((i:ℂ)+1)))
def mass (a n k : ℕ) := ∑ x ∈ range (volume a), phase a k x * radial n (weight (slots a) x)
def kernel (a : ℕ) := radial (3*a)
def multiplier (a k : ℕ) := mass a (3*a) k / (volume a:ℂ)
def residual (a d : ℕ) := (if d=0 then 1 else 0) - kernel a d
def interpolation (a s : ℕ) :=
  ∑ d ∈ range (slots a+1), residual a d * lagrange d (slots a+1) s

variable {a k d r n : ℕ}

theorem radial_zero (n : ℕ) : radial n 0 = 1 := by simp [radial]

theorem radial_even (p : ℕ) (hp : p<n) : radial n (2*(p+1)) = 0 := by
  unfold radial
  refine prod_eq_zero (mem_range.mpr hp) ?_
  have pos : ((p:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
    div_self (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) pos),sub_self]

theorem residual_even (hd : d≤slots a) (h : d%2=0) : residual a d = 0 := by
  by_cases e : d=0
  · simp [residual,e,kernel,radial_zero]
  have p : d=2*((d/2-1)+1) := by omega
  have bound : d/2-1<3*a := by unfold slots at hd; omega
  rw [residual,ite_eq_right e,kernel,p,radial_even _ bound,sub_zero]

theorem mask_average (hr : r<slots a) (n k : ℕ) :
    ∑ t ∈ range 64, mass a n (move r t k) =
      64 * ∑ x ∈ range (volume a),
        if digit x r=0 then phase a k x * radial n (weight (slots a) x) else 0 := by
  unfold mass
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have h (t : ℕ) : phase a (move r t k) x = phase a k x * phase a (mask r t) x := by
    rw [phase_swap,move,phase_add,phase_swap _ x k,phase_swap _ x]
  simp_rw [h]
  rw [←sum_mul,←mul_sum,projector hr]
  by_cases e : digit x r=0 <;> simp [e,mul_assoc,mul_comm]

theorem weight_average (g : ℕ → ℂ) (a : ℕ) :
    ∑ x ∈ range (volume a), g x * (weight (slots a) x : ℂ) =
      ∑ r ∈ range (slots a), ((∑ x ∈ range (volume a), g x) -
        ∑ x ∈ range (volume a), if digit x r = 0 then g x else 0) := by
  simp only [weight,Nat.cast_sum,mul_sum,←sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => sum_congr rfl fun x _ => ?_
  by_cases e : digit x r = 0 <;> simp [e]

theorem mass_step (a n k : ℕ) :
    mass a (n+1) k = mass a n k -
      (∑ x ∈ range (volume a), phase a k x * radial n (weight (slots a) x) *
        (weight (slots a) x:ℂ)) / (2*((n:ℂ)+1)) := by
  rw [mass,mass,sum_div,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [radial,prod_range_succ,radial]
  ring

theorem mass_support (hk : k<volume a) (h : n<weight (slots a) k) : mass a n k = 0 := by
  induction n generalizing k with
  | zero =>
    have ne : k≠0 := fun p => (Nat.ne_of_gt h) ((weight_zero hk).mpr p)
    simp [mass,radial,phase_zero hk,ne]
  | succ n ih =>
    have e := ih hk (by omega)
    rw [mass_step,e,weight_average (fun x => phase a k x * radial n (weight (slots a) x)) a]
    have step (r : ℕ) (hr : r ∈ range (slots a)) :
        ∑ x ∈ range (volume a),
          (if digit x r=0 then phase a k x * radial n (weight (slots a) x) else 0) = 0 := by
      have z : ∑ t ∈ range 64, mass a n (move r t k) = 0 := by
        refine sum_eq_zero fun t ht => ih (move_bound (mem_range.mp hr) (mem_range.mp ht) hk) ?_
        have := weight_move (mem_range.mp hr) (mem_range.mp ht) k
        omega
      rw [mask_average (mem_range.mp hr)] at z
      exact (mul_eq_zero.mp z).resolve_left (by norm_num)
    have z : ∑ r ∈ range (slots a), (mass a n k -
        ∑ x ∈ range (volume a), if digit x r=0 then phase a k x *
          radial n (weight (slots a) x) else 0) = 0 :=
      sum_eq_zero fun r hr => by rw [step r hr,e,sub_zero]
    unfold mass at z
    rw [z,zero_div,sub_zero]

theorem support (hk : k<volume a) (h : 3*a < weight (slots a) k) :
    multiplier a k = 0 := by rw [multiplier,mass_support hk h,zero_div]

theorem inversion (hk : k<volume a) :
    ∑ s ∈ range (volume a), multiplier a s * phase a s k =
      kernel a (weight (slots a) k) := by
  have e (s : ℕ) : multiplier a s * phase a s k =
      ∑ x ∈ range (volume a), phase a s x * phase a s k *
        (kernel a (weight (slots a) x) / (volume a:ℂ)) := by
    rw [multiplier,mass,sum_div,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    unfold kernel
    ring
  simp_rw [e]
  rw [sum_comm,sum_eq_single_of_mem _ (mem_range.mpr hk)]
  · have p : 0 < volume a := Nat.pow_pos (by decide)
    rw [←sum_mul,phase_orthogonal hk hk,ite_eq_left rfl,
      mul_div_cancel₀ _ (by exact_mod_cast p.ne')]
  · intro x hx hne
    rw [←sum_mul,phase_orthogonal (mem_range.mp hx) hk,ite_eq_right hne,zero_mul]

theorem interpolate (hd : d≤slots a) :
    ∑ s ∈ range (slots a+1), interpolation a s * node s ^ d = residual a d := by
  have at_u (u : ℕ) (hu : u ∈ range (slots a+1)) :
      ∑ s ∈ range (slots a+1), lagrange u (slots a+1) s * node s ^ d =
        if u=d then 1 else 0 := by
    have h := value_at u (slots a+1) d (.inr (Nat.lt_succ_of_le hd))
    rw [value,sum_range_succ,top_zero _ _ (mem_range.mp hu),zero_mul,add_zero] at h
    simp_rw [node_swap _ d]
    exact h.trans (by split_ifs <;> grind)
  simp only [interpolation,sum_mul,mul_assoc]
  rw [sum_comm,sum_eq_single_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hd))]
  · rw [←mul_sum,at_u _ (mem_range.mpr (Nat.lt_succ_of_le hd)),ite_eq_left rfl,mul_one]
  · intro u hu hne
    rw [←mul_sum,at_u u hu,ite_eq_right hne,mul_zero]

end
end Pro8.Label

end
