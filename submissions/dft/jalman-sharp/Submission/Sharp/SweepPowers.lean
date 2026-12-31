import Submission.Sharp.ScheduleMark

set_option autoImplicit false

set_option maxHeartbeats 900000
set_option maxRecDepth 5500

/-! # A second moment bound for the batched sweep
The low weight cutoff drops by w after each batch of w powers. A word's
charge is the number of batches in which it can still appear. -/
namespace Sharp.Schedule.Sweep
open Finset Clock
open scoped Matrix Kronecker
noncomputable section
variable {n h k w : ℕ}

abbrev Cube (n : ℕ) := Finset (Fin n)
abbrev Low (n h : ℕ) := {p : Cube n // p.card ≤ h}

def width (n : ℕ) := n.sqrt + 1
def top (n : ℕ) := n/2 + width n
def central (p : Cube n) := p.card ≤ top n ∧ pᶜ.card ≤ top n
instance (p : Cube n) : Decidable (central p) := by unfold central; infer_instance
abbrev Core (n : ℕ) := {p : Cube n // central p}

def layers (w h k : ℕ) : ℕ := if k ≤ h then (h-k)/w + 1 else 0
def volume (n w h : ℕ) : ℕ := ∑ p : Cube n, layers w h p.card

theorem low_card (n h : ℕ) : Fintype.card (Low n h) ≤ 2^n := by
  rw [Fintype.card_subtype]
  exact (card_le_univ _).trans_eq (by simp [Cube,Fintype.card_finset])

theorem layers_end (lt : h<w) (k : ℕ) : layers w h k = if k ≤ h then 1 else 0 := by
  simp [layers,Nat.div_eq_of_lt (by omega : h-k < w)]

theorem layers_step (pw : 0<w) (le : w≤h) (k : ℕ) :
    layers w h k = (if k ≤ h then 1 else 0) + layers w (h-w) k := by
  by_cases m : k ≤ h-w
  · have eq : h-k = h-w-k+w := by omega
    simp only [layers,m,show k≤h by omega,ite_true,eq,Nat.add_div_right _ pw]
    omega
  · simp [layers,m,Nat.div_eq_of_lt (by omega : h-k<w)]

theorem volume_end (lt : h<w) (n : ℕ) : volume n w h = Fintype.card (Low n h) := by
  rw [volume,Fintype.card_subtype,card_filter]
  exact sum_congr rfl fun _ _ => layers_end lt _

theorem volume_step (pw : 0<w) (le : w≤h) (n : ℕ) :
    volume n w h = Fintype.card (Low n h) + volume n w (h-w) := by
  rw [volume,volume,Fintype.card_subtype,card_filter,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => layers_step pw le _

theorem second {α : Type} [DecidableEq α] (s : Finset α) :
    ∑ p ∈ s.powerset, (2*(p.card:ℤ)-s.card)^2 = (s.card:ℤ) * 2^s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s no ih =>
    rw [sum_powerset_insert no,card_insert_of_notMem no,← sum_add_distrib]
    calc
      _ = ∑ p ∈ s.powerset, (2 * (2*(p.card:ℤ)-s.card)^2 + 2) := by
        apply sum_congr rfl
        intro p hp
        have np : x ∉ p := fun a => no ((mem_powerset.mp hp) a)
        rw [card_insert_of_notMem np,Nat.cast_add,Nat.cast_add,Nat.cast_one]
        ring
      _ = _ := by
        rw [sum_add_distrib,← mul_sum,ih,sum_const,card_powerset,nsmul_eq_mul,
          Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,pow_succ]
        ring

theorem moment (n : ℕ) : ∑ p : Cube n, (2*(p.card:ℤ)-n)^2 = (n:ℤ)*2^n := by
  simpa only [card_fin,powerset_univ] using second (univ : Finset (Fin n))

theorem width_sq (n : ℕ) : (n:ℤ) ≤ (width n:ℤ)^2 := by
  unfold width
  rw [pow_two]
  exact_mod_cast (Nat.lt_succ_sqrt n).le

theorem width_pos (n : ℕ) : 0 < width n := Nat.succ_pos _

theorem layer_point (n k : ℕ) :
    (width n:ℤ)^2 * layers (width n) (top n) k ≤ 3*(width n:ℤ)^2 + (2*(k:ℤ)-n)^2 := by
  set w := width n
  have hw : (0:ℤ) ≤ w := by omega
  rw [layers]
  split
  · rename_i le
    have e := Nat.div_mul_le_self (top n-k) w
    have topEq : top n = n/2+w := rfl
    have p : 2*((top n-k)/w+1)*w ≤ n+4*w-2*k := by
      rw [Nat.mul_assoc,Nat.add_mul,one_mul]
      change k ≤ n/2+w at le
      omega
    have q : 2*((((top n-k)/w+1:ℕ):ℤ))*w ≤ (n:ℤ)+4*w-2*k := by
      have r : 2*((top n-k)/w+1)*w + 2*k ≤ n+4*w := by change k ≤ n/2+w at le; omega
      exact le_sub_iff_add_le.mpr (by exact_mod_cast r)
    nlinarith only [mul_le_mul_of_nonneg_right q hw,
      sq_nonneg ((w:ℤ)+(2*k-n)),sq_nonneg (2*(k:ℤ)-n),sq_nonneg (w:ℤ)]
  · simp
    positivity

theorem center_point (p : Cube n) :
    2*(width n:ℤ)^2 ≤ 2*(width n:ℤ)^2*(if central p then 1 else 0) + (2*(p.card:ℤ)-n)^2 := by
  by_cases e : central p
  · simp [e,sq_nonneg]
  rw [ite_eq_right e,mul_zero,zero_add]
  simp only [central,top,card_compl,Fintype.card_fin] at e
  have a : (2*(p.card:ℤ)-n) ≥ 2*width n ∨ (2*(p.card:ℤ)-n) ≤ -2*(width n:ℤ) := by omega
  rcases a with a|a <;> nlinarith [show (0:ℤ) ≤ width n by omega]

theorem volume_bound (n : ℕ) : volume n (width n) (top n) ≤ 4 * 2^n := by
  have b := sum_le_sum (s:=univ) (fun p (_ : p ∈ (univ : Finset (Cube n))) => layer_point n p.card)
  rw [← mul_sum,← Nat.cast_sum,sum_add_distrib,moment,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at b
  have u := mul_le_mul_of_nonneg_right (width_sq n) (show (0:ℤ) ≤ 2^n by positivity)
  have z : 0 < (width n:ℤ)^2 := by have := width_pos n; positivity
  have h : (volume n (width n) (top n):ℤ) ≤ 4 * 2^n := by
    apply le_of_mul_le_mul_left _ z
    unfold volume
    linarith only [b,u]
  exact_mod_cast h

theorem central_bound (n : ℕ) : 2^n ≤ 2 * Fintype.card (Core n) := by
  have b := sum_le_sum (s:=univ) (fun p (_ : p ∈ (univ : Finset (Cube n))) => center_point p)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_finset,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat,sum_add_distrib,moment,← mul_sum,sum_boole] at b
  have u := mul_le_mul_of_nonneg_right (width_sq n) (show (0:ℤ) ≤ 2^n by positivity)
  have z : 0 < (width n:ℤ)^2 := by have := width_pos n; positivity
  have h : (2:ℤ)^n ≤ 2 * (Fintype.card (Core n):ℤ) := by
    apply le_of_mul_le_mul_left _ z
    rw [Fintype.card_subtype]
    linarith only [b,u]
  exact_mod_cast h
end
end Sharp.Schedule.Sweep

/-! # Insertions on a low-weight initial interval -/
namespace Sharp.Schedule.Sweep
open Finset Clock
open scoped Matrix Kronecker
noncomputable section
variable {n h k j : ℕ}

def drop (p : Low n h) (i : Fin n) : Low n h :=
  ⟨p.val.erase i,(card_le_card (erase_subset _ _)).trans p.property⟩

def atom (h : ℕ) (i : Fin n) : Mat (Low n h) :=
  Matrix.of fun p q => if i ∈ p.val ∧ drop p i = q then 1 else 0

def up (n h : ℕ) : Mat (Low n h) := ∑ i : Fin n, atom h i

theorem atom_mul (i : Fin n) (A : Mat (Low n h)) (p q : Low n h) :
    (atom h i * A) p q = if i ∈ p.val then A (drop p i) q else 0 := by
  by_cases e : i ∈ p.val <;> simp [Matrix.mul_apply,atom,e,ite_mul]

theorem atom_comm (h : ℕ) (i j : Fin n) :
    atom h i * atom h j = atom h j * atom h i := by
  by_cases e : i=j
  · rw [e]
  have f (p : Low n h) : drop (drop p i) j = drop (drop p j) i :=
    Subtype.ext (erase_right_comm ..)
  ext p q
  rw [atom_mul,atom_mul]
  simp only [atom,Matrix.of_apply,f]
  have a : i ∈ (drop p j).val ↔ i ∈ p.val := by simp [drop,e]
  have b : j ∈ (drop p i).val ↔ j ∈ p.val := by simp [drop,Ne.symm e]
  simp only [a,b]
  split_ifs <;> first | rfl | grind

theorem atom_sparse (h : ℕ) (i : Fin n) : Sparse (atom h i) 1 := by
  constructor
  · intro p
    apply card_le_one.mpr
    intro q hq r hr
    simp [atom] at hq hr
    exact hq.2.symm.trans hr.2
  intro q
  apply card_le_one.mpr
  intro p hp r hr
  simp [atom] at hp hr
  have v := congrArg Subtype.val (hp.2.trans hr.2.symm)
  change p.val.erase i = r.val.erase i at v
  exact Subtype.ext (by rw [← insert_erase hp.1,v,insert_erase hr.1])

theorem transpose_sparse {Y : Type} [Fintype Y] {A : Mat Y} (s : Sparse A 1) :
    Sparse Aᵀ 1 := ⟨s.2,s.1⟩

theorem atom_tcomm (h : ℕ) (i j : Fin n) :
    (atom h i)ᵀ * (atom h j)ᵀ = (atom h j)ᵀ * (atom h i)ᵀ := by
  rw [← Matrix.transpose_mul,← Matrix.transpose_mul,atom_comm]

theorem up_mul (A : Mat (Low n h)) (p q : Low n h) :
    (up n h * A) p q = ∑ i ∈ p.val, A (drop p i) q := by
  simp only [up,Matrix.sum_mul,Matrix.sum_apply,atom_mul]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

theorem up_count (p q : Low n h) (k : ℕ) :
    (up n h ^ k) p q =
      if q.val ⊆ p.val ∧ p.val.card = q.val.card+k then (k.factorial:ℚ) else 0 := by
  induction k generalizing p with
  | zero =>
    rw [pow_zero,Matrix.one_apply]
    by_cases eq : p=q
    · subst q
      simp
    have no : ¬ (q.val ⊆ p.val ∧ p.val.card = q.val.card+0) :=
      fun u => eq (Subtype.ext (eq_of_subset_of_card_le u.1 u.2.le).symm)
    rw [ite_eq_right eq,ite_eq_right no]
  | succ k ih =>
    rw [pow_succ',up_mul]
    by_cases a : q.val ⊆ p.val ∧ p.val.card = q.val.card+(k+1)
    · rw [ite_eq_left a]
      have e (i : Fin n) (hi : i ∈ p.val) : (up n h ^ k) (drop p i) q =
          if i ∉ q.val then (k.factorial:ℚ) else 0 := by
        have c := card_erase_add_one hi
        rw [ih]
        simp only [drop,subset_erase,a.1,true_and]
        have d : (p.val.erase i).card = q.val.card + k := by omega
        simp [d]
      rw [sum_congr rfl e,← sum_filter]
      have eq : (p.val.filter fun i => i ∉ q.val) = p.val \ q.val := by ext; simp
      rw [eq,sum_const,card_sdiff_of_subset a.1,nsmul_eq_mul,
        show p.val.card - q.val.card = k+1 by omega,Nat.factorial_succ,Nat.cast_mul]
    rw [ite_eq_right a]
    refine sum_eq_zero fun i hi => ?_
    rw [ih]
    apply ite_eq_right
    intro e
    have c := card_erase_add_one hi
    dsimp only [drop] at e
    exact a ⟨e.1.trans (erase_subset _ _),by omega⟩
end
end Sharp.Schedule.Sweep

/-! # Blocking the series into chunks of w coefficients
The high power is restricted to a smaller set since each multiplication
raises the weight by one. Transposition gives the downward formula. -/
namespace Sharp.Schedule.Sweep
open Finset Clock
open scoped Matrix Kronecker
noncomputable section
variable {n h j w : ℕ}
variable {a b : ℕ}

def expand (h : ℕ) (A : Mat (Low n a)) : Mat (Low n h) :=
  Matrix.of fun p q =>
    if i : p.val.card ≤ a then
      if j : q.val.card ≤ a then A ⟨p.val,i⟩ ⟨q.val,j⟩ else 0
    else 0

theorem expand_transpose (A : Mat (Low n a)) (h : ℕ) : expand h Aᵀ = (expand h A)ᵀ := by
  ext p q
  simp only [expand,Matrix.of_apply,Matrix.transpose_apply]
  split_ifs <;> rfl

theorem transpose_poly {Y : Type} [Fintype Y] [DecidableEq Y]
    (A : Mat Y) (d : ℕ) (c : ℕ → ℚ) : poly Aᵀ d c = (poly A d c)ᵀ := by
  simp [poly,Matrix.transpose_sum,Matrix.transpose_smul,Matrix.transpose_pow]

theorem poly_entry (c : ℕ → ℚ) (p q : Low n h) (d : ℕ) :
    poly (up n h) d c p q = if q.val ⊆ p.val ∧ p.val.card-q.val.card ≤ d then
      c (p.val.card-q.val.card) * ((p.val.card-q.val.card).factorial:ℚ) else 0 := by
  rw [poly,Matrix.sum_apply]
  by_cases a : q.val ⊆ p.val ∧ p.val.card - q.val.card ≤ d
  · rw [ite_eq_left a,sum_eq_single_of_mem (p.val.card-q.val.card)
      (mem_range.mpr (by omega))]
    · have b := card_le_card a.1
      rw [Matrix.smul_apply,smul_eq_mul,up_count,ite_eq_left ⟨a.1,by omega⟩]
    intro i hi ne
    rw [Matrix.smul_apply,smul_eq_mul,up_count,ite_eq_right (by intro e; omega),mul_zero]
  rw [ite_eq_right a]
  refine sum_eq_zero fun i hi => ?_
  have e := mem_range.mp hi
  rw [Matrix.smul_apply,smul_eq_mul,up_count,ite_eq_right (fun g => a ⟨g.1,by omega⟩),mul_zero]

theorem poly_expand (c : ℕ → ℚ) (p q : Low n h) (d : ℕ) (le : p.val.card ≤ a) :
    expand h (poly (up n a) d c) p q = poly (up n h) d c p q := by
  rw [expand,Matrix.of_apply,dite_eq_left le]
  split
  · rw [poly_entry,poly_entry]
  · rename_i no
    have bad : ¬ q.val ⊆ p.val := fun e => no ((card_le_card e).trans le)
    simp [poly_entry,bad]

theorem block_up (le : w ≤ h) (n : ℕ) (c : ℕ → ℚ) :
    (up n h)^w * expand h (poly (up n (h-w)) (h-w) c) =
      (up n h)^w * poly (up n h) (h-w) c := by
  ext p q
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine sum_congr rfl fun r _ => ?_
  by_cases t : r.val.card ≤ h-w
  · rw [poly_expand _ r q _ t]
  have b := p.property
  rw [up_count,ite_eq_right (by intro e; omega),zero_mul,zero_mul]

theorem chunks {Y : Type} [Fintype Y] [DecidableEq Y] (A : Mat Y)
    (pw : 0 < w) (le : w ≤ h) (c : ℕ → ℚ) :
    poly A h c = poly A (w-1) c + A^w * poly A (h-w) (fun i => c (w+i)) := by
  unfold poly
  rw [show h+1=w+(h-w+1) by omega,sum_range_add,Nat.sub_add_cancel pw,Matrix.mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul,pow_add]

def direction (b : Bool) (n h : ℕ) := if b then up n h else (up n h)ᵀ
def chain {Y : Type} [Fintype Y] (b : Bool) (A B : Mat Y) := if b then A*B else B*A

theorem blocked (pw : 0<w) (le : w ≤ h) (b : Bool) (n : ℕ) (c : ℕ → ℚ) :
    poly (direction b n h) h c = poly (direction b n h) (w-1) c +
      chain b ((direction b n h)^w)
        (expand h (poly (direction b n (h-w)) (h-w) (fun i => c (w+i)))) := by
  have e := chunks (up n h) pw le c
  rw [← block_up le] at e
  cases b
  · simpa only [direction,chain,Bool.false_eq_true,ite_false,transpose_poly,expand_transpose,
      Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_pow] using congrArg Matrix.transpose e
  · exact e
end
end Sharp.Schedule.Sweep
