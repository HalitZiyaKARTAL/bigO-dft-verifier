import Submission.Sharp.BoundaryMixing
import Submission.Sharp.ClockBoundary
import Submission.Sharp.BoundaryFeedback

set_option autoImplicit false

set_option maxHeartbeats 800000
set_option maxRecDepth 5000

/-! # The coefficient equations at one hidden coordinate
Active and inactive slots use opposite delays. In each class the
unwanted outputs are strictly later than all its principal outputs.
This yields the diagonal statement without a division of power series. -/
namespace Sharp.Clock
open Finset
open scoped Matrix
noncomputable section
variable {n s : ℕ} {M : Mat (Fin n)} {T : Finset (Fin n)} {i j : Fin n} {b : Bool}

abbrev Sequence (n : ℕ) := ℕ → Fin n → ℚ

def front (T : Finset (Fin n)) := univ.filter fun i : Fin n => i.val < T.card
def side (b : Bool) (S : Finset (Fin n)) := if b then S else Sᶜ
def delay (b : Bool) (i : Fin n) := if b then i.val else n - 1 - i.val

theorem side_card (T : Finset (Fin n)) (b : Bool) :
    (side b (front T)).card = (side b T).card := by
  have e : (front T).card = T.card := count_lt n _ ((card_le_univ _).trans_eq
    (Fintype.card_fin n))
  cases b <;> simp [side,card_compl,e]

theorem side_delay (hp : i ∈ side b (front T)) (hq : j ∉ side b (front T)) :
    delay b i < delay b j := by
  cases b <;> simp [side,front,delay] at hp hq ⊢ <;> omega

theorem delay_lt (b : Bool) (i : Fin n) : delay b i < n := by
  cases b <;> simp [delay]
  omega

def keep (S : Finset (Fin n)) (x : Fin n → ℚ) (i : Fin n) : ℚ := if i ∈ S then x i else 0

theorem kept (S : Finset (Fin n)) (x : Fin n → ℚ) : OnCols S (keep S x) := by
  intro i e
  simp [keep,e]

def leg (M : Mat (Fin n)) (T : Finset (Fin n)) (b : Bool) (v : Sequence n) (s : ℕ) (i : Fin n) : ℚ :=
  if delay b i ≤ s then (M *ᵥ keep (side b T) (v (s - delay b i))) i else 0

def equation (M : Mat (Fin n)) (T : Finset (Fin n)) (v : Sequence n) : Sequence n :=
  leg M T true v + leg M T false v

theorem leg_before {v : Sequence n} (good : Full M) (outside : i ∉ side b (front T))
    (prior : ∀ u < s, ∀ j, leg M T b v u j = 0) : leg M T b v s i = 0 := by
  unfold leg
  split
  · rename_i h
    have z : keep (side b T) (v (s-delay b i)) = 0 := by
      apply good _ _ (side_card T b) _ (kept _ _)
      intro j hj
      have u := side_delay hj outside
      have e := prior (s - delay b i + delay b j) (by omega) j
      rwa [leg,ite_eq_left (by omega),Nat.add_sub_cancel] at e
    rw [z,Matrix.mulVec_zero]
    rfl
  · rfl

theorem both_legs {v : Sequence n} (good : Full M)
    (prior : ∀ u < s, ∀ j, equation M T v u j = 0) :
    ∀ u < s, ∀ j b, leg M T b v u j = 0 := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro hu j b
    have e : leg M T true v u j + leg M T false v u j = 0 := prior u hu j
    by_cases m : j ∈ front T
    · have k : j ∉ side false (front T) := by simp [side,m]
      have z := leg_before (v:=v) (s:=u) good k (fun w hw i => ih w hw (by omega) i false)
      rw [z,add_zero] at e
      cases b <;> assumption
    · have k : j ∉ side true (front T) := m
      have z := leg_before (v:=v) (s:=u) good k (fun w hw i => ih w hw (by omega) i true)
      rw [z,zero_add] at e
      cases b <;> assumption

theorem causal {v : Sequence n} (good : Full M)
    (prior : ∀ u < s, ∀ j, equation M T v u j = 0) (i : Fin n) :
    leg M T true v s i = if i.val < T.card then equation M T v s i else 0 := by
  have p := both_legs good prior
  by_cases m : i.val < T.card
  · have k : i ∉ side false (front T) := by simp [side,front,m]
    have z := leg_before (v:=v) (s:=s) good k (fun t ht j => p t ht j false)
    simp [equation,m,z]
  have k : i ∉ side true (front T) := by simp [side,front,m]
  rw [ite_eq_right m]
  exact leg_before good k (fun t ht j => p t ht j true)
end
end Sharp.Clock

/-! # Solvability of the coefficient equations
A pulse uses one nonsingular minor. It reaches any prescribed slot and
time without affecting the earlier coefficients. -/
namespace Sharp.Clock
open Finset
open scoped Matrix
noncomputable section
variable {n s : ℕ} {M : Mat (Fin n)} {T : Finset (Fin n)} {i j : Fin n} {b : Bool}

theorem keep_self {v : Fin n → ℚ} (h : OnCols T v) : keep T v = v := by
  funext i
  by_cases e : i ∈ T
  · simp [keep,e]
  · simp [keep,e,h _ e]

theorem keep_away {v : Fin n → ℚ} (h : OnCols (side b T) v) :
    keep (side (!b) T) v = 0 := by
  funext i
  by_cases e : i ∈ side (!b) T
  · have ne : i ∉ side b T := by cases b <;> simp [side] at e ⊢ <;> assumption
    simp [keep,h _ ne]
  · simp [keep,e]

theorem one_leg {v : Sequence n} (h : ∀ t, OnCols (side b T) (v t)) (s : ℕ) (i : Fin n) :
    equation M T v s i = if delay b i ≤ s then (M *ᵥ v (s-delay b i)) i else 0 := by
  have other : leg M T (!b) v s i = 0 := by
    rw [leg,keep_away (h _),Matrix.mulVec_zero]
    simp
  have main : leg M T b v s i = if delay b i ≤ s then (M *ᵥ v (s-delay b i)) i else 0 := by
    rw [leg,keep_self (h _)]
  cases b <;> simp [equation,show (!false) = true by rfl,show (!true) = false by rfl] at other ⊢
  · rw [other,zero_add,main]
  · rw [other,add_zero,main]

theorem pulse_aux (good : Full M) (late : n ≤ s) (c : ℚ) (hi : i ∈ side b (front T)) :
    ∃ v : Sequence n, ∀ u ≤ s, ∀ j : Fin n, equation M T v u j =
      if u=s ∧ j=i then c else 0 := by
  obtain ⟨z,hz,h⟩ := interpolate good (side_card T b) (fun j => if j=i then c else 0)
  let v : Sequence n := fun t => if t = s-delay b i then z else 0
  have keepv (t : ℕ) : OnCols (side b T) (v t) := by
    unfold v
    split
    · exact hz
    · exact fun _ _ => rfl
  refine ⟨v,?_⟩
  intro u le j
  rw [one_leg keepv]
  have w := (delay_lt b i).le.trans late
  by_cases e : u = s ∧ j = i
  · obtain ⟨rfl,rfl⟩ := e
    simp [v,w,h _ hi]
  rw [ite_eq_right e]
  split
  · rename_i hj
    by_cases d : u - delay b j = s - delay b i
    · have a : j ∈ side b (front T) := by
        by_contra no
        have := side_delay hi no
        omega
      have ne : j ≠ i := by
        rintro rfl
        exact e ⟨by omega,rfl⟩
      simp [v,d,h _ a,ne]
    · simp [v,d]
  · rfl

theorem pulse (good : Full M) (T : Finset (Fin n)) (late : n ≤ s) (i : Fin n) (c : ℚ) :
    ∃ v : Sequence n, ∀ u ≤ s, ∀ j : Fin n, equation M T v u j =
      if u=s ∧ j=i then c else 0 := by
  by_cases e : i ∈ front T
  · exact pulse_aux (b:=true) good late c e
  exact pulse_aux (b:=false) good late c (by simp [side,e])

theorem keep_add (T : Finset (Fin n)) (v w : Fin n → ℚ) :
    keep T (v+w) = keep T v + keep T w := by
  funext i
  simp [keep,ite_add_ite]

theorem leg_add (M : Mat (Fin n)) (T : Finset (Fin n)) (b : Bool) (v w : Sequence n)
    (s : ℕ) (j : Fin n) : leg M T b (v+w) s j = leg M T b v s j + leg M T b w s j := by
  unfold leg
  split <;> simp [keep_add,Matrix.mulVec_add]

theorem equation_add (M : Mat (Fin n)) (T : Finset (Fin n)) (v w : Sequence n)
    (s : ℕ) (j : Fin n) : equation M T (v+w) s j = equation M T v s j + equation M T w s j := by
  simp only [equation,Pi.add_apply,leg_add]
  ring

theorem equation_zero (M : Mat (Fin n)) (T : Finset (Fin n)) (s : ℕ) (j : Fin n) :
    equation M T 0 s j = 0 := by
  have e (t : Finset (Fin n)) : keep t 0 = 0 := by ext; simp [keep]
  simp [equation,leg,e]

theorem pulses (good : Full M) (T : Finset (Fin n)) (late : n ≤ s) (x : Fin n → ℚ) :
    ∃ v : Sequence n, ∀ u ≤ s, ∀ j, equation M T v u j = if u=s then x j else 0 := by
  suffices ∀ S : Finset (Fin n), ∃ v : Sequence n, ∀ u ≤ s, ∀ j,
      equation M T v u j = if u=s ∧ j∈S then x j else 0 by
    simpa using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp [equation_zero]⟩
  | @insert i S no ih =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨w,hw⟩ := pulse good T late i (x i)
    refine ⟨v+w,?_⟩
    intro u le j
    rw [equation_add,hv _ le,hw _ le]
    by_cases e : j = i
    · subst j
      simp [no]
    · simp [e]

theorem solve_scalar (good : Full M) (T : Finset (Fin n)) (x : Sequence n)
    (z : ∀ s < n, ∀ i, x s i = 0) (k : ℕ) :
    ∃ v : Sequence n, ∀ s < k, ∀ i, equation M T v s i = x s i := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    by_cases late : n ≤ k
    · obtain ⟨v,h⟩ := ih
      obtain ⟨w,g⟩ := pulses good T late (x k - equation M T v k)
      refine ⟨v+w,?_⟩
      intro s hs i
      rw [equation_add,g _ (by omega)]
      by_cases e : s=k
      · subst s
        simp
      · rw [ite_eq_right e,add_zero,h _ (by omega)]
    · refine ⟨0,?_⟩
      intro s hs i
      rw [equation_zero,z _ (by omega)]
end
end Sharp.Clock

/-! # Evaluating a mixing stage in the hidden coordinates -/
namespace Sharp.Clock
open Finset
open scoped Matrix Kronecker
noncomputable section
variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D]
  {Q V : Mat D} {M : Mat (Fin n)} {f : Fin n → D → Bool}

abbrev Slot (n : ℕ) (D : Type) := Fin n × D
abbrev Frame (n : ℕ) (D : Type) := Fin (2*n) × Slot n D
abbrev Feed (n : ℕ) (D : Type) := Fin n × Slot n D

def hideVec (V : Mat D) (x : Slot n D → ℚ) (d : D) (i : Fin n) := (V *ᵥ slice x i) d
omit [DecidableEq D] in
theorem slice_of_bundle (A : Fin n → Mat D) (x : Slot n D → ℚ) (i : Fin n) :
    slice (bundle A *ᵥ x) i = A i *ᵥ slice x i := by
  funext d
  simp [slice,Matrix.mulVec,bundle,dotProduct,Fintype.sum_prod_type,ite_mul]
omit [DecidableEq D] in
theorem hide_add (V : Mat D) (x y : Slot n D → ℚ) (d : D) :
    hideVec V (x+y) d = hideVec V x d + hideVec V y d := by
  funext i
  have e : slice (x+y) i = slice x i + slice y i := rfl
  simp only [hideVec,e,Matrix.mulVec_add,Pi.add_apply]
omit [DecidableEq D] in
theorem hide_sub (V : Mat D) (x y : Slot n D → ℚ) (d : D) :
    hideVec V (x-y) d = hideVec V x d - hideVec V y d := by
  funext i
  have e : slice (x-y) i = slice x i - slice y i := rfl
  simp only [hideVec,e,Matrix.mulVec_sub,Pi.sub_apply]
omit [DecidableEq D] in
theorem hide_zero (V : Mat D) (d : D) : hideVec V (0 : Slot n D → ℚ) d = 0 := by
  ext i
  change (V *ᵥ (0 : D → ℚ)) d = 0
  simp

theorem hide_ext (qv : Q*V=1) {x y : Slot n D → ℚ}
    (eq : ∀ d, hideVec V x d = hideVec V y d) : x = y := by
  funext ⟨i,d⟩
  have h : V *ᵥ slice x i = V *ᵥ slice y i := funext fun z => congrFun (eq z) i
  have a := congrArg (Matrix.mulVec Q) h
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,qv,Matrix.one_mulVec,Matrix.one_mulVec] at a
  exact congrFun a d

theorem hide_mask (vq : V*Q=1) (f : Fin n → D → Bool) (x : Slot n D → ℚ) (d : D) :
    hideVec V (hides Q V f *ᵥ x) d = keep (active f d) (hideVec V x d) := by
  funext i
  rw [hideVec,hides,slice_of_bundle,masked,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec (M:=V),vq,Matrix.one_mulVec]
  simp [keep,active,boolDiag,Matrix.mulVec_diagonal,hideVec]

def physicalSide (b : Bool) (T : Mat (Slot n D)) := if b then T else 1-T

theorem hide_side (vq : V*Q=1) (f : Fin n → D → Bool) (x : Slot n D → ℚ) (b : Bool) (d : D) :
    hideVec V (physicalSide b (hides Q V f) *ᵥ x) d =
      keep (side b (active f d)) (hideVec V x d) := by
  cases b
  · simp only [physicalSide,Bool.false_eq_true,ite_false,Matrix.sub_mulVec,Matrix.one_mulVec,
      hide_sub,hide_mask vq]
    funext i
    by_cases e : i ∈ active f d <;> simp [side,keep,e]
  · exact hide_mask vq f x d

theorem hide_mix (V : Mat D) (M : Mat (Fin n)) (x : Slot n D → ℚ) (d : D) :
    hideVec V ((M ⊗ₖ (1 : Mat D)) *ᵥ x) d = M *ᵥ hideVec V x d := by
  funext i
  have k (t : D) : ((M ⊗ₖ (1 : Mat D)) *ᵥ x) (i,t) = ∑ j, M i j * x (j,t) := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,mul_ite,ite_mul]
  simp only [hideVec,slice,Matrix.mulVec,dotProduct] at k ⊢
  simp_rw [k,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun t _ => by ring

def stage (M : Mat (Fin n)) (b : Bool) (T : Mat (Slot n D)) :=
  (M ⊗ₖ (1 : Mat D)) * physicalSide b T

theorem hide_stage (vq : V*Q=1) (M : Mat (Fin n)) (f : Fin n → D → Bool)
    (x : Slot n D → ℚ) (b : Bool) (d : D) :
    hideVec V (stage M b (hides Q V f) *ᵥ x) d =
      M *ᵥ keep (side b (active f d)) (hideVec V x d) := by
  rw [stage,← Matrix.mulVec_mulVec,hide_mix,hide_side vq]
end
end Sharp.Clock

/-! # Coefficient shifts, padding and truncation are free wire maps -/
namespace Sharp.Clock
open Finset
open scoped Matrix Kronecker
noncomputable section
variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D]

variable {u v : ℕ}

def timeWire (D : Type) [DecidableEq D] (w : Fin u → Fin n → Option (Fin v)) :
    Matrix (Fin u × Slot n D) (Fin v × Slot n D) ℚ :=
  Matrix.of fun p q => if w p.1 p.2.1 = some q.1 ∧ p.2 = q.2 then 1 else 0

theorem timeWire_some {w : Fin u → Fin n → Option (Fin v)} {s : Fin u} {t : Fin v} {i : Fin n}
    (e : w s i = some t) (x : Fin v × Slot n D → ℚ) :
    slice (slice (timeWire D w *ᵥ x) s) i = slice (slice x t) i := by
  funext d
  rw [slice,slice,Matrix.mulVec,dotProduct,sum_eq_single_of_mem (t,i,d) (mem_univ _)]
  · simp [timeWire,e,slice]
  intro q _ ne
  have no : ¬ (w s i = some q.1 ∧ (i,d) = q.2) :=
    fun a => ne (Prod.ext (Option.some.inj (a.1.symm.trans e)) a.2.symm)
  rw [timeWire,Matrix.of_apply,ite_eq_right no,zero_mul]

theorem timeWire_none {w : Fin u → Fin n → Option (Fin v)} {s : Fin u} {i : Fin n}
    (e : w s i = none) (x : Fin v × Slot n D → ℚ) :
    slice (slice (timeWire D w *ᵥ x) s) i = 0 := by
  funext d
  simp [slice,timeWire,Matrix.mulVec,dotProduct,e]

def padIndex (s : Fin (2*n)) (_ : Fin n) : Option (Fin n) :=
  if h : n ≤ s.val then some ⟨s.val-n,by omega⟩ else none

def stamp (i : Fin n) : Fin (2*n) := ⟨n+i.val,by omega⟩
def readIndex (s : Fin n) (_ : Fin n) := some (stamp s)

def shiftIndex (b : Bool) (s : Fin (2*n)) (i : Fin n) : Option (Fin (2*n)) :=
  if h : delay b i ≤ s.val then some ⟨s.val-delay b i,by omega⟩ else none

def pad (n : ℕ) (D : Type) [DecidableEq D] : Matrix (Frame n D) (Feed n D) ℚ :=
  timeWire D padIndex
def read (n : ℕ) (D : Type) [DecidableEq D] : Matrix (Feed n D) (Frame n D) ℚ :=
  timeWire D readIndex

theorem pad_before (x : Feed n D → ℚ) {s : Fin (2*n)} (e : s.val < n) :
    slice (pad n D *ᵥ x) s = 0 := by
  funext ⟨i,d⟩
  exact congrFun (timeWire_none (w:=padIndex) (s:=s) (i:=i) (by simp [padIndex,e.not_ge]) x) d

theorem pad_stamp (x : Feed n D → ℚ) (i : Fin n) :
    slice (pad n D *ᵥ x) (stamp i) = slice x i := by
  funext ⟨j,d⟩
  exact congrFun (timeWire_some (w:=padIndex) (s:=stamp i) (t:=i) (i:=j)
    (by simp [padIndex,stamp]) x) d

theorem read_stamp (y : Frame n D → ℚ) (i : Fin n) :
    slice (read n D *ᵥ y) i = slice y (stamp i) := by
  funext ⟨j,d⟩
  exact congrFun (timeWire_some (w:=readIndex) (s:=i) (t:=stamp i) (i:=j) rfl y) d
end
end Sharp.Clock

/-! # The square, possibly singular, coefficient system -/
namespace Sharp.Clock
open Finset
open scoped Matrix Kronecker
noncomputable section
variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D]
  {Q V : Mat D} {M : Mat (Fin n)} {f : Fin n → D → Bool}

def physicalLeg (M : Mat (Fin n)) (T : Mat (Slot n D)) (b : Bool) : Mat (Frame n D) :=
  timeWire D (shiftIndex b) * ((1 : Mat (Fin (2*n))) ⊗ₖ stage M b T)

def system (M : Mat (Fin n)) (T : Mat (Slot n D)) : Mat (Frame n D) :=
  physicalLeg M T true + physicalLeg M T false

def coeffs (V : Mat D) (x : Frame n D → ℚ) (d : D) : Sequence n :=
  fun t => if h : t < 2*n then hideVec V (slice x ⟨t,h⟩) d else 0
omit [DecidableEq D] in
theorem at_time (V : Mat D) (x : Frame n D → ℚ) (d : D) (t : Fin (2*n)) :
    coeffs V x d t.val = hideVec V (slice x t) d := by
  simp [coeffs]
omit [DecidableEq D] in
theorem slice_copy (L : Mat (Slot n D)) (x : Frame n D → ℚ) (t : Fin (2*n)) :
    slice (((1 : Mat (Fin (2*n))) ⊗ₖ L) *ᵥ x) t = L *ᵥ slice x t := by
  funext i
  simp [slice,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]

theorem physicalLeg_eq (vq : V*Q=1) (M : Mat (Fin n)) (f : Fin n → D → Bool)
    (b : Bool) (x : Frame n D → ℚ) (d : D) (t : Fin (2*n)) (i : Fin n) :
    hideVec V (slice (physicalLeg M (hides Q V f) b *ᵥ x) t) d i =
      leg M (active f d) b (coeffs V x d) t.val i := by
  rw [physicalLeg,← Matrix.mulVec_mulVec,hideVec,leg]
  by_cases h : delay b i ≤ t.val
  · let u : Fin (2*n) := ⟨t.val-delay b i,by omega⟩
    have e : shiftIndex b t i = some u := by simp [shiftIndex,h,u]
    rw [timeWire_some e,slice_copy,ite_eq_left h]
    change hideVec V (stage M b (hides Q V f) *ᵥ slice x u) d i =
      (M *ᵥ keep (side b (active f d)) (coeffs V x d u.val)) i
    rw [hide_stage vq,at_time]
  have e : shiftIndex b t i = none := by simp [shiftIndex,h]
  rw [timeWire_none e,Matrix.mulVec_zero,ite_eq_right h]
  rfl

theorem system_eq (vq : V*Q=1) (M : Mat (Fin n)) (f : Fin n → D → Bool)
    (x : Frame n D → ℚ) (d : D) (t : Fin (2*n)) (i : Fin n) :
    hideVec V (slice (system M (hides Q V f) *ᵥ x) t) d i =
      equation M (active f d) (coeffs V x d) t.val i := by
  have e (u v : Frame n D → ℚ) : slice (u+v) t = slice u t + slice v t := rfl
  rw [system,Matrix.add_mulVec,e,hide_add,Pi.add_apply,physicalLeg_eq vq,physicalLeg_eq vq]
  rfl

def back (Q : Mat D) (y : D → Sequence n) : Frame n D → ℚ :=
  fun p => (Q *ᵥ fun d => y d p.1.val p.2.1) p.2.2

theorem back_eq (vq : V*Q=1) (y : D → Sequence n) (d : D) (s : ℕ) (hs : s < 2*n) :
    coeffs V (back Q y) d s = y d s := by
  funext i
  rw [coeffs,dite_eq_left hs,hideVec]
  change (V *ᵥ (Q *ᵥ fun d => y d s i)) d = y d s i
  rw [Matrix.mulVec_mulVec,vq,Matrix.one_mulVec]

theorem back_system (vq : V*Q=1) (M : Mat (Fin n)) (f : Fin n → D → Bool)
    (y : D → Sequence n) (d : D) (t : Fin (2*n)) (i : Fin n) :
    hideVec V (slice (system M (hides Q V f) *ᵥ back Q y) t) d i =
      equation M (active f d) (y d) t.val i := by
  have e (b : Bool) : leg M (active f d) b (coeffs V (back Q y) d) t.val i =
      leg M (active f d) b (y d) t.val i := by
    rw [leg,leg,back_eq vq _ _ _ (by omega)]
  rw [system_eq vq]
  exact congrArg₂ (·+·) (e true) (e false)

theorem consistency (qv : Q*V=1) (vq : V*Q=1) (good : Full M) (f : Fin n → D → Bool)
    (x : Feed n D → ℚ) : ∃ v, system M (hides Q V f) *ᵥ v = pad n D *ᵥ x := by
  have z (d : D) (s : ℕ) (hs : s<n) (i : Fin n) :
      coeffs V (pad n D *ᵥ x) d s i = 0 := by
    rw [coeffs,dite_eq_left (by omega),pad_before x (show s < n from hs),hide_zero]
    rfl
  choose y hy using (fun d => solve_scalar good (active f d) _ (z d) (2*n))
  refine ⟨back Q y,?_⟩
  funext ⟨t,i⟩
  refine congrFun (hide_ext qv (x:=slice (system M (hides Q V f) *ᵥ back Q y) t) (y:=slice (pad n D *ᵥ x) t) ?_) i
  intro d
  funext j
  rw [back_system vq,hy _ _ t.isLt,at_time]
end
end Sharp.Clock

/-! # Extraction of the diagonal in coefficient order -/
namespace Sharp.Clock
open Finset
open scoped Matrix Kronecker
noncomputable section
variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D]
  {Q V : Mat D} {M : Mat (Fin n)} {f : Fin n → D → Bool}

def Corrects (R B : Mat (Frame n D)) :=
  ∀ v, R *ᵥ (B *ᵥ (R *ᵥ v)) = R *ᵥ v

def transfer (M : Mat (Fin n)) (T : Mat (Slot n D)) (B : Mat (Frame n D)) :
    Mat (Feed n D) := read n D * physicalLeg M T true * B * pad n D

theorem pad_prior (x : Feed n D → ℚ) (i : Fin n)
    (zero : ∀ j : Fin n, j.val < i.val → slice x j = 0) (t : Fin (2*n))
    (early : t.val < (stamp i).val) : slice (pad n D *ᵥ x) t = 0 := by
  by_cases h : t.val < n
  · exact pad_before _ h
  let j : Fin n := ⟨t.val-n,by omega⟩
  have e : t = stamp j := by apply Fin.ext; dsimp only [stamp,j]; omega
  rw [e,pad_stamp,zero _ (by dsimp only [stamp,j] at *; omega)]

theorem transfer_slice (qv : Q*V=1) (vq : V*Q=1) (good : Full M)
    {B : Mat (Frame n D)} (corr : Corrects (system M (hides Q V f)) B)
    (x : Feed n D → ℚ) (i : Fin n)
    (zero : ∀ j : Fin n, j.val < i.val → slice x j = 0) :
    slice (transfer M (hides Q V f) B *ᵥ x) i = hides Q V (initial f) *ᵥ slice x i := by
  obtain ⟨v,hv⟩ := consistency qv vq good f x
  let y := B *ᵥ (pad n D *ᵥ x)
  have eq : system M (hides Q V f) *ᵥ y = pad n D *ᵥ x := by
    unfold y
    rw [← hv,corr v]
  rw [transfer,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,read_stamp]
  apply hide_ext qv
  intro d
  have calc_eq (t : Fin (2*n)) (j : Fin n) :
      equation M (active f d) (coeffs V y d) t.val j =
      hideVec V (slice (pad n D *ᵥ x) t) d j := by
    rw [← system_eq vq,eq]
  have prior : ∀ u < (stamp i).val, ∀ j, equation M (active f d) (coeffs V y d) u j = 0 := by
    intro u hu j
    let t : Fin (2*n) := ⟨u,hu.trans (stamp i).isLt⟩
    rw [calc_eq t,pad_prior x i zero t hu,hide_zero]
    rfl
  funext j
  change hideVec V (slice (physicalLeg M (hides Q V f) true *ᵥ y) _) _ _ = _
  rw [physicalLeg_eq vq,causal good prior,calc_eq,pad_stamp,hide_mask vq]
  have h : j ∈ active (initial f) d ↔ j.val < (active f d).card := by
    rw [active,mem_filter]
    simp [initial]
  simp only [keep,h]
omit [DecidableEq D] [Fintype D] in
theorem single_slice {Y : Type} [DecidableEq Y] (i j : Fin n) (z : Y) :
    slice (Pi.single (j,z) (1:ℚ)) i = if i=j then Pi.single z 1 else 0 := by
  funext u
  by_cases e : i=j <;> simp [slice,Pi.single_apply,e]
omit [DecidableEq D] [Fintype D] in
theorem single_entry {Y : Type} [Fintype Y] [DecidableEq Y] (A : Mat Y) (x y : Y) :
    (A *ᵥ Pi.single y 1) x = A x y := by
  simp [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite]
omit [DecidableEq D] [Fintype D] in
theorem time_block (A : Mat (Feed n D)) (i j : Fin n) :
    (timeFlag n).change A i j = block A i j := by
  simp [Flag.change,timeFlag,Matrix.one_apply,mul_ite,ite_smul]

theorem transfer_spec (qv : Q*V=1) (vq : V*Q=1) (good : Full M)
    {B : Mat (Frame n D)} (corr : Corrects (system M (hides Q V f)) B) :
    (timeFlag n).Spec (transfer M (hides Q V f) B) (hides Q V (initial f)) := by
  intro i j le
  change i.val ≤ j.val at le
  rw [time_block]
  ext u z
  have zero : ∀ k : Fin n, k.val < i.val → slice (Pi.single (j,z) (1:ℚ)) k = 0 :=
    fun k h => by rw [single_slice,ite_eq_right (by rintro rfl; omega)]
  have h := congrFun (transfer_slice qv vq good corr _ i zero) u
  rw [single_slice] at h
  change (transfer M (hides Q V f) B *ᵥ Pi.single (j,z) 1) (i,u) = _ at h
  rw [single_entry] at h
  rw [block_apply,h]
  split
  · rw [single_entry]
  · rw [Matrix.mulVec_zero]
    rfl
end
end Sharp.Clock

/-! # Price of the hidden selector
With n slots and d data positions there are 2n²d auxiliary unknowns.
The physical basis uses the supplied selector and two mixing transforms.
The two entire flags are retained, with packet rank first. -/
namespace Sharp.Clock
open Finset
open scoped Matrix Kronecker
noncomputable section
variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D]

def frames (n : ℕ) (D : Type) [Fintype D] := Fintype.card (Frame n D)
omit [DecidableEq D] in
theorem frames_eq (n : ℕ) (D : Type) [Fintype D] :
    frames n D = 2*n*n*Fintype.card D := by
  simp only [frames,Fintype.card_prod,Fintype.card_fin]
  ring

def bothFlags (n : ℕ) (D : Type) [Fintype D] :=
  (packetFlag (frames n D)).prod (timeFlag n)
end
end Sharp.Clock
