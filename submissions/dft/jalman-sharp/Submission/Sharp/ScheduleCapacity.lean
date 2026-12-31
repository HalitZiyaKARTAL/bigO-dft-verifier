import Submission.Sharp.ScheduleUniversal
import Submission.Sharp.ScheduleRename

set_option autoImplicit false

set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

/-! # A fixed alphabet for the search
Nine digits encode the half-integers between minus two and two. -/
namespace Sharp.Uniform
open Finset

open Sharp.Schedule
open Sharp.Schedule.Regular
open scoped Matrix Kronecker
noncomputable section
variable {k N r : ℕ}

namespace TinySearch

abbrev Sq (I : Type) := Matrix I I ℚ

def rational (d : Fin 9) : ℚ := ((d.val:ℚ)-4)/2

theorem digit (x : ℚ) (h : Ram.bounded 2 x) : ∃ d : Fin 9, rational d = x := by
  obtain ⟨a,b⟩ := h
  have c := x.den_pos
  have u : x.den=1 ∨ x.den=2 := by omega
  rcases u with g|g
  · let d : Fin 9 := ⟨(2*x.num+4).toNat,by omega⟩
    have e : (d.val:ℤ)=2*x.num+4 := by dsimp [d]; omega
    have r : (d.val:ℚ)=2*(x.num:ℚ)+4 := by exact_mod_cast e
    exact ⟨d,by rw [rational,← Rat.num_div_den x,g,r]; norm_num⟩
  let d : Fin 9 := ⟨(x.num+4).toNat,by omega⟩
  have e : (d.val:ℤ)=x.num+4 := by dsimp [d]; omega
  have r : (d.val:ℚ)=(x.num:ℚ)+4 := by exact_mod_cast e
  exact ⟨d,by rw [rational,← Rat.num_div_den x,g,r]; norm_num⟩

theorem digit_den (d : Fin 9) : Den 2 (rational d) :=
  ⟨d.val,4,by unfold rational; push_cast; ring⟩

abbrev Grid (N : ℕ) := Fin N × Fin N → Fin 9

def parse (a : Grid N) : Sq (Fin N) :=
  Matrix.of fun i j => rational (a (i,j))

theorem grid (A : Sq (Fin N)) (h : ∀ i j, Ram.bounded 2 (A i j)) :
    ∃ a : Grid N, parse a = A := by
  choose f e using fun i j => digit (A i j) (h i j)
  exact ⟨fun x => f x.1 x.2,by ext; exact e _ _⟩

def pad (S : Finset (Fin N)) (A : Sq S) : Sq (Fin N) :=
  Matrix.of fun i j => if u : i ∈ S then if v : j ∈ S then A ⟨i,u⟩ ⟨j,v⟩ else 0 else 0

theorem pad_sparse {S : Finset (Fin N)} {A : Sq S} (h : Sparse A 1) :
    Sparse (pad S A) 1 := by
  refine ⟨width.of_single ?_,width.of_single ?_⟩
  · intro i j k a b
    by_cases u : i ∈ S
    · by_cases v : j ∈ S
      · by_cases w : k ∈ S
        · exact congrArg Subtype.val (h.rows.single ⟨i,u⟩ ⟨j,v⟩ ⟨k,w⟩
            (by simpa [pad,u,v] using a) (by simpa [pad,u,w] using b))
        simp [pad,u,w] at b
      simp [pad,u,v] at a
    simp [pad,u] at a
  intro i j k a b
  by_cases u : i ∈ S
  · by_cases v : j ∈ S
    · by_cases w : k ∈ S
      · exact congrArg Subtype.val (h.cols.single ⟨i,u⟩ ⟨j,v⟩ ⟨k,w⟩
          (by simpa [pad,u,v] using a) (by simpa [pad,u,w] using b))
      simp [pad,w] at b
    simp [pad,v] at a
  simp [pad,u] at a

theorem grid_active {S : Finset (Fin N)} (A : Sq S) (s : Sparse A 1)
    (h : ∀ i j, Ram.bounded 2 (A i j)) :
    ∃ a : Grid N, Sparse (parse a) 1 ∧ (parse a).submatrix (Subtype.val : S → Fin N)
      (Subtype.val : S → Fin N) = A := by
  have z : Ram.bounded 2 0 := by unfold Ram.bounded; decide
  have b : ∀ i j, Ram.bounded 2 (pad S A i j) := by
    intro i j
    rw [pad,Matrix.of_apply]
    split
    · split
      · apply h
      exact z
    exact z
  obtain ⟨a,e⟩ := grid _ b
  refine ⟨a,by rw [e]; exact pad_sparse s,?_⟩
  rw [e]
  ext i j
  simp [pad]
end TinySearch
end
end Sharp.Uniform

/-! # Canonical words without repeated letters -/
namespace Sharp.Uniform
open Finset
open Sharp.Clock (word)
open Sharp.Schedule
open Sharp.Schedule.Regular
open scoped Matrix Kronecker
noncomputable section
variable {k r : ℕ} {X : Type} [Fintype X] [DecidableEq X] {V : Fin k → Matrix X X ℚ}

namespace TinySearch

abbrev shifts (k : ℕ) := Schedule.Regular.flip k

def listing (s : Bits k) := List.ofFn (s.orderEmbOfFin rfl)

theorem list_size (s : Bits k) : (listing s).length = s.card := List.length_ofFn

theorem list_unique (s : Bits k) : (listing s).Nodup :=
  List.nodup_ofFn.mpr (s.orderEmbOfFin rfl).injective

theorem list_set (s : Bits k) : (listing s).toFinset = s := by
  ext j
  rw [List.mem_toFinset,listing,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    exact s.orderEmbOfFin_mem rfl i
  intro u
  obtain ⟨i,e⟩ := (s.orderIsoOfFin rfl).surjective ⟨j,u⟩
  exact ⟨i,congrArg Subtype.val e⟩

theorem rank_get (s : Bits k) (i : Fin (listing s).length) :
    (listing s).get i ∈ s ∧
    (univ.filter (fun j : Fin k => j ∈ s ∧ j.val < ((listing s).get i).val)).card = i.val := by
  refine ⟨by simpa only [list_set] using List.mem_toFinset.mpr (List.get_mem (listing s) i),?_⟩
  let l := Fin.cast (list_size s) i
  let a := s.orderEmbOfFin rfl
  have e : (listing s).get i = a l := List.get_ofFn _ _
  rw [e]
  have g : univ.filter (fun j : Fin k => j ∈ s ∧ j.val < (a l).val) =
      (Iio l).map a.toEmbedding := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_map,mem_Iio]
    constructor
    · rintro ⟨u,h⟩
      obtain ⟨m,v⟩ := (s.orderIsoOfFin rfl).surjective ⟨j,u⟩
      have r : a m = j := congrArg Subtype.val v
      exact ⟨m,a.lt_iff_lt.mp (by rw [r]; exact h),r⟩
    rintro ⟨m,v,rfl⟩
    exact ⟨s.orderEmbOfFin_mem rfl m,a.strictMono v⟩
  rw [g,card_map,Fin.card_Iio]
  rfl

theorem listed (h : Together V) (s : Bits k) : word V (listing s) = pack V s := by
  have e := h.list _ (list_unique s)
  rw [list_set] at e
  exact e.symm

theorem reduced (w : List (Fin k)) :
    word (shifts k) (listing (parity w)) = word (shifts k) w :=
  (listed (regular k).together _).trans ((regular k).parity_word w)

def xorBits (s x : Bits k) := (s \ x) ∪ (x \ s)

theorem xor_insert {s : Bits k} {i : Fin k} (no : i ∉ s) (x : Bits k) :
    xorBits (insert i s) x = xorBits s (Bit.toggle i x) := by
  ext j
  by_cases u : i ∈ x <;> by_cases v : j=i
  · subst j; simp [xorBits,Bit.toggle,u,no]
  · simp [xorBits,Bit.toggle,u,v]
  · subst j; simp [xorBits,Bit.toggle,u,no]
  simp [xorBits,Bit.toggle,u,v]

theorem shifted (s x y : Bits k) :
    pack (shifts k) s x y = if xorBits s x = y then 1 else 0 := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp [xorBits,Matrix.one_apply]
  | @insert i s no ih =>
    rw [(regular k).together.adding no,xor_insert no]
    change (Bit.op i Kind.invertBit * pack (shifts k) s) x y = _
    rw [Bit.action]
    exact (one_mul _).trans (ih _)

theorem shift_word (s x y : Bits k) :
    word (shifts k) (listing s) x y = if xorBits s x = y then 1 else 0 := by
  rw [listed (regular k).together,shifted]

theorem total_shift (x y : Bits k) :
    word (shifts k) (List.finRange k) x y = if xᶜ = y then 1 else 0 := by
  unfold word
  rw [← (regular k).together.list _ (List.nodup_finRange k)]
  have e : (List.finRange k).toFinset = univ := by ext; simp
  rw [e,shifted]
  simp [xorBits,compl_eq_univ_sdiff,sdiff_eq_empty_iff_subset.mpr (subset_univ x)]
end TinySearch
end
end Sharp.Uniform

/-! # Fixed dimensions for searching over templates
Terms have full control matrices in the encoding and use only their
restriction to the active set. Missing terms are represented by zero. -/
namespace Sharp.Uniform
open Finset
open Sharp.Clock (word)
open Sharp.Schedule
open Sharp.Schedule.Regular
open scoped Matrix Kronecker
noncomputable section
variable {k N M p : ℕ}

namespace TinySearch

abbrev Term (k N : ℕ) := Grid N × Bits k
abbrev Raw (k N M : ℕ) := Finset (Fin N) × Grid N × (Fin M → Term k N)

def localMat (S : Finset (Fin N)) (U : Grid N) : Sq S :=
  (parse U).submatrix Subtype.val Subtype.val

def entry (S : Finset (Fin N)) (a : Term k N) : Sq (S × Bits k) :=
  localMat S a.1 ⊗ₖ word (shifts k) (listing a.2)

def decode (a : Raw k N M) : Slot k N where
  active := a.1
  mono := parse a.2.1
  n := M
  P j := localMat a.1 (a.2.2 j).1
  w j := listing (a.2.2 j).2

def testTerm (a : Term k N) (p : ℕ) := Sparse (parse a.1) 1 ∧ a.2.card ≤ p

def admissible (a : Raw k N M) (p : ℕ) :=
  Sparse (parse a.2.1) 1 ∧ ∀ j, testTerm (a.2.2 j) p

theorem slot_valid {a : Raw k N M} (h : admissible a p) (cap : M ≤ 2^p) :
    (decode a).Valid p := by
  refine ⟨h.1,cap,?_,?_,?_,?_⟩
  · exact fun j => sparse_cut (h.2 j).1 Subtype.val Subtype.val_injective
  · exact fun j u v => digit_den _
  · exact fun j => (list_size _).le.trans (h.2 j).2
  exact fun j => list_unique _

def blank (k N : ℕ) : Term k N := (fun _ => ⟨4,by decide⟩,∅)

theorem blank_grid (k N : ℕ) : parse (blank k N).1 = 0 := by
  ext i j
  norm_num [parse,blank,rational]

theorem blank_valid (k N p : ℕ) : testTerm (blank k N) p := by
  unfold testTerm
  rw [blank_grid]
  simp [Sparse,blank]

theorem blank_zero (S : Finset (Fin N)) (k : ℕ) : entry S (blank k N) = 0 := by
  rw [entry,localMat,blank_grid]
  simp

theorem padding {n : ℕ} (a : Fin n → Term k N) (h : ∀ i, testTerm (a i) p)
    (len : n ≤ M) : ∃ f : Fin M → Term k N,
      (∀ i, testTerm (f i) p) ∧ ∀ S, ∑ i, entry S (f i) = ∑ i, entry S (a i) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le len
  refine ⟨Fin.addCases (motive:=fun _ => Term k N) a (fun _ => blank k N),?_,?_⟩
  · intro i
    induction i using Fin.addCases
    · rw [Fin.addCases_left]; apply h
    rw [Fin.addCases_right]; apply blank_valid
  intro S
  rw [Fin.sum_univ_add]
  simp [Fin.addCases_left,Fin.addCases_right,blank_zero]

theorem encode (s : Step (Fin N) (Bits k)) (h : s.ValidBounded (shifts k) p) :
    ∃ a : Raw k N (2^p), admissible a p ∧ (decode a).step (shifts k) = s := by
  obtain ⟨S,R,U⟩ := s
  obtain ⟨mono,b,_,n,P,w,cap,sp,bd,le,e⟩ := h
  change Sparse U 1 at mono
  change R = ∑ i, P i ⊗ₖ word (shifts k) (w i) at e
  obtain ⟨g,eq⟩ := grid U b
  choose f thin valP using fun i => grid_active (P i) (sp i) (bd i)
  let t (i : Fin n) : Term k N := (f i,parity (w i))
  have good (i : Fin n) : testTerm (t i) p :=
    ⟨thin i,(parity_length _).trans (le i)⟩
  obtain ⟨a,u,v⟩ := padding t good cap
  have e' : (∑ i, entry S (a i)) = R := by
    rw [v,e]
    apply sum_congr rfl
    intro i _
    change (parse (f i)).submatrix _ _ ⊗ₖ word (shifts k) (listing (parity (w i))) = _
    rw [valP,reduced]
  refine ⟨(S,g,a),⟨eq.symm ▸ mono,u⟩,?_⟩
  change (Step.mk S (∑ i, entry S (a i)) (parse g)) = Step.mk S R U
  rw [eq,e']
end TinySearch
end
end Sharp.Uniform

/-! # A finite acceptance criterion for a template -/
namespace Sharp.Uniform
open Finset
open Sharp.Clock (word)
open Sharp.Schedule
open Sharp.Schedule.Regular
open scoped Matrix Kronecker
noncomputable section
variable {k N T M C p r : ℕ} {X : Type} [Fintype X] [DecidableEq X]
  {V : Fin k → Matrix X X ℚ}

namespace TinySearch

abbrev Board (k N T M : ℕ) := Fin T → Raw k N M

def tile (u : Board k N T M) : Tile k := ⟨N,T,fun j => decode (u j)⟩

def accepted (u : Board k N T M) (C p : ℕ) :=
  (∀ j, admissible (u j) p) ∧ (tile u).area^2 ≤ C^2*N ∧ (tile u).Regular

def shape (C r N T : ℕ) :=
  1 ≤ N ∧ N ≤ 2^(C*r*r) ∧ T ≤ 2^(C*(r.log2+1)^2)

def Found (C : ℕ) := ∀ r, 1 ≤ r →
  ∃ N T, shape C r N T ∧ ∃ u : Board (r*r) N T (2^(C*r)), accepted u C (C*r)

theorem slot_mono {s : Slot k N} {p q : ℕ} (h : s.Valid p) (u : p ≤ q) : s.Valid q :=
  ⟨h.mono,h.bound.trans (Nat.pow_le_pow_right (by decide) u),h.sparse,h.den,
    fun j => (h.length j).trans u,h.distinct⟩

theorem result {u : Board (r*r) N T (2^(C*r))} (sh : shape C r N T)
    (h : accepted u C (C*r)) : (tile u).Valid (2*C) := by
  refine ⟨sh.1,sh.2.1.trans ?_,sh.2.2.trans ?_,(tile u).real_le h.2.1,?_,?_⟩
  · exact Nat.pow_le_pow_right (by decide) (by gcongr; omega)
  · exact Nat.pow_le_pow_right (by decide) (by gcongr; omega)
  · exact fun t => slot_mono (slot_valid (h.1 t) le_rfl) (by nlinarith)
  intro X _ _ V sq comm
  exact h.2.2.apply ⟨sq,fun i j => comm i j⟩

def target (k N : ℕ) :=
  (1 : Sq (Fin N)) ⊗ₖ word (shifts k) (List.finRange k)

theorem of_list (s : List (Step (Fin N) (Bits k))) (h : ∀ z ∈ s, z.ValidBounded (shifts k) p)
    (w : (s.map fun z => Real.sqrt z.active.card).sum ≤ C * Real.sqrt N)
    (e : (s.map Step.eval).prod = target k N) :
    ∃ u : Board k N s.length (2^p), accepted u C p := by
  choose u a d using fun i => encode (s.get i) (h _ (s.get_mem i))
  have q : List.ofFn (fun j => (decode (u j)).step (shifts k)) = s :=
    (congrArg List.ofFn (funext d)).trans (List.ofFn_get s)
  refine ⟨u,a,?_,?_,?_⟩
  · apply (tile u).area_le
    rw [← q,List.map_ofFn,List.sum_ofFn] at w
    exact w
  · intro j
    change ((decode (u j)).step (shifts k)).R * ((decode (u j)).step (shifts k)).R = 1
    exact (congrArg (fun t : Step (Fin N) (Bits k) => t.R*t.R=1) (d j)).mpr
      (h _ (s.get_mem j)).2.2.1
  rw [← q,List.map_ofFn] at e
  exact e

theorem found (u : ShortBounded) : ∃ C, 1 ≤ C ∧ Found C := by
  obtain ⟨C,pos,h⟩ := u
  refine ⟨C,pos,?_⟩
  intro r hr
  let V := shifts (r*r)
  let X := Bits (r*r)
  obtain ⟨I,fi,di,s,a,b,l,w,d,e⟩ :=
    h r hr X V (regular _).sq (fun i j => ((regular _).together i j).eq)
  have c : Cost V (C*r) ((1 : Sq I) ⊗ₖ word V (List.finRange (r*r)))
      (2^(C*(r.log2+1)^2)) (C*Real.sqrt (Fintype.card I)) := ⟨s,l,w,d,e⟩
  obtain ⟨t,l',w',d',e'⟩ := c.renumber (Fintype.equivFin I)
  exact ⟨Fintype.card I,t.length,⟨a,b,l'⟩,of_list t d' w' e'⟩
end TinySearch
end
end Sharp.Uniform

/-! # Integers representing the rational intermediate values
A scaled matrix entry is a difference of two natural numbers with a
common bound on their sum. This gives a finite certificate alphabet. -/
namespace Sharp.Uniform
open Finset

open Sharp.Schedule
open Sharp.Schedule.Regular
open scoped Matrix Kronecker
noncomputable section
variable {p : ℕ}

namespace TinySearch

def Sized (d b : ℕ) (x : ℚ) := ∃ p q : ℕ, p+q ≤ b ∧ (d:ℚ)*x = (p:ℚ)-q

namespace Sized
variable {d e b c : ℕ} {x y : ℚ}

theorem den (h : Sized d b x) : Den d x := by
  obtain ⟨p,q,_,u⟩ := h
  exact ⟨p,q,u⟩

theorem zero (d b : ℕ) : Sized d b 0 := ⟨0,0,by simp,by simp⟩

theorem one (d : ℕ) : Sized d d 1 := ⟨d,0,by simp,by simp⟩

theorem mono (h : Sized d b x) (le : b ≤ c) : Sized d c x := by
  obtain ⟨p,q,u,v⟩ := h
  exact ⟨p,q,u.trans le,v⟩

theorem add (h : Sized d b x) (g : Sized d c y) : Sized d (b+c) (x+y) := by
  obtain ⟨p,q,u,v⟩ := h
  obtain ⟨m,n,a,z⟩ := g
  refine ⟨p+m,q+n,by omega,?_⟩
  rw [mul_add,v,z]
  push_cast
  ring

theorem mul (h : Sized d b x) (g : Sized e c y) : Sized (d*e) (b*c) (x*y) := by
  obtain ⟨p,q,u,v⟩ := h
  obtain ⟨m,n,a,z⟩ := g
  refine ⟨p*m+q*n,p*n+q*m,?_,?_⟩
  · rw [show p*m+q*n+(p*n+q*m)=(p+q)*(m+n) by ring]
    exact Nat.mul_le_mul u a
  rw [Nat.cast_mul,mul_mul_mul_comm,v,z]
  push_cast
  ring

theorem sum {I : Type} (s : Finset I) {f : I → ℚ} (h : ∀ i ∈ s, Sized d b (f i)) :
    Sized d (s.card*b) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero]
  | @insert i s no ih =>
    rw [sum_insert no,card_insert_of_notMem no,add_mul,one_mul,add_comm _ b]
    exact (h i (mem_insert_self ..)).add (ih fun _ g => h _ (mem_insert_of_mem g))

theorem digit (a : Fin 9) : Sized 2 12 (rational a) :=
  ⟨a.val,4,by omega,by unfold rational; push_cast; ring⟩

theorem id {I : Type} [DecidableEq I] (i j : I) (d : ℕ) : Sized d d ((1 : Sq I) i j) := by
  rw [Matrix.one_apply]
  split
  · exact one _
  exact zero _ _
end Sized

def Limited {I : Type} (d b : ℕ) (A : Sq I) := ∀ i j, Sized d b (A i j)

namespace Limited
variable {I : Type} [Fintype I] {d e b c : ℕ} {A B : Sq I}

omit [Fintype I] in
theorem mono (h : Limited d b A) (le : b ≤ c) : Limited d c A :=
  fun i j => (h i j).mono le
omit [Fintype I] in
theorem one [DecidableEq I] (d : ℕ) : Limited d d (1 : Sq I) := fun i j => Sized.id i j d

theorem mul (h : Limited d b A) (g : Limited e c B) :
    Limited (d*e) (Fintype.card I*(b*c)) (A*B) := by
  intro i j
  rw [Matrix.mul_apply,← card_univ]
  exact Sized.sum univ (fun l _ => (h i l).mul (g l j))
omit [Fintype I] in
theorem kron {J : Type} {B : Sq J} (h : Limited d b A) (g : Limited e c B) :
    Limited (d*e) (b*c) (A ⊗ₖ B) := fun i j => (h i.1 j.1).mul (g i.2 j.2)
end Limited
end TinySearch
end
end Sharp.Uniform

/-! # Bounds for the translated stage and its matrix entries -/
namespace Sharp.Uniform
open Finset
open Sharp.Clock (word)
open Sharp.Schedule
open Sharp.Schedule.Regular
open scoped Matrix Kronecker
noncomputable section
variable {k N M : ℕ}

namespace TinySearch

abbrev Point (k N : ℕ) := Fin N × Bits k
def dims (k N : ℕ) := N*2^k

theorem card_point (k N : ℕ) : Fintype.card (Point k N) = dims k N := by
  simp [Point,Bits,dims]

def shiftMat (a : Bits k) := word (shifts k) (listing a)
def part (a : Term k N) := parse a.1 ⊗ₖ shiftMat a.2
def whole (a : Raw k N M) := ∑ j, part (a.2.2 j)
def inside (a : Raw k N M) := ((decode a).step (shifts k)).inside
def step (a : Raw k N M) := ((decode a).step (shifts k)).eval

def unwrap (S : Finset (Fin N)) (k : ℕ) (x : S × Bits k) : Point k N := (x.1.val,x.2)

theorem cut_value (a : Raw k N M) :
    ((decode a).step (shifts k)).R = (whole a).submatrix (unwrap a.1 k) (unwrap a.1 k) := by
  change (∑ j, entry a.1 (a.2.2 j)) = _
  ext x y
  simp only [whole,Matrix.submatrix_apply,Matrix.sum_apply]
  rfl

theorem inside_value (a : Raw k N M) (x y : Point k N) :
    inside a x y = if x.1 ∈ a.1 ∧ y.1 ∈ a.1 then whole a x y else (1 : Sq (Point k N)) x y := by
  rcases x with ⟨i,u⟩
  rcases y with ⟨j,v⟩
  by_cases hi : i ∈ a.1
  · by_cases hj : j ∈ a.1
    · have e := congrArg (fun B : Sq (a.1 × Bits k) => B (⟨i,hi⟩,u) (⟨j,hj⟩,v)) (cut_value a)
      simpa [inside,Step.inside,decode,Slot.step,hi,hj,unwrap] using e
    have ne : i ≠ j := by rintro rfl; contradiction
    simp [inside,Step.inside,decode,Slot.step,hi,hj,ne]
  simp [inside,Step.inside,decode,Slot.step,hi,Matrix.one_apply]

theorem grid_limit (a : Grid N) : Limited 2 12 (parse a) := fun _ _ => Sized.digit _

theorem shift_limit (a : Bits k) : Limited 1 1 (shiftMat a) := by
  intro x y
  rw [shiftMat,shift_word]
  split
  · exact Sized.one _
  exact Sized.zero _ _

theorem part_limit (a : Term k N) : Limited 2 12 (part a) :=
  (grid_limit a.1).kron (shift_limit a.2)

theorem whole_limit (a : Raw k N M) : Limited 2 (M*12) (whole a) := by
  intro x y
  rw [whole,Matrix.sum_apply]
  have e := Sized.sum univ (fun j _ => part_limit (a.2.2 j) x y)
  simpa only [card_univ,Fintype.card_fin] using e

theorem cut_limit (a : Raw k N M) :
    Limited 2 (M*12) ((decode a).step (shifts k)).R := by
  intro x y
  rw [cut_value]
  exact whole_limit a _ _

theorem inside_limit (a : Raw k N M) : Limited 2 (2+M*12) (inside a) := by
  intro x y
  rw [inside_value]
  split
  · exact (whole_limit a _ _).mono (Nat.le_add_left ..)
  exact (Sized.id _ _ _).mono (Nat.le_add_right ..)

theorem mono_limit (a : Raw k N M) :
    Limited 2 12 (parse a.2.1 ⊗ₖ (1 : Sq (Bits k))) :=
  (grid_limit _).kron (Limited.one 1)

def stepBound (k N M : ℕ) := dims k N*(12*(2+M*12))
def base (k N M : ℕ) := 1+dims k N*stepBound k N M

theorem step_limit (a : Raw k N M) : Limited 4 (stepBound k N M) (step a) := by
  have g := (mono_limit a).mul (inside_limit a)
  rw [card_point] at g
  exact g
end TinySearch
end
end Sharp.Uniform

/-! # Finite certificates for long products
Store each prefix of the translated schedule with a known denominator.
Testing a certificate only multiplies two matrices at a time. -/
namespace Sharp.Uniform
open Finset

open Sharp.Schedule
open Sharp.Schedule.Regular
open scoped Matrix Kronecker
noncomputable section
variable {k N T M : ℕ}

namespace TinySearch

def radix (k N T M : ℕ) := base k N M ^ T + 1

abbrev Trace (k N T M : ℕ) := Fin (T+1) → (Point k N × Point k N) →
  Fin (radix k N T M) × Fin (radix k N T M)

def run (a : Board k N T M) (t : ℕ) :=
  ((List.ofFn fun i => step (a i)).take t).prod

theorem run_zero (a : Board k N T M) : run a 0 = 1 := by simp [run]

theorem run_step (a : Board k N T M) (t : Fin T) :
    run a (t.val+1) = run a t.val * step (a t) := by
  unfold run
  rw [List.prod_take_succ _ _ (by simp),List.getElem_ofFn]

theorem run_total (a : Board k N T M) :
    run a T = (List.ofFn fun i => step (a i)).prod := by
  rw [run,List.take_of_length_le (by simp)]

theorem run_limit (a : Board k N T M) (t : ℕ) (u : t ≤ T) :
    Limited (4^t) (base k N M^t) (run a t) := by
  induction t with
  | zero => rw [run_zero,pow_zero,pow_zero]; exact Limited.one _
  | succ t ih =>
    let i : Fin T := ⟨t,u⟩
    rw [run_step a i,pow_succ,pow_succ (base k N M)]
    have e := (ih (Nat.le_of_succ_le u)).mul (step_limit (a i))
    rw [card_point] at e
    exact e.mono (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (Nat.le_add_left ..))

def value (z : Trace k N T M) (t : Fin (T+1)) : Sq (Point k N) :=
  Matrix.of fun x y => (((z t (x,y)).1.val:ℚ) - (z t (x,y)).2.val) / (4^t.val)

theorem value_den (z : Trace k N T M) (t : Fin (T+1)) (x y : Point k N) :
    Den (4^t.val) (value z t x y) := by
  refine ⟨(z t (x,y)).1.val,(z t (x,y)).2.val,?_⟩
  rw [value,Matrix.of_apply]
  push_cast
  field_simp

theorem traces (a : Board k N T M) :
    ∃ z : Trace k N T M, ∀ t, value z t = run a t.val := by
  have h (t : Fin (T+1)) (v : Point k N × Point k N) :
      ∃ d : Fin (radix k N T M) × Fin (radix k N T M),
        ((d.1.val:ℚ)-d.2.val)/(4^t.val) = run a t.val v.1 v.2 := by
    obtain ⟨x,y,u,w⟩ := run_limit a t.val (Nat.le_of_lt_succ t.isLt) v.1 v.2
    have le : x+y < radix k N T M := Nat.lt_succ_of_le
      (u.trans (Nat.pow_le_pow_right (by unfold base; omega) (Nat.le_of_lt_succ t.isLt)))
    refine ⟨(⟨x,by omega⟩,⟨y,by omega⟩),?_⟩
    push_cast at w
    exact (div_eq_iff (by positivity : (4:ℚ)^t.val ≠ 0)).mpr (w.symm.trans (mul_comm ..))
  choose z d using h
  exact ⟨z,fun t => by ext x y; exact d t (x,y)⟩

def verifies (a : Board k N T M) (z : Trace k N T M) :=
  value z 0 = 1 ∧
  (∀ t : Fin T, value z t.succ = value z t.castSucc * step (a t)) ∧
  value z (Fin.last T) = target k N

theorem verified (a : Board k N T M) :
    (∃ z, verifies a z) ↔ (List.ofFn fun i => step (a i)).prod = target k N := by
  constructor
  · rintro ⟨z,s,h,e⟩
    have w (t : Fin (T+1)) : value z t = run a t.val := by
      induction t using Fin.induction with
      | zero => rw [s,Fin.val_zero,run_zero]
      | succ t ih => rw [h,ih,Fin.val_castSucc,Fin.val_succ,run_step]
    rw [w,Fin.val_last,run_total] at e
    exact e
  intro e
  obtain ⟨z,u⟩ := traces a
  exact ⟨z,by rw [u,Fin.val_zero,run_zero],fun t => by
    rw [u,u,Fin.val_succ,Fin.val_castSucc,run_step],by rw [u,Fin.val_last,run_total,e]⟩
end TinySearch
end
end Sharp.Uniform

/-! # Combined size of the search space
If the label count and the word alphabet are at most u, a polynomial
in u bounds the binary length of each candidate and certificate. -/
namespace Sharp.Uniform
open Finset

open Sharp.Schedule
open Sharp.Schedule.Regular
open scoped Matrix Kronecker
noncomputable section
variable {k N T M p : ℕ}

namespace TinySearch
variable {u d e x y : ℕ}

def Low (u d x : ℕ) := x ≤ u^d
def High (u d x : ℕ) := x ≤ 2^(u^d)

theorem Low.mul (a : Low u d x) (b : Low u e y) : Low u (d+e) (x*y) := by
  rw [Low,pow_add]
  exact Nat.mul_le_mul a b

theorem Low.add (a : Low u d x) (b : Low u e y) (h : 2 ≤ u) : Low u (d+e+1) (x+y) := by
  have hz : 0 < u := by omega
  have s := le_trans a (Nat.pow_le_pow_right hz (Nat.le_add_right d e))
  have t := le_trans b (Nat.pow_le_pow_right hz (Nat.le_add_left e d))
  rw [Low,pow_succ]
  exact (show x+y ≤ u^(d+e)*2 from by omega).trans (Nat.mul_le_mul_left _ h)

theorem Low.first (a : x ≤ u) : Low u 1 x := by simpa [Low]

theorem Low.twelve (h : 2 ≤ u) : Low u 4 12 :=
  le_trans (show 12 ≤ 2^4 from by decide) (Nat.pow_le_pow_left h _)

theorem Low.high (a : Low u d x) : High u d x :=
  le_trans a Nat.lt_two_pow_self.le

theorem Low.power (a : Low u d x) : High u d (2^x) :=
  Nat.pow_le_pow_right (by decide) a

theorem High.mul (a : High u d x) (b : High u e y) (h : 2 ≤ u) :
    High u (d+e+1) (x*y) := by
  have g := Low.add (u:=u) (d:=d) (e:=e) le_rfl le_rfl h
  exact (Nat.mul_le_mul a b).trans ((pow_add ..).symm.le.trans g.power)

theorem High.add_one (a : High u d x) (h : 2 ≤ u) : High u (d+1) (x+1) := by
  have c : 1 ≤ 2^(u^d) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e : u^d+1 ≤ u^(d+1) := by
    have p : 1 ≤ u^d := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [pow_succ]
    nlinarith
  exact (Nat.add_le_add a c).trans (by
    rw [← mul_two,← pow_succ]; exact Nat.pow_le_pow_right (by decide) e)

theorem High.pow (a : High u d x) (b : Low u e y) : High u (d+e) (x^y) := by
  have g := Nat.pow_le_pow_left a y
  rw [← pow_mul] at g
  exact g.trans (Low.power (Low.mul (d:=d) le_rfl b))

theorem High.finish (a : High u d x) (h : 2 ≤ u) (le : d ≤ 100) : x ≤ 2^(u^100) :=
  le_trans a (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega : 0<u) le))

structure RangeOK (u k N T M : ℕ) : Prop where
  two : 2 ≤ u
  letters : k ≤ u
  N : N ≤ u
  T : T ≤ u
  M : M ≤ u
  bit : 2^k ≤ u

namespace RangeOK
variable (h : RangeOK u k N T M)

include h

theorem dim : Low u 2 (dims k N) := (Low.first h.N).mul (Low.first h.bit)

theorem grid : High u 6 (9^(N*N)) := by
  have nine : Low u 4 9 := le_trans (by decide : 9 ≤ 12) (Low.twelve h.two)
  exact nine.high.pow ((Low.first h.N).mul (Low.first h.N))

theorem terms : High u 9 ((9^(N*N)*2^k)^M) :=
  (h.grid.mul (Low.first h.bit).high h.two).pow (Low.first h.M)

theorem boards : High u 19 ((2^N*(9^(N*N)*(9^(N*N)*2^k)^M))^T) :=
  ((Low.first h.N).power.mul (h.grid.mul h.terms h.two) h.two).pow (Low.first h.T)

theorem budget : Low u 13 (stepBound k N M) := by
  have e := (Low.first h.two).add ((Low.first h.M).mul (Low.twelve h.two)) h.two
  exact h.dim.mul ((Low.twelve h.two).mul e)

theorem base_size : Low u 16 (base k N M) :=
  (show Low u 0 1 from by simp [Low]).add (h.dim.mul h.budget) h.two

theorem traces : High u 18 (radix k N T M) :=
  (h.base_size.high.pow (Low.first h.T)).add_one h.two

theorem sheet : High u 41 ((radix k N T M * radix k N T M)^(dims k N*dims k N)) :=
  (h.traces.mul h.traces h.two).pow (h.dim.mul h.dim)

theorem tables : High u 44 (((radix k N T M * radix k N T M)^(dims k N*dims k N))^(T+1)) :=
  h.sheet.pow ((Low.first h.T).add (Low.first (show 1 ≤ u from by have := h.two; omega)) h.two)
end RangeOK
end TinySearch
end
end Sharp.Uniform
