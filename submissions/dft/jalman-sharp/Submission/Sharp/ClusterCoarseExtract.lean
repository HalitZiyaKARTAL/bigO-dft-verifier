import Submission.Sharp.LiftCycle
import Submission.Sharp.ClusterCharge
import Submission.Sharp.DigitPack
import Submission.Sharp.StarCount

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

/-! # Private operators controlled by a board word -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster
open scoped Kronecker
variable {R : ℕ}

namespace Private
open Function Lift
variable {W : Type} [Fintype W] [DecidableEq W] {p : ℕ} {i j : Fin R}

abbrev Slice (W : Type) (p : ℕ) := W → Matrix (Pair p) (Pair p) ℚ

def place (i : Fin R) (M : Slice W p) :
    Matrix (W × Registers R p) (W × Registers R p) ℚ :=
  Matrix.of fun x y => if x.1=y.1 then Sites.put i (M x.1) x.2 y.2 else 0

theorem place_mul (i : Fin R) (M N : Slice W p) :
    place i M * place i N = place i (fun w => M w * N w) := by
  ext ⟨u,x⟩ ⟨v,y⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [place,Matrix.of_apply,ite_mul,zero_mul,mul_ite,mul_zero]
  by_cases e : u=v
  · subst v
    rw [sum_eq_single_of_mem u (mem_univ _)]
    · simp only [ite_true,← Sites.put_mul,Matrix.mul_apply]
    · intro w _ ne
      simp [ne]
  · rw [ite_eq_right e]
    refine sum_eq_zero fun w _ => ?_
    by_cases h : w=v
    · simp [h,e]
    · simp [h]

theorem place_comm (ne : i≠j) (M N : Slice W p) :
    Commute (place i M) (place j N) := by
  show place i M * place j N = _
  ext ⟨u,x⟩ ⟨v,y⟩
  rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  by_cases uw : u=w
  · subst w
    by_cases uv : u=v
    · subst v
      simpa only [place,Matrix.of_apply,ite_true,Matrix.mul_apply] using
        congrArg (fun A => A x y) (Sites.put_comm ne (M u) (N u))
    · simp [place,uv]
  · simp [place,uw]

theorem put_eq (i : Fin R) (M : Matrix (Pair p) (Pair p) ℚ) :
    Sites.put i M = onRegister i M := by
  ext x y
  have e : update x i (y i) = y ↔ ∀ j, j ≠ i → x j = y j := by
    constructor
    · intro h j ne
      simpa [ne] using congrFun h j
    · intro h
      funext j
      by_cases q : j=i <;> simp [q,h]
  simp only [Sites.put_apply,onRegister,Matrix.of_apply,e]
omit [Fintype W] in
theorem place_const (i : Fin R) (M : Matrix (Pair p) (Pair p) ℚ) :
    place i (fun _ : W => M) = (1 : Matrix W W ℚ) ⊗ₖ onRegister i M := by
  ext x y
  simp [place,put_eq,Matrix.one_apply,ite_mul]
omit [Fintype W] in
theorem place_diagonal (i : Fin R) (v : W → Pair p → ℚ) :
    place i (fun w => Matrix.diagonal (v w)) =
      Matrix.diagonal (fun x : W × Registers R p => v x.1 (x.2 i)) := by
  ext ⟨u,x⟩ ⟨w,y⟩
  by_cases e : u=w
  · subst w
    by_cases g : x i = y i
    · simp [place,Sites.put_apply,← g,Matrix.diagonal_apply]
    · have h : x≠y := fun e => g (congrFun e i)
      simp [place,Sites.put_apply,g,h]
  · simp [place,e]
omit [Fintype W] in
theorem place_sum {I : Type} [Fintype I] (i : Fin R)
    (M : I → Matrix (Pair p) (Pair p) ℚ) (a : I → W → ℚ) :
    place i (fun w => ∑ j, a j w • M j) =
      ∑ j, Matrix.diagonal (a j) ⊗ₖ onRegister i (M j) := by
  ext ⟨u,x⟩ ⟨v,y⟩
  by_cases uv : u=v
  · subst v
    by_cases h : ∀ j, j ≠ i → x j = y j <;>
      simp [place,put_eq,onRegister,Matrix.sum_apply,h]
  · simp [place,Matrix.sum_apply,uv]

theorem shift (i : Fin R) (δ : Pair p) :
    onRegister i (perm (Equiv.addRight δ)) =
      perm (Equiv.addRight (fun j : Fin R => if j=i then δ else 0)) := by
  ext x y
  have e : x = y+(fun j => if j=i then δ else 0) ↔
      (∀ j, j ≠ i → x j = y j) ∧ x i = y i + δ := by
    constructor
    · rintro rfl
      constructor
      · intro j ne; simp [ne]
      · simp
    · intro h
      funext j
      by_cases q : j=i
      · simp [q,h.2]
      · simp [q,h.1 j q]
  simp only [onRegister,Matrix.of_apply,perm_apply,Equiv.coe_addRight,e]
  split_ifs <;> simp_all
end Private
end Cluster
end
end Sharp

/-!
# A rank decomposition on the parity-restricted five-letter cube

We allow all five frequency pairs. Two positions have a common pair,
so a constant translation of the frequencies leaves at most three
positions to record.
-/
namespace Sharp
open Finset
noncomputable section
namespace Cluster

namespace Coarse
open Walsh Lift Sites
variable {q p a h t : ℕ}

abbrev Word (q : ℕ) := Fin 5 → Fin q

def diff (i l : Word q) : Cube 5 :=
  fun t => if i t = l t then 0 else 1

def EvenDiff (i l : Word q) := (∑ t, diff i l t) = 0

instance (i l : Word q) : Decidable (EvenDiff i l) := by unfold EvenDiff; infer_instance

theorem diff_zero (i l : Word q) : diff i l = 0 ↔ i=l := by
  constructor
  · intro e
    funext t
    by_contra ne
    have z := congrFun e t
    simp [diff,ne] at z
  · rintro rfl
    funext t
    simp [diff]

theorem even_self (i : Word q) : EvenDiff i i := by
  rw [EvenDiff,(diff_zero i i).mpr rfl]
  simp

theorem parity_prod (s : Finset (Fin 5)) (x : Cube 5) :
    (∏ t ∈ s, signBit (x t)) = signBit (∑ t ∈ s, x t) := by
  induction s using Finset.induction_on with
  | empty => simp [signBit]
  | @insert i s hi ih => rw [prod_insert hi,sum_insert hi,signBit_add,ih]

theorem invariant {x : Cube 5} (e : ∑ t, x t = 0) (u : Cube 5) (b : ZMod 2) :
    H (Fin 5) (fun t => u t + b) x = H (Fin 5) u x := by
  change H (Fin 5) (u + fun _ => b) x = _
  rw [Walsh.add]
  have h : H (Fin 5) (fun _ => b) x = 1 := by
    rcases cases_bit b with rfl|rfl
    · exact zero_left x
    · have eq (a : ZMod 2) : pair 1 a = signBit a := by simp [pair,signBit]
      rw [H_apply]
      simp only [eq,parity_prod,e]
      simp [signBit]
  rw [h,mul_one]

abbrev Tone := ZMod 2 × ZMod 2

def tones (v : Pair 5) (i : Fin 5) : Tone := (v.1 i,v.2 i)

theorem repeated (v : Pair 5) :
    ∃ u : Tone, 2 ≤ (univ.filter fun i => tones v i = u).card := by
  have notInjective : ¬Function.Injective (tones v) := by
    intro h
    have le := Fintype.card_le_of_injective _ h
    norm_num [Tone,ZMod.card] at le
  unfold Function.Injective at notInjective
  push Not at notInjective
  obtain ⟨i,j,h,ne⟩ := notInjective
  refine ⟨tones v j,?_⟩
  have sub : ({i,j} : Finset (Fin 5)) ⊆ univ.filter (fun a => tones v a = tones v j) := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> simp_all
  simpa [ne] using card_le_card sub

def common (v : Pair 5) := (repeated v).choose

def live (v : Pair 5) := univ.filter (fun i => tones v i ≠ common v)

theorem three (v : Pair 5) : (live v).card ≤ 3 := by
  have p := (repeated v).choose_spec
  have eq := card_filter_add_card_filter_not (s:=univ)
    (fun i => tones v i = common v)
  rw [card_univ,Fintype.card_fin] at eq
  change (univ.filter fun i => ¬tones v i=common v).card ≤ 3
  unfold common at *
  omega

abbrev Leaf (q : ℕ) := Σ v : Pair 5, live v → Fin q

theorem leaf_count (q : ℕ) [NeZero q] : Fintype.card (Leaf q) ≤ 1024*q^3 := by
  rw [Fintype.card_sigma]
  have e : Fintype.card (Pair 5) = 1024 := by rw [Fintype.card_prod,Binary.card]; decide
  calc
    _ ≤ ∑ _v : Pair 5, q^3 := by
      refine sum_le_sum fun v _ => ?_
      rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]
      exact Nat.pow_le_pow_right (NeZero.pos _) (three _)
    _ = 1024*q^3 := by rw [sum_const,smul_eq_mul,card_univ,e]
end Coarse
end Cluster
end
end Sharp

/-! # The parity-restricted equality tensor -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster

namespace Coarse
open Walsh Lift Sites
variable {q p a h t : ℕ}

def restrict (v : Pair 5) (l : Word q) : live v → Fin q := fun t => l t.1

def leafWeight (π : Tone → ZMod 2) (p : Leaf q) (i : Word q) : ℚ :=
  ∏ t : Fin 5, if h : t ∈ live p.1 then
    pair (π (tones p.1 t) + π (common p.1))
        (if i t = p.2 ⟨t,h⟩ then 0 else 1)
    else 1

def first (p : Leaf q) := leafWeight Prod.fst p
def second (p : Leaf q) := leafWeight Prod.snd p

def indicator (p : Leaf q) (l : Word q) : ℚ :=
  if restrict p.1 l = p.2 then 1 else 0

def accepts (p : Leaf q) (t : Fin 5) (x : Fin q) : Prop :=
  ∀ h : t ∈ live p.1, x = p.2 ⟨t,h⟩

theorem indicator_iff (p : Leaf q) (l : Word q) :
    restrict p.1 l = p.2 ↔ ∀ t, accepts p t (l t) :=
  ⟨fun h t e => congrFun h ⟨t,e⟩,fun h => funext fun t => h t t.2⟩

theorem evaluate (π : Tone → ZMod 2) (v : Pair 5) {i l : Word q} (e : EvenDiff i l) :
    leafWeight π ⟨v,restrict v l⟩ i =
      H (Fin 5) (fun t => π (tones v t)) (diff i l) := by
  rw [← invariant e _ (π (common v)),H_apply,leafWeight]
  refine prod_congr rfl fun t _ => ?_
  by_cases h : t ∈ live v
  · rw [dite_eq_left h]
    rfl
  · have z : tones v t = common v := by simpa [live] using h
    rw [dite_eq_right h,z,CharTwo.add_self_eq_zero]
    simp [pair]

theorem project_leaf {i j l : Word q} (e : EvenDiff i l) (f : EvenDiff j l)
    (v : Pair 5) :
    (∑ a : live v → Fin q, first ⟨v,a⟩ i * second ⟨v,a⟩ j * indicator ⟨v,a⟩ l) =
      H (Fin 5) v.1 (diff i l) * H (Fin 5) v.2 (diff j l) := by
  rw [sum_eq_single_of_mem (restrict v l) (mem_univ _)]
  · rw [first,second,evaluate Prod.fst v e,evaluate Prod.snd v f,indicator,ite_eq_left rfl,mul_one]
    rfl
  · intro a _ ne
    simp [indicator,Ne.symm ne]

theorem sum_char (x : Cube 5) :
    (∑ a, H (Fin 5) a x) = if x=0 then 32 else 0 := by
  have h := orthogonal x 0
  simp only [zero_right,mul_one,Fintype.card_fin] at h
  rw [← show (2:ℚ)^5 = 32 by norm_num,← h]
  exact sum_congr rfl fun i _ => Walsh.symm i x

theorem decomposition {i j l : Word q} (e : EvenDiff i l) (f : EvenDiff j l) :
    (∑ p : Leaf q, first p i * second p j * indicator p l) =
      if i=l ∧ j=l then 1024 else 0 := by
  rw [Fintype.sum_sigma]
  simp_rw [project_leaf e f]
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum,← sum_mul,sum_char,diff_zero]
  by_cases h : i=l <;> by_cases g : j=l <;> norm_num [h,g]
end Coarse
end Cluster
end
end Sharp

/-! # Identities for commutators of linear maps -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster

variable {X T : Type}

namespace Coarse
open Walsh Lift Sites
variable {h : ℕ}

abbrev Op (X : Type) := Matrix X X ℚ
variable [Fintype X] {I : Type} [Fintype I]

theorem bracket_sum (A : I → Op X) (B : Op X) :
    bracket (∑ i, A i) B = ∑ i, bracket (A i) B := by
  rw [bracket,sum_mul,mul_sum,← sum_sub_distrib]
  rfl

theorem sum_bracket (A : Op X) (B : I → Op X) :
    bracket A (∑ i, B i) = ∑ i, bracket A (B i) := by
  rw [bracket,mul_sum,sum_mul,← sum_sub_distrib]
  rfl

theorem scale_bracket (c : ℚ) (A B : Op X) :
    bracket (c • A) B = c • bracket A B := by
  rw [bracket,Matrix.smul_mul,Matrix.mul_smul,bracket,smul_sub]

theorem bracket_scale (c : ℚ) (A B : Op X) :
    bracket A (c • B) = c • bracket A B := by
  rw [bracket,Matrix.smul_mul,Matrix.mul_smul,bracket,smul_sub]

theorem bracket_zero {A B : Op X} (h : Commute A B) : bracket A B = 0 :=
  sub_eq_zero.mpr h.eq

theorem exchange {A B : Op X} (h : Commute A B) (T : Op X) :
    bracket A (bracket B T) = bracket B (bracket A T) := by
  simp only [bracket,mul_sub,sub_mul]
  rw [← mul_assoc A B T,h.eq,mul_assoc B A,mul_assoc A T,mul_assoc B T,
    mul_assoc T A,h.eq,mul_assoc T B]
  abel
variable [DecidableEq X]

theorem twice {A : Op X} (h : A*A=1) (B : Op X) :
    bracket A (bracket A B) = (2:ℚ) • (B-A*B*A) := by
  simp only [bracket,mul_sub,sub_mul]
  rw [← mul_assoc A A B,h,one_mul,mul_assoc B A A,h,mul_one,← mul_assoc,
    two_smul]
  abel
omit [DecidableEq X] in
theorem bracket_filter (A B : I → Op X) (h : ∀ i j, i≠j → Commute (A i) (B j)) :
    bracket (∑ i, A i) (∑ i, B i) = ∑ i, bracket (A i) (B i) := by
  rw [bracket_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_bracket,sum_eq_single_of_mem i (mem_univ _)]
  exact fun j _ ne => bracket_zero (h i j (Ne.symm ne))
end Coarse
end Cluster
end
end Sharp

/-! # Commutators selected by a shared control -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster
open scoped Kronecker
variable {X : Type}

namespace Coarse
open Walsh Lift Sites
variable {a h t : ℕ}
variable {I J W U : Type} [Fintype I] [Fintype J] [Fintype W] [DecidableEq W] [Fintype X]

structure Switch (I J W : Type) where
  weight : I → J → W → ℚ
  square : ∀ i j w, weight i j w * weight i j w = weight i j w
  orthogonal : ∀ i j k, j≠k → ∀ w, weight i j w * weight i k w = 0

namespace Switch
variable (S : Switch I J W)

def lamp (i : I) (j : J) := Matrix.diagonal (S.weight i j)

def attach (M : I → J → Op X) := ∑ i, ∑ j, S.lamp i j ⊗ₖ M i j

def along (f : U → I) : Switch U J W where
  weight i := S.weight (f i)
  square i := S.square (f i)
  orthogonal i := S.orthogonal (f i)
omit [Fintype I] [Fintype J] in
theorem lamp_square (i : I) (j : J) : S.lamp i j * S.lamp i j = S.lamp i j := by
  rw [lamp,Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext (S.square i j))
omit [Fintype I] [Fintype J] in
theorem lamp_orthogonal (i : I) (j k : J) (ne : j≠k) :
    S.lamp i j * S.lamp i k = 0 := by
  rw [lamp,lamp,Matrix.diagonal_mul_diagonal,funext (S.orthogonal i j k ne),Matrix.diagonal_zero]
omit [Fintype I] [Fintype J] in
theorem lamp_comm (i k : I) (j l : J) : Commute (S.lamp i j) (S.lamp k l) := by
  show _*_=_*_
  simp only [lamp,Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun _ => mul_comm _ _)
omit [Fintype I] [Fintype J] in
theorem comm {M N : I → J → Op X} (h : ∀ i k, i≠k → ∀ j l, Commute (M i j) (N k l))
    (u v : I × J) (ne : u≠v) :
    Commute (S.lamp u.1 u.2 ⊗ₖ M u.1 u.2) (S.lamp v.1 v.2 ⊗ₖ N v.1 v.2) := by
  rcases u with ⟨i,j⟩
  rcases v with ⟨k,l⟩
  show _*_=_*_
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  dsimp only
  by_cases ik : i=k
  · subst k
    have jl : j≠l := fun e => ne (Prod.ext rfl e)
    rw [S.lamp_orthogonal i j l jl,S.lamp_orthogonal i l j (Ne.symm jl)]
    ext
    simp
  · rw [(S.lamp_comm ..).eq,(h i k ik j l).eq]

theorem bracket_eq {M N : I → J → Op X} (h : ∀ i k, i≠k → ∀ j l, Commute (M i j) (N k l)) :
    bracket (S.attach M) (S.attach N) = S.attach (fun i j => bracket (M i j) (N i j)) := by
  let F (B : I → J → Op X) (u : I × J) := S.lamp u.1 u.2 ⊗ₖ B u.1 u.2
  have e (B : I → J → Op X) : S.attach B = ∑ u, F B u := by rw [Fintype.sum_prod_type]; rfl
  rw [e,e,bracket_filter _ _ (S.comm h),e]
  refine sum_congr rfl fun u _ => ?_
  simp only [F,bracket,← Matrix.mul_kronecker_mul,S.lamp_square]
  ext
  simp [mul_sub]
omit [Fintype X] [Fintype W] in
theorem attach_sub (M N : I → J → Op X) :
    S.attach (fun i j => M i j-N i j) = S.attach M - S.attach N := by
  ext x y
  simp [attach,Matrix.sum_apply,mul_sub,sum_sub_distrib]
omit [Fintype X] [Fintype W] in
theorem attach_smul (c : ℚ) (M : I → J → Op X) :
    S.attach (fun i j => c • M i j) = c • S.attach M := by
  simp only [attach,Matrix.kronecker_smul,Finset.smul_sum]
omit [Fintype X] [Fintype W] in
theorem along_sum [Fintype U] (M : I → U → J → Op X) :
    (S.along (Prod.fst : I × U → I)).attach (fun v => M v.1 v.2) =
      S.attach (fun i j => ∑ u, M i u j) := by
  rw [attach,attach,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  ext x y
  simp [Matrix.sum_apply,mul_sum,lamp,along]
end Switch
end Coarse
end Cluster
end
end Sharp

/-! # Passing a single active site through all leaf labels -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster

variable {d : ℕ}

namespace Coarse
open Walsh Lift Sites
variable {r p h : ℕ}
open Stars
variable {k : ℕ}

abbrev Panel (k d : ℕ) := Fin k → Symbol k d Unit

def sample (p : Fin k) : Stars.Matching k (1 : Op Unit) where
  perm _ := Equiv.refl _
  weight i _ := if i=p then 1 else 0
  eqn x y := by cases x; cases y; simp
  entries i x := by by_cases h : i=p <;> simp [h]

namespace Star
variable (L : Stars.Alphabet k d)

def switcher : Switch (Fin k) (Fin k) (Panel k d) where
  weight i p w := if (w i).1 = L.leaf p then 1 else 0
  square i p w := by split <;> simp
  orthogonal i p r ne w := by
    by_cases h : (w i).1 = L.leaf p
    · simp [h,ne]
    · simp [h]

theorem toll_select (x : Symbol k d Unit) (p : Fin k) :
    L.toll (sample p) x = if x.1 = L.leaf p then 1 else 0 := by
  rcases x with ⟨s,e,z⟩
  by_cases h : ∃ j, L.leaf j=s
  · obtain ⟨j,rfl⟩ := h
    simp [sample]
  · rw [Stars.Alphabet.toll,Stars.Alphabet.atLeaf,Function.extend_apply']
    · simp [show s≠L.leaf p from fun e => h ⟨p,e.symm⟩]
    · exact h

theorem lamp_put (i p : Fin k) :
    (switcher L).lamp i p = put i (Matrix.diagonal (L.toll (sample p))) := by
  ext x y
  by_cases e : x i=y i
  · simp [Switch.lamp,switcher,put_apply,← e,Matrix.diagonal_apply,toll_select]
  · have g : x≠y := fun h => e (congrFun h i)
    simp [Switch.lamp,put_apply,g,e]

def front (L : Stars.Alphabet k d) := total (Fin k) (L.out Unit)

def rear [NeZero k] (L : Stars.Alphabet k d) := total (Fin k) (L.back (sample 0))

theorem rear_eq [NeZero k] (p : Fin k) : rear L = total (Fin k) (L.back (sample p)) := rfl

theorem put_total {Y : Type} [Fintype Y] [DecidableEq Y] (i : Fin k) (A B : Op Y) :
    bracket (put i A) (total (Fin k) B) = put i (bracket A B) := by
  rw [total,sum_bracket,sum_eq_single_of_mem i (mem_univ _)]
  · rw [bracket,put_mul,put_mul]
    ext x y
    simp [put_apply,bracket]
    split <;> simp
  · exact fun j _ ne => bracket_zero (put_comm (Ne.symm ne) A B)

theorem total_put {Y : Type} [Fintype Y] [DecidableEq Y] (i : Fin k) (A B : Op Y) :
    bracket (total (Fin k) A) (put i B) = put i (bracket A B) := by
  rw [total,bracket_sum,sum_eq_single_of_mem i (mem_univ _)]
  · rw [bracket,put_mul,put_mul]
    ext x y
    simp [put_apply,bracket]
    split <;> simp
  · exact fun j _ ne => bracket_zero (put_comm ne A B)

theorem light [NeZero k] (i p : Fin k) :
    bracket (rear L) (bracket ((switcher L).lamp i p) (front L)) =
      put i (L.arrow (1 : Op Unit)) := by
  rw [rear_eq L p,front,lamp_put,put_total,total_put,L.double]
end Star
end Coarse
end Cluster
end
end Sharp

/-! # The two star commutators route all residues to one terminal symbol -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster
open scoped Kronecker
variable {X : Type} {d : ℕ}

namespace Coarse
open Walsh Lift Sites

open Stars
variable {k : ℕ} [Fintype X] [DecidableEq X]

namespace Star
variable (L : Stars.Alphabet k d) [NeZero k]

def pass (M : Fin k → Fin k → Op X) :=
  ∑ i, Sites.put i (L.arrow (1:Op Unit)) ⊗ₖ ∑ j, M i j

theorem front_rule {W : Type} [Fintype W] (A B : Op W) (D : Op X) :
    bracket (A ⊗ₖ D) (B ⊗ₖ (1 : Op X)) = (bracket A B) ⊗ₖ D := by
  simp only [bracket,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  ext x y
  simp [sub_mul]

theorem rear_rule {W : Type} [Fintype W] (A B : Op W) (D : Op X) :
    bracket (A ⊗ₖ (1 : Op X)) (B ⊗ₖ D) = (bracket A B) ⊗ₖ D := by
  simp only [bracket,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  ext x y
  simp [sub_mul]

theorem routing (M : Fin k → Fin k → Op X) :
    bracket (rear L ⊗ₖ (1:Op X))
      (bracket ((switcher L).attach M) (front L ⊗ₖ (1:Op X))) = pass L M := by
  simp_rw [Switch.attach,bracket_sum,sum_bracket,front_rule,rear_rule,light]
  rw [pass]
  refine sum_congr rfl fun i _ => ?_
  ext
  simp [Matrix.sum_apply,mul_sum]
end Star
end Coarse
end Cluster
end
end Sharp

/-! # Reading one selected site per active control label -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster
open scoped Kronecker
variable {X T : Type} {d : ℕ}

namespace Coarse
open Walsh Lift Sites
variable {a h : ℕ}
open Stars
variable {k : ℕ} [Fintype X] [DecidableEq X]

namespace Star
variable (L : Stars.Alphabet k d) [NeZero k]
set_option synthInstance.maxSize 1024
variable {Y : Type} [Fintype Y] [DecidableEq Y]

def select (θ : Fin k → X ≃ Y) (z : Cube d) (x : L.Label Unit × X) :
    Panel k d × Y := (L.port z (x.1,()), θ x.1.1 x.2)
omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [NeZero k] in
theorem select_inj (θ : Fin k → X ≃ Y) : Function.Injective (select L θ 0) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ e
  have h := L.port_injective (X:=Unit) (Or.inl rfl) (congrArg Prod.fst e)
  have ab : a=b := congrArg Prod.fst h
  subst b
  exact Prod.ext rfl ((θ a.1).injective (congrArg Prod.snd e))
omit [NeZero k] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem select_matrix (θ : Fin k → X ≃ Y) (M : Fin k → Fin k → Op Y) (A : Op X)
    (h : ∀ i, (∑ j, M i j).submatrix (θ i) (θ i) = A) :
    (pass L M).submatrix (select L θ L.star) (select L θ 0) =
      (1: Op (L.Label Unit)) ⊗ₖ A := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [pass,Matrix.submatrix_apply,select,Matrix.sum_apply,Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  rw [sum_eq_single_of_mem b.1 (mem_univ _)]
  · by_cases e : a=b
    · subst b
      have val := congrArg (fun T : Op X => T x y) (h a.1)
      simpa [Sites.put_apply,L.port_update,Stars.Alphabet.arrow,Matrix.sum_apply] using val
    · rw [L.port_cross (A:=(1:Op Unit)) a b () () e,ite_eq_right e,zero_mul,zero_mul]
  · intro i _ ne
    have nz : (L.port 0 (b,()) i).1 ≠ 0 := fun e => L.far_port b () ne (Or.inl e)
    simp [Sites.put_apply,Stars.Alphabet.arrow,nz]
end Star
end Coarse
end Cluster
end
end Sharp
