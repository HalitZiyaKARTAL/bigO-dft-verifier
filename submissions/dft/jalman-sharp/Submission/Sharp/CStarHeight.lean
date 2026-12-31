import Submission.Sharp.CRational
import Submission.Sharp.HStarReduce
import Submission.Sharp.CSpectrum
import Submission.Sharp.CRatePad
import Submission.Sharp.HTower

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 1024

/-! # Split the support once, then extend the diagonal weights linearly -/
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section

variable {X : Type}

namespace Star
open Sharp.Stars
variable [Fintype X] [DecidableEq X] {A : Sq X} {k d t : ℕ}

def pattern (A : Sq X) : Matrix X X ℚ := Matrix.of fun y x => if A y x = 0 then 0 else 1
omit [DecidableEq X] in
theorem pattern_sparse (h : Sparse A t) : Sharp.Sparse (pattern A) t := by
  constructor
  · intro y
    simpa [pattern] using h.1 y
  · intro x
    simpa [pattern] using h.2 x

def part (A : Sq X) (p : X × X) : Matrix X X ℚ :=
  Matrix.of fun y x => if (y,x)=p then pattern A y x else 0

def choose (M : Matching k (pattern A)) (p : X × X) : Matching k (part A p) where
  perm := M.perm
  weight i x := if (M.perm i x,x) = p then M.weight i x else 0
  eqn := by
    intro y x
    rw [part,Matrix.of_apply,M.eqn]
    have e (i : Fin k) : (if y = M.perm i x then
        if (M.perm i x,x)=p then M.weight i x else 0 else 0) =
        if (y,x)=p then (if y=M.perm i x then M.weight i x else 0) else 0 := by
      by_cases b : y = M.perm i x
      · simp [b]
      · simp [b]
    simp_rw [e]
    split <;> simp_all
  entries := by
    intro i x
    rcases M.entries i x with e|e
    · left; simp [e]
    · right; simp [part,e]
omit [Fintype X] in
theorem part_bound (A : Sq X) (p : X × X) : HBound (part A p) 0 := by
  intro y x
  simp only [part,pattern,Matrix.of_apply]
  split
  · split
    · exact Weak.zero
    · exact Weak.one
  · exact Weak.zero

theorem recombine (A : Sq X) : (∑ p : X × X, A p.1 p.2 • cx (part A p)) = A := by
  ext y x
  rw [Matrix.sum_apply,sum_eq_single_of_mem (y,x) (mem_univ _)]
  · by_cases e : A y x = 0 <;> simp [part,pattern,e]
  · intro p _ ne
    simp [part,Ne.symm ne]
omit [Fintype X] in
theorem tally (L : Alphabet k d) (M : Matching k (pattern A)) (p : X × X)
    (x : Symbol k d X) : Weak 0 (L.toll (choose M p) x) := by
  have h (i : Fin k) (x : X) : Weak 0 ((choose M p).weight i x) := by
    rcases (choose M p).entries i x with e|e
    · rw [e]; exact Weak.zero
    · rw [e]; exact part_bound _ _ _ _
  unfold Alphabet.toll Alphabet.atLeaf Function.extend
  split
  · exact h _ _
  · exact Weak.zero
end Star
end
end Sharp.Abel

-- Sharp.CStarTransport
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
open scoped Kronecker
variable {X I J : Type} {l : ℕ}

variable {σ : ℕ}
variable {ζ : ℂ}

namespace Star
open Sharp.Stars
variable [Fintype X] [DecidableEq X] {A : Sq X} {k d t : ℕ}
variable [Fintype I] [DecidableEq I] {f : Sharp.Flag I}
open Sharp.Abel.Sites
variable (L : Alphabet k d) (M : Matching k (pattern A))

abbrev ArrayOf (k d : ℕ) (X : Type) := Fin k → Symbol k d X

def tolls (p : X × X) : Matrix (ArrayOf k d X) (ArrayOf k d X) ℚ :=
  Sharp.Sites.total (Fin k) (Matrix.diagonal (L.toll (choose M p)))

def combined := ∑ p, A p.1 p.2 • cx (tolls L M p)

def budget (k x σ : ℕ) := x*x*(σ+k+1)

theorem combined_cost (f : Flag I) (hb : CBound ζ A σ) :
    CRate ζ f (combined L M) 0 (budget k (Fintype.card X) σ) := by
  apply CRate.cheap _ _ (by
    intro i j l hj hl
    have e {v : ArrayOf k d X} (h : combined L M i v ≠ 0) : i = v := by
      by_contra ne
      apply h
      simp [combined,Matrix.sum_apply,tolls,Sharp.Sites.total_diag,Matrix.diagonal_apply_ne _ ne]
    exact (e hj).symm.trans (e hl))
  intro i j
  rw [combined,Matrix.sum_apply]
  have b (p : X × X) : Weak k (tolls L M p i j) := by
    rw [tolls,Sharp.Sites.total_diag,Matrix.diagonal_apply]
    split
    · simpa using Weak.sum (v:=fun z => L.toll (choose M p) (i z)) univ
        (fun z _ => tally _ _ _ _)
    · exact Weak.zero
  have t := CWeak.sum (v:=fun p : X × X => (A p.1 p.2 • cx (tolls L M p)) i j)
    univ (fun p _ => (hb _ _).mul (.rat (b p)))
  simpa only [card_univ,Fintype.card_prod,budget] using t
omit [DecidableEq X] in
theorem cx_comm (A B : Matrix X X ℚ) :
    bracket (cx A) (cx B) = cx (Sharp.Sites.bracket A B) := by
  simp only [bracket,Sharp.Sites.bracket,←cx_mul]
  ext; simp [Matrix.mul_apply]

theorem distribute [Fintype J] (A B : Sq X) (v : J → ℂ) (D : J → Sq X) :
    bracket A (bracket (∑ j, v j • D j) B) =
      ∑ j, v j • bracket A (bracket (D j) B) := by
  simp only [bracket,Matrix.mul_sum,Matrix.sum_mul,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,
    mul_sub,sub_mul,smul_sub,sum_sub_distrib]

def front := Sharp.Sites.total (Fin k) (L.out X)
def rear := Sharp.Sites.total (Fin k) (L.back M)
def via := bracket (cx (rear L M)) (bracket (combined L M) (cx (front (X:=X) L)))

theorem one_edge (p : X × X) :
    bracket (cx (rear L M)) (bracket (cx (tolls L M p)) (cx (front (X:=X) L))) =
      cx (Sharp.Sites.total (Fin k) (L.arrow (part A p))) := by
  rw [cx_comm,cx_comm,←L.double (choose M p)]
  rw [Sharp.Sites.total_bracket,Sharp.Sites.total_bracket]
  rfl

theorem through :
    (via L M).submatrix (L.port L.star) (L.port 0) =
      (1 : Sq (L.Label X)) ⊗ₖ A := by
  rw [via,combined,distribute]
  simp_rw [one_edge]
  ext ⟨i,x⟩ ⟨j,y⟩
  have e (p : X × X) :=
    congrArg (fun B : Matrix (L.Label X × X) (L.Label X × X) ℚ => B (i,x) (j,y))
      (L.port_extract (part A p))
  simp only [Matrix.submatrix_apply,Matrix.kronecker_apply] at e
  have h := congrArg (fun B : Sq X => B x y) (recombine A)
  simp only [Matrix.sum_apply,Matrix.smul_apply,cx_apply,smul_eq_mul] at h
  rw [Matrix.submatrix_apply,Matrix.sum_apply,Matrix.kronecker_apply]
  simp only [Matrix.smul_apply,smul_eq_mul,cx_apply,e,Rat.cast_mul,Matrix.one_apply]
  by_cases u : i=j
  · simpa [u] using h
  · simp [u]
end Star
end
end Sharp.Abel

-- Sharp.CStarPrice
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section

variable {X I J : Type} {n m : ℕ}

variable {τ σ : ℕ}
variable {ζ : ℂ}

namespace Star
open Sharp.Stars
variable [Fintype X] [DecidableEq X] {A : Sq X} {k d t a : ℕ}
variable [Fintype I] [DecidableEq I] {f : Sharp.Flag I}
open Sharp.Abel.Sites Sharp.Cluster

def height (t x τ σ : ℕ) := 36*τ+48*(2*t+1)+6+4*budget (2*t+1) x σ
omit [DecidableEq X] in
theorem comm_fee {B D : Sq X} {g : Flag I} (h : CRate ζ g B n τ)
    (v : CRate ζ g D m σ) :
    CRate ζ g (bracket B D) (n+m+(m+n)+1) (τ+σ+(σ+τ)) :=
  (h.mul v).sub (v.mul h)

theorem via_fee (L : Alphabet k d) (M : Matching k (pattern A))
    (h : HRate f (adj (k*k)) n τ) (hn : 1 ≤ n) (hb : CBound ζ A σ) :
    CRate ζ (cf f) (via L M) (70*n) (36*τ+48*k+6+4*budget k (Fintype.card X) σ) := by
  obtain ⟨o,b⟩ := L.out_hrate X h
  have r : HRate f (rear L M) (6*n+5) (6*τ+8*k+1) :=
    Sharp.Sites.hrate_relabel b (L.twist M) (L.back_apply M)
  have w := combined_cost L M (cf f) hb
  exact ((comm_fee (rate_rat r) (comm_fee w (rate_rat o))).mono (by omega)).grow (by omega)
variable [Nonempty X]

theorem reduce {u : ℕ} (hb : CBound ζ A σ) (hs : Sparse A t) (sz : Fintype.card X ≤ 2^u)
    (ha : HRate f (adj ((2*t+1)*(2*t+1))) n τ) (hn : 1 ≤ n) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J),
      0 < Fintype.card J ∧ Fintype.card J ≤ 2^extra (2*t+1) u ∧
      CRate ζ ((cf f).prod (Flag.flat J)) A (1120*n) (height t (Fintype.card X) τ σ) := by
  let k := 2*t+1
  have hk : 1 ≤ k := by omega
  obtain ⟨M⟩ := split_support (pattern_sparse hs)
  obtain ⟨d,lo,hi,⟨L⟩⟩ := alphabet k hk
  have v := L.ratio X hk lo hi
  refine ⟨L.Label X,inferInstance,inferInstance,?_,label_cap L hi sz,?_⟩
  · by_contra! z
    have h : 0 < Fintype.card (Fin k → Symbol k d X) := Fintype.card_pos
    rw [Nat.eq_zero_of_le_zero z,mul_zero,zero_mul] at v
    exact (not_le.mpr h) v
  · rw [show 1120*n = 16*(70*n) by ring]
    exact (via_fee L M ha hn hb).extract _ _ (L.port_injective (.inl rfl)) (through L M) v

theorem reduce_price {u : ℕ} (hb : CBound ζ A σ) (hs : Sparse A t) (sz : Fintype.card X ≤ 2^u)
    (h : Cluster.HPrice (adj ((2*t+1)*(2*t+1))) n a τ) (hn : 1 ≤ n) :
    CPrice ζ A (1120*n) (2^extra (2*t+1) u * a) (height t (Fintype.card X) τ σ) := by
  obtain ⟨I,fi,di,f,g,p,v,w,q,z⟩ := h
  obtain ⟨J,fj,dj,r,s,t'⟩ := reduce hb hs sz (q.rate z) hn
  apply t'.price
  · rw [Fintype.card_prod]; exact Nat.mul_pos p r
  · rw [Fintype.card_prod,mul_comm]
    exact Nat.mul_le_mul s v
  · change f.len * 1 ≤ _
    rw [mul_one]
    exact w.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

theorem reduce_exact {u : ℕ} (hb : CBound ζ A σ) (hs : Sparse A t) (sz : Fintype.card X ≤ 2^u)
    (ha : HRate (Sharp.Flag.flat I) (adj ((2*t+1)*(2*t+1))) n τ) (hn : 1 ≤ n)
    (pos : 0 < Fintype.card I) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J),
      0 < Fintype.card J ∧ Fintype.card J ≤ Fintype.card I * 2^extra (2*t+1) u ∧
      CRate ζ (Flag.flat J) A (1120*n) (height t (Fintype.card X) τ σ) := by
  obtain ⟨J,fj,dj,r,s,v⟩ := reduce hb hs sz ha hn
  rw [cf_flat,Flag.prod_flat] at v
  exact ⟨I × J,_,_,by rw [Fintype.card_prod]; exact Nat.mul_pos pos r,
    by rw [Fintype.card_prod];exact Nat.mul_le_mul_left _ s,v⟩
end Star
end
end Sharp.Abel

-- Sharp.CStarHeight
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section

variable {n l : ℕ}

variable {τ σ : ℕ}

namespace Star
variable {e d u q t x : ℕ}
attribute [local irreducible] tower

theorem height.cap (a : t ≤ tower e n) (b : x ≤ tower e n) (c : τ ≤ tower e n) (σ : ℕ) :
    height t x τ σ ≤ capBits (e+60) n σ := by
  have o := tower.one n
  have k := tower.add' (tower.mul' (tower.const 2 n) a) o
  have g := capBits.bigger (tower.mul' (tower.const 36 n) c) σ
  have r := capBits.bigger (tower.mul' (tower.const 48 n) k) σ
  have s := capBits.add (capBits.add (capBits.seed n σ)
    (capBits.bigger k σ)) (capBits.bigger o σ)
  have l := capBits.mul (tower.const 4 n) (capBits.mul (tower.mul b b) s)
  exact capBits.upper (capBits.add (capBits.add (capBits.add g r)
    (capBits.bigger (tower.const 6 n) σ)) l) (by omega)

theorem height.all (a : t ≤ tower e n) (b : x ≤ tower e n)
    (c : τ ≤ tower e n) (d : σ ≤ tower e n) :
    height t x τ σ ≤ tower (e+65) n := by
  apply (height.cap a b c σ).trans
  exact tower.elevate (tower.mul' (le_refl _) (tower.add' d (tower.one n))) (by omega)

theorem coarse_height (l : x ≤ 2^u) (q σ : ℕ) :
    height (2^q) x (tower 60 (q+2)) σ ≤ capBits 120 (q+u+2) σ := by
  have p : q ≤ tower 0 (q+u+2) := by rw [tower_zero];omega
  have r : u ≤ tower 0 (q+u+2) := by rw [tower_zero];omega
  exact height.cap (tower.elevate (tower.twicePow p) (by decide : 1 ≤ 60))
    (tower.elevate (l.trans (tower.twicePow r)) (by decide)) (tower.mono _ (by omega)) σ
end Star
end
end Sharp.Abel
