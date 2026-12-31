import Submission.Sharp.Thin
import Submission.Sharp.HCap

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

-- Sharp.HStar
namespace Sharp
open Finset
noncomputable section

variable {X Y I J : Type} {n m : ℕ}

set_option synthInstance.maxSize 1024
variable {τ σ ρ : ℕ}

namespace Sites
open Function Cluster
variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] {A B : Matrix X X ℚ}

variable [Fintype J] [DecidableEq J] {f : Flag J}

theorem hrate_relabel [Fintype Y] [DecidableEq Y] {B : Matrix Y Y ℚ}
    (h : HRate f (total I A) n τ) (r : X ≃ Y) (e : ∀ x y, B (r x) (r y) = A x y) :
    HRate f (total I B) n τ := by
  have eq : B = Matrix.reindex r r A := by
    ext u v
    simpa [Matrix.reindex_apply] using e (r.symm u) (r.symm v)
  rw [eq,total_reindex]
  exact h.reindex _ _

theorem hrate_bracket (h : HRate f (total I A) n τ) (k : HRate f (total I B) m ρ) :
    HRate f (total I (bracket A B)) (n+m+(m+n)+1) (τ+ρ+(ρ+τ)) := by
  rw [total_bracket]
  exact (h.mul k).sub (k.mul h)

theorem hrate_diag (I : Type) [Fintype I] [DecidableEq I] (f : Flag J) (d : X → ℚ) (u : ∀ x, Weak τ (d x)) :
    HRate f (total I (Matrix.diagonal d)) 0 (Fintype.card I*(τ+1)) := by
  rw [total_diag]
  apply HRate.diagonal
  intro x
  simpa only [card_univ] using Weak.sum univ (v:=fun i => d (x i)) (fun i _ => u _)
end Sites

namespace Stars
open Function Cluster Sites
variable [Fintype X] [DecidableEq X] {A : Matrix X X ℚ} {a b k t d : ℕ}

section
variable [Fintype I] [DecidableEq I]

theorem raw_hrate {J : Type} [Fintype J] [DecidableEq J] {f : Flag J}
    (h : HRate f (adj n) m τ) (e : I × Fin k ≃ Fin n) (X : Type) [Fintype X] [DecidableEq X] :
    HRate f (total I (raw k X)) m τ := by
  have q : HRate f (raw n (I → X)) m τ := h.copyRight _
  apply (q.reindex (flatten X e).symm (flatten X e).symm).of_eq
  ext x y
  exact (raw_total e x y).symm
end

namespace Alphabet
variable (L : Alphabet k d)

section
variable [Fintype I] [DecidableEq I] {f : Flag I}

theorem out_hrate (X : Type) [Fintype X] [DecidableEq X]
    (h : HRate f (adj (k*k)) n τ) :
    HRate f (total (Fin k) (L.out X)) (6*n+5) (6*τ+8*k+1) ∧
    HRate f (total (Fin k) (L.out X).transpose) (6*n+5) (6*τ+8*k+1) := by
  let D := Matrix.diagonal (center : Symbol k d X → ℚ)
  have q : HRate f (total (Fin k) (L.jump X)) n τ := by
    apply hrate_relabel (raw_hrate h finProdFinEquiv (Cube d × X)) (L.decode X)
    intro x y
    simp [jump,Matrix.reindex_apply]
  have z : HRate f (total (Fin k) D) 0 k := by
    have c (x : Symbol k d X) : Weak 0 (center x) := by
      unfold center
      split
      · exact Weak.one
      · exact Weak.zero
    simpa only [Fintype.card_fin,zero_add,mul_one] using hrate_diag (Fin k) f center c
  have half : Weak 1 (1/2) := by simpa only [one_div] using Weak.two.inv
  have t := hrate_bracket q z
  have r := hrate_bracket t z
  obtain ⟨a,b⟩ := L.split_star X
  constructor
  · rw [a,total_smul,total_add]
    exact (((r.add t).smul half).mono (by omega)).grow (by omega)
  · rw [b,total_smul,total_sub]
    exact (((r.sub t).smul half).mono (by omega)).grow (by omega)
end

theorem arrow_hrate [Fintype I] [DecidableEq I] {f : Flag I}
    (h : HRate f (adj (k*k)) n τ) (hn : 1 ≤ n) (M : Matching k A) (hb : HBound A σ) :
    HRate f (total (Fin k) (L.arrow A)) (70*n) (36*τ+48*k+6+4*(k*(σ+1))) := by
  obtain ⟨o,b⟩ := L.out_hrate X h
  have r : HRate f (total (Fin k) (L.back M)) (6*n+5) (6*τ+8*k+1) :=
    hrate_relabel b (L.twist M) (L.back_apply M)
  have b (i : Fin k) (x : X) : Weak σ (M.weight i x) := by
    rcases M.entries i x with c|c
    · rw [c];exact Weak.zero
    · rw [c];exact hb _ _
  have y (x : Symbol k d X) : Weak σ (L.toll M x) := by
    unfold toll atLeaf Function.extend
    split
    · exact b _ _
    · exact Weak.zero
  have w := hrate_diag (Fin k) f (L.toll M) y
  rw [Fintype.card_fin] at w
  rw [← L.double M]
  exact ((hrate_bracket r (hrate_bracket w o)).mono (by omega)).grow (by omega)
end Alphabet
end Stars
end
end Sharp

-- Sharp.HStarReduce
namespace Sharp
open Finset
noncomputable section

variable {X I J : Type} {n : ℕ}

variable {τ σ : ℕ}

namespace Stars
open Function Cluster Sites
variable [Fintype X] [DecidableEq X] {A : Matrix X X ℚ} {a k t d : ℕ}
open scoped Classical
variable [Nonempty X] [Fintype I] [DecidableEq I] {f : Flag I}

def arrowHeight (t τ σ : ℕ) := 36*τ+48*(2*t+1)+6+4*((2*t+1)*(σ+1))

theorem hreduce {u : ℕ} (hb : HBound A σ) (hs : Sparse A t) (sz : Fintype.card X ≤ 2^u)
    (ha : HRate f (adj ((2*t+1)*(2*t+1))) n τ) (hn : 1 ≤ n) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J),
      0 < Fintype.card J ∧ Fintype.card J ≤ 2^extra (2*t+1) u ∧
      HRate (f.prod (Flag.flat J)) A (1120*n) (arrowHeight t τ σ) := by
  let k := 2*t+1
  have hk : 1 ≤ k := by omega
  obtain ⟨M⟩ := split_support hs
  obtain ⟨d,lo,hi,⟨L⟩⟩ := alphabet k hk
  have v := L.ratio X hk lo hi
  refine ⟨L.Label X,inferInstance,inferInstance,?_,label_cap L hi sz,?_⟩
  · by_contra! z
    have h : 0 < Fintype.card (Fin k → Symbol k d X) := Fintype.card_pos
    rw [Nat.eq_zero_of_le_zero z,mul_zero,zero_mul] at v
    exact (not_le.mpr h) v
  · rw [show 1120*n = 16*(70*n) by ring]
    exact (L.arrow_hrate ha hn M hb).extract _ _ (L.port_injective (.inl rfl)) (L.port_extract A) v

theorem hreduce_price {u : ℕ} (hb : HBound A σ) (hs : Sparse A t) (sz : Fintype.card X ≤ 2^u)
    (h : HPrice (adj ((2*t+1)*(2*t+1))) n a τ) (hn : 1 ≤ n) :
    HPrice A (1120*n) (2^extra (2*t+1) u * a) (arrowHeight t τ σ) := by
  obtain ⟨I,fi,di,f,g,p,v,w,q,z⟩ := h
  obtain ⟨J,fj,dj,r,s,t'⟩ := hreduce hb hs sz (q.rate z) hn
  apply t'.price
  · rw [Fintype.card_prod]; exact Nat.mul_pos p r
  · rw [Fintype.card_prod,mul_comm]
    exact Nat.mul_le_mul s v
  · change f.len * 1 ≤ _
    rw [mul_one]
    exact w.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

theorem hreduce_exact {u : ℕ} (hb : HBound A σ) (hs : Sparse A t) (sz : Fintype.card X ≤ 2^u)
    (ha : HRate (Flag.flat I) (adj ((2*t+1)*(2*t+1))) n τ) (hn : 1 ≤ n)
    (pos : 0 < Fintype.card I) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J),
      0 < Fintype.card J ∧ Fintype.card J ≤ Fintype.card I * 2^extra (2*t+1) u ∧
      HRate (Flag.flat J) A (1120*n) (arrowHeight t τ σ) := by
  obtain ⟨J,fj,dj,r,s,v⟩ := hreduce hb hs sz ha hn
  rw [Flag.prod_flat] at v
  exact ⟨I × J,_,_,by rw [Fintype.card_prod]; exact Nat.mul_pos pos r,
    by rw [Fintype.card_prod];exact Nat.mul_le_mul_left _ s,v⟩
end Stars

def Cluster.HFromAdj (c h : ℕ) : Prop :=
  ∀ t u p a τ : ℕ, 1 ≤ t → 1 ≤ u → 1 ≤ p → 1 ≤ a →
    (∀ n, n ≤ t^c → Cluster.HPrice (adj n) p a τ) →
    Cluster.HSparseHyp t u (c*p) (tower h (t+u+2)*a^c) (tower h (t+u+2)*(τ+1))

theorem hfromAdj : Cluster.HFromAdj 1120 7 := by
  intro t u p a τ ht hu hp ha h X _ _ _ A sz hs σ hb
  have hsize : 0 < tower 7 (t+u+2) := lt_of_lt_of_le (by decide : 0 < 7) (tower.const ..)
  by_cases tiny : t ≤ 1
  · have q := (HCircuit.bound hb hs.1).price (n := t) le_rfl
    apply (q.mono (by omega) (Nat.mul_pos hsize (Nat.pow_pos ha))).grow
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have w := Stars.hreduce_price hb hs (sz.trans Nat.lt_two_pow_self.le)
    (h _ (Stars.degree_bound (by omega : 2 ≤ t))) hp
  refine (w.mono le_rfl (Nat.mul_le_mul (Stars.extra_bound t u)
    (by simpa only [pow_one] using Nat.pow_le_pow_right ha (by decide : 1 ≤ 1120)))).grow ?_
  have q : 200*(t+1) ≤ tower 7 (t+u+2) := by
    have i : 8 ≤ tower 3 (t+u+2) := by
      exact (show 8 ≤ tower 3 1 by decide).trans (tower.mono _ (by omega))
    have c : 200 ≤ tower 4 (t+u+2) := (show 200 ≤ 2^8 by decide).trans
      (Nat.pow_le_pow_right (by decide) i)
    exact (tower.mul c ((show t+1 ≤ t+u+2 by omega).trans (tower.input ..))).trans
      (tower.depth _ (by decide))
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ q) 1))
  unfold Stars.arrowHeight
  nlinarith [Nat.zero_le (t*τ), Nat.zero_le (σ*t*τ),Nat.zero_le (τ*σ)]
end
end Sharp
