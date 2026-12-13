import Mathlib.Algebra.Group.Nat.Defs
import Submission.M120
import Submission.M122
import Submission.M123
import Submission.M132
import Submission.M133
import Submission.M4
import Submission.M6
import Submission.M72
import Submission.M73
import Submission.M75
import Submission.M76
import Submission.M77
import Submission.M78
import Submission.M80
import Submission.M82

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a: the set-up (load, powers)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate H2q3s5

open Classical

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s2aLoad_iends {σ : State} {r : Set ℤ} {u : ℕ} (a : ℕ → ℕ)
    (hS : Std lim) (hu : σ.loc 0 = u) (hsp : u + 8 ≤ lim.space)
    (hm : ∀ i, i < 8 → σ.mem (u+i) = (a i : ℤ)) (hl : ∀ i, i < 8 → ((u+i : ℕ) : ℤ) ∈ r) :
    IEnds lim P d h2q3s2aLoad σ r 60 fun σ' r' =>
      σ'.loc 2 = a 0 ∧ σ'.loc 3 = a 2 ∧ σ'.loc 4 = a 3 ∧ σ'.loc 5 = a 4 ∧ σ'.loc 6 = a 5 ∧
      σ'.loc 7 = a 6 ∧ σ'.loc 8 = a 7 ∧ σ'.loc 0 = u ∧ (∀ y, y ≠ 2 → y ≠ 3 → y ≠ 4 → y ≠ 5 → y ≠ 6 → y ≠ 7 → y ≠ 8 → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have cwS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (Nat.cast_le.mpr hx) hS.space_le
  unfold h2q3s2aLoad
  have e0 : IPR lim σ r (M (v 0)) ((a 0 : ℕ) : ℤ) :=
    IPR.load (IPR.var hu) (by omega) (by simpa using hm 0 (by omega)) (by simpa using hl 0 (by omega))
  refine IEnds.setI e0 (by simp [Expr.cost]) fun σ1 b1 o1 m1 => ?_
  have u1 : σ1.loc 0 = u := by rw [o1 0 (by decide)]; exact hu
  have m1' : σ1.mem = σ.mem := by rw [m1]
  have x2 : IPR lim σ1 r (M (v 0 +' k 2)) ((a 2 : ℕ) : ℤ) :=
    IPR.load (IPR.addN (IPR.var u1) (IPR.const (n := 2) (by omega)) (cwS _ (by omega))) (by omega)
      (by rw [m1']; exact hm 2 (by omega)) (by exact hl 2 (by omega))
  refine IEnds.setI x2 (by simp [Expr.cost]) fun σ2 b2 o2 m2 => ?_
  have u2 : σ2.loc 0 = u := by rw [o2 0 (by decide)]; exact u1
  have m2' : σ2.mem = σ.mem := by rw [m2, m1']
  have x3 : IPR lim σ2 r (M (v 0 +' k 3)) ((a 3 : ℕ) : ℤ) :=
    IPR.load (IPR.addN (IPR.var u2) (IPR.const (n := 3) (by omega)) (cwS _ (by omega))) (by omega)
      (by rw [m2']; exact hm 3 (by omega)) (by exact hl 3 (by omega))
  refine IEnds.setI x3 (by simp [Expr.cost]) fun σ3 b3 o3 m3 => ?_
  have u3 : σ3.loc 0 = u := by rw [o3 0 (by decide)]; exact u2
  have m3' : σ3.mem = σ.mem := by rw [m3, m2']
  have x4 : IPR lim σ3 r (M (v 0 +' k 4)) ((a 4 : ℕ) : ℤ) :=
    IPR.load (IPR.addN (IPR.var u3) (IPR.const (n := 4) (by omega)) (cwS _ (by omega))) (by omega)
      (by rw [m3']; exact hm 4 (by omega)) (by exact hl 4 (by omega))
  refine IEnds.setI x4 (by simp [Expr.cost]) fun σ4 b4 o4 m4 => ?_
  have u4 : σ4.loc 0 = u := by rw [o4 0 (by decide)]; exact u3
  have m4' : σ4.mem = σ.mem := by rw [m4, m3']
  have x5 : IPR lim σ4 r (M (v 0 +' k 5)) ((a 5 : ℕ) : ℤ) :=
    IPR.load (IPR.addN (IPR.var u4) (IPR.const (n := 5) (by omega)) (cwS _ (by omega))) (by omega)
      (by rw [m4']; exact hm 5 (by omega)) (by exact hl 5 (by omega))
  refine IEnds.setI x5 (by simp [Expr.cost]) fun σ5 b5 o5 m5 => ?_
  have u5 : σ5.loc 0 = u := by rw [o5 0 (by decide)]; exact u4
  have m5' : σ5.mem = σ.mem := by rw [m5, m4']
  have x6 : IPR lim σ5 r (M (v 0 +' k 6)) ((a 6 : ℕ) : ℤ) :=
    IPR.load (IPR.addN (IPR.var u5) (IPR.const (n := 6) (by omega)) (cwS _ (by omega))) (by omega)
      (by rw [m5']; exact hm 6 (by omega)) (by exact hl 6 (by omega))
  refine IEnds.setI x6 (by simp [Expr.cost]) fun σ6 b6 o6 m6 => ?_
  have u6 : σ6.loc 0 = u := by rw [o6 0 (by decide)]; exact u5
  have m6' : σ6.mem = σ.mem := by rw [m6, m5']
  have x7 : IPR lim σ6 r (M (v 0 +' k 7)) ((a 7 : ℕ) : ℤ) :=
    IPR.load (IPR.addN (IPR.var u6) (IPR.const (n := 7) (by omega)) (cwS _ (by omega))) (by omega)
      (by rw [m6']; exact hm 7 (by omega)) (by exact hl 7 (by omega))
  refine IEnds.setL x7 (by simp [Expr.cost]) fun σ7 b7 o7 m7 => ?_
  refine ⟨by rw [o7 2 (by decide), o6 2 (by decide), o5 2 (by decide), o4 2 (by decide), o3 2 (by decide), o2 2 (by decide)]; exact b1, by rw [o7 3 (by decide), o6 3 (by decide), o5 3 (by decide), o4 3 (by decide), o3 3 (by decide)]; exact b2, by rw [o7 4 (by decide), o6 4 (by decide), o5 4 (by decide), o4 4 (by decide)]; exact b3, by rw [o7 5 (by decide), o6 5 (by decide), o5 5 (by decide)]; exact b4, by rw [o7 6 (by decide), o6 6 (by decide)]; exact b5, by rw [o7 7 (by decide)]; exact b6, b7, by rw [o7 0 (by decide)]; exact u6, fun y h2 h3 h4 h5 h6 h7 h8 => by rw [o7 y h8, o6 y h7, o5 y h6, o4 y h5, o3 y h4, o2 y h3, o1 y h2], by rw [m7, m6'], rfl⟩

/-- A loop that iterates a register: `x ← f c`. -/
theorem h2q3s2a_iter_loop {σ : State} {r : Set ℤ} {n x b : ℕ} {e : Expr} (f : ℕ → ℕ)
    (hx13 : x ≠ 13) (hx2 : x ≠ 2) (hn : (n : ℤ) ≤ lim.word) (hb : e.cost + 1 ≤ b)
    (a2 : σ.loc 2 = n) (ax : σ.loc x = f 0)
    (hexp : ∀ (σ' : State) (c : ℕ), c < n → σ'.loc x = f c → IPR lim σ' r e (f (c+1))) :
    IEnds lim P d (Stmt.for 13 (v 2) (.set x e)) σ r (n*(b+8)+6) fun σ' r' =>
      σ'.loc x = f n ∧ (∀ y, y ≠ x → y ≠ 13 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  let I : ℕ → State → Set ℤ → Prop := fun c σ' r' =>
    σ'.loc x = f c ∧ (∀ y, y ≠ x → y ≠ 13 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r
  have hI : ∀ (c : ℕ) (σ' : State) (r' : Set ℤ) (z : ℤ), I c σ' r' →
      I c { σ' with loc := Function.update σ'.loc 13 z } r' := by
    rintro c σ' r' z ⟨h1, h2, h3, h4⟩
    refine ⟨?_, fun y hy h13 => ?_, h3, h4⟩
    · simp only [Function.update_apply]; rw [if_neg hx13]; exact h1
    · simp only [Function.update_apply]; rw [if_neg h13]; exact h2 y hy h13
  refine IEnds.for (i := 13) (hi := v 2) I n b (hI 0 σ r 0 ⟨ax, fun _ _ _ => rfl, rfl, rfl⟩) ?_ ?_ ?_ hn
    (by rw [show (v 2 : Expr).cost = 1 from rfl]; apply le_of_eq; ring)
  · rintro c σ' r' hc h13 ⟨h1, h2, h3, h4⟩
    subst h4
    refine (IEnds.setL (hexp σ' c hc h1) (by omega) fun σ'' g1 g2 g3 => ?_).mono le_rfl fun _ _ h => h
    refine ⟨by rw [g2 13 hx13.symm, h13], ?_⟩
    refine hI _ _ _ _ ⟨g1, fun y hy h13' => ?_, by rw [g3, h3], rfl⟩
    rw [g2 y hy, h2 y hy h13']
  · rintro σ' r' - ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro c σ' r' - h2 ⟨h1, h2', h3, h4⟩
    refine ⟨trivial, ?_, reads_reg rfl⟩
    simp only [Expr.val]
    rw [h2' 2 hx2.symm (by decide), a2]

theorem h2q3s2aPows_iends {σ : State} {r : Set ℤ} {n L : ℕ} (hS : Std lim)
    (a2 : σ.loc 2 = n) (a3 : σ.loc 3 = L) (hn : (n : ℤ) ≤ lim.word)
    (h5 : ((5^n : ℕ) : ℤ) ≤ lim.word) (h2 : ((2^(n+1) : ℕ) : ℤ) ≤ lim.word)
    (hL : ((L+3 : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3s2aPows σ r (2*(n*16+6)+40) fun σ' r' =>
      σ'.loc 9 = ((5^n : ℕ) : ℤ) ∧ σ'.loc 10 = ((2^n : ℕ) : ℤ) ∧ σ'.loc 11 = ((L+3 : ℕ) : ℤ) ∧
      σ'.loc 12 = ((L+2 : ℕ) : ℤ) ∧
      (∀ y, y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 12 → y ≠ 13 → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  unfold h2q3s2aPows
  refine IEnds.setI (IPR.const (n := 1) (by omega)) (by simp [Expr.cost]) fun σ1 b1 o1 m1 => ?_
  have c2 : σ1.loc 2 = n := by rw [o1 2 (by decide)]; exact a2
  have hp5 : ∀ c, c ≤ n → ((5^c : ℕ) : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hc) h5
  have hp2 : ∀ c, c ≤ n → ((2^c : ℕ) : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (hc.trans (Nat.le_succ n))) h2
  refine IEnds.thenI (n*16+6) (h2q3s2a_iter_loop (σ := σ1) (r := r) (x := 9) (b := 8) (fun c => 5^c)
    (by decide) (by decide) hn (by simp [Expr.cost]) c2 (by rw [b1]; simp)
    (fun σ' c hc hx => ?_)) (by simp [Expr.cost]; omega) ?_
  · have := IPR.mulN (IPR.var hx : IPR lim σ' r (v 9) ((5^c : ℕ) : ℤ))
      (IPR.const (n := 5) (by omega) : IPR lim σ' r (k 5) ((5 : ℕ) : ℤ)) (by rw [← pow_succ]; exact hp5 _ hc)
    rw [← pow_succ] at this; exact this
  rintro σ2 r2 ⟨d9, d1, d2, d3⟩
  have d3' := d3.symm
  subst d3'
  refine IEnds.setI (IPR.const (n := 1) (by omega)) (by simp [Expr.cost]; omega) fun σ3 b3 o3 m3 => ?_
  have c2' : σ3.loc 2 = n := by rw [o3 2 (by decide), d1 2 (by decide) (by decide), o1 2 (by decide)]; exact a2
  refine IEnds.thenI (n*16+6) (h2q3s2a_iter_loop (σ := σ3) (r := r) (x := 10) (b := 8) (fun c => 2^c)
    (by decide) (by decide) hn (by simp [Expr.cost]) c2' (by rw [b3]; simp)
    (fun σ' c hc hx => ?_)) (by simp [Expr.cost]; omega) ?_
  · have := IPR.addN (IPR.var hx : IPR lim σ' r (v 10) ((2^c : ℕ) : ℤ))
      (IPR.var hx : IPR lim σ' r (v 10) ((2^c : ℕ) : ℤ)) (by rw [← two_mul, ← pow_succ']; exact hp2 _ (by omega))
    rw [← two_mul, ← pow_succ'] at this; exact this
  rintro σ4 r4 ⟨e10, e1, e2, e3⟩
  have e3' := e3.symm
  subst e3'
  have f3 : σ4.loc 3 = L := by
    rw [e1 3 (by decide) (by decide), o3 3 (by decide), d1 3 (by decide) (by decide), o1 3 (by decide)]; exact a3
  refine IEnds.setI (IPR.addN (IPR.var f3) (IPR.const (n := 3) (by omega)) hL) (by simp [Expr.cost]; omega)
    fun σ5 g5 p5 q5 => ?_
  have f3' : σ5.loc 3 = L := by rw [p5 3 (by decide)]; exact f3
  refine IEnds.setL (IPR.addN (IPR.var f3') (IPR.const (n := 2) (by omega)) (le_trans (by exact_mod_cast Nat.le_succ _) hL))
    (by simp [Expr.cost]; omega) fun σ6 g6 p6 q6 => ?_
  refine ⟨?_, ?_, ?_, g6, fun y h9 h10 h11 h12 h13 => ?_, ?_, rfl⟩
  · rw [p6 9 (by decide), p5 9 (by decide), e1 9 (by decide) (by decide), o3 9 (by decide), d9]
  · rw [p6 10 (by decide), p5 10 (by decide), e10]
  · rw [p6 11 (by decide), g5]
  · rw [p6 y h12, p5 y h11, e1 y h10 h13, o3 y h10, d1 y h9 h13, o1 y h9]
  · rw [q6, q5, e2, m3, d2, m1]

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a: pass 1 (the private masks)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

open Classical

noncomputable section

/-- The invariant of pass 1 before round `c`. -/
def h2q3s2aP1I (n wi lw : ℕ) (σ0 : State) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (c : ℕ)
    (σ : State) (r : Set ℤ) : Prop :=
  σ.loc 1 = wi ∧ σ.loc 9 = ((5^n : ℕ) : ℤ) ∧ σ.loc 10 = ((2^n : ℕ) : ℤ) ∧ σ.loc 11 = lw ∧
  σ.loc 19 = ((wi + c*lw : ℕ) : ℤ) ∧ σ.loc 20 = ((wi + (c/5)*lw : ℕ) : ℤ) ∧
  σ.loc 21 = ((c % 5 : ℕ) : ℤ) ∧
  (∀ c', (c' < c ∨ c' = 0) → σ.mem (wi + c'*lw) = ((h2q3s2aQ n c' : ℕ) : ℤ) ∧
    ((wi + c'*lw : ℕ) : ℤ) ∈ r) ∧
  (∀ z, (z < wi ∨ wi + 5^n*lw ≤ z) → σ.mem z = μ0 z) ∧ r0 ⊆ r ∧
  (∀ y, y ≠ 13 → y ≠ 19 → y ≠ 20 → y ≠ 21 → y ≠ 31 → σ.loc y = σ0.loc y)

theorem h2q3s2aP1I_post {σ0 σ σ' : State} {r r' : Set ℤ} {n wi lw c : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (hlw : 1 ≤ lw) (hc : c < 5^n)
    (hI : h2q3s2aP1I n wi lw σ0 μ0 r0 c σ r)
    (b1 : σ'.loc 1 = wi) (b9 : σ'.loc 9 = ((5^n : ℕ) : ℤ)) (b10 : σ'.loc 10 = ((2^n : ℕ) : ℤ))
    (b11 : σ'.loc 11 = lw) (b19 : σ'.loc 19 = ((wi + (c+1)*lw : ℕ) : ℤ))
    (b20 : σ'.loc 20 = ((wi + ((c+1)/5)*lw : ℕ) : ℤ))
    (b21 : σ'.loc 21 = (((c+1) % 5 : ℕ) : ℤ))
    (hm : σ'.mem (wi + c*lw) = ((h2q3s2aQ n c : ℕ) : ℤ))
    (hmo : ∀ z, z ≠ wi + c*lw → σ'.mem z = σ.mem z)
    (hr : r' = insert ((wi + c*lw : ℕ) : ℤ) r)
    (bf : ∀ y, y ≠ 13 → y ≠ 19 → y ≠ 20 → y ≠ 21 → y ≠ 31 → σ'.loc y = σ.loc y) :
    h2q3s2aP1I n wi lw σ0 μ0 r0 (c+1) σ' r' := by
  obtain ⟨a1, a9, a10, a11, a19, a20, a21, aq, af, ar0, afr⟩ := hI
  have hlt : ∀ c', c' < c → c' * lw < c * lw := fun c' h => Nat.mul_lt_mul_of_pos_right h (by omega)
  have hcl : c * lw < 5^n * lw := Nat.mul_lt_mul_of_pos_right hc (by omega)
  refine ⟨b1, b9, b10, b11, b19, b20, b21, fun c' hc' => ?_, fun z hz => ?_, ?_, fun y h13 h19 h20 h21 h31 => ?_⟩
  · by_cases hcc : c' = c
    · subst hcc; exact ⟨hm, by rw [hr]; exact Set.mem_insert _ _⟩
    · have hc'' : c' < c ∨ c' = 0 := by omega
      have hne : wi + c'*lw ≠ wi + c*lw := by
        rcases hc'' with h | h
        · have := hlt c' h; omega
        · subst h
          have : 0 < c := by omega
          have := hlt 0 this; omega
      obtain ⟨q1, q2⟩ := aq c' hc''
      exact ⟨by rw [hmo _ hne]; exact q1, by rw [hr]; exact Set.mem_insert_of_mem _ q2⟩
  · rw [hmo z (by omega)]; exact af z hz
  · rw [hr]; exact ar0.trans (Set.subset_insert _ _)
  · rw [bf y h13 h19 h20 h21 h31]; exact afr y h13 h19 h20 h21 h31

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s2aP1_round {σ0 σ : State} {r : Set ℤ} {n wi lw c : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (hS : Std lim) (hlw : 1 ≤ lw) (hsp : wi + 5^n*lw ≤ lim.space)
    (hw : ((2^(n+2) : ℕ) : ℤ) ≤ lim.word) (hc : c < 5^n)
    (hI : h2q3s2aP1I n wi lw σ0 μ0 r0 c σ r) :
    IEnds lim P d h2q3s2aP1Round σ r 60 fun σ' r' =>
      σ'.loc 13 = σ.loc 13 ∧ h2q3s2aP1I n wi lw σ0 μ0 r0 (c+1) σ' r' := by
  have h100 := hS.const_le
  have hI0 := hI
  obtain ⟨a1, a9, a10, a11, a19, a20, a21, aq, af, ar0, afr⟩ := hI
  have hQc := h2q3s2a_Q_rec n c (by simpa using hc)
  have hQa := h2q3s2a_Q_lt n (c/5)
  have hQ0 := h2q3s2a_Q_lt n c
  have hca : c/5 < c ∨ c/5 = 0 := by omega
  obtain ⟨aqv, aql⟩ := aq (c/5) (by omega)
  have hspc : wi + c*lw < lim.space := by
    have : c*lw < 5^n*lw := Nat.mul_lt_mul_of_pos_right hc (by omega)
    omega
  have hspa : wi + (c/5)*lw < lim.space := by
    have : (c/5)*lw ≤ c*lw := Nat.mul_le_mul_right _ (by omega)
    omega
  have hp2 : 2^(n+2) = 4*2^n := by ring
  have cw : ∀ t : ℕ, t ≤ 4*2^n → (t : ℤ) ≤ lim.word := fun t ht =>
    le_trans (by exact_mod_cast (ht.trans (by omega))) hw
  have cwS : ∀ t : ℕ, t ≤ lim.space → (t : ℤ) ≤ lim.word := fun t ht =>
    le_trans (Nat.cast_le.mpr ht) hS.space_le
  have hpos : 1 ≤ 2^n := Nat.one_le_two_pow
  have hlwN : lw ≤ lim.space := by
    have : lw ≤ 5^n*lw := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hc1 : c*lw + lw ≤ 5^n*lw := by
    have := Nat.mul_le_mul_right lw (show c+1 ≤ 5^n from hc)
    rw [Nat.succ_mul] at this; exact this
  have hc5 : c + 1 ≤ lim.space := by
    have : 5^n ≤ 5^n*lw := Nat.le_mul_of_pos_right _ hlw
    omega
  set zq := (if c % 5 = 0 then 1 else 0 : ℕ) with hzq
  unfold h2q3s2aP1Round
  refine IEnds.setI (IPR.const (n := 0) (by omega)) (by simp [Expr.cost]) fun σ1 b31 o1 m1 => ?_
  have c19 : σ1.loc 19 = ((wi + c*lw : ℕ) : ℤ) := by rw [o1 19 (by decide)]; exact a19
  have c20 : σ1.loc 20 = ((wi + (c/5)*lw : ℕ) : ℤ) := by rw [o1 20 (by decide)]; exact a20
  have c21 : σ1.loc 21 = ((c % 5 : ℕ) : ℤ) := by rw [o1 21 (by decide)]; exact a21
  have c10 : σ1.loc 10 = ((2^n : ℕ) : ℤ) := by rw [o1 10 (by decide)]; exact a10
  have c11 : σ1.loc 11 = lw := by rw [o1 11 (by decide)]; exact a11
  refine IEnds.iteI (Q₁ := fun σ' r' => σ'.loc 31 = ((zq : ℕ) : ℤ) ∧ (∀ y, y ≠ 31 → σ'.loc y = σ1.loc y) ∧
      σ'.mem = σ1.mem ∧ r' = r) 8
    (ICR.eq (IPR.var c21) (IPR.const (n := 0) (by omega))) (fun h => ?_) (fun h => ?_)
    (by simp [Expr.cost]) fun σ2 r2 ⟨d31, d1, d2, d3⟩ => ?_
  · have : c % 5 = 0 := by exact_mod_cast h
    refine IEnds.setL (IPR.const (n := 1) (by omega)) (by simp [Expr.cost]) fun σ' e31 e1 e2 => ?_
    refine ⟨by rw [e31, hzq, if_pos this], e1, e2, rfl⟩
  · have : ¬ c % 5 = 0 := fun h' => h (by exact_mod_cast h')
    exact IEnds.skip ⟨by rw [b31, hzq, if_neg this], fun y _ => rfl, rfl, rfl⟩
  subst r2
  have e19 : σ2.loc 19 = ((wi + c*lw : ℕ) : ℤ) := by rw [d1 19 (by decide)]; exact c19
  have e20 : σ2.loc 20 = ((wi + (c/5)*lw : ℕ) : ℤ) := by rw [d1 20 (by decide)]; exact c20
  have e21 : σ2.loc 21 = ((c % 5 : ℕ) : ℤ) := by rw [d1 21 (by decide)]; exact c21
  have e10 : σ2.loc 10 = ((2^n : ℕ) : ℤ) := by rw [d1 10 (by decide)]; exact c10
  have e11 : σ2.loc 11 = lw := by rw [d1 11 (by decide)]; exact c11
  have hmem2 : σ2.mem = σ.mem := by rw [d2, m1]
  have e31 : σ2.loc 31 = ((zq : ℕ) : ℤ) := d31
  have hQcz : h2q3s2aQ n c + 2^n = zq + 2 * h2q3s2aQ n (c/5) := hQc
  have hexp : IPR lim σ2 r (((v 31 +' (k 2 *' M (v 20))) -' v 10)) ((h2q3s2aQ n c : ℕ) : ℤ) := by
    have h1 : IPR lim σ2 r (M (v 20)) ((h2q3s2aQ n (c/5) : ℕ) : ℤ) :=
      IPR.load (IPR.var e20) hspa (by rw [hmem2]; exact aqv) aql
    have h2 : IPR lim σ2 r (k 2 *' M (v 20)) ((2 * h2q3s2aQ n (c/5) : ℕ) : ℤ) :=
      IPR.mulN (IPR.const (n := 2) (by omega)) h1 (cw _ (by omega))
    have h3 : IPR lim σ2 r (v 31 +' (k 2 *' M (v 20))) ((zq + 2 * h2q3s2aQ n (c/5) : ℕ) : ℤ) :=
      IPR.addN (IPR.var e31) h2 (cw _ (by omega))
    have h4 := IPR.subN h3 (IPR.var e10) (by omega) (cw _ (by omega))
    refine h4.eq ?_
    congr 1; omega
  refine IEnds.storeI (b := wi + c*lw) (IPR.var e19) hexp hspc (by simp [Expr.cost])
    fun σ3 g1 g2 g3 => ?_
  have f19 : σ3.loc 19 = ((wi + c*lw : ℕ) : ℤ) := by rw [g1]; exact e19
  have f11 : σ3.loc 11 = lw := by rw [g1]; exact e11
  refine IEnds.setI (IPR.addN (IPR.var f19) (IPR.var f11) (cwS _ (by omega))) (by simp [Expr.cost])
    fun σ4 h1 h2 h3 => ?_
  have h19 : σ4.loc 19 = ((wi + (c+1)*lw : ℕ) : ℤ) := by
    rw [h1]; congr 1; ring
  have i21 : σ4.loc 21 = ((c % 5 : ℕ) : ℤ) := by rw [h2 21 (by decide), g1]; exact e21
  refine IEnds.setI (IPR.addN (IPR.var i21) (IPR.const (n := 1) (by omega)) (cwS _ (by omega)))
    (by simp [Expr.cost]) fun σ5 j1 j2 j3 => ?_
  have k21 : σ5.loc 21 = ((c % 5 + 1 : ℕ) : ℤ) := j1
  have k20 : σ5.loc 20 = ((wi + (c/5)*lw : ℕ) : ℤ) := by
    rw [j2 20 (by decide), h2 20 (by decide), g1]; exact e20
  have k19 : σ5.loc 19 = ((wi + (c+1)*lw : ℕ) : ℤ) := by rw [j2 19 (by decide)]; exact h19
  have k11 : σ5.loc 11 = lw := by rw [j2 11 (by decide), h2 11 (by decide), g1]; exact e11
  have kmem : σ5.mem = σ3.mem := by rw [j3, h3]
  have hmo : ∀ z, z ≠ wi + c*lw → σ5.mem z = σ.mem z := fun z hz => by
    rw [kmem, g3 z hz, hmem2]
  have hm : σ5.mem (wi + c*lw) = ((h2q3s2aQ n c : ℕ) : ℤ) := by rw [kmem, g2]
  have kf : ∀ y, y ≠ 13 → y ≠ 19 → y ≠ 20 → y ≠ 21 → y ≠ 31 → σ5.loc y = σ.loc y := by
    intro y y13 y19 y20 y21 y31
    rw [j2 y y21, h2 y y19, g1, d1 y y31, o1 y y31]
  have k13 : σ5.loc 13 = σ.loc 13 := by
    rw [j2 13 (by decide), h2 13 (by decide), g1, d1 13 (by decide), o1 13 (by decide)]
  have kpost : ∀ σ'' : State, σ''.loc 13 = σ5.loc 13 → σ''.loc 1 = wi → σ''.loc 9 = ((5^n : ℕ) : ℤ) →
      σ''.loc 10 = ((2^n : ℕ) : ℤ) → σ''.loc 11 = lw → σ''.loc 19 = ((wi + (c+1)*lw : ℕ) : ℤ) →
      σ''.loc 20 = ((wi + ((c+1)/5)*lw : ℕ) : ℤ) → σ''.loc 21 = (((c+1) % 5 : ℕ) : ℤ) →
      σ''.mem = σ5.mem → (∀ y, y ≠ 13 → y ≠ 19 → y ≠ 20 → y ≠ 21 → y ≠ 31 → σ''.loc y = σ5.loc y) →
      σ''.loc 13 = σ.loc 13 ∧ h2q3s2aP1I n wi lw σ0 μ0 r0 (c+1) σ'' (insert ((wi + c*lw : ℕ) : ℤ) r) := by
    intro σ'' q13 q1 q9 q10 q11 q19 q20 q21 qm qf
    refine ⟨by rw [q13, k13], ?_⟩
    refine h2q3s2aP1I_post hlw hc hI0 q1 q9 q10 q11 q19 q20 q21 (by rw [qm]; exact hm)
      (fun z hz => by rw [qm]; exact hmo z hz) rfl (fun y h13 h19 h20 h21 h31 => ?_)
    rw [qf y h13 h19 h20 h21 h31]; exact kf y h13 h19 h20 h21 h31
  have k1 : σ5.loc 1 = wi := by
    rw [j2 1 (by decide), h2 1 (by decide), g1, d1 1 (by decide), o1 1 (by decide)]; exact a1
  have k9 : σ5.loc 9 = ((5^n : ℕ) : ℤ) := by
    rw [j2 9 (by decide), h2 9 (by decide), g1, d1 9 (by decide), o1 9 (by decide)]; exact a9
  have k10 : σ5.loc 10 = ((2^n : ℕ) : ℤ) := by
    rw [j2 10 (by decide), h2 10 (by decide), g1]; exact e10
  have hcond : ICR lim σ5 (insert ((wi + c*lw : ℕ) : ℤ) r) (v 21 =' k 5)
      (((c % 5 + 1 : ℕ) : ℤ) = ((5 : ℕ) : ℤ)) := ICR.eq (IPR.var k21) (IPR.const (n := 5) (by omega))
  refine IEnds.iteL hcond (fun h => ?_) (fun h => ?_) (by simp [Expr.cost])
  · have h5 : c % 5 + 1 = 5 := by exact_mod_cast h
    have hdiv : (c+1)/5 = c/5 + 1 := by omega
    have hmod : (c+1) % 5 = 0 := by omega
    refine IEnds.setI (IPR.const (n := 0) (by omega)) (by simp [Expr.cost]) fun σ6 l1 l2 l3 => ?_
    have m20 : σ6.loc 20 = ((wi + (c/5)*lw : ℕ) : ℤ) := by rw [l2 20 (by decide)]; exact k20
    have m11 : σ6.loc 11 = lw := by rw [l2 11 (by decide)]; exact k11
    have hb : wi + (c/5)*lw + lw ≤ lim.space := by
      have := Nat.mul_le_mul_right lw (show c/5+1 ≤ 5^n by omega)
      rw [Nat.succ_mul] at this; omega
    refine IEnds.setL (IPR.addN (IPR.var m20) (IPR.var m11) (cwS _ hb)) (by simp [Expr.cost])
      fun σ7 n1 n2 n3 => ?_
    refine kpost σ7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [n2 13 (by decide), l2 13 (by decide)]
    · rw [n2 1 (by decide), l2 1 (by decide)]; exact k1
    · rw [n2 9 (by decide), l2 9 (by decide)]; exact k9
    · rw [n2 10 (by decide), l2 10 (by decide)]; exact k10
    · rw [n2 11 (by decide)]; exact m11
    · rw [n2 19 (by decide), l2 19 (by decide)]; exact k19
    · rw [n1, hdiv]; congr 1; ring
    · rw [n2 21 (by decide), l1, hmod]
    · rw [n3, l3]
    · intro y y13 y19 y20 y21 y31
      rw [n2 y y20, l2 y y21]
  · have h5 : c % 5 + 1 ≠ 5 := fun h' => h (by exact_mod_cast h')
    have hdiv : (c+1)/5 = c/5 := by omega
    have hmod : (c+1) % 5 = c % 5 + 1 := by omega
    refine IEnds.skip (kpost σ5 rfl k1 k9 k10 k11 k19 ?_ ?_ rfl (fun _ _ _ _ _ _ => rfl))
    · rw [hdiv]; exact k20
    · rw [k21, hmod]

theorem h2q3s2aP1I_upd {σ0 σ : State} {r : Set ℤ} {n wi lw c : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (h : h2q3s2aP1I n wi lw σ0 μ0 r0 c σ r) (z : ℤ) :
    h2q3s2aP1I n wi lw σ0 μ0 r0 c { σ with loc := Function.update σ.loc 13 z } r := by
  obtain ⟨a1, a9, a10, a11, a19, a20, a21, aq, af, ar0, afr⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, aq, af, ar0, fun y h13 h19 h20 h21 h31 => ?_⟩
  all_goals simp only [Function.update_apply]
  · rw [if_neg (by decide)]; exact a1
  · rw [if_neg (by decide)]; exact a9
  · rw [if_neg (by decide)]; exact a10
  · rw [if_neg (by decide)]; exact a11
  · rw [if_neg (by decide)]; exact a19
  · rw [if_neg (by decide)]; exact a20
  · rw [if_neg (by decide)]; exact a21
  · rw [if_neg h13]; exact afr y h13 h19 h20 h21 h31

theorem h2q3s2aP1_loop {σ : State} {r : Set ℤ} {n wi lw : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (hS : Std lim) (hlw : 1 ≤ lw) (hsp : wi + 5^n*lw ≤ lim.space)
    (hw : ((2^(n+2) : ℕ) : ℤ) ≤ lim.word)
    (hI : h2q3s2aP1I n wi lw σ μ0 r0 0 σ r) :
    IEnds lim P d (Stmt.for 13 (v 9) h2q3s2aP1Round) σ r (68*5^n+6) fun σ' r' =>
      h2q3s2aP1I n wi lw σ μ0 r0 (5^n) σ' r' := by
  have hW : 5^n ≤ lim.space := by
    have : 5^n ≤ 5^n*lw := Nat.le_mul_of_pos_right _ hlw
    omega
  refine IEnds.for (i := 13) (hi := v 9) (fun c σ' r' => h2q3s2aP1I n wi lw σ μ0 r0 c σ' r') (5^n) 60
    (h2q3s2aP1I_upd hI 0) ?_ ?_ ?_ (le_trans (Nat.cast_le.mpr hW) hS.space_le)
    (by simp [Expr.cost]; omega)
  · rintro c σ' r' hc h13 hI'
    exact (h2q3s2aP1_round hS hlw hsp hw hc hI').mono le_rfl fun σ'' _ ⟨e13, h⟩ =>
      ⟨by rw [e13]; exact h13, h2q3s2aP1I_upd h _⟩
  · rintro σ' r' - h; exact h
  · rintro c σ' r' - - hI'
    exact ⟨trivial, by simpa [Expr.val] using hI'.2.1, reads_reg rfl⟩

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a: the two passes
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate H2q3s5

open Classical

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Time of the two passes. -/
def h2q3s2aTRun (n L NL NJ : ℕ) : ℕ := 5^n*(h2q3s2aTE n L NL NJ + 8) + 68*5^n + 60

theorem h2q3s2aRun_iends (U : UnitSpec) (A : UnitAct U) {σ : State} {r : Set ℤ}
    {catL catJ top wi : ℕ} (hS : Std lim) (hw : (((2^(U.n+2) : ℕ)) : ℤ) ≤ lim.word)
    (hn : (U.n : ℤ) ≤ lim.word)
    (hD : h2q3s2aCatD U A catL catJ top σ.mem r) (htop : top ≤ wi)
    (hsp : wi + 5^U.n*(U.L+3) ≤ lim.space)
    (a1 : σ.loc 1 = wi) (a2 : σ.loc 2 = U.n) (a3 : σ.loc 3 = U.L) (a4 : σ.loc 4 = A.j)
    (a5 : σ.loc 5 = catJ) (a6 : σ.loc 6 = (U.catalog A.j).length)
    (a7 : σ.loc 7 = catL) (a8 : σ.loc 8 = (U.catalog U.L).length)
    (a9 : σ.loc 9 = ((5^U.n : ℕ) : ℤ)) (a10 : σ.loc 10 = ((2^U.n : ℕ) : ℤ))
    (a11 : σ.loc 11 = ((U.L + 3 : ℕ) : ℤ)) (a12 : σ.loc 12 = ((U.L + 2 : ℕ) : ℤ)) :
    IEnds lim P d (h2q3s2aPass1 ;; .set 19 (v 1) ;; Stmt.for 13 (v 9) h2q3s2aRound2) σ r
      (h2q3s2aTRun U.n U.L (U.catalog U.L).length (U.catalog A.j).length) fun σ' r' =>
      (∀ z, (z < wi ∨ wi + 5^U.n*(U.L+3) ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' ∧
      ∀ q : Word U.n, Seg σ'.mem (wi + h2Q3WordCode q*(U.L+3)) (h2Q3SWiWords U A q) ∧
        ∀ y, y < U.L+3 → ((wi + h2Q3WordCode q*(U.L+3) + y : ℕ) : ℤ) ∈ r' := by
  have h100 := hS.const_le
  have cwS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (Nat.cast_le.mpr hx) hS.space_le
  have hw1 : (((2^(U.n+1) : ℕ)) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)) hw
  have hwn : ((2^U.n : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)) hw
  have hpos : 1 ≤ 2^U.n := Nat.one_le_two_pow
  have hW1 : 1 ≤ 5^U.n := Nat.one_le_pow _ _ (by norm_num)
  have hwi : wi < lim.space := by
    have : 1 ≤ 5^U.n*(U.L+3) := Nat.mul_pos hW1 (by omega)
    omega
  have hT0 : 68*5^U.n + 60 + 5^U.n*(h2q3s2aTE U.n U.L (U.catalog U.L).length (U.catalog A.j).length + 8)
      ≤ h2q3s2aTRun U.n U.L (U.catalog U.L).length (U.catalog A.j).length := by
    unfold h2q3s2aTRun; omega
  generalize h2q3s2aTRun U.n U.L (U.catalog U.L).length (U.catalog A.j).length = T at hT0 ⊢
  have hlw : 1 ≤ U.L + 3 := by omega
  have hf1 : 1 ≤ 5^U.n*(U.L+3) := Nat.mul_pos hW1 (by omega)
  refine IEnds.thenI (68*5^U.n+20)
    (Q₁ := fun σ' r' => h2q3s2aP1I U.n wi (U.L+3) σ σ.mem r (5^U.n) σ' r') ?_ (by omega) ?_
  · unfold h2q3s2aPass1
    have hv : IPR lim σ r (v 10 -' k 1) ((2^U.n - 1 : ℕ) : ℤ) :=
      IPR.subN (IPR.var a10) (IPR.const (n := 1) (by omega)) hpos hwn
    refine IEnds.storeI (T := 68*5^U.n+20) (b := wi) (IPR.var a1) hv hwi (by simp [Expr.cost] <;> omega)
      fun σ1 g1 g2 g3 => ?_
    have c1 : σ1.loc 1 = wi := by rw [g1]; exact a1
    refine IEnds.setI (IPR.var c1) (by simp [Expr.cost] <;> omega) fun σ2 b2 o2 m2 => ?_
    have c1' : σ2.loc 1 = wi := by rw [o2 1 (by decide)]; exact c1
    refine IEnds.setI (IPR.var c1') (by simp [Expr.cost] <;> omega) fun σ3 b3 o3 m3 => ?_
    refine IEnds.setI (IPR.const (n := 0) (by omega)) (by simp [Expr.cost] <;> omega) fun σ4 b4 o4 m4 => ?_
    have hmem : σ4.mem = σ1.mem := by rw [m4, m3, m2]
    have fr : ∀ y, y ≠ 19 → y ≠ 20 → y ≠ 21 → σ4.loc y = σ.loc y := fun y h19 h20 h21 => by
      rw [o4 y h21, o3 y h19, o2 y h20, g1]
    have hQ0 : σ4.mem wi = ((h2q3s2aQ U.n 0 : ℕ) : ℤ) := by
      rw [hmem, g2]
      have := h2q3s2a_Q_zero U.n
      have e : h2q3s2aQ U.n 0 = 2^U.n - 1 := by omega
      rw [e]
    have hI0 : h2q3s2aP1I U.n wi (U.L+3) σ4 σ.mem r 0 σ4 (insert (wi : ℤ) r) := by
      refine ⟨by rw [fr 1 (by decide) (by decide) (by decide)]; exact a1,
        by rw [fr 9 (by decide) (by decide) (by decide)]; exact a9,
        by rw [fr 10 (by decide) (by decide) (by decide)]; exact a10,
        by rw [fr 11 (by decide) (by decide) (by decide)]; exact a11,
        by rw [o4 19 (by decide), b3]; simp, by rw [o4 20 (by decide), o3 20 (by decide), b2]; simp,
        by simp [b4], fun c' hc' => ?_, fun z hz => ?_, Set.subset_insert _ _,
        fun y h13 h19 h20 h21 h31 => rfl⟩
      · have : c' = 0 := by omega
        subst this
        exact ⟨by simpa using hQ0, by simp⟩
      · rw [hmem, g3 z (by omega)]
    refine (h2q3s2aP1_loop (σ := σ4) (r := insert (wi : ℤ) r) (n := U.n) (wi := wi) (lw := U.L+3)
      (μ0 := σ.mem) (r0 := r) hS hlw hsp (by simpa using hw) hI0).mono (by simp [Expr.cost] <;> omega) fun σ' r' h => ?_
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, afr⟩ := h
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun y h13 h19 h20 h21 h31 => by
      rw [afr y h13 h19 h20 h21 h31, fr y h19 h20 h21]⟩
  rintro σ' r' ⟨b1, b9, b10, b11, b19, b20, b21, bq, bo, br, bfr⟩
  have hb : ∀ y, y ≠ 13 → y ≠ 19 → y ≠ 20 → y ≠ 21 → y ≠ 31 → σ'.loc y = σ.loc y := bfr
  have hD1 : h2q3s2aCatD U A catL catJ top σ'.mem r' :=
    h2q3s2aCatD_mono hD (fun y hy => bo y (Or.inl (by omega))) br
  refine IEnds.setI (IPR.var b1) (by simp [Expr.cost] <;> omega) fun σ'' g1 g2 g3 => ?_
  have hI : h2q3s2aP2I U A wi σ' r' 0 σ'' r' := by
    refine ⟨by rw [g1]; simp, by rw [g2 9 (by decide)]; exact b9, fun y h13 h14 h15 h16 h17 h18 h19 _ _ _ _ _ _ _ _ _ _ _ =>
      g2 y h19, fun q hq => absurd hq (Nat.not_lt_zero _), fun c' _ hc' => ?_, fun z _ => by rw [g3], Set.Subset.rfl⟩
    rw [g3]; exact bq c' (Or.inl hc')
  have rg : ∀ k, k ≠ 13 → k ≠ 19 → k ≠ 20 → k ≠ 21 → k ≠ 31 → σ'.loc k = σ.loc k := hb
  refine (h2q3s2aP2_loop U A (σ1 := σ') (σ := σ'') (r1 := r') (r := r') (catL := catL) (catJ := catJ)
    (top := top) (wi := wi) hS hw1 hn hD1 htop hsp
    (by rw [rg 2 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a2)
    (by rw [rg 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a3)
    (by rw [rg 4 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a4)
    (by rw [rg 5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a5)
    (by rw [rg 6 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a6)
    (by rw [rg 7 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a7)
    (by rw [rg 8 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a8)
    b10 b11
    (by rw [rg 12 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a12) hI).mono
    (by simp [Expr.cost] <;> omega) ?_
  rintro σ3 r3 ⟨c19, c9, cf, cw, cq, co, cr⟩
  refine ⟨fun z hz => ?_, br.trans cr, fun q => cw q (h2q3s2a_code_lt q)⟩
  rw [co z hz]; exact bo z hz

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a: the time bound
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

noncomputable section

theorem h2q3s2a_TE_le (n L NL NJ : ℕ) :
    h2q3s2aTE n L NL NJ + 8 ≤ 129*((NL+NJ+1)*(n+1)*(L+2)) := by
  unfold h2q3s2aTE
  have h1 : NL*(60*n+68) ≤ 34*(NL*((n+1)*(L+2))) := by
    have : 60*n+68 ≤ 34*((n+1)*(L+2)) := by nlinarith
    calc NL*(60*n+68) ≤ NL*(34*((n+1)*(L+2))) := Nat.mul_le_mul_left _ this
      _ = 34*(NL*((n+1)*(L+2))) := by ring
  have h2 : NJ*(30*L+88) ≤ 44*(NJ*((n+1)*(L+2))) := by
    have : 30*L+88 ≤ 44*((n+1)*(L+2)) := by nlinarith
    calc NJ*(30*L+88) ≤ NJ*(44*((n+1)*(L+2))) := Nat.mul_le_mul_left _ this
      _ = 44*(NJ*((n+1)*(L+2))) := by ring
  have h3 : 72*L+250+8 ≤ 129*((n+1)*(L+2)) := by nlinarith
  have e : (NL+NJ+1)*(n+1)*(L+2) = NL*((n+1)*(L+2)) + NJ*((n+1)*(L+2)) + (n+1)*(L+2) := by ring
  rw [e]
  omega

theorem h2q3s2a_time (n L NL NJ : ℕ) :
    60 + (2*(n*16+6)+40) + h2q3s2aTRun n L NL NJ ≤ 2000*(5^n*(NL+NJ+1)*(n+1)*(L+2)) := by
  unfold h2q3s2aTRun
  have hW : 1 ≤ 5^n := Nat.one_le_pow _ _ (by norm_num)
  have hn : n ≤ 5^n := (Nat.lt_pow_self (by norm_num : 1 < 5)).le
  have hTE := h2q3s2a_TE_le n L NL NJ
  set X := (NL+NJ+1)*(n+1)*(L+2) with hX
  have hX2 : 2 ≤ X := by
    have : 1 ≤ (NL+NJ+1)*(n+1) := Nat.mul_pos (by omega) (by omega)
    rw [hX]; nlinarith
  have e : 5^n*(NL+NJ+1)*(n+1)*(L+2) = 5^n*X := by rw [hX]; ring
  rw [e]
  have h1 : 5^n*(h2q3s2aTE n L NL NJ + 8) ≤ 5^n*(129*X) := Nat.mul_le_mul_left _ hTE
  have h2 : 5^n*(129*X) = 129*(5^n*X) := by ring
  have h3 : 5^n*1 ≤ 5^n*X := Nat.mul_le_mul_left _ (by omega)
  nlinarith

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a: the body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate H2q3s5

open Classical

noncomputable section

theorem h2q3s2a_unitWord_bounds (n L : ℕ) :
    2^(n+2) ≤ h2Q3SUnitWord n L ∧ n ≤ h2Q3SUnitWord n L ∧ 5^n ≤ h2Q3SUnitWord n L ∧
      L+3 ≤ h2Q3SUnitWord n L := by
  unfold h2Q3SUnitWord
  have hp : 1 ≤ (n+2)^(L+8) := Nat.one_le_pow _ _ (by omega)
  have hq : 2^(14*n+10) ≤ (n+2)^(L+8)*2^(14*n+10) := Nat.le_mul_of_pos_left _ (by omega)
  have h1 : 2^(n+2) ≤ 2^(14*n+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : n ≤ 2^(14*n+10) :=
    ((Nat.lt_two_pow_self (n := n)).le).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h3 : 5^n ≤ 2^(14*n+10) := by
    calc 5^n ≤ 8^n := Nat.pow_le_pow_left (by norm_num) n
      _ = 2^(3*n) := by rw [pow_mul]; norm_num
      _ ≤ 2^(14*n+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : L+3 ≤ (n+2)^(L+8)*2^(14*n+10) := by
    have a1 : L + 8 < 2^(L+8) := Nat.lt_two_pow_self
    have a2 : 2^(L+8) ≤ (n+2)^(L+8) := Nat.pow_le_pow_left (by omega) _
    have a3 : (n+2)^(L+8) ≤ (n+2)^(L+8)*2^(14*n+10) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    omega
  refine ⟨?_, ?_, ?_, h4⟩ <;> omega

theorem h2q3s2a_ctx_get (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) {μ : ℕ → ℤ}
    {u catJ catL K tK tR : ℕ} (h : Seg μ u (h2Q3SCtxWords U A ρ catJ catL K tK tR)) :
    ∀ i, i < 8 → μ (u+i) =
      (([U.n, U.h, U.L, A.j, catJ, (U.catalog A.j).length, catL, (U.catalog U.L).length] :
        List ℕ).getD i 0 : ℕ) := by
  intro i hi
  have hl : i < (h2Q3SCtxWords U A ρ catJ catL K tK tR).length := by
    simp [h2Q3SCtxWords]; omega
  have := h i hl
  rw [this]
  interval_cases i <;> simp [h2Q3SCtxWords]

theorem h2q3s2a_catD (U : UnitSpec) (A : UnitAct U) {μ : ℕ → ℤ} {r : Set ℤ} {catJ catL top : ℕ}
    (hsJ : Seg μ catJ ((U.catalog A.j).flatMap (h2Q3HistWords U.L)))
    (hiJ : H2Q3SIn r 0 top catJ ((U.L+2)*(U.catalog A.j).length))
    (hsL : Seg μ catL ((U.catalog U.L).flatMap (h2Q3HistWords U.L)))
    (hiL : H2Q3SIn r 0 top catL ((U.L+2)*(U.catalog U.L).length)) :
    h2q3s2aCatD U A catL catJ top μ r := by
  refine ⟨fun i hi k hk => ⟨h2q3s2a_cat_get U.L μ catL _ hsL i hi k hk, ?_⟩,
    fun i hi k hk => ⟨h2q3s2a_cat_get U.L μ catJ _ hsJ i hi k hk, ?_⟩, hiL.2.1, hiJ.2.1⟩
  · have := hiL.2.2 ((i*(U.L+2)+k : ℕ) : ℤ) (by positivity) (by
      have h' := h2q3s2a_cell_lt (c := 0) hi hk (le_refl _)
      simp only [zero_add] at h'
      exact_mod_cast h')
    rw [show ((catL + i*(U.L+2) + k : ℕ) : ℤ) = (catL : ℤ) + ((i*(U.L+2)+k : ℕ) : ℤ) by push_cast; ring]
    exact this
  · have := hiJ.2.2 ((i*(U.L+2)+k : ℕ) : ℤ) (by positivity) (by
      have h' := h2q3s2a_cell_lt (c := 0) hi hk (le_refl _)
      simp only [zero_add] at h'
      exact_mod_cast h')
    rw [show ((catJ + i*(U.L+2) + k : ℕ) : ℤ) = (catJ : ℤ) + ((i*(U.L+2)+k : ℕ) : ℤ) by push_cast; ring]
    exact this

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s2aBody_iends (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) {μ : ℕ → ℤ}
    {r : Set ℤ} {u top wi : ℕ} (hU : H2Q3SUnitLim U lim d 3) (hC : H2Q3SCtxAt U A ρ μ r u top)
    (htop : top ≤ wi) (hsp : wi + 5^U.n*(U.L+3) ≤ lim.space) :
    IEnds lim P d h2q3s2aBody ⟨frame [(u : ℤ), (wi : ℤ)], μ⟩ r
      (2000*(5^U.n*((U.catalog U.L).length+(U.catalog A.j).length+1)*(U.n+1)*(U.L+2)))
      fun σ' r' => SameOutside μ σ'.mem wi (5^U.n*(U.L+3)) ∧ r ⊆ r' ∧ H2Q3SWiAt U A σ'.mem r' wi := by
  obtain ⟨hS, -, hW⟩ := hU
  obtain ⟨b1, b2, b3, b4⟩ := h2q3s2a_unitWord_bounds U.n U.L
  have wb : ∀ x : ℕ, x ≤ h2Q3SUnitWord U.n U.L → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  unfold H2Q3SCtxAt H2Q3SCtxRaw at hC
  obtain ⟨catJ, catL, hseg, hin, hsJ, hiJ, -, hsL, hiL, -⟩ := hC
  have hD := h2q3s2a_catD U A hsJ hiJ hsL hiL
  have hu8 : u + 8 ≤ lim.space := by
    have := hin.2.1
    unfold h2Q3SCtxW at this
    omega
  have hm8 := h2q3s2a_ctx_get U A ρ hseg
  have hl8 : ∀ i, i < 8 → ((u+i : ℕ) : ℤ) ∈ r := by
    intro i hi
    have := hin.2.2 (i : ℤ) (by omega) (by unfold h2Q3SCtxW; omega)
    simpa using this
  have htm := h2q3s2a_time U.n U.L (U.catalog U.L).length (U.catalog A.j).length
  unfold h2q3s2aBody
  refine IEnds.thenI 60 (h2q3s2aLoad_iends (P := P) (d := d) (σ := ⟨frame [(u : ℤ), (wi : ℤ)], μ⟩) (r := r)
    (u := u) (fun i => ([U.n, U.h, U.L, A.j, catJ, (U.catalog A.j).length, catL,
      (U.catalog U.L).length] : List ℕ).getD i 0) hS (by simp [frame]) hu8 hm8 hl8) (by omega) ?_
  rintro σ1 r1 ⟨l2, l3, l4, l5, l6, l7, l8, l0, lf, lm, lr⟩
  have lr' := lr.symm
  subst lr'
  have hmm : σ1.mem = μ := lm
  have hp2 : (((2^(U.n+2) : ℕ)) : ℤ) ≤ lim.word := wb _ b1
  have hp1 : (((2^(U.n+1) : ℕ)) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)) hp2
  refine IEnds.thenI (2*(U.n*16+6)+40) (h2q3s2aPows_iends (P := P) (d := d) (σ := σ1) (r := r)
    (n := U.n) (L := U.L) hS l2 l3 (wb _ b2) (wb _ b3) hp1 (wb _ b4)) (by omega) ?_
  rintro σ2 r2 ⟨m9, m10, m11, m12, mf, mm, mr⟩
  have mr' := mr.symm
  subst mr'
  have hmem : σ2.mem = μ := by rw [mm, hmm]
  have fr : ∀ y, y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 12 → y ≠ 13 → y ≠ 2 → y ≠ 3 → y ≠ 4 → y ≠ 5 → y ≠ 6 →
      y ≠ 7 → y ≠ 8 → σ2.loc y = (frame [(u : ℤ), (wi : ℤ)]) y := fun y h9 h10 h11 h12 h13 h2 h3 h4 h5 h6 h7 h8 => by
    rw [mf y h9 h10 h11 h12 h13]; exact lf y h2 h3 h4 h5 h6 h7 h8
  have g1 : σ2.loc 1 = wi := by
    rw [fr 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [frame]
  have g2 : σ2.loc 2 = U.n := by rw [mf 2 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l2
  have g3 : σ2.loc 3 = U.L := by rw [mf 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l3
  have g4 : σ2.loc 4 = A.j := by rw [mf 4 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l4
  have g5 : σ2.loc 5 = catJ := by rw [mf 5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l5
  have g6 : σ2.loc 6 = (U.catalog A.j).length := by rw [mf 6 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l6
  have g7 : σ2.loc 7 = catL := by rw [mf 7 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l7
  have g8 : σ2.loc 8 = (U.catalog U.L).length := by rw [mf 8 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l8
  have hD2 : h2q3s2aCatD U A catL catJ top σ2.mem r := by rw [hmem]; exact hD
  refine (h2q3s2aRun_iends U A (σ := σ2) (r := r) hS hp2 (wb _ b2) hD2 htop hsp g1 g2 g3 g4 g5 g6 g7 g8 m9 m10 m11 m12).mono
    (by omega) ?_
  rintro σ' r' ⟨ho, hr, hs⟩
  refine ⟨fun b hb => by rw [ho b hb, hmem], hr, fun q => ⟨(hs q).1, ?_⟩⟩
  have := h2q3s2a_span (r := r') (e := wi + h2Q3WordCode q*(U.L+3)) (L := U.L) (hs q).2
  simpa using this

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a (`wiTab`): the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- The part: the word-table body. -/
def h2q3s2aPart : H2Q3SPart 1 (fun A _ => A.wiTab) (fun _ _ => True) (H2Q3SWiSpec 2000) where
  lib := fun _ => [h2q3s2aBody]
  len := 1
  hlen := fun _ => rfl
  ent := fun _ => 0
  spec := by
    intro A P base hown hinst _
    have hA : A.wiTab = base := by simpa using hown 0
    have hP0 : P[A.wiTab]? = some h2q3s2aBody := by
      rw [hA]; simpa using hinst 0 (by simp)
    intro lim d U Ac ρ μ r u top wi hU hC _ htop hsp
    exact ⟨_, hP0, (h2q3s2aBody_iends U Ac ρ hU hC htop hsp).mono le_rfl fun σ' r' h => h⟩

/-- (P2a, M) The word table. -/
theorem h2Q3S_p2a_wi_done : stub_pi% @h2Q3S_p2a_wi.stmt :=
  ⟨2000, ⟨h2q3s2aPart⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7c: the class-code odometer

The digit `k` of `c` in base `B = nmax+1` is `c / B^k % B`. One pass of `h2q3s7cOdoStep` over
`k < K` with a carry turns the digits of `c` into those of `c+1` (also at the wrap-around).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

theorem h2q3s7c_div_carry (B c i : ℕ) (hB : 0 < B) (h : c % B^i = B^i-1) :
    (c+1)/B^i = c/B^i+1 := by
  have hP : 0 < B^i := pow_pos hB i
  have e := Nat.div_add_mod c (B^i)
  have : c+1 = B^i*(c/B^i+1) := by rw [h] at e; rw [Nat.mul_add, Nat.mul_one]; omega
  rw [this, Nat.mul_div_cancel_left _ hP]

theorem h2q3s7c_div_nocarry (B c i : ℕ) (hB : 0 < B) (h : c % B^i ≠ B^i-1) :
    (c+1)/B^i = c/B^i := by
  have hP : 0 < B^i := pow_pos hB i
  have e := Nat.div_add_mod c (B^i)
  have hm := Nat.mod_lt c hP
  have : c+1 = (c%B^i+1)+B^i*(c/B^i) := by omega
  rw [this, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (by omega), zero_add]

theorem h2q3s7c_mod_succ (B c i : ℕ) (hB : 0 < B) :
    c % B^(i+1) = B^(i+1)-1 ↔ c % B^i = B^i-1 ∧ c/B^i % B = B-1 := by
  have hP : 0 < B^i := pow_pos hB i
  have hm := Nat.mod_lt c hP
  have hq := Nat.mod_lt (c/B^i) hB
  rw [Nat.mod_pow_succ, pow_succ]
  generalize c % B^i = m at hm ⊢
  generalize c/B^i % B = q at hq ⊢
  generalize B^i = P at hP hm ⊢
  constructor
  · intro h
    rcases Nat.lt_or_ge q (B-1) with hq' | hq'
    · exfalso
      have : P*q+P ≤ P*(B-1) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      have h2 : P*(B-1)+P = P*B := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    · have hq2 : q = B-1 := by omega
      subst hq2
      have h2 : P*(B-1)+P = P*B := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
  · rintro ⟨rfl, rfl⟩
    have h2 : P*(B-1)+P = P*B := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega

/-- The digit `k` of `c+1`. -/
theorem h2q3s7c_digit_succ (B c i : ℕ) (hB : 0 < B) :
    (c+1)/B^i % B = if c % B^i = B^i-1 then (c/B^i % B+1) % B else c/B^i % B := by
  split_ifs with h
  · rw [h2q3s7c_div_carry B c i hB h]
    exact (Nat.mod_add_mod _ B 1).symm
  · rw [h2q3s7c_div_nocarry B c i hB h]

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The odometer pass (with the carry set first). -/
theorem h2q3s7c_odo {σ : State} {r : Set ℤ} {nmax dg K c : ℕ} (hS : Std lim)
    (h15 : σ.loc 15 = (nmax : ℤ)) (h21 : σ.loc 21 = (dg : ℤ)) (h35 : σ.loc 35 = (K : ℤ))
    (hK : dg+K ≤ lim.space) (hn : (nmax : ℤ) ≤ lim.word)
    (hD : ∀ e, e < K → σ.mem (dg+e) = ((c/(nmax+1)^e % (nmax+1) : ℕ) : ℤ) ∧ ((dg+e : ℕ) : ℤ) ∈ r) :
    IEnds lim P d (.set 30 (k 1) ;; Stmt.for 28 (v 35) h2q3s7cOdoStep) σ r (40*K+10) fun σ' r' =>
      (∀ y, y ≠ 28 → y ≠ 30 → σ'.loc y = σ.loc y) ∧ r ⊆ r' ∧
      (∀ e, e < K → σ'.mem (dg+e) = (((c+1)/(nmax+1)^e % (nmax+1) : ℕ) : ℤ) ∧
        ((dg+e : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < dg ∨ dg+K ≤ z) → σ'.mem z = σ.mem z := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have hB : 0 < nmax+1 := by omega
  refine IEnds.setI (IPR.const (n := 1) (by omega)) (by simp [Expr.cost] <;> omega) fun σ1 a1 o1 m1 => ?_
  refine (IEnds.for (Q := fun σ' r' =>
      (∀ y, y ≠ 28 → y ≠ 30 → σ'.loc y = σ.loc y) ∧ r ⊆ r' ∧
      (∀ e, e < K → σ'.mem (dg+e) = (((c+1)/(nmax+1)^e % (nmax+1) : ℕ) : ℤ) ∧
        ((dg+e : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < dg ∨ dg+K ≤ z) → σ'.mem z = σ.mem z)
    (fun j σ' r' => (∀ y, y ≠ 28 → y ≠ 30 → σ'.loc y = σ.loc y) ∧ r ⊆ r' ∧
      σ'.loc 30 = (if c % (nmax+1)^j = (nmax+1)^j-1 then 1 else 0) ∧
      (∀ e, e < j → σ'.mem (dg+e) = (((c+1)/(nmax+1)^e % (nmax+1) : ℕ) : ℤ)) ∧
      (∀ e, e < K → ((dg+e : ℕ) : ℤ) ∈ r') ∧
      (∀ e, j ≤ e → e < K → σ'.mem (dg+e) = ((c/(nmax+1)^e % (nmax+1) : ℕ) : ℤ)) ∧
      ∀ z, (z < dg ∨ dg+K ≤ z) → σ'.mem z = σ.mem z) K 30
    ⟨fun y h1 h2 => by simp [Function.update_apply, h1]; exact o1 y h2, subset_rfl,
      by simp [Function.update_apply, a1, Nat.mod_one], fun e he => by omega, fun e he => (hD e he).2,
      fun e _ he => by simp [m1]; exact (hD e he).1, fun z _ => by simp [m1]⟩ ?_ ?_ ?_
    (cS _ (by omega)) le_rfl).mono (by simp [Expr.cost] <;> omega) fun _ _ h => h
  · rintro j σ2 r2 hj h28 ⟨b1, b2, b3, b4, b5, b6, b7⟩
    have k21 : σ2.loc 21 = (dg : ℤ) := by rw [b1 21 (by decide) (by decide)]; exact h21
    have k15 : σ2.loc 15 = (nmax : ℤ) := by rw [b1 15 (by decide) (by decide)]; exact h15
    have hdig := h2q3s7c_digit_succ (nmax+1) c j hB
    have hsc := h2q3s7c_mod_succ (nmax+1) c j hB
    have hqB := Nat.mod_lt (c/(nmax+1)^j) hB
    have hA : IPR lim σ2 r2 (v 21 +' v 28) ((dg+j : ℕ) : ℤ) :=
      IPR.addN (IPR.var k21) (IPR.var h28) (cS _ (by omega))
    have hL : IPR lim σ2 r2 (M (v 21 +' v 28)) ((c/(nmax+1)^j % (nmax+1) : ℕ) : ℤ) :=
      IPR.load hA (by omega) (b6 j le_rfl hj) (b5 j hj)
    unfold h2q3s7cOdoStep
    refine IEnds.iteL (ICR.eq (IPR.var b3) (IPR.const (n := 1) (by omega))) (fun hc => ?_)
      (fun hc => ?_) (by simp [Expr.cost])
    · -- carry
      have hcar : c % (nmax+1)^j = (nmax+1)^j-1 := by
        by_contra hh; rw [if_neg hh] at hc; norm_num at hc
      rw [if_pos hcar] at hdig
      refine IEnds.iteL (ICR.eq hL (IPR.var k15)) (fun hz => ?_) (fun hz => ?_)
        (by simp [Expr.cost] <;> omega)
      · have hz' : c/(nmax+1)^j % (nmax+1) = nmax := by exact_mod_cast hz
        refine IEnds.storeL (b := dg+j) hA (IPR.const (n := 0) (by omega)) (by omega)
          (by simp [Expr.cost] <;> omega) fun σ3 l3 m3 o3 => ?_
        refine ⟨by rw [l3]; exact h28, fun y h1 h2 => ?_, fun z hz => Set.mem_insert_of_mem _ (b2 hz),
          ?_, fun e he => ?_, fun e he => Set.mem_insert_of_mem _ (b5 e he), fun e h1 h2 => ?_,
          fun z hz => ?_⟩
        · show Function.update σ3.loc 28 ((j : ℤ)+1) y = σ.loc y
          rw [Function.update_of_ne h1, l3]; exact b1 y h1 h2
        · show Function.update σ3.loc 28 ((j : ℤ)+1) 30 = _
          rw [Function.update_of_ne (by decide), l3, b3, if_pos hcar,
            if_pos (hsc.2 ⟨hcar, by rw [hz']; omega⟩)]
        · rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
          · rw [o3 _ (by omega)]; exact b4 e he
          · rw [m3, hdig, hz', Nat.mod_self]
        · rw [o3 _ (by omega)]; exact b6 e (by omega) h2
        · rw [o3 _ (by omega)]; exact b7 z hz
      · have hz' : c/(nmax+1)^j % (nmax+1) ≠ nmax := fun h => hz (by rw [h])
        have hlt : c/(nmax+1)^j % (nmax+1)+1 ≤ nmax := by omega
        refine IEnds.storeI (b := dg+j) hA (IPR.addN hL (IPR.const (n := 1) (by omega))
          (le_trans (by exact_mod_cast hlt) hn)) (by omega) (by simp [Expr.cost] <;> omega)
          fun σ3 l3 m3 o3 => ?_
        refine IEnds.setL (IPR.const (n := 0) (by omega)) (by simp [Expr.cost] <;> omega)
          fun σ4 a4 o4 m4 => ?_
        refine ⟨by rw [o4 28 (by decide), l3]; exact h28, fun y h1 h2 => ?_,
          fun z hz => Set.mem_insert_of_mem _ (b2 hz), ?_, fun e he => ?_,
          fun e he => Set.mem_insert_of_mem _ (b5 e he), fun e h1 h2 => ?_, fun z hz => ?_⟩
        · show Function.update σ4.loc 28 ((j : ℤ)+1) y = σ.loc y
          rw [Function.update_of_ne h1, o4 y h2, l3]; exact b1 y h1 h2
        · show Function.update σ4.loc 28 ((j : ℤ)+1) 30 = _
          rw [Function.update_of_ne (by decide), a4,
            if_neg (fun h => hz' (by have := (hsc.1 h).2; omega))]
          rfl
        · show σ4.mem (dg+e) = _
          rw [m4]
          rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
          · rw [o3 _ (by omega)]; exact b4 e he
          · rw [m3, hdig, Nat.mod_eq_of_lt (show c/(nmax+1)^e % (nmax+1)+1 < nmax+1 by omega)]
        · show σ4.mem (dg+e) = _
          rw [m4, o3 _ (by omega)]; exact b6 e (by omega) h2
        · show σ4.mem z = _
          rw [m4, o3 _ (by omega)]; exact b7 z hz
    · -- no carry
      have hcar : ¬ c % (nmax+1)^j = (nmax+1)^j-1 := by
        intro hh; rw [if_pos hh] at hc; exact hc rfl
      rw [if_neg hcar] at hdig
      refine IEnds.skip ⟨h28, fun y h1 h2 => ?_, b2, ?_, fun e he => ?_, b5, fun e h1 h2 => ?_, b7⟩
      · show Function.update σ2.loc 28 ((j : ℤ)+1) y = σ.loc y
        rw [Function.update_of_ne h1]; exact b1 y h1 h2
      · show Function.update σ2.loc 28 ((j : ℤ)+1) 30 = _
        rw [Function.update_of_ne (by decide), b3, if_neg hcar, if_neg (fun h => hcar (hsc.1 h).1)]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
        · exact b4 e he
        · rw [b6 e le_rfl (by omega), hdig]
      · exact b6 e (by omega) h2
  · rintro σ2 r2 h28 ⟨b1, b2, -, b4, b5, -, b7⟩
    exact ⟨b1, b2, fun e he => ⟨b4 e he, b5 e he⟩, b7⟩
  · rintro j σ2 r2 - - ⟨b1, -⟩
    exact IPR.var (by rw [b1 35 (by decide) (by decide)]; exact h35)

end H2q3s5

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7c: one class code (`valid`, the units of a valid class, the odometer)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp} {hc : D.AnchorsCapped}
  {F T : ℕ}

/-- Cells of unit `j` of partition `τ` (`0` past `F`). -/
def h2q3s7cUC (G : H2MGeom D hc F T) (τ : Fin T) (j : ℕ) : ℕ :=
  if h : j < F then h2Q3SCellsU ((G.fam τ).U ⟨j, h⟩)+h2Q3SCtxW (G.fam τ).L else 0

/-- Time of unit `j` of partition `τ` (`0` past `F`). -/
def h2q3s7cTU (G : H2MGeom D hc F T) (c1 c2 : ℕ) (τ : Fin T) (j : ℕ) : ℕ :=
  if h : j < F then
    c1*((F+1)*((G.fam τ).L+2)+(((G.fam τ).U ⟨j, h⟩).n+((G.fam τ).U ⟨j, h⟩).L+2)^3)+
      c2*h2Q3SUW ((G.fam τ).U ⟨j, h⟩)+60
  else 0

theorem h2q3s7c_sum_mono (g : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    ∑ j ∈ Finset.range a, g j ≤ ∑ j ∈ Finset.range b, g j :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

end

theorem h2q3s7c_blk {a b f F : ℕ} (hf : f < F) (h1 : b*F ≤ a*F+f) (h2 : a*F+f < b*F+F) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · have := Nat.mul_le_mul_right F (show a+1 ≤ b by omega); rw [Nat.succ_mul] at this; omega
  · exact h
  · have := Nat.mul_le_mul_right F (show b+1 ≤ a by omega); rw [Nat.succ_mul] at this; omega

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7c_coder {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {sel : Sel C G}
    {E : H2q3s7cD} {A : H2Q3SAddr} {c1 c2 : ℕ} {σ : State} {r : Set ℤ} {bump code : ℕ}
    (hCl : H2Q3SClassSpec C c1 A P) (hUR : H2Q3SUnitRunSpec c2 A P)
    (hS : Std lim) (hdep : d+6 ≤ lim.depth) (eF : E.F = F) (eT : E.T = T) (hF0 : 0 < F)
    (τ : Fin T) (eL : (G.fam τ).L = E.L) (enm : (G.fam τ).nmax = E.nmax) (hcode : code < E.NC)
    (hG : H2Q3SGlobAt C G sel E.NC σ.mem r E.fr E.dg)
    (hdg : ∀ e, e < F*(E.L+1) → σ.mem (E.dg+e) = ((code/(E.nmax+1)^e % (E.nmax+1) : ℕ) : ℤ) ∧
      ((E.dg+e : ℕ) : ℤ) ∈ r)
    (hUW : ((h2Q3SUnitWord (h2QSites x hp) (G.fam τ).L : ℕ) : ℤ) ≤ lim.word)
    (hOW : ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) (G.fam τ).L : ℕ) : ℤ) ≤ lim.word)
    (hnS : ∀ f, ((G.fam τ).U f).n ≤ h2QSites x hp)
    (hsum : ((∑ f : Fin F, (((G.fam τ).U f).n+1) : ℕ) : ℤ) ≤ lim.word)
    (hR : E.Regs σ.loc) (h24 : σ.loc 24 = (bump : ℤ)) (h25 : σ.loc 25 = (τ.val : ℤ))
    (h26 : σ.loc 26 = (code : ℤ)) (h35 : σ.loc 35 = ((F*(E.L+1) : ℕ) : ℤ))
    (hb : E.top ≤ bump)
    (hbs : bump+∑ j ∈ Finset.range F, h2q3s7cUC G τ j ≤ lim.space)
    (hD : H2q3s7cDone C G sel E.NC E.smpTab E.top ((τ.val*E.NC+code)*F) σ.mem r bump) :
    IEnds lim P d (h2q3s7cCode A.valid A.ctx A.unitRun) σ r
      (c1*((F+1)*((G.fam τ).L+2))+∑ j ∈ Finset.range F, (h2q3s7cTU G c1 c2 τ j+8)+40*(F*(E.L+1))+40)
      fun σ' r' =>
      ∃ bump' : ℕ, (∀ y, y ≠ 24 → y ≠ 27 → y ≠ 28 → y ≠ 30 → y ≠ 31 → y ≠ 32 → y ≠ 33 → y ≠ 34 →
          y ≠ 37 → σ'.loc y = σ.loc y) ∧
        σ'.loc 24 = (bump' : ℤ) ∧ bump ≤ bump' ∧
        bump' ≤ bump+∑ j ∈ Finset.range F, h2q3s7cUC G τ j ∧ r ⊆ r' ∧
        (∀ z, z < bump → (z < E.dg ∨ E.dg+F*(E.L+1) ≤ z) →
          (z < E.smpTab+(τ.val*E.NC+code)*F ∨ E.smpTab+(τ.val*E.NC+code)*F+F ≤ z) →
          σ'.mem z = σ.mem z) ∧
        (∀ e, e < F*(E.L+1) → σ'.mem (E.dg+e) = (((code+1)/(E.nmax+1)^e % (E.nmax+1) : ℕ) : ℤ) ∧
          ((E.dg+e : ℕ) : ℤ) ∈ r') ∧
        H2q3s7cDone C G sel E.NC E.smpTab E.top ((τ.val*E.NC+code)*F+F) σ'.mem r' bump' := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have hT1 : 1 ≤ T := by have := τ.isLt; omega
  have hK : F*(E.L+1) ≤ E.T*E.F*E.L+E.T*E.F := by
    rw [eT, eF]
    have := Nat.mul_le_mul_right (F*(E.L+1)) hT1
    nlinarith
  have hsm : E.smpTab = E.dg+E.T*E.F*E.L+E.T*E.F := rfl
  have hTop : E.top = E.smpTab+E.T*E.F*E.NC := rfl
  have hspace : E.top ≤ lim.space := by
    have := Nat.zero_le (∑ j ∈ Finset.range F, h2q3s7cUC G τ j); omega
  have hGt : H2Q3SGlobAt C G sel E.NC σ.mem r E.fr E.top :=
    h2q3s7c_globAt_frame C hG (fun _ _ => rfl) subset_rfl (by omega)
  have hdgC : ∀ (f : Fin F) (dd : Fin ((G.fam τ).L+1)),
      σ.mem (E.dg+f.val*((G.fam τ).L+1)+dd.val) = ((h2Q3ClsOf (G.fam τ) code f dd : ℕ) : ℤ) := by
    intro f dd
    have hfd : f.val*(E.L+1)+dd.val < F*(E.L+1) := by
      have := h2q3_idx_lt f.isLt (show dd.val < E.L+1 by have := dd.isLt; omega); exact this
    have e1 : E.dg+f.val*((G.fam τ).L+1)+dd.val = E.dg+(f.val*(E.L+1)+dd.val) := by
      generalize dd.val = dv; rw [eL, Nat.add_assoc]
    rw [e1, (hdg _ hfd).1]
    simp only [h2Q3ClsOf, eL, enm]
  have hdgIn : H2Q3SIn r 0 E.top E.dg (F*((G.fam τ).L+1)) := by
    refine ⟨Nat.zero_le _, by rw [eL]; omega, fun i h0 hi => ?_⟩
    have hi' : i.toNat < F*(E.L+1) := by rw [eL] at hi; omega
    have := (hdg i.toNat hi').2
    rw [show (E.dg : ℤ)+i = ((E.dg+i.toNat : ℕ) : ℤ) by push_cast; omega]; exact this
  have l2 := hR.get 2 (z := E.fr) (by decide) rfl
  have l21 := hR.get 21 (z := E.dg) (by decide) rfl
  have l12 := hR.get 12 (z := E.F) (by decide) rfl
  have l15 := hR.get 15 (z := E.nmax) (by decide) rfl
  -- valid
  have hv := (hCl lim (d+1) D hc G sel E.NC σ.mem r E.fr E.top τ code E.dg hGt hspace hcode hdgC hdgIn
    hS (by omega) hUW hOW hnS hsum).1
  unfold h2q3s7cCode
  refine IEnds.callI hv (.cons (IPR.var l2) (.cons (IPR.var h25) (.cons (IPR.var h26)
    (.cons (IPR.var l21) .nil)))) (by omega)
    (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret μ1 r1 ⟨hiff, h01, hμ1, hr1⟩ σ1 a1 o1 m1
  subst hμ1
  have q1 : ∀ y, y ≠ 31 → σ1.loc y = σ.loc y := o1
  have hsumF := h2q3s7c_sum_mono (h2q3s7cUC G τ) (le_refl F)
  -- the common postcondition of both branches
  refine IEnds.iteI (Q₁ := fun σ' r' => ∃ bump' : ℕ,
      (∀ y, y ≠ 24 → y ≠ 27 → y ≠ 32 → y ≠ 33 → y ≠ 34 → y ≠ 37 → σ'.loc y = σ1.loc y) ∧
      σ'.loc 24 = (bump' : ℤ) ∧ bump ≤ bump' ∧ bump' ≤ bump+∑ j ∈ Finset.range F, h2q3s7cUC G τ j ∧
      r1 ⊆ r' ∧
      (∀ z, z < bump → (z < E.smpTab+(τ.val*E.NC+code)*F ∨ E.smpTab+(τ.val*E.NC+code)*F+F ≤ z) →
        σ'.mem z = σ.mem z) ∧
      H2q3s7cDone C G sel E.NC E.smpTab E.top ((τ.val*E.NC+code)*F+F) σ'.mem r' bump')
    (∑ j ∈ Finset.range F, (h2q3s7cTU G c1 c2 τ j+8)+6)
    (ICR.eq (IPR.var a1) (IPR.const (n := 1) (by omega))) (fun ht => ?_) (fun ht => ?_)
    (by simp [Expr.cost]; omega) ?_
  · -- the units
    have hval : (G.fam τ).ValidCls D.anchor (h2Q3ClsOf (G.fam τ) code) := hiff.1 (by exact_mod_cast ht)
    have hsK : E.dg+F*(E.L+1) ≤ E.smpTab+(τ.val*E.NC+code)*F := by omega
    have hFK : F ≤ F*(E.L+1) := Nat.le_mul_of_pos_right _ (by omega)
    have hkF : (τ.val*E.NC+code)*F+F ≤ E.T*E.F*E.NC := by
      have := Nat.mul_le_mul_right F (h2q3_idx_lt τ.isLt hcode)
      rw [Nat.succ_mul] at this
      rw [eT, eF, show T*F*E.NC = T*E.NC*F by ring]; exact this
    refine IEnds.forVar (Q := fun σ' r' => ∃ bump' : ℕ,
        (∀ y, y ≠ 24 → y ≠ 27 → y ≠ 32 → y ≠ 33 → y ≠ 34 → y ≠ 37 → σ'.loc y = σ1.loc y) ∧
        σ'.loc 24 = (bump' : ℤ) ∧ bump ≤ bump' ∧ bump' ≤ bump+∑ j ∈ Finset.range F, h2q3s7cUC G τ j ∧
        r1 ⊆ r' ∧
        (∀ z, z < bump → (z < E.smpTab+(τ.val*E.NC+code)*F ∨ E.smpTab+(τ.val*E.NC+code)*F+F ≤ z) →
          σ'.mem z = σ.mem z) ∧
        H2q3s7cDone C G sel E.NC E.smpTab E.top ((τ.val*E.NC+code)*F+F) σ'.mem r' bump')
      (fun j σ' r' => ∃ bj : ℕ,
        (∀ y, y ≠ 24 → y ≠ 27 → y ≠ 32 → y ≠ 33 → y ≠ 34 → y ≠ 37 → σ'.loc y = σ1.loc y) ∧
        σ'.loc 24 = (bj : ℤ) ∧ bump ≤ bj ∧ bj ≤ bump+∑ i ∈ Finset.range j, h2q3s7cUC G τ i ∧
        r1 ⊆ r' ∧
        (∀ z, z < bump → (z < E.smpTab+(τ.val*E.NC+code)*F ∨ E.smpTab+(τ.val*E.NC+code)*F+j ≤ z) →
          σ'.mem z = σ.mem z) ∧
        H2q3s7cDone C G sel E.NC E.smpTab E.top ((τ.val*E.NC+code)*F+j) σ'.mem r' bj)
      F (h2q3s7cTU G c1 c2 τ)
      ⟨bump, fun y h1 h2 _ _ _ _ => by simp [Function.update_apply, h2],
        by simp [Function.update_apply]; rw [q1 24 (by decide)]; exact h24, le_rfl, by simp,
        subset_rfl, fun z _ _ => by simp [m1], by simp [m1]; exact hD.frame (fun _ _ _ => rfl) (fun _ _ => rfl) hr1 le_rfl⟩
      ?_ ?_ ?_ (cS _ (by omega)) (by
        simp only [Expr.cost]
        rw [show ∑ j ∈ Finset.range F, (1+h2q3s7cTU G c1 c2 τ j+7) =
          ∑ j ∈ Finset.range F, (h2q3s7cTU G c1 c2 τ j+8) from Finset.sum_congr rfl fun j _ => by ring])
    · rintro j σ' r' hj h27 ⟨bj, b1, b2, b3, b4, b5, b6, b7⟩
      have gl : ∀ y, y < 24 → σ'.loc y = σ.loc y := fun y hy => by
        rw [b1 y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), q1 y (by omega)]
      have hR' : E.Regs σ'.loc := hR.frame gl
      have hlow : ∀ z, z < E.smpTab+(τ.val*E.NC+code)*F → σ'.mem z = σ.mem z := fun z hz =>
        b6 z (by omega) (Or.inl hz)
      have hG' : H2Q3SGlobAt C G sel E.NC σ'.mem r' E.fr E.top :=
        h2q3s7c_globAt_frame C hG (fun z hz => hlow z (by omega)) (hr1.trans b5) (by omega)
      have hdg' : ∀ (f : Fin F) (dd : Fin ((G.fam τ).L+1)),
          σ'.mem (E.dg+f.val*((G.fam τ).L+1)+dd.val) = ((h2Q3ClsOf (G.fam τ) code f dd : ℕ) : ℤ) := by
        intro f dd
        have hfd : E.dg+f.val*((G.fam τ).L+1)+dd.val < E.smpTab+(τ.val*E.NC+code)*F := by
          have h1 := h2q3_idx_lt f.isLt dd.isLt
          have h2 : F*((G.fam τ).L+1) = F*(E.L+1) := by rw [eL]
          omega
        rw [hlow _ hfd]; exact hdgC f dd
      have hUCj : h2q3s7cUC G τ j = h2Q3SCellsU ((G.fam τ).U ⟨j, hj⟩)+h2Q3SCtxW E.L := by
        simp [h2q3s7cUC, hj, eL]
      have hsj := h2q3s7c_sum_mono (h2q3s7cUC G τ) (show j+1 ≤ F by omega)
      rw [Finset.sum_range_succ] at hsj
      refine (h2q3s7c_unit hCl hUR hS hdep eF eT τ eL hcode hval ⟨j, hj⟩ hG' hdg'
        (h2q3s7c_in_mono hdgIn (hr1.trans b5) le_rfl) hUW hOW hnS hsum hR' b2
        (by rw [b1 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          q1 25 (by decide)]; exact h25)
        (by rw [b1 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          q1 26 (by decide)]; exact h26) h27 (by omega) (by omega) b7).mono
        (le_of_eq (by simp [h2q3s7cTU, hj])) ?_
      rintro σ'' r'' ⟨b', l', h24', hb1, hb2, hsub, hsame, hDone⟩
      refine ⟨by rw [l' 27 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h27, b',
        fun y h1 h2 h3 h4 h5 h6 => ?_, by simp [Function.update_apply]; exact h24', by omega,
        by rw [Finset.sum_range_succ]; omega, b5.trans hsub, fun z hz1 hz2 => ?_, hDone⟩
      · simp [Function.update_apply, h2]
        rw [l' y h1 h3 h4 h5 h6]; exact b1 y h1 h2 h3 h4 h5 h6
      · show σ''.mem z = σ.mem z
        have hz3 : z < bj := by omega
        have hz4 : z ≠ E.smpTab+((τ.val*E.NC+code)*F+j) := by omega
        rw [hsame z hz3 hz4]; exact b6 z hz1 (by omega)
    · rintro σ' r' h27 ⟨bj, b1, b2, b3, b4, b5, b6, b7⟩
      exact ⟨bj, b1, b2, b3, b4, b5, b6, b7⟩
    · rintro j σ' r' - - ⟨bj, b1, -⟩
      exact IPR.var (by
        rw [b1 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          q1 12 (by decide), l12, eF])
  · -- an invalid code
    have hval : ¬ (G.fam τ).ValidCls D.anchor (h2Q3ClsOf (G.fam τ) code) := fun h =>
      ht (by have := hiff.2 h; exact_mod_cast this)
    refine IEnds.skip ⟨bump, fun y _ _ _ _ _ _ => rfl, by rw [q1 24 (by decide)]; exact h24, le_rfl,
      by omega, subset_rfl, fun z _ _ => by rw [m1], fun τ' c' hv' f' hk' => ?_⟩
    rw [m1]
    rcases Nat.lt_or_ge ((τ'.val*E.NC+h2Q3ClsCode (G.fam τ') c')*F+f'.val) ((τ.val*E.NC+code)*F)
      with hlt | hge
    · exact (hD τ' c' hv' f' hlt).frame (fun _ _ _ => rfl) rfl hr1 le_rfl
    · exfalso
      have e1 := h2q3s7c_blk f'.isLt hge hk'
      have hc' := h2q3s7c_glob_code hG τ' c'
      obtain ⟨e3, e4⟩ := h2q3s7c_idx_inj hc' hcode e1
      obtain rfl : τ' = τ := Fin.ext e3
      have hcls : c' = h2Q3ClsOf (G.fam τ') code := by rw [← e4, h2Q3S_clsOf_code_done]
      subst hcls
      exact hval hv'
  -- the odometer
  rintro σ2 r2 ⟨bump', b1, b2, b3, b4, b5, b6, b7⟩
  have k15 : σ2.loc 15 = (E.nmax : ℤ) := by
    rw [b1 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), q1 15 (by decide)]
    exact l15
  have k21 : σ2.loc 21 = (E.dg : ℤ) := by
    rw [b1 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), q1 21 (by decide)]
    exact l21
  have k35 : σ2.loc 35 = ((F*(E.L+1) : ℕ) : ℤ) := by
    rw [b1 35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), q1 35 (by decide)]
    exact h35
  have hsp2 : E.smpTab+(τ.val*E.NC+code)*F ≥ E.dg+F*(E.L+1) := by omega
  have hnw : (E.nmax : ℤ) ≤ lim.word := by
    obtain ⟨L', nmax', -, -, -, -, -, -, hfam, hNC, -⟩ := hG
    have e1 : nmax' = E.nmax := by rw [← (hfam τ).2, enm]
    have e2 : L' = E.L := by rw [← (hfam τ).1, eL]
    have hF1 : 1 ≤ F := by omega
    have h1 : E.nmax+1 ≤ E.NC := by
      rw [hNC, e1, e2]; exact Nat.le_self_pow (by positivity) _
    have h2 : E.NC ≤ E.T*E.F*E.NC := Nat.le_mul_of_pos_left _ (by rw [eT, eF]; positivity)
    exact cS _ (by omega)
  refine (h2q3s7c_odo (c := code) hS k15 k21 k35 (by omega) hnw fun e he => ⟨?_, b5 (hr1 (hdg e he).2)⟩).mono
    (by simp [Expr.cost]; omega) ?_
  · rw [b6 _ (by omega) (Or.inl (by omega))]; exact (hdg e he).1
  rintro σ3 r3 ⟨c1', c2', c3', c4'⟩
  refine ⟨bump', fun y h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_, by rw [c1' 24 (by decide) (by decide)]; exact b2,
    b3, b4, fun z hz => c2' (b5 (hr1 hz)), fun z hz1 hz2 hz3 => ?_, c3', ?_⟩
  · rw [c1' y h3 h4, b1 y h1 h2 h6 h7 h8 h9, q1 y h5]
  · rw [c4' z hz2]; exact b6 z hz1 hz3
  · refine b7.frame (fun z hz _ => c4' z (Or.inr (by omega))) (fun i _ => c4' _ (Or.inr (by omega)))
      c2' le_rfl

end H2q3s5

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7c: one partition (`dg` reset, all class codes)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7c_taur {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {sel : Sel C G}
    {E : H2q3s7cD} {A : H2Q3SAddr} {c1 c2 : ℕ} {σ : State} {r : Set ℤ} {bump : ℕ}
    (hCl : H2Q3SClassSpec C c1 A P) (hUR : H2Q3SUnitRunSpec c2 A P)
    (hS : Std lim) (hdep : d+6 ≤ lim.depth) (eF : E.F = F) (eT : E.T = T) (hF0 : 0 < F)
    (τ : Fin T) (eL : (G.fam τ).L = E.L) (enm : (G.fam τ).nmax = E.nmax)
    (hG : H2Q3SGlobAt C G sel E.NC σ.mem r E.fr E.dg)
    (hUW : ((h2Q3SUnitWord (h2QSites x hp) (G.fam τ).L : ℕ) : ℤ) ≤ lim.word)
    (hOW : ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) (G.fam τ).L : ℕ) : ℤ) ≤ lim.word)
    (hnS : ∀ f, ((G.fam τ).U f).n ≤ h2QSites x hp)
    (hsum : ((∑ f : Fin F, (((G.fam τ).U f).n+1) : ℕ) : ℤ) ≤ lim.word)
    (hR : E.Regs σ.loc) (h24 : σ.loc 24 = (bump : ℤ)) (h25 : σ.loc 25 = (τ.val : ℤ))
    (hb : E.top ≤ bump)
    (hbs : bump+E.NC*∑ j ∈ Finset.range F, h2q3s7cUC G τ j ≤ lim.space)
    (hD : H2q3s7cDone C G sel E.NC E.smpTab E.top (τ.val*E.NC*F) σ.mem r bump) :
    IEnds lim P d (h2q3s7cTau A.valid A.ctx A.unitRun) σ r
      (13*(F*(E.L+1))+E.NC*(c1*((F+1)*((G.fam τ).L+2))+
        ∑ j ∈ Finset.range F, (h2q3s7cTU G c1 c2 τ j+8)+40*(F*(E.L+1))+48)+20)
      fun σ' r' =>
      ∃ bump' : ℕ, (∀ y, (y < 24 ∨ y = 25) → σ'.loc y = σ.loc y) ∧
        σ'.loc 24 = (bump' : ℤ) ∧ bump ≤ bump' ∧
        bump' ≤ bump+E.NC*∑ j ∈ Finset.range F, h2q3s7cUC G τ j ∧ r ⊆ r' ∧
        (∀ z, z < bump → (z < E.dg ∨ E.dg+F*(E.L+1) ≤ z) →
          (z < E.smpTab+τ.val*E.NC*F ∨ E.smpTab+(τ.val+1)*E.NC*F ≤ z) → σ'.mem z = σ.mem z) ∧
        H2q3s7cDone C G sel E.NC E.smpTab E.top ((τ.val+1)*E.NC*F) σ'.mem r' bump' := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have hT1 : 1 ≤ T := by have := τ.isLt; omega
  have hK : F*(E.L+1) ≤ E.T*E.F*E.L+E.T*E.F := by
    rw [eT, eF]
    have := Nat.mul_le_mul_right (F*(E.L+1)) hT1
    nlinarith
  have hsm : E.smpTab = E.dg+E.T*E.F*E.L+E.T*E.F := rfl
  have hTop : E.top = E.smpTab+E.T*E.F*E.NC := rfl
  have hFL : F*(E.L+1) = F*E.L+F := by ring
  have l12 := hR.get 12 (z := E.F) (by decide) rfl
  have l14 := hR.get 14 (z := E.L) (by decide) rfl
  have l18 := hR.get 18 (z := E.NC) (by decide) rfl
  have l21 := hR.get 21 (z := E.dg) (by decide) rfl
  unfold h2q3s7cTau
  refine IEnds.setI ((IPR.addN (IPR.mulN (IPR.var l12) (IPR.var l14) (cS _ (by rw [eF]; omega)))
    (IPR.var l12) (cS _ (by rw [eF]; omega))).eq (show (((E.F*E.L+E.F : ℕ) : ℤ)) = ((F*(E.L+1) : ℕ) : ℤ)
      by rw [eF]; push_cast; ring)) (by simp [Expr.cost]) fun σ1 a1 o1 m1 => ?_
  have q1 : ∀ y, y ≠ 35 → σ1.loc y = σ.loc y := o1
  have k21 : σ1.loc 21 = (E.dg : ℤ) := by rw [q1 21 (by decide)]; exact l21
  have hspace : E.top ≤ lim.space := by
    have := Nat.zero_le (E.NC*∑ j ∈ Finset.range F, h2q3s7cUC G τ j); omega
  -- reset the odometer
  refine IEnds.thenI (13*(F*(E.L+1))+6) (IEnds.for (Q := fun σ' r' =>
      (∀ y, y ≠ 28 → σ'.loc y = σ1.loc y) ∧ r ⊆ r' ∧
      (∀ e, e < F*(E.L+1) → σ'.mem (E.dg+e) = 0 ∧ ((E.dg+e : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < E.dg ∨ E.dg+F*(E.L+1) ≤ z) → σ'.mem z = σ.mem z)
    (fun j σ' r' => (∀ y, y ≠ 28 → σ'.loc y = σ1.loc y) ∧ r ⊆ r' ∧
      (∀ e, e < j → σ'.mem (E.dg+e) = 0 ∧ ((E.dg+e : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < E.dg ∨ E.dg+j ≤ z) → σ'.mem z = σ.mem z) (F*(E.L+1)) 5
    ⟨fun y hy => by simp [Function.update_apply, hy], subset_rfl, fun e he => by omega,
      fun z _ => by simp [m1]⟩ ?_ ?_ ?_ (cS _ (by omega)) (by simp [Expr.cost]; omega))
    (by simp [Expr.cost]; omega) ?_
  · rintro j σ2 r2 hj h28 ⟨b1, b2, b3, b4⟩
    refine IEnds.storeL (b := E.dg+j) (IPR.addN (IPR.var (by rw [b1 21 (by decide)]; exact k21))
      (IPR.var h28) (cS _ (by omega))) (IPR.const (n := 0) (by omega)) (by omega)
      (by simp [Expr.cost]) fun σ3 l3 m3 o3 => ?_
    refine ⟨by rw [l3]; exact h28, fun y hy => ?_, fun z hz => Set.mem_insert_of_mem _ (b2 hz),
      fun e he => ?_, fun z hz => ?_⟩
    · show Function.update σ3.loc 28 ((j : ℤ)+1) y = σ1.loc y
      rw [Function.update_of_ne hy, l3]; exact b1 y hy
    · rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
      · rw [o3 _ (by omega)]; exact ⟨(b3 e he).1, Set.mem_insert_of_mem _ (b3 e he).2⟩
      · exact ⟨by rw [m3]; rfl, Set.mem_insert _ _⟩
    · rw [o3 _ (by omega)]; exact b4 z (by omega)
  · rintro σ2 r2 - h; exact h
  · rintro j σ2 r2 - - ⟨b1, -⟩
    exact IPR.var (by rw [b1 35 (by decide)]; exact a1)
  rintro σ2 r2 ⟨b1, b2, b3, b4⟩
  have hNC1 : E.NC ≤ E.T*E.F*E.NC := Nat.le_mul_of_pos_left _ (by rw [eT, eF]; positivity)
  have hsτ : E.smpTab+(τ.val+1)*E.NC*F ≤ E.top := by
    have := Nat.mul_le_mul_right (E.NC*F) (show τ.val+1 ≤ T from τ.isLt)
    rw [hTop, eT, eF]; nlinarith
  have k35 : σ2.loc 35 = ((F*(E.L+1) : ℕ) : ℤ) := by rw [b1 35 (by decide)]; exact a1
  refine (IEnds.for (Q := fun σ' r' =>
      ∃ bump' : ℕ, (∀ y, (y < 24 ∨ y = 25) → σ'.loc y = σ.loc y) ∧
        σ'.loc 24 = (bump' : ℤ) ∧ bump ≤ bump' ∧
        bump' ≤ bump+E.NC*∑ j ∈ Finset.range F, h2q3s7cUC G τ j ∧ r ⊆ r' ∧
        (∀ z, z < bump → (z < E.dg ∨ E.dg+F*(E.L+1) ≤ z) →
          (z < E.smpTab+τ.val*E.NC*F ∨ E.smpTab+(τ.val+1)*E.NC*F ≤ z) → σ'.mem z = σ.mem z) ∧
        H2q3s7cDone C G sel E.NC E.smpTab E.top ((τ.val+1)*E.NC*F) σ'.mem r' bump')
    (fun c σ' r' => ∃ bc : ℕ, (∀ y, (y < 24 ∨ y = 25 ∨ y = 35) → σ'.loc y = σ2.loc y) ∧
      σ'.loc 24 = (bc : ℤ) ∧ bump ≤ bc ∧ bc ≤ bump+c*∑ j ∈ Finset.range F, h2q3s7cUC G τ j ∧
      r2 ⊆ r' ∧
      (∀ z, z < bump → (z < E.dg ∨ E.dg+F*(E.L+1) ≤ z) →
        (z < E.smpTab+τ.val*E.NC*F ∨ E.smpTab+τ.val*E.NC*F+c*F ≤ z) → σ'.mem z = σ.mem z) ∧
      (∀ e, e < F*(E.L+1) → σ'.mem (E.dg+e) = ((c/(E.nmax+1)^e % (E.nmax+1) : ℕ) : ℤ) ∧
        ((E.dg+e : ℕ) : ℤ) ∈ r') ∧
      H2q3s7cDone C G sel E.NC E.smpTab E.top ((τ.val*E.NC+c)*F) σ'.mem r' bc)
    E.NC (c1*((F+1)*((G.fam τ).L+2))+∑ j ∈ Finset.range F, (h2q3s7cTU G c1 c2 τ j+8)+
      40*(F*(E.L+1))+40)
    ⟨bump, fun y hy => by
        rcases hy with hy | hy | hy <;> simp [Function.update_apply, show y ≠ 26 by omega],
      by simp [Function.update_apply]; rw [b1 24 (by decide), q1 24 (by decide)]; exact h24, le_rfl,
      by simp, subset_rfl, fun z hz h1 h2 => by simp; exact b4 z h1,
      fun e he => ⟨by simp only; rw [(b3 e he).1]; simp, (b3 e he).2⟩,
      by simp only [Nat.add_zero]
         exact hD.frame (fun z hz _ => by rw [b4 z (Or.inr (by omega))])
           (fun i _ => by rw [b4 _ (Or.inr (by omega))]) b2 le_rfl⟩ ?_ ?_ ?_
    (cS _ (by omega)) le_rfl).mono (by
      simp only [Expr.cost]
      have : E.NC*(1+(c1*((F+1)*((G.fam τ).L+2))+∑ j ∈ Finset.range F, (h2q3s7cTU G c1 c2 τ j+8)+
        40*(F*(E.L+1))+40)+7) = E.NC*(c1*((F+1)*((G.fam τ).L+2))+
        ∑ j ∈ Finset.range F, (h2q3s7cTU G c1 c2 τ j+8)+40*(F*(E.L+1))+48) := by ring
      omega) fun _ _ h => h
  · rintro c σ' r' hc h26 ⟨bc, c1', c2', c3', c4', c5', c6', c7', c8'⟩
    have gl : ∀ y, y < 24 → σ'.loc y = σ.loc y := fun y hy => by
      rw [c1' y (Or.inl hy), b1 y (by omega), q1 y (by omega)]
    have hR' : E.Regs σ'.loc := hR.frame gl
    have hG' : H2Q3SGlobAt C G sel E.NC σ'.mem r' E.fr E.dg :=
      h2q3s7c_globAt_frame C hG (fun z hz => c6' z (by omega) (Or.inl hz) (Or.inl (by omega)))
        (b2.trans c5') le_rfl
    have hrow := Nat.mul_le_mul_right (∑ j ∈ Finset.range F, h2q3s7cUC G τ j) (show c+1 ≤ E.NC by omega)
    rw [Nat.succ_mul] at hrow
    refine (h2q3s7c_coder hCl hUR hS hdep eF eT hF0 τ eL enm hc hG' c7' hUW hOW hnS hsum hR' c2'
      (by rw [c1' 25 (Or.inr (Or.inl rfl)), b1 25 (by decide), q1 25 (by decide)]; exact h25) h26
      (by rw [c1' 35 (Or.inr (Or.inr rfl))]; exact k35) (by omega) (by omega) c8').mono le_rfl ?_
    rintro σ'' r'' ⟨b', l', h24', hb1, hb2, hsub, hsame, hdig', hDone⟩
    have e1 : (τ.val*E.NC+c)*F = τ.val*E.NC*F+c*F := by ring
    have e2 : (c+1)*F = c*F+F := by ring
    refine ⟨by rw [l' 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]; exact h26, b', fun y hy => ?_, by simp [Function.update_apply]; exact h24',
      by omega, by rw [Nat.succ_mul]; omega, c5'.trans hsub, fun z hz h1 h2 => ?_,
      fun e he => by simp; exact hdig' e he, ?_⟩
    · simp [Function.update_apply, show y ≠ 26 by omega]
      rw [l' y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)]
      exact c1' y hy
    · show σ''.mem z = σ.mem z
      rw [hsame z (by omega) h1 (by omega)]; exact c6' z hz h1 (by omega)
    · show H2q3s7cDone C G sel E.NC E.smpTab E.top ((τ.val*E.NC+(c+1))*F) σ''.mem r'' b'
      rw [show (τ.val*E.NC+(c+1))*F = (τ.val*E.NC+c)*F+F by ring]; exact hDone
  · rintro σ' r' h26 ⟨bc, c1', c2', c3', c4', c5', c6', c7', c8'⟩
    refine ⟨bc, fun y hy => ?_, c2', c3', c4', b2.trans c5', fun z hz h1 h2 => c6' z hz h1 (by
      rw [show (τ.val+1)*E.NC*F = τ.val*E.NC*F+E.NC*F by ring] at h2; omega), ?_⟩
    · rcases hy with hy | rfl
      · rw [c1' y (Or.inl hy), b1 y (by omega), q1 y (by omega)]
      · rw [c1' 25 (Or.inr (Or.inl rfl)), b1 25 (by decide), q1 25 (by decide)]
    · rw [show (τ.val+1)*E.NC*F = (τ.val*E.NC+E.NC)*F by ring]; exact c8'
  · rintro c σ' r' - - ⟨bc, c1', -⟩
    exact IPR.var (by rw [c1' 18 (Or.inl (by decide)), b1 18 (by decide), q1 18 (by decide)]; exact l18)

end H2q3s5

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7c: the loop over the partitions
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp} {hc : D.AnchorsCapped}
  {F T : ℕ}

/-- Cells of partition `τ` per class code. -/
def h2q3s7cRowC (G : H2MGeom D hc F T) (τ : ℕ) : ℕ :=
  if h : τ < T then ∑ j ∈ Finset.range F, h2q3s7cUC G ⟨τ, h⟩ j else 0

/-- Time of partition `τ`. -/
def h2q3s7cTT (G : H2MGeom D hc F T) (E : H2q3s7cD) (c1 c2 : ℕ) (τ : ℕ) : ℕ :=
  if h : τ < T then
    13*(F*(E.L+1))+E.NC*(c1*((F+1)*((G.fam ⟨τ, h⟩).L+2))+
      ∑ j ∈ Finset.range F, (h2q3s7cTU G c1 c2 ⟨τ, h⟩ j+8)+40*(F*(E.L+1))+48)+20
  else 0

end

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7c_main {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {sel : Sel C G}
    {E : H2q3s7cD} {A : H2Q3SAddr} {c1 c2 : ℕ} {σ : State} {r : Set ℤ}
    (hCl : H2Q3SClassSpec C c1 A P) (hUR : H2Q3SUnitRunSpec c2 A P)
    (hS : Std lim) (hdep : d+6 ≤ lim.depth) (eF : E.F = F) (eT : E.T = T) (hF0 : 0 < F)
    (eL : ∀ τ, (G.fam τ).L = E.L) (enm : ∀ τ, (G.fam τ).nmax = E.nmax)
    (hG : 0 < T → H2Q3SGlobAt C G sel E.NC σ.mem r E.fr E.dg)
    (hUW : 0 < T → ((h2Q3SUnitWord (h2QSites x hp) E.L : ℕ) : ℤ) ≤ lim.word)
    (hOW : 0 < T → ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) E.L : ℕ) : ℤ) ≤ lim.word)
    (hnS : ∀ τ f, ((G.fam τ).U f).n ≤ h2QSites x hp)
    (hsum : ∀ τ, ((∑ f : Fin F, (((G.fam τ).U f).n+1) : ℕ) : ℤ) ≤ lim.word)
    (hR : E.Regs σ.loc) (h24 : σ.loc 24 = (E.top : ℤ))
    (hspace : E.top+∑ t ∈ Finset.range T, E.NC*h2q3s7cRowC G t ≤ lim.space) :
    IEnds lim P d (Stmt.for 25 (v 13) (h2q3s7cTau A.valid A.ctx A.unitRun)) σ r
      (∑ t ∈ Finset.range T, (h2q3s7cTT G E c1 c2 t+8)+6) fun σ' r' =>
      ∃ bump' : ℕ, (∀ y, y < 24 → σ'.loc y = σ.loc y) ∧ σ'.loc 24 = (bump' : ℤ) ∧ E.top ≤ bump' ∧
        bump' ≤ E.top+∑ t ∈ Finset.range T, E.NC*h2q3s7cRowC G t ∧ r ⊆ r' ∧
        (∀ z, z < E.dg → σ'.mem z = σ.mem z) ∧
        H2q3s7cDone C G sel E.NC E.smpTab E.top (T*E.NC*F) σ'.mem r' bump' := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have hTop : E.top = E.smpTab+E.T*E.F*E.NC := rfl
  have hsm : E.smpTab = E.dg+E.T*E.F*E.L+E.T*E.F := rfl
  have hTF : T ≤ E.top := by
    rcases Nat.eq_zero_or_pos T with h | h
    · omega
    · have : T ≤ E.T*E.F := by rw [eT, eF]; exact Nat.le_mul_of_pos_right _ hF0
      omega
  refine IEnds.forVar (fun t σ' r' => ∃ bt : ℕ, (∀ y, y < 24 → σ'.loc y = σ.loc y) ∧
      σ'.loc 24 = (bt : ℤ) ∧ E.top ≤ bt ∧ bt ≤ E.top+∑ i ∈ Finset.range t, E.NC*h2q3s7cRowC G i ∧
      r ⊆ r' ∧ (∀ z, z < E.dg → σ'.mem z = σ.mem z) ∧
      H2q3s7cDone C G sel E.NC E.smpTab E.top (t*E.NC*F) σ'.mem r' bt)
    T (fun t => h2q3s7cTT G E c1 c2 t)
    ⟨E.top, fun y hy => by simp [Function.update_apply, show y ≠ 25 by omega],
      by simp [Function.update_apply]; exact h24, le_rfl, by simp, subset_rfl, fun z _ => rfl,
      fun τ c _ f hk => by simp at hk⟩ ?_ ?_ ?_ (cS _ (by omega))
    (by simp only [Expr.cost]
        rw [show ∑ t ∈ Finset.range T, (1+h2q3s7cTT G E c1 c2 t+7) =
          ∑ t ∈ Finset.range T, (h2q3s7cTT G E c1 c2 t+8) from Finset.sum_congr rfl fun j _ => by ring])
  · rintro t σ' r' ht h25 ⟨bt, b1, b2, b3, b4, b5, b6, b7⟩
    have hT0 : 0 < T := by omega
    set τ : Fin T := ⟨t, ht⟩ with hτ
    have hR' : E.Regs σ'.loc := hR.frame b1
    have hG' : H2Q3SGlobAt C G sel E.NC σ'.mem r' E.fr E.dg :=
      h2q3s7c_globAt_frame C (hG hT0) (fun z hz => b6 z hz) b5 le_rfl
    have hrow : h2q3s7cRowC G t = ∑ j ∈ Finset.range F, h2q3s7cUC G τ j := by
      simp [h2q3s7cRowC, ht, hτ]
    have hsj := h2q3s7c_sum_mono (fun i => E.NC*h2q3s7cRowC G i) (show t+1 ≤ T by omega)
    rw [Finset.sum_range_succ] at hsj
    simp only at hsj
    refine (h2q3s7c_taur hCl hUR hS hdep eF eT hF0 τ (eL τ) (enm τ) hG'
      (by rw [eL τ]; exact hUW hT0) (by rw [eL τ]; exact hOW hT0) (hnS τ) (hsum τ) hR' b2 h25 b3
      (by rw [← hrow]; omega) (by simpa using b7)).mono (le_of_eq (by simp [h2q3s7cTT, ht, hτ])) ?_
    rintro σ'' r'' ⟨b', l', h24', hb1, hb2, hsub, hsame, hDone⟩
    have k24 : Function.update σ''.loc 25 ((t : ℤ)+1) 24 = (b' : ℤ) := by
      simp [Function.update_apply]; exact h24'
    refine ⟨by rw [l' 25 (Or.inr rfl)]; exact h25, b', fun y hy => ?_, k24, by omega, by rw [Finset.sum_range_succ, hrow]; omega, b5.trans hsub,
      fun z hz => ?_, by simpa using hDone⟩
    · simp [Function.update_apply, show y ≠ 25 by omega]
      rw [l' y (Or.inl hy)]; exact b1 y hy
    · show σ''.mem z = σ.mem z
      rw [hsame z (by omega) (Or.inl hz) (Or.inl (by omega))]; exact b6 z hz
  · rintro σ' r' h25 h; exact h
  · rintro t σ' r' - - ⟨bt, b1, -⟩
    exact IPR.var (by rw [b1 13 (by decide)]; exact (hR.get 13 (z := E.T) (by decide) rfl).trans (by rw [eT]))

end H2q3s5

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7c: the unit-size table and the zeroed `smpTab`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

theorem h2q3s7c_sites_succ (i : ℕ) (row : ℕ → ℤ) (f : ℕ) :
    (h2MUnitSites (i+1) row f).length =
      (h2MUnitSites i row f).length+(if row i = (f : ℤ) then 1 else 0) := by
  unfold h2MUnitSites
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : row i = (f : ℤ) <;> simp [h]

theorem h2q3s7c_sites_le (i : ℕ) (row : ℕ → ℤ) (f : ℕ) : (h2MUnitSites i row f).length ≤ i := by
  unfold h2MUnitSites
  exact (List.length_filter_le _ _).trans (by simp)

theorem h2q3s7c_sites_congr (n : ℕ) (row row' : ℕ → ℤ) (f : ℕ) (h : ∀ i, i < n → row i = row' i) :
    h2MUnitSites n row f = h2MUnitSites n row' f := by
  unfold h2MUnitSites
  exact List.filter_congr fun i hi => by simp at hi; rw [h i hi]

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7c_row {E : H2q3s7cD} {σ : State} {r : Set ℤ} {τ : ℕ} (hS : Std lim)
    (hR : E.Regs σ.loc) (h25 : σ.loc 25 = (τ : ℤ)) (hτ : τ < E.T) (hsp : E.top ≤ lim.space)
    (hpart : E.partTab+E.T*E.nI ≤ E.fr)
    (hpl : ∀ i, i < E.nI → ((E.partTab+τ*E.nI+i : ℕ) : ℤ) ∈ r)
    (hpv : ∀ i, i < E.nI → ∃ f, f < E.F ∧ σ.mem (E.partTab+τ*E.nI+i) = (f : ℤ)) :
    IEnds lim P d h2q3s7cCountRow σ r (20*E.F+40*E.nI+30) fun σ' r' =>
      E.Regs σ'.loc ∧ σ'.loc 25 = (τ : ℤ) ∧ r ⊆ r' ∧
      (∀ f, f < E.F → σ'.mem (E.nTab+τ*E.F+f) =
          ((h2MUnitSites E.nI (fun i => σ.mem (E.partTab+τ*E.nI+i)) f).length : ℤ) ∧
        ((E.nTab+τ*E.F+f : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < E.nTab+τ*E.F ∨ E.nTab+τ*E.F+E.F ≤ z) → σ'.mem z = σ.mem z := by
  have hw := hS.const_le
  have hsp' := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp'
  have htop := hsp
  rw [E.top_eq] at htop
  have hnT : E.nTab = E.fr+10 := rfl
  have hτF : τ*E.F+E.F ≤ E.T*E.F := by
    have := Nat.mul_le_mul_right E.F (show τ+1 ≤ E.T by omega); rw [Nat.succ_mul] at this; exact this
  have hτn : τ*E.nI+E.nI ≤ E.T*E.nI := by
    have := Nat.mul_le_mul_right E.nI (show τ+1 ≤ E.T by omega); rw [Nat.succ_mul] at this; exact this
  have l12 : σ.loc 12 = (E.F : ℤ) := hR.get 12 (by decide) rfl
  have l11 : σ.loc 11 = (E.nI : ℤ) := hR.get 11 (by decide) rfl
  have l16 : σ.loc 16 = (E.partTab : ℤ) := hR.get 16 (by decide) rfl
  have l20 : σ.loc 20 = (E.nTab : ℤ) := hR.get 20 (by decide) rfl
  unfold h2q3s7cCountRow
  refine IEnds.setI (IPR.mulN (IPR.var h25) (IPR.var l12) (cS _ (by omega)))
    (by simp [Expr.cost]) fun σ1 a1 o1 m1 => ?_
  have q1 : ∀ y, y ≠ 36 → σ1.loc y = σ.loc y := o1
  -- zero the row
  refine IEnds.thenI (15*E.F+6) (IEnds.for (Q := fun σ' r' =>
      (∀ y, y ≠ 36 → y ≠ 27 → σ'.loc y = σ.loc y) ∧
      σ'.loc 36 = ((τ*E.F : ℕ) : ℤ) ∧ r ⊆ r' ∧
      (∀ f, f < E.F → σ'.mem (E.nTab+τ*E.F+f) = 0 ∧ ((E.nTab+τ*E.F+f : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < E.nTab+τ*E.F ∨ E.nTab+τ*E.F+E.F ≤ z) → σ'.mem z = σ.mem z) (fun j σ' r' => (∀ y, y ≠ 36 → y ≠ 27 → σ'.loc y = σ.loc y) ∧
      σ'.loc 36 = ((τ*E.F : ℕ) : ℤ) ∧ r ⊆ r' ∧
      (∀ f, f < j → σ'.mem (E.nTab+τ*E.F+f) = 0 ∧ ((E.nTab+τ*E.F+f : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < E.nTab+τ*E.F ∨ E.nTab+τ*E.F+j ≤ z) → σ'.mem z = σ.mem z) E.F 7
    ⟨fun y h1 h2 => by simp [Function.update_apply, h2]; exact q1 y h1, by simp [a1],
      subset_rfl, fun f hf => by omega, fun z _ => by simp [m1]⟩ ?_ ?_ ?_ (cS _ (by omega))
    (by simp [Expr.cost]; omega)) (by simp [Expr.cost]; omega) ?_
  · rintro j σ2 r2 hj h27 ⟨b1, b2, b3, b4, b5⟩
    refine IEnds.storeL (b := E.nTab+τ*E.F+j) (IPR.addN (IPR.addN
      (IPR.var (by rw [b1 20 (by decide) (by decide)]; exact l20)) (IPR.var b2) (cS _ (by omega)))
      (IPR.var h27) (cS _ (by omega))) (IPR.const (n := 0) (by omega)) (by omega)
      (by simp [Expr.cost]) fun σ3 l3 m3 o3 => ?_
    refine ⟨by rw [l3]; exact h27, fun y h1 h2 => ?_, ?_, fun z hz => ?_, fun f hf => ?_, fun z hz => ?_⟩
    · simp [Function.update_apply, h2, l3]; exact b1 y h1 h2
    · simp [Function.update_apply, l3]; exact b2
    · exact Set.mem_insert_of_mem _ (b3 hz)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hf with hf | rfl
      · rw [o3 _ (by omega)]
        exact ⟨(b4 f hf).1, Set.mem_insert_of_mem _ (b4 f hf).2⟩
      · exact ⟨by rw [m3]; rfl, Set.mem_insert _ _⟩
    · rw [o3 _ (by omega)]; exact b5 z (by omega)
  · rintro σ2 r2 - h; exact h
  · rintro j σ2 r2 - - ⟨b1, -⟩
    exact IPR.var (by rw [b1 12 (by decide) (by decide)]; exact l12)
  rintro σ2 r2 ⟨b1, b2, b3, b4, b5⟩
  -- count
  have hrow : ∀ (mem : ℕ → ℤ), (∀ z, (z < E.nTab+τ*E.F ∨ E.nTab+τ*E.F+E.F ≤ z) → mem z = σ.mem z) →
      ∀ i, i < E.nI → mem (E.partTab+τ*E.nI+i) = σ.mem (E.partTab+τ*E.nI+i) := fun mem h i hi =>
    h _ (Or.inl (by omega))
  refine (IEnds.for (fun j σ' r' => (∀ y, y ≠ 36 → y ≠ 27 → y ≠ 28 → y ≠ 29 → σ'.loc y = σ.loc y) ∧
      σ'.loc 36 = ((τ*E.F : ℕ) : ℤ) ∧ r ⊆ r' ∧
      (∀ f, f < E.F → σ'.mem (E.nTab+τ*E.F+f) =
          ((h2MUnitSites j (fun i => σ.mem (E.partTab+τ*E.nI+i)) f).length : ℤ) ∧
        ((E.nTab+τ*E.F+f : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < E.nTab+τ*E.F ∨ E.nTab+τ*E.F+E.F ≤ z) → σ'.mem z = σ.mem z) E.nI 25
    ⟨fun y h1 h2 h3 h4 => by simp [Function.update_apply, h3]; exact b1 y h1 h2,
      by simp [Function.update_apply, b2], b3,
      fun f hf => ⟨by rw [(b4 f hf).1]; simp [h2MUnitSites], (b4 f hf).2⟩, b5⟩ ?_ ?_ ?_ (cS _ (by omega))
    le_rfl).mono (by simp [Expr.cost]; omega) fun _ _ h => h
  · rintro j σ3 r3 hj h28 ⟨c1, c2, c3, c4, c5⟩
    have k25 : σ3.loc 25 = (τ : ℤ) := by rw [c1 25 (by decide) (by decide) (by decide) (by decide)]; exact h25
    have k11 : σ3.loc 11 = (E.nI : ℤ) := by rw [c1 11 (by decide) (by decide) (by decide) (by decide)]; exact l11
    have k16 : σ3.loc 16 = (E.partTab : ℤ) := by
      rw [c1 16 (by decide) (by decide) (by decide) (by decide)]; exact l16
    have k20 : σ3.loc 20 = (E.nTab : ℤ) := by
      rw [c1 20 (by decide) (by decide) (by decide) (by decide)]; exact l20
    obtain ⟨f0, hf0, hv0⟩ := hpv j hj
    refine IEnds.setI (IPR.load (z := E.partTab+τ*E.nI+j) (w := (f0 : ℤ))
      (IPR.addN (IPR.addN (IPR.var k16) (IPR.mulN (IPR.var k25) (IPR.var k11) (cS _ (by omega)))
        (cS _ (by omega))) (IPR.var h28) (cS _ (by omega))) (by omega)
      (by rw [hrow _ c5 j hj]; exact hv0) (c3 (hpl j hj))) (by simp [Expr.cost]) fun σ4 a4 o4 m4 => ?_
    have cnt := c4 f0 hf0
    have hcl : (h2MUnitSites j (fun i => σ.mem (E.partTab+τ*E.nI+i)) f0).length+1 ≤ E.nI := by
      have := h2q3s7c_sites_le j (fun i => σ.mem (E.partTab+τ*E.nI+i)) f0; omega
    have hnI : E.nI ≤ lim.space := by omega
    refine IEnds.storeL (b := E.nTab+τ*E.F+f0) (IPR.addN (IPR.addN
      (IPR.var (by rw [o4 20 (by decide)]; exact k20)) (IPR.var (by rw [o4 36 (by decide)]; exact c2))
      (cS _ (by omega))) (IPR.var a4) (cS _ (by omega)))
      (IPR.addN (IPR.load (z := E.nTab+τ*E.F+f0) (IPR.addN (IPR.addN
        (IPR.var (by rw [o4 20 (by decide)]; exact k20)) (IPR.var (by rw [o4 36 (by decide)]; exact c2))
        (cS _ (by omega))) (IPR.var a4) (cS _ (by omega))) (by omega) (by rw [m4]; exact cnt.1) cnt.2)
        (IPR.const (n := 1) (by omega)) (cS _ (by omega)))
      (by omega) (by simp [Expr.cost]) fun σ5 l5 m5 o5 => ?_
    refine ⟨by rw [l5, o4 28 (by decide)]; exact h28, fun y h1 h2 h3 h4 => ?_, ?_, fun z hz => ?_,
      fun f hf => ?_, fun z hz => ?_⟩
    · simp [Function.update_apply, h3, l5]; rw [o4 y h4]; exact c1 y h1 h2 h3 h4
    · simp [Function.update_apply, l5]; rw [o4 36 (by decide)]; exact c2
    · exact Set.mem_insert_of_mem _ (c3 hz)
    · have hs := h2q3s7c_sites_succ j (fun i => σ.mem (E.partTab+τ*E.nI+i)) f
      rw [hs]
      by_cases hff : f = f0
      · subst hff
        rw [ite_cond_eq_true _ _ (eq_true hv0)]
        refine ⟨by rw [m5], Set.mem_insert _ _⟩
      · have hne : σ.mem (E.partTab+τ*E.nI+j) ≠ (f : ℤ) := by
          rw [hv0]; exact_mod_cast hff ∘ Eq.symm
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne), Nat.add_zero, o5 _ (by omega), m4]
        exact ⟨(c4 f hf).1, Set.mem_insert_of_mem _ (c4 f hf).2⟩
    · rw [o5 _ (by omega), m4]; exact c5 z hz
  · rintro σ3 r3 h28 ⟨c1, c2, c3, c4, c5⟩
    refine ⟨fun y hy => ?_, by rw [c1 25 (by decide) (by decide) (by decide) (by decide)]; exact h25, c3,
      c4, c5⟩
    rw [c1 y (by omega) (by omega) (by omega) (by omega)]; exact hR y hy
  · rintro j σ3 r3 - - ⟨c1, -⟩
    exact IPR.var (by rw [c1 11 (by decide) (by decide) (by decide) (by decide)]; exact l11)

theorem h2q3s7c_count {E : H2q3s7cD} {σ : State} {r : Set ℤ} (hS : Std lim)
    (hR : E.Regs σ.loc) (hsp : E.top ≤ lim.space) (hpart : E.partTab+E.T*E.nI ≤ E.fr)
    (hT : E.T ≤ E.fr)
    (hpl : ∀ τ, τ < E.T → ∀ i, i < E.nI → ((E.partTab+τ*E.nI+i : ℕ) : ℤ) ∈ r)
    (hpv : ∀ τ, τ < E.T → ∀ i, i < E.nI → ∃ f, f < E.F ∧ σ.mem (E.partTab+τ*E.nI+i) = (f : ℤ)) :
    IEnds lim P d h2q3s7cCount σ r (E.T*(20*E.F+40*E.nI+38)+13*(E.T*E.F*E.NC)+30) fun σ' r' =>
      E.Regs σ'.loc ∧ r ⊆ r' ∧
      (∀ τ, τ < E.T → ∀ f, f < E.F → σ'.mem (E.nTab+τ*E.F+f) =
          ((h2MUnitSites E.nI (fun i => σ.mem (E.partTab+τ*E.nI+i)) f).length : ℤ) ∧
        ((E.nTab+τ*E.F+f : ℕ) : ℤ) ∈ r') ∧
      (∀ i, i < E.T*E.F*E.NC → σ'.mem (E.smpTab+i) = 0 ∧ ((E.smpTab+i : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < E.nTab ∨ (E.nTab+E.T*E.F ≤ z ∧ z < E.smpTab) ∨ E.top ≤ z) → σ'.mem z = σ.mem z := by
  have hw := hS.const_le
  have hsp' := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp'
  have htop := hsp
  rw [E.top_eq] at htop
  have hnT : E.nTab = E.fr+10 := rfl
  have hsT : E.smpTab = E.fr+10+E.T*E.F+E.T*E.F*E.L+E.T*E.F := by
    unfold H2q3s7cD.smpTab H2q3s7cD.dg H2q3s7cD.nTab; ring
  have hTop : E.top = E.smpTab+E.T*E.F*E.NC := rfl
  unfold h2q3s7cCount
  refine IEnds.thenI (E.T*(20*E.F+40*E.nI+38)+6) (IEnds.for (Q := fun σ' r' =>
      E.Regs σ'.loc ∧ r ⊆ r' ∧
      (∀ τ, τ < E.T → ∀ f, f < E.F → σ'.mem (E.nTab+τ*E.F+f) =
          ((h2MUnitSites E.nI (fun i => σ.mem (E.partTab+τ*E.nI+i)) f).length : ℤ) ∧
        ((E.nTab+τ*E.F+f : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < E.nTab ∨ E.nTab+E.T*E.F ≤ z) → σ'.mem z = σ.mem z)
    (fun j σ' r' => E.Regs σ'.loc ∧ r ⊆ r' ∧
      (∀ τ, τ < j → ∀ f, f < E.F → σ'.mem (E.nTab+τ*E.F+f) =
          ((h2MUnitSites E.nI (fun i => σ.mem (E.partTab+τ*E.nI+i)) f).length : ℤ) ∧
        ((E.nTab+τ*E.F+f : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < E.nTab ∨ E.nTab+j*E.F ≤ z) → σ'.mem z = σ.mem z) E.T (20*E.F+40*E.nI+30)
    ⟨hR.upd (by decide) _, subset_rfl, fun τ hτ => by omega, fun z _ => rfl⟩ ?_ ?_ ?_
    (cS _ (by omega)) (by simp [Expr.cost]; ring_nf; omega)) (by simp [Expr.cost]; omega) ?_
  · rintro j σ1 r1 hj h25 ⟨b1, b2, b3, b4⟩
    have hjF : j*E.F+E.F ≤ E.T*E.F := by
      have := Nat.mul_le_mul_right E.F (show j+1 ≤ E.T by omega); rw [Nat.succ_mul] at this; exact this
    have hjn : j*E.nI+E.nI ≤ E.T*E.nI := by
      have := Nat.mul_le_mul_right E.nI (show j+1 ≤ E.T by omega); rw [Nat.succ_mul] at this; exact this
    have hpm : ∀ i, i < E.nI → σ1.mem (E.partTab+j*E.nI+i) = σ.mem (E.partTab+j*E.nI+i) :=
      fun i hi => b4 _ (Or.inl (by omega))
    refine (h2q3s7c_row hS b1 h25 hj hsp hpart (fun i hi => b2 (hpl j hj i hi))
      (fun i hi => by rw [hpm i hi]; exact hpv j hj i hi)).mono le_rfl ?_
    rintro σ2 r2 ⟨c1, c2, c3, c4, c5⟩
    refine ⟨c2, (c1.upd (by decide) _), b2.trans c3, fun τ hτ f hf => ?_, fun z hz => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hτ with hτ | rfl
      · have := Nat.mul_le_mul_right E.F (show τ+1 ≤ j by omega); rw [Nat.succ_mul] at this
        rw [c5 _ (Or.inl (by omega))]
        exact ⟨(b3 τ hτ f hf).1, c3 (b3 τ hτ f hf).2⟩
      · rw [(c4 f hf).1, h2q3s7c_sites_congr _ _ _ _ hpm]
        exact ⟨rfl, (c4 f hf).2⟩
    · rw [c5 _ (by rw [Nat.succ_mul] at hz; omega)]; exact b4 z (by rw [Nat.succ_mul] at hz; omega)
  · rintro σ1 r1 - h; exact h
  · rintro j σ1 r1 - - ⟨b1, -⟩
    exact IPR.var (b1.get 13 (by decide) rfl)
  rintro σ1 r1 ⟨b1, b2, b3, b4⟩
  have hTF : E.T*E.F ≤ lim.space := by omega
  refine IEnds.setI (IPR.mulN (IPR.mulN (IPR.var (b1.get 13 (z := E.T) (by decide) rfl))
    (IPR.var (b1.get 12 (z := E.F) (by decide) rfl)) (cS _ hTF)) (IPR.var (b1.get 18 (z := E.NC) (by decide) rfl))
    (cS _ (by omega))) (by simp [Expr.cost]; omega) fun σ2 a2 o2 m2 => ?_
  have k22 : σ2.loc 22 = (E.smpTab : ℤ) := by rw [o2 22 (by decide)]; exact b1.get 22 (by decide) rfl
  refine (IEnds.for (Q := fun σ' r' => E.Regs σ'.loc ∧ r ⊆ r' ∧
      (∀ τ, τ < E.T → ∀ f, f < E.F → σ'.mem (E.nTab+τ*E.F+f) =
          ((h2MUnitSites E.nI (fun i => σ.mem (E.partTab+τ*E.nI+i)) f).length : ℤ) ∧
        ((E.nTab+τ*E.F+f : ℕ) : ℤ) ∈ r') ∧
      (∀ i, i < E.T*E.F*E.NC → σ'.mem (E.smpTab+i) = 0 ∧ ((E.smpTab+i : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < E.nTab ∨ (E.nTab+E.T*E.F ≤ z ∧ z < E.smpTab) ∨ E.top ≤ z) → σ'.mem z = σ.mem z)
    (fun j σ' r' => (∀ y, y ≠ 28 → σ'.loc y = σ2.loc y) ∧ r ⊆ r' ∧
      (∀ τ, τ < E.T → ∀ f, f < E.F → σ'.mem (E.nTab+τ*E.F+f) =
          ((h2MUnitSites E.nI (fun i => σ.mem (E.partTab+τ*E.nI+i)) f).length : ℤ) ∧
        ((E.nTab+τ*E.F+f : ℕ) : ℤ) ∈ r') ∧
      (∀ i, i < j → σ'.mem (E.smpTab+i) = 0 ∧ ((E.smpTab+i : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < E.nTab ∨ (E.nTab+E.T*E.F ≤ z ∧ z < E.smpTab) ∨ E.smpTab+j ≤ z) → σ'.mem z = σ.mem z)
    (E.T*E.F*E.NC) 5
    ⟨fun y hy => by simp [Function.update_apply, hy], b2, fun τ hτ f hf => by rw [m2]; exact b3 τ hτ f hf,
      fun i hi => by omega, fun z hz => by rw [m2]; exact b4 z (by omega)⟩ ?_ ?_ ?_
    (cS _ (by omega)) le_rfl).mono (by simp [Expr.cost]; omega) fun _ _ h => h
  · rintro j σ3 r3 hj h28 ⟨c1, c2, c3, c4, c5⟩
    refine IEnds.storeL (b := E.smpTab+j) (IPR.addN (IPR.var (by rw [c1 22 (by decide)]; exact k22))
      (IPR.var h28) (cS _ (by omega))) (IPR.const (n := 0) (by omega)) (by omega)
      (by simp [Expr.cost]) fun σ4 l4 m4 o4 => ?_
    refine ⟨by rw [l4]; exact h28, fun y hy => ?_, fun z hz => Set.mem_insert_of_mem _ (c2 hz),
      fun τ hτ f hf => ?_, fun i hi => ?_, fun z hz => ?_⟩
    · simp [Function.update_apply, hy, l4]; exact c1 y hy
    · have := Nat.mul_le_mul_right E.F (show τ+1 ≤ E.T by omega); rw [Nat.succ_mul] at this
      rw [o4 _ (by omega)]; exact ⟨(c3 τ hτ f hf).1, Set.mem_insert_of_mem _ (c3 τ hτ f hf).2⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [o4 _ (by omega)]; exact ⟨(c4 i hi).1, Set.mem_insert_of_mem _ (c4 i hi).2⟩
      · exact ⟨by rw [m4]; rfl, Set.mem_insert _ _⟩
    · rw [o4 _ (by omega)]; exact c5 z (by omega)
  · rintro σ3 r3 h28 ⟨c1, c2, c3, c4, c5⟩
    refine ⟨fun y hy => ?_, c2, c3, c4, fun z hz => c5 z (by omega)⟩
    rw [c1 y (by omega), o2 y (by omega)]; exact b1 y hy
  · rintro j σ3 r3 - - ⟨c1, -⟩
    exact IPR.var (by rw [c1 29 (by decide)]; exact a2)

end H2q3s5

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7c: the whole stage body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

theorem h2q3s7c_dense_of {live : Set ℤ} {a l : ℕ} (h : ∀ i, i < l → ((a+i : ℕ) : ℤ) ∈ live) :
    oracleLightDenseSpan live a l := fun i h0 hi => by
  have := h i.toNat (by omega)
  rw [show (a : ℤ)+i = ((a+i.toNat : ℕ) : ℤ) by push_cast; omega]; exact this

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7c_body {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {sel : Sel C G}
    {E : H2q3s7cD} {A : H2Q3SAddr} {c1 c2 : ℕ} {σ : State} {r : Set ℤ}
    (hCl : H2Q3SClassSpec C c1 A P) (hUR : H2Q3SUnitRunSpec c2 A P)
    (hS : Std lim) (hdep : d+6 ≤ lim.depth) (eF : E.F = F) (eT : E.T = T) (hF0 : 0 < F)
    (h0 : σ.loc 0 = E.b) (h1 : σ.loc 1 = E.r) (h2 : σ.loc 2 = E.fr) (hM : E.LMem lim σ.mem r)
    (hpart : E.partTab+E.T*E.nI ≤ E.fr) (hT : E.T ≤ E.fr)
    (hpl : ∀ τ, τ < E.T → ∀ i, i < E.nI → ((E.partTab+τ*E.nI+i : ℕ) : ℤ) ∈ r)
    (hpv : ∀ τ, τ < E.T → ∀ i, i < E.nI → ∃ f, f < E.F ∧ σ.mem (E.partTab+τ*E.nI+i) = (f : ℤ))
    (hnI : ∀ (τ : Fin T) (f : Fin F),
      (h2MUnitSites E.nI (fun i => σ.mem (E.partTab+τ.val*E.nI+i)) f.val).length = ((G.fam τ).U f).n)
    (hfam : ∀ τ, (G.fam τ).L = E.L ∧ (G.fam τ).nmax = E.nmax)
    (hNC : 0 < T → E.NC = (E.nmax+1)^(F*(E.L+1)))
    (hunit : ∀ (τ : Fin T) (f : Fin F), Seg σ.mem (E.unitTab+(τ.val*F+f.val)*(E.L+2))
      ((((G.fam τ).U f).h : ℤ) :: (List.range (E.L+1)).map fun t => ((((G.fam τ).U f).sizes t : ℕ) : ℤ)))
    (hunitIn : H2Q3SIn r 0 E.fr E.unitTab (T*F*(E.L+2)))
    (hcat : 0 < T → H2Q3OCatAt G E.L σ.mem r E.cat E.fr)
    (hpol : ∀ τ c, (G.fam τ).ValidCls D.anchor c → ∀ f : Fin F,
      Seg σ.mem (E.polTab+((τ.val*E.NC+h2Q3ClsCode (G.fam τ) c)*F+f.val)*2)
        [((sel τ c f).1.val : ℤ),((sel τ c f).2.val : ℤ)])
    (hpolIn : H2Q3SIn r 0 E.fr E.polTab (T*E.NC*F*2))
    (hanc : E.anchor = D.anchor)
    (hUW : 0 < T → ((h2Q3SUnitWord (h2QSites x hp) E.L : ℕ) : ℤ) ≤ lim.word)
    (hOW : 0 < T → ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) E.L : ℕ) : ℤ) ≤ lim.word)
    (hnS : ∀ τ f, ((G.fam τ).U f).n ≤ h2QSites x hp)
    (hsum : ∀ τ, ((∑ f : Fin F, (((G.fam τ).U f).n+1) : ℕ) : ℤ) ≤ lim.word)
    (hspace : E.top+∑ t ∈ Finset.range T, E.NC*h2q3s7cRowC G t+7 ≤ lim.space) :
    IEnds lim P d (h2q3s7cBody A.valid A.ctx A.unitRun) σ r
      (E.T*(20*E.F+40*E.nI+38)+13*(E.T*E.F*E.NC)+
        ∑ t ∈ Finset.range T, (h2q3s7cTT G E c1 c2 t+8)+400) fun σ' r' =>
      ∃ bump' : ℕ, σ'.loc 0 = (bump' : ℤ) ∧ E.top ≤ bump' ∧
        bump' ≤ E.top+∑ t ∈ Finset.range T, E.NC*h2q3s7cRowC G t ∧ r ⊆ r' ∧
        (∀ z, z < E.fr → σ'.mem z = σ.mem z) ∧
        Seg σ'.mem bump' [((bump'+7 : ℕ) : ℤ),(E.rd : ℤ),(E.cat : ℤ),(E.sh : ℤ),(E.pre : ℤ),
          (E.pol : ℤ),(E.smpTab : ℤ)] ∧
        (∀ i, i < 7 → ((bump'+i : ℕ) : ℤ) ∈ r') ∧
        (∀ i, i < E.T*E.F*E.NC → ((E.smpTab+i : ℕ) : ℤ) ∈ r') ∧
        H2q3s7cDone C G sel E.NC E.smpTab E.top (T*E.NC*F) σ'.mem r' bump' := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have htop := hM.sp
  have hTe := E.top_eq
  have hTop : E.top = E.smpTab+E.T*E.F*E.NC := rfl
  have hsm : E.smpTab = E.dg+E.T*E.F*E.L+E.T*E.F := rfl
  have hdgE : E.dg = E.nTab+E.T*E.F := rfl
  have hnT : E.nTab = E.fr+10 := rfl
  unfold h2q3s7cBody
  refine IEnds.thenI 200 (h2q3s7c_load hS hM h0 h1 h2 rfl) (by omega) ?_
  rintro σ1 r1 ⟨hR1, hm1, hr1⟩
  subst r1
  have l2 := hR1.get 2 (z := E.fr) (by decide) rfl
  refine IEnds.thenI 61 (h2q3s7c_stores hS 2 [13,12,14,15,18,17,20,4,19,10] 0 σ1 r E.fr l2
    (by simp; omega)) (by omega) ?_
  rintro σ2 r2 ⟨g1, g2, g3, g4⟩
  have hR2 : E.Regs σ2.loc := hR1.frame fun y _ => by rw [g1]
  have low2 : ∀ z, z < E.fr → σ2.mem z = σ.mem z := fun z hz => by
    rw [g4 z (Or.inl (by omega)), hm1]
  have hrow : ∀ τ, τ < E.T → ∀ i, i < E.nI → E.partTab+τ*E.nI+i < E.fr := fun τ hτ i hi => by
    have := h2q3_idx_lt hτ hi; omega
  refine IEnds.thenI (E.T*(20*E.F+40*E.nI+38)+13*(E.T*E.F*E.NC)+30)
    (h2q3s7c_count hS hR2 htop hpart hT (fun τ hτ i hi => g2 (hpl τ hτ i hi))
      (fun τ hτ i hi => by rw [low2 _ (hrow τ hτ i hi)]; exact hpv τ hτ i hi)) (by omega) ?_
  rintro σ3 r3 ⟨hR3, s3, n3, z3, o3⟩
  have low3 : ∀ z, z < E.fr → σ3.mem z = σ.mem z := fun z hz => by
    rw [o3 z (Or.inl (by omega)), low2 z hz]
  have l23 := hR3.get 23 (z := E.top) (by decide) rfl
  refine IEnds.setI (IPR.var l23) (by simp only [Expr.cost]; omega) fun σ4 a4 o4 m4 => ?_
  have q4 : ∀ y, y ≠ 24 → σ4.loc y = σ3.loc y := o4
  have hR4 : E.Regs σ4.loc := hR3.frame fun y hy => q4 y (by omega)
  have low4 : ∀ z, z < E.fr → σ4.mem z = σ.mem z := fun z hz => by rw [m4]; exact low3 z hz
  have hcode : ∀ τ (c : (G.fam τ).Cls), h2Q3ClsCode (G.fam τ) c < E.NC := fun τ c => by
    have := h2q3s7c_clsCode_lt (G.fam τ) c
    rw [(hfam τ).1, (hfam τ).2, ← hNC (by have := τ.isLt; omega)] at this; exact this
  -- the globals
  have hG : 0 < T → H2Q3SGlobAt C G sel E.NC σ4.mem r3 E.fr E.dg := by
    intro hT0
    refine ⟨E.L, E.nmax, E.unitTab, E.nTab, E.cat, E.polTab, ?_, ?_, hfam, hNC hT0, fun τ f => ?_,
      h2q3s7c_in_mono hunitIn (g2.trans s3) (by omega), fun τ f => ?_, ?_,
      h2q3s7c_catAt_frame (hcat hT0) low4 (g2.trans s3) (by omega), fun τ c hv f => ?_,
      h2q3s7c_in_mono hpolIn (g2.trans s3) (by omega)⟩
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      rw [m4, o3 _ (Or.inl (by omega))]
      have := (g3 i (by simp; omega)).1
      rw [Nat.add_zero] at this
      rw [this]
      interval_cases i <;> simp <;> rw [hR1 _ (by decide)] <;> simp [H2q3s7cD.vals, eT, eF, hanc]
    · exact ⟨Nat.zero_le _, by omega, h2q3s7c_dense_of fun i hi => s3 (by
        have := (g3 i (by simp; omega)).2; rw [Nat.add_zero] at this; exact this)⟩
    · refine (hunit τ f).congr fun i hi => low4 _ ?_
      simp only [List.length_cons, List.length_map, List.length_range] at hi
      have := h2q3_idx_lt (h2q3_idx_lt τ.isLt f.isLt) (show i < E.L+2 by omega)
      have := hunitIn.2.1; omega
    · have hτ : τ.val < E.T := by rw [eT]; exact τ.isLt
      have hf : f.val < E.F := by rw [eF]; exact f.isLt
      have e1 := (n3 τ.val hτ f.val hf).1
      rw [eF] at e1
      rw [m4, e1, ← hnI τ f, h2q3s7c_sites_congr _ _ _ _ fun i hi => low2 _ (hrow _ hτ i hi)]
    · refine ⟨Nat.zero_le _, by rw [← eT, ← eF]; omega, h2q3s7c_dense_of fun i hi => ?_⟩
      rw [← eT, ← eF] at hi
      have hF' : 0 < E.F := by omega
      have e1 := Nat.div_add_mod i E.F
      have e2 : i / E.F < E.T := (Nat.div_lt_iff_lt_mul hF').2 hi
      have := (n3 (i/E.F) e2 (i%E.F) (Nat.mod_lt _ hF')).2
      rw [show E.nTab+i = E.nTab+i/E.F*E.F+i%E.F by rw [Nat.mul_comm] at e1; omega]; exact this
    · refine (hpol τ c hv f).congr fun i hi => low4 _ ?_
      simp only [List.length_cons, List.length_nil] at hi
      have := h2q3_idx_lt (h2q3_idx_lt (h2q3_idx_lt τ.isLt (hcode τ c)) f.isLt) (show i < 2 by omega)
      have := hpolIn.2.1; omega
  have h24 : σ4.loc 24 = (E.top : ℤ) := a4
  have hdgT : E.dg+E.T*E.F*E.L+E.T*E.F ≤ E.top := by omega
  refine IEnds.thenI (∑ t ∈ Finset.range T, (h2q3s7cTT G E c1 c2 t+8)+6)
    (h2q3s7c_main hCl hUR hS hdep eF eT hF0 (fun τ => (hfam τ).1) (fun τ => (hfam τ).2)
      hG hUW hOW hnS hsum hR4 h24 (by omega)) (by simp only [Expr.cost]; omega) ?_
  rintro σ5 r5 ⟨bump', b1, b2, b3, b4, b5, b6, b7⟩
  have l0 : σ5.loc 24 = (bump' : ℤ) := b2
  refine IEnds.setI (IPR.var l0) (by simp only [Expr.cost]; omega) fun σ6 a6 o6 m6 => ?_
  have q6 : ∀ y, y ≠ 0 → σ6.loc y = σ5.loc y := o6
  refine IEnds.setI (IPR.addN (IPR.var a6) (IPR.const (n := 7) (by omega)) (cS _ (by omega)))
    (by simp only [Expr.cost]; omega) fun σ7 a7 o7 m7 => ?_
  have q7 : ∀ y, y ≠ 29 → σ7.loc y = σ6.loc y := o7
  have k0 : σ7.loc 0 = (bump' : ℤ) := by rw [q7 0 (by decide)]; exact a6
  refine (h2q3s7c_stores hS 0 [29,3,4,5,6,7,22] 0 σ7 r5 bump' k0 (by simp; omega)).mono
    (by simp; omega) ?_
  rintro σ8 r8 ⟨e1, e2, e3, e4⟩
  have reg : ∀ y, y < 24 → y ≠ 0 → σ7.loc y = ((E.vals.getD y 0 : ℕ) : ℤ) := fun y hy h0' => by
    rw [q7 y (by omega), q6 y h0', b1 y hy]; exact hR4 y hy
  have mem75 : ∀ z, σ7.mem z = σ5.mem z := fun z => by rw [m7, m6]
  have same8 : ∀ z, z < bump' → σ8.mem z = σ5.mem z := fun z hz => by
    rw [e4 z (Or.inl (by omega)), mem75]
  refine ⟨bump', by rw [e1]; exact k0, b3, b4, ((g2.trans s3).trans b5).trans e2, fun z hz => ?_,
    fun i hi => ?_, fun i hi => (e3 i (by simpa using hi)).2, fun i hi => e2 (b5 (z3 i hi).2),
    b7.frame (fun z _ hz => same8 z hz) (fun i hi => same8 _ ?_) e2 le_rfl⟩
  · rw [same8 z (by omega), b6 z (by omega), low4 z hz]
  · have := (e3 i (by simpa using hi)).1
    rw [Nat.add_zero] at this
    rw [this]
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    · simp; rw [a7]; push_cast; ring
    all_goals simp; rw [reg _ (by decide) (by decide)]; simp [H2q3s7cD.vals]
  · have : T*E.NC*F = E.T*E.F*E.NC := by rw [eT, eF]; ring
    omega

end H2q3s5

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7c: the clock and the cells of the stage body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp} {hc : D.AnchorsCapped}
  {F T : ℕ}

/-- The per-unit work term of `h2Q3SmpWork`. -/
def h2q3s7cW (G : H2MGeom D hc F T) (τ : Fin T) (f : Fin F) : ℕ :=
  (F+1)*(((G.fam τ).U f).L+2)+(((G.fam τ).U f).n+((G.fam τ).U f).L+2)^3+h2Q3SUW ((G.fam τ).U f)

theorem h2q3s7c_rowC_eq (G : H2MGeom D hc F T) (τ : Fin T) :
    h2q3s7cRowC G τ.val = ∑ f : Fin F, (h2Q3SCellsU ((G.fam τ).U f)+h2Q3SCtxW (G.fam τ).L) := by
  simp only [h2q3s7cRowC, τ.isLt, dif_pos]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp [h2q3s7cUC, f.isLt]

theorem h2q3s7c_tu_le (G : H2MGeom D hc F T) (c1 c2 : ℕ) (τ : Fin T) (f : Fin F) :
    h2q3s7cTU G c1 c2 τ f.val+8 ≤ (c1+c2+68)*h2q3s7cW G τ f := by
  simp only [h2q3s7cTU, f.isLt, dif_pos, h2q3s7cW]
  have hL := (G.fam τ).hL f
  rw [hL]
  have h1 : 1 ≤ (F+1)*((G.fam τ).L+2) := Nat.one_le_iff_ne_zero.2 (by positivity)
  set a := (F+1)*((G.fam τ).L+2)
  set b := (((G.fam τ).U f).n+(G.fam τ).L+2)^3
  set u := h2Q3SUW ((G.fam τ).U f)
  nlinarith

theorem h2q3s7c_tt_le (G : H2MGeom D hc F T) (E : H2q3s7cD) (c1 c2 : ℕ) (hF0 : 0 < F) (hNC : 1 ≤ E.NC)
    (τ : Fin T) (eL : (G.fam τ).L = E.L) :
    h2q3s7cTT G E c1 c2 τ.val+8 ≤ (2*c1+c2+300)*(E.NC*∑ f : Fin F, h2q3s7cW G τ f) := by
  simp only [h2q3s7cTT, τ.isLt, dif_pos]
  set S := ∑ f : Fin F, h2q3s7cW G τ f with hS
  have f0 : Fin F := ⟨0, hF0⟩
  have hW0 : (F+1)*(E.L+2) ≤ S := by
    have h1 : h2q3s7cW G τ ⟨0, hF0⟩ ≤ S :=
      Finset.single_le_sum (f := fun f => h2q3s7cW G τ f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have h2 : (F+1)*(E.L+2) ≤ h2q3s7cW G τ ⟨0, hF0⟩ := by
      simp only [h2q3s7cW]; rw [(G.fam τ).hL, eL]; omega
    omega
  have hFL : F*(E.L+1)+1 ≤ (F+1)*(E.L+2) := by nlinarith
  have hsum : ∑ j ∈ Finset.range F, (h2q3s7cTU G c1 c2 τ j+8) ≤ (c1+c2+68)*S := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => h2q3s7cTU G c1 c2 τ j+8), hS, Finset.mul_sum]
    exact Finset.sum_le_sum fun f _ => h2q3s7c_tu_le G c1 c2 τ f
  rw [eL]
  have hc1 : c1*((F+1)*(E.L+2)) ≤ c1*S := Nat.mul_le_mul_left _ hW0
  have hin : c1*((F+1)*(E.L+2))+∑ j ∈ Finset.range F, (h2q3s7cTU G c1 c2 τ j+8)+40*(F*(E.L+1))+48 ≤
      (2*c1+c2+156)*S := by nlinarith
  have hNS := Nat.mul_le_mul_left E.NC hin
  have hS1 : S ≤ E.NC*S := Nat.le_mul_of_pos_left _ (by omega)
  nlinarith

theorem h2q3s7c_cells_le (G : H2MGeom D hc F T) (E : H2q3s7cD) (eF : E.F = F) (eT : E.T = T)
    (hNC1 : 1 ≤ E.NC) (eL : ∀ τ, (G.fam τ).L = E.L) :
    E.top+∑ t ∈ Finset.range T, E.NC*h2q3s7cRowC G t+7 ≤ E.fr+h2Q3SmpCells G E.NC := by
  have hX : ∑ t ∈ Finset.range T, E.NC*h2q3s7cRowC G t =
      E.NC*∑ τ : Fin T, ∑ f : Fin F, (h2Q3SCellsU ((G.fam τ).U f)+h2Q3SCtxW ((G.fam τ).U f).L) := by
    rw [← Fin.sum_univ_eq_sum_range (fun t => E.NC*h2q3s7cRowC G t), Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [h2q3s7c_rowC_eq]
    congr 1
    exact Finset.sum_congr rfl fun f _ => by rw [(G.fam τ).hL]
  have hC : h2Q3SmpCells G E.NC = 32+(T+1)*(F+1)+T*E.NC*F +
      (E.NC*∑ τ : Fin T, ∑ f : Fin F, (h2Q3SCellsU ((G.fam τ).U f)+h2Q3SCtxW ((G.fam τ).U f).L) +
       E.NC*∑ τ : Fin T, ∑ f : Fin F, (((G.fam τ).U f).n+((G.fam τ).U f).L+8)) := by
    unfold h2Q3SmpCells
    congr 1
    rw [← Nat.mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.sum_add_distrib]
  have hY : T*F*(E.L+8) ≤ ∑ τ : Fin T, ∑ f : Fin F, (((G.fam τ).U f).n+((G.fam τ).U f).L+8) := by
    calc T*F*(E.L+8) = ∑ τ : Fin T, ∑ f : Fin F, (E.L+8) := by simp [Finset.sum_const]; ring
      _ ≤ _ := Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun f _ => by
          rw [(G.fam τ).hL, eL τ]; omega
  set Y := ∑ τ : Fin T, ∑ f : Fin F, (((G.fam τ).U f).n+((G.fam τ).U f).L+8)
  have hNY : Y ≤ E.NC*Y := Nat.le_mul_of_pos_left _ (by omega)
  rw [hX, hC, E.top_eq, eT, eF]
  have e1 : T*E.NC*F = T*F*E.NC := by ring
  have e2 : (T+1)*(F+1) = T*F+T+F+1 := by ring
  have e3 : T*F*(E.L+8) = T*F*E.L+8*(T*F) := by ring
  omega

theorem h2q3s7c_time_le (G : H2MGeom D hc F T) (E : H2q3s7cD) (c1 c2 : ℕ) (hF0 : 0 < F)
    (eF : E.F = F) (eT : E.T = T) (enI : E.nI = h2QSites x hp) (hNC1 : 1 ≤ E.NC)
    (eL : ∀ τ, (G.fam τ).L = E.L) :
    E.T*(20*E.F+40*E.nI+38)+13*(E.T*E.F*E.NC)+∑ t ∈ Finset.range T, (h2q3s7cTT G E c1 c2 t+8)+400 ≤
      (2*c1+c2+1000)*(h2Q3SmpWork G E.NC+1) := by
  have hW : h2Q3SmpWork G E.NC = (T+1)*(h2QSites x hp+1)*(F+1)+E.NC*∑ τ : Fin T, ∑ f : Fin F,
      h2q3s7cW G τ f := rfl
  have hT : ∑ t ∈ Finset.range T, (h2q3s7cTT G E c1 c2 t+8) ≤
      (2*c1+c2+300)*(E.NC*∑ τ : Fin T, ∑ f : Fin F, h2q3s7cW G τ f) := by
    rw [← Fin.sum_univ_eq_sum_range (fun t => h2q3s7cTT G E c1 c2 t+8), Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun τ _ => h2q3s7c_tt_le G E c1 c2 hF0 hNC1 τ (eL τ)
  have hB : T*F ≤ ∑ τ : Fin T, ∑ f : Fin F, h2q3s7cW G τ f := by
    calc T*F = ∑ τ : Fin T, ∑ f : Fin F, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun f _ => by
          simp only [h2q3s7cW]
          have := Nat.mul_le_mul (show 1 ≤ F+1 by omega) (show 1 ≤ ((G.fam τ).U f).L+2 by omega)
          omega
  set B := ∑ τ : Fin T, ∑ f : Fin F, h2q3s7cW G τ f
  set s := h2QSites x hp
  rw [hW, eT, eF, enI]
  have hTF : T*F*E.NC ≤ E.NC*B := by rw [Nat.mul_comm E.NC]; exact Nat.mul_le_mul_right _ hB
  have hA : T*(20*F+40*s+38) ≤ 98*((T+1)*(s+1)*(F+1)) := by
    have e1 : (T+1)*(s+1)*(F+1) = T*s*F+T*s+T*F+T+s*F+s+F+1 := by ring
    have e2 : T*(20*F+40*s+38) = 20*(T*F)+40*(T*s)+38*T := by ring
    omega
  set M := E.NC*B
  set A := (T+1)*(s+1)*(F+1)
  have k1 : 98*A ≤ (2*c1+c2+1000)*A := Nat.mul_le_mul_right _ (by omega)
  have k2 : (2*c1+c2+300)*M+13*M ≤ (2*c1+c2+1000)*M := by nlinarith
  have k3 : (2*c1+c2+1000)*(A+M+1) = (2*c1+c2+1000)*A+(2*c1+c2+1000)*M+(2*c1+c2+1000) := by ring
  omega

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7c: the driver specification
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

theorem h2q3s7c_dense_get {live : Set ℤ} {a l i : ℕ} (h : oracleLightDenseSpan live a l) (hi : i < l) :
    ((a+i : ℕ) : ℤ) ∈ live := by
  have := h i (by omega) (by exact_mod_cast hi); push_cast; exact this

namespace H2q3s5

set_option maxHeartbeats 1000000 in
theorem h2q3s7c_driver_meets {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {c1 c2 : ℕ}
    {A : H2Q3SAddr} {P : Program}
    (hCl : H2Q3SClassSpec C c1 A P) (hUR : H2Q3SUnitRunSpec c2 A P)
    (hP : P[A.driver]? = some (h2q3s7cBody A.valid A.ctx A.unitRun)) :
    H2Q3SDriverSpec C Q ps (2*c1+c2+1000) A P := by
  intro lim d x _ hp hn source plan b hb mem live r fr rd frd cat sh pre pol L nmax NC D hc F T G sel
    entC hrec hrecL hrfr hBase hPol hNC hS hdep hcells hUW hOW
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  obtain ⟨hfrd, hDA, hfamB, hcatB, -⟩ := id hBase
  obtain ⟨hF0, hDN, -⟩ := hDA
  obtain ⟨ra, fra, dsc, geo, e, hS4, hL4, hfra, hrd4, -, hNat, hGeo⟩ := hDN
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hdSeg, hdL, hd9, -⟩ := hNat
  obtain ⟨L', nmax', partTab, pickTab, unitTab, hgSeg, hgL, hg7, hfam', hpartV, hsites, hunit, -,
    hpartB, hpartL, -, -, hunitB, hunitL⟩ := hGeo
  obtain ⟨polTab, entTab, hpSeg, hpL, hp3, hNCle, hpolB, hpolL, -, -, hpolE⟩ := id hPol
  obtain ⟨E, eb, er, efr, erd, ecat, esh, epre, epol, edsc, egeo, eanc, enI, eF, eT, eL, enm, epart,
      eunit, eNC, epolT⟩ : ∃ E : H2q3s7cD, E.b = b ∧ E.r = r ∧ E.fr = fr ∧ E.rd = rd ∧ E.cat = cat ∧
      E.sh = sh ∧ E.pre = pre ∧ E.pol = pol ∧ E.dsc = dsc ∧ E.geo = geo ∧ E.anchor = D.anchor ∧
      E.nI = h2QSites x hp ∧ E.F = F ∧ E.T = T ∧ E.L = L' ∧ E.nmax = nmax' ∧ E.partTab = partTab ∧
      E.unitTab = unitTab ∧ E.NC = NC ∧ E.polTab = polTab :=
    ⟨⟨b, r, fr, rd, cat, sh, pre, pol, dsc, geo, D.anchor, h2QSites x hp, F, T, L', nmax', partTab,
      unitTab, NC, polTab⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩
  have hNC1 : 1 ≤ NC := by rw [hNC]; exact Nat.one_le_pow _ _ (by omega)
  have hLL : 0 < T → L = L' ∧ nmax = nmax' := fun h =>
    ⟨(hfamB ⟨0, h⟩).1.symm.trans (hfam' ⟨0, h⟩).1, (hfamB ⟨0, h⟩).2.symm.trans (hfam' ⟨0, h⟩).2⟩
  have eL' : ∀ τ, (G.fam τ).L = E.L := fun τ => by rw [eL]; exact (hfam' τ).1
  have hcl := h2q3s7c_cells_le G E eF eT (by omega) eL'
  rw [eNC, efr] at hcl
  have hTop := E.top_eq
  have hTP : T ≤ T*NC*F*2 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl T) hNC1) hF0) (show 1 ≤ 2 by omega)
    simpa using this
  have hM : E.LMem lim mem live := by
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_, fun i hi => by rw [er]; exact h2q3s7c_dense_get hrecL hi,
      by omega, ?_, ?_, fun i hi => by rw [erd]; exact h2q3s7c_dense_get hL4 hi, by omega, ?_, ?_,
      fun i hi => by rw [edsc]; exact h2q3s7c_dense_get hdL hi, by omega, ?_, ?_, ?_, ?_, ?_, ?_,
      fun i hi => by rw [egeo]; exact h2q3s7c_dense_get hgL hi, by omega, ?_, ?_,
      fun i hi => by rw [epol]; exact h2q3s7c_dense_get hpL hi⟩
    · rw [er, erd]; simpa using hrec 1 (by simp)
    · rw [er, ecat]; simpa using hrec 2 (by simp)
    · rw [er, esh]; simpa using hrec 3 (by simp)
    · rw [er, epre]; simpa using hrec 4 (by simp)
    · rw [er, epol]; simpa using hrec 5 (by simp)
    · rw [erd, edsc]; simpa using hS4 2 (by simp)
    · rw [erd, egeo]; simpa using hS4 3 (by simp)
    · rw [edsc, enI]; simpa using hdSeg 0 (by simp)
    · rw [edsc, eanc]; simpa using hdSeg 4 (by simp)
    · rw [egeo, eF]; simpa using hgSeg 0 (by simp)
    · rw [egeo, eT]; simpa using hgSeg 1 (by simp)
    · rw [egeo, eL]; simpa using hgSeg 2 (by simp)
    · rw [egeo, enm]; simpa using hgSeg 3 (by simp)
    · rw [egeo, epart]; simpa using hgSeg 4 (by simp)
    · rw [egeo, eunit]; simpa using hgSeg 6 (by simp)
    · rw [epol, eNC]; simpa using hpSeg 0 (by simp)
    · rw [epol, epolT]; simpa using hpSeg 1 (by simp)
  have hsumW : ∀ τ : Fin T, ((∑ f : Fin F, (((G.fam τ).U f).n+1) : ℕ) : ℤ) ≤ lim.word := by
    intro τ
    have hT0 : 0 < T := by have := τ.isLt; omega
    have h1 : ∑ f : Fin F, (((G.fam τ).U f).n+1) ≤ ∑ f : Fin F, (nmax'+1) :=
      Finset.sum_le_sum fun f _ => by have := (G.fam τ).hn f; rw [(hfam' τ).2] at this; omega
    have h2 : nmax'+1 ≤ NC := by
      rw [hNC, (hLL hT0).2]; exact Nat.le_self_pow (by positivity) _
    have h3 : F*(nmax'+1) ≤ T*NC*F*2 := by
      have := Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ T by omega) h2) (le_refl F)
      have e : F*(nmax'+1) = 1*(nmax'+1)*F := by ring
      omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    exact cS _ (by omega)
  have hB := h2q3s7c_body (P := P) (d := d) (E := E) (G := G) (sel := sel) (A := A) (c1 := c1) (c2 := c2)
    (σ := ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩) (r := live)
    hCl hUR hS hdep eF eT hF0 (by rw [eb]; rfl) (by rw [er]; rfl) (by rw [efr]; rfl) hM
    (by rw [epart, eT, enI, efr]; omega) (by rw [eT, efr]; omega)
    (fun τ hτ i hi => by
      rw [eT] at hτ; rw [enI] at hi ⊢; rw [epart]
      have := h2q3s7c_dense_get hpartL (h2q3_idx_lt hτ hi)
      rwa [Nat.add_assoc])
    (fun τ hτ i hi => by
      rw [eT] at hτ; rw [enI] at hi ⊢; rw [epart, eF]
      obtain ⟨f, hf⟩ := hpartV ⟨τ, hτ⟩ ⟨i, hi⟩
      exact ⟨f.val, f.isLt, hf⟩)
    (fun τ f => by simp only [enI, epart]; exact (hsites τ f).1)
    (fun τ => by rw [eL, enm]; exact hfam' τ)
    (fun hT0 => by rw [eNC, enm, eL, hNC, (hLL hT0).1, (hLL hT0).2])
    (fun τ f => by rw [eunit, eL]; exact hunit τ f)
    ⟨Nat.zero_le _, by rw [eunit, eL, efr]; omega, by rw [eunit, eL]; exact hunitL⟩
    (fun hT0 => by
      rw [eL, ecat, efr, ← (hLL hT0).1]
      exact h2q3s7c_catAt_frame hcatB (fun _ _ => rfl) subset_rfl (by omega))
    (fun τ c hv f => by rw [epolT, eNC]; exact (hpolE τ c hv).2 f)
    ⟨Nat.zero_le _, by rw [epolT, eNC, efr]; omega, by rw [epolT, eNC]; exact hpolL⟩
    eanc
    (fun hT0 => by rw [eL, ← (hLL hT0).1]; exact hUW hT0)
    (fun hT0 => by rw [eL, ← (hLL hT0).1]; exact hOW hT0)
    (fun τ f => by
      rw [← (hsites τ f).1]; unfold h2MUnitSites
      exact (List.length_filter_le _ _).trans (by simp))
    hsumW (by rw [eNC]; omega)
  obtain ⟨σ', t, r', hexec, ht, bump', k0, ktop, kb, ksub, klow, kseg, klive, ksmpL, kdone⟩ := hB
  have htime : E.T*(20*E.F+40*E.nI+38)+13*(E.T*E.F*E.NC)+
      ∑ t ∈ Finset.range T, (h2q3s7cTT G E c1 c2 t+8)+400 ≤ (2*c1+c2+1000)*(h2Q3SmpWork G NC+1) := by
    rw [← eNC]; exact h2q3s7c_time_le G E c1 c2 hF0 eF eT enI (by omega) eL'
  have hfr : fr ≤ E.top := by omega
  have low' : ∀ z, z < r → σ'.mem z = mem z := fun z hz => klow z (by omega)
  rw [eNC] at kdone ksmpL kb
  rw [erd, ecat, esh, epre, epol] at kseg
  have hTF : E.T*E.F*NC = T*NC*F := by rw [eT, eF]; ring
  have hTF' : E.T*E.F*E.NC = T*NC*F := by rw [eNC]; exact hTF
  have hTop2 : E.top = E.smpTab+E.T*E.F*E.NC := rfl
  refine ⟨_, hP, σ', t, r', bump', bump'+7, E.smpTab, ht.trans htime, hexec, k0, by omega, rfl,
    by omega, by simpa using kseg 0 (by simp), by simpa using klive 0 (by omega), fun z hz => klow z
    (by omega), kseg, h2q3s7c_dense_of klive, h2q3s7c_base_frame hBase low' ksub (by omega),
    h2q3s7c_polAt_frame C hPol low' ksub (by omega), ?_⟩
  refine ⟨by omega, h2q3s7c_dense_of fun i hi => ksmpL i (by omega), fun τ c hv f => ?_⟩
  have hcode : h2Q3ClsCode (G.fam τ) c < NC := lt_of_lt_of_le (h2q3s7c_clsCode_lt (G.fam τ) c) (hNCle τ)
  obtain ⟨base, e1, -, e3, e4, e5⟩ := kdone τ c hv f (h2q3_idx_lt (h2q3_idx_lt τ.isLt hcode) f.isLt)
  refine ⟨base, e1, by omega, e4, fun p => ?_⟩
  obtain ⟨ptr, s1, s2, -, s4, s5⟩ := e5 p
  exact ⟨ptr, s1, s2, by omega, s5⟩

end H2q3s5

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7c: the driver part
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

/-- The library: the stage body alone. -/
def h2q3s7cLib (A : H2Q3SAddr) : Program := [h2q3s7cBody A.valid A.ctx A.unitRun]

def h2q3s7cPart (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (c1 c2 : ℕ) :
    H2Q3SPart 1 (fun A _ => A.driver)
      (fun A P => H2Q3SClassSpec C c1 A P ∧ H2Q3SUnitRunSpec c2 A P)
      (H2Q3SDriverSpec C Q ps (2*c1+c2+1000)) where
  lib := h2q3s7cLib
  len := 1
  hlen := fun _ => rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst hneed
    have hA : A.driver = base := by simpa using hown 0
    have hP : P[A.driver]? = some (h2q3s7cBody A.valid A.ctx A.unitRun) := by
      rw [hA]; simpa [h2q3s7cLib] using hinst 0 (by simp [h2q3s7cLib])
    exact H2q3s5.h2q3s7c_driver_meets hneed.1 hneed.2 hP

/-- (P7c, L) The stage body. -/
theorem h2Q3S_p7c_driver_done : stub_pi% @h2Q3S_p7c_driver.stmt :=
  fun C Q ps c1 c2 => ⟨2*c1+c2+1000, ⟨h2q3s7cPart C Q ps c1 c2⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage, cols part: the triple writers

`l2wcCopyBody`, `l2wcSlabBody`, `l2wcClassBody` write the lists `l2wcCopyList`,
`l2wcSlabList`, `l2wcList` as consecutive triples at `lp+3·cnt` and return the new count.
-/

namespace APSPResearch
namespace Frontier

open Light

noncomputable section

/-- The triples of `l` at `lp+3·(cnt+b)`. -/
def L2WCWrote (mem : ℕ → ℤ) (lp cnt : ℕ) (l : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ b (h : b < l.length), Seg mem (lp+3*(cnt+b)) [(l[b].1 : ℤ),(l[b].2.1 : ℤ),(l[b].2.2 : ℤ)]

theorem L2WCWrote.snoc {mem : ℕ → ℤ} {lp cnt : ℕ} {l : List (ℕ × ℕ × ℕ)} (h : L2WCWrote mem lp cnt l)
    {a b c : ℕ} (hs : Seg mem (lp+3*(cnt+l.length)) [(a : ℤ),(b : ℤ),(c : ℤ)]) :
    L2WCWrote mem lp cnt (l ++ [(a,b,c)]) := by
  intro i hi
  rw [List.length_append,List.length_singleton] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h'|rfl
  · rw [List.getElem_append_left h']; exact h i h'
  · rw [List.getElem_append_right (le_refl _)]; simpa using hs

theorem L2WCWrote.append {mem : ℕ → ℤ} {lp cnt : ℕ} {l₁ l₂ : List (ℕ × ℕ × ℕ)}
    (h₁ : L2WCWrote mem lp cnt l₁) (h₂ : L2WCWrote mem lp (cnt+l₁.length) l₂) :
    L2WCWrote mem lp cnt (l₁ ++ l₂) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases h' : i < l₁.length
  · rw [List.getElem_append_left h']; exact h₁ i h'
  · rw [List.getElem_append_right (by omega)]
    have := h₂ (i-l₁.length) (by omega)
    rwa [show cnt+l₁.length+(i-l₁.length) = cnt+i by omega] at this

theorem L2WCWrote.mono {mem mem' : ℕ → ℤ} {lp cnt : ℕ} {l : List (ℕ × ℕ × ℕ)} (h : L2WCWrote mem lp cnt l)
    (hK : ∀ z, lp+3*cnt ≤ z → z < lp+3*(cnt+l.length) → mem' z = mem z) :
    L2WCWrote mem' lp cnt l := by
  intro i hi j hj
  have hj3 : j < 3 := by simpa using hj
  rw [hK _ (by omega) (by omega)]
  exact h i hi j hj

theorem l2wc_k_safe {lim : Limits} {σ : State} {c : ℕ} (h : (c : ℤ) ≤ lim.word) : (k c).Safe lim σ := h

theorem L2WCWrote.nil (mem : ℕ → ℤ) (lp cnt : ℕ) : L2WCWrote mem lp cnt [] := fun i hi => by simp at hi

theorem l2wc_dense_append {r : Set ℤ} {base a b : ℤ} (h1 : oracleLightDenseSpan r base a)
    (h2 : oracleLightDenseSpan r (base+a) b) : oracleLightDenseSpan r base (a+b) := by
  intro i h0 h1'
  by_cases h : i < a
  · exact h1 i h0 h
  · have := h2 (i-a) (by omega) (by omega)
    rwa [show base+a+(i-a) = base+i by ring] at this

theorem l2wc_dense_mono {r r' : Set ℤ} {base a : ℤ} (h : oracleLightDenseSpan r base a) (hs : r ⊆ r') :
    oracleLightDenseSpan r' base a := fun i h0 h1 => hs (h i h0 h1)

theorem l2wc_slabList_succ (slab j : ℕ) (code act : ℕ → ℕ) (κ : ℕ) :
    l2wcSlabList slab (j+1) code act κ = l2wcSlabList slab j code act κ ++
      (if code j = κ then l2wcCopyList slab j (act j) else []) := by
  unfold l2wcSlabList
  rw [List.range_succ,List.filter_append,List.flatMap_append]
  by_cases h : code j = κ <;> simp [h]

theorem l2wc_slabList_length (slab j : ℕ) (code act : ℕ → ℕ) (κ : ℕ) :
    (l2wcSlabList slab j code act κ).length =
      ∑ c ∈ Finset.range j, (if code c = κ then act c else 0) := by
  induction j with
  | zero => simp [l2wcSlabList]
  | succ j ih =>
    rw [l2wc_slabList_succ,List.length_append,ih,Finset.sum_range_succ]
    by_cases h : code j = κ <;> simp [h,l2wcCopyList]

theorem l2wc_list_succ (j copies : ℕ) (code act : ℕ → ℕ) (κ : ℕ) :
    l2wcList (j+1) copies code act κ = l2wcList j copies code act κ ++ l2wcSlabList j copies code act κ := by
  unfold l2wcList
  rw [List.range_succ,List.flatMap_append]
  simp

theorem l2wc_list_length (j copies : ℕ) (code act : ℕ → ℕ) (κ : ℕ) :
    (l2wcList j copies code act κ).length =
      ∑ s ∈ Finset.range j, (l2wcSlabList s copies code act κ).length := by
  induction j with
  | zero => simp [l2wcList]
  | succ j ih => rw [l2wc_list_succ,List.length_append,ih,Finset.sum_range_succ]

theorem l2wc_sum_affine (n a b : ℕ) (f : ℕ → ℕ) :
    ∑ s ∈ Finset.range n, (a+b*f s) = n*a+b*∑ s ∈ Finset.range n, f s := by
  rw [Finset.sum_add_distrib,Finset.mul_sum]; simp [mul_comm]

theorem l2wc_sum_mono {f : ℕ → ℕ} {j n : ℕ} (h : j ≤ n) :
    ∑ c ∈ Finset.range j, f c ≤ ∑ c ∈ Finset.range n, f c :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

/-- Time of the copy writer. -/
def l2wcCopyTime (len : ℕ) : ℕ := 50*len+20

/-- Time of the slab writer. -/
def l2wcSlabTime (copies len : ℕ) : ℕ := 100*copies+50*len+20

/-- Time of the class writer. -/
def l2wcClassTime (slabs copies len : ℕ) : ℕ := slabs*(100*copies+60)+50*len+20

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- (part) The copy writer. -/
theorem l2wc_copy_imeets {p lp cnt slab c len : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hp : P[p]? = some l2wcCopyBody) (hw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hsp : lp+3*(cnt+len) ≤ lim.space) :
    IMeets lim P p d [(lp : ℤ),(cnt : ℤ),(slab : ℤ),(c : ℤ),(len : ℤ)] μ r (l2wcCopyTime len)
      fun ret μ' r' => ret = ((cnt+len : ℕ) : ℤ) ∧ L2WCWrote μ' lp cnt (l2wcCopyList slab c len) ∧
        (∀ z, (z < lp+3*cnt ∨ lp+3*(cnt+len) ≤ z) → μ' z = μ z) ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' (lp+3*cnt) (3*len) := by
  have hspZ : ((lp+3*(cnt+len) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at hspZ
  let I : ℕ → State → Set ℤ → Prop := fun j σ r' =>
    σ.loc 0 = lp ∧ σ.loc 1 = ((cnt+j : ℕ) : ℤ) ∧ σ.loc 2 = slab ∧ σ.loc 3 = c ∧ σ.loc 4 = len ∧
    L2WCWrote σ.mem lp cnt (l2wcCopyList slab c j) ∧
    (∀ z, (z < lp+3*cnt ∨ lp+3*(cnt+j) ≤ z) → σ.mem z = μ z) ∧ r ⊆ r' ∧
    oracleLightDenseSpan r' (lp+3*cnt) (3*j)
  refine IMeets.of_body hp ?_
  unfold l2wcCopyBody l2wcCopyTime
  refine IEnds.seq (len*31+6) (Q₁ := fun σ r' => I len σ r') ?_ ?_ (by omega)
  · refine IEnds.for I len 23 ?_ ?_ (fun σ r' _ h => h) ?_ (by push_cast; omega)
      (by simp only [Expr.cost]; omega)
    · refine ⟨by simp [frame],by simp [frame],by simp [frame],by simp [frame],by simp [frame],
        L2WCWrote.nil _ _ _,fun z _ => rfl,subset_rfl,fun i h0 h1 => by simp at h1; omega⟩
    · rintro j σ r' hj h5 ⟨i0,i1,i2,i3,i4,iW,iM,iL,iD⟩
      have hq : lp+3*(cnt+j)+2 < lim.space := by omega
      refine IEnds.setThen (x := 6) ((lp+3*(cnt+j) : ℕ) : ℤ) ?_ ?_ ?_ (by simp only [Expr.cost]; omega) ?_
      · refine ⟨trivial,⟨l2wc_k_safe (by omega),trivial,?_⟩,?_⟩
        · simp only [Expr.val,Op.eval,i1,abs_le]; push_cast; constructor <;> omega
        · simp only [Expr.val,Op.eval,i0,i1,abs_le]; push_cast; constructor <;> omega
      · simp only [Expr.val,Op.eval,i0,i1]; push_cast; ring
      · simp [OracleNativeExpressionReads]
      refine IEnds.storeThen (lp+3*(cnt+j)) (slab : ℤ) trivial (by simp [Expr.val]) trivial
        (by simp [Expr.val,i2]) (by omega) trivial trivial (by simp only [Expr.cost]; omega) ?_
      refine IEnds.storeThen (lp+3*(cnt+j)+1) (c : ℤ) ⟨trivial,l2wc_k_safe (by omega),?_⟩
        (by simp [Expr.val,Op.eval]) trivial (by simp [Expr.val,Function.update_apply,i3])
        (by omega) ⟨trivial,trivial⟩ trivial (by simp only [Expr.cost]; omega) ?_
      · simp only [Expr.val,Op.eval,Function.update_self,abs_le]; push_cast; constructor <;> omega
      refine IEnds.storeThen (lp+3*(cnt+j)+2) (j : ℤ) ⟨trivial,l2wc_k_safe (by omega),?_⟩
        (by simp [Expr.val,Op.eval]) trivial (by simp [Expr.val,Function.update_apply,h5])
        (by omega) ⟨trivial,trivial⟩ trivial (by simp only [Expr.cost]; omega) ?_
      · simp only [Expr.val,Op.eval,Function.update_self,abs_le]; push_cast; constructor <;> omega
      refine IEnds.set ⟨trivial,l2wc_k_safe (by omega),?_⟩ ⟨trivial,trivial⟩ (by simp only [Expr.cost]; omega) ?_
      · simp only [Expr.val,Op.eval,Function.update_apply,i1]; simp only [abs_le]; push_cast
        constructor <;> omega
      have hv1 : (v 1 +' k 1).val ⟨Function.update σ.loc 6 ((lp+3*(cnt+j) : ℕ) : ℤ),
          Function.update (Function.update (Function.update σ.mem (lp+3*(cnt+j)) (slab : ℤ))
            (lp+3*(cnt+j)+1) (c : ℤ)) (lp+3*(cnt+j)+2) (j : ℤ)⟩ = ((cnt+(j+1) : ℕ) : ℤ) := by
        simp [Expr.val,Op.eval,Function.update_apply,i1]; ring
      have hlist : l2wcCopyList slab c (j+1) = l2wcCopyList slab c j ++ [(slab,c,j)] := by
        simp [l2wcCopyList,List.range_succ]
      have hlen : (l2wcCopyList slab c j).length = j := by simp [l2wcCopyList]
      refine ⟨by simp [Function.update_apply,h5],?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · simp [Function.update_apply,i0]
      · simp only [Function.update_apply]; simp [hv1,i1]; push_cast; ring
      · simp [Function.update_apply,i2]
      · simp [Function.update_apply,i3]
      · simp [Function.update_apply,i4]
      · dsimp only
        rw [hlist]
        refine L2WCWrote.snoc (iW.mono fun z h1 h2 => ?_) ?_
        · rw [hlen] at h2
          rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
        · rw [hlen]
          intro i hi
          have hi3 : i < 3 := by simpa using hi
          interval_cases i <;> simp [Function.update_apply]
      · intro z hz
        dsimp only
        rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact iM z (by omega)
      · exact iL.trans ((Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans
          (Set.subset_insert _ _)))
      · intro i h0 h1
        by_cases hi : i < 3*j
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (iD i h0 hi)))
        · have : i = 3*j ∨ i = 3*j+1 ∨ i = 3*j+2 := by push_cast at h1; omega
          rcases this with rfl|rfl|rfl
          · refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ?_)
            convert Set.mem_insert _ _ using 1; push_cast; ring
          · refine Set.mem_insert_of_mem _ ?_
            convert Set.mem_insert _ _ using 1; push_cast; ring
          · convert Set.mem_insert _ _ using 1; push_cast; ring
    · rintro j σ r' hj h5 ⟨i0,i1,i2,i3,i4,-⟩
      exact ⟨trivial,by simp [Expr.val,i4],trivial⟩
  · rintro σ r' ⟨i0,i1,i2,i3,i4,iW,iM,iL,iD⟩
    refine IEnds.set trivial trivial (by simp only [Expr.cost]; omega) ⟨by simp [Expr.val,i1],iW,iM,iL,iD⟩

/-- (part) The slab writer. -/
theorem l2wc_slab_imeets {p pCopy lp cnt slab copies codes lengths κ : ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} (code act : ℕ → ℕ)
    (hp : P[p]? = some (l2wcSlabBody pCopy)) (hCopy : P[pCopy]? = some l2wcCopyBody)
    (hd : d < lim.depth) (hw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hcode : ∀ c < copies, μ (codes+c) = (code c : ℤ)) (hact : ∀ c < copies, μ (lengths+c) = (act c : ℤ))
    (hcodeL : oracleLightDenseSpan r codes copies) (hactL : oracleLightDenseSpan r lengths copies)
    (hcodeS : codes+copies ≤ lp) (hactS : lengths+copies ≤ lp)
    (hsp : lp+3*(cnt+(l2wcSlabList slab copies code act κ).length) ≤ lim.space) :
    IMeets lim P p d [(lp : ℤ),(cnt : ℤ),(slab : ℤ),(copies : ℤ),(codes : ℤ),(lengths : ℤ),(κ : ℤ)] μ r
      (l2wcSlabTime copies (l2wcSlabList slab copies code act κ).length)
      fun ret μ' r' => ret = ((cnt+(l2wcSlabList slab copies code act κ).length : ℕ) : ℤ) ∧
        L2WCWrote μ' lp cnt (l2wcSlabList slab copies code act κ) ∧
        (∀ z, (z < lp+3*cnt ∨ lp+3*(cnt+(l2wcSlabList slab copies code act κ).length) ≤ z) →
          μ' z = μ z) ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' (lp+3*cnt) (3*(l2wcSlabList slab copies code act κ).length) := by
  set L := fun j => l2wcSlabList slab j code act κ with hLdef
  have hLlen : ∀ j, (L j).length = ∑ c ∈ Finset.range j, (if code c = κ then act c else 0) :=
    fun j => l2wc_slabList_length slab j code act κ
  have hLmono : ∀ j ≤ copies, (L j).length ≤ (L copies).length := fun j hj => by
    rw [hLlen,hLlen]; exact l2wc_sum_mono hj
  change lp+3*(cnt+(L copies).length) ≤ lim.space at hsp
  have hspZ : ((lp+3*(cnt+(L copies).length) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at hspZ
  have hcW : (copies : ℤ) ≤ lim.word := by
    have : ((codes+copies : ℕ) : ℤ) ≤ lp := by exact_mod_cast hcodeS
    push_cast at this; omega
  let I : ℕ → State → Set ℤ → Prop := fun j σ r' =>
    σ.loc 0 = lp ∧ σ.loc 1 = ((cnt+(L j).length : ℕ) : ℤ) ∧ σ.loc 2 = slab ∧ σ.loc 3 = copies ∧
    σ.loc 4 = codes ∧ σ.loc 5 = lengths ∧ σ.loc 6 = κ ∧
    L2WCWrote σ.mem lp cnt (L j) ∧
    (∀ z, (z < lp+3*cnt ∨ lp+3*(cnt+(L j).length) ≤ z) → σ.mem z = μ z) ∧ r ⊆ r' ∧
    oracleLightDenseSpan r' (lp+3*cnt) (3*(L j).length)
  refine IMeets.of_body hp ?_
  unfold l2wcSlabBody l2wcSlabTime
  show IEnds _ _ _ _ _ _ (100*copies+50*(L copies).length+20) _
  refine IEnds.seq (45*copies+50*(L copies).length+6) (Q₁ := fun σ r' => I copies σ r') ?_ ?_
    (by omega)
  · refine IEnds.forVar I copies (fun c => 7+(if code c = κ then 30+50*act c else 0)) ?_ ?_
      (fun σ r' _ h => h) ?_ hcW ?_
    · refine ⟨by simp [frame],by simp [frame,hLdef,l2wcSlabList],by simp [frame],by simp [frame],
        by simp [frame],by simp [frame],by simp [frame],?_,fun z _ => rfl,subset_rfl,?_⟩
      · simpa [hLdef,l2wcSlabList] using L2WCWrote.nil μ lp cnt
      · intro i h0 h1; simp [hLdef,l2wcSlabList] at h1; omega
    · rintro j σ r' hj h7 ⟨i0,i1,i2,i3,i4,i5,i6,iW,iM,iL,iD⟩
      have hjL := hLmono (j+1) hj
      have hcj : σ.mem (codes+j) = (code j : ℤ) := by
        rw [iM _ (Or.inl (by omega))]; exact hcode j hj
      have haj : σ.mem (lengths+j) = (act j : ℤ) := by
        rw [iM _ (Or.inl (by omega))]; exact hact j hj
      have hjS : codes+j < lim.space := by omega
      have hjS' : lengths+j < lim.space := by omega
      have hv4 : (v 4 +' v 7).val σ = ((codes+j : ℕ) : ℤ) := by
        simp only [Expr.val,Op.eval,i4,h7]; push_cast; rfl
      have hv5 : (v 5 +' v 7).val σ = ((lengths+j : ℕ) : ℤ) := by
        simp only [Expr.val,Op.eval,i5,h7]; push_cast; rfl
      have hm4 : (M (v 4 +' v 7)).val σ = (code j : ℤ) := by
        change σ.mem ((v 4 +' v 7).val σ).toNat = _; rw [hv4,Int.toNat_natCast,hcj]
      have hm5 : (M (v 5 +' v 7)).val σ = (act j : ℤ) := by
        change σ.mem ((v 5 +' v 7).val σ).toNat = _; rw [hv5,Int.toNat_natCast,haj]
      have hs4 : (M (v 4 +' v 7)).Safe lim σ := by
        refine ⟨⟨trivial,trivial,?_⟩,?_⟩
        · change |(v 4 +' v 7).val σ| ≤ lim.word; rw [hv4,abs_le]; push_cast; constructor <;> omega
        · rw [hv4]; exact ⟨by positivity,by push_cast; omega⟩
      have hs5 : (M (v 5 +' v 7)).Safe lim σ := by
        refine ⟨⟨trivial,trivial,?_⟩,?_⟩
        · change |(v 5 +' v 7).val σ| ≤ lim.word; rw [hv5,abs_le]; push_cast; constructor <;> omega
        · rw [hv5]; exact ⟨by positivity,by push_cast; omega⟩
      have hr4 : OracleNativeExpressionReads σ r' (M (v 4 +' v 7)) :=
        ⟨⟨trivial,trivial⟩,by rw [hv4]; push_cast; exact iL (hcodeL j (by omega) (by exact_mod_cast hj))⟩
      have hr5 : OracleNativeExpressionReads σ r' (M (v 5 +' v 7)) :=
        ⟨⟨trivial,trivial⟩,by rw [hv5]; push_cast; exact iL (hactL j (by omega) (by exact_mod_cast hj))⟩
      refine IEnds.ite ⟨hs4,trivial⟩ ⟨hr4,trivial⟩ (fun hc => ?_) (fun hc => ?_)
        (by simp only [Cond.cost,Expr.cost]; omega)
      · have hcκ : code j = κ := by
          have : (code j : ℤ) = κ := by
            simp only [Cond.Holds] at hc; rw [hm4] at hc; simpa only [Expr.val,i6] using hc
          exact_mod_cast this
        have hsucc : L (j+1) = L j ++ l2wcCopyList slab j (act j) := by
          rw [hLdef]; simp only; rw [l2wc_slabList_succ]; simp [hcκ]
        have hlenS : (L (j+1)).length = (L j).length+act j := by
          rw [hsucc,List.length_append]; simp [l2wcCopyList]
        refine IEnds.call (l2wc_copy_imeets (d := d+1) (lp := lp) (cnt := cnt+(L j).length)
          (slab := slab) (c := j) (len := act j) (μ := σ.mem) (r := r') hCopy hw h100 (by omega))
          ?_ ?_ ?_ hd ?_ ?_
        · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
          rcases he with rfl|rfl|rfl|rfl|rfl
          · trivial
          · trivial
          · trivial
          · trivial
          · exact hs5
        · simp only [List.map_cons,List.map_nil]; rw [hm5]; simp only [Expr.val,i0,i1,i2,h7]
        · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
          rcases he with rfl|rfl|rfl|rfl|rfl
          · trivial
          · trivial
          · trivial
          · trivial
          · exact hr5
        · simp [Expr.cost,l2wcCopyTime,hcκ,Cond.cost] <;> omega
        rintro ret μ' r'' ⟨hret,hW,hK,hL',hD⟩
        refine ⟨by simp [Function.update_apply,h7],?_⟩
        refine ⟨by simp [Function.update_apply,i0],?_,by simp [Function.update_apply,i2],
          by simp [Function.update_apply,i3],by simp [Function.update_apply,i4],
          by simp [Function.update_apply,i5],by simp [Function.update_apply,i6],?_,?_,iL.trans hL',?_⟩
        · show Function.update (Function.update σ.loc 1 ret) 7 ((j : ℤ)+1) 1 = _
          rw [Function.update_of_ne (by decide),Function.update_self,hret,hlenS]; push_cast; ring
        · dsimp only
          rw [hsucc]
          refine L2WCWrote.append (iW.mono fun z h1 h2 => hK z (Or.inl (by omega))) ?_
          simpa using hW
        · intro z hz
          dsimp only
          rw [hlenS] at hz
          by_cases hz' : z < lp+3*(cnt+(L j).length) ∧ lp+3*cnt ≤ z
          · omega
          · rw [hK z (by omega)]; exact iM z (by omega)
        · rw [hlenS]
          have := l2wc_dense_append (l2wc_dense_mono iD hL') (a := 3*((L j).length : ℤ))
            (b := 3*(act j : ℤ)) (by push_cast at hD ⊢; convert hD using 1; ring)
          push_cast; convert this using 1; ring
      · have hcκ : code j ≠ κ := by
          intro h; apply hc
          simp only [Cond.Holds]; rw [hm4]; simp only [Expr.val,i6,h]
        have hsucc : L (j+1) = L j := by
          rw [hLdef]; simp only; rw [l2wc_slabList_succ]; simp [hcκ]
        refine IEnds.skip ?_
        refine ⟨by simp [Function.update_apply,h7],?_⟩
        refine ⟨by simp [Function.update_apply,i0],by simp [Function.update_apply,i1,hsucc],
          by simp [Function.update_apply,i2],by simp [Function.update_apply,i3],
          by simp [Function.update_apply,i4],by simp [Function.update_apply,i5],
          by simp [Function.update_apply,i6],by rw [hsucc]; exact iW,by rw [hsucc]; exact iM,iL,
          by rw [hsucc]; exact iD⟩
    · rintro j σ r' hj h7 ⟨i0,i1,i2,i3,-⟩
      exact ⟨trivial,by simp [Expr.val,i3],trivial⟩
    · simp only [Expr.cost]
      have : ∀ c ∈ Finset.range copies, 1+(7+(if code c = κ then 30+50*act c else 0))+7 ≤
          45+50*(if code c = κ then act c else 0) := by
        intro c _; split_ifs <;> omega
      have h2 := Finset.sum_le_sum this
      have h3 : ∑ c ∈ Finset.range copies, (45+50*(if code c = κ then act c else 0)) =
          45*copies+50*(L copies).length := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,hLlen]; simp [mul_comm]
      omega
  · rintro σ r' ⟨i0,i1,i2,i3,i4,i5,i6,iW,iM,iL,iD⟩
    exact IEnds.set trivial trivial (by simp only [Expr.cost]; omega) ⟨by simp only [Expr.val,i1]; rfl,iW,iM,iL,iD⟩

/-- (part) The class writer. -/
theorem l2wc_class_imeets {p pSlab pCopy lp cnt slabs copies codes lengths κ : ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} (code act : ℕ → ℕ)
    (hp : P[p]? = some (l2wcClassBody pSlab)) (hSlab : P[pSlab]? = some (l2wcSlabBody pCopy))
    (hCopy : P[pCopy]? = some l2wcCopyBody)
    (hd : d+1 < lim.depth) (hw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hslabs : (slabs : ℤ) ≤ lim.word)
    (hcode : ∀ c < copies, μ (codes+c) = (code c : ℤ)) (hact : ∀ c < copies, μ (lengths+c) = (act c : ℤ))
    (hcodeL : oracleLightDenseSpan r codes copies) (hactL : oracleLightDenseSpan r lengths copies)
    (hcodeS : codes+copies ≤ lp) (hactS : lengths+copies ≤ lp)
    (hsp : lp+3*(cnt+(l2wcList slabs copies code act κ).length) ≤ lim.space) :
    IMeets lim P p d [(lp : ℤ),(cnt : ℤ),(slabs : ℤ),(copies : ℤ),(codes : ℤ),(lengths : ℤ),(κ : ℤ)] μ r
      (l2wcClassTime slabs copies (l2wcList slabs copies code act κ).length)
      fun ret μ' r' => ret = ((cnt+(l2wcList slabs copies code act κ).length : ℕ) : ℤ) ∧
        L2WCWrote μ' lp cnt (l2wcList slabs copies code act κ) ∧
        (∀ z, (z < lp+3*cnt ∨ lp+3*(cnt+(l2wcList slabs copies code act κ).length) ≤ z) →
          μ' z = μ z) ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' (lp+3*cnt) (3*(l2wcList slabs copies code act κ).length) := by
  set L := fun j => l2wcList j copies code act κ with hLdef
  set Ls := fun s => l2wcSlabList s copies code act κ with hLsdef
  have hLlen : ∀ j, (L j).length = ∑ s ∈ Finset.range j, (Ls s).length :=
    fun j => l2wc_list_length j copies code act κ
  have hLmono : ∀ j ≤ slabs, (L j).length ≤ (L slabs).length := fun j hj => by
    rw [hLlen,hLlen]; exact l2wc_sum_mono hj
  change lp+3*(cnt+(L slabs).length) ≤ lim.space at hsp
  let I : ℕ → State → Set ℤ → Prop := fun j σ r' =>
    σ.loc 0 = lp ∧ σ.loc 1 = ((cnt+(L j).length : ℕ) : ℤ) ∧ σ.loc 2 = slabs ∧ σ.loc 3 = copies ∧
    σ.loc 4 = codes ∧ σ.loc 5 = lengths ∧ σ.loc 6 = κ ∧
    L2WCWrote σ.mem lp cnt (L j) ∧
    (∀ z, (z < lp+3*cnt ∨ lp+3*(cnt+(L j).length) ≤ z) → σ.mem z = μ z) ∧ r ⊆ r' ∧
    oracleLightDenseSpan r' (lp+3*cnt) (3*(L j).length)
  refine IMeets.of_body hp ?_
  unfold l2wcClassBody l2wcClassTime
  show IEnds _ _ _ _ _ _ (slabs*(100*copies+60)+50*(L slabs).length+20) _
  have h37 : slabs*(100*copies+37)+23*slabs = slabs*(100*copies+60) := by ring
  refine IEnds.seq (slabs*(100*copies+37)+50*(L slabs).length+6) (Q₁ := fun σ r' => I slabs σ r') ?_ ?_
    (by omega)
  · refine IEnds.forVar I slabs (fun s => 29+(100*copies+50*(Ls s).length)) ?_ ?_
      (fun σ r' _ h => h) ?_ hslabs ?_
    · refine ⟨by simp [frame],by simp [frame,hLdef,l2wcList],by simp [frame],by simp [frame],
        by simp [frame],by simp [frame],by simp [frame],?_,fun z _ => rfl,subset_rfl,?_⟩
      · simpa [hLdef,l2wcList] using L2WCWrote.nil μ lp cnt
      · intro i h0 h1; simp [hLdef,l2wcList] at h1; omega
    · rintro j σ r' hj h7 ⟨i0,i1,i2,i3,i4,i5,i6,iW,iM,iL,iD⟩
      have hjL := hLmono (j+1) hj
      have hsucc : L (j+1) = L j ++ Ls j := l2wc_list_succ j copies code act κ
      have hlenS : (L (j+1)).length = (L j).length+(Ls j).length := by
        rw [hsucc,List.length_append]
      have hLsj : (Ls j).length = (l2wcSlabList j copies code act κ).length := rfl
      refine IEnds.call (l2wc_slab_imeets (d := d+1) (lp := lp) (cnt := cnt+(L j).length)
        (slab := j) (copies := copies) (codes := codes) (lengths := lengths) (κ := κ) (μ := σ.mem)
        (r := r') code act hSlab hCopy hd hw h100
        (fun c hc => by rw [iM _ (Or.inl (by omega))]; exact hcode c hc)
        (fun c hc => by rw [iM _ (Or.inl (by omega))]; exact hact c hc)
        (l2wc_dense_mono hcodeL iL) (l2wc_dense_mono hactL iL) (by omega) (by omega)
        (by change lp+3*(cnt+(L j).length+(Ls j).length) ≤ lim.space; omega))
        ?_ ?_ ?_ (by omega) ?_ ?_
      · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
      · simp only [List.map_cons,List.map_nil,Expr.val,i0,i1,i3,i4,i5,i6,h7]
      · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost,l2wcSlabTime]
        change _ ≤ 29+(100*copies+50*(l2wcSlabList j copies code act κ).length)
        omega
      rintro ret μ' r'' ⟨hret,hW,hK,hL',hD⟩
      refine ⟨by simp [Function.update_apply,h7],?_⟩
      refine ⟨by simp [Function.update_apply,i0],?_,by simp [Function.update_apply,i2],
        by simp [Function.update_apply,i3],by simp [Function.update_apply,i4],
        by simp [Function.update_apply,i5],by simp [Function.update_apply,i6],?_,?_,iL.trans hL',?_⟩
      · simp only [Function.update_apply]; simp only [hret,hlenS]; simp; push_cast; ring
      · dsimp only
        rw [hsucc]
        refine L2WCWrote.append (iW.mono fun z h1 h2 => hK z (Or.inl (by omega))) ?_
        exact hW
      · intro z hz
        dsimp only
        rw [hlenS] at hz
        by_cases hz' : z < lp+3*(cnt+(L j).length) ∧ lp+3*cnt ≤ z
        · omega
        · rw [hK z (by omega)]; exact iM z (by omega)
      · rw [hlenS]
        have := l2wc_dense_append (l2wc_dense_mono iD hL') (a := 3*((L j).length : ℤ))
          (b := 3*((Ls j).length : ℤ)) (by push_cast at hD ⊢; convert hD using 1; ring)
        push_cast; convert this using 1; ring
    · rintro j σ r' hj h7 ⟨i0,i1,i2,-⟩
      exact ⟨trivial,by simp [Expr.val,i2],trivial⟩
    · simp only [Expr.cost]
      have h3 := l2wc_sum_affine slabs (100*copies+37) 50 (fun s => (Ls s).length)
      have h4 : ∑ x ∈ Finset.range slabs, (1+(29+(100*copies+50*(Ls x).length))+7) =
          ∑ x ∈ Finset.range slabs, (100*copies+37+50*(Ls x).length) :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      have h5 := hLlen slabs
      omega
  · rintro σ r' ⟨i0,i1,i2,i3,i4,i5,i6,iW,iM,iL,iD⟩
    exact IEnds.set trivial trivial (by simp only [Expr.cost]; omega) ⟨by simp only [Expr.val,i1]; rfl,iW,iM,iL,iD⟩

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage, cols part: the class-code tables

`l2wcTablesBody` (frame `[cut, S, cb, M, H, tab0, tab1, T]`) visits, for every size `j < cut`,
the size-`j` subsets of `Fin S` in lexicographic order (`l2wcChanBody`: the proved subset
successor `selectorSubsetStepBody` on the coordinate buffer `cb`), and for the `t`-th of them
(graded index `g = pre j+t`) writes the class codes `l2wcCode H side A (j-A)` of its `T` copies
`g·T+u` at `tab0`/`tab1` (`l2wcVisitBody`, `A = l2wcLow S M j t`). Also `⌈a/b⌉` by counting
(`l2wcCeilBody`).
-/

namespace APSPResearch
namespace Frontier

open Light

noncomputable section

/-- Time of the tables. -/
def l2wcTablesTime (S cut T : ℕ) : ℕ := l2wcPre S cut*(100*S+30*T+400)+cut*(20*S+100)+20

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- (part) `⌈a/b⌉`. -/
theorem l2wc_ceil_imeets {p a b : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hp : P[p]? = some l2wcCeilBody)
    (hb : 1 ≤ b) (hw : ((a+b : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(a : ℤ),(b : ℤ)] μ r (10*a+20) fun ret μ' r' =>
      ret = (((a+b-1)/b : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r := by
  set q := (a+b-1)/b with hq
  have hqb : q*b ≤ a+b-1 := Nat.div_mul_le_self _ _
  have hlt : ∀ i, i < q ↔ i*b < a := fun i => by
    rw [hq,Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le (by omega),Nat.add_mul,one_mul]; omega
  have hqa : q ≤ a+1 := by
    by_contra h
    have := (hlt (a+1)).1 (by omega)
    nlinarith
  have hwZ : ((a+b : ℕ) : ℤ) ≤ lim.word := hw
  push_cast at hwZ
  let I : ℕ → State → Set ℤ → Prop := fun i σ r' =>
    σ.loc 0 = a ∧ σ.loc 1 = b ∧ σ.loc 2 = i ∧ σ.mem = μ ∧ r' = r
  have hc : ∀ i σ r', i ≤ q → I i σ r' →
      (v 2 *' v 1 <' v 0).Safe lim σ ∧ ((v 2 *' v 1 <' v 0).Holds σ ↔ i < q) ∧
        OracleNativeConditionReads σ r' (v 2 *' v 1 <' v 0) := by
    rintro i σ r' hi ⟨i0,i1,i2,-,-⟩
    have hib : i*b ≤ a+b-1 := le_trans (Nat.mul_le_mul_right _ hi) hqb
    have hv : (v 2 *' v 1).val σ = ((i*b : ℕ) : ℤ) := by
      simp only [Expr.val,Op.eval,i1,i2]; push_cast; ring
    refine ⟨⟨⟨trivial,trivial,?_⟩,trivial⟩,?_,by simp [OracleNativeConditionReads,OracleNativeExpressionReads]⟩
    · change |(v 2 *' v 1).val σ| ≤ lim.word
      rw [hv,abs_le]
      have : ((i*b : ℕ) : ℤ) ≤ ((a+b-1 : ℕ) : ℤ) := by exact_mod_cast hib
      push_cast at this; constructor <;> omega
    · simp only [Cond.Holds]; rw [hv]; simp only [Expr.val,i0]
      rw [hlt]; exact_mod_cast Iff.rfl
  refine IMeets.of_body hp ?_
  unfold l2wcCeilBody
  refine IEnds.setThen 0 (l2wc_k_safe (by omega)) (by simp [Expr.val]) (by simp [OracleNativeExpressionReads])
    (by simp [Expr.cost]) ?_
  refine IEnds.seq _ (IEnds.while I q 4 ?_ ?_ (Q := fun σ r' => I q σ r') ?_) ?_
    (by simp only [Cond.cost,Expr.cost]; omega)
  · exact ⟨by simp [frame],by simp [frame],by simp [frame],rfl,rfl⟩
  · intro i σ r' hi hI
    obtain ⟨h1,h2,h3⟩ := hc i σ r' hi.le hI
    obtain ⟨i0,i1,i2,i3,i4⟩ := hI
    refine ⟨h1,h2.2 hi,h3,IEnds.set ⟨trivial,l2wc_k_safe (by omega),?_⟩ (by simp [OracleNativeExpressionReads])
      (by simp [Expr.cost]) ⟨by simp [Function.update_apply,i0],by simp [Function.update_apply,i1],
        by simp [Function.update_apply,Expr.val,Op.eval,i2],i3,i4⟩⟩
    simp only [Expr.val,Op.eval,i2,abs_le]; push_cast; constructor <;> omega
  · intro σ r' hI
    obtain ⟨h1,h2,h3⟩ := hc q σ r' le_rfl hI
    exact ⟨h1,fun h => lt_irrefl q (h2.1 h),h3,hI⟩
  · rintro σ r' ⟨i0,i1,i2,i3,i4⟩
    refine IEnds.set trivial (by simp [OracleNativeExpressionReads]) (by simp only [Cond.cost,Expr.cost]; omega) ?_
    exact ⟨by simp [Expr.val,i2],i3,i4⟩

/-! ## Helpers -/

/-- Time side goals. -/
macro "l2wc_tc" : tactic => `(tactic| (simp only [Cond.cost,Expr.cost,List.map_cons,List.map_nil,
  List.sum_cons,List.sum_nil,fillTime] at *; omega))

theorem l2wc_set' {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (z : ℤ) (hs : e.Safe lim σ) (hv : e.val σ = z)
    (hr : OracleNativeExpressionReads σ r e) (hT : e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.mem = σ.mem → σ'.loc x = z → (∀ y, y ≠ x → σ'.loc y = σ.loc y) →
      IEnds lim P d s σ' r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.setThen z hs hv hr hT (h _ rfl (by simp) fun y hy => by simp [Function.update_apply,hy])

theorem l2wc_iteSet' {σ : State} {r : Set ℤ} {T x : ℕ} {c : Cond} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (z : ℤ) (hs : c.Safe lim σ) (hr : OracleNativeConditionReads σ r c)
    (he : c.Holds σ → e.Safe lim σ) (her : OracleNativeExpressionReads σ r e)
    (hz1 : c.Holds σ → e.val σ = z) (hz2 : ¬ c.Holds σ → σ.loc x = z) (hT : c.cost+1+(e.cost+1) ≤ T)
    (h : ∀ σ' : State, σ'.mem = σ.mem → σ'.loc x = z → (∀ y, y ≠ x → σ'.loc y = σ.loc y) →
      IEnds lim P d s σ' r (T-(c.cost+1+(e.cost+1))) Q) :
    IEnds lim P d (.ite c (.set x e) .skip ;; s) σ r T Q := by
  refine IEnds.seq (c.cost+1+(e.cost+1)) (Q₁ := fun σ' r' => r' = r ∧ σ'.mem = σ.mem ∧ σ'.loc x = z ∧
    ∀ y, y ≠ x → σ'.loc y = σ.loc y) ?_ (fun σ' r' hq => by
      obtain ⟨h0,h1,h2,h3⟩ := hq
      subst h0
      exact h σ' h1 h2 h3) hT
  refine IEnds.ite hs hr (fun hc => IEnds.set (he hc) her (by omega)
    ⟨rfl,rfl,by simp [hz1 hc],fun y hy => by simp [Function.update_apply,hy]⟩)
    (fun hc => IEnds.skip ⟨rfl,rfl,hz2 hc,fun _ _ => rfl⟩) (by omega)

/-- The count `#{i < j | a i < M}`. -/
def l2wcCnt (a : ℕ → ℕ) (M j : ℕ) : ℕ := ((Finset.range j).filter fun i => a i < M).card

theorem l2wcCnt_succ (a : ℕ → ℕ) (M j : ℕ) :
    l2wcCnt a M (j+1) = l2wcCnt a M j+(if a j < M then 1 else 0) := by
  unfold l2wcCnt
  rw [Finset.range_add_one,Finset.filter_insert]
  by_cases h : a j < M
  · rw [if_pos h,if_pos h,Finset.card_insert_of_notMem (by simp)]
  · rw [if_neg h,if_neg h]; rfl

theorem l2wcCnt_le (a : ℕ → ℕ) (M j : ℕ) : l2wcCnt a M j ≤ j := by
  unfold l2wcCnt
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- One subset: count, codes, two fills. -/
theorem l2wc_visit_imeets {p pFill j cb Mm H tab0 tab1 T g : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (a : ℕ → ℕ)
    (hp : P[p]? = some (l2wcVisitBody pFill)) (hFill : P[pFill]? = some fillBody)
    (hd : d < lim.depth) (hw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (ha : ∀ i < j, μ (cb+i) = (a i : ℤ)) (hL : oracleLightDenseSpan r cb j) (hcb : cb+j ≤ lim.space)
    (hH : 1 ≤ H) (hHw : ((4*H : ℕ) : ℤ) ≤ lim.word) (hMw : (Mm : ℤ) ≤ lim.word)
    (htab : tab0+(g+1)*T ≤ tab1) (hsp : tab1+(g+1)*T ≤ lim.space) :
    IMeets lim P p d [(j : ℤ),(cb : ℤ),(Mm : ℤ),(H : ℤ),(tab0 : ℤ),(tab1 : ℤ),(T : ℤ),((g*T : ℕ) : ℤ)] μ r
      (40*j+30*T+200) fun _ μ' r' =>
        (∀ u < T, μ' (tab0+(g*T+u)) = (l2wcCode H false (l2wcCnt a Mm j) (j-l2wcCnt a Mm j) : ℤ) ∧
          μ' (tab1+(g*T+u)) = (l2wcCode H true (l2wcCnt a Mm j) (j-l2wcCnt a Mm j) : ℤ)) ∧
        (∀ z, (z < tab0+g*T ∨ tab0+g*T+T ≤ z) → (z < tab1+g*T ∨ tab1+g*T+T ≤ z) → μ' z = μ z) ∧
        r ⊆ r' ∧ oracleLightDenseSpan r' (tab0+g*T) T ∧ oracleLightDenseSpan r' (tab1+g*T) T := by
  have hgT : (g+1)*T = g*T+T := Nat.succ_mul g T
  have htab' : tab0+g*T+T ≤ tab1 := by omega
  have hsp' : tab1+g*T+T ≤ lim.space := by omega
  have hspZ : ((tab1+g*T+T : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp'
  have htabZ : ((tab0+g*T+T : ℕ) : ℤ) ≤ tab1 := by exact_mod_cast htab'
  have hcbZ : ((cb+j : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hcb
  push_cast at hspZ hcbZ htabZ
  have hgT0 : (0 : ℤ) ≤ (g : ℤ)*(T : ℤ) := by positivity
  have hHw' : 4*(H : ℤ) ≤ lim.word := by push_cast at hHw; exact hHw
  have hAj : l2wcCnt a Mm j ≤ j := l2wcCnt_le a Mm j
  obtain ⟨A,hA⟩ : ∃ A, A = l2wcCnt a Mm j := ⟨_,rfl⟩
  obtain ⟨B,hB⟩ : ∃ B, B = j-A := ⟨_,rfl⟩
  rw [← hA]
  rw [← hA] at hAj
  rw [← hB]
  obtain ⟨mx,hmx1,hmx2⟩ : ∃ mx : ℕ, (A < B → mx = B) ∧ (¬ A < B → mx = A) :=
    ⟨if A < B then B else A,fun h => if_pos h,fun h => if_neg h⟩
  obtain ⟨c0,hc01,hc02⟩ : ∃ c0 : ℕ, (A < B → c0 = H-1-mx+H) ∧ (¬ A < B → c0 = H-1-mx) :=
    ⟨if A < B then H-1-mx+H else H-1-mx,fun h => if_pos h,fun h => if_neg h⟩
  obtain ⟨c1,hc11,hc12⟩ : ∃ c1 : ℕ, (B < A → c1 = H-1-mx+H+H+H) ∧ (¬ B < A → c1 = H-1-mx+H+H) :=
    ⟨if B < A then H-1-mx+H+H+H else H-1-mx+H+H,fun h => if_pos h,fun h => if_neg h⟩
  have hmax : max A B = mx := by
    by_cases h : A < B
    · rw [hmx1 h]; exact max_eq_right h.le
    · rw [hmx2 h]; exact max_eq_left (by omega)
  have e0 : l2wcCode H false A B = c0 := by
    unfold l2wcCode; rw [hmax]
    by_cases h : A < B
    · have := hc01 h; simp [h]; omega
    · have := hc02 h; simp [h]; omega
  have e1 : l2wcCode H true A B = c1 := by
    unfold l2wcCode; rw [hmax]
    by_cases h : B < A
    · have := hc11 h; simp [h]; omega
    · have := hc12 h; simp [h]; omega
  have hmxj : mx ≤ j := by by_cases h : A < B <;> [rw [hmx1 h]; rw [hmx2 h]] <;> omega
  have hc0H : c0 ≤ 4*H := by by_cases h : A < B <;> [rw [hc01 h]; rw [hc02 h]] <;> omega
  have hc1H : c1 ≤ 4*H := by by_cases h : B < A <;> [rw [hc11 h]; rw [hc12 h]] <;> omega
  have hjW : (j : ℤ) ≤ lim.word := by omega
  refine IMeets.of_body hp ?_
  unfold l2wcVisitBody
  refine IEnds.setThen 0 (l2wc_k_safe (by omega)) (by simp [Expr.val]) (by simp [OracleNativeExpressionReads])
    (by l2wc_tc) ?_
  let I : ℕ → State → Set ℤ → Prop := fun i σ r' => σ.mem = μ ∧ r = r' ∧ σ.loc 0 = j ∧
    σ.loc 1 = cb ∧ σ.loc 2 = Mm ∧ σ.loc 3 = H ∧ σ.loc 4 = tab0 ∧ σ.loc 5 = tab1 ∧ σ.loc 6 = T ∧
    σ.loc 7 = ((g*T : ℕ) : ℤ) ∧ σ.loc 8 = (l2wcCnt a Mm i : ℤ)
  refine IEnds.seq (j*30+10) (Q₁ := fun σ r' => I j σ r') ?_ ?_ (by l2wc_tc)
  · refine IEnds.for I j 20 ?_ ?_ (fun σ r' _ h => h) ?_ hjW (by l2wc_tc)
    · refine ⟨rfl,rfl,?_⟩
      simp [frame,Function.update_apply,l2wcCnt]
    · rintro i σ r' hi h9 ⟨m,rfl,i0,i1,i2,i3,i4,i5,i6,i7,i8⟩
      have hv : (v 1 +' v 9).val σ = ((cb+i : ℕ) : ℤ) := by
        simp only [Expr.val,Op.eval,i1,h9]; push_cast; rfl
      have hm : (M (v 1 +' v 9)).val σ = (a i : ℤ) := by
        change σ.mem ((v 1 +' v 9).val σ).toNat = _
        rw [hv,Int.toNat_natCast,m]; exact ha i hi
      have hsf : (M (v 1 +' v 9)).Safe lim σ := by
        refine ⟨⟨trivial,trivial,?_⟩,?_⟩
        · change |(v 1 +' v 9).val σ| ≤ lim.word; rw [hv,abs_le]; push_cast; constructor <;> omega
        · rw [hv]; exact ⟨by positivity,by push_cast; omega⟩
      have hrd : OracleNativeExpressionReads σ r (M (v 1 +' v 9)) :=
        ⟨⟨trivial,trivial⟩,by rw [hv]; push_cast; exact hL i (by omega) (by exact_mod_cast hi)⟩
      have hcnt := l2wcCnt_succ a Mm i
      have hci : l2wcCnt a Mm i ≤ i := l2wcCnt_le a Mm i
      have hcc : (M (v 1 +' v 9) <' v 2).cost ≤ 10 := by simp [Cond.cost,Expr.cost]
      refine IEnds.ite ⟨hsf,trivial⟩ ⟨hrd,trivial⟩ (fun hc => ?_) (fun hc => ?_) (by omega)
      · have hlt : a i < Mm := by
          have : (a i : ℤ) < Mm := by simp only [Cond.Holds] at hc; rw [hm] at hc; simpa [Expr.val,i2] using hc
          exact_mod_cast this
        refine IEnds.set (by lp_side [i8]) (by simp [OracleNativeExpressionReads])
          (by l2wc_tc) ?_
        refine ⟨by simp [Function.update_apply,h9],m,rfl,?_⟩
        simp [Function.update_apply,i0,i1,i2,i3,i4,i5,i6,i7,Expr.val,Op.eval,i8,hcnt,hlt]
      · have hlt : ¬ a i < Mm := by
          intro h; apply hc; simp only [Cond.Holds]; rw [hm]; simp only [Expr.val,i2]; exact_mod_cast h
        refine IEnds.skip ⟨by simp [Function.update_apply,h9],m,rfl,?_⟩
        simp [Function.update_apply,i0,i1,i2,i3,i4,i5,i6,i7,i8,hcnt,hlt]
    · rintro i σ r' hi h9 ⟨m,rfl,i0,-⟩
      exact ⟨trivial,by simp [Expr.val,i0],trivial⟩
  rintro σ r' ⟨m,rfl,i0,i1,i2,i3,i4,i5,i6,i7,i8⟩
  rw [← hA] at i8
  -- B
  refine l2wc_set' (B : ℤ) (by lp_side [i0,i8]) (by lp_side [i0,i8]) (by lp_side [])
    (by l2wc_tc) ?_
  intro σ1 m1 i10 y1
  replace i3 := (y1 3 (by decide)).trans i3
  replace i4 := (y1 4 (by decide)).trans i4
  replace i5 := (y1 5 (by decide)).trans i5
  replace i6 := (y1 6 (by decide)).trans i6
  replace i7 := (y1 7 (by decide)).trans i7
  replace i8 := (y1 8 (by decide)).trans i8
  -- mx
  refine l2wc_set' (A : ℤ) trivial (by simp [Expr.val,i8]) (by lp_side []) (by l2wc_tc) ?_
  intro σ2 m2 i11 y2
  replace i3 := (y2 3 (by decide)).trans i3
  replace i4 := (y2 4 (by decide)).trans i4
  replace i5 := (y2 5 (by decide)).trans i5
  replace i6 := (y2 6 (by decide)).trans i6
  replace i7 := (y2 7 (by decide)).trans i7
  replace i8 := (y2 8 (by decide)).trans i8
  replace i10 := (y2 10 (by decide)).trans i10
  have hAB : (v 8 <' v 10).Holds σ2 ↔ A < B := by simp [Cond.Holds,Expr.val,i8,i10]
  refine l2wc_iteSet' (mx : ℤ) ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ (fun _ => trivial) (by lp_side [])
    (fun hc => by simp [Expr.val,i10,hmx1 (hAB.1 hc)]) (fun hc => by rw [i11,hmx2 (mt hAB.2 hc)])
    (by l2wc_tc) ?_
  intro σ3 m3 i11 y3
  replace i3 := (y3 3 (by decide)).trans i3
  replace i4 := (y3 4 (by decide)).trans i4
  replace i5 := (y3 5 (by decide)).trans i5
  replace i6 := (y3 6 (by decide)).trans i6
  replace i7 := (y3 7 (by decide)).trans i7
  replace i8 := (y3 8 (by decide)).trans i8
  replace i10 := (y3 10 (by decide)).trans i10
  -- rem
  refine l2wc_set' 0 (l2wc_k_safe (by omega)) (by simp [Expr.val]) (by lp_side [])
    (by l2wc_tc) ?_
  intro σ4 m4 i12 y4
  replace i3 := (y4 3 (by decide)).trans i3
  replace i4 := (y4 4 (by decide)).trans i4
  replace i5 := (y4 5 (by decide)).trans i5
  replace i6 := (y4 6 (by decide)).trans i6
  replace i7 := (y4 7 (by decide)).trans i7
  replace i8 := (y4 8 (by decide)).trans i8
  replace i10 := (y4 10 (by decide)).trans i10
  replace i11 := (y4 11 (by decide)).trans i11
  have hmH : (v 11 <' v 3).Holds σ4 ↔ mx < H := by simp [Cond.Holds,Expr.val,i11,i3]
  refine l2wc_iteSet' ((H-1-mx : ℕ) : ℤ) ⟨trivial,trivial⟩ ⟨trivial,trivial⟩
    (fun hc => by have := hmH.1 hc; lp_side [i3,i11]) (by lp_side [])
    (fun hc => by have := hmH.1 hc; simp [Expr.val,Op.eval,i3,i11]; omega)
    (fun hc => by have := mt hmH.2 hc; rw [i12]; omega)
    (by l2wc_tc) ?_
  intro σ5 m5 i12 y5
  replace i3 := (y5 3 (by decide)).trans i3
  replace i4 := (y5 4 (by decide)).trans i4
  replace i5 := (y5 5 (by decide)).trans i5
  replace i6 := (y5 6 (by decide)).trans i6
  replace i7 := (y5 7 (by decide)).trans i7
  replace i8 := (y5 8 (by decide)).trans i8
  replace i10 := (y5 10 (by decide)).trans i10
  -- c0
  refine l2wc_set' ((H-1-mx : ℕ) : ℤ) trivial (by simp [Expr.val,i12]) (by lp_side [])
    (by l2wc_tc) ?_
  intro σ6 m6 i13 y6
  replace i3 := (y6 3 (by decide)).trans i3
  replace i4 := (y6 4 (by decide)).trans i4
  replace i5 := (y6 5 (by decide)).trans i5
  replace i6 := (y6 6 (by decide)).trans i6
  replace i7 := (y6 7 (by decide)).trans i7
  replace i8 := (y6 8 (by decide)).trans i8
  replace i10 := (y6 10 (by decide)).trans i10
  replace i12 := (y6 12 (by decide)).trans i12
  have hAB6 : (v 8 <' v 10).Holds σ6 ↔ A < B := by simp [Cond.Holds,Expr.val,i8,i10]
  refine l2wc_iteSet' (c0 : ℤ) ⟨trivial,trivial⟩ ⟨trivial,trivial⟩
    (fun hc => by have := hAB6.1 hc; lp_side [i3,i12]) (by lp_side [])
    (fun hc => by have := hc01 (hAB6.1 hc); simp [Expr.val,Op.eval,i3,i12]; omega)
    (fun hc => by have := hc02 (mt hAB6.2 hc); rw [i13]; omega)
    (by l2wc_tc) ?_
  intro σ7 m7 i13 y7
  replace i3 := (y7 3 (by decide)).trans i3
  replace i4 := (y7 4 (by decide)).trans i4
  replace i5 := (y7 5 (by decide)).trans i5
  replace i6 := (y7 6 (by decide)).trans i6
  replace i7 := (y7 7 (by decide)).trans i7
  replace i8 := (y7 8 (by decide)).trans i8
  replace i10 := (y7 10 (by decide)).trans i10
  replace i12 := (y7 12 (by decide)).trans i12
  -- c1
  refine l2wc_set' ((H-1-mx+H+H : ℕ) : ℤ) (by lp_side [i3,i12]) (by simp [Expr.val,Op.eval,i3,i12] <;> omega)
    (by lp_side []) (by l2wc_tc) ?_
  intro σ8 m8 i14 y8
  replace i3 := (y8 3 (by decide)).trans i3
  replace i4 := (y8 4 (by decide)).trans i4
  replace i5 := (y8 5 (by decide)).trans i5
  replace i6 := (y8 6 (by decide)).trans i6
  replace i7 := (y8 7 (by decide)).trans i7
  replace i8 := (y8 8 (by decide)).trans i8
  replace i10 := (y8 10 (by decide)).trans i10
  replace i13 := (y8 13 (by decide)).trans i13
  have hBA : (v 10 <' v 8).Holds σ8 ↔ B < A := by simp [Cond.Holds,Expr.val,i8,i10]
  refine l2wc_iteSet' (c1 : ℤ) ⟨trivial,trivial⟩ ⟨trivial,trivial⟩
    (fun hc => by have := hBA.1 hc; lp_side [i3,i14]) (by lp_side [])
    (fun hc => by have := hc11 (hBA.1 hc); simp [Expr.val,Op.eval,i3,i14]; omega)
    (fun hc => by have := hc12 (mt hBA.2 hc); rw [i14]; omega)
    (by l2wc_tc) ?_
  intro σ9 m9 i14 y9
  replace i4 := (y9 4 (by decide)).trans i4
  replace i5 := (y9 5 (by decide)).trans i5
  replace i6 := (y9 6 (by decide)).trans i6
  replace i7 := (y9 7 (by decide)).trans i7
  replace i13 := (y9 13 (by decide)).trans i13
  have hm9 : σ9.mem = μ := by rw [m9,m8,m7,m6,m5,m4,m3,m2,m1,m]
  -- the fills
  have hfa : ∀ (q : ℕ) (hq : σ9.loc q = ((tab0 : ℕ) : ℤ) ∨ σ9.loc q = ((tab1 : ℕ) : ℤ)),
      (v q +' v 7).Safe lim σ9 ∧ OracleNativeExpressionReads σ9 r (v q +' v 7) := by
    intro q hq
    refine ⟨?_,by simp [OracleNativeExpressionReads]⟩
    rcases hq with hq|hq <;> lp_side [hq,i7]
  refine IEnds.callThen (fill_imeets (d := d+1) (μ := σ9.mem) (r := r) (dst := tab0+g*T) (n := T)
    (x := (c0 : ℤ)) hFill hw (by omega)) ?_ ?_ ?_ hd ?_ ?_
  · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl|rfl|rfl
    · exact (hfa 4 (Or.inl i4)).1
    · trivial
    · trivial
  · simp [Expr.val,Op.eval,i4,i6,i7,i13]
  · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl|rfl|rfl
    · exact (hfa 4 (Or.inl i4)).2
    · trivial
    · trivial
  · l2wc_tc
  rintro ret μ2 r2 ⟨hz0,hso0,hr0,hd0⟩
  have j5 : (Function.update σ9.loc 15 ret) 5 = ((tab1 : ℕ) : ℤ) := by simp [Function.update_apply,i5]
  have j6 : (Function.update σ9.loc 15 ret) 6 = T := by simp [Function.update_apply,i6]
  have j7 : (Function.update σ9.loc 15 ret) 7 = ((g*T : ℕ) : ℤ) := by simp [Function.update_apply,i7]
  have j14 : (Function.update σ9.loc 15 ret) 14 = c1 := by simp [Function.update_apply,i14]
  refine IEnds.callThen (fill_imeets (d := d+1) (μ := μ2) (r := r2) (dst := tab1+g*T) (n := T)
    (x := (c1 : ℤ)) hFill hw (by omega)) ?_ ?_ ?_ hd ?_ ?_
  · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl|rfl|rfl
    · lp_side [i5,i6,i7]
    · trivial
    · trivial
  · simp [Expr.val,Op.eval,Function.update_apply,i5,i6,i7,i14]
  · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  · l2wc_tc
  rintro ret' μ3 r3 ⟨hz1,hso1,hr1,hd1⟩
  refine IEnds.set (l2wc_k_safe (by omega)) (by simp [OracleNativeExpressionReads])
    (by l2wc_tc) ?_
  have hout1 : ∀ z, (z < tab1+g*T ∨ tab1+g*T+T ≤ z) → μ3 z = μ2 z := fun z hz =>
    (hso1 z (by simp only [Outside]; omega))
  have hout0 : ∀ z, (z < tab0+g*T ∨ tab0+g*T+T ≤ z) → μ2 z = μ z := fun z hz => by
    rw [← hm9]; exact (hso0 z (by simp only [Outside]; omega))
  refine ⟨fun u hu => ⟨?_,?_⟩,fun z h0 h1 => ?_,hr0.trans hr1,fun i a b => hr1 (hd0 i a b),hd1⟩
  · show μ3 _ = _
    rw [hout1 _ (by omega),← add_assoc,hz0 u hu,e0]
  · show μ3 _ = _
    rw [← add_assoc,hz1 u hu,e1]
  · show μ3 _ = _
    rw [hout1 z h1,hout0 z h0]

/-- Time of one size. -/
def l2wcChanTime (S j T : ℕ) : ℕ := S.choose j*(100*S+30*T+400)+20*S+80

theorem l2wc_callThen' {σ : State} {r : Set ℤ} {T p x : ℕ} {args : List Expr}
    {vals : List ℤ} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt}
    {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R)
    (ha : ∀ e ∈ args, e.Safe lim σ) (hv : args.map (·.val σ) = vals)
    (hra : ∀ e ∈ args, OracleNativeExpressionReads σ r e) (hd : d < lim.depth)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' → ∀ σ' : State, σ'.mem = μ' → σ'.loc x = ret →
      (∀ y, y ≠ x → σ'.loc y = σ.loc y) →
      IEnds lim P d s σ' r' (T-((args.map Expr.cost).sum+2+T')) Q) :
    IEnds lim P d (.call p args x ;; s) σ r T Q :=
  IEnds.callThen hp ha hv hra hd hT fun ret μ' r' hR =>
    h ret μ' r' hR _ rfl (by simp) fun y hy => by simp [Function.update_apply,hy]

theorem l2wc_call' {σ : State} {r : Set ℤ} {T p x : ℕ} {args : List Expr}
    {vals : List ℤ} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R)
    (ha : ∀ e ∈ args, e.Safe lim σ) (hv : args.map (·.val σ) = vals)
    (hra : ∀ e ∈ args, OracleNativeExpressionReads σ r e) (hd : d < lim.depth)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' → ∀ σ' : State, σ'.mem = μ' → σ'.loc x = ret →
      (∀ y, y ≠ x → σ'.loc y = σ.loc y) → Q σ' r') :
    IEnds lim P d (.call p args x) σ r T Q :=
  IEnds.call hp ha hv hra hd hT fun ret μ' r' hR =>
    h ret μ' r' hR _ rfl (by simp) fun y hy => by simp [Function.update_apply,hy]

theorem l2wc_dense_snoc {r : Set ℤ} {b0 : ℤ} {g t T : ℕ}
    (h1 : oracleLightDenseSpan r (b0+(g : ℤ)*T) ((t : ℤ)*T))
    (h2 : oracleLightDenseSpan r (b0+((g+t : ℕ) : ℤ)*T) T) :
    oracleLightDenseSpan r (b0+(g : ℤ)*T) (((t+1 : ℕ) : ℤ)*T) := by
  intro i h0 h1'
  push_cast at h1' h2
  by_cases hi : i < (t : ℤ)*T
  · exact h1 i h0 hi
  · have := h2 (i-(t : ℤ)*T) (by linarith) (by linarith)
    convert this using 1; ring

theorem l2wc_dense_zero {r : Set ℤ} {b0 : ℤ} {T : ℕ} :
    oracleLightDenseSpan r b0 (((0 : ℕ) : ℤ)*T) := fun i h0 h1 => by simp at h1; omega

theorem l2wc_chan_arith (X Y j S : ℕ) (hj : j ≤ S) (h : X ≤ Y) :
    X+(1+1+1+1) ≤ Y+20*S+80-(1+(1+(1+0))+2+(16*j+15))-(1+1) := by omega

set_option maxHeartbeats 1600000 in
/-- All subsets of one size. -/
theorem l2wc_chan_imeets {p pSuffix pStep pVisit pFill pPivot j S cb Mm H tab0 tab1 T g0 : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ}
    (hp : P[p]? = some (l2wcChanBody pSuffix pStep pVisit))
    (hVisit : P[pVisit]? = some (l2wcVisitBody pFill)) (hFill : P[pFill]? = some fillBody)
    (hSuffix : P[pSuffix]? = some selectorSubsetSuffixBody)
    (hStep : P[pStep]? = some (selectorSubsetStepBody pPivot pSuffix))
    (hPivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hd : d+2 < lim.depth) (hw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hj : j ≤ S) (hH : 1 ≤ H) (hHw : ((4*H : ℕ) : ℤ) ≤ lim.word) (hMw : (Mm : ℤ) ≤ lim.word)
    (hcb : cb+S ≤ tab0) (htab : tab0+(g0+S.choose j)*T ≤ tab1)
    (hsp : tab1+(g0+S.choose j)*T ≤ lim.space) :
    IMeets lim P p d [(j : ℤ),(S : ℤ),(cb : ℤ),(Mm : ℤ),(H : ℤ),(tab0 : ℤ),(tab1 : ℤ),(T : ℤ),
      ((g0*T : ℕ) : ℤ)] μ r
      (l2wcChanTime S j T) fun ret μ' r' =>
        ret = (((g0+S.choose j)*T : ℕ) : ℤ) ∧
        (∀ t < S.choose j, ∀ u < T,
          μ' (tab0+((g0+t)*T+u)) = (l2wcCode H false (l2wcLow S Mm j t) (j-l2wcLow S Mm j t) : ℤ) ∧
          μ' (tab1+((g0+t)*T+u)) = (l2wcCode H true (l2wcLow S Mm j t) (j-l2wcLow S Mm j t) : ℤ)) ∧
        (∀ z, (z < cb ∨ (cb+S ≤ z ∧ z < tab0+g0*T) ∨ (tab0+(g0+S.choose j)*T ≤ z ∧ z < tab1+g0*T) ∨
          tab1+(g0+S.choose j)*T ≤ z) → μ' z = μ z) ∧
        r ⊆ r' ∧ oracleLightDenseSpan r' (tab0+g0*T) ((S.choose j : ℕ)*T) ∧
        oracleLightDenseSpan r' (tab1+g0*T) ((S.choose j : ℕ)*T) := by
  unfold l2wcChanTime
  obtain ⟨C,hCdef⟩ : ∃ C, C = S.choose j := ⟨_,rfl⟩
  rw [← hCdef] at htab hsp ⊢
  have hC : 0 < C := hCdef ▸ Nat.choose_pos hj
  have hSw : (S : ℤ) ≤ lim.word := by
    have : cb+S ≤ lim.space := by omega
    have h2 : ((cb+S : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
    push_cast at h2; omega
  obtain ⟨a,ha⟩ : ∃ a : ℕ → ℕ → ℕ, a = fun t => (selectorSubsetSequence hj t).coords := ⟨_,rfl⟩
  have hav : ∀ t, ∀ i < j, a t i < S := fun t i hi => by
    subst ha; exact (selectorSubsetSequence hj t).coords_valid.1 i hi
  have ha0 : ∀ i < j, a 0 i = i := fun i hi => by subst ha; exact selectorSubsetSequence_first hj i hi
  have haS : ∀ t < C, ∀ i < j, a (t+1) i =
      if selectorSubsetPivot (a t) S j j = 0 ∨ i < selectorSubsetPivot (a t) S j j-1 then a t i
      else a t (selectorSubsetPivot (a t) S j j-1)+1+(i-(selectorSubsetPivot (a t) S j j-1)) :=
    fun t ht i hi => by subst ha; exact selectorSubsetSequence_step hj (hCdef ▸ ht) hi
  have haE : ∀ t < C, (selectorSubsetPivot (a t) S j j = 0 ↔ ¬ t+1 < C) := fun t ht => by
    subst ha; subst hCdef; exact selectorSubsetSequence_stop hj ht
  have hlow : ∀ t, l2wcLow S Mm j t = l2wcCnt (a t) Mm j := fun t => by
    subst ha; unfold l2wcLow l2wcCnt; rw [dif_pos hj]
  let I : ℕ → State → Set ℤ → Prop := fun t σ r' =>
    σ.loc 0 = j ∧ σ.loc 1 = S ∧ σ.loc 2 = cb ∧ σ.loc 3 = Mm ∧ σ.loc 4 = H ∧ σ.loc 5 = tab0 ∧
    σ.loc 6 = tab1 ∧ σ.loc 7 = T ∧ σ.loc 8 = (((g0+t)*T : ℕ) : ℤ) ∧
    σ.loc 9 = (if t < C then 1 else 0) ∧
    (∀ i < j, σ.mem (cb+i) = (a t i : ℤ)) ∧
    (∀ t' < t, ∀ u < T,
      σ.mem (tab0+((g0+t')*T+u)) = (l2wcCode H false (l2wcLow S Mm j t') (j-l2wcLow S Mm j t') : ℤ) ∧
      σ.mem (tab1+((g0+t')*T+u)) = (l2wcCode H true (l2wcLow S Mm j t') (j-l2wcLow S Mm j t') : ℤ)) ∧
    (∀ z, (z < cb ∨ (cb+S ≤ z ∧ z < tab0+g0*T) ∨ (tab0+(g0+t)*T ≤ z ∧ z < tab1+g0*T) ∨
      tab1+(g0+t)*T ≤ z) → σ.mem z = μ z) ∧
    r ⊆ r' ∧ oracleLightDenseSpan r' cb j ∧ oracleLightDenseSpan r' (tab0+g0*T) ((t : ℕ)*T) ∧
    oracleLightDenseSpan r' (tab1+g0*T) ((t : ℕ)*T)
  refine IMeets.of_body hp ?_
  unfold l2wcChanBody
  -- the first subset
  refine l2wc_callThen' (l2wc_suffix_imeets (d := d+1) (len := j) (ptr := cb) (first := 0) (μ := μ) (r := r)
    hSuffix (by omega) (by push_cast; omega) hw (by omega)) ?_ ?_ ?_ (by omega) (by l2wc_tc) ?_
  · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl|rfl|rfl
    · trivial
    · trivial
    · exact l2wc_k_safe (by omega)
  · simp [Expr.val,frame]
  · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  intro ret μ1 r1 ⟨hc1,hso1,hr1,hd1⟩ σ1 m1 _ y1
  refine l2wc_set' 1 (l2wc_k_safe (by omega)) (by simp [Expr.val])
    (by simp [OracleNativeExpressionReads]) (by l2wc_tc) ?_
  intro σ2 m2 i9 y2
  have hfr : ∀ q, q ≠ 9 → σ2.loc q = (frame [(j : ℤ),(S : ℤ),(cb : ℤ),(Mm : ℤ),(H : ℤ),(tab0 : ℤ),
      (tab1 : ℤ),(T : ℤ),((g0*T : ℕ) : ℤ)]) q := fun q hq => by rw [y2 q hq,y1 q hq]
  have hb : ∀ t < C, (g0+t+1)*T ≤ (g0+C)*T := fun t ht => Nat.mul_le_mul_right _ (by omega)
  have hW : IEnds lim P d (.while (k 0 <' v 9)
      (.call pVisit [v 0, v 2, v 3, v 4, v 5, v 6, v 7, v 8] 10 ;;
       .set 8 (v 8 +' v 7) ;;
       .call pStep [v 0, v 1, v 2] 9)) σ2 r1
      (C*((k 0 <' v 9).cost+1+(100*j+30*T+330))+((k 0 <' v 9).cost+1)) (fun σ r' => I C σ r') := by
    refine IEnds.while I C (100*j+30*T+330) ?_ ?_ ?_
    · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,fun t' ht' => by omega,?_,hr1,hd1,
        l2wc_dense_zero,l2wc_dense_zero⟩
      all_goals first
        | (rw [hfr _ (by decide)]; simp [frame])
        | skip
      · rw [i9,if_pos hC]
      · intro i hi
        rw [m2,m1,hc1 i hi,ha0 i hi]; simp
      · intro z hz
        rw [m2,m1]
        exact hso1 z (by simp only [Outside]; omega)
    · rintro t σ r' ht ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,iA,iV,iM,iL,iD,iD0,iD1⟩
      have hbt := hb t ht
      have hsm : (g0+t+1)*T = (g0+t)*T+T := by ring
      have hmono : g0*T ≤ (g0+t)*T := Nat.mul_le_mul_right _ (by omega)
      have hsm' : (g0+(t+1))*T = (g0+t)*T+T := by ring
      refine ⟨⟨l2wc_k_safe (by omega),trivial⟩,?_,⟨trivial,trivial⟩,?_⟩
      · simp only [Cond.Holds,Expr.val,f9,if_pos ht]; norm_num
      -- the visit
      refine l2wc_callThen' (l2wc_visit_imeets (d := d+1) (j := j) (cb := cb) (Mm := Mm) (H := H)
        (tab0 := tab0) (tab1 := tab1) (T := T) (g := g0+t) (μ := σ.mem) (r := r') (a t) hVisit hFill
        (by omega) hw h100 iA iD (by omega) hH hHw hMw (by omega) (by omega)) ?_ ?_ ?_ (by omega)
        (by l2wc_tc) ?_
      · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
      · simp only [List.map_cons,List.map_nil,Expr.val,f0,f2,f3,f4,f5,f6,f7,f8]
      · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
      intro ret2 μ2 r2 ⟨hv2,hK2,hr2,hdv0,hdv1⟩ σa ma _ ya
      have h1 : (g0+t)*T+T ≤ lim.space := by omega
      have hbZ : (((g0+t)*T : ℕ) : ℤ)+T ≤ lim.word := by
        have h2 : (((g0+t)*T+T : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h1) hw
        rw [Nat.cast_add] at h2; exact h2
      have fa8 : σa.loc 8 = (((g0+t)*T : ℕ) : ℤ) := (ya 8 (by decide)).trans f8
      have fa7 : σa.loc 7 = T := (ya 7 (by decide)).trans f7
      refine l2wc_set' ((((g0+t+1)*T : ℕ)) : ℤ) ⟨trivial,trivial,?_⟩ ?_ (by simp [OracleNativeExpressionReads])
        (by l2wc_tc) ?_
      · simp only [Expr.val,Op.eval,fa8,fa7,abs_le]; constructor <;> omega
      · simp only [Expr.val,Op.eval,fa8,fa7]; push_cast; ring
      intro σb mb fb8 yb
      have hyb : ∀ q, q ≠ 8 → q ≠ 10 → σb.loc q = σ.loc q := fun q h8 h10 => by
        rw [yb q h8,ya q h10]
      have hmb : σb.mem = μ2 := by rw [mb,ma]
      have hA2 : ∀ i < j, σb.mem (cb+i) = (a t i : ℤ) := fun i hi => by
        rw [hmb,hK2 _ (Or.inl (by omega)) (Or.inl (by omega))]; exact iA i hi
      -- the step
      refine l2wc_call' (l2wc_step_imeets (d := d+1) (k := j) (n := S) (ptr := cb) (μ := σb.mem) (r := r2) (a t)
        hStep hPivot hSuffix hA2 (hav t) hj (by omega) hSw hw (by omega) (by omega)
        (fun i h0 h1 => hr2 (iD i h0 h1))) ?_ ?_ ?_ (by omega) (by l2wc_tc) ?_
      · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl <;> trivial
      · simp [Expr.val,hyb 0 (by decide) (by decide),hyb 1 (by decide) (by decide),
          hyb 2 (by decide) (by decide),f0,f1,f2]
      · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl <;> trivial
      intro ret3 μ3 r3 ⟨hst,hr3,hd3⟩ σc mc fc9 yc
      have hyc : ∀ q, q ≠ 9 → q ≠ 8 → q ≠ 10 → σc.loc q = σ.loc q := fun q h9 h8 h10 => by
        rw [yc q h9,hyb q h8 h10]
      dsimp only at hst
      have hE := haE t ht
      have hK3 : ∀ z, (z < cb ∨ cb+j ≤ z) → μ3 z = μ2 z := by
        intro z hz
        by_cases hq : selectorSubsetPivot (a t) S j j = 0
        · rw [if_pos hq] at hst; rw [hst.2,hmb]
        · rw [if_neg hq] at hst; rw [← hmb]; exact hst.2.2 z (by simp only [Outside]; omega)
      have hret : ret3 = (if t+1 < C then 1 else 0) := by
        by_cases hq : selectorSubsetPivot (a t) S j j = 0
        · rw [if_pos hq] at hst; rw [hst.1,if_neg (hE.1 hq)]
        · rw [if_neg hq] at hst; rw [hst.1,if_pos (by by_contra h; exact hq (hE.2 h))]
      refine ⟨(hyc 0 (by decide) (by decide) (by decide)).trans f0,
        (hyc 1 (by decide) (by decide) (by decide)).trans f1,
        (hyc 2 (by decide) (by decide) (by decide)).trans f2,
        (hyc 3 (by decide) (by decide) (by decide)).trans f3,
        (hyc 4 (by decide) (by decide) (by decide)).trans f4,
        (hyc 5 (by decide) (by decide) (by decide)).trans f5,
        (hyc 6 (by decide) (by decide) (by decide)).trans f6,
        (hyc 7 (by decide) (by decide) (by decide)).trans f7,
        (yc 8 (by decide)).trans fb8,fc9.trans hret,?_,?_,?_,iL.trans (hr2.trans hr3),hd3,
        l2wc_dense_snoc (l2wc_dense_mono iD0 (hr2.trans hr3)) (l2wc_dense_mono hdv0 hr3),
        l2wc_dense_snoc (l2wc_dense_mono iD1 (hr2.trans hr3)) (l2wc_dense_mono hdv1 hr3)⟩
      · intro i hi
        rw [mc,haS t ht i hi]
        by_cases hq : selectorSubsetPivot (a t) S j j = 0
        · rw [if_pos (Or.inl hq)]
          rw [if_pos hq] at hst; rw [hst.2,hA2 i hi]
        · rw [if_neg hq] at hst
          rw [hst.2.1 i hi]
          by_cases hi' : i < selectorSubsetPivot (a t) S j j-1
          · simp [hq,hi']
          · simp [hq,hi']
      · intro t' ht' u hu
        rw [mc]
        have hmu : (g0+t')*T+u < (g0+t+1)*T := by
          have : (g0+t'+1)*T ≤ (g0+t+1)*T := Nat.mul_le_mul_right _ (by omega)
          have : (g0+t'+1)*T = (g0+t')*T+T := by ring
          omega
        rw [hK3 _ (Or.inr (by omega)),hK3 _ (Or.inr (by omega))]
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with h|rfl
        · have hlt' : (g0+t')*T+u < (g0+t)*T := by
            have : (g0+t'+1)*T ≤ (g0+t)*T := Nat.mul_le_mul_right _ (by omega)
            have : (g0+t'+1)*T = (g0+t')*T+T := by ring
            omega
          rw [hK2 _ (Or.inl (by omega)) (Or.inl (by omega)),
            hK2 _ (Or.inr (by omega)) (Or.inl (by omega))]
          exact iV t' h u hu
        · rw [hlow]; exact hv2 u hu
      · intro z hz
        rw [mc,hK3 z (by omega),hK2 z (by omega) (by omega)]
        exact iM z (by omega)
    · intro σ r' hI
      have f9 := hI.2.2.2.2.2.2.2.2.2.1
      refine ⟨⟨l2wc_k_safe (by omega),trivial⟩,?_,⟨trivial,trivial⟩,hI⟩
      simp [Cond.Holds,Expr.val,f9]
  have hCb : C*((k 0 <' v 9).cost+1+(100*j+30*T+330)) ≤ C*(100*S+30*T+400) :=
    Nat.mul_le_mul_left _ (by simp only [Cond.cost,Expr.cost]; omega)
  refine IEnds.seq _ hW ?_ ?_
  · rintro σ r' ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,iA,iV,iM,iL,iD,iD0,iD1⟩
    refine IEnds.set trivial trivial (by
      simp only [Cond.cost,Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hCb ⊢
      omega) ?_
    exact ⟨by simp [Expr.val,f8],iV,iM,iL,iD0,iD1⟩
  · simp only [Cond.cost,Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hCb ⊢
    exact l2wc_chan_arith _ _ j S hj hCb

/-- (part) The tables. -/
theorem l2wc_tables_imeets {p pChan pVisit pFill pSuffix pStep pPivot cut S Mm H cb tab0 tab1 T : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ}
    (hp : P[p]? = some (l2wcTablesBody pChan))
    (hChan : P[pChan]? = some (l2wcChanBody pSuffix pStep pVisit))
    (hVisit : P[pVisit]? = some (l2wcVisitBody pFill)) (hFill : P[pFill]? = some fillBody)
    (hSuffix : P[pSuffix]? = some selectorSubsetSuffixBody)
    (hStep : P[pStep]? = some (selectorSubsetStepBody pPivot pSuffix))
    (hPivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hd : d+3 < lim.depth) (hw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hcut : cut ≤ S+1) (hcw : (cut : ℤ) ≤ lim.word) (hH : 1 ≤ H) (hHw : ((4*H : ℕ) : ℤ) ≤ lim.word)
    (hMw : (Mm : ℤ) ≤ lim.word)
    (hcb : cb+S ≤ tab0) (htab : tab0+l2wcPre S cut*T ≤ tab1)
    (hsp : tab1+l2wcPre S cut*T ≤ lim.space) :
    IMeets lim P p d [(cut : ℤ),(S : ℤ),(cb : ℤ),(Mm : ℤ),(H : ℤ),(tab0 : ℤ),(tab1 : ℤ),(T : ℤ)] μ r
      (l2wcTablesTime S cut T) fun _ μ' r' =>
        (∀ j < cut, ∀ t < S.choose j, ∀ u < T,
          μ' (tab0+((l2wcPre S j+t)*T+u)) =
            (l2wcCode H false (l2wcLow S Mm j t) (j-l2wcLow S Mm j t) : ℤ) ∧
          μ' (tab1+((l2wcPre S j+t)*T+u)) =
            (l2wcCode H true (l2wcLow S Mm j t) (j-l2wcLow S Mm j t) : ℤ)) ∧
        (∀ z, (z < cb ∨ tab1+l2wcPre S cut*T ≤ z) → μ' z = μ z) ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' tab0 (l2wcPre S cut*T) ∧
        oracleLightDenseSpan r' tab1 (l2wcPre S cut*T) := by
  unfold l2wcTablesTime
  have hcm := Nat.mul_le_mul_left cut (show 20*S+99 ≤ 20*S+100 by omega)
  set pre := l2wcPre S with hpre
  have hpreS : ∀ jj, pre (jj+1) = pre jj+S.choose jj := fun jj => by
    simp only [hpre,l2wcPre,Finset.sum_range_succ]
  have hpreM : ∀ a b, a ≤ b → pre a ≤ pre b := fun a b h => by
    simp only [hpre,l2wcPre]; exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)
  let I : ℕ → State → Set ℤ → Prop := fun jj σ r' =>
    σ.loc 0 = cut ∧ σ.loc 1 = S ∧ σ.loc 2 = cb ∧ σ.loc 3 = Mm ∧ σ.loc 4 = H ∧ σ.loc 5 = tab0 ∧
    σ.loc 6 = tab1 ∧ σ.loc 7 = T ∧ σ.loc 8 = ((pre jj*T : ℕ) : ℤ) ∧
    (∀ j < jj, ∀ t < S.choose j, ∀ u < T,
      σ.mem (tab0+((pre j+t)*T+u)) = (l2wcCode H false (l2wcLow S Mm j t) (j-l2wcLow S Mm j t) : ℤ) ∧
      σ.mem (tab1+((pre j+t)*T+u)) = (l2wcCode H true (l2wcLow S Mm j t) (j-l2wcLow S Mm j t) : ℤ)) ∧
    (∀ z, (z < cb ∨ (cb+S ≤ z ∧ z < tab0) ∨ (tab0+pre jj*T ≤ z ∧ z < tab1) ∨ tab1+pre jj*T ≤ z) →
      σ.mem z = μ z) ∧
    r ⊆ r' ∧ oracleLightDenseSpan r' tab0 ((pre jj : ℕ)*T) ∧ oracleLightDenseSpan r' tab1 ((pre jj : ℕ)*T)
  refine IMeets.of_body hp ?_
  unfold l2wcTablesBody
  refine IEnds.setThen 0 (l2wc_k_safe (by omega)) (by simp [Expr.val])
    (by simp [OracleNativeExpressionReads]) (by l2wc_tc) ?_
  have hsum : ∑ jj ∈ Finset.range cut, ((v 0).cost+(9+2+l2wcChanTime S jj T)+7) =
      pre cut*(100*S+30*T+400)+cut*(20*S+99) := by
    have hc : (v 0).cost = 1 := rfl
    rw [hc]; simp only [l2wcChanTime]
    rw [Finset.sum_congr rfl (fun jj _ => show 1+(9+2+(S.choose jj*(100*S+30*T+400)+20*S+80))+7 =
      S.choose jj*(100*S+30*T+400)+(20*S+99) by ring),Finset.sum_add_distrib,← Finset.sum_mul]
    simp [hpre,l2wcPre]
  refine IEnds.seq (pre cut*(100*S+30*T+400)+cut*(20*S+99)+6) (Q₁ := fun σ r' => I cut σ r') ?_ ?_
    (by l2wc_tc)
  · refine IEnds.forVar I cut (fun jj => 9+2+l2wcChanTime S jj T) ?_ ?_ (fun σ r' _ h => h) ?_ hcw
      (by beta_reduce; rw [hsum]; simp only [Expr.cost]; omega)
    · refine ⟨by simp [frame,Function.update_apply],by simp [frame,Function.update_apply],
        by simp [frame,Function.update_apply],by simp [frame,Function.update_apply],
        by simp [frame,Function.update_apply],by simp [frame,Function.update_apply],
        by simp [frame,Function.update_apply],by simp [frame,Function.update_apply],
        by simp [frame,Function.update_apply,hpre,l2wcPre],fun j hj => by omega,fun z _ => rfl,subset_rfl,
        fun i h0 h1 => by simp [hpre,l2wcPre] at h1; omega,fun i h0 h1 => by simp [hpre,l2wcPre] at h1; omega⟩
    · rintro jj σ r' hjj h9 ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,iV,iM,iL,iD0,iD1⟩
      have hjS : jj ≤ S := by omega
      have hm1 : (pre jj+S.choose jj)*T = pre (jj+1)*T := by rw [hpreS]
      have hm2 : pre jj*T ≤ pre (jj+1)*T := Nat.mul_le_mul_right _ (hpreM _ _ (by omega))
      have hm3 : pre (jj+1)*T ≤ pre cut*T := Nat.mul_le_mul_right _ (hpreM _ _ hjj)
      refine l2wc_call' (l2wc_chan_imeets (d := d+1) (j := jj) (S := S) (cb := cb) (Mm := Mm) (H := H)
        (tab0 := tab0) (tab1 := tab1) (T := T) (g0 := pre jj) (μ := σ.mem) (r := r') hChan hVisit hFill
        hSuffix hStep hPivot (by omega) hw h100 hjS hH hHw hMw hcb (by omega) (by omega)) ?_ ?_ ?_
        (by omega) (by l2wc_tc) ?_
      · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
      · simp only [List.map_cons,List.map_nil,Expr.val,i0,i1,i2,i3,i4,i5,i6,i7,i8,h9]
      · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
      intro ret μ' r'' ⟨hret,hV,hK,hL,hD0,hD1⟩ σ' m' f8 y'
      have hu : ∀ q, q ≠ 9 → q ≠ 8 →
          ({σ' with loc := Function.update σ'.loc 9 ((jj : ℤ)+1)} : State).loc q = σ.loc q :=
        fun q h9 h8 => by simp [Function.update_apply,h9,y' q h8]
      refine ⟨(y' 9 (by decide)).trans h9,(hu 0 (by decide) (by decide)).trans i0,
        (hu 1 (by decide) (by decide)).trans i1,(hu 2 (by decide) (by decide)).trans i2,
        (hu 3 (by decide) (by decide)).trans i3,(hu 4 (by decide) (by decide)).trans i4,
        (hu 5 (by decide) (by decide)).trans i5,(hu 6 (by decide) (by decide)).trans i6,
        (hu 7 (by decide) (by decide)).trans i7,?_,?_,?_,iL.trans hL,?_,?_⟩
      · show (Function.update σ'.loc 9 ((jj : ℤ)+1)) 8 = _
        rw [Function.update_apply,if_neg (by decide),f8,hret,hm1]
      · intro j hj t ht u hu'
        show σ'.mem _ = _ ∧ σ'.mem _ = _
        rw [m']
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|rfl
        · have h1 : pre j+t+1 ≤ pre jj := by
            have := hpreS j; have := hpreM (j+1) jj (by omega); omega
          have h3 : (pre j+t+1)*T ≤ pre jj*T := Nat.mul_le_mul_right _ h1
          have h4 : (pre j+t+1)*T = (pre j+t)*T+T := by ring
          rw [hK _ (Or.inr (Or.inl ⟨by omega,by omega⟩)),
            hK _ (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)))]
          exact iV j h t ht u hu'
        · exact hV t ht u hu'
      · intro z hz
        show σ'.mem z = _
        rw [m',hK z (by omega)]
        exact iM z (by omega)
      · show oracleLightDenseSpan r'' tab0 (((pre (jj+1) : ℕ) : ℤ)*T)
        have e : ((pre (jj+1) : ℕ) : ℤ)*T = (pre jj : ℤ)*T+((S.choose jj : ℕ) : ℤ)*T := by
          rw [hpreS]; push_cast; ring
        rw [e]; exact l2wc_dense_append (l2wc_dense_mono iD0 hL) hD0
      · show oracleLightDenseSpan r'' tab1 (((pre (jj+1) : ℕ) : ℤ)*T)
        have e : ((pre (jj+1) : ℕ) : ℤ)*T = (pre jj : ℤ)*T+((S.choose jj : ℕ) : ℤ)*T := by
          rw [hpreS]; push_cast; ring
        rw [e]; exact l2wc_dense_append (l2wc_dense_mono iD1 hL) hD1
    · rintro jj σ r' hjj h9 ⟨i0,-⟩
      exact ⟨trivial,by simp [Expr.val,i0],trivial⟩
  · rintro σ r' ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,iV,iM,iL,iD0,iD1⟩
    refine IEnds.set trivial trivial (by l2wc_tc) ?_
    exact ⟨iV,fun z hz => iM z (by omega),iL,iD0,iD1⟩

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, A1: stores of a list of atoms
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

/-- Stores `es[j]` at `v c + (i+j)`. -/
def wbA1St (c : ℕ) : List Expr → ℕ → Stmt
  | [], _ => .skip
  | e :: es, i => .store (v c +' Light.k i) e ;; wbA1St c es (i+1)

/-- Registers and constants. -/
def wbA1Atom : Expr → Prop
  | .const _ => True
  | .var _ => True
  | _ => False

theorem wbA1Atom_cost {e : Expr} (h : wbA1Atom e) : e.cost = 1 := by
  cases e <;> simp_all [wbA1Atom, Expr.cost]

theorem wbA1Atom_val {e : Expr} (h : wbA1Atom e) {σ σ' : State} (hl : σ'.loc = σ.loc) :
    e.val σ' = e.val σ ∧ (e.Safe lim σ' ↔ e.Safe lim σ) := by
  cases e <;> simp_all [wbA1Atom, Expr.val, Expr.Safe]

theorem wbA1Atom_reads {e : Expr} (h : wbA1Atom e) {σ : State} {r : Set ℤ} :
    OracleNativeExpressionReads σ r e := by
  cases e <;> simp_all [wbA1Atom, OracleNativeExpressionReads]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem wbA1_st_iends {c b : ℕ} (es : List Expr) :
    ∀ (i : ℕ) (σ : State) (r : Set ℤ), σ.loc c = b → (∀ e ∈ es, wbA1Atom e) →
    (∀ e ∈ es, e.Safe lim σ) → b+i+es.length ≤ lim.space → (lim.space : ℤ) ≤ lim.word →
    ((i+es.length : ℕ) : ℤ) ≤ lim.word →
    IEnds lim P d (wbA1St c es i) σ r (5*es.length) fun σ' r' =>
      σ'.loc = σ.loc ∧
      (∀ z, σ'.mem z = if b+i ≤ z ∧ z < b+i+es.length then
        ((es.map (·.val σ)).getD (z-(b+i)) 0) else σ.mem z) ∧
      r ⊆ r' ∧ ∀ j < es.length, ((b+i+j : ℕ) : ℤ) ∈ r' := by
  induction es with
  | nil =>
    intro i σ r _ _ _ _ _ _
    exact IEnds.skip ⟨rfl, fun z => by simp, subset_rfl, fun j hj => by simp at hj⟩
  | cons e es ih =>
    intro i σ r hc hat hsf hsp hsw hiw
    have hae : wbA1Atom e := hat e (by simp)
    have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
      le_trans (by exact_mod_cast hq) hsw
    have hav : (v c +' Light.k i).val σ = ((b+i : ℕ) : ℤ) := by simp [Expr.val, Op.eval, hc]
    simp only [List.length_cons] at hsp hiw ⊢
    refine IEnds.seq (T₁ := 5) (Q₁ := fun σ' r' => σ' = ⟨σ.loc, Function.update σ.mem (b+i) (e.val σ)⟩ ∧
      r' = insert ((b+i : ℕ) : ℤ) r) (IEnds.store (a := v c +' Light.k i) (e := e) ?_ ?_ ?_
      (by simp [OracleNativeExpressionReads]) (wbA1Atom_reads hae)
      (by simp [Expr.cost, wbA1Atom_cost hae]) ?_) ?_ (by omega)
    · simp only [Expr.Safe, Expr.val, Op.eval, hc]
      refine ⟨trivial, ?_, ?_⟩
      · have := hiw; push_cast at this; omega
      · rw [abs_of_nonneg (by positivity)]
        have := hW (b+i) (by omega); push_cast at this; exact this
    · exact hsf e (by simp)
    · rw [hav]; exact ⟨by positivity, by exact_mod_cast (by omega : b+i < lim.space)⟩
    · rw [hav, Int.toNat_natCast]; exact ⟨rfl, rfl⟩
    · rintro σ1 r1 ⟨rfl, rfl⟩
      have h1 := ih (i+1) ⟨σ.loc, Function.update σ.mem (b+i) (e.val σ)⟩ (insert ((b+i : ℕ) : ℤ) r)
        hc (fun e' he' => hat e' (by simp [he'])) (fun e' he' => by
          have := (wbA1Atom_val (lim := lim) (hat e' (by simp [he'])) (σ := σ)
            (σ' := ⟨σ.loc, Function.update σ.mem (b+i) (e.val σ)⟩) rfl).2
          exact this.mpr (hsf e' (by simp [he'])))
        (by omega) hsw (by push_cast at hiw ⊢; omega)
      refine (h1.mono (by omega) ?_)
      rintro σ' r' ⟨hl, hm, hr, hj⟩
      refine ⟨hl, fun z => ?_, (Set.subset_insert _ _).trans hr, fun j hj' => ?_⟩
      · rw [hm z]
        have hvals : (es.map (·.val ⟨σ.loc, Function.update σ.mem (b+i) (e.val σ)⟩)) = es.map (·.val σ) :=
          List.map_congr_left fun e' he' => (wbA1Atom_val (lim := lim) (σ := σ) (σ' := ⟨σ.loc, Function.update σ.mem (b+i) (e.val σ)⟩) (hat e' (by simp [he'])) rfl).1
        simp only [hvals]
        by_cases hz : z = b+i
        · subst hz; simp
        · simp only [Function.update_apply, if_neg hz]
          by_cases hz1 : b+(i+1) ≤ z ∧ z < b+(i+1)+es.length
          · rw [if_pos hz1, if_pos (by omega)]
            have : z-(b+i) = (z-(b+(i+1)))+1 := by omega
            rw [this]; simp
          · rw [if_neg hz1, if_neg (by omega)]
      · rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact hr (Set.mem_insert _ _)
        · have := hj (j-1) (by omega)
          rw [show b+(i+1)+(j-1) = b+i+j by omega] at this
          exact this

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
namespace APSPResearch
namespace Frontier
open Light
noncomputable section

theorem wbA1_need_le (M k W cut cp Q : ℕ) (hQ : 1 ≤ Q) (hA : 4^M ≤ 5*Q^2) (hk : k ≤ 10*M)
    (hMk : M+1 ≤ k) (hW : W ≤ 2*M) (hc : cut ≤ 2*M+1) (hcp : cp ≤ 4^M*4^M) :
    7+(M/2+1)+128+cp*(k*16^k*cut*2^W)+(wbArA M k W) ≤ 16^(k+1)*(2^17*Q^10+1)+2^17*(k+1) := by
  unfold wbArA wbArC wbArD
  have hMA : M ≤ 4^M := (Nat.lt_pow_self (by norm_num : 1 < 4)).le
  have hXW : 2^W ≤ 4^M := by
    calc 2^W ≤ 2^(2*M) := Nat.pow_le_pow_right (by norm_num) hW
      _ = 4^M := by rw [pow_mul]; norm_num
  have hA1 : 1 ≤ 4^M := Nat.one_le_pow _ _ (by norm_num)
  have hP1 : 1 ≤ 16^k := Nat.one_le_pow _ _ (by norm_num)
  generalize 4^M = A at *
  generalize 2^W = X at *
  have e16 : 16^(k+1) = 16*16^k := by ring
  rw [e16]
  generalize 16^k = P at *
  have hk' : k ≤ 10*A := by omega
  have hc' : cut ≤ 3*A := by omega
  have hA5 : A^5 ≤ 3125*Q^10 := by
    calc A^5 ≤ (5*Q^2)^5 := Nat.pow_le_pow_left hA 5
      _ = 3125*Q^10 := by ring
  have hQ2 : Q^2 ≤ Q^10 := Nat.pow_le_pow_right hQ (by norm_num)
  have h1 : cp*(k*P*cut*X) ≤ (A*A)*((10*A)*P*(3*A)*A) :=
    Nat.mul_le_mul hcp (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hk' le_rfl) hc') hXW)
  have h2 : (A*A)*((10*A)*P*(3*A)*A) = 30*A^5*P := by ring
  have h3 : 30*A^5*P ≤ 30*(3125*Q^10)*P := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hA5)
  have h4 : (2*k+1)*P ≤ (20*A+1)*P := Nat.mul_le_mul_right _ (by omega)
  have h5 : A ≤ 5*Q^2 := hA
  have h6 : (20*A+1)*P ≤ 101*Q^10*P := by
    apply Nat.mul_le_mul_right
    nlinarith
  have h7 : 2*M+4+(2*W+4+(70*k+8)) + 7+(M/2+1)+128 ≤ 2000*(A+1)*P := by
    have : 2*M+4+(2*W+4+(70*k+8)) + 7+(M/2+1)+128 ≤ 2000*(A+1) := by omega
    calc _ ≤ 2000*(A+1) := this
      _ = 2000*(A+1)*1 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hP1
  have h8 : 2000*(A+1)*P ≤ 12000*Q^10*P := by
    apply Nat.mul_le_mul_right
    nlinarith
  have h9 : 16*P*(2^17*Q^10+1) ≥ 2000000*Q^10*P := by nlinarith [Nat.zero_le (P*Q^10)]
  nlinarith [Nat.zero_le (2^17*(k+1)), Nat.zero_le (P*Q^10)]

/-- The scratch need of the prelude. -/
def wbA1Scratch (pars : List ℕ) : ℕ := wbWord (l2wbrOut pars) (polyBound 17 10 pars)

theorem wbA1_scratch_poly : ∃ s k : ℕ, ∀ pars, wbA1Scratch pars ≤ polyBound s k pars := by
  obtain ⟨s, k, h⟩ := wbm_wordPoly_done 17 10
  exact ⟨s, k, h⟩

theorem wbA1_scratch_ok (pars : List ℕ) (W cut cp : ℕ)
    (hMk : l2wbrMid pars+1 ≤ l2wbrOut pars) (hW : W ≤ 2*l2wbrMid pars)
    (hc : cut ≤ 2*l2wbrMid pars+1) (hcp : cp ≤ 4^l2wbrMid pars*4^l2wbrMid pars) :
    7+(l2wbrMid pars/2+1)+128+cp*(l2wbrOut pars*16^(l2wbrOut pars)*cut*2^W)+
      wbArA (l2wbrMid pars) (l2wbrOut pars) W ≤ wbA1Scratch pars := by
  have hQ : 1 ≤ (pars.map (·+1)).prod := le_trans (by omega) (l2wbr_get_le pars 0)
  have := wbA1_need_le (l2wbrMid pars) (l2wbrOut pars) W cut cp ((pars.map (·+1)).prod) hQ
    (l2wbr_A_le pars) (l2wbrOut_le pars) hMk hW hc hcp
  unfold wbA1Scratch wbWord polyBound
  exact this

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage, cols part: the class lists

`l2wcClassesBody` (frame `[ct, lp, H, slabs, copies, tab0, tab1, lengths]`): for `κ < 4H` write
the header `[lp+3·off κ, len κ]` at `ct+2κ` and the list `l2wcClassList … κ` (code table `tab0`
below `2H`, `tab1` above) from the count `off κ`. Returns the total count `l2wcTot`.
-/

namespace APSPResearch
namespace Frontier

open Light

noncomputable section

/-- The total count of the class writer. -/
def l2wcTot (H slabs copies : ℕ) (code0 code1 act : ℕ → ℕ) : ℕ :=
  l2wcOff H slabs copies code0 code1 act (4*H)

/-- Time of the class writer. -/
def l2wcClassesTime (H slabs copies tot : ℕ) : ℕ := 4*H*(slabs*(100*copies+60)+100)+50*tot+20

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2wc_s_addmul {σ : State} {i j a b c : ℕ} (hi : σ.loc i = a) (hj : σ.loc j = b)
    (hc : (c : ℤ) ≤ lim.word) (hw : ((a+c*b : ℕ) : ℤ) ≤ lim.word) :
    (v i +' k c *' v j).Safe lim σ ∧ (v i +' k c *' v j).val σ = ((a+c*b : ℕ) : ℤ) := by
  have hcb : ((c*b : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show c*b ≤ a+c*b by omega)) hw
  have hv1 : (k c *' v j).val σ = ((c*b : ℕ) : ℤ) := by
    simp only [Expr.val,Op.eval]; rw [hj]; push_cast; rfl
  have hv : (v i +' k c *' v j).val σ = ((a+c*b : ℕ) : ℤ) := by
    simp only [Expr.val,Op.eval]; rw [hi,hj]; push_cast; rfl
  refine ⟨⟨trivial,⟨hc,trivial,?_⟩,?_⟩,hv⟩
  · change |(k c *' v j).val σ| ≤ lim.word
    rw [hv1,abs_le]; constructor <;> omega
  · change |(v i +' k c *' v j).val σ| ≤ lim.word
    rw [hv,abs_le]; constructor <;> omega

theorem l2wc_s_addmul1 {σ : State} {i j a b c : ℕ} (hi : σ.loc i = a) (hj : σ.loc j = b)
    (hc : (c : ℤ) ≤ lim.word) (h1 : (1 : ℤ) ≤ lim.word) (hw : ((a+c*b+1 : ℕ) : ℤ) ≤ lim.word) :
    (v i +' k c *' v j +' k 1).Safe lim σ ∧ (v i +' k c *' v j +' k 1).val σ = ((a+c*b+1 : ℕ) : ℤ) := by
  obtain ⟨hs,hv⟩ := l2wc_s_addmul (lim := lim) hi hj hc
    (le_trans (by exact_mod_cast (show a+c*b ≤ a+c*b+1 by omega)) hw)
  have hv' : (v i +' k c *' v j +' k 1).val σ = ((a+c*b+1 : ℕ) : ℤ) := by
    change Op.add.eval ((v i +' k c *' v j).val σ) _ = _
    rw [hv]; simp [Op.eval,Expr.val]
  refine ⟨⟨hs,h1,?_⟩,hv'⟩
  change |(v i +' k c *' v j +' k 1).val σ| ≤ lim.word
  rw [hv',abs_le]; constructor <;> omega

theorem l2wc_s_sub {σ : State} {i j a b : ℕ} (hi : σ.loc i = ((a+b : ℕ) : ℤ)) (hj : σ.loc j = a)
    (hw : ((a+b : ℕ) : ℤ) ≤ lim.word) :
    (v i -' v j).Safe lim σ ∧ (v i -' v j).val σ = (b : ℤ) := by
  have hv : (v i -' v j).val σ = (b : ℤ) := by
    simp only [Expr.val,Op.eval]; rw [hi,hj]; push_cast; ring
  refine ⟨⟨trivial,trivial,?_⟩,hv⟩
  change |(v i -' v j).val σ| ≤ lim.word
  rw [hv,abs_le]; push_cast at hw; constructor <;> omega

/-- (part) All classes. -/
theorem l2wc_classes_imeets {p pClass pSlab pCopy ct lp H slabs copies tab0 tab1 lengths : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} (code0 code1 act : ℕ → ℕ)
    (hp : P[p]? = some (l2wcClassesBody pClass)) (hClass : P[pClass]? = some (l2wcClassBody pSlab))
    (hSlab : P[pSlab]? = some (l2wcSlabBody pCopy)) (hCopy : P[pCopy]? = some l2wcCopyBody)
    (hd : d+2 < lim.depth) (hw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hslabs : (slabs : ℤ) ≤ lim.word)
    (hcode0 : ∀ c < copies, μ (tab0+c) = (code0 c : ℤ)) (hcode1 : ∀ c < copies, μ (tab1+c) = (code1 c : ℤ))
    (hact : ∀ c < copies, μ (lengths+c) = (act c : ℤ))
    (hL0 : oracleLightDenseSpan r tab0 copies) (hL1 : oracleLightDenseSpan r tab1 copies)
    (hLa : oracleLightDenseSpan r lengths copies)
    (hS0 : tab0+copies ≤ ct) (hS1 : tab1+copies ≤ ct) (hSa : lengths+copies ≤ ct)
    (hct : ct+2*(4*H) ≤ lp)
    (hsp : lp+3*l2wcTot H slabs copies code0 code1 act ≤ lim.space) :
    IMeets lim P p d [(ct : ℤ),(lp : ℤ),(H : ℤ),(slabs : ℤ),(copies : ℤ),(tab0 : ℤ),(tab1 : ℤ),
        (lengths : ℤ)] μ r
      (l2wcClassesTime H slabs copies (l2wcTot H slabs copies code0 code1 act))
      fun ret μ' r' => ret = (l2wcTot H slabs copies code0 code1 act : ℤ) ∧
        (∀ κ < 4*H,
          Seg μ' (ct+2*κ) [((lp+3*l2wcOff H slabs copies code0 code1 act κ : ℕ) : ℤ),
            ((l2wcClassList H slabs copies code0 code1 act κ).length : ℤ)] ∧
          L2WCWrote μ' lp (l2wcOff H slabs copies code0 code1 act κ)
            (l2wcClassList H slabs copies code0 code1 act κ) ∧
          l2wcOff H slabs copies code0 code1 act κ+(l2wcClassList H slabs copies code0 code1 act κ).length ≤
            l2wcTot H slabs copies code0 code1 act) ∧
        (∀ z, (z < ct ∨ lp+3*l2wcTot H slabs copies code0 code1 act ≤ z) → μ' z = μ z) ∧
        r ⊆ r' ∧ oracleLightDenseSpan r' ct (2*(4*H)) ∧
        oracleLightDenseSpan r' lp (3*l2wcTot H slabs copies code0 code1 act) := by
  set off := l2wcOff H slabs copies code0 code1 act with hoffdef
  set Lc := l2wcClassList H slabs copies code0 code1 act with hLcdef
  set tot := l2wcTot H slabs copies code0 code1 act with htotdef
  have hoffS : ∀ κ, off (κ+1) = off κ+(Lc κ).length := fun κ => by
    simp only [hoffdef,hLcdef,l2wcOff,Finset.sum_range_succ]
  have hoffM : ∀ κ ≤ 4*H, off κ ≤ tot := fun κ h => by
    simp only [hoffdef,htotdef,l2wcTot,l2wcOff]; exact l2wc_sum_mono h
  have hoffM' : ∀ κ κ', κ ≤ κ' → off κ ≤ off κ' := fun κ κ' h => by
    simp only [hoffdef,l2wcOff]; exact l2wc_sum_mono h
  have hspZ : ((lp+3*tot : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at hspZ
  have h4H : ((4*H : ℕ) : ℤ) ≤ lim.word := by push_cast; omega
  let I : ℕ → State → Set ℤ → Prop := fun κ σ r' =>
    σ.loc 0 = ct ∧ σ.loc 1 = lp ∧ σ.loc 2 = H ∧ σ.loc 3 = slabs ∧ σ.loc 4 = copies ∧
    σ.loc 5 = tab0 ∧ σ.loc 6 = tab1 ∧ σ.loc 7 = lengths ∧ σ.loc 8 = ((off κ : ℕ) : ℤ) ∧
    (∀ κ' < κ, Seg σ.mem (ct+2*κ') [((lp+3*off κ' : ℕ) : ℤ),((Lc κ').length : ℤ)] ∧
      L2WCWrote σ.mem lp (off κ') (Lc κ')) ∧
    (∀ z, (z < ct ∨ (ct+2*κ ≤ z ∧ z < lp) ∨ lp+3*off κ ≤ z) → σ.mem z = μ z) ∧ r ⊆ r' ∧
    oracleLightDenseSpan r' ct (2*κ) ∧ oracleLightDenseSpan r' lp (3*off κ)
  refine IMeets.of_body hp ?_
  unfold l2wcClassesBody l2wcClassesTime
  have hS : 4*H*(slabs*(100*copies+60)+73)+23*(4*H) = 4*H*(slabs*(100*copies+60)+100)-4*H*4 := by
    have : 4*H*(slabs*(100*copies+60)+100) = 4*H*(slabs*(100*copies+60)+73)+27*(4*H) := by ring
    omega
  refine IEnds.setThen 0 (l2wc_k_safe (by omega)) (by simp [Expr.val]) (by simp [OracleNativeExpressionReads])
    (by simp [Expr.cost]) ?_
  refine IEnds.seq (4*H*(slabs*(100*copies+60)+73)+50*tot+8) (Q₁ := fun σ r' => I (4*H) σ r') ?_ ?_
    (by have : 4*H*(slabs*(100*copies+60)+73) ≤ 4*H*(slabs*(100*copies+60)+100) :=
          Nat.mul_le_mul_left _ (by omega)
        simp only [Expr.cost]; omega)
  · refine IEnds.forVar I (4*H) (fun κ => 63+slabs*(100*copies+60)+50*(Lc κ).length) ?_ ?_
      (fun σ r' _ h => h) ?_ h4H ?_
    · refine ⟨by simp [frame],by simp [frame],by simp [frame],by simp [frame],by simp [frame],
        by simp [frame],by simp [frame],by simp [frame],by simp [frame,Function.update_apply,hoffdef,l2wcOff],
        fun κ' h => by omega,fun z _ => rfl,subset_rfl,fun i h0 h1 => by simp at h1; omega,
        fun i h0 h1 => by simp [hoffdef,l2wcOff] at h1; omega⟩
    · rintro j σ r' hj h9 ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,iS,iM,iL,iD1,iD2⟩
      have hj1 : off (j+1) ≤ tot := hoffM (j+1) hj
      have hlenS := hoffS j
      set cd : ℕ := if j < 2*H then tab0 else tab1 with hcd
      set codeF := l2wcCodeAt H code0 code1 j with hcodeF
      have hLcj : Lc j = l2wcList slabs copies codeF act j := rfl
      have hLcl : (l2wcList slabs copies codeF act j).length = (Lc j).length := rfl
      have hcdS : cd+copies ≤ ct := by rw [hcd]; split_ifs <;> omega
      have hcdv : ∀ c < copies, μ (cd+c) = (codeF c : ℤ) := by
        intro c hc; rw [hcd,hcodeF,l2wcCodeAt]; split_ifs
        · exact hcode0 c hc
        · exact hcode1 c hc
      have hcdL : oracleLightDenseSpan r cd copies := by
        rw [hcd]; split_ifs
        · exact hL0
        · exact hL1
      -- codes register
      refine IEnds.setThen (tab0 : ℤ) trivial (by simp [Expr.val,i5]) (by simp [OracleNativeExpressionReads])
        (by simp only [Expr.cost]; omega) ?_
      refine IEnds.seq 8 (Q₁ := fun σ' r'' => r' = r'' ∧ σ'.mem = σ.mem ∧ σ'.loc 10 = (cd : ℤ) ∧
        ∀ i, i ≠ 10 → σ'.loc i = σ.loc i) ?_ ?_ (by simp only [Expr.cost]; omega)
      · have hk2 : (k 2 *' v 2).Safe lim { σ with loc := Function.update σ.loc 10 (tab0 : ℤ) } ∧
            (k 2 *' v 2).val { σ with loc := Function.update σ.loc 10 (tab0 : ℤ) } = ((2*H : ℕ) : ℤ) := by
          have hv : (k 2 *' v 2).val { σ with loc := Function.update σ.loc 10 (tab0 : ℤ) } =
              ((2*H : ℕ) : ℤ) := by
            simp [Expr.val,Op.eval,Function.update_apply,i2]
          refine ⟨⟨l2wc_k_safe (by omega),trivial,?_⟩,hv⟩
          change |(k 2 *' v 2).val _| ≤ lim.word
          rw [hv,abs_le]; push_cast; constructor <;> omega
        refine IEnds.ite ⟨trivial,hk2.1⟩ ⟨trivial,by simp [OracleNativeExpressionReads]⟩
          (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost,Expr.cost])
        · have hlt : j < 2*H := by
            have : (j : ℤ) < ((2*H : ℕ) : ℤ) := by
              simp only [Cond.Holds] at hc; rw [hk2.2] at hc
              simpa [Expr.val,Function.update_apply,h9] using hc
            exact_mod_cast this
          refine IEnds.skip ⟨rfl,rfl,by simp [hcd,hlt],fun i hi => by simp [Function.update_apply,hi]⟩
        · have hlt : ¬ j < 2*H := by
            intro h; apply hc
            simp only [Cond.Holds]; rw [hk2.2]
            simp only [Expr.val,Function.update_apply,h9]; simp; exact_mod_cast h
          refine IEnds.set trivial (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost]) ?_
          refine ⟨rfl,rfl,by simp [hcd,hlt,Expr.val,Function.update_apply,i6],fun i hi => by
            simp [Function.update_apply,hi]⟩
      rintro σ2 r2 ⟨hr2,hm2,h10,hO⟩
      subst hr2
      have j0 : σ2.loc 0 = ct := by rw [hO 0 (by decide)]; exact i0
      have j1 : σ2.loc 1 = lp := by rw [hO 1 (by decide)]; exact i1
      have j3 : σ2.loc 3 = slabs := by rw [hO 3 (by decide)]; exact i3
      have j4 : σ2.loc 4 = copies := by rw [hO 4 (by decide)]; exact i4
      have j7 : σ2.loc 7 = lengths := by rw [hO 7 (by decide)]; exact i7
      have j8 : σ2.loc 8 = ((off j : ℕ) : ℤ) := by rw [hO 8 (by decide)]; exact i8
      have j9 : σ2.loc 9 = (j : ℤ) := by rw [hO 9 (by decide)]; exact h9
      -- header address
      obtain ⟨ha1,ha2⟩ := l2wc_s_addmul (lim := lim) (σ := σ2) (i := 0) (j := 9) (c := 2) j0 j9
        (by omega) (by push_cast; omega)
      obtain ⟨he1,he2⟩ := l2wc_s_addmul (lim := lim) (σ := σ2) (i := 1) (j := 8) (c := 3) j1 j8
        (by omega) (by push_cast; omega)
      refine IEnds.storeThen (ct+2*j) ((lp+3*off j : ℕ) : ℤ) ha1 ha2 he1 he2 (by omega)
        (by simp [OracleNativeExpressionReads]) (by simp [OracleNativeExpressionReads])
        (by simp only [Expr.cost]; omega) ?_
      set μ3 := Function.update σ2.mem (ct+2*j) ((lp+3*off j : ℕ) : ℤ) with hμ3
      have hμ3v : ∀ z, z ≠ ct+2*j → μ3 z = μ z ∨ True := fun _ _ => Or.inr trivial
      have hμ3e : ∀ z, z < ct → μ3 z = μ z := by
        intro z hz; rw [hμ3,Function.update_of_ne (by omega),hm2]; exact iM z (Or.inl hz)
      have hr3 : r ⊆ insert ((ct+2*j : ℕ) : ℤ) r' := iL.trans (Set.subset_insert _ _)
      -- the class
      refine IEnds.callThen (l2wc_class_imeets (d := d+1) (lp := lp) (cnt := off j) (slabs := slabs)
        (copies := copies) (codes := cd) (lengths := lengths) (κ := j) (μ := μ3)
        (r := insert ((ct+2*j : ℕ) : ℤ) r') codeF act hClass hSlab hCopy (by omega) hw h100 hslabs
        (fun c hc => by rw [hμ3e _ (by omega)]; exact hcdv c hc)
        (fun c hc => by rw [hμ3e _ (by omega)]; exact hact c hc)
        (l2wc_dense_mono hcdL hr3) (l2wc_dense_mono hLa hr3) (by omega) (by omega)
        (by rw [← hLcj]; omega)) ?_ ?_ ?_ (by omega) ?_ ?_
      · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
      · simp only [List.map_cons,List.map_nil,Expr.val,j1,j8,j3,j4,h10,j7,j9]
      · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost,l2wcClassTime]
        rw [← hLcj]; omega
      rintro ret μ4 r4 ⟨hret,hW,hK,hL4,hD4⟩
      rw [← hLcj] at hret hW hK hD4
      -- the length
      have k11 : Function.update σ2.loc 11 ret 11 = ((off j+(Lc j).length : ℕ) : ℤ) := by
        rw [Function.update_self,hret]
      have k8 : Function.update σ2.loc 11 ret 8 = ((off j : ℕ) : ℤ) := by
        rw [Function.update_of_ne (by decide),j8]
      have k0 : Function.update σ2.loc 11 ret 0 = ct := by rw [Function.update_of_ne (by decide),j0]
      have k9 : Function.update σ2.loc 11 ret 9 = j := by rw [Function.update_of_ne (by decide),j9]
      obtain ⟨hb1,hb2⟩ := l2wc_s_addmul1 (lim := lim)
        (σ := ⟨Function.update σ2.loc 11 ret,μ4⟩) (i := 0) (j := 9) (c := 2) k0 k9 (by omega) (by omega)
        (by push_cast; omega)
      obtain ⟨hl1,hl2⟩ := l2wc_s_sub (lim := lim) (σ := ⟨Function.update σ2.loc 11 ret,μ4⟩) (i := 11)
        (j := 8) k11 k8 (by push_cast; omega)
      refine IEnds.storeThen (ct+2*j+1) ((Lc j).length : ℤ) hb1 hb2 hl1 hl2 (by omega)
        (by simp [OracleNativeExpressionReads]) (by simp [OracleNativeExpressionReads])
        (by simp only [Expr.cost,l2wcClassTime,hLcl,List.map_cons,List.map_nil,List.sum_cons,
          List.sum_nil]; omega) ?_
      refine IEnds.set trivial (by simp [OracleNativeExpressionReads])
        (by simp only [Expr.cost,l2wcClassTime,hLcl,List.map_cons,List.map_nil,List.sum_cons,
          List.sum_nil]; omega) ?_
      set μ5 := Function.update μ4 (ct+2*j+1) ((Lc j).length : ℤ) with hμ5
      -- memory facts
      have hm5 : ∀ z, z ≠ ct+2*j+1 → z ≠ ct+2*j → (z < lp+3*off j ∨ lp+3*(off j+(Lc j).length) ≤ z) →
          μ5 z = σ.mem z := by
        intro z h1 h2 h3
        rw [hμ5,Function.update_of_ne h1,hK z h3,hμ3,Function.update_of_ne h2,hm2]
      refine ⟨by simp [Function.update_apply,j9],?_⟩
      refine ⟨by simp [Function.update_apply,j0],by simp [Function.update_apply,j1],
        by simp [Function.update_apply,hO 2 (by decide),i2],by simp [Function.update_apply,j3],
        by simp [Function.update_apply,j4],by simp [Function.update_apply,hO 5 (by decide),i5],
        by simp [Function.update_apply,hO 6 (by decide),i6],by simp [Function.update_apply,j7],
        by simp only [Function.update_apply]; simp [hlenS]; exact_mod_cast hret,?_,?_,?_,?_,?_⟩
      · intro κ' hκ'
        dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.mp hκ' with hκ'|rfl
        · obtain ⟨hs,hw'⟩ := iS κ' hκ'
          have hκ1 := hoffS κ'
          have hκ2 := hoffM' (κ'+1) j hκ'
          refine ⟨fun i hi => ?_,hw'.mono fun z h1 h2 => ?_⟩
          · have hi2 : i < 2 := by simpa using hi
            rw [hm5 _ (by omega) (by omega) (Or.inl (by omega))]
            exact hs i hi
          · rw [hm5 _ (by omega) (by omega) (Or.inl (by omega))]
        · refine ⟨fun i hi => ?_,hW.mono fun z h1 h2 => ?_⟩
          · have hi2 : i < 2 := by simpa using hi
            interval_cases i
            · simp only [hμ5,List.getElem_cons_zero,Nat.add_zero]
              rw [Function.update_of_ne (by omega),hK _ (Or.inl (by omega)),hμ3,Function.update_self]
            · simp [hμ5]
          · rw [hμ5,Function.update_of_ne (by omega)]
      · intro z hz
        dsimp only
        rw [hm5 z (by omega) (by omega) (by omega)]
        exact iM z (by omega)
      · exact hr3.trans (hL4.trans (Set.subset_insert _ _))
      · intro i h0 h1
        by_cases hi : i < 2*j
        · exact Set.mem_insert_of_mem _ (hL4 (Set.mem_insert_of_mem _ (iD1 i h0 hi)))
        · have : i = 2*j ∨ i = 2*j+1 := by push_cast at h1; omega
          rcases this with rfl|rfl
          · refine Set.mem_insert_of_mem _ (hL4 ?_)
            convert Set.mem_insert _ _ using 1; push_cast; ring
          · convert Set.mem_insert _ _ using 1; push_cast; ring
      · rw [hoffS]
        have hA := l2wc_dense_mono iD2 (r' := insert ((ct+2*j+1 : ℕ) : ℤ) r4)
          ((Set.subset_insert ((ct+2*j : ℕ) : ℤ) r').trans (hL4.trans (Set.subset_insert _ _)))
        have hB := l2wc_dense_mono hD4 (r' := insert ((ct+2*j+1 : ℕ) : ℤ) r4) (Set.subset_insert _ r4)
        have := l2wc_dense_append hA hB
        push_cast at this ⊢; convert this using 2; ring
    · rintro j σ r' hj h9 ⟨i0,i1,i2,-⟩
      refine ⟨⟨l2wc_k_safe (by omega),trivial,?_⟩,?_,by simp [OracleNativeExpressionReads]⟩
      · change |(k 4 *' v 2).val σ| ≤ lim.word
        simp only [Expr.val,Op.eval,i2,abs_le]; push_cast at h4H ⊢; constructor <;> omega
      · simp [Expr.val,Op.eval,i2]
    · simp only [Expr.cost]
      have h3 := l2wc_sum_affine (4*H) (73+slabs*(100*copies+60)) 50 (fun κ => (Lc κ).length)
      have h4 : ∑ x ∈ Finset.range (4*H), (1+1+1+(63+slabs*(100*copies+60)+50*(Lc x).length)+7) =
          ∑ x ∈ Finset.range (4*H), (73+slabs*(100*copies+60)+50*(Lc x).length) :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      have h5 : ∑ x ∈ Finset.range (4*H), (Lc x).length = tot := rfl
      have h6 : 4*H*(73+slabs*(100*copies+60)) = 4*H*(slabs*(100*copies+60)+73) := by ring
      omega
  · rintro σ r' ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,iS,iM,iL,iD1,iD2⟩
    have htot' : off (4*H) = tot := rfl
    refine IEnds.set trivial (by simp [OracleNativeExpressionReads]) (by simp only [Expr.cost]; omega) ?_
    refine ⟨by simp [Expr.val,i8,htot'],fun κ hκ => ⟨(iS κ hκ).1,(iS κ hκ).2,?_⟩,fun z hz => iM z (by omega),
      iL,iD1,iD2⟩
    rw [← hoffS]; exact hoffM (κ+1) hκ

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage, cols part: clock and cells

The entry time `l2wcEntryTime` is `O(n+M)` for the three divisions, `O(chan·(M+T)+cut·M)` for the
tables and `O(H·slabs·copies+tot)` for the class lists, with `tot ≤ 4H·slabs·copies·cut`. With
`copies = chan·T`, `T ≤ pairC·(log n+1)²`, `H, cut ≤ 2L` (`L = log₂ n+M+1`) this is
`≤ C·l2LayEnv 4` (`l2wc_clock`). The cells `2M+2·copies+8H+3·tot+7` are polynomial
(`l2wc_cells`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Size facts -/

theorem l2wc_mid_eq (x : OracleInst) (hp : 0 < x.p) : mid x hp = Nat.clog 4 (x.s*x.p) := rfl

theorem l2wc_pow_mid_le (x : OracleInst) (hp : 0 < x.p) : 4^(mid x hp) ≤ 4*(x.s*x.p)+1 := by
  rw [l2wc_mid_eq]
  rcases Nat.lt_or_ge 1 (x.s*x.p) with h|h
  · have h1 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 4) h
    have hc : 0 < Nat.clog 4 (x.s*x.p) := Nat.clog_pos (by norm_num) h
    obtain ⟨m,hm⟩ : ∃ m, Nat.clog 4 (x.s*x.p) = m+1 := ⟨_,(Nat.succ_pred_eq_of_pos hc).symm⟩
    rw [hm] at h1 ⊢
    simp only [Nat.pred_eq_sub_one,Nat.add_sub_cancel] at h1
    rw [pow_succ]; omega
  · rw [Nat.clog_of_right_le_one h]; simp

theorem l2wc_channelCount_le (M : ℕ) : lowChannelCount M ≤ 4^M := by
  unfold lowChannelCount
  have hsub : Finset.range (selectorLowFullFoldCutoff M) ⊆ Finset.range (2*M+1) :=
    Finset.range_subset_range.mpr (l2wc_cutoff_le M)
  calc ∑ k ∈ Finset.range (selectorLowFullFoldCutoff M), (2*M).choose k
      ≤ ∑ k ∈ Finset.range (2*M+1), (2*M).choose k := Finset.sum_le_sum_of_subset hsub
    _ = 2^(2*M) := Nat.sum_range_choose (2*M)
    _ = 4^M := by rw [pow_mul]; norm_num

/-- Time of the entry. -/
def l2wcEntryTime (n S M cut T H slabs copies tot : ℕ) : ℕ :=
  400+10*S+10*M+10*n+l2wcTablesTime S cut T+l2wcClassesTime H slabs copies tot

/-- The polynomial comparison behind the clock. -/
theorem l2wc_poly (L E R slabs n M H cut T cps tot pc : ℕ) (hL1 : 1 ≤ L) (hE : 1 ≤ E) (hR1 : 1 ≤ R)
    (hM : M+1 ≤ L) (hH : H ≤ L) (hcut : cut ≤ 2*L) (hn : n ≤ R) (hsl : slabs ≤ R)
    (hT : T ≤ pc*L^2) (hcps : cps = E*T) (htot : tot ≤ 4*H*(slabs*(cps*cut))) :
    400+10*(2*M)+10*M+10*n+(E*(100*(2*M)+30*T+400)+cut*(20*(2*M)+100)+20)+
      (4*H*(slabs*(100*cps+60)+100)+50*tot+20) ≤ 3000*(pc+1)*(R*(L^4*E)) := by
  set Z := R*(L^4*E) with hZ
  have hcps' : cps ≤ E*(pc*L^2) := by rw [hcps]; exact Nat.mul_le_mul_left _ hT
  have hL2 : L ≤ L^2 := Nat.le_self_pow (by norm_num) L
  have hL3 : L^2 ≤ L^3 := Nat.pow_le_pow_right hL1 (by norm_num)
  have hL4 : L^3 ≤ L^4 := Nat.pow_le_pow_right hL1 (by norm_num)
  have hRE : 1 ≤ R*E := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have z1 : L^4 ≤ Z := by
    rw [hZ]; calc L^4 = 1*(L^4*1) := by ring
      _ ≤ R*(L^4*E) := Nat.mul_le_mul hR1 (Nat.mul_le_mul_left _ hE)
  have z2 : R ≤ Z := by
    rw [hZ]; calc R = R*(1*1) := by ring
      _ ≤ R*(L^4*E) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.one_le_pow _ _ hL1) hE)
  have z3 : E*L^2 ≤ Z := by
    rw [hZ]; calc E*L^2 = 1*(L^2*E) := by ring
      _ ≤ R*(L^4*E) := Nat.mul_le_mul hR1 (Nat.mul_le_mul_right _ (hL3.trans hL4))
  have z4 : R*(E*L^3) ≤ Z := by
    rw [hZ]; calc R*(E*L^3) = R*(L^3*E) := by ring
      _ ≤ R*(L^4*E) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hL4)
  have z5 : R*L ≤ Z := by
    rw [hZ]; calc R*L = R*(L*1) := by ring
      _ ≤ R*(L^4*E) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (hL2.trans (hL3.trans hL4)) hE)
  have z6 : E ≤ E*L^2 := Nat.le_mul_of_pos_right _ (by positivity)
  have z7 : E*L ≤ E*L^2 := Nat.mul_le_mul_left _ hL2
  have z8 : L^2 ≤ Z := (hL3.trans hL4).trans z1
  have hZ1 : 1 ≤ Z := le_trans (Nat.one_le_pow _ _ hL1) z1
  -- the pieces
  have p1 : tot ≤ 8*(pc*Z) := by
    calc tot ≤ 4*H*(slabs*(cps*cut)) := htot
      _ ≤ 4*L*(R*((E*(pc*L^2))*(2*L))) := by gcongr
      _ = 8*(pc*Z) := by rw [hZ]; ring
  have p2 : 4*H*(slabs*(100*cps+60)+100) ≤ 400*(pc*(R*(E*L^3)))+240*(R*L)+400*L := by
    calc 4*H*(slabs*(100*cps+60)+100) ≤ 4*L*(R*(100*(E*(pc*L^2))+60)+100) := by gcongr
      _ = 400*(pc*(R*(E*L^3)))+240*(R*L)+400*L := by ring
  have p3 : E*(100*(2*M)+30*T+400) ≤ 200*(E*L)+30*(pc*(E*L^2))+400*E := by
    calc E*(100*(2*M)+30*T+400) ≤ E*(200*L+30*(pc*L^2)+400) := Nat.mul_le_mul_left _ (by omega)
      _ = 200*(E*L)+30*(pc*(E*L^2))+400*E := by ring
  have p4 : cut*(20*(2*M)+100) ≤ 280*L^2 := by
    calc cut*(20*(2*M)+100) ≤ (2*L)*(40*L+100*L) := Nat.mul_le_mul hcut (by omega)
      _ = 280*L^2 := by ring
  have q1 : pc*(R*(E*L^3)) ≤ pc*Z := Nat.mul_le_mul_left _ z4
  have q2 : pc*(E*L^2) ≤ pc*Z := Nat.mul_le_mul_left _ z3
  have q3 : L ≤ Z := (hL2.trans (hL3.trans hL4)).trans z1
  have e : 3000*(pc+1)*Z = 3000*(pc*Z)+3000*Z := by ring
  omega

/-- (part) The entry time is inside the polylog envelope. -/
theorem l2wc_clock (pairC : ℕ) : ∃ C : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (plan : Plan x hp), PlanGood x hp plan pairC → 1 ≤ x.s → x.s ≤ x.n → ∀ tot : ℕ,
    tot ≤ 4*(mid x hp/2+1)*(l2wSlabs x*(l2Copies x hp plan*selectorLowFullFoldCutoff (mid x hp))) →
    l2wcEntryTime x.n (2*mid x hp) (mid x hp) (selectorLowFullFoldCutoff (mid x hp))
      (plan.shiftsL.length*plan.shiftsR.length) (mid x hp/2+1) (l2wSlabs x) (l2Copies x hp plan) tot ≤
      C*l2LayEnv 4 (foldedScratchOracleTask.pars x) := by
  refine ⟨3000*(pairC+1),fun x _ hp plan hG hs hsn tot htot => ?_⟩
  have hMid : h2Mid (foldedScratchOracleTask.pars x) = mid x hp := by rw [l2wc_mid_eq]; rfl
  have hN : parN (foldedScratchOracleTask.pars x) = x.n := rfl
  have hS : parS (foldedScratchOracleTask.pars x) = x.s := rfl
  unfold l2LayEnv l2Req l2Lg
  rw [hMid,hN,hS]
  set M := mid x hp with hM
  set L := Nat.log 2 x.n+M+1 with hL
  set E := lowChannelCount M with hE
  set slabs := l2wSlabs x with hslabs
  have hsl1 : 1 ≤ slabs := by
    change 1 ≤ (x.n+x.s-1)/x.s
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hn1 : 1 ≤ x.n := by omega
  have hnR : x.n ≤ slabs*(x.n*x.n) := by
    calc x.n = 1*(x.n*1) := by ring
      _ ≤ slabs*(x.n*x.n) := Nat.mul_le_mul hsl1 (Nat.mul_le_mul_left _ hn1)
  have hslR : slabs ≤ slabs*(x.n*x.n) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hn1 hn1)
  have hT : plan.shiftsL.length*plan.shiftsR.length ≤ pairC*L^2 := by
    refine hG.2.2.1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have hpre : l2wcPre (2*M) (selectorLowFullFoldCutoff M) = E := rfl
  have hcps : l2Copies x hp plan = E*(plan.shiftsL.length*plan.shiftsR.length) := by
    rw [l2wc_copies_eq,hpre]
  have hcut : selectorLowFullFoldCutoff M ≤ 2*L := by
    have := selectorLowFullFoldCutoff_le M; omega
  unfold l2wcEntryTime l2wcTablesTime l2wcClassesTime
  rw [hpre]
  have := l2wc_poly L E (slabs*(x.n*x.n)+1) slabs x.n M (M/2+1) (selectorLowFullFoldCutoff M)
    (plan.shiftsL.length*plan.shiftsR.length) (l2Copies x hp plan) tot pairC (by omega)
    (lowChannelCount_pos M) (by omega) (by omega) (by omega) hcut (by omega) (by omega) hT hcps htot
  calc _ ≤ _ := this
    _ = _ := by rw [show (x.n+x.s-1)/x.s = slabs from rfl]

/-- (part) The cells are polynomial. -/
theorem l2wc_cells (pairC : ℕ) : ∃ s k : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (plan : Plan x hp), PlanGood x hp plan pairC → 1 ≤ x.s → ∀ tot : ℕ,
    tot ≤ 4*(mid x hp/2+1)*(l2wSlabs x*(l2Copies x hp plan*selectorLowFullFoldCutoff (mid x hp))) →
    2*mid x hp+2*l2Copies x hp plan+2*(4*(mid x hp/2+1))+3*tot+7 ≤
      polyBound s k (foldedScratchOracleTask.pars x) := by
  refine ⟨20+pairC,8,fun x _ hp plan hG hs tot htot => ?_⟩
  set P := (x.n+1)*((x.U+1)*((x.s+1)*((x.p+1)*1))) with hP
  have hpb : polyBound (20+pairC) 8 (foldedScratchOracleTask.pars x) = 2^(20+pairC)*P^8 := by
    unfold polyBound; rfl
  rw [hpb]
  set M := mid x hp with hM
  have h4 := l2wc_pow_mid_le x hp
  rw [← hM] at h4
  have hP1 : 0 < P := by rw [hP]; positivity
  have hNS : (x.n+1)*(x.s+1) ≤ P := by
    rw [hP,mul_one]
    apply Nat.mul_le_mul_left
    calc x.s+1 ≤ (x.s+1)*(x.p+1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ (x.U+1)*((x.s+1)*(x.p+1)) := Nat.le_mul_of_pos_left _ (by omega)
  have hR : (x.s+1)*(x.p+1) ≤ P := by
    rw [hP,mul_one]
    calc (x.s+1)*(x.p+1) ≤ (x.U+1)*((x.s+1)*(x.p+1)) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ (x.n+1)*((x.U+1)*((x.s+1)*(x.p+1))) := Nat.le_mul_of_pos_left _ (by omega)
  have hPn : x.n+1 ≤ P := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hNS
  have hPs : x.n+x.s ≤ P := by
    have : (x.n+1)*(x.s+1) = x.n*x.s+x.n+x.s+1 := by ring
    omega
  have hPsp : 4*(x.s*x.p)+1 ≤ 4*P := by
    have : (x.s+1)*(x.p+1) = x.s*x.p+x.s+x.p+1 := by ring
    omega
  have h4P : 4^M ≤ 4*P := h4.trans hPsp
  have hMP : M ≤ 4*P := (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans h4P
  clear_value P
  have hT : plan.shiftsL.length*plan.shiftsR.length ≤ pairC*P^2 := by
    refine hG.2.2.1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2))
    have := Nat.log_le_self 2 x.n; omega
  have hCh : lowChannelCount M ≤ 4*P := (l2wc_channelCount_le M).trans h4P
  have hcps : l2Copies x hp plan ≤ 4*pairC*P^3 := by
    rw [l2wc_copies_eq]
    calc l2wcPre (2*M) (selectorLowFullFoldCutoff M)*(plan.shiftsL.length*plan.shiftsR.length)
        ≤ (4*P)*(pairC*P^2) := Nat.mul_le_mul hCh hT
      _ = 4*pairC*P^3 := by ring
  have hCu : selectorLowFullFoldCutoff M ≤ 9*P := by have := l2wc_cutoff_le M; omega
  have hsl : l2wSlabs x ≤ P := by
    change (x.n+x.s-1)/x.s ≤ P
    exact (Nat.div_le_self _ _).trans (by omega)
  have hH : M/2+1 ≤ 5*P := by omega
  have htot' : tot ≤ 720*(pairC*P^6) := by
    calc tot ≤ 4*(M/2+1)*(l2wSlabs x*(l2Copies x hp plan*selectorLowFullFoldCutoff M)) := htot
      _ ≤ 4*(5*P)*(P*((4*pairC*P^3)*(9*P))) := by gcongr
      _ = 720*(pairC*P^6) := by ring
  have hQ1 : 1 ≤ P^6 := Nat.one_le_pow _ _ hP1
  have hPQ : P ≤ P^6 := Nat.le_self_pow (by norm_num) P
  have hP3 : pairC*P^3 ≤ pairC*P^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP1 (by norm_num))
  have hc' : l2Copies x hp plan ≤ 4*(pairC*P^3) := by rw [← mul_assoc]; exact hcps
  have hpc : pairC+1 ≤ 2^pairC := Nat.lt_two_pow_self
  have hbig : (2^20*(pairC+1))*P^6 ≤ 2^(20+pairC)*P^8 :=
    Nat.mul_le_mul (by rw [pow_add]; exact Nat.mul_le_mul_left _ hpc)
      (Nat.pow_le_pow_right hP1 (by norm_num))
  have e : (2^20*(pairC+1))*P^6 = 1048576*(pairC*P^6)+1048576*P^6 := by ring
  omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage: the cols part `frontierL2WI_cols`

`frontierL2WI_cols_done : type_of% @frontierL2WI_cols`.

The entry body `l2wcEntry` (frame `[0, r, fr]`) reads `lay = mem(r+3)`, the pass context
`stop = mem(lay+10)` (`n`, `s`), the B1 header `hdr = mem(lay+1)` (`copies`, `cut`, `sites = 2M`,
`T`) and `lengths = mem(lay+9)`; computes `M = ⌈2M/2⌉`, `H = ⌈(M+1)/2⌉ = M/2+1`,
`slabs = ⌈n/s⌉` (`l2wcCeilBody`); lays out
`[fr, fr+2M)` coordinate buffer, `tab0`, `tab1` (`copies` words each), `ct` (`8H` header words),
`lp` (the class lists); fills the code tables (`l2wcTablesBody`), writes the class lists
(`l2wcClassesBody`), then the record `[rec+7, srt, xi, lay, B, pt, ct]` at `rec = lp+3·tot`.

Parts (other files): `l2wc_ceil_imeets`, `l2wc_tables_imeets` (Tables), `l2wc_classes_imeets`
(Classes; via `l2wc_copy/slab/class_imeets`, Emit), the math (`l2wc_copies_eq`, `l2wc_decomp`,
`l2wc_codeOf_eq`, `l2wc_kappa_lt`, `l2wc_list_eq`, `l2wc_list_length_le`), the clock
(`l2wc_clock`, `l2wc_cells`). Clock `≤ C·l2LayEnv 4 ≤ C·C'·(h2Env+1)` (`l2LayEnv_le 4`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedSimpArgs false

/-! ## Transport of the fact predicates to a higher top -/

theorem L2WSortedAt.up {x : OracleInst} {hp : 0 < x.p} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {srt top top' : ℕ} (h : L2WSortedAt x hp mem live srt top) (hK : ∀ z < top, mem' z = mem z)
    (hL : live ⊆ live') (ht : top ≤ top') : L2WSortedAt x hp mem' live' srt top' := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  exact ⟨h1,fun j hj => by rw [hK _ (by omega)]; exact h2 j hj,by omega,fun i a b => hL (h4 i a b)⟩

theorem L2WGammaAt.up {x : OracleInst} {hp : 0 < x.p} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {xi top top' : ℕ} (h : L2WGammaAt x hp mem live xi top) (hK : ∀ z < top, mem' z = mem z)
    (hL : live ⊆ live') (ht : top ≤ top') : L2WGammaAt x hp mem' live' xi top' := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨fun i q => ?_,by omega,fun i a b => hL (h3 i a b)⟩
  have hi := i.isLt; have hq := q.isLt
  have : i.val*pcW x hp+q.val < outer x hp*pcW x hp := by
    calc i.val*pcW x hp+q.val < i.val*pcW x hp+pcW x hp := by omega
      _ = (i.val+1)*pcW x hp := by ring
      _ ≤ outer x hp*pcW x hp := Nat.mul_le_mul_right _ (by omega)
  rw [hK _ (by omega)]
  exact h1 i q

theorem l2wc_tau_lt {k : ℕ} (side opp : Bool) {start : ℕ} (hs : start < k) :
    l2wTau k side opp start < 4*k := by
  unfold l2wTau
  cases side <;> cases opp <;> simp <;> omega

theorem L2WPairTabAt.up {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {pt top top' : ℕ}
    (h : L2WPairTabAt x hp hn source mem live pt top) (hK : ∀ z < top, mem' z = mem z)
    (hL : live ⊆ live') (ht : top ≤ top') : L2WPairTabAt x hp hn source mem' live' pt top' := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨fun q hq => ⟨fun i hi => ?_,fun side opp start hs => ?_⟩,by omega,fun i a b => hL (h3 i a b)⟩
  · have hi4 : i < 4 := by simpa using hi
    have hrow : (q+1)*l2wPairStride x hp ≤ x.n*x.n*l2wPairStride x hp :=
      Nat.mul_le_mul_right _ (by omega)
    have hs4 : 4 ≤ l2wPairStride x hp := by unfold l2wPairStride; omega
    rw [hK _ (by rw [Nat.add_mul] at hrow; omega)]
    exact (h1 q hq).1 i hi
  · have hrow : (q+1)*l2wPairStride x hp ≤ x.n*x.n*l2wPairStride x hp :=
      Nat.mul_le_mul_right _ (by omega)
    have htau := l2wc_tau_lt (k := outer x hp) side opp hs
    have hst : l2wPairStride x hp = 4+4*outer x hp := rfl
    rw [hK _ (by rw [Nat.add_mul] at hrow; omega)]
    exact (h1 q hq).2 side opp start hs

/-! ## Pure glue -/

theorem l2wc_tot_le (H slabs copies cut : ℕ) (code0 code1 act : ℕ → ℕ)
    (hact : ∀ c < copies, act c ≤ cut) :
    l2wcTot H slabs copies code0 code1 act ≤ 4*H*(slabs*(copies*cut)) := by
  unfold l2wcTot l2wcOff
  calc ∑ i ∈ Finset.range (4*H), (l2wcClassList H slabs copies code0 code1 act i).length
      ≤ ∑ _i ∈ Finset.range (4*H), slabs*(copies*cut) :=
        Finset.sum_le_sum fun i _ => l2wc_list_length_le _ _ _ _ _ _ hact
    _ = 4*H*(slabs*(copies*cut)) := by simp


/-- The code tables in copy-rank form. -/
theorem l2wc_codes {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp} {μ : ℕ → ℤ}
    {tab0 tab1 : ℕ}
    (h : ∀ j < selectorLowFullFoldCutoff (mid x hp), ∀ t < (2*mid x hp).choose j,
      ∀ u < plan.shiftsL.length*plan.shiftsR.length,
        μ (tab0+((l2wcPre (2*mid x hp) j+t)*(plan.shiftsL.length*plan.shiftsR.length)+u)) =
          (l2wcCode (mid x hp/2+1) false (l2wcLow (2*mid x hp) (mid x hp) j t)
            (j-l2wcLow (2*mid x hp) (mid x hp) j t) : ℤ) ∧
        μ (tab1+((l2wcPre (2*mid x hp) j+t)*(plan.shiftsL.length*plan.shiftsR.length)+u)) =
          (l2wcCode (mid x hp/2+1) true (l2wcLow (2*mid x hp) (mid x hp) j t)
            (j-l2wcLow (2*mid x hp) (mid x hp) j t) : ℤ)) :
    (∀ c < l2Copies x hp plan, μ (tab0+c) = (l2wcCodeOf x hp plan false c : ℤ)) ∧
    (∀ c < l2Copies x hp plan, μ (tab1+c) = (l2wcCodeOf x hp plan true c : ℤ)) := by
  constructor <;>
  · intro c hc
    rw [l2wc_copies_eq] at hc
    obtain ⟨j,hj,t,ht,u,hu,rfl⟩ := l2wc_decomp hc
    rw [l2wc_codeOf_eq _ hj ht hu]
    first | exact (h j hj t ht u hu).1 | exact (h j hj t ht u hu).2

/-- The class lists from the class writer's facts. -/
theorem l2wc_colsAt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp}
    {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {ct lp top : ℕ}
    (hcls : ∀ κ < 4*(mid x hp/2+1),
      Seg μ (ct+2*κ) [((lp+3*l2wcOff (mid x hp/2+1) (l2wSlabs x) (l2Copies x hp plan)
          (l2wcCodeOf x hp plan false) (l2wcCodeOf x hp plan true) (l2Active x hp plan) κ : ℕ) : ℤ),
        ((l2wcClassList (mid x hp/2+1) (l2wSlabs x) (l2Copies x hp plan) (l2wcCodeOf x hp plan false)
          (l2wcCodeOf x hp plan true) (l2Active x hp plan) κ).length : ℤ)] ∧
      L2WCWrote μ lp (l2wcOff (mid x hp/2+1) (l2wSlabs x) (l2Copies x hp plan)
          (l2wcCodeOf x hp plan false) (l2wcCodeOf x hp plan true) (l2Active x hp plan) κ)
        (l2wcClassList (mid x hp/2+1) (l2wSlabs x) (l2Copies x hp plan) (l2wcCodeOf x hp plan false)
          (l2wcCodeOf x hp plan true) (l2Active x hp plan) κ) ∧
      l2wcOff (mid x hp/2+1) (l2wSlabs x) (l2Copies x hp plan) (l2wcCodeOf x hp plan false)
          (l2wcCodeOf x hp plan true) (l2Active x hp plan) κ+
        (l2wcClassList (mid x hp/2+1) (l2wSlabs x) (l2Copies x hp plan) (l2wcCodeOf x hp plan false)
          (l2wcCodeOf x hp plan true) (l2Active x hp plan) κ).length ≤
        l2wcTot (mid x hp/2+1) (l2wSlabs x) (l2Copies x hp plan) (l2wcCodeOf x hp plan false)
          (l2wcCodeOf x hp plan true) (l2Active x hp plan))
    (hct : ct+2*(4*(mid x hp/2+1)) ≤ lp)
    (htop : lp+3*l2wcTot (mid x hp/2+1) (l2wSlabs x) (l2Copies x hp plan) (l2wcCodeOf x hp plan false)
      (l2wcCodeOf x hp plan true) (l2Active x hp plan) ≤ top)
    (hK : ∀ z < top, μ' z = μ z) (hr : r ⊆ r')
    (hd1 : oracleLightDenseSpan r ct (2*(4*(mid x hp/2+1))))
    (hd2 : oracleLightDenseSpan r lp (3*l2wcTot (mid x hp/2+1) (l2wSlabs x) (l2Copies x hp plan)
      (l2wcCodeOf x hp plan false) (l2wcCodeOf x hp plan true) (l2Active x hp plan))) :
    L2WColsAt x hp plan μ' r' ct top := by
  refine ⟨by omega,fun i a b => hr (hd1 i a b),fun side opp rem hrem => ?_⟩
  obtain ⟨hk4,hk2⟩ := l2wc_kappa_lt (x := x) (hp := hp) side opp hrem
  set κ := l2wKappa x hp side opp rem with hκ
  obtain ⟨hseg,hw,hle⟩ := hcls κ hk4
  have hL : l2wcClassList (mid x hp/2+1) (l2wSlabs x) (l2Copies x hp plan) (l2wcCodeOf x hp plan false)
      (l2wcCodeOf x hp plan true) (l2Active x hp plan) κ = l2wColsOf x hp plan side opp rem := by
    unfold l2wcClassList l2wcCodeAt
    rw [← l2wc_list_eq side opp hrem]
    cases side
    · rw [ite_cond_eq_true _ _ (eq_true (hk2.2 rfl))]
    · rw [ite_cond_eq_false _ _ (eq_false (fun h => by simpa using hk2.1 h))]
  rw [hL] at hseg hw hle
  set off := l2wcOff (mid x hp/2+1) (l2wSlabs x) (l2Copies x hp plan) (l2wcCodeOf x hp plan false)
      (l2wcCodeOf x hp plan true) (l2Active x hp plan) κ
  set tot := l2wcTot (mid x hp/2+1) (l2wSlabs x) (l2Copies x hp plan) (l2wcCodeOf x hp plan false)
      (l2wcCodeOf x hp plan true) (l2Active x hp plan)
  refine ⟨lp+3*off,fun i hi => ?_,fun b => fun i hi => ?_,by omega,fun i a b => ?_⟩
  · have hi2 : i < 2 := by simpa using hi
    rw [hK _ (by omega)]; exact hseg i hi
  · have hi3 : i < 3 := by simpa using hi
    have hb := b.isLt
    rw [hK _ (by omega),show lp+3*off+3*b.val+i = lp+3*(off+b.val)+i by ring]
    exact hw b.val hb i hi
  · refine hr ?_
    have := hd2 (3*(off : ℤ)+i) (by omega) (by push_cast at b ⊢; omega)
    push_cast at this ⊢
    rwa [show (lp : ℤ)+(3*(off : ℤ)+i) = (lp : ℤ)+3*(off : ℤ)+i by ring] at this

/-! ## Frame helpers -/

theorem l2wc_load {lim : Limits} {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {i off a : ℕ} {z : ℤ}
    (hi : frame l i = (a : ℤ)) (hoff : (off : ℤ) ≤ lim.word) (hsp : a+off < lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hz : μ (a+off) = z) (hl : ((a+off : ℕ) : ℤ) ∈ r) :
    (M (v i +' k off)).Gives lim ⟨frame l, μ⟩ z ∧
      OracleNativeExpressionReads ⟨frame l, μ⟩ r (M (v i +' k off)) := by
  have hv : (v i +' k off).val ⟨frame l, μ⟩ = ((a+off : ℕ) : ℤ) := by
    simp only [Expr.val,Op.eval]; rw [hi]; push_cast; rfl
  have hspZ : ((a+off : ℕ) : ℤ) < lim.space := by exact_mod_cast hsp
  refine ⟨⟨⟨⟨trivial,hoff,?_⟩,?_⟩,?_⟩,⟨⟨trivial,trivial⟩,?_⟩⟩
  · change |(v i +' k off).val ⟨frame l, μ⟩| ≤ lim.word
    rw [hv,abs_le]; constructor <;> omega
  · rw [hv]; exact ⟨by positivity,hspZ⟩
  · change μ ((v i +' k off).val ⟨frame l, μ⟩).toNat = z
    rw [hv,Int.toNat_natCast,hz]
  · rw [hv]; exact hl

theorem l2wc_var_gives {lim : Limits} {l : List ℤ} {μ : ℕ → ℤ} {i : ℕ} {z : ℤ}
    (hi : frame l i = z) : (v i).Gives lim ⟨frame l, μ⟩ z :=
  ⟨trivial,hi⟩

theorem l2wc_add_gives {lim : Limits} {l : List ℤ} {μ : ℕ → ℤ} {i j a b : ℕ}
    (hi : frame l i = (a : ℤ)) (hj : frame l j = (b : ℤ)) (hw : ((a+b : ℕ) : ℤ) ≤ lim.word) :
    (v i +' v j).Gives lim ⟨frame l, μ⟩ ((a+b : ℕ) : ℤ) := by
  have hv : (v i +' v j).val ⟨frame l, μ⟩ = ((a+b : ℕ) : ℤ) := by
    simp only [Expr.val,Op.eval]; rw [hi,hj]; push_cast; rfl
  refine ⟨⟨trivial,trivial,?_⟩,hv⟩
  change |(v i +' v j).val ⟨frame l, μ⟩| ≤ lim.word
  rw [hv,abs_le]; constructor <;> omega

theorem l2wc_addk_gives {lim : Limits} {l : List ℤ} {μ : ℕ → ℤ} {i a c : ℕ}
    (hi : frame l i = (a : ℤ)) (hc : (c : ℤ) ≤ lim.word) (hw : ((a+c : ℕ) : ℤ) ≤ lim.word) :
    (v i +' k c).Gives lim ⟨frame l, μ⟩ ((a+c : ℕ) : ℤ) := by
  have hv : (v i +' k c).val ⟨frame l, μ⟩ = ((a+c : ℕ) : ℤ) := by
    simp only [Expr.val,Op.eval]; rw [hi]; push_cast; rfl
  refine ⟨⟨trivial,hc,?_⟩,hv⟩
  change |(v i +' k c).val ⟨frame l, μ⟩| ≤ lim.word
  rw [hv,abs_le]; constructor <;> omega

theorem l2wc_addmul_gives {lim : Limits} {l : List ℤ} {μ : ℕ → ℤ} {i j a b c : ℕ}
    (hi : frame l i = (a : ℤ)) (hj : frame l j = (b : ℤ)) (hc : (c : ℤ) ≤ lim.word)
    (hw : ((a+c*b : ℕ) : ℤ) ≤ lim.word) :
    (v i +' k c *' v j).Gives lim ⟨frame l, μ⟩ ((a+c*b : ℕ) : ℤ) := by
  have hcb : ((c*b : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show c*b ≤ a+c*b by omega)) hw
  have hv1 : (k c *' v j).val ⟨frame l, μ⟩ = ((c*b : ℕ) : ℤ) := by
    simp only [Expr.val,Op.eval]; rw [hj]; push_cast; rfl
  have hv : (v i +' k c *' v j).val ⟨frame l, μ⟩ = ((a+c*b : ℕ) : ℤ) := by
    simp only [Expr.val,Op.eval]; rw [hi,hj]; push_cast; rfl
  refine ⟨⟨trivial,⟨hc,trivial,?_⟩,?_⟩,hv⟩
  · change |(k c *' v j).val ⟨frame l, μ⟩| ≤ lim.word
    rw [hv1,abs_le]; constructor <;> omega
  · change |(v i +' k c *' v j).val ⟨frame l, μ⟩| ≤ lim.word
    rw [hv,abs_le]; constructor <;> omega

/-! ## The stage -/

macro "l2wc_cost" : tactic => `(tactic| (simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,
  List.sum_nil,l2wcTablesArgs,l2wcClassesArgs]; omega))

/-- The need: no word constraint (the stage relies on `space ≤ word` and the input facts),
`polyBound s k` cells, depth `8`. -/
def l2wcNeed (s kk : ℕ) (pars : List ℕ) : Need where
  word := 0
  cells := polyBound s kk pars
  depth := 8

theorem l2wcNeed_poly (s kk : ℕ) : PolyNeedN (l2wcNeed s kk) := by
  refine ⟨s+3,kk,fun pars => ⟨Nat.zero_le _,polyBound_mono (by omega) le_rfl pars,?_⟩⟩
  have hb := one_le_polyBound s kk pars
  have e : polyBound (s+3) kk pars = 8*polyBound s kk pars := by
    rw [show s+3 = s+1+1+1 by rfl,h2Q_polyBound_succ,h2Q_polyBound_succ,h2Q_polyBound_succ]
    ring
  show 8 ≤ _
  omega

set_option maxHeartbeats 16000000 in
theorem l2wc_stage (ps : PlanStage) : Nonempty (L2Stage (L2WIPairs ps) (L2WICols ps)) := by
  obtain ⟨C,hC⟩ := l2wc_clock ps.pairC
  obtain ⟨sc,kc,hcells⟩ := l2wc_cells ps.pairC
  obtain ⟨Cenv,Nenv,hEnv⟩ := l2LayEnv_le 4
  refine ⟨{
    lib := l2wcLib
    entry := 0
    K := C*(Cenv+1)
    N := Nenv
    g := fun pars => C*l2LayEnv 4 pars
    need := l2wcNeed sc kc
    need_poly := l2wcNeed_poly sc kc
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hOk
  obtain ⟨hE,hCeil,hTab,hChan,hVis,hCls,hCl,hSl,hCp,hFill,hSuf,hPiv,hStep⟩ := l2wcLib_get hInst
  obtain ⟨hLaid,hlr,srt,xi,pt,hseg,hspan,hrf,hs1,hs2,hs3,hsort,hgam,hpt⟩ := hPre
  have hLaid' := hLaid
  obtain ⟨⟨hIn,-,hGood,-⟩,hCtx,hCtxL,hStopLay,hLayL,hdr,ragged,lengths,h1,h2,h9,h10,-,-,-,-,-,hL⟩ :=
    hLaid'
  dsimp only [L2BLayout] at hL
  obtain ⟨-,a2,-,-,-,a6,a7,-,a9,a10,a11,a12,-,-⟩ := hL
  have hs : 1 ≤ x.s := hIn.pre.2.1
  have hsn : x.s ≤ x.n := hIn.pre.2.2.1
  have hw : (lim.space : ℤ) ≤ lim.word := hOk.space
  have hcellsOk := hOk.cells
  have hdepth := hOk.depth
  simp only [l2wcNeed] at hcellsOk hdepth
  have hnW : (2*x.n : ℤ) ≤ lim.word := by
    have h1' : (2*x.n : ℤ) ≤ (2*x.n : ℤ)^132 :=
      le_self_pow₀ (by have : (1 : ℤ) ≤ x.n := (by exact_mod_cast hn); omega) (by norm_num)
    exact h1'.trans hIn.word
  have h100 : (100 : ℤ) ≤ lim.word := by
    have h1' : (2 : ℤ)^132 ≤ (2*x.n : ℤ)^132 :=
      pow_le_pow_left₀ (by norm_num) (by have : (1 : ℤ) ≤ x.n := (by exact_mod_cast hn); omega) 132
    have h2' : (100 : ℤ) ≤ (2 : ℤ)^132 := by norm_num
    exact h2'.trans (h1'.trans hIn.word)
  have hspW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => by
    have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
    omega
  -- names
  set Mx := mid x hp with hMx
  set cut := selectorLowFullFoldCutoff Mx with hcut
  set T := plan.shiftsL.length*plan.shiftsR.length with hT
  set cps := l2Copies x hp plan with hcps
  set H := Mx/2+1 with hH
  set slabs := l2wSlabs x with hslabs
  have hS : Fintype.card (LowRunSite Mx) = 2*Mx := l2wc_sites Mx
  have hcpsEq : cps = l2wcPre (2*Mx) cut*T := l2wc_copies_eq
  -- the header and the context
  have hh1 : mem (hdr+1) = (cps : ℤ) := by
    simpa [oracleLightLowWorkspaceHeader] using a6 1 (by simp [oracleLightLowWorkspaceHeader])
  have hh2 : mem (hdr+2) = (cut : ℤ) := by
    simpa [oracleLightLowWorkspaceHeader] using a6 2 (by simp [oracleLightLowWorkspaceHeader])
  have hh3 : mem (hdr+3) = ((2*Mx : ℕ) : ℤ) := by
    rw [← hS]
    simpa [oracleLightLowWorkspaceHeader] using a6 3 (by simp [oracleLightLowWorkspaceHeader])
  have hh4 : mem (hdr+4) = (T : ℤ) := by
    simpa [oracleLightLowWorkspaceHeader] using a6 4 (by simp [oracleLightLowWorkspaceHeader])
  have hhL (i : ℕ) (hi : i < 7) : ((hdr+i : ℕ) : ℤ) ∈ live := by
    have := a7 i (by omega) (by exact_mod_cast hi); push_cast; exact this
  have hc0 : mem (gh.stop+0) = (x.n : ℤ) := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using
      hCtx 0 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
  have hc5 : mem (gh.stop+5) = (x.s : ℤ) := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using
      hCtx 5 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
  have hcL (i : ℕ) (hi : i < 14) : ((gh.stop+i : ℕ) : ℤ) ∈ live := by
    have := hCtxL i (by omega) (by exact_mod_cast hi); push_cast; exact this
  have hlayL (i : ℕ) (hi : i < 11) : ((gh.lay+i : ℕ) : ℤ) ∈ live := by
    have := hLayL i (by omega) (by exact_mod_cast hi); push_cast; exact this
  have hrL (i : ℕ) (hi : i < 6) : ((r+i : ℕ) : ℤ) ∈ live := by
    have := hspan i (by omega) (by exact_mod_cast hi); push_cast; exact this
  have hr1 : mem (r+1) = (srt : ℤ) := by simpa using hseg 1 (by simp)
  have hr2 : mem (r+2) = (xi : ℤ) := by simpa using hseg 2 (by simp)
  have hr3 : mem (r+3) = (gh.lay : ℤ) := by simpa using hseg 3 (by simp)
  have hr4 : mem (r+4) = (pcB x hp : ℤ) := by simpa using hseg 4 (by simp)
  have hr5 : mem (r+5) = (pt : ℤ) := by simpa using hseg 5 (by simp)
  -- sizes
  have hlen1 : 1 ≤ x.len := by
    have h1' : 1 ≤ (x.n+x.s-1)/x.s := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have h2' : 1 ≤ x.n*x.n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    change 1 ≤ (x.n+x.s-1)/x.s*(x.n*x.n)
    exact Nat.mul_pos h1' h2'
  have hjobs : cps ≤ l2Jobs x hp plan := by
    change cps ≤ slabWidth x hp*cps
    have : 1 ≤ slabWidth x hp := by
      change 1 ≤ x.len*runs x hp
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by simp [runs]))
    exact Nat.le_mul_of_pos_left cps this
  have hactLe : ∀ c, l2Active x hp plan c ≤ cut := fun c => Nat.sub_le _ _
  set code0 := l2wcCodeOf x hp plan false with hcode0
  set code1 := l2wcCodeOf x hp plan true with hcode1
  set act := l2Active x hp plan with hact
  set tot := l2wcTot H slabs cps code0 code1 act with htot
  have htotLe : tot ≤ 4*H*(slabs*(cps*cut)) := l2wc_tot_le H slabs cps cut code0 code1 act
    (fun c _ => hactLe c)
  have hcellB := hcells x hp plan hGood hs tot htotLe
  have hslabsN : slabs ≤ x.n := by
    change (x.n+x.s-1)/x.s ≤ x.n
    have : x.n+x.s ≤ x.s*x.n+1 := by
      obtain ⟨a, ha⟩ : ∃ a, x.n = a+1 := ⟨x.n-1, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, x.s = b+1 := ⟨x.s-1, by omega⟩
      rw [ha, hb, Nat.mul_succ]
      have := Nat.le_mul_of_pos_left a (by omega : 0 < b+1)
      omega
    exact Nat.div_le_of_le_mul (by omega)
  -- the layout
  set tab0 := fr+2*Mx with htab0
  set tab1 := tab0+cps with htab1
  set ct := tab1+cps with hct
  set lp := ct+8*H with hlp
  set rec := lp+3*tot with hrec
  have hRecSp : rec+7 ≤ lim.space := by omega
  have hd1 : d < lim.depth := by omega
  -- the run
  have hRun : IEnds lim P d (l2wcEntry (base+1) (base+2) (base+5)) ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩ live
      (l2wcEntryTime x.n (2*Mx) Mx cut T H slabs cps tot) (fun σ' r' =>
        σ'.loc 0 = (rec : ℤ) ∧ (∀ z < fr, σ'.mem z = mem z) ∧ live ⊆ r' ∧
        Seg σ'.mem rec [((rec+7 : ℕ) : ℤ),(srt : ℤ),(xi : ℤ),(gh.lay : ℤ),(pcB x hp : ℤ),(pt : ℤ),
          (ct : ℤ)] ∧
        oracleLightDenseSpan r' rec 7 ∧ L2WColsAt x hp plan σ'.mem r' ct rec) := by
    unfold l2wcEntry l2wcEntryTime
    -- reads
    obtain ⟨g,rd⟩ := l2wc_load (l := [0,(r : ℤ),(fr : ℤ)]) (μ := mem) (r := live) (i := 1) (off := 3)
      (a := r) (by simp [frame]) (by push_cast; omega) (by omega) hw hr3 (hrL 3 (by omega))
    refine IEnds.setToThen _ g rd (by simp only [Expr.cost]; omega) ?_
    simp only [setLocal]
    obtain ⟨g,rd⟩ := l2wc_load (l := [0,(r : ℤ),(fr : ℤ),(gh.lay : ℤ)]) (μ := mem) (r := live) (i := 3)
      (off := 10) (a := gh.lay) (by simp [frame]) (by push_cast; omega) (by omega) hw h10
      (hlayL 10 (by omega))
    refine IEnds.setToThen _ g rd (by simp only [Expr.cost]; omega) ?_
    simp only [setLocal]
    obtain ⟨g,rd⟩ := l2wc_load (l := [0,(r : ℤ),(fr : ℤ),(gh.lay : ℤ),(gh.stop : ℤ)]) (μ := mem)
      (r := live) (i := 3) (off := 1) (a := gh.lay) (by simp [frame]) (by push_cast; omega) (by omega)
      hw h1 (hlayL 1 (by omega))
    refine IEnds.setToThen _ g rd (by simp only [Expr.cost]; omega) ?_
    simp only [setLocal]
    obtain ⟨g,rd⟩ := l2wc_load (l := [0,(r : ℤ),(fr : ℤ),(gh.lay : ℤ),(gh.stop : ℤ),(hdr : ℤ)]) (μ := mem)
      (r := live) (i := 3) (off := 9) (a := gh.lay) (by simp [frame]) (by push_cast; omega) (by omega)
      hw h9 (hlayL 9 (by omega))
    refine IEnds.setToThen _ g rd (by simp only [Expr.cost]; omega) ?_
    simp only [setLocal]
    obtain ⟨g,rd⟩ := l2wc_load (l := [0,(r : ℤ),(fr : ℤ),(gh.lay : ℤ),(gh.stop : ℤ),(hdr : ℤ),
      (lengths : ℤ)]) (μ := mem) (r := live) (i := 5) (off := 1) (a := hdr) (by simp [frame])
      (by push_cast; omega) (by omega) hw hh1 (hhL 1 (by omega))
    refine IEnds.setToThen _ g rd (by simp only [Expr.cost]; omega) ?_
    simp only [setLocal]
    obtain ⟨g,rd⟩ := l2wc_load (l := [0,(r : ℤ),(fr : ℤ),(gh.lay : ℤ),(gh.stop : ℤ),(hdr : ℤ),
      (lengths : ℤ),(cps : ℤ)]) (μ := mem) (r := live) (i := 5) (off := 2) (a := hdr) (by simp [frame])
      (by push_cast; omega) (by omega) hw hh2 (hhL 2 (by omega))
    refine IEnds.setToThen _ g rd (by simp only [Expr.cost]; omega) ?_
    simp only [setLocal]
    obtain ⟨g,rd⟩ := l2wc_load (l := [0,(r : ℤ),(fr : ℤ),(gh.lay : ℤ),(gh.stop : ℤ),(hdr : ℤ),
      (lengths : ℤ),(cps : ℤ),(cut : ℤ)]) (μ := mem) (r := live) (i := 5) (off := 3) (a := hdr)
      (by simp [frame]) (by push_cast; omega) (by omega) hw hh3 (hhL 3 (by omega))
    refine IEnds.setToThen _ g rd (by simp only [Expr.cost]; omega) ?_
    simp only [setLocal]
    obtain ⟨g,rd⟩ := l2wc_load (l := [0,(r : ℤ),(fr : ℤ),(gh.lay : ℤ),(gh.stop : ℤ),(hdr : ℤ),
      (lengths : ℤ),(cps : ℤ),(cut : ℤ),((2*Mx : ℕ) : ℤ)]) (μ := mem) (r := live) (i := 5) (off := 4)
      (a := hdr) (by simp [frame]) (by push_cast; omega) (by omega) hw hh4 (hhL 4 (by omega))
    refine IEnds.setToThen _ g rd (by simp only [Expr.cost]; omega) ?_
    simp only [setLocal]
    -- the divisions
    refine IEnds.callToThen (l2wc_ceil_imeets (d := d+1) (a := 2*Mx) (b := 2) (μ := mem) (r := live)
      hCeil (by norm_num) (hspW _ (by omega))) ⟨?_,?_⟩ ?_ hd1 (by simp [Expr.cost]; omega) ?_
    · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl <;> simp [Expr.Safe] <;> omega
    · simp [Expr.val,frame]
    · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl <;> simp [OracleNativeExpressionReads]
    rintro _ μ' r' ⟨rfl,hμ,hr'⟩
    subst μ' r'
    rw [show (2*Mx+2-1)/2 = Mx by omega]
    simp only [setLocal]
    refine IEnds.callToThen (l2wc_ceil_imeets (d := d+1) (a := Mx+1) (b := 2) (μ := mem) (r := live)
      hCeil (by norm_num) (hspW _ (by omega))) ⟨?_,?_⟩ ?_ hd1 (by simp [Expr.cost]; omega) ?_
    · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl <;> simp [Expr.Safe,Expr.val,frame,abs_le] <;> omega
    · simp [Expr.val,frame,Op.eval]
    · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl <;> simp [OracleNativeExpressionReads]
    rintro _ μ' r' ⟨rfl,hμ,hr'⟩
    subst μ' r'
    rw [show (Mx+1+2-1)/2 = H by omega]
    simp only [setLocal]
    obtain ⟨g0,rd0⟩ := l2wc_load (l := [0,(r : ℤ),(fr : ℤ),(gh.lay : ℤ),(gh.stop : ℤ),(hdr : ℤ),
      (lengths : ℤ),(cps : ℤ),(cut : ℤ),((2*Mx : ℕ) : ℤ),(T : ℤ),(Mx : ℤ),(H : ℤ)]) (μ := mem)
      (r := live) (i := 4) (off := 0) (a := gh.stop) (by simp [frame]) (by push_cast; omega) (by omega)
      hw hc0 (hcL 0 (by omega))
    obtain ⟨g5,rd5⟩ := l2wc_load (l := [0,(r : ℤ),(fr : ℤ),(gh.lay : ℤ),(gh.stop : ℤ),(hdr : ℤ),
      (lengths : ℤ),(cps : ℤ),(cut : ℤ),((2*Mx : ℕ) : ℤ),(T : ℤ),(Mx : ℤ),(H : ℤ)]) (μ := mem)
      (r := live) (i := 4) (off := 5) (a := gh.stop) (by simp [frame]) (by push_cast; omega) (by omega)
      hw hc5 (hcL 5 (by omega))
    refine IEnds.callToThen (l2wc_ceil_imeets (d := d+1) (a := x.n) (b := x.s) (μ := mem) (r := live)
      hCeil hs (by push_cast; omega)) ⟨?_,?_⟩ ?_ hd1 (by simp [Expr.cost]; omega) ?_
    · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl
      · exact g0.1
      · exact g5.1
    · simp only [List.map_cons,List.map_nil,g0.2,g5.2]
    · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl
      · exact rd0
      · exact rd5
    rintro _ μ' r' ⟨rfl,hμ,hr'⟩
    subst μ' r'
    rw [show (x.n+x.s-1)/x.s = slabs from rfl]
    simp only [setLocal]
    -- the layout
    refine IEnds.setToThen (tab0 : ℤ) (l2wc_add_gives (a := fr) (b := 2*Mx) (by simp [frame])
      (by simp [frame]) (hspW _ (by omega))) (by simp [OracleNativeExpressionReads])
      (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
    simp only [setLocal]
    refine IEnds.setToThen (tab1 : ℤ) (l2wc_add_gives (a := tab0) (b := cps) (by simp [frame])
      (by simp [frame]) (hspW _ (by omega))) (by simp [OracleNativeExpressionReads])
      (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
    simp only [setLocal]
    refine IEnds.setToThen (ct : ℤ) (l2wc_add_gives (a := tab1) (b := cps) (by simp [frame])
      (by simp [frame]) (hspW _ (by omega))) (by simp [OracleNativeExpressionReads])
      (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
    simp only [setLocal]
    refine IEnds.setToThen (lp : ℤ) (l2wc_addmul_gives (a := ct) (b := H) (c := 8) (by simp [frame])
      (by simp [frame]) (by push_cast; omega) (hspW _ (by omega))) (by simp [OracleNativeExpressionReads])
      (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
    simp only [setLocal]
    -- the tables
    refine IEnds.callToThen (l2wc_tables_imeets (d := d+1) (μ := mem) (r := live) (cut := cut)
      (S := 2*Mx) (Mm := Mx) (H := H) (cb := fr) (tab0 := tab0) (tab1 := tab1) (T := T)
      hTab hChan hVis hFill hSuf hStep hPiv (by omega) hw h100 (l2wc_cutoff_le Mx)
      (hspW _ (by have := l2wc_cutoff_le Mx; omega)) (by omega)
      (hspW _ (by omega)) (hspW _ (by omega)) (by omega) (by rw [← hcpsEq]) (by rw [← hcpsEq]; omega)) ⟨?_,?_⟩ ?_ hd1
      (by simp [Expr.cost,l2wcTablesArgs]; omega) ?_
    · intro e he; simp only [l2wcTablesArgs,List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
    · simp [Expr.val,frame,l2wcTablesArgs]
    · intro e he; simp only [l2wcTablesArgs,List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
    rintro _ μ3 r3 ⟨ht1,ht2,ht3,ht4,ht5⟩
    simp only [setLocal]
    obtain ⟨hcode0',hcode1'⟩ := l2wc_codes ht1
    have hcpsZ : ((l2wcPre (2*Mx) cut : ℕ) : ℤ)*(T : ℤ) = (cps : ℤ) := by rw [hcpsEq]; push_cast; ring
    rw [hcpsZ] at ht4 ht5
    -- the class lists
    refine IEnds.callToThen (l2wc_classes_imeets (d := d+1) (μ := μ3) (r := r3) (ct := ct) (lp := lp)
      (H := H) (slabs := slabs) (copies := cps) (tab0 := tab0) (tab1 := tab1) (lengths := lengths)
      code0 code1 act hCls hCl hSl hCp (by omega) hw h100
      (le_trans (by exact_mod_cast hslabsN) (by omega : (x.n : ℤ) ≤ lim.word)) hcode0' hcode1' ?_ ht4 ht5
      ?_ (by omega) (by omega) (by omega) (by omega) (by omega)) ⟨?_,?_⟩ ?_ hd1
      (by have : l2wcClassesTime H slabs cps (l2wcTot H slabs cps code0 code1 act) =
            l2wcClassesTime H slabs cps tot := rfl
          simp [Expr.cost,l2wcClassesArgs,l2wcTablesArgs]; omega) ?_
    · intro c hc
      rw [ht2 _ (Or.inl (by omega))]
      exact a10 c (by omega)
    · intro i h0 h1'
      have hj' : (cps : ℤ) ≤ l2Jobs x hp plan := by exact_mod_cast hjobs
      exact ht3 (a9 i h0 (by omega))
    · intro e he; simp only [l2wcClassesArgs,List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
    · simp [Expr.val,frame,l2wcClassesArgs]
    · intro e he; simp only [l2wcClassesArgs,List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
    rintro _ μ4 r4 ⟨rfl,hc1,hc2,hc3,hc4,hc5⟩
    rw [← htot] at hc1 hc2 hc5 ⊢
    simp only [setLocal]
    have hmr : ∀ z < fr, μ4 z = mem z := fun z hz => by
      rw [hc2 z (Or.inl (by omega)),ht2 z (Or.inl hz)]
    have hlive : ∀ z ∈ live, z ∈ r4 := fun z hz => hc3 (ht3 hz)
    have hrr : r+6 ≤ fr := hrf
    -- the record
    refine IEnds.setToThen (rec : ℤ) (l2wc_addmul_gives (a := lp) (b := tot) (c := 3) (by simp [frame])
      (by simp [frame]) (by push_cast; omega) (hspW _ (by omega))) (by simp [OracleNativeExpressionReads])
      (by l2wc_cost) ?_
    simp only [setLocal]
    refine IEnds.storeToThen rec ((rec+7 : ℕ) : ℤ) ⟨l2wc_var_gives (by simp [frame]),
      l2wc_addk_gives (by simp [frame]) (by omega) (hspW _ (by omega)),by omega⟩
      (by simp [OracleNativeExpressionReads]) (by simp [OracleNativeExpressionReads])
      (by l2wc_cost) ?_
    obtain ⟨g1,rd1⟩ := l2wc_load (l := [0,(r : ℤ),(fr : ℤ),(gh.lay : ℤ),(gh.stop : ℤ),(hdr : ℤ),
      (lengths : ℤ),(cps : ℤ),(cut : ℤ),((2*Mx : ℕ) : ℤ),(T : ℤ),(Mx : ℤ),(H : ℤ),(slabs : ℤ),(tab0 : ℤ),
      (tab1 : ℤ),(ct : ℤ),(lp : ℤ),(tot : ℤ),(rec : ℤ)]) (μ := Function.update μ4 rec ((rec+7 : ℕ) : ℤ))
      (r := insert (rec : ℤ) r4) (i := 1) (off := 1) (a := r) (z := (srt : ℤ)) (by simp [frame]) (by push_cast; omega)
      (by omega) hw (by rw [Function.update_of_ne (by omega),hmr _ (by omega)]; exact hr1)
      (Set.mem_insert_of_mem _ (hlive _ (hrL 1 (by omega))))
    refine IEnds.storeToThen (rec+1) (srt : ℤ) ⟨l2wc_addk_gives (by simp [frame]) (by omega)
      (hspW _ (by omega)),g1,by omega⟩ (by simp [OracleNativeExpressionReads]) rd1
      (by l2wc_cost) ?_
    obtain ⟨g2,rd2⟩ := l2wc_load (l := [0,(r : ℤ),(fr : ℤ),(gh.lay : ℤ),(gh.stop : ℤ),(hdr : ℤ),
      (lengths : ℤ),(cps : ℤ),(cut : ℤ),((2*Mx : ℕ) : ℤ),(T : ℤ),(Mx : ℤ),(H : ℤ),(slabs : ℤ),(tab0 : ℤ),
      (tab1 : ℤ),(ct : ℤ),(lp : ℤ),(tot : ℤ),(rec : ℤ)]) (μ := Function.update (Function.update μ4 rec ((rec+7 : ℕ) : ℤ)) (rec+1) (srt : ℤ))
      (r := insert ((rec+1 : ℕ) : ℤ) (insert (rec : ℤ) r4)) (i := 1) (off := 2) (a := r) (z := (xi : ℤ)) (by simp [frame]) (by push_cast; omega)
      (by omega) hw (by simp (disch := omega) only [Function.update_of_ne]; rw [hmr _ (by omega)]; exact hr2)
      (by repeat (first | exact hlive _ (hrL 2 (by omega)) | apply Set.mem_insert_of_mem))
    refine IEnds.storeToThen (rec+2) (xi : ℤ) ⟨l2wc_addk_gives (by simp [frame]) (by omega)
      (hspW _ (by omega)),g2,by omega⟩ (by simp [OracleNativeExpressionReads]) rd2 (by l2wc_cost) ?_
    refine IEnds.storeToThen (rec+3) (gh.lay : ℤ) ⟨l2wc_addk_gives (by simp [frame]) (by omega)
      (hspW _ (by omega)),l2wc_var_gives (by simp [frame]),by omega⟩ (by simp [OracleNativeExpressionReads])
      (by simp [OracleNativeExpressionReads]) (by l2wc_cost) ?_
    obtain ⟨g4,rd4⟩ := l2wc_load (l := [0,(r : ℤ),(fr : ℤ),(gh.lay : ℤ),(gh.stop : ℤ),(hdr : ℤ),
      (lengths : ℤ),(cps : ℤ),(cut : ℤ),((2*Mx : ℕ) : ℤ),(T : ℤ),(Mx : ℤ),(H : ℤ),(slabs : ℤ),(tab0 : ℤ),
      (tab1 : ℤ),(ct : ℤ),(lp : ℤ),(tot : ℤ),(rec : ℤ)]) (μ := Function.update (Function.update (Function.update (Function.update μ4 rec ((rec+7 : ℕ) : ℤ)) (rec+1) (srt : ℤ)) (rec+2) (xi : ℤ)) (rec+3) (gh.lay : ℤ))
      (r := insert ((rec+3 : ℕ) : ℤ) (insert ((rec+2 : ℕ) : ℤ) (insert ((rec+1 : ℕ) : ℤ) (insert (rec : ℤ) r4)))) (i := 1) (off := 4) (a := r) (z := (pcB x hp : ℤ)) (by simp [frame]) (by push_cast; omega)
      (by omega) hw (by simp (disch := omega) only [Function.update_of_ne]; rw [hmr _ (by omega)]; exact hr4)
      (by repeat (first | exact hlive _ (hrL 4 (by omega)) | apply Set.mem_insert_of_mem))
    refine IEnds.storeToThen (rec+4) (pcB x hp : ℤ) ⟨l2wc_addk_gives (by simp [frame]) (by omega)
      (hspW _ (by omega)),g4,by omega⟩ (by simp [OracleNativeExpressionReads]) rd4 (by l2wc_cost) ?_
    obtain ⟨g5,rd5⟩ := l2wc_load (l := [0,(r : ℤ),(fr : ℤ),(gh.lay : ℤ),(gh.stop : ℤ),(hdr : ℤ),
      (lengths : ℤ),(cps : ℤ),(cut : ℤ),((2*Mx : ℕ) : ℤ),(T : ℤ),(Mx : ℤ),(H : ℤ),(slabs : ℤ),(tab0 : ℤ),
      (tab1 : ℤ),(ct : ℤ),(lp : ℤ),(tot : ℤ),(rec : ℤ)]) (μ := Function.update (Function.update (Function.update (Function.update (Function.update μ4 rec ((rec+7 : ℕ) : ℤ)) (rec+1) (srt : ℤ)) (rec+2) (xi : ℤ)) (rec+3) (gh.lay : ℤ)) (rec+4) (pcB x hp : ℤ))
      (r := insert ((rec+4 : ℕ) : ℤ) (insert ((rec+3 : ℕ) : ℤ) (insert ((rec+2 : ℕ) : ℤ) (insert ((rec+1 : ℕ) : ℤ) (insert (rec : ℤ) r4))))) (i := 1) (off := 5) (a := r) (z := (pt : ℤ)) (by simp [frame]) (by push_cast; omega)
      (by omega) hw (by simp (disch := omega) only [Function.update_of_ne]; rw [hmr _ (by omega)]; exact hr5)
      (by repeat (first | exact hlive _ (hrL 5 (by omega)) | apply Set.mem_insert_of_mem))
    refine IEnds.storeToThen (rec+5) (pt : ℤ) ⟨l2wc_addk_gives (by simp [frame]) (by omega)
      (hspW _ (by omega)),g5,by omega⟩ (by simp [OracleNativeExpressionReads]) rd5 (by l2wc_cost) ?_
    refine IEnds.storeToThen (rec+6) (ct : ℤ) ⟨l2wc_addk_gives (by simp [frame]) (by omega)
      (hspW _ (by omega)),l2wc_var_gives (by simp [frame]),by omega⟩ (by simp [OracleNativeExpressionReads])
      (by simp [OracleNativeExpressionReads]) (by l2wc_cost) ?_
    refine IEnds.setTo (rec : ℤ) (l2wc_var_gives (by simp [frame])) (by simp [OracleNativeExpressionReads])
      (by l2wc_cost) ⟨by simp [frame,setLocal],?_,?_,?_,?_,?_⟩
    · intro z hz
      simp (disch := omega) only [Function.update_of_ne]
      exact hmr z hz
    · intro z hz
      repeat (first | exact hlive _ hz | apply Set.mem_insert_of_mem)
    · intro i hi
      have hi7 : i < 7 := by simpa using hi
      interval_cases i <;> simp [Function.update_apply]
    · intro i h0 h1
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    · refine l2wc_colsAt hc1 (by omega) le_rfl (fun z hz => ?_) (fun z hz => ?_) hc4 hc5
      · simp (disch := omega) only [Function.update_of_ne]
      · repeat (first | exact hz | apply Set.mem_insert_of_mem)
  -- the stage
  obtain ⟨out,t,live',hExec,ht,h0,hlow,hlive,hseg',hdense',hcols⟩ := hRun
  have hT : l2wcEntryTime x.n (2*Mx) Mx cut T H slabs cps tot ≤
      C*l2LayEnv 4 (foldedScratchOracleTask.pars x) := hC x hp plan hGood hs hsn tot htotLe
  refine ⟨_,hE,out,t,live',rec,rec+7,?_,hExec,h0,by omega,by omega,?_,?_,?_,hlow,?_⟩
  · unfold h2Clock
    by_cases hreg : h2Regular Nenv (foldedScratchOracleTask.pars x)
    · rw [if_pos hreg]
      have hb := hEnv _ hreg
      have : C*l2LayEnv 4 (foldedScratchOracleTask.pars x) ≤
          C*(Cenv+1)*(h2Env (foldedScratchOracleTask.pars x)+1) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (hb.trans (Nat.mul_le_mul_right _ (by omega)))
      omega
    · rw [if_neg hreg]; dsimp only; omega
  · simp only [l2wcNeed]; omega
  · simpa using hseg' 0 (by simp)
  · simpa using hdense' 0 (by norm_num) (by norm_num)
  · have hkr : ∀ z < r, out.mem z = mem z := fun z hz => hlow z (by omega)
    refine ⟨l2LaidAt_transport' hLaid (fun z hz _ => hlow z (by omega)) hlive,by omega,srt,xi,pt,ct,hseg',
      hdense',le_rfl,hs1,hs2,hs3,by omega,hsort.up hkr hlive (by omega),hgam.up hkr hlive (by omega),
      hpt.up hkr hlive (by omega),hcols⟩

/-- The final form. -/
theorem frontierL2WI_cols_done : stub_pi% @APSPResearch.Frontier.frontierL2WI_cols.stmt :=
  l2wc_stage

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

lemma l2wbv_poly (W : ℕ) : (W+1)^6 ≤ 6^6*2^W := by
  have h1 : W+1 ≤ 6*(W/6+1) := by omega
  have h2 : W/6+1 ≤ 2^(W/6) := Nat.lt_two_pow_self
  have h3 : (W+1)^6 ≤ (6*2^(W/6))^6 := Nat.pow_le_pow_left (h1.trans (Nat.mul_le_mul_left _ h2)) 6
  have h4 : (6*2^(W/6))^6 = 6^6*2^(6*(W/6)) := by rw [mul_pow, ← pow_mul, Nat.mul_comm (W/6)]
  have h5 : 2^(6*(W/6)) ≤ 2^W := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc (W+1)^6 ≤ _ := h3
    _ = _ := h4
    _ ≤ 6^6*2^W := Nat.mul_le_mul_left _ h5

theorem frontierL2WBV_preFits_done : stub_pi% @frontierL2WBV_preFits.stmt := by
  intro ps
  refine ⟨6^6, ?_⟩
  intro x _ hp hn plan hg
  rcases Nat.eq_zero_or_pos x.s with h0 | hs0
  · have hM : mid x hp = 0 := by simp [mid, oracleUnitPackedLayout, h0]
    have hk : outer x hp = 0 := by simp [outer, hM]
    have : l2wbvPreWork x hp = 1 := by simp [l2wbvPreWork, pcW, hM, hk]
    rw [this]
    nlinarith [Nat.zero_le (l2wBankWork x hp plan + h2EnvU (foldedScratchOracleTask.pars x))]
  have hgood := (l2bk_good_pos (mid x hp) (outer x hp)).1
  obtain ⟨_, _, _, hL, hR, _⟩ := hg
  obtain ⟨Q, hQ⟩ := Finset.card_pos.mp hgood
  obtain ⟨sL, hsL, _⟩ := hL Q hQ default
  obtain ⟨sR, hsR, _⟩ := hR Q hQ default
  have hLp : 1 ≤ plan.shiftsL.length := List.length_pos_iff_exists_mem.mpr ⟨_, hsL⟩
  have hRp : 1 ≤ plan.shiftsR.length := List.length_pos_iff_exists_mem.mpr ⟨_, hsR⟩
  have hs : 1 ≤ (x.n+x.s-1)/x.s := (Nat.one_le_div_iff hs0).mpr (by omega)
  have hrun : 1 ≤ runs x hp := by simp [runs]
  have hW : pcW x hp = mid x hp + outer x hp := rfl
  have hbank : 12^(mid x hp+outer x hp)*(2*(mid x hp+outer x hp)+1) ≤ l2wBankWork x hp plan := by
    unfold l2wBankWork
    simp only []
    set good := (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card
    set bands := x.n*oracleUnitSide x.p/selectorPhysicalBandWidth (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))+1
    have hb : 1 ≤ bands^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h1 : 1 ≤ bands^2*((x.n+x.s-1)/x.s)*runs x hp*(plan.shiftsL.length*plan.shiftsR.length)*2*good^2 := by
      have := Nat.mul_le_mul hb hs
      have := Nat.mul_le_mul this hrun
      have := Nat.mul_le_mul this (Nat.mul_le_mul hLp hRp)
      have := Nat.mul_le_mul this (show 1 ≤ 2 by norm_num)
      have := Nat.mul_le_mul this (Nat.one_le_pow 2 good hgood)
      simpa using this
    calc _ ≤ 1*(12^(mid x hp+outer x hp)*(2*(mid x hp+outer x hp)+1)) := by simp
      _ ≤ _ := Nat.mul_le_mul h1 (Nat.le_add_right _ _)
  unfold l2wbvPreWork
  rw [hW]
  set M := mid x hp
  set k := outer x hp
  have hc : (M+k).choose M ≤ 2^(M+k) := Nat.choose_le_two_pow _ _
  have hk2 : 2^k ≤ 2^(M+k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp6 := l2wbv_poly (M+k)
  have h8 : 2^(M+k)*(2^(M+k)*2^(M+k)) ≤ 12^(M+k) := by
    rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) _
  calc (M+k+1)^6*2^k*(M+k).choose M
      ≤ (6^6*2^(M+k))*2^(M+k)*2^(M+k) := Nat.mul_le_mul (Nat.mul_le_mul hp6 hk2) hc
    _ = 6^6*(2^(M+k)*(2^(M+k)*2^(M+k))) := by ring
    _ ≤ 6^6*12^(M+k) := Nat.mul_le_mul_left _ h8
    _ ≤ 6^6*(12^(M+k)*(2*(M+k)+1)) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
    _ ≤ 6^6*l2wBankWork x hp plan := Nat.mul_le_mul_left _ hbank
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 proper: sub-skeleton of the raw fill `frontierL2WBV_rawFill`

The fill writes the `12^W` raw words `l2wbvFillRaw … a` (`W = M+k`) at `tb+1+l2wbvRawIdx a`.
Raw index `c` has base-12 digits `l2wbvDig c p = 3·normal+opposite` (`l2wbvRawOf c`). For side
`w = 1` the normal letters are read through the right block and the opposite letters through the
left one (`l2wbvLetN`, `l2wbvLetO`); both are global words indexed by `Fin W`.

Program (glue `frontierL2WBV_rawFill_of`, frame `[lay, g1, g2, sc, B, bt, gt, w, run, i, j, mL,
mR, g]`):
1. `M := sites/2` (`sites` from the low workspace header), `W := (10107·M+999)/1000`, `k := W−M`.
2. **prep** `[lay, M, k, w, i, j, mL, mR, g] ↦ pr` (`L2WBVFillPrepAt`): powers of two, the
   site tables `pn`/`po` of both blocks, the shift bits of `shiftsL[i]`, `shiftsR[j]`, and the
   region rows `[sites bits, capN, capO]`.
3. state `st` (`4W+M` words, `L2WBVFillStateAt … 0`): zero fill.
4. for `c < 12^W`: `M(tb+1+c) := leaf [...]`; if `c+1 < 12^W`, **step** `[...]`.
   * **leaf** (read only) the explicit leaf formula `l2wbvLeafF` of the letters of `c`: crop,
     run, private block, catalog rank by binary search in `sc`, normal bits, gate, translated
     band read, `2^rare`.
   * **step** base-12 increment with incremental `0/1` vectors `Γ·[N=3]`, `Γ·[O=2]`, `Ξ·[O=1]`
     (xor as `a+b−2ab`). Its clock is `C·(W+1)·(carry c+1)`; the potential `#{digits = 11}`
     bounds the total by `2·12^W` units.

Parts:
* **F1** (math, proved in `…RawFillMath`) `l2wbvFillRaw_eq_leafF_done`, `l2wbvRawIdx_rawOf_done`,
  `l2wbvRawOf_rawIdx_done`.
* **F2** (native) `frontierL2WBV_fillPrep`.
* **F3** (native) `frontierL2WBV_fillLeaf`.
* **F4** (native) `frontierL2WBV_fillStep`.
* **F5** (glue) `frontierL2WBV_rawFill_of`, `frontierL2WBV_rawFill_done`.

Unknown masks (`mL`, `mR` of no block) are harmless: every table entry stays in range (the
robust conjuncts), and only the exact conjuncts assume blocks.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Raw words and letters -/

/-- Digit `p` of `c` in base 12. -/
def l2wbvDig (c p : ℕ) : ℕ := c/12^p%12

/-- The raw word of index `c` (digits `3·normal+opposite`, inner sites low). -/
def l2wbvRawOf {M k : ℕ} (c : ℕ) : AlignedRawHalf M k :=
  (fun s => ⟨l2wbvDig c (finSumFinEquiv s).val/3,by unfold l2wbvDig; omega⟩,
    fun s => ⟨l2wbvDig c (finSumFinEquiv s).val%3,by omega⟩)

/-- The normal letters of index `c`, read through block `b`. -/
def l2wbvLetN {M k : ℕ} (c : ℕ) (b : WalshBandBlock M k) : Fin (M+k) → Fin 4 :=
  (l2wbvRawOf c).1 ∘ (binaryLocatorIndex M k b).symm

/-- The opposite letters of index `c`, read through block `b`. -/
def l2wbvLetO {M k : ℕ} (c : ℕ) (b : WalshBandBlock M k) : Fin (M+k) → Fin 3 :=
  (l2wbvRawOf c).2 ∘ (binaryLocatorIndex M k b).symm

/-- The number of trailing digits `11` of `c` (the carries of `c ↦ c+1`). -/
def l2wbvCarry (c : ℕ) : ℕ :=
  if h : c%12 = 11 then l2wbvCarry (c/12)+1 else 0
termination_by c
decreasing_by omega

/-- A `0/1` word of a bit. -/
abbrev l2wbvBit (b : Bool) : ℤ := if b then 1 else 0

/-! ## The leaf formula -/

open Classical in
/-- The raw word of a side at letters `N`, `O`, unfolded: crop, run, private block, gate,
translated band, `2^rare`. Shift indices are naturals (`getD`). -/
def l2wbvLeafF (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)
    (band : WalshBandTransform ℤ (mid x hp) (outer x hp)) (side : Bool) (run i j : ℕ)
    (N : Fin (mid x hp+outer x hp) → Fin 4) (O : Fin (mid x hp+outer x hp) → Fin 3) : ℤ :=
  let M := mid x hp
  let k := outer x hp
  let capN := if side then plan.capR else plan.capL
  let capO := if side then plan.capL else plan.capR
  let nr := (alignedNormalRare N).card
  let orr := (alignedOppositeRare O).card
  if (∀ r ∈ plan.regions, (alignedNormalRare N ∩ plan.sites r).card ≤ capN r ∧
      (alignedOppositeRare O ∩ plan.sites r).card ≤ capO r) ∧
      (if side then (nr : ℤ)-orr else (orr : ℤ)-nr) = (run : ℤ)-((M+k : ℕ) : ℤ) then
    if hc : (alignedNormalPrivate N).card = M then
      let Q : WalshBandBlock M k := ⟨alignedNormalPrivate N,hc⟩
      if Q ∈ selectorPhysicalGoodCatalog M k then
        let nb : Fin k → Bool := fun jj => decide (N (binaryLocatorIndex M k Q (.inr jj)) = 1)
        let fq := walshRawAddress (pcΓ x hp).2 O 1
        let m1 := walshRawAddress (pcΓ x hp).1 N 3
        let m2 := walshRawAddress (pcΓ x hp).1 O 2
        let h : FoldMiddle M := if side then (m2,m1) else (m1,m2)
        l2wbvBit (l2wbvGate x hp plan side (if side then j else i) Q m1)*2^nr*
          walshTransformBand band Q nb fq
            ((walshMiddleShift (plan.shiftsL.getD i 0)).symm h.1,
              (walshMiddleShift (plan.shiftsR.getD j 0)).symm h.2)
      else 0
    else 0
  else 0

/-! ## Formats -/

/-- The prep tables at `pr = [p2, pn, po, sv, rg, nR]` (all below `f`): `2^t` (`t ≤ W`); the
sites of the raw positions through the normal block (`pn`) and the opposite block (`po`); the
shift bits of `shiftsL[i]` and `shiftsR[j]` (`sv`, `2M` words); `nR` region rows of `W+2` words
`[sites bits, capN, capO]` (`rg`), ending exactly at `f = rg+nR·(W+2)`. -/
def L2WBVFillPrepAt (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp) (side : Bool)
    (i j mL mR : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (pr f : ℕ) : Prop :=
  let M := mid x hp
  let W := mid x hp+outer x hp
  ∃ p2 pn po sv rg nR : ℕ,
    Seg mem pr [(p2 : ℤ),(pn : ℤ),(po : ℤ),(sv : ℤ),(rg : ℤ),(nR : ℤ)] ∧
    oracleLightDenseSpan live pr 6 ∧
    pr+6 ≤ p2 ∧ p2+(W+1) ≤ pn ∧ pn+W ≤ po ∧ po+W ≤ sv ∧ sv+2*M ≤ rg ∧ rg+nR*(W+2) = f ∧
    oracleLightDenseSpan live p2 (W+1) ∧ oracleLightDenseSpan live pn W ∧
    oracleLightDenseSpan live po W ∧ oracleLightDenseSpan live sv (2*M) ∧
    oracleLightDenseSpan live rg (nR*(W+2)) ∧
    (∀ t ≤ W, mem (p2+t) = ((2^t : ℕ) : ℤ)) ∧
    (∀ p < W, ∃ t < W, mem (pn+p) = (t : ℤ)) ∧ (∀ p < W, ∃ t < W, mem (po+p) = (t : ℤ)) ∧
    (∀ blockL blockR : WalshBandBlock (mid x hp) (outer x hp),
      siteMask blockL.val = mL → siteMask blockR.val = mR → ∀ p : Fin W,
        mem (pn+p.val) =
          ((binaryLocatorIndex M (outer x hp) (if side then blockR else blockL)
            (finSumFinEquiv.symm p)).val : ℤ) ∧
        mem (po+p.val) =
          ((binaryLocatorIndex M (outer x hp) (if side then blockL else blockR)
            (finSumFinEquiv.symm p)).val : ℤ)) ∧
    (∀ q : Fin M, mem (sv+q.val) = ((plan.shiftsL.getD i 0 q).val : ℤ) ∧
      mem (sv+M+q.val) = ((plan.shiftsR.getD j 0 q).val : ℤ)) ∧
    plan.regions = Finset.range nR ∧
    ∀ r < nR, (∀ t : Fin W, mem (rg+r*(W+2)+t.val) = if t ∈ plan.sites r then 1 else 0) ∧
      mem (rg+r*(W+2)+W) = ((if side then plan.capR r else plan.capL r : ℕ) : ℤ) ∧
      mem (rg+r*(W+2)+W+1) = ((if side then plan.capL r else plan.capR r : ℕ) : ℤ)

/-- The size of the fill state: digits, normal letters, opposite letters (`W` each), then the
`0/1` vectors `Γ·[N=3]`, `Γ·[O=2]` (`M` each) and `Ξ·[O=1]` (`k`). -/
def l2wbvStateSize (x : OracleInst) (hp : 0 < x.p) : ℕ := 4*(mid x hp+outer x hp)+mid x hp

/-- The fill state of index `c` at `st` (`l2wbvStateSize` words). -/
def L2WBVFillStateAt (x : OracleInst) (hp : 0 < x.p) (side : Bool) (mL mR c : ℕ) (mem : ℕ → ℤ)
    (live : Set ℤ) (st : ℕ) : Prop :=
  let M := mid x hp
  let W := mid x hp+outer x hp
  oracleLightDenseSpan live st (l2wbvStateSize x hp) ∧
  (∀ p < W, mem (st+p) = (l2wbvDig c p : ℤ)) ∧
  (∀ t < W, ∃ a < 4, mem (st+W+t) = (a : ℤ)) ∧ (∀ t < W, ∃ a < 3, mem (st+2*W+t) = (a : ℤ)) ∧
  (∀ q < W+M, mem (st+3*W+q) = 0 ∨ mem (st+3*W+q) = 1) ∧
  ∀ blockL blockR : WalshBandBlock (mid x hp) (outer x hp),
    siteMask blockL.val = mL → siteMask blockR.val = mR →
    let N := l2wbvLetN c (if side then blockR else blockL)
    let O := l2wbvLetO c (if side then blockL else blockR)
    (∀ t : Fin W, mem (st+W+t.val) = ((N t).val : ℤ) ∧ mem (st+2*W+t.val) = ((O t).val : ℤ)) ∧
    (∀ q : Fin M, mem (st+3*W+q.val) = l2wbvBit (walshRawAddress (pcΓ x hp).1 N 3 q) ∧
      mem (st+3*W+M+q.val) = l2wbvBit (walshRawAddress (pcΓ x hp).1 O 2 q)) ∧
    ∀ q : Fin (outer x hp), mem (st+3*W+2*M+q.val) = l2wbvBit (walshRawAddress (pcΓ x hp).2 O 1 q)

/-! ## The parts -/

/-- (F2) The prep tables, `[lay, M, k, w, i, j, mL, mR, g] ↦ pr`. -/
structure L2WBVFillPrep (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (g : ℕ) (w : ℤ) (i j mL mR : ℕ),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ g →
    i < plan.shiftsL.length → j < plan.shiftsR.length →
    d+depth ≤ lim.depth → g+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d
      [(gh.lay : ℤ),(mid x hp : ℤ),(outer x hp : ℤ),w,(i : ℤ),(j : ℤ),(mL : ℤ),(mR : ℤ),(g : ℤ)]
      mem live (C*l2wbvRootLine x hp)
      fun ret μ' live' => ∃ pr f : ℕ, ret = (pr : ℤ) ∧ g ≤ pr ∧ pr ≤ f ∧
        f ≤ g+scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z, (z < g ∨ f ≤ z) → μ' z = mem z) ∧
        L2WBVFillPrepAt x hp plan (decide (w = 1)) i j mL mR μ' live' pr f

/-- (F3) The leaf, read only: `[lay, M, k, sc, B, bt, gt, w, run, i, j, pr, st] ↦ v` with `v` the
leaf formula of the letters of the state's index and `|v| ≤ 4^W`. -/
structure L2WBVFillLeaf (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (band : WalshBandTransform ℤ (mid x hp) (outer x hp))
      (sc top bt fb gt fg pr fp st : ℕ) (w : ℤ) (run i j mL mR c : ℕ),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay →
    L2WSortedAt x hp mem live sc top →
    L2WBVBandTabAt x hp band mem live bt fb →
    L2WBVGateTabAt x hp plan (decide (w = 1)) (if w = 1 then j else i) mem live gt fg →
    L2WBVFillPrepAt x hp plan (decide (w = 1)) i j mL mR mem live pr fp →
    L2WBVFillStateAt x hp (decide (w = 1)) mL mR c mem live st →
    i < plan.shiftsL.length → j < plan.shiftsR.length →
    top ≤ lim.space → fb ≤ lim.space → fg ≤ lim.space → fp ≤ lim.space →
    st+l2wbvStateSize x hp ≤ lim.space →
    d+depth ≤ lim.depth → (lim.space : ℤ) ≤ lim.word →
    (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d
      [(gh.lay : ℤ),(mid x hp : ℤ),(outer x hp : ℤ),(sc : ℤ),(pcB x hp : ℤ),(bt : ℤ),(gt : ℤ),w,
        (run : ℤ),(i : ℤ),(j : ℤ),(pr : ℤ),(st : ℤ)]
      mem live (C*(mid x hp+outer x hp+1))
      fun ret μ' live' => μ' = mem ∧ live' = live ∧
        |ret| ≤ ((4^(mid x hp+outer x hp) : ℕ) : ℤ) ∧
        ∀ blockL blockR : WalshBandBlock (mid x hp) (outer x hp),
          siteMask blockL.val = mL → siteMask blockR.val = mR →
          ret = l2wbvLeafF x hp plan band (decide (w = 1)) run i j
            (l2wbvLetN c (if w = 1 then blockR else blockL))
            (l2wbvLetO c (if w = 1 then blockL else blockR))

/-- (F4) The step `c ↦ c+1`, in place: `[M, k, g1, g2, pr, st] ↦ ·`. -/
structure L2WBVFillStep (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
      (plan : Plan x hp) (mem : ℕ → ℤ) (live : Set ℤ)
      (g1 g2 top pr fp st : ℕ) (side : Bool) (i j mL mR c : ℕ),
    L2WGamma1At x hp mem live g1 top → L2WGammaAt x hp mem live g2 top →
    L2WBVFillPrepAt x hp plan side i j mL mR mem live pr fp →
    L2WBVFillStateAt x hp side mL mR c mem live st →
    c+1 < 12^(mid x hp+outer x hp) →
    top ≤ st → fp ≤ st →
    top ≤ lim.space → fp ≤ lim.space → st+l2wbvStateSize x hp ≤ lim.space →
    d+depth ≤ lim.depth → (lim.space : ℤ) ≤ lim.word →
    (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d
      [(mid x hp : ℤ),(outer x hp : ℤ),(g1 : ℤ),(g2 : ℤ),(pr : ℤ),(st : ℤ)]
      mem live (C*(mid x hp+outer x hp+1)*(l2wbvCarry c+1))
      fun _ μ' live' => live' = live ∧
        (∀ z, (z < st ∨ st+l2wbvStateSize x hp ≤ z) → μ' z = mem z) ∧
        L2WBVFillStateAt x hp side mL mR (c+1) μ' live' st

set_option linter.unusedVariables false in
def frontierL2WBV_fillPrep.stmt (ps : PlanStage) (_ : Nonempty (L2WBVFillPrep ps)) :
    Prop := True

set_option linter.unusedVariables false in
def frontierL2WBV_fillLeaf.stmt (ps : PlanStage) (_ : Nonempty (L2WBVFillLeaf ps)) :
    Prop := True

set_option linter.unusedVariables false in
def frontierL2WBV_fillStep.stmt (ps : PlanStage) (_ : Nonempty (L2WBVFillStep ps)) :
    Prop := True

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # F1 of the raw fill: the leaf formula and raw indices -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2wbvDig_sum (c : ℕ) : ∀ n, ∑ i ∈ Finset.range n, l2wbvDig c i*12^i = c%12^n
  | 0 => by simp [Nat.mod_one]
  | n+1 => by
    rw [Finset.sum_range_succ,l2wbvDig_sum c n,Nat.mod_pow_succ,l2wbvDig]
    ring

/-- (F1, math) Indices of raw words. -/
theorem l2wbvRawIdx_rawOf_done {M k c : ℕ} (hc : c < 12^(M+k)) :
    l2wbvRawIdx (l2wbvRawOf (M := M) (k := k) c) = c := by
  unfold l2wbvRawIdx l2wbvRawOf
  simp only [Equiv.apply_symm_apply]
  have h : ∀ i : Fin (M+k), (3*(l2wbvDig c i.val/3)+l2wbvDig c i.val%3)*12^i.val =
      l2wbvDig c i.val*12^i.val := fun i => by
    congr 1; omega
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => l2wbvDig c i*12^i),l2wbvDig_sum,Nat.mod_eq_of_lt hc]

theorem l2wbvRawOf_bijective (M k : ℕ) :
    Function.Bijective (fun c : Fin (12^(M+k)) => l2wbvRawOf (M := M) (k := k) c.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b h => Fin.ext ?_,?_⟩
  · have := congrArg l2wbvRawIdx h
    simp only at this
    rwa [l2wbvRawIdx_rawOf_done a.isLt,l2wbvRawIdx_rawOf_done b.isLt] at this
  · simp [AlignedRawHalf,Fintype.card_sum]
    rw [← mul_pow]; norm_num

/-- (F1, math) Every raw word has an index below `12^W`. -/
theorem l2wbvRawOf_rawIdx_done {M k : ℕ} (a : AlignedRawHalf M k) :
    l2wbvRawIdx a < 12^(M+k) ∧ l2wbvRawOf (l2wbvRawIdx a) = a := by
  obtain ⟨c,rfl⟩ := (l2wbvRawOf_bijective M k).2 a
  simp only
  rw [l2wbvRawIdx_rawOf_done c.isLt]
  exact ⟨c.isLt,rfl⟩

/-- (F1, math) The raw half of a side is the leaf formula of its letters. -/
theorem l2wbvFillRaw_eq_leafF_done (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)
    (band : WalshBandTransform ℤ (mid x hp) (outer x hp)) (side : Bool) (run : ℕ)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length)
    (blockL blockR : WalshBandBlock (mid x hp) (outer x hp)) (c : ℕ) :
    l2wbvFillRaw x hp plan band side run i j blockL blockR (l2wbvRawOf c) =
      l2wbvLeafF x hp plan band side run i j (l2wbvLetN c (if side then blockR else blockL))
        (l2wbvLetO c (if side then blockL else blockR)) := by
  have hi : plan.shiftsL.getD i 0 = plan.shiftsL.get i := by
    rw [List.getD_eq_getElem _ _ i.isLt]; rfl
  have hj : plan.shiftsR.getD j 0 = plan.shiftsR.get j := by
    rw [List.getD_eq_getElem _ _ j.isLt]; rfl
  cases side
  · simp only [l2wbvFillRaw,l2wbvLeafF,walshRegionalSourceGatedOperands,walshRegionalCrop,
      walshGlobalOperand,walshGlobalRun,walshGlobalRead,walshRegionalSourceGatedBand,
      walshMaskBandByBlock,walshTranslatedBand,l2wbvGate,Bool.false_eq_true,ite_false,
      l2wbvLetN,l2wbvLetO,hi,hj]
    split_ifs <;> simp_all
  · simp only [l2wbvFillRaw,l2wbvLeafF,walshRegionalSourceGatedOperands,walshRegionalCrop,
      walshGlobalOperand,walshGlobalRun,walshGlobalRead,walshRegionalSourceGatedBand,
      walshMaskBandByBlock,walshTranslatedBand,l2wbvGate,ite_true,
      l2wbvLetN,l2wbvLetO,hi,hj,Prod.swap]
    split_ifs <;> simp_all

/-! ## The carry potential -/

/-- The number of digits `11` among the low `W` digits of `c`. -/
def l2wbvPhi : ℕ → ℕ → ℕ
  | 0, _ => 0
  | W+1, c => (if c%12 = 11 then 1 else 0)+l2wbvPhi W (c/12)

theorem l2wbvCarry_eq (c : ℕ) : l2wbvCarry c = if c%12 = 11 then l2wbvCarry (c/12)+1 else 0 := by
  rw [l2wbvCarry]; split_ifs <;> rfl

theorem l2wbvPhi_carry : ∀ (W c : ℕ), c+1 < 12^W → l2wbvPhi W (c+1)+l2wbvCarry c ≤ l2wbvPhi W c+1
  | 0, c, h => by simp at h
  | W+1, c, h => by
    rw [l2wbvCarry_eq]
    simp only [l2wbvPhi]
    by_cases hc : c%12 = 11
    · have h1 : (c+1)%12 = 0 := by omega
      have h2 : (c+1)/12 = c/12+1 := by omega
      have h3 : c/12+1 < 12^W := by rw [pow_succ] at h; omega
      have := l2wbvPhi_carry W (c/12) h3
      rw [h1,h2]; simp only [hc,ite_true]; simp; omega
    · have h2 : (c+1)/12 = c/12 := by omega
      rw [h2]; simp only [hc,ite_false]; split_ifs <;> omega

/-- The total carries of `c ↦ c+1` over `c < m ≤ 12^W−1`. -/
theorem l2wbvCarry_sum (W : ℕ) : ∀ m, m+1 ≤ 12^W →
    (∑ c ∈ Finset.range m, (l2wbvCarry c+1))+l2wbvPhi W m ≤ 2*m+l2wbvPhi W 0
  | 0, _ => by simp
  | m+1, h => by
    rw [Finset.sum_range_succ]
    have := l2wbvCarry_sum W m (by omega)
    have := l2wbvPhi_carry W m (by omega)
    omega

theorem l2wbvPhi_zero : ∀ W, l2wbvPhi W 0 = 0
  | 0 => rfl
  | W+1 => by simp [l2wbvPhi,l2wbvPhi_zero W]

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # F5 of the raw fill: the leaf/store/step loop -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2wbvCarry_le (c : ℕ) : l2wbvCarry c ≤ c := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    rw [l2wbvCarry_eq]
    split_ifs with h
    · have := ih (c/12) (by omega); omega
    · omega

theorem l2wbvCarry_total (W : ℕ) :
    ∑ c ∈ Finset.range (12^W), (l2wbvCarry c+1) ≤ 3*12^W := by
  have hN : 1 ≤ 12^W := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨m,hm⟩ : ∃ m, 12^W = m+1 := ⟨12^W-1,by omega⟩
  rw [hm,Finset.sum_range_succ]
  have h1 := l2wbvCarry_sum W m (by omega)
  have h2 := l2wbvCarry_le m
  rw [l2wbvPhi_zero] at h1
  omega

theorem l2wbvPrep_mono {x : OracleInst} {hp : 0 < x.p} {plan : Plan x hp} {side : Bool}
    {i j mL mR : ℕ} {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {pr f : ℕ}
    (h : L2WBVFillPrepAt x hp plan side i j mL mR mem live pr f) (hK : ∀ z < f, mem' z = mem z)
    (hL : live ⊆ live') : L2WBVFillPrepAt x hp plan side i j mL mR mem' live' pr f := by
  obtain ⟨p2,pn,po,sv,rg,nR,hS,hSp,o1,o2,o3,o4,o5,o6,s1,s2,s3,s4,s5,h2,hpn,hpo,hex,hsv,hreg,hrow⟩ := h
  have sp {b n : ℤ} (h : oracleLightDenseSpan live b n) : oracleLightDenseSpan live' b n :=
    fun i h1 h2 => hL (h i h1 h2)
  have hrw : ∀ z < f, mem' z = mem z := hK
  refine ⟨p2,pn,po,sv,rg,nR,?_,sp hSp,o1,o2,o3,o4,o5,o6,sp s1,sp s2,sp s3,sp s4,sp s5,?_,?_,?_,?_,?_,
    hreg,?_⟩
  · intro t ht
    have := hS t ht
    simp only [List.length_cons,List.length_nil] at ht
    rw [hrw _ (by omega)]; exact this
  · intro t ht; rw [hrw _ (by omega)]; exact h2 t ht
  · intro p hp'; rw [hrw _ (by omega)]; exact hpn p hp'
  · intro p hp'; rw [hrw _ (by omega)]; exact hpo p hp'
  · intro bL bR h1 h2 p
    obtain ⟨e1,e2⟩ := hex bL bR h1 h2 p
    have := p.isLt
    exact ⟨by rw [hrw _ (by omega)]; exact e1,by rw [hrw _ (by omega)]; exact e2⟩
  · intro q
    obtain ⟨e1,e2⟩ := hsv q
    have := q.isLt
    exact ⟨by rw [hrw _ (by omega)]; exact e1,by rw [hrw _ (by omega)]; exact e2⟩
  · intro r hr
    obtain ⟨e1,e2,e3⟩ := hrow r hr
    have hr' : (r+1)*(mid x hp+outer x hp+2) ≤ nR*(mid x hp+outer x hp+2) :=
      Nat.mul_le_mul_right _ (by omega)
    have hr'' : r*(mid x hp+outer x hp+2)+(mid x hp+outer x hp+2) ≤ nR*(mid x hp+outer x hp+2) := by
      rw [add_mul,one_mul] at hr'; exact hr'
    refine ⟨fun t => ?_,?_,?_⟩
    · have := t.isLt; rw [hrw _ (by omega)]; exact e1 t
    · rw [hrw _ (by omega)]; exact e2
    · rw [hrw _ (by omega)]; exact e3

theorem l2wbvState_mono {x : OracleInst} {hp : 0 < x.p} {side : Bool} {mL mR c : ℕ}
    {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {st : ℕ}
    (h : L2WBVFillStateAt x hp side mL mR c mem live st)
    (hK : ∀ z, st ≤ z → z < st+l2wbvStateSize x hp → mem' z = mem z)
    (hL : live ⊆ live') : L2WBVFillStateAt x hp side mL mR c mem' live' st := by
  obtain ⟨hsp,hd,hn,ho,hb,hex⟩ := h
  unfold l2wbvStateSize at hK
  refine ⟨fun i h1 h2 => hL (hsp i h1 h2),fun p hp' => ?_,fun t ht => ?_,fun t ht => ?_,
    fun q hq => ?_,fun bL bR h1 h2 => ?_⟩
  · rw [hK _ (by omega) (by omega)]; exact hd p hp'
  · rw [hK _ (by omega) (by omega)]; exact hn t ht
  · rw [hK _ (by omega) (by omega)]; exact ho t ht
  · rw [hK _ (by omega) (by omega)]; exact hb q hq
  · obtain ⟨e1,e2,e3⟩ := hex bL bR h1 h2
    refine ⟨fun t => ?_,fun q => ?_,fun q => ?_⟩
    · have := t.isLt
      exact ⟨by rw [hK _ (by omega) (by omega)]; exact (e1 t).1,
        by rw [hK _ (by omega) (by omega)]; exact (e1 t).2⟩
    · have := q.isLt
      exact ⟨by rw [hK _ (by omega) (by omega)]; exact (e2 q).1,
        by rw [hK _ (by omega) (by omega)]; exact (e2 q).2⟩
    · have := q.isLt
      rw [hK _ (by omega) (by omega)]; exact e3 q

/-! ## The loop -/

/-- The loop, frame `[lay, M, k, g1, g2, sc, B, bt, gt, w, run, i, j, pr, st, tb, N]`. -/
def l2wbvFillLoopBody (pL pS : ℕ) : Stmt :=
  .set 17 (k 0) ;;
  .while (.lt (v 17) (v 16))
    (.call pL [v 0,v 1,v 2,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14] 18 ;;
     .store (v 15 +' k 1 +' v 17) (v 18) ;;
     .ite (.lt (v 17 +' k 1) (v 16)) (.call pS [v 1,v 2,v 3,v 4,v 13,v 14] 19) .skip ;;
     .set 17 (v 17 +' k 1)) ;;
  .set 0 (k 0)

def l2wbvFillLoopTime (U V N : ℕ) : ℕ := N*(U+3*V+100)+20

/-- The locals of the loop. -/
def l2wbvLoopLst (lay M k g1 g2 sc B bt gt : ℕ) (w : ℤ) (run i j pr st tb N c : ℕ) (a b : ℤ) :
    List ℤ :=
  [(lay : ℤ),(M : ℤ),(k : ℤ),(g1 : ℤ),(g2 : ℤ),(sc : ℤ),(B : ℤ),(bt : ℤ),(gt : ℤ),w,(run : ℤ),
    (i : ℤ),(j : ℤ),(pr : ℤ),(st : ℤ),(tb : ℤ),(N : ℤ),(c : ℤ),a,b]

/-- The loop invariant on memory after `c` rounds. -/
def L2WBVLoopGood (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)
    (band : WalshBandTransform ℤ (mid x hp) (outer x hp)) (w : ℤ) (run i j mL mR st tb N : ℕ)
    (mem0 : ℕ → ℤ) (live0 : Set ℤ) (c : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
  live0 ⊆ r ∧
  (∀ z, (z < st ∨ (st+l2wbvStateSize x hp ≤ z ∧ z ≤ tb) ∨ tb+1+N ≤ z) → μ z = mem0 z) ∧
  (c < N → L2WBVFillStateAt x hp (decide (w = 1)) mL mR c μ r st) ∧
  ∀ c' < c, ((tb+1+c' : ℕ) : ℤ) ∈ r ∧
    |μ (tb+1+c')| ≤ ((4^(mid x hp+outer x hp) : ℕ) : ℤ) ∧
    ∀ blockL blockR : WalshBandBlock (mid x hp) (outer x hp),
      siteMask blockL.val = mL → siteMask blockR.val = mR →
      μ (tb+1+c') = l2wbvLeafF x hp plan band (decide (w = 1)) run i j
        (l2wbvLetN c' (if w = 1 then blockR else blockL))
        (l2wbvLetO c' (if w = 1 then blockL else blockR))

theorem l2wbvFillLoop_imeets {ps : PlanStage} (L : L2WBVFillLeaf ps) (S : L2WBVFillStep ps)
    {lim : Limits} {P : Program} {d pB pL pS : ℕ}
    (hB : P[pB]? = some (l2wbvFillLoopBody (pL+L.entry) (pS+S.entry)))
    (hIL : Installed P pL (L.lib pL)) (hIS : Installed P pS (S.lib pS))
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost}
    {mem : ℕ → ℤ} {live : Set ℤ} {band : WalshBandTransform ℤ (mid x hp) (outer x hp)}
    {g1 g2 sc top bt fb gt fg pr fp st tb N : ℕ} {w : ℤ} {run i j mL mR : ℕ}
    (hLaid : L2LaidAt ps lim x hp source plan gh mem live gh.lay) (hlay : gh.lay+11 ≤ st)
    (hSC : L2WSortedAt x hp mem live sc top) (hG1 : L2WGamma1At x hp mem live g1 top)
    (hG2 : L2WGammaAt x hp mem live g2 top)
    (hBT : L2WBVBandTabAt x hp band mem live bt fb)
    (hGT : L2WBVGateTabAt x hp plan (decide (w = 1)) (if w = 1 then j else i) mem live gt fg)
    (hPr : L2WBVFillPrepAt x hp plan (decide (w = 1)) i j mL mR mem live pr fp)
    (hSt : L2WBVFillStateAt x hp (decide (w = 1)) mL mR 0 mem live st)
    (hi : i < plan.shiftsL.length) (hj : j < plan.shiftsR.length)
    (htop : top ≤ st) (hfb : fb ≤ st) (hfg : fg ≤ st) (hfp : fp ≤ st)
    (hst : st+l2wbvStateSize x hp ≤ tb) (htb : tb+1+N ≤ lim.space)
    (hN : N = 12^(mid x hp+outer x hp))
    (hdL : d+1+L.depth ≤ lim.depth) (hdS : d+1+S.depth ≤ lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hWL : (L.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word)
    (hWS : (S.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word) :
    IMeets lim P pB d
      [(gh.lay : ℤ),(mid x hp : ℤ),(outer x hp : ℤ),(g1 : ℤ),(g2 : ℤ),(sc : ℤ),(pcB x hp : ℤ),
        (bt : ℤ),(gt : ℤ),w,(run : ℤ),(i : ℤ),(j : ℤ),(pr : ℤ),(st : ℤ),(tb : ℤ),(N : ℤ)]
      mem live (l2wbvFillLoopTime (L.C*(mid x hp+outer x hp+1)) (S.C*(mid x hp+outer x hp+1)) N)
      fun _ μ' live' => live ⊆ live' ∧
        (∀ z, (z < st ∨ (st+l2wbvStateSize x hp ≤ z ∧ z ≤ tb) ∨ tb+1+N ≤ z) → μ' z = mem z) ∧
        ∀ c < N, ((tb+1+c : ℕ) : ℤ) ∈ live' ∧
          |μ' (tb+1+c)| ≤ ((4^(mid x hp+outer x hp) : ℕ) : ℤ) ∧
          ∀ blockL blockR : WalshBandBlock (mid x hp) (outer x hp),
            siteMask blockL.val = mL → siteMask blockR.val = mR →
            μ' (tb+1+c) = l2wbvLeafF x hp plan band (decide (w = 1)) run i j
              (l2wbvLetN c (if w = 1 then blockR else blockL))
              (l2wbvLetO c (if w = 1 then blockL else blockR)) := by
  have hd : d < lim.depth := by omega
  have hsp0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) hsw
  have hsz : st+l2wbvStateSize x hp ≤ lim.space := by omega
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_pow _ _ (by norm_num)
  have hCt := l2wbvCarry_total (mid x hp+outer x hp)
  rw [← hN] at hCt
  refine IMeets.of_body hB ?_
  unfold l2wbvFillLoopBody
  have h0 : frame (setLocal [(gh.lay : ℤ),(mid x hp : ℤ),(outer x hp : ℤ),(g1 : ℤ),(g2 : ℤ),(sc : ℤ),
      (pcB x hp : ℤ),(bt : ℤ),(gt : ℤ),w,(run : ℤ),(i : ℤ),(j : ℤ),(pr : ℤ),(st : ℤ),(tb : ℤ),(N : ℤ)]
      17 0) = frame (l2wbvLoopLst gh.lay (mid x hp) (outer x hp) g1 g2 sc (pcB x hp) bt gt w run i j pr
        st tb N 0 0 0) := by
    rw [show l2wbvLoopLst gh.lay (mid x hp) (outer x hp) g1 g2 sc (pcB x hp) bt gt w run i j pr st tb N
      0 0 0 = setLocal [(gh.lay : ℤ),(mid x hp : ℤ),(outer x hp : ℤ),(g1 : ℤ),(g2 : ℤ),(sc : ℤ),
      (pcB x hp : ℤ),(bt : ℤ),(gt : ℤ),w,(run : ℤ),(i : ℤ),(j : ℤ),(pr : ℤ),(st : ℤ),(tb : ℤ),(N : ℤ)]
      17 0 ++ List.replicate 2 0 by simp [setLocal,l2wbvLoopLst],frame_append_zeros]
  let Lst : ℕ → ℤ → ℤ → List ℤ := fun c a b =>
    l2wbvLoopLst gh.lay (mid x hp) (outer x hp) g1 g2 sc (pcB x hp) bt gt w run i j pr st tb N c a b
  let I : ℕ → State → Set ℤ → Prop := fun c σ r => ∃ a b : ℤ, ∃ μ : ℕ → ℤ,
    σ = ⟨frame (Lst c a b),μ⟩ ∧ L2WBVLoopGood x hp plan band w run i j mL mR st tb N mem live c μ r
  let U := L.C*(mid x hp+outer x hp+1)
  let V := S.C*(mid x hp+outer x hp+1)
  let bT : ℕ → ℕ := fun c => U+V*(l2wbvCarry c+1)+80
  have hsum : ∑ c ∈ Finset.range N, ((Cond.lt (v 17) (v 16)).cost+1+bT c) ≤ N*(U+84)+3*(V*N) := by
    have e : ∀ c ∈ Finset.range N, (Cond.lt (v 17) (v 16)).cost+1+bT c = (U+84)+V*(l2wbvCarry c+1) := by
      intro c _; simp only [bT,Cond.cost,Expr.cost]; ring
    rw [Finset.sum_congr rfl e,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,
      ← Finset.mul_sum]
    have := Nat.mul_le_mul_left V hCt
    have e2 : V*(3*N) = 3*(V*N) := by ring
    omega
  have hTT : l2wbvFillLoopTime U V N = N*(U+84)+3*(V*N)+(16*N+20) := by
    unfold l2wbvFillLoopTime; ring
  refine IEnds.setToThen 0 ⟨by simp [Expr.Safe]; omega,by simp [Expr.val]⟩ trivial
    (by simp [Expr.cost]; unfold l2wbvFillLoopTime; omega) ?_
  rw [h0]
  refine IEnds.seq _ (IEnds.whileVar (Q := I N) I N bT ⟨0,0,mem,rfl,?_⟩ ?_ ?_) ?_
    (by simp only [Expr.cost,Cond.cost] at hsum ⊢; show _ ≤ l2wbvFillLoopTime U V N-_; omega)
  · exact ⟨subset_refl _,fun z _ => rfl,fun _ => hSt,fun c' h => absurd h (Nat.not_lt_zero _)⟩
  rotate_left
  · rintro σ r ⟨a,b,μ,rfl,hg⟩
    refine ⟨⟨trivial,trivial⟩,?_,by simp [OracleNativeConditionReads,OracleNativeExpressionReads],
      ⟨a,b,μ,rfl,hg⟩⟩
    simp [Cond.Holds,Expr.val,frame,Lst,l2wbvLoopLst]
  · rintro σ r ⟨a,b,μ,rfl,hg⟩
    refine IEnds.set (by simp [Expr.Safe]; omega) trivial
      (by simp only [Expr.cost,Cond.cost] at hsum ⊢; show _ ≤ l2wbvFillLoopTime U V N-_-_; omega) ?_
    exact ⟨hg.1,hg.2.1,hg.2.2.2⟩
  rintro c σ r hc ⟨a,b,μ,rfl,hlive,hfr,hstC,hsto⟩
  refine ⟨⟨trivial,trivial⟩,by simp [Cond.Holds,Expr.val,frame,Lst,l2wbvLoopLst]; exact_mod_cast hc,
    by simp [OracleNativeConditionReads,OracleNativeExpressionReads],?_⟩
  have hK0 : ∀ z < st, μ z = mem z := fun z hz => hfr z (Or.inl hz)
  have hLaid1 := frontierL2Bd_laidTransport hLaid (fun z hz => hK0 z (by omega)) hlive
  have hSC1 := l2wbvSorted_mono hSC (fun z hz => hK0 z (by omega)) hlive
  have hBT1 := l2wbvBandTab_mono hBT (fun z hz => hK0 z (by omega)) hlive
  have hGT1 := l2wbvGateTab_mono hGT (fun z hz => hK0 z (by omega)) hlive
  have hPr1 := l2wbvPrep_mono hPr (fun z hz => hK0 z (by omega)) hlive
  have hSt1 := hstC hc
  have hLf := L.spec pL P hIL lim (d+1) x hp source plan gh μ r band sc top bt fb gt fg pr fp st w run
    i j mL mR c hLaid1 hSC1 hBT1 hGT1 hPr1 hSt1 hi hj (by omega) (by omega) (by omega) (by omega) hsz
    (by omega) hsw hWL
  refine IEnds.callToThen hLf ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bT,U,V]; omega) ?_
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
  · simp [Expr.val,frame,Lst,l2wbvLoopLst]
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [OracleNativeExpressionReads]
  rintro ret μ1 r1 ⟨hμ,hr,hbd,hval⟩
  subst hμ hr
  rw [show setLocal (Lst c a b) 18 ret = Lst c ret b by simp [setLocal,Lst,l2wbvLoopLst]]
  refine IEnds.storeToThen (tb+1+c) ret ⟨⟨by lp_side [Lst,l2wbvLoopLst],
      by simp [Expr.val,Op.eval,frame,Lst,l2wbvLoopLst]⟩,
      ⟨trivial,by simp [Expr.val,frame,Lst,l2wbvLoopLst]⟩,by omega⟩
    (by simp [OracleNativeExpressionReads]) (by simp [OracleNativeExpressionReads])
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bT,U,V]; omega) ?_
  have hK2 : ∀ z, z ≠ tb+1+c → Function.update μ1 (tb+1+c) ret z = μ1 z :=
    fun z hz => Function.update_of_ne hz _ _
  have hlive2 : live ⊆ insert ((tb+1+c : ℕ) : ℤ) r1 := hlive.trans (Set.subset_insert _ _)
  have hfr2 : ∀ z, (z < st ∨ (st+l2wbvStateSize x hp ≤ z ∧ z ≤ tb) ∨ tb+1+N ≤ z) →
      Function.update μ1 (tb+1+c) ret z = mem z := fun z hz => by
    rw [hK2 z (by rcases hz with h|⟨h1,h2⟩|h <;> omega)]; exact hfr z hz
  have hsto2 : ∀ c' < c+1, ((tb+1+c' : ℕ) : ℤ) ∈ insert ((tb+1+c : ℕ) : ℤ) r1 ∧
      |Function.update μ1 (tb+1+c) ret (tb+1+c')| ≤ ((4^(mid x hp+outer x hp) : ℕ) : ℤ) ∧
      ∀ blockL blockR : WalshBandBlock (mid x hp) (outer x hp),
        siteMask blockL.val = mL → siteMask blockR.val = mR →
        Function.update μ1 (tb+1+c) ret (tb+1+c') = l2wbvLeafF x hp plan band (decide (w = 1)) run i j
          (l2wbvLetN c' (if w = 1 then blockR else blockL))
          (l2wbvLetO c' (if w = 1 then blockL else blockR)) := by
    intro c' hc'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc' with h|rfl
    · obtain ⟨m1,m2,m3⟩ := hsto c' h
      refine ⟨Set.mem_insert_of_mem _ m1,?_,fun bL bR h1 h2 => ?_⟩
      · rw [hK2 _ (by omega)]; exact m2
      · rw [hK2 _ (by omega)]; exact m3 bL bR h1 h2
    · refine ⟨Set.mem_insert _ _,?_,fun bL bR h1 h2 => ?_⟩
      · rw [Function.update_self]; exact hbd
      · rw [Function.update_self]; exact hval bL bR h1 h2
  refine IEnds.seq ((Cond.lt (v 17 +' k 1) (v 16)).cost+1+
      (([v 1,v 2,v 3,v 4,v 13,v 14].map Expr.cost).sum+2+V*(l2wbvCarry c+1)))
    (Q₁ := fun σ r' => ∃ b' : ℤ, ∃ μ' : ℕ → ℤ, σ = ⟨frame (Lst c ret b'),μ'⟩ ∧
      L2WBVLoopGood x hp plan band w run i j mL mR st tb N mem live (c+1) μ' r')
    (IEnds.ite (by lp_side [Lst,l2wbvLoopLst])
      (by simp [OracleNativeConditionReads,OracleNativeExpressionReads]) ?_ ?_ (by omega)) ?_
    (by simp only [Expr.cost,Cond.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bT,U,V]; omega)
  · intro hlt
    have hlt' : c+1 < N := by
      simp [Cond.Holds,Expr.val,Op.eval,frame,Lst,l2wbvLoopLst] at hlt; exact_mod_cast hlt
    have hK3 : ∀ z < st, Function.update μ1 (tb+1+c) ret z = mem z := fun z hz => hfr2 z (Or.inl hz)
    have hSt2 := l2wbvState_mono (mem' := Function.update μ1 (tb+1+c) ret) hSt1
      (fun z _ h2 => hK2 z (by omega)) (Set.subset_insert ((tb+1+c : ℕ) : ℤ) r1)
    have hG1' := l2wbvG1_mono hG1 (fun z hz => hK3 z (by omega)) hlive2
    have hG2' := l2wbvG2_mono hG2 (fun z hz => hK3 z (by omega)) hlive2
    have hPr2 := l2wbvPrep_mono hPr (fun z hz => hK3 z (by omega)) hlive2
    have hSp := S.spec pS P hIS lim (d+1) x hp plan (Function.update μ1 (tb+1+c) ret)
      (insert ((tb+1+c : ℕ) : ℤ) r1) g1 g2 top pr fp st (decide (w = 1)) i j mL mR c hG1' hG2' hPr2 hSt2
      (by rw [← hN]; exact hlt') (by omega) (by omega) (by omega) (by omega) hsz (by omega) hsw hWS
    refine IEnds.callTo hSp ⟨?_,?_⟩ ?_ hd
      (by simp only [Expr.cost,Cond.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,V]; omega) ?_
    · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
    · simp [Expr.val,frame,Lst,l2wbvLoopLst]
    · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
    rintro ret' μ3 r3 ⟨hr3,hK4,hSt3⟩
    subst hr3
    refine ⟨ret',μ3,by simp [setLocal,Lst,l2wbvLoopLst],hlive2,fun z hz => ?_,fun _ => hSt3,
      fun c' hc' => ?_⟩
    · rw [hK4 z (by rcases hz with h|⟨h1,h2⟩|h <;> omega)]; exact hfr2 z hz
    · obtain ⟨m1,m2,m3⟩ := hsto2 c' hc'
      have e : μ3 (tb+1+c') = Function.update μ1 (tb+1+c) ret (tb+1+c') := hK4 _ (Or.inr (by omega))
      exact ⟨m1,by rw [e]; exact m2,fun bL bR h1 h2 => by rw [e]; exact m3 bL bR h1 h2⟩
  · intro hlt
    have hlt' : ¬ c+1 < N := by
      intro h; apply hlt; simp [Cond.Holds,Expr.val,Op.eval,frame,Lst,l2wbvLoopLst]; exact_mod_cast h
    exact IEnds.skip ⟨b,_,rfl,hlive2,hfr2,fun h => absurd h hlt',hsto2⟩
  · rintro σ r' ⟨b',μ',rfl,hg⟩
    refine IEnds.setTo ((c : ℤ)+1) ⟨by lp_side [Lst,l2wbvLoopLst],
        by simp [Expr.val,Op.eval,frame,Lst,l2wbvLoopLst]⟩ (by simp [OracleNativeExpressionReads])
      (by simp only [Expr.cost,Cond.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bT,U,V]; omega) ?_
    refine ⟨ret,b',μ',?_,hg⟩
    simp [setLocal,Lst,l2wbvLoopLst]

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # F5 of the raw fill: the glue `frontierL2WBV_rawFill_of`

Body (frame `[lay, g1, g2, sc, B, bt, gt, w, run, i, j, mL, mR, g]`):
```
v14 := M(lay+1) (hdr) ; v14 := M(v14+3) (2M) ; v15 := div [v14, 2] (M) ;
v16 := div [10107·M+999, 1000] (W) ; v17 := v16−v15 (k) ;
v18 := prep [lay, M, k, w, i, j, mL, mR, g] (pr) ; v19 := M(pr+4)+M(pr+5)·(W+2) (st) ;
v20 := 4W+M ; fill [st, v20, 0] ; v21 := st+v20 (tb) ; v22 := pow12 [W] (N) ;
M(tb) := tb+1+N ; loop [lay, M, k, g1, g2, sc, B, bt, gt, w, run, i, j, pr, st, tb, N] ; return tb
```
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Helpers -/

theorem l2wbvFill_ceil (M : ℕ) :
    ⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊ = (10107*M+999)/1000 := by
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    have h : 10107*M ≤ 1000*((10107*M+999)/1000) := by omega
    have h' : ((10107*M : ℕ) : ℝ) ≤ ((1000*((10107*M+999)/1000) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith
  · rcases Nat.eq_zero_or_pos ((10107*M+999)/1000) with h0|h0
    · rw [h0]; exact Nat.zero_le _
    · have h1 : (10107*M+999)/1000-1 < ⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊ := by
        apply Nat.lt_ceil.mpr
        have h : 1000*((10107*M+999)/1000-1) < 10107*M := by omega
        have h' : ((1000*((10107*M+999)/1000-1) : ℕ) : ℝ) < ((10107*M : ℕ) : ℝ) := by exact_mod_cast h
        push_cast at h'
        linarith
      omega

theorem l2wbvFill_W (x : OracleInst) (hp : 0 < x.p) :
    (10107*mid x hp+999)/1000 = mid x hp+outer x hp := by
  have h := rawPoly_ceil_ge (mid x hp)
  have e := l2wbvFill_ceil (mid x hp)
  simp only [outer]
  rw [e] at h ⊢
  omega

theorem l2wbvFill_hdr {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem : ℕ → ℤ} {live : Set ℤ}
    (h : L2LaidAt ps lim x hp source plan gh mem live gh.lay) :
    ∃ hdr : ℕ, mem (gh.lay+1) = (hdr : ℤ) ∧ ((gh.lay+1 : ℕ) : ℤ) ∈ live ∧
      mem (hdr+3) = ((2*mid x hp : ℕ) : ℤ) ∧ ((hdr+3 : ℕ) : ℤ) ∈ live ∧ hdr+7 ≤ gh.lay+1 := by
  obtain ⟨-,-,-,-,hLayL,hdr,ragged,lengths,h1,-,-,-,-,-,-,-,-,hL⟩ := h
  dsimp only [L2BLayout] at hL
  obtain ⟨-,-,-,-,-,a6,a7,-,-,-,a11,-⟩ := hL
  refine ⟨hdr,h1,?_,?_,?_,a11⟩
  · have := hLayL 1 (by norm_num) (by norm_num); push_cast; exact this
  · have := a6 3 (by simp [oracleLightLowWorkspaceHeader])
    simpa [oracleLightLowWorkspaceHeader,lowRunSite_card,two_mul] using this
  · have := a7 3 (by norm_num) (by norm_num); push_cast; exact this

/-! ## Powers of twelve -/

/-- `[e] ↦ 12^e`. -/
def l2wbvPow12Body : Stmt :=
  .set 1 (k 1) ;; .set 2 (k 0) ;;
  .while (.lt (v 2) (v 0)) (.set 1 (v 1 *' k 12) ;; .set 2 (v 2 +' k 1)) ;;
  .set 0 (v 1)

theorem l2wbv_pow12_imeets {lim : Limits} {P : Program} {d p : ℕ} (hP : P[p]? = some l2wbvPow12Body)
    {μ : ℕ → ℤ} {r : Set ℤ} {e : ℕ} (hw : ((12^e : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(e : ℤ)] μ r (20*e+20) fun ret μ' r' =>
      ret = ((12^e : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r := by
  have he : e < 12^e := Nat.lt_pow_self (by norm_num)
  have h1 : 1 ≤ 12^e := Nat.one_le_pow _ _ (by norm_num)
  have hW : ∀ z : ℕ, z ≤ 12^e → |(z : ℤ)| ≤ lim.word := fun z hz => by
    rw [abs_of_nonneg (by positivity)]; exact le_trans (by exact_mod_cast hz) hw
  refine IMeets.of_body hP ?_
  unfold l2wbvPow12Body
  refine IEnds.setToThen 1 ⟨by simpa [Expr.Safe] using hW 1 h1,by simp [Expr.val]⟩ trivial
    (by simp [Expr.cost]) ?_
  refine IEnds.setToThen 0 ⟨by simpa [Expr.Safe] using hW 0 (Nat.zero_le _),by simp [Expr.val]⟩ trivial
    (by simp [Expr.cost]) ?_
  let I : ℕ → State → Set ℤ → Prop := fun t σ r' =>
    σ = ⟨frame [(e : ℤ),((12^t : ℕ) : ℤ),(t : ℤ)],μ⟩ ∧ r' = r
  refine IEnds.seq _ (IEnds.while (Q := I e) I e 8 ⟨by simp [setLocal],rfl⟩ ?_ ?_) ?_
    (by simp [Expr.cost,Cond.cost]; ring_nf; omega)
  · rintro t σ r' ht ⟨rfl,rfl⟩
    have ht12 : 12^(t+1) ≤ 12^e := Nat.pow_le_pow_right (by norm_num) ht
    have hz : (12 : ℤ)^t*12 = ((12^(t+1) : ℕ) : ℤ) := by push_cast; ring
    refine ⟨⟨trivial,trivial⟩,by simp [Cond.Holds,Expr.val,frame]; exact_mod_cast ht,
      by simp [OracleNativeConditionReads,OracleNativeExpressionReads],?_⟩
    refine IEnds.setToThen ((12^(t+1) : ℕ) : ℤ) ⟨⟨trivial,by simpa [Expr.Safe] using hW 12 (by
        have : 12 ≤ 12^(t+1) := by
          calc 12 = 12^1 := by norm_num
            _ ≤ 12^(t+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega),by simp [Expr.val,Op.eval,frame]; rw [hz]; exact le_trans (le_abs_self _) (hW _ ht12)⟩,
        by simp [Expr.val,Op.eval,frame]; ring⟩ (by simp [OracleNativeExpressionReads])
      (by simp [Expr.cost]) ?_
    refine IEnds.setTo ((t : ℤ)+1) ⟨⟨trivial,by simpa [Expr.Safe] using hW 1 h1,by
        simp [Expr.val,Op.eval,frame,setLocal]; have := hW (t+1) (by omega); push_cast at this; exact this⟩,
        by simp [Expr.val,Op.eval,frame,setLocal]⟩ (by simp [OracleNativeExpressionReads])
      (by simp [Expr.cost]) ⟨?_,rfl⟩
    simp [setLocal]
  · rintro σ r' ⟨rfl,rfl⟩
    exact ⟨⟨trivial,trivial⟩,by simp [Cond.Holds,Expr.val,frame],
      by simp [OracleNativeConditionReads,OracleNativeExpressionReads],rfl,rfl⟩
  · rintro σ r' ⟨rfl,rfl⟩
    exact IEnds.set trivial trivial (by simp [Expr.cost]; omega) ⟨by simp [Expr.val,frame],rfl,rfl⟩

/-! ## The zero state -/

theorem l2wbvState_zero {x : OracleInst} {hp : 0 < x.p} {side : Bool} {mL mR : ℕ}
    {mem : ℕ → ℤ} {live : Set ℤ} {st : ℕ}
    (hz : ∀ i < l2wbvStateSize x hp, mem (st+i) = 0)
    (hs : oracleLightDenseSpan live st (l2wbvStateSize x hp)) :
    L2WBVFillStateAt x hp side mL mR 0 mem live st := by
  unfold l2wbvStateSize at hz
  have hN : ∀ b : WalshBandBlock (mid x hp) (outer x hp), l2wbvLetN 0 b = fun _ => 0 := fun b => by
    funext t; simp [l2wbvLetN,l2wbvRawOf,l2wbvDig]
  have hO : ∀ b : WalshBandBlock (mid x hp) (outer x hp), l2wbvLetO 0 b = fun _ => 0 := fun b => by
    funext t; simp [l2wbvLetO,l2wbvRawOf,l2wbvDig]
  have hA : ∀ {d l : ℕ} (map : Matrix (Fin d) (Fin (mid x hp+outer x hp)) (ZMod 2)) (letter : Fin l)
      [NeZero l], letter ≠ 0 → ∀ q, walshRawAddress map (fun _ => (0 : Fin l)) letter q = false := by
    intro d l map letter _ hl q
    have h0 : (fun i : Fin (mid x hp+outer x hp) => walshBitEquiv (decide ((0 : Fin l) = letter))) = 0 := by
      funext i; simp [walshBitEquiv,Ne.symm hl]
    simp only [walshRawAddress,h0,Matrix.mulVec_zero]
    simp [walshVectorEquiv,walshBitEquiv]
  refine ⟨hs,fun p hp' => ?_,fun t ht => ⟨0,by norm_num,?_⟩,fun t ht => ⟨0,by norm_num,?_⟩,
    fun q hq => Or.inl ?_,fun bL bR _ _ => ?_⟩
  · rw [hz _ (by omega)]; simp [l2wbvDig]
  · rw [show st+(mid x hp+outer x hp)+t = st+((mid x hp+outer x hp)+t) by ring,hz _ (by omega)]
  · rw [show st+2*(mid x hp+outer x hp)+t = st+(2*(mid x hp+outer x hp)+t) by ring,hz _ (by omega)]
  · rw [show st+3*(mid x hp+outer x hp)+q = st+(3*(mid x hp+outer x hp)+q) by ring,hz _ (by omega)]
  · simp only [hN,hO]
    refine ⟨fun t => ⟨?_,?_⟩,fun q => ⟨?_,?_⟩,fun q => ?_⟩
    · have := t.isLt
      rw [show st+(mid x hp+outer x hp)+t.val = st+((mid x hp+outer x hp)+t.val) by ring,hz _ (by omega)]; rfl
    · have := t.isLt
      rw [show st+2*(mid x hp+outer x hp)+t.val = st+(2*(mid x hp+outer x hp)+t.val) by ring,
        hz _ (by omega)]; rfl
    · have := q.isLt
      rw [show st+3*(mid x hp+outer x hp)+q.val = st+(3*(mid x hp+outer x hp)+q.val) by ring,
        hz _ (by omega),hA _ (3 : Fin 4) (by decide)]; rfl
    · have := q.isLt
      rw [show st+3*(mid x hp+outer x hp)+mid x hp+q.val = st+(3*(mid x hp+outer x hp)+mid x hp+q.val) by
        ring,hz _ (by omega),hA _ (2 : Fin 3) (by decide)]; rfl
    · have := q.isLt
      rw [show st+3*(mid x hp+outer x hp)+2*mid x hp+q.val =
        st+(3*(mid x hp+outer x hp)+2*mid x hp+q.val) by ring,hz _ (by omega),
        hA _ (1 : Fin 3) (by decide)]; rfl

/-! ## The procedure -/

/-- The fill, frame `[lay, g1, g2, sc, B, bt, gt, w, run, i, j, mL, mR, g]`. -/
def l2wbvFillMainBody (pDiv pFill pPow pLoop pPrep : ℕ) : Stmt :=
  .set 14 (M (v 0 +' k 1)) ;; .set 14 (M (v 14 +' k 3)) ;;
  .call pDiv [v 14, k 2] 15 ;;
  .call pDiv [k 10107 *' v 15 +' k 999, k 1000] 16 ;;
  .set 17 (v 16 -' v 15) ;;
  .call pPrep [v 0, v 15, v 17, v 7, v 9, v 10, v 11, v 12, v 13] 18 ;;
  .set 19 (M (v 18 +' k 4) +' M (v 18 +' k 5) *' (v 16 +' k 2)) ;;
  .set 20 (k 4 *' v 16 +' v 15) ;;
  .call pFill [v 19, v 20, k 0] 21 ;;
  .set 21 (v 19 +' v 20) ;;
  .call pPow [v 16] 22 ;;
  .store (v 21) (v 21 +' k 1 +' v 22) ;;
  .call pLoop [v 0, v 15, v 17, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 18, v 19, v 21,
    v 22] 23 ;;
  .set 0 (v 21)

def l2wbvFillLib {ps : PlanStage} (Pr : L2WBVFillPrep ps) (Lf : L2WBVFillLeaf ps)
    (St : L2WBVFillStep ps) (base : ℕ) : Program :=
  [l2wbvFillMainBody (base+1) (base+2) (base+3) (base+4) (base+5+Pr.entry),l2wbvDivBody,fillBody,
    l2wbvPow12Body,
    l2wbvFillLoopBody (base+5+(Pr.lib (base+5)).length+Lf.entry)
      (base+5+(Pr.lib (base+5)).length+(Lf.lib (base+5+(Pr.lib (base+5)).length)).length+St.entry)] ++
    Pr.lib (base+5) ++ Lf.lib (base+5+(Pr.lib (base+5)).length) ++
    St.lib (base+5+(Pr.lib (base+5)).length+(Lf.lib (base+5+(Pr.lib (base+5)).length)).length)

theorem l2wbvFillLib_installed {ps : PlanStage} (Pr : L2WBVFillPrep ps) (Lf : L2WBVFillLeaf ps)
    (St : L2WBVFillStep ps) {P : Program} {base : ℕ} (h : Installed P base (l2wbvFillLib Pr Lf St base)) :
    P[base+0]? = some (l2wbvFillMainBody (base+1) (base+2) (base+3) (base+4) (base+5+Pr.entry)) ∧
    P[base+1]? = some l2wbvDivBody ∧ P[base+2]? = some fillBody ∧ P[base+3]? = some l2wbvPow12Body ∧
    P[base+4]? = some (l2wbvFillLoopBody (base+5+(Pr.lib (base+5)).length+Lf.entry)
      (base+5+(Pr.lib (base+5)).length+(Lf.lib (base+5+(Pr.lib (base+5)).length)).length+St.entry)) ∧
    Installed P (base+5) (Pr.lib (base+5)) ∧
    Installed P (base+5+(Pr.lib (base+5)).length) (Lf.lib (base+5+(Pr.lib (base+5)).length)) ∧
    Installed P (base+5+(Pr.lib (base+5)).length+(Lf.lib (base+5+(Pr.lib (base+5)).length)).length)
      (St.lib (base+5+(Pr.lib (base+5)).length+(Lf.lib (base+5+(Pr.lib (base+5)).length)).length)) := by
  set a := (Pr.lib (base+5)).length
  set b := (Lf.lib (base+5+a)).length
  refine ⟨by rw [h 0 (by simp [l2wbvFillLib])]; simp [l2wbvFillLib,a],
    by rw [h 1 (by simp [l2wbvFillLib])]; simp [l2wbvFillLib],
    by rw [h 2 (by simp [l2wbvFillLib])]; simp [l2wbvFillLib],
    by rw [h 3 (by simp [l2wbvFillLib])]; simp [l2wbvFillLib],
    by rw [h 4 (by simp [l2wbvFillLib])]; simp [l2wbvFillLib,a,b],?_,?_,?_⟩
  · intro i hi
    have := h (5+i) (by simp [l2wbvFillLib,a,b] at hi ⊢; omega)
    rw [show base+(5+i) = base+5+i by omega] at this
    rw [this,l2wbvFillLib,List.append_assoc,List.append_assoc,List.getElem?_append_right (by simp)]
    simp only [List.length_cons,List.length_nil]
    rw [show 5+i-(0+1+1+1+1+1) = i by omega,List.getElem?_append_left hi]
  · intro i hi
    have := h (5+a+i) (by simp [l2wbvFillLib,a,b] at hi ⊢; omega)
    rw [show base+(5+a+i) = base+5+a+i by omega] at this
    rw [this,l2wbvFillLib,List.append_assoc,List.append_assoc,List.getElem?_append_right (by simp; omega)]
    simp only [List.length_cons,List.length_nil]
    rw [List.getElem?_append_right (by simp [a]; omega)]
    rw [show 5+a+i-(0+1+1+1+1+1)-(Pr.lib (base+5)).length = i by simp only [a]; omega,
      List.getElem?_append_left hi]
  · intro i hi
    have := h (5+a+b+i) (by simp [l2wbvFillLib,a,b] at hi ⊢; omega)
    rw [show base+(5+a+b+i) = base+5+a+b+i by omega] at this
    rw [this,l2wbvFillLib,List.getElem?_append_right (by simp [a,b]; omega)]
    simp only [List.length_append,List.length_cons,List.length_nil]
    congr 1
    simp [a,b] <;> omega

theorem l2wbv_bern16 (W : ℕ) : 1+15*W ≤ 16^W := by
  induction W with
  | zero => simp
  | succ n ih => rw [pow_succ]; nlinarith [Nat.one_le_pow n 16 (by norm_num)]

set_option maxHeartbeats 16000000 in
/-- (glue F5) The raw fill from prep, leaf and step. -/
theorem frontierL2WBV_rawFill_of (ps : PlanStage) (hPr : Nonempty (L2WBVFillPrep ps))
    (hLf : Nonempty (L2WBVFillLeaf ps)) (hSt : Nonempty (L2WBVFillStep ps)) :
    Nonempty (L2WBVRawFill ps) := by
  obtain ⟨Pr⟩ := hPr
  obtain ⟨Lf⟩ := hLf
  obtain ⟨St⟩ := hSt
  obtain ⟨s1,k1,h1⟩ := Pr.scratch_poly
  obtain ⟨w1,l1,g1⟩ := Pr.word_poly
  obtain ⟨w2,l2,g2⟩ := Lf.word_poly
  obtain ⟨w3,l3,g3⟩ := St.word_poly
  obtain ⟨w0,l0,g0⟩ := frontierL2WBV_rawPoly_done
  refine ⟨{
    lib := l2wbvFillLib Pr Lf St
    entry := 0
    C := Pr.C+Lf.C+3*St.C+400
    depth := Pr.depth+Lf.depth+St.depth+2
    scratch := fun pars => Pr.scratch pars+2*polyBound w0 l0 pars
    scratch_poly := ?_
    word := fun pars => Pr.word pars+Lf.word pars+St.word pars+20000*polyBound w0 l0 pars+2
    word_poly := ?_
    spec := ?_ }⟩
  · refine ⟨s1+w0+1+1,k1+l0,fun pars => ?_⟩
    show Pr.scratch pars+2*polyBound w0 l0 pars ≤ _
    have a1 := polyBound_mono (show s1 ≤ s1+w0 by omega) (show k1 ≤ k1+l0 by omega) pars
    have a0 := polyBound_mono (show w0 ≤ s1+w0 by omega) (show l0 ≤ k1+l0 by omega) pars
    have e1 : polyBound (s1+w0+1) (k1+l0) pars = 2*polyBound (s1+w0) (k1+l0) pars := h2Q_polyBound_succ _ _ _
    have e2 : polyBound (s1+w0+1+1) (k1+l0) pars = 2*polyBound (s1+w0+1) (k1+l0) pars :=
      h2Q_polyBound_succ _ _ _
    have := h1 pars
    omega
  · refine ⟨w0+w1+w2+w3+16,l0+l1+l2+l3,fun pars => ?_⟩
    show Pr.word pars+Lf.word pars+St.word pars+20000*polyBound w0 l0 pars+2 ≤ _
    have a0 := polyBound_mono (show w0 ≤ w0+w1+w2+w3 by omega) (show l0 ≤ l0+l1+l2+l3 by omega) pars
    have a1 := polyBound_mono (show w1 ≤ w0+w1+w2+w3 by omega) (show l1 ≤ l0+l1+l2+l3 by omega) pars
    have a2 := polyBound_mono (show w2 ≤ w0+w1+w2+w3 by omega) (show l2 ≤ l0+l1+l2+l3 by omega) pars
    have a3 := polyBound_mono (show w3 ≤ w0+w1+w2+w3 by omega) (show l3 ≤ l0+l1+l2+l3 by omega) pars
    have e : polyBound (w0+w1+w2+w3+16) (l0+l1+l2+l3) pars = 2^16*polyBound (w0+w1+w2+w3) (l0+l1+l2+l3) pars := by
      unfold polyBound; rw [pow_add]; ring
    have := g1 pars; have := g2 pars; have := g3 pars
    have := h2Q_polyBound_pos (w0+w1+w2+w3) (l0+l1+l2+l3) pars
    rw [e]; omega
  intro base P hInst lim d x _ hp source plan gh mem live band G1 G2 SC top bt fb gt fg g w run i j mL mR
    hi hj hLaid hlay hG1 hG2 hSC htop hBT hfb hGT hfg hDep hSp hsw hWd
  beta_reduce at hSp hWd ⊢
  obtain ⟨hb0,hb1,hb2,hb3,hb4,hIPr,hILf,hISt⟩ := l2wbvFillLib_installed Pr Lf St hInst
  have hd : d < lim.depth := by omega
  have hW0 : 16^(mid x hp+outer x hp) ≤ polyBound w0 l0 (foldedScratchOracleTask.pars x) := g0 x hp
  have hWall : ((Pr.word (foldedScratchOracleTask.pars x)+Lf.word (foldedScratchOracleTask.pars x)+
      St.word (foldedScratchOracleTask.pars x)+20000*polyBound w0 l0 (foldedScratchOracleTask.pars x)+2 : ℕ) : ℤ)
      ≤ lim.word := hWd
  have hWPr : (Pr.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word := le_trans (by push_cast; omega) hWall
  have hWLf : (Lf.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word := le_trans (by push_cast; omega) hWall
  have hWSt : (St.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word := le_trans (by push_cast; omega) hWall
  have hW16 : ((20000*16^(mid x hp+outer x hp) : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (show 20000*16^(mid x hp+outer x hp) ≤ Pr.word (foldedScratchOracleTask.pars x)+
      Lf.word (foldedScratchOracleTask.pars x)+St.word (foldedScratchOracleTask.pars x)+
      20000*polyBound w0 l0 (foldedScratchOracleTask.pars x)+2 by omega)) hWall
  have hMW : mid x hp+outer x hp < 16^(mid x hp+outer x hp) := Nat.lt_pow_self (by norm_num)
  have h1216 : 12^(mid x hp+outer x hp) ≤ 16^(mid x hp+outer x hp) := Nat.pow_le_pow_left (by norm_num) _
  have hbern := l2wbv_bern16 (mid x hp+outer x hp)
  have hNpos : 0 < 12^(mid x hp+outer x hp) := by positivity
  have hRL1 : 2*(mid x hp+outer x hp)+1 ≤ l2wbvRootLine x hp := by
    unfold l2wbvRootLine; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hNRL : 12^(mid x hp+outer x hp)*(mid x hp+outer x hp+1) ≤ l2wbvRootLine x hp := by
    unfold l2wbvRootLine; exact Nat.mul_le_mul_left _ (by omega)
  have hloopT : l2wbvFillLoopTime (Lf.C*(mid x hp+outer x hp+1)) (St.C*(mid x hp+outer x hp+1))
      (12^(mid x hp+outer x hp)) ≤ (Lf.C+3*St.C+100)*l2wbvRootLine x hp+20 := by
    unfold l2wbvFillLoopTime
    have hX : 12^(mid x hp+outer x hp) ≤ 12^(mid x hp+outer x hp)*(mid x hp+outer x hp+1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have e1 : 12^(mid x hp+outer x hp)*(Lf.C*(mid x hp+outer x hp+1)+3*(St.C*(mid x hp+outer x hp+1))+100) =
        Lf.C*(12^(mid x hp+outer x hp)*(mid x hp+outer x hp+1))+
          3*(St.C*(12^(mid x hp+outer x hp)*(mid x hp+outer x hp+1)))+100*12^(mid x hp+outer x hp) := by ring
    have e2 : (Lf.C+3*St.C+100)*(12^(mid x hp+outer x hp)*(mid x hp+outer x hp+1)) =
        Lf.C*(12^(mid x hp+outer x hp)*(mid x hp+outer x hp+1))+
          3*(St.C*(12^(mid x hp+outer x hp)*(mid x hp+outer x hp+1)))+
          100*(12^(mid x hp+outer x hp)*(mid x hp+outer x hp+1)) := by ring
    have := Nat.mul_le_mul_left (Lf.C+3*St.C+100) hNRL
    omega
  have hTX : (Pr.C+Lf.C+3*St.C+400)*l2wbvRootLine x hp =
      Pr.C*l2wbvRootLine x hp+(Lf.C+3*St.C+100)*l2wbvRootLine x hp+300*l2wbvRootLine x hp := by ring
  -- the header
  obtain ⟨hdr,v_hdr,l_hdr,v_sites,l_sites,hhdr⟩ := l2wbvFill_hdr hLaid
  refine IMeets.of_body hb0 ?_
  rw [hTX]
  generalize hA : Pr.C * l2wbvRootLine x hp = A
  generalize hB : (Lf.C+3*St.C+100) * l2wbvRootLine x hp = B at hloopT ⊢
  have hSdef : l2wbvStateSize x hp = 4*(mid x hp+outer x hp)+mid x hp := rfl
  unfold l2wbvFillMainBody
  refine IEnds.setToThen (hdr : ℤ) ⟨by lp_side [],by simp [Expr.val,Op.eval,frame,v_hdr]⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame]; exact_mod_cast l_hdr)
    (by simp [Expr.cost,l2wbvDivTime]; omega) ?_
  refine IEnds.setToThen ((2*mid x hp : ℕ) : ℤ) ⟨by lp_side [setLocal],
      by simp [Expr.val,Op.eval,frame,setLocal]; rw [show ((hdr:ℤ)+3).toNat = hdr+3 by omega]; simpa using v_sites⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal]; exact_mod_cast l_sites)
    (by simp [Expr.cost,l2wbvDivTime]; omega) ?_
  have hD1 := l2wbv_div_imeets (lim := lim) (P := P) (d := d+1) (μ := mem) (r := live) (a := 2*mid x hp)
    (dv := 2) hb1 (le_trans (by exact_mod_cast (show 2*mid x hp+2+1 ≤ 20000*16^(mid x hp+outer x hp) by omega)) hW16)
  rw [show 2*mid x hp/2 = mid x hp by omega] at hD1
  refine IEnds.callToThen hD1 ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,l2wbvDivTime]; omega) ?_
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl <;> lp_side [setLocal]
  · simp [Expr.val,frame,setLocal]
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl <;> simp [OracleNativeExpressionReads]
  rintro _ μ' r' ⟨rfl,hμ,hr⟩
  rw [hμ,hr]
  have hD2 := l2wbv_div_imeets (lim := lim) (P := P) (d := d+1) (μ := mem) (r := live)
    (a := 10107*mid x hp+999) (dv := 1000) hb1
    (le_trans (by exact_mod_cast (show 10107*mid x hp+999+1000+1 ≤ 20000*16^(mid x hp+outer x hp) by omega)) hW16)
  rw [l2wbvFill_W] at hD2
  refine IEnds.callToThen hD2 ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,l2wbvDivTime]; omega) ?_
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl
    · lp_side [setLocal]
    · lp_side [setLocal]
  · simp [Expr.val,Op.eval,frame,setLocal]
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl <;> simp [OracleNativeExpressionReads]
  rintro _ μ' r' ⟨rfl,hμ,hr⟩
  rw [hμ,hr]
  refine IEnds.setToThen (outer x hp : ℤ) ⟨by lp_side [setLocal],by simp [Expr.val,Op.eval,frame,setLocal]⟩
    (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost,l2wbvDivTime]; omega) ?_
  -- the prep
  have hPrS := Pr.spec (base+5) P hIPr lim (d+1) x hp source plan gh mem live g w i j mL mR hLaid hlay hi hj
    (by omega) (by omega) hsw hWPr
  refine IEnds.callToThen hPrS ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,l2wbvDivTime]; omega) ?_
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
  · simp [Expr.val,frame,setLocal]
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  rintro _ μ1 live1 ⟨pr,fP,rfl,hgpr,hprf,hfPs,hL1,hK1,hPA⟩
  have hPA' := hPA
  obtain ⟨p2,pn,po,sv,rg,nR,hPS,hPSp,o1,o2,o3,o4,o5,o6,-⟩ := hPA'
  have v_rg : μ1 (pr+4) = (rg : ℤ) := by simpa using hPS 4 (by simp)
  have v_nR : μ1 (pr+5) = (nR : ℤ) := by simpa using hPS 5 (by simp)
  have l_rg : (pr : ℤ)+4 ∈ live1 := hPSp 4 (by norm_num) (by norm_num)
  have l_nR : (pr : ℤ)+5 ∈ live1 := hPSp 5 (by norm_num) (by norm_num)
  have hnr : (nR : ℤ)*((mid x hp : ℤ)+(outer x hp : ℤ)+2) = (fP : ℤ)-rg := by
    have : ((rg+nR*(mid x hp+outer x hp+2) : ℕ) : ℤ) = fP := by rw [o6]
    push_cast at this; linarith
  have hfPw : (fP : ℤ) ≤ lim.space := by exact_mod_cast (show fP ≤ lim.space by omega)
  have t4 : ((pr:ℤ)+4).toNat = pr+4 := by omega
  have t5 : ((pr:ℤ)+5).toNat = pr+5 := by omega
  refine IEnds.setToThen (fP : ℤ) ⟨by lp_side [setLocal,t4,t5,v_rg,v_nR],
      by simp [Expr.val,Op.eval,frame,setLocal,t4,t5,v_rg,v_nR]; linarith⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_rg,l_nR]) (by simp [Expr.cost,l2wbvDivTime]; omega) ?_
  -- the state
  have hSz : l2wbvStateSize x hp+1+12^(mid x hp+outer x hp) ≤ 2*polyBound w0 l0 (foldedScratchOracleTask.pars x) := by
    unfold l2wbvStateSize; omega
  have hSzW : l2wbvStateSize x hp < 16^(mid x hp+outer x hp) := by unfold l2wbvStateSize; omega
  refine IEnds.setToThen ((l2wbvStateSize x hp : ℕ) : ℤ) ⟨by lp_side [setLocal,l2wbvStateSize],
      by simp [Expr.val,Op.eval,frame,setLocal,l2wbvStateSize]⟩
    (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost,l2wbvDivTime,fillTime]; omega) ?_
  have hF := fill_imeets (lim := lim) (P := P) (d := d+1) (μ := μ1) (r := live1) (x := 0) (dst := fP)
    (n := l2wbvStateSize x hp) hb2 hsw (by omega)
  refine IEnds.callToThen hF ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,fillTime,l2wbvStateSize,l2wbvDivTime]
        omega) ?_
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl <;> lp_side [setLocal]
  · simp [Expr.val,frame,setLocal]
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  rintro _ μ2 live2 ⟨hz2,hso2,hl2,hsp2⟩
  refine IEnds.setToThen ((fP+l2wbvStateSize x hp : ℕ) : ℤ) ⟨by lp_side [setLocal],
      by simp [Expr.val,Op.eval,frame,setLocal]⟩
    (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost,l2wbvDivTime,fillTime]; omega) ?_
  obtain ⟨N,hNdef⟩ : ∃ N, N = 12^(mid x hp+outer x hp) := ⟨_,rfl⟩
  rw [← hNdef] at hSz h1216 hNpos hloopT
  have hPw := l2wbv_pow12_imeets (lim := lim) (P := P) (d := d+1) (μ := μ2) (r := live2)
    (e := mid x hp+outer x hp) hb3
    (le_trans (by exact_mod_cast (show 12^(mid x hp+outer x hp) ≤ 20000*16^(mid x hp+outer x hp) by omega)) hW16)
  rw [← hNdef] at hPw
  refine IEnds.callToThen hPw ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,l2wbvDivTime,fillTime]
        omega) ?_
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl <;> trivial
  · simp [Expr.val,frame,setLocal]
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl <;> simp [OracleNativeExpressionReads]
  rintro _ μ' r' ⟨rfl,hm,hr⟩
  rw [hm,hr]
  refine IEnds.storeToThen (fP+l2wbvStateSize x hp)
      ((fP+l2wbvStateSize x hp+1+N : ℕ) : ℤ)
      ⟨⟨by lp_side [setLocal],by simp [Expr.val,frame,setLocal]⟩,
       ⟨by lp_side [setLocal],by simp [Expr.val,Op.eval,frame,setLocal]⟩,by omega⟩
    (by simp [OracleNativeExpressionReads]) (by simp [OracleNativeExpressionReads])
    (by simp [Expr.cost,l2wbvDivTime,fillTime]; omega) ?_
  -- the loop
  set S := l2wbvStateSize x hp with hS
  set μ3 := Function.update μ2 (fP+S) ((fP+S+1+N : ℕ) : ℤ) with hμ3
  have hK13 : ∀ z < fP, μ3 z = μ1 z := fun z hz => by
    rw [hμ3,Function.update_of_ne (by omega)]; exact hso2 z (Or.inl hz)
  have hK3 : ∀ z < g, μ3 z = mem z := fun z hz => by rw [hK13 z (by omega)]; exact hK1 z (Or.inl hz)
  have hl23 : live1 ⊆ insert ((fP+S : ℕ) : ℤ) live2 := hl2.trans (Set.subset_insert _ _)
  have hlive3 : live ⊆ insert ((fP+S : ℕ) : ℤ) live2 := hL1.trans hl23
  have hLaid3 := frontierL2Bd_laidTransport hLaid (fun z hz => hK3 z (by omega)) hlive3
  have hSC3 := l2wbvSorted_mono hSC (fun z hz => hK3 z (by omega)) hlive3
  have hG13 := l2wbvG1_mono hG1 (fun z hz => hK3 z (by omega)) hlive3
  have hG23 := l2wbvG2_mono hG2 (fun z hz => hK3 z (by omega)) hlive3
  have hBT3 := l2wbvBandTab_mono hBT (fun z hz => hK3 z (by omega)) hlive3
  have hGT3 := l2wbvGateTab_mono hGT (fun z hz => hK3 z (by omega)) hlive3
  have hPr3 := l2wbvPrep_mono hPA (fun z hz => hK13 z hz) hl23
  have hSt3 : L2WBVFillStateAt x hp (decide (w = 1)) mL mR 0 μ3 (insert ((fP+S : ℕ) : ℤ) live2) fP :=
    l2wbvState_zero (fun t ht => by rw [hμ3,Function.update_of_ne (by omega)]; exact hz2 t ht)
      (fun t h1 h2 => Set.mem_insert_of_mem _ (hsp2 t h1 h2))
  have hLp := l2wbvFillLoop_imeets Lf St (d := d+1) hb4 hILf hISt (band := band) (mL := mL) (mR := mR)
    (fb := fb) (fg := fg) (top := top) (g1 := G1) (g2 := G2) (sc := SC) (bt := bt) (gt := gt) (run := run)
    (tb := fP+S) (N := N)
    hLaid3 (by omega) hSC3 hG13 hG23 hBT3 hGT3 hPr3 hSt3 hi hj (by omega) (by omega) (by omega) le_rfl
    le_rfl (by omega) hNdef (by omega) (by omega) hsw hWLf hWSt
  refine IEnds.callToThen hLp ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,l2wbvDivTime,fillTime]
        omega) ?_
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
  · simp [Expr.val,frame,setLocal]
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [OracleNativeExpressionReads]
  rintro _ μ4 live4 ⟨hl4,hfr4,hval4⟩
  refine IEnds.set trivial trivial (by simp [Expr.cost,l2wbvDivTime,fillTime]; omega) ?_
  dsimp only
  refine ⟨fP+S,fP+S+1+N,by simp [Expr.val,frame,setLocal],by omega,by omega,
    by omega,hlive3.trans hl4,fun z hz => ?_,by omega,?_,?_,fun c hc => (hval4 c (by omega)).2.1,?_⟩
  · have e1 : μ4 z = μ3 z := hfr4 z (by omega)
    rw [e1]
    rcases hz with hz|hz
    · exact hK3 z hz
    · rw [hμ3,Function.update_of_ne (by omega),hso2 z (Or.inr (by omega))]; exact hK1 z (Or.inr (by omega))
  · rw [hfr4 _ (Or.inr (Or.inl ⟨le_rfl,le_rfl⟩)),hμ3,Function.update_self]
  · intro t h0 h1
    obtain ⟨c,rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rcases c with _|c
    · exact hl4 (by simp)
    · have hN' : (N:ℤ) = (12:ℤ)^(mid x hp+outer x hp) := by rw [hNdef]; push_cast; rfl
      have := (hval4 c (by push_cast at h1; omega)).1
      push_cast at this ⊢
      rw [show ((fP : ℤ)+(S : ℤ)+((c : ℤ)+1)) = (fP : ℤ)+(S : ℤ)+1+(c : ℤ) by ring]; exact this
  · intro bL bR hmL hmR a
    obtain ⟨hlt,he⟩ := l2wbvRawOf_rawIdx_done a
    rw [← hNdef] at hlt
    have hE := l2wbvFillRaw_eq_leafF_done x hp plan band (decide (w = 1)) run ⟨i,hi⟩ ⟨j,hj⟩ bL bR
      (l2wbvRawIdx a)
    rw [he] at hE
    rw [hE,(hval4 _ hlt).2.2 bL bR hmL hmR]
    by_cases hw : w = 1 <;> simp [hw]

end



end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf, block A: the rare counts and the private mask
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- Registers `13 = W`, `14 = p2`, `20 = sN`, `21 = sO`; writes `23 = #rare normal`,
`24 = #rare opposite`, `25 = private mask`, temporaries `26..29`. -/
def lfABody : Stmt :=
  .set 27 (M (v 20 +' v 26)) ;; .set 28 (M (v 21 +' v 26)) ;;
  .ite (v 27 =' k 3)
    (.set 23 (v 23 +' k 1) ;; .set 29 (M (v 14 +' v 26)) ;; .set 25 (v 25 +' v 29))
    (.ite (v 27 =' k 2) (.set 29 (M (v 14 +' v 26)) ;; .set 25 (v 25 +' v 29)) .skip) ;;
  .ite (v 28 =' k 2) (.set 24 (v 24 +' k 1)) .skip

def lfABlock : Stmt :=
  .set 23 (k 0) ;; .set 24 (k 0) ;; .set 25 (k 0) ;; Stmt.for 26 (v 13) lfABody

/-- The three sums over the first `j` sites. -/
def lfASumN (μ : ℕ → ℤ) (sN j : ℕ) : ℤ := ∑ t ∈ Finset.range j, if μ (sN+t) = 3 then 1 else 0
def lfASumO (μ : ℕ → ℤ) (sO j : ℕ) : ℤ := ∑ t ∈ Finset.range j, if μ (sO+t) = 2 then 1 else 0
def lfASumM (μ : ℕ → ℤ) (sN j : ℕ) : ℤ :=
  ∑ t ∈ Finset.range j, if μ (sN+t) = 3 ∨ μ (sN+t) = 2 then ((2^t : ℕ) : ℤ) else 0

theorem lfASumN_nonneg (μ : ℕ → ℤ) (sN j : ℕ) : 0 ≤ lfASumN μ sN j :=
  Finset.sum_nonneg fun t _ => by split <;> norm_num

theorem lfASumN_le (μ : ℕ → ℤ) (sN j : ℕ) : lfASumN μ sN j ≤ j := by
  unfold lfASumN
  calc _ ≤ ∑ t ∈ Finset.range j, (1 : ℤ) := Finset.sum_le_sum fun t _ => by split <;> norm_num
    _ = j := by simp

theorem lfASumO_nonneg (μ : ℕ → ℤ) (sO j : ℕ) : 0 ≤ lfASumO μ sO j :=
  Finset.sum_nonneg fun t _ => by split <;> norm_num

theorem lfASumO_le (μ : ℕ → ℤ) (sO j : ℕ) : lfASumO μ sO j ≤ j := by
  unfold lfASumO
  calc _ ≤ ∑ t ∈ Finset.range j, (1 : ℤ) := Finset.sum_le_sum fun t _ => by split <;> norm_num
    _ = j := by simp

theorem lfASumM_nonneg (μ : ℕ → ℤ) (sN j : ℕ) : 0 ≤ lfASumM μ sN j :=
  Finset.sum_nonneg fun t _ => by split <;> positivity

theorem lfASumM_le (μ : ℕ → ℤ) (sN j : ℕ) : lfASumM μ sN j ≤ ((2^j : ℕ) : ℤ) - 1 := by
  induction j with
  | zero => simp [lfASumM]
  | succ j ih =>
    unfold lfASumM at ih ⊢
    rw [Finset.sum_range_succ, pow_succ]
    push_cast at ih ⊢
    split <;> linarith [pow_pos (show (0:ℤ) < 2 by norm_num) j]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfABody_iends {σ : State} {r : Set ℤ} {W sN sO p2 j : ℕ}
    (l13 : σ.loc 13 = W) (l14 : σ.loc 14 = p2) (l20 : σ.loc 20 = sN) (l21 : σ.loc 21 = sO)
    (l26 : σ.loc 26 = j) (hj : j < W)
    (hP2 : σ.mem (p2+j) = ((2^j : ℕ) : ℤ))
    (hlN : (sN+j : ℤ) ∈ r) (hlO : (sO+j : ℤ) ∈ r) (hlP : (p2+j : ℤ) ∈ r)
    (hsN : sN+j < lim.space) (hsO : sO+j < lim.space) (hsP : p2+j < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hjW : (W : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word) (hmask : ((2^W : ℕ) : ℤ) ≤ lim.word)
    {n m o : ℤ} (hn : n = lfASumN σ.mem sN j) (hm : m = lfASumM σ.mem sN j)
    (ho : o = lfASumO σ.mem sO j)
    (l23 : σ.loc 23 = n) (l24 : σ.loc 24 = o) (l25 : σ.loc 25 = m) :
    IEnds lim P d lfABody σ r 60 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 26 = j ∧ σ'.loc 23 = lfASumN σ.mem sN (j+1) ∧
      σ'.loc 24 = lfASumO σ.mem sO (j+1) ∧ σ'.loc 25 = lfASumM σ.mem sN (j+1) ∧
      ∀ y, (y < 23 ∨ 30 ≤ y) → σ'.loc y = σ.loc y := by
  have hmle := lfASumM_le σ.mem sN j
  have hmge := lfASumM_nonneg σ.mem sN j
  have h2j : ((2^(j+1) : ℕ) : ℤ) ≤ ((2^W : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hj
  have h2j' : ((2^j : ℕ) : ℤ) + ((2^j : ℕ) : ℤ) ≤ ((2^W : ℕ) : ℤ) := by
    have : (2^(j+1) : ℕ) = 2^j+2^j := by ring
    rw [this] at h2j; push_cast at h2j ⊢; linarith
  have hnle := lfASumN_le σ.mem sN j
  have hnge := lfASumN_nonneg σ.mem sN j
  have hole := lfASumO_le σ.mem sO j
  have hoge := lfASumO_nonneg σ.mem sO j
  have hj1 : (j : ℤ)+1 ≤ lim.word := by
    have : (j : ℤ) + 1 ≤ W := by exact_mod_cast hj
    linarith
  -- loads
  refine IEnds.loadSum (x := 27) (a := 20) (b := 26) (sN+j) (by rw [l20,l26]; push_cast; ring) hsN hsw hlN
    (by norm_num) ?_
  refine IEnds.loadSum (x := 28) (a := 21) (b := 26) (sO+j) (by simp [Function.update_apply, l21,l26] <;> (push_cast; ring)) hsO hsw hlO
    (by norm_num) ?_
  generalize ha : σ.mem (sN+j) = a
  generalize hb : σ.mem (sO+j) = b
  -- first ite: result
  have hfirst : ∀ σ2 : State, σ2.mem = σ.mem → σ2.loc 20 = sN → σ2.loc 14 = p2 → σ2.loc 26 = j →
      σ2.loc 27 = a → σ2.loc 23 = n → σ2.loc 25 = m →
      IEnds lim P d (.ite (v 27 =' k 3)
        (.set 23 (v 23 +' k 1) ;; .set 29 (M (v 14 +' v 26)) ;; .set 25 (v 25 +' v 29))
        (.ite (v 27 =' k 2) (.set 29 (M (v 14 +' v 26)) ;; .set 25 (v 25 +' v 29)) .skip))
        σ2 r 40 fun σ' r' => σ'.mem = σ.mem ∧ r' = r ∧
          σ'.loc 23 = n + (if a = 3 then 1 else 0) ∧
          σ'.loc 25 = m + (if a = 3 ∨ a = 2 then ((2^j : ℕ) : ℤ) else 0) ∧
          ∀ y, (y ≠ 23 ∧ y ≠ 25 ∧ y ≠ 29) → σ'.loc y = σ2.loc y := by
    intro σ2 hmem h20 h14 h26 h27 h23 h25
    obtain ⟨hn0, hn1⟩ : 0 ≤ n ∧ n ≤ j := ⟨hn ▸ hnge, hn ▸ hnle⟩
    obtain ⟨hm0, hm1⟩ : 0 ≤ m ∧ m ≤ ((2^j : ℕ) : ℤ) - 1 := ⟨hm ▸ hmge, hm ▸ hmle⟩
    push_cast at hm1 h2j' hmask hP2
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost])
    · intro hc
      have ha3 : a = 3 := by simpa [Cond.Holds, Expr.val, h27] using hc
      subst ha3
      refine IEnds.setAtThen' (n+1) ?_ (by simp [Expr.val, Op.eval, h23]) (reads_reg rfl)
        (by simp [Expr.cost]) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, h23, abs_le, true_and]
        push_cast; and_intros <;> linarith
      refine IEnds.loadSum (x := 29) (a := 14) (b := 26) (p2+j) (by simp [Function.update_apply, h14, h26] <;> (push_cast; ring))
        hsP hsw hlP (by norm_num) ?_
      refine IEnds.set (by
        simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
        simp [Function.update_apply, h25, hmem, hP2]
        and_intros <;> linarith) (reads_reg rfl) (by simp [Expr.cost]) ?_
      simp [Function.update_apply, h25, hmem, hP2, h23]
      intro y hy1 hy2 hy3
      simp [hy1, hy2, hy3]
    · intro hc
      have ha3 : a ≠ 3 := fun h => hc (by simp [Cond.Holds, Expr.val, h27, h])
      refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
        (by simp [Cond.cost])
      · intro hc2
        have ha2 : a = 2 := by simpa [Cond.Holds, Expr.val, h27] using hc2
        subst ha2
        refine IEnds.loadSum (x := 29) (a := 14) (b := 26) (p2+j) (by simp [h14, h26] <;> (push_cast; ring))
          hsP hsw hlP (by norm_num) ?_
        refine IEnds.set (by
          simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
          simp [Function.update_apply, h25, hmem, hP2]
          and_intros <;> linarith) (reads_reg rfl) (by simp [Expr.cost]) ?_
        simp [Function.update_apply, h25, hmem, hP2, h23]
        intro y hy1 hy2 hy3
        simp [hy1, hy2, hy3]
      · intro hc2
        have ha2 : a ≠ 2 := fun h => hc2 (by simp [Cond.Holds, Expr.val, h27, h])
        refine IEnds.skip ?_
        simp [hmem, h23, h25, ha3, ha2]
  have sN' : lfASumN σ.mem sN (j+1) = n + (if a = 3 then 1 else 0) := by
    rw [hn]; unfold lfASumN; rw [Finset.sum_range_succ, ha]
  have sM' : lfASumM σ.mem sN (j+1) = m + (if a = 3 ∨ a = 2 then ((2^j : ℕ) : ℤ) else 0) := by
    rw [hm]; unfold lfASumM; rw [Finset.sum_range_succ, ha]
  have sO' : lfASumO σ.mem sO (j+1) = o + (if b = 2 then 1 else 0) := by
    rw [ho]; unfold lfASumO; rw [Finset.sum_range_succ, hb]
  refine IEnds.seq 40 (hfirst _ rfl (by simp [l20]) (by simp [l14]) (by simp [l26]) (by simp)
    (by simp [l23]) (by simp [l25])) ?_ (by norm_num)
  rintro σ3 r3 ⟨hm3, hr3, h23, h25, hfr⟩
  subst hr3
  have h24 : σ3.loc 24 = o := by rw [hfr 24 (by omega)]; simp [l24]
  have h28 : σ3.loc 28 = b := by rw [hfr 28 (by omega)]; simp
  have ho0 : 0 ≤ o ∧ o ≤ j := ⟨ho ▸ hoge, ho ▸ hole⟩
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
    (by simp [Cond.cost])
  · intro hc
    have hb2 : b = 2 := by simpa [Cond.Holds, Expr.val, h28] using hc
    refine IEnds.set (by
      simp only [Expr.Safe, Expr.val, Op.eval, h24, abs_le, true_and]
      have : (0:ℤ) ≤ j := by positivity
      push_cast; and_intros <;> linarith [ho0.1, ho0.2]) (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨hm3, rfl, by simp [l26, hfr 26 (by omega)], ?_, ?_, ?_, ?_⟩
    · simp [h23, sN']
    · simp [h24, sO', hb2]
    · simp [h25, sM']
    · intro y hy
      simp only [Function.update_apply]
      split_ifs with h
      · omega
      · rw [hfr y (by omega)]; simp [Function.update_apply] <;> omega
  · intro hc
    have hb2 : b ≠ 2 := fun h => hc (by simp [Cond.Holds, Expr.val, h28, h])
    refine IEnds.skip ⟨hm3, rfl, by simp [l26, hfr 26 (by omega)], ?_, ?_, ?_, ?_⟩
    · simp [h23, sN']
    · simp [h24, sO', hb2]
    · simp [h25, sM']
    · intro y hy
      rw [hfr y (by omega)]; simp [Function.update_apply] <;> omega

theorem lfABlock_iends {σ : State} {r : Set ℤ} {W sN sO p2 : ℕ}
    (l13 : σ.loc 13 = W) (l14 : σ.loc 14 = p2) (l20 : σ.loc 20 = sN) (l21 : σ.loc 21 = sO)
    (hP2 : ∀ t < W, σ.mem (p2+t) = ((2^t : ℕ) : ℤ))
    (hlN : ∀ t < W, (sN+t : ℤ) ∈ r) (hlO : ∀ t < W, (sO+t : ℤ) ∈ r)
    (hlP : ∀ t < W, (p2+t : ℤ) ∈ r)
    (hsN : ∀ t < W, sN+t < lim.space) (hsO : ∀ t < W, sO+t < lim.space)
    (hsP : ∀ t < W, p2+t < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hjW : (W : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word)
    (hmask : ((2^W : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d lfABlock σ r (70*W+60) fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 23 = lfASumN σ.mem sN W ∧
      σ'.loc 24 = lfASumO σ.mem sO W ∧ σ'.loc 25 = lfASumM σ.mem sN W ∧
      ∀ y, (y < 23 ∨ 30 ≤ y) → σ'.loc y = σ.loc y := by
  unfold lfABlock
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  have key := IEnds.readLoop (lim := lim) (P := P) (d := d)
    (σ := ⟨Function.update (Function.update (Function.update σ.loc 23 0) 24 0) 25 0, σ.mem⟩)
    (r := r) (i := 26) (kr := 13) (body := lfABody) (n := W) (Tb := 60) (T := W*(1+60+7)+6)
    (fun j L => L 23 = lfASumN σ.mem sN j ∧ L 24 = lfASumO σ.mem sO j ∧
      L 25 = lfASumM σ.mem sN j ∧ ∀ y, (y < 23 ∨ 30 ≤ y) → L y = σ.loc y)
    (by norm_num) ?_ ?_ ?_ (by omega) ?_ (le_refl _)
  · refine key.mono (by simp [Expr.cost]; omega) ?_
    rintro σ' r' ⟨hm, hr, hi, h23, h24, h25, hfr⟩
    exact ⟨hm, hr, h23, h24, h25, hfr⟩
  · rintro j L v ⟨h1, h2, h3, h4⟩
    refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, fun y hy => ?_⟩
    simp only [Function.update_apply]
    split_ifs with h
    · omega
    · exact h4 y hy
  · rintro j L ⟨-, -, -, h4⟩
    rw [h4 13 (by omega), l13]
  · simp [lfASumN, lfASumO, lfASumM]
    intro y hy
    simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · intro j hj σ' hm hj26 ⟨h1, h2, h3, h4⟩
    have l13' : σ'.loc 13 = W := by rw [h4 13 (by omega), l13]
    have e14 : σ'.loc 14 = p2 := by rw [h4 14 (by omega), l14]
    have e20 : σ'.loc 20 = sN := by rw [h4 20 (by omega), l20]
    have e21 : σ'.loc 21 = sO := by rw [h4 21 (by omega), l21]
    have := lfABody_iends (P := P) (d := d) (σ := σ') (r := r) (W := W) (sN := sN) (sO := sO)
      (p2 := p2) (j := j) l13' e14 e20 e21 hj26 hj (by rw [hm]; exact hP2 j hj)
      (hlN j hj) (hlO j hj) (hlP j hj) (hsN j hj) (hsO j hj) (hsP j hj) hsw hjW hw64 hmask
      (n := σ'.loc 23) (m := σ'.loc 25) (o := σ'.loc 24)
      (by rw [h1, hm]) (by rw [h3, hm]) (by rw [h2, hm]) rfl rfl rfl
    refine this.mono (by omega) ?_
    rintro σ'' r'' ⟨hm', hr', hj', h1', h2', h3', hfr'⟩
    refine ⟨by rw [hm', hm], hr', hj', by rw [h1', hm], by rw [h2', hm], by rw [h3', hm], fun y hy => ?_⟩
    rw [hfr' y hy, h4 y hy]

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf, block B: the regional crop test
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- Inner loop body, `t = v35`: the site bit of the row decides whether the letter counts. -/
def lfBBody : Stmt :=
  .set 36 (M (v 32 +' v 35)) ;;
  .ite (v 36 =' k 1)
    (.set 37 (M (v 20 +' v 35)) ;; .set 38 (M (v 21 +' v 35)) ;;
     .ite (v 37 =' k 3) (.set 33 (v 33 +' k 1)) .skip ;;
     .ite (v 38 =' k 2) (.set 34 (v 34 +' k 1)) .skip)
    .skip

/-- One region row (`v31 = r`): the counts in `v33`, `v34`, then the cap tests clear `v30`. -/
def lfBRow : Stmt :=
  .set 32 (v 18 +' v 31 *' (v 13 +' k 2)) ;; .set 33 (k 0) ;; .set 34 (k 0) ;;
  Stmt.for 35 (v 13) lfBBody ;;
  .set 39 (M (v 32 +' v 13)) ;; .ite (v 39 <' v 33) (.set 30 (k 0)) .skip ;;
  .set 39 (M (v 32 +' v 13 +' k 1)) ;; .ite (v 39 <' v 34) (.set 30 (k 0)) .skip

def lfBBlock : Stmt := .set 30 (k 1) ;; Stmt.for 31 (v 19) lfBRow

def lfBCN (μ : ℕ → ℤ) (row sN j : ℕ) : ℤ :=
  ∑ t ∈ Finset.range j, if μ (row+t) = 1 ∧ μ (sN+t) = 3 then 1 else 0
def lfBCO (μ : ℕ → ℤ) (row sO j : ℕ) : ℤ :=
  ∑ t ∈ Finset.range j, if μ (row+t) = 1 ∧ μ (sO+t) = 2 then 1 else 0

theorem lfBCN_nonneg (μ : ℕ → ℤ) (row sN j : ℕ) : 0 ≤ lfBCN μ row sN j :=
  Finset.sum_nonneg fun t _ => by split <;> norm_num
theorem lfBCN_le (μ : ℕ → ℤ) (row sN j : ℕ) : lfBCN μ row sN j ≤ j := by
  unfold lfBCN
  calc _ ≤ ∑ t ∈ Finset.range j, (1 : ℤ) := Finset.sum_le_sum fun t _ => by split <;> norm_num
    _ = j := by simp
theorem lfBCO_nonneg (μ : ℕ → ℤ) (row sO j : ℕ) : 0 ≤ lfBCO μ row sO j :=
  Finset.sum_nonneg fun t _ => by split <;> norm_num
theorem lfBCO_le (μ : ℕ → ℤ) (row sO j : ℕ) : lfBCO μ row sO j ≤ j := by
  unfold lfBCO
  calc _ ≤ ∑ t ∈ Finset.range j, (1 : ℤ) := Finset.sum_le_sum fun t _ => by split <;> norm_num
    _ = j := by simp

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfBBody_iends {σ : State} {r : Set ℤ} {W row sN sO j : ℕ}
    (l32 : σ.loc 32 = row) (l20 : σ.loc 20 = sN) (l21 : σ.loc 21 = sO)
    (l35 : σ.loc 35 = j) (hj : j < W)
    (hlR : (row+j : ℤ) ∈ r) (hlN : (sN+j : ℤ) ∈ r) (hlO : (sO+j : ℤ) ∈ r)
    (hsR : row+j < lim.space) (hsN : sN+j < lim.space) (hsO : sO+j < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hjW : (W : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word)
    {cn co : ℤ} (hcn : cn = lfBCN σ.mem row sN j) (hco : co = lfBCO σ.mem row sO j)
    (l33 : σ.loc 33 = cn) (l34 : σ.loc 34 = co) :
    IEnds lim P d lfBBody σ r 80 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 35 = j ∧ σ'.loc 33 = lfBCN σ.mem row sN (j+1) ∧
      σ'.loc 34 = lfBCO σ.mem row sO (j+1) ∧ ∀ y, (y < 33 ∨ 39 ≤ y) → σ'.loc y = σ.loc y := by
  obtain ⟨hn0, hn1⟩ : 0 ≤ cn ∧ cn ≤ j := ⟨hcn ▸ lfBCN_nonneg _ _ _ _, hcn ▸ lfBCN_le _ _ _ _⟩
  obtain ⟨ho0, ho1⟩ : 0 ≤ co ∧ co ≤ j := ⟨hco ▸ lfBCO_nonneg _ _ _ _, hco ▸ lfBCO_le _ _ _ _⟩
  have hj1 : (j : ℤ)+1 ≤ lim.word := by
    have : (j : ℤ) + 1 ≤ W := by exact_mod_cast hj
    linarith
  have hj0 : (0 : ℤ) ≤ j := by positivity
  refine IEnds.loadSum (x := 36) (a := 32) (b := 35) (row+j) (by rw [l32,l35]; push_cast; ring)
    hsR hsw hlR (by norm_num) ?_
  generalize hs : σ.mem (row+j) = s
  have sN' : lfBCN σ.mem row sN (j+1) =
      cn + (if s = 1 then (if σ.mem (sN+j) = 3 then 1 else 0) else 0) := by
    rw [hcn]; unfold lfBCN; rw [Finset.sum_range_succ, hs]
    by_cases h1 : s = 1 <;> by_cases h2 : σ.mem (sN+j) = 3 <;> simp [h1, h2]
  have sO' : lfBCO σ.mem row sO (j+1) =
      co + (if s = 1 then (if σ.mem (sO+j) = 2 then 1 else 0) else 0) := by
    rw [hco]; unfold lfBCO; rw [Finset.sum_range_succ, hs]
    by_cases h1 : s = 1 <;> by_cases h2 : σ.mem (sO+j) = 2 <;> simp [h1, h2]
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
    (by simp [Cond.cost])
  · intro hc
    have hs1 : s = 1 := by simpa [Cond.Holds, Expr.val] using hc
    subst hs1
    refine IEnds.loadSum (x := 37) (a := 20) (b := 35) (sN+j) (by simp [Function.update_apply, l20, l35] <;> (push_cast; ring))
      hsN hsw hlN (by norm_num) ?_
    refine IEnds.loadSum (x := 38) (a := 21) (b := 35) (sO+j) (by simp [Function.update_apply, l21, l35] <;> (push_cast; ring))
      hsO hsw hlO (by norm_num) ?_
    generalize ha : σ.mem (sN+j) = a at sN' ⊢
    generalize hb : σ.mem (sO+j) = b at sO' ⊢
    refine IEnds.seq 20 (IEnds.condIncr (c := 37) (x := 33) (K := 3) (a := a) (n := cn)
      (by simp) (by simp [Function.update_apply, l33]) (by linarith) hn0 (by push_cast; linarith) (by linarith) (by linarith)
      (T := 20)) ?_ (by norm_num)
    rintro σ3 r3 ⟨hm3, hr3, h33, hfr⟩
    subst hr3
    have h34 : σ3.loc 34 = co := by rw [hfr 34 (by omega)]; simp [l34]
    have h38 : σ3.loc 38 = b := by rw [hfr 38 (by omega)]; simp
    have hc3 : σ3.loc 33 = cn + (if a = 3 then 1 else 0) := h33
    refine (IEnds.condIncr (c := 38) (x := 34) (K := 2) (a := b) (n := co) (T := 20)
      h38 h34 (by linarith) ho0 (by push_cast; linarith) (by linarith) (by norm_num)).mono (by simp) ?_
    rintro σ4 r4 ⟨hm4, hr4, h34', hfr4⟩
    refine ⟨by rw [hm4, hm3], hr4, ?_, ?_, ?_, ?_⟩
    · rw [hfr4 35 (by omega), hfr 35 (by omega)]; simp [l35]
    · rw [hfr4 33 (by omega), h33, sN']; simp
    · rw [h34', sO']; simp
    · intro y hy
      rw [hfr4 y (by omega), hfr y (by omega)]
      simp [Function.update_apply]; omega
  · intro hc
    have hs1 : s ≠ 1 := fun h => hc (by simp [Cond.Holds, Expr.val, h])
    refine IEnds.skip ⟨rfl, rfl, by simp [l35], ?_, ?_, fun y hy => by simp [Function.update_apply]; omega⟩
    · simp [sN', hs1, l33]
    · simp [sO', hs1, l34]

theorem lfBRow_iends {σ : State} {r : Set ℤ} {W rg sN sO r0 nR : ℕ}
    (l13 : σ.loc 13 = W) (l18 : σ.loc 18 = rg) (l20 : σ.loc 20 = sN) (l21 : σ.loc 21 = sO)
    (l31 : σ.loc 31 = r0) (hr0 : r0 < nR)
    (hlR : ∀ t < W+2, ((rg+r0*(W+2)+t : ℕ) : ℤ) ∈ r)
    (hsR : rg+r0*(W+2)+(W+2) ≤ lim.space)
    (hlN : ∀ t < W, (sN+t : ℤ) ∈ r) (hlO : ∀ t < W, (sO+t : ℤ) ∈ r)
    (hsN : ∀ t < W, sN+t < lim.space) (hsO : ∀ t < W, sO+t < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word) :
    IEnds lim P d lfBRow σ r (100*W+200) fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 30 = (if lfBCN σ.mem (rg+r0*(W+2)) sN W ≤ σ.mem (rg+r0*(W+2)+W) ∧
          lfBCO σ.mem (rg+r0*(W+2)) sO W ≤ σ.mem (rg+r0*(W+2)+W+1) then σ.loc 30 else 0) ∧
      σ'.loc 31 = r0 ∧ ∀ y, (y < 30 ∨ 40 ≤ y) → σ'.loc y = σ.loc y := by
  have hW2 : ((W : ℤ)+2) ≤ lim.word := by
    have : W+2 ≤ lim.space := by omega
    have : ((W+2 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
    push_cast at this; linarith
  have hWw : (W : ℤ) ≤ lim.word := by linarith
  obtain ⟨row, hrow⟩ : ∃ row, row = rg+r0*(W+2) := ⟨_, rfl⟩
  have hrowle : row+(W+2) ≤ lim.space := by rw [hrow]; exact hsR
  have hrowZ : (row : ℤ) = σ.loc 18 + σ.loc 31 * (σ.loc 13 + 2) := by
    rw [l18, l31, l13, hrow]; push_cast; ring
  have hmul : (r0 : ℤ) * ((W : ℤ)+2) ≤ row := by
    rw [hrow]; push_cast; have : (0:ℤ) ≤ rg := by positivity
    linarith
  have hrowW : (row : ℤ) ≤ lim.word := by
    have : (row : ℤ) ≤ lim.space := by exact_mod_cast (by omega : row ≤ lim.space)
    linarith
  have hr0w : (0:ℤ) ≤ r0 * (W+2) := by positivity
  unfold lfBRow
  rw [← hrow] at hlR ⊢
  refine IEnds.setAtThen' (row : ℤ) ?_ (by simp [Expr.val, Op.eval, l18, l31, l13] <;> (rw [hrow]; push_cast; ring))
    (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, l18, l31, l13, abs_le, true_and]
    and_intros <;> push_cast <;> nlinarith
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  obtain ⟨S0, hS0⟩ : ∃ S0, S0 = Function.update (Function.update (Function.update σ.loc 32 (row : ℤ)) 33 0) 34 0 :=
    ⟨_, rfl⟩
  rw [← hS0]
  have s32 : S0 32 = row := by rw [hS0]; simp
  have s33 : S0 33 = 0 := by rw [hS0]; simp
  have s34 : S0 34 = 0 := by rw [hS0]; simp
  have sfr : ∀ y, (y < 32 ∨ 35 ≤ y) → S0 y = σ.loc y := by
    intro y hy; rw [hS0]; simp only [Function.update_apply]; split_ifs <;> first | omega | rfl
  refine IEnds.seq (W*(1+80+7)+6) (IEnds.readLoop (lim := lim) (P := P) (d := d)
    (σ := ⟨S0, σ.mem⟩) (r := r) (i := 35) (kr := 13) (body := lfBBody) (n := W) (Tb := 80)
    (T := W*(1+80+7)+6)
    (fun j L => L 33 = lfBCN σ.mem row sN j ∧ L 34 = lfBCO σ.mem row sO j ∧
      ∀ y, (y < 33 ∨ 39 ≤ y) → L y = S0 y)
    (by norm_num) ?_ ?_ ?_ (by omega) ?_ le_rfl) ?_ (by simp [Expr.cost]; omega)
  · rintro j L v ⟨h1, h2, h4⟩
    refine ⟨by simpa using h1, by simpa using h2, fun y hy => ?_⟩
    simp only [Function.update_apply]
    split_ifs with h
    · omega
    · exact h4 y hy
  · rintro j L ⟨-, -, h4⟩
    rw [h4 13 (by omega), sfr 13 (by omega), l13]
  · refine ⟨by simp [lfBCN, s33], by simp [lfBCO, s34], fun y hy => rfl⟩
  · intro j hj σ' hm hj35 ⟨h1, h2, h4⟩
    have e32 : σ'.loc 32 = row := by rw [h4 32 (by omega), s32]
    have e20 : σ'.loc 20 = sN := by rw [h4 20 (by omega), sfr 20 (by omega), l20]
    have e21 : σ'.loc 21 = sO := by rw [h4 21 (by omega), sfr 21 (by omega), l21]
    have hm' : σ'.mem = σ.mem := hm
    have := lfBBody_iends (P := P) (d := d) (σ := σ') (r := r) (W := W) (row := row) (sN := sN) (sO := sO)
      (j := j) e32 e20 e21 hj35 hj
      (by have := hlR j (by omega); simpa using this) (hlN j hj) (hlO j hj)
      (by omega) (hsN j hj) (hsO j hj) hsw hWw hw64
      (cn := σ'.loc 33) (co := σ'.loc 34) (by rw [h1, hm']) (by rw [h2, hm']) rfl rfl
    refine this.mono (by omega) ?_
    rintro σ'' r'' ⟨hm'', hr'', hj'', h1', h2', hfr'⟩
    refine ⟨by rw [hm'', hm'], hr'', hj'', by rw [h1', hm'], by rw [h2', hm'], fun y hy => ?_⟩
    rw [hfr' y hy, h4 y hy]
  rintro σ2 r2 ⟨hm2, hr2, hi2, h33, h34, hfr2⟩
  subst hr2
  have hm2' : σ2.mem = σ.mem := hm2
  have f13 : σ2.loc 13 = W := by rw [hfr2 13 (by omega), sfr 13 (by omega), l13]
  have f32 : σ2.loc 32 = row := by rw [hfr2 32 (by omega), s32]
  have hsW : row+W < lim.space := by omega
  have hsW1 : row+W+1 < lim.space := by omega
  refine IEnds.loadSum (x := 39) (a := 32) (b := 13) (row+W) (by rw [f32, f13]; push_cast; ring) hsW hsw
    (by simpa using hlR W (by omega)) (by simp [Expr.cost]; omega) ?_
  refine IEnds.seq 20 (IEnds.condLtZero (c := 39) (e := 33) (x := 30) (a := σ.mem (row+W))
    (b := lfBCN σ.mem row sN W) (n := σ.loc 30) (by simp [hm2']) (by simp [Function.update_apply, h33])
    (by simp [Function.update_apply, hfr2 30 (by omega), sfr 30 (by omega)]) (T := 20) (by norm_num)
    (by omega)) ?_ (by simp [Expr.cost]; omega)
  rintro σ3 r3 ⟨hm3, hr3, h30, hfr3⟩
  subst hr3
  have g32 : σ3.loc 32 = row := by
    rw [hfr3 32 (by omega)]; simp [Function.update_apply, f32]
  have g13 : σ3.loc 13 = W := by
    rw [hfr3 13 (by omega)]; simp [Function.update_apply, f13]
  have g34 : σ3.loc 34 = lfBCO σ.mem row sO W := by
    rw [hfr3 34 (by omega)]; simp [Function.update_apply, h34]
  have hm3' : σ3.mem = σ.mem := by rw [hm3]; simpa using hm2'
  have g31 : σ3.loc 31 = r0 := by
    rw [hfr3 31 (by omega)]; simp [Function.update_apply, hfr2 31 (by omega), sfr 31 (by omega), l31]
  refine IEnds.loadSum1 (x := 39) (a := 32) (b := 13) (row+W+1) (by rw [g32, g13]; push_cast; ring) hsW1 hsw
    (by have := hlR (W+1) (by omega)
        rw [show ((row+(W+1) : ℕ) : ℤ) = (row : ℤ)+W+1 by push_cast; ring] at this
        exact this) (by omega) (by simp [Expr.cost]; omega) ?_
  refine (IEnds.condLtZero (c := 39) (e := 34) (x := 30) (a := σ.mem (row+W+1))
    (b := lfBCO σ.mem row sO W) (n := σ3.loc 30) (by simp [hm3']) (by simp [Function.update_apply, g34])
    (by simp [Function.update_apply]) (T := 20) (by norm_num) (by omega)).mono (by simp [Expr.cost]; omega) ?_
  rintro σ4 r4 ⟨hm4, hr4, h30', hfr4⟩
  refine ⟨by rw [hm4]; simpa [hm3'] using rfl, hr4, ?_, ?_, ?_⟩
  · rw [h30', h30]
    by_cases h1 : lfBCN σ.mem row sN W ≤ σ.mem (row+W) <;>
      by_cases h2 : lfBCO σ.mem row sO W ≤ σ.mem (row+W+1) <;> simp [h1, h2, not_lt.mpr] <;> omega
  · rw [hfr4 31 (by omega)]
    simp [Function.update_apply, g31]
  · intro y hy
    rw [hfr4 y (by omega)]
    show Function.update σ3.loc 39 _ y = _
    rw [Function.update_of_ne (by omega), hfr3 y (by omega)]
    show Function.update σ2.loc 39 _ y = _
    rw [Function.update_of_ne (by omega), hfr2 y (by omega), sfr y (by omega)]


/-- Every region row below `j` passes both caps. -/
def lfBOk (μ : ℕ → ℤ) (rg W sN sO j : ℕ) : Prop :=
  ∀ r' < j, lfBCN μ (rg+r'*(W+2)) sN W ≤ μ (rg+r'*(W+2)+W) ∧
    lfBCO μ (rg+r'*(W+2)) sO W ≤ μ (rg+r'*(W+2)+W+1)

instance (μ : ℕ → ℤ) (rg W sN sO j : ℕ) : Decidable (lfBOk μ rg W sN sO j) := by
  unfold lfBOk; infer_instance

theorem lfBBlock_iends {σ : State} {r : Set ℤ} {W rg sN sO nR : ℕ}
    (l13 : σ.loc 13 = W) (l18 : σ.loc 18 = rg) (l19 : σ.loc 19 = nR)
    (l20 : σ.loc 20 = sN) (l21 : σ.loc 21 = sO)
    (hlR : ∀ z, rg ≤ z → z < rg+nR*(W+2) → (z : ℤ) ∈ r)
    (hsR : rg+nR*(W+2) ≤ lim.space)
    (hlN : ∀ t < W, (sN+t : ℤ) ∈ r) (hlO : ∀ t < W, (sO+t : ℤ) ∈ r)
    (hsN : ∀ t < W, sN+t < lim.space) (hsO : ∀ t < W, sO+t < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word) :
    IEnds lim P d lfBBlock σ r (nR*(100*W+208)+20) fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 30 = (if lfBOk σ.mem rg W sN sO nR then 1 else 0) ∧
      ∀ y, (y < 30 ∨ 40 ≤ y) → σ'.loc y = σ.loc y := by
  have hnR : (nR : ℤ) ≤ lim.word := by
    have : (nR : ℤ) ≤ lim.space := by
      have : nR ≤ rg+nR*(W+2) := by nlinarith
      exact_mod_cast (by omega : nR ≤ lim.space)
    linarith
  unfold lfBBlock
  refine IEnds.setAtThen' 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  have key := IEnds.readLoop (lim := lim) (P := P) (d := d)
    (σ := ⟨Function.update σ.loc 30 1, σ.mem⟩) (r := r) (i := 31) (kr := 19) (body := lfBRow)
    (n := nR) (Tb := 100*W+200) (T := nR*(1+(100*W+200)+7)+6)
    (fun j L => L 30 = (if lfBOk σ.mem rg W sN sO j then 1 else 0) ∧
      ∀ y, (y < 30 ∨ 40 ≤ y) → L y = σ.loc y)
    (by norm_num) ?_ ?_ ?_ hnR ?_ le_rfl
  · refine key.mono (by simp [Expr.cost]; nlinarith) ?_
    rintro σ' r' ⟨hm, hr, hi, h30, hfr⟩
    exact ⟨hm, hr, h30, hfr⟩
  · rintro j L v ⟨h1, h4⟩
    refine ⟨by simpa using h1, fun y hy => ?_⟩
    simp only [Function.update_apply]
    split_ifs with h
    · omega
    · exact h4 y hy
  · rintro j L ⟨-, h4⟩
    rw [h4 19 (by omega), l19]
  · refine ⟨by simp [lfBOk], fun y hy => ?_⟩
    simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · intro j hj σ' hm hj31 ⟨h1, h4⟩
    have hm' : σ'.mem = σ.mem := hm
    have e13 : σ'.loc 13 = W := by rw [h4 13 (by omega), l13]
    have e18 : σ'.loc 18 = rg := by rw [h4 18 (by omega), l18]
    have e20 : σ'.loc 20 = sN := by rw [h4 20 (by omega), l20]
    have e21 : σ'.loc 21 = sO := by rw [h4 21 (by omega), l21]
    have hrow : ∀ t < W+2, rg+j*(W+2)+t < rg+nR*(W+2) := by
      intro t ht
      have : (j+1)*(W+2) ≤ nR*(W+2) := Nat.mul_le_mul_right _ hj
      have : (j+1)*(W+2) = j*(W+2)+(W+2) := by ring
      omega
    have := lfBRow_iends (P := P) (d := d) (σ := σ') (r := r) (W := W) (rg := rg) (sN := sN) (sO := sO)
      (r0 := j) (nR := nR) e13 e18 e20 e21 hj31 hj
      (fun t ht => by
        have := hlR (rg+j*(W+2)+t) (by omega) (hrow t ht)
        simpa using this)
      (by have := hrow (W+1) (by omega); omega) hlN hlO hsN hsO hsw hw64
    refine this.mono (by omega) ?_
    rintro σ'' r'' ⟨hm'', hr'', h30, h31, hfr'⟩
    refine ⟨by rw [hm'', hm'], hr'', h31, ?_, fun y hy => ?_⟩
    · rw [h30, hm', h1]
      have : lfBOk σ.mem rg W sN sO (j+1) ↔ lfBOk σ.mem rg W sN sO j ∧
          (lfBCN σ.mem (rg+j*(W+2)) sN W ≤ σ.mem (rg+j*(W+2)+W) ∧
           lfBCO σ.mem (rg+j*(W+2)) sO W ≤ σ.mem (rg+j*(W+2)+W+1)) := by
        unfold lfBOk
        constructor
        · intro h; exact ⟨fun r' hr' => h r' (by omega), h j (by omega)⟩
        · rintro ⟨h1, h2⟩ r' hr'
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with h | rfl
          · exact h1 r' h
          · exact h2
      by_cases hA : lfBOk σ.mem rg W sN sO j <;> by_cases hB : lfBCN σ.mem (rg+j*(W+2)) sN W ≤ σ.mem (rg+j*(W+2)+W) ∧
           lfBCO σ.mem (rg+j*(W+2)) sO W ≤ σ.mem (rg+j*(W+2)+W+1) <;>
        simp [hA, hB, this]
    · rw [hfr' y hy, h4 y hy]

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf, block C: the run test
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- `v41 := (side ? nr-orr : orr-nr)`, `v40 := v41+W`, clear `v30` unless `v40 = run`. -/
def lfCBlock : Stmt :=
  .ite (v 7 =' k 1) (.set 41 (v 23 -' v 24)) (.set 41 (v 24 -' v 23)) ;;
  .set 40 (v 41 +' v 13) ;;
  .ite (v 40 =' v 8) .skip (.set 30 (k 0))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfCBlock_iends {σ : State} {r : Set ℤ} {W : ℕ} {nr orr : ℤ} {w run : ℤ}
    (l7 : σ.loc 7 = w) (l8 : σ.loc 8 = run) (l13 : σ.loc 13 = W)
    (l23 : σ.loc 23 = nr) (l24 : σ.loc 24 = orr)
    (hn0 : 0 ≤ nr) (hn1 : nr ≤ W) (ho0 : 0 ≤ orr) (ho1 : orr ≤ W)
    (hWw : (W : ℤ) ≤ lim.word) (h2W : 2*(W : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word) :
    IEnds lim P d lfCBlock σ r 60 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 30 = (if (if w = 1 then nr-orr else orr-nr)+W = run then σ.loc 30 else 0) ∧
      ∀ y, (y < 30 ∨ 42 ≤ y) → σ'.loc y = σ.loc y := by
  unfold lfCBlock
  have hd : ∀ z : ℤ, z = nr-orr ∨ z = orr-nr → -(W:ℤ) ≤ z ∧ z ≤ W := by
    rintro z (rfl | rfl) <;> constructor <;> linarith
  refine IEnds.seq 30 (Q₁ := fun σ' r' => σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 41 = (if w = 1 then nr-orr else orr-nr) ∧ ∀ y, y ≠ 41 → σ'.loc y = σ.loc y) ?_ ?_ (by norm_num)
  · refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost])
    · intro hh
      have : w = 1 := by simpa [Cond.Holds, Expr.val, l7] using hh
      refine IEnds.set (by
        simp only [Expr.Safe, Expr.val, Op.eval, l23, l24, abs_le, true_and]
        and_intros <;> linarith) (reads_reg rfl) (by simp [Expr.cost]) ?_
      refine ⟨rfl, rfl, by simp [Expr.val, Op.eval, l23, l24, this], fun y hy => by simp [Function.update_apply, hy]⟩
    · intro hh
      have : w ≠ 1 := fun h => hh (by simp [Cond.Holds, Expr.val, l7, h])
      refine IEnds.set (by
        simp only [Expr.Safe, Expr.val, Op.eval, l23, l24, abs_le, true_and]
        and_intros <;> linarith) (reads_reg rfl) (by simp [Expr.cost]) ?_
      refine ⟨rfl, rfl, by simp [Expr.val, Op.eval, l23, l24, this], fun y hy => by simp [Function.update_apply, hy]⟩
  · rintro σ1 r1 ⟨hm1, hr1, h41, hfr1⟩
    subst r1
    have h13 : σ1.loc 13 = W := by rw [hfr1 13 (by omega), l13]
    have h8 : σ1.loc 8 = run := by rw [hfr1 8 (by omega), l8]
    have h30 : σ1.loc 30 = σ.loc 30 := hfr1 30 (by omega)
    obtain ⟨hz1, hz2⟩ := hd (if w = 1 then nr-orr else orr-nr) (by split <;> simp)
    refine IEnds.setAtThen' ((if w = 1 then nr-orr else orr-nr)+W) ?_ (by simp [Expr.val, Op.eval, h41, h13])
      (reads_reg rfl) (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, h41, h13, abs_le, true_and]
      and_intros <;> linarith
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost])
    · intro hh
      have : (if w = 1 then nr-orr else orr-nr)+W = run := by
        simpa [Cond.Holds, Expr.val, h8, Function.update_apply] using hh
      refine IEnds.skip ⟨by simpa using hm1, rfl, by simp [this, h30], fun y hy => ?_⟩
      show Function.update σ1.loc 40 _ y = _
      rw [Function.update_of_ne (by omega), hfr1 y (by omega)]
    · intro hh
      have : ¬ ((if w = 1 then nr-orr else orr-nr)+W = run) := fun h =>
        hh (by simpa [Cond.Holds, Expr.val, h8, Function.update_apply] using h)
      refine IEnds.set (by simp [Expr.Safe]; omega) (reads_reg rfl) (by simp [Expr.cost]) ?_
      refine ⟨by simpa using hm1, rfl, by simp [this], fun y hy => ?_⟩
      show Function.update (Function.update σ1.loc 40 _) 30 _ y = _
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hfr1 y (by omega)]

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf, block D (math): the partition point of a sorted table
-/

namespace APSPResearch
namespace Frontier

/-- The partition point of a strictly increasing table. -/
theorem lfD_partition (s : ℕ → ℤ) (B : ℕ) (hmono : ∀ i j, i < j → j < B → s i < s j) (mask : ℤ) :
    ∃ cnt ≤ B, (∀ j < cnt, s j ≤ mask) ∧ ∀ j, cnt ≤ j → j < B → mask < s j := by
  classical
  by_cases h : ∃ j < B, mask < s j
  · refine ⟨Nat.find h, (Nat.find_spec h).1.le, fun j hj => ?_, fun j hj hjB => ?_⟩
    · have := Nat.find_min h hj
      push_neg at this
      exact this (by have := (Nat.find_spec h).1; omega)
    · rcases hj.eq_or_lt with e | lt
      · rw [← e]; exact (Nat.find_spec h).2
      · exact lt_trans (Nat.find_spec h).2 (hmono _ _ lt hjB)
  · push_neg at h
    exact ⟨B, le_rfl, fun j hj => h j hj, fun j hj hjB => by omega⟩

/-- One step of the descent. -/
theorem lfD_step (s : ℕ → ℤ) (B cnt pos t : ℕ) (mask : ℤ) (hcnt : cnt ≤ B)
    (hlow : ∀ j < cnt, s j ≤ mask) (hhigh : ∀ j, cnt ≤ j → j < B → mask < s j)
    (hpos : pos ≤ cnt) (hcl : cnt < pos+2^(t+1)) :
    (if pos+2^t < B+1 ∧ s (pos+2^t-1) < mask+1 then pos+2^t else pos) ≤ cnt ∧
    cnt < (if pos+2^t < B+1 ∧ s (pos+2^t-1) < mask+1 then pos+2^t else pos)+2^t := by
  have h2 : 2^(t+1) = 2^t+2^t := by ring
  have hp : 0 < 2^t := by positivity
  split_ifs with h
  · obtain ⟨h1, h2'⟩ := h
    refine ⟨?_, by omega⟩
    by_contra hc
    have := hhigh (pos+2^t-1) (by omega) (by omega)
    linarith
  · refine ⟨hpos, ?_⟩
    rw [not_and_or] at h
    rcases h with h | h
    · omega
    · by_cases hc : cnt ≤ pos+2^t-1
      · omega
      · have := hlow (pos+2^t-1) (by omega)
        exact absurd (by linarith : s (pos+2^t-1) < mask+1) h

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf, block D: binary descent for the rank of the private mask
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- Descent over `t = W-u`, registers `3 = sc`, `4 = B`, `13 = W`, `14 = p2`, `25 = mask`,
`42 = pos`. -/
def lfDBody : Stmt :=
  .set 44 (v 13 -' v 43) ;; .set 46 (M (v 14 +' v 44)) ;; .set 45 (v 42 +' v 46) ;;
  .ite (v 45 <' (v 4 +' k 1))
    (.set 46 (M (v 3 +' v 45 -' k 1)) ;;
     .ite (v 46 <' (v 25 +' k 1)) (.set 42 (v 45)) .skip)
    .skip

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfDBody_iends {σ : State} {r : Set ℤ} {W sc B p2 pos u : ℕ} {mask : ℤ}
    (l3 : σ.loc 3 = sc) (l4 : σ.loc 4 = B) (l13 : σ.loc 13 = W) (l14 : σ.loc 14 = p2)
    (l25 : σ.loc 25 = mask) (l42 : σ.loc 42 = pos) (l43 : σ.loc 43 = u) (hu : u < W+1)
    (hP2 : σ.mem (p2+(W-u)) = ((2^(W-u) : ℕ) : ℤ))
    (hlP : ((p2+(W-u) : ℕ) : ℤ) ∈ r) (hsP : p2+(W-u) < lim.space)
    (hlS : ∀ j < B, ((sc+j : ℕ) : ℤ) ∈ r) (hsS : sc+B ≤ lim.space)
    (hpos : pos + 2^(W-u) ≤ 2^(W+2))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word)
    (hbig : ((2^(W+2) : ℕ) : ℤ) ≤ lim.word) (hmask : mask + 1 ≤ lim.word) (hmask0 : 0 ≤ mask)
    (hBw : (B : ℤ) + 1 ≤ lim.word) :
    IEnds lim P d lfDBody σ r 100 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 42 = ((if pos+2^(W-u) < B+1 ∧ σ.mem (sc+(pos+2^(W-u)-1)) < mask+1
        then pos+2^(W-u) else pos : ℕ) : ℤ) ∧ σ'.loc 43 = u ∧
      ∀ y, (y < 42 ∨ 47 ≤ y) → σ'.loc y = σ.loc y := by
  have hWu : (((W-u : ℕ)) : ℤ) = (W : ℤ) - u := by push_cast [Nat.cast_sub (by omega : u ≤ W)]; ring
  have hp2pos : (0:ℤ) < ((2^(W-u) : ℕ) : ℤ) := by positivity
  have hp2pos' : (0:ℤ) < 2^(W-u) := by positivity
  have hpos0 : (0:ℤ) ≤ pos := by positivity
  have hbig' : ((pos+2^(W-u) : ℕ) : ℤ) ≤ lim.word := by
    have : ((pos+2^(W-u) : ℕ) : ℤ) ≤ ((2^(W+2) : ℕ) : ℤ) := by exact_mod_cast hpos
    linarith
  have hbigc : ((pos : ℤ) + 2^(W-u)) ≤ lim.word := by push_cast at hbig'; exact hbig'
  have hWw : (W : ℤ) ≤ lim.word := by
    have : (W : ℤ) ≤ ((2^(W+2) : ℕ) : ℤ) := by
      have : W < 2^(W+2) := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast this.le
    linarith
  refine IEnds.setAtThen' ((W-u : ℕ) : ℤ) ?_ (by simp [Expr.val, Op.eval, l13, l43, hWu])
    (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, l13, l43, abs_le, true_and]
    and_intros <;> push_cast [Nat.cast_sub (by omega : u ≤ W)] <;> omega
  refine IEnds.loadSum (x := 46) (a := 14) (b := 44) (p2+(W-u))
    (by simp [Function.update_apply, l14] <;> (push_cast; ring)) hsP hsw hlP (by simp [Expr.cost]) ?_
  rw [hP2]
  refine IEnds.setAtThen' ((pos+2^(W-u) : ℕ) : ℤ) ?_
    (by simp [Expr.val, Op.eval, Function.update_apply, l42] <;> (push_cast; ring))
    (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
    simp [Function.update_apply, l42]
    and_intros <;> push_cast <;> linarith [hp2pos', hpos0]
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, Function.update_apply, l4, abs_le]; and_intros <;> omega)
    ⟨reads_reg rfl, ⟨reads_reg rfl, reads_reg rfl⟩⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost])
  · intro hc
    have hcB : pos+2^(W-u) < B+1 := by
      have : ((pos+2^(W-u) : ℕ) : ℤ) < (B : ℤ)+1 := by
        simpa [Cond.Holds, Expr.val, Op.eval, Function.update_apply, l4] using hc
      exact_mod_cast this
    have hA : pos+2^(W-u)-1 < B := by omega
    refine IEnds.loadSumSub1 (x := 46) (a := 3) (b := 45) (sc+(pos+2^(W-u)-1))
      (by simp [Function.update_apply, l3]; omega) (by omega) hsw (hlS _ hA) (by omega) (by simp [Expr.cost]) ?_
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, Function.update_apply, l25, abs_le]; and_intros <;> omega)
      ⟨reads_reg rfl, ⟨reads_reg rfl, reads_reg rfl⟩⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost])
    · intro hc2
      have h2 : σ.mem (sc+(pos+2^(W-u)-1)) < mask+1 := by
        simpa [Cond.Holds, Expr.val, Op.eval, Function.update_apply, l25] using hc2
      refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost]) ?_
      refine ⟨rfl, rfl, ?_, ?_, fun y hy => ?_⟩
      · simp [Expr.val, hcB, h2]
      · simp [Function.update_apply, l43]
      · simp only [Function.update_apply]; split_ifs <;> first | omega | rfl
    · intro hc2
      have h2 : ¬ σ.mem (sc+(pos+2^(W-u)-1)) < mask+1 := fun h => hc2 (by
        simpa [Cond.Holds, Expr.val, Op.eval, Function.update_apply, l25] using h)
      refine IEnds.skip ⟨rfl, rfl, ?_, ?_, fun y hy => ?_⟩
      · simp [h2, l42, Function.update_apply]
      · simp [Function.update_apply, l43]
      · simp only [Function.update_apply]; split_ifs <;> first | omega | rfl
  · intro hc
    have hcB : ¬ pos+2^(W-u) < B+1 := fun h => hc (by
      simpa [Cond.Holds, Expr.val, Op.eval, Function.update_apply, l4] using (by exact_mod_cast h : ((pos+2^(W-u) : ℕ) : ℤ) < (B : ℤ)+1))
    refine IEnds.skip ⟨rfl, rfl, ?_, ?_, fun y hy => ?_⟩
    · simp [hcB, l42, Function.update_apply]
    · simp [Function.update_apply, l43]
    · simp only [Function.update_apply]; split_ifs <;> first | omega | rfl

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf, block D: the descent loop and the membership test
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def lfDBlock : Stmt :=
  .set 49 (v 13 +' k 1) ;; .set 42 (k 0) ;; Stmt.for 43 (v 49) lfDBody ;;
  (.ite (v 42 <' k 1) (.set 30 (k 0))
    (.set 46 (M (v 3 +' v 42 -' k 1)) ;; .ite (v 46 =' v 25) .skip (.set 30 (k 0))) ;;
   .set 48 (v 42 -' k 1))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfDBlock_iends {σ : State} {r : Set ℤ} {W sc B p2 : ℕ} {mask : ℤ}
    (l3 : σ.loc 3 = sc) (l4 : σ.loc 4 = B) (l13 : σ.loc 13 = W) (l14 : σ.loc 14 = p2)
    (l25 : σ.loc 25 = mask) (hmask0 : 0 ≤ mask)
    (hP2 : ∀ t ≤ W, σ.mem (p2+t) = ((2^t : ℕ) : ℤ))
    (hlP : ∀ t ≤ W, ((p2+t : ℕ) : ℤ) ∈ r) (hsP : p2+W < lim.space)
    (hlS : ∀ j < B, ((sc+j : ℕ) : ℤ) ∈ r) (hsS : sc+B ≤ lim.space)
    (hB : B < 2^(W+1))
    (hmono : ∀ i j, i < j → j < B → σ.mem (sc+i) < σ.mem (sc+j))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word)
    (hbig : ((2^(W+2) : ℕ) : ℤ) ≤ lim.word) (hmaskw : mask + 1 ≤ lim.word) :
    IEnds lim P d lfDBlock σ r (200*W+400) fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ ∃ cnt ≤ B,
        (∀ j < cnt, σ.mem (sc+j) ≤ mask) ∧ (∀ j, cnt ≤ j → j < B → mask < σ.mem (sc+j)) ∧
        σ'.loc 30 = (if 1 ≤ cnt ∧ σ.mem (sc+(cnt-1)) = mask then σ.loc 30 else 0) ∧
        σ'.loc 48 = (cnt : ℤ) - 1 ∧ ∀ y, (y < 30 ∨ 50 ≤ y) → σ'.loc y = σ.loc y := by
  obtain ⟨cnt, hcB, hlow, hhigh⟩ := lfD_partition (fun j => σ.mem (sc+j)) B hmono mask
  have hb2 : (2:ℤ)^(W+2) ≤ lim.word := by exact_mod_cast hbig
  have hW0 : (0:ℤ) ≤ W := by positivity
  have hW1 : (W : ℤ) + 1 ≤ lim.word := by
    have : W+1 < 2^(W+2) := lt_of_lt_of_le (by have := @Nat.lt_two_pow_self (W+1); omega)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    have : ((W+1 : ℕ) : ℤ) ≤ ((2^(W+2) : ℕ) : ℤ) := by exact_mod_cast this.le
    push_cast at this; linarith [hb2]
  have hBw : (B : ℤ) + 1 ≤ lim.word := by
    have : B+1 ≤ 2^(W+2) := by
      have : 2^(W+1) ≤ 2^(W+2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have : ((B+1 : ℕ) : ℤ) ≤ ((2^(W+2) : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this; linarith [hb2]
  unfold lfDBlock
  refine IEnds.setAtThen' ((W : ℤ)+1) ?_ (by simp [Expr.val, Op.eval, l13]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, l13, abs_le, true_and]
    and_intros <;> push_cast <;> linarith [hW0]
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  obtain ⟨S0, hS0⟩ : ∃ S0, S0 = Function.update (Function.update σ.loc 49 ((W : ℤ)+1)) 42 0 := ⟨_, rfl⟩
  rw [← hS0]
  have s49 : S0 49 = (W : ℤ)+1 := by rw [hS0]; simp
  have s42 : S0 42 = 0 := by rw [hS0]; simp
  have sfr : ∀ y, y ≠ 42 → y ≠ 49 → S0 y = σ.loc y := by
    intro y h1 h2; rw [hS0]; simp [Function.update_apply, h1, h2]
  refine IEnds.seq ((W+1)*(1+100+7)+6) (IEnds.readLoop (lim := lim) (P := P) (d := d)
    (σ := ⟨S0, σ.mem⟩) (r := r) (i := 43) (kr := 49) (body := lfDBody) (n := W+1) (Tb := 100)
    (T := (W+1)*(1+100+7)+6)
    (fun u L => (∃ pos : ℕ, L 42 = pos ∧ pos ≤ cnt ∧ cnt < pos+2^(W+1-u)) ∧
      ∀ y, (y < 42 ∨ 47 ≤ y) → L y = S0 y)
    (by norm_num) ?_ ?_ ?_ (by push_cast; linarith) ?_ le_rfl) ?_ (by simp [Expr.cost]; omega)
  · rintro u L v ⟨⟨pos, h1, h2, h3⟩, h4⟩
    refine ⟨⟨pos, by simpa using h1, h2, h3⟩, fun y hy => ?_⟩
    simp only [Function.update_apply]
    split_ifs with h
    · omega
    · exact h4 y hy
  · rintro u L ⟨-, h4⟩
    rw [h4 49 (by omega), s49]; push_cast; ring
  · refine ⟨⟨0, by simp [s42], by omega, by simpa using lt_of_le_of_lt hcB hB⟩, fun y hy => rfl⟩
  · intro u hu σ' hm hu43 ⟨⟨pos, h1, h2, h3⟩, h4⟩
    have e3 : σ'.loc 3 = sc := by rw [h4 3 (by omega), sfr 3 (by omega) (by omega), l3]
    have e4 : σ'.loc 4 = B := by rw [h4 4 (by omega), sfr 4 (by omega) (by omega), l4]
    have e13 : σ'.loc 13 = W := by rw [h4 13 (by omega), sfr 13 (by omega) (by omega), l13]
    have e14 : σ'.loc 14 = p2 := by rw [h4 14 (by omega), sfr 14 (by omega) (by omega), l14]
    have e25 : σ'.loc 25 = mask := by rw [h4 25 (by omega), sfr 25 (by omega) (by omega), l25]
    have hm' : σ'.mem = σ.mem := hm
    have hWu : W+1-u = (W-u)+1 := by omega
    have hpow : 2^(W-u) ≤ 2^W := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpos : pos + 2^(W-u) ≤ 2^(W+2) := by
      have : cnt < 2^(W+1) := lt_of_le_of_lt hcB hB
      have : 2^(W+2) = 2^(W+1)+2^(W+1) := by ring
      have : 2^(W+1) = 2^W+2^W := by ring
      omega
    have := lfDBody_iends (P := P) (d := d) (σ := σ') (r := r) (W := W) (sc := sc) (B := B) (p2 := p2)
      (pos := pos) (u := u) (mask := mask) e3 e4 e13 e14 e25 h1 hu43 (by omega)
      (by rw [hm']; exact hP2 _ (by omega)) (hlP _ (by omega)) (by omega) hlS hsS hpos hsw hw64 hbig
      hmaskw hmask0 hBw
    refine this.mono (by omega) ?_
    rintro σ'' r'' ⟨hm'', hr'', h42, h43, hfr'⟩
    have hst := lfD_step (fun j => σ.mem (sc+j)) B cnt pos (W-u) mask hcB hlow hhigh h2
      (by rw [← hWu]; exact h3)
    rw [hm'] at h42
    refine ⟨by rw [hm'', hm'], hr'', h43, ⟨_, h42, hst.1, ?_⟩, fun y hy => ?_⟩
    · have : W+1-(u+1) = W-u := by omega
      rw [this]; exact hst.2
    · rw [hfr' y (by omega), h4 y hy]
  · rintro σ2 r2 ⟨hm2, hr2, hi2, ⟨pos, h1, h2, h3⟩, h4⟩
    subst r2
    have hcn : pos = cnt := by simp at h3; omega
    subst hcn
    have hm2' : σ2.mem = σ.mem := hm2
    have g3 : σ2.loc 3 = sc := by rw [h4 3 (by omega), sfr 3 (by omega) (by omega), l3]
    have g25 : σ2.loc 25 = mask := by rw [h4 25 (by omega), sfr 25 (by omega) (by omega), l25]
    have g30 : σ2.loc 30 = σ.loc 30 := by rw [h4 30 (by omega), sfr 30 (by omega) (by omega)]
    have hfrm : ∀ y, (y < 30 ∨ 50 ≤ y) → σ2.loc y = σ.loc y := fun y hy => by
      rw [h4 y (by omega), sfr y (by omega) (by omega)]
    refine IEnds.seq 40 (Q₁ := fun σ' r' => σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 30 = (if 1 ≤ pos ∧ σ.mem (sc+(pos-1)) = mask then σ.loc 30 else 0) ∧
      σ'.loc 42 = pos ∧ σ'.loc 3 = sc ∧ ∀ y, (y < 30 ∨ 50 ≤ y) → σ'.loc y = σ.loc y) ?_ ?_
      (by simp [Expr.cost]; omega)
    · refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
        (by simp [Cond.cost])
      · intro hc
        have hp0 : pos < 1 := by
          have : (pos : ℤ) < 1 := by simpa [Cond.Holds, Expr.val, h1] using hc
          exact_mod_cast this
        refine IEnds.set (by simp [Expr.Safe]; omega) (reads_reg rfl) (by simp [Expr.cost]) ?_
        refine ⟨by simpa using hm2', rfl, by simp [hp0], by simp [Function.update_apply, h1], by simp [Function.update_apply, g3], fun y hy => ?_⟩
        simp only [Function.update_apply]
        split_ifs <;> first | omega | exact hfrm y hy
      · intro hc
        have hp1 : 1 ≤ pos := by
          by_contra hh
          exact hc (by simp [Cond.Holds, Expr.val, h1]; omega)
        have hpB : pos - 1 < B := by omega
        refine IEnds.loadSumSub1 (x := 46) (a := 3) (b := 42) (sc+(pos-1))
          (by simp [g3, h1]; omega) (by omega) hsw (hlS _ hpB) (by omega) (by simp [Expr.cost]) ?_
        refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
          (by simp [Cond.cost])
        · intro hc2
          have hq : σ.mem (sc+(pos-1)) = mask := by
            simpa [Cond.Holds, Expr.val, Function.update_apply, hm2', g25] using hc2
          refine IEnds.skip ⟨by simpa using hm2', rfl, by simp [hp1, hq, g30], by simp [Function.update_apply, h1],
            by simp [Function.update_apply, g3], fun y hy => ?_⟩
          simp only [Function.update_apply]
          split_ifs <;> first | omega | exact hfrm y hy
        · intro hc2
          have hq : σ.mem (sc+(pos-1)) ≠ mask := fun h => hc2 (by
            simpa [Cond.Holds, Expr.val, Function.update_apply, hm2', g25] using h)
          refine IEnds.set (by simp [Expr.Safe]; omega) (reads_reg rfl) (by simp [Expr.cost]) ?_
          refine ⟨by simpa using hm2', rfl, by simp [hq], by simp [Function.update_apply, h1],
            by simp [Function.update_apply, g3], fun y hy => ?_⟩
          simp only [Function.update_apply]
          split_ifs <;> first | omega | exact hfrm y hy
    · rintro σ3 r3 ⟨hm3, hr3, h30, h42, h3, hfr3⟩
      subst r3
      refine IEnds.set (by
          have : (pos : ℤ) ≤ B := by exact_mod_cast hcB
          simp only [Expr.Safe, Expr.val, Op.eval, h42, abs_le, true_and]
          push_cast; and_intros <;> linarith)
        (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
      refine ⟨hm3, rfl, pos, hcB, hlow, hhigh, ?_, ?_, fun y hy => ?_⟩
      · simpa [Function.update_apply] using h30
      · simp [Expr.val, Op.eval, h42]
      · simp only [Function.update_apply]
        split_ifs <;> first | omega | exact hfr3 y hy

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf, block E: the normal bits of the outer sites
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- Registers `1 = M`, `2 = k`, `14 = p2`, `15 = pn`, `20 = sN`; writes `50`, temporaries
`51..54` (`51` is the loop variable). -/
def lfEBody : Stmt :=
  .set 54 (v 1 +' v 51) ;; .set 52 (M (v 15 +' v 54)) ;; .set 53 (M (v 20 +' v 52)) ;;
  .ite (v 53 =' k 1) (.set 54 (M (v 14 +' v 51)) ;; .set 50 (v 50 +' v 54)) .skip

def lfEBlock : Stmt := .set 50 (k 0) ;; Stmt.for 51 (v 2) lfEBody

/-- The binary index of the normal bits of the first `j` outer sites. -/
def lfESum (μ : ℕ → ℤ) (sN pn M j : ℕ) : ℤ :=
  ∑ jj ∈ Finset.range j, if μ (sN+(μ (pn+M+jj)).toNat) = 1 then ((2^jj : ℕ) : ℤ) else 0



section

variable {lim : Limits} {P : Program} {d : ℕ}



end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf, block F: the middle addresses (shifted and unshifted)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- Registers `1 = M`, `7 = w`, `14 = p2`, `17 = sv`, `22 = sB`, `67 = sB+M`, `68 = sv+M`;
writes `55 = wi1`, `56 = wi2`, `57 = wg` and the temporaries `58..66` (`58` is the loop variable). -/
def lfFBody : Stmt :=
  .set 59 (M (v 22 +' v 58)) ;; .set 60 (M (v 67 +' v 58)) ;;
  .ite (v 7 =' k 1) (.set 61 (v 60) ;; .set 62 (v 59)) (.set 61 (v 59) ;; .set 62 (v 60)) ;;
  .set 63 (M (v 17 +' v 58)) ;; .set 64 (M (v 68 +' v 58)) ;; .set 65 (M (v 14 +' v 58)) ;;
  .set 55 (v 55 +' (v 61 +' v 63 -' k 2 *' v 61 *' v 63) *' v 65) ;;
  .set 56 (v 56 +' (v 62 +' v 64 -' k 2 *' v 62 *' v 64) *' v 65) ;;
  .set 57 (v 57 +' v 59 *' v 65)

def lfFBlock : Stmt :=
  .set 55 (k 0) ;; .set 56 (k 0) ;; .set 57 (k 0) ;;
  .set 67 (v 22 +' v 1) ;; .set 68 (v 17 +' v 1) ;; Stmt.for 58 (v 1) lfFBody

/-- The xor of two `0/1` words. -/
def lfXor (a b : ℤ) : ℤ := a+b-2*a*b

theorem lfXor_bit {a b : ℤ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    lfXor a b = 0 ∨ lfXor a b = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [lfXor]

/-- The first half index: shifted `h.1`. -/
def lfFSum1 (μ : ℕ → ℤ) (side : Bool) (sB sv M j : ℕ) : ℤ :=
  ∑ q ∈ Finset.range j, lfXor (if side then μ (sB+M+q) else μ (sB+q)) (μ (sv+q)) * ((2^q : ℕ) : ℤ)
def lfFSum2 (μ : ℕ → ℤ) (side : Bool) (sB sv M j : ℕ) : ℤ :=
  ∑ q ∈ Finset.range j, lfXor (if side then μ (sB+q) else μ (sB+M+q)) (μ (sv+M+q)) * ((2^q : ℕ) : ℤ)
def lfFSumG (μ : ℕ → ℤ) (sB j : ℕ) : ℤ :=
  ∑ q ∈ Finset.range j, μ (sB+q) * ((2^q : ℕ) : ℤ)

theorem lfF_bounds {f : ℕ → ℤ} (j : ℕ) (hf : ∀ q < j, f q = 0 ∨ f q = 1) :
    0 ≤ ∑ q ∈ Finset.range j, f q * ((2^q : ℕ) : ℤ) ∧
    ∑ q ∈ Finset.range j, f q * ((2^q : ℕ) : ℤ) ≤ ((2^j : ℕ) : ℤ) - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ih := ih (fun q hq => hf q (by omega))
    rw [Finset.sum_range_succ, pow_succ]
    push_cast at ih ⊢
    have hp := pow_pos (show (0:ℤ) < 2 by norm_num) j
    rcases hf j (by omega) with h | h <;> rw [h] <;> constructor <;> linarith [ih.1, ih.2]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfFBody_iends {σ : State} {r : Set ℤ} {M p2 sv sB q : ℕ} {w : ℤ}
    (l1 : σ.loc 1 = M) (l7 : σ.loc 7 = w) (l14 : σ.loc 14 = p2) (l17 : σ.loc 17 = sv)
    (l22 : σ.loc 22 = sB) (l58 : σ.loc 58 = q) (l67 : σ.loc 67 = ((sB+M : ℕ) : ℤ))
    (l68 : σ.loc 68 = ((sv+M : ℕ) : ℤ)) (hq : q < M)
    (hbits : ∀ q' < M, (σ.mem (sB+q') = 0 ∨ σ.mem (sB+q') = 1) ∧
      (σ.mem (sB+M+q') = 0 ∨ σ.mem (sB+M+q') = 1) ∧ (σ.mem (sv+q') = 0 ∨ σ.mem (sv+q') = 1) ∧
      (σ.mem (sv+M+q') = 0 ∨ σ.mem (sv+M+q') = 1))
    (hP2 : σ.mem (p2+q) = ((2^q : ℕ) : ℤ))
    (hlA : ((sB+q : ℕ) : ℤ) ∈ r) (hlB : ((sB+M+q : ℕ) : ℤ) ∈ r) (hlS1 : ((sv+q : ℕ) : ℤ) ∈ r)
    (hlS2 : ((sv+M+q : ℕ) : ℤ) ∈ r) (hlP : ((p2+q : ℕ) : ℤ) ∈ r)
    (hsA : sB+q < lim.space) (hsB : sB+M+q < lim.space) (hsS1 : sv+q < lim.space)
    (hsS2 : sv+M+q < lim.space) (hsP : p2+q < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word)
    (hbig : ((2^M : ℕ) : ℤ) ≤ lim.word)
    {n1 n2 n3 : ℤ} (hn1 : n1 = lfFSum1 σ.mem (decide (w = 1)) sB sv M q)
    (hn2 : n2 = lfFSum2 σ.mem (decide (w = 1)) sB sv M q) (hn3 : n3 = lfFSumG σ.mem sB q)
    (l55 : σ.loc 55 = n1) (l56 : σ.loc 56 = n2) (l57 : σ.loc 57 = n3) :
    IEnds lim P d lfFBody σ r 200 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 58 = q ∧
      σ'.loc 55 = lfFSum1 σ.mem (decide (w = 1)) sB sv M (q+1) ∧
      σ'.loc 56 = lfFSum2 σ.mem (decide (w = 1)) sB sv M (q+1) ∧
      σ'.loc 57 = lfFSumG σ.mem sB (q+1) ∧
      ∀ y, (y < 55 ∨ 67 ≤ y) → σ'.loc y = σ.loc y := by
  obtain ⟨hA, hB, hS1, hS2⟩ := hbits q hq
  have hb2 : (2:ℤ)^M ≤ lim.word := by exact_mod_cast hbig
  have hpq : (2:ℤ)^q + 2^q ≤ 2^M := by
    have : 2^(q+1) ≤ 2^M := Nat.pow_le_pow_right (by norm_num) hq
    have : ((2^(q+1) : ℕ) : ℤ) ≤ ((2^M : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this; linarith [pow_succ (2:ℤ) q]
  have hpos : (0:ℤ) < 2^q := by positivity
  -- bounds on the accumulators
  have bnd1 := lfF_bounds (f := fun q' => lfXor (if decide (w = 1) = true then σ.mem (sB+M+q') else σ.mem (sB+q')) (σ.mem (sv+q'))) q
    (fun q' hq' => by
      obtain ⟨a1, a2, a3, a4⟩ := hbits q' (by omega)
      exact lfXor_bit (by split <;> assumption) a3)
  have bnd2 := lfF_bounds (f := fun q' => lfXor (if decide (w = 1) = true then σ.mem (sB+q') else σ.mem (sB+M+q')) (σ.mem (sv+M+q'))) q
    (fun q' hq' => by
      obtain ⟨a1, a2, a3, a4⟩ := hbits q' (by omega)
      exact lfXor_bit (by split <;> assumption) a4)
  have bnd3 := lfF_bounds (f := fun q' => σ.mem (sB+q')) q (fun q' hq' => (hbits q' (by omega)).1)
  have e1 : lfFSum1 σ.mem (decide (w = 1)) sB sv M q = ∑ q' ∈ Finset.range q,
      lfXor (if decide (w = 1) = true then σ.mem (sB+M+q') else σ.mem (sB+q')) (σ.mem (sv+q')) * ((2^q' : ℕ) : ℤ) := rfl
  have e2 : lfFSum2 σ.mem (decide (w = 1)) sB sv M q = ∑ q' ∈ Finset.range q,
      lfXor (if decide (w = 1) = true then σ.mem (sB+q') else σ.mem (sB+M+q')) (σ.mem (sv+M+q')) * ((2^q' : ℕ) : ℤ) := rfl
  have e3 : lfFSumG σ.mem sB q = ∑ q' ∈ Finset.range q, σ.mem (sB+q') * ((2^q' : ℕ) : ℤ) := rfl
  rw [e1] at hn1; rw [e2] at hn2; rw [e3] at hn3
  rw [← hn1] at bnd1; rw [← hn2] at bnd2; rw [← hn3] at bnd3
  push_cast at bnd1 bnd2 bnd3
  have hq0 : (0:ℤ) ≤ q := by positivity
  have hM : (M : ℤ) ≤ lim.word := by
    have : M < 2^M := Nat.lt_two_pow_self
    have : (M : ℤ) ≤ 2^M := by exact_mod_cast this.le
    linarith
  unfold lfFBody
  refine IEnds.loadSum (x := 59) (a := 22) (b := 58) (sB+q) (by rw [l22,l58]; push_cast; ring) hsA hsw hlA
    (by simp [Expr.cost]) ?_
  refine IEnds.loadSum (x := 60) (a := 67) (b := 58) (sB+M+q)
    (by simp [Function.update_apply, l67, l58] <;> (push_cast; ring)) hsB hsw hlB (by simp [Expr.cost]) ?_
  refine IEnds.seq 20 (Q₁ := fun σ' r' => σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 59 = σ.mem (sB+q) ∧ σ'.loc 60 = σ.mem (sB+M+q) ∧
      σ'.loc 61 = (if decide (w = 1) = true then σ.mem (sB+M+q) else σ.mem (sB+q)) ∧
      σ'.loc 62 = (if decide (w = 1) = true then σ.mem (sB+q) else σ.mem (sB+M+q)) ∧
      ∀ y, (y < 59 ∨ 63 ≤ y) → σ'.loc y = σ.loc y) ?_ ?_ (by simp [Expr.cost])
  · refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost])
    · intro hc
      have hw1 : w = 1 := by simpa [Cond.Holds, Expr.val, Function.update_apply, l7] using hc
      refine IEnds.setAtThen' (σ.mem (sB+M+q)) (by simp [Expr.Safe]) (by simp [Expr.val, Function.update_apply])
        (reads_reg rfl) (by simp [Expr.cost]) ?_
      refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost]) ?_
      refine ⟨rfl, rfl, by simp [Function.update_apply], by simp [Function.update_apply],
        by simp [Function.update_apply, hw1], by simp [Expr.val, Function.update_apply, hw1], fun y hy => ?_⟩
      simp only [Function.update_apply]; split_ifs <;> first | omega | rfl
    · intro hc
      have hw1 : ¬ w = 1 := fun h => hc (by simp [Cond.Holds, Expr.val, Function.update_apply, l7, h])
      refine IEnds.setAtThen' (σ.mem (sB+q)) (by simp [Expr.Safe]) (by simp [Expr.val, Function.update_apply])
        (reads_reg rfl) (by simp [Expr.cost]) ?_
      refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost]) ?_
      refine ⟨rfl, rfl, by simp [Function.update_apply], by simp [Function.update_apply],
        by simp [Function.update_apply, hw1], by simp [Expr.val, Function.update_apply, hw1], fun y hy => ?_⟩
      simp only [Function.update_apply]; split_ifs <;> first | omega | rfl
  rintro σ3 r3 ⟨hm3, hr3, h59, h60, h61, h62, hfr3⟩
  subst r3
  have hm3' : σ3.mem = σ.mem := hm3
  refine IEnds.loadSum (x := 63) (a := 17) (b := 58) (sv+q)
    (by rw [hfr3 17 (by omega), hfr3 58 (by omega), l17, l58]; push_cast; ring) hsS1 hsw hlS1
    (by simp [Expr.cost]) ?_
  refine IEnds.loadSum (x := 64) (a := 68) (b := 58) (sv+M+q)
    (by simp [Function.update_apply, hfr3 68 (by omega), hfr3 58 (by omega), l68, l58] <;> (push_cast; ring))
    hsS2 hsw hlS2 (by simp [Expr.cost]) ?_
  refine IEnds.loadSum (x := 65) (a := 14) (b := 58) (p2+q)
    (by simp [Function.update_apply, hfr3 14 (by omega), hfr3 58 (by omega), l14, l58] <;> (push_cast; ring))
    hsP hsw hlP (by simp [Expr.cost]) ?_
  have hh1 : (if decide (w = 1) = true then σ.mem (sB+M+q) else σ.mem (sB+q)) = 0 ∨
      (if decide (w = 1) = true then σ.mem (sB+M+q) else σ.mem (sB+q)) = 1 := by
    split <;> assumption
  have hh2 : (if decide (w = 1) = true then σ.mem (sB+q) else σ.mem (sB+M+q)) = 0 ∨
      (if decide (w = 1) = true then σ.mem (sB+q) else σ.mem (sB+M+q)) = 1 := by
    split <;> assumption
  obtain ⟨b1, b1'⟩ := bnd1
  obtain ⟨b2, b2'⟩ := bnd2
  obtain ⟨b3, b3'⟩ := bnd3
  have gsub : ∀ c1 c2 : ℤ, (c1 = 0 ∨ c1 = 1) → (c2 = 0 ∨ c2 = 1) → lfXor c1 c2 = c1 + c2 - 2*c1*c2 := fun _ _ _ _ => rfl
  generalize hH1 : (if decide (w = 1) = true then σ.mem (sB+M+q) else σ.mem (sB+q)) = H1 at *
  generalize hH2 : (if decide (w = 1) = true then σ.mem (sB+q) else σ.mem (sB+M+q)) = H2 at *
  have f55 : σ3.loc 55 = n1 := by rw [hfr3 55 (by omega), l55]
  have f56 : σ3.loc 56 = n2 := by rw [hfr3 56 (by omega), l56]
  have f57 : σ3.loc 57 = n3 := by rw [hfr3 57 (by omega), l57]
  have hS1' : σ3.mem (sv+q) = 0 ∨ σ3.mem (sv+q) = 1 := by rw [hm3']; exact hS1
  have hS2' : σ3.mem (sv+M+q) = 0 ∨ σ3.mem (sv+M+q) = 1 := by rw [hm3']; exact hS2
  have hP2' : σ3.mem (p2+q) = 2^q := by rw [hm3']; exact_mod_cast hP2
  have hA' : σ3.mem (sB+q) = 0 ∨ σ3.mem (sB+q) = 1 := by rw [hm3']; exact hA
  have hn3' : σ3.loc 59 = σ.mem (sB+q) := h59
  refine IEnds.setAtThen' (n1 + (H1 + σ.mem (sv+q) - 2*H1*σ.mem (sv+q)) * 2^q) ?_ ?_ (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
    simp [Function.update_apply, f55, h61, hm3', hP2']
    rcases hh1 with h | h <;> rcases hS1 with h' | h' <;> rw [h, h'] <;> norm_num <;>
      and_intros <;> linarith [hpos, b1, b1', hb2, hpq, hw64]
  · simp [Expr.val, Op.eval, Function.update_apply, f55, h61, hm3', hP2']
  have f64 : σ3.loc 64 = σ3.loc 64 := rfl
  refine IEnds.setAtThen' (n2 + (H2 + σ.mem (sv+M+q) - 2*H2*σ.mem (sv+M+q)) * 2^q) ?_ ?_ (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
    simp [Function.update_apply, f56, h62, hm3', hP2']
    rcases hh2 with h | h <;> rcases hS2 with h' | h' <;> rw [h, h'] <;> norm_num <;>
      and_intros <;> linarith [hpos, b2, b2', hb2, hpq, hw64]
  · simp [Expr.val, Op.eval, Function.update_apply, f56, h62, hm3', hP2']
  refine IEnds.set (e := v 57 +' v 59 *' v 65) (x := 57) ?_ (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
    simp [Function.update_apply, f57, h59, hm3', hP2']
    rcases hA with h | h <;> rw [h] <;> norm_num <;>
      and_intros <;> linarith [hpos, b3, b3', hb2, hpq, hw64]
  have s1 : lfFSum1 σ.mem (decide (w = 1)) sB sv M (q+1) =
      n1 + (H1 + σ.mem (sv+q) - 2*H1*σ.mem (sv+q)) * 2^q := by
    unfold lfFSum1; rw [Finset.sum_range_succ, ← hn1, hH1]; simp [lfXor]
  have s2 : lfFSum2 σ.mem (decide (w = 1)) sB sv M (q+1) =
      n2 + (H2 + σ.mem (sv+M+q) - 2*H2*σ.mem (sv+M+q)) * 2^q := by
    unfold lfFSum2; rw [Finset.sum_range_succ, ← hn2, hH2]; simp [lfXor]
  have s3 : lfFSumG σ.mem sB (q+1) = n3 + σ.mem (sB+q) * 2^q := by
    unfold lfFSumG; rw [Finset.sum_range_succ, ← hn3]; simp
  refine ⟨by simp [hm3'], rfl, by simp [Function.update_apply, hfr3 58 (by omega), l58], ?_, ?_, ?_, fun y hy => ?_⟩
  · simp [Function.update_apply, s1]
  · simp [Function.update_apply, s2]
  · simp [Function.update_apply, s3, f57, h59, hm3', hP2']
  · simp only [Function.update_apply]; split_ifs <;> first | omega | (rw [hfr3 y (by omega)])

end

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfFBlock_iends {σ : State} {r : Set ℤ} {M p2 sv sB : ℕ} {w : ℤ}
    (l1 : σ.loc 1 = M) (l7 : σ.loc 7 = w) (l14 : σ.loc 14 = p2) (l17 : σ.loc 17 = sv)
    (l22 : σ.loc 22 = sB)
    (hbits : ∀ q' < M, (σ.mem (sB+q') = 0 ∨ σ.mem (sB+q') = 1) ∧
      (σ.mem (sB+M+q') = 0 ∨ σ.mem (sB+M+q') = 1) ∧ (σ.mem (sv+q') = 0 ∨ σ.mem (sv+q') = 1) ∧
      (σ.mem (sv+M+q') = 0 ∨ σ.mem (sv+M+q') = 1))
    (hP2 : ∀ q < M, σ.mem (p2+q) = ((2^q : ℕ) : ℤ))
    (hlA : ∀ q < M, ((sB+q : ℕ) : ℤ) ∈ r) (hlB : ∀ q < M, ((sB+M+q : ℕ) : ℤ) ∈ r)
    (hlS1 : ∀ q < M, ((sv+q : ℕ) : ℤ) ∈ r) (hlS2 : ∀ q < M, ((sv+M+q : ℕ) : ℤ) ∈ r)
    (hlP : ∀ q < M, ((p2+q : ℕ) : ℤ) ∈ r)
    (hsA : ∀ q < M, sB+q < lim.space) (hsB : ∀ q < M, sB+M+q < lim.space)
    (hsS1 : ∀ q < M, sv+q < lim.space) (hsS2 : ∀ q < M, sv+M+q < lim.space)
    (hsP : ∀ q < M, p2+q < lim.space) (hsM : sB+M ≤ lim.space) (hsvM : sv+M ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word)
    (hbig : ((2^M : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d lfFBlock σ r (250*M+60) fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 55 = lfFSum1 σ.mem (decide (w = 1)) sB sv M M ∧
      σ'.loc 56 = lfFSum2 σ.mem (decide (w = 1)) sB sv M M ∧
      σ'.loc 57 = lfFSumG σ.mem sB M ∧ ∀ y, (y < 55 ∨ 69 ≤ y) → σ'.loc y = σ.loc y := by
  have hMw : (M : ℤ) ≤ lim.word := by
    have : M < 2^M := Nat.lt_two_pow_self
    have : (M : ℤ) ≤ ((2^M : ℕ) : ℤ) := by exact_mod_cast this.le
    linarith
  have hMs : ((sB+M : ℕ) : ℤ) ≤ lim.word := by
    have : ((sB+M : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsM
    linarith
  have hvM : ((sv+M : ℕ) : ℤ) ≤ lim.word := by
    have : ((sv+M : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsvM
    linarith
  unfold lfFBlock
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  refine IEnds.setAtThen' ((sB+M : ℕ) : ℤ) (by simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, l22, l1, abs_le] <;> (push_cast at hMs ⊢; and_intros <;> linarith [(by positivity : (0:ℤ) ≤ sB), (by positivity : (0:ℤ) ≤ M)]))
    (by simp [Expr.val, Op.eval, Function.update_apply, l22, l1]) (reads_reg rfl) (by simp [Expr.cost]) ?_
  refine IEnds.setAtThen' ((sv+M : ℕ) : ℤ) (by simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, l17, l1, abs_le] <;> (push_cast at hvM ⊢; and_intros <;> linarith [(by positivity : (0:ℤ) ≤ sv), (by positivity : (0:ℤ) ≤ M)]))
    (by simp [Expr.val, Op.eval, Function.update_apply, l17, l1]) (reads_reg rfl) (by simp [Expr.cost]) ?_
  obtain ⟨S0, hS0⟩ : ∃ S0, S0 = Function.update (Function.update (Function.update (Function.update
    (Function.update σ.loc 55 0) 56 0) 57 0) 67 ((sB+M : ℕ) : ℤ)) 68 ((sv+M : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hS0]
  have sfr : ∀ y, (y < 55 ∨ 69 ≤ y) → S0 y = σ.loc y := by
    intro y hy; rw [hS0]; simp only [Function.update_apply]; split_ifs <;> first | omega | rfl
  have s55 : S0 55 = 0 := by rw [hS0]; simp
  have s56 : S0 56 = 0 := by rw [hS0]; simp
  have s57 : S0 57 = 0 := by rw [hS0]; simp
  have s67 : S0 67 = ((sB+M : ℕ) : ℤ) := by rw [hS0]; simp
  have s68 : S0 68 = ((sv+M : ℕ) : ℤ) := by rw [hS0]; simp
  have key := IEnds.readLoop (lim := lim) (P := P) (d := d)
    (σ := ⟨S0, σ.mem⟩) (r := r) (i := 58) (kr := 1) (body := lfFBody) (n := M) (Tb := 200)
    (T := M*(1+200+7)+6)
    (fun j L => L 55 = lfFSum1 σ.mem (decide (w = 1)) sB sv M j ∧
      L 56 = lfFSum2 σ.mem (decide (w = 1)) sB sv M j ∧ L 57 = lfFSumG σ.mem sB j ∧
      ∀ y, (y < 55 ∨ 67 ≤ y) → L y = S0 y)
    (by norm_num) ?_ ?_ ?_ hMw ?_ le_rfl
  · refine key.mono (by simp [Expr.cost]; omega) ?_
    rintro σ' r' ⟨hm, hr, hi, h55, h56, h57, hfr⟩
    refine ⟨hm, hr, h55, h56, h57, fun y hy => ?_⟩
    rw [hfr y (by omega), sfr y hy]
  · rintro j L v ⟨h1, h2, h3, h4⟩
    refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, fun y hy => ?_⟩
    simp only [Function.update_apply]
    split_ifs with h
    · omega
    · exact h4 y hy
  · rintro j L ⟨-, -, -, h4⟩
    rw [h4 1 (by omega), sfr 1 (by omega), l1]
  · refine ⟨by simp [lfFSum1, s55], by simp [lfFSum2, s56], by simp [lfFSumG, s57], fun y hy => rfl⟩
  · intro j hj σ' hm hj58 ⟨h1, h2, h3, h4⟩
    have hm' : σ'.mem = σ.mem := hm
    have e1 : σ'.loc 1 = M := by rw [h4 1 (by omega), sfr 1 (by omega), l1]
    have e7 : σ'.loc 7 = w := by rw [h4 7 (by omega), sfr 7 (by omega), l7]
    have e14 : σ'.loc 14 = p2 := by rw [h4 14 (by omega), sfr 14 (by omega), l14]
    have e17 : σ'.loc 17 = sv := by rw [h4 17 (by omega), sfr 17 (by omega), l17]
    have e22 : σ'.loc 22 = sB := by rw [h4 22 (by omega), sfr 22 (by omega), l22]
    have e67 : σ'.loc 67 = ((sB+M : ℕ) : ℤ) := by rw [h4 67 (by omega), s67]
    have e68 : σ'.loc 68 = ((sv+M : ℕ) : ℤ) := by rw [h4 68 (by omega), s68]
    have := lfFBody_iends (P := P) (d := d) (σ := σ') (r := r) (M := M) (p2 := p2) (sv := sv) (sB := sB)
      (q := j) (w := w) e1 e7 e14 e17 e22 hj58 e67 e68 hj (by rw [hm']; exact hbits) (by rw [hm']; exact hP2 j hj)
      (hlA j hj) (hlB j hj) (hlS1 j hj) (hlS2 j hj) (hlP j hj) (hsA j hj) (hsB j hj) (hsS1 j hj)
      (hsS2 j hj) (hsP j hj) hsw hw64 hbig (n1 := σ'.loc 55) (n2 := σ'.loc 56) (n3 := σ'.loc 57)
      (by rw [h1, hm']) (by rw [h2, hm']) (by rw [h3, hm']) rfl rfl rfl
    refine this.mono (by omega) ?_
    rintro σ'' r'' ⟨hm'', hr'', hj'', h55, h56, h57, hfr'⟩
    refine ⟨by rw [hm'', hm'], hr'', hj'', by rw [h55, hm'], by rw [h56, hm'], by rw [h57, hm'], fun y hy => ?_⟩
    rw [hfr' y (by omega), h4 y hy]

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf, block Q: the frequency index of the opposite bits
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- Registers `1 = M`, `2 = k`, `14 = p2`, `22 = sB`; `69 = sB+2M`; writes `72`; `70` loop. -/
def lfQBody : Stmt :=
  .set 73 (M (v 69 +' v 70)) ;; .set 71 (M (v 14 +' v 70)) ;; .set 72 (v 72 +' v 73 *' v 71)

def lfQBlock : Stmt :=
  .set 72 (k 0) ;; .set 69 (v 22 +' v 1 +' v 1) ;; Stmt.for 70 (v 2) lfQBody

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfQBody_iends {σ : State} {r : Set ℤ} {W k p2 base q : ℕ}
    (l14 : σ.loc 14 = p2) (l69 : σ.loc 69 = base) (l70 : σ.loc 70 = q) (hq : q < k) (hkW : k ≤ W)
    (hbits : ∀ q' < k, σ.mem (base+q') = 0 ∨ σ.mem (base+q') = 1) (hP2 : σ.mem (p2+q) = ((2^q : ℕ) : ℤ))
    (hlA : ((base+q : ℕ) : ℤ) ∈ r) (hlP : ((p2+q : ℕ) : ℤ) ∈ r)
    (hsA : base+q < lim.space) (hsP : p2+q < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word)
    (hbig : ((2^W : ℕ) : ℤ) ≤ lim.word)
    {n : ℤ} (hn : n = lfFSumG σ.mem base q) (l72 : σ.loc 72 = n) :
    IEnds lim P d lfQBody σ r 60 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 70 = q ∧ σ'.loc 72 = lfFSumG σ.mem base (q+1) ∧
      ∀ y, (y < 71 ∨ 74 ≤ y) → σ'.loc y = σ.loc y := by
  have hA := hbits q hq
  have hb := lfF_bounds (f := fun q' => σ.mem (base+q')) q (fun q' hq' => hbits q' (by omega))
  have e3 : lfFSumG σ.mem base q = ∑ q' ∈ Finset.range q, σ.mem (base+q') * ((2^q' : ℕ) : ℤ) := rfl
  rw [e3] at hn
  rw [← hn] at hb
  obtain ⟨hb0, hb1⟩ := hb
  push_cast at hb1
  have hb2 : (2:ℤ)^W ≤ lim.word := by exact_mod_cast hbig
  have hpq : (2:ℤ)^q + 2^q ≤ 2^W := by
    have : 2^(q+1) ≤ 2^W := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : ((2^(q+1) : ℕ) : ℤ) ≤ ((2^W : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this; linarith [pow_succ (2:ℤ) q]
  have hpos : (0:ℤ) < 2^q := by positivity
  refine IEnds.loadSum (x := 73) (a := 69) (b := 70) (base+q) (by rw [l69, l70]; push_cast; ring) hsA hsw hlA
    (by simp [Expr.cost]) ?_
  refine IEnds.loadSum (x := 71) (a := 14) (b := 70) (p2+q)
    (by simp [Function.update_apply, l14, l70] <;> (push_cast; ring)) hsP hsw hlP (by simp [Expr.cost]) ?_
  refine IEnds.set (e := v 72 +' v 73 *' v 71) (x := 72) ?_ (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
    simp [Function.update_apply, l72, hP2]
    rcases hA with h | h <;> rw [h] <;> norm_num <;> and_intros <;> linarith [hpos, hb0, hb1, hb2, hpq, hw64]
  · have s3 : lfFSumG σ.mem base (q+1) = n + σ.mem (base+q) * 2^q := by
      unfold lfFSumG; rw [Finset.sum_range_succ, ← hn]; simp
    refine ⟨rfl, rfl, by simp [Function.update_apply, l70], ?_, fun y hy => ?_⟩
    · simp [Function.update_apply, l72, hP2, s3]
    · simp only [Function.update_apply]; split_ifs <;> first | omega | rfl


theorem lfQBlock_iends {σ : State} {r : Set ℤ} {W M k p2 sB : ℕ}
    (l1 : σ.loc 1 = M) (l2 : σ.loc 2 = k) (l14 : σ.loc 14 = p2) (l22 : σ.loc 22 = sB)
    (hkW : k ≤ W) (hbase : sB+M+M ≤ lim.space)
    (hbits : ∀ q' < k, σ.mem (sB+M+M+q') = 0 ∨ σ.mem (sB+M+M+q') = 1)
    (hP2 : ∀ q < W, σ.mem (p2+q) = ((2^q : ℕ) : ℤ))
    (hlA : ∀ q < k, ((sB+M+M+q : ℕ) : ℤ) ∈ r) (hlP : ∀ q < k, ((p2+q : ℕ) : ℤ) ∈ r)
    (hsA : ∀ q < k, sB+M+M+q < lim.space) (hsP : ∀ q < k, p2+q < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word)
    (hbig : ((2^W : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d lfQBlock σ r (70*k+40) fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 72 = lfFSumG σ.mem (sB+M+M) k ∧
      ∀ y, (y < 69 ∨ 74 ≤ y) → σ'.loc y = σ.loc y := by
  have hkw : (k : ℤ) ≤ lim.word := by
    have : k < 2^W := lt_of_le_of_lt hkW Nat.lt_two_pow_self
    have : (k : ℤ) ≤ ((2^W : ℕ) : ℤ) := by exact_mod_cast this.le
    linarith
  have hbw : ((sB+M+M : ℕ) : ℤ) ≤ lim.word := by
    have : ((sB+M+M : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hbase
    linarith
  unfold lfQBlock
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  refine IEnds.setAtThen' ((sB+M+M : ℕ) : ℤ) (by
      simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, l22, l1, abs_le]
      push_cast at hbw ⊢
      and_intros <;> linarith [(by positivity : (0:ℤ) ≤ sB), (by positivity : (0:ℤ) ≤ M)])
    (by simp [Expr.val, Op.eval, Function.update_apply, l22, l1] <;> (push_cast; ring))
    (reads_reg rfl) (by simp [Expr.cost]) ?_
  obtain ⟨S0, hS0⟩ : ∃ S0, S0 = Function.update (Function.update σ.loc 72 0) 69 ((sB+M+M : ℕ) : ℤ) :=
    ⟨_, rfl⟩
  rw [← hS0]
  have sfr : ∀ y, y ≠ 72 → y ≠ 69 → S0 y = σ.loc y := by
    intro y h1 h2; rw [hS0]; simp [Function.update_apply, h1, h2]
  have s72 : S0 72 = 0 := by rw [hS0]; simp
  have s69 : S0 69 = ((sB+M+M : ℕ) : ℤ) := by rw [hS0]; simp
  have key := IEnds.readLoop (lim := lim) (P := P) (d := d)
    (σ := ⟨S0, σ.mem⟩) (r := r) (i := 70) (kr := 2) (body := lfQBody) (n := k) (Tb := 60)
    (T := k*(1+60+7)+6)
    (fun j L => L 72 = lfFSumG σ.mem (sB+M+M) j ∧ ∀ y, (y < 70 ∨ 74 ≤ y) → L y = S0 y)
    (by norm_num) ?_ ?_ ?_ hkw ?_ le_rfl
  · refine key.mono (by simp [Expr.cost]; omega) ?_
    rintro σ' r' ⟨hm, hr, hi, h72, hfr⟩
    refine ⟨hm, hr, h72, fun y hy => ?_⟩
    rw [hfr y (by omega), sfr y (by omega) (by omega)]
  · rintro j L v ⟨h1, h4⟩
    refine ⟨by simpa using h1, fun y hy => ?_⟩
    simp only [Function.update_apply]
    split_ifs with h
    · omega
    · exact h4 y hy
  · rintro j L ⟨-, h4⟩
    rw [h4 2 (by omega), sfr 2 (by omega) (by omega), l2]
  · refine ⟨by simp [lfFSumG, s72], fun y hy => rfl⟩
  · intro j hj σ' hm hj70 ⟨h1, h4⟩
    have hm' : σ'.mem = σ.mem := hm
    have e14 : σ'.loc 14 = p2 := by rw [h4 14 (by omega), sfr 14 (by omega) (by omega), l14]
    have e69 : σ'.loc 69 = ((sB+M+M : ℕ) : ℤ) := by rw [h4 69 (by omega), s69]
    have := lfQBody_iends (P := P) (d := d) (σ := σ') (r := r) (W := W) (p2 := p2) (base := sB+M+M)
      (q := j) e14 e69 hj70 hj hkW (by rw [hm']; exact hbits)
      (by rw [hm']; exact hP2 j (lt_of_lt_of_le hj hkW)) (hlA j hj) (hlP j hj) (hsA j hj) (hsP j hj)
      hsw hw64 hbig (n := σ'.loc 72) (by rw [h1, hm']) rfl
    refine this.mono (by omega) ?_
    rintro σ'' r'' ⟨hm'', hr'', hj'', h72, hfr'⟩
    refine ⟨by rw [hm'', hm'], hr'', hj'', by rw [h72, hm'], fun y hy => ?_⟩
    rw [hfr' y (by omega), h4 y hy]

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf, block G (math): the band and gate indices are in range
-/

namespace APSPResearch
namespace Frontier

theorem lfG_idx_lt (B ρ a m nb fq wa wb : ℕ) (hρ : ρ < B) (hnb : nb < a) (hfq : fq < a)
    (ha : wa < m) (hb : wb < m) :
    ((ρ*a+nb)*a+fq)*(m*m)+(wa+m*wb) < B*(a*a*(m*m)) := by
  have h1 : ρ*a+nb < B*a := by
    have : (ρ+1)*a ≤ B*a := Nat.mul_le_mul_right _ hρ
    nlinarith
  have h2 : (ρ*a+nb)*a+fq < B*a*a := by
    have : (ρ*a+nb+1)*a ≤ B*a*a := Nat.mul_le_mul_right _ h1
    nlinarith
  have h3 : wa+m*wb < m*m := by
    have : m*(wb+1) ≤ m*m := Nat.mul_le_mul_left _ hb
    nlinarith
  have h4 : ((ρ*a+nb)*a+fq+1)*(m*m) ≤ B*a*a*(m*m) := Nat.mul_le_mul_right _ h2
  nlinarith

theorem lfG_gate_lt (B ρ m wg : ℕ) (hρ : ρ < B) (hg : wg < m) : ρ*m+wg < B*m := by
  have : (ρ+1)*m ≤ B*m := Nat.mul_le_mul_right _ hρ
  nlinarith

/-- Every intermediate product of the band index is below the band size. -/
theorem lfG_chain (B ρ a m nb fq wa wb wg : ℕ) (hρ : ρ < B) (hnb : nb < a) (hfq : fq < a)
    (ha : wa < m) (hb : wb < m) (hg : wg < m) :
    let Bnd := B*(a*a*(m*m))
    ρ*m ≤ Bnd ∧ ρ*m+wg ≤ Bnd ∧ ρ*a ≤ Bnd ∧ ρ*a+nb ≤ Bnd ∧ (ρ*a+nb)*a ≤ Bnd ∧
    (ρ*a+nb)*a+fq ≤ Bnd ∧ ((ρ*a+nb)*a+fq)*m ≤ Bnd ∧ ((ρ*a+nb)*a+fq)*m*m ≤ Bnd ∧
    ((ρ*a+nb)*a+fq)*m*m+wa ≤ Bnd ∧ m*wb ≤ Bnd ∧ m ≤ Bnd ∧ a ≤ Bnd ∧
    ((ρ*a+nb)*a+fq)*(m*m)+(wa+m*wb) < Bnd := by
  intro Bnd
  have hm : 1 ≤ m := by omega
  have ha1 : 1 ≤ a := by omega
  have hB : 1 ≤ B := by omega
  have hidx := lfG_idx_lt B ρ a m nb fq wa wb hρ hnb hfq ha hb
  have hid : ((ρ*a+nb)*a+fq)*(m*m)+(wa+m*wb) = ((ρ*a+nb)*a+fq)*m*m+wa+m*wb := by ring
  have hX : ((ρ*a+nb)*a+fq)*m ≤ ((ρ*a+nb)*a+fq)*m*m := Nat.le_mul_of_pos_right _ (by omega)
  have hXX : ((ρ*a+nb)*a+fq) ≤ ((ρ*a+nb)*a+fq)*m := Nat.le_mul_of_pos_right _ (by omega)
  have hw : wa ≤ wa+m*wb := Nat.le_add_right _ _
  have hwb : m*wb ≤ wa+m*wb := Nat.le_add_left _ _
  have h1 : ρ*a+nb ≤ (ρ*a+nb)*a := Nat.le_mul_of_pos_right _ (by omega)
  have h2 : (ρ*a+nb)*a ≤ (ρ*a+nb)*a+fq := Nat.le_add_right _ _
  have h3 : ρ*a ≤ ρ*a+nb := Nat.le_add_right _ _
  have h4 : ρ*m ≤ ρ*m+wg := Nat.le_add_right _ _
  have hgt := lfG_gate_lt B ρ m wg hρ hg
  have hBm : B*m ≤ Bnd := by
    show B*m ≤ B*(a*a*(m*m))
    apply Nat.mul_le_mul_left
    nlinarith [Nat.mul_le_mul ha1 ha1, Nat.mul_le_mul hm hm]
  have hmm : m ≤ Bnd := by nlinarith
  have haa : a ≤ Bnd := by
    show a ≤ B*(a*a*(m*m))
    nlinarith [Nat.mul_le_mul ha1 ha1, Nat.mul_le_mul hm hm, Nat.mul_le_mul (Nat.mul_le_mul ha1 ha1) (Nat.mul_le_mul hm hm)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmm, haa, hidx⟩ <;> omega

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf, block G: the table reads and the result
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- Registers `1 = M`, `2 = k`, `5 = bt`, `6 = gt`, `14 = p2`, `23 = nr`, `30 = ok`, `48 = ρ`,
`50 = nb`, `55`, `56`, `57`, `72 = fq`. Result in register `0`. -/
def lfGBlock : Stmt :=
  .ite (v 30 =' k 1)
    (.set 74 (M (v 14 +' v 1)) ;; .set 75 (M (v 14 +' v 2)) ;;
     .set 76 (v 48 *' v 74 +' v 57) ;; .set 77 (M (v 6 +' v 76 +' k 1)) ;;
     .set 78 ((v 48 *' v 75 +' v 50) *' v 75 +' v 72) ;;
     .set 79 (v 78 *' v 74 *' v 74 +' v 55 +' v 74 *' v 56) ;;
     .set 80 (M (v 5 +' v 79 +' k 1)) ;; .set 81 (M (v 14 +' v 23)) ;;
     .set 0 (v 77 *' v 81 *' v 80))
    (.set 0 (k 0))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfGBlock_iends {σ : State} {r : Set ℤ} {W M k bt gt p2 nr B nb fq wa wb wg : ℕ}
    (l1 : σ.loc 1 = M) (l2 : σ.loc 2 = k) (l5 : σ.loc 5 = bt) (l6 : σ.loc 6 = gt)
    (l14 : σ.loc 14 = p2) (l23 : σ.loc 23 = nr) (l50 : σ.loc 50 = nb) (l72 : σ.loc 72 = fq)
    (l55 : σ.loc 55 = wa) (l56 : σ.loc 56 = wb) (l57 : σ.loc 57 = wg)
    (hMW : M ≤ W) (hkW : k ≤ W) (hnrW : nr ≤ W)
    (hnb : σ.loc 30 = 1 → nb < 2^k) (hfq : fq < 2^k) (hwa : wa < 2^M) (hwb : wb < 2^M) (hwg : wg < 2^M)
    (hρ : σ.loc 30 = 1 → ∃ ρ : ℕ, σ.loc 48 = ρ ∧ ρ < B)
    (hP2 : ∀ t ≤ W, σ.mem (p2+t) = ((2^t : ℕ) : ℤ))
    (hlP : ∀ t ≤ W, ((p2+t : ℕ) : ℤ) ∈ r) (hsP : p2+W < lim.space)
    (hGl : ∀ c < B*2^M, ((gt+1+c : ℕ) : ℤ) ∈ r) (hGs : gt+1+B*2^M ≤ lim.space)
    (hGb : ∀ c < B*2^M, σ.mem (gt+1+c) = 0 ∨ σ.mem (gt+1+c) = 1)
    (hBl : ∀ c < B*(2^k*2^k*(2^M*2^M)), ((bt+1+c : ℕ) : ℤ) ∈ r)
    (hBs : bt+1+B*(2^k*2^k*(2^M*2^M)) ≤ lim.space)
    (hBb : ∀ c < B*(2^k*2^k*(2^M*2^M)), |σ.mem (bt+1+c)| ≤ ((2^k : ℕ) : ℤ))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word)
    (hbig : ((4^W : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d lfGBlock σ r 300 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧
      (σ.loc 30 = 1 → ∃ ρ : ℕ, ρ < B ∧ σ.loc 48 = ρ ∧
        σ'.loc 0 = σ.mem (gt+1+(ρ*2^M+wg)) * ((2^nr : ℕ) : ℤ) *
          σ.mem (bt+1+(((ρ*2^k+nb)*2^k+fq)*(2^M*2^M)+(wa+2^M*wb)))) ∧
      (σ.loc 30 ≠ 1 → σ'.loc 0 = 0) ∧ |σ'.loc 0| ≤ ((4^W : ℕ) : ℤ) := by
  have hb4 : ((2^nr : ℕ) : ℤ) * ((2^k : ℕ) : ℤ) ≤ ((4^W : ℕ) : ℤ) := by
    have : 2^nr*2^k ≤ 4^W := by
      calc 2^nr*2^k ≤ 2^W*2^W := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hnrW)
            (Nat.pow_le_pow_right (by norm_num) hkW)
        _ = 4^W := by rw [← mul_pow]; norm_num
    exact_mod_cast this
  unfold lfGBlock
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
    (by simp [Cond.cost])
  · intro hc
    have h30 : σ.loc 30 = 1 := by simpa [Cond.Holds, Expr.val] using hc
    obtain ⟨ρ, hρ48, hρB⟩ := hρ h30
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ :=
      lfG_chain B ρ (2^k) (2^M) nb fq wa wb wg hρB (hnb h30) hfq hwa hwb hwg
    have hBw : ((B*(2^k*2^k*(2^M*2^M)) : ℕ) : ℤ) ≤ lim.word := by
      have : ((B*(2^k*2^k*(2^M*2^M)) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : B*(2^k*2^k*(2^M*2^M)) ≤ lim.space)
      linarith
    have hGt := lfG_gate_lt B ρ (2^M) wg hρB hwg
    have hMs : p2+M < lim.space := by omega
    have hks : p2+k < lim.space := by omega
    have hGA : gt+1+(ρ*2^M+wg) < lim.space := by omega
    have hBA : bt+1+(((ρ*2^k+nb)*2^k+fq)*(2^M*2^M)+(wa+2^M*wb)) < lim.space := by omega
    have hP2M := hP2 M hMW
    have hP2k := hP2 k hkW
    have hP2n := hP2 nr hnrW
    -- casts of the chain
    have z : ∀ n : ℕ, n ≤ B*(2^k*2^k*(2^M*2^M)) → (n : ℤ) ≤ lim.word := fun n hn => by
      have : (n : ℤ) ≤ ((B*(2^k*2^k*(2^M*2^M)) : ℕ) : ℤ) := by exact_mod_cast hn
      linarith
    have zc1 := z _ c1
    have zc2 := z _ c2
    have zc3 := z _ c3
    have zc4 := z _ c4
    have zc5 := z _ c5
    have zc6 := z _ c6
    have zc7 := z _ c7
    have zc8 := z _ c8
    have zc9 := z _ c9
    have zc10 := z _ c10
    have zc11 := z _ c11
    have zc12 := z _ c12
    have zc13 := z _ c13.le
    push_cast at zc1 zc2 zc3 zc4 zc5 zc6 zc7 zc8 zc9 zc10 zc11 zc12 zc13
    have n1 : (0:ℤ) ≤ ρ*2^M := by positivity
    have n2 : (0:ℤ) ≤ ρ*2^k := by positivity
    have n3 : (0:ℤ) ≤ (ρ*2^k+nb)*2^k := by positivity
    have n4 : (0:ℤ) ≤ ((ρ*2^k+nb)*2^k+fq)*2^M := by positivity
    have n5 : (0:ℤ) ≤ ((ρ*2^k+nb)*2^k+fq)*2^M*2^M := by positivity
    have n6 : (0:ℤ) ≤ 2^M*wb := by positivity
    have n7 : (0:ℤ) ≤ wg := by positivity
    have n8 : (0:ℤ) ≤ nb := by positivity
    have n9 : (0:ℤ) ≤ fq := by positivity
    have n10 : (0:ℤ) ≤ wa := by positivity
    have n11 : (0:ℤ) ≤ ρ*2^M+wg := by positivity
    have n12 : (0:ℤ) ≤ (ρ*2^k+nb) := by positivity
    have n13 : (0:ℤ) ≤ ((ρ*2^k+nb)*2^k+fq) := by positivity
    have n14 : (0:ℤ) ≤ ((ρ*2^k+nb)*2^k+fq)*2^M*2^M+wa := by positivity
    have n15 : (0:ℤ) ≤ ((ρ*2^k+nb)*2^k+fq)*2^M*2^M+wa+2^M*wb := by positivity
    refine IEnds.loadSum (x := 74) (a := 14) (b := 1) (p2+M) (by rw [l14, l1]; push_cast; ring) hMs hsw
      (hlP M hMW) (by simp [Expr.cost]) ?_
    rw [hP2M]
    refine IEnds.loadSum (x := 75) (a := 14) (b := 2) (p2+k)
      (by simp [Function.update_apply, l14, l2] <;> (push_cast; ring)) hks hsw (hlP k hkW)
      (by simp [Expr.cost]) ?_
    rw [hP2k]
    refine IEnds.setAtThen' ((ρ*2^M+wg : ℕ) : ℤ) ?_
      (by simp [Expr.val, Op.eval, Function.update_apply, hρ48, l57]) (reads_reg rfl) (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
      simp [Function.update_apply, hρ48, l57]
      and_intros <;> linarith
    refine IEnds.loadSum1 (x := 77) (a := 6) (b := 76) (gt+1+(ρ*2^M+wg))
      (by simp [Function.update_apply, l6] <;> (push_cast; ring)) hGA hsw (hGl _ hGt) (by omega)
      (by simp [Expr.cost]) ?_
    generalize hGv : σ.mem (gt+1+(ρ*2^M+wg)) = gate
    refine IEnds.setAtThen' ((((ρ*2^k+nb)*2^k+fq : ℕ)) : ℤ) ?_
      (by simp [Expr.val, Op.eval, Function.update_apply, hρ48, l50, l72] <;> (push_cast; ring))
      (reads_reg rfl) (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
      simp [Function.update_apply, hρ48, l50, l72]
      and_intros <;> linarith
    refine IEnds.setAtThen' ((((((ρ*2^k+nb)*2^k+fq)*(2^M*2^M)+(wa+2^M*wb) : ℕ))) : ℤ) ?_
      (by simp [Expr.val, Op.eval, Function.update_apply, l55, l56] <;> (push_cast; ring))
      (reads_reg rfl) (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
      simp [Function.update_apply, l55, l56]
      and_intros <;> linarith
    refine IEnds.loadSum1 (x := 80) (a := 5) (b := 79)
      (bt+1+(((ρ*2^k+nb)*2^k+fq)*(2^M*2^M)+(wa+2^M*wb)))
      (by simp [Function.update_apply, l5] <;> (push_cast; ring)) hBA hsw (hBl _ c13) (by omega)
      (by simp [Expr.cost]) ?_
    generalize hBv : σ.mem (bt+1+(((ρ*2^k+nb)*2^k+fq)*(2^M*2^M)+(wa+2^M*wb))) = band
    have hband := hBb _ c13
    rw [hBv] at hband
    have hn1 : nr < lim.space := by omega
    refine IEnds.loadSum (x := 81) (a := 14) (b := 23) (p2+nr)
      (by simp [Function.update_apply, l14, l23] <;> (push_cast; ring)) (by omega) hsw (hlP nr hnrW)
      (by simp [Expr.cost]) ?_
    rw [hP2n]
    have hgate := hGb _ hGt
    rw [hGv] at hgate
    have hb2 : ((2^nr : ℕ) : ℤ) * |band| ≤ ((4^W : ℕ) : ℤ) := by
      calc ((2^nr : ℕ) : ℤ) * |band| ≤ ((2^nr : ℕ) : ℤ) * ((2^k : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_left hband (by positivity)
        _ ≤ _ := hb4
    refine IEnds.set (e := v 77 *' v 81 *' v 80) (x := 0) ?_ (reads_reg rfl) (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
      simp [Function.update_apply]
      have hab : |((2^nr : ℕ) : ℤ) * band| ≤ ((4^W : ℕ) : ℤ) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]; exact hb2
      have hp1 : ((2^nr : ℕ) : ℤ) ≤ ((4^W : ℕ) : ℤ) := by
        have : (1:ℤ) ≤ ((2^k : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
        exact le_trans (le_mul_of_one_le_right (by positivity) this) hb4
      obtain ⟨hab1, hab2⟩ := abs_le.mp hab
      push_cast at hab1 hab2 hp1 hbig
      have p0 : (0:ℤ) < 2^nr := by positivity
      rcases hgate with h | h <;> rw [h] <;> simp <;> and_intros <;> linarith
    · have hab : |((2^nr : ℕ) : ℤ) * band| ≤ ((4^W : ℕ) : ℤ) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]; exact hb2
      have hp1 : ((2^nr : ℕ) : ℤ) ≤ ((4^W : ℕ) : ℤ) := by
        have : (1:ℤ) ≤ ((2^k : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
        exact le_trans (le_mul_of_one_le_right (by positivity) this) hb4
      have hfin : |gate * ((2^nr : ℕ) : ℤ) * band| ≤ ((4^W : ℕ) : ℤ) := by
        rcases hgate with h | h <;> rw [h]
        · simp
        · simpa [abs_mul, mul_comm] using hab
      refine ⟨rfl, rfl, fun _ => ⟨ρ, hρB, hρ48, by simp [Function.update_apply, hGv, hBv]⟩,
        fun h => absurd h30 h, ?_⟩
      simpa [Function.update_apply] using hfin

  · intro hc
    have h30 : σ.loc 30 ≠ 1 := fun h => hc (by simp [Cond.Holds, Expr.val, h])
    refine IEnds.set (by simp [Expr.Safe]; omega) (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨rfl, rfl, fun h => absurd h h30, fun _ => by simp [Expr.val], ?_⟩
    simp [Expr.val]

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: address and space bounds in plain naturals
-/

namespace APSPResearch
namespace Frontier

theorem h2q3k1ak_addr {r0 rw r1 ctx dsc oc space B : ℕ} (h1 : r0+10 ≤ oc) (h2 : rw+1 < oc)
    (h3 : r1+2 < oc) (h4 : ctx+6 < oc) (h5 : rw+2 < oc) (h6 : dsc < oc) (h7 : oc+16 ≤ space)
    (h8 : space ≤ B) :
    r0+1 < space ∧ rw+1 < space ∧ r1+1 < space ∧ r1+2 < space ∧ ctx < space ∧ ctx+6 < space ∧
    rw+2 < space ∧ dsc < space ∧ r0+7 < space ∧ r0+7 ≤ B ∧ rw+2 ≤ B ∧ r1+2 ≤ B ∧ ctx+6 ≤ B ∧
    dsc ≤ B ∧ r0+9 ≤ B ∧ r0+9 < space ∧ oc+8 ≤ B ∧ oc+8 ≤ space := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem h2q3k1ak_s3 {oc S L cnt space B gt U : ℕ} (hspc : oc+16*U+S*S+cnt+cnt+16 ≤ space)
    (hgt : gt = oc+16*U+L*L) (hLS : L ≤ S) (hS : S = 2*L) (h2L : 2^L ≤ cnt) (hsB : space ≤ B)
    (hU4 : 4*S+16 ≤ U) (hS8 : S+8 ≤ U) (hLL : L*L ≤ S*S) :
    4*L+4 ≤ B ∧ 2^L ≤ B ∧ gt+2^L ≤ B ∧ U ≤ B ∧ 16*U ≤ B ∧ S+8 ≤ B ∧ L*L ≤ B ∧ oc+16*U ≤ B ∧
    cnt ≤ B ∧ gt+2^L ≤ space := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end Frontier
end APSPResearch

end
