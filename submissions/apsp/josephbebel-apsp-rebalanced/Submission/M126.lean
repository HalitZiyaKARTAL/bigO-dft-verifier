import Submission.M112
import Submission.M113
import Submission.M121
import Submission.M122
import Submission.M123
import Submission.M124
import Submission.M125
import Submission.M128
import Submission.M130
import Submission.M131
import Submission.M132
import Submission.M133
import Submission.M4
import Submission.M6
import Submission.M70
import Submission.M72
import Submission.M73
import Submission.M76
import Submission.M78
import Submission.M79
import Submission.M81
import Submission.M82
import Submission.M83
import Submission.M84

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- Copy of block 0 to blocks `1 .. T-1`. -/
def h2q3gkuCopy : Stmt :=
  Stmt.for 16 (v 3 -' k 1) (Stmt.for 17 (v 19)
    (.store (v 4 +' v 16 *' v 19 +' v 19 +' v 17) (M (v 4 +' v 17))))

def h2q3gkuP (V : ℕ → ℤ) (μ : ℕ → ℤ) (live : Set ℤ) (out N b i : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  (∀ τ < b, ∀ idx < N, σ.mem (out+τ*N+idx) = V idx) ∧
  (∀ idx < i, σ.mem (out+b*N+idx) = V idx) ∧
  (∀ y, (y < out ∨ out+b*N+i ≤ y) → σ.mem y = μ y) ∧ live ⊆ r ∧
  (∀ τ < b, ∀ idx < N, ((out+τ*N+idx : ℕ) : ℤ) ∈ r) ∧
  (∀ idx < i, ((out+b*N+idx : ℕ) : ℤ) ∈ r)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3gkuCopyInner_iends (hS : Std lim) (V μ : ℕ → ℤ) (live : Set ℤ) (out N T b j : ℕ)
    (σ : State) (r : Set ℤ) (hb : b = j+1) (hbT : b < T)
    (h3 : σ.loc 3 = T) (h4 : σ.loc 4 = out) (h16 : σ.loc 16 = j) (h19 : σ.loc 19 = N)
    (hsp : out+T*N ≤ lim.space) (hP : h2q3gkuP V μ live out N b 0 σ r) :
    IEnds lim P d (Stmt.for 17 (v 19)
      (.store (v 4 +' v 16 *' v 19 +' v 19 +' v 17) (M (v 4 +' v 17)))) σ r (N*32+6)
      fun σ' r' => σ'.loc 16 = j ∧ σ'.loc 3 = T ∧ σ'.loc 4 = out ∧ σ'.loc 19 = N ∧
        h2q3gkuP V μ live out N (b+1) 0 σ' r' := by
  have hsw := hS.space_le
  have h100 := hS.const_le
  have hbN : (b+1)*N ≤ T*N := Nat.mul_le_mul_right _ hbT
  have hbN' : (b+1)*N = b*N+N := by ring
  have hNw : (N : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (by
      have : b*N ≤ T*N := Nat.mul_le_mul_right _ hbT.le
      have : N ≤ b*N := Nat.le_mul_of_pos_left _ (by omega)
      omega : N ≤ lim.space)) hsw
  refine IEnds.for (i := 17) (hi := v 19)
    (fun i σ' r' => σ'.loc 16 = j ∧ σ'.loc 3 = T ∧ σ'.loc 4 = out ∧ σ'.loc 19 = N ∧
      h2q3gkuP V μ live out N b i σ' r') N 24 ?_ ?_ ?_ ?_ hNw ?_
  · refine ⟨by simpa [Function.update_apply] using h16, by simpa [Function.update_apply] using h3,
      by simpa [Function.update_apply] using h4, by simpa [Function.update_apply] using h19, ?_⟩
    exact hP
  · rintro i σ' r' hi hc ⟨a16, a3, a4, a19, ⟨p1, p2, p3, p4, p5, p6⟩⟩
    have hbpos : 1 ≤ b := by omega
    have hN1 : N ≤ b*N := Nat.le_mul_of_pos_left _ (by omega)
    have hbN2 : b*N ≤ T*N := Nat.mul_le_mul_right _ hbT.le
    have hTN : T ≤ T*N := Nat.le_mul_of_pos_right _ (by omega)
    have hbi : out+b*N+i < out+T*N := by omega
    have hlt : out+b*N+i < lim.space := by omega
    have hav : (v 4 +' v 16 *' v 19 +' v 19 +' v 17).val σ' = ((out+b*N+i : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval, a4, a16, a19, hc]
      rw [hb]; push_cast; ring
    have hn1 : ∀ n : ℕ, n ≤ lim.space → |(n : ℤ)| ≤ lim.word := fun n h => h2q3gku_nat_abs hS h
    have hsafe : (v 4 +' v 16 *' v 19 +' v 19 +' v 17).Safe lim σ' := by
      simp only [Expr.Safe, Expr.val, Op.eval, a4, a16, a19, hc]
      have e1 : j*N ≤ T*N := Nat.mul_le_mul_right _ (by omega)
      have e3 : b*N = j*N+N := by rw [hb]; ring
      have e1 : j*N ≤ T*N := Nat.mul_le_mul_right _ (by omega)
      have c1 := hn1 (j*N) (by omega)
      have c2 := hn1 (out+j*N) (by omega)
      have c3 := hn1 (out+j*N+N) (by omega)
      have c4 := hn1 out (by omega)
      have c5 := hn1 (out+j*N+N+i) (by omega)
      have c6 := hn1 N (by omega)
      have c7 := hn1 i (by omega)
      have c8 := hn1 j (by omega)
      push_cast at c1 c2 c3 c5
      repeat' (first | exact trivial | constructor)
      all_goals first | assumption | skip
    have hsrc := h2q3gkp_ld2 (σ := σ') (r := r') (xb := 4) (xo := 17) (base := out) (off := i) hS a4 hc
      (by omega) (p5 0 (by omega) i (by omega) |> fun h => by simpa using h)
    have hv0 : σ'.mem (out+i) = V i := by simpa using p1 0 (by omega) i (by omega)
    refine IEnds.store hsafe hsrc.1 (by
        rw [hav]; exact ⟨by positivity, by exact_mod_cast hlt⟩)
      (reads_reg rfl) hsrc.2.2 (by simp [Expr.cost]) ?_
    rw [hav, hsrc.2.1, hv0]
    simp only [Int.toNat_natCast]
    refine ⟨hc, by simpa [Function.update_apply] using a16, by simpa [Function.update_apply] using a3,
      by simpa [Function.update_apply] using a4, by simpa [Function.update_apply] using a19, ?_⟩
    dsimp only [h2q3gkuP]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro τ hτ idx hidx
      have hne : out+τ*N+idx ≠ out+b*N+i := by
        have : (τ+1)*N ≤ b*N := Nat.mul_le_mul_right _ (by omega : τ+1 ≤ b)
        have : (τ+1)*N = τ*N+N := by ring
        omega
      rw [Function.update_of_ne hne]
      exact p1 τ (by omega) idx hidx
    · intro idx hidx
      by_cases hh : idx = i
      · subst hh; simp
      · rw [Function.update_of_ne (by omega)]
        exact p2 idx (by omega)
    · intro y hy
      rw [Function.update_of_ne (by omega)]
      exact p3 y (by omega)
    · exact p4.trans (Set.subset_insert _ _)
    · intro τ hτ idx hidx
      exact Set.mem_insert_of_mem _ (p5 τ hτ idx hidx)
    · intro idx hidx
      by_cases hh : idx = i
      · subst hh; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (p6 idx (by omega))
  · rintro σ' r' hc ⟨a16, a3, a4, a19, ⟨p1, p2, p3, p4, p5, p6⟩⟩
    refine ⟨a16, a3, a4, a19, ?_⟩
    refine ⟨?_, by intro idx hidx; omega, ?_, p4, ?_, by intro idx hidx; omega⟩
    · intro τ hτ idx hidx
      by_cases hh : τ < b
      · exact p1 τ hh idx hidx
      · have : τ = b := by omega
        subst this
        exact p2 idx hidx
    · intro y hy
      apply p3
      have : (b+1)*N = b*N+N := by ring
      omega
    · intro τ hτ idx hidx
      by_cases hh : τ < b
      · exact p5 τ hh idx hidx
      · have : τ = b := by omega
        subst this
        exact p6 idx hidx
  · rintro i σ' r' hi hc ⟨a16, a3, a4, a19, _⟩
    refine ⟨by simp [Expr.Safe, h2q3gkuCopy], ?_, reads_reg rfl⟩
    · simp [Expr.val, a19]
  · simp [Expr.cost]

theorem h2q3gkuCopy_iends (hS : Std lim) (V : ℕ → ℤ) (live : Set ℤ) (out N T : ℕ)
    (σ : State) (r : Set ℤ) (hT1 : 1 ≤ T)
    (h3 : σ.loc 3 = T) (h4 : σ.loc 4 = out) (h19 : σ.loc 19 = N)
    (hsp : out+T*N ≤ lim.space) (hN : 1 ≤ N) (hlive : live ⊆ r)
    (hb0 : ∀ idx < N, σ.mem (out+idx) = V idx) (hr0 : ∀ idx < N, ((out+idx : ℕ) : ℤ) ∈ r) :
    IEnds lim P d h2q3gkuCopy σ r (T*(N*32+20)+10) fun σ' r' =>
      (∀ y, (y < out ∨ out+T*N ≤ y) → σ'.mem y = σ.mem y) ∧ live ⊆ r' ∧
      (∀ τ < T, ∀ idx < N, σ'.mem (out+τ*N+idx) = V idx) ∧
      ∀ τ < T, ∀ idx < N, ((out+τ*N+idx : ℕ) : ℤ) ∈ r' := by
  have hsw := hS.space_le
  have h100 := hS.const_le
  have hTN : T ≤ T*N := Nat.le_mul_of_pos_right _ (by omega)
  have hTw : (T : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : T ≤ lim.space)) hsw
  have hT1w : ((T-1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : T-1 ≤ T)) hTw
  unfold h2q3gkuCopy
  refine IEnds.for (i := 16) (hi := v 3 -' k 1)
    (fun j σ' r' => σ'.loc 3 = T ∧ σ'.loc 4 = out ∧ σ'.loc 19 = N ∧
      h2q3gkuP V σ.mem live out N (j+1) 0 σ' r') (T-1) (N*32+6) ?_ ?_ ?_ ?_ hT1w ?_
  · refine ⟨by simpa [Function.update_apply] using h3, by simpa [Function.update_apply] using h4,
      by simpa [Function.update_apply] using h19, ?_⟩
    refine ⟨?_, by intro idx hidx; omega, ?_, hlive, ?_, by intro idx hidx; omega⟩
    · intro τ hτ idx hidx
      have : τ = 0 := by omega
      subst this; simpa using hb0 idx hidx
    · intro y hy; rfl
    · intro τ hτ idx hidx
      have : τ = 0 := by omega
      subst this; simpa using hr0 idx hidx
  · rintro j σ' r' hj hc ⟨a3, a4, a19, hP⟩
    refine (h2q3gkuCopyInner_iends (P := P) (d := d) hS V σ.mem live out N T (j+1) j σ' r' rfl
      (by omega) a3 a4 hc a19 hsp hP).mono (by omega) ?_
    rintro σ'' r'' ⟨b16, b3, b4, b19, hP'⟩
    refine ⟨b16, ?_⟩
    exact ⟨by simpa [Function.update_apply] using b3, by simpa [Function.update_apply] using b4,
      by simpa [Function.update_apply] using b19, hP'⟩
  · rintro σ' r' hc ⟨a3, a4, a19, hP⟩
    obtain ⟨p1, -, p3, p4, p5, -⟩ := hP
    have e : T-1+1 = T := by omega
    rw [e] at p1 p3 p5
    exact ⟨fun y hy => p3 y (by simpa using hy), p4, fun τ hτ idx hidx => p1 τ hτ idx hidx, p5⟩
  · rintro j σ' r' hj hc ⟨a3, a4, a19, hP⟩
    refine ⟨?_, ?_, reads_reg rfl⟩
    · simp [Expr.Safe, a3]
      refine ⟨by omega, ?_⟩
      rw [abs_le]; constructor <;> omega
    · simp [Expr.val, Op.eval, a3]
      omega
  · simp [Expr.cost]
    obtain ⟨T', rfl⟩ : ∃ T', T = T'+1 := ⟨T-1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith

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
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem h2q3gku_row_arith (Z X L : ℕ) :
    (L+1)*(3+(X+20)+7)+3+5 ≤ Z+(L+1)*(X+40)+30-Z-12 := by
  have e : (L+1)*(X+40) = (L+1)*(3+(X+20)+7)+(L+1)*10 := by ring
  have : 10 ≤ (L+1)*10 := by nlinarith
  omega

/-- One unit `f`: the share, the cell `0`, then the `L+1` size cells. -/
def h2q3gkuRow (sh dv : ℕ) (ps : List (ℕ × ℕ)) : Stmt :=
  .call sh [v 0, v 1, v 8] 9 ;;
  .store (v 4 +' v 8 *' v 15) (v 9) ;;
  Stmt.for 10 (v 2 +' k 1) (h2q3gkuCell dv ps)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3gkuRow_iends (hS : Std lim) (C : MixCert) {dv sh cs : ℕ}
    (hdv : P[dv]? = some h2q3sDivBody) (hsh : ∀ (lim : Limits) (d X F f : ℕ) (μ : ℕ → ℤ) (live : Set ℤ),
      Std lim → d+4+F ≤ lim.depth → ((8*(X+1)*(F+1) : ℕ) : ℤ) ≤ lim.word →
      IMeets lim P sh d [(X : ℤ),(F : ℤ),(f : ℤ)] μ live (cs*h2q3gDivTime X F)
        (fun ret μ' r' => ret = (propShare X F f : ℤ) ∧ μ' = μ ∧ r' = live))
    (σ : State) (r : Set ℤ) (μ : ℕ → ℤ) (live : Set ℤ)
    (m F L out f lg : ℕ) (hd : d+8+F ≤ lim.depth) (hlg : lg = Nat.log 2 (m+1)) (hF : 1 ≤ F)
    (h0 : σ.loc 0 = m) (h1 : σ.loc 1 = F) (h2 : σ.loc 2 = L) (h4 : σ.loc 4 = out)
    (h7 : σ.loc 7 = ((lg+1 : ℕ) : ℤ)) (h8 : σ.loc 8 = f) (h15 : σ.loc 15 = ((L+2 : ℕ) : ℤ))
    (hf : f < F) (hLs : L+1 ≤ C.g.sizes.length) (hUW : (h2q3gUW C m : ℤ) ≤ lim.word)
    (hW : ((8*(m+1)*(F+1) : ℕ) : ℤ) ≤ lim.word)
    (hsp : out+F*(L+2) ≤ lim.space)
    (hinv : h2q3gkuInv (h2q3gkuV C m F L) μ live out (f*(L+2)) σ r) :
    IEnds lim P d (h2q3gkuRow sh dv (h2q3gkuPs C)) σ r
      (cs*h2q3gDivTime m F+(L+1)*(8*(h2q3gkuPs C).length+40*(lg+2)+40)+40)
      fun σ' r' =>
      (∀ x, (x < 9 ∨ 15 ≤ x) → σ'.loc x = σ.loc x) ∧
      h2q3gkuInv (h2q3gkuV C m F L) μ live out ((f+1)*(L+2)) σ' r' := by
  have hsw := hS.space_le
  have h100 := hS.const_le
  have hFL : (f+1)*(L+2) ≤ F*(L+2) := Nat.mul_le_mul_right _ hf
  have hfL : (f+1)*(L+2) = f*(L+2)+L+2 := by ring
  have hhh : (propShare m F f) ≤ m := propShare_le_self F m f
  have hmw : (m : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by nlinarith : m ≤ 8*(m+1)*(F+1))) hW
  have hFw : (F : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by
    have : F ≤ F+1 := by omega
    nlinarith : F ≤ 8*(m+1)*(F+1))) hW
  have hfw : (f : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : f ≤ F)) hFw
  have hshE := hsh lim (d+1) m F f σ.mem r hS (by omega) hW
  unfold h2q3gkuRow
  refine IEnds.seq (cs*h2q3gDivTime m F+10) (IEnds.call (σ := σ) (x := 9)
    (vals := [(m : ℤ), (F : ℤ), (f : ℤ)]) (T' := cs*h2q3gDivTime m F) hshE ?_ ?_ ?_ (by omega)
    (by simp [Expr.cost]; omega) (Q := fun σ' r' => σ'.loc 9 = (propShare m F f : ℤ) ∧
      (∀ x, x ≠ 9 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r) ?_) ?_ (by omega)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · simp only [Expr.Safe, Expr.val, h0]; first | exact (by simpa using hmw) | skip
    · simp only [Expr.Safe, Expr.val, h1]; first | exact (by simpa using hFw) | skip
    · simp only [Expr.Safe, Expr.val, h8]; first | exact (by simpa using hfw) | skip
  · simp [Expr.val, h0, h1, h8]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact reads_reg rfl
  · rintro ret μ' r' ⟨s1, s2, s3⟩
    exact ⟨by simp [s1], fun x hx => by simp [Function.update_apply, hx], by simp [s2], s3⟩
  rintro σ3 r3 ⟨d9, d1, dm, hr3⟩
  rw [hr3]
  have e0 : σ3.loc 0 = m := by rw [d1 0 (by omega), h0]
  have e1 : σ3.loc 1 = F := by rw [d1 1 (by omega), h1]
  have e2 : σ3.loc 2 = L := by rw [d1 2 (by omega), h2]
  have e4 : σ3.loc 4 = out := by rw [d1 4 (by omega), h4]
  have e7 : σ3.loc 7 = ((lg+1 : ℕ) : ℤ) := by rw [d1 7 (by omega), h7]
  have e8 : σ3.loc 8 = f := by rw [d1 8 (by omega), h8]
  have e15 : σ3.loc 15 = ((L+2 : ℕ) : ℤ) := by rw [d1 15 (by omega), h15]
  have hinv3 : h2q3gkuInv (h2q3gkuV C m F L) μ live out (f*(L+2)) σ3 r := by
    obtain ⟨i1, i2, i3, i4⟩ := hinv
    exact ⟨fun idx hidx => by rw [dm]; exact i1 idx hidx, fun y hy => by rw [dm]; exact i2 y hy, i3, i4⟩
  have hav : (v 4 +' v 8 *' v 15).val σ3 = ((out+f*(L+2) : ℕ) : ℤ) := by
    simp only [Expr.val, Op.eval, e4, e8, e15]; push_cast; ring
  have hlt : out+f*(L+2) < lim.space := by
    have : f*(L+2)+(L+2) ≤ F*(L+2) := by nlinarith
    omega
  have hasafe : (v 4 +' v 8 *' v 15).Safe lim σ3 := by
    simp only [Expr.Safe, Expr.val, Op.eval, e4, e8, e15]
    have b1 : |(f : ℤ) * ((L+2 : ℕ) : ℤ)| ≤ lim.word := by
      rw [← Nat.cast_mul]; exact h2q3gku_nat_abs hS (by omega)
    have b2 : |(out : ℤ) + (f : ℤ) * ((L+2 : ℕ) : ℤ)| ≤ lim.word := by
      rw [show (out : ℤ) + (f : ℤ) * ((L+2 : ℕ) : ℤ) = ((out+f*(L+2) : ℕ) : ℤ) by push_cast; ring]
      exact h2q3gku_nat_abs hS (by omega)
    exact ⟨trivial, ⟨trivial, trivial, b1⟩, b2⟩
  have hVc : h2q3gkuV C m F L (f*(L+2)) = (propShare m F f : ℤ) := by
    unfold h2q3gkuV h2q3gUnitCell
    rw [Nat.mul_div_cancel _ (by omega : 0 < L+2), Nat.mul_mod_left]
    simp
  have hLw : ((L+2 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by
    have : L+2 ≤ F*(L+2) := Nat.le_mul_of_pos_left _ (by omega)
    omega : L+2 ≤ lim.space)) hsw
  refine IEnds.seq 12 (IEnds.store hasafe (by simp [Expr.Safe]) (by
      rw [hav]; exact ⟨by positivity, by exact_mod_cast hlt⟩)
    (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost]) (Q := fun σ4 r4 => σ4.loc = σ3.loc ∧
      σ4.mem = Function.update σ3.mem (out+f*(L+2)) (propShare m F f : ℤ) ∧
      r4 = insert ((out+f*(L+2) : ℕ) : ℤ) r) ?_) ?_ (by omega)
  · rw [hav]
    refine ⟨rfl, ?_, rfl⟩
    simp only [Int.toNat_natCast, Expr.val, d9]
  rintro σ4 r4 ⟨l4, m4, hr4⟩
  have hinv4 : h2q3gkuInv (h2q3gkuV C m F L) μ live out (f*(L+2)+1) σ4 r4 := by
    refine h2q3gkuInv_store (c := f*(L+2)) (σ := σ3) hinv3 ?_ hr4
    rw [m4, hVc]
  have hLw1 : ((L+1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : L+1 ≤ L+2)) hLw
  have hcell := fun (j : ℕ) (σ' : State) (r' : Set ℤ) (hj : j < L+1)
      (pres : ∀ x, x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → σ'.loc x = σ3.loc x)
      (hc : σ'.loc 10 = j)
      (hI : h2q3gkuInv (h2q3gkuV C m F L) μ live out (f*(L+2)+1+j) σ' r') =>
    h2q3gkuCell_iends (P := P) (d := d) hS C hdv (by omega) σ' r' μ live m F L out f j lg hlg
      (by rw [pres 0 (by omega) (by omega) (by omega) (by omega) (by omega), e0])
      (by rw [pres 1 (by omega) (by omega) (by omega) (by omega) (by omega), e1])
      (by rw [pres 4 (by omega) (by omega) (by omega) (by omega) (by omega), e4])
      (by rw [pres 7 (by omega) (by omega) (by omega) (by omega) (by omega), e7])
      (by rw [pres 8 (by omega) (by omega) (by omega) (by omega) (by omega), e8])
      (by rw [pres 9 (by omega) (by omega) (by omega) (by omega) (by omega), d9])
      hc (by rw [pres 15 (by omega) (by omega) (by omega) (by omega) (by omega), e15])
      (by omega) hf hLs hUW hsp hI
  refine IEnds.for (i := 10) (hi := v 2 +' k 1)
    (fun j σ' r' => (∀ x, x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → σ'.loc x = σ3.loc x) ∧
      h2q3gkuInv (h2q3gkuV C m F L) μ live out (f*(L+2)+1+j) σ' r') (L+1)
    (8*(h2q3gkuPs C).length+40*(lg+2)+20) ?_ ?_ ?_ ?_ hLw1 ?_
  · refine ⟨fun x h10 _ _ _ _ => by simp [Function.update_apply, h10, l4], ?_⟩
    exact hinv4
  · rintro j σ' r' hj hc ⟨pres, hI⟩
    refine (hcell j σ' r' hj pres hc hI).mono (by omega) ?_
    rintro σ'' r'' ⟨q1, q2⟩
    refine ⟨by rw [q1 10 (by omega) (by omega) (by omega) (by omega), hc], ?_, q2⟩
    intro x h10 h11 h12 h13 h14
    simp only [Function.update_apply, if_neg h10]
    rw [q1 x h11 h12 h13 h14, pres x h10 h11 h12 h13 h14]
  · rintro σ' r' hc ⟨pres, hI⟩
    have e : f*(L+2)+1+(L+1) = (f+1)*(L+2) := by omega
    rw [e] at hI
    refine ⟨fun x hx => ?_, hI⟩
    rw [pres x (by omega) (by omega) (by omega) (by omega) (by omega), d1 x (by omega)]
  · rintro j σ' r' hj hc ⟨pres, hI⟩
    have e2 : σ'.loc 2 = L := by rw [pres 2 (by omega) (by omega) (by omega) (by omega) (by omega), e2]
    refine ⟨?_, ?_, reads_reg rfl⟩
    · simp only [Expr.Safe, Expr.val, Op.eval, e2]
      refine ⟨trivial, ?_, ?_⟩
      · simpa using (by omega : (1:ℤ) ≤ lim.word)
      · push_cast at hLw1 ⊢
        rw [abs_of_nonneg (by positivity)]; exact hLw1
    · simp [Expr.val, Op.eval, e2]
  · simp [Expr.cost]
    exact h2q3gku_row_arith (cs * h2q3gDivTime m F) (8 * (h2q3gkuPs C).length + 40 * (lg + 2)) L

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
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3gkuLoop_iends (hS : Std lim) (C : MixCert) {dv sh cs : ℕ}
    (hdv : P[dv]? = some h2q3sDivBody) (hsh : ∀ (lim : Limits) (d X F f : ℕ) (μ : ℕ → ℤ) (live : Set ℤ),
      Std lim → d+4+F ≤ lim.depth → ((8*(X+1)*(F+1) : ℕ) : ℤ) ≤ lim.word →
      IMeets lim P sh d [(X : ℤ),(F : ℤ),(f : ℤ)] μ live (cs*h2q3gDivTime X F)
        (fun ret μ' r' => ret = (propShare X F f : ℤ) ∧ μ' = μ ∧ r' = live))
    (σ : State) (r : Set ℤ) (μ : ℕ → ℤ) (live : Set ℤ)
    (m F L out lg : ℕ) (hd : d+8+F ≤ lim.depth) (hlg : lg = Nat.log 2 (m+1)) (hF : 1 ≤ F)
    (h0 : σ.loc 0 = m) (h1 : σ.loc 1 = F) (h2 : σ.loc 2 = L) (h4 : σ.loc 4 = out)
    (h7 : σ.loc 7 = ((lg+1 : ℕ) : ℤ)) (h15 : σ.loc 15 = ((L+2 : ℕ) : ℤ))
    (hLs : L+1 ≤ C.g.sizes.length) (hUW : (h2q3gUW C m : ℤ) ≤ lim.word)
    (hW : ((8*(m+1)*(F+1) : ℕ) : ℤ) ≤ lim.word)
    (hsp : out+F*(L+2) ≤ lim.space)
    (hinv : h2q3gkuInv (h2q3gkuV C m F L) μ live out 0 σ r) :
    IEnds lim P d (Stmt.for 8 (v 1) (h2q3gkuRow sh dv (h2q3gkuPs C))) σ r
      (F*(cs*h2q3gDivTime m F+(L+1)*(8*(h2q3gkuPs C).length+40*(lg+2)+40)+40+9)+10)
      fun σ' r' => (∀ x, (x < 8 ∨ 15 ≤ x) → σ'.loc x = σ.loc x) ∧
        h2q3gkuInv (h2q3gkuV C m F L) μ live out (F*(L+2)) σ' r' := by
  have hsw := hS.space_le
  have h100 := hS.const_le
  have hFw : (F : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by
    have : F ≤ F*(L+2) := Nat.le_mul_of_pos_right _ (by omega)
    omega : F ≤ lim.space)) hsw
  refine IEnds.for (i := 8) (hi := v 1)
    (fun j σ' r' => (∀ x, (x < 8 ∨ 15 ≤ x) → σ'.loc x = σ.loc x) ∧
      h2q3gkuInv (h2q3gkuV C m F L) μ live out (j*(L+2)) σ' r') F
    (cs*h2q3gDivTime m F+(L+1)*(8*(h2q3gkuPs C).length+40*(lg+2)+40)+40) ?_ ?_ ?_ ?_ hFw ?_
  · refine ⟨fun x hx => ?_, by rw [Nat.zero_mul]; exact hinv⟩
    have h8 : x ≠ 8 := by omega
    simp [Function.update_apply, h8]
  · rintro j σ' r' hj hc ⟨pres, hI⟩
    have g0 : σ'.loc 0 = m := by rw [pres 0 (by omega), h0]
    have g1 : σ'.loc 1 = F := by rw [pres 1 (by omega), h1]
    have g2 : σ'.loc 2 = L := by rw [pres 2 (by omega), h2]
    have g4 : σ'.loc 4 = out := by rw [pres 4 (by omega), h4]
    have g7 : σ'.loc 7 = ((lg+1 : ℕ) : ℤ) := by rw [pres 7 (by omega), h7]
    have g15 : σ'.loc 15 = ((L+2 : ℕ) : ℤ) := by rw [pres 15 (by omega), h15]
    refine (h2q3gkuRow_iends (P := P) (d := d) hS C hdv hsh σ' r' μ live m F L out j lg hd hlg hF
      g0 g1 g2 g4 g7 hc g15 hj hLs hUW hW hsp hI).mono (by omega) ?_
    rintro σ'' r'' ⟨q1, q2⟩
    refine ⟨q1 8 (by omega) |>.trans hc, ?_, ?_⟩
    · intro x hx
      have h8 : x ≠ 8 := by omega
      simp only [Function.update_apply, if_neg h8]
      rw [q1 x (by omega), pres x hx]
    · exact q2
  · rintro σ' r' hc ⟨pres, hI⟩
    exact ⟨pres, hI⟩
  · rintro j σ' r' hj hc ⟨pres, hI⟩
    have g1 : σ'.loc 1 = F := by rw [pres 1 (by omega), h1]
    refine ⟨by simp [Expr.Safe, g1], by simp [Expr.val, g1], reads_reg rfl⟩
  · simp only [Expr.cost]
    generalize cs*h2q3gDivTime m F+(L+1)*(8*(h2q3gkuPs C).length+40*(lg+2)+40)+40 = Rt
    nlinarith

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
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem h2q3gku_time (cs len lg F L T DT : ℕ) (hF : 1 ≤ F) :
    (20*lg+120) + 12 + (F*(cs*DT + (L+1)*(8*len+40*(lg+2)+40)+40+9)+10) + (T*(F*(L+2)*32+20)+10)
      ≤ (cs+8*len+250) * ((F+1)*DT + (F+1)*(L+2)*(lg+2)+(T+1)*(F+1)*(L+2)) := by
  have hA : 2 ≤ (F+1)*(L+2) := by nlinarith
  set B := (F+1)*(L+2) with hB
  have h1 : F*(L+1) ≤ B := by nlinarith
  have h2 : F*cs*DT ≤ cs*((F+1)*DT) := by nlinarith [Nat.zero_le (cs*DT)]
  have h3 : F*(L+1)*(8*len+40*(lg+2)+40) ≤ B*(lg+2)*(8*len+80) := by
    have : 8*len+40*(lg+2)+40 ≤ (8*len+80)*(lg+2) := by nlinarith
    calc F*(L+1)*(8*len+40*(lg+2)+40) ≤ B*((8*len+80)*(lg+2)) := Nat.mul_le_mul h1 this
      _ = B*(lg+2)*(8*len+80) := by ring
  have h4 : T*(F*(L+2)*32) ≤ 32*((T+1)*B) := by nlinarith
  have h5 : F*49+10+20*lg+132+T*20+10 ≤ 100*(B*(lg+2)) + 20*((T+1)*B) := by nlinarith
  have e : (T+1)*(F+1)*(L+2) = (T+1)*B := by rw [hB]; ring
  rw [e]
  have k1 : cs*((F+1)*DT) ≤ (cs+8*len+250)*((F+1)*DT) := Nat.mul_le_mul_right _ (by omega)
  have k2 : (8*len+180)*(B*(lg+2)) ≤ (cs+8*len+250)*(B*(lg+2)) := Nat.mul_le_mul_right _ (by omega)
  have k3 : 52*((T+1)*B) ≤ (cs+8*len+250)*((T+1)*B) := Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- `units(m,F,L,T,out)`: frame `[m,F,L,T,out]`. -/
def h2q3gkuBody (sh dv : ℕ) (ps : List (ℕ × ℕ)) : Stmt :=
  h2q3gkuPre ;;
  .ite (v 3 =' k 0) .skip (Stmt.for 8 (v 1) (h2q3gkuRow sh dv ps) ;; h2q3gkuCopy)

/-- The exact time used. -/
def h2q3gkuTL (cs len lg F L DT : ℕ) : ℕ := F*(cs*DT + (L+1)*(8*len+40*(lg+2)+40)+40+9)+10

def h2q3gkuTC (F L T : ℕ) : ℕ := T*(F*(L+2)*32+20)+10

def h2q3gkuTm (cs len lg F L T DT : ℕ) : ℕ :=
  (20*lg+120) + 12 + h2q3gkuTL cs len lg F L DT + h2q3gkuTC F L T

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3gku_iends (hS : Std lim) (C : MixCert) {dv sh cs : ℕ}
    (hdv : P[dv]? = some h2q3sDivBody) (hsh : ∀ (lim : Limits) (d X F f : ℕ) (μ : ℕ → ℤ) (live : Set ℤ),
      Std lim → d+4+F ≤ lim.depth → ((8*(X+1)*(F+1) : ℕ) : ℤ) ≤ lim.word →
      IMeets lim P sh d [(X : ℤ),(F : ℤ),(f : ℤ)] μ live (cs*h2q3gDivTime X F)
        (fun ret μ' r' => ret = (propShare X F f : ℤ) ∧ μ' = μ ∧ r' = live))
    (m F L T out : ℕ) (μ : ℕ → ℤ) (live : Set ℤ)
    (hd : d+8+F ≤ lim.depth) (hF : 1 ≤ F) (hLs : L+1 ≤ C.g.sizes.length)
    (hw : ((h2q3gUW C m+8*(m+1)*(F+1)+8*(T+1)*(F+1)*(L+2) : ℕ) : ℤ) ≤ lim.word)
    (hsp : out+T*F*(L+2) ≤ lim.space) :
    IEnds lim P d (h2q3gkuBody sh dv (h2q3gkuPs C)) ⟨frame [(m : ℤ),(F : ℤ),(L : ℤ),(T : ℤ),(out : ℤ)], μ⟩ live
      (h2q3gkuTm cs (h2q3gkuPs C).length (Nat.log 2 (m+1)) F L T (h2q3gDivTime m F))
      fun σ' r' => SameOn (fun y => y < out ∨ out+T*F*(L+2) ≤ y) μ σ'.mem ∧ live ⊆ r' ∧
        oracleLightDenseSpan r' out (T*F*(L+2)) ∧
        ∀ τ < T, ∀ f < F, ∀ k < L+2, σ'.mem (out+(τ*F+f)*(L+2)+k) = (h2q3gUnitCell C m F f k : ℤ) := by
  have hsw := hS.space_le
  have h100 := hS.const_le
  have hUWn : h2q3gUW C m ≤ h2q3gUW C m+8*(m+1)*(F+1)+8*(T+1)*(F+1)*(L+2) := by omega
  have hUW : (h2q3gUW C m : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hUWn) hw
  have hWn : 8*(m+1)*(F+1) ≤ h2q3gUW C m+8*(m+1)*(F+1)+8*(T+1)*(F+1)*(L+2) := by omega
  have hW : ((8*(m+1)*(F+1) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hWn) hw
  have hPn : F*(L+2)+L+2*m+8 ≤ h2q3gUW C m+8*(m+1)*(F+1)+8*(T+1)*(F+1)*(L+2) := by
    nlinarith [Nat.zero_le (h2q3gUW C m), Nat.zero_le (T*F*L), Nat.zero_le (T*F), Nat.zero_le (T*L),
      Nat.zero_le (m*F), Nat.zero_le T, Nat.zero_le (F*L)]
  have hwP : ((F*(L+2)+L+2*m+8 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hPn) hw
  have hpre := h2q3gkuPre_iends (lim := lim) (P := P) (d := d) m F L T out μ live hS hwP
  unfold h2q3gkuBody
  refine IEnds.seq (20*Nat.log 2 (m+1)+120) hpre ?_ (by unfold h2q3gkuTm; omega)
  rintro σ1 r1 ⟨g0, g1, g2, g3, g4, g15, g19, g7, gm, gr⟩
  rw [gr]
  have hcs : (v 3 =' k 0).Safe lim σ1 := ⟨by simp [Expr.Safe], by simp [Expr.Safe]; omega⟩
  refine IEnds.ite hcs (condReads_reg rfl rfl).2 ?_ ?_ (by simp [Cond.cost, Expr.cost]; unfold h2q3gkuTm; omega)
  · intro hh
    have hT0 : T = 0 := by
      simp only [Cond.Holds, Expr.val, g3] at hh; exact_mod_cast hh
    subst hT0
    refine IEnds.skip ⟨fun y _ => by simp [gm], subset_rfl, ?_, by intro τ hτ; omega⟩
    intro i hi0 hi1; simp at hi1; omega
  · intro hh
    have hT1 : 1 ≤ T := by
      by_contra hc
      apply hh
      have : T = 0 := by omega
      simp [Cond.Holds, Expr.val, g3, this]
    have hN : 1 ≤ F*(L+2) := Nat.mul_pos (by omega) (by omega)
    have hTN : T*F*(L+2) = T*(F*(L+2)) := by ring
    have hNT : F*(L+2) ≤ T*(F*(L+2)) := Nat.le_mul_of_pos_left _ (by omega)
    have hsp1 : out+F*(L+2) ≤ lim.space := by omega
    have hinv0 : h2q3gkuInv (h2q3gkuV C m F L) μ live out 0 σ1 live :=
      ⟨fun idx hidx => by omega, fun y _ => by rw [gm], subset_rfl, fun idx hidx => by omega⟩
    have hloop := h2q3gkuLoop_iends (P := P) (d := d) hS C hdv hsh σ1 live μ live m F L out
      (Nat.log 2 (m+1)) hd rfl hF g0 g1 g2 g4 g7 g15 hLs hUW hW hsp1 hinv0
    have hloop' : IEnds lim P d (Stmt.for 8 (v 1) (h2q3gkuRow sh dv (h2q3gkuPs C))) σ1 live
        (h2q3gkuTL cs (h2q3gkuPs C).length (Nat.log 2 (m+1)) F L (h2q3gDivTime m F)) _ := hloop
    refine IEnds.seq _ hloop' ?_ (by simp only [Cond.cost, Expr.cost]; unfold h2q3gkuTm; omega)
    rintro σ2 r2 ⟨pres, i1, i2, i3, i4⟩
    have c3 : σ2.loc 3 = T := by rw [pres 3 (by omega), g3]
    have c4 : σ2.loc 4 = out := by rw [pres 4 (by omega), g4]
    have c19 : σ2.loc 19 = ((F*(L+2) : ℕ) : ℤ) := by rw [pres 19 (by omega), g19]
    have hb0 : ∀ idx < F*(L+2), σ2.mem (out+idx) = h2q3gkuV C m F L idx := fun idx hidx => by
      simpa using i1 idx hidx
    have hr0 : ∀ idx < F*(L+2), ((out+idx : ℕ) : ℤ) ∈ r2 := fun idx hidx => i4 idx hidx
    have hcopy := h2q3gkuCopy_iends (P := P) (d := d) hS (h2q3gkuV C m F L) live out (F*(L+2)) T σ2 r2
      hT1 c3 c4 c19 (by omega) hN i3 hb0 hr0
    have hcopy' : IEnds lim P d h2q3gkuCopy σ2 r2 (h2q3gkuTC F L T) _ := hcopy
    refine hcopy'.mono (by simp only [Cond.cost, Expr.cost]; unfold h2q3gkuTm; omega) ?_
    rintro σ' r' ⟨q1, q2, q3, q4⟩
    refine ⟨fun y hy => ?_, q2, ?_, ?_⟩
    · rw [q1 y (by omega), i2 y (by omega)]
    · intro i hi0 hi1
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, (Int.toNat_of_nonneg hi0).symm⟩
      have hn : n < T*(F*(L+2)) := by rw [← hTN]; exact_mod_cast hi1
      have := q4 (n/(F*(L+2))) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hn)) (n%(F*(L+2)))
        (Nat.mod_lt _ (by omega))
      have e : out+n/(F*(L+2))*(F*(L+2))+n%(F*(L+2)) = out+n := by
        have h := Nat.div_add_mod n (F*(L+2))
        rw [Nat.mul_comm (n/(F*(L+2)))]
        omega
      rw [e] at this
      simpa using this
    · intro τ hτ f hf k hk
      have e : out+(τ*F+f)*(L+2)+k = out+τ*(F*(L+2))+(f*(L+2)+k) := by ring
      have hidx : f*(L+2)+k < F*(L+2) := by
        have : (f+1)*(L+2) ≤ F*(L+2) := Nat.mul_le_mul_right _ hf
        have : (f+1)*(L+2) = f*(L+2)+(L+2) := by ring
        omega
      rw [e, q3 τ hτ _ hidx]
      unfold h2q3gkuV
      have d1 : (f*(L+2)+k)/(L+2) = f := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, zero_add]
      have d2 : (f*(L+2)+k)%(L+2) = k := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
      rw [d1, d2]

def h2q3gkuPart (C : MixCert) (cs : ℕ) : H2Q3GPart 1 (fun A _ => A.units)
    (fun A P => H2Q3GShareSpec cs A P ∧ H2Q3GDivSpec A P)
    (H2Q3GUnitsSpec C (cs+8*C.g.sizes.length+250)) where
  lib A := [h2q3gkuBody A.share A.div (h2q3gkuPs C)]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst ⟨hsh, hdiv⟩ lim d m F L T out μ live hS hd hF hLs hw hsp
    have hA : A.units = base := by simpa using hown 0
    have hP : P[A.units]? = some (h2q3gkuBody A.share A.div (h2q3gkuPs C)) := by
      rw [hA]; simpa using hinst 0 (by simp)
    refine IMeets.of_body hP ?_
    have hd' : d+8+F ≤ lim.depth := hd
    refine (h2q3gku_iends (P := P) hS C hdiv hsh m F L T out μ live hd' hF hLs hw hsp).mono ?_ ?_
    · have := h2q3gku_time cs (h2q3gkuPs C).length (Nat.log 2 (m+1)) F L T (h2q3gDivTime m F) hF
      rw [h2q3gku_ps_length] at this
      unfold h2q3gkuTm h2q3gkuTL h2q3gkuTC
      rw [h2q3gku_ps_length]
      unfold h2q3gUnitsTime
      exact this
    · rintro σ' r' ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, ?_, h4⟩
      simpa using h3

/-- (G8, M) -/
theorem h2q3g_p8_units_done : stub_pi% @h2q3g_p8_units.stmt := fun C cs =>
  ⟨cs+8*C.g.sizes.length+250, ⟨h2q3gkuPart C cs⟩⟩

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
# `h2Q3M_value`: unit level, the 0/1 matrix
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- A fitting key has the canonical erased counts. -/
theorem h2q3mm_canon {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre)
    (ω : Word U.n) (κ : UnitAct.RawKey U) (hk : A.KeyFits ρ p ω κ) :
    κ = (κ.1, A.canonKey ρ) := by
  obtain ⟨-, -, -, k4, k5⟩ := hk
  refine Prod.ext rfl ?_
  funext d
  apply Fin.ext
  by_cases hd : d.val < A.j
  · have := k4 d hd
    have hlt := (κ.2 d).isLt
    simp only [UnitAct.canonKey, hd, ite_true]
    show (κ.2 d : ℕ) = ρ d % (U.n+1)
    rw [this]; rw [this] at hlt
    exact (Nat.mod_eq_of_lt hlt).symm
  · have := k5 d (not_lt.mp hd)
    simp [UnitAct.canonKey, hd, this]

open Classical in
theorem h2q3mm_slot_mem {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample)
    (p : A.Pre) (ω : Word U.n) (hω : ω ∈ S p) (κ : UnitAct.RawKey U) (hk : A.KeyFits ρ p ω κ) :
    (p.val, h2Q3WordCode κ.1) ∈ h2Q3MSlots U A ρ S := by
  rw [m5_slots_mem]
  exact ⟨ω, hω, by rw [← h2q3mm_canon A ρ p ω κ hk]; exact hk⟩

open Classical in
/-- The `0/1` unit matrix at a fitting key. -/
theorem h2q3mm_mat {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample)
    (p : A.Pre) (ω : Word U.n) (hω : ω ∈ S p) (κ : UnitAct.RawKey U) (hk : A.KeyFits ρ p ω κ)
    (w : Word U.n) (i : ℕ) (hi : (h2Q3MProf U ρ).getD i (fun _ => none) = w) :
    h2Q3MMat U A ρ S ((h2Q3MSlots U A ρ S).idxOf (p.val, h2Q3WordCode κ.1)) i =
      if A.rawKey p w = κ then 1 else 0 := by
  unfold h2Q3MMat
  rw [hi]
  have hm0 := h2q3mm_slot_mem A ρ S p ω hω κ hk
  have hP : ∀ p' : A.Pre, (h2Q3MMap U A ρ S w p' =
      (((h2Q3MSlots U A ρ S).idxOf (p.val, h2Q3WordCode κ.1) : ℕ) : ℤ)) ↔
      (p' = p ∧ A.rawKey p w = κ) := by
    intro p'
    constructor
    · intro h
      unfold h2Q3MMap at h
      by_cases hf : ∃ ω' ∈ S p', A.KeyFits ρ p' ω' (A.rawKey p' w)
      · rw [if_pos hf] at h
        obtain ⟨ω', hω', hk'⟩ := hf
        have hm' := h2q3mm_slot_mem A ρ S p' ω' hω' _ hk'
        have h1 : (h2Q3MSlots U A ρ S).idxOf (p'.val, h2Q3WordCode (A.rawKey p' w).1) =
            (h2Q3MSlots U A ρ S).idxOf (p.val, h2Q3WordCode κ.1) := by exact_mod_cast h
        have h2 := (List.idxOf_inj hm').mp h1
        simp only [Prod.mk.injEq] at h2
        have hp' : p' = p := Fin.ext h2.1
        have hc := h2q3m5_code_inj h2.2
        refine ⟨hp', ?_⟩
        subst hp'
        rw [h2q3mm_canon A ρ p' ω' _ hk', h2q3mm_canon A ρ p' ω κ hk, hc]
      · rw [if_neg hf] at h
        have : (0 : ℤ) ≤ ((((h2Q3MSlots U A ρ S).idxOf (p.val, h2Q3WordCode κ.1) : ℕ)) : ℤ) :=
          Int.natCast_nonneg _
        omega
    · rintro ⟨rfl, hr⟩
      unfold h2Q3MMap
      have hf : ∃ ω' ∈ S p', A.KeyFits ρ p' ω' (A.rawKey p' w) := ⟨ω, hω, by rw [hr]; exact hk⟩
      rw [if_pos hf, hr]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  have : ((List.finRange (U.catalog A.j).length).filter
      (fun p' => decide (h2Q3MMap U A ρ S w p' =
        (((h2Q3MSlots U A ρ S).idxOf (p.val, h2Q3WordCode κ.1) : ℕ) : ℤ)))).toFinset =
      if A.rawKey p w = κ then {p} else ∅ := by
    ext p'
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      hP]
    by_cases hT : A.rawKey p w = κ <;> simp [hT]
  rw [this]
  split_ifs <;> simp

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Q3M_value`: the class-level identity
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q3mm_getD_idxOf {α : Type} [BEq α] [LawfulBEq α] (l : List α) (a : α) (d : α) (h : a ∈ l) :
    l.getD (l.idxOf a) d = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf h]; rfl

open Classical in
theorem h2q3mm_value_core {F : ℕ} (fam : UnitFam F) (pol : fam.Policy) (smp : fam.Smp pol)
    (c : fam.Cls) (hsh : ∀ f, (fam.uact pol c f).Shaped (fam.clsρ c f) (smp c f))
    {B : Type} [Fintype B] (bw : B → fam.UW) (val : B → ℤ)
    (p : ∀ f, (fam.uact pol c f).Pre) (κ : ∀ f, UnitAct.RawKey (fam.U f))
    (hκ : ∀ f, ∃ ω ∈ smp c f (p f), (fam.uact pol c f).KeyFits (fam.clsρ c f) (p f) ω (κ f)) :
    (∑ β ∈ Finset.univ.filter (fun β => ∀ f, (fam.uact pol c f).rawKey (p f) (bw β f) = κ f), val β) =
      h2Q3MKr (h2Q3MDin fam c) (h2Q3MMats fam pol smp c) Finset.univ
        (fun i => ∑ β ∈ Finset.univ.filter (fun β =>
          h2Q3MBIdx fam c (bw β) = (h2Q3MRad (h2Q3MDin fam c) i : ℤ)), val β)
        (fun f => (h2Q3MSlots (fam.U f) (fam.uact pol c f) (fam.clsρ c f) (smp c f)).idxOf
          ((p f).val, h2Q3WordCode (κ f).1)) := by
  set din := h2Q3MDin fam c with hdin
  have hlen : ∀ f, din f = (h2Q3MProf (fam.U f) (fam.clsρ c f)).length := fun f => rfl
  let idxF : B → Fin F → ℕ := fun β f => (h2Q3MProf (fam.U f) (fam.clsρ c f)).idxOf (bw β f)
  -- profile membership
  have hmem : ∀ β, (∀ f, (fam.uact pol c f).rawKey (p f) (bw β f) = κ f) →
      ∀ f, bw β f ∈ h2Q3MProf (fam.U f) (fam.clsρ c f) := by
    intro β hβ f
    obtain ⟨ω, hω, hk⟩ := hκ f
    exact h2q3mm_prof_mem _ _ _ (hsh f) (p f) ω hω (κ f) hk _ (hβ f)
  have hbidx : ∀ β, (∀ f, bw β f ∈ h2Q3MProf (fam.U f) (fam.clsρ c f)) →
      h2Q3MBIdx fam c (bw β) = (h2Q3MRad din (idxF β) : ℤ) := by
    intro β h
    unfold h2Q3MBIdx; rw [if_pos h]
  have hbidx' : ∀ β, ¬ (∀ f, bw β f ∈ h2Q3MProf (fam.U f) (fam.clsρ c f)) →
      h2Q3MBIdx fam c (bw β) = -1 := by
    intro β h
    unfold h2Q3MBIdx; rw [if_neg h]
  have hbox : ∀ β, (∀ f, bw β f ∈ h2Q3MProf (fam.U f) (fam.clsρ c f)) → ∀ f, idxF β f < din f :=
    fun β h f => List.idxOf_lt_length_iff.2 (h f)
  have hwi : ∀ β, (∀ f, bw β f ∈ h2Q3MProf (fam.U f) (fam.clsρ c f)) → ∀ f,
      (h2Q3MProf (fam.U f) (fam.clsρ c f)).getD (idxF β f) (fun _ => none) = bw β f :=
    fun β h f => h2q3mm_getD_idxOf _ _ _ (h f)
  -- the Kronecker sum
  have hR : ∀ i ∈ h2Q3MBox din,
      (if ∀ f ∉ (Finset.univ : Finset (Fin F)), i f = (fun f => (h2Q3MSlots (fam.U f)
          (fam.uact pol c f) (fam.clsρ c f) (smp c f)).idxOf ((p f).val, h2Q3WordCode (κ f).1)) f then
        (∏ f ∈ (Finset.univ : Finset (Fin F)), ((h2Q3MMats fam pol smp c f ((fun f => (h2Q3MSlots (fam.U f)
          (fam.uact pol c f) (fam.clsρ c f) (smp c f)).idxOf ((p f).val, h2Q3WordCode (κ f).1)) f)
          (i f) : ℕ) : ℤ)) * (∑ β ∈ Finset.univ.filter (fun β =>
          h2Q3MBIdx fam c (bw β) = (h2Q3MRad din i : ℤ)), val β) else 0) =
      ∑ β ∈ (Finset.univ.filter (fun β => ∀ f, (fam.uact pol c f).rawKey (p f) (bw β f) = κ f)).filter
        (fun β => idxF β = i), val β := by
    intro i hi
    have hi' : ∀ f, i f < din f := fun f => by
      have := Fintype.mem_piFinset.mp hi f; simpa using this
    rw [if_pos (by simp)]
    have hM : ∀ f, ((h2Q3MMats fam pol smp c f ((h2Q3MSlots (fam.U f) (fam.uact pol c f)
        (fam.clsρ c f) (smp c f)).idxOf ((p f).val, h2Q3WordCode (κ f).1)) (i f) : ℕ) : ℤ) =
        if (fam.uact pol c f).rawKey (p f) ((h2Q3MProf (fam.U f) (fam.clsρ c f)).getD (i f)
          (fun _ => none)) = κ f then 1 else 0 := by
      intro f
      obtain ⟨ω, hω, hk⟩ := hκ f
      have := h2q3mm_mat (fam.uact pol c f) (fam.clsρ c f) (smp c f) (p f) ω hω (κ f) hk _ (i f) rfl
      unfold h2Q3MMats
      rw [this]; split_ifs <;> simp
    simp_rw [hM]
    rw [Finset.prod_boole]
    by_cases hC : ∀ f, (fam.uact pol c f).rawKey (p f) ((h2Q3MProf (fam.U f) (fam.clsρ c f)).getD (i f)
          (fun _ => none)) = κ f
    · rw [if_pos (fun f _ => hC f), one_mul]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext β
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        by_cases hin : ∀ f, bw β f ∈ h2Q3MProf (fam.U f) (fam.clsρ c f)
        · rw [hbidx β hin] at h
          have hr := h2q3mm_rad_inj din (idxF β) i (hbox β hin) hi' (by exact_mod_cast h)
          refine ⟨fun f => ?_, hr⟩
          have := hwi β hin f
          rw [← hr] at hC
          rw [← this]; exact hC f
        · rw [hbidx' β hin] at h
          have : (0 : ℤ) ≤ (h2Q3MRad din i : ℤ) := Int.natCast_nonneg _
          omega
      · rintro ⟨h1, h2⟩
        have hin := hmem β h1
        rw [hbidx β hin, h2]
    · rw [if_neg (fun h => hC (fun f => h f (Finset.mem_univ f))), zero_mul]
      symm
      refine Finset.sum_eq_zero fun β hβ => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
      exfalso
      apply hC
      have hin := hmem β hβ.1
      intro f
      have := hwi β hin f
      rw [hβ.2] at this
      rw [this]; exact hβ.1 f
  have hmapsto : ∀ β ∈ Finset.univ.filter (fun β => ∀ f,
      (fam.uact pol c f).rawKey (p f) (bw β f) = κ f), idxF β ∈ h2Q3MBox din := by
    intro β hβ
    have hin := hmem β (Finset.mem_filter.mp hβ).2
    rw [Fintype.mem_piFinset]
    intro f; simpa using hbox β hin f
  rw [← Finset.sum_fiberwise_of_maps_to hmapsto]
  unfold h2Q3MKr
  refine Finset.sum_congr rfl fun i hi => (hR i hi).symm

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Proof of `h2Q3M_value`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2Q3M_value_done : stub_pi% @h2Q3M_value.stmt := by
  intro C Nb x _ hp D hc F T G sel smp hS τ c hv p κ hκ val
  exact h2q3mm_value_core (G.fam τ) (selPolicy C (sel τ)) (smp τ) c
    (fun f => (hS.1 τ c hv f).2) (G.bw τ) val p κ hκ

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg run: the value bridge (`h2Q3MR_value`)

`h2q3mrCV` is the owner value: at a reached slot (some copied base has the key) the slot's words
are the raw-key words of the descriptor (`H2Q3ODescOK`), and `h2Q3M_value` gives the Kronecker
sum; at an unreached slot with fitting words the same identity gives the empty sum (the set of
bases with these raw keys is the set of copied bases of the slot, by distinct slots); otherwise
a word is `-1`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

variable (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)

open Classical in
theorem h2Q3MR_value_done : stub_pi% @h2Q3MR_value.stmt := by
  intro C Q Nb M ε ps lim x _ hp o mem μ live τ cl s₀ s₁ hE hC hfix hμ s hs k cc
  have hsm : s₀ ≤ s.val ∧ s.val < s₁ := by simpa [h2q3mrIn] using hs
  obtain ⟨p, ω, hseg, h1, h2, h3, h4, h5, h6⟩ := h2q3mr_decode Q Nb M ε ps o mem live τ cl s₀ s₁ hE
    hC s hsm.1 hsm.2
  have hS : H2Q3OSmpGood C Nb o.G o.sel o.smp := by
    obtain ⟨hn, source, plan, b, hb, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := hE
    exact r8
  have hval : (fun β => μ (o.D.cell (o.O.tag (o.gs s)) (o.D.rank β).val cc.val)) =
      fun β => mem (o.D.cell (o.O.tag (o.gs s)) (o.D.rank β).val cc.val) :=
    funext fun β => hμ _ (h2q3mr_cell_lt Q Nb M ε ps o mem live hE s β cc.val cc.isLt)
  rw [hval]
  have htt : (o.slot (o.gs s) k).val < o.O.keys (o.gs s) := (o.slot (o.gs s) k).isLt
  have hL : ∀ β f, (h2Q3RawKeyWords ((o.G.fam τ).U f)
      (((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).rawKey (p f) (o.G.bw τ β f))).length = 2 :=
    fun β f => by simp [h2Q3RawKeyWords]
  -- the words of a copied base at its slot
  have hW : ∀ β, o.O.copied (o.gs s) β → ∀ (f : Fin o.F) j, j < 2 →
      mem (o.keyPtr s+(o.slot (o.gs s) (o.O.key (o.gs s) β)).val*(2*o.F)+2*f.val+j) =
      (h2Q3RawKeyWords ((o.G.fam τ).U f)
        (((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).rawKey (p f) (o.G.bw τ β f))).getD j 0 :=
    fun β hc f j hj => h2q3mr_seg_flat (hL β) (h5 β hc) f j hj
  unfold h2q3mrCV alignedCompressedOwnerValue
  by_cases hA1 : ∀ f : Fin o.F, 0 ≤ mem (o.keyPtr s+(o.slot (o.gs s) k).val*(2*o.F)+2*f.val)
  swap
  · rw [if_neg hA1]
    symm
    refine Finset.sum_eq_zero fun β hβ => ?_
    exfalso
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
    obtain ⟨hc, hk⟩ := hβ
    apply hA1; intro f
    have := hW β hc f 0 (by omega)
    rw [hk] at this
    have e : o.keyPtr s+(o.slot (o.gs s) k).val*(2*o.F)+2*f.val =
      o.keyPtr s+(o.slot (o.gs s) k).val*(2*o.F)+2*f.val+0 := rfl
    rw [e, this]
    simp [h2Q3RawKeyWords]
  rw [if_pos hA1]
  choose κ hfit hsegκ using fun f : Fin o.F => h6 _ htt f (hA1 f)
  have w0 : ∀ f : Fin o.F, mem (o.keyPtr s+(o.slot (o.gs s) k).val*(2*o.F)+2*f.val) =
      ((h2Q3WordCode (κ f).1 : ℕ) : ℤ) := fun f => by
    have := hsegκ f 0 (by simp [h2Q3RawKeyWords])
    simpa [h2Q3RawKeyWords] using this
  have hseg2 : Seg mem (o.descPtr s+2) ((List.finRange o.F).flatMap fun f =>
      [((p f).val : ℤ),(h2Q3WordCode (ω f) : ℤ)]) := fun i hi => by
    have := hseg (2+i) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    rw [← add_assoc, List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)] at this
    simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left] at this
    exact this
  have d0 : ∀ f : Fin o.F, mem (o.descPtr s+2+2*f.val) = ((p f).val : ℤ) := fun f => by
    have := h2q3mr_seg_flat (L := fun f => [((p f).val : ℤ),(h2Q3WordCode (ω f) : ℤ)])
      (fun f => rfl) hseg2 f 0 (by omega)
    simpa using this
  have hT : ∀ f : Fin o.F, ((mem (o.descPtr s+2+2*f.val)).toNat,
      (mem (o.keyPtr s+(o.slot (o.gs s) k).val*(2*o.F)+2*f.val)).toNat) =
      ((p f).val, h2Q3WordCode (κ f).1) := fun f => by rw [d0, w0]; simp
  have hA2 : ∀ f : Fin o.F, ((mem (o.descPtr s+2+2*f.val)).toNat,
      (mem (o.keyPtr s+(o.slot (o.gs s) k).val*(2*o.F)+2*f.val)).toNat) ∈
      h2Q3MSlots ((o.G.fam τ).U f) ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f)
        ((o.G.fam τ).clsρ cl f) (o.smp τ cl f) := fun f => by
    rw [hT]; exact h2q3mm_slot_mem _ _ _ _ (ω f) (h1 f) _ (hfit f)
  rw [if_pos hA2]
  have hset : ∀ β : o.D.Base, (o.O.copied (o.gs s) β ∧ o.O.key (o.gs s) β = k) ↔
      (∀ f, ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).rawKey (p f) (o.G.bw τ β f) = κ f) := by
    intro β
    constructor
    · rintro ⟨hc, hk⟩ f
      have := hW β hc f 0 (by omega)
      rw [hk] at this
      have e : o.keyPtr s+(o.slot (o.gs s) k).val*(2*o.F)+2*f.val =
        o.keyPtr s+(o.slot (o.gs s) k).val*(2*o.F)+2*f.val+0 := rfl
      have e1 := w0 f
      rw [e, this] at e1
      simp only [h2Q3RawKeyWords, List.getD_cons_zero] at e1
      have e2 := h2q3m5_code_inj (by exact_mod_cast e1)
      have c1 := h2q3mm_canon _ _ _ _ _ ((h2 β).1 hc f)
      have c2 := h2q3mm_canon _ _ _ _ _ (hfit f)
      calc _ = _ := c1
        _ = ((κ f).1, _) := by rw [e2]
        _ = κ f := c2.symm
    · intro hraw
      have hc : o.O.copied (o.gs s) β := (h2 β).2 fun f => by rw [hraw f]; exact hfit f
      refine ⟨hc, ?_⟩
      refine (o.slot (o.gs s)).injective (h4 _ _ fun i hi => ?_)
      have hf : i/2 < o.F := by omega
      have := hW β hc ⟨i/2, hf⟩ (i%2) (Nat.mod_lt _ (by omega))
      have e : o.keyPtr s+(o.slot (o.gs s) (o.O.key (o.gs s) β)).val*(2*o.F)+i =
          o.keyPtr s+(o.slot (o.gs s) (o.O.key (o.gs s) β)).val*(2*o.F)+2*(i/2)+i%2 := by omega
      rw [e, this, hraw ⟨i/2, hf⟩]
      have hjl : i%2 < (h2Q3RawKeyWords ((o.G.fam τ).U ⟨i/2, hf⟩) (κ ⟨i/2, hf⟩)).length := by
        simp [h2Q3RawKeyWords]; omega
      have h7 : mem (o.keyPtr s+(o.slot (o.gs s) k).val*(2*o.F)+2*(i/2)+i%2) =
          (h2Q3RawKeyWords ((o.G.fam τ).U ⟨i/2, hf⟩) (κ ⟨i/2, hf⟩))[i%2] :=
        hsegκ ⟨i/2, hf⟩ (i%2) hjl
      have e' : o.keyPtr s+(o.slot (o.gs s) k).val*(2*o.F)+i =
          o.keyPtr s+(o.slot (o.gs s) k).val*(2*o.F)+2*(i/2)+i%2 := by omega
      rw [e', h7, List.getD_eq_getElem _ _ hjl]
  have hv := @h2Q3M_value_done C Nb x _ hp o.D o.hc o.F o.T o.G o.sel o.smp hS τ cl hC.1 p κ
    (fun f => ⟨ω f, h1 f, hfit f⟩) (fun β => mem (o.D.cell (o.O.tag (o.gs s)) (o.D.rank β).val cc.val))
  rw [Finset.sum_congr (Finset.filter_congr fun β _ => hset β) fun _ _ => rfl]
  simp only [hT]
  exact hv.symm

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg run: the value bridge for an empty profile (`h2Q3MR_value_zero`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

variable (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)

theorem h2Q3MR_value_zero_done : stub_pi% @h2Q3MR_value_zero.stmt := by
  intro C Q Nb M ε ps lim x _ hp o mem live τ cl s₀ s₁ hE hC h0 s hs k val
  have hsm : s₀ ≤ s.val ∧ s.val < s₁ := by simpa [h2q3mrIn] using hs
  obtain ⟨p, ω, -, h1, h2, -, -, -, -⟩ := h2q3mr_decode Q Nb M ε ps o mem live τ cl s₀ s₁ hE hC s
    hsm.1 hsm.2
  have hS : H2Q3OSmpGood C Nb o.G o.sel o.smp := by
    obtain ⟨hn, source, plan, b, hb, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := hE
    exact r8
  unfold alignedCompressedOwnerValue
  refine Finset.sum_eq_zero fun b hb => ?_
  exfalso
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
  have hv := @h2Q3M_value_done C Nb x _ hp o.D o.hc o.F o.T o.G o.sel o.smp hS τ cl hC.1 p
    (fun f => ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).rawKey (p f) (o.G.bw τ b f))
    (fun f => ⟨ω f, h1 f, (h2 b).1 hb.1 f⟩) (fun _ => 1)
  have hz : ∀ i ∈ h2Q3MBox (h2Q3MDin (o.G.fam τ) cl), False := by
    intro i hi
    obtain ⟨f, -, hf⟩ := Finset.prod_eq_zero_iff.1 h0
    have := (Fintype.mem_piFinset.1 hi) f
    simp only [Finset.mem_range] at this
    omega
  have hKr : h2Q3MKr (h2Q3MDin (o.G.fam τ) cl)
      (h2Q3MMats (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl) Finset.univ
      (fun i => ∑ β ∈ Finset.univ.filter (fun β =>
        h2Q3MBIdx (o.G.fam τ) cl (o.G.bw τ β) = (h2Q3MRad (h2Q3MDin (o.G.fam τ) cl) i : ℤ)), (1 : ℤ))
      (fun f => (h2Q3MSlots ((o.G.fam τ).U f) ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f)
        ((o.G.fam τ).clsρ cl f) (o.smp τ cl f)).idxOf
        ((p f).val, h2Q3WordCode
          (((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).rawKey (p f) (o.G.bw τ b f)).1)) = 0 :=
    Finset.sum_eq_zero fun i hi => (hz i hi).elim
  rw [hKr] at hv
  have hmem : b ∈ Finset.univ.filter (fun β => ∀ f,
      ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).rawKey (p f) (o.G.bw τ β f) =
      ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).rawKey (p f) (o.G.bw τ b f)) := by
    simp
  have hpos := Finset.card_pos.2 ⟨b, hmem⟩
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hv
  have hc : (0 : ℤ) < _ := Int.natCast_pos.2 hpos
  linarith

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `owners` / `groups`: the kit, the stage and the composition

* `H2Q3NGKit.driver_spec`: the linked library meets the driver specification;
* `h2q3ngrpStage`: the stage `H2Q3NInc → H2Q3NGrp`;
* `frontierH2Q3N_groups_done : type_of% @frontierH2Q3N_groups`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- All groups parts with their constants. -/
structure H2Q3NGKit (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  X0 : H2Q3NGPart 1 (fun A _ => A.sort) (fun _ _ => True) (fun A P => H2Q3NSortSpec c0 A.sort P)
  X1 : H2Q3NGPart 1 (fun A _ => A.gcopy) (fun _ _ => True) (H2Q3NGcopySpec C Q Nb M ε ps c1)
  X2 : H2Q3NGPart 1 (fun A _ => A.gnum) (fun _ _ => True) (H2Q3NGnumSpec c2)
  X3 : H2Q3NGPart 1 (fun A _ => A.rlist) (fun _ _ => True) (H2Q3NRlistSpec c3)
  X4 : H2Q3NGPart 1 (fun A _ => A.driver)
    (fun A P => H2Q3NSortSpec c0 A.sort P ∧ H2Q3NGcopySpec C Q Nb M ε ps c1 A P ∧
      H2Q3NGnumSpec c2 A P ∧ H2Q3NRlistSpec c3 A P)
    (H2Q3NGDriverSpec C Q Nb M ε ps c4)


namespace H2Q3NGKit

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  (K : H2Q3NGKit C Q Nb M ε ps)

/-- Slot offsets of the five libraries. -/
def o1 : ℕ := K.X0.len
def o2 : ℕ := K.o1+K.X1.len
def o3 : ℕ := K.o2+K.X2.len
def o4 : ℕ := K.o3+K.X3.len

/-- The address record of the library at `base`. -/
def addr (base : ℕ) : H2Q3NGAddr where
  sort := base+K.X0.ent 0
  gcopy := base+K.o1+K.X1.ent 0
  gnum := base+K.o2+K.X2.ent 0
  rlist := base+K.o3+K.X3.ent 0
  driver := base+K.o4+K.X4.ent 0

/-- The linked library at `base`. -/
def lib (base : ℕ) : Program :=
  K.X0.lib (K.addr base) ++ (K.X1.lib (K.addr base) ++ (K.X2.lib (K.addr base) ++
    (K.X3.lib (K.addr base) ++ K.X4.lib (K.addr base))))

/-- The linked library meets the driver specification. -/
theorem driver_spec {P : Program} {base : ℕ} (h : Installed P base (K.lib base)) :
    H2Q3NGDriverSpec C Q Nb M ε ps K.c4 (K.addr base) P := by
  set A := K.addr base with hA
  unfold lib at h
  obtain ⟨h0, h⟩ := h2Q3S_installed_append h
  obtain ⟨h1, h⟩ := h2Q3S_installed_append h
  obtain ⟨h2, h⟩ := h2Q3S_installed_append h
  obtain ⟨h3, h4⟩ := h2Q3S_installed_append h
  simp only [K.X0.hlen, K.X1.hlen, K.X2.hlen, K.X3.hlen] at h1 h2 h3 h4
  have g0 : H2Q3NSortSpec K.c0 A.sort P := K.X0.spec A P base (fun i => by fin_cases i; rfl)
    h0 trivial
  have g1 : H2Q3NGcopySpec C Q Nb M ε ps K.c1 A P := K.X1.spec A P (base+K.o1)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o1]) h1) trivial
  have g2 : H2Q3NGnumSpec K.c2 A P := K.X2.spec A P (base+K.o2)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o1, o2]; omega) h2) trivial
  have g3 : H2Q3NRlistSpec K.c3 A P := K.X3.spec A P (base+K.o3)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o1, o2, o3]; omega) h3)
    trivial
  exact K.X4.spec A P (base+K.o4) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o1, o2, o3, o4]; omega) h4) ⟨g0, g1, g2, g3⟩

end H2Q3NGKit

/-! ## The groups stage -/

set_option maxHeartbeats 4000000 in
def h2q3ngrpStage (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (K : H2Q3NGKit C Q Nb M ε ps) (K₁ N s k : ℕ)
    (hcost : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (kk : H2Q3NIObj C x hp), kk.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Regular N (foldedScratchOracleTask.pars x) →
      h2Q3NGrpWork kk ≤ K₁*(h2Env (foldedScratchOracleTask.pars x)+1))
    (hcap : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (kk : H2Q3NIObj C x hp), kk.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Q3NGrpWork kk ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3NGrpCells kk ≤ polyBound s k (foldedScratchOracleTask.pars x)) :
    H2QStage (H2Q3NInc C Q Nb M ε ps) (H2Q3NGrp C Q Nb M ε ps) where
  lib := K.lib
  entry := K.o4+K.X4.ent 0
  K := K.c4*(K₁+1)
  N := N
  g pars := K.c4*(polyBound s k pars+1)
  need pars := ⟨polyBound (s+7) k pars, polyBound (s+7) k pars, 8⟩
  need_poly := ⟨s+7, k, fun pars => ⟨le_rfl, le_rfl, by
    show 8 ≤ polyBound (s+7) k pars
    have := h2Q3S_polyBound_ge (s+7) k pars
    have h7 : 2^7 ≤ 2^(s+7) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega⟩⟩
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨kk, rfl, rfl, hRec⟩ := h2q3ngrp_inc_iff.mp hPre
    obtain ⟨hWk, hCl⟩ := hcap lim x hp hn source plan b hb mem live kk hRec
    have hW := hNeed.word
    have hC := hNeed.cells
    have hSp := hNeed.space
    have hD := hNeed.depth
    simp only at hW hC hD
    set pars := foldedScratchOracleTask.pars x with hpars
    have hle := h2Q3S_polyBound_le s k pars
    have h2s := h2Q3S_polyBound_ge (s+7) k pars
    have h27 : 2^7 ≤ 2^(s+7) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hstd : Std lim := ⟨hSp, by
      have : ((100 : ℕ) : ℤ) ≤ ((polyBound (s+7) k pars : ℕ) : ℤ) := by exact_mod_cast (by omega)
      push_cast at this
      linarith⟩
    obtain ⟨body,hbody,out,t,live',r',ht,hexec,hret,hfr,hcells,hrec,hlive,hkeep,hVals⟩ :=
      K.driver_spec hInst lim d x hp hn source plan b hb mem live kk hRec hstd (by omega)
        (by have := hCl.trans hle; omega)
    have hc2 := hCl.trans hle
    refine ⟨body, ?_, out, t, live', r', r'+5, ?_, hexec, hret, hfr, by omega,
      (show r'+5 ≤ kk.fr₂+polyBound (s+7) k pars by omega), hrec, hlive, hkeep, hVals⟩
    · simpa [H2Q3NGKit.addr, Nat.add_assoc] using hbody
    · unfold h2Clock
      split_ifs with hRg
      · have hWk' : h2Q3NGrpWork kk ≤ K₁*(h2Env pars+1) :=
          hcost lim x hp hn source plan b hb mem live kk hRec hRg
        have h2 := Nat.mul_le_mul_left K.c4 (Nat.add_le_add_right hWk' 1)
        rw [Nat.add_zero]
        have h4 : K.c4*(K₁*(h2Env pars+1)+1) ≤ K.c4*(K₁+1)*(h2Env pars+1) := by
          rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left; nlinarith
        omega
      · beta_reduce
        have h2 := Nat.mul_le_mul_left K.c4 (Nat.add_le_add_right hWk 1)
        have h3 := Nat.le_add_left (K.c4*(polyBound s k pars+1)) (K.c4*(K₁+1)*(h2Env pars+1))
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
# H2 / Q3, owners `groups`, G4 `driver`: the tail (layout, four calls, record)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The part of the body after the `gcopy` call. -/
def h2q3ngkDrvTail (A : H2Q3NGAddr) : Stmt :=
  h2q3ngkDrvLay ;; .call A.sort [v 14, v 15, v 2, v 16] 24 ;;
  .call A.gnum [v 2, v 14, v 13, v 17, v 18] 23 ;; .call A.sort [v 14, k 2, v 18, v 19] 24 ;;
  .call A.rlist [v 18, v 14, v 10, v 20, v 21] 24 ;; h2q3ngkDrvRec

theorem h2q3ngkDrvBody_eq (A : H2Q3NGAddr) :
    h2q3ngkDrvBody A = (h2q3ngkDrvRd ;; .call A.gcopy [v 1, v 2] 14 ;; h2q3ngkDrvTail A) := rfl

/-- What the tail leaves behind. -/
def h2q3ngkMidPost {n : ℕ} (ie : Fin n → List (List ℤ)) (w a r₀ gdT rOff lp rc : ℕ)
    (μ : ℕ → ℤ) (L : Set ℤ) (σ' : State) (r' : Set ℤ) : Prop :=
  σ'.loc 0 = rc ∧ (∀ y, y < a → σ'.mem y = μ y) ∧ L ⊆ r' ∧
  Seg σ'.mem gdT (h2Q3NDist w (h2q3ngkItems ie)).flatten ∧
  (∀ z : Fin n, Seg σ'.mem (rOff+2*z.val)
    [((lp+(((h2Q3NSorted (h2q3ngkItems ie)).map (h2Q3NPair w (h2q3ngkItems ie))).filter
        fun p => decide (p.getD 0 0 < (z.val : ℤ))).length : ℕ) : ℤ),
      ((h2Q3NRl (h2q3ngkSp (w := w) ie) z.val).length : ℤ)]) ∧
  Seg σ'.mem lp ((h2q3ngkSp (w := w) ie).map fun p => p.getD 1 0) ∧
  oracleLightDenseSpan r' (gdT : ℤ) (((h2Q3NDist w (h2q3ngkItems ie)).length * w : ℕ) : ℤ) ∧
  oracleLightDenseSpan r' (rOff : ℤ) ((2*n : ℕ) : ℤ) ∧
  oracleLightDenseSpan r' (lp : ℤ) (((h2q3ngkItems ie).length : ℕ) : ℤ) ∧
  oracleLightDenseSpan r' (rc : ℤ) 5 ∧ σ'.mem rc = ((rc+5 : ℕ) : ℤ) ∧ σ'.mem (rc+1) = r₀ ∧
  σ'.mem (rc+2) = (((h2Q3NDist w (h2q3ngkItems ie)).length : ℕ) : ℤ) ∧ σ'.mem (rc+3) = gdT ∧
  σ'.mem (rc+4) = rOff ∧ ((rc : ℕ) : ℤ) ∈ r'

theorem ngk_args_ok {lim : Limits} {σ : State} {L : Set ℤ} (hc : 100 ≤ lim.word) {args : List Expr}
    (h : ∀ e ∈ args, (∃ i, e = v i) ∨ e = k 2) :
    (∀ e ∈ args, e.Safe lim σ) ∧ (∀ e ∈ args, OracleNativeExpressionReads σ L e) := by
  constructor
  · intro e he
    rcases h e he with ⟨i, rfl⟩ | rfl
    · simp [Expr.Safe]
    · simp [Expr.Safe]; omega
  · intro e he
    rcases h e he with ⟨i, rfl⟩ | rfl
    · exact reads_reg (by simp [oracleNativeRegisterExpr])
    · exact reads_reg (by simp [oracleNativeRegisterExpr])

set_option hygiene false in
local macro "ngkDrvOmega" : tactic =>
  `(tactic| first
    | (clear * - hsp' hM1 hM2 hgd hro hlp hrc hpr hws2 hr0 hm hw hc hE; omega)
    | omega)

set_option maxHeartbeats 8000000 in
theorem h2q3ngkDrvMid {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3NGAddr}
    {c0 c2 c3 n w a r₀ m M1 M2 gdT rOff lp rc : ℕ} (ie : Fin n → List (List ℤ))
    {σ : State} {L : Set ℤ} (hS : Std lim) (hd : d+3 ≤ lim.depth)
    (hSort : H2Q3NSortSpec c0 A.sort P) (hGn : H2Q3NGnumSpec c2 A P)
    (hRl : H2Q3NRlistSpec c3 A P) (hl : ∀ z, ∀ e ∈ ie z, e.length = w)
    (hm : (h2q3ngkItems ie).length = m) (hM1 : M1 = m*(w+1)) (hM2 : M2 = m*w)
    (hgd : gdT = a+M1+M1) (hro : rOff = a+M1+M1+M2+m+m+m+m) (hlp : lp = rOff+n+n)
    (hrc : rc = lp+m) (h2 : σ.loc 2 = a) (h3 : σ.loc 3 = r₀) (h10 : σ.loc 10 = n)
    (h13 : σ.loc 13 = (w : ℤ)) (h14 : σ.loc 14 = m)
    (hsp : a+(m+1)*(3*w+7)+2*n+5 ≤ lim.space) (hr0 : r₀ ≤ a)
    (hseg : Seg σ.mem a (h2q3ngkItems ie).flatten)
    (hdense : oracleLightDenseSpan L (a : ℤ) ((m*(w+1) : ℕ) : ℤ)) :
    IEnds lim P d (h2q3ngkDrvTail A) σ L
      (100 + ((c0*((m+1)*(Nat.log 2 m+1)*(w+1+1)) + 20) + ((c2*((m+1)*(w+1)) + 20) +
        ((c0*((m+1)*(Nat.log 2 m+1)*(2+1)) + 20) + ((c3*(m+n+1) + 20) + 100)))))
      (h2q3ngkMidPost ie w a r₀ gdT rOff lp rc σ.mem L) := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hE : (m+1)*(3*w+7) = M1+M1+M2+m+m+m+m+m+(3*w+7) := by subst hM1 hM2; ring
  have hIT := h2q3ngkItems_len ie hl
  obtain ⟨pr, hpr⟩ : ∃ pr, pr = gdT+M2 := ⟨_, rfl⟩
  obtain ⟨ws2, hws2⟩ : ∃ ws2, ws2 = pr+m+m := ⟨_, rfl⟩
  have hsp' := hsp
  rw [hE] at hsp'
  unfold h2q3ngkDrvTail
  refine IEnds.ngkSeq 100 _ (h2q3ngkDrvLay_run hS h2 h10 h13 h14 hsp) ?_
  rintro σ1 r1 ⟨f1, fm, fr, l15, l16, l17, l18, l19, l20, l21, l22⟩
  subst r1
  have e16 : σ1.loc 16 = ((a+M1 : ℕ) : ℤ) := by rw [l16, hM1]
  have e17 : σ1.loc 17 = (gdT : ℤ) := by rw [l17]; norm_cast; ngkDrvOmega
  have e18 : σ1.loc 18 = (pr : ℤ) := by rw [l18]; norm_cast; ngkDrvOmega
  have e19 : σ1.loc 19 = (ws2 : ℤ) := by rw [l19]; norm_cast; ngkDrvOmega
  have e20 : σ1.loc 20 = (rOff : ℤ) := by rw [l20]; norm_cast; ngkDrvOmega
  have e21 : σ1.loc 21 = (lp : ℤ) := by rw [l21]; norm_cast; ngkDrvOmega
  have e22 : σ1.loc 22 = (rc : ℤ) := by rw [l22]; norm_cast; ngkDrvOmega
  have g2 : σ1.loc 2 = a := by rw [f1 2 (by ngkDrvOmega), h2]
  have g3 : σ1.loc 3 = r₀ := by rw [f1 3 (by ngkDrvOmega), h3]
  have g10 : σ1.loc 10 = n := by rw [f1 10 (by ngkDrvOmega), h10]
  have g13 : σ1.loc 13 = (w : ℤ) := by rw [f1 13 (by ngkDrvOmega), h13]
  have g14 : σ1.loc 14 = m := by rw [f1 14 (by ngkDrvOmega), h14]
  have hrowsL := fun row (h : row ∈ h2q3ngkItems ie) => hIT row h
  have hpl : ((h2Q3NSorted (h2q3ngkItems ie)).map (h2Q3NPair w (h2q3ngkItems ie))).length = m := by
    rw [List.length_map, h2q3ngk_sorted_length, hm]
  have hslen : (h2Q3NSorted (h2q3ngkItems ie)).length = m := by rw [h2q3ngk_sorted_length, hm]
  -- sort 1
  have hp1 := hSort lim (d+1) m (w+1) a (a+M1) (h2q3ngkItems ie) σ.mem L hS (by ngkDrvOmega) (by ngkDrvOmega)
    hm hrowsL hseg (by simpa using hdense) (by ngkDrvOmega) (by ngkDrvOmega)
    (le_trans (by exact_mod_cast (show m*(w+1) ≤ lim.space by ngkDrvOmega)) hw)
  obtain ⟨sf1, rd1⟩ := ngk_args_ok (σ := σ1) (L := L) hc (args := [v 14, v 15, v 2, v 16]) (by simp)
  refine IEnds.ngkCall (c0*((m+1)*(Nat.log 2 m+1)*(w+1+1)) + 20) _
    (vals := [(m : ℤ), ((w+1 : ℕ) : ℤ), (a : ℤ), ((a+M1 : ℕ) : ℤ)])
    (by rw [fm]; exact hp1) sf1 (by simp [Expr.val, l15, e16, g2, g14]) rd1
    (by ngkDrvOmega) (by simp [Expr.cost]; ngkDrvOmega) ?_
  rintro ret μ2 r2 ⟨hso1, hsub1, hden1, hseg1⟩
  have hword : ∀ N : ℕ, N ≤ lim.space → (N : ℤ) ≤ lim.word := fun N h => le_trans (by exact_mod_cast h) hw
  have hden1' : oracleLightDenseSpan r2 (a : ℤ) (((m*(w+1) : ℕ)) : ℤ) := by simpa using hden1
  -- gnum
  have hp3 := hGn lim (d+1) m w a gdT pr (h2q3ngkItems ie) μ2 r2 hS (by ngkDrvOmega) hm hrowsL hseg1
    (by simpa using hden1) (by ngkDrvOmega) (by ngkDrvOmega) (by ngkDrvOmega) (hword _ (by ngkDrvOmega))
  obtain ⟨sf3, rd3⟩ := ngk_args_ok (σ := ⟨Function.update σ1.loc 24 ret, μ2⟩) (L := r2) hc
    (args := [v 2, v 14, v 13, v 17, v 18]) (by simp)
  refine IEnds.ngkCall (c2*((m+1)*(w+1)) + 20) _
    (vals := [(a : ℤ), (m : ℤ), (w : ℤ), (gdT : ℤ), (pr : ℤ)])
    hp3 sf3 (by simp [Expr.val, Function.update_apply, g2, g14, g13, e17, e18]) rd3
    (by ngkDrvOmega) (by simp [Expr.cost]; ngkDrvOmega) ?_
  rintro ret3 μ3 r3 ⟨hret3, hso3, hsub3, hdenG, hsegG, hdenP, hsegP⟩
  -- sort 2
  have hrows2 : ∀ row ∈ (h2Q3NSorted (h2q3ngkItems ie)).map (h2Q3NPair w (h2q3ngkItems ie)),
      row.length = 2 := by
    intro row hr
    simp only [List.mem_map] at hr
    obtain ⟨x, -, rfl⟩ := hr
    simp [h2Q3NPair]
  have hp4 := hSort lim (d+1) m 2 pr ws2 ((h2Q3NSorted (h2q3ngkItems ie)).map
    (h2Q3NPair w (h2q3ngkItems ie))) μ3 r3 hS (by ngkDrvOmega) (by ngkDrvOmega) hpl hrows2 hsegP
    (by simpa [mul_comm] using hdenP) (by ngkDrvOmega) (by ngkDrvOmega) (hword _ (by ngkDrvOmega))
  obtain ⟨sf4, rd4⟩ := ngk_args_ok
    (σ := ⟨Function.update (Function.update σ1.loc 24 ret) 23 ret3, μ3⟩) (L := r3) hc
    (args := [v 14, k 2, v 18, v 19]) (by simp)
  refine IEnds.ngkCall (c0*((m+1)*(Nat.log 2 m+1)*(2+1)) + 20) _
    (vals := [(m : ℤ), (2 : ℤ), (pr : ℤ), (ws2 : ℤ)])
    hp4 sf4 (by simp [Expr.val, Function.update_apply, g14, e18, e19]) rd4
    (by ngkDrvOmega) (by simp [Expr.cost]; ngkDrvOmega) ?_
  rintro ret4 μ4 r4 ⟨hso4, hsub4, hden4, hseg4⟩
  -- rlist
  have hp5 := hRl lim (d+1) m n pr rOff lp ((h2Q3NSorted (h2q3ngkItems ie)).map
    (h2Q3NPair w (h2q3ngkItems ie))) μ4 r4 hS (by ngkDrvOmega) hpl
    (fun p hp => h2q3ngk_pairs_first ie hl p hp) hseg4 (by simpa [mul_comm] using hden4)
    (by ngkDrvOmega) (by ngkDrvOmega) (by ngkDrvOmega) (hword _ (by ngkDrvOmega))
  obtain ⟨sf5, rd5⟩ := ngk_args_ok
    (σ := ⟨Function.update (Function.update (Function.update σ1.loc 24 ret) 23 ret3) 24 ret4, μ4⟩)
    (L := r4) hc (args := [v 18, v 14, v 10, v 20, v 21]) (by simp)
  refine IEnds.ngkCall (c3*(m+n+1) + 20) _
    (vals := [(pr : ℤ), (m : ℤ), (n : ℤ), (rOff : ℤ), (lp : ℤ)])
    hp5 sf5 (by simp [Expr.val, Function.update_apply, g14, g10, e18, e20, e21]) rd5
    (by ngkDrvOmega) (by simp [Expr.cost]; ngkDrvOmega) ?_
  rintro ret5 μ5 r5 ⟨hso5, hsub5, hden5R, hden5L, hseg5L, hseg5Z⟩
  -- the record
  have hng : ((h2Q3NDist w (h2q3ngkItems ie)).length) ≤ m := by
    have := h2q3ngk_dist_le w (h2q3ngkItems ie); ngkDrvOmega
  refine IEnds.mono (h2q3ngkDrvRec_run (rc := rc) (r₀ := r₀)
    (ng := (h2Q3NDist w (h2q3ngkItems ie)).length) (gdT := gdT) (rOff := rOff) hS
    (by simp [Function.update_apply, e22]) (by simp [Function.update_apply, g3])
    (by simp [Function.update_apply, hret3]) (by simp [Function.update_apply, e17])
    (by simp [Function.update_apply, e20]) (by ngkDrvOmega)
    (by simp only [max_le_iff]; ngkDrvOmega)) le_rfl ?_
  rintro σ6 r6 ⟨l0, hfr, m0, m1, m2, m3, m4, hsub6, hmem6⟩
  have hflat := h2q3ngk_flat_length (c := w) (h2Q3NDist w (h2q3ngkItems ie))
    (fun b hb => h2q3ngk_dist_len ie hl b hb)
  have hflat' : (h2Q3NDist w (h2q3ngkItems ie)).flatten.length ≤ M2 := by
    rw [hflat, hM2]; exact Nat.mul_le_mul_right _ hng
  obtain ⟨F1, F2, F3, F4, F5, F6⟩ : gdT ≤ pr ∧ pr ≤ ws2 ∧ ws2 ≤ rOff ∧ rOff ≤ lp ∧ lp ≤ rc ∧
      a ≤ gdT := by ngkDrvOmega
  have hSp : (h2q3ngkSp (w := w) ie).length = m := by
    unfold h2q3ngkSp; rw [h2q3ngk_sorted_length, hpl]
  have c53 : ∀ y, y < pr → σ6.mem y = μ3 y := by
    intro y hy
    rw [hfr y (Or.inl (hy.trans_le (F2.trans (F3.trans (F4.trans F5)))))]
    show μ5 y = μ3 y
    rw [hso5 y ⟨Or.inl (hy.trans_le (F2.trans F3)), Or.inl (hy.trans_le (F2.trans (F3.trans F4)))⟩,
      hso4 y ⟨Or.inl hy, Or.inl (hy.trans_le F2)⟩]
  have c56 : ∀ y, y < rc → σ6.mem y = μ5 y := fun y hy => hfr y (Or.inl hy)
  have hsub : L ⊆ r6 := hsub1.trans (hsub3.trans (hsub4.trans (hsub5.trans hsub6)))
  have hsub3' : r3 ⊆ r6 := hsub4.trans (hsub5.trans hsub6)
  have hsub5' : r5 ⊆ r6 := hsub6
  refine ⟨l0, ?_, hsub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, m0, m1, m2, m3, m4, ?_⟩
  · intro y hy
    have hya : y < a+M1 := hy.trans_le (Nat.le_add_right _ _)
    rw [c53 y (hy.trans_le (F6.trans F1)), hso3 y ⟨Or.inl (hy.trans_le F6), Or.inl (hy.trans_le (F6.trans F1))⟩,
      hso1 y ⟨Or.inl hy, Or.inl hya⟩]
  · exact h2q3ngk_seg_tr hsegG fun y h1 h2 => by
      rw [c53 y (by clear * - h2 hflat' hpr; omega)]
  · intro z
    have hz := z.2
    have := hseg5Z z.val hz
    exact h2q3ngk_seg_tr this fun y h1 h2 => by
      simp at h2
      rw [c56 y (by clear * - h2 hz hlp hrc; omega)]
  · exact h2q3ngk_seg_tr hseg5L fun y h1 h2 => by
      simp [hSp] at h2
      rw [c56 y (by clear * - h2 hrc; omega)]
  · exact h2q3ngk_dense_mono (by simpa using hdenG) hsub3'
  · exact h2q3ngk_dense_mono (by simpa using hden5R) hsub5'
  · rw [hm]; exact h2q3ngk_dense_mono hden5L hsub5'
  · intro i h0 hi
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have := hmem6 j (by ngkDrvOmega)
    simpa using this
  · simpa using hmem6 0 (by ngkDrvOmega)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G4 `driver`: the groups record from the tail's memory facts
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

set_option maxHeartbeats 8000000 in
theorem h2q3ngkDrv_fin {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem μ1 : ℕ → ℤ} {live r1 r' : Set ℤ}
    (k : H2Q3NIObj C x hp) {σ' : State} {gdT rOff lp rc M1 M2 : ℕ}
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live)
    (hso : ∀ y, y < k.fr₂ → μ1 y = mem y) (hsub : live ⊆ r1)
    (hM1 : M1 = k.m*(3+2*k.o.F+1)) (hM2 : M2 = k.m*(3+2*k.o.F))
    (hgd : gdT = k.fr₂+M1+M1) (hro : rOff = k.fr₂+M1+M1+M2+k.m+k.m+k.m+k.m)
    (hlp : lp = rOff+h2QReqs x hp+h2QReqs x hp) (hrc : rc = lp+k.m)
    (hroom : k.fr₂+h2Q3NGrpCells k ≤ lim.space)
    (hpost : h2q3ngkMidPost k.ie (3+2*k.o.F) k.fr₂ k.o.r₀ gdT rOff lp rc μ1 r1 σ' r') :
    k.fr₂ ≤ rc ∧ rc+5 ≤ k.fr₂+h2Q3NGrpCells k ∧ (∀ z < k.fr₂, σ'.mem z = mem z) ∧
      H2Q3NGrp C Q Nb M ε ps lim x hp hn source plan b hb σ'.mem r' rc (rc+5) := by
  obtain ⟨l0, hbelow, hsubL, A1, A3, A5, dgd, dro, dlp, drc, m0, m1, m2, m3, m4, hrcm⟩ := hpost
  have hRec' := hRec
  obtain ⟨hRo, hr1, hSeg, hDense, hr1fr, hSIn, htab, hsum⟩ := hRec'
  have hE : M1+M1+M2+k.m+k.m+k.m+k.m+k.m = k.m*(6*k.o.F+16) := by
    subst hM1 hM2; ring
  have hcells : h2Q3NGrpCells k = 5+2*h2QReqs x hp+(k.m+1)*(6*k.o.F+16)+16 := rfl
  have hE6 : (k.m+1)*(6*k.o.F+16) = k.m*(6*k.o.F+16)+(6*k.o.F+16) := by ring
  have hlen : (h2q3ngkItems k.ie).length = k.m := h2q3ngkItems_length k.ie
  have hng : (h2Q3NDist (3+2*k.o.F) (h2q3ngkItems k.ie)).length ≤ k.m := by
    have := h2q3ngk_dist_le (3+2*k.o.F) (h2q3ngkItems k.ie); omega
  have hngw : (h2Q3NDist (3+2*k.o.F) (h2q3ngkItems k.ie)).length*(3+2*k.o.F) ≤ M2 := by
    rw [hM2]; exact Nat.mul_le_mul_right _ hng
  have hl : ∀ z, ∀ e ∈ k.ie z, e.length = 3+2*k.o.F := fun z e he => (htab z).2.2.2.1 e he
  have hnd : ∀ z, (k.ie z).Nodup := fun z => (htab z).2.2.2.2.1
  have hie : ∀ z e, e ∈ k.ie z ↔ h2Q3NRte k.o z e := fun z e => (htab z).2.2.2.2.2 e
  have hr0 : k.o.fr₀ ≤ k.r₂ := hr1
  have hr2 := hr1fr
  have hbase : ∀ z < k.fr₂, σ'.mem z = mem z := fun z hz => by rw [hbelow z hz, hso z hz]
  refine ⟨by omega, by omega, hbase, ?_⟩
  obtain ⟨gd, rl, rPtr, hgd1, hgd2, hgd3, hz, hsur, hsum'⟩ := h2q3ngk_grp_sem k.ie hl hnd
    (fun z e => h2Q3NRte k.o z e) hie (polyBound 64 32 [x.n]) hsum σ'.mem r' rc gdT rOff lp A1 A3 A5
    dlp (by omega)
  have hRecO := h2q3ngk_rec_frame k.o hRec.1 (fun z hz => hbase z (by omega)) (hsub.trans hsubL)
  refine ⟨k.o, _, gdT, rOff, gd, rl, rPtr, hRecO, by omega, ?_, drc, le_refl _,
    ⟨Nat.zero_le _, by omega, dgd⟩, hgd1, hgd2, hgd3, ⟨Nat.zero_le _, by omega, dro⟩, hz, hsur, hsum'⟩
  intro i hi
  simp at hi
  interval_cases i <;> simp [m0, m1, m2, m3, m4]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G4 `driver`: the driver specification
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

set_option maxHeartbeats 8000000 in
/-- The driver: the read block, `gcopy`, and the tail. -/
theorem h2q3ngkDrv_key (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (A : H2Q3NGAddr) (P : Program) (c0 c1 c2 c3 : ℕ)
    (h0 : H2Q3NSortSpec c0 A.sort P) (h1 : H2Q3NGcopySpec C Q Nb M ε ps c1 A P)
    (h2 : H2Q3NGnumSpec c2 A P) (h3 : H2Q3NRlistSpec c3 A P)
    (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (k : H2Q3NIObj C x hp)
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) (hS : Std lim)
    (hd : d+4 ≤ lim.depth) (hroom : k.fr₂+h2Q3NGrpCells k ≤ lim.space) :
    IEnds lim P d (h2q3ngkDrvBody A) ⟨frame [(b : ℤ),(k.r₂ : ℤ),(k.fr₂ : ℤ)], mem⟩ live
      (200 + ((c1*((k.m+1)*(2*k.o.F+5)+h2QReqs x hp) + 20) + (100 + ((c0*((k.m+1)*(Nat.log 2 k.m+1)*(2*k.o.F+5)) + 20) +
        ((c2*((k.m+1)*(2*k.o.F+4)) + 20) + ((c0*((k.m+1)*(Nat.log 2 k.m+1)*(2+1)) + 20) +
        ((c3*(k.m+h2QReqs x hp+1) + 20) + 100)))))))
      (fun σ' r' => ∃ rc : ℕ, σ'.loc 0 = rc ∧ k.fr₂ ≤ rc ∧ rc+5 ≤ k.fr₂+h2Q3NGrpCells k ∧
        σ'.mem rc = ((rc+5 : ℕ) : ℤ) ∧ ((rc : ℕ) : ℤ) ∈ r' ∧ (∀ z < k.fr₂, σ'.mem z = mem z) ∧
        H2Q3NGrp C Q Nb M ε ps lim x hp hn source plan b hb σ'.mem r' rc (rc+5)) := by
  have hE : H2Q3NIEnv C Q Nb M ε ps lim k mem live := ⟨hn, source, plan, b, hb, hRec⟩
  obtain ⟨rd, ra, ctx, geo, hrd, lrd, hra, lra, hgeo, lgeo, hctx, lctx, hreq, l9, l10, hF, lF,
    b1, b2, b3, b4⟩ := h2q3ngk_facts k hE
  obtain ⟨t1, t2, lt1, lt2, hinc, hfr2, htab, hlen, hsrc, hr7⟩ := h2q3ngk_gc_tab k hE
  have hW := hS.space_le
  have hc := hS.const_le
  have hroom' := hroom
  unfold h2Q3NGrpCells at hroom'
  have hE6 : (k.m+1)*(6*k.o.F+16) = k.m*(6*k.o.F+16)+(6*k.o.F+16) := by ring
  have hFw : 2*k.o.F+3 ≤ lim.space := by omega
  have hreqsW : 2*h2QReqs x hp ≤ lim.space := by omega
  rw [h2q3ngkDrvBody_eq]
  refine IEnds.ngkSeq 200 _ (h2q3ngkDrvRd_run (fr₂ := k.fr₂) (σ := ⟨frame [(b : ℤ),(k.r₂ : ℤ),(k.fr₂ : ℤ)], mem⟩)
    (r := live) hS (by simp [frame]) t1 lt1 hrd lrd hra lra hgeo lgeo hctx lctx hreq l9 l10 hF lF
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hFw
    (le_trans (by exact_mod_cast (show h2QReqs x hp ≤ lim.space by omega)) hW)) ?_
  rintro σ1 r1 ⟨f1, fm, fr, g3, g10, g13⟩
  subst r1
  have f1' : ∀ x, (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 ∨ 14 ≤ x) →
      σ1.loc x = (frame [(b : ℤ),(k.r₂ : ℤ),(k.fr₂ : ℤ)]) x := fun x hx => f1 x (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have q1 : σ1.loc 1 = k.r₂ := by rw [f1' 1 (by omega)]; simp [frame]
  have q2 : σ1.loc 2 = k.fr₂ := by rw [f1' 2 (by omega)]; simp [frame]
  obtain ⟨sf, rd⟩ := ngk_args_ok (σ := σ1) (L := live) hc (args := [v 1, v 2]) (by simp)
  have hp1 := h1 lim (d+1) k mem live k.fr₂ hE hS (by omega) (le_refl _) (by nlinarith)
  refine IEnds.ngkCall (c1*((k.m+1)*(2*k.o.F+5)+h2QReqs x hp) + 20) _
    (vals := [(k.r₂ : ℤ), (k.fr₂ : ℤ)]) (by rw [fm]; exact hp1) sf
    (by simp [Expr.val, q1, q2]) rd (by omega) (by simp [Expr.cost] <;> omega) ?_
  rintro ret μ1 r1 ⟨hret, hso, hsub, hden, hseg⟩
  obtain ⟨M1, hM1⟩ : ∃ M1, M1 = k.m*(3+2*k.o.F+1) := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M2, M2 = k.m*(3+2*k.o.F) := ⟨_, rfl⟩
  obtain ⟨gdT, hgd⟩ : ∃ g, g = k.fr₂+M1+M1 := ⟨_, rfl⟩
  obtain ⟨rOff, hro⟩ : ∃ g, g = k.fr₂+M1+M1+M2+k.m+k.m+k.m+k.m := ⟨_, rfl⟩
  obtain ⟨lp, hlp⟩ : ∃ g, g = rOff+h2QReqs x hp+h2QReqs x hp := ⟨_, rfl⟩
  obtain ⟨rc, hrc⟩ : ∃ g, g = lp+k.m := ⟨_, rfl⟩
  have hlenI : (h2q3ngkItems k.ie).length = k.m := h2q3ngkItems_length k.ie
  have hl : ∀ z, ∀ e ∈ k.ie z, e.length = 3+2*k.o.F := fun z e he => hRec.2.2.2.2.2.2.1 z |>.2.2.2.1 e he
  have hdense : oracleLightDenseSpan r1 (k.fr₂ : ℤ) ((k.m*(3+2*k.o.F+1) : ℕ) : ℤ) := by
    have : ((k.m*(3+2*k.o.F+1) : ℕ) : ℤ) = (k.m : ℤ)*(4+2*k.o.F) := by push_cast; ring
    rw [this]; exact hden
  have hspm : k.fr₂+(k.m+1)*(3*(3+2*k.o.F)+7)+2*h2QReqs x hp+5 ≤ lim.space := by
    have : (k.m+1)*(3*(3+2*k.o.F)+7) = (k.m+1)*(6*k.o.F+16) := by ring
    omega
  have hmid := h2q3ngkDrvMid (lim := lim) (P := P) (d := d) (A := A) (c0 := c0) (c2 := c2) (c3 := c3)
    (n := h2QReqs x hp) (w := 3+2*k.o.F) (a := k.fr₂) (r₀ := k.o.r₀) (m := k.m) (M1 := M1) (M2 := M2)
    (gdT := gdT) (rOff := rOff) (lp := lp) (rc := rc) k.ie
    (σ := ⟨Function.update σ1.loc 14 ret, μ1⟩) (L := r1) hS (by omega) h0 h2 h3 hl hlenI hM1 hM2 hgd hro hlp hrc
    (by simp [Function.update_apply, q2]) (by simp [Function.update_apply, g3])
    (by simp [Function.update_apply, g10]) (by simp [Function.update_apply, g13]; omega)
    (by simp [Function.update_apply, hret]) hspm (by omega) hseg hdense
  refine hmid.mono ?_ ?_
  · simp only [show 3+2*k.o.F+1+1 = 2*k.o.F+5 from by omega, show 3+2*k.o.F+1 = 2*k.o.F+4 from by omega]
    exact le_rfl
  · intro σ' r' hpost
    obtain ⟨hf1, hf2, hf3, hf4⟩ := h2q3ngkDrv_fin k hRec (fun y hy => hso y (Or.inl hy)) hsub hM1 hM2 hgd hro hlp hrc
      hroom hpost
    exact ⟨rc, hpost.1, hf1, hf2, hpost.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hf3, hf4⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G4 `driver`: the specification, the part and `_done`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3ngkDrv_spec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (A : H2Q3NGAddr) (P : Program) (c0 c1 c2 c3 : ℕ)
    (hP : P[A.driver]? = some (h2q3ngkDrvBody A))
    (h0 : H2Q3NSortSpec c0 A.sort P) (h1 : H2Q3NGcopySpec C Q Nb M ε ps c1 A P)
    (h2 : H2Q3NGnumSpec c2 A P) (h3 : H2Q3NRlistSpec c3 A P) :
    H2Q3NGDriverSpec C Q Nb M ε ps (2*c0+c1+c2+c3+700) A P := by
  intro lim d x _ hp hn source plan b hb mem live k hRec hS hd hroom
  refine ⟨h2q3ngkDrvBody A, hP, ?_⟩
  have key := h2q3ngkDrv_key C Q Nb M ε ps A P c0 c1 c2 c3 h0 h1 h2 h3 lim d hn source plan b hb mem
    live k hRec hS hd hroom
  have hc := h2q3ngk_drv_cost c0 c1 c2 c3 k.m k.o.F (h2QReqs x hp)
  have hT : 200 + ((c1*((k.m+1)*(2*k.o.F+5)+h2QReqs x hp) + 20) + (100 + ((c0*((k.m+1)*(Nat.log 2 k.m+1)*(2*k.o.F+5)) + 20) +
        ((c2*((k.m+1)*(2*k.o.F+4)) + 20) + ((c0*((k.m+1)*(Nat.log 2 k.m+1)*3) + 20) +
        ((c3*(k.m+h2QReqs x hp+1) + 20) + 100)))))) ≤
      (2*c0+c1+c2+c3+700)*(h2Q3NGrpWork k+1) := by
    unfold h2Q3NGrpWork
    omega
  obtain ⟨σ', t, r', he, ht, rc, l0, hf1, hf2, hm0, hlive, hbase, hgrp⟩ := key
  exact ⟨σ', t, r', rc, ht.trans hT, he, l0, hf1, hf2, hm0, hlive, hbase, hgrp⟩

def h2q3ngkDrvPart (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (c0 c1 c2 c3 : ℕ) : H2Q3NGPart 1 (fun A _ => A.driver)
    (fun A P => H2Q3NSortSpec c0 A.sort P ∧ H2Q3NGcopySpec C Q Nb M ε ps c1 A P ∧
      H2Q3NGnumSpec c2 A P ∧ H2Q3NRlistSpec c3 A P)
    (H2Q3NGDriverSpec C Q Nb M ε ps (2*c0+c1+c2+c3+700)) where
  lib A := [h2q3ngkDrvBody A]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst hneed
    have hA : A.driver = base := by simpa using hown 0
    have hP : P[A.driver]? = some (h2q3ngkDrvBody A) := by
      rw [hA]; simpa using hinst 0 (by simp)
    obtain ⟨n0, n1, n2, n3⟩ := hneed
    exact h2q3ngkDrv_spec C Q Nb M ε ps A P c0 c1 c2 c3 hP n0 n1 n2 n3

/-- (G4, M) -/
theorem h2q3ngrp_g4_driver_done : stub_pi% @h2q3ngrp_g4_driver.stmt :=
  fun C Q Nb M ε ps c0 c1 c2 c3 => ⟨2*c0+c1+c2+c3+700, ⟨h2q3ngkDrvPart C Q Nb M ε ps c0 c1 c2 c3⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`: `h2q3ngrp_cost`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3ngkc_logm (m n : ℕ) (hm : m ≤ polyBound 64 32 [n]) :
    Nat.log 2 m+1 ≤ 97*(Nat.log 2 n+1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp; omega
  have h1 : n+1 ≤ 2^(Nat.log 2 n+1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : (n+1)^32 ≤ (2^(Nat.log 2 n+1))^32 := Nat.pow_le_pow_left h1 _
  have h3 : m < 2^(64+32*(Nat.log 2 n+1)+1) := by
    have : polyBound 64 32 [n] ≤ 2^64*2^(32*(Nat.log 2 n+1)) := by
      unfold polyBound
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      calc 2^64*(n+1)^32 ≤ 2^64*(2^(Nat.log 2 n+1))^32 := Nat.mul_le_mul_left _ h2
        _ = _ := by rw [← pow_mul, mul_comm (Nat.log 2 n+1) 32]
    have e : 2^(64+32*(Nat.log 2 n+1)+1) = 2*(2^64*2^(32*(Nat.log 2 n+1))) := by ring
    have : 0 < 2^64*2^(32*(Nat.log 2 n+1)) := by positivity
    omega
  have := Nat.log_lt_of_lt_pow (by omega) h3
  omega

theorem h2q3ngkc_logn (x : OracleInst) [NeZero x.p] (hReg : h2Regular 0 (foldedScratchOracleTask.pars x)) :
    Nat.log 2 x.n+1 ≤ h2Env (foldedScratchOracleTask.pars x) := by
  obtain ⟨hN,hs,hp2,hpb⟩ := hReg
  set pars := foldedScratchOracleTask.pars x with hpars
  have hnx : parN pars = x.n := rfl
  have hb0 : fullFoldWitnessBlockExponent+1/10^14 ≤ 1 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have hbpos : 0 < fullFoldWitnessBlockExponent+1/10^14 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have hn1 : 1 ≤ x.n := by
    by_contra h
    have h0 : x.n = 0 := by omega
    have : (parP pars : ℝ) ≤ 0 := by
      have := hpb
      rw [hnx, h0, Nat.cast_zero, Real.zero_rpow hbpos.ne'] at this
      exact_mod_cast this
    have : (2 : ℝ) ≤ parP pars := by exact_mod_cast hp2
    linarith
  have hℓ : Nat.log 2 x.n+1 ≤ x.n := by
    have := Nat.log_lt_self 2 (show x.n ≠ 0 by omega)
    have h2 := Nat.lt_pow_self (by norm_num : 1 < 2) (n := Nat.log 2 x.n)
    omega
  have h1 : parN pars ≤ parN pars^2*(Nat.log 2 (parU pars+1)+1) := by
    have : parN pars ≤ parN pars^2 := by nlinarith
    exact this.trans (Nat.le_mul_of_pos_right _ (by omega))
  have := h1.trans (h2EnvU_le pars)
  omega

theorem h2q3ngkc_facts {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (hH : H2Q3NHyp C Q M ε) (k : H2Q3NIObj C x hp)
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live)
    (hreg : h2Regular (max Q.N (max Nb M.N)) (foldedScratchOracleTask.pars x)) :
    k.o.F = Q.F ∧ (∀ hreq : ∀ z, k.o.D.request z < k.o.D.tags,
      H2MInventory M (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC)) := by
  have hregQ : h2Regular Q.N (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (le_max_left _ _) hreg
  have hregNb : h2Regular Nb (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (le_trans (le_max_left _ _) (le_max_right _ _)) hreg
  obtain ⟨ho, -⟩ := hRec
  obtain ⟨-, -, -, hB, -, hPol, -, hSmp, -⟩ := ho
  obtain ⟨-, hD, -, -⟩ := hB
  obtain ⟨-, hNat, -, -, hReg⟩ := hD
  obtain ⟨hF, hS, hNh, hUM, hPack⟩ := hReg hregQ
  exact ⟨hF, fun hreq => h2q3nsc_inv_aux hH k.o.G hF hS hNh hUM hPack k.o.sel k.o.entC k.o.smp
    hPol hSmp hregNb hreq⟩

theorem h2q3ngrp_cost_done : stub_pi% @h2q3ngrp_cost.stmt := by
  intro C Q Nb M ε ps hH
  obtain ⟨Kabs, Nabs, habs⟩ := h2q3nsc_absorb 0
  obtain ⟨KB, hKB⟩ := h2q3ngkc_env M
  refine ⟨97*(2*Q.F+5)*(KB+1)+Kabs+1, max Nabs (max Q.N (max Nb M.N)), ?_⟩
  intro lim x _ hp hn source plan b hb mem live k hRec hreg
  have hregA : h2Regular Nabs (foldedScratchOracleTask.pars x) := h2Regular_mono (le_max_left _ _) hreg
  have hreg' : h2Regular (max Q.N (max Nb M.N)) (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (le_max_right _ _) hreg
  have hreg0 : h2Regular 0 (foldedScratchOracleTask.pars x) := h2Regular_mono (Nat.zero_le _) hreg
  have hregM : h2Regular M.N (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (le_trans (le_max_right _ _) (le_max_right _ _)) hreg'
  obtain ⟨hF, hInv⟩ := h2q3ngkc_facts hH k hRec hreg'
  obtain ⟨hreq, hlink⟩ := h2q3ngkc_link k hRec
  have hI := (hInv hreq hregM).2.2
  have hsum : (k.m : ℝ) ≤ M.rowC*(x.n : ℝ)^(savedHighSparseIncidenceExponent
      (h2Phase (foldedScratchOracleTask.pars x)) M.rate) := by
    have : k.m ≤ ∑ z, ((h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).route z).card := by
      unfold H2Q3NIObj.m; exact Finset.sum_le_sum fun z _ => hlink z
    exact (Nat.cast_le.mpr this).trans hI
  have hB := hKB x hreg0 k.m hsum
  have hBn : k.m*(Nat.log 2 x.n+1) ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1) := by
    exact_mod_cast hB
  have hlogn := h2q3ngkc_logn x hreg0
  have hlogm := h2q3ngkc_logm k.m x.n hRec.2.2.2.2.2.2.2
  have hreqs : h2QReqs x hp ≤ Kabs*(h2Env (foldedScratchOracleTask.pars x)+1) := by
    have h1 := habs x hp hregA
    have h2 : ((h2QReqs x hp : ℕ) : ℝ) ≤ ((h2QReqs x hp : ℕ) : ℝ)*(((h2QSites x hp : ℝ)+1)^0*
        (((Nat.log 2 (h2QReqs x hp) : ℕ) : ℝ)+1)) := by
      have : (0 : ℝ) ≤ ((h2QReqs x hp : ℕ) : ℝ) := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ ((Nat.log 2 (h2QReqs x hp) : ℕ) : ℝ) := Nat.cast_nonneg _
      simp only [pow_zero, one_mul]
      nlinarith
    exact_mod_cast h2.trans h1
  unfold h2Q3NGrpWork
  rw [hF]
  set E := h2Env (foldedScratchOracleTask.pars x) with hE
  set ℓ := Nat.log 2 x.n with hℓ
  have step1 : (k.m+1)*(Nat.log 2 k.m+1)*(2*Q.F+5) ≤ (2*Q.F+5)*97*(k.m*(ℓ+1)+(ℓ+1)) := by
    calc (k.m+1)*(Nat.log 2 k.m+1)*(2*Q.F+5) ≤ (k.m+1)*(97*(ℓ+1))*(2*Q.F+5) := by gcongr
      _ = _ := by ring
  have step2 : (2*Q.F+5)*97*(k.m*(ℓ+1)+(ℓ+1)) ≤ (2*Q.F+5)*97*(KB*(E+1)+E) :=
    Nat.mul_le_mul_left _ (by omega)
  have step3 : (2*Q.F+5)*97*(KB*(E+1)+E) ≤ 97*(2*Q.F+5)*(KB+1)*(E+1) := by
    have : KB*(E+1)+E ≤ (KB+1)*(E+1) := by nlinarith
    calc (2*Q.F+5)*97*(KB*(E+1)+E) ≤ (2*Q.F+5)*97*((KB+1)*(E+1)) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  nlinarith [step1, step2, step3, hreqs]


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`: the every-input caps
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- (caps, math S) -/
theorem h2q3ngrp_caps_done : stub_pi% @h2q3ngrp_caps.stmt := by
  intro C Q Nb M ε ps
  refine ⟨C.g.sizes.length+300, 200, ?_⟩
  intro lim x _ hp hn source plan b hb mem live kk hR
  set ℓ := C.g.sizes.length with hℓ
  set S := h2QSites x hp with hS
  set Qv := ((foldedScratchOracleTask.pars x).map (·+1)).prod with hQv
  have hQ : 1 ≤ Qv := h2q3nsm_Q_pos _
  obtain ⟨ho, -, -, -, -, -, -, hm⟩ := hR
  obtain ⟨hF, hcap, -, -, -⟩ := h2q3nsm_base_facts kk.o ho
  have hFS : kk.o.F ≤ S := hcap.1
  have hW1 : S+1 ≤ h2Q3SW ℓ S := by
    have h1 : S < 2^S := Nat.lt_two_pow_self
    have h2 : 2^S ≤ 128*(ℓ+2)*2^S := Nat.le_mul_of_pos_left _ (by omega : 0 < 128*(ℓ+2))
    show S+1 ≤ 128*(ℓ+2)*2^S
    omega
  have hmP := h2q3nsm_pb_P x kk.m (by simpa [H2Q3NIObj.m] using hm)
  have hlog : h2q3nsmPB Qv 65 32 (Nat.log 2 kk.m+1) :=
    h2q3nsmPB_le (Nat.add_le_add_right (Nat.log_le_self 2 kk.m) 1) hmP
  have hWp := h2q3nsm_pb_W x hp ℓ
  have h7 : h2q3nsmPB Qv 3 0 7 := h2q3nsmPB_const (by norm_num) hQ
  have h22 : h2q3nsmPB Qv 5 0 22 := h2q3nsmPB_const (by norm_num) hQ
  have h2c : h2q3nsmPB Qv 5 0 19 := h2q3nsmPB_const (by norm_num) hQ
  have hF7 := h2q3nsmPB_le (y := 2*kk.o.F+5) (y' := 7*h2Q3SW ℓ S) (by omega)
    (h2q3nsmPB_mul h7 hWp)
  have hF22 := h2q3nsmPB_le (y := 6*kk.o.F+16) (y' := 22*h2Q3SW ℓ S) (by omega)
    (h2q3nsmPB_mul h22 hWp)
  have hrq := h2q3nsm_pb_reqs x hp
  have hX := h2q3nsmPB_mul (h2q3nsmPB_mul hmP hlog) hF7
  have hA1 := h2q3nsmPB_mul hmP hF22
  have hA2 := h2q3nsmPB_add hrq hrq
  constructor
  · have hsum := h2q3nsmPB_add
      (h2q3nsmPB_mono (a' := ℓ+299) (b' := 200) hQ (by omega) (by omega) hX)
      (h2q3nsmPB_mono (a' := ℓ+299) (b' := 200) hQ (by omega) (by omega) hrq)
    refine h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_le ?_ hsum)
    unfold h2Q3NGrpWork H2Q3NIObj.m at *
    omega
  · have t1 := h2q3nsmPB_mono (a' := ℓ+298) (b' := 200) hQ (by omega) (by omega) hA1
    have t2 := h2q3nsmPB_mono (a' := ℓ+298) (b' := 200) hQ (by omega) (by omega) hA2
    have t3 := h2q3nsmPB_mono (a' := ℓ+299) (b' := 200) hQ (by omega) (by omega) h2c
    have hs := h2q3nsmPB_add (h2q3nsmPB_mono (a' := ℓ+299) (b' := 200) hQ (by omega) (by omega)
      (h2q3nsmPB_add t1 t2)) t3
    refine h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_le ?_ hs)
    unfold h2Q3NGrpCells H2Q3NIObj.m at *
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
Here the same composition uses their proved `_done`
versions, so `frontierH2Q3N_groups_final` depends only on the standard axioms.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3ngrp_kit_final (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) : Nonempty (H2Q3NGKit C Q Nb M ε ps) := by
  obtain ⟨c0, ⟨X0⟩⟩ := h2q3nlib_sort_done
  obtain ⟨c1, ⟨X1⟩⟩ := h2q3ngrp_g1_gcopy_done C Q Nb M ε ps
  obtain ⟨c2, ⟨X2⟩⟩ := h2q3ngrp_g2_gnum_done
  obtain ⟨c3, ⟨X3⟩⟩ := h2q3ngrp_g3_rlist_done
  obtain ⟨c4, ⟨X4⟩⟩ := h2q3ngrp_g4_driver_done C Q Nb M ε ps c0 c1 c2 c3
  exact ⟨⟨c0,c1,c2,c3,c4,X0.toNG (fun A => A.sort),X1,X2,X3,X4⟩⟩

theorem frontierH2Q3N_groups_final : stub_pi% @frontierH2Q3N_groups.stmt :=
  fun C Q Nb M ε ps hH => by
  obtain ⟨K₁, N, hcost⟩ := h2q3ngrp_cost_done C Q Nb M ε ps hH
  obtain ⟨s, k, hcap⟩ := h2q3ngrp_caps_done C Q Nb M ε ps
  obtain ⟨K⟩ := h2q3ngrp_kit_final C Q Nb M ε ps
  exact ⟨h2q3ngrpStage C Q Nb M ε ps K K₁ N s k hcost hcap⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I1 `iroute`: the query code and the zeroing loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- `qcode(qa, n)`: `Σ_j mem[qa+j]·5^j`. Registers `0 qa, 1 n, 2 t, 3 acc, 4 x, 5 pw, 6 tmp`. -/
def h2q3nikQcBody : List Sm :=
  [.ld 4 (v 0 +' v 2), .set 6 (v 4 *' v 5), .set 3 (v 3 +' v 6), .set 5 (v 5 *' k 5)]
def h2q3nikQc : Stmt :=
  smStmt [.set 3 (k 0), .set 5 (k 1)] ;; (Stmt.for 2 (v 1) (smStmt h2q3nikQcBody) ;;
    smStmt [.set 0 (v 3)])

/-- The partial code of the first `j` letters. -/
def nikQcSum (f : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, f i * 5^i

section

variable {lim : Limits} {P : Program} {d : ℕ} (E : SmEnv)

theorem nikQc_iter (qa n : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ n, (smIter E h2q3nikQcBody 2 (smRun E [.set 3 (k 0), .set 5 (k 1)] (m3init [qa, n] μ r0)) j).ρ 0 = qa ∧
      (smIter E h2q3nikQcBody 2 (smRun E [.set 3 (k 0), .set 5 (k 1)] (m3init [qa, n] μ r0)) j).ρ 1 = n ∧
      (smIter E h2q3nikQcBody 2 (smRun E [.set 3 (k 0), .set 5 (k 1)] (m3init [qa, n] μ r0)) j).ρ 2 = j ∧
      (smIter E h2q3nikQcBody 2 (smRun E [.set 3 (k 0), .set 5 (k 1)] (m3init [qa, n] μ r0)) j).ρ 3 =
        nikQcSum (fun i => (μ (qa+i)).toNat) j ∧
      (smIter E h2q3nikQcBody 2 (smRun E [.set 3 (k 0), .set 5 (k 1)] (m3init [qa, n] μ r0)) j).ρ 5 = 5^j ∧
      (smIter E h2q3nikQcBody 2 (smRun E [.set 3 (k 0), .set 5 (k 1)] (m3init [qa, n] μ r0)) j).μ = μ ∧
      (smIter E h2q3nikQcBody 2 (smRun E [.set 3 (k 0), .set 5 (k 1)] (m3init [qa, n] μ r0)) j).r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, m3init, Sm.step, slEv, nikQcSum, Function.update_apply]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h5, hm, hr⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E h2q3nikQcBody 2 (smRun E [.set 3 (k 0), .set 5 (k 1)] (m3init [qa, n] μ r0)) j = s at *
    simp only [smRun, h2q3nikQcBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, h5, hm, hr]
    simp [nikQcSum, Finset.sum_range_succ, pow_succ]


theorem nikQc_cost (qa n : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    m3cost E [.set 3 (k 0), .set 5 (k 1)] h2q3nikQcBody [.set 0 (v 3)] 2 (v 1) n (m3init [qa, n] μ r0)
      ≤ 60*n+60 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, h2q3nikQcBody, Finset.sum_const]
  omega

include E in
theorem nikQc_imeets {B p : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3nikQc)
    (qa n : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hw : 5^(n+1) ≤ B) (hq : qa+n ≤ B)
    (hl : ∀ i < n, 0 ≤ μ (qa+i) ∧ (μ (qa+i)).toNat ≤ 4 ∧ ((qa+i : ℕ) : ℤ) ∈ r0 ∧ qa+i < lim.space)
    (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d [(qa : ℤ),(n : ℤ)] μ r0 (60*n+60)
      fun ret μ' r' => ret = ((nikQcSum (fun i => (μ (qa+i)).toNat) n : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := nikQc_iter E qa n μ r0
  have hp5 : 1 ≤ 5^(n+1) := Nat.one_le_pow _ _ (by omega)
  have hf : ∀ i, (fun i => (μ (qa+i)).toNat) i ≤ 4 ∨ n ≤ i := by
    intro i; by_cases h : i < n
    · left; exact (hl i h).2.1
    · right; omega
  have h5 : ∀ j ≤ n, 5^j ≤ 5^n := fun j hj => Nat.pow_le_pow_right (by omega) hj
  have h5' : 5^(n+1) = 5*5^n := by ring
  have hlt : ∀ j ≤ n, nikQcSum (fun i => (μ (qa+i)).toNat) j < 5^j := by
    intro j hj
    induction j with
    | zero => simp [nikQcSum]
    | succ j ih =>
      have := ih (by omega)
      have h := (hl j (by omega)).2.1
      simp only [nikQcSum, Finset.sum_range_succ] at this ⊢
      have : (μ (qa+j)).toNat * 5^j ≤ 4*5^j := Nat.mul_le_mul_right _ h
      rw [pow_succ]; omega
  refine (m3proc3_imeets (d := d) E hB [.set 3 (k 0), .set 5 (k 1)] [.set 0 (v 3)] h2q3nikQcBody 2 (v 1) n
    [qa, n] μ r0 hp ?_ ?_ ?_ ?_ ?_ hn).mono (nikQc_cost E qa n μ r0) ?_
  · simp only [smOk, Sm.ok, Sm.step, slRok, slEv, and_true]
    omega
  · simp [h2q3nikQcBody, Sm.dest]
  · intro j hj
    obtain ⟨h0, h1, h2, h3, h5, hm, hr⟩ := hit j hj
    generalize smIter E h2q3nikQcBody 2 (smRun E [.set 3 (k 0), .set 5 (k 1)] (m3init [qa, n] μ r0)) j = s at *
    simp only [slRok, slEv, h1]; exact ⟨trivial, trivial⟩
  · intro j hj
    obtain ⟨h0, h1, h2, h3, h5, hm, hr⟩ := hit j hj.le
    generalize smIter E h2q3nikQcBody 2 (smRun E [.set 3 (k 0), .set 5 (k 1)] (m3init [qa, n] μ r0)) j = s at *
    obtain ⟨c0, c1, c2, c3⟩ := hl j hj
    have l1 := hlt j hj.le
    have p1 : 5^j ≤ 5^n := Nat.pow_le_pow_right (by omega) hj.le
    have p2 : 5^(j+1) ≤ 5^n*5 := by rw [pow_succ]; omega
    have : (μ (qa+j)).toNat * 5^j ≤ 4*5^j := Nat.mul_le_mul_right _ c1
    simp only [smOk, h2q3nikQcBody, Sm.ok, Sm.step, slRok, slEv, h0, h1, h2, h3, h5, hm, hr,
      Function.update_apply, and_true, Int.toNat_natCast]
    simp
    have p5 : 5 ≤ 5^(n+1) := by
      calc 5 = 5^1 := by norm_num
        _ ≤ 5^(n+1) := Nat.pow_le_pow_right (by omega) (by omega)
    have e5 : 5^(n+1) = 5*5^n := by ring
    have c2' : ((qa : ℤ) + (j : ℤ)) ∈ r0 := by exact_mod_cast c2
    refine ⟨⟨by omega, c3, c2', c0⟩, by omega, by omega, by omega, by nlinarith⟩
  · trivial
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, h1', h2', h3', h5', hm, hr⟩ := hit n le_rfl
    unfold m3fin at h1 h2 h3
    generalize smIter E h2q3nikQcBody 2 (smRun E [.set 3 (k 0), .set 5 (k 1)] (m3init [qa, n] μ r0)) n = s at *
    simp only [smRun, Sm.step, slEv, Function.update_apply] at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; simp [h3']
    · rw [h2]; exact hm
    · rw [← hr]; exact h3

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
# H2 / Q3, owners `incid`, I1 `iroute`: the shell loop `shells(u, qa, X)`

The number of visible shells `dd ≥ lo` whose resolved count in `ω` (code `X`) differs from
`ρ dd + w dd`; the shell masks come from `smask`, no table.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- Registers `0 u, 1 qa, 2 X, 3 n, 4 L, 5 lo, 6 viol, 7 dd, 8 m, 9 c, 10 ρ, 11 w, 12 tgt, 13 b,
14 L+1`. -/
def h2q3nikShPre : List Sm :=
  [.ld 3 (v 0), .ld 4 (v 0 +' k 2), .ld 5 (v 0 +' k 3), .set 6 (k 0), .set 14 (v 4 +' k 1)]
def h2q3nikShBody (pSm c0 : ℕ) : List Sm :=
  [.call pSm [v 1, v 3, v 7] 8, .call c0 [v 2, k 0, v 8, k 0, v 3] 9,
   .ld 10 ((v 0 +' k 11) +' v 7), .ld 11 (((v 0 +' k 12) +' v 4) +' v 7), .set 12 (v 10 +' v 11),
   .set 13 (k 0), .cset (.lt (v 9) (v 12)) 13 (k 1), .cset (.lt (v 12) (v 9)) 13 (k 1),
   .cset (.lt (v 7) (v 5)) 13 (k 0), .set 6 (v 6 +' v 13)]
def h2q3nikShPost : List Sm := [.set 0 (v 6)]
def h2q3nikShells (pSm c0 : ℕ) : Stmt :=
  smStmt h2q3nikShPre ;; (Stmt.for 7 (v 14) (smStmt (h2q3nikShBody pSm c0)) ;; smStmt h2q3nikShPost)

/-- The call oracles: `smask` and the `G0` scan. -/
def nikEsh (pSm c0 : ℕ) : SmEnv where
  O := fun p args μ =>
    if p = pSm then nikMkSum (fun i => μ (args.getD 0 0 + args.getD 1 0 + i)) (args.getD 2 0) (args.getD 1 0)
    else if p = c0 then h2q3sS h2q3sG0 (args.getD 0 0) 0 (args.getD 2 0) 0 (args.getD 4 0) else 0
  Mf := fun _ _ μ => μ
  Rf := fun _ _ r => r
  Tc := fun p args => if p = pSm then 60*(args.getD 1 0)+60 else 700*(args.getD 4 0+1)

/-- The shell mismatch indicators. -/
def nikBad (X n lo : ℕ) (R W : ℕ → ℕ) (f : ℕ → ℤ) (dd : ℕ) : ℕ :=
  h2q3sBad h2q3sG0 X 0 0 n lo 1 1 R W (fun e => nikMkSum f e n) dd

theorem nikBad_eq (X n lo : ℕ) (R W : ℕ → ℕ) (f : ℕ → ℤ) (dd : ℕ) :
    nikBad X n lo R W f dd = if lo ≤ dd ∧ h2q3sS h2q3sG0 X 0 (nikMkSum f dd n) 0 n ≠ R dd + W dd
      then 1 else 0 := by
  simp [nikBad, h2q3sBad]

section

variable (pSm c0 : ℕ)

/-- Memory data of the context for the loop. -/
structure NikShData (μ : ℕ → ℤ) (r0 : Set ℤ) (u n L lo : ℕ) (R W : ℕ → ℕ) : Prop where
  hn : μ u = n
  hL : μ (u+2) = L
  hj : μ (u+3) = lo
  hR : ∀ dd ≤ L, μ (u+11+dd) = R dd
  hW : ∀ dd ≤ L, μ (u+12+L+dd) = W dd
  lu : ((u : ℕ) : ℤ) ∈ r0
  lu2 : ((u+2 : ℕ) : ℤ) ∈ r0
  lu3 : ((u+3 : ℕ) : ℤ) ∈ r0
  lR : ∀ dd ≤ L, ((u+11+dd : ℕ) : ℤ) ∈ r0
  lW : ∀ dd ≤ L, ((u+12+L+dd : ℕ) : ℤ) ∈ r0

theorem nikSh_iter (hne : pSm ≠ c0) (u qa X n L lo : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (R W : ℕ → ℕ)
    (hD : NikShData μ r0 u n L lo R W) :
    ∀ j ≤ L+1, let s0 := smRun (nikEsh pSm c0) h2q3nikShPre (m3init [u, qa, X] μ r0)
      let s := smIter (nikEsh pSm c0) (h2q3nikShBody pSm c0) 7 s0 j
      s.ρ 0 = u ∧ s.ρ 1 = qa ∧ s.ρ 2 = X ∧ s.ρ 3 = n ∧ s.ρ 4 = L ∧ s.ρ 5 = lo ∧ s.ρ 14 = L+1 ∧
      s.ρ 7 = j ∧ s.ρ 6 = ∑ dd ∈ Finset.range j, nikBad X n lo R W (fun i => μ (qa+n+i)) dd ∧
      s.μ = μ ∧ s.r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, h2q3nikShPre, m3init, Sm.step, slEv, Function.update_apply, hD.hn, hD.hL, hD.hj]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h4, h5, h14, h7, h6, hm, hr⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter (nikEsh pSm c0) (h2q3nikShBody pSm c0) 7
      (smRun (nikEsh pSm c0) h2q3nikShPre (m3init [u, qa, X] μ r0)) j = s at *
    have hRj : (μ (u+11+j)).toNat = R j := by rw [hD.hR j (by omega)]; simp
    have hWj : (μ (u+12+L+j)).toNat = W j := by rw [hD.hW j (by omega)]; simp
    simp [smRun, h2q3nikShBody, Sm.step, slEv, nikEsh, Cn.b, Function.update_apply, h0, h1, h2, h3, h4, h5,
      h14, h7, h6, hm, hr, hne.symm, hRj, hWj, h2q3sBad]
    split_ifs <;> simp_all [Function.update_apply] <;> (rw [Finset.sum_range_succ, nikBad_eq]; simp_all <;> omega)

theorem nikSh_cost_iter (hne : pSm ≠ c0) (u qa X n L lo : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (R W : ℕ → ℕ) (hD : NikShData μ r0 u n L lo R W) (j : ℕ) (hj : j ≤ L+1) :
    smCost (nikEsh pSm c0) (h2q3nikShBody pSm c0)
      (smIter (nikEsh pSm c0) (h2q3nikShBody pSm c0) 7
        (smRun (nikEsh pSm c0) h2q3nikShPre (m3init [u, qa, X] μ r0)) j) ≤ 900*(n+1) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h14, h7, h6, hm, hr⟩ := nikSh_iter pSm c0 hne u qa X n L lo μ r0 R W hD j hj
  generalize smIter (nikEsh pSm c0) (h2q3nikShBody pSm c0) 7
    (smRun (nikEsh pSm c0) h2q3nikShPre (m3init [u, qa, X] μ r0)) j = s at *
  simp [smCost, h2q3nikShBody, Sm.cost, Expr.cost, Sm.step, slEv, nikEsh, Cn.b, Cn.cost, Function.update_apply,
    h0, h1, h2, h3, h4, h5, h14, h7, hne.symm]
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
# H2 / Q3, owners `incid`, I1 `iroute`: `shells` as a procedure
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {B : ℕ} (pSm c0 : ℕ)

theorem nikSh_ok_iter (hne : pSm ≠ c0) (hB : (B : ℤ) ≤ lim.word) (d u qa X n L lo : ℕ) (μ : ℕ → ℤ)
    (r0 : Set ℤ) (R W : ℕ → ℕ) (hD : NikShData μ r0 u n L lo R W)
    (hsm : P[pSm]? = some h2q3nikMask) (hc0 : H2q3sCntAt lim P c0 h2q3sG0 (d+1) n)
    (hdep : d < lim.depth) (hX : X < 5^n) (hw : 5^(n+1) ≤ B) (hsB : lim.space ≤ B)
    (hsp : u+12+L+L < lim.space) (hRW : ∀ dd ≤ L, R dd ≤ n ∧ W dd ≤ n)
    (hqa : ∀ i < n, qa+n+i < lim.space ∧ ((qa+n+i : ℕ) : ℤ) ∈ r0) (hqB : qa+n+n+1 ≤ B) (hqs : qa+n+n ≤ lim.space) (hnB : n+n+1 ≤ B)
    (j : ℕ) (hj : j < L+1) :
    smOk (nikEsh pSm c0) lim P d B (h2q3nikShBody pSm c0)
      (smIter (nikEsh pSm c0) (h2q3nikShBody pSm c0) 7
        (smRun (nikEsh pSm c0) h2q3nikShPre (m3init [u, qa, X] μ r0)) j) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h14, h7, h6, hm, hr⟩ := nikSh_iter pSm c0 hne u qa X n L lo μ r0 R W hD j hj.le
  generalize smIter (nikEsh pSm c0) (h2q3nikShBody pSm c0) 7
    (smRun (nikEsh pSm c0) h2q3nikShPre (m3init [u, qa, X] μ r0)) j = s at *
  have hRj : (μ (u+11+j)).toNat = R j := by rw [hD.hR j (by omega)]; simp
  have hWj : (μ (u+12+L+j)).toNat = W j := by rw [hD.hW j (by omega)]; simp
  have hRW' := hRW j (by omega)
  have hc : ∀ (r1 : Set ℤ) (m : ℕ), m < 2^n → r0 ⊆ r1 → True := fun _ _ _ _ => trivial
  simp [smOk, h2q3nikShBody, Sm.ok, Sm.step, slEv, slRok, nikEsh, Cn.b, Cn.ok, Function.update_apply,
    h0, h1, h2, h3, h4, h5, h14, h7, hne.symm, hm, hr, hRj, hWj]
  have hnW : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ B := by exact_mod_cast (by omega : n ≤ B)
    linarith
  have h25 : 2^(n+1) ≤ B := le_trans (Nat.pow_le_pow_left (by norm_num) _) hw
  have h5n : 5^n < 5^(n+1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  refine ⟨⟨hdep, fun r1 hr1 => ?_⟩, ⟨hdep, fun r1 hr1 => ?_⟩, ?_⟩
  · refine (nikMask_imeets (d' := d+1) hB hsm qa n j μ r1 h25 hqB hqs
      (fun i hi => hr1 (hr ▸ (hqa i hi).2)) hnW).mono le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, hr1.trans h3⟩
  · have hm2 : nikMkSum (fun i => μ (qa+n+i)) j n < 2^n := nikMkSum_lt _ _ _
    have hm3 : 2^n ≤ 5^n := Nat.pow_le_pow_left (by norm_num) _
    refine (hc0 μ r1 X 0 _ 0 hX (by positivity) (by omega) (by positivity)).mono le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rw [h3]; exact hr1⟩
  · have hsum : ∑ dd ∈ Finset.range j, nikBad X n lo R W (fun i => μ (qa+n+i)) dd ≤ j := by
      calc _ ≤ ∑ dd ∈ Finset.range j, 1 := Finset.sum_le_sum fun dd _ => by
            rw [nikBad_eq]; split_ifs <;> omega
        _ = j := by simp
    have n1 : 0 ≤ μ (u+11+j) := by rw [hD.hR j (by omega)]; positivity
    have n2 : 0 ≤ μ (u+12+L+j) := by rw [hD.hW j (by omega)]; positivity
    have l1 := hD.lR j (by omega)
    have l2 := hD.lW j (by omega)
    have l1' : ((u : ℤ) + 11 + j) ∈ r0 := by push_cast at l1; exact l1
    have l2' : ((u : ℤ) + 12 + L + j) ∈ r0 := by push_cast at l2; exact l2
    have hs6 : s.ρ 6 ≤ j := h6 ▸ hsum
    refine ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega, l1', n1⟩,
      ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega, l2', n2⟩, by omega, fun _ => by omega, ?_⟩
    split_ifs <;> simp [Function.update_apply] <;> omega

theorem nikShells_imeets {p : ℕ} (hne : pSm ≠ c0) (hB : (B : ℤ) ≤ lim.word) (d u qa X n L lo : ℕ)
    (μ : ℕ → ℤ) (r0 : Set ℤ) (R W : ℕ → ℕ) (hD : NikShData μ r0 u n L lo R W)
    (hp : P[p]? = some (h2q3nikShells pSm c0))
    (hsm : P[pSm]? = some h2q3nikMask) (hc0 : H2q3sCntAt lim P c0 h2q3sG0 (d+1) n)
    (hdep : d < lim.depth) (hX : X < 5^n) (hw : 5^(n+1) ≤ B) (hsB : lim.space ≤ B)
    (hsp : u+12+L+L < lim.space) (hRW : ∀ dd ≤ L, R dd ≤ n ∧ W dd ≤ n)
    (hqa : ∀ i < n, qa+n+i < lim.space ∧ ((qa+n+i : ℕ) : ℤ) ∈ r0)
    (hqB : qa+n+n+1 ≤ B) (hqs : qa+n+n ≤ lim.space) (hnB : n+n+1 ≤ B) :
    IMeets lim P p d [(u : ℤ),(qa : ℤ),(X : ℤ)] μ r0 (1000*((n+1)*(L+2)))
      fun ret μ' r' => ret = ((∑ dd ∈ Finset.range (L+1), nikBad X n lo R W (fun i => μ (qa+n+i)) dd : ℕ) : ℤ) ∧
        μ' = μ ∧ r0 ⊆ r' := by
  have hit := nikSh_iter pSm c0 hne u qa X n L lo μ r0 R W hD
  have hLB : L+1 ≤ B := by omega
  have hnW : (L+1 : ℤ) ≤ lim.word := by
    have : ((L+1 : ℕ) : ℤ) ≤ B := by exact_mod_cast hLB
    push_cast at this; linarith
  have hu := hD.lu
  refine (m3proc3_imeets (d := d) (nikEsh pSm c0) hB h2q3nikShPre h2q3nikShPost (h2q3nikShBody pSm c0) 7
    (v 14) (L+1) [u, qa, X] μ r0 hp ?_ ?_ ?_ ?_ ?_ (by exact_mod_cast hnW)).mono ?_ ?_
  · have n0 : 0 ≤ μ u := by rw [hD.hn]; positivity
    have n2 : 0 ≤ μ (u+2) := by rw [hD.hL]; positivity
    have n3 : 0 ≤ μ (u+3) := by rw [hD.hj]; positivity
    simp only [smOk, h2q3nikShPre, Sm.ok, Sm.step, slRok, slEv, m3init, and_true]
    simp [Function.update_apply, List.getD, hD.hn, hD.hL, hD.hj]
    have l2 := hD.lu2
    have l3 := hD.lu3
    push_cast at l2 l3
    exact ⟨⟨by omega, hu⟩, ⟨⟨by omega, by omega⟩, by omega, l2⟩, ⟨⟨by omega, by omega⟩, by omega, l3⟩, by omega, by omega⟩
  · simp [h2q3nikShBody, Sm.dest]
  · intro j hj
    obtain ⟨h0, h1, h2, h3, h4, h5, h14, h7, h6, hm, hr⟩ := hit j hj
    simp [slRok, slEv, h14]
  · intro j hj
    exact nikSh_ok_iter pSm c0 hne hB d u qa X n L lo μ r0 R W hD hsm hc0 hdep hX hw hsB hsp hRW hqa
      hqB hqs hnB j hj
  · simp [smOk, h2q3nikShPost, Sm.ok, slRok]
  · unfold m3cost
    have hc : ∑ j ∈ Finset.range (L+1), ((v 14).cost + smCost (nikEsh pSm c0) (h2q3nikShBody pSm c0)
        (smIter (nikEsh pSm c0) (h2q3nikShBody pSm c0) 7
          (smRun (nikEsh pSm c0) h2q3nikShPre (m3init [u, qa, X] μ r0)) j) + 7) ≤
        (L+1)*(900*(n+1)+8) := by
      calc _ ≤ ∑ j ∈ Finset.range (L+1), (900*(n+1)+8) := Finset.sum_le_sum fun j hj => by
            have := nikSh_cost_iter pSm c0 hne u qa X n L lo μ r0 R W hD j (by
              have := Finset.mem_range.mp hj; omega)
            have e : (v 14).cost = 1 := rfl
            rw [e]; omega
        _ = _ := by simp
    have hpre : smCost (nikEsh pSm c0) h2q3nikShPre (m3init [u, qa, X] μ r0) ≤ 40 := by
      simp [smCost, h2q3nikShPre, Sm.cost, Expr.cost, Sm.step, m3init, slEv]
    have hpost : smCost (nikEsh pSm c0) h2q3nikShPost (smIter (nikEsh pSm c0) (h2q3nikShBody pSm c0) 7
        (smRun (nikEsh pSm c0) h2q3nikShPre (m3init [u, qa, X] μ r0)) (L+1)) ≤ 10 := by
      simp [smCost, h2q3nikShPost, Sm.cost, Expr.cost]
    have hA : 0 < n+1 := by omega
    have hL : 0 < L+2 := by omega
    have : (L+1)*(900*(n+1)+8) + 60 ≤ 1000*((n+1)*(L+2)) := by nlinarith
    simp only [Expr.cost] at hc ⊢
    omega
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, h1', h2', h3', h4, h5, h14, h7, h6, hm, hr⟩ := hit (L+1) le_rfl
    unfold m3fin at h1 h2 h3
    generalize smIter (nikEsh pSm c0) (h2q3nikShBody pSm c0) 7
      (smRun (nikEsh pSm c0) h2q3nikShPre (m3init [u, qa, X] μ r0)) (L+1) = s at *
    simp only [smRun, h2q3nikShPost, Sm.step, slEv, Function.update_apply] at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; simp [h6]
    · rw [h2]; exact hm
    · rw [← hr]; exact h3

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
# H2 / Q3, owners `incid`, I1 `iroute`: the math of `route2`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem nikMask_eq_mask {n : ℕ} (s : Finset (Fin n)) (f : ℕ → ℤ) (d : ℕ)
    (h : ∀ j : Fin n, j ∈ s ↔ f j.val = (d : ℤ)) : nikMkSum f d n = h2Q3Mask s := by
  unfold nikMkSum h2Q3Mask
  rw [← Fin.sum_univ_eq_sum_range (fun i => if f i = (d : ℤ) then 2^i else 0) n]
  calc ∑ i : Fin n, (if f i.val = (d : ℤ) then 2^i.val else 0)
      = ∑ i : Fin n, (if i ∈ s then 2^i.val else 0) :=
        Finset.sum_congr rfl fun i _ => by simp [h i]
    _ = ∑ i ∈ s, 2^i.val := by
        rw [← Finset.sum_filter]; congr 1; ext i; simp

theorem nikShData_of_ctx {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} {u top : ℕ} (hC : H2Q3SCtxAt U A ρ μ r u top) :
    NikShData μ r u U.n U.L A.j (h2q3sExt ρ) (h2q3sExt A.w) := by
  obtain ⟨catJ, hn, -, hL, hj, -, hspan, -, hcell, -⟩ := h2q3sCtx_facts hC
  have hW : h2Q3SCtxW U.L = 11 + 3*(U.L+1) := rfl
  refine ⟨hn, hL, hj, fun dd hdd => ?_, fun dd hdd => ?_, ?_, ?_, ?_, fun dd hdd => ?_, fun dd hdd => ?_⟩
  · have hd : dd < U.L+1 := by omega
    have := (hcell dd hd).1
    rw [show u+11+dd = u+dd+11 by ring, this]; simp [h2q3sExt, hd]
  · have hd : dd < U.L+1 := by omega
    have := (hcell dd hd).2
    rw [show u+12+U.L+dd = u+(U.L+12)+dd by ring, this]; simp [h2q3sExt, hd]
  · simpa using hspan 0 (by omega)
  · simpa using hspan 2 (by omega)
  · simpa using hspan 3 (by omega)
  · have := hspan (11+dd) (by omega)
    rwa [show u+11+dd = u+(11+dd) by ring]
  · have := hspan (12+U.L+dd) (by omega)
    rwa [show u+12+U.L+dd = u+(12+U.L+dd) by ring]

theorem nikBadSum_eq {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} {qa qtop : ℕ} (q : Word U.n) (hQ : H2Q3NQAt U q μ r qa qtop) (X : ℕ) :
    ∑ dd ∈ Finset.range (U.L+1), nikBad X U.n A.j (h2q3sExt ρ) (h2q3sExt A.w)
        (fun i => μ (qa+U.n+i)) dd =
      ∑ dd ∈ Finset.range (U.L+1), h2q3sBad h2q3sG0 X 0 0 U.n A.j 1 1 (h2q3sExt ρ) (h2q3sExt A.w)
        (h2q3sExt (fun d => h2Q3Mask (U.shell q d))) dd := by
  refine Finset.sum_congr rfl fun dd hdd => ?_
  have hd : dd < U.L+1 := Finset.mem_range.mp hdd
  unfold nikBad
  have hm : nikMkSum (fun i => μ (qa+U.n+i)) dd U.n = h2Q3Mask (U.shell q ⟨dd, hd⟩) :=
    nikMask_eq_mask _ _ _ fun j => by
      rw [hQ.2.2 j ⟨dd, hd⟩]
  unfold h2q3sBad
  simp only [hm]
  have e : h2q3sExt (fun d => h2Q3Mask (U.shell q d)) dd = h2Q3Mask (U.shell q ⟨dd, hd⟩) := by
    simp [h2q3sExt, hd]
  rw [e]

theorem nikQcSum_eq_code {n : ℕ} (q : Word n) (μ : ℕ → ℤ) (qa : ℕ)
    (h : ∀ j : Fin n, μ (qa+j.val) = (h2QLetter (q j) : ℤ)) :
    nikQcSum (fun i => (μ (qa+i)).toNat) n = h2Q3WordCode q := by
  unfold nikQcSum h2Q3WordCode
  rw [← Fin.sum_univ_eq_sum_range (fun i => (μ (qa+i)).toNat * 5^i) n]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h j]; simp

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I1 `iroute`: the route test `route2(u, qa, p, qc, X)`

`1` iff the word of code `X` is routed (`RouteOK`), from the context at `u`, the query data at
`qa` (code `qc`) and the prefix index `p`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- Registers `0 u, 1 qa, 2 p, 3 qc, 4 X, 5 n, 6 L, 7 catJ, 8 mask, 9 s0, 10 s1, 11 sh, 12 res`. -/
def h2q3nikRoute (c0 c1 sh : ℕ) : List Sm :=
  [.ld 5 (v 0), .ld 6 (v 0 +' k 2), .ld 7 (v 0 +' k 4), .ld 8 (v 7 +' v 2 *' (v 6 +' k 2)),
   .call c0 [v 4, k 0, v 8, k 0, v 5] 9, .call c1 [v 3, v 4, k 0, k 0, v 5] 10,
   .call sh [v 0, v 1, v 4] 11, .set 12 (k 1), .cset (.lt (k 0) (v 9)) 12 (k 0),
   .cset (.lt (k 0) (v 10)) 12 (k 0), .cset (.lt (k 0) (v 11)) 12 (k 0), .set 0 (v 12)]

/-- The shell count read from the memory. -/
def nikShVal (u qa X : ℕ) (μ : ℕ → ℤ) : ℕ :=
  ∑ dd ∈ Finset.range ((μ (u+2)).toNat+1), nikBad X (μ u).toNat (μ (u+3)).toNat
    (fun e => (μ (u+11+e)).toNat) (fun e => (μ (u+12+(μ (u+2)).toNat+e)).toNat)
    (fun i => μ (qa+(μ u).toNat+i)) dd

/-- The call oracles of `route2` (`n`, `L` fix the shell clock). -/
def nikErt (c0 c1 sh n L : ℕ) : SmEnv where
  O := fun p args μ =>
    if p = c0 then h2q3sS h2q3sG0 (args.getD 0 0) 0 (args.getD 2 0) 0 (args.getD 4 0)
    else if p = c1 then h2q3sS h2q3sG1 (args.getD 0 0) (args.getD 1 0) 0 0 (args.getD 4 0)
    else if p = sh then nikShVal (args.getD 0 0) (args.getD 1 0) (args.getD 2 0) μ else 0
  Mf := fun _ _ μ => μ
  Rf := fun _ _ r => r
  Tc := fun p _ => if p = sh then 1000*((n+1)*(L+2)) else 700*(n+1)

theorem NikShData.mono {μ : ℕ → ℤ} {r0 r1 : Set ℤ} {u n L lo : ℕ} {R W : ℕ → ℕ}
    (h : NikShData μ r0 u n L lo R W) (hr : r0 ⊆ r1) : NikShData μ r1 u n L lo R W :=
  ⟨h.hn, h.hL, h.hj, h.hR, h.hW, hr h.lu, hr h.lu2, hr h.lu3, fun dd hd => hr (h.lR dd hd),
    fun dd hd => hr (h.lW dd hd)⟩

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I1 `iroute`: the main procedure (route test inlined: depth) and its loop invariant
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- Registers `0 u,1 qa,2 sl,3 len,4 p,5 ws,6 out, 7 n, 8 qc, 9 5^n, 10 zero, 11 t, 12 code,
13 mark, 14 route, 15 ok, 16 k, 17..19 addresses, 21 L, 22 catJ, 23 mask, 24 s0, 25 s1, 26 shells`. -/
def h2q3nikMainPre (pQ pW pZ : ℕ) : List Sm :=
  [.ld 7 (v 0), .call pQ [v 1, v 7] 8, .call pW [v 7] 9, .call pZ [v 5, v 9] 10, .set 16 (k 0)]
/-- The inlined route test of the word of code `v 12`. -/
def h2q3nikBlk (c0 c1 sh : ℕ) : List Sm :=
  [.ld 21 (v 0 +' k 2), .ld 22 (v 0 +' k 4), .ld 23 (v 22 +' v 4 *' (v 21 +' k 2)),
   .call c0 [v 12, k 0, v 23, k 0, v 7] 24, .call c1 [v 8, v 12, k 0, k 0, v 7] 25,
   .call sh [v 0, v 1, v 12] 26, .set 14 (k 1), .cset (.lt (k 0) (v 24)) 14 (k 0),
   .cset (.lt (k 0) (v 25)) 14 (k 0), .cset (.lt (k 0) (v 26)) 14 (k 0)]
def h2q3nikMainHead : List Sm := [.ld 12 (v 2 +' v 11), .ld 13 (v 5 +' v 12)]
def h2q3nikMainRest : List Sm :=
  [.set 15 (v 14), .cset (.lt (k 0) (v 13)) 15 (k 0), .set 17 (v 6 +' v 16 *' k 2),
   .set 18 (v 17 +' k 1), .set 19 (v 5 +' v 12), .cset (.eq (v 15) (k 0)) 17 (v 19),
   .cset (.eq (v 15) (k 0)) 18 (v 19), .st (v 17) (v 4), .st (v 18) (v 12), .st (v 19) (k 1),
   .set 16 (v 16 +' v 15)]
def h2q3nikMainBody (c0 c1 sh : ℕ) : List Sm :=
  h2q3nikMainHead ++ h2q3nikBlk c0 c1 sh ++ h2q3nikMainRest
def h2q3nikMainPost : List Sm := [.set 0 (v 16)]
def h2q3nikMain (pQ pW pZ c0 c1 sh : ℕ) : Stmt :=
  smStmt (h2q3nikMainPre pQ pW pZ) ;; (Stmt.for 11 (v 3) (smStmt (h2q3nikMainBody c0 c1 sh)) ;;
    smStmt h2q3nikMainPost)

/-- The call oracles of the main procedure (`n`, `L` fix the shell clock). -/
def nikEmain (pQ pW pZ c0 c1 sh n L : ℕ) : SmEnv where
  O := fun p args μ =>
    if p = pQ then nikQcSum (fun i => (μ (args.getD 0 0+i)).toNat) (args.getD 1 0)
    else if p = pW then 5^(args.getD 0 0)
    else if p = pZ then args.getD 0 0
    else if p = c0 then h2q3sS h2q3sG0 (args.getD 0 0) 0 (args.getD 2 0) 0 (args.getD 4 0)
    else if p = c1 then h2q3sS h2q3sG1 (args.getD 0 0) (args.getD 1 0) 0 0 (args.getD 4 0)
    else if p = sh then nikShVal (args.getD 0 0) (args.getD 1 0) (args.getD 2 0) μ else 0
  Mf := fun p args μ => if p = pZ then m3zeroMem μ (args.getD 0 0) (args.getD 1 0) else μ
  Rf := fun p args r => if p = pZ then r ∪ m3cells (args.getD 0 0) (args.getD 1 0) else r
  Tc := fun p args => if p = pQ then 60*(args.getD 1 0)+60 else if p = pW then 30*(args.getD 0 0)+30
    else if p = pZ then 13*(args.getD 1 0)+6 else if p = sh then 1000*((n+1)*(L+2))
    else 700*(n+1)

/-- The six call addresses are pairwise distinct. -/
structure NikDis (pQ pW pZ c0 c1 sh : ℕ) : Prop where
  qw : pQ ≠ pW
  qz : pQ ≠ pZ
  q0 : pQ ≠ c0
  q1 : pQ ≠ c1
  qs : pQ ≠ sh
  wz : pW ≠ pZ
  w0 : pW ≠ c0
  w1 : pW ≠ c1
  ws : pW ≠ sh
  z0 : pZ ≠ c0
  z1 : pZ ≠ c1
  zs : pZ ≠ sh
  c01 : c0 ≠ c1
  c0s : c0 ≠ sh
  c1s : c1 ≠ sh

/-- The inlined route test computes `Rk` of the word of code `v 12` (and only touches `14`,
`20..26`). -/
def NikBlk {n : ℕ} (E : SmEnv) (c0 c1 sh u qa pp qc ws : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (S : List (Word n))
    (Rk : Word n → Prop) : Prop :=
  ∀ s : SlSt, s.ρ 0 = u → s.ρ 1 = qa → s.ρ 4 = pp → s.ρ 7 = n → s.ρ 8 = qc →
    (∀ z, z < ws → s.μ z = μ z) → r ⊆ s.r → ∀ ω ∈ S, s.ρ 12 = h2Q3WordCode ω →
    (smRun E (h2q3nikBlk c0 c1 sh) s).ρ 14 = (by classical exact if Rk ω then 1 else 0) ∧
    (∀ x, x ≠ 14 → (x < 20 ∨ 26 < x) → (smRun E (h2q3nikBlk c0 c1 sh) s).ρ x = s.ρ x) ∧
    (smRun E (h2q3nikBlk c0 c1 sh) s).μ = s.μ ∧ (smRun E (h2q3nikBlk c0 c1 sh) s).r = s.r

section

variable (pQ pW pZ c0 c1 sh nn LL : ℕ)

/-- The state after the prelude. -/
def nikMS0 (u qa sl len p ws out : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) : SlSt :=
  smRun (nikEmain pQ pW pZ c0 c1 sh nn LL) (h2q3nikMainPre pQ pW pZ) (m3init [u, qa, sl, len, p, ws, out] μ r0)

/-- The state after `j` loop rounds. -/
def nikMIt (pQ pW pZ c0 c1 sh nn LL : ℕ) (u qa sl len p ws out : ℕ) (μ : ℕ → ℤ)
    (r0 : Set ℤ) (j : ℕ) : SlSt :=
  smIter (nikEmain pQ pW pZ c0 c1 sh nn LL) (h2q3nikMainBody c0 c1 sh) 11
    (nikMS0 pQ pW pZ c0 c1 sh nn LL u qa sl len p ws out μ r0) j

theorem nikMain_pre (hd : NikDis pQ pW pZ c0 c1 sh) (u qa sl len p ws out n : ℕ)
    (μ : ℕ → ℤ) (r0 : Set ℤ) (hn : μ u = n) :
    let s := nikMS0 pQ pW pZ c0 c1 sh nn LL u qa sl len p ws out μ r0
    s.ρ 0 = u ∧ s.ρ 1 = qa ∧ s.ρ 2 = sl ∧ s.ρ 3 = len ∧ s.ρ 4 = p ∧ s.ρ 5 = ws ∧ s.ρ 6 = out ∧
    s.ρ 7 = n ∧ s.ρ 8 = nikQcSum (fun i => (μ (qa+i)).toNat) n ∧ s.ρ 9 = 5^n ∧ s.ρ 16 = 0 ∧
    s.μ = m3zeroMem μ ws (5^n) ∧ s.r = r0 ∪ m3cells ws (5^n) := by
  simp [nikMS0, h2q3nikMainPre, smRun, m3init, Sm.step, slEv, nikEmain, Function.update_apply, hn,
    hd.qw, hd.qz, hd.wz, hd.qw.symm, hd.qz.symm, hd.wz.symm]

open Classical in
theorem nikMain_iter (hd : NikDis pQ pW pZ c0 c1 sh) {n : ℕ} (S : List (Word n)) (Rk : Word n → Prop)
    (u qa sl p ws out : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hn : μ u = n)
    (hcode : ∀ i (h : i < S.length), μ (sl+i) = (h2Q3WordCode (S[i]'h) : ℤ))
    (hsl : sl+S.length ≤ ws) (hdis : ws+5^n ≤ out)
    (hblk : NikBlk (nikEmain pQ pW pZ c0 c1 sh nn LL) c0 c1 sh u qa p
      (nikQcSum (fun i => (μ (qa+i)).toNat) n) ws μ r0 S Rk)
    (hinj : ∀ a b : Word n, h2Q3WordCode a = h2Q3WordCode b → a = b) :
    ∀ j ≤ S.length, ∀ s, s = nikMIt pQ pW pZ c0 c1 sh nn LL u qa sl S.length p ws out μ r0 j →
      s.ρ 0 = u ∧ s.ρ 1 = qa ∧ s.ρ 2 = sl ∧ s.ρ 3 = S.length ∧ s.ρ 4 = p ∧ s.ρ 5 = ws ∧
      s.ρ 6 = out ∧ s.ρ 7 = n ∧ s.ρ 8 = nikQcSum (fun i => (μ (qa+i)).toNat) n ∧
      s.ρ 9 = 5^n ∧ s.ρ 11 = j ∧ s.ρ 16 = (nikAcc S Rk j).length ∧
      s.μ = nikWMem μ S Rk ws out p j ∧ r0 ⊆ s.r ∧ m3cells ws (5^n) ⊆ s.r ∧
      ∀ z, out ≤ z → z < out + 2*(nikAcc S Rk j).length → ((z : ℕ) : ℤ) ∈ s.r := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h16, hm, hr⟩ :=
    nikMain_pre pQ pW pZ c0 c1 sh nn LL hd u qa sl S.length p ws out n μ r0 hn
  intro j
  induction j with
  | zero =>
    intro _ s hs
    rw [hs]
    simp only [nikMIt, smIter, nikAcc, List.length_nil]
    generalize nikMS0 pQ pW pZ c0 c1 sh nn LL u qa sl S.length p ws out μ r0 = s0 at *
    refine ⟨by simpa using h0, by simpa using h1, by simpa using h2, by simpa using h3,
      by simpa using h4, by simpa using h5, by simpa using h6, by simpa using h7,
      by simpa using h8, by simpa using h9, by simp, by simpa using h16, ?_, ?_, ?_, ?_⟩
    · have z0 : nikAcc S Rk 0 = [] := rfl
      simp only [hm]
      funext z
      simp [m3zeroMem, nikWMem, z0]
      split_ifs <;> first | rfl | omega
    · simp [hr]
    · simp [hr]
    · intro z _ hz; omega
  | succ j ih =>
    intro hj s1 hs1
    rw [hs1]
    have hjl : j < S.length := by omega
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g11, g16, gm, gr0, gr1, gr2⟩ := ih (by omega) _ rfl
    obtain ⟨ω, hω⟩ : ∃ ω, S[j]? = some ω := ⟨S[j], by simp [hjl]⟩
    have hωS : S[j] = ω := by simpa [hjl] using hω
    have hcj := hcode j hjl
    rw [hωS] at hcj
    have hlt := h2Q3S_code_lt ω
    have hωS' : ω ∈ S := List.mem_of_getElem? hω
    have hμc : (nikMIt pQ pW pZ c0 c1 sh nn LL u qa sl S.length p ws out μ r0 j).μ (sl+j) =
        (h2Q3WordCode ω : ℤ) := by
      rw [gm]; simp only [nikWMem]
      rw [if_neg (by omega), if_neg (by omega)]; exact hcj
    have hμm : (nikMIt pQ pW pZ c0 c1 sh nn LL u qa sl S.length p ws out μ r0 j).μ (ws+h2Q3WordCode ω) =
        if h2Q3WordCode ω ∈ (S.take j).map h2Q3WordCode then 1 else 0 := by
      rw [gm]; simp only [nikWMem]
      rw [if_pos ⟨by omega, by omega⟩]; simp
    have hmkiff : h2Q3WordCode ω ∈ (S.take j).map h2Q3WordCode ↔ ω ∈ S.take j := by
      constructor
      · intro h
        obtain ⟨ω', h1, h2⟩ := List.mem_map.mp h
        rw [← hinj _ _ h2]; exact h1
      · intro h; exact List.mem_map_of_mem h
    have hagree : ∀ z, z < ws → (nikMIt pQ pW pZ c0 c1 sh nn LL u qa sl S.length p ws out μ r0 j).μ z = μ z := by
      intro z hz
      rw [gm]; simp only [nikWMem]
      rw [if_neg (by omega), if_neg (by omega)]
    simp only [nikMIt, smIter] at *
    generalize nikMS0 pQ pW pZ c0 c1 sh nn LL u qa sl S.length p ws out μ r0 = s0 at *
    generalize smIter (nikEmain pQ pW pZ c0 c1 sh nn LL) (h2q3nikMainBody c0 c1 sh) 11 s0 j = s at *
    -- the head
    have hh : ∀ x, (smRun (nikEmain pQ pW pZ c0 c1 sh nn LL) h2q3nikMainHead s).ρ x =
        if x = 13 then (s.μ (ws + h2Q3WordCode ω)).toNat else if x = 12 then h2Q3WordCode ω else s.ρ x := by
      intro x
      simp [h2q3nikMainHead, smRun, Sm.step, slEv, Function.update_apply, g2, g5, g11, hμc]
    have hhm : (smRun (nikEmain pQ pW pZ c0 c1 sh nn LL) h2q3nikMainHead s).μ = s.μ := by
      simp [h2q3nikMainHead, smRun, Sm.step]
    have hhr : (smRun (nikEmain pQ pW pZ c0 c1 sh nn LL) h2q3nikMainHead s).r = s.r := by
      simp [h2q3nikMainHead, smRun, Sm.step]
    obtain ⟨b14, bo, bm, br⟩ := hblk _ (by rw [hh]; simp [g0]) (by rw [hh]; simp [g1])
      (by rw [hh]; simp [g4]) (by rw [hh]; simp [g7]) (by rw [hh]; simp [g8])
      (by rw [hhm]; exact hagree) (by rw [hhr]; exact gr0) ω hωS' (by rw [hh]; simp)
    simp only [h2q3nikMainBody, smRun_append]
    generalize smRun (nikEmain pQ pW pZ c0 c1 sh nn LL) (h2q3nikBlk c0 c1 sh)
      (smRun (nikEmain pQ pW pZ c0 c1 sh nn LL) h2q3nikMainHead s) = t at *
    have f : ∀ x, x ≠ 14 → (x < 20 ∨ 26 < x) → t.ρ x =
        if x = 13 then (s.μ (ws + h2Q3WordCode ω)).toNat else if x = 12 then h2Q3WordCode ω else s.ρ x := by
      intro x h1 h2; rw [bo x h1 h2, hh]
    have f0 := f 0 (by omega) (by omega)
    have f1 := f 1 (by omega) (by omega)
    have f2 := f 2 (by omega) (by omega)
    have f3 := f 3 (by omega) (by omega)
    have f4 := f 4 (by omega) (by omega)
    have f5 := f 5 (by omega) (by omega)
    have f6 := f 6 (by omega) (by omega)
    have f7 := f 7 (by omega) (by omega)
    have f8 := f 8 (by omega) (by omega)
    have f9 := f 9 (by omega) (by omega)
    have f11 := f 11 (by omega) (by omega)
    have f12 := f 12 (by omega) (by omega)
    have f13 := f 13 (by omega) (by omega)
    have f16 := f 16 (by omega) (by omega)
    simp only [if_true, if_false] at f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f11 f12 f13 f16
    norm_num at f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f11 f12 f13 f16
    by_cases hmk : h2Q3WordCode ω ∈ (S.take j).map h2Q3WordCode <;> by_cases hRk : Rk ω
    · have hsk : ω ∈ S.take j ∨ ¬ Rk ω := Or.inl (hmkiff.mp hmk)
      have hacc := nikAcc_skip S Rk j ω hω hsk
      simp only [hmk, hRk, if_true, if_false, ite_true, ite_false] at hμm b14
      simp [smRun, h2q3nikMainRest, Sm.step, slEv, Cn.b, Function.update_apply, f0, f1, f2, f3, f4, f5, f6, f7,
        f8, f9, f11, f12, f13, f16, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g11, g16, hμm, b14, bm, hhm, br, hhr]
      refine ⟨by rw [hacc], ?_, ?_, ?_, ?_⟩
      · rw [gm]; exact nikW_step_skip1 μ S Rk ws out p j ω hω hsk
      · exact gr0.trans (Set.subset_insert _ _)
      · exact gr1.trans (Set.subset_insert _ _)
      · intro z hz1 hz2
        rw [hacc] at hz2
        exact Or.inr (gr2 z hz1 hz2)
    · have hsk : ω ∈ S.take j ∨ ¬ Rk ω := Or.inl (hmkiff.mp hmk)
      have hacc := nikAcc_skip S Rk j ω hω hsk
      simp only [hmk, hRk, if_true, if_false, ite_true, ite_false] at hμm b14
      simp [smRun, h2q3nikMainRest, Sm.step, slEv, Cn.b, Function.update_apply, f0, f1, f2, f3, f4, f5, f6, f7,
        f8, f9, f11, f12, f13, f16, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g11, g16, hμm, b14, bm, hhm, br, hhr]
      refine ⟨by rw [hacc], ?_, ?_, ?_, ?_⟩
      · rw [gm]; exact nikW_step_skip1 μ S Rk ws out p j ω hω hsk
      · exact gr0.trans (Set.subset_insert _ _)
      · exact gr1.trans (Set.subset_insert _ _)
      · intro z hz1 hz2
        rw [hacc] at hz2
        exact Or.inr (gr2 z hz1 hz2)
    · have hnm : ω ∉ S.take j := fun h => hmk (hmkiff.mpr h)
      have hacc := nikAcc_emit S Rk j ω hω hnm hRk
      simp only [hmk, hRk, if_true, if_false, ite_true, ite_false] at hμm b14
      simp [smRun, h2q3nikMainRest, Sm.step, slEv, Cn.b, Function.update_apply, f0, f1, f2, f3, f4, f5, f6, f7,
        f8, f9, f11, f12, f13, f16, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g11, g16, hμm, b14, bm, hhm, br, hhr]
      have hm2 := nikW_step_emit μ S Rk ws out p j ω hω (fun h => hmk h) hRk hdis
      have e1 : out + (nikAcc S Rk j).length * 2 = out + 2 * (nikAcc S Rk j).length := by ring
      rw [e1]
      refine ⟨by rw [hacc]; simp, ?_, ?_, ?_, ?_⟩
      · rw [gm, ← hm2]
      · exact gr0.trans ((Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))
      · exact gr1.trans ((Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))
      · intro z hz1 hz2
        rw [hacc] at hz2
        simp only [List.length_append, List.length_singleton] at hz2
        by_cases hz3 : z < out + 2 * (nikAcc S Rk j).length
        · exact Or.inr (Or.inr (Or.inr (gr2 z hz1 hz3)))
        · have : z = out + 2 * (nikAcc S Rk j).length ∨ z = out + 2 * (nikAcc S Rk j).length + 1 := by omega
          rcases this with h | h
          · right; right; left; subst h; push_cast; ring
          · right; left; subst h; push_cast; ring
    · have hsk : ω ∈ S.take j ∨ ¬ Rk ω := Or.inr hRk
      have hacc := nikAcc_skip S Rk j ω hω hsk
      simp only [hmk, hRk, if_true, if_false, ite_true, ite_false] at hμm b14
      simp [smRun, h2q3nikMainRest, Sm.step, slEv, Cn.b, Function.update_apply, f0, f1, f2, f3, f4, f5, f6, f7,
        f8, f9, f11, f12, f13, f16, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g11, g16, hμm, b14, bm, hhm, br, hhr]
      refine ⟨by rw [hacc], ?_, ?_, ?_, ?_⟩
      · rw [gm]; exact nikW_step_skip1 μ S Rk ws out p j ω hω hsk
      · exact gr0.trans (Set.subset_insert _ _)
      · exact gr1.trans (Set.subset_insert _ _)
      · intro z hz1 hz2
        rw [hacc] at hz2
        exact Or.inr (gr2 z hz1 hz2)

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
# H2 / Q3, owners `incid`, I1 `iroute`: `route2_imeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {B : ℕ}

/-- The shell count of the oracle is the shell sum of the samples. -/
theorem nikShVal_eq {μ : ℕ → ℤ} {r0 : Set ℤ} {u qa X n L lo : ℕ} {R W : ℕ → ℕ}
    (hD : NikShData μ r0 u n L lo R W) :
    nikShVal u qa X μ = ∑ dd ∈ Finset.range (L+1), nikBad X n lo R W (fun i => μ (qa+n+i)) dd := by
  have e1 : (μ (u+2)).toNat = L := by rw [hD.hL]; simp
  have e2 : (μ u).toNat = n := by rw [hD.hn]; simp
  have e3 : (μ (u+3)).toNat = lo := by rw [hD.hj]; simp
  unfold nikShVal
  rw [e1, e2, e3]
  refine Finset.sum_congr rfl fun dd hdd => ?_
  have hd : dd ≤ L := by have := Finset.mem_range.mp hdd; omega
  rw [nikBad_eq, nikBad_eq]
  have r1 : (μ (u+11+dd)).toNat = R dd := by rw [hD.hR dd hd]; simp
  have r2 : (μ (u+12+L+dd)).toNat = W dd := by rw [hD.hW dd hd]; simp
  rw [r1, r2]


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
# H2 / Q3, owners `incid`, I1 `iroute`: the context and the query data survive a memory change
above `top`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem nikCtx_xfer {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {μ m : ℕ → ℤ} {r r1 : Set ℤ}
    {u top : ℕ} (h : H2Q3SCtxAt U A ρ μ r u top) (hm : ∀ z, z < top → m z = μ z) (hr : r ⊆ r1) :
    H2Q3SCtxAt U A ρ m r1 u top := by
  obtain ⟨catJ, catL, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hl := h2q3s4_cat_length (n := U.n) U.L
  have hw := h2q3s4_ctxWords_length U A ρ catJ catL (A.rateK ρ) (A.tK ρ) (A.tR ρ)
  refine ⟨catJ, catL, h1.congr fun i hi => hm _ ?_, h2q3s4_in_mono h2 hr, h3.congr fun i hi => hm _ ?_,
    h2q3s4_in_mono h4 hr, h5, h6.congr fun i hi => hm _ ?_, h2q3s4_in_mono h7 hr, h8⟩
  · have := h2.2.1; rw [hw] at hi; omega
  · have := h4.2.1; rw [hl _] at hi; omega
  · have := h7.2.1; rw [hl _] at hi; omega

theorem nikQ_xfer {U : UnitSpec} {q : Word U.n} {μ m : ℕ → ℤ} {r r1 : Set ℤ} {qa qtop : ℕ}
    (h : H2Q3NQAt U q μ r qa qtop) (hm : ∀ z, z < qtop → m z = μ z) (hr : r ⊆ r1) :
    H2Q3NQAt U q m r1 qa qtop := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h2q3s4_in_mono h1 hr, fun j => ?_, fun j d => ?_⟩
  · rw [hm _ (by have := h1.2.1; have := j.2; omega)]; exact h2 j
  · rw [hm _ (by have := h1.2.1; have := j.2; omega)]; exact h3 j d

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I1 `iroute`: the inlined route test (`h2q3nikBlk`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem nikStep_ρ_ne (E : SmEnv) (a : Sm) (s : SlSt) (x : ℕ) (h : a.dest ≠ some x) :
    (a.step E s).ρ x = s.ρ x := by
  cases a with
  | set y e => simp [Sm.dest] at h; simp [Sm.step, Function.update_apply, Ne.symm h]
  | ld y e => simp [Sm.dest] at h; simp [Sm.step, Function.update_apply, Ne.symm h]
  | st a e => simp [Sm.step]
  | stm1 a e => simp [Sm.step]
  | cset c y e =>
    simp [Sm.dest] at h
    simp only [Sm.step]
    split_ifs <;> simp [Function.update_apply, Ne.symm h]
  | call p args y => simp [Sm.dest] at h; simp [Sm.step, Function.update_apply, Ne.symm h]

theorem nikRun_ρ_ne (E : SmEnv) (x : ℕ) : ∀ (l : List Sm) (s : SlSt), (∀ a ∈ l, a.dest ≠ some x) →
    (smRun E l s).ρ x = s.ρ x
  | [], s, _ => rfl
  | a :: l, s, h => by
    rw [smRun, nikRun_ρ_ne E x l _ (fun b hb => h b (List.mem_cons_of_mem _ hb)),
      nikStep_ρ_ne E a s x (h a (List.mem_cons_self))]

section

variable {lim : Limits} {P : Program}

open Classical in
theorem nikBlk_run {d B pQ pW pZ c0 c1 sh pSm : ℕ} {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} {u top qa qtop ws : ℕ} (pI : A.Pre) (q ω : Word U.n) (hS : Std lim)
    (hdep : d+2 ≤ lim.depth) (hword : ((h2Q3SUnitWord U.n U.L : ℕ) : ℤ) ≤ lim.word)
    (hd : NikDis pQ pW pZ c0 c1 sh) (hms : pSm ≠ c0) (hB0 : (B : ℤ) = lim.word)
    (hC : H2Q3SCtxAt U A ρ μ r u top) (hBnd : H2Q3SBnd U A ρ) (htop : top + 1 ≤ lim.space)
    (hq : H2Q3NQAt U q μ r qa qtop) (hqtop : qtop + 1 ≤ lim.space) (htw : top ≤ ws) (hqw : qtop ≤ ws)
    (h0 : P[c0]? = some (h2q3sCntBody h2q3sT0)) (h1 : P[c1]? = some (h2q3sCntBody h2q3sT1))
    (hsm : P[pSm]? = some h2q3nikMask) (hsh : P[sh]? = some (h2q3nikShells pSm c0))
    (s : SlSt) (hs0 : s.ρ 0 = u) (hs1 : s.ρ 1 = qa) (hs4 : s.ρ 4 = pI.val) (hs7 : s.ρ 7 = U.n)
    (hs8 : s.ρ 8 = h2Q3WordCode q) (hs12 : s.ρ 12 = h2Q3WordCode ω)
    (hsm' : ∀ z, z < ws → s.μ z = μ z) (hsr : r ⊆ s.r) :
    smOk (nikEmain pQ pW pZ c0 c1 sh U.n U.L) lim P d B (h2q3nikBlk c0 c1 sh) s ∧
    (smRun (nikEmain pQ pW pZ c0 c1 sh U.n U.L) (h2q3nikBlk c0 c1 sh) s).ρ 14 =
      (if A.RouteOK ρ pI q ω then 1 else 0) ∧
    (∀ x, x ≠ 14 → (x < 20 ∨ 26 < x) →
      (smRun (nikEmain pQ pW pZ c0 c1 sh U.n U.L) (h2q3nikBlk c0 c1 sh) s).ρ x = s.ρ x) ∧
    (smRun (nikEmain pQ pW pZ c0 c1 sh U.n U.L) (h2q3nikBlk c0 c1 sh) s).μ = s.μ ∧
    (smRun (nikEmain pQ pW pZ c0 c1 sh U.n U.L) (h2q3nikBlk c0 c1 sh) s).r = s.r := by
  have hC' := nikCtx_xfer hC (fun z hz => hsm' z (by omega)) hsr
  have hq' := nikQ_xfer hq (fun z hz => hsm' z (by omega)) hsr
  obtain ⟨w5, w2, wn, wbig, wn1, wL, w4⟩ := h2q3s_limFacts hword
  have hsp := hS.space_le
  have h100 := hS.const_le
  obtain ⟨catJ, mn, mh, mL, mj, mcat, hspan, htopc, hcell, hcat⟩ := h2q3sCtx_facts hC'
  have hD := nikShData_of_ctx hC'
  obtain ⟨pm, pr, ptop⟩ := hcat pI
  have hcq : h2Q3WordCode q < 5^U.n := h2Q3S_code_lt q
  have hcw : h2Q3WordCode ω < 5^U.n := h2Q3S_code_lt ω
  have hmE : h2Q3Mask (A.erased pI) < 2^U.n := h2Q3S_mask_lt _
  have hcnt0 : ∀ d', H2q3sCntAt lim P c0 h2q3sG0 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm0 hS) w5 w2 wn1 h0
  have hcnt1 : ∀ d', H2q3sCntAt lim P c1 h2q3sG1 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm1 hS) w5 w2 wn1 h1
  have hB : (B : ℤ) ≤ lim.word := hB0.le
  have hsB : lim.space ≤ B := by omega
  have hw : 5^(U.n+1) ≤ B := by omega
  have hshv := (nikShVal_eq hD).trans (nikBadSum_eq (A := A) (ρ := ρ) q hq' (h2Q3WordCode ω))
  have hiff := h2q3sRoute_iff A ρ pI q ω
  have hCW : h2Q3SCtxW U.L = 11 + 3*(U.L+1) := rfl
  have hr0 : ∀ a, a < 11 + 3*(U.L+1) → ((u+a : ℕ) : ℤ) ∈ s.r := fun a ha => hspan a (by omega)
  obtain ⟨hq1, hq2, hq3⟩ := hq'.1
  have hqa : ∀ r1 : Set ℤ, s.r ⊆ r1 → ∀ i < U.n, qa+U.n+i < lim.space ∧ ((qa+U.n+i : ℕ) : ℤ) ∈ r1 := by
    intro r1 hr1 i hi
    refine ⟨by omega, hr1 ?_⟩
    have := hq3 ((U.n + i : ℕ) : ℤ) (by positivity) (by push_cast; omega)
    convert this using 1
    push_cast; ring
  have hRW : ∀ dd ≤ U.L, h2q3sExt ρ dd ≤ U.n ∧ h2q3sExt A.w dd ≤ U.n := by
    intro dd hdd
    have := hBnd ⟨dd, by omega⟩
    simpa [h2q3sExt, show dd < U.L+1 by omega] using this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [smOk, h2q3nikBlk, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, nikEmain, Cn.ok, Cn.b,
      hs0, hs1, hs4, hs7, hs8, hs12, mn, mL, mcat, pm, hd.c01, hd.c0s, hd.c1s, hd.c01.symm, hd.c0s.symm,
      hd.c1s.symm, hd.q0, hd.q1, hd.qs, hd.w0, hd.w1, hd.ws, hd.z0, hd.z1, hd.zs, hd.q0.symm, hd.q1.symm,
      hd.qs.symm, hd.w0.symm, hd.w1.symm, hd.ws.symm, hd.z0.symm, hd.z1.symm, hd.zs.symm]
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by exact_mod_cast hr0 2 (by omega)⟩,
      ⟨⟨by omega, by omega⟩, by omega, by exact_mod_cast hr0 4 (by omega)⟩,
      ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega, by exact_mod_cast pr⟩,
      ⟨by omega, fun r1 hr1 => ?_⟩, ⟨by omega, fun r1 hr1 => ?_⟩, ⟨by omega, fun r1 hr1 => ?_⟩, by omega⟩
    · have := hcnt0 (d+1) s.μ r1 (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased pI)) 0 hcw (by positivity) hmE
        (by positivity)
      simp only [Nat.cast_zero] at this
      refine this.mono le_rfl ?_
      rintro ret μ' r' ⟨a, b, c⟩
      exact ⟨a, b, c ▸ hr1⟩
    · have := hcnt1 (d+1) s.μ r1 (h2Q3WordCode q) (h2Q3WordCode ω) 0 0 hcq hcw (by positivity) (by positivity)
      simp only [Nat.cast_zero] at this
      refine this.mono le_rfl ?_
      rintro ret μ' r' ⟨a, b, c⟩
      exact ⟨a, b, c ▸ hr1⟩
    · have := nikShells_imeets (lim := lim) (P := P) (B := B) pSm c0 hms hB (d+1) u qa (h2Q3WordCode ω) U.n U.L A.j
        s.μ r1 (h2q3sExt ρ) (h2q3sExt A.w) (hD.mono hr1) hsh hsm (hcnt0 (d+2)) (by omega) hcw hw hsB (by omega)
        hRW (hqa r1 hr1) (by omega) (by omega) (by omega)
      rw [← nikShVal_eq hD] at this
      refine this.mono le_rfl ?_
      rintro ret μ' r' ⟨a, b, c⟩
      exact ⟨a, b, hr1.trans c⟩
  · simp only [smRun, h2q3nikBlk, Sm.step, slEv, Function.update_apply, nikEmain]
    simp [slEv, Sm.step, Function.update_apply, hs0, hs1, hs4, hs7, hs8, hs12, mn, mL, mcat, pm, hshv, Cn.b, hd.c01, hd.c0s, hd.c1s, hd.c01.symm,
      hd.c0s.symm, hd.c1s.symm, hd.q0, hd.q1, hd.qs, hd.w0, hd.w1, hd.ws, hd.z0, hd.z1, hd.zs, hd.q0.symm,
      hd.q1.symm, hd.qs.symm, hd.w0.symm, hd.w1.symm, hd.ws.symm, hd.z0.symm, hd.z1.symm, hd.zs.symm]
    generalize h2q3sS h2q3sG0 (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased pI)) 0 U.n = a at hiff ⊢
    generalize h2q3sS h2q3sG1 (h2Q3WordCode q) (h2Q3WordCode ω) 0 0 U.n = b at hiff ⊢
    generalize ∑ dd ∈ Finset.range (U.L+1), h2q3sBad h2q3sG0 (h2Q3WordCode ω) 0 0 U.n A.j 1 1
      (h2q3sExt ρ) (h2q3sExt A.w) (h2q3sExt (fun d => h2Q3Mask (U.shell q d))) dd = c at hiff ⊢
    clear * - hiff
    rcases Nat.eq_zero_or_pos a with rfl | ha <;> rcases Nat.eq_zero_or_pos b with rfl | hb <;>
      rcases Nat.eq_zero_or_pos c with rfl | hc <;> by_cases hR : A.RouteOK ρ pI q ω <;> simp_all <;> omega
  · intro x h14 hx
    have a1 : x ≠ 21 := by omega
    have a2 : x ≠ 22 := by omega
    have a3 : x ≠ 23 := by omega
    have a4 : x ≠ 24 := by omega
    have a5 : x ≠ 25 := by omega
    have a6 : x ≠ 26 := by omega
    refine nikRun_ρ_ne _ x _ _ ?_
    intro a ha
    simp only [h2q3nikBlk, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Sm.dest] <;> omega
  · simp [smRun, h2q3nikBlk, Sm.step, nikEmain, hd.z0.symm, hd.z1.symm, hd.zs.symm]
  · simp [smRun, h2q3nikBlk, Sm.step, nikEmain, hd.z0.symm, hd.z1.symm, hd.zs.symm]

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
# H2 / Q3, owners `incid`, I1 `iroute`: `smOk` of the main procedure and `nikMain_imeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {B : ℕ} (pQ pW pZ c0 c1 sh nn LL : ℕ)

theorem nikMain2_pre_ok (hd : NikDis pQ pW pZ c0 c1 sh)
    (hB : (B : ℤ) ≤ lim.word) (d u qa sl len pp ws out n : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hn : μ u = n) (hu : u < lim.space ∧ ((u : ℕ) : ℤ) ∈ r0)
    (hpQ : P[pQ]? = some h2q3nikQc) (hpW : P[pW]? = some h2q3nikPow5)
    (hpZ : P[pZ]? = some h2q3m3Zero) (hdep : d < lim.depth)
    (hqd : ∀ i < n, 0 ≤ μ (qa+i) ∧ (μ (qa+i)).toNat ≤ 4 ∧ ((qa+i : ℕ) : ℤ) ∈ r0 ∧ qa+i < lim.space)
    (hw : 5^(n+1) ≤ B) (hqB : qa+n ≤ B) (hnW : (n : ℤ) ≤ lim.word) (hsB : lim.space ≤ B)
    (hz : ws+5^n ≤ lim.space) (hzW : ((5^n : ℕ) : ℤ) ≤ lim.word) :
    smOk (nikEmain pQ pW pZ c0 c1 sh nn LL) lim P d B (h2q3nikMainPre pQ pW pZ)
      (m3init [u, qa, sl, len, pp, ws, out] μ r0) := by
  have n0 : 0 ≤ μ u := by rw [hn]; positivity
  have hnB : n ≤ B := by
    have : (n : ℤ) ≤ B := by
      have := (Nat.le_succ n).trans_eq rfl
      exact_mod_cast (le_trans (Nat.lt_pow_self (by norm_num : 1 < 5)).le (le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)) hw))
    exact_mod_cast this
  simp [smOk, h2q3nikMainPre, Sm.ok, Sm.step, slRok, slEv, m3init, Function.update_apply, List.getD, hn,
    nikEmain, hd.qw, hd.qz, hd.wz, hd.qw.symm, hd.qz.symm, hd.wz.symm]
  have hnB' : n < 5^(n+1) := lt_of_lt_of_le (Nat.lt_pow_self (by norm_num)) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
  refine ⟨hu, ⟨hdep, fun r1 hr1 => ?_⟩, ⟨hdep, fun r1 hr1 => ?_⟩, hdep, fun r1 hr1 => ?_⟩
  · refine (nikQc_imeets (d := d+1) (nikEmain pQ pW pZ c0 c1 sh nn LL) hB hpQ qa n μ r1 hw hqB
      (fun i hi => ⟨(hqd i hi).1, (hqd i hi).2.1, hr1 (hqd i hi).2.2.1, (hqd i hi).2.2.2⟩) hnW).mono le_rfl ?_
    rintro ret μ' r' ⟨a, b, c⟩
    exact ⟨a, b, hr1.trans c⟩
  · refine (nikPow5_imeets (d := d+1) (nikEmain pQ pW pZ c0 c1 sh nn LL) hB hpW n μ r1 hw hnW).mono le_rfl ?_
    rintro ret μ' r' ⟨a, b, c⟩
    exact ⟨a, b, hr1.trans c⟩
  · refine (h2q3m3Zero_imeets (d := d+1) (nikEmain pQ pW pZ c0 c1 sh nn LL) hB hpZ ws (5^n) μ r1 hz hsB
      (by exact_mod_cast hzW)).mono le_rfl ?_
    rintro ret μ' r' ⟨a, b, c, e⟩
    exact ⟨a, b, hr1.trans c, e⟩


open Classical in
theorem nikAcc_len_le {n : ℕ} (S : List (Word n)) (Rk : Word n → Prop) :
    ∀ t, (nikAcc S Rk t).length ≤ t
  | 0 => by simp [nikAcc]
  | t+1 => by
    have ih := nikAcc_len_le S Rk t
    simp only [nikAcc]
    split
    · omega
    · split_ifs <;> simp <;> omega

theorem nikHead_run (E : SmEnv) (s : SlSt) (sl ws j : ℕ) (h2 : s.ρ 2 = sl) (h5 : s.ρ 5 = ws) (h11 : s.ρ 11 = j)
    (code : ℕ) (hc : s.μ (sl+j) = (code : ℤ)) (x : ℕ) :
    (smRun E h2q3nikMainHead s).ρ x =
      if x = 13 then (s.μ (ws + code)).toNat else if x = 12 then code else s.ρ x := by
  simp [h2q3nikMainHead, smRun, Sm.step, slEv, Function.update_apply, h2, h5, h11, hc]

theorem nikHead_mr (E : SmEnv) (s : SlSt) :
    (smRun E h2q3nikMainHead s).μ = s.μ ∧ (smRun E h2q3nikMainHead s).r = s.r := by
  simp [h2q3nikMainHead, smRun, Sm.step]

open Classical in
theorem nikMain2_body_ok {d : ℕ} (hd : NikDis pQ pW pZ c0 c1 sh) {n : ℕ} (S : List (Word n))
    (Rk : Word n → Prop) (u qa sl pp ws out : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hn : μ u = n)
    (hcode : ∀ i (h : i < S.length), μ (sl+i) = (h2Q3WordCode (S[i]'h) : ℤ))
    (hsl : sl+S.length ≤ ws) (hdis : ws+5^n ≤ out)
    (hblk : NikBlk (nikEmain pQ pW pZ c0 c1 sh nn LL) c0 c1 sh u qa pp
      (nikQcSum (fun i => (μ (qa+i)).toNat) n) ws μ r0 S Rk)
    (hblkok : ∀ s : SlSt, s.ρ 0 = u → s.ρ 1 = qa → s.ρ 4 = pp → s.ρ 7 = n →
      s.ρ 8 = nikQcSum (fun i => (μ (qa+i)).toNat) n → (∀ z, z < ws → s.μ z = μ z) → r0 ⊆ s.r →
      ∀ ω ∈ S, s.ρ 12 = h2Q3WordCode ω →
      smOk (nikEmain pQ pW pZ c0 c1 sh nn LL) lim P d B (h2q3nikBlk c0 c1 sh) s)
    (hinj : ∀ a b : Word n, h2Q3WordCode a = h2Q3WordCode b → a = b)
    (hsd : ∀ i < S.length, ((sl+i : ℕ) : ℤ) ∈ r0) (hsp : out+2*S.length ≤ lim.space)
    (hsB : lim.space ≤ B) (hw : 5^(n+1) ≤ B) (hdep : d < lim.depth)
    (j : ℕ) (hj : j < S.length) :
    smOk (nikEmain pQ pW pZ c0 c1 sh nn LL) lim P d B (h2q3nikMainBody c0 c1 sh)
      (nikMIt pQ pW pZ c0 c1 sh nn LL u qa sl S.length pp ws out μ r0 j) := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g11, g16, gm, gr0, gr1, gr2⟩ :=
    nikMain_iter pQ pW pZ c0 c1 sh nn LL hd S Rk u qa sl pp ws out μ r0 hn hcode hsl hdis hblk hinj
      j hj.le _ rfl
  obtain ⟨ω, hω⟩ : ∃ ω, S[j]? = some ω := ⟨S[j], by simp [hj]⟩
  have hωS : S[j] = ω := by simpa [hj] using hω
  have hcj := hcode j hj
  rw [hωS] at hcj
  have hlt := h2Q3S_code_lt ω
  have hωS' : ω ∈ S := List.mem_of_getElem? hω
  have hμc : (nikMIt pQ pW pZ c0 c1 sh nn LL u qa sl S.length pp ws out μ r0 j).μ (sl+j) =
      (h2Q3WordCode ω : ℤ) := by
    rw [gm]; simp only [nikWMem]
    rw [if_neg (by omega), if_neg (by omega)]; exact hcj
  have hμm : (nikMIt pQ pW pZ c0 c1 sh nn LL u qa sl S.length pp ws out μ r0 j).μ (ws+h2Q3WordCode ω) =
      if h2Q3WordCode ω ∈ (S.take j).map h2Q3WordCode then 1 else 0 := by
    rw [gm]; simp only [nikWMem]
    rw [if_pos ⟨by omega, by omega⟩]; simp
  have hagree : ∀ z, z < ws → (nikMIt pQ pW pZ c0 c1 sh nn LL u qa sl S.length pp ws out μ r0 j).μ z = μ z := by
    intro z hz
    rw [gm]; simp only [nikWMem]
    rw [if_neg (by omega), if_neg (by omega)]
  have hacc : (nikAcc S Rk j).length ≤ j := nikAcc_len_le S Rk j
  simp only [nikMIt] at *
  generalize smIter (nikEmain pQ pW pZ c0 c1 sh nn LL) (h2q3nikMainBody c0 c1 sh) 11
    (nikMS0 pQ pW pZ c0 c1 sh nn LL u qa sl S.length pp ws out μ r0) j = s at *
  have hh := nikHead_run (nikEmain pQ pW pZ c0 c1 sh nn LL) s sl ws j g2 g5 g11 (h2Q3WordCode ω) hμc
  obtain ⟨hhm, hhr⟩ := nikHead_mr (nikEmain pQ pW pZ c0 c1 sh nn LL) s
  have hz1 : ws + h2Q3WordCode ω < lim.space := by omega
  have hmem1 : ((ws + h2Q3WordCode ω : ℕ) : ℤ) ∈ s.r := gr1 (show ((ws + h2Q3WordCode ω : ℕ) : ℤ) ∈ m3cells ws (5^n) from ⟨by push_cast; omega, by
    have : ws + h2Q3WordCode ω < ws + 5^n := by omega
    exact_mod_cast this⟩)
  have hmem0 : ((sl + j : ℕ) : ℤ) ∈ s.r := gr0 (hsd j hj)
  have hBok := hblkok _ (by rw [hh]; simp [g0]) (by rw [hh]; simp [g1]) (by rw [hh]; simp [g4])
    (by rw [hh]; simp [g7]) (by rw [hh]; simp [g8]) (by rw [hhm]; exact hagree) (by rw [hhr]; exact gr0)
    ω hωS' (by rw [hh]; simp)
  obtain ⟨b14, bo, bm, br⟩ := hblk _ (by rw [hh]; simp [g0]) (by rw [hh]; simp [g1])
    (by rw [hh]; simp [g4]) (by rw [hh]; simp [g7]) (by rw [hh]; simp [g8]) (by rw [hhm]; exact hagree)
    (by rw [hhr]; exact gr0) ω hωS' (by rw [hh]; simp)
  simp only [h2q3nikMainBody, smOk_append, smRun_append]
  refine ⟨⟨?_, hBok⟩, ?_⟩
  · simp [smOk, h2q3nikMainHead, Sm.ok, Sm.step, slRok, slEv, g2, g5, g11, hμc, hμm]
    refine ⟨⟨by omega, by omega, by exact_mod_cast hmem0⟩, by omega, hz1, by exact_mod_cast hmem1, by split_ifs <;> norm_num⟩
  · generalize smRun (nikEmain pQ pW pZ c0 c1 sh nn LL) (h2q3nikBlk c0 c1 sh)
      (smRun (nikEmain pQ pW pZ c0 c1 sh nn LL) h2q3nikMainHead s) = t at *
    have f : ∀ x, x ≠ 14 → (x < 20 ∨ 26 < x) → t.ρ x =
        if x = 13 then (s.μ (ws + h2Q3WordCode ω)).toNat else if x = 12 then h2Q3WordCode ω else s.ρ x := by
      intro x h1 h2; rw [bo x h1 h2, hh]
    have f5 := f 5 (by omega) (by omega)
    have f6 := f 6 (by omega) (by omega)
    have f4 := f 4 (by omega) (by omega)
    have f12 := f 12 (by omega) (by omega)
    have f13 := f 13 (by omega) (by omega)
    have f16 := f 16 (by omega) (by omega)
    simp only [if_true, if_false] at f4 f5 f6 f12 f13 f16
    norm_num at f4 f5 f6 f12 f13 f16
    rw [hμm] at f13
    by_cases hmk : h2Q3WordCode ω ∈ (S.take j).map h2Q3WordCode <;> by_cases hRk : Rk ω <;>
      simp only [hmk, hRk, if_true, if_false, ite_true, ite_false] at f13 b14 <;>
      simp [smOk, h2q3nikMainRest, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, Function.update_apply,
        f4, f5, f6, f12, f13, f16, g16, b14] <;> (try omega) <;> trace_state

theorem nikMain2_bcost (hd : NikDis pQ pW pZ c0 c1 sh) (s : SlSt) :
    smCost (nikEmain pQ pW pZ c0 c1 sh nn LL) (h2q3nikMainBody c0 c1 sh) s ≤
      250 + 3000*((nn+1)*(LL+2)) := by
  have hZ : 2*(nn+1) ≤ (nn+1)*(LL+2) := by nlinarith
  simp [smCost, h2q3nikMainBody, h2q3nikMainHead, h2q3nikBlk, h2q3nikMainRest, smCost_append', Sm.cost,
    Expr.cost, Cn.cost, nikEmain, hd.q0, hd.q1, hd.qs, hd.w0, hd.w1, hd.ws, hd.z0, hd.z1, hd.zs, hd.c01,
    hd.c0s, hd.c1s, hd.c01.symm, hd.c0s.symm, hd.c1s.symm, hd.q0.symm, hd.q1.symm, hd.qs.symm, hd.w0.symm,
    hd.w1.symm, hd.ws.symm, hd.z0.symm, hd.z1.symm, hd.zs.symm]
  omega

theorem nikMain2_pcost (hd : NikDis pQ pW pZ c0 c1 sh) (u qa sl len pp ws out n : ℕ)
    (μ : ℕ → ℤ) (r0 : Set ℤ) (hn : μ u = n) :
    smCost (nikEmain pQ pW pZ c0 c1 sh nn LL) (h2q3nikMainPre pQ pW pZ) (m3init [u, qa, sl, len, pp, ws, out] μ r0)
      ≤ 13*5^n + 90*n + 120 := by
  simp [smCost, h2q3nikMainPre, Sm.cost, Expr.cost, Sm.step, m3init, slEv, nikEmain, Function.update_apply,
    List.getD, hn, hd.qw, hd.qz, hd.wz, hd.qw.symm, hd.qz.symm, hd.wz.symm]
  omega

open Classical in
theorem nikMain2_imeets {d p : ℕ} (hd : NikDis pQ pW pZ c0 c1 sh) (hB : (B : ℤ) ≤ lim.word)
    (hp : P[p]? = some (h2q3nikMain pQ pW pZ c0 c1 sh))
    (hpQ : P[pQ]? = some h2q3nikQc) (hpW : P[pW]? = some h2q3nikPow5)
    (hpZ : P[pZ]? = some h2q3m3Zero) {n : ℕ} (S : List (Word n)) (Rk : Word n → Prop)
    (u qa sl pp ws out : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hn : μ u = n)
    (hcode : ∀ i (h : i < S.length), μ (sl+i) = (h2Q3WordCode (S[i]'h) : ℤ))
    (hsl : sl+S.length ≤ ws) (hdis : ws+5^n ≤ out)
    (hblk : NikBlk (nikEmain pQ pW pZ c0 c1 sh nn LL) c0 c1 sh u qa pp
      (nikQcSum (fun i => (μ (qa+i)).toNat) n) ws μ r0 S Rk)
    (hblkok : ∀ s : SlSt, s.ρ 0 = u → s.ρ 1 = qa → s.ρ 4 = pp → s.ρ 7 = n →
      s.ρ 8 = nikQcSum (fun i => (μ (qa+i)).toNat) n → (∀ z, z < ws → s.μ z = μ z) → r0 ⊆ s.r →
      ∀ ω ∈ S, s.ρ 12 = h2Q3WordCode ω →
      smOk (nikEmain pQ pW pZ c0 c1 sh nn LL) lim P d B (h2q3nikBlk c0 c1 sh) s)
    (hinj : ∀ a b : Word n, h2Q3WordCode a = h2Q3WordCode b → a = b)
    (hu : u < lim.space ∧ ((u : ℕ) : ℤ) ∈ r0)
    (hqd : ∀ i < n, 0 ≤ μ (qa+i) ∧ (μ (qa+i)).toNat ≤ 4 ∧ ((qa+i : ℕ) : ℤ) ∈ r0 ∧ qa+i < lim.space)
    (hsd : ∀ i < S.length, ((sl+i : ℕ) : ℤ) ∈ r0) (hsp : out+2*S.length ≤ lim.space)
    (hsB : lim.space ≤ B) (hw : 5^(n+1) ≤ B) (hqB : qa+n ≤ B) (hdep : d < lim.depth)
    (hnW : (n : ℤ) ≤ lim.word) (hlW : (S.length : ℤ) ≤ lim.word)
    (hzW : ((5^n : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(u : ℤ),(qa : ℤ),(sl : ℤ),(S.length : ℤ),(pp : ℤ),(ws : ℤ),(out : ℤ)] μ r0
      (200*((S.length+5^n+1)*(n+1)) + S.length*(250 + 3000*((nn+1)*(LL+2))))
      fun ret μ' r' => ret = (((nikAcc S Rk S.length).length : ℕ) : ℤ) ∧
        μ' = nikWMem μ S Rk ws out pp S.length ∧ r0 ⊆ r' ∧ m3cells ws (5^n) ⊆ r' ∧
        ∀ z, out ≤ z → z < out + 2*(nikAcc S Rk S.length).length → ((z : ℕ) : ℤ) ∈ r' := by
  have hit := nikMain_iter pQ pW pZ c0 c1 sh nn LL hd S Rk u qa sl pp ws out μ r0 hn hcode
    hsl hdis hblk hinj
  have hz : ws+5^n ≤ lim.space := by omega
  refine (m3proc3_imeets (d := d) (nikEmain pQ pW pZ c0 c1 sh nn LL) hB (h2q3nikMainPre pQ pW pZ)
    h2q3nikMainPost (h2q3nikMainBody c0 c1 sh) 11 (v 3) S.length [u, qa, sl, S.length, pp, ws, out] μ r0 hp
    ?_ ?_ ?_ ?_ ?_ hlW).mono ?_ ?_
  · exact nikMain2_pre_ok pQ pW pZ c0 c1 sh nn LL hd hB d u qa sl S.length pp ws out n μ r0 hn hu hpQ hpW hpZ
      hdep hqd hw hqB hnW hsB hz hzW
  · intro a ha
    simp only [h2q3nikMainBody, h2q3nikMainHead, h2q3nikBlk, h2q3nikMainRest, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    rcases ha with ((h|h)|(h|h|h|h|h|h|h|h|h|h))|(h|h|h|h|h|h|h|h|h|h|h) <;> subst h <;> simp [Sm.dest]
  · intro j hj
    obtain ⟨g0, g1, g2, g3, -⟩ := hit j hj _ rfl
    exact ⟨trivial, g3⟩
  · intro j hj
    exact nikMain2_body_ok pQ pW pZ c0 c1 sh nn LL hd S Rk u qa sl pp ws out μ r0 hn hcode hsl
      hdis hblk hblkok hinj hsd hsp hsB hw hdep j hj
  · simp [smOk, h2q3nikMainPost, Sm.ok, slRok]
  · unfold m3cost
    have hc : ∑ j ∈ Finset.range S.length, ((v 3).cost + smCost (nikEmain pQ pW pZ c0 c1 sh nn LL)
        (h2q3nikMainBody c0 c1 sh) (smIter (nikEmain pQ pW pZ c0 c1 sh nn LL) (h2q3nikMainBody c0 c1 sh) 11
          (smRun (nikEmain pQ pW pZ c0 c1 sh nn LL) (h2q3nikMainPre pQ pW pZ)
            (m3init [u, qa, sl, S.length, pp, ws, out] μ r0)) j) + 7) ≤ S.length*(258+3000*((nn+1)*(LL+2))) := by
      calc _ ≤ ∑ j ∈ Finset.range S.length, (258+3000*((nn+1)*(LL+2))) := Finset.sum_le_sum fun j hj => by
            have := nikMain2_bcost pQ pW pZ c0 c1 sh nn LL hd (smIter (nikEmain pQ pW pZ c0 c1 sh nn LL)
              (h2q3nikMainBody c0 c1 sh) 11 (smRun (nikEmain pQ pW pZ c0 c1 sh nn LL) (h2q3nikMainPre pQ pW pZ)
              (m3init [u, qa, sl, S.length, pp, ws, out] μ r0)) j)
            have e : (v 3).cost = 1 := rfl
            rw [e]; omega
        _ = _ := by simp
    have hpre := nikMain2_pcost pQ pW pZ c0 c1 sh nn LL hd u qa sl S.length pp ws out n μ r0 hn
    have hpost : smCost (nikEmain pQ pW pZ c0 c1 sh nn LL) h2q3nikMainPost (smIter (nikEmain pQ pW pZ c0 c1 sh nn LL)
        (h2q3nikMainBody c0 c1 sh) 11 (smRun (nikEmain pQ pW pZ c0 c1 sh nn LL) (h2q3nikMainPre pQ pW pZ)
        (m3init [u, qa, sl, S.length, pp, ws, out] μ r0)) S.length) ≤ 10 := by
      simp [smCost, h2q3nikMainPost, Sm.cost, Expr.cost]
    have e : (v 3).cost = 1 := rfl
    rw [e] at hc ⊢
    have h5 : 1 ≤ 5^n := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    unfold m3fin at h1 h2 h3
    generalize hs : smIter (nikEmain pQ pW pZ c0 c1 sh nn LL) (h2q3nikMainBody c0 c1 sh) 11
      (smRun (nikEmain pQ pW pZ c0 c1 sh nn LL) (h2q3nikMainPre pQ pW pZ)
        (m3init [u, qa, sl, S.length, pp, ws, out] μ r0)) S.length = s at h1 h2 h3
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g11, g16, gm, gr0, gr1, gr2⟩ :=
      hit S.length le_rfl s (by rw [← hs]; rfl)
    simp only [smRun, h2q3nikMainPost, Sm.step, slEv, Function.update_apply] at h1 h2 h3
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [h1]; simp [g16]
    · rw [h2]; exact gm
    · exact gr0.trans h3
    · exact gr1.trans h3
    · intro z hz1 hz2
      exact h3 (gr2 z hz1 hz2)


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
# H2 / Q3, owners `incid`, I1 `iroute`: the library and its specification
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The library: main, qcode, smask, pow5, zero, cnt0, cnt1, shells at offsets `0..7`. -/
def nikLib (b : ℕ) : Program :=
  [h2q3nikMain (b+1) (b+3) (b+4) (b+5) (b+6) (b+7), h2q3nikQc, h2q3nikMask, h2q3nikPow5, h2q3m3Zero,
   h2q3sCntBody h2q3sT0, h2q3sCntBody h2q3sT1, h2q3nikShells (b+2) (b+5)]

theorem nikUnitWord_mono {n s : ℕ} (L : ℕ) (h : n ≤ s) : h2Q3SUnitWord n L ≤ h2Q3SUnitWord s L := by
  unfold h2Q3SUnitWord
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem nikCost_arith (len P5 n L : ℕ) :
    200*((len+P5+1)*(n+1)) + len*(250 + 3000*((n+1)*(L+2))) ≤ 3500*((len+P5+1)*(n+1)*(L+2)) := by
  have hX1 : len*(n+1) ≤ (len+P5+1)*(n+1) := Nat.mul_le_mul_right _ (by omega)
  generalize (len+P5+1)*(n+1) = X at hX1 ⊢
  have hX2 : len ≤ X := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hX1
  have e1 : len*(250 + 3000*((n+1)*(L+2))) = 250*len + 3000*(len*(n+1)*(L+2)) := by ring
  have e3 : len*(n+1)*(L+2) ≤ X*(L+2) := Nat.mul_le_mul_right _ hX1
  have e2 : X*2 ≤ X*(L+2) := Nat.mul_le_mul_left _ (by omega)
  rw [e1]
  have : X*(L+2) ≤ X*(L+2) := le_rfl
  nlinarith

open Classical in
theorem nikIroute_core {P : Program} {b : ℕ}
    (hmain : P[b]? = some (h2q3nikMain (b+1) (b+3) (b+4) (b+5) (b+6) (b+7)))
    (hQc : P[b+1]? = some h2q3nikQc) (hMask : P[b+2]? = some h2q3nikMask)
    (hPow : P[b+3]? = some h2q3nikPow5) (hZ : P[b+4]? = some h2q3m3Zero)
    (hc0 : P[b+5]? = some (h2q3sCntBody h2q3sT0)) (hc1 : P[b+6]? = some (h2q3sCntBody h2q3sT1))
    (hsh : P[b+7]? = some (h2q3nikShells (b+2) (b+5)))
    (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : Ac.Pre)
    (q : Word U.n) (S : List (Word U.n)) (μ : ℕ → ℤ) (r : Set ℤ)
    (u top qa qtop sl ws out sites : ℕ)
    (hC : H2Q3SCtxAt U Ac ρ μ r u top) (hBnd : H2Q3SBnd U Ac ρ) (hQ : H2Q3NQAt U q μ r qa qtop)
    (hseg : Seg μ sl (S.map fun ω => (h2Q3WordCode ω : ℤ)))
    (hspan : oracleLightDenseSpan r sl S.length) (htw : top ≤ ws) (hqw : qtop ≤ ws)
    (hsl : sl+S.length ≤ ws) (hws : ws+5^sites ≤ out) (hsites : U.n ≤ sites)
    (hout : out+2*S.length ≤ lim.space) (hS : Std lim) (hd : d+2 ≤ lim.depth)
    (hword : ((h2Q3SUnitWord sites U.L : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P b d
      [(u : ℤ),(qa : ℤ),(sl : ℤ),(S.length : ℤ),(p.val : ℤ),(ws : ℤ),(out : ℤ)] μ r
      (3500*((S.length+5^U.n+1)*(U.n+1)*(U.L+2)))
      (fun ret μ' r' => ∃ l : List (Word U.n), ret = (l.length : ℤ) ∧ l.Nodup ∧
        (∀ ω, ω ∈ l ↔ ω ∈ S ∧ Ac.RouteOK ρ p q ω) ∧
        SameOn (fun y => (y < ws ∨ ws+5^sites ≤ y) ∧ (y < out ∨ out+2*l.length ≤ y)) μ μ' ∧
        r ⊆ r' ∧ oracleLightDenseSpan r' out (2*l.length) ∧
        Seg μ' out (l.flatMap fun ω => [(p.val : ℤ),(h2Q3WordCode ω : ℤ)])) := by
  have hword' : ((h2Q3SUnitWord U.n U.L : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast nikUnitWord_mono U.L hsites) hword
  obtain ⟨w5, w2, wn, wbig, wn1, wL, w4⟩ := h2q3s_limFacts hword'
  have hsp := hS.space_le
  have h100 := hS.const_le
  obtain ⟨catJ, mn, mh, mL, mj, mcat, hspan', htopc, hcell, hcat⟩ := h2q3sCtx_facts hC
  have hp5 : 5^U.n ≤ 5^sites := Nat.pow_le_pow_right (by norm_num) hsites
  have hp1 : 1 ≤ 5^U.n := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨hq1, hq2, hq3⟩ := hQ.1
  have hq2 := hQ.2.1
  obtain ⟨hq1, hq1', hq3⟩ := hQ.1
  have hp1' : 1 ≤ 5^sites := Nat.one_le_pow _ _ (by norm_num)
  have hCW : h2Q3SCtxW U.L = 11 + 3*(U.L+1) := rfl
  have hspace : out ≤ lim.space := by omega
  have htop1 : top + 1 ≤ lim.space := by omega
  have hqtop1 : qtop + 1 ≤ lim.space := by omega
  set B := lim.word.toNat with hBdef
  have hB0 : (B : ℤ) = lim.word := Int.toNat_of_nonneg (by omega)
  have hB : (B : ℤ) ≤ lim.word := hB0.le
  have hsB : lim.space ≤ B := by omega
  have hw : 5^(U.n+1) ≤ B := by omega
  have hdis : NikDis (b+1) (b+3) (b+4) (b+5) (b+6) (b+7) :=
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega⟩
  have hqc : nikQcSum (fun i => (μ (qa+i)).toNat) U.n = h2Q3WordCode q := nikQcSum_eq_code q μ qa hq2
  have hinj : ∀ a c : Word U.n, h2Q3WordCode a = h2Q3WordCode c → a = c := fun a c h => h2q3s2a_code_inj a c h
  have hblkrun : ∀ (s : SlSt), s.ρ 0 = u → s.ρ 1 = qa → s.ρ 4 = p.val → s.ρ 7 = U.n →
      s.ρ 8 = nikQcSum (fun i => (μ (qa+i)).toNat) U.n → (∀ z, z < ws → s.μ z = μ z) → r ⊆ s.r →
      ∀ ω ∈ S, s.ρ 12 = h2Q3WordCode ω →
      smOk (nikEmain (b+1) (b+3) (b+4) (b+5) (b+6) (b+7) U.n U.L) lim P d B (h2q3nikBlk (b+5) (b+6) (b+7)) s ∧
      (smRun (nikEmain (b+1) (b+3) (b+4) (b+5) (b+6) (b+7) U.n U.L) (h2q3nikBlk (b+5) (b+6) (b+7)) s).ρ 14 =
        (if Ac.RouteOK ρ p q ω then 1 else 0) ∧
      (∀ x, x ≠ 14 → (x < 20 ∨ 26 < x) →
        (smRun (nikEmain (b+1) (b+3) (b+4) (b+5) (b+6) (b+7) U.n U.L) (h2q3nikBlk (b+5) (b+6) (b+7)) s).ρ x
          = s.ρ x) ∧
      (smRun (nikEmain (b+1) (b+3) (b+4) (b+5) (b+6) (b+7) U.n U.L) (h2q3nikBlk (b+5) (b+6) (b+7)) s).μ = s.μ ∧
      (smRun (nikEmain (b+1) (b+3) (b+4) (b+5) (b+6) (b+7) U.n U.L) (h2q3nikBlk (b+5) (b+6) (b+7)) s).r = s.r := by
    intro s hs0 hs1 hs4 hs7 hs8 hsm hsr ω hω hs12
    rw [hqc] at hs8
    exact nikBlk_run (d := d) (B := B) (pQ := b+1) (pW := b+3) (pZ := b+4) (c0 := b+5) (c1 := b+6) (sh := b+7)
      (pSm := b+2) p q ω hS hd hword' hdis (by omega) hB0 hC hBnd htop1 hQ hqtop1 htw hqw hc0 hc1 hMask hsh s
      hs0 hs1 hs4 hs7 hs8 hs12 hsm hsr
  have hblk : NikBlk (nikEmain (b+1) (b+3) (b+4) (b+5) (b+6) (b+7) U.n U.L) (b+5) (b+6) (b+7) u qa p.val
      (nikQcSum (fun i => (μ (qa+i)).toNat) U.n) ws μ r S (fun ω => Ac.RouteOK ρ p q ω) := by
    intro s hs0 hs1 hs4 hs7 hs8 hsm hsr ω hω hs12
    obtain ⟨-, a, b', c, e⟩ := hblkrun s hs0 hs1 hs4 hs7 hs8 hsm hsr ω hω hs12
    exact ⟨by rw [a]; congr, b', c, e⟩
  have hcode : ∀ i (h : i < S.length), μ (sl+i) = (h2Q3WordCode (S[i]'h) : ℤ) := by
    intro i h
    have := hseg i (by simpa using h)
    simpa using this
  have hu : u < lim.space ∧ ((u : ℕ) : ℤ) ∈ r := by
    refine ⟨by omega, ?_⟩
    have := hspan' 0 (by omega)
    simpa using this
  have hqd : ∀ i < U.n, 0 ≤ μ (qa+i) ∧ (μ (qa+i)).toNat ≤ 4 ∧ ((qa+i : ℕ) : ℤ) ∈ r ∧ qa+i < lim.space := by
    intro i hi
    have e := hq2 ⟨i, hi⟩
    simp only at e
    have hl := h2q3s_letter_le (q ⟨i, hi⟩)
    refine ⟨by rw [e]; positivity, by rw [e]; simp; omega, ?_, by omega⟩
    have := hq3 (i : ℤ) (by positivity) (by push_cast; omega)
    simpa using this
  have hsd : ∀ i < S.length, ((sl+i : ℕ) : ℤ) ∈ r := by
    intro i hi
    have := hspan (i : ℤ) (by positivity) (by exact_mod_cast hi)
    simpa using this
  have hlW' : (S.length : ℤ) ≤ lim.word := by
    have : S.length ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) hsp
  have hn5 : 5^U.n ≤ 5^(U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmain' := nikMain2_imeets (lim := lim) (P := P) (B := B) (b+1) (b+3) (b+4) (b+5) (b+6) (b+7) U.n U.L
    (d := d) (p := b) hdis hB hmain hQc hPow hZ S (fun ω => Ac.RouteOK ρ p q ω) u qa sl p.val ws out μ r mn
    hcode hsl (by omega) hblk (fun s a1 a2 a3 a4 a5 a6 a7 ω hω a8 => (by
      have := (hblkrun s a1 a2 a3 a4 a5 a6 a7 ω hω a8).1; exact this)) hinj hu hqd hsd (by omega) hsB hw
    (by omega) (by omega) wn1 hlW' (le_trans (by exact_mod_cast hn5) w5)
  refine hmain'.mono ?_ ?_
  · exact nikCost_arith S.length (5^U.n) U.n U.L
  · rintro ret μ' r' ⟨h1, h2, h3, h4, h5⟩
    have hnd := nikAcc_nodup S (fun ω => Ac.RouteOK ρ p q ω) S.length
    refine ⟨nikAcc S (fun ω => Ac.RouteOK ρ p q ω) S.length, h1, hnd.1, ?_, ?_, h3, ?_, ?_⟩
    · intro ω
      constructor
      · intro h
        have := hnd.2 ω h
        rw [List.take_length] at this
        exact this
      · rintro ⟨h1', h2'⟩
        exact nikAcc_complete S _ S.length ω (by rw [List.take_length]; exact h1') h2'
    · intro y hy
      rw [h2]
      simp only [nikWMem]
      rw [if_neg (by omega), if_neg (by omega)]
    · intro i hi hi2
      have := h5 (out + i.toNat) (by omega) (by omega)
      have e : ((out + i.toNat : ℕ) : ℤ) = out + i := by omega
      rw [e] at this
      exact this
    · intro i hi
      rw [h2]
      simp only [nikWMem]
      have hlen : (List.flatMap (fun ω => [(p.val : ℤ),(h2Q3WordCode ω : ℤ)])
          (nikAcc S (fun ω => Ac.RouteOK ρ p q ω) S.length)).length =
          2*(nikAcc S (fun ω => Ac.RouteOK ρ p q ω) S.length).length := by
        simp [List.length_flatMap]; ring
      rw [hlen] at hi
      rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩]
      simp only [nikItems, Nat.add_sub_cancel_left]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact hi)]
      simp

/-- (I1) assembled. -/
def nikIroutePart : H2Q3NIPart 1 (fun A _ => A.iroute) (fun _ _ => True) (H2Q3NIrouteSpec 3500) where
  lib A := nikLib A.iroute
  len := 8
  hlen A := rfl
  ent _ := 0
  spec A P base h hI _ := by
    have hb : A.iroute = base := by simpa using h 0
    rw [hb] at hI
    unfold H2Q3NIrouteSpec
    rw [hb]
    intro lim d U Ac ρ p q S μ r u top qa qtop sl ws out sites hC hBnd hQ hpref hseg hspan htw hqw hsl hws
      hsites hout hS hd hword
    have g : ∀ i (hi : i < 8), P[base+i]? = (nikLib base)[i]? := fun i hi => hI i (by simpa [nikLib] using hi)
    exact nikIroute_core (b := base) (by simpa [nikLib] using g 0 (by norm_num))
      (by simpa [nikLib] using g 1 (by norm_num)) (by simpa [nikLib] using g 2 (by norm_num))
      (by simpa [nikLib] using g 3 (by norm_num)) (by simpa [nikLib] using g 4 (by norm_num))
      (by simpa [nikLib] using g 5 (by norm_num)) (by simpa [nikLib] using g 6 (by norm_num))
      (by simpa [nikLib] using g 7 (by norm_num)) lim d U Ac ρ p q S μ r u top qa qtop sl ws out sites hC hBnd hQ
      hseg hspan htw hqw hsl hws hsites hout hS hd hword

theorem h2q3ninc_i1_iroute_done : stub_pi% @h2q3ninc_i1_iroute.stmt :=
  ⟨3500, ⟨nikIroutePart⟩⟩

end
end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2q3ninc_caps`: the facts of the samples record and the route count
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The set of route descriptors of a request is finite. -/
theorem h2q3nik_rte_finite {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) : {e | h2Q3NRte o z e}.Finite := by
  classical
  let g : ((c : (o.G.fam (o.tau z)).Cls) × (∀ f, (o.act (o.tau z) c f).Pre) ×
      (∀ f, Word ((o.G.fam (o.tau z)).U f).n)) → List ℤ := fun t =>
    h2Q3NDescW o.F (o.D.request z) (o.tau z).val (h2Q3ClsCode _ t.1)
      (fun f => ((t.2.1 f).val : ℤ)) (fun f => (h2Q3WordCode (t.2.2 f) : ℤ))
  refine (Set.finite_range g).subset ?_
  rintro e ⟨c, -, p, ω, he, -⟩
  exact ⟨⟨c, p, ω⟩, he.symm⟩

/-- The route counts of all requests sum to at most the polynomial. -/
theorem h2q3nik_rcnt_sum {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (o : H2Q3NObj C x hp)
    (ho : o.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    (∑ z, h2Q3NRCnt o z) ≤ polyBound 64 32 [x.n] := by
  classical
  let ie : Fin (h2QReqs x hp) → List (List ℤ) := fun z => (h2q3nik_rte_finite o z).toFinset.toList
  have hie : ∀ z, (ie z).Nodup ∧ ∀ e, e ∈ ie z ↔ h2Q3NRte o z e := fun z =>
    ⟨Finset.nodup_toList _, fun e => by simp [ie]⟩
  have hl : ∀ z, h2Q3NRCnt o z = (ie z).length := fun z => by
    simp only [h2Q3NRCnt, ie, Finset.length_toList]
    rw [Set.ncard_eq_toFinset_card _ (h2q3nik_rte_finite o z)]
  simp only [hl]
  exact h2Q3N_routeCount_done C Q Nb M ε ps lim hn source plan b hb mem live o ho ie hie

/-- Atoms of the samples record. -/
theorem h2q3nik_atoms {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (o : H2Q3NObj C x hp)
    (h : o.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    let S := h2QSites x hp
    let ℓ := C.g.sizes.length
    let W := h2Q3SW ℓ S
    0 < o.F ∧ o.F ≤ S ∧ 0 < o.T ∧ o.L+1 ≤ ℓ ∧ o.T ≤ x.n+S+1 ∧
    o.NC ≤ x.n+S+1 ∧ o.nmax+2 ≤ (x.n+2)*W ∧ (∀ τ f, ((o.G.fam τ).U f).n ≤ S) := by
  intro S ℓ W
  have hh := h
  obtain ⟨hF, hcap, hT, hsum, hLn⟩ := h2q3nsm_base_facts o h
  have hτ0 : Fin o.T := ⟨0, hT⟩
  have hLℓ : o.L+1 ≤ ℓ := by
    have := (hcap.2 hτ0).1
    rwa [(hLn hτ0).1] at this
  have hcap2 := (hcap.2 hτ0).2
  rw [(hLn hτ0).2, (hLn hτ0).1] at hcap2
  have hexp : 1 ≤ o.F*(o.L+1) := Nat.mul_pos hF (Nat.succ_pos _)
  have hpow : o.nmax+1 ≤ (o.nmax+1)^(o.F*(o.L+1)) := by
    calc o.nmax+1 = (o.nmax+1)^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hexp
  have hNC : o.NC = (o.nmax+1)^(o.F*(o.L+1)) := h.2.2.2.2.2.2.2.2
  have hT1 : o.T ≤ x.n+S+1 := by
    calc o.T = o.T*1 := (mul_one _).symm
      _ ≤ o.T*(o.nmax+1)^(o.F*(o.L+1)) := Nat.mul_le_mul_left _
          (Nat.one_le_pow _ _ (by omega))
      _ ≤ _ := hcap2
  have hnm : o.nmax+1 ≤ x.n+S+1 := by
    calc o.nmax+1 ≤ (o.nmax+1)^(o.F*(o.L+1)) := hpow
      _ ≤ o.T*(o.nmax+1)^(o.F*(o.L+1)) := Nat.le_mul_of_pos_left _ hT
      _ ≤ _ := hcap2
  have hNC1 : o.NC ≤ x.n+S+1 := by
    rw [hNC]
    calc _ ≤ o.T*(o.nmax+1)^(o.F*(o.L+1)) := Nat.le_mul_of_pos_left _ hT
      _ ≤ _ := hcap2
  have hW1 : S+1 ≤ W := by
    have h1 : S < 2^S := Nat.lt_two_pow_self
    have h2 : 2^S ≤ 128*(ℓ+2)*2^S := Nat.le_mul_of_pos_left _ (by omega : 0 < 128*(ℓ+2))
    show S+1 ≤ 128*(ℓ+2)*2^S
    omega
  refine ⟨hF, hcap.1, hT, hLℓ, hT1, hNC1, ?_, ?_⟩
  · calc o.nmax+2 ≤ x.n+S+2 := by omega
      _ ≤ (x.n+2)*(S+1) := by nlinarith
      _ ≤ (x.n+2)*W := Nat.mul_le_mul_left _ hW1
  · intro τ f
    have hs := hsum τ
    show _ ≤ h2QSites x hp
    rw [← hs]
    exact Finset.single_le_sum (f := fun f => ((o.G.fam τ).U f).n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ f)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2q3ninc_caps`: the per-request work bound
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The scanned list length is at most `5^n+25^n`. -/
theorem h2q3nik_lam_le {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) (hSG : ∀ τ c f p, (o.smp τ c f p).length ≤
      5^((o.G.fam τ).U f).n+5^((o.G.fam τ).U f).n*5^((o.G.fam τ).U f).n)
    (z : Fin (h2QReqs x hp)) (code : ℕ) (f : Fin o.F) :
    h2Q3NLam o z code f ≤ 5^((o.G.fam (o.tau z)).U f).n+
      5^((o.G.fam (o.tau z)).U f).n*5^((o.G.fam (o.tau z)).U f).n := by
  unfold h2Q3NLam
  split
  · split
    · exact Nat.zero_le _
    · exact hSG _ _ _ _
  · exact Nat.zero_le _

/-- The per-unit term of a code. -/
theorem h2q3nik_unit_le {a W S l : ℕ} (hW : 128 ≤ W) (hS : S+1 ≤ W) (hl : l ≤ W)
    (h5 : 25^S ≤ W^5) (haS : a ≤ S) (lam : ℕ) (hlam : lam ≤ 5^a+5^a*5^a) :
    (lam+5^a+1)*(S+1)*l ≤ 4*W^7 := by
  have ha : 25^a ≤ 25^S := Nat.pow_le_pow_right (by norm_num) haS
  have e : 5^a*5^a = 25^a := by rw [← mul_pow]; norm_num
  have h1 : 1 ≤ 5^a := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 5^a ≤ 5^a*5^a := Nat.le_mul_of_pos_left _ h1
  have h3 : lam+5^a+1 ≤ 4*W^5 := by
    have : 1 ≤ 5^a*5^a := Nat.mul_pos h1 h1
    omega
  have h4 : l ≤ W := hl
  calc (lam+5^a+1)*(S+1)*l ≤ (4*W^5)*W*W := by gcongr
    _ = 4*W^7 := by ring

/-- The work of one request. -/
theorem h2q3nik_reqW_le {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) (W ℓ n : ℕ) (hW : 128 ≤ W) (hS : h2QSites x hp+1 ≤ W)
    (hl : ℓ+2 ≤ W) (h2 : 2^(h2QSites x hp) ≤ W) (hF : o.F ≤ h2QSites x hp)
    (hL : o.L+1 ≤ ℓ) (hNC : o.NC ≤ n+h2QSites x hp+1) (hnx : n+h2QSites x hp+1 ≤ (n+2)*W)
    (hnm : o.nmax+2 ≤ (n+2)*W)
    (hnS : ∀ τ f, ((o.G.fam τ).U f).n ≤ h2QSites x hp)
    (hSG : ∀ τ c f p, (o.smp τ c f p).length ≤
      5^((o.G.fam τ).U f).n+5^((o.G.fam τ).U f).n*5^((o.G.fam τ).U f).n)
    (z : Fin (h2QReqs x hp)) :
    h2Q3NIReqW o z ≤ 7*((n+2)^2*W^9)+h2Q3NRCnt o z*(3+2*o.F) := by
  have h5 := h2q3nsm_two_pow5 h2
  have hctx := h2q3nsm_ctx_le hW hS hl hF hL hnm
  have hunit : ∀ code, ((o.F+1)*((o.F+1)*(o.L+2)*(o.nmax+2)+(h2QSites x hp+o.L+2)^3) +
      ∑ f, (h2Q3NLam o z code f+5^((o.G.fam (o.tau z)).U f).n+1)*(h2QSites x hp+1)*(o.L+2)) ≤
      5*((n+2)*W^8) := by
    intro code
    have h1 : ∑ f, (h2Q3NLam o z code f+5^((o.G.fam (o.tau z)).U f).n+1)*(h2QSites x hp+1)*
        (o.L+2) ≤ ∑ _f : Fin o.F, 4*W^7 :=
      Finset.sum_le_sum fun f _ => h2q3nik_unit_le hW hS (by omega) h5 (hnS _ f) _
        (h2q3nik_lam_le o hSG z code f)
    have h2' : ∑ _f : Fin o.F, 4*W^7 = o.F*(4*W^7) := by simp
    have h3 : o.F*(4*W^7) ≤ W*(4*W^7) := Nat.mul_le_mul_right _ (by omega)
    have h4 : W*(4*W^7) = 4*W^8 := by ring
    have h6 : W^8 ≤ (n+2)*W^8 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hsum : (∑ code ∈ Finset.range o.NC, ((o.F+1)*((o.F+1)*(o.L+2)*(o.nmax+2)+
      (h2QSites x hp+o.L+2)^3) +
      ∑ f, (h2Q3NLam o z code f+5^((o.G.fam (o.tau z)).U f).n+1)*(h2QSites x hp+1)*(o.L+2))) ≤
      o.NC*(5*((n+2)*W^8)) := by
    calc _ ≤ ∑ _code ∈ Finset.range o.NC, 5*((n+2)*W^8) := Finset.sum_le_sum fun c _ => hunit c
      _ = _ := by simp
  have hNC2 : o.NC*(5*((n+2)*W^8)) ≤ ((n+2)*W)*(5*((n+2)*W^8)) :=
    Nat.mul_le_mul_right _ (hNC.trans hnx)
  have hX : ((n+2)*W)*(5*((n+2)*W^8)) = 5*((n+2)^2*W^9) := by ring
  have hl3 : (o.F+1)*(h2QSites x hp+1)*(o.nmax+2) ≤ W*W*((n+2)*W) := by
    have : o.F+1 ≤ W := by omega
    gcongr
  have hl4 : W*W*((n+2)*W) = (n+2)*W^3 := by ring
  have hl5 : (n+2)*W^3 ≤ (n+2)^2*W^9 := by
    have : W^3 ≤ W^9 := Nat.pow_le_pow_right (by omega) (by omega)
    calc (n+2)*W^3 ≤ (n+2)*W^9 := Nat.mul_le_mul_left _ this
      _ ≤ (n+2)*((n+2)*W^9) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
      _ = _ := by ring
  have hpos : 1 ≤ (n+2)^2*W^9 := Nat.one_le_iff_ne_zero.2 (by positivity)
  unfold h2Q3NIReqW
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
# `h2q3ninc_caps`: the every-input caps
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nik_ar1 (R P : ℕ) : R ≤ (R+1)*(P+1) := by nlinarith
theorem h2q3nik_ar2 (R P : ℕ) : P ≤ (R+1)*(P+1) := by nlinarith

theorem h2q3nik_iws (F S L W : ℕ) (hW : 128 ≤ W) (hS : S+1 ≤ W) (hl : L+1 ≤ W) (hF : F ≤ S)
    (h5 : 25^S ≤ W^5) : F*(L+1)+(11+3*(L+1))+(S+L+8)+F*(2*S)+F*(2*(5^S+25^S))+5^S+2*F+16 ≤
      16*W^6 := by
  have h55 : 5^S ≤ 25^S := Nat.pow_le_pow_left (by norm_num) _
  have a1 : F*(L+1) ≤ W*W := Nat.mul_le_mul (by omega) hl
  have a2 : F*(2*S) ≤ W*(2*W) := Nat.mul_le_mul (by omega) (by omega)
  have a3 : F*(2*(5^S+25^S)) ≤ W*(2*(2*W^5)) := Nat.mul_le_mul (by omega) (by omega)
  have b1 : W ≤ W*W := Nat.le_mul_of_pos_right _ (by omega)
  have b2 : W*W ≤ W^6 := by
    calc W*W = W^2 := (sq W).symm
      _ ≤ W^6 := Nat.pow_le_pow_right (by omega) (by omega)
  have b3 : W^5 ≤ W^6 := Nat.pow_le_pow_right (by omega) (by omega)
  have b4 : W*(2*(2*W^5)) = 4*W^6 := by ring
  have b5 : W*(2*W) = 2*(W*W) := by ring
  have b6 : 16 ≤ W*W := by nlinarith
  omega

theorem h2q3ninc_caps_done : stub_pi% @h2q3ninc_caps.stmt := by
  intro C Q Nb M ε ps
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = C.g.sizes.length := ⟨_, rfl⟩
  obtain ⟨OW, hOW⟩ : ∃ OW, OW = h2Q3SOwnW C := ⟨_, rfl⟩
  refine ⟨700+9*ℓ+OW+(ℓ+56)*(ℓ+40), 700+12*ℓ, ?_⟩
  intro lim x _ hp hn source plan b hb mem live o hRec
  have hat := h2q3nik_atoms o hRec
  dsimp only at hat
  rw [← hℓ] at hat
  obtain ⟨hF0, hFS, hT0, hL, hT1, hNC, hnm, hnS⟩ := hat
  have hsum := h2q3nik_rcnt_sum o hRec
  obtain ⟨-, -, -, -, -, -, -, hSG, -⟩ := hRec
  obtain ⟨W, hWd⟩ : ∃ W, W = h2Q3SW ℓ (h2QSites x hp) := ⟨_, rfl⟩
  rw [← hWd] at hnm
  have hWe : W = 128*(ℓ+2)*2^(h2QSites x hp) := hWd
  have hW1 : 128 ≤ W := by rw [hWd]; exact h2Q3SW_ge _ _
  have hS1 : h2QSites x hp+1 ≤ W := by
    have h1 : h2QSites x hp < 2^(h2QSites x hp) := Nat.lt_two_pow_self
    have h2 : 2^(h2QSites x hp) ≤ 128*(ℓ+2)*2^(h2QSites x hp) :=
      Nat.le_mul_of_pos_left _ (by omega : 0 < 128*(ℓ+2))
    rw [hWe]; omega
  have hl : ℓ+2 ≤ W := by
    have h1 : 1 ≤ 2^(h2QSites x hp) := Nat.one_le_two_pow
    rw [hWe]
    calc ℓ+2 ≤ 128*(ℓ+2) := by omega
      _ = 128*(ℓ+2)*1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  have h2 : 2^(h2QSites x hp) ≤ W := by
    rw [hWe]; exact Nat.le_mul_of_pos_left _ (by omega : 0 < 128*(ℓ+2))
  have h5 := h2q3nsm_two_pow5 h2
  have hnx : x.n+h2QSites x hp+1 ≤ (x.n+2)*W := by
    calc x.n+h2QSites x hp+1 ≤ (x.n+2)*(h2QSites x hp+1) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_left _ hS1
  have hreq := fun z => h2q3nik_reqW_le o W ℓ x.n hW1 hS1 hl h2 hFS hL hNC hnx hnm hnS
    (fun τ c f p => hSG.2.1 τ c f p) z
  -- the polynomial atoms
  have hQ := h2q3nsm_Q_pos (foldedScratchOracleTask.pars x)
  have pbn := h2q3nsm_pb_n x
  have pbR := h2q3nsm_pb_reqs x hp
  have pbP := h2q3nsm_pb_P x _ hsum
  have pbW : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod (ℓ+56) 12 W := by
    rw [hWd]; exact h2q3nsm_pb_W x hp ℓ
  obtain ⟨X, hXd⟩ : ∃ X, X = (x.n+2)^2*W^9 := ⟨_, rfl⟩
  have pbX : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod (2+9*(ℓ+56)) 110 X := by
    rw [hXd]; exact h2q3nsmPB_mono hQ (by omega) (by omega)
      (h2q3nsmPB_mul (h2q3nsmPB_pow 2 pbn) (h2q3nsmPB_pow 9 pbW))
  have hX1 : 1 ≤ X := by rw [hXd]; exact Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  have hWX : W ≤ X := by
    rw [hXd]
    calc W ≤ W^9 := by
          calc W = W^1 := (pow_one _).symm
            _ ≤ W^9 := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ (x.n+2)^2*W^9 := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have hnW : (x.n+2)*W ≤ X := by
    rw [hXd]
    calc (x.n+2)*W ≤ (x.n+2)^2*W := Nat.mul_le_mul_right _ (by nlinarith)
      _ ≤ _ := Nat.mul_le_mul_left _ (by
        calc W = W^1 := (pow_one _).symm
          _ ≤ W^9 := Nat.pow_le_pow_right (by omega) (by omega))
  have hRn : h2QReqs x hp+1 ≥ 1 := by omega
  have hPn : (∑ z, h2Q3NRCnt o z)+1 ≥ 1 := by omega
  set R := h2QReqs x hp with hRd
  set P := ∑ z, h2Q3NRCnt o z with hPd
  have pbRPX := h2q3nsmPB_mul (h2q3nsmPB_mul pbR pbP) pbX
  have c64 : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod 6 0 64 :=
    h2q3nsmPB_const (by norm_num) hQ
  have pbAll := h2q3nsmPB_mul c64 pbRPX
  have hRPX : X ≤ (R+1)*(P+1)*X := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have hbig : 1 ≤ (R+1)*(P+1)*X := hX1.trans hRPX
  have hs1 : 6+(9+65+(2+9*(ℓ+56))) ≤ 700+9*ℓ+OW+(ℓ+56)*(ℓ+40) := by nlinarith only [Nat.zero_le (ℓ*ℓ), Nat.zero_le ℓ]
  have hk1 : 0+(5+32+110) ≤ 700+12*ℓ := by omega
  have hwork : h2Q3NIncWork o ≤ 64*((R+1)*(P+1)*X) := by
    unfold h2Q3NIncWork
    have e1 : ∑ z, h2Q3NIReqW o z ≤ R*(7*X)+(3+2*o.F)*P := by
      calc ∑ z, h2Q3NIReqW o z ≤ ∑ z : Fin R, (7*X+h2Q3NRCnt o z*(3+2*o.F)) :=
            Finset.sum_le_sum fun z _ => by rw [hXd]; exact hreq z
        _ = R*(7*X)+(3+2*o.F)*P := by
            have hm : ∑ z, h2Q3NRCnt o z*(3+2*o.F) = P*(3+2*o.F) := (Finset.sum_mul _ _ _).symm
            rw [Finset.sum_add_distrib, hm]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            ring
    have e2 : o.T*(h2QSites x hp+o.F+1) ≤ 2*X := by
      have : o.T*(h2QSites x hp+o.F+1) ≤ ((x.n+2)*W)*(2*W) :=
        Nat.mul_le_mul (hT1.trans hnx) (by omega)
      have h3 : (x.n+2)*W*(2*W) = 2*(((x.n+2)*W)*W) := by ring
      have h4 : ((x.n+2)*W)*W ≤ X := by
        rw [hXd]
        calc ((x.n+2)*W)*W = (x.n+2)*W^2 := by ring
          _ ≤ (x.n+2)*((x.n+2)*W^9) := Nat.mul_le_mul_left _ (by
              calc W^2 ≤ W^9 := Nat.pow_le_pow_right (by omega) (by omega)
                _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega))
          _ = _ := by ring
      omega
    have e3 : (3+2*o.F)*P ≤ 3*W*P := Nat.mul_le_mul_right _ (by omega)
    have e4 : W*P ≤ X*P := Nat.mul_le_mul_right _ hWX
    have e5 : R*X ≤ (R+1)*(P+1)*X := Nat.mul_le_mul_right _ (h2q3nik_ar1 R P)
    have e6 : X*P ≤ (R+1)*(P+1)*X := by
      have := Nat.mul_le_mul_left X (h2q3nik_ar2 R P)
      linarith
    have e7 : R ≤ R*X := Nat.le_mul_of_pos_right _ hX1
    have e8 : R ≤ (R+1)*(P+1)*X := e7.trans (e5.trans' (by omega))
    linarith only [e1, e2, e3, e4, e5, e6, hbig, hRPX, e8, hRd]
  have hcells : h2Q3NIncCells o ≤ 64*((R+1)*(P+1)*X) := by
    have hiws : h2Q3NIWs o ≤ 16*X := by
      have h6 : W^6 ≤ X := by
        rw [hXd]
        calc W^6 ≤ W^9 := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ _ := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
      have := h2q3nik_iws o.F (h2QSites x hp) o.L W hW1 hS1 (by omega) hFS h5
      unfold h2Q3NIWs h2Q3SCtxW
      omega
    have hm : ∑ z, h2Q3NRCnt o z*(3+2*o.F) = P*(3+2*o.F) := (Finset.sum_mul _ _ _).symm
    have e3 : (3+2*o.F)*P ≤ 3*W*P := Nat.mul_le_mul_right _ (by omega)
    have e4 : W*P ≤ X*P := Nat.mul_le_mul_right _ hWX
    have e5 : X*P ≤ (R+1)*(P+1)*X := by
      have := Nat.mul_le_mul_left X (h2q3nik_ar2 R P)
      linarith
    have e6 : o.T*o.F ≤ X := by
      have : o.T*o.F ≤ ((x.n+2)*W)*W := Nat.mul_le_mul (hT1.trans hnx) (by omega)
      have h4 : ((x.n+2)*W)*W ≤ X := by
        rw [hXd]
        calc ((x.n+2)*W)*W = (x.n+2)*W^2 := by ring
          _ ≤ (x.n+2)*((x.n+2)*W^9) := Nat.mul_le_mul_left _ (by
              calc W^2 ≤ W^9 := Nat.pow_le_pow_right (by omega) (by omega)
                _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega))
          _ = _ := by ring
      omega
    have e8 : R ≤ (R+1)*(P+1)*X := (Nat.le_mul_of_pos_right _ hX1).trans
      (Nat.mul_le_mul_right _ (h2q3nik_ar1 R P))
    unfold h2Q3NIncCells
    rw [hm]
    linarith only [hiws, e3, e4, e5, e6, e8, hbig, hRPX, hRd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ hs1 hk1 (h2q3nsmPB_le hwork pbAll))
  · exact h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ hs1 hk1 (h2q3nsmPB_le hcells pbAll))
  · intro hT
    have hL1 : o.L+1 ≤ ℓ := hL
    let U₀ : UnitSpec := ⟨h2QSites x hp, 0, o.L, fun _ => 0, rfl, fun _ _ _ => le_rfl, le_rfl,
      Nat.zero_le _⟩
    have hw : h2Q3SUnitWord (h2QSites x hp) o.L ≤ W^(ℓ+23) := by
      rw [hWd]; exact h2Q3SW_word U₀ ℓ (h2QSites x hp) le_rfl hL1
    have hOW1 : h2Q3SOwnW C ≤ 2^OW := by
      rw [← hOW]; exact (Nat.lt_two_pow_self).le
    have pbO : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod OW 0
        (h2Q3SOwnW C) := by
      unfold h2q3nsmPB; simpa using hOW1
    have := h2q3nsmPB_mul pbO (h2q3nsmPB_pow (ℓ+23) pbW)
    refine h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ ?_ ?_
      (h2q3nsmPB_le (Nat.mul_le_mul_left _ hw) this))
    · nlinarith only [Nat.zero_le ℓ, Nat.zero_le (ℓ*ℓ)]
    · nlinarith only [Nat.zero_le ℓ]
  · have h8 : x.n+h2QSites x hp+2 ≤ (x.n+2)*W := by
      calc x.n+h2QSites x hp+2 ≤ (x.n+2)*(h2QSites x hp+1) := by nlinarith only [Nat.zero_le (x.n*h2QSites x hp)]
        _ ≤ _ := Nat.mul_le_mul_left _ hS1
    have h6 : (x.n+h2QSites x hp+2)^2 ≤ ((x.n+2)*W)^2 := Nat.pow_le_pow_left h8 2
    have := h2q3nsmPB_pow 2 (h2q3nsmPB_mul pbn pbW)
    refine h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ ?_ ?_ (h2q3nsmPB_le h6 this))
    · nlinarith only [Nat.zero_le ℓ, Nat.zero_le (ℓ*ℓ)]
    · nlinarith only [Nat.zero_le ℓ]

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2q3ninc_cost`: the request count times a polylog and `Dm^{1/(5·10^11)}` fits the envelope

`Dm = 4^{mid} ≤ 4·s·p ≤ 8·n^{0.09}` on the regular set, so `Dm^{1/(5·10^11)} ≤ 8·n^{1.8·10^{-13}}`,
inside the read slack `h2EnvSlack = 2.5·10^{-13}` together with `n^{10^{-14}}` for the logs.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The slack factor. -/
def h2q3nicD (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : ℝ :=
  ((2 : ℝ)^(2*mid x hp : ℕ))^((1 : ℝ)/(5*10^11))

set_option maxHeartbeats 1600000 in
/-- `len·(sites+1)^c·Dm^δ ≤ K·(env+1)` on the regular set. -/
theorem h2q3nic_absorb (c : ℕ) : ∃ K N : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p),
    h2Regular N (foldedScratchOracleTask.pars x) →
    (x.len : ℝ)*(((h2QSites x hp : ℝ)+1)^c*h2q3nicD x hp) ≤
      K*((h2Env (foldedScratchOracleTask.pars x) : ℝ)+1) := by
  set k : ℕ := c+1 with hk
  have hk0 : (0 : ℝ) < k := by positivity
  set ε : ℝ := 1/10^14 with hεd
  have hε0 : 0 < ε := by norm_num [ε]
  set A : ℝ := 2/(ε/k)+1 with hA
  have hA1 : 1 ≤ A := by
    have : 0 ≤ 2/(ε/k) := by positivity
    linarith
  refine ⟨⌈2*50^k*A^k*8⌉₊, 2, fun x _ hp hReg => ?_⟩
  obtain ⟨hN,hs,hp2,hpb⟩ := hReg
  set pars := foldedScratchOracleTask.pars x with hpars
  set n := parN pars with hn
  set s := parS pars with hsdef
  set p := parP pars with hpdef
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hnx : n = x.n := rfl
  have hsx : s = x.s := rfl
  have hpx : p = x.p := rfl
  obtain ⟨hs1,hs2,hs3,hsn⟩ := fullFoldWitnessBlock_bounds hn1
  rw [← hs] at hs1 hs2 hs3 hsn
  have hb0 : fullFoldWitnessBlockExponent+1/10^14 ≤ 1 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have hpn : p ≤ n := by
    have h1 : (p : ℝ) ≤ n := hpb.trans (by
      calc (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) ≤ (n : ℝ)^(1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hnR hb0
        _ = n := Real.rpow_one _)
    exact_mod_cast h1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hφ : 0 ≤ h2Phase pars := by
    unfold h2Phase
    exact Real.logb_nonneg hn1R (by exact_mod_cast (show 1 ≤ p by omega))
  set φ := h2Phase pars with hφdef
  set ℓ := Nat.log 2 n with hℓ
  have hMl : h2Mid pars ≤ ℓ+1 := by
    change Nat.clog 4 (s*p) ≤ ℓ+1
    have hsp : 1 ≤ s*p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hM4 := c6_four_pow_clog_le _ hsp
    have h1 : n < 2^(ℓ+1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : n*n < 4^(ℓ+1) := by
      calc n*n < 2^(ℓ+1)*2^(ℓ+1) := Nat.mul_lt_mul'' h1 h1
        _ = 4^(ℓ+1) := by rw [← mul_pow]; norm_num
    have h3 : 4^(Nat.clog 4 (s*p)) < 4^(ℓ+2) := by
      calc 4^(Nat.clog 4 (s*p)) ≤ 4*(s*p) := hM4
        _ ≤ 4*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hsn hpn)
        _ < 4*4^(ℓ+1) := by omega
        _ = 4^(ℓ+2) := by ring
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp h3
    omega
  have hmid : mid x hp = h2Mid pars := rfl
  have hSites := h2Q3_sites_le x hp
  have hYn : h2QSites x hp+1 ≤ 50*(ℓ+1) := by
    have h1 : ((h2QSites x hp : ℕ) : ℝ) ≤ 24*((mid x hp : ℝ)+1) := hSites
    have h2 : (mid x hp : ℝ) ≤ ℓ+1 := by rw [hmid]; exact_mod_cast hMl
    have : ((h2QSites x hp : ℕ) : ℝ) ≤ 24*((ℓ : ℝ)+2) := by linarith
    have h3 : h2QSites x hp ≤ 24*(ℓ+2) := by exact_mod_cast this
    omega
  -- Dm ≤ 8 n^{0.09}
  have hDm : ((2 : ℝ)^(2*mid x hp : ℕ)) ≤ 8*(n : ℝ)^((9 : ℝ)/100) := by
    have hsp : 1 ≤ s*p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hM4 : 4^(mid x hp) ≤ 4*(s*p) := by rw [hmid]; exact c6_four_pow_clog_le _ hsp
    have e4 : (2 : ℝ)^(2*mid x hp : ℕ) = 4^(mid x hp) := by
      rw [pow_mul]; norm_num
    rw [e4]
    have h1 : ((4 : ℝ)^(mid x hp)) ≤ 4*((s : ℝ)*p) := by exact_mod_cast hM4
    have h2 : (s : ℝ)*p ≤ (2*(n : ℝ)^fullFoldWitnessBlockExponent)*
        (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) :=
      mul_le_mul hs2 hpb hp0.le (by positivity)
    have h3 : (n : ℝ)^fullFoldWitnessBlockExponent*(n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) ≤
        (n : ℝ)^((9 : ℝ)/100) := by
      rw [← Real.rpow_add hn0]
      refine Real.rpow_le_rpow_of_exponent_le hnR ?_
      unfold fullFoldWitnessBlockExponent; norm_num
    calc ((4 : ℝ)^(mid x hp)) ≤ 4*((s : ℝ)*p) := h1
      _ ≤ 4*((2*(n : ℝ)^fullFoldWitnessBlockExponent)*
        (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14)) := by gcongr
      _ = 8*((n : ℝ)^fullFoldWitnessBlockExponent*
        (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14)) := by ring
      _ ≤ 8*(n : ℝ)^((9 : ℝ)/100) := by gcongr
  have hDδ : h2q3nicD x hp ≤ 8*(n : ℝ)^(((9 : ℝ)/100)*((1 : ℝ)/(5*10^11))) := by
    unfold h2q3nicD
    have h1 := Real.rpow_le_rpow (by positivity) hDm (show (0 : ℝ) ≤ (1 : ℝ)/(5*10^11) by positivity)
    refine h1.trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hn0.le]
    have : (8 : ℝ)^((1 : ℝ)/(5*10^11)) ≤ 8 := by
      calc (8 : ℝ)^((1 : ℝ)/(5*10^11)) ≤ (8 : ℝ)^(1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 8 := Real.rpow_one _
    gcongr
  have hlen : x.len = walshNativeBlockCount x.n x.s*x.n*x.n := h2q3km_len_eq x
  have hS : x.s = fullFoldWitnessBlock x.n := hs
  have hQ : (x.len : ℝ) ≤ 2*(n : ℝ)^(3-fullFoldWitnessBlockExponent) := by
    have h := selectorWitnessBlockMajorRequests_le hn1
    rw [hlen, hS]
    exact_mod_cast h
  have hrows := savedHighSparseRowsExponent_le_read φ hφ
  have hEnv : (n : ℝ)^(savedHighSparsePerTrialReadExponent φ+h2EnvSlack) ≤ (h2Env pars : ℝ) := by
    refine le_trans ?_ (h2Env_ceil_le _)
    refine le_trans ?_ (Nat.le_ceil _)
    have : (0 : ℝ) ≤ (parN pars : ℝ)^(savedHighProductPerTrialStartupExponent φ+h2EnvSlack) := by
      positivity
    linarith
  have hExp : (n : ℝ)^(3-fullFoldWitnessBlockExponent)*((n : ℝ)^ε*
      (n : ℝ)^(((9 : ℝ)/100)*((1 : ℝ)/(5*10^11)))) ≤
      (n : ℝ)^(savedHighSparsePerTrialReadExponent φ+h2EnvSlack) := by
    rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
    apply Real.rpow_le_rpow_of_exponent_le hnR
    simp only [hεd,h2EnvSlack]; norm_num; linarith
  have hL : (ℓ : ℝ)+1 ≤ A*(n : ℝ)^(ε/k) := c6_natLog_succ_le_rpow hn1 (by positivity)
  have hLk : ((ℓ : ℝ)+1)^k ≤ A^k*(n : ℝ)^ε := by
    calc ((ℓ : ℝ)+1)^k ≤ (A*(n : ℝ)^(ε/k))^k := pow_le_pow_left₀ (by positivity) hL _
      _ = A^k*((n : ℝ)^(ε/k))^k := mul_pow _ _ _
      _ = A^k*(n : ℝ)^ε := by
          have : ((n : ℝ)^(ε/k))^k = (n : ℝ)^ε := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
            congr 1
            field_simp
          rw [this]
  have hY : ((h2QSites x hp : ℝ)+1) ≤ 50*((ℓ : ℝ)+1) := by exact_mod_cast hYn
  have hl1 : (1 : ℝ) ≤ (ℓ : ℝ)+1 := by linarith [(Nat.cast_nonneg ℓ : (0:ℝ) ≤ ℓ)]
  have hY0 : (0 : ℝ) ≤ (h2QSites x hp : ℝ)+1 := by positivity
  have hYc : ((h2QSites x hp : ℝ)+1)^c ≤ 50^k*(A^k*(n : ℝ)^ε) := by
    calc ((h2QSites x hp : ℝ)+1)^c ≤ (50*((ℓ : ℝ)+1))^c := pow_le_pow_left₀ hY0 hY _
      _ ≤ (50*((ℓ : ℝ)+1))^k := pow_le_pow_right₀ (by linarith) (by omega)
      _ = 50^k*((ℓ : ℝ)+1)^k := mul_pow _ _ _
      _ ≤ 50^k*(A^k*(n : ℝ)^ε) := mul_le_mul_of_nonneg_left hLk (by positivity)
  have hD0 : 0 ≤ h2q3nicD x hp := by unfold h2q3nicD; positivity
  have hmain : (x.len : ℝ)*(((h2QSites x hp : ℝ)+1)^c*h2q3nicD x hp) ≤
      (2*50^k*A^k*8)*(h2Env pars : ℝ) := by
    calc (x.len : ℝ)*(((h2QSites x hp : ℝ)+1)^c*h2q3nicD x hp)
        ≤ (2*(n : ℝ)^(3-fullFoldWitnessBlockExponent))*((50^k*(A^k*(n : ℝ)^ε))*
          (8*(n : ℝ)^(((9 : ℝ)/100)*((1 : ℝ)/(5*10^11))))) := by
          gcongr
      _ = (2*50^k*A^k*8)*((n : ℝ)^(3-fullFoldWitnessBlockExponent)*((n : ℝ)^ε*
          (n : ℝ)^(((9 : ℝ)/100)*((1 : ℝ)/(5*10^11))))) := by ring
      _ ≤ (2*50^k*A^k*8)*(h2Env pars : ℝ) :=
          mul_le_mul_of_nonneg_left (hExp.trans hEnv) (by positivity)
  have h0 : (0 : ℝ) ≤ (h2Env pars : ℝ) := by positivity
  have hc1 : 2*50^k*A^k*8 ≤ (⌈2*50^k*A^k*8⌉₊ : ℝ) := Nat.le_ceil _
  have hKp : (0 : ℝ) ≤ 2*50^k*A^k*8 := by positivity
  refine hmain.trans ?_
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
# `h2q3ninc_cost`: the regular-set facts of an incid object, and the route count link
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nic_facts {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (hH : H2Q3NHyp C Q M ε) (o : H2Q3NObj C x hp)
    (hRec : o.Rec Q Nb M ε ps lim hn source plan b hb mem live)
    (hreg : h2Regular (max Q.N (max Nb M.N)) (foldedScratchOracleTask.pars x)) :
    o.F = Q.F ∧ o.G.Sized ∧ (∀ τ, UnitMatches C (o.G.fam τ) o.D.anchor) ∧
    @Fintype.card o.D.I o.D.fin ≤ h2QSites x hp ∧
    (∀ hreq : ∀ z, o.D.request z < o.D.tags,
      H2MInventory M (h2Q3Owner C o.G o.sel o.smp hreq o.entC)) := by
  have hregQ : h2Regular Q.N (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (le_max_left _ _) hreg
  have hregNb : h2Regular Nb (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (le_trans (le_max_left _ _) (le_max_right _ _)) hreg
  obtain ⟨-, -, -, hB, -, hPol, -, hSmp, -⟩ := hRec
  obtain ⟨-, hD, -, -⟩ := hB
  obtain ⟨-, hNat, -, -, hReg⟩ := hD
  obtain ⟨hF, hS, hNh, hUM, hPack⟩ := hReg hregQ
  refine ⟨hF, hS, hUM, ?_, fun hreq => ?_⟩
  · obtain ⟨ra, fra, dsc, geo, e, -⟩ := hNat
    have := @Fintype.card_congr _ _ o.D.fin _ e
    simp only [Fintype.card_fin] at this
    omega
  · exact h2q3nsc_inv_aux hH o.G hF hS hNh hUM hPack o.sel o.entC o.smp hPol hSmp hregNb hreq

theorem h2q3nic_link {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (o : H2Q3NObj C x hp)
    (hRec : o.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    ∃ hreq : ∀ z, o.D.request z < o.D.tags,
      ∀ z, h2Q3NRCnt o z ≤
        ((h2Q3Owner C o.G o.sel o.smp hreq o.entC).route z).card := by
  classical
  obtain ⟨hreq, hsmp⟩ := h2q3nmr_ho_facts C Q Nb M ε ps lim hn source plan b hb mem live o hRec
  refine ⟨hreq, fun z => ?_⟩
  set S := ownerSys C o.G o.sel o.smp hreq with hS
  have hex : ∀ e, h2Q3NRte o z e →
      ∃ g ∈ S.route z, h2q3nmrDesc C o.G o.sel o.smp hreq g = e := by
    intro e he
    obtain ⟨c, hv, p, ω, hed, hf⟩ := he
    have hω : ∀ f, ω f ∈ (o.smp (o.tau z) c f (p f)).toFinset :=
      fun f => List.mem_toFinset.2 (hf f).2.1
    refine ⟨h2q3nmrMk C o.G o.sel o.smp hreq (o.tau z) c hv
      (h2q3nmrU C o.G o.sel o.smp (o.tau z) c p ω hω) ⟨o.D.request z, hreq z⟩, ?_, ?_⟩
    · exact (h2q3nmr_route_mk C o.G o.sel o.smp hreq z _ _ _ _ _).2
        ⟨rfl, rfl, fun f => ⟨p f, ω f, hω f, rfl, (hf f).1, (hf f).2.2⟩⟩
    · rw [h2q3nmr_desc_mk]; exact hed.symm
  have hsub : {e | h2Q3NRte o z e} ⊆
      ((S.route z).image (h2q3nmrDesc C o.G o.sel o.smp hreq) : Set (List ℤ)) := by
    intro e he
    obtain ⟨g, hg, hge⟩ := hex e he
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨g, hg, hge⟩)
  calc h2Q3NRCnt o z = {e | h2Q3NRte o z e}.ncard := rfl
    _ ≤ ((S.route z).image (h2q3nmrDesc C o.G o.sel o.smp hreq) : Set (List ℤ)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ((S.route z).image (h2q3nmrDesc C o.G o.sel o.smp hreq)).card := Set.ncard_coe_finset _
    _ ≤ (S.route z).card := Finset.card_image_le
    _ = _ := (Finset.card_map _).symm

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2q3ninc_cost`: the per-request work is polylog times `Dm^δ`, plus the route count
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The constant of the per-request bound. -/
def h2q3nicB (C : MixCert) (e0 : ℕ) : ℝ :=
  11^e0*(12*((C.g.sizes.length : ℝ)+1)^3+
    4*(676*((2 : ℝ)^(3*(|(C.g.c : ℝ)|+2)))^2)*((C.g.sizes.length : ℝ)+1))+23

theorem h2q3nic_lam4 (lam a : ℕ) (h : lam ≤ 5^a+5^a*5^a) : lam+5^a+1 ≤ 4*25^a := by
  have e : 5^a*5^a = 25^a := by rw [← mul_pow]; norm_num
  have h1 : 5^a ≤ 25^a := Nat.pow_le_pow_left (by norm_num) _
  have h2 : 1 ≤ 25^a := Nat.one_le_pow _ _ (by norm_num)
  omega

/-- One code of one request. -/
theorem h2q3nic_code {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) (code : ℕ)
    (hSG : ∀ τ c f p, (o.smp τ c f p).length ≤
      5^((o.G.fam τ).U f).n+5^((o.G.fam τ).U f).n*5^((o.G.fam τ).U f).n)
    (Y a X : ℝ) (hY1 : 1 ≤ Y) (ha : 0 ≤ a) (hX : 0 ≤ X) (hSY : (h2QSites x hp : ℝ)+1 ≤ Y)
    (hLa : (o.L : ℝ)+2 ≤ a) (hFY : (o.F : ℝ) ≤ Y)
    (hunit : ∀ τ f, (25 : ℝ)^((o.G.fam τ).U f).n ≤ X) :
    ((∑ f, (h2Q3NLam o z code f+5^((o.G.fam (o.tau z)).U f).n+1)*(h2QSites x hp+1)*(o.L+2) : ℕ) : ℝ)
      ≤ Y*(4*X*Y*a) := by
  generalize hSd : h2QSites x hp = S at hSY ⊢
  push_cast
  have hterm : ∀ f : Fin o.F, (((h2Q3NLam o z code f : ℕ) : ℝ)+(5 : ℝ)^((o.G.fam (o.tau z)).U f).n+1)*
      ((S : ℝ)+1)*((o.L : ℝ)+2) ≤ 4*X*Y*a := by
    intro f
    have hl := h2q3nik_lam_le o hSG z code f
    have h4 := h2q3nic_lam4 _ _ hl
    have h4' : (((h2Q3NLam o z code f : ℕ) : ℝ)+(5 : ℝ)^((o.G.fam (o.tau z)).U f).n+1) ≤
        4*(25 : ℝ)^((o.G.fam (o.tau z)).U f).n := by exact_mod_cast h4
    have hb : (((h2Q3NLam o z code f : ℕ) : ℝ)+(5 : ℝ)^((o.G.fam (o.tau z)).U f).n+1) ≤ 4*X :=
      h4'.trans (by have := hunit (o.tau z) f; linarith)
    have hpos : (0 : ℝ) ≤ 4*X := by linarith
    have hs0 : (0 : ℝ) ≤ (S : ℝ)+1 := by positivity
    exact mul_le_mul (mul_le_mul hb hSY hs0 hpos) hLa (by positivity) (by positivity)
  calc _ ≤ ∑ _f : Fin o.F, 4*X*Y*a := Finset.sum_le_sum fun f _ => hterm f
    _ = (o.F : ℝ)*(4*X*Y*a) := by simp
    _ ≤ Y*(4*X*Y*a) := mul_le_mul_of_nonneg_right hFY (by positivity)

theorem h2q3nic_tail (F S nm : ℕ) (Y D : ℝ) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D) (hFY : (F : ℝ) ≤ Y)
    (hSY : (S : ℝ)+1 ≤ Y) (hnm : (nm : ℝ)+2 ≤ 11*Y) :
    (((F+1)*(S+1)*(nm+2)+1 : ℕ) : ℝ) ≤ 23*(Y^6*D) := by
  have h1 : ((F : ℝ)+1)*((S : ℝ)+1)*((nm : ℝ)+2) ≤ (Y+1)*Y*(11*Y) :=
    mul_le_mul (mul_le_mul (by linarith) hSY (by positivity) (by positivity)) hnm
      (by positivity) (by positivity)
  have h2 : (Y+1)*Y*(11*Y) ≤ 22*Y^3 := by nlinarith [mul_le_mul_of_nonneg_left hY1 (sq_nonneg Y)]
  have h3 : Y^3 ≤ Y^6*D := by
    calc Y^3 ≤ Y^6 := pow_le_pow_right₀ hY1 (by norm_num)
      _ = Y^6*1 := (mul_one _).symm
      _ ≤ Y^6*D := mul_le_mul_of_nonneg_left hD1 (by positivity)
  have h4 : (1 : ℝ) ≤ Y^6*D := by
    have : 1 ≤ Y^6 := one_le_pow₀ hY1
    nlinarith
  push_cast
  nlinarith

/-- The work of one request. -/
theorem h2q3nic_reqW {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) (e0 : ℕ)
    (hSG : ∀ τ c f p, (o.smp τ c f p).length ≤
      5^((o.G.fam τ).U f).n+5^((o.G.fam τ).U f).n*5^((o.G.fam τ).U f).n)
    (Y a Xc D : ℝ) (hY1 : 1 ≤ Y) (ha1 : 1 ≤ a) (hD1 : 1 ≤ D) (hXc : 0 ≤ Xc)
    (hSY : (h2QSites x hp : ℝ)+1 ≤ Y) (hLa : (o.L : ℝ)+2 ≤ a) (hFY : (o.F : ℝ) ≤ Y)
    (hunit : ∀ τ f, (25 : ℝ)^((o.G.fam τ).U f).n ≤ Xc*Y^4*D)
    (hNC : (o.NC : ℝ) ≤ (11*Y)^e0) (hctx : ((h2Q3NCtxW o : ℕ) : ℝ) ≤ 12*a^3*Y^4)
    (hnm : (o.nmax : ℝ)+2 ≤ 11*Y) :
    (h2Q3NIReqW o z : ℝ) ≤ (11^e0*(12*a^3+4*Xc*a)+23)*Y^(e0+6)*D +
      (h2Q3NRCnt o z : ℝ)*(3+2*o.F) := by
  have hY0 : 0 ≤ Y := by linarith
  have hX0 : 0 ≤ Xc*Y^4*D := by positivity
  have hcode : ∀ code, (((h2Q3NCtxW o+∑ f, (h2Q3NLam o z code f+
      5^((o.G.fam (o.tau z)).U f).n+1)*(h2QSites x hp+1)*(o.L+2) : ℕ)) : ℝ) ≤
      12*a^3*Y^4+Y*(4*(Xc*Y^4*D)*Y*a) := by
    intro code
    rw [Nat.cast_add]
    exact add_le_add hctx (h2q3nic_code o z code hSG Y a _ hY1 (by linarith) hX0 hSY hLa hFY hunit)
  have hP : 12*a^3*Y^4+Y*(4*(Xc*Y^4*D)*Y*a) ≤ (12*a^3+4*Xc*a)*(Y^6*D) := by
    have h1 : Y^4 ≤ Y^6*D := by
      calc Y^4 ≤ Y^6 := pow_le_pow_right₀ hY1 (by norm_num)
        _ = Y^6*1 := (mul_one _).symm
        _ ≤ Y^6*D := mul_le_mul_of_nonneg_left hD1 (by positivity)
    have e : Y*(4*(Xc*Y^4*D)*Y*a) = 4*Xc*a*(Y^6*D) := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 12*a^3)]
  have hSum : ((∑ code ∈ Finset.range o.NC, (h2Q3NCtxW o+∑ f, (h2Q3NLam o z code f+
      5^((o.G.fam (o.tau z)).U f).n+1)*(h2QSites x hp+1)*(o.L+2)) : ℕ) : ℝ) ≤
      (11*Y)^e0*((12*a^3+4*Xc*a)*(Y^6*D)) := by
    rw [Nat.cast_sum]
    calc _ ≤ ∑ _code ∈ Finset.range o.NC, (12*a^3+4*Xc*a)*(Y^6*D) :=
          Finset.sum_le_sum fun code _ => (hcode code).trans hP
      _ = (o.NC : ℝ)*((12*a^3+4*Xc*a)*(Y^6*D)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hNC (by positivity)
  have hT := h2q3nic_tail o.F (h2QSites x hp) o.nmax Y D hY1 hD1 hFY hSY hnm
  have hsplit : h2Q3NIReqW o z = (∑ code ∈ Finset.range o.NC, (h2Q3NCtxW o+∑ f, (h2Q3NLam o z code f+
      5^((o.G.fam (o.tau z)).U f).n+1)*(h2QSites x hp+1)*(o.L+2)))+
      h2Q3NRCnt o z*(3+2*o.F)+((o.F+1)*(h2QSites x hp+1)*(o.nmax+2)+1) := by
    unfold h2Q3NIReqW h2Q3NCtxW
    ring
  have e : (11*Y)^e0*((12*a^3+4*Xc*a)*(Y^6*D)) = 11^e0*(12*a^3+4*Xc*a)*Y^(e0+6)*D := by
    rw [mul_pow, pow_add]; ring
  have hY6 : Y^6 ≤ Y^(e0+6) := pow_le_pow_right₀ hY1 (by omega)
  have hz : 23*(Y^6*D) ≤ 23*(Y^(e0+6)*D) := by
    have := mul_le_mul_of_nonneg_right hY6 (by linarith : (0:ℝ) ≤ D)
    linarith
  have hB : (11^e0*(12*a^3+4*Xc*a)+23)*Y^(e0+6)*D =
      11^e0*(12*a^3+4*Xc*a)*Y^(e0+6)*D+23*(Y^(e0+6)*D) := by ring
  have hc3 : (((3+2*o.F : ℕ)) : ℝ) = 3+2*(o.F : ℝ) := by push_cast; ring
  rw [hsplit, Nat.cast_add, Nat.cast_add, Nat.cast_mul, hc3, hB]
  linarith

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Proof of `h2q3ninc_cost`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nic_cast1 (a S : ℕ) (h : a+2 ≤ 11*(S+1)) : (a : ℝ)+2 ≤ 11*((S : ℝ)+1) := by
  exact_mod_cast h

theorem h2q3nic_cast2 (a S e : ℕ) (h : a ≤ (11*(S+1))^e) : (a : ℝ) ≤ (11*((S : ℝ)+1))^e := by
  exact_mod_cast h

theorem h2q3nic_asm (A T S F Rn : ℕ) (Bq K24 W c3 P : ℝ) (hBq : 0 ≤ Bq) (hK : 0 ≤ K24)
    (hA : (A : ℝ) ≤ Bq*((Rn : ℝ)*W)+c3*P) (hT : (T : ℝ)*((S : ℝ)+F+1) ≤ 2*K24*W)
    (hR1 : 1 ≤ (Rn : ℝ)) (hW1 : 1 ≤ W) :
    ((A+T*(S+F+1)+Rn+1 : ℕ) : ℝ) ≤ (Bq+2*K24+2)*((Rn : ℝ)*W)+c3*P := by
  push_cast
  have h1 : (Rn : ℝ) ≤ (Rn : ℝ)*W := by nl_lite
  have h2 : W ≤ (Rn : ℝ)*W := by nl_lite
  have h3 : 2*K24*W ≤ 2*K24*((Rn : ℝ)*W) := mul_le_mul_of_nonneg_left h2 (by first | pos_lite | positivity)
  nl_lite

set_option maxHeartbeats 1600000 in
theorem h2q3ninc_cost_done : stub_pi% @h2q3ninc_cost.stmt := by
  intro C Q Nb M ε ps hH
  obtain ⟨Kabs, Nabs, habs⟩ := h2q3nic_absorb (Q.F*C.g.sizes.length+Q.F+7)
  obtain ⟨KB, hKB⟩ := h2q3ngkc_env M
  set e0 : ℕ := Q.F*C.g.sizes.length with he0
  set Bq : ℝ := h2q3nicB C e0 with hBq
  refine ⟨⌈(Bq+2*24^Q.F+2)*Kabs⌉₊+(3+2*Q.F)*KB,
    max 2 (max Nabs (max Q.N (max Nb M.N))), ?_⟩
  intro lim x _ hp hn source plan b hb mem live o hRec hreg
  have hregA : h2Regular Nabs (foldedScratchOracleTask.pars x) := h2Regular_mono (by omega) hreg
  have hreg' : h2Regular (max Q.N (max Nb M.N)) (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (by omega) hreg
  have hregM : h2Regular M.N (foldedScratchOracleTask.pars x) := h2Regular_mono (by omega) hreg
  have hreg0 : h2Regular 0 (foldedScratchOracleTask.pars x) := h2Regular_mono (Nat.zero_le _) hreg
  have hreg2 : h2Regular (max 0 2) (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (by omega) hreg
  have hR1 := h2q3nsc_reqs_pos x hp 0 hreg2
  obtain ⟨hFQ, hSz, hUM, hcard, hInv⟩ := h2q3nic_facts hH o hRec hreg'
  obtain ⟨hreq, hlink⟩ := h2q3nic_link o hRec
  have hat := h2q3nik_atoms o hRec
  dsimp only at hat
  obtain ⟨hF0, hFS, hT0, hL, hT1, hNC1, hnm1, hnS⟩ := hat
  obtain ⟨-, hε0, hε1, hFε⟩ := hH.2.2
  rw [← hFQ] at hFε
  have hSG : ∀ τ c f p, (o.smp τ c f p).length ≤
      5^((o.G.fam τ).U f).n+5^((o.G.fam τ).U f).n*5^((o.G.fam τ).U f).n := by
    obtain ⟨-, -, -, -, -, -, -, hSG, -⟩ := hRec
    exact fun τ c f p => hSG.2.1 τ c f p
  have hNCe : o.NC = (o.nmax+1)^(o.F*(o.L+1)) := hRec.2.2.2.2.2.2.2.2
  have hm2 := h2q3nsc_two_m_le x hp
  have hτ0 : Fin o.T := ⟨0, hT0⟩
  obtain ⟨-, -, -, -, hLn⟩ := h2q3nsm_base_facts o hRec
  have hnmax : o.nmax+2 ≤ 11*(h2QSites x hp+1) := by
    have h1 := hSz.2.2.2 hτ0
    have h2 := hSz.2.1 hτ0
    rw [h2] at h1
    have := (hLn hτ0).2
    omega
  -- real atoms
  set Y : ℝ := (h2QSites x hp : ℝ)+1 with hY
  set a : ℝ := (C.g.sizes.length : ℝ)+1 with ha
  set Xc : ℝ := 676*((2 : ℝ)^(3*(|(C.g.c : ℝ)|+2)))^2 with hXc
  set D : ℝ := h2q3nicD x hp with hD
  have hY1 : 1 ≤ Y := by
    have : (0 : ℝ) ≤ h2QSites x hp := Nat.cast_nonneg _
    linarith
  have ha1 : 1 ≤ a := by
    have : (0 : ℝ) ≤ C.g.sizes.length := Nat.cast_nonneg _
    linarith
  have hD1 : 1 ≤ D := Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by first | pos_lite | positivity)
  have hXc0 : 0 ≤ Xc := by positivity
  have hm1 : ((mid x hp : ℝ)+1) ≤ Y := by
    have : (mid x hp : ℝ) ≤ h2QSites x hp := by exact_mod_cast (by omega : mid x hp ≤ h2QSites x hp)
    linarith
  have hFY : (o.F : ℝ) ≤ Y := by
    have : (o.F : ℝ) ≤ h2QSites x hp := by exact_mod_cast hFS
    linarith
  have hunit : ∀ τ f, (25 : ℝ)^((o.G.fam τ).U f).n ≤ Xc*Y^4*D := fun τ f =>
    h2q3nsc_unit' o.G hSz hUM hε1 hFε Y hm1 hFY τ f
  have hLa : (o.L : ℝ)+2 ≤ a := by
    have : (o.L : ℝ)+1 ≤ C.g.sizes.length := by exact_mod_cast hL
    linarith
  have hctx := h2q3nsc_ctx_bound o C.g.sizes.length hFS hL hnmax
  have hnm : (o.nmax : ℝ)+2 ≤ 11*Y := by
    exact h2q3nic_cast1 _ _ hnmax
  have hNC : (o.NC : ℝ) ≤ (11*Y)^e0 := by
    have h1 : o.NC ≤ (11*(h2QSites x hp+1))^(o.F*(o.L+1)) := by
      rw [hNCe]; exact Nat.pow_le_pow_left (by omega) _
    have h2 : (11*(h2QSites x hp+1))^(o.F*(o.L+1)) ≤ (11*(h2QSites x hp+1))^e0 := by
      refine Nat.pow_le_pow_right (by omega) ?_
      rw [he0, ← hFQ]
      exact Nat.mul_le_mul_left _ hL
    exact h2q3nic_cast2 _ _ _ (h1.trans h2)
  have hreqW := fun z => h2q3nic_reqW o z e0 hSG Y a Xc D hY1 ha1 hD1 hXc0 (le_refl _) hLa hFY
    hunit hNC hctx hnm
  have hFQr : (o.F : ℝ) = Q.F := by exact_mod_cast hFQ
  have hBq' : Bq = 11^e0*(12*a^3+4*Xc*a)+23 := rfl
  have hsum' : ((∑ z, h2Q3NRCnt o z : ℕ) : ℝ) ≤ M.rowC*(x.n : ℝ)^(savedHighSparseIncidenceExponent
        (h2Phase (foldedScratchOracleTask.pars x)) M.rate) := by
    have hI := (hInv hreq hregM).2.2
    have : ∑ z, h2Q3NRCnt o z ≤ ∑ z, ((h2Q3Owner C o.G o.sel o.smp hreq o.entC).route z).card :=
      Finset.sum_le_sum fun z _ => hlink z
    exact (Nat.cast_le.mpr this).trans hI
  have hB := hKB x hreg0 (∑ z, h2Q3NRCnt o z) hsum'
  set E : ℝ := (h2Env (foldedScratchOracleTask.pars x) : ℝ) with hE
  have hE0 : 0 ≤ E := Nat.cast_nonneg _
  have hP : ((∑ z, h2Q3NRCnt o z : ℕ) : ℝ) ≤ KB*(E+1) := by
    have hlog : (1 : ℝ) ≤ (Nat.log 2 x.n : ℕ)+1 := by
      have : (0 : ℝ) ≤ (Nat.log 2 x.n : ℕ) := Nat.cast_nonneg _
      linarith
    have h0 : (0 : ℝ) ≤ ((∑ z, h2Q3NRCnt o z : ℕ) : ℝ) := Nat.cast_nonneg _
    have hB' : ((∑ z, h2Q3NRCnt o z : ℕ) : ℝ)*(((Nat.log 2 x.n : ℕ) : ℝ)+1) ≤ KB*(E+1) := by
      exact_mod_cast hB
    calc ((∑ z, h2Q3NRCnt o z : ℕ) : ℝ) = ((∑ z, h2Q3NRCnt o z : ℕ) : ℝ)*1 := (mul_one _).symm
      _ ≤ ((∑ z, h2Q3NRCnt o z : ℕ) : ℝ)*(((Nat.log 2 x.n : ℕ) : ℝ)+1) := mul_le_mul_of_nonneg_left hlog h0
      _ ≤ _ := hB'
  -- the request count
  have hR : h2QReqs x hp = x.len*(h2QSites x hp+1) := by
    unfold h2QReqs h2QSites runs
    congr 1
    omega
  have hRr : ((h2QReqs x hp : ℕ) : ℝ) = (x.len : ℝ)*Y := by
    rw [hR, Nat.cast_mul, Nat.cast_succ, hY]
  have hR1r : (1 : ℝ) ≤ (h2QReqs x hp : ℕ) := by exact_mod_cast hR1
  have hsumR : ((∑ z, h2Q3NIReqW o z : ℕ) : ℝ) ≤
      ((h2QReqs x hp : ℕ) : ℝ)*(Bq*Y^(e0+6)*D)+(3+2*Q.F)*((∑ z, h2Q3NRCnt o z : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    have hPs : (∑ z, (h2Q3NRCnt o z : ℝ)) = ((∑ z, h2Q3NRCnt o z : ℕ) : ℝ) :=
      (Nat.cast_sum _ _).symm
    calc (∑ z, (h2Q3NIReqW o z : ℝ)) ≤ ∑ z : Fin (h2QReqs x hp),
          (Bq*Y^(e0+6)*D+(h2Q3NRCnt o z : ℝ)*(3+2*Q.F)) :=
          Finset.sum_le_sum fun z _ => by
            have := hreqW z; rw [hFQr] at this; rw [hBq']; exact this
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul (f := fun z => (h2Q3NRCnt o z : ℝ)), hPs]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  -- the other terms
  have hTb := h2Q3_T_le o.G hSz hcard
  have hT24 : (o.T : ℝ) ≤ (24*Y)^Q.F := by
    rw [hFQ] at hTb
    exact hTb.trans (pow_le_pow_left₀ (by first | pos_lite | positivity) (by linarith) _)
  set G : ℕ := e0+Q.F+6 with hG
  set W : ℝ := Y^G*D with hW
  have hW1 : 1 ≤ W := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hY1) hD1
  have hY6 : Y^(e0+6) ≤ Y^G := pow_le_pow_right₀ hY1 (by omega)
  have hTS : (o.T : ℝ)*((h2QSites x hp : ℝ)+o.F+1) ≤ 2*24^Q.F*W := by
    have h1 : (h2QSites x hp : ℝ)+o.F+1 ≤ 2*Y := by
      have : (o.F : ℝ) ≤ h2QSites x hp := by exact_mod_cast hFS
      rw [hY]; linarith
    have h2 : (o.T : ℝ)*((h2QSites x hp : ℝ)+o.F+1) ≤ (24*Y)^Q.F*(2*Y) :=
      mul_le_mul hT24 h1 (by first | pos_lite | positivity) (by first | pos_lite | positivity)
    have h3 : (24*Y)^Q.F*(2*Y) = 2*24^Q.F*Y^(Q.F+1) := by rw [mul_pow]; ring
    have h4 : Y^(Q.F+1) ≤ Y^G := pow_le_pow_right₀ hY1 (by omega)
    have h5 : Y^(Q.F+1) ≤ W := by
      calc Y^(Q.F+1) ≤ Y^G := h4
        _ = Y^G*1 := (mul_one _).symm
        _ ≤ Y^G*D := mul_le_mul_of_nonneg_left hD1 (by first | pos_lite | positivity)
    rw [h3] at h2
    linarith [mul_le_mul_of_nonneg_left h5 (by positivity : (0:ℝ) ≤ 2*24^Q.F)]
  have habs' := habs x hp hregA
  have hZc : ((h2QReqs x hp : ℕ) : ℝ)*W ≤ Kabs*(E+1) := by
    have e : ((h2QReqs x hp : ℕ) : ℝ)*W = (x.len : ℝ)*(Y^(Q.F*C.g.sizes.length+Q.F+7)*D) := by
      rw [hRr, hW, hG, he0]; ring
    rw [e]
    exact habs'
  have hBq0 : 0 ≤ Bq := by rw [hBq']; positivity
  have hB1 : ((h2QReqs x hp : ℕ) : ℝ)*(Bq*Y^(e0+6)*D) ≤ Bq*(((h2QReqs x hp : ℕ) : ℝ)*W) := by
    have : Y^(e0+6)*D ≤ W := mul_le_mul_of_nonneg_right hY6 (by linarith)
    linarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ ((h2QReqs x hp : ℕ) : ℝ)*Bq)]
  have hmain := h2q3nic_asm (∑ z, h2Q3NIReqW o z) o.T (h2QSites x hp) o.F (h2QReqs x hp) Bq
    (24^Q.F) W (3+2*Q.F) ((∑ z, h2Q3NRCnt o z : ℕ) : ℝ) hBq0 (by first | pos_lite | positivity)
    (hsumR.trans (by linarith [hB1])) hTS hR1r hW1
  have hK : (Bq+2*24^Q.F+2)*Kabs ≤ (⌈(Bq+2*24^Q.F+2)*Kabs⌉₊ : ℝ) := Nat.le_ceil _
  have hBn0 : 0 ≤ Bq+2*24^Q.F+2 := by positivity
  refine (Nat.cast_le (α := ℝ)).mp ?_
  refine hmain.trans ?_
  have h1 : (Bq+2*24^Q.F+2)*(((h2QReqs x hp : ℕ) : ℝ)*W) ≤ (Bq+2*24^Q.F+2)*(Kabs*(E+1)) :=
    mul_le_mul_of_nonneg_left hZc hBn0
  have h2 : (3+2*(Q.F : ℝ))*((∑ z, h2Q3NRCnt o z : ℕ) : ℝ) ≤ (3+2*(Q.F : ℝ))*(KB*(E+1)) :=
    mul_le_mul_of_nonneg_left hP (by first | pos_lite | positivity)
  have h3 : (Bq+2*24^Q.F+2)*Kabs*(E+1) ≤ (⌈(Bq+2*24^Q.F+2)*Kabs⌉₊ : ℝ)*(E+1) :=
    mul_le_mul_of_nonneg_right hK (by linarith)
  have hcast : (((⌈(Bq+2*24^Q.F+2)*Kabs⌉₊+(3+2*Q.F)*KB)*
      (h2Env (foldedScratchOracleTask.pars x)+1) : ℕ) : ℝ) =
      ((⌈(Bq+2*24^Q.F+2)*Kabs⌉₊ : ℝ)+(3+2*(Q.F : ℝ))*KB)*(E+1) := by
    rw [hE]; push_cast; ring
  rw [hcast]
  linarith [h1, h2, h3]

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Owners keys kit caps: numeric bounds of the work and the cells
-/

namespace APSPResearch
namespace Frontier

noncomputable section

theorem h2q3nkk_T_num (n S F T W : ℕ) (hW : 128 ≤ W) (hS : S+1 ≤ W) (hF : F ≤ S)
    (hT : T ≤ n+S+1) : T*(S+F+1)+1 ≤ (n+2)*W^3 := by
  have hT' : T ≤ (n+2)*W := by nlinarith
  have : S+F+1 ≤ 2*W := by omega
  calc T*(S+F+1)+1 ≤ ((n+2)*W)*(2*W)+1 := by
        have := Nat.mul_le_mul hT' this; omega
    _ ≤ (n+2)*W^3 := by
        obtain ⟨a, ha⟩ : ∃ a, a = (n+2)*W*W := ⟨_, rfl⟩
        have ha1 : 1 ≤ a := by
          rw [ha]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        have e1 : ((n+2)*W)*(2*W)+1 = 2*a+1 := by rw [ha]; ring
        have e2 : (n+2)*W^3 = a*W := by rw [ha]; ring
        rw [e1, e2]
        have : a*128 ≤ a*W := Nat.mul_le_mul_left _ hW
        omega

theorem h2q3nkk_work_num {ng : ℕ} (kc : Fin ng → ℕ)
    (n P S F T L ℓ W Ctx : ℕ)
    (hW : 128 ≤ W) (hS : S+1 ≤ W) (hl : ℓ+2 ≤ W) (h2 : 2^S ≤ W) (hF : F ≤ S) (hL : L+1 ≤ ℓ)
    (hT : T ≤ n+S+1) (hng : ng ≤ P) (hkc : ∀ s, kc s ≤ 2^(2*S)) (hCtx : Ctx ≤ 2*((n+2)*W^8)) :
    ∑ s, (Ctx+(kc s+1)*(2*F+1)*(S+1)*(L+2)) + T*(S+F+1)+1 ≤ (n+2)*(P+1)*W^10 := by
  have hW1 : 1 ≤ W := by omega
  have hk2 : ∀ s, kc s ≤ W^2 := fun s => (hkc s).trans (by
    rw [pow_mul']; exact Nat.pow_le_pow_left h2 _)
  have hterm : ∀ s, Ctx+(kc s+1)*(2*F+1)*(S+1)*(L+2) ≤ (n+2)*W^9 := by
    intro s
    have e1 : kc s+1 ≤ 2*W^2 := by
      have : 1 ≤ W^2 := Nat.one_le_pow _ _ hW1
      have := hk2 s; omega
    have e2 : 2*F+1 ≤ 2*W := by omega
    have e3 : S+1 ≤ W := hS
    have e4 : L+2 ≤ W := by omega
    have e5 : (kc s+1)*(2*F+1)*(S+1)*(L+2) ≤ (2*W^2)*(2*W)*W*W :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul e1 e2) e3) e4
    have e6 : (2*W^2)*(2*W)*W*W = 4*W^5 := by ring
    have e7 : 4*W^5 ≤ (n+2)*W^8 := by
      have h4 : 4 ≤ W^3 := by
        calc 4 ≤ 128 := by norm_num
          _ ≤ W := hW
          _ ≤ W^3 := by
            calc W = W^1 := (pow_one _).symm
              _ ≤ W^3 := Nat.pow_le_pow_right hW1 (by norm_num)
      have : W^8 = W^3*W^5 := by ring
      calc 4*W^5 ≤ W^3*W^5 := Nat.mul_le_mul_right _ h4
        _ = W^8 := this.symm
        _ ≤ (n+2)*W^8 := Nat.le_mul_of_pos_left _ (by omega)
    have e8 : 3*((n+2)*W^8) ≤ (n+2)*W^9 := by
      have : (n+2)*W^9 = W*((n+2)*W^8) := by ring
      rw [this]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hsum : ∑ s, (Ctx+(kc s+1)*(2*F+1)*(S+1)*(L+2)) ≤ P*((n+2)*W^9) :=
    calc ∑ s, (Ctx+(kc s+1)*(2*F+1)*(S+1)*(L+2)) ≤ ∑ _s : Fin ng, (n+2)*W^9 :=
          Finset.sum_le_sum fun s _ => hterm s
      _ = ng*((n+2)*W^9) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hng
  have hT3 := h2q3nkk_T_num n S F T W hW hS hF hT
  have e9 : (n+2)*W^3 ≤ (n+2)*W^9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by norm_num))
  have e10 : (n+2)*(P+1)*W^9 ≤ (n+2)*(P+1)*W^10 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by norm_num))
  calc _ ≤ P*((n+2)*W^9) + (n+2)*W^9 := by omega
    _ = (n+2)*(P+1)*W^9 := by ring
    _ ≤ _ := e10

theorem h2q3nkk_cells_num {ng : ℕ} (kc : Fin ng → ℕ)
    (n P S F T L ℓ W : ℕ)
    (hW : 128 ≤ W) (hS : S+1 ≤ W) (hl : ℓ+2 ≤ W) (h2 : 2^S ≤ W) (hF : F ≤ S) (hL : L+1 ≤ ℓ)
    (hT : T ≤ n+S+1) (hng : ng ≤ P) (hkc : ∀ s, kc s ≤ 2^(2*S)) :
    (10+T*F)+5*ng+(F*(L+1)+(11+3*(L+1))+(S+L+8)+F*(2*2^S+4)+16)+
      ∑ s, ((2+2*F)+kc s*(2*F))+16 ≤ (n+2)*(P+1)*W^10 := by
  set X := (n+2)*(P+1) with hX
  have hW1 : 1 ≤ W := by omega
  have hk2 : ∀ s, kc s ≤ W^2 := fun s => (hkc s).trans (by
    rw [pow_mul']; exact Nat.pow_le_pow_left h2 _)
  have hn : n+2 ≤ X := by
    rw [hX]; calc n+2 = (n+2)*1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hPP : P+1 ≤ X := by
    rw [hX]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hX1 : 1 ≤ X := by omega
  have hsum : ∑ s, ((2+2*F)+kc s*(2*F)) ≤ P*(3*W^3) := by
    have : ∀ s, (2+2*F)+kc s*(2*F) ≤ 3*W^3 := fun s => by
      have a1 : 2+2*F ≤ 2*W := by omega
      have a2 : kc s*(2*F) ≤ W^2*(2*W) := Nat.mul_le_mul (hk2 s) (by omega)
      have a3 : 2*W ≤ W^3 := by
        have : W^3 = W*(W*W) := by ring
        rw [this]; nlinarith
      have a4 : W^2*(2*W) ≤ 2*W^3 := by
        have : W^2*(2*W) = 2*W^3 := by ring
        omega
      omega
    calc ∑ s, ((2+2*F)+kc s*(2*F)) ≤ ∑ _s : Fin ng, (3*W^3) :=
          Finset.sum_le_sum fun s _ => this s
      _ = ng*(3*W^3) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hng
  have hTF : T*F ≤ X*W^2 := by
    have : T ≤ X*W := by
      calc T ≤ n+S+1 := hT
        _ ≤ (n+2)*W := by nlinarith
        _ ≤ X*W := Nat.mul_le_mul_right _ hn
    calc T*F ≤ (X*W)*W := Nat.mul_le_mul this (by omega)
      _ = X*W^2 := by ring
  have hws : F*(L+1)+(11+3*(L+1))+(S+L+8)+F*(2*2^S+4)+16 ≤ 100*W^2 := by
    have b1 : F*(L+1) ≤ W*W := Nat.mul_le_mul (by omega) (by omega)
    have b2 : F*(2*2^S+4) ≤ W*(3*W) := Nat.mul_le_mul (by omega) (by omega)
    have b3 : 1 ≤ W*W := Nat.mul_pos (by omega) (by omega)
    have b4 : W ≤ W*W := Nat.le_mul_of_pos_left _ (by omega)
    have : 100*W^2 = 100*(W*W) := by ring
    rw [this]
    nlinarith
  have e1 : X*W^2 ≤ X*W^10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by norm_num))
  have e2 : P*(3*W^3) ≤ X*W^4 := by
    have h2W : 3*W^3 ≤ W^4 := by
      have : W^4 = W*W^3 := by ring
      rw [this]; exact Nat.mul_le_mul_right _ (by omega)
    calc P*(3*W^3) ≤ P*W^4 := Nat.mul_le_mul_left _ h2W
      _ ≤ X*W^4 := Nat.mul_le_mul (by omega) le_rfl
  have e3 : X*W^4 ≤ X*W^10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by norm_num))
  have e4 : 100*W^2 ≤ 100*(X*W^2) := by
    calc 100*W^2 = 100*(1*W^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hX1)
  have e5 : 5*ng ≤ 5*P := by omega
  have e6 : 10+5*P+16 ≤ 31*X := by omega
  have e7 : 31*X ≤ 31*(X*W^2) := by
    calc 31*X = 31*(X*1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hW1))
  have e8 : 131*(X*W^2)+ X*W^4 + X*W^2 ≤ X*W^10 := by
    have h2' : X*W^2 ≤ X*W^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by norm_num))
    have h4 : 134 ≤ W^2 := by
      calc 134 ≤ 128*128 := by norm_num
        _ ≤ W*W := Nat.mul_le_mul hW hW
        _ = W^2 := by ring
    have : X*W^10 = (X*W^8)*W^2 := by ring
    have h5 : X*W^4 ≤ X*W^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by norm_num))
    have h6 : 134*(X*W^8) ≤ X*W^10 := by
      rw [this, mul_comm 134]; exact Nat.mul_le_mul_left _ h4
    have h7 : X*W^2 ≤ X*W^8 := h2'.trans h5
    omega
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
# Proof of `h2q3nkey_caps`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3nkey_caps_done : stub_pi% @h2q3nkey_caps.stmt := by
  intro C Q Nb M ε ps
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = C.g.sizes.length := ⟨_, rfl⟩
  obtain ⟨OW, hOW⟩ : ∃ OW, OW = h2Q3SOwnW C := ⟨_, rfl⟩
  refine ⟨200+OW+(ℓ+56)*(ℓ+40), 700+12*ℓ, ?_⟩
  intro lim x _ hp hn source plan b hb mem live kk hRec
  have hat := h2q3nkk_atoms kk hRec
  dsimp only at hat
  rw [← hℓ] at hat
  obtain ⟨hF0, hFS, hT0, hL, hT1, hnm, hnS, hng, hP, hkc⟩ := hat
  obtain ⟨W, hWd⟩ : ∃ W, W = h2Q3SW ℓ (h2QSites x hp) := ⟨_, rfl⟩
  rw [← hWd] at hnm
  have hWe : W = 128*(ℓ+2)*2^(h2QSites x hp) := hWd
  have hW1 : 128 ≤ W := by rw [hWd]; exact h2Q3SW_ge _ _
  have hS1 : h2QSites x hp+1 ≤ W := by
    have h1 : h2QSites x hp < 2^(h2QSites x hp) := Nat.lt_two_pow_self
    have h2 : 2^(h2QSites x hp) ≤ 128*(ℓ+2)*2^(h2QSites x hp) :=
      Nat.le_mul_of_pos_left _ (by omega : 0 < 128*(ℓ+2))
    rw [hWe]; omega
  have hl : ℓ+2 ≤ W := by
    have h1 : 1 ≤ 2^(h2QSites x hp) := Nat.one_le_two_pow
    rw [hWe]
    calc ℓ+2 ≤ 128*(ℓ+2) := by omega
      _ = 128*(ℓ+2)*1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  have h2 : 2^(h2QSites x hp) ≤ W := by
    rw [hWe]; exact Nat.le_mul_of_pos_left _ (by omega : 0 < 128*(ℓ+2))
  have hctx : h2Q3NCtxW kk.o ≤ (x.n+2)*W^8 := by
    unfold h2Q3NCtxW
    exact h2q3nsm_ctx_le hW1 hS1 hl hFS hL hnm
  have hwork : h2Q3NKeyWork kk ≤ (x.n+2)*((∑ z, (kk.rl z).length)+1)*W^10 := by
    unfold h2Q3NKeyWork
    have hU : h2Q3NKUnitW kk.o ≤ (x.n+2)*W^8 := by
      unfold h2Q3NKUnitW
      refine Finset.sup_le fun τ _ => ?_
      have hn : ∀ f, ((kk.o.G.fam τ).U f).n ≤ h2QSites x hp := fun f => hnS τ f
      have hf : ∀ f : Fin kk.o.F, (2^((kk.o.G.fam τ).U f).n+1)*(((kk.o.G.fam τ).U f).n+1)*(kk.o.L+2)
          ≤ W^4 := fun f => by
        have a1 : 2^((kk.o.G.fam τ).U f).n ≤ W :=
          (Nat.pow_le_pow_right (by norm_num) (hn f)).trans h2
        have a2 : ((kk.o.G.fam τ).U f).n+1 ≤ W := by have := hn f; omega
        have a3 : kk.o.L+2 ≤ W := by omega
        calc _ ≤ (2*W)*W*W := Nat.mul_le_mul (Nat.mul_le_mul (by omega) a2) a3
          _ ≤ W^4 := by
            have : 2 ≤ W := by omega
            calc (2*W)*W*W = 2*W^3 := by ring
              _ ≤ W*W^3 := Nat.mul_le_mul_right _ this
              _ = W^4 := by ring
      calc ∑ f : Fin kk.o.F, (2^((kk.o.G.fam τ).U f).n+1)*(((kk.o.G.fam τ).U f).n+1)*(kk.o.L+2)
          ≤ ∑ _f : Fin kk.o.F, W^4 := Finset.sum_le_sum fun f _ => hf f
        _ = kk.o.F*W^4 := by simp
        _ ≤ W*W^4 := Nat.mul_le_mul_right _ (by omega)
        _ = W^5 := by ring
        _ ≤ W^8 := Nat.pow_le_pow_right (by omega) (by norm_num)
        _ ≤ (x.n+2)*W^8 := Nat.le_mul_of_pos_left _ (by omega)
    have hctx2 : h2Q3NKRecW kk.o ≤ 2*((x.n+2)*W^8) := by
      have : h2Q3NKRecW kk.o = h2Q3NCtxW kk.o+h2Q3NKUnitW kk.o := rfl
      omega
    exact h2q3nkk_work_num (fun s => h2Q3NKCnt kk.o (kk.gd s)) x.n _ (h2QSites x hp) kk.o.F
      kk.o.T kk.o.L ℓ W _ hW1 hS1 hl h2 hFS hL hT1 hng hkc hctx2
  have hcells : h2Q3NKeyCells kk ≤ (x.n+2)*((∑ z, (kk.rl z).length)+1)*W^10 := by
    unfold h2Q3NKeyCells h2Q3NKWs h2Q3SCtxW
    exact h2q3nkk_cells_num (fun s => h2Q3NKCnt kk.o (kk.gd s)) x.n _ (h2QSites x hp) kk.o.F
      kk.o.T kk.o.L ℓ W hW1 hS1 hl h2 hFS hL hT1 hng hkc
  have hQ := h2q3nsm_Q_pos (foldedScratchOracleTask.pars x)
  have pbn := h2q3nsm_pb_n x
  have pbP := h2q3nsm_pb_P x (∑ z, (kk.rl z).length) hP
  have pbW : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod (ℓ+56) 12 W := by
    rw [hWd]; exact h2q3nsm_pb_W x hp ℓ
  have pbZ := h2q3nsmPB_mul (h2q3nsmPB_mul pbn pbP) (h2q3nsmPB_pow 10 pbW)
  have hb40 : (ℓ+56)*40 ≤ (ℓ+56)*(ℓ+40) := Nat.mul_le_mul_left _ (by omega)
  have hs1 : 1+65+(ℓ+56)*10 ≤ 200+OW+(ℓ+56)*(ℓ+40) := by omega
  have hk1 : 1+32+12*10 ≤ 700+12*ℓ := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ hs1 hk1 (h2q3nsmPB_le hwork pbZ))
  · exact h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ hs1 hk1 (h2q3nsmPB_le hcells pbZ))
  · intro hT
    have hL1 : kk.o.L+1 ≤ ℓ := hL
    let U₀ : UnitSpec := ⟨h2QSites x hp, 0, kk.o.L, fun _ => 0, rfl, fun _ _ _ => le_rfl, le_rfl,
      Nat.zero_le _⟩
    have hw : h2Q3SUnitWord (h2QSites x hp) kk.o.L ≤ W^(ℓ+23) := by
      rw [hWd]; exact h2Q3SW_word U₀ ℓ (h2QSites x hp) le_rfl hL1
    have hOW1 : h2Q3SOwnW C ≤ 2^OW := by
      rw [← hOW]; exact (Nat.lt_two_pow_self).le
    have pbO : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod OW 0
        (h2Q3SOwnW C) := by
      unfold h2q3nsmPB; simpa using hOW1
    have := h2q3nsmPB_mul pbO (h2q3nsmPB_pow (ℓ+23) pbW)
    refine h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ ?_ ?_
      (h2q3nsmPB_le (Nat.mul_le_mul_left _ hw) this))
    · have hb23 : (ℓ+56)*(ℓ+23) ≤ (ℓ+56)*(ℓ+40) := Nat.mul_le_mul_left _ (by omega)
      omega
    · omega
  · have e : (x.n+2)*(h2QSites x hp+1) = x.n*h2QSites x hp+x.n+2*h2QSites x hp+2 := by ring
    have e0 := Nat.zero_le (x.n*h2QSites x hp)
    have h7 : x.n+h2QSites x hp+2 ≤ (x.n+2)*(h2QSites x hp+1) := by omega
    have h8 : x.n+h2QSites x hp+2 ≤ (x.n+2)*W := h7.trans (Nat.mul_le_mul_left _ hS1)
    have h6 : (x.n+h2QSites x hp+2)^2 ≤ ((x.n+2)*W)^2 := Nat.pow_le_pow_left h8 2
    have := h2q3nsmPB_pow 2 (h2q3nsmPB_mul pbn pbW)
    refine h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ ?_ ?_ (h2q3nsmPB_le h6 this))
    · omega
    · omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Owners keys kit cost: regular-set facts and the coefficient bound
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nkk_facts {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (hH : H2Q3NHyp C Q M ε) (k : H2Q3NGObj C x hp)
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live)
    (hreg : h2Regular (max Q.N (max Nb M.N)) (foldedScratchOracleTask.pars x)) :
    k.o.F = Q.F ∧ k.o.G.Sized ∧ (∀ τ f, Q.Nh ≤ ((k.o.G.fam τ).U f).h) ∧
    (∀ τ, UnitMatches C (k.o.G.fam τ) k.o.D.anchor) ∧ 0 < k.o.D.cols ∧
    @Fintype.card k.o.D.I k.o.D.fin ≤ h2QSites x hp ∧
    (∀ hreq : ∀ z, k.o.D.request z < k.o.D.tags,
      H2MInventory M (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC)) := by
  have hregQ : h2Regular Q.N (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (le_max_left _ _) hreg
  have hregNb : h2Regular Nb (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (le_trans (le_max_left _ _) (le_max_right _ _)) hreg
  obtain ⟨ho, -⟩ := hRec
  obtain ⟨-, -, -, hB, -, hPol, -, hSmp, -⟩ := ho
  obtain ⟨-, hD, -, -⟩ := hB
  obtain ⟨-, hNat, -, -, hReg⟩ := hD
  obtain ⟨hF, hS, hNh, hUM, hPack⟩ := hReg hregQ
  refine ⟨hF, hS, hNh, hUM, ?_, ?_, fun hreq => ?_⟩
  · obtain ⟨hcolsU, -⟩ := hPack
    have hpos : (0 : ℝ) < ((2 : ℝ)^(2*mid x hp : ℕ))^Q.U := by positivity
    have : (0 : ℝ) < k.o.D.cols := by linarith
    exact_mod_cast this
  · obtain ⟨ra, fra, dsc, geo, e, -⟩ := hNat
    have := @Fintype.card_congr _ _ k.o.D.fin _ e
    simp only [Fintype.card_fin] at this
    omega
  · exact h2q3nsc_inv_aux hH k.o.G hF hS hNh hUM hPack k.o.sel k.o.entC k.o.smp hPol hSmp hregNb hreq


set_option maxHeartbeats 1600000 in
theorem h2q3nkk_coef {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (hH : H2Q3NHyp C Q M ε) (k : H2Q3NGObj C x hp)
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live)
    (hreg : h2Regular (max Q.N (max Nb M.N)) (foldedScratchOracleTask.pars x)) :
    ((h2Q3NCtxW k.o+h2Q3NScanW k.o+1 : ℕ) : ℝ) ≤
      h2q3nscB1 C*((h2QSites x hp : ℝ)+1)^6*
        ((2 : ℝ)^(2*mid x hp : ℕ))^((1 : ℝ)/(5*10^11)) := by
  obtain ⟨hFQ, hSz, hNh, hUM, hcols, hcard, hInv⟩ := h2q3nkk_facts hH k hRec hreg
  have hat := h2q3nkk_atoms k hRec
  dsimp only at hat
  obtain ⟨hF0, hFS, hT0, hL, hT1, hnm, hnS, hng, hP, hkc⟩ := hat
  obtain ⟨-, hε0, hε1, hFε⟩ := hH.2.2
  rw [← hFQ] at hFε
  have hm2 := h2q3nsc_two_m_le x hp
  have hY1 : (1 : ℝ) ≤ (h2QSites x hp : ℝ)+1 := by
    have : (0 : ℝ) ≤ (h2QSites x hp : ℝ) := Nat.cast_nonneg _
    linarith
  have ha1 : (1 : ℝ) ≤ (C.g.sizes.length : ℝ)+1 := by
    have : (0 : ℝ) ≤ (C.g.sizes.length : ℝ) := Nat.cast_nonneg _
    linarith
  have hDm1 : (1 : ℝ) ≤ ((2 : ℝ)^(2*mid x hp : ℕ))^((1 : ℝ)/(5*10^11)) :=
    Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)
  have hτ0 : Fin k.o.T := ⟨0, hT0⟩
  obtain ⟨-, -, -, -, hLn⟩ := h2q3nsm_base_facts k.o hRec.1
  have hnmax : k.o.nmax+2 ≤ 11*(h2QSites x hp+1) := by
    have h1 := hSz.2.2.2 hτ0
    have h2 := hSz.2.1 hτ0
    rw [h2] at h1
    have := (hLn hτ0).2
    omega
  have hctx := h2q3nsc_ctx_bound k.o C.g.sizes.length hFS hL hnmax
  have hm1 : ((mid x hp : ℝ)+1) ≤ (h2QSites x hp : ℝ)+1 := by
    have : (mid x hp : ℝ) ≤ h2QSites x hp := by exact_mod_cast (by omega : mid x hp ≤ h2QSites x hp)
    linarith
  have hFY : (k.o.F : ℝ) ≤ (h2QSites x hp : ℝ)+1 := by
    have : (k.o.F : ℝ) ≤ h2QSites x hp := by exact_mod_cast hFS
    linarith
  have hunit : ∀ τ f, (25 : ℝ)^((k.o.G.fam τ).U f).n ≤
      (676*((2 : ℝ)^(3*(|(C.g.c : ℝ)|+2)))^2)*((h2QSites x hp : ℝ)+1)^4*
        ((2 : ℝ)^(2*mid x hp : ℕ))^((1 : ℝ)/(5*10^11)) := fun τ f => by
    have := h2q3nsc_unit' k.o.G hSz hUM hε1 hFε _ hm1 hFY τ f
    exact this
  have hXc0 : (0 : ℝ) ≤ 676*((2 : ℝ)^(3*(|(C.g.c : ℝ)|+2)))^2 := by positivity
  have hscan := h2q3nsc_scan_bound k.o hT0
    ((676*((2 : ℝ)^(3*(|(C.g.c : ℝ)|+2)))^2)*((h2QSites x hp : ℝ)+1)^4*
        ((2 : ℝ)^(2*mid x hp : ℕ))^((1 : ℝ)/(5*10^11)))
    ((h2QSites x hp : ℝ)+1) ((C.g.sizes.length : ℝ)+1) (by linarith) (by linarith)
    (mul_nonneg (mul_nonneg hXc0 (pow_nonneg (by linarith) _)) (by linarith)) hunit
    (fun τ f => by
      have : (((k.o.G.fam τ).U f).n : ℝ) ≤ h2QSites x hp := by exact_mod_cast hnS τ f
      linarith)
    (by have : (k.o.L : ℝ)+1 ≤ C.g.sizes.length := by exact_mod_cast hL
        linarith) hFY
  have := h2q3nsc_assemble _ _ _ _ _ _ hY1 ha1 hXc0 hDm1 hctx hscan
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
  unfold h2q3nscB1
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
# Proof of `h2q3nkey_cost`
-/

set_option linter.style.haveILetI false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The record sum, abstract. -/
theorem h2q3nkk_body {ng G : ℕ} (kc : Fin ng → ℕ) (Rg Kg : Fin G → ℕ) (gs : Fin ng → Fin G)
    (hinj : Function.Injective gs) (hk : ∀ s, kc s = Kg (gs s)) (hr : ∀ s, 1 ≤ Rg (gs s))
    (hpos : ∀ s, 1 ≤ kc s) (Ctx A Z : ℕ) (hZ : Ctx+2*A ≤ Z) :
    ∑ s, (Ctx+(kc s+1)*A) ≤ Z*∑ g, Rg g*Kg g := by
  have h1 : ∀ s, Ctx+(kc s+1)*A ≤ (Rg (gs s)*Kg (gs s))*Z := by
    intro s
    have hk1 := hpos s
    have h2 : Ctx+(kc s+1)*A ≤ kc s*(Ctx+2*A) := by nlinarith
    have h3 : kc s ≤ Rg (gs s)*Kg (gs s) := by
      rw [← hk s]; exact Nat.le_mul_of_pos_left _ (hr s)
    calc Ctx+(kc s+1)*A ≤ kc s*(Ctx+2*A) := h2
      _ ≤ kc s*Z := Nat.mul_le_mul_left _ hZ
      _ ≤ (Rg (gs s)*Kg (gs s))*Z := Nat.mul_le_mul_right _ h3
  calc ∑ s, (Ctx+(kc s+1)*A) ≤ ∑ s, (Rg (gs s)*Kg (gs s))*Z :=
        Finset.sum_le_sum fun s _ => h1 s
    _ = Z*∑ s, Rg (gs s)*Kg (gs s) := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ Z*∑ g, Rg g*Kg g := by
        refine Nat.mul_le_mul_left _ ?_
        rw [← Finset.sum_image (f := fun g => Rg g*Kg g) (fun a _ b _ h => hinj h)]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem h2q3nkk_A_le (F S L nmax : ℕ) :
    (2*F+1)*(S+1)*(L+2) ≤ 2*((F+1)*((F+1)*(L+2)*(nmax+2)+(S+L+2)^3)) := by
  have h1 : (S+1)*(L+2) ≤ (S+L+2)^3 := by
    have a : S+1 ≤ S+L+2 := by omega
    have b : L+2 ≤ S+L+2 := by omega
    calc (S+1)*(L+2) ≤ (S+L+2)*(S+L+2) := Nat.mul_le_mul a b
      _ = (S+L+2)^2 := by ring
      _ ≤ (S+L+2)^3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (2*F+1)*((S+1)*(L+2)) ≤ 2*((F+1)*(S+L+2)^3) := by
    calc (2*F+1)*((S+1)*(L+2)) ≤ (2*(F+1))*(S+L+2)^3 := Nat.mul_le_mul (by omega) h1
      _ = _ := by ring
  have h3 : (F+1)*(S+L+2)^3 ≤ (F+1)*((F+1)*(L+2)*(nmax+2)+(S+L+2)^3) :=
    Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  calc (2*F+1)*(S+1)*(L+2) = (2*F+1)*((S+1)*(L+2)) := by ring
    _ ≤ _ := h2.trans (Nat.mul_le_mul_left _ h3)

theorem h2q3nkk_unit_le {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) : h2Q3NKUnitW o ≤ h2Q3NScanW o := by
  unfold h2Q3NKUnitW h2Q3NScanW
  refine Finset.sup_le fun τ _ => (Finset.le_sup (f := fun τ : Fin o.T => ∑ f, (5^((o.G.fam τ).U f).n+
    5^((o.G.fam τ).U f).n*5^((o.G.fam τ).U f).n+1)*(((o.G.fam τ).U f).n+1)*(o.L+2)) (Finset.mem_univ τ)).trans' ?_
  refine Finset.sum_le_sum fun f _ => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
  have h1 : 2^((o.G.fam τ).U f).n ≤ 5^((o.G.fam τ).U f).n := Nat.pow_le_pow_left (by norm_num) _
  have h2 : 1 ≤ 5^((o.G.fam τ).U f).n := Nat.one_le_pow _ _ (by norm_num)
  nlinarith

theorem h2q3nkey_cost_done : stub_pi% @h2q3nkey_cost.stmt := by
  intro C Q Nb M ε ps hH
  obtain ⟨Kabs, Nabs, habs⟩ := h2q3nsc_absorb (Q.F+3)
  obtain ⟨Krk, hrk⟩ := h2Q3_rowKeyArea_done M 6
  refine ⟨⌈5*h2q3nscB1 C*Krk+(23+2*24^Q.F)*Kabs⌉₊,
    max 2 (max Nabs (max Q.N (max Nb M.N))), ?_⟩
  intro lim x _ hp hn source plan b hb mem live k hRec hreg
  have hregA : h2Regular Nabs (foldedScratchOracleTask.pars x) := h2Regular_mono (by omega) hreg
  have hreg' : h2Regular (max Q.N (max Nb M.N)) (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (by omega) hreg
  have hregM : h2Regular M.N (foldedScratchOracleTask.pars x) := h2Regular_mono (by omega) hreg
  have hreg2 : h2Regular (max 0 2) (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (by omega) hreg
  have hR1 := h2q3nsc_reqs_pos x hp 0 hreg2
  obtain ⟨hFQ, hSz, hNh, hUM, hcols, hcard, hInv⟩ := h2q3nkk_facts hH k hRec hreg'
  obtain ⟨hreq, gs, hinj, hkeys, hrows⟩ := h2q3nkk_link k hRec
  have hInv' := hInv hreq
  have hat := h2q3nkk_atoms k hRec
  dsimp only at hat
  obtain ⟨hF0, hFS, hT0, hL, hT1, hnm, hnS, hng, hP, hkc⟩ := hat
  have hpos : ∀ s, 1 ≤ h2Q3NKCnt k.o (k.gd s) := fun s => by
    rw [hkeys s]; exact h2Q3Owner_keys_pos C k.o.G k.o.sel k.o.smp hreq k.o.entC (gs s)
  have hm2 := h2q3nsc_two_m_le x hp
  have hτ0 : Fin k.o.T := ⟨0, hT0⟩
  obtain ⟨-, -, -, -, hLn⟩ := h2q3nsm_base_facts k.o hRec.1
  have hnmax : k.o.nmax+2 ≤ 11*(h2QSites x hp+1) := by
    have h1 := hSz.2.2.2 hτ0
    have h2 := hSz.2.1 hτ0
    rw [h2] at h1
    have := (hLn hτ0).2
    omega
  have hTr := h2Q3_T_le k.o.G hSz hcard
  have hother := h2q3nsc_other (h2QReqs x hp) (h2QSites x hp) k.o.F k.o.T k.o.nmax (mid x hp)
    hR1 hFS (by omega) hnmax hTr
  have hbody := h2q3nkk_body (fun s => h2Q3NKCnt k.o (k.gd s))
    (fun g => (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).rows g)
    (fun g => (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).keys g) gs hinj hkeys hrows hpos
    (h2Q3NCtxW k.o+h2Q3NKUnitW k.o) ((2*k.o.F+1)*(h2QSites x hp+1)*(k.o.L+2))
    (5*(h2Q3NCtxW k.o+h2Q3NScanW k.o+1)) (by
      have := h2q3nkk_A_le k.o.F (h2QSites x hp) k.o.L k.o.nmax
      have hu := h2q3nkk_unit_le k.o
      unfold h2Q3NCtxW; unfold h2Q3NCtxW at *
      omega)
  have hcoef := h2q3nkk_coef hH k hRec hreg'
  have hrk' := hrk x hp k.o.D (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC) hregM hInv' hcols
  have habs' := habs x hp hregA
  have hb2 : (∑ s, (h2Q3NKRecW k.o+(h2Q3NKCnt k.o (k.gd s)+1)*(2*k.o.F+1)*(h2QSites x hp+1)*
      (k.o.L+2))) ≤ 5*(h2Q3NCtxW k.o+h2Q3NScanW k.o+1)*∑ g,
      (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).rows g*
      (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).keys g :=
    le_trans (Finset.sum_le_sum fun s _ => le_of_eq (by unfold h2Q3NKRecW h2Q3NCtxW; ring)) hbody
  clear hbody
  unfold h2Q3NKeyWork
  generalize hZ : 5*(h2Q3NCtxW k.o+h2Q3NScanW k.o+1) = Z at hb2
  generalize hAn : ∑ g, (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).rows g*
    (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).keys g = An at hb2
  generalize hBd : ∑ s, (h2Q3NKRecW k.o+(h2Q3NKCnt k.o (k.gd s)+1)*(2*k.o.F+1)*
    (h2QSites x hp+1)*(k.o.L+2)) = Bd at hb2 ⊢
  have hnat : Bd+k.o.T*(h2QSites x hp+k.o.F+1)+1 ≤
      ((h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1)*(k.o.F+1)*(h2QSites x hp+1)*(k.o.nmax+2)+
        k.o.T*(h2QSites x hp+k.o.F+1)+1)+Z*An := by omega
  refine (Nat.cast_le (α := ℝ)).mp ?_
  have hc1 := (Nat.cast_le (α := ℝ)).mpr hnat
  refine hc1.trans ?_
  rw [Nat.cast_add]
  have hEnv0 : (0 : ℝ) ≤ (h2Env (foldedScratchOracleTask.pars x) : ℝ) := Nat.cast_nonneg _
  have hother' := hother.trans (le_of_eq (by rw [hFQ]))
  have hAr : ((An : ℕ) : ℝ) = ∑ g, ((h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).rows g : ℝ)*
      (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).keys g := by
    rw [← hAn]; push_cast; rfl
  have hA0 : (0 : ℝ) ≤ (An : ℕ) := Nat.cast_nonneg _
  have hcoef5 : ((Z : ℕ) : ℝ) ≤ (5*h2q3nscB1 C)*((h2QSites x hp : ℝ)+1)^6*
      ((2 : ℝ)^(2*mid x hp : ℕ))^((1 : ℝ)/(5*10^11)) := by
    rw [← hZ]; push_cast
    have := mul_le_mul_of_nonneg_left hcoef (by norm_num : (0 : ℝ) ≤ 5)
    push_cast at this
    linarith
  have hZA := h2q3nsc_zA (Z : ℕ) (An : ℕ) (5*h2q3nscB1 C) ((h2QSites x hp : ℝ)+1)
    (((2 : ℝ)^(2*mid x hp : ℕ))^((1 : ℝ)/(5*10^11)))
    ((Krk : ℝ)*((h2Env (foldedScratchOracleTask.pars x) : ℝ)+1))
    (mul_nonneg (by norm_num) (h2q3nscB1_nonneg C)) hA0 hcoef5
    (by rw [hAr]; exact hrk')
  have hK : 5*h2q3nscB1 C*Krk+(23+2*24^Q.F)*Kabs ≤
      (⌈5*h2q3nscB1 C*Krk+(23+2*24^Q.F)*Kabs⌉₊ : ℝ) := Nat.le_ceil _
  have hfin := h2q3nsc_fin _ _ (5*h2q3nscB1 C) (23+2*24^Q.F) Krk Kabs _ _ hEnv0
    (hother'.trans (mul_le_mul_of_nonneg_left habs' (add_nonneg (by norm_num)
      (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))))) hZA hK
  refine le_trans (le_of_eq (by rw [Nat.cast_add, Nat.cast_mul])) (hfin.trans (le_of_eq ?_))
  push_cast
  rfl

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library `prod` (h2q3nlp_): the program and counter arithmetic

Registers: `0 F, 1 tab, 2 hdr, 3 hl, 4 iw, 5 out`; `6 z` (some unit empty), `7 R` (rows),
`8 u, 9 cnt` (unit scan), `10 W = hl+F*iw`, `11 k, 12 s, 13 jc` (header copy),
`15 jf, 16 f, 17 ptr, 18 cnt, 19 inner, 20 w, 21 col, 22 a, 23 b, 24 kk` (columns).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

/-- The count of unit `u` into register 9. -/
def h2q3nlpLdCnt : Stmt := .set 9 (M (v 1 +' (v 8 *' k 2) +' k 1))

def h2q3nlpZero : Stmt :=
  Stmt.for 8 (v 0) (h2q3nlpLdCnt ;; .ite (v 9 =' k 0) (.set 6 (k 1)) .skip)

def h2q3nlpMul : Stmt := Stmt.for 8 (v 0) (h2q3nlpLdCnt ;; .set 7 (v 7 *' v 9))

def h2q3nlpHdr : Stmt :=
  Stmt.for 11 (v 7) (.set 12 (v 5 +' (v 11 *' v 10)) ;; h2q3sCopy 2 12 3 13)

/-- The counter update after storing one cell. -/
def h2q3nlpCtr : Stmt :=
  .set 23 (v 23 +' k 1) ;;
    .ite (v 23 =' v 19) (.set 23 (k 0) ;; .set 22 (v 22 +' k 1) ;;
      .ite (v 22 =' v 18) (.set 22 (k 0)) .skip) .skip

def h2q3nlpKk : Stmt :=
  Stmt.for 24 (v 7) (.store (v 5 +' (v 24 *' v 10) +' v 21) (M (v 17 +' (v 22 *' v 4) +' v 20)) ;;
    h2q3nlpCtr)

def h2q3nlpW : Stmt :=
  Stmt.for 20 (v 4) (.set 21 (v 3 +' (v 16 *' v 4) +' v 20) ;; .set 22 (k 0) ;; .set 23 (k 0) ;;
    h2q3nlpKk)

def h2q3nlpF : Stmt :=
  Stmt.for 15 (v 0) (.set 16 (v 0 -' (v 15 +' k 1)) ;; .set 17 (M (v 1 +' (v 16 *' k 2))) ;;
    .set 18 (M (v 1 +' (v 16 *' k 2) +' k 1)) ;; h2q3nlpW ;; .set 19 (v 19 *' v 18))

def h2q3nlpBody : Stmt :=
  .set 6 (k 0) ;; h2q3nlpZero ;; .set 7 (k 1 -' v 6) ;; h2q3nlpMul ;;
    .ite (v 6 =' k 0) (.set 10 (v 3 +' (v 0 *' v 4)) ;; h2q3nlpHdr ;; .set 19 (k 1) ;; h2q3nlpF)
      .skip ;;
    .set 0 (v 7)

theorem h2q3nlp_cnt_succ (j n : ℕ) (hn : 0 < n) :
    ((j % n + 1 = n → (j+1) % n = 0 ∧ (j+1) / n = j / n + 1) ∧
     (j % n + 1 ≠ n → (j+1) % n = j % n + 1 ∧ (j+1) / n = j / n)) := by
  have hm : j % n < n := Nat.mod_lt _ hn
  have hd := Nat.div_add_mod j n
  constructor
  · intro h
    have e : j + 1 = n * (j / n + 1) := by rw [Nat.mul_add]; omega
    rw [e, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hn]
    exact ⟨rfl, rfl⟩
  · intro h
    have e : j + 1 = (j % n + 1) + n * (j / n) := by omega
    have hlt : j % n + 1 < n := by omega
    rw [e, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hn, Nat.mod_eq_of_lt hlt,
      Nat.div_eq_of_lt hlt]
    exact ⟨rfl, by simp⟩

theorem h2q3nlp_mod_succ (x n : ℕ) (hn : 0 < n) :
    (x % n + 1 = n → (x+1) % n = 0) ∧ (x % n + 1 ≠ n → (x+1) % n = x % n + 1) := by
  have := h2q3nlp_cnt_succ x n hn
  exact ⟨fun h => (this.1 h).1, fun h => (this.2 h).1⟩

theorem h2q3nlp_addr_inj {k k' c c' W : ℕ} (h : k*W+c = k'*W+c') (hc : c < W) (hc' : c' < W) :
    k = k' ∧ c = c' := by
  have h1 : (k*W+c) / W = k := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc]; rfl
  have h2 : (k'*W+c') / W = k' := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc']; rfl
  have hk : k = k' := by rw [← h1, ← h2, h]
  subst hk
  exact ⟨rfl, by omega⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library `prod` (h2q3nlp_): the innermost loop (one column, all rows)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section KK

variable {lim : Limits} {P : Program} {d : ℕ}

def h2q3nlpKkI (R W out ptr cnt inner col : ℕ) (Vw : ℕ → ℤ) (σ0 : State) (r0 : Set ℤ) (j : ℕ)
    (σ : State) (r : Set ℤ) : Prop :=
  (∀ x, x ≠ 22 → x ≠ 23 → x ≠ 24 → σ.loc x = σ0.loc x) ∧
  σ.loc 22 = ((j / inner % cnt : ℕ) : ℤ) ∧ σ.loc 23 = ((j % inner : ℕ) : ℤ) ∧ r0 ⊆ r ∧
  (∀ k < j, σ.mem (out+k*W+col) = Vw (k/inner % cnt) ∧ ((out+k*W+col : ℕ) : ℤ) ∈ r) ∧
  (∀ y, (∀ k < j, y ≠ out+k*W+col) → σ.mem y = σ0.mem y)

theorem h2q3nlp_kkI_upd {R W out ptr cnt inner col : ℕ} {Vw : ℕ → ℤ} {σ0 : State} {r0 : Set ℤ}
    {j : ℕ} {σ : State} {r : Set ℤ} (h24 : σ.loc 24 = j)
    (h : (∀ x, x ≠ 22 → x ≠ 23 → x ≠ 24 → σ.loc x = σ0.loc x) ∧
      σ.loc 22 = (((j+1) / inner % cnt : ℕ) : ℤ) ∧ σ.loc 23 = (((j+1) % inner : ℕ) : ℤ) ∧ r0 ⊆ r ∧
      (∀ k < j+1, σ.mem (out+k*W+col) = Vw (k/inner % cnt) ∧ ((out+k*W+col : ℕ) : ℤ) ∈ r) ∧
      (∀ y, (∀ k < j+1, y ≠ out+k*W+col) → σ.mem y = σ0.mem y)) :
    σ.loc 24 = j ∧ h2q3nlpKkI R W out ptr cnt inner col Vw σ0 r0 (j+1)
      { σ with loc := Function.update σ.loc 24 ((j : ℤ)+1) } r := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h24, ?_, ?_, ?_, h4, h5, h6⟩
  · intro x hx1 hx2 hx3
    simp only [Function.update_apply, if_neg hx3]; exact h1 x hx1 hx2 hx3
  · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact h2
  · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact h3


set_option maxHeartbeats 1000000 in
theorem h2q3nlp_kk_round (hS : Std lim) {R W out ptr cnt inner iw col w : ℕ} {Vw : ℕ → ℤ}
    {σ0 : State} {r0 : Set ℤ}
    (l4 : σ0.loc 4 = iw) (l5 : σ0.loc 5 = out) (l7 : σ0.loc 7 = R) (l10 : σ0.loc 10 = W)
    (l17 : σ0.loc 17 = ptr) (l18 : σ0.loc 18 = cnt) (l19 : σ0.loc 19 = inner)
    (l20 : σ0.loc 20 = w) (l21 : σ0.loc 21 = col)
    (hinner : 0 < inner) (hcnt : 0 < cnt) (hcw : col < W) (hiR : inner ≤ R) (hcR : cnt ≤ R)
    (hRw : (R : ℤ) ≤ lim.word) (hsp : out + R*W ≤ lim.space)
    (hsrc : ∀ a < cnt, ptr + a*iw + w < out ∧ ((ptr+a*iw+w : ℕ) : ℤ) ∈ r0 ∧
      σ0.mem (ptr+a*iw+w) = Vw a)
    {j : ℕ} {σ : State} {r : Set ℤ} (hj : j < R) (hl : σ.loc 24 = j)
    (hI : h2q3nlpKkI R W out ptr cnt inner col Vw σ0 r0 j σ r) :
    IEnds lim P d (.store (v 5 +' (v 24 *' v 10) +' v 21) (M (v 17 +' (v 22 *' v 4) +' v 20)) ;;
      h2q3nlpCtr) σ r 50 fun σ' r' => σ'.loc 24 = j ∧
        h2q3nlpKkI R W out ptr cnt inner col Vw σ0 r0 (j+1)
          { σ' with loc := Function.update σ'.loc 24 ((j : ℤ)+1) } r' := by
  obtain ⟨hloc, h22, h23, hr, hA, hB⟩ := hI
  have hw100 := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have m4 : σ.loc 4 = iw := by rw [hloc 4 (by omega) (by omega) (by omega)]; exact l4
  have m5 : σ.loc 5 = out := by rw [hloc 5 (by omega) (by omega) (by omega)]; exact l5
  have m10 : σ.loc 10 = W := by rw [hloc 10 (by omega) (by omega) (by omega)]; exact l10
  have m17 : σ.loc 17 = ptr := by rw [hloc 17 (by omega) (by omega) (by omega)]; exact l17
  have m18 : σ.loc 18 = cnt := by rw [hloc 18 (by omega) (by omega) (by omega)]; exact l18
  have m19 : σ.loc 19 = inner := by rw [hloc 19 (by omega) (by omega) (by omega)]; exact l19
  have m20 : σ.loc 20 = w := by rw [hloc 20 (by omega) (by omega) (by omega)]; exact l20
  have m21 : σ.loc 21 = col := by rw [hloc 21 (by omega) (by omega) (by omega)]; exact l21
  set a := j / inner % cnt with ha
  have halt : a < cnt := Nat.mod_lt _ hcnt
  obtain ⟨hs1, hs2, hs3⟩ := hsrc a halt
  have hjW : j*W + W ≤ R*W := by nlinarith
  have hadr : out + j*W + col < lim.space := by nlinarith
  have hmsrc : σ.mem (ptr+a*iw+w) = Vw a := by
    rw [hB _ (fun k hk => by have : k*W ≤ j*W := Nat.mul_le_mul_right _ (by omega); omega)]
    exact hs3
  have pa : IPR lim σ r (v 5 +' (v 24 *' v 10) +' v 21) ((out+j*W+col : ℕ) : ℤ) :=
    IPR.addN (IPR.addN (IPR.var m5) (IPR.mulN (IPR.var hl) (IPR.var m10)
      (cS _ (by nlinarith))) (cS _ (by omega))) (IPR.var m21) (cS _ (by omega))
  have pe : IPR lim σ r (M (v 17 +' (v 22 *' v 4) +' v 20)) (Vw a) :=
    IPR.load (IPR.addN (IPR.addN (IPR.var m17) (IPR.mulN (IPR.var h22) (IPR.var m4)
      (cS _ (by omega))) (cS _ (by omega))) (IPR.var m20) (cS _ (by omega))) (by omega) hmsrc
      (hr hs2)
  refine IEnds.storeI pa pe hadr (by simp [Expr.cost]) fun σ1 sl sv sm => ?_
  have cR : ∀ x : ℕ, x ≤ R → (x : ℤ) ≤ lim.word := fun x hx => le_trans (by exact_mod_cast hx) hRw
  have hA1 : ∀ k < j+1, σ1.mem (out+k*W+col) = Vw (k/inner % cnt) ∧
      ((out+k*W+col : ℕ) : ℤ) ∈ insert ((out+j*W+col : ℕ) : ℤ) r := by
    intro k hk
    by_cases hkj : k = j
    · subst hkj; exact ⟨sv, Set.mem_insert _ _⟩
    · have hne : out+k*W+col ≠ out+j*W+col := fun h =>
        hkj (h2q3nlp_addr_inj (by omega) hcw hcw).1
      obtain ⟨h1, h2⟩ := hA k (by omega)
      exact ⟨by rw [sm _ hne]; exact h1, Set.mem_insert_of_mem _ h2⟩
  have hB1 : ∀ y, (∀ k < j+1, y ≠ out+k*W+col) → σ1.mem y = σ0.mem y := by
    intro y hy
    rw [sm y (hy j (by omega))]; exact hB y (fun k hk => hy k (by omega))
  have hr1 : r0 ⊆ insert ((out+j*W+col : ℕ) : ℤ) r := hr.trans (Set.subset_insert _ _)
  have g22 : σ1.loc 22 = ((a : ℕ) : ℤ) := by rw [sl]; exact h22
  have g23 : σ1.loc 23 = ((j % inner : ℕ) : ℤ) := by rw [sl]; exact h23
  have g19 : σ1.loc 19 = inner := by rw [sl]; exact m19
  have g18 : σ1.loc 18 = cnt := by rw [sl]; exact m18
  have g24 : σ1.loc 24 = j := by rw [sl]; exact hl
  have gl : ∀ x, x ≠ 22 → x ≠ 23 → x ≠ 24 → σ1.loc x = σ0.loc x := fun x h1 h2 h3 => by
    rw [sl]; exact hloc x h1 h2 h3
  have hb1 : j % inner < inner := Nat.mod_lt _ hinner
  have hcs := h2q3nlp_cnt_succ j inner hinner
  have hms := h2q3nlp_mod_succ (j/inner) cnt hcnt
  unfold h2q3nlpCtr
  refine IEnds.setI (IPR.addN (IPR.var g23) (IPR.const (n := 1) (by omega)) (cR _ (by omega)))
    (by simp [Expr.cost]) fun σ2 e23 f2 m2 => ?_
  have k19 : σ2.loc 19 = inner := by rw [f2 19 (by omega)]; exact g19
  have k18 : σ2.loc 18 = cnt := by rw [f2 18 (by omega)]; exact g18
  have k22 : σ2.loc 22 = ((a : ℕ) : ℤ) := by rw [f2 22 (by omega)]; exact g22
  have k24 : σ2.loc 24 = j := by rw [f2 24 (by omega)]; exact g24
  have kl : ∀ x, x ≠ 22 → x ≠ 23 → x ≠ 24 → σ2.loc x = σ0.loc x := fun x h1 h2 h3 => by
    rw [f2 x h2]; exact gl x h1 h2 h3
  refine IEnds.iteL (ICR.eq (IPR.var e23) (IPR.var k19)) (fun ht => ?_) (fun ht => ?_)
    (by simp [Expr.cost, Cond.cost])
  · have ht' : j % inner + 1 = inner := by exact_mod_cast ht
    refine IEnds.setI (IPR.const (n := 0) (by omega)) (by simp [Expr.cost]) fun σ3 e23 f3 m3 => ?_
    have k22 : σ3.loc 22 = ((a : ℕ) : ℤ) := by rw [f3 22 (by omega)]; exact k22
    have k18 : σ3.loc 18 = cnt := by rw [f3 18 (by omega)]; exact k18
    have k24 : σ3.loc 24 = j := by rw [f3 24 (by omega)]; exact k24
    have kl : ∀ x, x ≠ 22 → x ≠ 23 → x ≠ 24 → σ3.loc x = σ0.loc x := fun x h1 h2 h3 => by
      rw [f3 x h2]; exact kl x h1 h2 h3
    refine IEnds.setI (IPR.addN (IPR.var k22) (IPR.const (n := 1) (by omega)) (cR _ (by omega)))
      (by simp [Expr.cost]) fun σ4 e22 f4 m4' => ?_
    have k18 : σ4.loc 18 = cnt := by rw [f4 18 (by omega)]; exact k18
    have k23 : σ4.loc 23 = ((0 : ℕ) : ℤ) := by rw [f4 23 (by omega)]; exact e23
    have k24 : σ4.loc 24 = j := by rw [f4 24 (by omega)]; exact k24
    have kl : ∀ x, x ≠ 22 → x ≠ 23 → x ≠ 24 → σ4.loc x = σ0.loc x := fun x h1 h2 h3 => by
      rw [f4 x h1]; exact kl x h1 h2 h3
    have hmem : σ4.mem = σ1.mem := by rw [m4', m3, m2]
    refine IEnds.iteL (ICR.eq (IPR.var e22) (IPR.var k18)) (fun ht2 => ?_) (fun ht2 => ?_)
      (by simp [Expr.cost, Cond.cost])
    · have ht2' : a + 1 = cnt := by exact_mod_cast ht2
      refine IEnds.setLP (IPR.const (n := 0) (by omega)) (by simp [Expr.cost]) fun σ5 e22 f5 m5' => ?_
      have hmem : σ5.mem = σ1.mem := by rw [m5', m4', m3, m2]
      refine h2q3nlp_kkI_upd (by rw [f5 24 (by omega)]; exact k24) ⟨?_, ?_, ?_, hr1, ?_, ?_⟩
      · intro x h1 h2 h3; rw [f5 x h1]; exact kl x h1 h2 h3
      · rw [e22, (hcs.1 ht').2, hms.1 ht2']
      · rw [f5 23 (by omega), k23, (hcs.1 ht').1]
      · intro k hk; rw [hmem]; exact hA1 k hk
      · intro y hy; rw [hmem]; exact hB1 y hy
    · have ht2' : a + 1 ≠ cnt := fun h => ht2 (by exact_mod_cast h)
      refine IEnds.skip (h2q3nlp_kkI_upd k24 ⟨kl, ?_, ?_, hr1, ?_, ?_⟩)
      · rw [e22, (hcs.1 ht').2, hms.2 ht2']
      · rw [k23, (hcs.1 ht').1]
      · intro k hk; rw [hmem]; exact hA1 k hk
      · intro y hy; rw [hmem]; exact hB1 y hy
  · have ht' : j % inner + 1 ≠ inner := fun h => ht (by exact_mod_cast h)
    have hmem : σ2.mem = σ1.mem := m2
    refine IEnds.skip (h2q3nlp_kkI_upd k24 ⟨kl, ?_, ?_, hr1, ?_, ?_⟩)
    · rw [k22, (hcs.2 ht').2]
    · rw [e23, (hcs.2 ht').1]
    · intro k hk; rw [hmem]; exact hA1 k hk
    · intro y hy; rw [hmem]; exact hB1 y hy

theorem h2q3nlp_kk (hS : Std lim) {R W out ptr cnt inner iw col w : ℕ} {Vw : ℕ → ℤ}
    {σ : State} {r : Set ℤ}
    (l4 : σ.loc 4 = iw) (l5 : σ.loc 5 = out) (l7 : σ.loc 7 = R) (l10 : σ.loc 10 = W)
    (l17 : σ.loc 17 = ptr) (l18 : σ.loc 18 = cnt) (l19 : σ.loc 19 = inner)
    (l20 : σ.loc 20 = w) (l21 : σ.loc 21 = col) (l22 : σ.loc 22 = 0) (l23 : σ.loc 23 = 0)
    (hinner : 0 < inner) (hcnt : 0 < cnt) (hcw : col < W) (hiR : inner ≤ R) (hcR : cnt ≤ R)
    (hRw : (R : ℤ) ≤ lim.word) (hsp : out + R*W ≤ lim.space)
    (hsrc : ∀ a < cnt, ptr + a*iw + w < out ∧ ((ptr+a*iw+w : ℕ) : ℤ) ∈ r ∧
      σ.mem (ptr+a*iw+w) = Vw a) :
    IEnds lim P d h2q3nlpKk σ r (60*R+20) fun σ' r' =>
      (∀ x, x ≠ 22 → x ≠ 23 → x ≠ 24 → σ'.loc x = σ.loc x) ∧ r ⊆ r' ∧
      (∀ k < R, σ'.mem (out+k*W+col) = Vw (k/inner % cnt) ∧ ((out+k*W+col : ℕ) : ℤ) ∈ r') ∧
      (∀ y, (∀ k < R, y ≠ out+k*W+col) → σ'.mem y = σ.mem y) := by
  unfold h2q3nlpKk
  refine IEnds.for (fun j σ1 r1 => h2q3nlpKkI R W out ptr cnt inner col Vw σ r j σ1 r1) R 50
    ?_ ?_ ?_ ?_ hRw (by simp [Expr.cost]; omega)
  · refine ⟨fun x h1 h2 h3 => ?_, ?_, ?_, subset_rfl, fun k hk => by omega, fun y _ => rfl⟩
    · simp only [Function.update_apply, if_neg h3]
    · simp only [Function.update_apply]; rw [if_neg (by omega), l22]; simp
    · simp only [Function.update_apply]; rw [if_neg (by omega), l23]; simp
  · intro j σ1 r1 hj hl hI
    exact h2q3nlp_kk_round hS l4 l5 l7 l10 l17 l18 l19 l20 l21 hinner hcnt hcw hiR hcR hRw hsp
      hsrc hj hl hI
  · intro σ1 r1 hl hI
    obtain ⟨h1, -, -, h4, h5, h6⟩ := hI
    exact ⟨h1, h4, h5, h6⟩
  · intro j σ1 r1 hj hl hI
    have : σ1.loc 7 = R := by rw [hI.1 7 (by omega) (by omega) (by omega)]; exact l7
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩

end KK

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library `prod` (h2q3nlp_): the column loop (all columns of one unit)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section WW

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The invariant of the column loop after `j` columns of unit `f`. -/
def h2q3nlpWI (R W out cnt inner iw hl f : ℕ) (Vm : ℕ → ℕ → ℤ) (σ0 : State) (r0 : Set ℤ)
    (j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  (∀ x, x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 → x ≠ 24 → σ.loc x = σ0.loc x) ∧ r0 ⊆ r ∧
  (∀ k < R, ∀ w < j, σ.mem (out+k*W+(hl+f*iw+w)) = Vm (k/inner % cnt) w ∧
    ((out+k*W+(hl+f*iw+w) : ℕ) : ℤ) ∈ r) ∧
  (∀ y, (∀ k < R, ∀ w < j, y ≠ out+k*W+(hl+f*iw+w)) → σ.mem y = σ0.mem y)

set_option maxHeartbeats 1000000 in
theorem h2q3nlp_w_round (hS : Std lim) {R W out ptr cnt inner iw hl f F : ℕ} {Vm : ℕ → ℕ → ℤ}
    {σ0 : State} {r0 : Set ℤ}
    (l3 : σ0.loc 3 = hl) (l4 : σ0.loc 4 = iw) (l5 : σ0.loc 5 = out) (l7 : σ0.loc 7 = R)
    (l10 : σ0.loc 10 = W) (l16 : σ0.loc 16 = f) (l17 : σ0.loc 17 = ptr) (l18 : σ0.loc 18 = cnt)
    (l19 : σ0.loc 19 = inner) (hf : f < F) (hW : W = hl + F*iw)
    (hinner : 0 < inner) (hcnt : 0 < cnt) (hiR : inner ≤ R) (hcR : cnt ≤ R)
    (hRw : (R : ℤ) ≤ lim.word) (hsp : out + R*W ≤ lim.space)
    (hsrc : ∀ a < cnt, ∀ w < iw, ptr + a*iw + w < out ∧ ((ptr+a*iw+w : ℕ) : ℤ) ∈ r0 ∧
      σ0.mem (ptr+a*iw+w) = Vm a w)
    {j : ℕ} {σ : State} {r : Set ℤ} (hj : j < iw) (hl20 : σ.loc 20 = j)
    (hI : h2q3nlpWI R W out cnt inner iw hl f Vm σ0 r0 j σ r) :
    IEnds lim P d (.set 21 (v 3 +' (v 16 *' v 4) +' v 20) ;; .set 22 (k 0) ;; .set 23 (k 0) ;;
      h2q3nlpKk) σ r (60*R+80) fun σ' r' => σ'.loc 20 = j ∧
        h2q3nlpWI R W out cnt inner iw hl f Vm σ0 r0 (j+1)
          { σ' with loc := Function.update σ'.loc 20 ((j : ℤ)+1) } r' := by
  obtain ⟨hloc, hr, hA, hB⟩ := hI
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hR1 : 1 ≤ R := le_trans hcnt hcR
  have hWR : W ≤ R*W := Nat.le_mul_of_pos_left _ hR1
  have hfi : (f+1)*iw ≤ F*iw := Nat.mul_le_mul_right _ hf
  have hcol : hl + f*iw + j < W := by nlinarith
  have m3 : σ.loc 3 = hl := by rw [hloc 3 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l3
  have m4 : σ.loc 4 = iw := by rw [hloc 4 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l4
  have m16 : σ.loc 16 = f := by rw [hloc 16 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l16
  refine IEnds.setI (IPR.addN (IPR.addN (IPR.var m3) (IPR.mulN (IPR.var m16) (IPR.var m4)
    (cS _ (by nlinarith))) (cS _ (by nlinarith))) (IPR.var hl20) (cS _ (by nlinarith)))
    (by simp [Expr.cost]) fun σ1 e21 f1 m1 => ?_
  refine IEnds.setI (IPR.const (n := 0) (by have := hS.const_le; omega)) (by simp [Expr.cost])
    fun σ2 e22 f2 m2 => ?_
  refine IEnds.setI (IPR.const (n := 0) (by have := hS.const_le; omega)) (by simp [Expr.cost])
    fun σ3 e23 f3 m3' => ?_
  have hmem : σ3.mem = σ.mem := by rw [m3', m2, m1]
  have gl : ∀ x, x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 → σ3.loc x = σ.loc x := fun x h1 h2 h3 h4 => by
    rw [f3 x h4, f2 x h3, f1 x h2]
  have g21 : σ3.loc 21 = ((hl+f*iw+j : ℕ) : ℤ) := by rw [f3 21 (by omega), f2 21 (by omega), e21]
  have gl20 : σ3.loc 20 = j := by rw [f3 20 (by omega), f2 20 (by omega), f1 20 (by omega)]; exact hl20
  have g22 : σ3.loc 22 = 0 := by rw [f3 22 (by omega)]; simpa using e22
  have g23 : σ3.loc 23 = 0 := by simpa using e23
  have hB0 : ∀ a < cnt, σ.mem (ptr+a*iw+j) = Vm a j := fun a ha => by
    obtain ⟨h1, h2, h3⟩ := hsrc a ha j hj
    rw [hB _ (fun k hk w hw => by
      have : k*W ≤ R*W := Nat.mul_le_mul_right _ hk.le
      omega)]
    exact h3
  have hkk := h2q3nlp_kk (P := P) (d := d) (σ := σ3) (r := r) (R := R) (W := W) (out := out) (ptr := ptr)
    (cnt := cnt) (inner := inner) (iw := iw) (col := hl+f*iw+j) (w := j) (Vw := fun a => Vm a j)
    hS (by rw [gl 4 (by omega) (by omega) (by omega) (by omega)]; exact m4)
    (by rw [gl 5 (by omega) (by omega) (by omega) (by omega), hloc 5 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l5)
    (by rw [gl 7 (by omega) (by omega) (by omega) (by omega), hloc 7 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l7)
    (by rw [gl 10 (by omega) (by omega) (by omega) (by omega), hloc 10 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l10)
    (by rw [gl 17 (by omega) (by omega) (by omega) (by omega), hloc 17 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l17)
    (by rw [gl 18 (by omega) (by omega) (by omega) (by omega), hloc 18 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l18)
    (by rw [gl 19 (by omega) (by omega) (by omega) (by omega), hloc 19 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l19)
    gl20 g21 g22 g23
    hinner hcnt hcol hiR hcR hRw hsp
    (fun a ha => by
      obtain ⟨h1, h2, h3⟩ := hsrc a ha j hj
      exact ⟨h1, hr h2, by rw [hmem]; exact hB0 a ha⟩)
  refine hkk.mono (by simp [Expr.cost]) ?_
  rintro σ' r' ⟨k1, k2, k3, k4⟩
  have hcw : ∀ w < iw, hl + f*iw + w < W := fun w hw => by nlinarith
  have hne : ∀ k < R, ∀ k' < R, ∀ w < j, out+k*W+(hl+f*iw+w) ≠ out+k'*W+(hl+f*iw+j) :=
    fun k hk k' hk' w hw h => by
      have := (h2q3nlp_addr_inj (k := k) (k' := k') (c := hl+f*iw+w) (c' := hl+f*iw+j) (W := W) (by omega) (hcw w (by omega)) (hcw j hj)).2
      omega
  refine ⟨by rw [k1 20 (by omega) (by omega) (by omega)]; exact gl20, ?_, hr.trans k2, ?_, ?_⟩
  · intro x h1 h2 h3 h4 h5
    simp only [Function.update_apply, if_neg h1]
    rw [k1 x h3 h4 h5, gl x h1 h2 h3 h4]; exact hloc x h1 h2 h3 h4 h5
  · intro k hk w hw
    by_cases hwj : w = j
    · subst hwj; exact k3 k hk
    · obtain ⟨a1, a2⟩ := hA k hk w (by omega)
      refine ⟨?_, k2 a2⟩
      show σ'.mem _ = _
      rw [k4 _ (fun k' hk' => hne k hk k' hk' w (by omega)), hmem]; exact a1
  · intro y hy
    show σ'.mem y = _
    rw [k4 y (fun k hk => hy k hk j (by omega)), hmem]
    exact hB y (fun k hk w hw => hy k hk w (by omega))


theorem h2q3nlp_w (hS : Std lim) {R W out ptr cnt inner iw hl f F : ℕ} {Vm : ℕ → ℕ → ℤ}
    {σ : State} {r : Set ℤ}
    (l3 : σ.loc 3 = hl) (l4 : σ.loc 4 = iw) (l5 : σ.loc 5 = out) (l7 : σ.loc 7 = R)
    (l10 : σ.loc 10 = W) (l16 : σ.loc 16 = f) (l17 : σ.loc 17 = ptr) (l18 : σ.loc 18 = cnt)
    (l19 : σ.loc 19 = inner) (hf : f < F) (hW : W = hl + F*iw)
    (hinner : 0 < inner) (hcnt : 0 < cnt) (hiR : inner ≤ R) (hcR : cnt ≤ R)
    (hRw : (R : ℤ) ≤ lim.word) (hsp : out + R*W ≤ lim.space)
    (hsrc : ∀ a < cnt, ∀ w < iw, ptr + a*iw + w < out ∧ ((ptr+a*iw+w : ℕ) : ℤ) ∈ r ∧
      σ.mem (ptr+a*iw+w) = Vm a w) :
    IEnds lim P d h2q3nlpW σ r ((60*R+90)*iw+10) fun σ' r' =>
      (∀ x, x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 → x ≠ 24 → σ'.loc x = σ.loc x) ∧ r ⊆ r' ∧
      (∀ k < R, ∀ w < iw, σ'.mem (out+k*W+(hl+f*iw+w)) = Vm (k/inner % cnt) w ∧
        ((out+k*W+(hl+f*iw+w) : ℕ) : ℤ) ∈ r') ∧
      (∀ y, (∀ k < R, ∀ w < iw, y ≠ out+k*W+(hl+f*iw+w)) → σ'.mem y = σ.mem y) := by
  have hiw : (iw : ℤ) ≤ lim.word := by
    have hsw := hS.space_le
    have hR1 : 1 ≤ R := le_trans hcnt hcR
    have : iw ≤ R*W := by
      have : (f+1)*iw ≤ F*iw := Nat.mul_le_mul_right _ hf
      have : W ≤ R*W := Nat.le_mul_of_pos_left _ hR1
      nlinarith
    have : iw ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) hsw
  unfold h2q3nlpW
  refine IEnds.for (fun j σ1 r1 => h2q3nlpWI R W out cnt inner iw hl f Vm σ r j σ1 r1) iw
    (60*R+80) ?_ ?_ ?_ ?_ hiw (by simp [Expr.cost]; nlinarith)
  · refine ⟨fun x h1 h2 h3 h4 h5 => ?_, subset_rfl, fun k hk w hw => by omega, fun y _ => rfl⟩
    simp only [Function.update_apply, if_neg h1]
  · intro j σ1 r1 hj hl20 hI
    refine h2q3nlp_w_round hS l3 l4 l5 l7 l10 l16 l17 l18 l19 hf hW hinner hcnt hiR hcR hRw hsp
      hsrc hj hl20 hI
  · intro σ1 r1 hl hI
    exact hI
  · intro j σ1 r1 hj hl hI
    have : σ1.loc 4 = iw := by rw [hI.1 4 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l4
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩

end WW

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library `prod` (h2q3nlp_): the unit loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section FF

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Word `w` of item `a` of unit `f`. -/
def h2q3nlpV (ls : List (List (List ℤ))) (f a w : ℕ) : ℤ :=
  (((ls.getD f []).getD a [])[w]?).getD 0

/-- The data of the column phase. -/
structure h2q3nlpEnv (lim : Limits) (σ : State) (r : Set ℤ) (ls : List (List (List ℤ)))
    (F tab hl iw out W R : ℕ) (ptrf : ℕ → ℕ) : Prop where
  l0 : σ.loc 0 = F
  l1 : σ.loc 1 = tab
  l3 : σ.loc 3 = hl
  l4 : σ.loc 4 = iw
  l5 : σ.loc 5 = out
  l7 : σ.loc 7 = R
  l10 : σ.loc 10 = W
  hF : ls.length = F
  hW : W = hl + F*iw
  hR : R = h2q3nlkRs ls
  hRpos : 0 < R
  hRw : (R : ℤ) ≤ lim.word
  hFw : (F : ℤ) ≤ lim.word
  hsp : out + R*W ≤ lim.space
  tabm : ∀ f < F, σ.mem (tab+f*2) = ptrf f ∧ σ.mem (tab+f*2+1) = (ls.getD f []).length ∧
    ((tab+f*2 : ℕ) : ℤ) ∈ r ∧ ((tab+f*2+1 : ℕ) : ℤ) ∈ r ∧ tab+f*2+1 < out
  srcm : ∀ f < F, ∀ a < (ls.getD f []).length, ∀ w < iw, ptrf f + a*iw + w < out ∧
    ((ptrf f + a*iw + w : ℕ) : ℤ) ∈ r ∧ σ.mem (ptrf f + a*iw + w) = h2q3nlpV ls f a w

theorem h2q3nlp_rs_pos {ls : List (List (List ℤ))} (h : 0 < h2q3nlkRs ls) :
    ∀ l ∈ ls, 0 < l.length := by
  intro l hl
  rcases Nat.eq_zero_or_pos l.length with h0 | h0
  · exfalso
    have : (0 : ℕ) ∈ ls.map List.length := List.mem_map.2 ⟨l, hl, h0⟩
    have := List.prod_eq_zero this
    simp only [h2q3nlkRs] at h; omega
  · exact h0

/-- The sizes in a round: `inner = Rs(drop (f+1))`, `cnt = len f`. -/
theorem h2q3nlp_sizes {ls : List (List (List ℤ))} (hR : 0 < h2q3nlkRs ls) {f : ℕ}
    (hf : f < ls.length) :
    0 < h2q3nlkRs (ls.drop (f+1)) ∧ 0 < (ls.getD f []).length ∧
    h2q3nlkRs (ls.drop (f+1)) * (ls.getD f []).length ≤ h2q3nlkRs ls ∧
    h2q3nlkRs (ls.drop f) = h2q3nlkRs (ls.drop (f+1)) * (ls.getD f []).length := by
  obtain ⟨q, hq, hd⟩ := h2q3nlk_rs_split ls f hf
  have hpos := h2q3nlp_rs_pos hR
  have hl : 0 < ls[f].length := hpos _ (List.getElem_mem hf)
  have hg : ls.getD f [] = ls[f] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf]
  have hin : 0 < h2q3nlkRs (ls.drop (f+1)) := by
    rcases Nat.eq_zero_or_pos (h2q3nlkRs (ls.drop (f+1))) with h0 | h0
    · rw [h0] at hq; omega
    · exact h0
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · rw [h0] at hq; simp at hq; omega
    · exact h0
  have hlq : ls[f].length ≤ q := Nat.le_of_dvd hq0 hd
  refine ⟨hin, by rw [hg]; exact hl, ?_, ?_⟩
  · rw [hg, hq]; exact Nat.mul_le_mul_left _ hlq
  · rw [hg, List.drop_eq_getElem_cons hf, h2q3nlk_rs_cons, Nat.mul_comm]


theorem h2q3nlp_cell_ne {out k k' c c' W : ℕ} (hc : c < W) (hc' : c' < W) (h : c ≠ c') :
    out+k*W+c ≠ out+k'*W+c' := fun he => h (h2q3nlp_addr_inj (k := k) (k' := k') (c := c) (c' := c') (W := W) (by omega) hc hc').2

theorem h2q3nlp_col_ne {hl iw f f' w w' : ℕ} (hf : f ≠ f') (hw : w < iw) (hw' : w' < iw) :
    hl + f*iw + w ≠ hl + f'*iw + w' := by
  rcases Nat.lt_or_gt_of_ne hf with h | h
  · have : (f+1)*iw ≤ f'*iw := Nat.mul_le_mul_right _ h
    nlinarith
  · have : (f'+1)*iw ≤ f*iw := Nat.mul_le_mul_right _ h
    nlinarith

/-- The invariant of the unit loop after `j` units (the last `j` units are done). -/
def h2q3nlpFI (ls : List (List (List ℤ))) (F hl iw out W R : ℕ) (σ0 : State) (r0 : Set ℤ)
    (j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  (∀ x, x < 15 → σ.loc x = σ0.loc x) ∧ σ.loc 19 = ((h2q3nlkRs (ls.drop (F-j)) : ℕ) : ℤ) ∧
  r0 ⊆ r ∧
  (∀ k < R, ∀ f', F-j ≤ f' → f' < F → ∀ w < iw,
    σ.mem (out+k*W+(hl+f'*iw+w)) =
      h2q3nlpV ls f' (k / h2q3nlkRs (ls.drop (f'+1)) % (ls.getD f' []).length) w ∧
    ((out+k*W+(hl+f'*iw+w) : ℕ) : ℤ) ∈ r) ∧
  (∀ y, (∀ k < R, ∀ f', F-j ≤ f' → f' < F → ∀ w < iw, y ≠ out+k*W+(hl+f'*iw+w)) →
    σ.mem y = σ0.mem y)

theorem h2q3nlpFI_zero {ls F hl iw out W R σ0 r0} {σ : State} (h : ∀ x, x < 15 → σ.loc x = σ0.loc x)
    (hF : ls.length = F) (h19 : σ.loc 19 = 1) (hm : σ.mem = σ0.mem) :
    h2q3nlpFI ls F hl iw out W R σ0 r0 0 σ r0 := by
  refine ⟨h, ?_, subset_rfl, fun k hk f' h1 h2 => by omega, fun y _ => by rw [hm]⟩
  rw [h19, Nat.sub_zero, List.drop_eq_nil_of_le (by omega)]
  simp [h2q3nlkRs]


set_option maxHeartbeats 2000000 in
theorem h2q3nlp_f_round (hS : Std lim) {ls : List (List (List ℤ))} {F tab hl iw out W R : ℕ}
    {ptrf : ℕ → ℕ} {σ0 : State} {r0 : Set ℤ} (E : h2q3nlpEnv lim σ0 r0 ls F tab hl iw out W R ptrf)
    {j : ℕ} {σ : State} {r : Set ℤ} (hj : j < F) (hl15 : σ.loc 15 = j)
    (hI : h2q3nlpFI ls F hl iw out W R σ0 r0 j σ r) :
    IEnds lim P d (.set 16 (v 0 -' (v 15 +' k 1)) ;; .set 17 (M (v 1 +' (v 16 *' k 2))) ;;
      .set 18 (M (v 1 +' (v 16 *' k 2) +' k 1)) ;; h2q3nlpW ;; .set 19 (v 19 *' v 18)) σ r
      ((60*R+90)*iw+60) fun σ' r' => σ'.loc 15 = j ∧
        h2q3nlpFI ls F hl iw out W R σ0 r0 (j+1)
          { σ' with loc := Function.update σ'.loc 15 ((j : ℤ)+1) } r' := by
  obtain ⟨hlx, h19, hr, hA, hB⟩ := hI
  have hsw := hS.space_le
  have hw100 := hS.const_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  set f := F - (j+1) with hfdef
  have hf : f < F := by omega
  have hFj : F - j = f + 1 := by omega
  have hfl : f < ls.length := by rw [E.hF]; exact hf
  obtain ⟨hin, hcn, hic, hdrop⟩ := h2q3nlp_sizes (E.hR ▸ E.hRpos) hfl
  rw [← E.hR] at hic
  have hR1 := E.hRpos
  have hRw := E.hRw
  have hicw : ((h2q3nlkRs (ls.drop (f+1)) * (ls.getD f []).length : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast hic) hRw
  have hsp0 := E.hsp
  have hlt : ∀ y, y < out → σ.mem y = σ0.mem y := fun y hy => hB y (fun k hk f' _ _ w _ => by
    have := Nat.zero_le (k*W); omega)
  have m0 : σ.loc 0 = F := by rw [hlx 0 (by omega)]; exact E.l0
  have m1 : σ.loc 1 = tab := by rw [hlx 1 (by omega)]; exact E.l1
  have m3 : σ.loc 3 = hl := by rw [hlx 3 (by omega)]; exact E.l3
  have m4 : σ.loc 4 = iw := by rw [hlx 4 (by omega)]; exact E.l4
  have m5 : σ.loc 5 = out := by rw [hlx 5 (by omega)]; exact E.l5
  have m7 : σ.loc 7 = R := by rw [hlx 7 (by omega)]; exact E.l7
  have m10 : σ.loc 10 = W := by rw [hlx 10 (by omega)]; exact E.l10
  obtain ⟨t1, t2, t3, t4, t5⟩ := E.tabm f hf
  have hsp := E.hsp
  have hFw := E.hFw
  have p15 : IPR lim σ r (v 15 +' k 1) (((j+1 : ℕ)) : ℤ) :=
    IPR.addN (IPR.var hl15) (IPR.const (n := 1) (by omega))
      (le_trans (by exact_mod_cast Nat.succ_le_of_lt hj) hFw)
  refine IEnds.setI (IPR.subN (IPR.var m0) p15 (by omega) hFw) (by simp [Expr.cost])
    fun σ1 e16 f1 mm1 => ?_
  have c1 : σ1.loc 1 = tab := by rw [f1 1 (by omega)]; exact m1
  refine IEnds.setI (IPR.load (w := ((ptrf f : ℕ) : ℤ)) (IPR.addN (IPR.var c1) (IPR.mulN (IPR.var e16)
    (IPR.const (n := 2) (by omega)) (cS _ (by omega))) (cS _ (by omega))) (by omega)
    (by rw [mm1, hlt _ (by omega)]; exact t1) (hr t3)) (by simp [Expr.cost])
    fun σ2 e17 f2 mm2 => ?_
  have c1' : σ2.loc 1 = tab := by rw [f2 1 (by omega)]; exact c1
  have c16 : σ2.loc 16 = ((f : ℕ) : ℤ) := by rw [f2 16 (by omega)]; exact e16
  refine IEnds.setI (IPR.load (w := (((ls.getD f []).length : ℕ) : ℤ)) (IPR.addN (IPR.addN (IPR.var c1') (IPR.mulN (IPR.var c16)
    (IPR.const (n := 2) (by omega)) (cS _ (by omega))) (cS _ (by omega)))
    (IPR.const (n := 1) (by omega)) (cS _ (by omega))) (by omega)
    (by rw [mm2, mm1, hlt _ (by omega)]; exact t2) (hr t4)) (by simp [Expr.cost])
    fun σ3 e18 f3 mm3 => ?_
  have g : ∀ x, x ≠ 16 → x ≠ 17 → x ≠ 18 → σ3.loc x = σ.loc x := fun x h1 h2 h3 => by
    rw [f3 x h3, f2 x h2, f1 x h1]
  have c17 : σ3.loc 17 = ((ptrf f : ℕ) : ℤ) := by rw [f3 17 (by omega)]; exact e17
  have mem3 : σ3.mem = σ.mem := by rw [mm3, mm2, mm1]
  have hcol : ∀ f' w, f' < F → w < iw → hl + f'*iw + w < W := fun f' w hf' hw => by
    have := Nat.mul_le_mul_right iw (Nat.succ_le_of_lt hf'); rw [E.hW]; nlinarith
  have hWq := h2q3nlp_w (P := P) (d := d) hS (σ := σ3) (r := r) (R := R) (W := W) (out := out)
    (ptr := ptrf f) (cnt := (ls.getD f []).length) (inner := h2q3nlkRs (ls.drop (f+1))) (iw := iw)
    (hl := hl) (f := f) (F := F) (Vm := h2q3nlpV ls f)
    (by rw [g 3 (by omega) (by omega) (by omega)]; exact m3)
    (by rw [g 4 (by omega) (by omega) (by omega)]; exact m4)
    (by rw [g 5 (by omega) (by omega) (by omega)]; exact m5)
    (by rw [g 7 (by omega) (by omega) (by omega)]; exact m7)
    (by rw [g 10 (by omega) (by omega) (by omega)]; exact m10)
    (by rw [f3 16 (by omega), f2 16 (by omega)]; exact e16) c17 (by simpa using e18)
    (by rw [g 19 (by omega) (by omega) (by omega), h19, hFj]) hf E.hW hin hcn
    (le_trans (Nat.le_mul_of_pos_right _ hcn) hic) (le_trans (Nat.le_mul_of_pos_left _ hin) hic)
    hRw hsp0 (fun a ha w hw => by
      obtain ⟨s1, s2, s3⟩ := E.srcm f hf a ha w hw
      exact ⟨s1, hr s2, by rw [mem3, hlt _ s1]; exact s3⟩)
  refine IEnds.thenI ((60*R+90)*iw+10) (hWq.mono (by omega) (fun _ _ h => h)) (by
    simp [Expr.cost]) ?_
  rintro σ4 r4 ⟨w1, w2, w3, w4⟩
  have c19 : σ4.loc 19 = ((h2q3nlkRs (ls.drop (f+1)) : ℕ) : ℤ) := by
    rw [w1 19 (by omega) (by omega) (by omega) (by omega) (by omega),
      g 19 (by omega) (by omega) (by omega), h19, hFj]
  have c18 : σ4.loc 18 = (((ls.getD f []).length : ℕ) : ℤ) := by
    rw [w1 18 (by omega) (by omega) (by omega) (by omega) (by omega)]; simpa using e18
  refine IEnds.setLP (IPR.mulN (IPR.var c19) (IPR.var c18) hicw) (by simp [Expr.cost])
    fun σ5 e19 f5 mm5 => ?_
  have k15 : σ5.loc 15 = j := by
    rw [f5 15 (by omega), w1 15 (by omega) (by omega) (by omega) (by omega) (by omega),
      g 15 (by omega) (by omega) (by omega)]; exact hl15
  have kx : ∀ x, x < 15 → σ5.loc x = σ0.loc x := fun x hx => by
    rw [f5 x (by omega), w1 x (by omega) (by omega) (by omega) (by omega) (by omega),
      g x (by omega) (by omega) (by omega)]; exact hlx x hx
  have kmem : σ5.mem = σ4.mem := mm5
  refine ⟨k15, fun x hx => ?_, ?_, hr.trans w2, ?_, ?_⟩
  · simp only [Function.update_apply, if_neg (show x ≠ 15 by omega)]; exact kx x hx
  · simp only [Function.update_apply, if_neg (show 19 ≠ 15 by omega)]
    rw [e19, hdrop]
  · intro k hk f' hf1 hf2 w hw
    show σ5.mem _ = _ ∧ _
    rw [kmem]
    by_cases hff : f' = f
    · subst hff; exact w3 k hk w hw
    · obtain ⟨a1, a2⟩ := hA k hk f' (by omega) hf2 w hw
      refine ⟨?_, w2 a2⟩
      rw [w4 _ (fun k' hk' w' hw' => h2q3nlp_cell_ne (hcol f' w hf2 hw) (hcol f w' hf hw')
        (h2q3nlp_col_ne hff hw hw')), mem3]; exact a1
  · intro y hy
    show σ5.mem y = _
    rw [kmem, w4 y (fun k' hk' w' hw' => hy k' hk' f le_rfl hf w' hw'), mem3]
    exact hB y (fun k hk f' hf1 hf2 w hw => hy k hk f' (by omega) hf2 w hw)

theorem h2q3nlp_floop (hS : Std lim) {ls : List (List (List ℤ))} {F tab hl iw out W R : ℕ}
    {ptrf : ℕ → ℕ} {σ : State} {r : Set ℤ} (E : h2q3nlpEnv lim σ r ls F tab hl iw out W R ptrf)
    (l19 : σ.loc 19 = 1) :
    IEnds lim P d h2q3nlpF σ r (F*((60*R+90)*iw+70)+10) fun σ' r' =>
      (∀ x, x < 15 → σ'.loc x = σ.loc x) ∧ r ⊆ r' ∧
      (∀ k < R, ∀ f < F, ∀ w < iw,
        σ'.mem (out+k*W+(hl+f*iw+w)) =
          h2q3nlpV ls f (k / h2q3nlkRs (ls.drop (f+1)) % (ls.getD f []).length) w ∧
        ((out+k*W+(hl+f*iw+w) : ℕ) : ℤ) ∈ r') ∧
      (∀ y, (∀ k < R, ∀ f < F, ∀ w < iw, y ≠ out+k*W+(hl+f*iw+w)) → σ'.mem y = σ.mem y) := by
  unfold h2q3nlpF
  refine IEnds.for (fun j σ1 r1 => h2q3nlpFI ls F hl iw out W R σ r j σ1 r1) F
    ((60*R+90)*iw+60) ?_ ?_ ?_ ?_ (by exact_mod_cast E.hFw) (by simp [Expr.cost]; nlinarith)
  · refine h2q3nlpFI_zero (fun x hx => ?_) E.hF (by simp only [Function.update_apply]; rw [if_neg (by omega)]; exact l19) rfl
    simp only [Function.update_apply, if_neg (show x ≠ 15 by omega)]
  · intro j σ1 r1 hj hl15 hI
    exact h2q3nlp_f_round hS E hj hl15 hI
  · intro σ1 r1 hl15 hI
    obtain ⟨h1, -, h3, h4, h5⟩ := hI
    refine ⟨h1, h3, fun k hk f hf w hw => h4 k hk f (by omega) hf w hw, fun y hy => h5 y ?_⟩
    exact fun k hk f hf1 hf2 w hw => hy k hk f hf2 w hw
  · intro j σ1 r1 hj hl15 hI
    have : σ1.loc 0 = F := by rw [hI.1 0 (by omega)]; exact E.l0
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩

end FF

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library `prod` (h2q3nlp_): list math of the final rows
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section LL

/-- The value that cell `idx` of row `k` of the product must hold. -/
def h2q3nlpCell (hw : List ℤ) (ls : List (List (List ℤ))) (k idx : ℕ) : ℤ :=
  ((hw ++ h2q3nlkRow ls k)[idx]?).getD 0

theorem h2q3nlp_getD_ofFn {F : ℕ} (items : Fin F → List (List ℤ)) {f : ℕ} (hf : f < F) :
    (List.ofFn items).getD f [] = items ⟨f, hf⟩ := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hf]

theorem h2q3nlp_cell_hdr {hw : List ℤ} {ls : List (List (List ℤ))} {k idx : ℕ}
    (h : idx < hw.length) : h2q3nlpCell hw ls k idx = (hw[idx]?).getD 0 := by
  unfold h2q3nlpCell
  rw [List.getElem?_append_left h]

theorem h2q3nlp_cell_col {hw : List ℤ} {ls : List (List (List ℤ))} {k f w iw : ℕ}
    (hits : ∀ l ∈ ls, ∀ it ∈ l, it.length = iw) (hpos : ∀ l ∈ ls, 0 < l.length)
    (hk : k < h2q3nlkRs ls) (hf : f < ls.length) (hw' : w < iw) :
    h2q3nlpCell hw ls k (hw.length + f*iw + w) =
      h2q3nlpV ls f (k / h2q3nlkRs (ls.drop (f+1)) % (ls.getD f []).length) w := by
  unfold h2q3nlpCell h2q3nlpV
  rw [Nat.add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    h2q3nlk_row_cell iw ls k f w hits hpos hk hf hw']
  have : ls.getD f [] = ls[f] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf]
  rw [this]

theorem h2q3nlp_final_seg {hw : List ℤ} {ls : List (List (List ℤ))} {iw out : ℕ} {ν : ℕ → ℤ}
    (hits : ∀ l ∈ ls, ∀ it ∈ l, it.length = iw) (hpos : ∀ l ∈ ls, 0 < l.length)
    (hcells : ∀ k < h2q3nlkRs ls, ∀ idx < hw.length + ls.length*iw,
      ν (out + k*(hw.length + ls.length*iw) + idx) = h2q3nlpCell hw ls k idx) :
    Seg ν out (h2Q3NProd hw ls).flatten := by
  rw [h2q3nlk_prod_hdr]
  have hrow : ∀ q : ℕ, q < h2q3nlkRs ls → ((h2Q3NProd [] ls).map (hw ++ ·))[q]? =
      some (hw ++ h2q3nlkRow ls q) := fun q hq => by
    rw [List.getElem?_map, h2q3nlk_prod_get ls q hq]; rfl
  have hlen : ∀ row ∈ (h2Q3NProd [] ls).map (hw ++ ·), row.length = hw.length + ls.length*iw := by
    intro row hrw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hrw
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ha
    have hk' : k < h2q3nlkRs ls := by rw [← h2q3nlk_prod_len]; exact hk
    have := h2q3nlk_prod_get ls k hk'
    rw [List.getElem?_eq_getElem hk] at this
    rw [Option.some.inj this, List.length_append, h2q3nlk_row_len iw ls k hits hpos hk']
  rw [h2q3s_rows_iff hlen]
  intro i hi
  have hi' : i < h2q3nlkRs ls := by
    simpa [List.length_map, h2q3nlk_prod_len] using hi
  have hg := hrow i hi'
  rw [List.getElem?_eq_getElem hi] at hg
  rw [Option.some.inj hg]
  intro idx hidx
  have hl : (hw ++ h2q3nlkRow ls i).length = hw.length + ls.length*iw := by
    rw [List.length_append, h2q3nlk_row_len iw ls i hits hpos hi']
  have := hcells i hi' idx (by omega)
  unfold h2q3nlpCell at this
  rw [List.getElem?_eq_getElem hidx, Option.getD_some] at this
  rw [← this]

end LL

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library `prod` (h2q3nlp_): preparation
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section PP

def h2q3nlpPtr {F : ℕ} (ptr : Fin F → ℕ) (f : ℕ) : ℕ := if h : f < F then ptr ⟨f, h⟩ else 0

theorem h2q3nlp_flat_get {iw w : ℕ} (hw : w < iw) : ∀ (l : List (List ℤ)) (a : ℕ),
    (∀ it ∈ l, it.length = iw) → a < l.length → l.flatten[a*iw+w]? = l[a]?.bind (·[w]?)
  | [], a, _, ha => by simp at ha
  | x :: l, a, h, ha => by
    have hx : x.length = iw := h x (by simp)
    cases a with
    | zero =>
      simp only [List.flatten_cons, Nat.zero_mul, Nat.zero_add]
      rw [List.getElem?_append_left (by omega)]; simp
    | succ a =>
      simp only [List.flatten_cons]
      rw [show (a+1)*iw+w = x.length + (a*iw+w) by rw [hx]; ring,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      rw [h2q3nlp_flat_get hw l a (fun it hi => h it (by simp [hi])) (by simpa using ha)]
      simp

theorem h2q3nlp_tabm {F tab out : ℕ} (items : Fin F → List (List ℤ)) (ptr : Fin F → ℕ)
    {μ : ℕ → ℤ} {r : Set ℤ}
    (hseg : ∀ f : Fin F, Seg μ (tab+2*f.val) [(ptr f : ℤ), ((items f).length : ℤ)])
    (hdt : oracleLightDenseSpan r tab (2*F)) (htab : tab+2*F ≤ out) :
    ∀ f < F, μ (tab+f*2) = h2q3nlpPtr ptr f ∧
      μ (tab+f*2+1) = (((List.ofFn items).getD f []).length : ℕ) ∧
      ((tab+f*2 : ℕ) : ℤ) ∈ r ∧ ((tab+f*2+1 : ℕ) : ℤ) ∈ r ∧ tab+f*2+1 < out := by
  intro f hf
  have h := hseg ⟨f, hf⟩
  have h0 := h 0 (by simp)
  have h1 := h 1 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at h0 h1
  have hg := h2q3nlp_getD_ofFn items hf
  have hdt' : oracleLightDenseSpan r (tab : ℕ) ((2*F : ℕ)) := by push_cast; exact hdt
  refine ⟨?_, ?_, ?_, ?_, by omega⟩
  · rw [show tab+f*2 = tab+2*f by ring, h0]; simp [h2q3nlpPtr, hf]
  · rw [hg, show tab+f*2+1 = tab+2*f+1 by ring, h1]
  · have := h2q3m6_span_mem hdt' (f*2) (by omega); exact this
  · have := h2q3m6_span_mem hdt' (f*2+1) (by omega); rwa [← Nat.add_assoc] at this

theorem h2q3nlp_srcm {F iw out : ℕ} (items : Fin F → List (List ℤ)) (ptr : Fin F → ℕ)
    {μ : ℕ → ℤ} {r : Set ℤ} (hitl : ∀ f, ∀ it ∈ items f, it.length = iw)
    (hptr : ∀ f : Fin F, Seg μ (ptr f) (items f).flatten ∧
      oracleLightDenseSpan r (ptr f) ((items f).length*iw) ∧ ptr f+(items f).length*iw ≤ out) :
    ∀ f < F, ∀ a < ((List.ofFn items).getD f []).length, ∀ w < iw,
      h2q3nlpPtr ptr f + a*iw + w < out ∧ ((h2q3nlpPtr ptr f + a*iw + w : ℕ) : ℤ) ∈ r ∧
      μ (h2q3nlpPtr ptr f + a*iw + w) = h2q3nlpV (List.ofFn items) f a w := by
  intro f hf a ha w hw
  have hg := h2q3nlp_getD_ofFn items hf
  rw [hg] at ha
  obtain ⟨h1, h2, h3⟩ := hptr ⟨f, hf⟩
  have hp : h2q3nlpPtr ptr f = ptr ⟨f, hf⟩ := by simp [h2q3nlpPtr, hf]
  rw [hp]
  have hlt : a*iw+w < (items ⟨f, hf⟩).length*iw := by
    have : (a+1)*iw ≤ (items ⟨f, hf⟩).length*iw := Nat.mul_le_mul_right _ ha
    nlinarith
  refine ⟨by omega, ?_, ?_⟩
  · have h2' : oracleLightDenseSpan r (ptr ⟨f, hf⟩ : ℕ) (((items ⟨f, hf⟩).length*iw : ℕ)) := by
      push_cast; exact h2
    have := h2q3m6_span_mem h2' (a*iw+w) hlt; rwa [← Nat.add_assoc] at this
  · have hfl := h2q3nlp_flat_get hw (items ⟨f, hf⟩) a (hitl _) ha
    have hit_len : w < (items ⟨f, hf⟩)[a].length := by
      rw [hitl _ _ (List.getElem_mem ha)]; exact hw
    have hfl' : (items ⟨f, hf⟩).flatten[a*iw+w]? = some ((items ⟨f, hf⟩)[a][w]) := by
      rw [hfl, List.getElem?_eq_getElem ha]; simp [List.getElem?_eq_getElem hit_len]
    obtain ⟨hlen, heq⟩ := List.getElem?_eq_some_iff.1 hfl'
    have := h1 (a*iw+w) hlen
    rw [← Nat.add_assoc] at this
    rw [this, heq]
    unfold h2q3nlpV
    rw [hg]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hit_len]

end PP

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library `prod` (h2q3nlp_): assembling the final memory
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section QQ

theorem h2q3nlp_cells {hw : List ℤ} {ls : List (List (List ℤ))} {F hl iw out W R hdr : ℕ}
    {μ ν : ℕ → ℤ} {r' : Set ℤ} (hwl : hw.length = hl) (hF : ls.length = F) (hW : W = hl + F*iw)
    (hR : R = h2q3nlkRs ls) (hits : ∀ l ∈ ls, ∀ it ∈ l, it.length = iw)
    (hpos : ∀ l ∈ ls, 0 < l.length) (hsh : Seg μ hdr hw)
    (hH : ∀ k < R, ∀ i < hl, ν (out+k*W+i) = μ (hdr+i) ∧ ((out+k*W+i : ℕ) : ℤ) ∈ r')
    (hC : ∀ k < R, ∀ f < F, ∀ w < iw, ν (out+k*W+(hl+f*iw+w)) =
      h2q3nlpV ls f (k / h2q3nlkRs (ls.drop (f+1)) % (ls.getD f []).length) w ∧
      ((out+k*W+(hl+f*iw+w) : ℕ) : ℤ) ∈ r') :
    ∀ k < R, ∀ idx < W, ν (out+k*W+idx) = h2q3nlpCell hw ls k idx ∧
      ((out+k*W+idx : ℕ) : ℤ) ∈ r' := by
  intro k hk idx hidx
  by_cases hh : idx < hl
  · obtain ⟨a1, a2⟩ := hH k hk idx hh
    refine ⟨?_, a2⟩
    rw [a1, h2q3nlp_cell_hdr (by omega), hsh idx (by omega)]
    simp [List.getElem?_eq_getElem (show idx < hw.length by omega)]
  · have hiw : 0 < iw := by
      rcases Nat.eq_zero_or_pos iw with h0 | h0
      · subst h0; simp at hW; omega
      · exact h0
    have hc : idx - hl < F*iw := by omega
    have hf : (idx - hl) / iw < F := (Nat.div_lt_iff_lt_mul hiw).2 hc
    have hw' : (idx - hl) % iw < iw := Nat.mod_lt _ hiw
    have hidx' : idx = hl + (idx-hl)/iw*iw + (idx-hl)%iw := by
      have := Nat.div_add_mod (idx-hl) iw
      rw [Nat.mul_comm] at this; omega
    obtain ⟨a1, a2⟩ := hC k hk _ hf _ hw'
    have hcc := h2q3nlp_cell_col (hw := hw) (k := k) (f := (idx - hl) / iw) (w := (idx - hl) % iw)
      hits hpos (by rw [← hR]; exact hk) (by omega) hw'
    rw [hwl, ← hidx'] at hcc
    rw [← hidx'] at a1 a2
    exact ⟨by rw [a1, hcc], a2⟩

theorem h2q3nlp_final {hw : List ℤ} {ls : List (List (List ℤ))} {F hl iw out W R : ℕ}
    {μ ν : ℕ → ℤ} {r' : Set ℤ} (hwl : hw.length = hl) (hF : ls.length = F) (hW : W = hl + F*iw)
    (hR : R = h2q3nlkRs ls) (hits : ∀ l ∈ ls, ∀ it ∈ l, it.length = iw)
    (hpos : ∀ l ∈ ls, 0 < l.length)
    (hcells : ∀ k < R, ∀ idx < W, ν (out+k*W+idx) = h2q3nlpCell hw ls k idx ∧
      ((out+k*W+idx : ℕ) : ℤ) ∈ r')
    (hfr : ∀ y, (y < out ∨ out + R*W ≤ y) → ν y = μ y) :
    SameOutside μ ν out (R*W) ∧ oracleLightDenseSpan r' out (R*W) ∧
      Seg ν out (h2Q3NProd hw ls).flatten := by
  refine ⟨fun y hy => hfr y hy, ?_, ?_⟩
  · refine h2q3m6_span_of (fun i hi => ?_)
    have hWp : 0 < W := by
      rcases Nat.eq_zero_or_pos W with h0 | h0
      · subst h0; simp at hi
      · exact h0
    have hk : i / W < R := (Nat.div_lt_iff_lt_mul hWp).2 hi
    have := (hcells (i / W) hk (i % W) (Nat.mod_lt _ hWp)).2
    have e : out + i / W * W + i % W = out + i := by
      have := Nat.div_add_mod i W
      rw [Nat.mul_comm] at this; omega
    rwa [e] at this
  · refine h2q3nlp_final_seg (iw := iw) hits hpos (fun k hk idx hidx => ?_)
    have e : hw.length + ls.length*iw = W := by rw [hwl, hF, hW]
    rw [e] at hidx ⊢
    exact (hcells k (by rw [hR]; exact hk) idx hidx).1

end QQ

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library `prod` (h2q3nlp_): zero test, product and header loops
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section ZZ

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3nlp_rs_take_succ {ls : List (List (List ℤ))} {j : ℕ} (hj : j < ls.length) :
    h2q3nlkRs (ls.take (j+1)) = h2q3nlkRs (ls.take j) * (ls.getD j []).length := by
  have : ls.getD j [] = ls[j] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  unfold h2q3nlkRs
  rw [this, List.take_succ, List.getElem?_eq_getElem hj]
  simp only [Option.toList_some, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, Nat.mul_one]

/-- The unit counts as seen from memory. -/
def h2q3nlpCnts (σ : State) (r : Set ℤ) (ls : List (List (List ℤ))) (F tab : ℕ) (lim : Limits) :
    Prop :=
  ∀ f < F, σ.mem (tab+f*2+1) = (ls.getD f []).length ∧ ((tab+f*2+1 : ℕ) : ℤ) ∈ r ∧
    tab+f*2+1 < lim.space

/-- The load of the count of unit `u` (registers `1`, `8`). -/
theorem h2q3nlp_ldcnt {σ : State} {r : Set ℤ} {tab u c T : ℕ} {Q : State → Set ℤ → Prop}
    (hS : Std lim) (l1 : σ.loc 1 = tab) (l8 : σ.loc 8 = u) (hm : σ.mem (tab+u*2+1) = c)
    (hl : ((tab+u*2+1 : ℕ) : ℤ) ∈ r) (hsp : tab+u*2+1 < lim.space) (hT : 16 ≤ T)
    (h : ∀ σ' : State, σ'.loc 9 = c → (∀ y, y ≠ 9 → σ'.loc y = σ.loc y) → σ'.mem = σ.mem →
      Q σ' r) :
    IEnds lim P d h2q3nlpLdCnt σ r T Q := by
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hw100 := hS.const_le
  unfold h2q3nlpLdCnt
  refine IEnds.setLP (IPR.load (w := (c : ℤ)) (IPR.addN (IPR.addN (IPR.var l1) (IPR.mulN (IPR.var l8)
    (IPR.const (n := 2) (by omega)) (cS (u*2) (by omega))) (cS (tab+u*2) (by omega)))
    (IPR.const (n := 1) (by omega)) (cS (tab+u*2+1) (by omega))) hsp hm hl) (by simp [Expr.cost]; omega) ?_
  exact h

def h2q3nlpZI (ls : List (List (List ℤ))) (σ0 : State) (r0 : Set ℤ) (j : ℕ) (σ : State)
    (r : Set ℤ) : Prop :=
  (∀ x, x ≠ 6 → x ≠ 8 → x ≠ 9 → σ.loc x = σ0.loc x) ∧ σ.mem = σ0.mem ∧ r = r0 ∧
  ((σ.loc 6 = 0 ∧ ∀ f < j, 0 < (ls.getD f []).length) ∨
    (σ.loc 6 = 1 ∧ ∃ f < j, (ls.getD f []).length = 0))

theorem h2q3nlp_zero_round (hS : Std lim) {ls : List (List (List ℤ))} {F tab : ℕ}
    {σ0 : State} {r0 : Set ℤ} (l1 : σ0.loc 1 = tab) (hc : h2q3nlpCnts σ0 r0 ls F tab lim)
    {j : ℕ} {σ : State} {r : Set ℤ} (hj : j < F) (hl8 : σ.loc 8 = j)
    (hI : h2q3nlpZI ls σ0 r0 j σ r) :
    IEnds lim P d (h2q3nlpLdCnt ;; .ite (v 9 =' k 0) (.set 6 (k 1)) .skip) σ r 40
      fun σ' r' => σ'.loc 8 = j ∧
        h2q3nlpZI ls σ0 r0 (j+1) { σ' with loc := Function.update σ'.loc 8 ((j : ℤ)+1) } r' := by
  obtain ⟨hlx, hmem, hr, hz⟩ := hI
  obtain ⟨c1, c2, c3⟩ := hc j hj
  have m1 : σ.loc 1 = tab := by rw [hlx 1 (by omega) (by omega) (by omega)]; exact l1
  have hw100 := hS.const_le
  refine IEnds.thenI 20 (h2q3nlp_ldcnt (Q := fun σ' r' => (σ'.loc 9 = ((ls.getD j []).length : ℕ) ∧
      (∀ y, y ≠ 9 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem) ∧ r' = r) hS m1 hl8
      (by rw [hmem]; exact c1) (by rw [hr]; exact c2) c3 (by omega)
      fun σ' e9 f9 mm9 => ⟨⟨e9, f9, mm9⟩, rfl⟩) (by omega) ?_
  rintro σ1 r1 ⟨⟨e9, f9, mm9⟩, rfl⟩
  refine IEnds.iteL (ICR.eq (IPR.var e9) (IPR.const (n := 0) (by omega))) (fun ht => ?_)
    (fun ht => ?_) (by simp [Cond.cost, Expr.cost])
  · have h0 : (ls.getD j []).length = 0 := by exact_mod_cast ht
    refine IEnds.setLP (IPR.const (n := 1) (by omega)) (by simp [Expr.cost]) fun σ2 e6 f6 mm6 => ?_
    refine ⟨by rw [f6 8 (by omega), f9 8 (by omega)]; exact hl8, fun x h6 h8 h9 => ?_, ?_, hr,
      Or.inr ⟨?_, j, by omega, h0⟩⟩
    · simp only [Function.update_apply, if_neg h8]
      rw [f6 x h6, f9 x h9]; exact hlx x h6 h8 h9
    · show σ2.mem = _
      rw [mm6, mm9, hmem]
    · simp only [Function.update_apply, if_neg (show 6 ≠ 8 by omega)]; simpa using e6
  · have h0 : (ls.getD j []).length ≠ 0 := fun h => ht (by exact_mod_cast h)
    refine IEnds.skip ⟨by rw [f9 8 (by omega)]; exact hl8, fun x h6 h8 h9 => ?_, ?_, hr, ?_⟩
    · simp only [Function.update_apply, if_neg h8]
      rw [f9 x h9]; exact hlx x h6 h8 h9
    · show σ1.mem = _
      rw [mm9, hmem]
    · simp only [Function.update_apply, if_neg (show 6 ≠ 8 by omega)]
      rw [f9 6 (by omega)]
      rcases hz with ⟨h1, h2⟩ | ⟨h1, f, hf, h2⟩
      · exact Or.inl ⟨h1, fun f hf => by
          by_cases hfj : f = j
          · subst hfj; omega
          · exact h2 f (by omega)⟩
      · exact Or.inr ⟨h1, f, by omega, h2⟩

theorem h2q3nlp_zero (hS : Std lim) {ls : List (List (List ℤ))} {F tab : ℕ} {σ : State}
    {r : Set ℤ} (l0 : σ.loc 0 = F) (l1 : σ.loc 1 = tab) (l6 : σ.loc 6 = 0)
    (hFw : (F : ℤ) ≤ lim.word) (hc : h2q3nlpCnts σ r ls F tab lim) :
    IEnds lim P d h2q3nlpZero σ r (50*F+10) fun σ' r' => h2q3nlpZI ls σ r F σ' r' := by
  unfold h2q3nlpZero
  refine IEnds.for (fun j σ1 r1 => h2q3nlpZI ls σ r j σ1 r1) F 40 ?_ ?_ ?_ ?_ hFw
    (by simp [Expr.cost]; omega)
  · refine ⟨fun x h6 h8 h9 => ?_, rfl, rfl, Or.inl ⟨?_, fun f hf => by omega⟩⟩
    · simp only [Function.update_apply, if_neg h8]
    · simp only [Function.update_apply, if_neg (show 6 ≠ 8 by omega)]; exact l6
  · intro j σ1 r1 hj hl8 hI
    exact h2q3nlp_zero_round hS l1 hc hj hl8 hI
  · intro σ1 r1 hl8 hI
    exact hI
  · intro j σ1 r1 hj hl8 hI
    have : σ1.loc 0 = F := by rw [hI.1 0 (by omega) (by omega) (by omega)]; exact l0
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩

/-- The product loop: `R := R * cnt_u`. -/
theorem h2q3nlp_mul_round (hS : Std lim) {ls : List (List (List ℤ))} {F tab R0 : ℕ}
    {σ0 : State} {r0 : Set ℤ} (l1 : σ0.loc 1 = tab) (hc : h2q3nlpCnts σ0 r0 ls F tab lim)
    (hbd : ∀ j ≤ F, ((R0 * h2q3nlkRs (ls.take j) : ℕ) : ℤ) ≤ lim.word) (hF : ls.length = F)
    {j : ℕ} {σ : State} {r : Set ℤ} (hj : j < F) (hl8 : σ.loc 8 = j)
    (hI : (∀ x, x ≠ 7 → x ≠ 8 → x ≠ 9 → σ.loc x = σ0.loc x) ∧ σ.mem = σ0.mem ∧ r = r0 ∧
      σ.loc 7 = ((R0 * h2q3nlkRs (ls.take j) : ℕ) : ℤ)) :
    IEnds lim P d (h2q3nlpLdCnt ;; .set 7 (v 7 *' v 9)) σ r 40
      fun σ' r' => σ'.loc 8 = j ∧
        ((∀ x, x ≠ 7 → x ≠ 8 → x ≠ 9 → { σ' with loc := Function.update σ'.loc 8 ((j : ℤ)+1) }.loc x = σ0.loc x) ∧
          { σ' with loc := Function.update σ'.loc 8 ((j : ℤ)+1) }.mem = σ0.mem ∧ r' = r0 ∧
          { σ' with loc := Function.update σ'.loc 8 ((j : ℤ)+1) }.loc 7 =
            ((R0 * h2q3nlkRs (ls.take (j+1)) : ℕ) : ℤ)) := by
  obtain ⟨hlx, hmem, hr, h7⟩ := hI
  obtain ⟨c1, c2, c3⟩ := hc j hj
  have m1 : σ.loc 1 = tab := by rw [hlx 1 (by omega) (by omega) (by omega)]; exact l1
  have hw100 := hS.const_le
  have hrs := h2q3nlp_rs_take_succ (ls := ls) (j := j) (by omega)
  refine IEnds.thenI 20 (h2q3nlp_ldcnt (Q := fun σ' r' => (σ'.loc 9 = ((ls.getD j []).length : ℕ) ∧
      (∀ y, y ≠ 9 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem) ∧ r' = r) hS m1 hl8
      (by rw [hmem]; exact c1) (by rw [hr]; exact c2) c3 (by omega)
      fun σ' e9 f9 mm9 => ⟨⟨e9, f9, mm9⟩, rfl⟩) (by omega) ?_
  rintro σ1 r1 ⟨⟨e9, f9, mm9⟩, rfl⟩
  have k7 : σ1.loc 7 = ((R0 * h2q3nlkRs (ls.take j) : ℕ) : ℤ) := by rw [f9 7 (by omega)]; exact h7
  have hp : R0 * h2q3nlkRs (ls.take j) * (ls.getD j []).length =
      R0 * h2q3nlkRs (ls.take (j+1)) := by rw [hrs]; ring
  refine IEnds.setLP (IPR.mulN (IPR.var k7) (IPR.var e9) (by rw [hp]; exact hbd (j+1) (by omega)))
    (by simp [Expr.cost]) fun σ2 e7 f7 mm7 => ?_
  refine ⟨by rw [f7 8 (by omega), f9 8 (by omega)]; exact hl8, fun x h7' h8 h9 => ?_, ?_, hr, ?_⟩
  · simp only [Function.update_apply, if_neg h8]
    rw [f7 x h7', f9 x h9]; exact hlx x h7' h8 h9
  · show σ2.mem = _
    rw [mm7, mm9, hmem]
  · simp only [Function.update_apply, if_neg (show 7 ≠ 8 by omega)]
    rw [e7, hp]

theorem h2q3nlp_mul (hS : Std lim) {ls : List (List (List ℤ))} {F tab R0 : ℕ} {σ : State}
    {r : Set ℤ} (l0 : σ.loc 0 = F) (l1 : σ.loc 1 = tab) (l7 : σ.loc 7 = R0) (hF : ls.length = F)
    (hFw : (F : ℤ) ≤ lim.word) (hc : h2q3nlpCnts σ r ls F tab lim)
    (hbd : ∀ j ≤ F, ((R0 * h2q3nlkRs (ls.take j) : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3nlpMul σ r (50*F+10) fun σ' r' =>
      (∀ x, x ≠ 7 → x ≠ 8 → x ≠ 9 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧
        σ'.loc 7 = ((R0 * h2q3nlkRs ls : ℕ) : ℤ) := by
  unfold h2q3nlpMul
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 7 → x ≠ 8 → x ≠ 9 → σ1.loc x = σ.loc x) ∧
      σ1.mem = σ.mem ∧ r1 = r ∧ σ1.loc 7 = ((R0 * h2q3nlkRs (ls.take j) : ℕ) : ℤ)) F 40
    ?_ ?_ ?_ ?_ hFw (by simp [Expr.cost]; omega)
  · refine ⟨fun x h7 h8 h9 => ?_, rfl, rfl, ?_⟩
    · simp only [Function.update_apply, if_neg h8]
    · simp only [Function.update_apply, if_neg (show 7 ≠ 8 by omega), l7]
      simp [h2q3nlkRs]
  · intro j σ1 r1 hj hl8 hI
    exact h2q3nlp_mul_round hS l1 hc hbd hF hj hl8 hI
  · intro σ1 r1 hl8 hI
    obtain ⟨h1, h2, h3, h4⟩ := hI
    refine ⟨h1, h2, h3, ?_⟩
    rw [h4, List.take_of_length_le (by omega)]
  · intro j σ1 r1 hj hl8 hI
    have : σ1.loc 0 = F := by rw [hI.1 0 (by omega) (by omega) (by omega)]; exact l0
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩

end ZZ

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library `prod` (h2q3nlp_): the header loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section HH

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The invariant of the header loop after `j` rows. -/
def h2q3nlpHI (R W out hdr hl : ℕ) (σ0 : State) (r0 : Set ℤ) (j : ℕ) (σ : State) (r : Set ℤ) :
    Prop :=
  (∀ x, x ≠ 11 → x ≠ 12 → x ≠ 13 → σ.loc x = σ0.loc x) ∧ r0 ⊆ r ∧
  (∀ k < j, ∀ i < hl, σ.mem (out+k*W+i) = σ0.mem (hdr+i) ∧ ((out+k*W+i : ℕ) : ℤ) ∈ r) ∧
  (∀ y, (∀ k < j, ∀ i < hl, y ≠ out+k*W+i) → σ.mem y = σ0.mem y)

set_option maxHeartbeats 1000000 in
theorem h2q3nlp_hdr_round (hS : Std lim) {R W out hdr hl : ℕ} {σ0 : State} {r0 : Set ℤ}
    (l2 : σ0.loc 2 = hdr) (l3 : σ0.loc 3 = hl) (l5 : σ0.loc 5 = out) (l10 : σ0.loc 10 = W)
    (hhl : hl ≤ W) (hh : hdr + hl ≤ out) (hsp : out + R*W ≤ lim.space)
    (hsrc : ∀ i < hl, ((hdr+i : ℕ) : ℤ) ∈ r0)
    {j : ℕ} {σ : State} {r : Set ℤ} (hj : j < R) (hl11 : σ.loc 11 = j)
    (hI : h2q3nlpHI R W out hdr hl σ0 r0 j σ r) :
    IEnds lim P d (.set 12 (v 5 +' (v 11 *' v 10)) ;; h2q3sCopy 2 12 3 13) σ r (40*hl+50)
      fun σ' r' => σ'.loc 11 = j ∧
        h2q3nlpHI R W out hdr hl σ0 r0 (j+1)
          { σ' with loc := Function.update σ'.loc 11 ((j : ℤ)+1) } r' := by
  obtain ⟨hlx, hr, hA, hB⟩ := hI
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hjW : j*W + W ≤ R*W := by nlinarith
  have m2 : σ.loc 2 = hdr := by rw [hlx 2 (by omega) (by omega) (by omega)]; exact l2
  have m3 : σ.loc 3 = hl := by rw [hlx 3 (by omega) (by omega) (by omega)]; exact l3
  have m5 : σ.loc 5 = out := by rw [hlx 5 (by omega) (by omega) (by omega)]; exact l5
  have m10 : σ.loc 10 = W := by rw [hlx 10 (by omega) (by omega) (by omega)]; exact l10
  have hlt : ∀ y, y < out → σ.mem y = σ0.mem y := fun y hy => hB y (fun k hk i hi => by
    have := Nat.zero_le (k*W); omega)
  refine IEnds.setI (IPR.addN (IPR.var m5) (IPR.mulN (IPR.var hl11) (IPR.var m10)
    (cS (j*W) (by omega))) (cS (out+j*W) (by omega))) (by simp [Expr.cost])
    fun σ2 e12 f2 mm2 => ?_
  have c2 : σ2.loc 2 = hdr := by rw [f2 2 (by omega)]; exact m2
  have c3 : σ2.loc 3 = hl := by rw [f2 3 (by omega)]; exact m3
  have c13 : σ2.loc 13 ≠ 0 ∨ True := Or.inr trivial
  refine (h2q3s_copy (P := P) (d := d) (σ := σ2) (r := r) (sr := 2) (dr := 12) (nr := 3) (jr := 13)
    (S := hdr) (D := out+j*W) (n := hl) hS c2 e12 c3 (by omega) (by omega) (by omega)
    (fun i hi => ⟨by omega, hr (hsrc i hi)⟩) (Or.inl (by omega)) (by omega)).mono
    (by simp [Expr.cost]) ?_
  rintro σ' r' ⟨k1, k2, k3, k4, k5⟩
  have hmem : ∀ i < hl, σ2.mem (hdr+i) = σ0.mem (hdr+i) := fun i hi => by
    rw [mm2, hlt _ (by omega)]
  refine ⟨by rw [k1 11 (by omega), f2 11 (by omega)]; exact hl11, fun x h1 h2 h3 => ?_, hr.trans k4, ?_, ?_⟩
  · simp only [Function.update_apply, if_neg h1]
    rw [k1 x h3, f2 x h2]; exact hlx x h1 h2 h3
  · intro k hk i hi
    show σ'.mem _ = _ ∧ _
    by_cases hkj : k = j
    · subst hkj; rw [k2 i hi, hmem i hi]; exact ⟨rfl, k5 i hi⟩
    · obtain ⟨a1, a2⟩ := hA k (by omega) i hi
      have hkW : (k+1)*W ≤ j*W := Nat.mul_le_mul_right _ (by omega)
      refine ⟨?_, k4 a2⟩
      rw [k3 _ (Or.inl (by nlinarith)), mm2]; exact a1
  · intro y hy
    show σ'.mem y = _
    have hout : y < out+j*W ∨ out+j*W+hl ≤ y := by
      by_contra hcon
      exact hy j (by omega) (y - (out+j*W)) (by omega) (by omega)
    rw [k3 y hout, mm2]
    exact hB y (fun k hk i hi => hy k (by omega) i hi)

theorem h2q3nlp_hdr (hS : Std lim) {R W out hdr hl : ℕ} {σ : State} {r : Set ℤ}
    (l2 : σ.loc 2 = hdr) (l3 : σ.loc 3 = hl) (l5 : σ.loc 5 = out) (l7 : σ.loc 7 = R)
    (l10 : σ.loc 10 = W) (hhl : hl ≤ W) (hh : hdr + hl ≤ out) (hsp : out + R*W ≤ lim.space)
    (hRw : (R : ℤ) ≤ lim.word) (hsrc : ∀ i < hl, ((hdr+i : ℕ) : ℤ) ∈ r) :
    IEnds lim P d h2q3nlpHdr σ r (R*(40*hl+60)+10) fun σ' r' =>
      h2q3nlpHI R W out hdr hl σ r R σ' r' := by
  unfold h2q3nlpHdr
  refine IEnds.for (fun j σ1 r1 => h2q3nlpHI R W out hdr hl σ r j σ1 r1) R (40*hl+50)
    ?_ ?_ ?_ ?_ hRw (by simp [Expr.cost]; nlinarith)
  · refine ⟨fun x h1 h2 h3 => ?_, subset_rfl, fun k hk => by omega, fun y _ => rfl⟩
    simp only [Function.update_apply, if_neg h1]
  · intro j σ1 r1 hj hl11 hI
    exact h2q3nlp_hdr_round hS l2 l3 l5 l10 hhl hh hsp hsrc hj hl11 hI
  · intro σ1 r1 hl11 hI
    exact hI
  · intro j σ1 r1 hj hl11 hI
    have : σ1.loc 7 = R := by rw [hI.1 7 (by omega) (by omega) (by omega)]; exact l7
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩

end HH

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library `prod` (h2q3nlp_): the columns stage
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section AA

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
theorem h2q3nlp_arun (hS : Std lim) {hw : List ℤ} {ls : List (List (List ℤ))}
    {F tab hdr hl iw out W R : ℕ} {ptrf : ℕ → ℕ} {μ : ℕ → ℤ} {r : Set ℤ} {σ : State}
    (l0 : σ.loc 0 = F) (l1 : σ.loc 1 = tab) (l2 : σ.loc 2 = hdr) (l3 : σ.loc 3 = hl)
    (l4 : σ.loc 4 = iw) (l5 : σ.loc 5 = out) (l7 : σ.loc 7 = R) (hm : σ.mem = μ)
    (hwl : hw.length = hl) (hF : ls.length = F) (hW : W = hl + F*iw) (hR : R = h2q3nlkRs ls)
    (hRpos : 0 < R) (hits : ∀ l ∈ ls, ∀ it ∈ l, it.length = iw) (hpos : ∀ l ∈ ls, 0 < l.length)
    (hsh : Seg μ hdr hw) (hdl : ∀ i < hl, ((hdr+i : ℕ) : ℤ) ∈ r) (hhh : hdr + hl ≤ out)
    (hsp : out + R*W ≤ lim.space) (hRw : (R : ℤ) ≤ lim.word) (hFw : (F : ℤ) ≤ lim.word)
    (tabm : ∀ f < F, μ (tab+f*2) = ptrf f ∧ μ (tab+f*2+1) = (ls.getD f []).length ∧
      ((tab+f*2 : ℕ) : ℤ) ∈ r ∧ ((tab+f*2+1 : ℕ) : ℤ) ∈ r ∧ tab+f*2+1 < out)
    (srcm : ∀ f < F, ∀ a < (ls.getD f []).length, ∀ w < iw, ptrf f + a*iw + w < out ∧
      ((ptrf f + a*iw + w : ℕ) : ℤ) ∈ r ∧ μ (ptrf f + a*iw + w) = h2q3nlpV ls f a w) :
    IEnds lim P d (.set 10 (v 3 +' (v 0 *' v 4)) ;; h2q3nlpHdr ;; .set 19 (k 1) ;; h2q3nlpF) σ r
      ((R*(40*hl+60)+10) + (F*((60*R+90)*iw+70)+10) + 60) fun σ' r' =>
      σ'.loc 7 = R ∧ SameOutside μ σ'.mem out (R*W) ∧ r ⊆ r' ∧ oracleLightDenseSpan r' out (R*W) ∧
        Seg σ'.mem out (h2Q3NProd hw ls).flatten := by
  have hsw := hS.space_le
  have hw100 := hS.const_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hWR : W ≤ R*W := Nat.le_mul_of_pos_left _ hRpos
  have hFiw : F*iw ≤ W := by omega
  have hhlW : hl ≤ W := by omega
  refine IEnds.setI (IPR.addN (IPR.var l3) (IPR.mulN (IPR.var l0) (IPR.var l4)
    (cS (F*iw) (by omega))) (cS (hl + F*iw) (by omega))) (by simp [Expr.cost])
    fun σ1 e10 f1 m1 => ?_
  have c2 : σ1.loc 2 = hdr := by rw [f1 2 (by omega)]; exact l2
  have c3 : σ1.loc 3 = hl := by rw [f1 3 (by omega)]; exact l3
  have c5 : σ1.loc 5 = out := by rw [f1 5 (by omega)]; exact l5
  have c7 : σ1.loc 7 = R := by rw [f1 7 (by omega)]; exact l7
  have c10 : σ1.loc 10 = W := by rw [e10, hW]
  refine IEnds.thenI (R*(40*hl+60)+10) (h2q3nlp_hdr (P := P) (d := d) hS (σ := σ1) (r := r)
    c2 c3 c5 c7 c10 hhlW hhh hsp hRw hdl) (by simp [Expr.cost]; omega) ?_
  rintro σ2 r2 ⟨h1, h2, hH, hB⟩
  have hlt : ∀ y, y < out → σ2.mem y = μ y := fun y hy => by
    rw [hB y (fun k hk i hi => by have := Nat.zero_le (k*W); omega), m1, hm]
  have hH' : ∀ k < R, ∀ i < hl, σ2.mem (out+k*W+i) = μ (hdr+i) ∧
      ((out+k*W+i : ℕ) : ℤ) ∈ r2 := fun k hk i hi => by
    obtain ⟨a1, a2⟩ := hH k hk i hi
    exact ⟨by rw [a1, m1, hm], a2⟩
  refine IEnds.setI (IPR.const (n := 1) (by omega)) (by simp [Expr.cost]; omega) fun σ3 e19 f3 m3 => ?_
  have g : ∀ x, x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 19 → σ3.loc x = σ.loc x :=
    fun x a b c' dd e => by rw [f3 x e, h1 x b c' dd, f1 x a]
  have E : h2q3nlpEnv lim σ3 r2 ls F tab hl iw out W R ptrf :=
    { l0 := by rw [g 0 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l0
      l1 := by rw [g 1 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l1
      l3 := by rw [g 3 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l3
      l4 := by rw [g 4 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l4
      l5 := by rw [g 5 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l5
      l7 := by rw [g 7 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l7
      l10 := by rw [f3 10 (by omega), h1 10 (by omega) (by omega) (by omega)]; exact c10
      hF := hF, hW := hW, hR := hR, hRpos := hRpos, hRw := hRw, hFw := hFw, hsp := hsp
      tabm := fun f hf => by
        obtain ⟨t1, t2, t3, t4, t5⟩ := tabm f hf
        exact ⟨by rw [m3, hlt _ (by omega)]; exact t1, by rw [m3, hlt _ (by omega)]; exact t2,
          h2 t3, h2 t4, t5⟩
      srcm := fun f hf a ha w hw => by
        obtain ⟨s1, s2, s3⟩ := srcm f hf a ha w hw
        exact ⟨s1, h2 s2, by rw [m3, hlt _ s1]; exact s3⟩ }
  refine (h2q3nlp_floop hS E e19).mono (by simp [Expr.cost]; omega) ?_
  rintro σ4 r4 ⟨q1, q2, q3, q4⟩
  have hcol : ∀ f w, f < F → w < iw → hl + f*iw + w < W := fun f w hf hw => by
    have := Nat.mul_le_mul_right iw (Nat.succ_le_of_lt hf); rw [hW]; nlinarith
  have hH4 : ∀ k < R, ∀ i < hl, σ4.mem (out+k*W+i) = μ (hdr+i) ∧
      ((out+k*W+i : ℕ) : ℤ) ∈ r4 := fun k hk i hi => by
    obtain ⟨a1, a2⟩ := hH' k hk i hi
    refine ⟨?_, q2 a2⟩
    rw [q4 _ (fun k' hk' f' hf' w' hw' => h2q3nlp_cell_ne (by omega) (hcol f' w' hf' hw')
      (by have := Nat.zero_le (f'*iw); omega)), m3]
    exact a1
  have hfr : ∀ y, (y < out ∨ out + R*W ≤ y) → σ4.mem y = μ y := fun y hy => by
    rw [q4 y (fun k' hk' f' hf' w' hw' => by
      have : k'*W + W ≤ R*W := by nlinarith
      have := hcol f' w' hf' hw'
      omega), m3, hB y (fun k hk i hi => by
        have : k*W + W ≤ R*W := by nlinarith
        omega), m1, hm]
  have hcells := h2q3nlp_cells (hw := hw) (ls := ls) (μ := μ) (ν := σ4.mem) (r' := r4) hwl hF hW hR hits
    hpos hsh hH4 q3
  obtain ⟨z1, z2, z3⟩ := h2q3nlp_final (hw := hw) (ls := ls) (μ := μ) (ν := σ4.mem) (r' := r4) hwl hF hW hR hits
    hpos hcells hfr
  refine ⟨by rw [q1 7 (by omega), g 7 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l7,
    z1, h2.trans q2 |> fun h => ?_, z2, z3⟩
  exact fun x hx => q2 (h2 hx)

end AA

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library `prod` (h2q3nlp_): the nonempty case
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section CC

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3nlp_rs_take_le {ls : List (List (List ℤ))} (h : 0 < h2q3nlkRs ls) (j : ℕ) :
    h2q3nlkRs (ls.take j) ≤ h2q3nlkRs ls := by
  have e : h2q3nlkRs ls = h2q3nlkRs (ls.take j) * h2q3nlkRs (ls.drop j) := by
    conv_lhs => rw [← List.take_append_drop j ls]
    simp [h2q3nlkRs, List.prod_append]
  have hd : 0 < h2q3nlkRs (ls.drop j) := by
    rcases Nat.eq_zero_or_pos (h2q3nlkRs (ls.drop j)) with h0 | h0
    · rw [h0] at e; omega
    · exact h0
  rw [e]; exact Nat.le_mul_of_pos_right _ hd

set_option maxHeartbeats 2000000 in
theorem h2q3nlp_case0 (hS : Std lim) {hw : List ℤ} {ls : List (List (List ℤ))}
    {F tab hdr hl iw out W R : ℕ} {ptrf : ℕ → ℕ} {μ : ℕ → ℤ} {r : Set ℤ} {σ : State} {T : ℕ}
    (l0 : σ.loc 0 = F) (l1 : σ.loc 1 = tab) (l2 : σ.loc 2 = hdr) (l3 : σ.loc 3 = hl)
    (l4 : σ.loc 4 = iw) (l5 : σ.loc 5 = out) (l6 : σ.loc 6 = 0) (hm : σ.mem = μ)
    (hwl : hw.length = hl) (hF : ls.length = F) (hW : W = hl + F*iw) (hR : R = h2q3nlkRs ls)
    (hRpos : 0 < R) (hits : ∀ l ∈ ls, ∀ it ∈ l, it.length = iw) (hpos : ∀ l ∈ ls, 0 < l.length)
    (hsh : Seg μ hdr hw) (hdl : ∀ i < hl, ((hdr+i : ℕ) : ℤ) ∈ r) (hhh : hdr + hl ≤ out)
    (hsp : out + R*W ≤ lim.space) (hRw : (R : ℤ) ≤ lim.word) (hFw : (F : ℤ) ≤ lim.word)
    (tabm : ∀ f < F, μ (tab+f*2) = ptrf f ∧ μ (tab+f*2+1) = (ls.getD f []).length ∧
      ((tab+f*2 : ℕ) : ℤ) ∈ r ∧ ((tab+f*2+1 : ℕ) : ℤ) ∈ r ∧ tab+f*2+1 < out)
    (srcm : ∀ f < F, ∀ a < (ls.getD f []).length, ∀ w < iw, ptrf f + a*iw + w < out ∧
      ((ptrf f + a*iw + w : ℕ) : ℤ) ∈ r ∧ μ (ptrf f + a*iw + w) = h2q3nlpV ls f a w)
    (hT : (50*F+10) + ((R*(40*hl+60)+10) + (F*((60*R+90)*iw+70)+10) + 60) + 100 ≤ T) :
    IEnds lim P d (.set 7 (k 1 -' v 6) ;; h2q3nlpMul ;;
      .ite (v 6 =' k 0) (.set 10 (v 3 +' (v 0 *' v 4)) ;; h2q3nlpHdr ;; .set 19 (k 1) ;; h2q3nlpF)
        .skip ;; .set 0 (v 7)) σ r T fun σ' r' =>
      σ'.loc 0 = R ∧ SameOutside μ σ'.mem out (R*W) ∧ r ⊆ r' ∧ oracleLightDenseSpan r' out (R*W) ∧
        Seg σ'.mem out (h2Q3NProd hw ls).flatten := by
  have hsw := hS.space_le
  have hw100 := hS.const_le
  refine IEnds.setI (IPR.sub (IPR.const (n := 1) (by omega)) (IPR.var l6) (by norm_num; omega))
    (by simp [Expr.cost]; omega) fun σ3 e7 f3 m3 => ?_
  have e7' : σ3.loc 7 = ((1 : ℕ) : ℤ) := by simpa using e7
  have c0 : σ3.loc 0 = F := by rw [f3 0 (by omega)]; exact l0
  have c1 : σ3.loc 1 = tab := by rw [f3 1 (by omega)]; exact l1
  have hcn : h2q3nlpCnts σ3 r ls F tab lim := fun f hf => by
    obtain ⟨t1, t2, t3, t4, t5⟩ := tabm f hf
    exact ⟨by rw [m3, hm]; exact t2, t4, by omega⟩
  have hRle : ∀ j, h2q3nlkRs (ls.take j) ≤ R := fun j => by
    rw [hR]; exact h2q3nlp_rs_take_le (hR ▸ hRpos) j
  refine IEnds.thenI (50*F+10) (h2q3nlp_mul (P := P) (d := d) hS (σ := σ3) (r := r) (R0 := 1)
    c0 c1 e7' hF hFw hcn (fun j hj => by
      rw [Nat.one_mul]; exact le_trans (by exact_mod_cast hRle j) hRw)) (by simp [Expr.cost]; omega) ?_
  rintro σ4 r4 ⟨k1, k2, k3, k4⟩
  subst k3
  have hm4 : σ4.mem = μ := by rw [k2, m3, hm]
  have g : ∀ x, x ≠ 7 → x ≠ 8 → x ≠ 9 → σ4.loc x = σ.loc x := fun x a b c' => by
    rw [k1 x a b c', f3 x a]
  have e6 : σ4.loc 6 = 0 := by rw [g 6 (by omega) (by omega) (by omega)]; exact l6
  have k4' : σ4.loc 7 = R := by rw [k4, ← hR, Nat.one_mul]
  refine IEnds.iteI (Q₁ := fun σ' r' => σ'.loc 7 = (R : ℤ) ∧ SameOutside μ σ'.mem out (R*W) ∧
      r4 ⊆ r' ∧ oracleLightDenseSpan r' out (R*W) ∧ Seg σ'.mem out (h2Q3NProd hw ls).flatten)
    ((R*(40*hl+60)+10) + (F*((60*R+90)*iw+70)+10) + 60)
    (ICR.eq (IPR.var e6) (IPR.const (n := 0) (by omega))) (fun _ => ?_) (fun ht => ?_)
    (by simp [Cond.cost, Expr.cost]; omega) ?_
  · exact h2q3nlp_arun (P := P) (d := d) hS (σ := σ4) (r := r4) (ptrf := ptrf)
      (by rw [g 0 (by omega) (by omega) (by omega)]; exact l0)
      (by rw [g 1 (by omega) (by omega) (by omega)]; exact l1)
      (by rw [g 2 (by omega) (by omega) (by omega)]; exact l2)
      (by rw [g 3 (by omega) (by omega) (by omega)]; exact l3)
      (by rw [g 4 (by omega) (by omega) (by omega)]; exact l4)
      (by rw [g 5 (by omega) (by omega) (by omega)]; exact l5) k4' hm4 hwl hF hW hR hRpos hits hpos
      hsh hdl hhh hsp hRw hFw tabm srcm
  · exact absurd rfl ht
  · rintro σ5 r5 ⟨q1, q2, q3, q4, q5⟩
    refine IEnds.setLP (IPR.var q1) (by simp [Expr.cost]; omega) fun σ6 e0 f6 m6 => ?_
    refine ⟨e0, ?_, q3, q4, ?_⟩
    · rw [m6]; exact q2
    · rw [m6]; exact q5

end CC

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library `prod` (h2q3nlp_): the empty case
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section DD

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3nlp_prod_nil {hw : List ℤ} {ls : List (List (List ℤ))} (h : h2q3nlkRs ls = 0) :
    h2Q3NProd hw ls = [] := by
  rw [h2q3nlk_prod_hdr]
  have := h2q3nlk_prod_len ls
  rw [h] at this
  rw [List.length_eq_zero_iff.1 this]; rfl

theorem h2q3nlp_case1 (hS : Std lim) {hw : List ℤ} {ls : List (List (List ℤ))}
    {F tab out R : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} {σ : State} {T : ℕ} {W : ℕ}
    (l0 : σ.loc 0 = F) (l1 : σ.loc 1 = tab) (l6 : σ.loc 6 = 1) (hm : σ.mem = μ)
    (hF : ls.length = F) (hFw : (F : ℤ) ≤ lim.word) (hR : R = h2q3nlkRs ls) (hR0 : R = 0)
    (hcn : h2q3nlpCnts σ r ls F tab lim) (hT : (50*F+10) + 100 ≤ T) :
    IEnds lim P d (.set 7 (k 1 -' v 6) ;; h2q3nlpMul ;;
      .ite (v 6 =' k 0) (.set 10 (v 3 +' (v 0 *' v 4)) ;; h2q3nlpHdr ;; .set 19 (k 1) ;; h2q3nlpF)
        .skip ;; .set 0 (v 7)) σ r T fun σ' r' =>
      σ'.loc 0 = R ∧ SameOutside μ σ'.mem out (R*W) ∧ r ⊆ r' ∧ oracleLightDenseSpan r' out (R*W) ∧
        Seg σ'.mem out (h2Q3NProd hw ls).flatten := by
  have hw100 := hS.const_le
  refine IEnds.setI (IPR.sub (IPR.const (n := 1) (by omega)) (IPR.var l6)
    (by norm_num; omega)) (by simp [Expr.cost]; omega) fun σ3 e7 f3 m3 => ?_
  have e7' : σ3.loc 7 = ((0 : ℕ) : ℤ) := by rw [e7]; simp
  have c0 : σ3.loc 0 = F := by rw [f3 0 (by omega)]; exact l0
  have c1 : σ3.loc 1 = tab := by rw [f3 1 (by omega)]; exact l1
  have hcn3 : h2q3nlpCnts σ3 r ls F tab lim := fun f hf => by
    obtain ⟨a, b, c⟩ := hcn f hf
    exact ⟨by rw [m3]; exact a, b, c⟩
  refine IEnds.thenI (50*F+10) (h2q3nlp_mul (P := P) (d := d) hS (σ := σ3) (r := r) (R0 := 0)
    c0 c1 e7' hF hFw hcn3 (fun j hj => by simp; omega)) (by simp [Expr.cost]; omega) ?_
  rintro σ4 r4 ⟨k1, k2, k3, k4⟩
  subst k3
  have hm4 : σ4.mem = μ := by rw [k2, m3, hm]
  have e6 : σ4.loc 6 = 1 := by rw [k1 6 (by omega) (by omega) (by omega), f3 6 (by omega)]; exact l6
  have k4' : σ4.loc 7 = ((0 : ℕ) : ℤ) := by rw [k4]; simp
  have hnil := h2q3nlp_prod_nil (hw := hw) (hR ▸ hR0)
  have hQ : σ4.loc 7 = (R : ℤ) ∧ SameOutside μ σ4.mem out (R*W) ∧ r4 ⊆ r4 ∧
      oracleLightDenseSpan r4 out (R*W) ∧ Seg σ4.mem out (h2Q3NProd hw ls).flatten := by
    subst hR0
    refine ⟨by simpa using k4', fun y _ => by rw [hm4], subset_rfl, fun i h0 hi => by simp at hi; omega, ?_⟩
    rw [hnil]; intro i hi; simp at hi
  refine IEnds.iteI (Q₁ := fun σ' r' => σ'.loc 7 = (R : ℤ) ∧ SameOutside μ σ'.mem out (R*W) ∧
      r4 ⊆ r' ∧ oracleLightDenseSpan r' out (R*W) ∧ Seg σ'.mem out (h2Q3NProd hw ls).flatten)
    10 (ICR.eq (IPR.var e6) (IPR.const (n := 0) (by omega))) (fun ht => ?_) (fun ht => ?_)
    (by simp [Cond.cost, Expr.cost]; omega) ?_
  · exact absurd ht (by norm_num)
  · exact IEnds.skip hQ
  · rintro σ5 r5 ⟨q1, q2, q3, q4, q5⟩
    refine IEnds.setLP (IPR.var q1) (by simp [Expr.cost]; omega) fun σ6 e0 f6 m6 => ?_
    refine ⟨e0, ?_, q3, q4, ?_⟩
    · rw [m6]; exact q2
    · rw [m6]; exact q5

end DD

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library `prod` (h2q3nlp_): the top level and the leaf
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section MM

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3nlp_budget0 (R F hl iw : ℕ) (hR : 1 ≤ R) :
    2*(50*F+10) + 20 + ((R*(40*hl+60)+10) + (F*((60*R+90)*iw+70)+10) + 60) + 100 ≤
      300*(R*(hl+F*iw+1)+F+1) := by
  have h1 : F*iw ≤ R*(F*iw) := Nat.le_mul_of_pos_left _ hR
  have h2 : F ≤ R*F := Nat.le_mul_of_pos_left _ hR
  nlinarith

theorem h2q3nlp_rs_zero {ls : List (List (List ℤ))} {f : ℕ} (hf : f < ls.length)
    (h : (ls.getD f []).length = 0) : h2q3nlkRs ls = 0 := by
  have hg : ls.getD f [] = ls[f] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf]
  rw [hg] at h
  have : (0 : ℕ) ∈ ls.map List.length := List.mem_map.2 ⟨ls[f], List.getElem_mem hf, h⟩
  exact List.prod_eq_zero this

theorem h2q3nlp_rs_pos' {ls : List (List (List ℤ))} (h : ∀ l ∈ ls, 0 < l.length) :
    0 < h2q3nlkRs ls := by
  unfold h2q3nlkRs
  exact List.prod_pos (fun a ha => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
    exact h l hl)

set_option maxHeartbeats 4000000 in
theorem h2q3nlp_main (p : ℕ) (P : Program) (hP : P[p]? = some h2q3nlpBody) :
    H2Q3NProdL 300 p P := by
  intro lim d F tab hdr hl iw out hw items ptr μ r hS hd hwl hitl hptr hdt htab hseg hdh hhh hsp
    hword
  refine IMeets.of_body hP ?_
  have hsw := hS.space_le
  have hw100 := hS.const_le
  have hF : (List.ofFn items).length = F := by simp
  have hRs : h2q3nlkRs (List.ofFn items) = ∏ f, (items f).length := by
    unfold h2q3nlkRs
    rw [List.map_ofFn, List.prod_ofFn]
    rfl
  have hits : ∀ l ∈ List.ofFn items, ∀ it ∈ l, it.length = iw := fun l hl it hit => by
    obtain ⟨f, rfl⟩ := List.mem_ofFn.1 hl
    exact hitl f it hit
  have tabm := h2q3nlp_tabm items ptr (fun f => (hptr f).1) hdt htab
  have srcm := h2q3nlp_srcm items ptr hitl (fun f => ⟨(hptr f).2.1, (hptr f).2.2.1, (hptr f).2.2.2⟩)
  have hdl : ∀ i < hl, ((hdr+i : ℕ) : ℤ) ∈ r := fun i hi => h2q3m6_span_mem hdh i hi
  generalize hRv : (∏ f, (items f).length) = Rv at *
  generalize hls : List.ofFn items = ls at *
  have hRle : Rv ≤ Rv*(hl+F*iw+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hRw : (Rv : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : Rv ≤ Rv*(hl+F*iw+1)+F)) hword
  have hFw : (F : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : F ≤ Rv*(hl+F*iw+1)+F)) hword
  unfold h2q3nlpBody
  refine IEnds.setI (IPR.const (n := 0) (by omega)) (by simp [Expr.cost]; omega) fun σ1 e6 f1 m1 => ?_
  have l0 : σ1.loc 0 = F := by rw [f1 0 (by omega)]; rfl
  have l1 : σ1.loc 1 = tab := by rw [f1 1 (by omega)]; rfl
  have l2 : σ1.loc 2 = hdr := by rw [f1 2 (by omega)]; rfl
  have l3 : σ1.loc 3 = hl := by rw [f1 3 (by omega)]; rfl
  have l4 : σ1.loc 4 = iw := by rw [f1 4 (by omega)]; rfl
  have l5 : σ1.loc 5 = out := by rw [f1 5 (by omega)]; rfl
  have e6' : σ1.loc 6 = 0 := by simpa using e6
  have hm1 : σ1.mem = μ := m1
  have hcn : h2q3nlpCnts σ1 r ls F tab lim := fun f hf => by
    obtain ⟨t1, t2, t3, t4, t5⟩ := tabm f hf
    exact ⟨by rw [hm1]; exact t2, t4, by omega⟩
  refine IEnds.thenI (50*F+10) (h2q3nlp_zero (P := P) (d := d) hS l0 l1 e6' hFw hcn)
    (by simp [Expr.cost]; omega) ?_
  rintro σ2 r2 ⟨z1, z2, z3, z4⟩
  subst z3
  have hm2 : σ2.mem = μ := by rw [z2, hm1]
  have g : ∀ x, x ≠ 6 → x ≠ 8 → x ≠ 9 → σ2.loc x = σ1.loc x := z1
  rcases z4 with ⟨hz0, hall⟩ | ⟨hz1, f0, hf0, hlen0⟩
  · have hpos : ∀ l ∈ ls, 0 < l.length := fun l hl => by
      obtain ⟨f, hf, rfl⟩ := List.mem_iff_getElem.1 hl
      have := hall f (by omega)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf] using this
    have hRpos : 0 < Rv := hRs ▸ h2q3nlp_rs_pos' hpos
    refine (h2q3nlp_case0 (P := P) (d := d) hS (σ := σ2) (r := r2) (R := Rv) (W := hl+F*iw)
      (ptrf := h2q3nlpPtr ptr) (hw := hw) (ls := ls)
      (by rw [g 0 (by omega) (by omega) (by omega)]; exact l0)
      (by rw [g 1 (by omega) (by omega) (by omega)]; exact l1)
      (by rw [g 2 (by omega) (by omega) (by omega)]; exact l2)
      (by rw [g 3 (by omega) (by omega) (by omega)]; exact l3)
      (by rw [g 4 (by omega) (by omega) (by omega)]; exact l4)
      (by rw [g 5 (by omega) (by omega) (by omega)]; exact l5) hz0 hm2 hwl hF rfl hRs.symm hRpos
      hits hpos hseg hdl hhh hsp hRw hFw tabm srcm ?_)
    simp only [Expr.cost]
    have := h2q3nlp_budget0 Rv F hl iw hRpos
    omega
  · have hz : Rv = 0 := hRs ▸ h2q3nlp_rs_zero (by omega) hlen0
    have hcn2 : h2q3nlpCnts σ2 r2 ls F tab lim := fun f hf => by
      obtain ⟨a, b, c⟩ := hcn f hf
      exact ⟨by rw [z2]; exact a, b, c⟩
    refine (h2q3nlp_case1 (P := P) (d := d) hS (σ := σ2) (r := r2) (R := Rv) (W := hl+F*iw)
      (hw := hw) (ls := ls)
      (by rw [g 0 (by omega) (by omega) (by omega)]; exact l0)
      (by rw [g 1 (by omega) (by omega) (by omega)]; exact l1) hz1 hm2 hF hFw hRs.symm hz hcn2 ?_)
    simp only [Expr.cost]
    omega

def h2q3nlpLeaf : H2Q3NLeaf (H2Q3NProdL 300) where
  lib := [h2q3nlpBody]
  ent := 0
  spec P base hI := by
    have hP : P[base+0]? = some h2q3nlpBody := by simpa using hI 0 (by simp)
    exact h2q3nlp_main (base+0) P hP

/-- (leaf, M) The product writer. -/
theorem h2q3nlib_prod_done : stub_pi% @h2q3nlib_prod.stmt :=
  ⟨300, ⟨h2q3nlpLeaf⟩⟩

end MM

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `owners` / `select`: the kit, the stage and the composition

* `H2Q3NSKit.driver_spec`: the linked library meets the driver specification;
* `frontierH2Q3N_select_done : type_of% @frontierH2Q3N_select`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- All select parts with their constants. -/
structure H2Q3NSKit (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) where
  c3b : ℕ
  c7a : ℕ
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  X3b : H2Q3NSPart 1 (fun A _ => A.consts) (fun _ _ => True) (fun A P => H2Q3SConstSpec c3b A.toS P)
  X7a : H2Q3NSPart 2 (fun A => ![A.valid, A.ctx]) (fun A P => H2Q3SConstSpec c3b A.toS P)
    (fun A P => H2Q3SClassSpec C c7a A.toS P)
  X0 : H2Q3NSPart 1 (fun A _ => A.sort) (fun _ _ => True) (fun A P => H2Q3NSortSpec c0 A.sort P)
  X1 : H2Q3NSPart 1 (fun A _ => A.sglob) (fun _ _ => True) (H2Q3NSglobSpec C Q Nb M ε ps c1)
  X2 : H2Q3NSPart 1 (fun A _ => A.cdig) (fun _ _ => True) (H2Q3NCdigSpec C c2)
  X3 : H2Q3NSPart 1 (fun A _ => A.qunit) (fun _ _ => True) (H2Q3NQunitSpec C Q Nb M ε ps c3)
  X4 : H2Q3NSPart 1 (fun A _ => A.utest) (fun _ _ => True) (H2Q3NUtestSpec c4)
  X5 : H2Q3NSPart 1 (fun A _ => A.row)
    (fun A P => H2Q3SClassSpec C c7a A.toS P ∧ H2Q3NCdigSpec C c2 A P ∧
      H2Q3NQunitSpec C Q Nb M ε ps c3 A P ∧ H2Q3NUtestSpec c4 A P)
    (H2Q3NRowSpec C Q Nb M ε ps c5)
  X6 : H2Q3NSPart 1 (fun A _ => A.driver)
    (fun A P => H2Q3NSortSpec c0 A.sort P ∧ H2Q3NSglobSpec C Q Nb M ε ps c1 A P ∧
      H2Q3NRowSpec C Q Nb M ε ps c5 A P)
    (H2Q3NSDriverSpec C Q Nb M ε ps c6)


namespace H2Q3NSKit

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  (K : H2Q3NSKit C Q Nb M ε ps)

/-- Slot offsets of the nine libraries. -/
def o2 : ℕ := K.X3b.len
def o3 : ℕ := K.o2+K.X7a.len
def o4 : ℕ := K.o3+K.X0.len
def o5 : ℕ := K.o4+K.X1.len
def o6 : ℕ := K.o5+K.X2.len
def o7 : ℕ := K.o6+K.X3.len
def o8 : ℕ := K.o7+K.X4.len
def o9 : ℕ := K.o8+K.X5.len

/-- The address record of the library at `base`. -/
def addr (base : ℕ) : H2Q3NSAddr where
  consts := base+K.X3b.ent 0
  valid := base+K.o2+K.X7a.ent 0
  ctx := base+K.o2+K.X7a.ent 1
  sort := base+K.o3+K.X0.ent 0
  sglob := base+K.o4+K.X1.ent 0
  cdig := base+K.o5+K.X2.ent 0
  qunit := base+K.o6+K.X3.ent 0
  utest := base+K.o7+K.X4.ent 0
  row := base+K.o8+K.X5.ent 0
  driver := base+K.o9+K.X6.ent 0

/-- The linked library at `base`. -/
def lib (base : ℕ) : Program :=
  K.X3b.lib (K.addr base) ++ (K.X7a.lib (K.addr base) ++ (K.X0.lib (K.addr base) ++
    (K.X1.lib (K.addr base) ++ (K.X2.lib (K.addr base) ++ (K.X3.lib (K.addr base) ++
    (K.X4.lib (K.addr base) ++ (K.X5.lib (K.addr base) ++ K.X6.lib (K.addr base))))))))

/-- The linked library meets the driver specification. -/
theorem driver_spec {P : Program} {base : ℕ} (h : Installed P base (K.lib base)) :
    H2Q3NSDriverSpec C Q Nb M ε ps K.c6 (K.addr base) P := by
  set A := K.addr base with hA
  unfold lib at h
  obtain ⟨h3b, h⟩ := h2Q3S_installed_append h
  obtain ⟨h7a, h⟩ := h2Q3S_installed_append h
  obtain ⟨h0, h⟩ := h2Q3S_installed_append h
  obtain ⟨h1, h⟩ := h2Q3S_installed_append h
  obtain ⟨h2, h⟩ := h2Q3S_installed_append h
  obtain ⟨h3, h⟩ := h2Q3S_installed_append h
  obtain ⟨h4, h⟩ := h2Q3S_installed_append h
  obtain ⟨h5, h6⟩ := h2Q3S_installed_append h
  simp only [K.X3b.hlen, K.X7a.hlen, K.X0.hlen, K.X1.hlen, K.X2.hlen, K.X3.hlen, K.X4.hlen,
    K.X5.hlen] at h7a h0 h1 h2 h3 h4 h5 h6
  have g3b : H2Q3SConstSpec K.c3b A.toS P := K.X3b.spec A P base (fun i => by fin_cases i; rfl)
    h3b trivial
  have g7a : H2Q3SClassSpec C K.c7a A.toS P := K.X7a.spec A P (base+K.o2)
    (fun i => by fin_cases i <;> rfl) (h2Q3S_installed_eq (by simp only [o2]) h7a) g3b
  have g0 : H2Q3NSortSpec K.c0 A.sort P := K.X0.spec A P (base+K.o3)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o2, o3]; omega) h0) trivial
  have g1 : H2Q3NSglobSpec C Q Nb M ε ps K.c1 A P := K.X1.spec A P (base+K.o4)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o2, o3, o4]; omega) h1) trivial
  have g2 : H2Q3NCdigSpec C K.c2 A P := K.X2.spec A P (base+K.o5)
    (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5]; omega) h2) trivial
  have g3 : H2Q3NQunitSpec C Q Nb M ε ps K.c3 A P := K.X3.spec A P (base+K.o6)
    (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6]; omega) h3) trivial
  have g4 : H2Q3NUtestSpec K.c4 A P := K.X4.spec A P (base+K.o7)
    (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7]; omega) h4) trivial
  have g5 : H2Q3NRowSpec C Q Nb M ε ps K.c5 A P := K.X5.spec A P (base+K.o8)
    (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7, o8]; omega) h5) ⟨g7a, g2, g3, g4⟩
  exact K.X6.spec A P (base+K.o9) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7, o8, o9]; omega) h6) ⟨g0, g1, g5⟩

end H2Q3NSKit

/-! ## The select stage -/

set_option maxHeartbeats 4000000 in
def h2q3nselStage (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (K : H2Q3NSKit C Q Nb M ε ps) (K₁ N s k : ℕ)
    (hcost : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (kk : H2Q3NKObj C x hp), kk.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Regular N (foldedScratchOracleTask.pars x) →
      h2Q3NSelWork kk mem ≤ K₁*(h2Env (foldedScratchOracleTask.pars x)+1))
    (hcap : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (kk : H2Q3NKObj C x hp), kk.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Q3NSelWork kk mem ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3NSelCells kk mem ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      5^(h2QSites x hp+1) ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      (0 < kk.o.T → h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) kk.o.L ≤
        polyBound s k (foldedScratchOracleTask.pars x)) ∧
      (x.n+h2QSites x hp+2)^2 ≤ polyBound s k (foldedScratchOracleTask.pars x)) :
    H2QStage (H2Q3NKeys C Q Nb M ε ps) (H2Q3NSel C Q Nb M ε ps) where
  lib := K.lib
  entry := K.o9+K.X6.ent 0
  K := K.c6*(K₁+1)
  N := N
  g pars := K.c6*(polyBound s k pars+1)
  need pars := ⟨polyBound (s+7) k pars, polyBound (s+7) k pars, 9⟩
  need_poly := ⟨s+7, k, fun pars => ⟨le_rfl, le_rfl, by
    show 9 ≤ polyBound (s+7) k pars
    have := h2Q3S_polyBound_ge (s+7) k pars
    have h7 : 2^7 ≤ 2^(s+7) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega⟩⟩
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨kk, rfl, rfl, hRec⟩ := h2q3nsel_keys_iff.mp hPre
    obtain ⟨hWk, hCl, h5, hOW, hNS⟩ := hcap lim x hp hn source plan b hb mem live kk hRec
    have hW := hNeed.word
    have hC := hNeed.cells
    have hSp := hNeed.space
    have hD := hNeed.depth
    simp only at hW hC hD
    set pars := foldedScratchOracleTask.pars x with hpars
    have hle := h2Q3S_polyBound_le s k pars
    have h2s := h2Q3S_polyBound_ge (s+7) k pars
    have h27 : 2^7 ≤ 2^(s+7) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hstd : Std lim := ⟨hSp, by
      have : ((100 : ℕ) : ℤ) ≤ ((polyBound (s+7) k pars : ℕ) : ℤ) := by exact_mod_cast (by omega)
      push_cast at this
      linarith⟩
    have hwd : ∀ n : ℕ, n ≤ polyBound s k pars → (n : ℤ) ≤ lim.word := by
      intro n hn'
      have : (n : ℤ) ≤ ((polyBound (s+7) k pars : ℕ) : ℤ) := by exact_mod_cast hn'.trans hle
      linarith
    obtain ⟨body,hbody,out,t,live',r',ht,hexec,hret,hfr,hcells,hrec,hlive,hkeep,hVals⟩ :=
      K.driver_spec hInst lim d x hp hn source plan b hb mem live kk hRec hstd (by omega)
        (by have := hCl.trans hle; omega) (hwd _ h5) (fun hT => hwd _ (hOW hT)) (hwd _ hNS)
    have hc2 := hCl.trans hle
    refine ⟨body, ?_, out, t, live', r', r'+7, ?_, hexec, hret, hfr, by omega,
      (show r'+7 ≤ kk.fr₁+polyBound (s+7) k pars by omega), hrec, hlive, hkeep, hVals⟩
    · simpa [H2Q3NSKit.addr, Nat.add_assoc] using hbody
    · unfold h2Clock
      split_ifs with hRg
      · have hWk' : h2Q3NSelWork kk mem ≤ K₁*(h2Env pars+1) :=
          hcost lim x hp hn source plan b hb mem live kk hRec hRg
        have h2 := Nat.mul_le_mul_left K.c6 (Nat.add_le_add_right hWk' 1)
        rw [Nat.add_zero]
        have h4 : K.c6*(K₁*(h2Env pars+1)+1) ≤ K.c6*(K₁+1)*(h2Env pars+1) := by
          rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left; nlinarith
        omega
      · beta_reduce
        have h2 := Nat.mul_le_mul_left K.c6 (Nat.add_le_add_right hWk 1)
        have h3 := Nat.le_add_left (K.c6*(polyBound s k pars+1)) (K.c6*(K₁+1)*(h2Env pars+1))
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
# H2 / Q3, owners select S3 `qunit`: the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5
  APSP.PriceCertificate

noncomputable section

theorem h2q3ns3_seg_get {mem : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg mem a l) (i : ℕ)
    (hi : i < l.length) : mem (a+i) = l[i] := h i hi

set_option maxHeartbeats 4000000 in
theorem h2q3ns3_iends (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) {lim : Limits} {P : Program} {d : ℕ} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} (o : H2Q3NObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ) (z : Fin (h2QReqs x hp))
    (f : Fin o.F) (qa : ℕ) (hEnv : H2Q3NEnv C Q Nb M ε ps lim o mem live) (hS : Std lim)
    (hfr : o.fr₀ ≤ qa) (hsp : qa+2*h2QSites x hp ≤ lim.space) :
    IEnds lim P d h2q3ns3Leaf ⟨frame [(o.r₀ : ℤ),(z.val : ℤ),(f.val : ℤ),(qa : ℤ)], mem⟩ live
      (250*((h2QSites x hp+1)*(o.nmax+2)))
      (fun σ' r' => SameOutside mem σ'.mem qa (2*h2QSites x hp) ∧ live ⊆ r' ∧
        H2Q3NQAt ((o.G.fam (o.tau z)).U f) (o.G.qword (o.tau z) (o.D.query z) f) σ'.mem r'
          qa (qa+2*h2QSites x hp)) := by
  obtain ⟨hn, source, plan, b, hb, hRo⟩ := hEnv
  obtain ⟨hSeg0, hDense0, hr0fr, hBase, hPolAt, -, -, -, hNC⟩ := hRo
  obtain ⟨hfrd, hDA, hLn, hCat, hSh⟩ := hBase
  obtain ⟨hF0, hNat, -, -, -⟩ := hDA
  obtain ⟨ra, fra, dsc, geo, e, hSegR, hDenseR, -, hrdfr, -, hDNat, hGeo⟩ := hNat
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hDSeg, hDDense, hDle, -, -, -, -,
    -, hqwMem, -, -, -, -, -, -, -, -, -, -, -, hqwle, hqwDense⟩ := hDNat
  obtain ⟨L', nmax', partTab, pickTab, unitTab, hGSeg, hGDense, hGle, hGfam, hGpart, hGrows,
    hGunit, hGpick, hGp1, hGp2, hGk1, hGk2, hGu1, hGu2⟩ := hGeo
  obtain ⟨hShle, hShDense, -, -, hShAt⟩ := hSh
  have hSs : ∀ i, i < 9 → ((dsc+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hDDense i hi
  have hSg : ∀ i, i < 7 → ((geo+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hGDense i hi
  have hreq : z.val < h2QReqs x hp := z.isLt
  have hfF : f.val < o.F := f.isLt
  obtain ⟨τ0, hτ0⟩ : ∃ τ0 : Fin o.T, τ0 = o.G.pick (o.D.query z) := ⟨_, rfl⟩
  have hτm : mem (pickTab+z.val) = (τ0.val : ℤ) := by rw [hτ0]; exact hGpick z
  have hnm : nmax' = o.nmax := by
    have := ((hGfam τ0).2).symm.trans (hLn τ0).2
    exact this
  have hnmf : (o.G.fam τ0).nmax = o.nmax := (hLn τ0).2
  have hnle : ((o.G.fam τ0).U f).n ≤ o.nmax := hnmf ▸ (o.G.fam τ0).hn f
  obtain ⟨hrowlen, hrowj⟩ := hGrows τ0 f
  have hS_eq : h2q3ns3Sites mem (partTab+τ0.val*h2QSites x hp) f.val (h2QSites x hp) =
      h2MUnitSites (h2QSites x hp) (fun i => mem (partTab+τ0.val*h2QSites x hp+i)) f.val := rfl
  rw [← hS_eq] at hrowlen
  have hSlen : (h2q3ns3Sites mem (partTab+τ0.val*h2QSites x hp) f.val (h2QSites x hp)).length ≤
      h2QSites x hp := h2q3ns3_sites_len _ _ _ _
  have hrf : h2QReqs x hp*o.F ≥ z.val*o.F + f.val + 1 := by nlinarith
  have hAm : (z.val*o.F+f.val)*o.nmax + o.nmax ≤ h2QReqs x hp*o.F*o.nmax := by
    have := Nat.mul_le_mul_right o.nmax hrf
    nlinarith
  have hzs : (z.val+1)*h2QSites x hp ≤ h2QReqs x hp*h2QSites x hp :=
    Nat.mul_le_mul_right _ hreq
  have hts : (τ0.val+1)*h2QSites x hp ≤ o.T*h2QSites x hp := Nat.mul_le_mul_right _ τ0.isLt
  have hrowF : ∀ i < h2QSites x hp, partTab+τ0.val*h2QSites x hp+i < lim.space ∧
      ((partTab+τ0.val*h2QSites x hp+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have hlt := h2q3_idx_lt τ0.isLt hi
    refine ⟨by omega, ?_⟩
    have := h2q3m6_span_mem hGp2 (τ0.val*h2QSites x hp+i) hlt
    rwa [← Nat.add_assoc] at this
  have hqwF : ∀ i < h2QSites x hp, qwTab+z.val*h2QSites x hp+i < lim.space ∧
      ((qwTab+z.val*h2QSites x hp+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have hlt := h2q3_idx_lt hreq hi
    refine ⟨by omega, ?_⟩
    have := h2q3m6_span_mem hqwDense.1 (z.val*h2QSites x hp+i) hlt
    rwa [← Nat.add_assoc] at this
  have hts' : τ0.val*h2QSites x hp+h2QSites x hp ≤ o.T*h2QSites x hp := by
    have := hts; rw [Nat.succ_mul] at this; exact this
  have hzs' : z.val*h2QSites x hp+h2QSites x hp ≤ h2QReqs x hp*h2QSites x hp := by
    have := hzs; rw [Nat.succ_mul] at this; exact this
  have hdis1 : partTab+τ0.val*h2QSites x hp+h2QSites x hp ≤ qa := by omega
  have hdis2 : qwTab+z.val*h2QSites x hp+h2QSites x hp ≤ qa := by omega
  have hshF : ∀ j < (h2q3ns3Sites mem (partTab+τ0.val*h2QSites x hp) f.val (h2QSites x hp)).length,
      o.sh+(z.val*o.F+f.val)*o.nmax+j < lim.space ∧
      ((o.sh+(z.val*o.F+f.val)*o.nmax+j : ℕ) : ℤ) ∈ live := fun j hj => by
    have hjn : j < o.nmax := by omega
    refine ⟨by omega, ?_⟩
    have hlt : (z.val*o.F+f.val)*o.nmax+j < h2QReqs x hp*o.F*o.nmax := by omega
    have := h2q3m6_span_mem hShDense _ hlt
    rwa [← Nat.add_assoc] at this
  have hdis3 : o.sh+(z.val*o.F+f.val)*o.nmax+
      (h2q3ns3Sites mem (partTab+τ0.val*h2QSites x hp) f.val (h2QSites x hp)).length ≤ qa := by
    omega
  have hee : (z.val*o.F+f.val)*o.nmax = z.val*o.nmax*o.F+f.val*o.nmax := by ring
  have hzn : z.val*o.nmax ≤ z.val*o.nmax*o.F := Nat.le_mul_of_pos_right _ hF0
  have hbig : z.val*o.nmax ≤ lim.space ∧ z.val*o.nmax*o.F ≤ lim.space ∧ f.val*o.nmax ≤ lim.space ∧
      o.sh+(z.val*o.nmax*o.F+f.val*o.nmax) ≤ lim.space := by
    refine ⟨by omega, by omega, by omega, by omega⟩
  have hE := h2q3ns3_runE (P := P) (d := d) (z := z.val) (f := f.val)
    (qa := qa) (r0 := o.r₀) (rd := o.rd) (sh := o.sh) (dsc := dsc) (geo := geo)
    (sites := h2QSites x hp) (qwTab := qwTab) (partTab := partTab) (pickTab := pickTab)
    (nmax := o.nmax) (F := o.F) (τ := τ0.val) (μ := mem) (r := live) hS
    (by simpa using h2q3ns3_seg_get hSeg0 1 (by simp))
    (by simpa using h2q3ns3_seg_get hSeg0 3 (by simp))
    (by simpa using h2q3ns3_seg_get hSegR 2 (by simp))
    (by simpa using h2q3ns3_seg_get hSegR 3 (by simp))
    (by simpa using h2q3ns3_seg_get hDSeg 0 (by simp))
    (by simpa using h2q3ns3_seg_get hDSeg 7 (by simp))
    (by simpa using h2q3ns3_seg_get hGSeg 4 (by simp))
    (by simpa using h2q3ns3_seg_get hGSeg 5 (by simp))
    (by rw [← hnm]; simpa using h2q3ns3_seg_get hGSeg 3 (by simp))
    (by simpa using h2q3ns3_seg_get hGSeg 0 (by simp))
    (by exact_mod_cast hτm)
    (h2q3m6_span_mem hDense0 1 (by norm_num))
    (h2q3m6_span_mem hDense0 3 (by norm_num)) (h2q3m6_span_mem hDenseR 2 (by norm_num))
    (h2q3m6_span_mem hDenseR 3 (by norm_num)) (by simpa using hSs 0 (by norm_num))
    (hSs 7 (by norm_num)) (hSg 4 (by norm_num))
    (hSg 5 (by norm_num)) (hSg 3 (by norm_num))
    (by simpa using hSg 0 (by norm_num))
    (h2q3m6_span_mem hGk2 z.val hreq)
    (by omega) (by omega)
    hrowF hqwF hdis1 hdis2 hshF hdis3 hbig
  refine hE.mono le_rfl ?_
  rintro σ' r' ⟨hout, hr, hlet, hsh', hdense⟩
  subst hτ0
  rw [hrowlen] at hlet hsh' hdense
  have hn2 : ((o.G.fam (o.tau z)).U f).n ≤ h2QSites x hp := hrowlen ▸ hSlen
  refine ⟨fun y hy => hout y hy, hr, ⟨Nat.zero_le _, by omega,
    h2q3m6_span_of fun c hc => hdense c hc⟩, fun j => ?_, fun j dd => ?_⟩
  · obtain ⟨i, hi1, hi2, -⟩ := hrowj j
    rw [hi2 (o.D.query z)]
    have := hqwMem z (e.symm i)
    rw [Equiv.apply_symm_apply] at this
    rw [hlet j.val j.isLt, ← this]
    have hi1' : (h2q3ns3Sites mem (partTab+(o.G.pick (o.D.query z)).val*h2QSites x hp) f.val
        (h2QSites x hp))[j.val]? = some i.val := hi1
    have hg : (h2q3ns3Sites mem (partTab+(o.G.pick (o.D.query z)).val*h2QSites x hp) f.val
        (h2QSites x hp)).getD j.val 0 = i.val := by
      rw [List.getD_eq_getElem?_getD, hi1']; rfl
    rw [hg]
  · have := (hShAt z f).1 j dd
    rw [hsh' j.val j.isLt]
    exact this

/-- The select body: `r₀ := M[r₁+1]`, then the leaf. -/
def h2q3ns3Body : Stmt := .set 0 (M (v 0 +' k 1)) ;; h2q3ns3Leaf

theorem h2q3ns3_leaf_spec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (pr : ℕ) (P : Program) (hP : P[pr]? = some h2q3ns3Leaf) :
    H2Q3NQunitL C Q Nb M ε ps 250 pr P := by
  intro lim d x _ hp o mem live z f qa hEnv hS hd hfr hsp
  exact IMeets.of_body hP (h2q3ns3_iends C Q Nb M ε ps o mem live z f qa hEnv hS hfr hsp)

theorem h2q3ns3_spec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (A : H2Q3NSAddr) (P : Program)
    (hP : P[A.qunit]? = some h2q3ns3Body) : H2Q3NQunitSpec C Q Nb M ε ps 260 A P := by
  intro lim d x _ hp k mem live z f qa hEnv hS hd hfr hsp
  rcases k with ⟨o, ng, gdT, rOff, grp, gd, rl, rPtr, r₁, fr₁⟩
  obtain ⟨hn, source, plan, b, hb, hRec⟩ := hEnv
  obtain ⟨hRo, hr0r1, hSegK, hDenseK, hr1fr, -⟩ := hRec
  have hEnvO : H2Q3NEnv C Q Nb M ε ps lim o mem live := ⟨hn, source, plan, b, hb, hRo⟩
  have hm : mem (r₁+1) = (o.r₀ : ℤ) := by simpa using h2q3ns3_seg_get hSegK 1 (by simp)
  have hl : ((r₁+1 : ℕ) : ℤ) ∈ live := h2q3m6_span_mem hDenseK 1 (by norm_num)
  dsimp only at hr0r1 hr1fr hfr hsp ⊢
  have hX : 2 ≤ (h2QSites x hp+1)*(o.nmax+2) := by nlinarith [Nat.zero_le (h2QSites x hp), Nat.zero_le o.nmax]
  refine IMeets.of_body hP ?_
  unfold h2q3ns3Body
  refine h2q3m1_ld (a := r₁) hS (by simp [frame]) (by omega) hm hl (by omega) ?_
  have e : ({ (⟨frame [(r₁ : ℤ),(z.val : ℤ),(f.val : ℤ),(qa : ℤ)], mem⟩ : State) with
      loc := Function.update (frame [(r₁ : ℤ),(z.val : ℤ),(f.val : ℤ),(qa : ℤ)]) 0 (o.r₀ : ℤ) } :
      State) = ⟨frame [(o.r₀ : ℤ),(z.val : ℤ),(f.val : ℤ),(qa : ℤ)], mem⟩ := by
    show State.mk _ mem = State.mk _ mem
    congr 1
    funext i
    rcases i with _ | _ | _ | i <;> simp [frame, Function.update_apply]
  simp only [e]
  exact (h2q3ns3_iends C Q Nb M ε ps o mem live z f qa hEnvO hS (by omega) hsp).mono
    (by omega) (fun _ _ h => h)

def h2q3ns3Part (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) :
    H2Q3NSPart 1 (fun A _ => A.qunit) (fun _ _ => True) (H2Q3NQunitSpec C Q Nb M ε ps 260) where
  lib _ := [h2q3ns3Body]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _
    have hA : A.qunit = base := by simpa using hown 0
    have hP : P[A.qunit]? = some h2q3ns3Body := by
      rw [hA]; simpa using hinst 0 (by simp)
    exact h2q3ns3_spec C Q Nb M ε ps A P hP

/-- (S3, S) -/
theorem h2q3nsel_s3_qunit_done : stub_pi% @h2q3nsel_s3_qunit.stmt :=
  fun C Q Nb M ε ps => ⟨260, ⟨h2q3ns3Part C Q Nb M ε ps⟩⟩

def h2q3ns3LeafPart (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) : H2Q3NLeaf (H2Q3NQunitL C Q Nb M ε ps 250) where
  lib := [h2q3ns3Leaf]
  ent := 0
  spec P base hI := by
    have hP : P[base+0]? = some h2q3ns3Leaf := by simpa using hI 0 (by simp)
    exact h2q3ns3_leaf_spec C Q Nb M ε ps (base+0) P hP

/-- (leaf, S) -/
theorem h2q3nlib_qunit_done : stub_pi% @h2q3nlib_qunit.stmt :=
  fun C Q Nb M ε ps => ⟨250, ⟨h2q3ns3LeafPart C Q Nb M ε ps⟩⟩

end

end Frontier
end APSPResearch



end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P4 (`sets`): the callee wrappers (registers in, flag out)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr}

theorem h2q4_preds {c2 : ℕ} (hQ : H2Q3SPredSpec c2 A P) {E : H2q4SP} {σ : State} {r : Set ℤ}
    (hF : H2q4SFix E lim d) (hS : H2q4SEnv E σ r) :
    (∀ (p : E.Ac.Pre) (ω : Word E.U.n),
      IMeets lim P A.shaped (d+1) [(E.u : ℤ),(E.wi : ℤ),(p.val : ℤ),h2Q3SC ω] σ.mem r
        (c2*((E.U.n+1)*(E.U.L+2)))
        (fun ret μ' r' => ret = (if E.Ac.ShapedW E.ρ p ω then 1 else 0) ∧ μ' = σ.mem ∧ r ⊆ r')) ∧
    (∀ q b : Word E.U.n,
      IMeets lim P A.inc (d+1) [(E.u : ℤ),(E.wi : ℤ),h2Q3SC q,h2Q3SC b] σ.mem r
        (c2*((E.U.n+1)*(E.U.L+2)))
        (fun ret μ' r' => ret = (if E.U.Inc E.ρ q b then 1 else 0) ∧ μ' = σ.mem ∧ r ⊆ r')) ∧
    (∀ (p : E.Ac.Pre) (q b ω : Word E.U.n),
      IMeets lim P A.elig (d+1) [(E.u : ℤ),(E.wi : ℤ),(p.val : ℤ),h2Q3SC q,h2Q3SC b,h2Q3SC ω]
        σ.mem r (c2*((E.U.n+1)*(E.U.L+2)))
        (fun ret μ' r' => ret = (if E.Ac.Eligible p q (E.Ac.rawKey p b).1 ω then 1 else 0) ∧
          μ' = σ.mem ∧ r ⊆ r')) ∧
    (∀ (p : E.Ac.Pre) (ω k : Word E.U.n),
      IMeets lim P A.keyFits (d+1) [(E.u : ℤ),(E.wi : ℤ),(p.val : ℤ),h2Q3SC ω,h2Q3SC k] σ.mem r
        (c2*((E.U.n+1)*(E.U.L+2)))
        (fun ret μ' r' => ret = (if E.Ac.KeyFits E.ρ p ω (k, E.Ac.canonKey E.ρ) then 1 else 0) ∧
          μ' = σ.mem ∧ r ⊆ r')) ∧
    (∀ (p : E.Ac.Pre) (q ω : Word E.U.n),
      IMeets lim P A.route (d+1) [(E.u : ℤ),(E.wi : ℤ),(p.val : ℤ),h2Q3SC q,h2Q3SC ω] σ.mem r
        (c2*((E.U.n+1)*(E.U.L+2)))
        (fun ret μ' r' => ret = (if E.Ac.RouteOK E.ρ p q ω then 1 else 0) ∧ μ' = σ.mem ∧
          r ⊆ r')) := by
  have h1 := hF.ulim.1
  have h2 := hF.ulim.2.1
  have h3 := hF.ulim.2.2
  have h4 := hF.wi
  have h5 := hF.sp
  exact hQ lim (d+1) E.U E.Ac E.ρ σ.mem r E.u E.top E.wi ⟨h1, by omega, h3⟩ hS.ctx hF.bnd hS.wit hF.top
    (by omega)

theorem h2q4_pow_word (n L : ℕ) : ((5^(n+1) : ℕ) : ℤ) ≤ ((h2Q3SUnitWord n L : ℕ) : ℤ) := by
  unfold h2Q3SUnitWord
  have h1 : 1 ≤ (n+2)^(L+8) := Nat.one_le_pow _ _ (by omega)
  have h2 : 5^(n+1) ≤ 2^(14*n+10) := by
    calc 5^(n+1) ≤ 8^(n+1) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2^(3*(n+1)) := by rw [pow_mul]; norm_num
      _ ≤ 2^(14*n+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : 5^(n+1) ≤ (n+2)^(L+8) * 2^(14*n+10) := le_trans h2 (Nat.le_mul_of_pos_left _ h1)
  exact_mod_cast this

theorem h2q4_call_rank {c1 : ℕ} (hR : H2Q3SRankSpec c1 A P) {E : H2q4SP} {σ : State}
    {r : Set ℤ} (hF : H2q4SFix E lim d) (hS : H2q4SEnv E σ r) (kr x j : ℕ)
    (hk : σ.loc kr = j) (hj : j < 5^E.U.n) :
    IEnds lim P d (.call A.rank [v 4, v kr] x) σ r (4 + c1*(E.U.n+1)) fun σ' r' =>
      σ'.loc = Function.update σ.loc x (h2Q3RankCode E.U.n j : ℕ) ∧ σ'.mem = σ.mem ∧ r ⊆ r' := by
  have h1 := hF.ulim.1
  have h2 := hF.ulim.2.1
  have h3 := hF.ulim.2.2
  have hw := le_trans (h2q4_pow_word E.U.n E.U.L) h3
  have hp := hR lim (d+1) E.U.n j σ.mem r h1 (by omega) hw hj
  refine IEnds.call (vals := [(E.U.n : ℤ), (j : ℤ)]) hp ?_ ?_ ?_ (by omega)
    (by simp [Expr.cost]) ?_
  · intro e he; simp at he; rcases he with rfl | rfl <;> trivial
  · simp [Expr.val, hS.l4, hk]
  · intro e he; simp at he; rcases he with rfl | rfl <;> exact reads_reg rfl
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    subst h1 h2
    exact ⟨rfl, rfl, h3⟩


theorem h2q4_call_shaped {c2 : ℕ} (hQ : H2Q3SPredSpec c2 A P) {E : H2q4SP} {σ : State}
    {r : Set ℤ} (hF : H2q4SFix E lim d) (hS : H2q4SEnv E σ r) (wr x : ℕ) (ω : Word E.U.n)
    (hw : σ.loc wr = h2Q3SC ω) :
    IEnds lim P d (.call A.shaped [v 0, v 1, v 2, v wr] x) σ r
      (6 + c2*((E.U.n+1)*(E.U.L+2))) fun σ' r' =>
      σ'.loc = Function.update σ.loc x (if E.Ac.ShapedW E.ρ E.p ω then 1 else 0) ∧
        σ'.mem = σ.mem ∧ r ⊆ r' := by
  have h2 := hF.ulim.2.1
  refine IEnds.call (vals := [(E.u : ℤ),(E.wi : ℤ),(E.p.val : ℤ),h2Q3SC ω])
    (((h2q4_preds hQ hF hS).1 E.p ω).mono le_rfl fun _ _ _ h => h) ?_ ?_ ?_ (by omega)
    (by simp [Expr.cost]) ?_
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> trivial
  · simp [Expr.val, hS.l0, hS.l1, hS.l2, hw]
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> exact reads_reg rfl
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    subst h1 h2
    exact ⟨rfl, rfl, h3⟩

theorem h2q4_call_inc {c2 : ℕ} (hQ : H2Q3SPredSpec c2 A P) {E : H2q4SP} {σ : State}
    {r : Set ℤ} (hF : H2q4SFix E lim d) (hS : H2q4SEnv E σ r) (qr br x : ℕ) (q b : Word E.U.n)
    (hq : σ.loc qr = h2Q3SC q) (hb : σ.loc br = h2Q3SC b) :
    IEnds lim P d (.call A.inc [v 0, v 1, v qr, v br] x) σ r
      (6 + c2*((E.U.n+1)*(E.U.L+2))) fun σ' r' =>
      σ'.loc = Function.update σ.loc x (if E.U.Inc E.ρ q b then 1 else 0) ∧
        σ'.mem = σ.mem ∧ r ⊆ r' := by
  have h2 := hF.ulim.2.1
  refine IEnds.call (vals := [(E.u : ℤ),(E.wi : ℤ),h2Q3SC q,h2Q3SC b])
    (((h2q4_preds hQ hF hS).2.1 q b).mono le_rfl fun _ _ _ h => h) ?_ ?_ ?_ (by omega)
    (by simp [Expr.cost]) ?_
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> trivial
  · simp [Expr.val, hS.l0, hS.l1, hq, hb]
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> exact reads_reg rfl
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    subst h1 h2
    exact ⟨rfl, rfl, h3⟩

theorem h2q4_call_elig {c2 : ℕ} (hQ : H2Q3SPredSpec c2 A P) {E : H2q4SP} {σ : State}
    {r : Set ℤ} (hF : H2q4SFix E lim d) (hS : H2q4SEnv E σ r) (qr br wr x : ℕ)
    (q b ω : Word E.U.n) (hq : σ.loc qr = h2Q3SC q) (hb : σ.loc br = h2Q3SC b)
    (hw : σ.loc wr = h2Q3SC ω) :
    IEnds lim P d (.call A.elig [v 0, v 1, v 2, v qr, v br, v wr] x) σ r
      (8 + c2*((E.U.n+1)*(E.U.L+2))) fun σ' r' =>
      σ'.loc = Function.update σ.loc x
        (if E.Ac.Eligible E.p q (E.Ac.rawKey E.p b).1 ω then 1 else 0) ∧
        σ'.mem = σ.mem ∧ r ⊆ r' := by
  have h2 := hF.ulim.2.1
  refine IEnds.call (vals := [(E.u : ℤ),(E.wi : ℤ),(E.p.val : ℤ),h2Q3SC q,h2Q3SC b,h2Q3SC ω])
    (((h2q4_preds hQ hF hS).2.2.1 E.p q b ω).mono le_rfl fun _ _ _ h => h) ?_ ?_ ?_ (by omega)
    (by simp [Expr.cost]) ?_
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp [Expr.val, hS.l0, hS.l1, hS.l2, hq, hb, hw]
  · intro e he; simp at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    subst h1 h2
    exact ⟨rfl, rfl, h3⟩

theorem h2q4_call_keyFits {c2 : ℕ} (hQ : H2Q3SPredSpec c2 A P) {E : H2q4SP} {σ : State}
    {r : Set ℤ} (hF : H2q4SFix E lim d) (hS : H2q4SEnv E σ r) (wr kr x : ℕ)
    (ω k : Word E.U.n) (hw : σ.loc wr = h2Q3SC ω) (hk : σ.loc kr = h2Q3SC k) :
    IEnds lim P d (.call A.keyFits [v 0, v 1, v 2, v wr, v kr] x) σ r
      (7 + c2*((E.U.n+1)*(E.U.L+2))) fun σ' r' =>
      σ'.loc = Function.update σ.loc x
        (if E.Ac.KeyFits E.ρ E.p ω (k, E.Ac.canonKey E.ρ) then 1 else 0) ∧
        σ'.mem = σ.mem ∧ r ⊆ r' := by
  have h2 := hF.ulim.2.1
  refine IEnds.call (vals := [(E.u : ℤ),(E.wi : ℤ),(E.p.val : ℤ),h2Q3SC ω,h2Q3SC k])
    (((h2q4_preds hQ hF hS).2.2.2.1 E.p ω k).mono le_rfl fun _ _ _ h => h) ?_ ?_ ?_ (by omega)
    (by simp [Expr.cost]) ?_
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp [Expr.val, hS.l0, hS.l1, hS.l2, hw, hk]
  · intro e he; simp at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    subst h1 h2
    exact ⟨rfl, rfl, h3⟩

theorem h2q4_call_route {c2 : ℕ} (hQ : H2Q3SPredSpec c2 A P) {E : H2q4SP} {σ : State}
    {r : Set ℤ} (hF : H2q4SFix E lim d) (hS : H2q4SEnv E σ r) (qr wr x : ℕ)
    (q ω : Word E.U.n) (hq : σ.loc qr = h2Q3SC q) (hw : σ.loc wr = h2Q3SC ω) :
    IEnds lim P d (.call A.route [v 0, v 1, v 2, v qr, v wr] x) σ r
      (7 + c2*((E.U.n+1)*(E.U.L+2))) fun σ' r' =>
      σ'.loc = Function.update σ.loc x (if E.Ac.RouteOK E.ρ E.p q ω then 1 else 0) ∧
        σ'.mem = σ.mem ∧ r ⊆ r' := by
  have h2 := hF.ulim.2.1
  refine IEnds.call (vals := [(E.u : ℤ),(E.wi : ℤ),(E.p.val : ℤ),h2Q3SC q,h2Q3SC ω])
    (((h2q4_preds hQ hF hS).2.2.2.2 E.p q ω).mono le_rfl fun _ _ _ h => h) ?_ ?_ ?_ (by omega)
    (by simp [Expr.cost]) ?_
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp [Expr.val, hS.l0, hS.l1, hS.l2, hq, hw]
  · intro e he; simp at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    subst h1 h2
    exact ⟨rfl, rfl, h3⟩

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
# H2 / Q3, samples P4 (`sets`): the counting loop over the candidates
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- The counting body: load the candidate, run the predicate call `C`, add its flag. -/
def h2q4CntBody (C : Stmt) : Stmt :=
  .set 9 (M (v 12 +' v 8)) ;; C ;; .set 29 (v 29 +' v 10)

def h2q4CntLoop (C : Stmt) : Stmt := Stmt.for 8 (v 13) (h2q4CntBody C)

theorem h2q4_count_take {α : Type} (ws : List α) (f : α → Bool) (j : ℕ) (hj : j < ws.length) :
    (ws.take (j+1)).countP f = (ws.take j).countP f + (if f ws[j] then 1 else 0) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.countP_append]
  by_cases h : f ws[j] = true <;> simp [h, List.countP_cons]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q4CntLoop_iends {σ : State} {r : Set ℤ} {E : H2q4SP} {C : Stmt} (hS : H2q4SEnv E σ r)
    (hF : H2q4SFix E lim d) (ws : List (Word E.U.n)) (cp : ℕ) (f : Word E.U.n → Bool)
    (X : (ℕ → ℤ) → Prop) (Tc c0 : ℕ)
    (hws : h2q4Filled σ r cp (ws.map h2Q3SC)) (hsp : cp + ws.length ≤ lim.space)
    (h12 : σ.loc 12 = cp) (h13 : σ.loc 13 = ws.length) (h29 : σ.loc 29 = c0) (hX : X σ.loc)
    (hXs : ∀ l, X l → ∀ y, (y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 29) → ∀ z, X (Function.update l y z))
    (hcw : ((c0 + ws.length : ℕ) : ℤ) ≤ lim.word)
    (hC : ∀ ω ∈ ws, ∀ (σ' : State) (r' : Set ℤ), H2q4SEnv E σ' r' → X σ'.loc →
      σ'.loc 9 = h2Q3SC ω → IEnds lim P d C σ' r' Tc fun σ'' r'' =>
        σ''.loc = Function.update σ'.loc 10 (if f ω then 1 else 0) ∧ σ''.mem = σ'.mem ∧ r' ⊆ r'') :
    IEnds lim P d (h2q4CntLoop C) σ r (ws.length*(Tc+28)+6) fun σ' r' =>
      H2q4SEnv E σ' r' ∧ σ'.loc 29 = ((c0 + ws.countP f : ℕ) : ℤ) ∧
      (∀ y, y ≠ 8 → y ≠ 9 → y ≠ 10 → y ≠ 29 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r ⊆ r' := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have htop : E.top ≤ E.s := le_trans hF.top (by have := hF.wi; omega)
  have hwi := hF.wi
  have hlw : ((ws.length : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : ws.length ≤ c0 + ws.length)) hcw
  have hSi : ∀ (σ' : State) r' v, H2q4SEnv E σ' r' → H2q4SEnv E ⟨Function.update σ'.loc 8 v, σ'.mem⟩ r' := by
    intro σ' r' v h
    refine h.step htop hwi (fun y hy => ?_) (fun _ _ => rfl) subset_rfl
    simp [Function.update_of_ne (show y ≠ 8 by omega)]
  have hTT : ws.length*((v 13).cost+(Tc+20)+7)+(v 13).cost+5 ≤ ws.length*(Tc+28)+6 := by
    have : (v 13).cost = 1 := rfl
    rw [this]; nlinarith
  refine IEnds.for (i := 8) (hi := v 13) (body := h2q4CntBody C)
    (fun j σ' r' => H2q4SEnv E σ' r' ∧ X σ'.loc ∧ σ'.loc 12 = cp ∧ σ'.loc 13 = ws.length ∧
      σ'.loc 29 = ((c0 + (ws.take j).countP f : ℕ) : ℤ) ∧
      (∀ y, y ≠ 8 → y ≠ 9 → y ≠ 10 → y ≠ 29 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r ⊆ r')
    ws.length (Tc+20) ⟨hSi σ r 0 hS, hXs _ hX 8 (by simp) 0, by simp [h12], by simp [h13],
      by simp [h29], fun y h8 _ _ _ => by simp [Function.update_of_ne h8], rfl, subset_rfl⟩ ?_ ?_ ?_ hlw
    hTT
  · rintro j σ' r' hj hc ⟨a1, aX, a12, a13, a29, aF, am, ar⟩
    have hjw : j < ws.length := hj
    set ω := ws[j] with hω
    have hcode : σ'.mem (cp + j) = h2Q3SC ω := by
      have := hws.1 j (by simpa using hjw)
      rw [am]; simpa [hω] using this
    have hlive : ((cp + j : ℕ) : ℤ) ∈ r' := by
      have := hws.2 j (by omega) (by simpa using hjw)
      exact ar (by simpa using this)
    have hcpj : cp + j < lim.space := by omega
    have htn : ((cp : ℤ) + (j : ℤ)).toNat = cp + j := by omega
    have hmem : ω ∈ ws := List.getElem_mem hjw
    unfold h2q4CntBody
    refine IEnds.setAtThen' (h2Q3SC ω) ?_ ?_ ?_ (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, a12, hc, Limits.Addr]
      exact ⟨⟨trivial, trivial, by rw [abs_le]; constructor <;> omega⟩, by omega, by omega⟩
    · simp only [Expr.val, Op.eval, a12, hc, htn]
      exact hcode
    · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, a12, hc, htn]
      refine ⟨⟨trivial, trivial⟩, ?_⟩
      push_cast at hlive; exact hlive
    · have hS9 : H2q4SEnv E ⟨Function.update σ'.loc 9 (h2Q3SC ω), σ'.mem⟩ r' := by
        refine a1.step htop hwi (fun y hy => ?_) (fun _ _ => rfl) subset_rfl
        simp [Function.update_of_ne (show y ≠ 9 by omega)]
      refine IEnds.seq Tc (hC ω hmem _ r' hS9 (hXs _ aX 9 (by simp) _) (by simp)) ?_
        (by simp [Expr.cost])
      rintro σ3 r3 ⟨hl, hm, hr⟩
      have hl29 : σ3.loc 29 = σ'.loc 29 := by rw [hl]; simp
      have hl10 : σ3.loc 10 = if f ω then 1 else 0 := by rw [hl]; simp
      have hlt : σ3.loc 29 + σ3.loc 10 = ((c0 + (ws.take (j+1)).countP f : ℕ) : ℤ) := by
        rw [hl29, hl10, a29, h2q4_count_take ws f j hjw]
        split_ifs <;> simp <;> ring
      have hbnd : ((c0 + (ws.take (j+1)).countP f : ℕ) : ℤ) ≤ lim.word := by
        have h1 : (ws.take (j+1)).countP f ≤ ws.length :=
          le_trans List.countP_le_length (by simp)
        have h2 : c0 + (ws.take (j+1)).countP f ≤ c0 + ws.length := by omega
        exact le_trans (by exact_mod_cast h2) hcw
      refine IEnds.set ?_ (reads_reg rfl) (by simp [Expr.cost]) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval]
        refine ⟨trivial, trivial, ?_⟩
        rw [hlt, abs_of_nonneg (by positivity)]; exact hbnd
      · have hv : (v 29 +' v 10 : Expr).val σ3 = ((c0 + (ws.take (j+1)).countP f : ℕ) : ℤ) := by
          simp only [Expr.val, Op.eval]; exact hlt
        simp only [hv]
        have hl' : ∀ y, y ≠ 9 → y ≠ 10 → σ3.loc y = σ'.loc y := fun y h9 h10 => by
          rw [hl]; simp [Function.update_of_ne h9, Function.update_of_ne h10]
        have hm' : σ3.mem = σ'.mem := hm
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [Function.update_apply, hl' 8 (by omega) (by omega), hc]
        · refine a1.step htop hwi (fun y hy => ?_) (fun z _ => by simp [hm']) (hr)
          simp [Function.update_apply, hl' y (by omega) (by omega), show y ≠ 8 by omega,
            show y ≠ 29 by omega]
        · rw [hl]
          exact hXs _ (hXs _ (hXs _ (hXs _ aX 9 (by simp) _) 10 (by simp) _) 29 (by simp) _) 8
            (by simp) _
        · simp [Function.update_apply, hl' 12 (by omega) (by omega), a12]
        · simp [Function.update_apply, hl' 13 (by omega) (by omega), a13]
        · simp
        · intro y h8 h9 h10 h29
          simp [Function.update_apply, h8, h29, hl' y h9 h10, aF y h8 h9 h10 h29]
        · simp [hm', am]
        · exact ar.trans hr
  · rintro σ' r' hc ⟨a1, aX, a12, a13, a29, aF, am, ar⟩
    refine ⟨a1, ?_, fun y h8 h9 h10 h29' => aF y h8 h9 h10 h29', am, ar⟩
    rw [a29, List.take_of_length_le (le_of_eq rfl)]
  · rintro j σ' r' hj hc ⟨a1, aX, a12, a13, a29, aF, am, ar⟩
    exact ⟨trivial, by simpa [Expr.val] using a13, reads_reg rfl⟩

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
# H2 / Q3, samples P4 (`sets`): the program

Frame `[u, wi, p, s | n, L+3, N=5^n | i, j, code, flag, AD, candP, nC, rteP, covP, nR, q, -, nP, Z,
hitP, kxP, rxP, crP, krP, rrP, accP, b, cnt]` (registers `0..29`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- `n`, `L+3`, `N = 5^n`. -/
def h2q4Setup : Stmt :=
  .set 4 (M (v 0)) ;; .set 5 (M (v 0 +' k 2) +' k 3) ;; .set 7 (k 1) ;;
  Stmt.for 8 (v 4) (.set 7 (v 7 *' k 5)) ;; .set 6 (v 7)

/-- Phase 1: the candidates. -/
def h2q4Body1 (A : H2Q3SAddr) : Stmt :=
  .call A.rank [v 4, v 8] 9 ;; .call A.shaped [v 0, v 1, v 2, v 9] 10 ;;
  .ite (v 10 =' k 0) .skip (.store (v 11) (v 9) ;; .set 11 (v 11 +' k 1))

def h2q4Phase1 (A : H2Q3SAddr) : Stmt :=
  .set 11 (v 3 +' k 14) ;; .set 12 (v 11) ;; Stmt.for 8 (v 6) (h2q4Body1 A) ;;
  .set 13 (v 11 -' v 12) ;; .set 14 (v 11)

/-- Phase 2: the routes. -/
def h2q4Body2 (A : H2Q3SAddr) : Stmt :=
  .call A.rank [v 4, v 8] 9 ;; .set 10 (M (v 1 +' v 9 *' v 5)) ;;
  .ite (v 10 =' v 2) (.store (v 11) (v 9) ;; .set 11 (v 11 +' k 1)) .skip

def h2q4Phase2 (A : H2Q3SAddr) : Stmt :=
  Stmt.for 8 (v 6) (h2q4Body2 A) ;; .set 16 (v 11 -' v 14) ;; .set 15 (v 11)

/-- Phase 3: the cover pairs. -/
def h2q4Body3i (A : H2Q3SAddr) : Stmt :=
  .call A.rank [v 4, v 8] 9 ;; .call A.inc [v 0, v 1, v 17, v 9] 10 ;;
  .ite (v 10 =' k 0) .skip
    (.store (v 11) (v 17) ;; .store (v 11 +' k 1) (v 9) ;; .set 11 (v 11 +' k 2) ;;
      .set 19 (v 19 +' k 1))

def h2q4Body3o (A : H2Q3SAddr) : Stmt :=
  .set 17 (M (v 14 +' v 7)) ;; Stmt.for 8 (v 6) (h2q4Body3i A)

def h2q4Phase3 (A : H2Q3SAddr) : Stmt :=
  .set 19 (k 0) ;; Stmt.for 7 (v 16) (h2q4Body3o A)

/-- Phase 3c: a second copy of the routes, after the pair words. -/
def h2q4Phase3c : Stmt :=
  .set 20 (v 11) ;; Stmt.for 7 (v 16) (.set 17 (M (v 14 +' v 7)) ;; .store (v 11) (v 17) ;; .set 11 (v 11 +' k 1))

/-- A run of `v hr` zero words appended at `v 11`. -/
def h2q4Zero (hr : ℕ) : Stmt :=
  Stmt.for 7 (v hr) (.store (v 11) (k 0) ;; .set 11 (v 11 +' k 1))

/-- Phase 4: the hit flags (all zero), then the pointer of the cover counts. -/
def h2q4Phase4 : Stmt :=
  .set 21 (v 11) ;; h2q4Zero 19 ;; .set 22 (v 11)

/-- Phase 5: the counts over the candidates. -/
def h2q4Row5a (A : H2Q3SAddr) : Stmt :=
  .set 17 (M (v 15 +' v 7 +' v 7)) ;; .set 28 (M (v 15 +' v 7 +' v 7 +' k 1)) ;; .set 29 (k 0) ;;
  h2q4CntLoop (.call A.elig [v 0, v 1, v 2, v 17, v 28, v 9] 10) ;;
  .store (v 11) (v 29) ;; .set 11 (v 11 +' k 1)

def h2q4Row5b (A : H2Q3SAddr) : Stmt :=
  .call A.rank [v 4, v 7] 28 ;; .set 29 (k 0) ;;
  h2q4CntLoop (.call A.keyFits [v 0, v 1, v 2, v 9, v 28] 10) ;;
  .store (v 11) (v 29) ;; .set 11 (v 11 +' k 1)

def h2q4Row5c (A : H2Q3SAddr) : Stmt :=
  .set 17 (M (v 14 +' v 7)) ;; .set 29 (k 0) ;;
  h2q4CntLoop (.call A.route [v 0, v 1, v 2, v 17, v 9] 10) ;;
  .store (v 11) (v 29) ;; .set 11 (v 11 +' k 1)

def h2q4Phase5a (A : H2Q3SAddr) : Stmt :=
  Stmt.for 7 (v 19) (h2q4Row5a A) ;; .set 23 (v 11) ;; h2q4Zero 6 ;; .set 24 (v 11)

def h2q4Phase5b (A : H2Q3SAddr) : Stmt :=
  Stmt.for 7 (v 6) (h2q4Row5b A) ;; .set 25 (v 11) ;; h2q4Zero 16 ;; .set 26 (v 11)

def h2q4Phase5c (A : H2Q3SAddr) : Stmt :=
  Stmt.for 7 (v 16) (h2q4Row5c A) ;; .set 27 (v 11)

def h2q4Phase5 (A : H2Q3SAddr) : Stmt :=
  h2q4Phase5a A ;; h2q4Phase5b A ;; h2q4Phase5c A

/-- The header stores: register `y` at `s+j` for each `y` in the list. -/
def h2q4Hdr : List ℕ → ℕ → Stmt
  | [], _ => .skip
  | y :: ys, j => .store (v 3 +' k j) (v y) ;; h2q4Hdr ys (j+1)

/-- The header. -/
def h2q4Header : Stmt :=
  .set 18 (k 0) ;; h2q4Hdr [12, 13, 15, 19, 20, 16, 21, 22, 23, 24, 25, 26, 27, 18] 0

def h2q4Body (A : H2Q3SAddr) : Stmt :=
  h2q4Setup ;; h2q4Phase1 A ;; h2q4Phase2 A ;; h2q4Phase3 A ;; h2q4Phase3c ;; (h2q4Phase4 ;; h2q4Phase5 A) ;;
  h2q4Header

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P4 (`sets`): the pure lists of the workspace
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- The cover pairs of a route `q`: the bases `b` with `Inc ρ q b`. -/
def h2q4PairF {U : UnitSpec} (ρ : Fin (U.L+1) → ℕ) (q : Word U.n) : List (Word U.n × Word U.n) :=
  (allWords U.n).filterMap fun b => if U.Inc ρ q b then some (q, b) else none

theorem h2q4_flatMap_filter {α β : Type} (l : List α) (P : α → Prop) [DecidablePred P]
    (g : α → List β) :
    l.flatMap (fun q => if P q then g q else []) = (l.filter fun q => decide (P q)).flatMap g := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases h : P a <;> simp [List.flatMap_cons, List.filter_cons, h, ih]

theorem h2q4_covPairs_eq {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) :
    h2Q3SCovPairs A ρ p = (h2Q3SRoutes A p).flatMap (h2q4PairF ρ) := by
  unfold h2Q3SCovPairs h2Q3SRoutes
  rw [← h2q4_flatMap_filter (allWords U.n) (fun q => A.prefixIdx q = some p) (h2q4PairF ρ)]
  refine List.flatMap_congr fun q _ => ?_
  unfold h2q4PairF
  by_cases h : A.prefixIdx q = some p
  · simp [h]
  · simp [h]

theorem h2q4_pairF_length {U : UnitSpec} (ρ : Fin (U.L+1) → ℕ) (q : Word U.n) :
    (h2q4PairF ρ q).length ≤ 5^U.n := by
  unfold h2q4PairF
  exact le_trans (List.length_filterMap_le _ _) (by simp [length_allWords])

theorem h2q4_length_flatMap_le {α β : Type} (l : List α) (g : α → List β) (m : ℕ)
    (h : ∀ a ∈ l, (g a).length ≤ m) : (l.flatMap g).length ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    nlinarith

theorem h2q4_routes_len {U : UnitSpec} (A : UnitAct U) (p : A.Pre) :
    (h2Q3SRoutes A p).length ≤ 5^U.n := by
  unfold h2Q3SRoutes
  exact le_trans (List.length_filter_le _ _) (by simp [length_allWords])

theorem h2q4_cands_len {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) :
    (A.cands ρ p).length ≤ 5^U.n := by
  unfold UnitAct.cands
  exact le_trans (List.length_filter_le _ _) (by simp [length_allWords])

theorem h2q4_pairs_len {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) :
    (h2Q3SCovPairs A ρ p).length ≤ 5^U.n * 5^U.n := by
  rw [h2q4_covPairs_eq]
  refine le_trans (h2q4_length_flatMap_le _ _ (5^U.n) fun q _ => h2q4_pairF_length ρ q) ?_
  exact Nat.mul_le_mul_right _ (h2q4_routes_len A p)

/-- The workspace is large enough for all the regions. -/
theorem h2q4_cells (n nC nR nP : ℕ) (hC : nC ≤ 5^n) (hR : nR ≤ 5^n) (hP : nP ≤ 5^n*5^n) :
    14 + nC + nR + 2*nP + nP + nP + 5^n + 5^n + nR + nR + (nC + nP) ≤ h2Q3SWsCells n := by
  unfold h2Q3SWsCells
  have h25 : (25:ℕ)^n = 5^n*5^n := by rw [← mul_pow]; norm_num
  have h1 : 1 ≤ 5^n := Nat.one_le_pow _ _ (by norm_num)
  rw [h25]
  nlinarith

theorem h2q4_filter_map_ite {α β : Type} (l : List ℕ) (w : ℕ → α) (P : α → Prop) [DecidablePred P]
    (g : α → β) :
    ((l.map w).filter fun x => decide (P x)).map g =
      l.flatMap (fun k => if P (w k) then [g (w k)] else []) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases h : P (w a) <;> simp [List.flatMap_cons, List.filter_cons, h, ih]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: letters and digits of word codes
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

theorem nskLetter_lt (a : Ltr) : h2QLetter a < 5 := by
  rcases a with _ | ⟨x, y⟩
  · simp [h2QLetter]
  · cases x <;> cases y <;> simp [h2QLetter]

theorem nskLetter_zero (a : Ltr) : h2QLetter a = 0 ↔ a = none := by
  rcases a with _ | ⟨a, b⟩
  · simp [h2QLetter]
  · cases a <;> cases b <;> simp [h2QLetter]

theorem nskLetter_inj {a b : Ltr} (h : h2QLetter a = h2QLetter b) : a = b := by
  rcases a with _ | ⟨a, b'⟩ <;> rcases b with _ | ⟨c, d⟩ <;>
    (try cases a) <;> (try cases b') <;> (try cases c) <;> (try cases d) <;> simp_all [h2QLetter]

/-- Digit `i` of the code of a word is the letter code. -/
theorem nskCode_digit : ∀ {n : ℕ} (w : Word n) (i : Fin n),
    h2Q3WordCode w / 5^i.val % 5 = h2QLetter (w i)
  | 0, _, i => i.elim0
  | n+1, w, i => by
    have hc : h2Q3WordCode w = h2QLetter (w 0) + 5 * h2Q3WordCode (fun j : Fin n => w j.succ) := by
      unfold h2Q3WordCode
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    have hl := nskLetter_lt (w 0)
    rcases i with ⟨i, hi⟩
    cases i with
    | zero =>
      have e0 : (⟨0, hi⟩ : Fin (n+1)) = 0 := rfl
      rw [e0, hc]; simp only [Fin.val_zero, pow_zero, Nat.div_one]; omega
    | succ i =>
      have ih := nskCode_digit (fun j : Fin n => w j.succ) ⟨i, by omega⟩
      rw [hc, pow_succ, mul_comm (5^i) 5, ← Nat.div_div_eq_div_mul]
      have : (h2QLetter (w 0) + 5 * h2Q3WordCode (fun j : Fin n => w j.succ)) / 5 =
          h2Q3WordCode (fun j : Fin n => w j.succ) := by
        rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hl]; simp
      rw [this]; exact ih

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, A1: the Pascal ball table (math and code)

`wbA1Ball i j = Σ_{l ≤ j} C(i,l)`; the table `j ↦ wbA1Ball W j` is built in place by `W` rounds of
`new[j] = old[j]+old[j-1]` from the all-ones row.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

/-- The ball `Σ_{l ≤ j} C(i,l)`. -/
def wbA1Ball (i j : ℕ) : ℕ := ∑ l ∈ range (j+1), i.choose l

theorem wbA1Ball_zero_right (i : ℕ) : wbA1Ball i 0 = 1 := by simp [wbA1Ball]

theorem wbA1Ball_zero_left (j : ℕ) : wbA1Ball 0 j = 1 := by
  unfold wbA1Ball
  rw [Finset.sum_range_succ']
  simp [Nat.choose_zero_succ]

theorem wbA1Ball_succ (i j : ℕ) : wbA1Ball (i+1) (j+1) = wbA1Ball i (j+1)+wbA1Ball i j := by
  unfold wbA1Ball
  rw [Finset.sum_range_succ' (fun l => (i+1).choose l),
    Finset.sum_range_succ' (fun l => i.choose l) (j+1)]
  simp only [Nat.choose_succ_succ, Nat.succ_eq_add_one, Finset.sum_add_distrib, Nat.choose_zero_right]
  omega

theorem wbA1Ball_le (i j : ℕ) : wbA1Ball i j ≤ 2^i := by
  induction i generalizing j with
  | zero => rw [wbA1Ball_zero_left]; simp
  | succ i ih =>
    cases j with
    | zero => rw [wbA1Ball_zero_right]; exact Nat.one_le_two_pow
    | succ j =>
      rw [wbA1Ball_succ, pow_succ]
      have := ih (j+1); have := ih j
      omega

theorem wbA1Ball_eq_inner (W cap : ℕ) : wbA1Ball W cap = ∑ j ∈ range (cap+1), W.choose j := rfl

end

end Frontier
end APSPResearch

end
