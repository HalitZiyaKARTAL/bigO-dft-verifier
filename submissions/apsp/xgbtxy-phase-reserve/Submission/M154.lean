import Submission.M132
import Submission.M146
import Submission.M147
import Submission.M4
import Submission.M6
import Submission.M76
import Submission.M77
import Submission.M82

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: the subset test on `n`-bit masks (pure arithmetic)

`bitsSub n a b`: every bit `< n` of `a` is `≤` the same bit of `b`. The program doubles `a`, `b`
modulo `2^n` (top bit first); the top bit of `c` is `2^n ≤ c+c`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Every bit below `n` of `a` is at most the bit of `b`. -/
def osx2Sub (n a b : ℕ) : Prop := ∀ i < n, (a/2^i)%2 ≤ (b/2^i)%2

/-- The same, for the bits `≥ n-j`. -/
def osx2SubUp (n j a b : ℕ) : Prop := ∀ i, n-j ≤ i → i < n → (a/2^i)%2 ≤ (b/2^i)%2

theorem osx2SubUp_zero (n a b : ℕ) : osx2SubUp n 0 a b := fun i h1 h2 => by omega

theorem osx2SubUp_full (n a b : ℕ) : osx2SubUp n n a b ↔ osx2Sub n a b := by
  unfold osx2SubUp osx2Sub
  constructor
  · intro h i hi; exact h i (by omega) hi
  · intro h i _ hi; exact h i hi

/-- The doubled residue and its top bit. -/
theorem osx2_dbl (a n j : ℕ) (hj : j < n) :
    (a*2^j % 2^n)+(a*2^j % 2^n) = (a*2^(j+1) % 2^n) + (if 2^n ≤ (a*2^j % 2^n)+(a*2^j % 2^n) then 2^n else 0) ∧
    (2^n ≤ (a*2^j % 2^n)+(a*2^j % 2^n) ↔ (a / 2^(n-1-j)) % 2 = 1) := by
  have hM : 0 < 2^n := by positivity
  have hc : a*2^j % 2^n < 2^n := Nat.mod_lt _ hM
  have hmod : (a*2^(j+1) % 2^n) = ((a*2^j % 2^n)+(a*2^j % 2^n)) % 2^n := by
    rw [show a*2^(j+1) = a*2^j + a*2^j by ring, Nat.add_mod]
  have hbit : (a*2^j % 2^n) / 2^(n-1) = (a / 2^(n-1-j)) % 2 := by
    have h2 : 2^n = 2^(n-1) * 2 := by rw [← pow_succ]; congr 1; omega
    rw [h2, Nat.mod_mul_right_div_self]
    congr 1
    have h3 : 2^(n-1) = 2^(n-1-j) * 2^j := by rw [← pow_add]; congr 1; omega
    rw [h3, Nat.mul_div_mul_right _ _ (by positivity)]
  have h2 : 2^n = 2^(n-1) * 2 := by rw [← pow_succ]; congr 1; omega
  have hP : 0 < 2^(n-1) := by positivity
  have hdiv : (a*2^j % 2^n) / 2^(n-1) < 2 := by
    rw [Nat.div_lt_iff_lt_mul hP]; omega
  have hiff : 2^n ≤ (a*2^j % 2^n)+(a*2^j % 2^n) ↔ (a / 2^(n-1-j)) % 2 = 1 := by
    rw [← hbit]
    constructor
    · intro h
      have : 1 ≤ (a*2^j % 2^n) / 2^(n-1) := by
        rw [Nat.le_div_iff_mul_le hP]; omega
      omega
    · intro h
      have := (Nat.le_div_iff_mul_le hP).1 (by omega : 1 ≤ (a*2^j % 2^n) / 2^(n-1))
      omega
  refine ⟨?_, hiff⟩
  generalize a*2^j % 2^n = c at *
  by_cases h : 2^n ≤ c+c
  · rw [if_pos h, hmod, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [if_neg h, hmod, Nat.mod_eq_of_lt (by omega)]; rfl

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: the inline subset test loop

Registers `10 a, 11 b, 12 P2 = 2^n, 13 n, 14 i (counter), 15 ta, 16 tb, 17 ok, 18 ba, 19 bb`;
the caller sets `10..13` and `17 := 1`; after `n` iterations `17` is `1` iff `osx2Sub n a b`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def osx2SubBody : List Sm :=
  [.set 15 (v 10 +' v 10), .set 16 (v 11 +' v 11), .set 18 (k 0), .set 19 (k 0),
   .cset (.lt (v 12) (v 15 +' k 1)) 18 (k 1), .cset (.lt (v 12) (v 16 +' k 1)) 19 (k 1),
   .cset (.lt (v 19) (v 18)) 17 (k 0), .set 10 (v 15 -' (v 18 *' v 12)),
   .set 11 (v 16 -' (v 19 *' v 12))]

open Classical in
/-- The result of the subset test. -/
def osx2SubB (n a b : ℕ) : ℕ := if osx2Sub n a b then 1 else 0

theorem osx2SubUp_succ (n j a b : ℕ) (hj : j < n) :
    osx2SubUp n (j+1) a b ↔ osx2SubUp n j a b ∧ (a/2^(n-1-j))%2 ≤ (b/2^(n-1-j))%2 := by
  unfold osx2SubUp
  constructor
  · intro h
    exact ⟨fun i h1 h2 => h i (by omega) h2, h _ (by omega) (by omega)⟩
  · rintro ⟨h1, h2⟩ i hi hin
    by_cases e : i = n-1-j
    · subst e; exact h2
    · exact h1 i (by omega) hin

section

variable {lim : Limits} {P : Program} {d : ℕ}

open Classical in
theorem osx2_sub_iter (E : SmEnv) (n a b : ℕ) (ha : a < 2^n) (hb : b < 2^n) (s0 : SlSt)
    (h10 : s0.ρ 10 = a) (h11 : s0.ρ 11 = b) (h12 : s0.ρ 12 = 2^n) (h13 : s0.ρ 13 = n)
    (h17 : s0.ρ 17 = 1) :
    ∀ j ≤ n, ∀ s, s = smIter E osx2SubBody 14 s0 j →
      (s.ρ 10 = a*2^j % 2^n ∧ s.ρ 11 = b*2^j % 2^n ∧ s.ρ 12 = 2^n ∧ s.ρ 13 = n ∧ s.ρ 14 = j ∧
      s.ρ 17 = (if osx2SubUp n j a b then 1 else 0) ∧ s.μ = s0.μ ∧ s.r = s0.r) ∧
      (∀ x, x < 10 → s.ρ x = s0.ρ x) ∧ (∀ x, 20 ≤ x → s.ρ x = s0.ρ x) := by
  intro j
  induction j with
  | zero =>
    intro _ s hs
    subst hs
    simp [smIter, osx2SubUp_zero, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, h10, h11, h12, h13, h17,
      Function.update_apply]
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> (intro h; omega)
  | succ j ih =>
    intro hj s hs
    obtain ⟨⟨h0, h1, h2, h3, h4, h7, hm, hr⟩, hlo, hhi⟩ := ih (by omega) _ rfl
    subst hs
    simp only [smIter]
    generalize smIter E osx2SubBody 14 s0 j = s' at *
    have fr : ∀ x, (x < 10 ∨ 20 ≤ x) → (smRun E osx2SubBody s').ρ x = s'.ρ x := fun x hx =>
      smRun_ρ_ne E _ s' (by
        intro a ha
        simp only [osx2SubBody, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Sm.dest] <;> omega)
    obtain ⟨da, ta⟩ := osx2_dbl a n j (by omega)
    obtain ⟨db, tb⟩ := osx2_dbl b n j (by omega)
    have hs := osx2SubUp_succ n j a b (by omega)
    have hx : (a / 2^(n-1-j)) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hy : (b / 2^(n-1-j)) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
    rotate_left
    · simp only [Function.update_apply]; rw [if_neg (by omega), fr x (Or.inl hx), hlo x hx]
    · simp only [Function.update_apply]; rw [if_neg (by omega), fr x (Or.inr hx), hhi x hx]
    generalize a*2^j % 2^n = c at *
    generalize a*2^(j+1) % 2^n = c' at *
    generalize b*2^j % 2^n = e at *
    generalize b*2^(j+1) % 2^n = e' at *
    generalize (a / 2^(n-1-j)) % 2 = x at *
    generalize (b / 2^(n-1-j)) % 2 = y at *
    by_cases ca : 2^n ≤ c+c <;> by_cases cb : 2^n ≤ e+e <;> by_cases hU : osx2SubUp n j a b <;>
      by_cases hV : osx2SubUp n (j+1) a b
    all_goals (try simp only [ca, cb, if_true, if_false] at da db ta tb)
    all_goals (try simp only [hU, hV, true_and, false_and] at hs)
    all_goals (try simp only [true_iff, false_iff, iff_true, iff_false, not_le, not_lt,
      not_true_eq_false, not_false_eq_true] at ta tb hs)
    all_goals
      simp [smRun, osx2SubBody, Sm.step, slEv, Cn.b, Function.update_apply, h0, h1, h2, h3, h4, h7,
        hm, hr, ca, cb, hU, hV]
    all_goals (try omega)

theorem osx2_sub_ok (E : SmEnv) (B n a b j : ℕ) (hj : j < n) (hnB : 2^n*2+1 ≤ B) (s : SlSt)
    (h10 : s.ρ 10 = a*2^j % 2^n) (h11 : s.ρ 11 = b*2^j % 2^n) (h12 : s.ρ 12 = 2^n) :
    smOk E lim P d B osx2SubBody s := by
  have hc : a*2^j % 2^n < 2^n := Nat.mod_lt _ (by positivity)
  have he : b*2^j % 2^n < 2^n := Nat.mod_lt _ (by positivity)
  generalize a*2^j % 2^n = c at *
  generalize b*2^j % 2^n = e at *
  by_cases ca : 2^n ≤ c+c <;> by_cases cb : 2^n ≤ e+e
  all_goals
    simp [smOk, osx2SubBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, Function.update_apply, h10, h11,
      h12, ca, cb]
  all_goals (try omega)

theorem osx2_sub_cost (E : SmEnv) (s : SlSt) : smCost E osx2SubBody s = 46 := by
  simp [smCost, Sm.cost, Expr.cost, Cn.cost, osx2SubBody]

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
# shells X2: one pool element scanned (shared by `score` and `drop`)

Registers `0 mk, 3 n, 4 P2 = 2^n, 9 address`; the block loads `x := mem[reg 9]` into `20`, and runs
the subset test `mk ⊆ x` (registers `10..19`); the result is in `17`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def osx2ScanPre : List Sm :=
  [.ld 20 (v 9), .set 10 (v 0), .set 11 (v 20), .set 12 (v 4), .set 13 (v 3), .set 17 (k 1)]

section

variable {lim : Limits} {P : Program} {d : ℕ} (E : SmEnv)

theorem osx2_scan_pre_run (n mk x a : ℕ) (s : SlSt) (h0 : s.ρ 0 = mk) (h3 : s.ρ 3 = n)
    (h4 : s.ρ 4 = 2^n) (h9 : s.ρ 9 = a) (hx : (s.μ a).toNat = x) :
    let s0 := smRun E osx2ScanPre s
    s0.ρ 10 = mk ∧ s0.ρ 11 = x ∧ s0.ρ 12 = 2^n ∧ s0.ρ 13 = n ∧ s0.ρ 17 = 1 ∧ s0.ρ 20 = x ∧
      s0.μ = s.μ ∧ s0.r = s.r ∧ (∀ y, y < 10 → s0.ρ y = s.ρ y) := by
  intro s0
  simp only [s0, smRun, osx2ScanPre, Sm.step, slEv, h0, h3, h4, h9, hx, Function.update_apply]
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, fun y hy => ?_⟩
  simp [show y ≠ 17 by omega, show y ≠ 13 by omega, show y ≠ 12 by omega, show y ≠ 11 by omega,
    show y ≠ 10 by omega, show y ≠ 20 by omega]

theorem osx2_scan_run (n mk x a : ℕ) (hmk : mk < 2^n) (hx : x < 2^n) (s : SlSt)
    (h0 : s.ρ 0 = mk) (h3 : s.ρ 3 = n) (h4 : s.ρ 4 = 2^n) (h9 : s.ρ 9 = a)
    (hld : (s.μ a).toNat = x) :
    let t := smIter E osx2SubBody 14 (smRun E osx2ScanPre s) n
    t.ρ 17 = osx2SubB n mk x ∧ t.ρ 20 = x ∧ (∀ y, y < 10 → t.ρ y = s.ρ y) ∧ t.μ = s.μ ∧
      t.r = s.r := by
  intro t
  obtain ⟨a10, a11, a12, a13, a17, a20, am, ar, afr⟩ := osx2_scan_pre_run E n mk x a s h0 h3 h4 h9 hld
  obtain ⟨⟨b10, b11, b12, b13, b14, b17, bm, br⟩, blo, bhi⟩ :=
    osx2_sub_iter E n mk x hmk hx _ a10 a11 a12 a13 a17 n le_rfl _ rfl
  refine ⟨?_, ?_, fun y hy => ?_, ?_, ?_⟩
  · rw [b17]; unfold osx2SubB
    by_cases h : osx2Sub n mk x
    · rw [if_pos ((osx2SubUp_full _ _ _).2 h), if_pos h]
    · rw [if_neg (fun h' => h ((osx2SubUp_full _ _ _).1 h')), if_neg h]
  · rw [bhi 20 (by omega), a20]
  · rw [blo y hy, afr y hy]
  · rw [bm, am]
  · rw [br, ar]

theorem osx2_scan_conds (B n mk x a : ℕ) (hmk : mk < 2^n) (hx : x < 2^n) (hnB : 2^n*2+1 ≤ B)
    (s : SlSt) (h0 : s.ρ 0 = mk) (h3 : s.ρ 3 = n) (h4 : s.ρ 4 = 2^n) (h9 : s.ρ 9 = a)
    (hld : (s.μ a).toNat = x) (hsp : a < lim.space) (hr : (a : ℤ) ∈ s.r) (hpos : 0 ≤ s.μ a) :
    smOk E lim P d B osx2ScanPre s ∧
      (∀ k ≤ n, slRok (smIter E osx2SubBody 14 (smRun E osx2ScanPre s) k).ρ B (v 13) ∧
        slEv (smIter E osx2SubBody 14 (smRun E osx2ScanPre s) k).ρ (v 13) = n) ∧
      (∀ k < n, smOk E lim P d B osx2SubBody (smIter E osx2SubBody 14 (smRun E osx2ScanPre s) k)) := by
  obtain ⟨a10, a11, a12, a13, a17, a20, am, ar, afr⟩ := osx2_scan_pre_run E n mk x a s h0 h3 h4 h9 hld
  have hk : ∀ k ≤ n, (smIter E osx2SubBody 14 (smRun E osx2ScanPre s) k).ρ 10 = mk*2^k % 2^n ∧
      (smIter E osx2SubBody 14 (smRun E osx2ScanPre s) k).ρ 11 = x*2^k % 2^n ∧
      (smIter E osx2SubBody 14 (smRun E osx2ScanPre s) k).ρ 12 = 2^n ∧
      (smIter E osx2SubBody 14 (smRun E osx2ScanPre s) k).ρ 13 = n := fun k hk => by
    obtain ⟨⟨b10, b11, b12, b13, -⟩, -⟩ :=
      osx2_sub_iter E n mk x hmk hx _ a10 a11 a12 a13 a17 k hk _ rfl
    exact ⟨b10, b11, b12, b13⟩
  have hnb : n < 2^n := Nat.lt_two_pow_self
  refine ⟨?_, fun k hkn => ?_, fun k hkn => ?_⟩
  · simp only [osx2ScanPre, smOk, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, h0, h3, h4, h9,
      hld, hsp, hr, hpos, and_true, true_and, if_true, ite_true]
    omega
  · obtain ⟨-, -, -, h13⟩ := hk k hkn
    simp only [slRok, slEv, h13, and_self]
  · obtain ⟨h10, h11, h12, -⟩ := hk k hkn.le
    exact osx2_sub_ok E B n mk x k hkn hnB _ h10 h11 h12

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
# shells X2: the leaf `drop(mk, src, m, n, P2, dst, flag)`

Compacts `mem[src..src+m)` into `mem[dst..)`, keeping the `x` with `¬ mk ⊆ x` (all of them when
`flag = 1`); returns the number kept. `src = dst` (in place) or `src+m ≤ dst`.
Locals `0 mk, 1 src, 2 m, 3 n, 4 P2, 5 dst, 6 flag, 7 j, 8 newm, 9 address`, the scan block `10..20`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def osx2DropP0 : List Sm := [.set 8 (k 0)]
def osx2DropPre : List Sm := .set 9 (v 1 +' v 7) :: osx2ScanPre
def osx2DropPost : List Sm :=
  [.cset (.eq (v 6) (k 1)) 17 (k 0), .st (v 5 +' v 8) (v 20), .set 8 (v 8 +' (k 1 -' v 17))]
def osx2DropP1 : List Sm := [.set 0 (v 8)]

def osx2Drop : Stmt :=
  smStmt osx2DropP0 ;; (Stmt.for 7 (v 2) (smStmt osx2DropPre ;;
    (Stmt.for 14 (v 13) (smStmt osx2SubBody) ;; smStmt osx2DropPost)) ;; smStmt osx2DropP1)

/-- The model: memory and number kept after `j` elements. -/
def osx2DropSt (μ : ℕ → ℤ) (src dst mk n flag : ℕ) : ℕ → (ℕ → ℤ) × ℕ
  | 0 => (μ, 0)
  | j+1 =>
    let st := osx2DropSt μ src dst mk n flag j
    let x := (st.1 (src+j)).toNat
    (Function.update st.1 (dst+st.2) (x : ℤ),
      st.2 + (1 - (if flag = 1 then 0 else osx2SubB n mk x)))

theorem osx2DropSt_le (μ : ℕ → ℤ) (src dst mk n flag : ℕ) :
    ∀ j, (osx2DropSt μ src dst mk n flag j).2 ≤ j
  | 0 => by simp [osx2DropSt]
  | j+1 => by
      have := osx2DropSt_le μ src dst mk n flag j
      simp only [osx2DropSt]; omega

theorem osx2DropSt_flag (μ : ℕ → ℤ) (src dst mk n : ℕ) :
    ∀ j, (osx2DropSt μ src dst mk n 1 j).2 = j
  | 0 => by simp [osx2DropSt]
  | j+1 => by
      have := osx2DropSt_flag μ src dst mk n j
      simp only [osx2DropSt, this]; simp

theorem osx2DropSt_read (μ : ℕ → ℤ) (src dst mk n flag m : ℕ) (hd : src = dst ∨ src+m ≤ dst) :
    ∀ j ≤ m, ∀ i, j ≤ i → i < m → (osx2DropSt μ src dst mk n flag j).1 (src+i) = μ (src+i)
  | 0 => by intro _ i _ _; simp [osx2DropSt]
  | j+1 => by
      intro hj i hi him
      have ih := osx2DropSt_read μ src dst mk n flag m hd j (by omega) i (by omega) him
      have := osx2DropSt_le μ src dst mk n flag j
      simp only [osx2DropSt]
      rw [Function.update_of_ne (by omega), ih]


section

variable {lim : Limits} {P : Program} {d : ℕ} (E : SmEnv)

def osx2DropInv (mk src m n dst flag : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) (s : SlSt) : Prop :=
  s.ρ 0 = mk ∧ s.ρ 1 = src ∧ s.ρ 2 = m ∧ s.ρ 3 = n ∧ s.ρ 4 = 2^n ∧ s.ρ 5 = dst ∧ s.ρ 6 = flag ∧
    s.ρ 7 = j ∧ s.ρ 8 = (osx2DropSt μ src dst mk n flag j).2 ∧
    s.μ = (osx2DropSt μ src dst mk n flag j).1 ∧ r0 ⊆ s.r ∧
    ∀ i < j, ((dst + (osx2DropSt μ src dst mk n flag i).2 : ℕ) : ℤ) ∈ s.r

theorem osx2_drop_scan (n mk src m j x : ℕ) (hmk : mk < 2^n) (hx : x < 2^n) (s : SlSt)
    (h0 : s.ρ 0 = mk) (h1 : s.ρ 1 = src) (h3 : s.ρ 3 = n) (h4 : s.ρ 4 = 2^n) (h7 : s.ρ 7 = j)
    (hld : (s.μ (src+j)).toNat = x) :
    let t := smIter E osx2SubBody 14 (smRun E osx2DropPre s) n
    t.ρ 17 = osx2SubB n mk x ∧ t.ρ 20 = x ∧ (∀ y, y < 10 → y ≠ 9 → t.ρ y = s.ρ y) ∧ t.μ = s.μ ∧
      t.r = s.r := by
  have e9 : smRun E osx2DropPre s = smRun E osx2ScanPre (smRun E [.set 9 (v 1 +' v 7)] s) := rfl
  have s9 : (smRun E [.set 9 (v 1 +' v 7)] s).ρ 9 = src + j := by
    simp [smRun, Sm.step, slEv, h1, h7]
  have s9' : ∀ y, y ≠ 9 → (smRun E [.set 9 (v 1 +' v 7)] s).ρ y = s.ρ y := by
    intro y hy; simp [smRun, Sm.step, Function.update_apply, hy]
  obtain ⟨c1, c2, c3, c4, c5⟩ := osx2_scan_run E n mk x (src+j) hmk hx
    (smRun E [.set 9 (v 1 +' v 7)] s) (by rw [s9' 0 (by norm_num), h0]) (by rw [s9' 3 (by norm_num), h3])
    (by rw [s9' 4 (by norm_num), h4]) s9 (by simp [smRun, Sm.step, hld])
  rw [e9]
  refine ⟨c1, c2, fun y hy hy9 => ?_, ?_, ?_⟩
  · rw [c3 y hy, s9' y hy9]
  · rw [c4]; simp [smRun, Sm.step]
  · rw [c5]; simp [smRun, Sm.step]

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
# shells X2: the leaf `score(mk, ws, m, n, P2)` = `∑ j<m, [mk ⊆ mem[ws+j]]`

Locals `0 mk, 1 ws, 2 m, 3 n, 4 P2, 5 j (outer counter), 6 cnt, 9 address`, the scan block `10..20`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def osx2ScoreP0 : List Sm := [.set 6 (k 0)]
def osx2ScorePre : List Sm := .set 9 (v 1 +' v 5) :: osx2ScanPre
def osx2ScorePost : List Sm := [.set 6 (v 6 +' v 17)]
def osx2ScoreP1 : List Sm := [.set 0 (v 6)]

def osx2Score : Stmt :=
  smStmt osx2ScoreP0 ;; (Stmt.for 5 (v 2) (smStmt osx2ScorePre ;;
    (Stmt.for 14 (v 13) (smStmt osx2SubBody) ;; smStmt osx2ScorePost)) ;; smStmt osx2ScoreP1)

/-- The coverage count. -/
def osx2ScoreM (μ : ℕ → ℤ) (ws m n mk : ℕ) : ℕ := ∑ j ∈ Finset.range m, osx2SubB n mk (μ (ws+j)).toNat

section

variable {lim : Limits} {P : Program} {d : ℕ} (E : SmEnv)

/-- The state invariant of the outer loop. -/
def osx2ScoreInv (mk ws m n : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) (s : SlSt) : Prop :=
  s.ρ 0 = mk ∧ s.ρ 1 = ws ∧ s.ρ 2 = m ∧ s.ρ 3 = n ∧ s.ρ 4 = 2^n ∧ s.ρ 5 = j ∧
    s.ρ 6 = osx2ScoreM μ ws j n mk ∧ s.μ = μ ∧ s.r = r0

theorem osx2_score_step (n mk ws m j x : ℕ) (hmk : mk < 2^n) (hx : x < 2^n) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hld : (μ (ws+j)).toNat = x) (s : SlSt)
    (hs : osx2ScoreInv mk ws m n μ r0 j s) :
    let t := smIter E osx2SubBody 14 (smRun E osx2ScorePre s) n
    t.ρ 17 = osx2SubB n mk x ∧ t.ρ 20 = x ∧ (∀ y, y < 10 → y ≠ 9 → t.ρ y = s.ρ y) ∧ t.μ = s.μ ∧
      t.r = s.r ∧ (smRun E osx2ScanPre (smRun E [.set 9 (v 1 +' v 5)] s)).μ = s.μ := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, hm, hr⟩ := hs
  have e9 : smRun E osx2ScorePre s = smRun E osx2ScanPre (smRun E [.set 9 (v 1 +' v 5)] s) := rfl
  have s9 : (smRun E [.set 9 (v 1 +' v 5)] s).ρ 9 = ws + j := by
    simp [smRun, Sm.step, slEv, h1, h5]
  have s9' : ∀ y, y ≠ 9 → (smRun E [.set 9 (v 1 +' v 5)] s).ρ y = s.ρ y := by
    intro y hy; simp [smRun, Sm.step, Function.update_apply, hy]
  obtain ⟨c1, c2, c3, c4, c5⟩ := osx2_scan_run E n mk x (ws+j) hmk hx
    (smRun E [.set 9 (v 1 +' v 5)] s) (by rw [s9' 0 (by norm_num), h0]) (by rw [s9' 3 (by norm_num), h3])
    (by rw [s9' 4 (by norm_num), h4]) s9 (by simp [smRun, Sm.step, hm, hld])
  rw [e9]
  refine ⟨c1, c2, fun y hy hy9 => ?_, ?_, ?_, ?_⟩
  · rw [c3 y hy, s9' y hy9]
  · rw [c4]; simp [smRun, Sm.step]
  · rw [c5]; simp [smRun, Sm.step]
  · obtain ⟨-, -, -, -, -, -, am, -, -⟩ := osx2_scan_pre_run E n mk x (ws+j) (smRun E [.set 9 (v 1 +' v 5)] s)
      (by rw [s9' 0 (by norm_num), h0]) (by rw [s9' 3 (by norm_num), h3])
      (by rw [s9' 4 (by norm_num), h4]) s9 (by simp [smRun, Sm.step, hm, hld])
    rw [am]; simp [smRun, Sm.step]

theorem osx2_score_iter (mk ws m n : ℕ) (hmk : mk < 2^n) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hpool : ∀ j < m, (μ (ws+j)).toNat < 2^n) :
    ∀ j ≤ m, osx2ScoreInv mk ws m n μ r0 j
      (nikIter (osxNestStp E osx2ScorePre osx2SubBody osx2ScorePost 14 n) 5
        (smRun E osx2ScoreP0 (m3init [mk, ws, m, n, 2^n] μ r0)) j) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [osx2ScoreInv, nikIter, osx2ScoreP0, smRun, Sm.step, m3init, slEv, osx2ScoreM,
      Function.update_apply]
  | succ j ih =>
    intro hj
    have hinv := ih (by omega)
    simp only [nikIter]
    generalize nikIter (osxNestStp E osx2ScorePre osx2SubBody osx2ScorePost 14 n) 5
      (smRun E osx2ScoreP0 (m3init [mk, ws, m, n, 2^n] μ r0)) j = s at *
    obtain ⟨c1, c2, c3, c4, c5, -⟩ := osx2_score_step E n mk ws m j _ hmk (hpool j (by omega)) μ r0 rfl s hinv
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, hm, hr⟩ := hinv
    simp only [osxNestStp, osx2ScorePost, smRun, Sm.step, slEv, Function.update_apply, osx2ScoreInv]
    refine ⟨by simp [c3 0 (by norm_num) (by norm_num), h0], by simp [c3 1 (by norm_num) (by norm_num), h1],
      by simp [c3 2 (by norm_num) (by norm_num), h2], by simp [c3 3 (by norm_num) (by norm_num), h3],
      by simp [c3 4 (by norm_num) (by norm_num), h4], by simp, ?_, by rw [c4, hm], by rw [c5, hr]⟩
    simp [c1, c3 6 (by norm_num) (by norm_num), h6, osx2ScoreM, Finset.sum_range_succ]

theorem osx2SubB_le (n a b : ℕ) : osx2SubB n a b ≤ 1 := by
  unfold osx2SubB; split_ifs <;> omega

theorem osx2ScoreM_le (μ : ℕ → ℤ) (ws n mk : ℕ) : ∀ j, osx2ScoreM μ ws j n mk ≤ j
  | 0 => by simp [osx2ScoreM]
  | j+1 => by
      have := osx2ScoreM_le μ ws n mk j
      have h1 := osx2SubB_le n mk (μ (ws+j)).toNat
      simp only [osx2ScoreM, Finset.sum_range_succ] at this ⊢
      omega

theorem osx2_score_ok (E : SmEnv) (B mk ws m n j : ℕ) (hmk : mk < 2^n) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hnB : 2^n*2+1 ≤ B) (hsB : lim.space ≤ B) (hsp : ws+m ≤ lim.space) (hj : j < m)
    (hpool : (μ (ws+j)).toNat < 2^n ∧ 0 ≤ μ (ws+j) ∧ ((ws+j : ℕ) : ℤ) ∈ r0) (s : SlSt)
    (hs : osx2ScoreInv mk ws m n μ r0 j s) :
    smOk E lim P d B osx2ScorePre s ∧
      (∀ k ≤ n, slRok (smIter E osx2SubBody 14 (smRun E osx2ScorePre s) k).ρ B (v 13) ∧
        slEv (smIter E osx2SubBody 14 (smRun E osx2ScorePre s) k).ρ (v 13) = n) ∧
      (∀ k < n, smOk E lim P d B osx2SubBody (smIter E osx2SubBody 14 (smRun E osx2ScorePre s) k)) ∧
      smOk E lim P d B osx2ScorePost (smIter E osx2SubBody 14 (smRun E osx2ScorePre s) n) := by
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := osx2_score_step E n mk ws m j _ hmk hpool.1 μ r0 rfl s hs
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, hm, hr⟩ := hs
  have s9 : (smRun E [.set 9 (v 1 +' v 5)] s).ρ 9 = ws + j := by
    simp [smRun, Sm.step, slEv, h1, h5]
  have s9' : ∀ y, y ≠ 9 → (smRun E [.set 9 (v 1 +' v 5)] s).ρ y = s.ρ y := by
    intro y hy; simp [smRun, Sm.step, Function.update_apply, hy]
  have hcs := osx2_scan_conds (lim := lim) (P := P) (d := d) E B n mk _ (ws+j) hmk hpool.1 hnB
    (smRun E [.set 9 (v 1 +' v 5)] s) (by rw [s9' 0 (by norm_num), h0]) (by rw [s9' 3 (by norm_num), h3])
    (by rw [s9' 4 (by norm_num), h4]) s9 (by simp [smRun, Sm.step, hm]) (by omega)
    (by simp [smRun, Sm.step, hr]; exact hpool.2.2) (by simp [smRun, Sm.step, hm]; exact hpool.2.1)
  refine ⟨⟨?_, hcs.1⟩, hcs.2.1, hcs.2.2, ?_⟩
  · simp only [Sm.ok, slRok, slEv, h1, h5, and_true, true_and]; omega
  · have := osx2ScoreM_le μ ws n mk j
    simp only [osx2ScorePost, smOk, Sm.ok, slRok, slEv, and_true, true_and]
    rw [c3 6 (by norm_num) (by norm_num), c1, h6]
    have := osx2SubB_le n mk (μ (ws+j)).toNat
    omega

theorem osx2_score_imeets (E : SmEnv) {p B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some osx2Score)
    (mk ws m n : ℕ) (hmk : mk < 2^n) (μ : ℕ → ℤ) (r0 : Set ℤ) (hnB : 2^n*2+1 ≤ B)
    (hsB : lim.space ≤ B) (hsp : ws+m ≤ lim.space)
    (hpool : ∀ j < m, (μ (ws+j)).toNat < 2^n ∧ 0 ≤ μ (ws+j) ∧ ((ws+j : ℕ) : ℤ) ∈ r0)
    (hm : (m : ℤ) ≤ lim.word) (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d [(mk : ℤ), (ws : ℤ), (m : ℤ), (n : ℤ), ((2^n : ℕ) : ℤ)] μ r0 (100*(m+1)*(n+1))
      fun ret μ' r' => ret = ((osx2ScoreM μ ws m n mk : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := osx2_score_iter E mk ws m n hmk μ r0 (fun j hj => (hpool j hj).1)
  have hnb : n < 2^n := Nat.lt_two_pow_self
  have h := osxNest_imeets (lim := lim) (P := P) (d := d) (B := B) E hB osx2ScoreP0 osx2ScoreP1
    osx2ScorePre osx2SubBody osx2ScorePost 5 14 (v 2) (v 13) m n [mk, ws, m, n, 2^n] μ r0 hp
    (by simp [osx2ScoreP0, smOk, Sm.ok, slRok]) (by simp [osx2ScorePre, osx2ScanPre, Sm.dest])
    (by simp [osx2ScorePost, Sm.dest]) (by simp [osx2SubBody, Sm.dest]) (by norm_num)
    (by simp [osx2SubBody, Sm.dest]) ?_ ?_ ?_ hm hn
  · refine (by simpa using h : IMeets lim P p d [(mk : ℤ), (ws : ℤ), (m : ℤ), (n : ℤ), ((2^n : ℕ) : ℤ)] μ r0 _ _).mono ?_ ?_
    · simp only [m3cost, smCost, Sm.cost, Expr.cost, Cn.cost, osx2ScoreP0, osx2ScoreP1, osx2ScorePre,
        osx2ScanPre, osx2ScorePost, osx2_sub_cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
      nlinarith [Nat.zero_le (m*n), Nat.zero_le m, Nat.zero_le n]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      obtain ⟨a0, a1, a2, a3, a4, a5, a6, am, ar⟩ := hit m le_rfl
      unfold osxNestFin at h1 h2 h3
      simp only [osx2ScoreP1, smRun, Sm.step, slEv, Function.update_apply, a6, am, ar, ite_true] at h1 h2 h3
      exact ⟨h1, h2, h3⟩
  · intro j hj
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, am, ar⟩ := hit j hj
    exact ⟨by trivial, by simpa [slEv] using a2⟩
  · intro j hj
    have hinv := hit j hj.le
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, am, ar⟩ := hinv
    refine osx2_score_ok E B mk ws m n j hmk μ r0 hnB hsB hsp hj (hpool j hj) _ ⟨a0, a1, a2, a3, a4, a5, a6, am, ar⟩
  · simp [osx2ScoreP1, smOk, Sm.ok, slRok]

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
# shells X2: the leaf `drop`: the outer loop invariant
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} (E : SmEnv)

theorem osx2_drop_post_run (t : SlSt) :
    smRun E osx2DropPost t =
      ⟨Function.update (Function.update t.ρ 17 (if t.ρ 6 = 1 then 0 else t.ρ 17)) 8
          (t.ρ 8 + (1 - (if t.ρ 6 = 1 then 0 else t.ρ 17))),
        Function.update t.μ ((t.ρ 5 + t.ρ 8 : ℕ)) ((t.ρ 20 : ℕ) : ℤ),
        insert (((t.ρ 5 + t.ρ 8 : ℕ)) : ℤ) t.r⟩ := by
  by_cases hf : t.ρ 6 = 1
  · simp [smRun, osx2DropPost, Sm.step, slEv, Cn.b, hf, Function.update_apply]
  · simp [smRun, osx2DropPost, Sm.step, slEv, Cn.b, hf, Function.update_apply]

theorem osx2_drop_step (n mk src m dst flag j : ℕ) (hmk : mk < 2^n) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hd : src = dst ∨ src+m ≤ dst) (hj : j < m) (hx : (μ (src+j)).toNat < 2^n) (s : SlSt)
    (hs : osx2DropInv mk src m n dst flag μ r0 j s) :
    osx2DropInv mk src m n dst flag μ r0 (j+1)
      { osxNestStp E osx2DropPre osx2SubBody osx2DropPost 14 n s with
        ρ := Function.update (osxNestStp E osx2DropPre osx2SubBody osx2DropPost 14 n s).ρ 7 (j+1) } := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, hm, hr0, hrc⟩ := hs
  have hld : (s.μ (src+j)).toNat = (μ (src+j)).toNat := by
    rw [hm, osx2DropSt_read μ src dst mk n flag m hd j hj.le j le_rfl hj]
  obtain ⟨c1, c2, c3, c4, c5⟩ := osx2_drop_scan E n mk src m j _ hmk hx s h0 h1 h3 h4 h7
    (by rw [hld])
  set t := smIter E osx2SubBody 14 (smRun E osx2DropPre s) n with ht
  have hp : osxNestStp E osx2DropPre osx2SubBody osx2DropPost 14 n s = smRun E osx2DropPost t := rfl
  rw [hp, osx2_drop_post_run]
  have t0 := c3 0 (by norm_num) (by norm_num)
  have t1 := c3 1 (by norm_num) (by norm_num)
  have t2 := c3 2 (by norm_num) (by norm_num)
  have t3 := c3 3 (by norm_num) (by norm_num)
  have t4 := c3 4 (by norm_num) (by norm_num)
  have t5 := c3 5 (by norm_num) (by norm_num)
  have t6 := c3 6 (by norm_num) (by norm_num)
  have t8 := c3 8 (by norm_num) (by norm_num)
  have t7 := c3 7 (by norm_num) (by norm_num)
  simp only [osx2DropInv, Function.update_apply]
  rw [t6, t5, t8, c2, c4, c5, h6, h5, h8, hm]
  refine ⟨by simp [t0, h0], by simp [t1, h1], by simp [t2, h2], by simp [t3, h3], by simp [t4, h4],
    by simp [t5, h5], by simp [t6, h6], by simp, ?_, ?_, ?_, ?_⟩
  · simp [osx2DropSt, hld, c1]
    split_ifs <;> simp_all
  · simp only [osx2DropSt]
    rw [← hm, hld]
  · intro y hy
    exact Set.mem_insert_of_mem _ (hr0 hy)
  · intro i hi
    by_cases hij : i < j
    · exact Set.mem_insert_of_mem _ (hrc i hij)
    · have : i = j := by omega
      subst this
      simp
theorem osx2_drop_post_ok (B : ℕ) (t : SlSt) (h17 : t.ρ 17 ≤ 1) (hB1 : 1 ≤ B)
    (ha : t.ρ 5 + t.ρ 8 ≤ B) (hsp : t.ρ 5 + t.ρ 8 < lim.space) (hc : t.ρ 8 + 1 ≤ B) :
    smOk E lim P d B osx2DropPost t := by
  by_cases hf : t.ρ 6 = 1
  · simp [smOk, osx2DropPost, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, hf, Function.update_apply, ha, hsp, hc, hB1]
  · simp [smOk, osx2DropPost, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, hf, Function.update_apply, ha, hsp, hc, hB1, h17]
    omega

theorem osx2_drop_iter (mk src m n dst flag : ℕ) (hmk : mk < 2^n) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hd : src = dst ∨ src+m ≤ dst) (hpool : ∀ j < m, (μ (src+j)).toNat < 2^n) :
    ∀ j ≤ m, osx2DropInv mk src m n dst flag μ r0 j
      (nikIter (osxNestStp E osx2DropPre osx2SubBody osx2DropPost 14 n) 7
        (smRun E osx2DropP0 (m3init [mk, src, m, n, 2^n, dst, flag] μ r0)) j) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [osx2DropInv, nikIter, osx2DropP0, smRun, Sm.step, m3init, slEv, osx2DropSt,
      Function.update_apply]
  | succ j ih =>
    intro hj
    have hinv := ih (by omega)
    simp only [nikIter]
    generalize nikIter (osxNestStp E osx2DropPre osx2SubBody osx2DropPost 14 n) 7
      (smRun E osx2DropP0 (m3init [mk, src, m, n, 2^n, dst, flag] μ r0)) j = s at *
    exact osx2_drop_step E n mk src m dst flag j hmk μ r0 hd (by omega) (hpool j (by omega)) s hinv

theorem osx2_drop_ok (E : SmEnv) (B mk src m n dst flag j : ℕ) (hmk : mk < 2^n) (μ : ℕ → ℤ)
    (r0 : Set ℤ) (hnB : 2^n*2+1 ≤ B) (hsB : lim.space ≤ B) (hsp : src+m ≤ lim.space)
    (hdsp : dst+m ≤ lim.space) (hd : src = dst ∨ src+m ≤ dst) (hj : j < m)
    (hpool : (μ (src+j)).toNat < 2^n ∧ 0 ≤ μ (src+j) ∧ ((src+j : ℕ) : ℤ) ∈ r0) (s : SlSt)
    (hs : osx2DropInv mk src m n dst flag μ r0 j s) :
    smOk E lim P d B osx2DropPre s ∧
      (∀ k ≤ n, slRok (smIter E osx2SubBody 14 (smRun E osx2DropPre s) k).ρ B (v 13) ∧
        slEv (smIter E osx2SubBody 14 (smRun E osx2DropPre s) k).ρ (v 13) = n) ∧
      (∀ k < n, smOk E lim P d B osx2SubBody (smIter E osx2SubBody 14 (smRun E osx2DropPre s) k)) ∧
      smOk E lim P d B osx2DropPost (smIter E osx2SubBody 14 (smRun E osx2DropPre s) n) := by
  have hs' := hs
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, hm, hr0, hrc⟩ := hs'
  have hld : (s.μ (src+j)).toNat = (μ (src+j)).toNat := by
    rw [hm, osx2DropSt_read μ src dst mk n flag m hd j hj.le j le_rfl hj]
  have hld0 : s.μ (src+j) = μ (src+j) := by
    rw [hm, osx2DropSt_read μ src dst mk n flag m hd j hj.le j le_rfl hj]
  obtain ⟨c1, c2, c3, c4, c5⟩ := osx2_drop_scan E n mk src m j _ hmk hpool.1 s h0 h1 h3 h4 h7 hld
  have e9 : smRun E osx2DropPre s = smRun E osx2ScanPre (smRun E [.set 9 (v 1 +' v 7)] s) := rfl
  have s9 : (smRun E [.set 9 (v 1 +' v 7)] s).ρ 9 = src + j := by
    simp [smRun, Sm.step, slEv, h1, h7]
  have s9' : ∀ y, y ≠ 9 → (smRun E [.set 9 (v 1 +' v 7)] s).ρ y = s.ρ y := by
    intro y hy; simp [smRun, Sm.step, Function.update_apply, hy]
  have hcs := osx2_scan_conds (lim := lim) (P := P) (d := d) E B n mk _ (src+j) hmk hpool.1 hnB
    (smRun E [.set 9 (v 1 +' v 7)] s) (by rw [s9' 0 (by norm_num), h0])
    (by rw [s9' 3 (by norm_num), h3]) (by rw [s9' 4 (by norm_num), h4]) s9
    (by simp [smRun, Sm.step, hld]) (by omega)
    (by simp [smRun, Sm.step]; exact hr0 hpool.2.2) (by simp [smRun, Sm.step, hld0]; exact hpool.2.1)
  have hcnt := osx2DropSt_le μ src dst mk n flag j
  have hnb : n < 2^n := Nat.lt_two_pow_self
  have hsb := osx2SubB_le n mk (μ (src+j)).toNat
  refine ⟨⟨?_, hcs.1⟩, hcs.2.1, hcs.2.2, ?_⟩
  · simp only [Sm.ok, slRok, slEv, h1, h7, and_true, true_and]; omega
  · have t5 := c3 5 (by norm_num) (by norm_num)
    have t6 := c3 6 (by norm_num) (by norm_num)
    have t8 := c3 8 (by norm_num) (by norm_num)
    refine osx2_drop_post_ok E B _ ?_ (by omega) ?_ ?_ ?_
    · rw [c1]; exact osx2SubB_le _ _ _
    · rw [t5, t8, h5, h8]; omega
    · rw [t5, t8, h5, h8]; omega
    · rw [t8, h8]; omega

theorem osx2_drop_imeets (E : SmEnv) {p B : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hp : P[p]? = some osx2Drop) (mk src m n dst flag : ℕ) (hmk : mk < 2^n) (μ : ℕ → ℤ)
    (r0 : Set ℤ) (hnB : 2^n*2+1 ≤ B) (hsB : lim.space ≤ B) (hsp : src+m ≤ lim.space)
    (hdsp : dst+m ≤ lim.space) (hd : src = dst ∨ src+m ≤ dst)
    (hpool : ∀ j < m, (μ (src+j)).toNat < 2^n ∧ 0 ≤ μ (src+j) ∧ ((src+j : ℕ) : ℤ) ∈ r0)
    (hm : (m : ℤ) ≤ lim.word) (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d [(mk : ℤ), (src : ℤ), (m : ℤ), (n : ℤ), ((2^n : ℕ) : ℤ), (dst : ℤ), (flag : ℤ)]
      μ r0 (100*(m+1)*(n+1))
      fun ret μ' r' => ret = (((osx2DropSt μ src dst mk n flag m).2 : ℕ) : ℤ) ∧
        μ' = (osx2DropSt μ src dst mk n flag m).1 ∧ r0 ⊆ r' ∧
        (flag = 1 → m3cells dst m ⊆ r') := by
  have hit := osx2_drop_iter E mk src m n dst flag hmk μ r0 hd (fun j hj => (hpool j hj).1)
  have hnb : n < 2^n := Nat.lt_two_pow_self
  have h := osxNest_imeets (lim := lim) (P := P) (d := d) (B := B) E hB osx2DropP0 osx2DropP1
    osx2DropPre osx2SubBody osx2DropPost 7 14 (v 2) (v 13) m n [mk, src, m, n, 2^n, dst, flag] μ r0 hp
    (by simp [osx2DropP0, smOk, Sm.ok, slRok]) (by simp [osx2DropPre, osx2ScanPre, Sm.dest])
    (by simp [osx2DropPost, Sm.dest]) (by simp [osx2SubBody, Sm.dest]) (by norm_num)
    (by simp [osx2SubBody, Sm.dest]) ?_ ?_ ?_ hm hn
  · refine (by simpa using h : IMeets lim P p d [(mk : ℤ), (src : ℤ), (m : ℤ), (n : ℤ), ((2^n : ℕ) : ℤ),
      (dst : ℤ), (flag : ℤ)] μ r0 _ _).mono ?_ ?_
    · simp only [m3cost, smCost, Sm.cost, Expr.cost, Cn.cost, osx2DropP0, osx2DropP1, osx2DropPre,
        osx2ScanPre, osx2DropPost, osx2_sub_cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
      nlinarith [Nat.zero_le (m*n), Nat.zero_le m, Nat.zero_le n]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, am, ar, arc⟩ := hit m le_rfl
      have h3' := h3
      unfold osxNestFin at h1 h2 h3
      simp only [osx2DropP1, smRun, Sm.step, slEv, Function.update_apply, a8, am, ite_true] at h1 h2 h3
      refine ⟨h1, h2, ar.trans h3, fun hf z hz => h3 ?_⟩
      obtain ⟨hz1, hz2⟩ := hz
      obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i < m ∧ z = ((dst + i : ℕ) : ℤ) := ⟨(z - dst).toNat, by omega, by omega⟩
      have := arc i hi
      have e : (osx2DropSt μ src dst mk n flag i).2 = i := by
        rw [hf]; exact osx2DropSt_flag _ _ _ _ _ _
      rwa [e] at this
  · intro j hj
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, am, ar, arc⟩ := hit j hj
    exact ⟨by trivial, by simpa [slEv] using a2⟩
  · intro j hj
    have hinv := hit j hj.le
    exact osx2_drop_ok E B mk src m n dst flag j hmk μ r0 hnB hsB hsp hdsp hd hj (hpool j hj) _ hinv
  · simp [osx2DropP1, smOk, Sm.ok, slRok]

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
# shells X2: the library environment and the call adapters

Library at `b`: `b` main (`sgreedy`), `b+1` pow2, `b+2` score, `b+3` best, `b+4` drop.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The first-maximum scan: the (index, score) after `j` candidates. -/
def osx2BSt (f : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | j+1 => if (osx2BSt f j).2 < f j then (j, f j) else osx2BSt f j

/-- The scores of the candidates at `ca`. -/
def osx2BF (μ : ℕ → ℤ) (ca ws m n : ℕ) (j : ℕ) : ℕ := osx2ScoreM μ ws m n (μ (ca+j)).toNat

def osx2E (b : ℕ) : SmEnv where
  O p vals μ := if p = b+1 then 2^(vals.getD 0 0)
    else if p = b+2 then osx2ScoreM μ (vals.getD 1 0) (vals.getD 2 0) (vals.getD 3 0) (vals.getD 0 0)
    else if p = b+3 then
      (osx2BSt (osx2BF μ (vals.getD 0 0) (vals.getD 2 0) (vals.getD 3 0) (vals.getD 4 0)) (vals.getD 1 0)).1
    else (osx2DropSt μ (vals.getD 1 0) (vals.getD 5 0) (vals.getD 0 0) (vals.getD 3 0)
      (vals.getD 6 0) (vals.getD 2 0)).2
  Mf p vals μ := if p = b+4 then (osx2DropSt μ (vals.getD 1 0) (vals.getD 5 0) (vals.getD 0 0)
      (vals.getD 3 0) (vals.getD 6 0) (vals.getD 2 0)).1 else μ
  Rf p vals r := if p = b+4 ∧ vals.getD 6 0 = 1 then r ∪ m3cells (vals.getD 5 0) (vals.getD 2 0) else r
  Tc p vals := if p = b+1 then 13*vals.getD 0 0+14
    else if p = b+2 ∨ p = b+4 then 100*(vals.getD 2 0+1)*(vals.getD 3 0+1)
    else 300*(vals.getD 1 0+1)*(vals.getD 3 0+1)*(vals.getD 4 0+1)

section

variable {lim : Limits} {P : Program} {d : ℕ} {b B : ℕ}

theorem osx2_ad_pow (hB : (B : ℤ) ≤ lim.word) (hp : P[b+1]? = some h2q3osx1Pow) (n : ℕ)
    (hnB : 2^n ≤ B) (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0) (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P (b+1) d [(n : ℤ)] μ r0 ((osx2E b).Tc (b+1) [n])
      fun ret μ' r' => ret = (((osx2E b).O (b+1) [n] μ : ℕ) : ℤ) ∧
        μ' = (osx2E b).Mf (b+1) [n] μ ∧ (osx2E b).Rf (b+1) [n] r ⊆ r' := by
  refine (h2q3osx1_pow_imeets (osx2E b) hB hp n hnB μ r0 hn).mono (by simp [osx2E]) ?_
  rintro ret μ' r' ⟨h1, h2, h3⟩
  refine ⟨by simpa [osx2E] using h1, by simpa [osx2E] using h2, ?_⟩
  simpa [osx2E] using hr.trans h3

theorem osx2_ad_score (hB : (B : ℤ) ≤ lim.word) (hp : P[b+2]? = some osx2Score) (mk ws m n : ℕ)
    (hmk : mk < 2^n) (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0) (hnB : 2^n*2+1 ≤ B)
    (hsB : lim.space ≤ B) (hsp : ws+m ≤ lim.space)
    (hpool : ∀ j < m, (μ (ws+j)).toNat < 2^n ∧ 0 ≤ μ (ws+j) ∧ ((ws+j : ℕ) : ℤ) ∈ r)
    (hm : (m : ℤ) ≤ lim.word) (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P (b+2) d [(mk : ℤ), (ws : ℤ), (m : ℤ), (n : ℤ), ((2^n : ℕ) : ℤ)] μ r0
      ((osx2E b).Tc (b+2) [mk, ws, m, n, 2^n])
      fun ret μ' r' => ret = (((osx2E b).O (b+2) [mk, ws, m, n, 2^n] μ : ℕ) : ℤ) ∧
        μ' = (osx2E b).Mf (b+2) [mk, ws, m, n, 2^n] μ ∧
        (osx2E b).Rf (b+2) [mk, ws, m, n, 2^n] r ⊆ r' := by
  refine (osx2_score_imeets (lim := lim) (P := P) (d := d) (osx2E b) hB hp mk ws m n hmk μ r0 hnB hsB hsp
    (fun j hj => ⟨(hpool j hj).1, (hpool j hj).2.1, hr (hpool j hj).2.2⟩) hm hn).mono
    (by simp [osx2E]) ?_
  rintro ret μ' r' ⟨h1, h2, h3⟩
  refine ⟨by simpa [osx2E] using h1, by simpa [osx2E] using h2, ?_⟩
  simpa [osx2E] using hr.trans h3

theorem osx2_ad_drop (hB : (B : ℤ) ≤ lim.word) (hp : P[b+4]? = some osx2Drop)
    (mk src m n dst flag : ℕ) (hmk : mk < 2^n) (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0)
    (hnB : 2^n*2+1 ≤ B) (hsB : lim.space ≤ B) (hsp : src+m ≤ lim.space) (hdsp : dst+m ≤ lim.space)
    (hd : src = dst ∨ src+m ≤ dst)
    (hpool : ∀ j < m, (μ (src+j)).toNat < 2^n ∧ 0 ≤ μ (src+j) ∧ ((src+j : ℕ) : ℤ) ∈ r)
    (hm : (m : ℤ) ≤ lim.word) (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P (b+4) d [(mk : ℤ), (src : ℤ), (m : ℤ), (n : ℤ), ((2^n : ℕ) : ℤ), (dst : ℤ), (flag : ℤ)]
      μ r0 ((osx2E b).Tc (b+4) [mk, src, m, n, 2^n, dst, flag])
      fun ret μ' r' => ret = (((osx2E b).O (b+4) [mk, src, m, n, 2^n, dst, flag] μ : ℕ) : ℤ) ∧
        μ' = (osx2E b).Mf (b+4) [mk, src, m, n, 2^n, dst, flag] μ ∧
        (osx2E b).Rf (b+4) [mk, src, m, n, 2^n, dst, flag] r ⊆ r' := by
  refine (osx2_drop_imeets (lim := lim) (P := P) (d := d) (osx2E b) hB hp mk src m n dst flag hmk μ r0
    hnB hsB hsp hdsp hd (fun j hj => ⟨(hpool j hj).1, (hpool j hj).2.1, hr (hpool j hj).2.2⟩) hm hn).mono
    (by simp [osx2E]) ?_
  rintro ret μ' r' ⟨h1, h2, h3, h4⟩
  refine ⟨by simpa [osx2E] using h1, by simpa [osx2E] using h2, ?_⟩
  by_cases hf : flag = 1
  · simp only [osx2E, hf, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, and_self, ite_true]
    exact Set.union_subset (hr.trans h3) (h4 hf)
  · simp [osx2E, hf]
    exact hr.trans h3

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
# shells X2: the procedure `best(ca, nc, ws, m, n, P2)`: the first candidate of maximal score

Locals `0 ca, 1 nc, 2 ws, 3 m, 4 n, 5 P2, 6 i, 7 mk, 8 sc, 9 bests, 10 idx`; calls `score` at `b+2`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def osx2BestPre : List Sm := [.set 9 (k 0), .set 10 (k 0)]
def osx2BestBody (b : ℕ) : List Sm :=
  [.ld 7 (v 0 +' v 6), .call (b+2) [v 7, v 2, v 3, v 4, v 5] 8,
   .cset (.lt (v 9) (v 8)) 10 (v 6), .cset (.lt (v 9) (v 8)) 9 (v 8)]
def osx2BestPost : List Sm := [.set 0 (v 10)]

def osx2Best (b : ℕ) : Stmt :=
  smStmt osx2BestPre ;; (Stmt.for 6 (v 1) (smStmt (osx2BestBody b)) ;; smStmt osx2BestPost)

section

variable {lim : Limits} {P : Program} {d : ℕ} {b B : ℕ}

def osx2BestInv (ca nc ws m n : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) (s : SlSt) : Prop :=
  s.ρ 0 = ca ∧ s.ρ 1 = nc ∧ s.ρ 2 = ws ∧ s.ρ 3 = m ∧ s.ρ 4 = n ∧ s.ρ 5 = 2^n ∧ s.ρ 6 = j ∧
    s.ρ 9 = (osx2BSt (osx2BF μ ca ws m n) j).2 ∧ s.ρ 10 = (osx2BSt (osx2BF μ ca ws m n) j).1 ∧
    s.μ = μ ∧ s.r = r0

theorem osx2_best_step_score (s : SlSt) :
    Sm.step (osx2E b) (.call (b+2) [v 7, v 2, v 3, v 4, v 5] 8) s =
      ⟨Function.update s.ρ 8 (osx2ScoreM s.μ (s.ρ 2) (s.ρ 3) (s.ρ 4) (s.ρ 7)), s.μ, s.r⟩ := by
  simp [Sm.step, slEv, osx2E]

theorem osx2_best_step_c10 (s : SlSt) :
    Sm.step (osx2E b) (.cset (.lt (v 9) (v 8)) 10 (v 6)) s =
      ⟨if s.ρ 9 < s.ρ 8 then Function.update s.ρ 10 (s.ρ 6) else s.ρ, s.μ, s.r⟩ := by
  by_cases h : s.ρ 9 < s.ρ 8 <;> simp [Sm.step, slEv, Cn.b, h]

theorem osx2_best_step_c9 (s : SlSt) :
    Sm.step (osx2E b) (.cset (.lt (v 9) (v 8)) 9 (v 8)) s =
      ⟨if s.ρ 9 < s.ρ 8 then Function.update s.ρ 9 (s.ρ 8) else s.ρ, s.μ, s.r⟩ := by
  by_cases h : s.ρ 9 < s.ρ 8 <;> simp [Sm.step, slEv, Cn.b, h]

theorem osx2_best_step_ld (s : SlSt) :
    Sm.step (osx2E b) (.ld 7 (v 0 +' v 6)) s =
      ⟨Function.update s.ρ 7 (s.μ (s.ρ 0 + s.ρ 6)).toNat, s.μ, s.r⟩ := by
  simp [Sm.step, slEv]

theorem osx2_best_run (s : SlSt) :
    smRun (osx2E b) (osx2BestBody b) s =
      ⟨fun x => if s.ρ 9 < osx2ScoreM s.μ (s.ρ 2) (s.ρ 3) (s.ρ 4) (s.μ (s.ρ 0 + s.ρ 6)).toNat then
          (if x = 9 then osx2ScoreM s.μ (s.ρ 2) (s.ρ 3) (s.ρ 4) (s.μ (s.ρ 0 + s.ρ 6)).toNat
            else if x = 10 then s.ρ 6 else if x = 8 then
              osx2ScoreM s.μ (s.ρ 2) (s.ρ 3) (s.ρ 4) (s.μ (s.ρ 0 + s.ρ 6)).toNat
            else if x = 7 then (s.μ (s.ρ 0 + s.ρ 6)).toNat else s.ρ x)
        else (if x = 8 then osx2ScoreM s.μ (s.ρ 2) (s.ρ 3) (s.ρ 4) (s.μ (s.ρ 0 + s.ρ 6)).toNat
          else if x = 7 then (s.μ (s.ρ 0 + s.ρ 6)).toNat else s.ρ x), s.μ, s.r⟩ := by
  simp only [smRun, osx2BestBody]
  rw [osx2_best_step_ld, osx2_best_step_score, osx2_best_step_c10, osx2_best_step_c9]
  simp only []
  congr 1
  funext x
  by_cases hc : s.ρ 9 < osx2ScoreM s.μ (s.ρ 2) (s.ρ 3) (s.ρ 4) (s.μ (s.ρ 0 + s.ρ 6)).toNat
  · simp [hc, Function.update_apply]
  · simp [hc, Function.update_apply]

theorem osx2_best_inv_succ (ca nc ws m n j : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (s : SlSt)
    (hs : osx2BestInv ca nc ws m n μ r0 j s) :
    osx2BestInv ca nc ws m n μ r0 (j+1)
      { smRun (osx2E b) (osx2BestBody b) s with
        ρ := Function.update (smRun (osx2E b) (osx2BestBody b) s).ρ 6 (j+1) } := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h9, h10, hm, hr⟩ := hs
  rw [osx2_best_run]
  simp only [osx2BestInv, osx2BSt, osx2BF, h0, h1, h2, h3, h4, h5, h6, h9, h10, hm, hr,
    Function.update_apply]
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_, ?_, trivial, trivial⟩
  · by_cases hc : (osx2BSt (osx2BF μ ca ws m n) j).2 < osx2ScoreM μ ws m n (μ (ca+j)).toNat <;>
      simp [hc]
  · by_cases hc : (osx2BSt (osx2BF μ ca ws m n) j).2 < osx2ScoreM μ ws m n (μ (ca+j)).toNat <;>
      simp [hc]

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
# shells X2: `best` as an `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {b B : ℕ}

theorem osx2_best_iter (ca nc ws m n : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ nc, osx2BestInv ca nc ws m n μ r0 j
      (smIter (osx2E b) (osx2BestBody b) 6
        (smRun (osx2E b) osx2BestPre (m3init [ca, nc, ws, m, n, 2^n] μ r0)) j) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [osx2BestInv, smIter, osx2BestPre, smRun, Sm.step, m3init, slEv, osx2BSt, Function.update_apply]
  | succ j ih =>
    intro hj
    have := osx2_best_inv_succ (b := b) ca nc ws m n j μ r0 _ (ih (by omega))
    simpa only [smIter] using this

theorem osx2_ok_score (s : SlSt) (hB : (B : ℤ) ≤ lim.word) (hdep : d < lim.depth)
    (hp : P[b+2]? = some osx2Score) (h5 : s.ρ 5 = 2^(s.ρ 4)) (hmk : s.ρ 7 < 2^(s.ρ 4))
    (hnB : 2^(s.ρ 4)*2+1 ≤ B) (hsB : lim.space ≤ B) (hsp : s.ρ 2 + s.ρ 3 ≤ lim.space)
    (hpool : ∀ j < s.ρ 3, (s.μ (s.ρ 2+j)).toNat < 2^(s.ρ 4) ∧ 0 ≤ s.μ (s.ρ 2+j) ∧
      ((s.ρ 2+j : ℕ) : ℤ) ∈ s.r)
    (hm : ((s.ρ 3 : ℕ) : ℤ) ≤ lim.word) (hn : ((s.ρ 4 : ℕ) : ℤ) ≤ lim.word) :
    Sm.ok (osx2E b) lim P d B (.call (b+2) [v 7, v 2, v 3, v 4, v 5] 8) s := by
  refine ⟨by simp [slRok], hdep, by simp [osx2E], fun r0 hr0 => ?_⟩
  have := osx2_ad_score (d := d+1) hB hp (s.ρ 7) (s.ρ 2) (s.ρ 3) (s.ρ 4) hmk s.μ s.r r0 hr0 hnB hsB
    hsp hpool hm hn
  simpa only [List.map_cons, List.map_nil, slEv, h5] using this

theorem osx2_best_ok (ca nc ws m n j : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hB : (B : ℤ) ≤ lim.word)
    (hdep : d < lim.depth) (hp : P[b+2]? = some osx2Score) (hnB : 2^n*2+1 ≤ B) (hsB : lim.space ≤ B)
    (hsp : ws+m ≤ lim.space) (hcsp : ca+nc ≤ lim.space) (hj : j < nc)
    (hca : ((μ (ca+j)).toNat < 2^n ∧ 0 ≤ μ (ca+j) ∧ ((ca+j : ℕ) : ℤ) ∈ r0))
    (hpool : ∀ i < m, (μ (ws+i)).toNat < 2^n ∧ 0 ≤ μ (ws+i) ∧ ((ws+i : ℕ) : ℤ) ∈ r0)
    (hm : (m : ℤ) ≤ lim.word) (hn : (n : ℤ) ≤ lim.word) (s : SlSt)
    (hs : osx2BestInv ca nc ws m n μ r0 j s) :
    smOk (osx2E b) lim P d B (osx2BestBody b) s := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h9, h10, hm', hr⟩ := hs
  have hld : Sm.step (osx2E b) (.ld 7 (v 0 +' v 6)) s =
      ⟨Function.update s.ρ 7 (μ (ca+j)).toNat, s.μ, s.r⟩ := by
    simp [Sm.step, slEv, h0, h6, hm']
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · simp only [Sm.ok, slRok, slEv, h0, h6, true_and, and_true, hm', hr]
    refine ⟨by omega, by omega, hca.2.2, hca.2.1⟩
  · rw [hld]
    have := osx2_ok_score (b := b) (lim := lim) (P := P) (d := d) (B := B)
      ⟨Function.update s.ρ 7 (μ (ca+j)).toNat, s.μ, s.r⟩ hB hdep hp
      (by simp [Function.update_apply, h5, h4]) (by simpa [Function.update_apply, h4] using hca.1)
      (by simpa [h4] using hnB) hsB (by simpa [h2, h3] using hsp)
      (by simpa [h2, h3, h4, hm', hr] using hpool) (by simpa [h3] using hm) (by simpa [h4] using hn)
    exact this
  · simp [Sm.ok, Cn.ok, slRok, Sm.step, hld, osx2_best_step_score]
  · simp [Sm.ok, Cn.ok, slRok, Sm.step, hld, osx2_best_step_score, Cn.b]

theorem osx2_best_cost (ca nc ws m n j : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (s : SlSt)
    (hs : osx2BestInv ca nc ws m n μ r0 j s) :
    smCost (osx2E b) (osx2BestBody b) s = 100*(m+1)*(n+1) + 24 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h9, h10, hm', hr⟩ := hs
  have hld := osx2_best_step_ld (b := b) s
  have hTc : ∀ vals : List ℕ, (osx2E b).Tc (b+2) vals = 100*(vals.getD 2 0+1)*(vals.getD 3 0+1) := by
    intro vals; simp [osx2E]
  simp only [smCost, Sm.cost, osx2BestBody, hld, hTc, Expr.cost, Cn.cost, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  simp [slEv, Function.update_apply, h2, h3, h4, h5]
  ring

theorem osx2_best_imeets (hB : (B : ℤ) ≤ lim.word) {p : ℕ} (hp : P[p]? = some (osx2Best b))
    (hp2 : P[b+2]? = some osx2Score) (hdep : d < lim.depth) (ca nc ws m n : ℕ) (μ : ℕ → ℤ)
    (r0 : Set ℤ) (hnB : 2^n*2+1 ≤ B) (hsB : lim.space ≤ B) (hsp : ws+m ≤ lim.space)
    (hcsp : ca+nc ≤ lim.space)
    (hca : ∀ j < nc, (μ (ca+j)).toNat < 2^n ∧ 0 ≤ μ (ca+j) ∧ ((ca+j : ℕ) : ℤ) ∈ r0)
    (hpool : ∀ i < m, (μ (ws+i)).toNat < 2^n ∧ 0 ≤ μ (ws+i) ∧ ((ws+i : ℕ) : ℤ) ∈ r0)
    (hm : (m : ℤ) ≤ lim.word) (hn : (n : ℤ) ≤ lim.word) (hnc : (nc : ℤ) ≤ lim.word) :
    IMeets lim P p d [(ca : ℤ), (nc : ℤ), (ws : ℤ), (m : ℤ), (n : ℤ), ((2^n : ℕ) : ℤ)] μ r0
      (300*(nc+1)*(m+1)*(n+1))
      fun ret μ' r' => ret = (((osx2BSt (osx2BF μ ca ws m n) nc).1 : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := osx2_best_iter (b := b) ca nc ws m n μ r0
  have h := m3proc3_imeets (lim := lim) (P := P) (d := d) (osx2E b) hB osx2BestPre osx2BestPost
    (osx2BestBody b) 6 (v 1) nc [ca, nc, ws, m, n, 2^n] μ r0 hp
    (by simp [osx2BestPre, smOk, Sm.ok, slRok]) (by simp [osx2BestBody, Sm.dest]) ?_ ?_ ?_ hnc
  · refine (by simpa using h : IMeets lim P p d [(ca : ℤ), (nc : ℤ), (ws : ℤ), (m : ℤ), (n : ℤ),
      ((2^n : ℕ) : ℤ)] μ r0 _ _).mono ?_ ?_
    · unfold m3cost
      have hc : ∀ j ≤ nc, smCost (osx2E b) (osx2BestBody b)
          (smIter (osx2E b) (osx2BestBody b) 6
            (smRun (osx2E b) osx2BestPre (m3init [ca, nc, ws, m, n, 2^n] μ r0)) j) =
          100*(m+1)*(n+1) + 24 := fun j hj => osx2_best_cost ca nc ws m n j μ r0 _ (hit j hj)
      rw [Finset.sum_congr rfl (fun j hj => by rw [hc j (by simp at hj; omega)])]
      simp only [smCost, Sm.cost, Expr.cost, Cn.cost, osx2BestPre, osx2BestPost, Finset.sum_const,
        Finset.card_range, smul_eq_mul]
      nlinarith [Nat.zero_le (nc*m*n), Nat.zero_le (nc*m), Nat.zero_le (nc*n), Nat.zero_le m,
        Nat.zero_le n, Nat.zero_le nc, Nat.zero_le (m*n), Nat.zero_le (nc*m*n)]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      obtain ⟨a0, a1, a2, a3, a4, a5, a6, a9, a10, am, ar⟩ := hit nc le_rfl
      unfold m3fin at h1 h2 h3
      simp only [osx2BestPost, smRun, Sm.step, slEv, Function.update_apply, a10, am, ar, ite_true]
        at h1 h2 h3
      exact ⟨h1, h2, h3⟩
  · intro j hj
    obtain ⟨a0, a1, -⟩ := hit j hj
    exact ⟨by trivial, a1⟩
  · intro j hj
    exact osx2_best_ok ca nc ws m n j μ r0 hB hdep hp2 hnB hsB hsp hcsp hj (hca j hj) hpool hm hn _
      (hit j hj.le)
  · simp [osx2BestPost, smOk, Sm.ok, slRok]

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
# shells X2: the list models of the memory operations

`osx2Keep` is what `drop` keeps; `osx2DropSt` is the memory and count after `j` elements.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The elements `drop` keeps. -/
def osx2Keep (n mk flag : ℕ) (l : List ℕ) : List ℕ :=
  l.filter fun x => decide (flag = 1 ∨ osx2SubB n mk x = 0)

/-- The coverage of the pool `l` by the mask `mk`. -/
def osx2Sc (n mk : ℕ) (l : List ℕ) : ℕ := (l.map (osx2SubB n mk)).sum

theorem osx2Keep_snoc (n mk flag : ℕ) (l : List ℕ) (x : ℕ) :
    osx2Keep n mk flag (l ++ [x]) = osx2Keep n mk flag l ++
      (if flag = 1 ∨ osx2SubB n mk x = 0 then [x] else []) := by
  by_cases h : flag = 1 ∨ osx2SubB n mk x = 0 <;> simp [osx2Keep, List.filter_append, h]

theorem osx2DropSt_content (μ : ℕ → ℤ) (src dst mk n flag m : ℕ) (hd : src = dst ∨ src+m ≤ dst)
    (L : List ℕ) (hL : ∀ i (h : i < L.length), μ (src+i) = (L[i] : ℤ)) (hm : m = L.length) :
    ∀ j ≤ m, (osx2DropSt μ src dst mk n flag j).2 = (osx2Keep n mk flag (L.take j)).length ∧
      (∀ i (h : i < (osx2Keep n mk flag (L.take j)).length),
        (osx2DropSt μ src dst mk n flag j).1 (dst+i) = ((osx2Keep n mk flag (L.take j))[i] : ℤ)) ∧
      (∀ y, (y < dst ∨ dst+m ≤ y) → (osx2DropSt μ src dst mk n flag j).1 y = μ y) := by
  intro j
  induction j with
  | zero => intro _; simp [osx2DropSt, osx2Keep]
  | succ j ih =>
    intro hj
    obtain ⟨c1, c2, c3⟩ := ih (by omega)
    have hjL : j < L.length := by omega
    have hrd := osx2DropSt_read μ src dst mk n flag m hd j (by omega) j le_rfl (by omega)
    have hx : ((osx2DropSt μ src dst mk n flag j).1 (src+j)).toNat = L[j] := by
      rw [hrd, hL j hjL]; simp
    have hsb := osx2SubB_le n mk L[j]
    have ht : L.take (j+1) = L.take j ++ [L[j]] := by
      rw [List.take_add_one]; simp [hjL]
    have hcnt := osx2DropSt_le μ src dst mk n flag j
    rw [ht, osx2Keep_snoc]
    simp only [osx2DropSt, hx]
    by_cases hk : flag = 1 ∨ osx2SubB n mk L[j] = 0
    · have e1 : (1 - (if flag = 1 then 0 else osx2SubB n mk L[j])) = 1 := by
        rcases hk with h | h <;> simp [h]
      simp only [hk, if_true, e1, List.length_append, List.length_singleton, c1]
      refine ⟨by first | rfl | trivial, ?_, ?_⟩
      · intro i hi
        rw [Function.update_apply]
        by_cases hij : i < (osx2Keep n mk flag (L.take j)).length
        · rw [if_neg (by omega), c2 i hij, List.getElem_append_left hij]
        · have : i = (osx2Keep n mk flag (L.take j)).length := by simp at hi; omega
          subst this
          simp [Function.update_apply, c1]
      · intro y hy
        rw [Function.update_apply, if_neg (by omega), c3 y hy]
    · have e1 : (1 - (if flag = 1 then 0 else osx2SubB n mk L[j])) = 0 := by
        push Not at hk
        simp [hk.1]; omega
      simp only [hk, if_false, e1, List.append_nil, c1, add_zero]
      refine ⟨by first | rfl | trivial, ?_, ?_⟩
      · intro i hi
        rw [Function.update_apply, if_neg (by omega), c2 i hi]
      · intro y hy
        rw [Function.update_apply, if_neg (by omega), c3 y hy]

theorem osx2ScoreM_seg (μ : ℕ → ℤ) (ws n mk : ℕ) (pl : List ℕ)
    (hL : ∀ i (h : i < pl.length), μ (ws+i) = (pl[i] : ℤ)) :
    ∀ m ≤ pl.length, osx2ScoreM μ ws m n mk = osx2Sc n mk (pl.take m) := by
  intro m
  induction m with
  | zero => intro _; simp [osx2ScoreM, osx2Sc]
  | succ m ih =>
    intro hm
    have hmL : m < pl.length := by omega
    have := ih (by omega)
    have ht : pl.take (m+1) = pl.take m ++ [pl[m]] := by
      rw [List.take_add_one]; simp [hmL]
    simp only [osx2ScoreM, Finset.sum_range_succ] at this ⊢
    rw [this, ht, hL m hmL]
    simp only [osx2Sc, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Int.toNat_natCast, add_zero]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: the program-level greedy model equals `runGreedyMasks`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The index the `best` scan returns on the pool `pl`. -/
def osx2Pick (n : ℕ) (cm pl : List ℕ) : ℕ :=
  (osx2BSt (fun j => osx2Sc n (cm.getD j 0) pl) cm.length).1

/-- One round: the new pool and the chosen mask. -/
def osx2Stp (n : ℕ) (cm pl : List ℕ) : List ℕ × ℕ :=
  (osx2Keep n (cm.getD (osx2Pick n cm pl) 0) 0 pl, cm.getD (osx2Pick n cm pl) 0)

/-- The pool and the chosen masks after `j` rounds. -/
def osx2PSt (n : ℕ) (cm pl0 : List ℕ) : ℕ → List ℕ × List ℕ
  | 0 => (pl0, [])
  | j+1 => ((osx2Stp n cm (osx2PSt n cm pl0 j).1).1,
      (osx2PSt n cm pl0 j).2 ++ [(osx2Stp n cm (osx2PSt n cm pl0 j).1).2])

theorem osx2PSt_snoc (n : ℕ) (cm pl0 : List ℕ) (j : ℕ) : osx2PSt n cm pl0 (j+1) =
    ((osx2Stp n cm (osx2PSt n cm pl0 j).1).1,
      (osx2PSt n cm pl0 j).2 ++ [(osx2Stp n cm (osx2PSt n cm pl0 j).1).2]) := rfl

theorem osx2PSt_succ (n : ℕ) (cm : List ℕ) :
    ∀ (R : ℕ) (pl0 : List ℕ), osx2PSt n cm pl0 (R+1) =
      ((osx2PSt n cm (osx2Stp n cm pl0).1 R).1,
        (osx2Stp n cm pl0).2 :: (osx2PSt n cm (osx2Stp n cm pl0).1 R).2)
  | 0, pl0 => by simp [osx2PSt]
  | R+1, pl0 => by
      have ih := osx2PSt_succ n cm R pl0
      rw [osx2PSt_snoc n cm pl0 (R+1), ih, osx2PSt_snoc n cm (osx2Stp n cm pl0).1 R]
      simp

theorem osx2BSt_argmax {α : Type*} (cs : List α) (F : α → ℕ) (f : ℕ → ℕ)
    (hf : ∀ j (h : j < cs.length), f j = F cs[j]) :
    ∀ j, j ≤ cs.length → j = 0 ∨ ∃ h : (osx2BSt f j).1 < cs.length,
      (cs.take j).argmax F = some cs[(osx2BSt f j).1] ∧ F cs[(osx2BSt f j).1] = (osx2BSt f j).2 := by
  intro j
  induction j with
  | zero => intro _; exact Or.inl rfl
  | succ k ih =>
    intro hk
    right
    have hkl : k < cs.length := by omega
    have ht : cs.take (k+1) = cs.take k ++ [cs[k]] := by rw [List.take_add_one]; simp [hkl]
    have hfk := hf k hkl
    have e : osx2BSt f (k+1) = if (osx2BSt f k).2 < f k then (k, f k) else osx2BSt f k := rfl
    rcases ih (by omega) with h0 | ⟨hi, h1, h2⟩
    · subst h0
      have e1 : osx2BSt f (0+1) = (0, f 0) := by
        rw [e]
        by_cases hc : 0 < f 0
        · simp [osx2BSt, hc]
        · simp [osx2BSt, hc]; omega
      have hi' : (osx2BSt f (0+1)).1 < cs.length := by rw [e1]; exact hkl
      refine ⟨hi', ?_, ?_⟩
      · simp only [e1, ht, List.take_zero, List.nil_append, List.argmax_singleton]
      · simp only [e1]; exact hfk.symm
    · have hcmp : (osx2BSt f k).2 < f k ↔ F cs[(osx2BSt f k).1] < F cs[k] := by rw [← h2, hfk]
      by_cases hc : (osx2BSt f k).2 < f k
      · have e' : osx2BSt f (k+1) = (k, f k) := by rw [e, if_pos hc]
        have hi' : (osx2BSt f (k+1)).1 < cs.length := by rw [e']; exact hkl
        refine ⟨hi', ?_, ?_⟩
        · simp only [e', ht, List.argmax_concat, h1]
          rw [if_pos (hcmp.1 hc)]
        · simp only [e']; exact hfk.symm
      · have e' : osx2BSt f (k+1) = osx2BSt f k := by rw [e, if_neg hc]
        have hi' : (osx2BSt f (k+1)).1 < cs.length := by rw [e']; exact hi
        refine ⟨hi', ?_, ?_⟩
        · simp only [e', ht, List.argmax_concat, h1]
          rw [if_neg (fun h => hc (hcmp.2 h))]
        · simp only [e']; exact h2

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: list facts about the round model
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem osx2PSt_len (n : ℕ) (cm pl0 : List ℕ) : ∀ j, (osx2PSt n cm pl0 j).2.length = j
  | 0 => rfl
  | j+1 => by rw [osx2PSt_snoc]; simp [osx2PSt_len n cm pl0 j]

theorem osx2PSt_mem (n : ℕ) (cm pl0 : List ℕ) :
    ∀ j, ∀ x ∈ (osx2PSt n cm pl0 j).1, x ∈ pl0
  | 0 => fun x hx => hx
  | j+1 => by
      intro x hx
      rw [osx2PSt_snoc] at hx
      simp only [osx2Stp, osx2Keep, List.mem_filter] at hx
      exact osx2PSt_mem n cm pl0 j x hx.1

theorem osx2PSt_plen (n : ℕ) (cm pl0 : List ℕ) :
    ∀ j, (osx2PSt n cm pl0 j).1.length ≤ pl0.length
  | 0 => le_rfl
  | j+1 => by
      have := osx2PSt_plen n cm pl0 j
      rw [osx2PSt_snoc]
      simp only [osx2Stp, osx2Keep]
      exact (List.length_filter_le _ _).trans this

theorem osx2BSt_congr (f g : ℕ → ℕ) (N : ℕ) (h : ∀ j < N, f j = g j) :
    osx2BSt f N = osx2BSt g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have := ih (fun j hj => h j (by omega))
    simp only [osx2BSt, this, h N (by omega)]

theorem osx2Pick_lt (n : ℕ) (cm pl : List ℕ) (hcm : cm ≠ []) : osx2Pick n cm pl < cm.length := by
  have hf : ∀ j (h : j < cm.length), osx2Sc n (cm.getD j 0) pl = (fun x => osx2Sc n x pl) cm[j] := by
    intro j h; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  obtain ⟨hi, -⟩ := (osx2BSt_argmax cm (fun x => osx2Sc n x pl) _ hf cm.length le_rfl).resolve_left
    (by intro h; exact hcm (List.length_eq_zero_iff.mp h))
  exact hi

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: the main procedure `sgreedy` and its call steps

Locals `0 n, 1 ca, 2 nc, 3 qa, 4 nq, 5 R, 6 ws, 7 out, 8 P2, 9 m, 10 j, 11 idx, 12 mk, 13 Rr,
14 (call result)`. Library at `b`: `b` main, `b+1` pow2, `b+2` score, `b+3` best, `b+4` drop.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def osx2MainPre (b : ℕ) : List Sm :=
  [.call (b+1) [v 0] 8, .call (b+4) [k 0, v 3, v 4, v 0, v 8, v 6, k 1] 14, .set 9 (v 4),
   .set 13 (v 5), .cset (.eq (v 2) (k 0)) 13 (k 0)]

def osx2MainBody (b : ℕ) : List Sm :=
  [.call (b+3) [v 1, v 2, v 6, v 9, v 0, v 8] 11, .ld 12 (v 1 +' v 11), .st (v 7 +' v 10) (v 12),
   .call (b+4) [v 12, v 6, v 9, v 0, v 8, v 6, k 0] 9]

def osx2MainPost : List Sm := [.set 0 (v 13)]

def osx2Main (b : ℕ) : Stmt :=
  smStmt (osx2MainPre b) ;; (Stmt.for 10 (v 13) (smStmt (osx2MainBody b)) ;; smStmt osx2MainPost)

def osx2Lib (b : ℕ) : Program := [osx2Main b, h2q3osx1Pow, osx2Score, osx2Best b, osx2Drop]

section

variable {lim : Limits} {P : Program} {d : ℕ} {b B : ℕ}

theorem osx2_step_pow (s : SlSt) :
    Sm.step (osx2E b) (.call (b+1) [v 0] 8) s = ⟨Function.update s.ρ 8 (2^(s.ρ 0)), s.μ, s.r⟩ := by
  simp [Sm.step, slEv, osx2E]

theorem osx2_step_drop1 (s : SlSt) :
    Sm.step (osx2E b) (.call (b+4) [k 0, v 3, v 4, v 0, v 8, v 6, k 1] 14) s =
      ⟨Function.update s.ρ 14 (osx2DropSt s.μ (s.ρ 3) (s.ρ 6) 0 (s.ρ 0) 1 (s.ρ 4)).2,
        (osx2DropSt s.μ (s.ρ 3) (s.ρ 6) 0 (s.ρ 0) 1 (s.ρ 4)).1, s.r ∪ m3cells (s.ρ 6) (s.ρ 4)⟩ := by
  simp [Sm.step, slEv, osx2E]

theorem osx2_step_best (s : SlSt) :
    Sm.step (osx2E b) (.call (b+3) [v 1, v 2, v 6, v 9, v 0, v 8] 11) s =
      ⟨Function.update s.ρ 11 (osx2BSt (osx2BF s.μ (s.ρ 1) (s.ρ 6) (s.ρ 9) (s.ρ 0)) (s.ρ 2)).1,
        s.μ, s.r⟩ := by
  simp [Sm.step, slEv, osx2E]

theorem osx2_step_drop0 (s : SlSt) :
    Sm.step (osx2E b) (.call (b+4) [v 12, v 6, v 9, v 0, v 8, v 6, k 0] 9) s =
      ⟨Function.update s.ρ 9 (osx2DropSt s.μ (s.ρ 6) (s.ρ 6) (s.ρ 12) (s.ρ 0) 0 (s.ρ 9)).2,
        (osx2DropSt s.μ (s.ρ 6) (s.ρ 6) (s.ρ 12) (s.ρ 0) 0 (s.ρ 9)).1, s.r⟩ := by
  simp [Sm.step, slEv, osx2E]

theorem osx2_ad_best (hB : (B : ℤ) ≤ lim.word) (hp : P[b+3]? = some (osx2Best b))
    (hp2 : P[b+2]? = some osx2Score) (hdep : d < lim.depth) (ca nc ws m n : ℕ) (μ : ℕ → ℤ)
    (r r0 : Set ℤ) (hr : r ⊆ r0) (hnB : 2^n*2+1 ≤ B) (hsB : lim.space ≤ B) (hsp : ws+m ≤ lim.space)
    (hcsp : ca+nc ≤ lim.space)
    (hca : ∀ j < nc, (μ (ca+j)).toNat < 2^n ∧ 0 ≤ μ (ca+j) ∧ ((ca+j : ℕ) : ℤ) ∈ r)
    (hpool : ∀ i < m, (μ (ws+i)).toNat < 2^n ∧ 0 ≤ μ (ws+i) ∧ ((ws+i : ℕ) : ℤ) ∈ r)
    (hm : (m : ℤ) ≤ lim.word) (hn : (n : ℤ) ≤ lim.word) (hnc : (nc : ℤ) ≤ lim.word) :
    IMeets lim P (b+3) d [(ca : ℤ), (nc : ℤ), (ws : ℤ), (m : ℤ), (n : ℤ), ((2^n : ℕ) : ℤ)] μ r0
      ((osx2E b).Tc (b+3) [ca, nc, ws, m, n, 2^n])
      fun ret μ' r' => ret = (((osx2E b).O (b+3) [ca, nc, ws, m, n, 2^n] μ : ℕ) : ℤ) ∧
        μ' = (osx2E b).Mf (b+3) [ca, nc, ws, m, n, 2^n] μ ∧
        (osx2E b).Rf (b+3) [ca, nc, ws, m, n, 2^n] r ⊆ r' := by
  refine (osx2_best_imeets (lim := lim) (P := P) (d := d) (b := b) hB hp hp2 hdep ca nc ws m n μ r0
    hnB hsB hsp hcsp (fun j hj => ⟨(hca j hj).1, (hca j hj).2.1, hr (hca j hj).2.2⟩)
    (fun j hj => ⟨(hpool j hj).1, (hpool j hj).2.1, hr (hpool j hj).2.2⟩) hm hn hnc).mono
    (by simp [osx2E]) ?_
  rintro ret μ' r' ⟨h1, h2, h3⟩
  refine ⟨by simpa [osx2E, osx2BF] using h1, by simpa [osx2E] using h2, ?_⟩
  simpa [osx2E] using hr.trans h3

theorem osx2_ok_best (s : SlSt) (hB : (B : ℤ) ≤ lim.word) (hdep : d+1 < lim.depth)
    (hp : P[b+3]? = some (osx2Best b)) (hp2 : P[b+2]? = some osx2Score)
    (h8 : s.ρ 8 = 2^(s.ρ 0)) (hnB : 2^(s.ρ 0)*2+1 ≤ B) (hsB : lim.space ≤ B)
    (hsp : s.ρ 6 + s.ρ 9 ≤ lim.space) (hcsp : s.ρ 1 + s.ρ 2 ≤ lim.space)
    (hca : ∀ j < s.ρ 2, (s.μ (s.ρ 1+j)).toNat < 2^(s.ρ 0) ∧ 0 ≤ s.μ (s.ρ 1+j) ∧
      ((s.ρ 1+j : ℕ) : ℤ) ∈ s.r)
    (hpool : ∀ i < s.ρ 9, (s.μ (s.ρ 6+i)).toNat < 2^(s.ρ 0) ∧ 0 ≤ s.μ (s.ρ 6+i) ∧
      ((s.ρ 6+i : ℕ) : ℤ) ∈ s.r)
    (hm : ((s.ρ 9 : ℕ) : ℤ) ≤ lim.word) (hn : ((s.ρ 0 : ℕ) : ℤ) ≤ lim.word)
    (hnc : ((s.ρ 2 : ℕ) : ℤ) ≤ lim.word) :
    Sm.ok (osx2E b) lim P d B (.call (b+3) [v 1, v 2, v 6, v 9, v 0, v 8] 11) s := by
  refine ⟨by simp [slRok], by omega, by simp [osx2E], fun r0 hr0 => ?_⟩
  have := osx2_ad_best (d := d+1) hB hp hp2 hdep (s.ρ 1) (s.ρ 2) (s.ρ 6) (s.ρ 9) (s.ρ 0) s.μ s.r r0
    hr0 hnB hsB hsp hcsp hca hpool hm hn hnc
  simpa only [List.map_cons, List.map_nil, slEv, h8] using this

theorem osx2_ok_drop (s : SlSt) (ps pd pm pn pf : ℕ) (pk : ℕ) (hB : (B : ℤ) ≤ lim.word)
    (hdep : d < lim.depth) (hp : P[b+4]? = some osx2Drop) (args : List Expr) (x : ℕ)
    (hargs : ∀ e ∈ args, slRok s.ρ B e)
    (hmap : args.map (slEv s.ρ) = [pk, ps, pm, pn, 2^pn, pd, pf])
    (hmk : pk < 2^pn) (hnB : 2^pn*2+1 ≤ B) (hsB : lim.space ≤ B) (hsp : ps+pm ≤ lim.space)
    (hdsp : pd+pm ≤ lim.space) (hd : ps = pd ∨ ps+pm ≤ pd)
    (hpool : ∀ j < pm, (s.μ (ps+j)).toNat < 2^pn ∧ 0 ≤ s.μ (ps+j) ∧ ((ps+j : ℕ) : ℤ) ∈ s.r)
    (hm : (pm : ℤ) ≤ lim.word) (hn : (pn : ℤ) ≤ lim.word) :
    Sm.ok (osx2E b) lim P d B (.call (b+4) args x) s := by
  refine ⟨hargs, hdep, ?_, fun r0 hr0 => ?_⟩
  · rw [hmap]; by_cases hf : pf = 1 <;> simp [osx2E, hf]
  · rw [hmap]
    have := osx2_ad_drop (d := d+1) hB hp pk ps pm pn pd pf hmk s.μ s.r r0 hr0 hnB hsB hsp hdsp hd
      hpool hm hn
    simpa only [List.map_cons, List.map_nil, slEv] using this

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
# shells X2: one round of the main loop (state level)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {b B : ℕ}

theorem osx2_step_ld (s : SlSt) :
    Sm.step (osx2E b) (.ld 12 (v 1 +' v 11)) s =
      ⟨Function.update s.ρ 12 (s.μ (s.ρ 1 + s.ρ 11)).toNat, s.μ, s.r⟩ := by
  simp [Sm.step, slEv]

theorem osx2_step_st (s : SlSt) :
    Sm.step (osx2E b) (.st (v 7 +' v 10) (v 12)) s =
      ⟨s.ρ, Function.update s.μ (s.ρ 7 + s.ρ 10) ((s.ρ 12 : ℕ) : ℤ),
        insert (((s.ρ 7 + s.ρ 10 : ℕ)) : ℤ) s.r⟩ := by
  simp [Sm.step, slEv]

/-- The chosen index. -/
def osx2MIdx (s : SlSt) : ℕ := (osx2BSt (osx2BF s.μ (s.ρ 1) (s.ρ 6) (s.ρ 9) (s.ρ 0)) (s.ρ 2)).1

/-- The chosen mask. -/
def osx2MMk (s : SlSt) : ℕ := (s.μ (s.ρ 1 + osx2MIdx s)).toNat

/-- The memory after writing the mask to `out`. -/
def osx2MMu3 (s : SlSt) : ℕ → ℤ := Function.update s.μ (s.ρ 7 + s.ρ 10) ((osx2MMk s : ℕ) : ℤ)

/-- The drop. -/
def osx2MDrop (s : SlSt) : (ℕ → ℤ) × ℕ :=
  osx2DropSt (osx2MMu3 s) (s.ρ 6) (s.ρ 6) (osx2MMk s) (s.ρ 0) 0 (s.ρ 9)

theorem osx2_main_run (s : SlSt) :
    smRun (osx2E b) (osx2MainBody b) s =
      ⟨fun x => if x = 9 then (osx2MDrop s).2 else if x = 12 then osx2MMk s
        else if x = 11 then osx2MIdx s else s.ρ x, (osx2MDrop s).1,
        insert (((s.ρ 7 + s.ρ 10 : ℕ)) : ℤ) s.r⟩ := by
  simp only [smRun, osx2MainBody]
  rw [osx2_step_best, osx2_step_ld, osx2_step_st, osx2_step_drop0]
  simp only [osx2MDrop, osx2MMu3, osx2MMk, osx2MIdx, Function.update_apply]
  congr 1
  funext x
  simp
  split_ifs <;> simp_all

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
# shells X2: the main loop invariant
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The static data of a call of `sgreedy`. -/
structure OSX2Ctx (lim : Limits) (n R ca nc qa nq ws out : ℕ) (cm pl0 : List ℕ) (μ : ℕ → ℤ)
    (r0 : Set ℤ) : Prop where
  hcm : ∀ x ∈ cm, x < 2^n
  hpl : ∀ x ∈ pl0, x < 2^n
  hcl : cm.length = nc
  hpll : pl0.length = nq
  hcseg : ∀ i (h : i < cm.length), μ (ca+i) = ((cm[i] : ℕ) : ℤ)
  hpseg : ∀ i (h : i < pl0.length), μ (qa+i) = ((pl0[i] : ℕ) : ℤ)
  hcr : ∀ i < nc, ((ca+i : ℕ) : ℤ) ∈ r0
  hpr : ∀ i < nq, ((qa+i : ℕ) : ℤ) ∈ r0
  h1 : ca+nc ≤ ws
  h2 : qa+nq ≤ ws
  h3 : ws+nq ≤ out
  h4 : out+R ≤ lim.space

def osx2MInv (n ca nc qa nq R ws out : ℕ) (cm pl0 : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ)
    (s : SlSt) : Prop :=
  s.ρ 0 = n ∧ s.ρ 1 = ca ∧ s.ρ 2 = nc ∧ s.ρ 3 = qa ∧ s.ρ 4 = nq ∧ s.ρ 5 = R ∧ s.ρ 6 = ws ∧
    s.ρ 7 = out ∧ s.ρ 8 = 2^n ∧ s.ρ 9 = (osx2PSt n cm pl0 j).1.length ∧ s.ρ 10 = j ∧
    s.ρ 13 = (if nc = 0 then 0 else R) ∧
    (∀ i (h : i < (osx2PSt n cm pl0 j).1.length),
      s.μ (ws+i) = (((osx2PSt n cm pl0 j).1[i] : ℕ) : ℤ)) ∧
    (∀ i (h : i < (osx2PSt n cm pl0 j).2.length),
      s.μ (out+i) = (((osx2PSt n cm pl0 j).2[i] : ℕ) : ℤ)) ∧
    (∀ y, (y < ws ∨ ws+nq ≤ y) → (y < out ∨ out+j ≤ y) → s.μ y = μ y) ∧
    r0 ⊆ s.r ∧ m3cells ws nq ⊆ s.r ∧ (∀ i < j, ((out+i : ℕ) : ℤ) ∈ s.r)

section

variable {lim : Limits} {b : ℕ} {n R ca nc qa nq ws out : ℕ} {cm pl0 : List ℕ} {μ : ℕ → ℤ}
  {r0 : Set ℤ}

/-- The chosen index is the model's pick. -/
theorem osx2_main_idx (C : OSX2Ctx lim n R ca nc qa nq ws out cm pl0 μ r0) (j : ℕ) (s : SlSt)
    (hs : osx2MInv n ca nc qa nq R ws out cm pl0 μ r0 j s) :
    osx2MIdx s = osx2Pick n cm (osx2PSt n cm pl0 j).1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h13, hp, ho, hy, hr, hc, hrc⟩ := hs
  unfold osx2MIdx osx2Pick
  rw [h0, h1, h2, h6, h9, ← C.hcl]
  congr 1
  apply osx2BSt_congr
  intro i hi
  have hcl := C.hcl
  have c1 := C.h1
  have c3 := C.h3
  have hi' : i < cm.length := by omega
  have e1 : s.μ (ca+i) = ((cm[i] : ℕ) : ℤ) := by
    rw [hy (ca+i) (Or.inl (by omega)) (Or.inl (by omega))]
    exact C.hcseg i hi'
  have e2 : osx2BF s.μ ca ws (osx2PSt n cm pl0 j).1.length n i =
      osx2Sc n cm[i] (osx2PSt n cm pl0 j).1 := by
    unfold osx2BF
    rw [e1, Int.toNat_natCast, osx2ScoreM_seg s.μ ws n cm[i] _ hp _ le_rfl, List.take_length]
  rw [e2]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']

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
# shells X2: one round preserves the invariant
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {b : ℕ} {n R ca nc qa nq ws out : ℕ} {cm pl0 : List ℕ} {μ : ℕ → ℤ}
  {r0 : Set ℤ}

theorem osx2_main_mk (C : OSX2Ctx lim n R ca nc qa nq ws out cm pl0 μ r0) (hnc : nc ≠ 0) (j : ℕ)
    (s : SlSt) (hs : osx2MInv n ca nc qa nq R ws out cm pl0 μ r0 j s) :
    osx2Pick n cm (osx2PSt n cm pl0 j).1 < cm.length ∧
      osx2MMk s = cm.getD (osx2Pick n cm (osx2PSt n cm pl0 j).1) 0 := by
  have hidx := osx2_main_idx C j s hs
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h13, hp, ho, hy, hr, hc, hrc⟩ := hs
  have hcl := C.hcl
  have c1 := C.h1
  have c3 := C.h3
  have hpick : osx2Pick n cm (osx2PSt n cm pl0 j).1 < cm.length :=
    osx2Pick_lt n cm _ (by intro h; subst h; simp at hcl; omega)
  refine ⟨hpick, ?_⟩
  unfold osx2MMk
  rw [hidx, h1]
  have : s.μ (ca + osx2Pick n cm (osx2PSt n cm pl0 j).1) =
      ((cm[osx2Pick n cm (osx2PSt n cm pl0 j).1] : ℕ) : ℤ) := by
    rw [hy _ (Or.inl (by omega)) (Or.inl (by omega))]
    exact C.hcseg _ hpick
  rw [this, Int.toNat_natCast]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpick]

theorem osx2_main_succ (C : OSX2Ctx lim n R ca nc qa nq ws out cm pl0 μ r0) (hnc : nc ≠ 0) (j : ℕ)
    (hj : j < R) (s : SlSt) (hs : osx2MInv n ca nc qa nq R ws out cm pl0 μ r0 j s) :
    osx2MInv n ca nc qa nq R ws out cm pl0 μ r0 (j+1)
      { smRun (osx2E b) (osx2MainBody b) s with
        ρ := Function.update (smRun (osx2E b) (osx2MainBody b) s).ρ 10 (j+1) } := by
  obtain ⟨hpick, hmk⟩ := osx2_main_mk C hnc j s hs
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h13, hp, ho, hy, hr, hc, hrc⟩ := hs
  have hplen := osx2PSt_plen n cm pl0 j
  have hOlen := osx2PSt_len n cm pl0 j
  have hpll := C.hpll
  have c3 := C.h3
  have c4 := C.h4
  have hsucc := osx2PSt_snoc n cm pl0 j
  generalize hPj : (osx2PSt n cm pl0 j).1 = Pj at *
  generalize hOj : (osx2PSt n cm pl0 j).2 = Oj at *
  have hμ3 : ∀ i (h : i < Pj.length), osx2MMu3 s (ws+i) = ((Pj[i] : ℕ) : ℤ) := by
    intro i h
    unfold osx2MMu3
    rw [Function.update_apply, if_neg (by rw [h7, h10]; omega)]
    exact hp i h
  obtain ⟨d1, d2, d3⟩ := osx2DropSt_content (osx2MMu3 s) ws ws (osx2MMk s) n 0 Pj.length
    (Or.inl rfl) Pj hμ3 rfl Pj.length le_rfl
  rw [List.take_length] at d1 d2
  have hD : osx2MDrop s = osx2DropSt (osx2MMu3 s) ws ws (osx2MMk s) n 0 Pj.length := by
    unfold osx2MDrop; rw [h6, h0, h9]
  have hP' : (osx2PSt n cm pl0 (j+1)).1 = osx2Keep n (osx2MMk s) 0 Pj := by
    rw [hsucc]; simp only [osx2Stp, hmk]
  have hO' : (osx2PSt n cm pl0 (j+1)).2 = Oj ++ [osx2MMk s] := by
    rw [hsucc]; simp only [osx2Stp, hmk]
  rw [osx2_main_run, hD]
  simp only [osx2MInv, hP', hO']
  have hmq : ∀ x, 0 ≤ x → x ≤ 13 → True := fun _ _ _ => trivial
  have hlenK : (osx2Keep n (osx2MMk s) 0 Pj).length ≤ Pj.length := List.length_filter_le _ _
  refine ⟨by simp [h0], by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5],
    by simp [h6], by simp [h7], by simp [h8], by simp [d1], by simp, by simp [h13], ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro i hi
    rw [d2 i hi]
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    rw [d3 _ (Or.inr (by omega))]
    unfold osx2MMu3
    rw [Function.update_apply]
    by_cases hij : i < j
    · rw [if_neg (by rw [h7, h10]; omega), ho i (by omega), List.getElem_append_left (by omega)]
    · have : i = j := by omega
      subst this
      rw [if_pos (by rw [h7, h10])]
      simp [hOlen]
  · intro y hy1 hy2
    rw [d3 y (by omega)]
    unfold osx2MMu3
    rw [Function.update_apply, if_neg (by rw [h7, h10]; omega)]
    exact hy y hy1 (by omega)
  · exact hr.trans (Set.subset_insert _ _)
  · exact hc.trans (Set.subset_insert _ _)
  · intro i hi
    by_cases hij : i < j
    · exact Set.mem_insert_of_mem _ (hrc i hij)
    · have : i = j := by omega
      subst this
      rw [h7, h10]
      exact Set.mem_insert _ _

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
# shells X2: the round's side conditions and cost
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The environment of a call of `sgreedy`. -/
structure OSX2Run (lim : Limits) (P : Program) (d B b n : ℕ) : Prop where
  hB : (B : ℤ) ≤ lim.word
  hdep : d+1 < lim.depth
  hp1 : P[b+1]? = some h2q3osx1Pow
  hp2 : P[b+2]? = some osx2Score
  hp3 : P[b+3]? = some (osx2Best b)
  hp4 : P[b+4]? = some osx2Drop
  hnB : 2^n*2+1 ≤ B
  hsB : lim.space ≤ B

theorem OSX2Run.cast {lim : Limits} {P : Program} {d B b n : ℕ} (E : OSX2Run lim P d B b n) (x : ℕ)
    (hx : x ≤ B) : (x : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hx) E.hB

section

variable {lim : Limits} {P : Program} {d B b : ℕ} {n R ca nc qa nq ws out : ℕ} {cm pl0 : List ℕ}
  {μ : ℕ → ℤ} {r0 : Set ℤ}

theorem osx2_s2 (s : SlSt) :
    Sm.step (osx2E b) (.ld 12 (v 1 +' v 11)) (Sm.step (osx2E b) (.call (b+3) [v 1, v 2, v 6, v 9, v 0, v 8] 11) s) =
      ⟨Function.update (Function.update s.ρ 11 (osx2MIdx s)) 12 (osx2MMk s), s.μ, s.r⟩ := by
  rw [osx2_step_best, osx2_step_ld]
  simp [osx2MMk, osx2MIdx, Function.update_apply]

theorem osx2_s3 (s : SlSt) :
    Sm.step (osx2E b) (.st (v 7 +' v 10) (v 12)) (Sm.step (osx2E b) (.ld 12 (v 1 +' v 11))
      (Sm.step (osx2E b) (.call (b+3) [v 1, v 2, v 6, v 9, v 0, v 8] 11) s)) =
      ⟨Function.update (Function.update s.ρ 11 (osx2MIdx s)) 12 (osx2MMk s), osx2MMu3 s,
        insert (((s.ρ 7 + s.ρ 10 : ℕ)) : ℤ) s.r⟩ := by
  rw [osx2_s2, osx2_step_st]
  simp [osx2MMu3, Function.update_apply]

theorem osx2_main_ok (E : OSX2Run lim P d B b n) (C : OSX2Ctx lim n R ca nc qa nq ws out cm pl0 μ r0)
    (hnc : nc ≠ 0) (j : ℕ) (hj : j < R) (s : SlSt)
    (hs : osx2MInv n ca nc qa nq R ws out cm pl0 μ r0 j s) :
    smOk (osx2E b) lim P d B (osx2MainBody b) s := by
  obtain ⟨hpick, hmk⟩ := osx2_main_mk C hnc j s hs
  have hidx := osx2_main_idx C j s hs
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h13, hp, ho, hy, hr, hc, hrc⟩ := hs
  have hplen := osx2PSt_plen n cm pl0 j
  have hpll := C.hpll
  have hcl := C.hcl
  have c1 := C.h1
  have c3 := C.h3
  have c4 := C.h4
  have hmem := osx2PSt_mem n cm pl0 j
  generalize hPj : (osx2PSt n cm pl0 j).1 = Pj at *
  have hmkv : osx2MMk s < 2^n := by
    rw [hmk]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpick, Option.getD_some]
    exact C.hcm _ (List.getElem_mem _)
  have hcaM : ∀ i < nc, (s.μ (ca+i)).toNat < 2^n ∧ 0 ≤ s.μ (ca+i) ∧ ((ca+i : ℕ) : ℤ) ∈ s.r := by
    intro i hi
    have hi' : i < cm.length := by omega
    rw [hy _ (Or.inl (by omega)) (Or.inl (by omega)), C.hcseg i hi']
    exact ⟨by simpa using C.hcm _ (List.getElem_mem hi'), by positivity, hr (C.hcr i hi)⟩
  have hpoM : ∀ i < Pj.length, (s.μ (ws+i)).toNat < 2^n ∧ 0 ≤ s.μ (ws+i) ∧
      ((ws+i : ℕ) : ℤ) ∈ s.r := by
    intro i hi
    rw [hp i hi]
    refine ⟨by simpa using C.hpl _ (hmem _ (List.getElem_mem hi)), by positivity, hc ?_⟩
    simp only [m3cells, Set.mem_ofPred_eq]; push_cast; omega
  have hnB := E.hnB
  have hsB := E.hsB
  have hBv : ∀ x, x ≤ lim.space → x ≤ B := fun x hx => hx.trans E.hsB
  simp only [smOk, osx2MainBody]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · refine osx2_ok_best s E.hB E.hdep E.hp3 E.hp2 (by rw [h8, h0]) (by rw [h0]; exact E.hnB) E.hsB
      (by rw [h6, h9]; omega) (by rw [h1, h2]; omega) ?_ ?_ ?_ ?_ ?_
    · rw [h1, h0, h2]; exact hcaM
    · rw [h6, h0, h9]; exact hpoM
    · rw [h9]; exact E.cast _ (hBv _ (by omega))
    · rw [h0]; exact E.cast _ (by have := Nat.lt_two_pow_self (n := n); omega)
    · rw [h2]; exact E.cast _ (hBv _ (by omega))
  · have hi : osx2MIdx s < nc := by rw [hidx]; omega
    have hI : (osx2BSt (osx2BF s.μ (s.ρ 1) (s.ρ 6) (s.ρ 9) (s.ρ 0)) (s.ρ 2)).1 = osx2MIdx s := rfl
    rw [osx2_step_best]
    simp only [Sm.ok, slRok, slEv, Function.update_apply, hI]
    simp only [h1, show (1:ℕ) ≠ 11 by norm_num, show (11:ℕ) = 11 from rfl, if_true, if_false,
      true_and, and_true, ne_eq, not_false_eq_true, ite_false, ite_true]
    have hcaM' := hcaM (osx2MIdx s) hi
    refine ⟨by omega, by omega, ?_, ?_⟩
    · have := hcaM'.2.2; simpa using this
    · exact hcaM'.2.1
  · rw [osx2_s2]
    simp only [Sm.ok, slRok, slEv, Function.update_apply]
    simp only [show (7:ℕ) ≠ 12 by norm_num, show (7:ℕ) ≠ 11 by norm_num,
      show (10:ℕ) ≠ 12 by norm_num, show (10:ℕ) ≠ 11 by norm_num, if_false, h7, h10, ite_false]
    refine ⟨⟨trivial, trivial, by omega⟩, trivial, by omega⟩
  · rw [osx2_s3]
    have hnot : ∀ i < Pj.length, ws + i ≠ out + j := fun i hi => by omega
    refine osx2_ok_drop (ps := ws) (pd := ws) (pm := Pj.length) (pn := n) (pf := 0)
      (pk := osx2MMk s) _ E.hB (by have := E.hdep; omega) E.hp4 _ 9 ?_ ?_ hmkv E.hnB E.hsB
      (by omega) (by omega) (Or.inl rfl) ?_ ?_ ?_
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok]
    · simp [slEv, Function.update_apply, h6, h9, h0, h8]
    · intro i hi
      have := hpoM i hi
      have hne : ws + i ≠ s.ρ 7 + s.ρ 10 := by rw [h7, h10]; exact hnot i hi
      simp only [osx2MMu3, Function.update_apply, hne, if_false]
      exact ⟨this.1, this.2.1, Set.mem_insert_of_mem _ this.2.2⟩
    · exact E.cast _ (hBv _ (by omega))
    · exact E.cast _ (by have := Nat.lt_two_pow_self (n := n); omega)

theorem osx2_main_cost (s : SlSt) :
    smCost (osx2E b) (osx2MainBody b) s =
      300*(s.ρ 2+1)*(s.ρ 9+1)*(s.ρ 0+1) + 100*(s.ρ 9+1)*(s.ρ 0+1) + 27 := by
  have hTcb : ∀ vals : List ℕ, (osx2E b).Tc (b+3) vals =
      300*(vals.getD 1 0+1)*(vals.getD 3 0+1)*(vals.getD 4 0+1) := by
    intro vals; simp [osx2E]
  have hTcd : ∀ vals : List ℕ, (osx2E b).Tc (b+4) vals = 100*(vals.getD 2 0+1)*(vals.getD 3 0+1) := by
    intro vals; simp [osx2E]
  simp only [smCost, osx2MainBody]
  rw [osx2_s3]
  simp only [Sm.cost, hTcb, hTcd, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    smCost]
  simp [slEv, Function.update_apply]
  ring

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
# shells X2: the prologue of `sgreedy` (power of two, pool copy)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem osx2Keep_flag1 (n mk : ℕ) (l : List ℕ) : osx2Keep n mk 1 l = l := by
  simp [osx2Keep]

section

variable {lim : Limits} {P : Program} {d B b : ℕ} {n R ca nc qa nq ws out : ℕ} {cm pl0 : List ℕ}
  {μ : ℕ → ℤ} {r0 : Set ℤ}

/-- The state after the prologue. -/
theorem osx2_pre_run :
    smRun (osx2E b) (osx2MainPre b) (m3init [n, ca, nc, qa, nq, R, ws, out] μ r0) =
      ⟨fun x => if x = 13 then (if nc = 0 then 0 else R) else if x = 9 then nq
        else if x = 14 then (osx2DropSt μ qa ws 0 n 1 nq).2 else if x = 8 then 2^n
        else (m3init [n, ca, nc, qa, nq, R, ws, out] μ r0).ρ x,
        (osx2DropSt μ qa ws 0 n 1 nq).1, r0 ∪ m3cells ws nq⟩ := by
  simp only [smRun, osx2MainPre]
  rw [osx2_step_pow, osx2_step_drop1]
  by_cases hnc : nc = 0
  · simp [Sm.step, slEv, Cn.b, m3init, hnc, Function.update_apply]
    funext x
    split_ifs <;> simp_all
  · simp [Sm.step, slEv, Cn.b, m3init, hnc, Function.update_apply]
    funext x
    split_ifs <;> simp_all

theorem osx2_pre_inv (C : OSX2Ctx lim n R ca nc qa nq ws out cm pl0 μ r0) :
    osx2MInv n ca nc qa nq R ws out cm pl0 μ r0 0
      (smIter (osx2E b) (osx2MainBody b) 10
        (smRun (osx2E b) (osx2MainPre b) (m3init [n, ca, nc, qa, nq, R, ws, out] μ r0)) 0) := by
  have htk : pl0.take nq = pl0 := by rw [← C.hpll, List.take_length]
  obtain ⟨d1, d2, d3⟩ := osx2DropSt_content μ qa ws 0 n 1 nq (Or.inr C.h2) pl0 C.hpseg
    C.hpll.symm nq le_rfl
  rw [htk, osx2Keep_flag1] at d1 d2
  have hc1 := C.hpll
  simp only [smIter]
  rw [osx2_pre_run]
  simp only [osx2MInv, osx2PSt, Function.update_apply, m3init, List.getD]
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    by simp [hc1], by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; exact d2 i hi
  · intro i hi; simp at hi
  · intro y hy1 hy2; exact d3 y hy1
  · exact Set.subset_union_left
  · exact Set.subset_union_right
  · intro i hi; omega

theorem osx2_ok_pow (E : OSX2Run lim P d B b n) (s : SlSt) (h0 : s.ρ 0 = n) :
    Sm.ok (osx2E b) lim P d B (.call (b+1) [v 0] 8) s := by
  refine ⟨by simp [slRok], by have := E.hdep; omega, by simp [osx2E], fun r0' hr0' => ?_⟩
  have := osx2_ad_pow (d := d+1) E.hB E.hp1 n (by have := Nat.lt_two_pow_self (n := n); have := E.hnB; omega)
    s.μ s.r r0' hr0' (E.cast _ (by have := Nat.lt_two_pow_self (n := n); have := E.hnB; omega))
  simpa only [List.map_cons, List.map_nil, slEv, h0] using this

theorem osx2_pre_ok (E : OSX2Run lim P d B b n) (C : OSX2Ctx lim n R ca nc qa nq ws out cm pl0 μ r0)
    (hnq : nq + ws ≤ lim.space) :
    smOk (osx2E b) lim P d B (osx2MainPre b) (m3init [n, ca, nc, qa, nq, R, ws, out] μ r0) := by
  have hnB := E.hnB
  have hsB := E.hsB
  have c2 := C.h2
  have c3 := C.h3
  have c4 := C.h4
  have hpllc := C.hpll
  have hn2 := Nat.lt_two_pow_self (n := n)
  simp only [smOk, osx2MainPre]
  refine ⟨osx2_ok_pow E _ (by simp [m3init]), ?_, ?_⟩
  · rw [osx2_step_pow]
    refine osx2_ok_drop (ps := qa) (pd := ws) (pm := nq) (pn := n) (pf := 1) (pk := 0) _ E.hB
      (by have := E.hdep; omega) E.hp4 _ 14 ?_ ?_ (by positivity) hnB hsB (by omega) (by omega)
      (Or.inr c2) ?_ (E.cast _ (by omega)) (E.cast _ (by omega))
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok] <;> omega
    · simp [slEv, Function.update_apply, m3init]
    · intro i hi
      simp only [m3init]
      have hi' : i < pl0.length := by omega
      rw [C.hpseg i hi']
      exact ⟨by simpa using C.hpl _ (List.getElem_mem hi'), by positivity, C.hpr i hi⟩
  · simp [Sm.ok, slRok, Cn.ok, Cn.b]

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
# shells X2: the main loop and the procedure as an `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B b : ℕ} {n R ca nc qa nq ws out : ℕ} {cm pl0 : List ℕ}
  {μ : ℕ → ℤ} {r0 : Set ℤ}

theorem osx2_pre_cost :
    smCost (osx2E b) (osx2MainPre b) (m3init [n, ca, nc, qa, nq, R, ws, out] μ r0) =
      13*n + 14 + 100*(nq+1)*(n+1) + 22 := by
  have hTcp : ∀ vals : List ℕ, (osx2E b).Tc (b+1) vals = 13*vals.getD 0 0+14 := by
    intro vals; simp [osx2E]
  have hTcd : ∀ vals : List ℕ, (osx2E b).Tc (b+4) vals = 100*(vals.getD 2 0+1)*(vals.getD 3 0+1) := by
    intro vals; simp [osx2E]
  simp only [smCost, osx2MainPre]
  rw [osx2_step_pow, osx2_step_drop1]
  simp only [Sm.cost, hTcp, hTcd, Expr.cost, Cn.cost, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, smCost]
  simp [slEv, Function.update_apply, m3init]
  ring

theorem osx2_main_iter (E : OSX2Run lim P d B b n) (C : OSX2Ctx lim n R ca nc qa nq ws out cm pl0 μ r0)
    (hnc : nc ≠ 0) :
    ∀ j ≤ R, osx2MInv n ca nc qa nq R ws out cm pl0 μ r0 j
      (smIter (osx2E b) (osx2MainBody b) 10
        (smRun (osx2E b) (osx2MainPre b) (m3init [n, ca, nc, qa, nq, R, ws, out] μ r0)) j) := by
  intro j
  induction j with
  | zero => intro _; exact osx2_pre_inv C
  | succ j ih =>
    intro hj
    have := osx2_main_succ (b := b) C hnc j (by omega) _ (ih (by omega))
    simpa only [smIter] using this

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
# shells X2: `sgreedy` as an `IMeets`, in terms of the list model
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B b : ℕ} {n R ca nc qa nq ws out : ℕ} {cm pl0 : List ℕ}
  {μ : ℕ → ℤ} {r0 : Set ℤ}

theorem osx2_main_imeets (E : OSX2Run lim P d B b n) (C : OSX2Ctx lim n R ca nc qa nq ws out cm pl0 μ r0)
    {p : ℕ} (hp : P[p]? = some (osx2Main b)) :
    IMeets lim P p d [(n : ℤ), (ca : ℤ), (nc : ℤ), (qa : ℤ), (nq : ℤ), (R : ℤ), (ws : ℤ), (out : ℤ)]
      μ r0 (500*((n+1)*(R+1)*(nc+1)*(nq+1)))
      fun ret μ' r' => ret = (((if nc = 0 then 0 else R : ℕ)) : ℤ) ∧
        SameOn (fun y => (y < ws ∨ ws+nq ≤ y) ∧ (y < out ∨ out+R ≤ y)) μ μ' ∧ r0 ⊆ r' ∧
        (∀ i < (if nc = 0 then 0 else R), ((out+i : ℕ) : ℤ) ∈ r') ∧
        ∀ i (h : i < (osx2PSt n cm pl0 (if nc = 0 then 0 else R)).2.length),
          μ' (out+i) = (((osx2PSt n cm pl0 (if nc = 0 then 0 else R)).2[i] : ℕ) : ℤ) := by
  have hnB := E.hnB
  have hsB := E.hsB
  have c2 := C.h2
  have c3 := C.h3
  have c4 := C.h4
  have hn2 := Nat.lt_two_pow_self (n := n)
  have hit : ∀ j ≤ (if nc = 0 then 0 else R), osx2MInv n ca nc qa nq R ws out cm pl0 μ r0 j
      (smIter (osx2E b) (osx2MainBody b) 10
        (smRun (osx2E b) (osx2MainPre b) (m3init [n, ca, nc, qa, nq, R, ws, out] μ r0)) j) := by
    by_cases hnc : nc = 0
    · intro j hj
      simp only [hnc, if_true, nonpos_iff_eq_zero] at hj
      subst hj; exact osx2_pre_inv C
    · simp only [hnc, if_false]; exact osx2_main_iter E C hnc
  generalize hRr : (if nc = 0 then 0 else R) = Rr at hit
  have hRrR : Rr ≤ R := by rw [← hRr]; split_ifs <;> omega
  have h := m3proc3_imeets (lim := lim) (P := P) (d := d) (osx2E b) E.hB (osx2MainPre b) osx2MainPost
    (osx2MainBody b) 10 (v 13) Rr [n, ca, nc, qa, nq, R, ws, out] μ r0 hp
    (osx2_pre_ok E C (by omega)) (by simp [osx2MainBody, Sm.dest]) ?_ ?_ ?_ (E.cast _ (by omega))
  rotate_left
  · intro j hj
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h13, -⟩ := hit j hj
    exact ⟨trivial, by simpa [slEv, hRr] using h13⟩
  · intro j hj
    have hj0 := hj
    have hnc : nc ≠ 0 := by intro h0; rw [← hRr] at hj; simp [h0] at hj
    rw [← hRr] at hj; simp only [hnc, if_false] at hj
    exact osx2_main_ok E C hnc j hj _ (hit j hj0.le)
  · simp [osx2MainPost, smOk, Sm.ok, slRok]
  refine (by simpa using h : IMeets lim P p d [(n : ℤ), (ca : ℤ), (nc : ℤ), (qa : ℤ), (nq : ℤ), (R : ℤ),
    (ws : ℤ), (out : ℤ)] μ r0 _ _).mono ?_ ?_
  · unfold m3cost
    rw [osx2_pre_cost]
    set X := (nc+1)*(nq+1)*(n+1) with hX
    have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hnX : n + 1 ≤ X := by
      have : 1 ≤ (nc+1)*(nq+1) := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc n + 1 = 1*(n+1) := by ring
        _ ≤ (nc+1)*(nq+1)*(n+1) := Nat.mul_le_mul_right _ this
    have hqX : (nq+1)*(n+1) ≤ X := by
      calc (nq+1)*(n+1) = 1*((nq+1)*(n+1)) := by ring
        _ ≤ (nc+1)*((nq+1)*(n+1)) := Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le _))
        _ = X := by rw [hX]; ring
    have hterm : ∀ j ∈ Finset.range Rr, (v 13).cost +
        smCost (osx2E b) (osx2MainBody b) (smIter (osx2E b) (osx2MainBody b) 10
          (smRun (osx2E b) (osx2MainPre b) (m3init [n, ca, nc, qa, nq, R, ws, out] μ r0)) j) + 7
        ≤ 440*X := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h13, -⟩ := hit j hj'.le
      have hplen := osx2PSt_plen n cm pl0 j
      have hpll := C.hpll
      rw [osx2_main_cost, h2, h9, h0]
      have hm1 : (osx2PSt n cm pl0 j).1.length + 1 ≤ nq + 1 := by omega
      have e1 : (nc+1)*((osx2PSt n cm pl0 j).1.length+1)*(n+1) ≤ X := by
        rw [hX]; gcongr
      have e2 : ((osx2PSt n cm pl0 j).1.length+1)*(n+1) ≤ X := by
        calc _ ≤ (nq+1)*(n+1) := Nat.mul_le_mul_right _ hm1
          _ ≤ X := hqX
      simp only [Expr.cost]
      nlinarith [e1, e2]
    have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
    rw [Finset.card_range, smul_eq_mul] at hsum
    simp only [smCost, Sm.cost, osx2MainPost, Expr.cost]
    have hRX : Rr * (440*X) ≤ R * (440*X) := Nat.mul_le_mul_right _ hRrR
    have : (n+1)*(R+1)*(nc+1)*(nq+1) = (R+1)*X := by rw [hX]; ring
    rw [this]
    simp only [Expr.cost] at hsum
    nlinarith [hsum, hRX, hX1, hnX, hqX]
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, h1', h2', h3', h4', h5', h6', h7', h8', h9', h10', h13, hp', ho, hy, hr, hc, hrc⟩ := hit Rr le_rfl
    unfold m3fin at h1 h2 h3
    simp only [osx2MainPost, smRun, Sm.step, slEv, Function.update_apply, h13, ite_true] at h1 h2 h3
    refine ⟨by rw [h1, hRr], ?_, hr.trans h3, ?_, ?_⟩
    · intro y hy'
      rw [h2]
      exact hy y hy'.1 (by rcases hy'.2 with h | h; exact Or.inl h; exact Or.inr (by omega))
    · intro i hi
      exact h3 (hrc i hi)
    · intro i hi
      rw [h2]
      exact ho i hi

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
# shells X2: the list model computes `runGreedyMasks`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

variable {n : ℕ}

theorem osx2SubB_mask (c q : Finset (Fin n)) :
    osx2SubB n (h2Q3Mask c) (h2Q3Mask q) = if c ⊆ q then 1 else 0 := by
  unfold osx2SubB
  have : osx2Sub n (h2Q3Mask c) (h2Q3Mask q) ↔ c ⊆ q := (h2q3s2a_subset_iff c q).symm
  by_cases h : c ⊆ q
  · rw [if_pos (this.2 h), if_pos h]
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h]

theorem osx2Sc_mask (c : Finset (Fin n)) (ql : List (Finset (Fin n))) :
    osx2Sc n (h2Q3Mask c) (ql.map h2Q3Mask) = (ql.filter (fun q => decide (c ⊆ q))).length := by
  induction ql with
  | nil => simp [osx2Sc]
  | cons q t ih =>
    simp only [osx2Sc, List.map_cons, List.sum_cons, osx2SubB_mask, ← List.map_map] at ih ⊢
    rw [ih]
    by_cases h : c ⊆ q <;> simp [List.filter_cons, h] <;> omega

theorem osx2Keep_mask (c : Finset (Fin n)) (ql : List (Finset (Fin n))) :
    osx2Keep n (h2Q3Mask c) 0 (ql.map h2Q3Mask) =
      (ql.filter (fun q => decide (¬ c ⊆ q))).map h2Q3Mask := by
  unfold osx2Keep
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro q _
  simp only [Function.comp, osx2SubB_mask]
  by_cases h : c ⊆ q <;> simp [h]

theorem osx2_greedy_eq (cs : List (Finset (Fin n))) (hcs : cs ≠ []) :
    ∀ (R : ℕ) (ql : List (Finset (Fin n))), ql.Nodup →
      (runGreedyMasks cs R ql.toFinset).map h2Q3Mask =
        (osx2PSt n (cs.map h2Q3Mask) (ql.map h2Q3Mask) R).2 := by
  intro R
  induction R with
  | zero => intro ql _; simp [runGreedyMasks, osx2PSt]
  | succ R ih =>
    intro ql hnd
    set F : Finset (Fin n) → ℕ := fun c => (ql.filter (fun q => decide (c ⊆ q))).length with hFd
    have hcov : ∀ c, (coveredQueries ql.toFinset c).card = F c := by
      intro c
      have : coveredQueries ql.toFinset c = (ql.filter (fun q => decide (c ⊆ q))).toFinset := by
        simp [coveredQueries, List.toFinset_filter]
      rw [this, List.toFinset_card_of_nodup (hnd.filter _)]
    have hf : ∀ j (h : j < cs.length),
        osx2Sc n ((cs.map h2Q3Mask).getD j 0) (ql.map h2Q3Mask) = F cs[j] := by
      intro j h
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h,
        Option.map_some, Option.getD_some]
      exact osx2Sc_mask _ _
    have hlen : (cs.map h2Q3Mask).length = cs.length := List.length_map _
    obtain ⟨hi, h1, -⟩ := (osx2BSt_argmax cs F _ hf cs.length le_rfl).resolve_left
      (by intro h; exact hcs (List.length_eq_zero_iff.mp h))
    rw [List.take_length] at h1
    have hpick : osx2Pick n (cs.map h2Q3Mask) (ql.map h2Q3Mask) =
        (osx2BSt (fun j => osx2Sc n ((cs.map h2Q3Mask).getD j 0) (ql.map h2Q3Mask)) cs.length).1 := by
      unfold osx2Pick; rw [hlen]
    have hfun : (fun mask => (coveredQueries ql.toFinset mask).card) = F := funext hcov
    obtain ⟨idx, hidx, hpk, harg⟩ : ∃ idx, ∃ h : idx < cs.length,
        osx2Pick n (cs.map h2Q3Mask) (ql.map h2Q3Mask) = idx ∧ cs.argmax F = some cs[idx] :=
      ⟨_, hi, hpick, h1⟩
    have hmk : (cs.map h2Q3Mask).getD idx 0 = h2Q3Mask cs[idx] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    rw [osx2PSt_succ]
    simp only [osx2Stp, hpk, hmk, osx2Keep_mask]
    simp only [runGreedyMasks, hfun, harg]
    change List.map h2Q3Mask (cs[idx] :: runGreedyMasks cs R
      (ql.toFinset.filter (fun q => ¬ cs[idx] ⊆ q))) = _
    have hdc : ql.toFinset.filter (fun q => ¬ cs[idx] ⊆ q) =
        (ql.filter (fun q => decide (¬ cs[idx] ⊆ q))).toFinset := by
      rw [List.toFinset_filter]; simp
    rw [hdc, List.map_cons, ih _ (hnd.filter _)]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: `h2q3os_x2_sgreedy_done`

The library `[sgreedy, pow2, score, best, drop]` at `A.sgreedy = base`; clock `500·(…)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem osx2_masks_eq {n : ℕ} (G : List (Finset (Fin n))) (O : List ℕ)
    (h : G.map h2Q3Mask = O) : h2Q3OSMasks G = O.map (fun x : ℕ => (x : ℤ)) := by
  subst h; simp [h2Q3OSMasks, List.map_map, Function.comp]

theorem osx2_nil_greedy {n : ℕ} (R : ℕ) (Q : Finset (Finset (Fin n))) :
    runGreedyMasks ([] : List (Finset (Fin n))) R Q = [] := by
  cases R <;> simp [runGreedyMasks]

theorem h2q3os_x2_sgreedy_done : stub_pi% @h2q3os_x2_sgreedy.stmt := by
  refine ⟨500, ⟨⟨fun A => osx2Lib A.sgreedy, 5, fun A => rfl, fun _ => 0, ?_⟩⟩⟩
  intro A P base hown hinst _
  have hA : A.sgreedy = base := by simpa using hown 0
  intro lim d n R cs qs μ r ca qa ws out hnd hcseg hqseg hcr hqr h1 h2 h3 h4 hstd hd hw
  have i0 := hinst 0 (by simp [osx2Lib])
  have i1 := hinst 1 (by simp [osx2Lib])
  have i2 := hinst 2 (by simp [osx2Lib])
  have i3 := hinst 3 (by simp [osx2Lib])
  have i4 := hinst 4 (by simp [osx2Lib])
  rw [hA] at i0 i1 i2 i3 i4 ⊢
  simp only [osx2Lib, List.getElem?_cons_zero, List.getElem?_cons_succ, add_zero] at i0 i1 i2 i3 i4
  obtain ⟨hs1, hs2⟩ := hstd
  have hBw : ((lim.word.toNat : ℕ) : ℤ) ≤ lim.word := by omega
  have hsB : lim.space ≤ lim.word.toNat := by omega
  have h16 : 16^n ≤ lim.word.toNat := by omega
  have hBig := h2q3osx1_big n _ h16 (by omega)
  set B := lim.word.toNat with hBdef
  have hnB : 2^n*2+1 ≤ B := by nlinarith [Nat.one_le_two_pow (n := n)]
  have E : OSX2Run lim P d B base n :=
    ⟨hBw, by omega, i1, i2, i3, i4, hnB, hsB⟩
  have C : OSX2Ctx lim n R ca cs.length qa qs.length ws out (cs.map h2Q3Mask) (qs.map h2Q3Mask) μ r :=
    { hcm := by
        intro x hx
        obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
        exact h2q3s2a_mask_lt s
      hpl := by
        intro x hx
        obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
        exact h2q3s2a_mask_lt s
      hcl := List.length_map _
      hpll := List.length_map _
      hcseg := by
        intro i hi
        have := hcseg i (by simpa [h2Q3OSMasks] using hi)
        simpa [h2Q3OSMasks] using this
      hpseg := by
        intro i hi
        have := hqseg i (by simpa [h2Q3OSMasks] using hi)
        simpa [h2Q3OSMasks] using this
      hcr := by
        intro i hi
        have := hcr (i : ℤ) (by positivity) (by exact_mod_cast hi)
        simpa using this
      hpr := by
        intro i hi
        have := hqr (i : ℤ) (by positivity) (by exact_mod_cast hi)
        simpa using this
      h1 := h1
      h2 := h2
      h3 := h3
      h4 := h4 }
  have hG : (runGreedyMasks cs R qs.toFinset).map h2Q3Mask =
      (osx2PSt n (cs.map h2Q3Mask) (qs.map h2Q3Mask) (if cs.length = 0 then 0 else R)).2 := by
    by_cases hc : cs.length = 0
    · have : cs = [] := List.length_eq_zero_iff.mp hc
      subst this
      simp [osx2_nil_greedy, osx2PSt]
    · rw [if_neg hc]
      exact osx2_greedy_eq cs (by intro h; simp [h] at hc) R qs hnd
  have hlen : (runGreedyMasks cs R qs.toFinset).length = (if cs.length = 0 then 0 else R) := by
    rw [← List.length_map (f := h2Q3Mask), hG, osx2PSt_len]
  refine (osx2_main_imeets E C i0).mono le_rfl ?_
  rintro ret μ' r' ⟨h1', h2', h3', h4', h5'⟩
  refine ⟨by rw [h1', hlen], h2', h3', ?_, ?_⟩
  · intro i hi0 hi
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k := ⟨i.toNat, by omega⟩
    have hk : k < (if cs.length = 0 then 0 else R) := by rw [← hlen]; exact_mod_cast hi
    have := h4' k hk
    simpa using this
  · intro i hi
    have hi' : i < (osx2PSt n (cs.map h2Q3Mask) (qs.map h2Q3Mask) (if cs.length = 0 then 0 else R)).2.length := by
      have hi1 : i < (runGreedyMasks cs R qs.toFinset).length := by simpa [h2Q3OSMasks] using hi
      rw [← hG, List.length_map]; exact hi1
    simp only [osx2_masks_eq _ _ hG, List.getElem_map]
    exact h5' i hi'


end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5 (`sreq`): the leaf procedures and their specifications

`sreq` is a library of eleven procedures. Each leaf is specified by an `OS5Fn`: guard `hyp`,
result `O`, memory `M`, live set `R`, clock `T` (the proof uses `c*T`).

| proc | args | does |
|---|---|---|
| row | `sites,row,qw,f,out` | one pass over partition row: writes `[priv, n, 2^n]` at `out`, returns `n` |
| sub | `n,a,b,pw` | `1` iff `a ⊆ b` bitwise (`n` doubling steps) |
| find | `ptr,len,stride,n,pw,priv` | first `i<len` with mask word `ptr+i*stride ⊆ priv` (else `len`); calls sub |
| eq | `a,b,m` | `1` iff `m` words agree |
| scan | `ptr,len,stride,z,m` | first `i<len` whose first `m` words agree with those at `z`; calls eq |
| dec | `n,pw,m,dv,dst,dummy` | writes `dv` at `dst+j` for every set bit `j<n` of `m` (else `0` at `dummy`) |
| fill | `dst,len,v` | `mem[dst..dst+len) := v-1` (`stm1`) |
| sha | `n,pw,L,path,priv,dst,dummy` | `d ≤ L`: `dec` of the shell mask `d` |
| pre | `L,cat,z,g,pre` | `t ≤ L`: prefix index at depth `t` (`scan`, gated by `g`) |
| unit | `sites,row,qw,f,ws,cat,L,nmax,sh,pre` | the unit: row, find, gating, fill, sha, pre |
| req | `r₀,z,cat,sh,pre,ws` | the request: headers, loop over units |
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

/-- A leaf: guard, result, memory, live set, clock. -/
structure OS5Fn where
  hyp : Limits → ℕ → List ℕ → (ℕ → ℤ) → Set ℤ → Prop
  O : List ℕ → (ℕ → ℤ) → ℕ
  M : List ℕ → (ℕ → ℤ) → (ℕ → ℤ)
  R : List ℕ → Set ℤ → Set ℤ
  T : List ℕ → ℕ

/-- The call `p(args)` meets the leaf `F` with constant `c`. -/
def OS5Fn.Spec (F : OS5Fn) (c : ℕ) (P : Program) (p : ℕ) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (args : List ℕ) (μ : ℕ → ℤ) (r r0 : Set ℤ), Std lim →
    F.hyp lim d args μ r → r ⊆ r0 →
    IMeets lim P p d (args.map fun z : ℕ => (z : ℤ)) μ r0 (c*F.T args)
      (fun ret μ' r' => ret = ((F.O args μ : ℕ) : ℤ) ∧ μ' = F.M args μ ∧ F.R args r ⊆ r')

/-- Argument `i`. -/
def osx5A (args : List ℕ) (i : ℕ) : ℕ := args.getD i 0

/-- `m` cells at `a`: below the space, live, nonnegative and at most `bd`. -/
def osx5Rd (lim : Limits) (μ : ℕ → ℤ) (r : Set ℤ) (a m bd : ℕ) : Prop :=
  ∀ i < m, a+i < lim.space ∧ ((a+i : ℕ) : ℤ) ∈ r ∧ 0 ≤ μ (a+i) ∧ μ (a+i) ≤ bd

/-- Bit `j` of `m`. -/
def osx5Bit (m j : ℕ) : Prop := (m / 2^j) % 2 = 1

/-- Every bit below `n` of `a` is at most that of `b`. -/
def osx5Sub (n a b : ℕ) : Prop := ∀ i < n, (a/2^i)%2 ≤ (b/2^i)%2

/-- First index `< len` with the property, else `len`. -/
def osx5First (len : ℕ) (p : ℕ → Prop) : ℕ :=
  if h : ∃ i, i < len ∧ p i then Nat.find h else len

/-- The row pass after `i` sites: `(n, priv mask)`. -/
def osx5Row (μ : ℕ → ℤ) (row qw f : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | i+1 =>
    if μ (row+i) = (f : ℤ) then
      ((osx5Row μ row qw f i).1+1,
        (osx5Row μ row qw f i).2 + (if μ (qw+i) = 0 then 2^(osx5Row μ row qw f i).1 else 0))
    else osx5Row μ row qw f i

/-- The `row` memory: `[priv, n, 2^n]` at `out`. -/
def osx5RowMem (μ : ℕ → ℤ) (sites row qw f out : ℕ) : ℕ → ℤ := fun y =>
  if y = out then (((osx5Row μ row qw f sites).2 : ℕ) : ℤ)
  else if y = out+1 then (((osx5Row μ row qw f sites).1 : ℕ) : ℤ)
  else if y = out+2 then ((2^(osx5Row μ row qw f sites).1 : ℕ) : ℤ) else μ y

def osx5RowFn : OS5Fn where
  hyp lim d a μ r := osx5A a 4+3 ≤ lim.space ∧
    osx5Rd lim μ r (osx5A a 1) (osx5A a 0) (osx5A a 0+4) ∧
    osx5Rd lim μ r (osx5A a 2) (osx5A a 0) (osx5A a 0+4) ∧ osx5A a 3 ≤ osx5A a 0+4 ∧
    ((2^osx5A a 0*2+osx5A a 0+16 : ℕ) : ℤ) ≤ lim.word
  O a μ := (osx5Row μ (osx5A a 1) (osx5A a 2) (osx5A a 3) (osx5A a 0)).1
  M a μ := osx5RowMem μ (osx5A a 0) (osx5A a 1) (osx5A a 2) (osx5A a 3) (osx5A a 4)
  R a r := r ∪ m3cells (osx5A a 4) 3
  T a := osx5A a 0+1

def osx5SubFn : OS5Fn where
  hyp lim d a μ r := osx5A a 3 = 2^osx5A a 0 ∧ osx5A a 1 < 2^osx5A a 0 ∧
    osx5A a 2 < 2^osx5A a 0 ∧ ((2^osx5A a 0*2+osx5A a 0+16 : ℕ) : ℤ) ≤ lim.word
  O a μ := if osx5Sub (osx5A a 0) (osx5A a 1) (osx5A a 2) then 1 else 0
  M a μ := μ
  R a r := r
  T a := osx5A a 0+1

/-- The first index of catalog `L` whose mask lies in `priv`. -/
def osx5FindIdx (μ : ℕ → ℤ) (ptr len stride n priv : ℕ) : ℕ :=
  osx5First len fun i => osx5Sub n (μ (ptr+i*stride)).toNat priv

def osx5FindFn : OS5Fn where
  hyp lim d a μ r := d+1 ≤ lim.depth ∧ osx5A a 4 = 2^osx5A a 3 ∧ osx5A a 5 < 2^osx5A a 3 ∧
    (∀ i < osx5A a 1, osx5Rd lim μ r (osx5A a 0+i*osx5A a 2) 1 (2^osx5A a 3-1)) ∧
    ((2^osx5A a 3*2+osx5A a 3+16 : ℕ) : ℤ) ≤ lim.word ∧ ((osx5A a 1 : ℕ) : ℤ) ≤ lim.word
  O a μ := osx5FindIdx μ (osx5A a 0) (osx5A a 1) (osx5A a 2) (osx5A a 3) (osx5A a 5)
  M a μ := μ
  R a r := r
  T a := (osx5A a 1+1)*(osx5A a 3+2)

def osx5EqFn : OS5Fn where
  hyp lim d a μ r := osx5Rd lim μ r (osx5A a 0) (osx5A a 2) lim.word.toNat ∧
    osx5Rd lim μ r (osx5A a 1) (osx5A a 2) lim.word.toNat
  O a μ := if ∀ k < osx5A a 2, μ (osx5A a 0+k) = μ (osx5A a 1+k) then 1 else 0
  M a μ := μ
  R a r := r
  T a := osx5A a 2+1

/-- The first entry of the catalog at `ptr` whose first `m` words agree with those at `z`. -/
def osx5ScanIdx (μ : ℕ → ℤ) (ptr len stride z m : ℕ) : ℕ :=
  osx5First len fun i => ∀ k < m, μ (ptr+i*stride+k) = μ (z+k)

def osx5ScanFn : OS5Fn where
  hyp lim d a μ r := d+1 ≤ lim.depth ∧ ((osx5A a 1 : ℕ) : ℤ) ≤ lim.word ∧
    (∀ i < osx5A a 1, osx5Rd lim μ r (osx5A a 0+i*osx5A a 2) (osx5A a 4) lim.word.toNat ∧
      osx5A a 0+i*osx5A a 2 ≤ lim.word.toNat) ∧
    osx5Rd lim μ r (osx5A a 3) (osx5A a 4) lim.word.toNat
  O a μ := osx5ScanIdx μ (osx5A a 0) (osx5A a 1) (osx5A a 2) (osx5A a 3) (osx5A a 4)
  M a μ := μ
  R a r := r
  T a := (osx5A a 1+1)*(osx5A a 4+2)

/-- `dec`: `dv` at every set bit, `0` at `dummy` if some bit is clear. -/
def osx5DecMem (μ : ℕ → ℤ) (n m dv dst dummy : ℕ) : ℕ → ℤ := fun y =>
  if ∃ j < n, y = dst+j ∧ osx5Bit m j then (dv : ℤ)
  else if y = dummy ∧ ∃ j < n, ¬ osx5Bit m j then 0 else μ y

def osx5DecFn : OS5Fn where
  hyp lim d a μ r := osx5A a 1 = 2^osx5A a 0 ∧ osx5A a 2 < 2^osx5A a 0 ∧
    osx5A a 4+osx5A a 0 ≤ lim.space ∧ osx5A a 5 < lim.space ∧
    (osx5A a 5 < osx5A a 4 ∨ osx5A a 4+osx5A a 0 ≤ osx5A a 5) ∧ osx5A a 3 ≤ lim.word.toNat ∧
    ((2^osx5A a 0*2+osx5A a 0+16 : ℕ) : ℤ) ≤ lim.word
  O a μ := 0
  M a μ := osx5DecMem μ (osx5A a 0) (osx5A a 2) (osx5A a 3) (osx5A a 4) (osx5A a 5)
  R a r := r
  T a := osx5A a 0+1

def osx5FillFn : OS5Fn where
  hyp lim d a μ r := osx5A a 0+osx5A a 1 ≤ lim.space ∧ osx5A a 2 ≤ lim.word.toNat
  O a μ := osx5A a 0
  M a μ := fun y => if osx5A a 0 ≤ y ∧ y < osx5A a 0+osx5A a 1 then ((osx5A a 2 : ℕ) : ℤ)-1 else μ y
  R a r := r ∪ m3cells (osx5A a 0) (osx5A a 1)
  T a := osx5A a 1+1

/-- The shell mask `d` of the path words at `path`: levels at words `L-d`. -/
def osx5ShMask (μ : ℕ → ℤ) (L path priv d : ℕ) : ℕ :=
  if d < L then (μ (path+(L-d-1))).toNat - (μ (path+(L-d))).toNat else priv - (μ path).toNat

/-- The memory after the first `e` shell decodings. -/
def osx5ShMem (μ0 : ℕ → ℤ) (n L path priv dst dummy : ℕ) : ℕ → (ℕ → ℤ)
  | 0 => μ0
  | e+1 => osx5DecMem (osx5ShMem μ0 n L path priv dst dummy e) n (osx5ShMask μ0 L path priv e) e dst
      dummy

def osx5ShaFn : OS5Fn where
  hyp lim d a μ r := d+1 ≤ lim.depth ∧ osx5A a 1 = 2^osx5A a 0 ∧ osx5A a 4 < 2^osx5A a 0 ∧
    osx5Rd lim μ r (osx5A a 3) (osx5A a 2+1) (2^osx5A a 0-1) ∧
    osx5A a 5+osx5A a 0 ≤ lim.space ∧ osx5A a 6 < lim.space ∧
    (osx5A a 6 < osx5A a 5 ∨ osx5A a 5+osx5A a 0 ≤ osx5A a 6) ∧
    (∀ j < osx5A a 2+1, osx5A a 3+j < osx5A a 5 ∨ osx5A a 5+osx5A a 0 ≤ osx5A a 3+j) ∧
    (∀ j < osx5A a 2+1, osx5A a 3+j ≠ osx5A a 6) ∧ osx5A a 2 ≤ lim.word.toNat ∧
    (∀ e < osx5A a 2, μ (osx5A a 3+(osx5A a 2-e)) ≤ μ (osx5A a 3+(osx5A a 2-e-1))) ∧
    μ (osx5A a 3) ≤ ((osx5A a 4 : ℕ) : ℤ) ∧
    ((2^osx5A a 0*2+osx5A a 0+osx5A a 2+16 : ℕ) : ℤ) ≤ lim.word
  O a μ := 0
  M a μ := osx5ShMem μ (osx5A a 0) (osx5A a 2) (osx5A a 3) (osx5A a 4) (osx5A a 5) (osx5A a 6)
    (osx5A a 2+1)
  R a r := r
  T a := (osx5A a 2+1)*(osx5A a 0+3)+1

/-- Disjoint cell ranges. -/
def osx5Disj (a la b lb : ℕ) : Prop := a+la ≤ b ∨ b+lb ≤ a

/-- Pointer and length of catalog level `t` at the index `cat`. -/
def osx5Ptr (μ : ℕ → ℤ) (cat t : ℕ) : ℕ := (μ (cat+2*t)).toNat
def osx5Len (μ : ℕ → ℤ) (cat t : ℕ) : ℕ := (μ (cat+2*t+1)).toNat

/-- The prefix index at depth `t` (`-1` if none or ungated). -/
def osx5PreVal (μ : ℕ → ℤ) (L cat z g t : ℕ) : ℤ :=
  if osx5ScanIdx μ (osx5Ptr μ cat t) (g*osx5Len μ cat t) (L+2) (z+(L-t)) (t+1) =
    g*osx5Len μ cat t then -1
  else ((osx5ScanIdx μ (osx5Ptr μ cat t) (g*osx5Len μ cat t) (L+2) (z+(L-t)) (t+1) : ℕ) : ℤ)

/-- Catalog facts read by the prefix scans of a unit with `n` sites. -/
def osx5CatOk (lim : Limits) (μ : ℕ → ℤ) (r : Set ℤ) (L cat n : ℕ) : Prop :=
  osx5Rd lim μ r cat (2*(L+1)) lim.word.toNat ∧ ∀ t ≤ L,
    osx5Len μ cat t ≤ (n+2)^t*2^n ∧ (∀ i < osx5Len μ cat t,
      osx5Rd lim μ r (osx5Ptr μ cat t+i*(L+2)) (L+2) (2^n-1))

/-- `pre(L, cat, z, g, pre, n)`: the prefix indices of the path words at `z` (gated by `g`). -/
def osx5PreFn : OS5Fn where
  hyp lim d a μ r := d+2 ≤ lim.depth ∧ osx5A a 3 ≤ 1 ∧ osx5CatOk lim μ r (osx5A a 0) (osx5A a 1)
      (osx5A a 5) ∧ osx5Rd lim μ r (osx5A a 2) (osx5A a 0+1) (2^osx5A a 5-1) ∧
    osx5A a 4+osx5A a 0+1 ≤ lim.space ∧
    (∀ t ≤ osx5A a 0, osx5Disj (osx5A a 4) (osx5A a 0+1) (osx5A a 1) (2*(osx5A a 0+1)) ∧
      osx5Disj (osx5A a 4) (osx5A a 0+1) (osx5Ptr μ (osx5A a 1) t)
        (osx5Len μ (osx5A a 1) t*(osx5A a 0+2)) ∧
      osx5Disj (osx5A a 4) (osx5A a 0+1) (osx5A a 2) (osx5A a 0+1)) ∧
    ((2^osx5A a 5*2+osx5A a 5+osx5A a 0+16 : ℕ) : ℤ) ≤ lim.word
  O a μ := 0
  M a μ := fun y => if osx5A a 4 ≤ y ∧ y < osx5A a 4+osx5A a 0+1 then
    osx5PreVal μ (osx5A a 0) (osx5A a 1) (osx5A a 2) (osx5A a 3) (y-osx5A a 4) else μ y
  R a r := r ∪ m3cells (osx5A a 4) (osx5A a 0+1)
  T a := (osx5A a 0+1)*(((osx5A a 5+2)^osx5A a 0*2^osx5A a 5+1)*(osx5A a 0+4)+4)

/-- Catalog level `L` entries have nested masks: the path words are monotone. -/
def osx5CatMono (μ : ℕ → ℤ) (cat L : ℕ) : Prop :=
  ∀ i < osx5Len μ cat L, ∀ e < L,
    μ (osx5Ptr μ cat L+i*(L+2)+(L-e)) ≤ μ (osx5Ptr μ cat L+i*(L+2)+(L-e-1))

/-- The memory after `unit(n, ws, cat, L, nmax, sh, pre)`. -/
def osx5UnitMem (μ : ℕ → ℤ) (n ws cat L nmax sh pre : ℕ) : ℕ → ℤ :=
  let priv := (μ ws).toNat
  let pw := (μ (ws+2)).toNat
  let ptr := osx5Ptr μ cat L
  let len := osx5Len μ cat L
  let idx := osx5FindIdx μ ptr len (L+2) n priv
  let fd := decide (idx < len)
  let path := if fd then ptr+idx*(L+2) else ws+3
  let priv' := if fd then priv else 0
  let g := if fd then 1 else 0
  let μ1 := osx5FillFn.M [ws+3, L+2, 1] μ
  let μ2 := osx5FillFn.M [sh, nmax, 0] μ1
  let μ3 := osx5ShaFn.M [n, pw, L, path, priv', sh, ws+L+5] μ2
  osx5PreFn.M [L, cat, path, g, pre, n] μ3

/-- `unit(n, ws, cat, L, nmax, sh, pre)`: after `row` (`[priv, n, 2^n]` at `ws`), the shells
and prefix indices of one unit (`sh`: `nmax` cells, `pre`: `L+1` cells). -/
def osx5UnitFn : OS5Fn where
  hyp lim d a μ r := d+3 ≤ lim.depth ∧ osx5A a 0 ≤ osx5A a 4 ∧
    osx5Rd lim μ r (osx5A a 1) 3 (2^osx5A a 0) ∧ μ (osx5A a 1+2) = ((2^osx5A a 0 : ℕ) : ℤ) ∧
    μ (osx5A a 1) < 2^osx5A a 0 ∧ osx5A a 1+osx5A a 3+6 ≤ lim.space ∧
    osx5A a 5+osx5A a 4 ≤ lim.space ∧ osx5A a 6+osx5A a 3+1 ≤ lim.space ∧
    osx5CatOk lim μ r (osx5A a 3) (osx5A a 2) (osx5A a 0) ∧
    osx5CatMono μ (osx5A a 2) (osx5A a 3) ∧
    osx5Disj (osx5A a 1) (osx5A a 3+6) (osx5A a 5) (osx5A a 4) ∧
    osx5Disj (osx5A a 1) (osx5A a 3+6) (osx5A a 6) (osx5A a 3+1) ∧
    osx5Disj (osx5A a 5) (osx5A a 4) (osx5A a 6) (osx5A a 3+1) ∧
    (∀ t ≤ osx5A a 3, osx5Disj (osx5A a 1) (osx5A a 3+6) (osx5A a 2) (2*(osx5A a 3+1)) ∧
      osx5Disj (osx5A a 5) (osx5A a 4) (osx5A a 2) (2*(osx5A a 3+1)) ∧
      osx5Disj (osx5A a 6) (osx5A a 3+1) (osx5A a 2) (2*(osx5A a 3+1)) ∧
      osx5Disj (osx5A a 1) (osx5A a 3+6) (osx5Ptr μ (osx5A a 2) t)
        (osx5Len μ (osx5A a 2) t*(osx5A a 3+2)) ∧
      osx5Disj (osx5A a 5) (osx5A a 4) (osx5Ptr μ (osx5A a 2) t)
        (osx5Len μ (osx5A a 2) t*(osx5A a 3+2)) ∧
      osx5Disj (osx5A a 6) (osx5A a 3+1) (osx5Ptr μ (osx5A a 2) t)
        (osx5Len μ (osx5A a 2) t*(osx5A a 3+2))) ∧
    ((2^osx5A a 0*2+osx5A a 0+osx5A a 4+osx5A a 3+16 : ℕ) : ℤ) ≤ lim.word
  O a μ := 0
  M a μ := osx5UnitMem μ (osx5A a 0) (osx5A a 1) (osx5A a 2) (osx5A a 3) (osx5A a 4) (osx5A a 5)
    (osx5A a 6)
  R a r := r ∪ m3cells (osx5A a 1+3) (osx5A a 3+2) ∪ m3cells (osx5A a 5) (osx5A a 4) ∪
    m3cells (osx5A a 6) (osx5A a 3+1)
  T a := h2Q3OSReqW (osx5A a 0) (osx5A a 3)+osx5A a 4+osx5A a 3+2

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
Library slots (relative to `A.sreq`): `0 req, 1 unit, 2 find, 3 sub, 4 scan, 5 eq, 6 dec,
7 fill, 8 sha, 9 pre, 10 row`. Call depth: `req(d) → unit(d+1) → pre(d+2) → scan(d+3) → eq(d+4)`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

set_option linter.unusedVariables false in
def osx5_row.stmt (_ : ∃ (s : Stmt) (c : ℕ), ∀ P p, P[p]? = some s → osx5RowFn.Spec c P p) :
    Prop := True

set_option linter.unusedVariables false in
def osx5_sub.stmt (_ : ∃ (s : Stmt) (c : ℕ), ∀ P p, P[p]? = some s → osx5SubFn.Spec c P p) :
    Prop := True

set_option linter.unusedVariables false in
def osx5_eq.stmt (_ : ∃ (s : Stmt) (c : ℕ), ∀ P p, P[p]? = some s → osx5EqFn.Spec c P p) :
    Prop := True

set_option linter.unusedVariables false in
def osx5_dec.stmt (_ : ∃ (s : Stmt) (c : ℕ), ∀ P p, P[p]? = some s → osx5DecFn.Spec c P p) :
    Prop := True

set_option linter.unusedVariables false in
def osx5_fill.stmt (_ : ∃ (s : Stmt) (c : ℕ), ∀ P p, P[p]? = some s → osx5FillFn.Spec c P p) :
    Prop := True

set_option linter.unusedVariables false in
def osx5_find.stmt (c1 : ℕ) (_ : ∃ (s : ℕ → Stmt) (c : ℕ), ∀ P p b, P[p]? = some (s b) →
    osx5SubFn.Spec c1 P b → osx5FindFn.Spec c P p) :
    Prop := True

set_option linter.unusedVariables false in
def osx5_scan.stmt (c1 : ℕ) (_ : ∃ (s : ℕ → Stmt) (c : ℕ), ∀ P p b, P[p]? = some (s b) →
    osx5EqFn.Spec c1 P b → osx5ScanFn.Spec c P p) :
    Prop := True

set_option linter.unusedVariables false in
def osx5_sha.stmt (c1 : ℕ) (_ : ∃ (s : ℕ → Stmt) (c : ℕ), ∀ P p b, P[p]? = some (s b) →
    osx5DecFn.Spec c1 P b → osx5ShaFn.Spec c P p) :
    Prop := True

set_option linter.unusedVariables false in
def osx5_pre.stmt (c1 : ℕ) (_ : ∃ (s : ℕ → Stmt) (c : ℕ), ∀ P p b, P[p]? = some (s b) →
    osx5ScanFn.Spec c1 P b → osx5PreFn.Spec c P p) :
    Prop := True

set_option linter.unusedVariables false in
def osx5_unit.stmt (c1 c2 c3 c4 : ℕ) (_ : ∃ (s : ℕ → ℕ → ℕ → ℕ → Stmt) (c : ℕ),
    ∀ P p b1 b2 b3 b4, P[p]? = some (s b1 b2 b3 b4) →
      (b1 ≠ b2 ∧ b1 ≠ b3 ∧ b1 ≠ b4 ∧ b2 ≠ b3 ∧ b2 ≠ b4 ∧ b3 ≠ b4) → osx5FindFn.Spec c1 P b1 →
      osx5FillFn.Spec c2 P b2 → osx5ShaFn.Spec c3 P b3 → osx5PreFn.Spec c4 P b4 →
      osx5UnitFn.Spec c P p) :
    Prop := True

set_option linter.unusedVariables false in
def osx5_req.stmt (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (c1 c2 : ℕ) (_ :
    ∃ (s : ℕ → ℕ → Stmt) (c : ℕ), ∀ (A : H2Q3OSAddr) P b1 b2, P[A.sreq]? = some (s b1 b2) →
      b1 ≠ b2 → osx5RowFn.Spec c1 P b1 → osx5UnitFn.Spec c2 P b2 → H2Q3OSReqSpec C Q ps c A P) :
    Prop := True


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the generic assembly
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem osx5_sreq_final (osx5_row : stub_pi% @osx5_row.stmt) (osx5_sub : stub_pi% @osx5_sub.stmt)
    (osx5_eq : stub_pi% @osx5_eq.stmt) (osx5_dec : stub_pi% @osx5_dec.stmt)
    (osx5_fill : stub_pi% @osx5_fill.stmt) (osx5_find : stub_pi% @osx5_find.stmt)
    (osx5_scan : stub_pi% @osx5_scan.stmt) (osx5_sha : stub_pi% @osx5_sha.stmt)
    (osx5_pre : stub_pi% @osx5_pre.stmt) (osx5_unit : stub_pi% @osx5_unit.stmt)
    (osx5_req : stub_pi% @osx5_req.stmt) : stub_pi% @h2q3os_x5_sreq.stmt := by
  intro C Q ps
  obtain ⟨sSub, cSub, hSub⟩ := osx5_sub
  obtain ⟨sEq, cEq, hEq⟩ := osx5_eq
  obtain ⟨sDec, cDec, hDec⟩ := osx5_dec
  obtain ⟨sFill, cFill, hFill⟩ := osx5_fill
  obtain ⟨sRow, cRow, hRow⟩ := osx5_row
  obtain ⟨sFind, cFind, hFind⟩ := osx5_find cSub
  obtain ⟨sScan, cScan, hScan⟩ := osx5_scan cEq
  obtain ⟨sSha, cSha, hSha⟩ := osx5_sha cDec
  obtain ⟨sPre, cPre, hPre⟩ := osx5_pre cScan
  obtain ⟨sUnit, cUnit, hUnit⟩ := osx5_unit cFind cFill cSha cPre
  obtain ⟨sReq, cReq, hReq⟩ := osx5_req C Q ps cRow cUnit
  refine ⟨cReq, ⟨⟨fun A => [sReq (A.sreq+10) (A.sreq+1), sUnit (A.sreq+2) (A.sreq+7) (A.sreq+8)
    (A.sreq+9), sFind (A.sreq+3), sSub, sScan (A.sreq+5), sEq, sDec, sFill, sSha (A.sreq+6),
    sPre (A.sreq+4), sRow], 11, fun A => rfl, fun _ => 0, ?_⟩⟩⟩
  intro A P base hown hinst _
  have hA : A.sreq = base := by simpa using hown 0
  subst hA
  have g0 : P[A.sreq]? = some (sReq (A.sreq+10) (A.sreq+1)) := by simpa using hinst 0 (by simp)
  have g1 : P[A.sreq+1]? = some (sUnit (A.sreq+2) (A.sreq+7) (A.sreq+8) (A.sreq+9)) := by
    simpa using hinst 1 (by simp)
  have g2 : P[A.sreq+2]? = some (sFind (A.sreq+3)) := by simpa using hinst 2 (by simp)
  have g3 : P[A.sreq+3]? = some sSub := by simpa using hinst 3 (by simp)
  have g4 : P[A.sreq+4]? = some (sScan (A.sreq+5)) := by simpa using hinst 4 (by simp)
  have g5 : P[A.sreq+5]? = some sEq := by simpa using hinst 5 (by simp)
  have g6 : P[A.sreq+6]? = some sDec := by simpa using hinst 6 (by simp)
  have g7 : P[A.sreq+7]? = some sFill := by simpa using hinst 7 (by simp)
  have g8 : P[A.sreq+8]? = some (sSha (A.sreq+6)) := by simpa using hinst 8 (by simp)
  have g9 : P[A.sreq+9]? = some (sPre (A.sreq+4)) := by simpa using hinst 9 (by simp)
  have g10 : P[A.sreq+10]? = some sRow := by simpa using hinst 10 (by simp)
  have hs : osx5SubFn.Spec cSub P (A.sreq+3) := hSub P _ g3
  have he : osx5EqFn.Spec cEq P (A.sreq+5) := hEq P _ g5
  have hd : osx5DecFn.Spec cDec P (A.sreq+6) := hDec P _ g6
  have hf : osx5FillFn.Spec cFill P (A.sreq+7) := hFill P _ g7
  have hr : osx5RowFn.Spec cRow P (A.sreq+10) := hRow P _ g10
  have hfi : osx5FindFn.Spec cFind P (A.sreq+2) := hFind P _ _ g2 hs
  have hsc : osx5ScanFn.Spec cScan P (A.sreq+4) := hScan P _ _ g4 he
  have hsh : osx5ShaFn.Spec cSha P (A.sreq+8) := hSha P _ _ g8 hd
  have hp : osx5PreFn.Spec cPre P (A.sreq+9) := hPre P _ _ g9 hsc
  have hu : osx5UnitFn.Spec cUnit P (A.sreq+1) := hUnit P _ _ _ _ _ g1 (by omega) hfi hf hsh hp
  exact hReq A P _ _ g0 (by omega) hr hu


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the `row` leaf

Registers `0 sites, 1 row, 2 qw, 3 f, 4 out, 5 n, 6 pw, 7 priv, 8 a, 9 flag, 10 letter, 11 zero,
12 i`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def osx5E0 : SmEnv := ⟨fun _ _ _ => 0, fun _ _ μ => μ, fun _ _ r => r, fun _ _ => 0⟩

def osx5RowPre : List Sm := [.set 5 (k 0), .set 6 (k 1), .set 7 (k 0)]

def osx5RowBody : List Sm :=
  [.ld 8 (v 1 +' v 12), .ld 10 (v 2 +' v 12), .set 9 (k 0), .cset (.eq (v 8) (v 3)) 9 (k 1),
   .set 11 (k 0), .cset (.eq (v 10) (k 0)) 11 (k 1),
   .set 7 (v 7 +' ((v 9 *' v 11) *' v 6)), .set 5 (v 5 +' v 9), .set 6 (v 6 +' (v 9 *' v 6))]

def osx5RowPost : List Sm :=
  [.st (v 4) (v 7), .st (v 4 +' k 1) (v 5), .st (v 4 +' k 2) (v 6), .set 0 (v 5)]

def osx5RowS : Stmt :=
  smStmt osx5RowPre ;; (Stmt.for 12 (v 0) (smStmt osx5RowBody) ;; smStmt osx5RowPost)

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Row-pass state facts. -/
def osx5RowI (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (s : SlSt) (j : ℕ) : Prop :=
  s.ρ 0 = osx5A a 0 ∧ s.ρ 1 = osx5A a 1 ∧ s.ρ 2 = osx5A a 2 ∧ s.ρ 3 = osx5A a 3 ∧
  s.ρ 4 = osx5A a 4 ∧ s.ρ 12 = j ∧
  s.ρ 5 = (osx5Row μ (osx5A a 1) (osx5A a 2) (osx5A a 3) j).1 ∧
  s.ρ 7 = (osx5Row μ (osx5A a 1) (osx5A a 2) (osx5A a 3) j).2 ∧
  s.ρ 6 = 2^(osx5Row μ (osx5A a 1) (osx5A a 2) (osx5A a 3) j).1 ∧ s.μ = μ ∧ s.r = r0

theorem osx5Row_le (μ : ℕ → ℤ) (row qw f : ℕ) : ∀ j,
    (osx5Row μ row qw f j).1 ≤ j ∧ (osx5Row μ row qw f j).2 < 2^(osx5Row μ row qw f j).1
  | 0 => by simp [osx5Row]
  | j+1 => by
    obtain ⟨h1, h2⟩ := osx5Row_le μ row qw f j
    simp only [osx5Row]
    split_ifs with h3 h4 <;> first | omega | (constructor <;> [omega; (rw [pow_succ]; omega)])

theorem osx5_row_iter (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hrd1 : ∀ i < osx5A a 0, 0 ≤ μ (osx5A a 1+i))
    (hrd2 : ∀ i < osx5A a 0, 0 ≤ μ (osx5A a 2+i)) :
    ∀ j ≤ osx5A a 0, osx5RowI a μ r0
      (smIter osx5E0 osx5RowBody 12 (smRun osx5E0 osx5RowPre (m3init a μ r0)) j) j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, osx5RowPre, osx5RowI, m3init, Sm.step, slEv, osx5Row, Function.update_apply, osx5A]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h4, h12, h5, h7, h6, hm, hr⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter osx5E0 osx5RowBody 12 (smRun osx5E0 osx5RowPre (m3init a μ r0)) j = s at *
    have e1 := hrd1 j (by omega)
    have e2 := hrd2 j (by omega)
    have ex : (μ (osx5A a 1+j)).toNat = osx5A a 3 ↔ μ (osx5A a 1+j) = (osx5A a 3 : ℤ) := by omega
    have ey : (μ (osx5A a 2+j)).toNat = 0 ↔ μ (osx5A a 2+j) = 0 := by omega
    have ele : μ (osx5A a 2+j) ≤ 0 ↔ μ (osx5A a 2+j) = 0 := by omega
    simp only [osx5RowI, smRun, osx5RowBody, Sm.step, slEv, Cn.b, h0, h1, h2, h3, h4, h12, h5, h6,
      h7, hm, hr, osx5Row, Function.update_apply, ex, ey]
    by_cases hx : μ (osx5A a 1+j) = (osx5A a 3 : ℤ) <;> by_cases hy : μ (osx5A a 2+j) = 0 <;>
      simp [hx, hy, ex, ey, pow_succ, ele, h0, h1, h2, h3, h4, h5, h6, h7, Function.update_apply] <;> omega

theorem osx5_row_cost (s : SlSt) : smCost osx5E0 osx5RowBody s ≤ 150 := by
  simp [smCost, Sm.cost, Expr.cost, Cn.cost, osx5RowBody]

theorem osx5_row_cost2 (s : SlSt) : smCost osx5E0 osx5RowPre s ≤ 150 := by
  simp [smCost, Sm.cost, Expr.cost, Cn.cost, osx5RowPre]

theorem osx5_row_cost3 (s : SlSt) : smCost osx5E0 osx5RowPost s ≤ 150 := by
  simp [smCost, Sm.cost, Expr.cost, Cn.cost, osx5RowPost]

theorem osx5_row_body_ok (a : List ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (r0 : Set ℤ) (hr : r ⊆ r0) (B : ℕ)
    (hB : 100 ≤ B) (hsp : osx5A a 4+3 ≤ lim.space) (hsB : lim.space ≤ B)
    (hw : 2^osx5A a 0*2+osx5A a 0+16 ≤ B)
    (hrd1 : osx5Rd lim μ r (osx5A a 1) (osx5A a 0) (osx5A a 0+4))
    (hrd2 : osx5Rd lim μ r (osx5A a 2) (osx5A a 0) (osx5A a 0+4)) (j : ℕ) (hj : j < osx5A a 0)
    (s : SlSt) (hI : osx5RowI a μ r0 s j) :
    smOk osx5E0 lim P d B osx5RowBody s := by
  obtain ⟨h0, h1, h2, h3, h4, h12, h5, h7, h6, hm, hr0⟩ := hI
  obtain ⟨e1a, e1b, e1c, e1d⟩ := hrd1 j hj
  obtain ⟨e2a, e2b, e2c, e2d⟩ := hrd2 j hj
  obtain ⟨hn1, hn2⟩ := osx5Row_le μ (osx5A a 1) (osx5A a 2) (osx5A a 3) j
  have hp : 2^(osx5Row μ (osx5A a 1) (osx5A a 2) (osx5A a 3) j).1*2 ≤ 2^osx5A a 0 := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have ex : (μ (osx5A a 1+j)).toNat = osx5A a 3 ↔ μ (osx5A a 1+j) = (osx5A a 3 : ℤ) := by omega
  have ey : (μ (osx5A a 2+j)).toNat = 0 ↔ μ (osx5A a 2+j) = 0 := by omega
  have ele : μ (osx5A a 2+j) ≤ 0 ↔ μ (osx5A a 2+j) = 0 := by omega
  generalize 2^(osx5Row μ (osx5A a 1) (osx5A a 2) (osx5A a 3) j).1 = pw at *
  generalize 2^osx5A a 0 = tw at *
  by_cases hx : μ (osx5A a 1+j) = (osx5A a 3 : ℤ) <;> by_cases hy : μ (osx5A a 2+j) = 0 <;>
    simp [smOk, osx5RowBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, h0, h1, h2, h3, h4, h5, h6,
      h7, h12, hm, hr0, hx, hy, ex, ey, ele, Function.update_apply] <;>
    (repeat' apply And.intro) <;>
    (first | omega | exact hr (by exact_mod_cast e1b) | exact hr (by exact_mod_cast e2b) |
      exact e1a | exact e2a)

theorem osx5_row_spec {p : ℕ} (hp : P[p]? = some osx5RowS) : osx5RowFn.Spec 500 P p := by
  intro lim d a μ r r0 hstd hyp hr
  obtain ⟨hsp, hrd1, hrd2, hf, hw⟩ := hyp
  obtain ⟨hs1, hs2⟩ := hstd
  set B := lim.word.toNat with hBdef
  have hBw : ((B : ℕ) : ℤ) ≤ lim.word := by omega
  have hB100 : 100 ≤ B := by omega
  have hsB : lim.space ≤ B := by omega
  have hw' : 2^osx5A a 0*2+osx5A a 0+16 ≤ B := by omega
  have hnB : ((osx5A a 0 : ℕ) : ℤ) ≤ lim.word := by
    have : osx5A a 0 ≤ B := by omega
    exact le_trans (by exact_mod_cast this) hBw
  have hrd1' : ∀ i < osx5A a 0, 0 ≤ μ (osx5A a 1+i) := fun i hi => (hrd1 i hi).2.2.1
  have hrd2' : ∀ i < osx5A a 0, 0 ≤ μ (osx5A a 2+i) := fun i hi => (hrd2 i hi).2.2.1
  have hit := osx5_row_iter a μ r0 hrd1' hrd2'
  have hmain := m3proc3_imeets (d := d) osx5E0 hBw osx5RowPre osx5RowPost osx5RowBody 12 (v 0)
    (osx5A a 0) a μ r0 hp ?_ (by simp [osx5RowBody, Sm.dest]) ?_ ?_ ?_ hnB
  rotate_left
  · simp [smOk, osx5RowPre, Sm.ok, slRok, m3init]; omega
  · intro j hj
    obtain ⟨h0, -⟩ := hit j hj
    exact ⟨trivial, h0⟩
  · intro j hj
    exact osx5_row_body_ok a μ r r0 hr B hB100 hsp hsB hw' hrd1 hrd2 j hj _ (hit j hj.le)
  · obtain ⟨h0, h1, h2, h3, h4, h12, h5, h7, h6, hm, hr0⟩ := hit _ le_rfl
    simp [smOk, osx5RowPost, Sm.ok, Sm.step, slRok, slEv, h4, h5, h6, h7, hm, hr0]
    omega
  refine hmain.mono ?_ ?_
  · have hs : ∀ j ∈ Finset.range (osx5A a 0), ((v 0).cost+smCost osx5E0 osx5RowBody
        (smIter osx5E0 osx5RowBody 12 (smRun osx5E0 osx5RowPre (m3init a μ r0)) j)+7) ≤ 158 := by
      intro j _
      have := osx5_row_cost (smIter osx5E0 osx5RowBody 12 (smRun osx5E0 osx5RowPre (m3init a μ r0)) j)
      simp only [Expr.cost] at *
      omega
    have hsum := Finset.sum_le_sum hs
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    unfold m3cost
    have := osx5_row_cost2 (m3init a μ r0)
    have := osx5_row_cost3 (smIter osx5E0 osx5RowBody 12 (smRun osx5E0 osx5RowPre (m3init a μ r0)) (osx5A a 0))
    simp only [osx5RowFn, Expr.cost] at *
    nlinarith
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨g0, g1, g2, g3, g4, g12, g5, g7, g6, gm, gr⟩ := hit _ le_rfl
    simp only [m3fin, osx5RowPost, smRun, Sm.step, slEv, Function.update_apply, g4, g5, g6, g7, gm,
      gr] at h1 h2 h3
    refine ⟨by simpa [osx5RowFn] using h1, ?_, ?_⟩
    · rw [h2]; funext y; simp only [osx5RowMem, Function.update_apply, osx5RowFn, osx5A]
      split_ifs <;> first | rfl | omega
    · intro z hz
      rcases hz with hz | hz
      · exact h3 (by simp [hr hz])
      · simp only [osx5RowFn, m3cells, Set.mem_ofPred_eq] at hz
        generalize osx5A a 4 = o at *
        have : z = (o : ℤ) ∨ z = (o : ℤ)+1 ∨ z = (o : ℤ)+2 := by omega
        rcases this with rfl | rfl | rfl <;> exact h3 (by simp)

theorem osx5_row_done : ∃ (s : Stmt) (c : ℕ), ∀ P p, P[p]? = some s → osx5RowFn.Spec c P p :=
  ⟨osx5RowS, 500, fun P p hp => osx5_row_spec hp⟩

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
# shells X5: the `eq` leaf

`eq(a, b, m)`: `1` iff the `m` words at `a` and `b` agree. Registers `0 a, 1 b, 2 m, 3 flag,
4 i, 5 x, 6 y`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def osx5EqPre : List Sm := [.set 3 (k 1)]
def osx5EqBody : List Sm :=
  [.ld 5 (v 0 +' v 4), .ld 6 (v 1 +' v 4), .cset (.lt (v 5) (v 6)) 3 (k 0),
   .cset (.lt (v 6) (v 5)) 3 (k 0)]
def osx5EqPost : List Sm := [.set 0 (v 3)]
def osx5EqS : Stmt :=
  smStmt osx5EqPre ;; (Stmt.for 4 (v 2) (smStmt osx5EqBody) ;; smStmt osx5EqPost)

/-- The flag after `j` words. -/
def osx5EqUp (μ : ℕ → ℤ) (a b : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => if μ (a+j) = μ (b+j) then osx5EqUp μ a b j else 0

open Classical in
theorem osx5EqUp_eq (μ : ℕ → ℤ) (a b : ℕ) : ∀ j, osx5EqUp μ a b j =
    if ∀ k < j, μ (a+k) = μ (b+k) then 1 else 0
  | 0 => by simp [osx5EqUp]
  | j+1 => by
    rw [osx5EqUp, osx5EqUp_eq μ a b j]
    by_cases h1 : μ (a+j) = μ (b+j)
    · by_cases h2 : ∀ k < j, μ (a+k) = μ (b+k)
      · have : ∀ k < j+1, μ (a+k) = μ (b+k) := fun k hk => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
          · exact h2 k h
          · exact h1
        rw [if_pos h1, if_pos h2, if_pos this]
      · have : ¬ ∀ k < j+1, μ (a+k) = μ (b+k) := fun h => h2 fun k hk => h k (by omega)
        rw [if_pos h1, if_neg h2, if_neg this]
    · have : ¬ ∀ k < j+1, μ (a+k) = μ (b+k) := fun h => h1 (h j (by omega))
      rw [if_neg h1, if_neg this]


def osx5EqI (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (s : SlSt) (j : ℕ) : Prop :=
  s.ρ 0 = osx5A a 0 ∧ s.ρ 1 = osx5A a 1 ∧ s.ρ 2 = osx5A a 2 ∧ s.ρ 4 = j ∧
  s.ρ 3 = osx5EqUp μ (osx5A a 0) (osx5A a 1) j ∧ s.μ = μ ∧ s.r = r0

theorem osx5_eq_iter (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hm : osx5A a 2 ≤ osx5A a 2)
    (hrd1 : ∀ i < osx5A a 2, 0 ≤ μ (osx5A a 0+i)) (hrd2 : ∀ i < osx5A a 2, 0 ≤ μ (osx5A a 1+i)) :
    ∀ j ≤ osx5A a 2, osx5EqI a μ r0
      (smIter osx5E0 osx5EqBody 4 (smRun osx5E0 osx5EqPre (m3init a μ r0)) j) j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, osx5EqPre, osx5EqI, m3init, Sm.step, slEv, osx5EqUp, Function.update_apply,
      osx5A]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h4, h3, hm, hr⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter osx5E0 osx5EqBody 4 (smRun osx5E0 osx5EqPre (m3init a μ r0)) j = s at *
    have e1 := hrd1 j (by omega)
    have e2 := hrd2 j (by omega)
    have l1 : (μ (osx5A a 0+j)).toNat < (μ (osx5A a 1+j)).toNat ↔ μ (osx5A a 0+j) < μ (osx5A a 1+j) := by
      omega
    have l2 : (μ (osx5A a 1+j)).toNat < (μ (osx5A a 0+j)).toNat ↔ μ (osx5A a 1+j) < μ (osx5A a 0+j) := by
      omega
    simp only [osx5EqI, smRun, osx5EqBody, Sm.step, slEv, Cn.b, h0, h1, h2, h3, h4, hm, hr,
      osx5EqUp, Function.update_apply, l1, l2]
    by_cases hx : μ (osx5A a 0+j) < μ (osx5A a 1+j) <;>
      by_cases hy : μ (osx5A a 1+j) < μ (osx5A a 0+j) <;>
      by_cases hz : μ (osx5A a 0+j) = μ (osx5A a 1+j) <;>
      simp [hx, hy, hz, Function.update_apply, l1, l2] <;> omega

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx5_eq_body_ok (a : List ℕ) (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0) (B : ℕ)
    (hB : 100 ≤ B) (hsB : lim.space ≤ B)
    (hrd1 : osx5Rd lim μ r (osx5A a 0) (osx5A a 2) lim.word.toNat)
    (hrd2 : osx5Rd lim μ r (osx5A a 1) (osx5A a 2) lim.word.toNat) (j : ℕ) (hj : j < osx5A a 2)
    (s : SlSt) (hI : osx5EqI a μ r0 s j) : smOk osx5E0 lim P d B osx5EqBody s := by
  obtain ⟨h0, h1, h2, h4, h3, hm, hr0⟩ := hI
  obtain ⟨e1a, e1b, e1c, e1d⟩ := hrd1 j hj
  obtain ⟨e2a, e2b, e2c, e2d⟩ := hrd2 j hj
  have l1 : (μ (osx5A a 0+j)).toNat < (μ (osx5A a 1+j)).toNat ↔ μ (osx5A a 0+j) < μ (osx5A a 1+j) := by
    omega
  have l2 : (μ (osx5A a 1+j)).toNat < (μ (osx5A a 0+j)).toNat ↔ μ (osx5A a 1+j) < μ (osx5A a 0+j) := by
    omega
  simp [smOk, osx5EqBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, h0, h1, h2, h3, h4, hm, hr0,
    Function.update_apply]
  (repeat' apply And.intro) <;>
    (first | omega | exact hr (by exact_mod_cast e1b) | exact hr (by exact_mod_cast e2b) |
      exact e1a | exact e2a | exact e1c | exact e2c)

open Classical in
theorem osx5_eq_spec {p : ℕ} (hp : P[p]? = some osx5EqS) : osx5EqFn.Spec 100 P p := by
  intro lim d a μ r r0 hstd hyp hr
  obtain ⟨hrd1, hrd2⟩ := hyp
  obtain ⟨hs1, hs2⟩ := hstd
  set B := lim.word.toNat with hBdef
  have hBw : ((B : ℕ) : ℤ) ≤ lim.word := by omega
  have hB100 : 100 ≤ B := by omega
  have hsB : lim.space ≤ B := by omega
  have hm : osx5A a 2 ≤ B := by
    rcases Nat.eq_zero_or_pos (osx5A a 2) with h | h
    · omega
    · have := (hrd1 (osx5A a 2-1) (by omega)).1; omega
  have hnB : ((osx5A a 2 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hm) hBw
  have hrd1' : ∀ i < osx5A a 2, 0 ≤ μ (osx5A a 0+i) := fun i hi => (hrd1 i hi).2.2.1
  have hrd2' : ∀ i < osx5A a 2, 0 ≤ μ (osx5A a 1+i) := fun i hi => (hrd2 i hi).2.2.1
  have hit := osx5_eq_iter a μ r0 le_rfl hrd1' hrd2'
  have hmain := m3proc3_imeets (d := d) osx5E0 hBw osx5EqPre osx5EqPost osx5EqBody 4 (v 2)
    (osx5A a 2) a μ r0 hp ?_ (by simp [osx5EqBody, Sm.dest]) ?_ ?_ ?_ hnB
  rotate_left
  · simp [smOk, osx5EqPre, Sm.ok, slRok, m3init]; omega
  · intro j hj
    obtain ⟨h0, h1, h2, -⟩ := hit j hj
    exact ⟨trivial, h2⟩
  · intro j hj
    exact osx5_eq_body_ok a μ r r0 hr B hB100 hsB hrd1 hrd2 j hj _ (hit j hj.le)
  · simp [smOk, osx5EqPost, Sm.ok, slRok]
  refine hmain.mono ?_ ?_
  · have hs : ∀ j ∈ Finset.range (osx5A a 2), ((v 2).cost+smCost osx5E0 osx5EqBody
        (smIter osx5E0 osx5EqBody 4 (smRun osx5E0 osx5EqPre (m3init a μ r0)) j)+7) ≤ 60 := by
      intro j _
      simp [smCost, Sm.cost, Expr.cost, Cn.cost, osx5EqBody]
    have hsum := Finset.sum_le_sum hs
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    unfold m3cost
    have c1 : smCost osx5E0 osx5EqPre (m3init a μ r0) ≤ 30 := by
      simp [smCost, Sm.cost, Expr.cost, osx5EqPre]
    have c2 : smCost osx5E0 osx5EqPost (smIter osx5E0 osx5EqBody 4 (smRun osx5E0 osx5EqPre (m3init a μ r0)) (osx5A a 2)) ≤ 30 := by
      simp [smCost, Sm.cost, Expr.cost, osx5EqPost]
    simp only [osx5EqFn, Expr.cost] at *
    nlinarith
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨g0, g1, g2, g4, g3, gm, gr⟩ := hit _ le_rfl
    simp only [m3fin, osx5EqPost, smRun, Sm.step, slEv, Function.update_apply, g3, gm, gr] at h1 h2 h3
    refine ⟨?_, by simp only [osx5EqFn]; exact h2, ?_⟩
    · rw [h1]
      simp only [osx5EqFn, ite_true]
      rw [osx5EqUp_eq]
    · simp only [osx5EqFn]; refine hr.trans ?_; exact h3

theorem osx5_eq_done : ∃ (s : Stmt) (c : ℕ), ∀ P p, P[p]? = some s → osx5EqFn.Spec c P p :=
  ⟨osx5EqS, 100, fun P p hp => osx5_eq_spec hp⟩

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
# shells X5: the `dec` leaf

`dec(n, pw, m, dv, dst, dummy)`: top bit first (`m` doubled modulo `2^n`): bit `n-1-j` set means
`mem[dst+n-1-j] := dv`, otherwise `mem[dummy] := 0`. Registers `0 n, 1 pw, 2 c, 3 dv, 4 dst,
5 dummy, 6 c+c, 7 b, 8 addr, 9 val, 10 j`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

def osx5DecBody : List Sm :=
  [.set 6 (v 2 +' v 2), .set 7 (k 0), .cset (.lt (v 1) (v 6 +' k 1)) 7 (k 1),
   .set 2 (v 6 -' (v 7 *' v 1)),
   .set 8 ((v 7 *' ((v 4 +' v 0) -' (v 10 +' k 1))) +' ((k 1 -' v 7) *' v 5)),
   .set 9 (v 7 *' v 3), .st (v 8) (v 9)]
def osx5DecPost : List Sm := [.set 0 (k 0)]
def osx5DecS : Stmt :=
  smStmt [] ;; (Stmt.for 10 (v 0) (smStmt osx5DecBody) ;; smStmt osx5DecPost)

/-- The memory after `j` decodings (stepwise). -/
def osx5DecMemJ (μ : ℕ → ℤ) (n m dv dst dummy : ℕ) : ℕ → (ℕ → ℤ)
  | 0 => μ
  | j+1 => Function.update (osx5DecMemJ μ n m dv dst dummy j)
      (if osx5Bit m (n-1-j) then dst+(n-1-j) else dummy) (if osx5Bit m (n-1-j) then (dv : ℤ) else 0)

theorem osx5DecMemJ_closed (μ : ℕ → ℤ) (n m dv dst dummy : ℕ) (hd : dummy < dst ∨ dst+n ≤ dummy) :
    ∀ j ≤ n, osx5DecMemJ μ n m dv dst dummy j = fun y =>
      if ∃ i < j, y = dst+(n-1-i) ∧ osx5Bit m (n-1-i) then (dv : ℤ)
      else if y = dummy ∧ ∃ i < j, ¬ osx5Bit m (n-1-i) then 0 else μ y := by
  intro j
  induction j with
  | zero => intro _; funext y; simp [osx5DecMemJ]
  | succ j ih =>
    intro hj
    rw [osx5DecMemJ, ih (by omega)]
    funext y
    by_cases hb : osx5Bit m (n-1-j)
    · simp only [hb, if_true, Function.update_apply]
      by_cases hy : y = dst+(n-1-j)
      · subst hy
        rw [if_pos rfl, if_pos ⟨j, by omega, rfl, hb⟩]
      · rw [if_neg hy]
        have e1 : (∃ i < j+1, y = dst+(n-1-i) ∧ osx5Bit m (n-1-i)) ↔
            ∃ i < j, y = dst+(n-1-i) ∧ osx5Bit m (n-1-i) := by
          constructor
          · rintro ⟨i, hi, h1, h2⟩
            exact ⟨i, by rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl; exact h; exact absurd h1 hy, h1, h2⟩
          · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
        have e2 : (∃ i < j+1, ¬ osx5Bit m (n-1-i)) ↔ ∃ i < j, ¬ osx5Bit m (n-1-i) := by
          constructor
          · rintro ⟨i, hi, h⟩
            exact ⟨i, by rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl; exact h'; exact absurd hb h, h⟩
          · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
        simp only [e1, e2]
    · simp only [hb, if_false, Function.update_apply]
      by_cases hy : y = dummy
      · subst hy
        rw [if_pos rfl]
        have : ¬ ∃ i < j+1, y = dst+(n-1-i) ∧ osx5Bit m (n-1-i) := by
          rintro ⟨i, hi, h, -⟩; omega
        rw [if_neg this, if_pos ⟨rfl, j, by omega, hb⟩]
      · rw [if_neg hy]
        have e1 : (∃ i < j+1, y = dst+(n-1-i) ∧ osx5Bit m (n-1-i)) ↔
            ∃ i < j, y = dst+(n-1-i) ∧ osx5Bit m (n-1-i) := by
          constructor
          · rintro ⟨i, hi, h1, h2⟩
            exact ⟨i, by rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl; exact h; exact absurd h2 hb, h1, h2⟩
          · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
        have e2 : (y = dummy ∧ ∃ i < j+1, ¬ osx5Bit m (n-1-i)) ↔ (y = dummy ∧ ∃ i < j, ¬ osx5Bit m (n-1-i)) :=
          by simp [hy]
        simp only [e1, e2]

theorem osx5DecMemJ_full (μ : ℕ → ℤ) (n m dv dst dummy : ℕ) (hd : dummy < dst ∨ dst+n ≤ dummy) :
    osx5DecMemJ μ n m dv dst dummy n = osx5DecMem μ n m dv dst dummy := by
  rw [osx5DecMemJ_closed μ n m dv dst dummy hd n le_rfl]
  funext y
  unfold osx5DecMem
  have e1 : (∃ i < n, y = dst+(n-1-i) ∧ osx5Bit m (n-1-i)) ↔
      ∃ j < n, y = dst+j ∧ osx5Bit m j := by
    constructor
    · rintro ⟨i, hi, h1, h2⟩; exact ⟨n-1-i, by omega, h1, h2⟩
    · rintro ⟨j, hj, h1, h2⟩; exact ⟨n-1-j, by omega, by rw [show n-1-(n-1-j) = j by omega]; exact h1,
        by rw [show n-1-(n-1-j) = j by omega]; exact h2⟩
  have e2 : (∃ i < n, ¬ osx5Bit m (n-1-i)) ↔ ∃ j < n, ¬ osx5Bit m j := by
    constructor
    · rintro ⟨i, hi, h⟩; exact ⟨n-1-i, by omega, h⟩
    · rintro ⟨j, hj, h⟩; exact ⟨n-1-j, by omega, by rw [show n-1-(n-1-j) = j by omega]; exact h⟩
  simp only [e1, e2]

def osx5DecI (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (s : SlSt) (j : ℕ) : Prop :=
  s.ρ 0 = osx5A a 0 ∧ s.ρ 1 = 2^osx5A a 0 ∧ s.ρ 3 = osx5A a 3 ∧ s.ρ 4 = osx5A a 4 ∧
  s.ρ 5 = osx5A a 5 ∧ s.ρ 10 = j ∧ s.ρ 2 = osx5A a 2*2^j % 2^osx5A a 0 ∧
  s.μ = osx5DecMemJ μ (osx5A a 0) (osx5A a 2) (osx5A a 3) (osx5A a 4) (osx5A a 5) j ∧ r0 ⊆ s.r

theorem osx5_dec_iter (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hpw : osx5A a 1 = 2^osx5A a 0)
    (hm : osx5A a 2 < 2^osx5A a 0) :
    ∀ j ≤ osx5A a 0, osx5DecI a μ r0
      (smIter osx5E0 osx5DecBody 10 (smRun osx5E0 [] (m3init a μ r0)) j) j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter, smRun, osx5DecI, m3init, osx5DecMemJ]
    simp [Function.update_apply]
    refine ⟨rfl, hpw, rfl, rfl, rfl, ?_⟩
    exact (Nat.mod_eq_of_lt hm).symm
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h3, h4, h5, h10, h2, hm', hr⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter osx5E0 osx5DecBody 10 (smRun osx5E0 [] (m3init a μ r0)) j = s at *
    obtain ⟨hd1, hd2⟩ := osx2_dbl (osx5A a 2) (osx5A a 0) j (by omega)
    rw [← h2] at hd1 hd2
    have hbit : osx5Bit (osx5A a 2) (osx5A a 0-1-j) ↔ 2^osx5A a 0 ≤ s.ρ 2+s.ρ 2 := by
      unfold osx5Bit; rw [hd2]
    have hlt : s.ρ 1 < s.ρ 2 + s.ρ 2 + 1 ↔ 2^osx5A a 0 ≤ s.ρ 2 + s.ρ 2 := by rw [h1]; omega
    have hcl : s.ρ 2 + s.ρ 2 < 2^osx5A a 0 * 2 := by
      have := Nat.mod_lt (osx5A a 2 * 2^j) (show 0 < 2^osx5A a 0 by positivity); omega
    by_cases hb : 2^osx5A a 0 ≤ s.ρ 2 + s.ρ 2
    · have hb' := hbit.2 hb
      rw [if_pos hb] at hd1
      simp [osx5DecI, smRun, osx5DecBody, Sm.step, slEv, Cn.b, Function.update_apply, h0, h1, h3,
        h4, h5, h10, hr, hlt, hb, hb', osx5DecMemJ, hm']
      have e : osx5A a 4 + osx5A a 0 - (j+1) = osx5A a 4 + (osx5A a 0 - 1 - j) := by omega
      rw [e]
      refine ⟨?_, rfl, fun z hz => Set.mem_insert_of_mem _ (hr hz)⟩
      generalize 2^osx5A a 0 = N at *
      generalize osx5A a 2 * 2^(j+1) % N = X at *
      omega
    · have hb' : ¬ osx5Bit (osx5A a 2) (osx5A a 0-1-j) := fun h => hb (hbit.1 h)
      rw [if_neg hb] at hd1
      simp [osx5DecI, smRun, osx5DecBody, Sm.step, slEv, Cn.b, Function.update_apply, h0, h1, h3,
        h4, h5, h10, hr, hlt, hb, hb', osx5DecMemJ, hm']
      refine ⟨by omega, fun z hz => Set.mem_insert_of_mem _ (hr hz)⟩

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx5_dec_body_ok (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (B : ℕ) (hB : 100 ≤ B)
    (hsB : lim.space ≤ B) (hpw : osx5A a 1 = 2^osx5A a 0) (hm : osx5A a 2 < 2^osx5A a 0)
    (hsp : osx5A a 4+osx5A a 0 ≤ lim.space) (hdsp : osx5A a 5 < lim.space)
    (hdv : osx5A a 3 ≤ B) (hw : 2^osx5A a 0*2+osx5A a 0+16 ≤ B) (j : ℕ)
    (hj : j < osx5A a 0) (s : SlSt) (hI : osx5DecI a μ r0 s j) :
    smOk osx5E0 lim P d B osx5DecBody s := by
  obtain ⟨h0, h1, h3, h4, h5, h10, h2, hm', hr⟩ := hI
  have hlt : s.ρ 1 < s.ρ 2 + s.ρ 2 + 1 ↔ 2^osx5A a 0 ≤ s.ρ 2 + s.ρ 2 := by rw [h1]; omega
  have hcl : s.ρ 2 + s.ρ 2 < 2^osx5A a 0 * 2 := by
    have := Nat.mod_lt (osx5A a 2 * 2^j) (show 0 < 2^osx5A a 0 by positivity); omega
  generalize 2^osx5A a 0 = N at *
  by_cases hb : N ≤ s.ρ 2 + s.ρ 2
  · simp [smOk, osx5DecBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, Function.update_apply, h0, h1,
      h3, h4, h5, h10, hlt, hb]
    (repeat' apply And.intro) <;> omega
  · simp [smOk, osx5DecBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, Function.update_apply, h0, h1,
      h3, h4, h5, h10, hlt, hb]
    (repeat' apply And.intro) <;> omega

theorem osx5_dec_spec {p : ℕ} (hp : P[p]? = some osx5DecS) : osx5DecFn.Spec 150 P p := by
  intro lim d a μ r r0 hstd hyp hr
  obtain ⟨hpw, hm, hsp, hdsp, hdis, hdv, hw⟩ := hyp
  obtain ⟨hs1, hs2⟩ := hstd
  set B := lim.word.toNat with hBdef
  have hBw : ((B : ℕ) : ℤ) ≤ lim.word := by omega
  have hB100 : 100 ≤ B := by omega
  have hsB : lim.space ≤ B := by omega
  have hw' : 2^osx5A a 0*2+osx5A a 0+16 ≤ B := by omega
  have hnB : ((osx5A a 0 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : osx5A a 0 ≤ B)) hBw
  have hit := osx5_dec_iter a μ r0 hpw hm
  have hmain := m3proc3_imeets (d := d) osx5E0 hBw [] osx5DecPost osx5DecBody 10 (v 0)
    (osx5A a 0) a μ r0 hp trivial (by simp [osx5DecBody, Sm.dest]) ?_ ?_ ?_ hnB
  rotate_left
  · intro j hj
    obtain ⟨h0, -⟩ := hit j hj
    exact ⟨trivial, h0⟩
  · intro j hj
    exact osx5_dec_body_ok a μ r0 B hB100 hsB hpw hm hsp hdsp hdv hw' j hj _ (hit j hj.le)
  · simp [smOk, osx5DecPost, Sm.ok, slRok]
  refine hmain.mono ?_ ?_
  · have hs : ∀ j ∈ Finset.range (osx5A a 0), ((v 0).cost+smCost osx5E0 osx5DecBody
        (smIter osx5E0 osx5DecBody 10 (smRun osx5E0 [] (m3init a μ r0)) j)+7) ≤ 140 := by
      intro j _
      simp [smCost, Sm.cost, Expr.cost, Cn.cost, osx5DecBody]
    have hsum := Finset.sum_le_sum hs
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    unfold m3cost
    have c2 : smCost osx5E0 osx5DecPost (smIter osx5E0 osx5DecBody 10 (smRun osx5E0 [] (m3init a μ r0)) (osx5A a 0)) ≤ 30 := by
      simp [smCost, Sm.cost, Expr.cost, osx5DecPost]
    simp only [osx5DecFn, Expr.cost, smCost] at *
    nlinarith
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨g0, g1, g3, g4, g5, g10, g2, gm, gr⟩ := hit _ le_rfl
    simp only [m3fin, osx5DecPost, smRun, Sm.step, slEv, Function.update_apply] at h1 h2 h3
    simp only [smRun] at gm gr
    refine ⟨?_, ?_, ?_⟩
    · simp only [osx5DecFn]; rw [h1]; simp
    · simp only [osx5DecFn]; rw [h2, gm]
      exact osx5DecMemJ_full _ _ _ _ _ _ hdis
    · simp only [osx5DecFn]; exact hr.trans (gr.trans h3)

theorem osx5_dec_done : ∃ (s : Stmt) (c : ℕ), ∀ P p, P[p]? = some s → osx5DecFn.Spec c P p :=
  ⟨osx5DecS, 150, fun P p hp => osx5_dec_spec hp⟩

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
# shells X5: the `fill` leaf

`fill(dst, len, v)`: `mem[dst+i] := v-1` for `i < len` (`stm1`). Registers `0 dst, 1 len, 2 v, 3 i`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def osx5FillBody : List Sm := [.stm1 (v 0 +' v 3) (v 2)]
def osx5FillS : Stmt := smStmt [] ;; (Stmt.for 3 (v 1) (smStmt osx5FillBody) ;; smStmt [])

def osx5FillMemJ (μ : ℕ → ℤ) (dst j v : ℕ) : ℕ → ℤ :=
  fun y => if dst ≤ y ∧ y < dst+j then (v : ℤ)-1 else μ y

def osx5FillI (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (s : SlSt) (j : ℕ) : Prop :=
  s.ρ 0 = osx5A a 0 ∧ s.ρ 1 = osx5A a 1 ∧ s.ρ 2 = osx5A a 2 ∧ s.ρ 3 = j ∧
  s.μ = osx5FillMemJ μ (osx5A a 0) j (osx5A a 2) ∧ r0 ⊆ s.r ∧ m3cells (osx5A a 0) j ⊆ s.r

theorem osx5_fill_iter (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ osx5A a 1, osx5FillI a μ r0
      (smIter osx5E0 osx5FillBody 3 (smRun osx5E0 [] (m3init a μ r0)) j) j := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨by simp [smIter, smRun, m3init, osx5A], by simp [smIter, smRun, m3init, osx5A],
      by simp [smIter, smRun, m3init, osx5A], by simp [smIter, smRun, m3init], ?_, ?_, ?_⟩
    · funext z; simp [smIter, smRun, m3init, osx5FillMemJ]
    · simp [smIter, smRun, m3init]
    · intro z hz; simp only [m3cells, Set.mem_ofPred_eq] at hz; omega
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, hm, hr, hc⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter osx5E0 osx5FillBody 3 (smRun osx5E0 [] (m3init a μ r0)) j = s at *
    simp only [osx5FillI, smRun, osx5FillBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3]
    refine ⟨by simp, by simp, by simp, by simp, ?_, fun z hz => Set.mem_insert_of_mem _ (hr hz), ?_⟩
    · funext z
      rw [hm]
      by_cases hz : z = osx5A a 0+j
      · subst hz; simp [osx5FillMemJ]
      · rw [Function.update_of_ne hz]; simp only [osx5FillMemJ]
        by_cases h3 : osx5A a 0 ≤ z ∧ z < osx5A a 0+(j+1)
        · rw [if_pos ⟨h3.1, by omega⟩, if_pos h3]
        · rw [if_neg (by omega), if_neg h3]
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      by_cases h : z = ((osx5A a 0+j : ℕ) : ℤ)
      · subst h; exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ (hc ?_)
        simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx5_fill_spec {p : ℕ} (hp : P[p]? = some osx5FillS) : osx5FillFn.Spec 30 P p := by
  intro lim d a μ r r0 hstd hyp hr
  obtain ⟨hsp, hv⟩ := hyp
  obtain ⟨hs1, hs2⟩ := hstd
  set B := lim.word.toNat with hBdef
  have hBw : ((B : ℕ) : ℤ) ≤ lim.word := by omega
  have hB100 : 100 ≤ B := by omega
  have hsB : lim.space ≤ B := by omega
  have hnB : ((osx5A a 1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : osx5A a 1 ≤ B)) hBw
  have hit := osx5_fill_iter a μ r0
  have hmain := m3proc3_imeets (d := d) osx5E0 hBw [] [] osx5FillBody 3 (v 1)
    (osx5A a 1) a μ r0 hp trivial (by simp [osx5FillBody, Sm.dest]) ?_ ?_ trivial hnB
  rotate_left
  · intro j hj
    obtain ⟨h0, h1, h2, h3, -⟩ := hit j hj
    exact ⟨trivial, h1⟩
  · intro j hj
    obtain ⟨h0, h1, h2, h3, hm, hr0, hc⟩ := hit j hj.le
    generalize smIter osx5E0 osx5FillBody 3 (smRun osx5E0 [] (m3init a μ r0)) j = s at *
    simp only [smOk, osx5FillBody, Sm.ok, Sm.step, slRok, slEv, h0, h3, h2, and_true]
    (repeat' apply And.intro) <;> first | trivial | omega
  refine hmain.mono ?_ ?_
  · have hs : ∀ j ∈ Finset.range (osx5A a 1), ((v 1).cost+smCost osx5E0 osx5FillBody
        (smIter osx5E0 osx5FillBody 3 (smRun osx5E0 [] (m3init a μ r0)) j)+7) ≤ 15 := by
      intro j _
      simp [smCost, Sm.cost, Expr.cost, osx5FillBody]
    have hsum := Finset.sum_le_sum hs
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    unfold m3cost
    simp only [osx5FillFn, Expr.cost, smCost] at *
    nlinarith
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨g0, g1, g2, g3, gm, hr0', gc⟩ := hit _ le_rfl
    simp only [m3fin, smRun] at h1 h2 h3 g0 g1 g2 g3 gm hr0' gc
    refine ⟨by simp only [osx5FillFn]; rw [h1]; simp [g0], ?_, ?_⟩
    · simp only [osx5FillFn]; rw [h2, gm]; rfl
    · intro z hz
      rcases hz with hz | hz
      · exact h3 (hr0' (hr hz))
      · exact h3 (gc hz)

theorem osx5_fill_done : ∃ (s : Stmt) (c : ℕ), ∀ P p, P[p]? = some s → osx5FillFn.Spec c P p :=
  ⟨osx5FillS, 30, fun P p hp => osx5_fill_spec hp⟩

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
# shells X5: calls to leaves

`osx5Env fn cs`: the `SmEnv` of a procedure whose callee at address `p` meets `fn p` with
constant `cs p`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def osx5Env (fn : ℕ → OS5Fn) (cs : ℕ → ℕ) : SmEnv :=
  ⟨fun p v μ => (fn p).O v μ, fun p v μ => (fn p).M v μ, fun p v r => (fn p).R v r,
    fun p v => cs p * (fn p).T v⟩

section

variable {lim : Limits} {P : Program} {d B : ℕ} {fn : ℕ → OS5Fn} {cs : ℕ → ℕ}

theorem osx5_step_call (b x : ℕ) (es : List Expr) (s : SlSt) :
    Sm.step (osx5Env fn cs) (.call b es x) s =
      ⟨Function.update s.ρ x ((fn b).O (es.map (slEv s.ρ)) s.μ), (fn b).M (es.map (slEv s.ρ)) s.μ,
        (fn b).R (es.map (slEv s.ρ)) s.r⟩ := by
  simp [Sm.step, osx5Env]

theorem osx5_cost_call (b x : ℕ) (es : List Expr) (s : SlSt) :
    Sm.cost (osx5Env fn cs) (.call b es x) s =
      (es.map Expr.cost).sum+2+cs b * (fn b).T (es.map (slEv s.ρ)) := by
  simp [Sm.cost, osx5Env]

theorem osx5_ok_call (b x : ℕ) (es : List Expr) (hF : (fn b).Spec (cs b) P b) (hstd : Std lim)
    (hdep : d < lim.depth) (s : SlSt) (hes : ∀ e ∈ es, slRok s.ρ B e)
    (hy : (fn b).hyp lim (d+1) (es.map (slEv s.ρ)) s.μ s.r)
    (hRs : s.r ⊆ (fn b).R (es.map (slEv s.ρ)) s.r) :
    Sm.ok (osx5Env fn cs) lim P d B (.call b es x) s := by
  refine ⟨hes, hdep, hRs, fun r0 hr0 => ?_⟩
  exact hF lim (d+1) _ s.μ s.r r0 hstd hy hr0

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
# shells X5: the `sub` leaf

`sub(n, a, b, pw)`: moves the arguments to the registers of the X2 subset-test loop
(`osx2SubBody`, registers `10..19`), runs it `n` times, returns the flag `17`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def osx5SubPre : List Sm := [.set 10 (v 1), .set 11 (v 2), .set 12 (v 3), .set 13 (v 0), .set 17 (k 1)]
def osx5SubPost : List Sm := [.set 0 (v 17)]
def osx5SubS : Stmt :=
  smStmt osx5SubPre ;; (Stmt.for 14 (v 0) (smStmt osx2SubBody) ;; smStmt osx5SubPost)

section

variable {lim : Limits} {P : Program} {d : ℕ}

open Classical in
theorem osx5_sub_spec {p : ℕ} (hp : P[p]? = some osx5SubS) : osx5SubFn.Spec 100 P p := by
  intro lim d a μ r r0 hstd hyp hr
  obtain ⟨hpw, ha, hb, hw⟩ := hyp
  obtain ⟨hs1, hs2⟩ := hstd
  set B := lim.word.toNat with hBdef
  have hBw : ((B : ℕ) : ℤ) ≤ lim.word := by omega
  have hw' : 2^osx5A a 0*2+osx5A a 0+16 ≤ B := by omega
  have hnB : ((osx5A a 0 : ℕ) : ℤ) ≤ lim.word := by
    have : osx5A a 0 ≤ B := by omega
    exact le_trans (by exact_mod_cast this) hBw
  have hpre : ∀ s0 : SlSt, s0 = smRun osx5E0 osx5SubPre (m3init a μ r0) →
      s0.ρ 0 = osx5A a 0 ∧ s0.ρ 10 = osx5A a 1 ∧ s0.ρ 11 = osx5A a 2 ∧ s0.ρ 12 = 2^osx5A a 0 ∧ s0.ρ 13 = osx5A a 0 ∧
      s0.ρ 17 = 1 ∧ s0.μ = μ ∧ s0.r = r0 := by
    intro s0 hs0
    subst hs0
    simp [smRun, osx5SubPre, Sm.step, slEv, m3init, Function.update_apply]
    exact ⟨rfl, rfl, rfl, hpw, rfl⟩
  set s0 := smRun osx5E0 osx5SubPre (m3init a μ r0) with hs0
  obtain ⟨q0, q10, q11, q12, q13, q17, qm, qr⟩ := hpre s0 rfl
  have hit := fun j hj => osx2_sub_iter osx5E0 (osx5A a 0) (osx5A a 1) (osx5A a 2) ha hb s0
    q10 q11 q12 q13 q17 j hj _ rfl
  have hmain := m3proc3_imeets (d := d) osx5E0 hBw osx5SubPre osx5SubPost osx2SubBody 14 (v 0)
    (osx5A a 0) a μ r0 hp ?_ (by simp [osx2SubBody, Sm.dest]) ?_ ?_ ?_ hnB
  rotate_left
  · simp [smOk, osx5SubPre, Sm.ok, slRok, m3init]; omega
  · intro j hj
    exact ⟨trivial, by simp only [slEv]; rw [(hit j hj).2.1 0 (by norm_num)]; exact q0⟩
  · intro j hj
    have hh := (hit j hj.le).1
    exact osx2_sub_ok osx5E0 B (osx5A a 0) (osx5A a 1) (osx5A a 2) j hj (by omega) _ hh.1 hh.2.1
      hh.2.2.1
  · simp [smOk, osx5SubPost, Sm.ok, slRok]
  refine hmain.mono ?_ ?_
  · have hs : ∀ j ∈ Finset.range (osx5A a 0), ((v 0).cost+smCost osx5E0 osx2SubBody
        (smIter osx5E0 osx2SubBody 14 (smRun osx5E0 osx5SubPre (m3init a μ r0)) j)+7) ≤ 54 := by
      intro j _
      have := osx2_sub_cost osx5E0 (smIter osx5E0 osx2SubBody 14 (smRun osx5E0 osx5SubPre (m3init a μ r0)) j)
      simp only [Expr.cost] at *
      omega
    have hsum := Finset.sum_le_sum hs
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    unfold m3cost
    have c1 : smCost osx5E0 osx5SubPre (m3init a μ r0) ≤ 30 := by
      simp [smCost, Sm.cost, Expr.cost, osx5SubPre]
    have c2 : smCost osx5E0 osx5SubPost (smIter osx5E0 osx2SubBody 14 (smRun osx5E0 osx5SubPre (m3init a μ r0)) (osx5A a 0)) ≤ 30 := by
      simp [smCost, Sm.cost, Expr.cost, osx5SubPost]
    simp only [osx5SubFn, Expr.cost] at *
    nlinarith
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨⟨g0, g1, g2, g3, g14, g17, gm, gr⟩, -, -⟩ := hit _ le_rfl
    simp only [m3fin, osx5SubPost, smRun, Sm.step, slEv, Function.update_apply, g17, gm, gr] at h1 h2 h3
    refine ⟨?_, by simp only [osx5SubFn]; rw [h2, gm, qm], ?_⟩
    · rw [h1]
      simp only [osx5SubFn, ite_true]
      rw [g17]
      have := osx2SubUp_full (osx5A a 0) (osx5A a 1) (osx5A a 2)
      unfold osx2Sub at this
      exact congrArg (fun x : ℕ => (x : ℤ)) (if_congr this rfl rfl)
    · simp only [osx5SubFn]; refine hr.trans ?_; rw [← qr, ← gr]; exact h3

theorem osx5_sub_done : ∃ (s : Stmt) (c : ℕ), ∀ P p, P[p]? = some s → osx5SubFn.Spec c P p :=
  ⟨osx5SubS, 100, fun P p hp => osx5_sub_spec hp⟩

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
# shells X5: the `find` leaf

`find(ptr, len, stride, n, pw, priv)`: first `i < len` whose mask word `ptr+i*stride` is a
subset of `priv` (calls `sub`), else `len`. Registers `0..5` arguments, `6 i, 7 a, 8 x, 9 found,
10 idx, 11 t`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

/-- First index below `j` with the property, else `len`. -/
def osx5FirstS (len : ℕ) (p : ℕ → Prop) (j : ℕ) : ℕ :=
  if h : ∃ i, i < j ∧ p i then Nat.find h else len


theorem osx5FirstS_succ (len : ℕ) (p : ℕ → Prop) (j : ℕ) :
    osx5FirstS len p (j+1) =
      if (∃ i, i < j ∧ p i) then osx5FirstS len p j else if p j then j else len := by
  unfold osx5FirstS
  by_cases h : ∃ i, i < j ∧ p i
  · have h' : ∃ i, i < j+1 ∧ p i := by obtain ⟨i, hi, hp⟩ := h; exact ⟨i, by omega, hp⟩
    rw [dif_pos h', dif_pos h, if_pos h]
    rw [Nat.find_eq_iff]
    have hf := (Nat.find_spec h).1
    refine ⟨⟨by omega, (Nat.find_spec h).2⟩, fun m hm => ?_⟩
    rintro ⟨-, hp⟩
    exact Nat.find_min h hm ⟨by omega, hp⟩
  · rw [if_neg h]
    by_cases hj : p j
    · have h' : ∃ i, i < j+1 ∧ p i := ⟨j, by omega, hj⟩
      rw [dif_pos h', if_pos hj, Nat.find_eq_iff]
      refine ⟨⟨by omega, hj⟩, fun m hm => ?_⟩
      rintro ⟨-, hp⟩
      exact h ⟨m, hm, hp⟩
    · have h' : ¬ ∃ i, i < j+1 ∧ p i := by
        rintro ⟨i, hi, hp⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
        · exact h ⟨i, h1, hp⟩
        · exact hj hp
      rw [dif_neg h', if_neg hj]

theorem osx5FirstS_zero (len : ℕ) (p : ℕ → Prop) : osx5FirstS len p 0 = len := by
  unfold osx5FirstS; rw [dif_neg]; rintro ⟨i, hi, -⟩; omega

@[simp] theorem osx5A_c0 (x : ℕ) (l : List ℕ) : osx5A (x::l) 0 = x := rfl
@[simp] theorem osx5A_cs (x : ℕ) (l : List ℕ) (i : ℕ) : osx5A (x::l) (i+1) = osx5A l i := rfl

def osx5FindPre : List Sm := [.set 9 (k 0), .set 10 (v 1)]
def osx5FindBody (b : ℕ) : List Sm :=
  [.ld 7 (v 0 +' (v 6 *' v 2)), .call b [v 3, v 7, v 5, v 4] 8, .set 11 (v 8 *' (k 1 -' v 9)),
   .cset (.eq (v 11) (k 1)) 10 (v 6), .set 9 (v 9 +' v 11)]
def osx5FindPost : List Sm := [.set 0 (v 10)]
def osx5FindS (b : ℕ) : Stmt :=
  smStmt osx5FindPre ;; (Stmt.for 6 (v 1) (smStmt (osx5FindBody b)) ;; smStmt osx5FindPost)

def osx5FindEnv (c1 b : ℕ) : SmEnv := osx5Env (fun _ => osx5SubFn) (fun _ => c1)

/-- The property of entry `i`. -/
def osx5FindP (μ : ℕ → ℤ) (a : List ℕ) (i : ℕ) : Prop :=
  osx5Sub (osx5A a 3) (μ (osx5A a 0+i*osx5A a 2)).toNat (osx5A a 5)

def osx5FindI (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (s : SlSt) (j : ℕ) : Prop :=
  s.ρ 0 = osx5A a 0 ∧ s.ρ 1 = osx5A a 1 ∧ s.ρ 2 = osx5A a 2 ∧ s.ρ 3 = osx5A a 3 ∧
  s.ρ 4 = osx5A a 4 ∧ s.ρ 5 = osx5A a 5 ∧ s.ρ 6 = j ∧
  s.ρ 9 = (if ∃ i, i < j ∧ osx5FindP μ a i then 1 else 0) ∧
  s.ρ 10 = osx5FirstS (osx5A a 1) (osx5FindP μ a) j ∧ s.μ = μ ∧ s.r = r0

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx5_find_iter (c1 b : ℕ) (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ osx5A a 1, osx5FindI a μ r0
      (smIter (osx5FindEnv c1 b) (osx5FindBody b) 6 (smRun (osx5FindEnv c1 b) osx5FindPre (m3init a μ r0)) j) j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, osx5FindPre, osx5FindI, m3init, Sm.step, slEv, Function.update_apply,
      osx5FirstS_zero, osx5A]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h9, h10, hm, hr⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter (osx5FindEnv c1 b) (osx5FindBody b) 6 (smRun (osx5FindEnv c1 b) osx5FindPre (m3init a μ r0)) j = s at *
    have hex : (∃ i ≤ j, osx5FindP μ a i) ↔ (∃ i, i < j ∧ osx5FindP μ a i) ∨ osx5FindP μ a j := by
      constructor
      · rintro ⟨i, hi, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hi) with h' | rfl
        · exact Or.inl ⟨i, h', h⟩
        · exact Or.inr h
      · rintro (⟨i, hi, h⟩ | h)
        · exact ⟨i, by omega, h⟩
        · exact ⟨j, le_rfl, h⟩
    have hpj' : osx5Sub (osx5A a 3) (μ (osx5A a 0+j*osx5A a 2)).toNat (osx5A a 5) ↔ osx5FindP μ a j :=
      Iff.rfl
    simp only [osx5FindI, osx5FirstS_succ]
    by_cases hfd : ∃ i, i < j ∧ osx5FindP μ a i <;> by_cases hpj : osx5FindP μ a j <;>
    simp [smRun, osx5FindBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, h4, h5, h6, hm,
      hr, osx5FindEnv, osx5Env, osx5SubFn, Cn.b, hfd, hpj, hpj', h9, h10, hex] <;>
    first | done | (rw [osx5FirstS, dif_neg hfd])

theorem osx5_find_body_ok (c1 b : ℕ) (hF : osx5SubFn.Spec c1 P b) (hstd : Std lim)
    (a : List ℕ) (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0) (B : ℕ) (hB : B = lim.word.toNat)
    (hdep : d < lim.depth) (hpw : osx5A a 4 = 2^osx5A a 3) (hpr : osx5A a 5 < 2^osx5A a 3)
    (hrd : ∀ i < osx5A a 1, osx5Rd lim μ r (osx5A a 0+i*osx5A a 2) 1 (2^osx5A a 3-1))
    (hw : ((2^osx5A a 3*2+osx5A a 3+16 : ℕ) : ℤ) ≤ lim.word) (j : ℕ) (hj : j < osx5A a 1)
    (s : SlSt) (hI : osx5FindI a μ r0 s j) :
    smOk (osx5FindEnv c1 b) lim P d B (osx5FindBody b) s := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h9, h10, hm, hr0⟩ := hI
  obtain ⟨e1, e2, e3, e4⟩ := hrd j hj 0 (by omega)
  have hstd0 := hstd
  obtain ⟨hs1, hs2⟩ := hstd
  have hBw : ((B : ℕ) : ℤ) ≤ lim.word := by omega
  have h9' : s.ρ 9 ≤ 1 := by rw [h9]; split_ifs <;> omega
  simp only [add_zero] at e1 e2 e3 e4
  have hA : (μ (osx5A a 0+j*osx5A a 2)).toNat < 2^osx5A a 3 := by
    have : 0 < 2^osx5A a 3 := by positivity
    omega
  simp only [smOk, osx5FindBody]
  refine ⟨?_, ?_, ?_⟩
  · simp [Sm.ok, slRok, slEv, h0, h6, h2, hm, hr0]
    refine ⟨by omega, e1, hr (by exact_mod_cast e2), e3⟩
  · have hst : Sm.step (osx5FindEnv c1 b) (Sm.ld 7 (Expr.op Op.add (v 0) (Expr.op Op.mul (v 6) (v 2)))) s =
        ⟨Function.update s.ρ 7 (μ (osx5A a 0+j*osx5A a 2)).toNat, μ, r0⟩ := by
      simp [Sm.step, slEv, h0, h6, h2, hm, hr0]
    rw [hst]
    refine osx5_ok_call (fn := fun _ => osx5SubFn) (cs := fun _ => c1) b 8 _ hF hstd0 hdep _ ?_ ?_ ?_
    · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> simp [slRok]
    · simp [osx5SubFn, slEv, Function.update_apply, h3, h4, h5, hpw]
      have e4' : μ (osx5A a 0+j*osx5A a 2) ≤ (2^osx5A a 3 : ℤ) - 1 := by
        have := e4
        rw [Nat.cast_sub Nat.one_le_two_pow] at this
        push_cast at this
        exact this
      refine ⟨by linarith, hpr, by exact_mod_cast hw⟩
    · simp [osx5SubFn]
  · have hst : Sm.step (osx5FindEnv c1 b) (Sm.ld 7 (Expr.op Op.add (v 0) (Expr.op Op.mul (v 6) (v 2)))) s =
        ⟨Function.update s.ρ 7 (μ (osx5A a 0+j*osx5A a 2)).toNat, μ, r0⟩ := by
      simp [Sm.step, slEv, h0, h6, h2, hm, hr0]
    rw [hst]
    have hc := osx5_step_call (fn := fun _ => osx5SubFn) (cs := fun _ => c1) b 8
      [v 3, v 7, v 5, v 4] ⟨Function.update s.ρ 7 (μ (osx5A a 0+j*osx5A a 2)).toNat, μ, r0⟩
    have hc' : Sm.step (osx5FindEnv c1 b) (Sm.call b [v 3, v 7, v 5, v 4] 8)
        ⟨Function.update s.ρ 7 (μ (osx5A a 0+j*osx5A a 2)).toNat, μ, r0⟩ = _ := hc
    rw [hc']
    have hB1 : 1 ≤ B := by omega
    rcases (show s.ρ 9 = 0 ∨ s.ρ 9 = 1 by omega) with h | h <;>
    by_cases hs : osx5Sub (s.ρ 3) (μ (osx5A a 0 + j * osx5A a 2)).toNat (s.ρ 5) <;>
    simp [smOk, Sm.ok, Sm.step, slRok, slEv, osx5SubFn, Function.update_apply, Cn.ok, Cn.b, h, hs, hB1]
    all_goals omega

theorem osx5_find_spec (c1 b : ℕ) {p : ℕ} (hF : osx5SubFn.Spec c1 P b)
    (hp : P[p]? = some (osx5FindS b)) : osx5FindFn.Spec (c1+150) P p := by
  intro lim d a μ r r0 hstd hyp hr
  obtain ⟨hdep, hpw, hpr, hrd, hw, hlen⟩ := hyp
  have hstd0 := hstd
  obtain ⟨hs1, hs2⟩ := hstd
  set B := lim.word.toNat with hBdef
  have hBw : ((B : ℕ) : ℤ) ≤ lim.word := by omega
  have hlenB : osx5A a 1 ≤ B := by omega
  have hit := osx5_find_iter c1 b a μ r0
  have hmain := m3proc3_imeets (d := d) (osx5FindEnv c1 b) hBw osx5FindPre osx5FindPost
    (osx5FindBody b) 6 (v 1) (osx5A a 1) a μ r0 hp ?_ (by simp [osx5FindBody, Sm.dest]) ?_ ?_ ?_ hlen
  rotate_left
  · simp [smOk, osx5FindPre, Sm.ok, slRok, m3init]
  · intro j hj
    obtain ⟨-, h1, -⟩ := hit j hj
    exact ⟨trivial, h1⟩
  · intro j hj
    exact osx5_find_body_ok c1 b hF hstd0 a μ r r0 hr B hBdef (by omega) hpw hpr hrd hw j hj _
      (hit j hj.le)
  · simp [smOk, osx5FindPost, Sm.ok, slRok]
  refine hmain.mono ?_ ?_
  · have hs : ∀ j ∈ Finset.range (osx5A a 1), ((v 1).cost+smCost (osx5FindEnv c1 b) (osx5FindBody b)
        (smIter (osx5FindEnv c1 b) (osx5FindBody b) 6 (smRun (osx5FindEnv c1 b) osx5FindPre (m3init a μ r0)) j)+7)
        ≤ 80 + c1*(osx5A a 3+1) := by
      intro j hj
      have hI := hit j (by simp at hj; omega)
      generalize smIter (osx5FindEnv c1 b) (osx5FindBody b) 6 (smRun (osx5FindEnv c1 b) osx5FindPre (m3init a μ r0)) j = s at *
      obtain ⟨h0, h1, h2, h3, h4, h5, h6, h9, h10, hm, hr0⟩ := hI
      have hcg : ∀ s' : SlSt, Sm.cost (osx5FindEnv c1 b) (Sm.call b [v 3, v 7, v 5, v 4] 8) s' =
          4+2+c1*(s'.ρ 3+1) := by
        intro s'
        unfold osx5FindEnv
        rw [osx5_cost_call (fn := fun _ => osx5SubFn) (cs := fun _ => c1) b 8 [v 3, v 7, v 5, v 4] s']
        simp [osx5SubFn, slEv, Expr.cost]
      simp only [smCost, osx5FindBody]
      rw [hcg]
      simp [Sm.cost, Expr.cost, Cn.cost, Sm.step, Function.update_apply, h3]
      nlinarith
    have hsum := Finset.sum_le_sum hs
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    unfold m3cost
    have c1' : smCost (osx5FindEnv c1 b) osx5FindPre (m3init a μ r0) ≤ 30 := by
      simp [smCost, Sm.cost, Expr.cost, osx5FindPre]
    have c2 : smCost (osx5FindEnv c1 b) osx5FindPost (smIter (osx5FindEnv c1 b) (osx5FindBody b) 6 (smRun (osx5FindEnv c1 b) osx5FindPre (m3init a μ r0)) (osx5A a 1)) ≤ 30 := by
      simp [smCost, Sm.cost, Expr.cost, osx5FindPost]
    simp only [osx5FindFn, Expr.cost] at *
    nlinarith
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g9, g10, gm, gr⟩ := hit _ le_rfl
    simp only [m3fin, osx5FindPost, smRun, Sm.step, slEv, Function.update_apply] at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · simp only [osx5FindFn, osx5FindIdx]; rw [h1]; simp [g10]; rfl
    · simp only [osx5FindFn]; rw [h2]; simpa using gm
    · simp only [osx5FindFn]; refine hr.trans ?_; simpa [gr] using h3

theorem osx5_find_done (c1 : ℕ) : ∃ (s : ℕ → Stmt) (c : ℕ), ∀ P p b, P[p]? = some (s b) →
    osx5SubFn.Spec c1 P b → osx5FindFn.Spec c P p :=
  ⟨osx5FindS, c1+150, fun P p b hp hF => osx5_find_spec c1 b hF hp⟩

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
# shells X5: the `scan` leaf

`scan(ptr, len, stride, z, m)`: first `i < len` whose first `m` words agree with those at `z`
(calls `eq`), else `len`. Registers as `find`: `6 i, 7 addr, 8 x, 9 found, 10 idx, 11 t`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

def osx5ScanPre : List Sm := [.set 9 (k 0), .set 10 (v 1)]
def osx5ScanBody (b : ℕ) : List Sm :=
  [.set 7 (v 0 +' (v 6 *' v 2)), .call b [v 7, v 3, v 4] 8, .set 11 (v 8 *' (k 1 -' v 9)),
   .cset (.eq (v 11) (k 1)) 10 (v 6), .set 9 (v 9 +' v 11)]
def osx5ScanPost : List Sm := [.set 0 (v 10)]
def osx5ScanS (b : ℕ) : Stmt :=
  smStmt osx5ScanPre ;; (Stmt.for 6 (v 1) (smStmt (osx5ScanBody b)) ;; smStmt osx5ScanPost)

def osx5ScanEnv (c1 b : ℕ) : SmEnv := osx5Env (fun _ => osx5EqFn) (fun _ => c1)

/-- The property of entry `i`. -/
def osx5ScanP (μ : ℕ → ℤ) (a : List ℕ) (i : ℕ) : Prop :=
  ∀ k < osx5A a 4, μ (osx5A a 0+i*osx5A a 2+k) = μ (osx5A a 3+k)

def osx5ScanI (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (s : SlSt) (j : ℕ) : Prop :=
  s.ρ 0 = osx5A a 0 ∧ s.ρ 1 = osx5A a 1 ∧ s.ρ 2 = osx5A a 2 ∧ s.ρ 3 = osx5A a 3 ∧
  s.ρ 4 = osx5A a 4 ∧ s.ρ 5 = osx5A a 5 ∧ s.ρ 6 = j ∧
  s.ρ 9 = (if ∃ i, i < j ∧ osx5ScanP μ a i then 1 else 0) ∧
  s.ρ 10 = osx5FirstS (osx5A a 1) (osx5ScanP μ a) j ∧ s.μ = μ ∧ s.r = r0

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx5_scan_iter (c1 b : ℕ) (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ osx5A a 1, osx5ScanI a μ r0
      (smIter (osx5ScanEnv c1 b) (osx5ScanBody b) 6 (smRun (osx5ScanEnv c1 b) osx5ScanPre (m3init a μ r0)) j) j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, osx5ScanPre, osx5ScanI, m3init, Sm.step, slEv, Function.update_apply,
      osx5FirstS_zero, osx5A]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h9, h10, hm, hr⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter (osx5ScanEnv c1 b) (osx5ScanBody b) 6 (smRun (osx5ScanEnv c1 b) osx5ScanPre (m3init a μ r0)) j = s at *
    have hex : (∃ i ≤ j, osx5ScanP μ a i) ↔ (∃ i, i < j ∧ osx5ScanP μ a i) ∨ osx5ScanP μ a j := by
      constructor
      · rintro ⟨i, hi, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hi) with h' | rfl
        · exact Or.inl ⟨i, h', h⟩
        · exact Or.inr h
      · rintro (⟨i, hi, h⟩ | h)
        · exact ⟨i, by omega, h⟩
        · exact ⟨j, le_rfl, h⟩
    have hpj' : (∀ k < osx5A a 4, μ (osx5A a 0+j*osx5A a 2+k) = μ (osx5A a 3+k)) ↔ osx5ScanP μ a j :=
      Iff.rfl
    simp only [osx5ScanI, osx5FirstS_succ]
    by_cases hfd : ∃ i, i < j ∧ osx5ScanP μ a i <;> by_cases hpj : osx5ScanP μ a j <;>
    simp [smRun, osx5ScanBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, h4, h5, h6, hm,
      hr, osx5ScanEnv, osx5Env, osx5EqFn, Cn.b, hfd, hpj, hpj', h9, h10, hex] <;>
    first | done | (rw [osx5FirstS, dif_neg hfd])

theorem osx5Rd_mono {lim : Limits} {μ : ℕ → ℤ} {r r0 : Set ℤ} {a m bd : ℕ} (hr : r ⊆ r0)
    (h : osx5Rd lim μ r a m bd) : osx5Rd lim μ r0 a m bd :=
  fun i hi => ⟨(h i hi).1, hr (h i hi).2.1, (h i hi).2.2⟩

theorem osx5_scan_body_ok (c1 b : ℕ) (hF : osx5EqFn.Spec c1 P b) (hstd : Std lim)
    (a : List ℕ) (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0) (B : ℕ) (hB : B = lim.word.toNat)
    (hdep : d < lim.depth)
    (hrdA : ∀ i < osx5A a 1, osx5Rd lim μ r (osx5A a 0+i*osx5A a 2) (osx5A a 4) lim.word.toNat ∧
      osx5A a 0+i*osx5A a 2 ≤ lim.word.toNat)
    (hrdZ : osx5Rd lim μ r (osx5A a 3) (osx5A a 4) lim.word.toNat) (j : ℕ) (hj : j < osx5A a 1)
    (s : SlSt) (hI : osx5ScanI a μ r0 s j) :
    smOk (osx5ScanEnv c1 b) lim P d B (osx5ScanBody b) s := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h9, h10, hm, hr0⟩ := hI
  obtain ⟨hA1, hA2⟩ := hrdA j hj
  have hstd0 := hstd
  obtain ⟨hs1, hs2⟩ := hstd
  have hBw : ((B : ℕ) : ℤ) ≤ lim.word := by omega
  have h9' : s.ρ 9 ≤ 1 := by rw [h9]; split_ifs <;> omega
  have hmul : j*osx5A a 2 ≤ osx5A a 0+j*osx5A a 2 := by omega
  have hst : Sm.step (osx5ScanEnv c1 b) (Sm.set 7 (Expr.op Op.add (v 0) (Expr.op Op.mul (v 6) (v 2)))) s =
      ⟨Function.update s.ρ 7 (osx5A a 0+j*osx5A a 2), μ, r0⟩ := by
    simp [Sm.step, slEv, h0, h6, h2, hm, hr0]
  simp only [smOk, osx5ScanBody]
  refine ⟨?_, ?_, ?_⟩
  · simp [Sm.ok, slRok, slEv, h0, h6, h2]
    refine ⟨by omega, by omega⟩
  · rw [hst]
    refine osx5_ok_call (fn := fun _ => osx5EqFn) (cs := fun _ => c1) b 8 _ hF hstd0 hdep _ ?_ ?_ ?_
    · intro e he; simp at he; rcases he with rfl | rfl | rfl <;> simp [slRok]
    · simp only [osx5EqFn, List.map_cons, List.map_nil, slEv, Function.update_apply]
      simp [h3, h4]
      exact ⟨osx5Rd_mono hr hA1, osx5Rd_mono hr hrdZ⟩
    · simp [osx5EqFn]
  · rw [hst]
    have hc' : Sm.step (osx5ScanEnv c1 b) (Sm.call b [v 7, v 3, v 4] 8)
        ⟨Function.update s.ρ 7 (osx5A a 0+j*osx5A a 2), μ, r0⟩ = _ := osx5_step_call (fn := fun _ => osx5EqFn) (cs := fun _ => c1) b 8 _ _
    rw [hc']
    have hB1 : 1 ≤ B := by omega
    by_cases hs : ∀ k < osx5A a 4, μ (osx5A a 0+j*osx5A a 2+k) = μ (osx5A a 3+k)
    · have hW : (if ∀ k < osx5A a 4, μ (osx5A a 0+j*osx5A a 2+k) = μ (osx5A a 3+k) then 1 else 0 : ℕ) = 1 :=
        if_pos hs
      rcases (show s.ρ 9 = 0 ∨ s.ρ 9 = 1 by omega) with h | h <;>
      simp [smOk, Sm.ok, Sm.step, slRok, slEv, osx5EqFn, Function.update_apply, Cn.ok, Cn.b, h, hW, hB1,
        h4, h3, eq_true_intro hs] <;> (split_ifs <;> first | omega | simp_all)
    · have hW : (if ∀ k < osx5A a 4, μ (osx5A a 0+j*osx5A a 2+k) = μ (osx5A a 3+k) then 1 else 0 : ℕ) = 0 :=
        if_neg hs
      rcases (show s.ρ 9 = 0 ∨ s.ρ 9 = 1 by omega) with h | h <;>
      simp [smOk, Sm.ok, Sm.step, slRok, slEv, osx5EqFn, Function.update_apply, Cn.ok, Cn.b, h, hW, hB1,
        h4, h3, eq_false hs] <;> (split_ifs <;> first | omega | simp_all)

theorem osx5_scan_spec (c1 b : ℕ) {p : ℕ} (hF : osx5EqFn.Spec c1 P b)
    (hp : P[p]? = some (osx5ScanS b)) : osx5ScanFn.Spec (c1+150) P p := by
  intro lim d a μ r r0 hstd hyp hr
  obtain ⟨hdep, hlen, hrdA, hrdZ⟩ := hyp
  have hstd0 := hstd
  obtain ⟨hs1, hs2⟩ := hstd
  set B := lim.word.toNat with hBdef
  have hBw : ((B : ℕ) : ℤ) ≤ lim.word := by omega
  have hlenB : osx5A a 1 ≤ B := by omega
  have hit := osx5_scan_iter c1 b a μ r0
  have hmain := m3proc3_imeets (d := d) (osx5ScanEnv c1 b) hBw osx5ScanPre osx5ScanPost
    (osx5ScanBody b) 6 (v 1) (osx5A a 1) a μ r0 hp ?_ (by simp [osx5ScanBody, Sm.dest]) ?_ ?_ ?_ hlen
  rotate_left
  · simp [smOk, osx5ScanPre, Sm.ok, slRok, m3init]
  · intro j hj
    obtain ⟨-, h1, -⟩ := hit j hj
    exact ⟨trivial, h1⟩
  · intro j hj
    exact osx5_scan_body_ok c1 b hF hstd0 a μ r r0 hr B hBdef (by omega) hrdA hrdZ j hj _
      (hit j hj.le)
  · simp [smOk, osx5ScanPost, Sm.ok, slRok]
  refine hmain.mono ?_ ?_
  · have hs : ∀ j ∈ Finset.range (osx5A a 1), ((v 1).cost+smCost (osx5ScanEnv c1 b) (osx5ScanBody b)
        (smIter (osx5ScanEnv c1 b) (osx5ScanBody b) 6 (smRun (osx5ScanEnv c1 b) osx5ScanPre (m3init a μ r0)) j)+7)
        ≤ 80 + c1*(osx5A a 4+1) := by
      intro j hj
      have hI := hit j (by simp at hj; omega)
      generalize smIter (osx5ScanEnv c1 b) (osx5ScanBody b) 6 (smRun (osx5ScanEnv c1 b) osx5ScanPre (m3init a μ r0)) j = s at *
      obtain ⟨h0, h1, h2, h3, h4, h5, h6, h9, h10, hm, hr0⟩ := hI
      have hcg : ∀ s' : SlSt, Sm.cost (osx5ScanEnv c1 b) (Sm.call b [v 7, v 3, v 4] 8) s' =
          3+2+c1*(s'.ρ 4+1) := by
        intro s'
        unfold osx5ScanEnv
        rw [osx5_cost_call (fn := fun _ => osx5EqFn) (cs := fun _ => c1) b 8 [v 7, v 3, v 4] s']
        simp [osx5EqFn, slEv, Expr.cost]
      simp only [smCost, osx5ScanBody]
      rw [hcg]
      simp [Sm.cost, Expr.cost, Cn.cost, Sm.step, Function.update_apply, h4]
      nlinarith
    have hsum := Finset.sum_le_sum hs
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    unfold m3cost
    have c1' : smCost (osx5ScanEnv c1 b) osx5ScanPre (m3init a μ r0) ≤ 30 := by
      simp [smCost, Sm.cost, Expr.cost, osx5ScanPre]
    have c2 : smCost (osx5ScanEnv c1 b) osx5ScanPost (smIter (osx5ScanEnv c1 b) (osx5ScanBody b) 6 (smRun (osx5ScanEnv c1 b) osx5ScanPre (m3init a μ r0)) (osx5A a 1)) ≤ 30 := by
      simp [smCost, Sm.cost, Expr.cost, osx5ScanPost]
    simp only [osx5ScanFn, Expr.cost] at *
    nlinarith
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g9, g10, gm, gr⟩ := hit _ le_rfl
    simp only [m3fin, osx5ScanPost, smRun, Sm.step, slEv, Function.update_apply] at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · simp only [osx5ScanFn, osx5ScanIdx]; rw [h1]; simp [g10]; rfl
    · simp only [osx5ScanFn]; rw [h2]; simpa using gm
    · simp only [osx5ScanFn]; refine hr.trans ?_; simpa [gr] using h3

theorem osx5_scan_done (c1 : ℕ) : ∃ (s : ℕ → Stmt) (c : ℕ), ∀ P p b, P[p]? = some (s b) →
    osx5EqFn.Spec c1 P b → osx5ScanFn.Spec c P p :=
  ⟨osx5ScanS, c1+150, fun P p b hp hF => osx5_scan_spec c1 b hF hp⟩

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
# shells X5: the `pre` leaf (program, memory and facts)

`pre(L, cat, z, g, pre, n)`: registers `0..5` arguments, `6 t, 7 addr, 8 ptr, 9 len, 10 g*len,
11 z', 12 m, 13 scan result, 14 stored value`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

def osx5PreB6 : List Sm :=
  [.set 7 (v 1 +' (v 6 *' k 2)), .ld 8 (v 7), .ld 9 (v 7 +' k 1), .set 10 (v 3 *' v 9),
   .set 11 (v 2 +' (v 0 -' v 6)), .set 12 (v 6 +' k 1)]
def osx5PreCall (b : ℕ) : Sm := .call b [v 8, v 10, v 0 +' k 2, v 11, v 12] 13
def osx5PreB3 : List Sm :=
  [.set 14 (k 0), .cset (.lt (v 13) (v 10)) 14 (v 13 +' k 1), .stm1 (v 4 +' v 6) (v 14)]
def osx5PreBody (b : ℕ) : List Sm := osx5PreB6 ++ osx5PreCall b :: osx5PreB3
def osx5PrePost : List Sm := [.set 0 (k 0)]
def osx5PreS (b : ℕ) : Stmt :=
  smStmt [] ;; (Stmt.for 6 (v 0 +' k 1) (smStmt (osx5PreBody b)) ;; smStmt osx5PrePost)

def osx5PreEnv (c1 b : ℕ) : SmEnv := osx5Env (fun _ => osx5ScanFn) (fun _ => c1)

def osx5PreMemJ (μ : ℕ → ℤ) (L cat z g pre j : ℕ) : ℕ → ℤ := fun y =>
  if pre ≤ y ∧ y < pre+j then osx5PreVal μ L cat z g (y-pre) else μ y

theorem osx5First_le (len : ℕ) (p : ℕ → Prop) : osx5First len p ≤ len := by
  unfold osx5First
  split_ifs with h
  · exact le_of_lt (Nat.find_spec h).1 |>.trans' (le_refl _) |> fun x => x
  · exact le_rfl

theorem osx5ScanIdx_le (μ : ℕ → ℤ) (ptr len stride z m : ℕ) : osx5ScanIdx μ ptr len stride z m ≤ len :=
  osx5First_le _ _

theorem osx5First_congr (len : ℕ) (p q : ℕ → Prop) (h : ∀ i < len, p i ↔ q i) :
    osx5First len p = osx5First len q := by
  have : (fun i => i < len ∧ p i) = fun i => i < len ∧ q i := by
    funext i; apply propext; constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (h i h1).1 h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (h i h1).2 h2⟩
  unfold osx5First
  by_cases hq : ∃ i, i < len ∧ q i
  · have hp : ∃ i, i < len ∧ p i := by
      obtain ⟨i, h1, h2⟩ := hq; exact ⟨i, h1, (h i h1).2 h2⟩
    rw [dif_pos hp, dif_pos hq]
    simp only [this]
  · have hp : ¬ ∃ i, i < len ∧ p i := by
      rintro ⟨i, h1, h2⟩; exact hq ⟨i, h1, (h i h1).1 h2⟩
    rw [dif_neg hp, dif_neg hq]

theorem osx5ScanIdx_congr (μ μ' : ℕ → ℤ) (ptr len stride z m : ℕ) (hm : m ≤ stride)
    (h1 : ∀ i < len, ∀ k < m, μ' (ptr+i*stride+k) = μ (ptr+i*stride+k))
    (h2 : ∀ k < m, μ' (z+k) = μ (z+k)) :
    osx5ScanIdx μ' ptr len stride z m = osx5ScanIdx μ ptr len stride z m := by
  unfold osx5ScanIdx
  refine osx5First_congr _ _ _ fun i hi => ?_
  constructor <;> intro h k hk
  · rw [← h1 i hi k hk, ← h2 k hk]; exact h k hk
  · rw [h1 i hi k hk, h2 k hk]; exact h k hk

theorem osx5Rd_xfer {lim : Limits} {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {a m m' bd bd' : ℕ}
    (h : osx5Rd lim μ r a m bd) (hm : m' ≤ m) (hbd : bd ≤ bd') (hμ : ∀ i < m', μ' (a+i) = μ (a+i))
    (hr : r ⊆ r') : osx5Rd lim μ' r' a m' bd' := by
  intro i hi
  obtain ⟨e1, e2, e3, e4⟩ := h i (by omega)
  rw [hμ i hi]
  exact ⟨e1, hr e2, e3, le_trans e4 (by exact_mod_cast hbd)⟩

theorem osx5Rd_shift {lim : Limits} {μ : ℕ → ℤ} {r : Set ℤ} {a m m' c bd : ℕ}
    (h : osx5Rd lim μ r a m bd) (hm : c+m' ≤ m) : osx5Rd lim μ r (a+c) m' bd := by
  intro i hi
  have := h (c+i) (by omega)
  rwa [← add_assoc] at this

theorem osx5_entry_lt (ptr len stride i k : ℕ) (hi : i < len) (hk : k < stride) :
    ptr+i*stride+k < ptr+len*stride := by
  have : (i+1)*stride ≤ len*stride := Nat.mul_le_mul_right _ hi
  nlinarith

structure osx5PreH (lim : Limits) (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) : Prop where
  g1 : osx5A a 3 ≤ 1
  cat : osx5Rd lim μ r0 (osx5A a 1) (2*(osx5A a 0+1)) lim.word.toNat
  len : ∀ t ≤ osx5A a 0, osx5Len μ (osx5A a 1) t ≤ (osx5A a 5+2)^t*2^osx5A a 5
  ent : ∀ t ≤ osx5A a 0, ∀ i < osx5Len μ (osx5A a 1) t,
    osx5Rd lim μ r0 (osx5Ptr μ (osx5A a 1) t+i*(osx5A a 0+2)) (osx5A a 0+2) (2^osx5A a 5-1)
  zr : osx5Rd lim μ r0 (osx5A a 2) (osx5A a 0+1) (2^osx5A a 5-1)
  prsp : osx5A a 4+osx5A a 0+1 ≤ lim.space
  d1 : osx5Disj (osx5A a 4) (osx5A a 0+1) (osx5A a 1) (2*(osx5A a 0+1))
  d2 : ∀ t ≤ osx5A a 0, osx5Disj (osx5A a 4) (osx5A a 0+1) (osx5Ptr μ (osx5A a 1) t)
    (osx5Len μ (osx5A a 1) t*(osx5A a 0+2))
  d3 : osx5Disj (osx5A a 4) (osx5A a 0+1) (osx5A a 2) (osx5A a 0+1)

def osx5PreI (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (s : SlSt) (j : ℕ) : Prop :=
  s.ρ 0 = osx5A a 0 ∧ s.ρ 1 = osx5A a 1 ∧ s.ρ 2 = osx5A a 2 ∧ s.ρ 3 = osx5A a 3 ∧
  s.ρ 4 = osx5A a 4 ∧ s.ρ 5 = osx5A a 5 ∧ s.ρ 6 = j ∧
  s.μ = osx5PreMemJ μ (osx5A a 0) (osx5A a 1) (osx5A a 2) (osx5A a 3) (osx5A a 4) j ∧
  r0 ⊆ s.r ∧ m3cells (osx5A a 4) j ⊆ s.r

theorem osx5_pre_cells {lim : Limits} (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (H : osx5PreH lim a μ r0)
    (j : ℕ) (hj : j ≤ osx5A a 0+1) (M : ℕ → ℤ)
    (hM : M = osx5PreMemJ μ (osx5A a 0) (osx5A a 1) (osx5A a 2) (osx5A a 3) (osx5A a 4) j) :
    (∀ i < 2*(osx5A a 0+1), M (osx5A a 1+i) = μ (osx5A a 1+i)) ∧
    (∀ t ≤ osx5A a 0, ∀ i < osx5Len μ (osx5A a 1) t, ∀ k < osx5A a 0+2,
      M (osx5Ptr μ (osx5A a 1) t+i*(osx5A a 0+2)+k) = μ (osx5Ptr μ (osx5A a 1) t+i*(osx5A a 0+2)+k)) ∧
    (∀ k < osx5A a 0+1, M (osx5A a 2+k) = μ (osx5A a 2+k)) := by
  have key : ∀ y, (osx5A a 4+(osx5A a 0+1) ≤ y ∨ y < osx5A a 4) → M y = μ y := by
    intro y hy; rw [hM]; simp only [osx5PreMemJ]; rw [if_neg (by omega)]
  refine ⟨fun i hi => key _ ?_, fun t ht i hi k hk => key _ ?_, fun k hk => key _ ?_⟩
  · rcases H.d1 with h | h <;> omega
  · have := osx5_entry_lt (osx5Ptr μ (osx5A a 1) t) _ (osx5A a 0+2) i k hi hk
    rcases H.d2 t ht with h | h <;> omega
  · rcases H.d3 with h | h <;> omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the `pre` leaf (loop invariant)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

theorem osx5_pre_memstep (μ M : ℕ → ℤ) (L cat z g pre j : ℕ) (hm : M = osx5PreMemJ μ L cat z g pre j)
    (v : ℤ) (hv : v = osx5PreVal μ L cat z g j) :
    Function.update M (pre+j) v = osx5PreMemJ μ L cat z g pre (j+1) := by
  funext y
  subst hm hv
  simp only [osx5PreMemJ, Function.update_apply]
  by_cases hy : y = pre+j
  · subst hy; simp
  · rw [if_neg hy]
    by_cases h : pre ≤ y ∧ y < pre+j
    · rw [if_pos h, if_pos ⟨h.1, by omega⟩]
    · rw [if_neg h, if_neg (by omega)]

theorem osx5_pre_rstep (pre j : ℕ) (r0 R : Set ℤ) (hr : r0 ⊆ R) (hc : m3cells pre j ⊆ R) :
    m3cells pre (j+1) ⊆ insert ((pre+j : ℕ) : ℤ) R := by
  intro z hz
  simp only [m3cells, Set.mem_ofPred_eq] at hz
  by_cases h : z = ((pre+j : ℕ) : ℤ)
  · subst h; exact Set.mem_insert _ _
  · refine Set.mem_insert_of_mem _ (hc ?_)
    simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega

section

variable {lim : Limits}

theorem osx5_pre_iter (c1 b : ℕ) (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (H : osx5PreH lim a μ r0) :
    ∀ j ≤ osx5A a 0+1, osx5PreI a μ r0
      (smIter (osx5PreEnv c1 b) (osx5PreBody b) 6 (smRun (osx5PreEnv c1 b) [] (m3init a μ r0)) j) j := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨by simp [smIter, smRun, m3init, osx5A], by simp [smIter, smRun, m3init, osx5A],
      by simp [smIter, smRun, m3init, osx5A], by simp [smIter, smRun, m3init, osx5A],
      by simp [smIter, smRun, m3init, osx5A], by simp [smIter, smRun, m3init, osx5A],
      by simp [smIter, smRun, m3init], ?_, ?_, ?_⟩
    · funext z; simp [smIter, smRun, m3init, osx5PreMemJ]
    · simp [smIter, smRun, m3init]
    · intro z hz; simp only [m3cells, Set.mem_ofPred_eq] at hz; omega
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, hm, hr, hc⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter (osx5PreEnv c1 b) (osx5PreBody b) 6 (smRun (osx5PreEnv c1 b) [] (m3init a μ r0)) j = s at *
    obtain ⟨hcat, hent, hz⟩ := osx5_pre_cells a μ r0 H j (by omega) s.μ hm
    have hA1 := hcat (j*2) (by omega)
    have hA2 : s.μ (osx5A a 1+j*2+1) = μ (osx5A a 1+j*2+1) := by
      have := hcat (j*2+1) (by omega); rwa [← add_assoc] at this
    have hP : osx5Ptr μ (osx5A a 1) j = (μ (osx5A a 1+j*2)).toNat := by
      simp [osx5Ptr, Nat.mul_comm]
    have hLn : osx5Len μ (osx5A a 1) j = (μ (osx5A a 1+j*2+1)).toNat := by
      simp [osx5Len, Nat.mul_comm, add_assoc]
    have hg := H.g1
    have hlen : osx5A a 3 * osx5Len μ (osx5A a 1) j ≤ osx5Len μ (osx5A a 1) j := by
      rcases (by omega : osx5A a 3 = 0 ∨ osx5A a 3 = 1) with h | h <;> simp [h]
    have hsc : osx5ScanIdx s.μ (osx5Ptr μ (osx5A a 1) j) (osx5A a 3 * osx5Len μ (osx5A a 1) j)
        (osx5A a 0+2) (osx5A a 2+(osx5A a 0-j)) (j+1) =
        osx5ScanIdx μ (osx5Ptr μ (osx5A a 1) j) (osx5A a 3 * osx5Len μ (osx5A a 1) j)
        (osx5A a 0+2) (osx5A a 2+(osx5A a 0-j)) (j+1) :=
      osx5ScanIdx_congr _ _ _ _ _ _ _ (by omega)
        (fun i hi k hk => hent j (by omega) i (by omega) k (by omega))
        (fun k hk => by
          have := hz (osx5A a 0-j+k) (by omega); rwa [← add_assoc] at this)
    rw [hP, hLn] at hsc
    have hPV : osx5PreVal μ (osx5A a 0) (osx5A a 1) (osx5A a 2) (osx5A a 3) j =
        if osx5ScanIdx μ (μ (osx5A a 1+j*2)).toNat (osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat)
          (osx5A a 0+2) (osx5A a 2+(osx5A a 0-j)) (j+1) = osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat
        then -1 else ((osx5ScanIdx μ (μ (osx5A a 1+j*2)).toNat
          (osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat)
          (osx5A a 0+2) (osx5A a 2+(osx5A a 0-j)) (j+1) : ℕ) : ℤ) := by
      simp only [osx5PreVal, hP, hLn]
    have hxle := osx5ScanIdx_le μ (μ (osx5A a 1+j*2)).toNat (osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat)
          (osx5A a 0+2) (osx5A a 2+(osx5A a 0-j)) (j+1)
    have hxl : (osx5ScanIdx μ (μ (osx5A a 1+j*2)).toNat (osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat)
          (osx5A a 0+2) (osx5A a 2+(osx5A a 0-j)) (j+1) < osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat) ↔
        ¬ (osx5ScanIdx μ (μ (osx5A a 1+j*2)).toNat (osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat)
          (osx5A a 0+2) (osx5A a 2+(osx5A a 0-j)) (j+1) = osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat) :=
      ⟨fun h => h.ne, fun h => lt_of_le_of_ne hxle h⟩
    by_cases hx : osx5ScanIdx μ (μ (osx5A a 1+j*2)).toNat (osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat)
          (osx5A a 0+2) (osx5A a 2+(osx5A a 0-j)) (j+1) = osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat <;>
    simp [osx5PreI, smRun, osx5PreBody, osx5PreB6, osx5PreCall, osx5PreB3, Sm.step, slEv, Cn.b,
      Function.update_apply, h0, h1, h2, h3, h4, h5, h6, osx5PreEnv, osx5Env, osx5ScanFn, hA1, hA2, hsc, hx, hxl]
    all_goals refine ⟨?_, fun z hz => Set.mem_insert_of_mem _ (hr hz), ?_⟩
    all_goals first
      | (rw [hm]; exact osx5_pre_memstep _ _ _ _ _ _ _ _ rfl _ (by rw [hPV]; simp [hx]))
      | exact osx5_pre_rstep _ _ _ _ hr hc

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
# shells X5: the `sha` leaf (program and loop invariant)

`sha(n, pw, L, path, priv, dst, dummy)`: for `e ≤ L`, `dec` of the shell mask `e`. Registers
`0..6` arguments, `7 e, 8 addr, 9 addr', 10 x1, 11 x2, 12 mask, 13 result`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

def osx5ShaBody (b : ℕ) : List Sm :=
  [.set 8 (v 3 +' (v 2 -' v 7)), .set 9 (v 8), .cset (.lt (v 7) (v 2)) 9 (v 8 -' k 1),
   .ld 10 (v 9), .cset (.eq (v 7) (v 2)) 10 (v 4), .ld 11 (v 8), .set 12 (v 10 -' v 11),
   .call b [v 0, v 1, v 12, v 7, v 5, v 6] 13]
def osx5ShaB7 : List Sm :=
  [.set 8 (v 3 +' (v 2 -' v 7)), .set 9 (v 8), .cset (.lt (v 7) (v 2)) 9 (v 8 -' k 1),
   .ld 10 (v 9), .cset (.eq (v 7) (v 2)) 10 (v 4), .ld 11 (v 8), .set 12 (v 10 -' v 11)]
def osx5ShaPost : List Sm := [.set 0 (k 0)]
def osx5ShaS (b : ℕ) : Stmt :=
  smStmt [] ;; (Stmt.for 7 (v 2 +' k 1) (smStmt (osx5ShaBody b)) ;; smStmt osx5ShaPost)

def osx5ShaEnv (c1 b : ℕ) : SmEnv := osx5Env (fun _ => osx5DecFn) (fun _ => c1)

theorem osx5DecMem_other (μ : ℕ → ℤ) (n m dv dst dummy y : ℕ) (h1 : y < dst ∨ dst+n ≤ y)
    (h2 : y ≠ dummy) : osx5DecMem μ n m dv dst dummy y = μ y := by
  unfold osx5DecMem
  rw [if_neg (by rintro ⟨j, hj, h, -⟩; omega), if_neg (by rintro ⟨h, -⟩; exact h2 h)]

theorem osx5ShMem_other (μ0 : ℕ → ℤ) (n L path priv dst dummy : ℕ)
    (hd1 : ∀ j < L+1, path+j < dst ∨ dst+n ≤ path+j) (hd2 : ∀ j < L+1, path+j ≠ dummy) :
    ∀ e, ∀ i ≤ L, osx5ShMem μ0 n L path priv dst dummy e (path+i) = μ0 (path+i) := by
  intro e
  induction e with
  | zero => intro i _; rfl
  | succ e ih =>
    intro i hi
    simp only [osx5ShMem]
    rw [osx5DecMem_other _ _ _ _ _ _ _ (hd1 i (by omega)) (hd2 i (by omega))]
    exact ih i hi

def osx5ShaI (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (s : SlSt) (j : ℕ) : Prop :=
  s.ρ 0 = osx5A a 0 ∧ s.ρ 1 = osx5A a 1 ∧ s.ρ 2 = osx5A a 2 ∧ s.ρ 3 = osx5A a 3 ∧
  s.ρ 4 = osx5A a 4 ∧ s.ρ 5 = osx5A a 5 ∧ s.ρ 6 = osx5A a 6 ∧ s.ρ 7 = j ∧
  s.μ = osx5ShMem μ (osx5A a 0) (osx5A a 2) (osx5A a 3) (osx5A a 4) (osx5A a 5) (osx5A a 6) j ∧
  s.r = r0

/-- The facts on the path cells used by the body. -/
structure osx5ShaH (lim : Limits) (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) : Prop where
  rd : osx5Rd lim μ r0 (osx5A a 3) (osx5A a 2+1) (2^osx5A a 0-1)
  mono : ∀ e < osx5A a 2, μ (osx5A a 3+(osx5A a 2-e)) ≤ μ (osx5A a 3+(osx5A a 2-e-1))
  mono0 : μ (osx5A a 3) ≤ ((osx5A a 4 : ℕ) : ℤ)
  d1 : ∀ j < osx5A a 2+1, osx5A a 3+j < osx5A a 5 ∨ osx5A a 5+osx5A a 0 ≤ osx5A a 3+j
  d2 : ∀ j < osx5A a 2+1, osx5A a 3+j ≠ osx5A a 6
  pr : osx5A a 4 < 2^osx5A a 0

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx5_sha_iter (c1 b : ℕ) (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (H : osx5ShaH lim a μ r0) :
    ∀ j ≤ osx5A a 2+1, osx5ShaI a μ r0
      (smIter (osx5ShaEnv c1 b) (osx5ShaBody b) 7 (smRun (osx5ShaEnv c1 b) [] (m3init a μ r0)) j) j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, osx5ShaI, m3init, osx5ShMem, osx5A]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hm, hr⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter (osx5ShaEnv c1 b) (osx5ShaBody b) 7 (smRun (osx5ShaEnv c1 b) [] (m3init a μ r0)) j = s at *
    have hp : ∀ i ≤ osx5A a 2, s.μ (osx5A a 3+i) = μ (osx5A a 3+i) := by
      intro i hi; rw [hm]; exact osx5ShMem_other _ _ _ _ _ _ _ H.d1 H.d2 j i hi
    have hjL : j ≤ osx5A a 2 := by omega
    by_cases hjl : j < osx5A a 2
    · have e1 : osx5A a 3+(osx5A a 2-j)-1 = osx5A a 3+(osx5A a 2-j-1) := by omega
      have hne : j ≠ osx5A a 2 := by omega
      have hA := hp (osx5A a 2-j) (by omega)
      have hB := hp (osx5A a 2-j-1) (by omega)
      simp [osx5ShaI, smRun, osx5ShaBody, Sm.step, slEv, Function.update_apply, Cn.b, h0, h1, h2, h3, h4, h5, h6, h7, hr, hjl, hne, osx5ShaEnv, osx5Env, osx5DecFn, e1]
      rw [hA, hB, osx5ShMem, osx5ShMask, if_pos hjl, ← hm]
    · have hje : j = osx5A a 2 := by omega
      have hA := hp (osx5A a 2-j) (by omega)
      simp [osx5ShaI, smRun, osx5ShaBody, Sm.step, slEv, Function.update_apply, Cn.b, h0, h1, h2, h3, h4, h5, h6, h7, hr, hjl, hje, osx5ShaEnv, osx5Env, osx5DecFn]
      have hA' : s.μ (osx5A a 3) = μ (osx5A a 3) := by simpa using hp 0 (by omega)
      rw [hje] at hm
      rw [hA', osx5ShMem, osx5ShMask, if_neg (lt_irrefl _), ← hm]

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
# shells X5: the `sha` leaf (body obligations and spec)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

theorem osx5_smOk_append (E : SmEnv) (lim : Limits) (P : Program) (d B : ℕ) (l1 l2 : List Sm) (s : SlSt) :
    smOk E lim P d B (l1 ++ l2) s ↔ smOk E lim P d B l1 s ∧ smOk E lim P d B l2 (smRun E l1 s) := by
  induction l1 generalizing s with
  | nil => simp [smOk, smRun]
  | cons a l ih => simp only [List.cons_append, smOk, smRun, ih, and_assoc]

theorem osx5ShMask_lt (lim : Limits) (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (H : osx5ShaH lim a μ r0)
    (j : ℕ) (hj : j ≤ osx5A a 2) :
    osx5ShMask μ (osx5A a 2) (osx5A a 3) (osx5A a 4) j < 2^osx5A a 0 := by
  have hp0 : 0 < 2^osx5A a 0 := by positivity
  unfold osx5ShMask
  split_ifs with h
  · obtain ⟨-, -, h3, h4⟩ := H.rd (osx5A a 2-j-1) (by omega)
    have e : osx5A a 3+(osx5A a 2-j-1) = osx5A a 3+(osx5A a 2-j-1) := rfl
    omega
  · have := H.pr; omega

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx5_sha_pre7 (c1 b : ℕ) (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (H : osx5ShaH lim a μ r0)
    (B : ℕ) (hB1 : 1 ≤ B) (hsB : lim.space ≤ B) (hbd : 2^osx5A a 0 ≤ B) (j : ℕ) (hjL : j ≤ osx5A a 2) (s : SlSt)
    (h0 : s.ρ 0 = osx5A a 0) (h1 : s.ρ 1 = osx5A a 1) (h2 : s.ρ 2 = osx5A a 2)
    (h3 : s.ρ 3 = osx5A a 3) (h4 : s.ρ 4 = osx5A a 4) (h5 : s.ρ 5 = osx5A a 5)
    (h6 : s.ρ 6 = osx5A a 6) (h7 : s.ρ 7 = j) (hr : s.r = r0)
    (hp : ∀ i ≤ osx5A a 2, s.μ (osx5A a 3+i) = μ (osx5A a 3+i)) :
    smOk (osx5ShaEnv c1 b) lim P d B osx5ShaB7 s ∧
      (smRun (osx5ShaEnv c1 b) osx5ShaB7 s).ρ 0 = osx5A a 0 ∧
      (smRun (osx5ShaEnv c1 b) osx5ShaB7 s).ρ 1 = osx5A a 1 ∧
      (smRun (osx5ShaEnv c1 b) osx5ShaB7 s).ρ 5 = osx5A a 5 ∧
      (smRun (osx5ShaEnv c1 b) osx5ShaB7 s).ρ 6 = osx5A a 6 ∧
      (smRun (osx5ShaEnv c1 b) osx5ShaB7 s).ρ 7 = j ∧
      (smRun (osx5ShaEnv c1 b) osx5ShaB7 s).ρ 12 =
        osx5ShMask μ (osx5A a 2) (osx5A a 3) (osx5A a 4) j ∧
      (smRun (osx5ShaEnv c1 b) osx5ShaB7 s).μ = s.μ ∧ (smRun (osx5ShaEnv c1 b) osx5ShaB7 s).r = s.r := by
  have hR := H.rd
  have hspc : ∀ i ≤ osx5A a 2, osx5A a 3+i < lim.space ∧ ((osx5A a 3+i : ℕ) : ℤ) ∈ r0 ∧
      0 ≤ μ (osx5A a 3+i) ∧ μ (osx5A a 3+i) ≤ (B : ℤ) := fun i hi => by
    obtain ⟨e1, e2, e3, e4⟩ := hR i (by omega)
    refine ⟨e1, e2, e3, le_trans e4 ?_⟩
    exact_mod_cast (by omega : 2^osx5A a 0-1 ≤ B)
  by_cases hjl : j < osx5A a 2
  · have hne : j ≠ osx5A a 2 := by omega
    have e1 : osx5A a 3+(osx5A a 2-j)-1 = osx5A a 3+(osx5A a 2-j-1) := by omega
    have hA := hp (osx5A a 2-j) (by omega)
    have hB := hp (osx5A a 2-j-1) (by omega)
    obtain ⟨sa1, sa2, sa3, sa4⟩ := hspc (osx5A a 2-j) (by omega)
    obtain ⟨sb1, sb2, sb3, sb4⟩ := hspc (osx5A a 2-j-1) (by omega)
    have hmo := H.mono j hjl
    simp [smOk, smRun, osx5ShaB7, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, Cn.b, Cn.ok,
      h0, h1, h2, h3, h4, h5, h6, h7, hr, hjl, hne, e1, hA, hB, osx5ShMask, sa1, sa2, sa3, sb1, sb2, sb3]
    have em : ((osx5A a 3 : ℕ) : ℤ) + (((osx5A a 2-j : ℕ) : ℤ) - 1) = ((osx5A a 3+(osx5A a 2-j-1) : ℕ) : ℤ) := by
      push_cast; omega
    rw [em]
    refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ⟨hB1, by omega, by omega⟩, sb2, by exact_mod_cast sa2, hmo, ?_⟩
    linarith
  · have hje : j = osx5A a 2 := by omega
    have hA : s.μ (osx5A a 3) = μ (osx5A a 3) := by simpa using hp 0 (by omega)
    obtain ⟨sa1, sa2, sa3, sa4⟩ := hspc 0 (by omega)
    simp only [add_zero] at sa1 sa2 sa3 sa4
    have hmo := H.mono0
    have hpr := H.pr
    simp [smOk, smRun, osx5ShaB7, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, Cn.b, Cn.ok,
      h0, h1, h2, h3, h4, h5, h6, h7, hr, hjl, hje, hA, osx5ShMask]
    refine ⟨by omega, ⟨sa1, sa2, sa3⟩, hmo, ?_⟩
    omega

theorem osx5_sha_body_ok (c1 b : ℕ) (hF : osx5DecFn.Spec c1 P b) (hstd : Std lim)
    (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (H : osx5ShaH lim a μ r0) (B : ℕ) (hB : B = lim.word.toNat)
    (hdep : d < lim.depth) (hpw : osx5A a 1 = 2^osx5A a 0)
    (hsp : osx5A a 5+osx5A a 0 ≤ lim.space) (hdsp : osx5A a 6 < lim.space)
    (hdis : osx5A a 6 < osx5A a 5 ∨ osx5A a 5+osx5A a 0 ≤ osx5A a 6) (hLB : osx5A a 2 ≤ B)
    (hw : ((2^osx5A a 0*2+osx5A a 0+16 : ℕ) : ℤ) ≤ lim.word)
    (j : ℕ) (hj : j ≤ osx5A a 2) (s : SlSt) (hI : osx5ShaI a μ r0 s j) :
    smOk (osx5ShaEnv c1 b) lim P d B (osx5ShaBody b) s := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hm, hr⟩ := hI
  have hstd0 := hstd
  obtain ⟨hs1, hs2⟩ := hstd
  have hBw : ((B : ℕ) : ℤ) ≤ lim.word := by omega
  have hp : ∀ i ≤ osx5A a 2, s.μ (osx5A a 3+i) = μ (osx5A a 3+i) := by
    intro i hi; rw [hm]; exact osx5ShMem_other _ _ _ _ _ _ _ H.d1 H.d2 j i hi
  have hw' : 2^osx5A a 0*2+osx5A a 0+16 ≤ B := by omega
  have hbd : 2^osx5A a 0 ≤ B := by omega
  obtain ⟨hok7, g0, g1, g5, g6, g7, g12, gm, gr⟩ := osx5_sha_pre7 (d := d) c1 b a μ r0 H B
    (by omega) (by omega) hbd j hj s h0 h1 h2 h3 h4 h5 h6 h7 hr hp
  have hbody : osx5ShaBody b = osx5ShaB7 ++ [Sm.call b [v 0, v 1, v 12, v 7, v 5, v 6] 13] := rfl
  rw [hbody, osx5_smOk_append]
  refine ⟨hok7, ?_⟩
  generalize smRun (osx5ShaEnv c1 b) osx5ShaB7 s = s7 at *
  simp only [smOk]
  refine ⟨?_, trivial⟩
  have hmk := osx5ShMask_lt lim a μ r0 H j hj
  refine osx5_ok_call (fn := fun _ => osx5DecFn) (cs := fun _ => c1) b 13 _ hF hstd0 hdep s7 ?_ ?_ ?_
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok]
  · simp only [osx5DecFn, List.map_cons, List.map_nil, slEv, g0, g1, g5, g6, g7, g12, hpw]
    refine ⟨rfl, hmk, hsp, hdsp, hdis, by simp only [osx5A_c0, osx5A_cs]; omega, hw⟩
  · simp [osx5DecFn]

theorem osx5_sha_spec (c1 b : ℕ) {p : ℕ} (hF : osx5DecFn.Spec c1 P b)
    (hp : P[p]? = some (osx5ShaS b)) : osx5ShaFn.Spec (c1+150) P p := by
  intro lim d a μ r r0 hstd hyp hr
  obtain ⟨hdep, hpw, hpr, hrd, hsp, hdsp, hdis, hd1, hd2, hLw, hmono, hmono0, hw⟩ := hyp
  have hstd0 := hstd
  obtain ⟨hs1, hs2⟩ := hstd
  set B := lim.word.toNat with hBdef
  have hBw : ((B : ℕ) : ℤ) ≤ lim.word := by omega
  have hnB : ((osx5A a 2+1 : ℕ) : ℤ) ≤ lim.word := by
    have : osx5A a 2+1 ≤ B := by
      have : (osx5A a 2+1 : ℤ) ≤ lim.word := by
        have := (show (0:ℤ) ≤ 2^osx5A a 0*2 from by positivity); push_cast at hw; omega
      omega
    exact_mod_cast le_trans (by exact_mod_cast this) hBw
  have H : osx5ShaH lim a μ r0 := ⟨fun i hi => ⟨(hrd i hi).1, hr (hrd i hi).2.1, (hrd i hi).2.2⟩,
    hmono, hmono0, hd1, hd2, hpr⟩
  have hit := osx5_sha_iter (lim := lim) c1 b a μ r0 H
  have hw' : ((2^osx5A a 0*2+osx5A a 0+16 : ℕ) : ℤ) ≤ lim.word := by
    push_cast at hw ⊢; omega
  have hmain := m3proc3_imeets (d := d) (osx5ShaEnv c1 b) hBw [] osx5ShaPost (osx5ShaBody b) 7
    (v 2 +' k 1) (osx5A a 2+1) a μ r0 hp trivial (by simp [osx5ShaBody, Sm.dest]) ?_ ?_ ?_ hnB
  rotate_left
  · intro j hj
    obtain ⟨-, -, h2, -⟩ := hit j hj
    simp only [slRok, slEv, h2]
    refine ⟨⟨trivial, by omega, ?_⟩, trivial⟩
    have : ((osx5A a 2+1 : ℕ) : ℤ) ≤ lim.word := hnB
    omega
  · intro j hj
    exact osx5_sha_body_ok c1 b hF hstd0 a μ r0 H B hBdef (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) j (by omega) _ (hit j (by omega))
  · simp [smOk, osx5ShaPost, Sm.ok, slRok]
  refine hmain.mono ?_ ?_
  · have hs : ∀ j ∈ Finset.range (osx5A a 2+1), ((v 2 +' k 1).cost+smCost (osx5ShaEnv c1 b) (osx5ShaBody b)
        (smIter (osx5ShaEnv c1 b) (osx5ShaBody b) 7 (smRun (osx5ShaEnv c1 b) [] (m3init a μ r0)) j)+7)
        ≤ 100 + c1*(osx5A a 0+1) := by
      intro j hj
      have hI := hit j (by simp at hj; omega)
      generalize smIter (osx5ShaEnv c1 b) (osx5ShaBody b) 7 (smRun (osx5ShaEnv c1 b) [] (m3init a μ r0)) j = s at *
      obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hm, hr0⟩ := hI
      have hcg : ∀ s' : SlSt, Sm.cost (osx5ShaEnv c1 b) (Sm.call b [v 0, v 1, v 12, v 7, v 5, v 6] 13) s' =
          6+2+c1*(s'.ρ 0+1) := by
        intro s'
        unfold osx5ShaEnv
        rw [osx5_cost_call (fn := fun _ => osx5DecFn) (cs := fun _ => c1) b 13 _ s']
        simp [osx5DecFn, slEv, Expr.cost]
      simp only [smCost, osx5ShaBody]
      rw [hcg]
      by_cases c : s.ρ 7 < s.ρ 2 <;> by_cases c' : s.ρ 7 = s.ρ 2 <;>
      simp [Sm.cost, Expr.cost, Cn.cost, Sm.step, slEv, Cn.b, Function.update_apply, h0, c, c']
      all_goals omega
    have hsum := Finset.sum_le_sum hs
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    unfold m3cost
    have c2 : smCost (osx5ShaEnv c1 b) osx5ShaPost (smIter (osx5ShaEnv c1 b) (osx5ShaBody b) 7
        (smRun (osx5ShaEnv c1 b) [] (m3init a μ r0)) (osx5A a 2+1)) ≤ 30 := by
      simp [smCost, Sm.cost, Expr.cost, osx5ShaPost]
    simp only [osx5ShaFn, Expr.cost, smCost] at *
    nlinarith
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, gm, gr⟩ := hit _ le_rfl
    simp only [m3fin, osx5ShaPost, smRun, Sm.step, slEv, Function.update_apply] at h1 h2 h3
    simp only [smRun] at gm gr
    refine ⟨?_, ?_, ?_⟩
    · simp only [osx5ShaFn]; rw [h1]; simp
    · simp only [osx5ShaFn]; rw [h2, gm]
    · simp only [osx5ShaFn]; exact hr.trans (gr ▸ h3)

theorem osx5_sha_done (c1 : ℕ) : ∃ (s : ℕ → Stmt) (c : ℕ), ∀ P p b, P[p]? = some (s b) →
    osx5DecFn.Spec c1 P b → osx5ShaFn.Spec c P p :=
  ⟨osx5ShaS, c1+150, fun P p b hp hF => osx5_sha_spec c1 b hF hp⟩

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
# shells X5: the `pre` leaf (body obligations)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx5_pre_six (c1 b : ℕ) (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (H : osx5PreH lim a μ r0)
    (B : ℕ) (hB : B = lim.word.toNat) (hB1 : 1 ≤ B) (hsB : lim.space ≤ B) (j : ℕ)
    (hjL : j ≤ osx5A a 0) (s : SlSt)
    (h0 : s.ρ 0 = osx5A a 0) (h1 : s.ρ 1 = osx5A a 1) (h2 : s.ρ 2 = osx5A a 2)
    (h3 : s.ρ 3 = osx5A a 3) (h4 : s.ρ 4 = osx5A a 4) (h6 : s.ρ 6 = j) (hr : r0 ⊆ s.r)
    (hA1 : s.μ (osx5A a 1+j*2) = μ (osx5A a 1+j*2))
    (hA2 : s.μ (osx5A a 1+j*2+1) = μ (osx5A a 1+j*2+1)) :
    smOk (osx5PreEnv c1 b) lim P d B osx5PreB6 s ∧
      (smRun (osx5PreEnv c1 b) osx5PreB6 s).ρ 0 = osx5A a 0 ∧
      (smRun (osx5PreEnv c1 b) osx5PreB6 s).ρ 4 = osx5A a 4 ∧
      (smRun (osx5PreEnv c1 b) osx5PreB6 s).ρ 6 = j ∧
      (smRun (osx5PreEnv c1 b) osx5PreB6 s).ρ 8 = (μ (osx5A a 1+j*2)).toNat ∧
      (smRun (osx5PreEnv c1 b) osx5PreB6 s).ρ 10 = osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat ∧
      (smRun (osx5PreEnv c1 b) osx5PreB6 s).ρ 11 = osx5A a 2+(osx5A a 0-j) ∧
      (smRun (osx5PreEnv c1 b) osx5PreB6 s).ρ 12 = j+1 ∧
      (smRun (osx5PreEnv c1 b) osx5PreB6 s).μ = s.μ ∧ (smRun (osx5PreEnv c1 b) osx5PreB6 s).r = s.r := by
  obtain ⟨c1a, c1b, c1c, c1d⟩ := H.cat (j*2) (by omega)
  obtain ⟨c2a, c2b, c2c, c2d⟩ := H.cat (j*2+1) (by omega)
  have hlenB : (μ (osx5A a 1+j*2+1)).toNat ≤ B := by
    rw [← add_assoc] at c2d; omega
  have hg := H.g1
  have hgl : osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat ≤ B := by
    rcases (by omega : osx5A a 3 = 0 ∨ osx5A a 3 = 1) with h | h <;> simp [h] <;> omega
  obtain ⟨z1, z2, z3, z4⟩ := H.zr (osx5A a 0) (by omega)
  have hsp := H.prsp
  simp only [← add_assoc] at c1a c1b c1c c2a c2b c2c
  have m1 : ((osx5A a 1+j*2 : ℕ) : ℤ) ∈ s.r := hr c1b
  have m2 : ((osx5A a 1+j*2+1 : ℕ) : ℤ) ∈ s.r := hr c2b
  simp [smOk, smRun, osx5PreB6, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, h0, h1, h2, h3,
    h4, h6, hA1, hA2, m1, m2, c1a, c2a, c1c, c2c]
  refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, by push_cast at m1; exact m1,
    ⟨⟨hB1, by omega⟩, by push_cast at m2; exact m2⟩, hgl, ⟨⟨by omega, by omega⟩, by omega⟩, hB1,
    by omega⟩

theorem osx5_pre_body_ok (c1 b : ℕ) (hF : osx5ScanFn.Spec c1 P b) (hstd : Std lim)
    (a : List ℕ) (μ : ℕ → ℤ) (r r0 : Set ℤ) (hrr : r ⊆ r0) (H : osx5PreH lim a μ r0)
    (B : ℕ) (hB : B = lim.word.toNat) (hdep : d+2 ≤ lim.depth) (hbd : 2^osx5A a 5-1 ≤ B)
    (j : ℕ) (hj : j ≤ osx5A a 0) (s : SlSt) (hI : osx5PreI a μ r0 s j) :
    smOk (osx5PreEnv c1 b) lim P d B (osx5PreBody b) s := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, hm, hr, hc⟩ := hI
  have hstd0 := hstd
  obtain ⟨hs1, hs2⟩ := hstd
  have hB1 : 1 ≤ B := by omega
  have hsB : lim.space ≤ B := by omega
  obtain ⟨hcat, hent, hz⟩ := osx5_pre_cells a μ r0 H j (by omega) s.μ hm
  have hA1 := hcat (j*2) (by omega)
  have hA2 : s.μ (osx5A a 1+j*2+1) = μ (osx5A a 1+j*2+1) := by
    have := hcat (j*2+1) (by omega); rwa [← add_assoc] at this
  have hP : osx5Ptr μ (osx5A a 1) j = (μ (osx5A a 1+j*2)).toNat := by
    simp [osx5Ptr, Nat.mul_comm]
  have hLn : osx5Len μ (osx5A a 1) j = (μ (osx5A a 1+j*2+1)).toNat := by
    simp [osx5Len, Nat.mul_comm, add_assoc]
  obtain ⟨ok6, g0, g4, g6, g8, g10, g11, g12, gm, gr⟩ := osx5_pre_six (d := d) c1 b a μ r0 H B hB
    hB1 hsB j hj s h0 h1 h2 h3 h4 h6 hr hA1 hA2
  have hLsp : osx5A a 0+2 ≤ B := by
    obtain ⟨q1, -⟩ := H.cat (2*osx5A a 0+1) (by omega)
    have := H.prsp; have := H.d1
    rcases H.d1 with h | h <;> omega
  have hgl : osx5A a 3 ≤ 1 := H.g1
  have hlen : osx5A a 3*osx5Len μ (osx5A a 1) j ≤ osx5Len μ (osx5A a 1) j := by
    rcases (by omega : osx5A a 3 = 0 ∨ osx5A a 3 = 1) with h | h <;> simp [h]
  have hbody : osx5PreBody b = osx5PreB6 ++ osx5PreCall b :: osx5PreB3 := rfl
  rw [hbody, osx5_smOk_append]
  refine ⟨ok6, ?_⟩
  generalize smRun (osx5PreEnv c1 b) osx5PreB6 s = s6 at *
  have hc' : Sm.step (osx5PreEnv c1 b) (Sm.call b [v 8, v 10, v 0 +' k 2, v 11, v 12] 13) s6 = _ :=
    osx5_step_call (fn := fun _ => osx5ScanFn) (cs := fun _ => c1) b 13 _ s6
  simp only [smOk, osx5PreCall]
  refine ⟨?_, ?_⟩
  · refine osx5_ok_call (fn := fun _ => osx5ScanFn) (cs := fun _ => c1) b 13 _ hF hstd0
      (by omega) s6 ?_ ?_ ?_
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [slRok, slEv, g0] <;> omega
    · simp only [osx5ScanFn, List.map_cons, List.map_nil, slEv, g0, g8, g10, g11, g12, gm, gr, osx5A_c0, osx5A_cs]
      rw [← hP, ← hLn]
      refine ⟨by omega, ?_, ?_, ?_⟩
      · have hlenB : osx5Len μ (osx5A a 1) j ≤ B := by
          rw [hLn]
          obtain ⟨-, -, -, e4⟩ := H.cat (j*2+1) (by omega)
          rw [← add_assoc] at e4; omega
        have : ((B : ℕ) : ℤ) ≤ lim.word := by omega
        exact_mod_cast le_trans (by exact_mod_cast le_trans hlen hlenB) this
      · intro i hi
        have hi' : i < osx5Len μ (osx5A a 1) j := by omega
        have hE := H.ent j hj i hi'
        refine ⟨osx5Rd_xfer hE (by omega) (by omega) (fun k hk => hent j hj i hi' k (by omega)) hr, ?_⟩
        have := (hE 0 (by omega)).1
        omega
      · have hZ := osx5Rd_shift H.zr (c := osx5A a 0-j) (m' := j+1) (by omega)
        exact osx5Rd_xfer hZ le_rfl (by omega) (fun k hk => by
          have := hz (osx5A a 0-j+k) (by omega); rwa [← add_assoc] at this) hr
    · simp [osx5ScanFn]
  · rw [hc']
    have hlenB : osx5Len μ (osx5A a 1) j ≤ B := by
      rw [hLn]
      obtain ⟨-, -, -, e4⟩ := H.cat (j*2+1) (by omega)
      rw [← add_assoc] at e4; omega
    have hpre : osx5A a 4+j < lim.space := by have := H.prsp; omega
    simp only [osx5ScanFn, List.map_cons, List.map_nil, slEv, g0, g8, g10, g11, g12, gm, gr,
      osx5A_c0, osx5A_cs, hP, hLn]
    have hX := osx5ScanIdx_le s.μ (μ (osx5A a 1+j*2)).toNat
      (osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat) (osx5A a 0+2) (osx5A a 2+(osx5A a 0-j)) (j+1)
    generalize osx5ScanIdx s.μ (μ (osx5A a 1+j*2)).toNat
      (osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat) (osx5A a 0+2) (osx5A a 2+(osx5A a 0-j)) (j+1) = X at *
    rw [hLn] at hlen
    by_cases hx : X < osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat <;>
    simp [smOk, osx5PreB3, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, Cn.ok, Cn.b, g4, g6,
      g10, hx]
    all_goals rw [hLn] at hlenB
    all_goals ((repeat' apply And.intro) <;> omega)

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
# shells X5: the `pre` leaf (cost of one iteration)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

theorem osx5_smCost_append (E : SmEnv) (l1 l2 : List Sm) (s : SlSt) :
    smCost E (l1 ++ l2) s = smCost E l1 s + smCost E l2 (smRun E l1 s) := by
  induction l1 generalizing s with
  | nil => simp [smCost, smRun]
  | cons a l ih => simp only [List.cons_append, smCost, smRun, ih, add_assoc]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx5_pre_iter_cost (c1 b : ℕ) (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (H : osx5PreH lim a μ r0)
    {P : Program} {d : ℕ} (hstd : Std lim)
    (B : ℕ) (hB : B = lim.word.toNat)
    (j : ℕ) (hj : j ≤ osx5A a 0) (s : SlSt) (hI : osx5PreI a μ r0 s j) :
    smCost (osx5PreEnv c1 b) (osx5PreBody b) s ≤
      120 + c1*(((osx5A a 5+2)^osx5A a 0*2^osx5A a 5+1)*(osx5A a 0+4)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, hm, hr, hc⟩ := hI
  obtain ⟨hs1, hs2⟩ := hstd
  have hB1 : 1 ≤ B := by omega
  have hsB : lim.space ≤ B := by omega
  obtain ⟨hcat, hent, hz⟩ := osx5_pre_cells a μ r0 H j (by omega) s.μ hm
  have hA1 := hcat (j*2) (by omega)
  have hA2 : s.μ (osx5A a 1+j*2+1) = μ (osx5A a 1+j*2+1) := by
    have := hcat (j*2+1) (by omega); rwa [← add_assoc] at this
  have hLn : osx5Len μ (osx5A a 1) j = (μ (osx5A a 1+j*2+1)).toNat := by
    simp [osx5Len, Nat.mul_comm, add_assoc]
  obtain ⟨-, g0, g4, g6, g8, g10, g11, g12, gm, gr⟩ := osx5_pre_six (d := d) (P := P) c1 b a μ r0 H B hB
    hB1 hsB j hj s h0 h1 h2 h3 h4 h6 hr hA1 hA2
  have hg := H.g1
  have hlen : osx5A a 3*osx5Len μ (osx5A a 1) j ≤ osx5Len μ (osx5A a 1) j := by
    rcases (by omega : osx5A a 3 = 0 ∨ osx5A a 3 = 1) with h | h <;> simp [h]
  have hlW : osx5Len μ (osx5A a 1) j ≤ (osx5A a 5+2)^osx5A a 0*2^osx5A a 5 :=
    le_trans (H.len j hj) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hj))
  have hbody : osx5PreBody b = osx5PreB6 ++ osx5PreCall b :: osx5PreB3 := rfl
  rw [hbody, osx5_smCost_append]
  have hcg : ∀ s' : SlSt, Sm.cost (osx5PreEnv c1 b) (osx5PreCall b) s' =
      7+2+c1*((s'.ρ 10+1)*(s'.ρ 12+2)) := by
    intro s'
    unfold osx5PreEnv osx5PreCall
    rw [osx5_cost_call (fn := fun _ => osx5ScanFn) (cs := fun _ => c1) b 13 _ s']
    simp [osx5ScanFn, slEv, Expr.cost]
  generalize smRun (osx5PreEnv c1 b) osx5PreB6 s = s6 at *
  simp only [smCost]
  rw [hcg, g10, g12, ← hLn]
  have h6' : smCost (osx5PreEnv c1 b) osx5PreB6 s ≤ 60 := by
    simp [smCost, Sm.cost, Expr.cost, osx5PreB6]
  have h3' : ∀ s'' : SlSt, smCost (osx5PreEnv c1 b) osx5PreB3 s'' ≤ 40 := by
    intro s''; simp [smCost, Sm.cost, Expr.cost, Cn.cost, osx5PreB3]
  have := h3' (Sm.step (osx5PreEnv c1 b) (osx5PreCall b) s6)
  have hT : (osx5A a 3*osx5Len μ (osx5A a 1) j+1)*(j+1+2) ≤
      (((osx5A a 5+2)^osx5A a 0*2^osx5A a 5+1)*(osx5A a 0+4)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have := Nat.mul_le_mul_left c1 hT
  linarith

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
# shells X5: the `pre` leaf (spec)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx5_pre_spec (c1 b : ℕ) {p : ℕ} (hF : osx5ScanFn.Spec c1 P b)
    (hp : P[p]? = some (osx5PreS b)) : osx5PreFn.Spec (c1+200) P p := by
  intro lim d a μ r r0 hstd hyp hr
  obtain ⟨hdep, hg, ⟨hcat, hcl⟩, hzr, hsp, hdis, hw⟩ := hyp
  have hstd0 := hstd
  obtain ⟨hs1, hs2⟩ := hstd
  set B := lim.word.toNat with hBdef
  have hBw : ((B : ℕ) : ℤ) ≤ lim.word := by omega
  have hd0 := hdis 0 (by omega)
  have H : osx5PreH lim a μ r0 :=
    ⟨hg, osx5Rd_mono hr hcat, fun t ht => (hcl t ht).1,
      fun t ht i hi => osx5Rd_mono hr ((hcl t ht).2 i hi), osx5Rd_mono hr hzr, hsp, hd0.1,
      fun t ht => (hdis t ht).2.1, hd0.2.2⟩
  have hwB : 2^osx5A a 5*2+osx5A a 5+osx5A a 0+16 ≤ B := by
    have hBz : ((B : ℕ) : ℤ) = lim.word := by rw [hBdef]; exact Int.toNat_of_nonneg (by omega)
    have : ((2^osx5A a 5*2+osx5A a 5+osx5A a 0+16 : ℕ) : ℤ) ≤ (B : ℤ) := by rw [hBz]; exact hw
    exact_mod_cast this
  have hbd : 2^osx5A a 5-1 ≤ B := by omega
  have hnB : ((osx5A a 0+1 : ℕ) : ℤ) ≤ lim.word := by
    have : osx5A a 0+1 ≤ B := by omega
    exact le_trans (by exact_mod_cast this) hBw
  have hit := osx5_pre_iter (lim := lim) c1 b a μ r0 H
  have hmain := m3proc3_imeets (d := d) (osx5PreEnv c1 b) hBw [] osx5PrePost (osx5PreBody b) 6
    (v 0 +' k 1) (osx5A a 0+1) a μ r0 hp trivial (by simp [osx5PreBody, osx5PreB6, osx5PreCall, osx5PreB3, Sm.dest]) ?_ ?_ ?_ hnB
  rotate_left
  · intro j hj
    obtain ⟨h0, -⟩ := hit j hj
    simp only [slRok, slEv, h0]
    refine ⟨⟨trivial, by omega, ?_⟩, trivial⟩
    omega
  · intro j hj
    exact osx5_pre_body_ok c1 b hF hstd0 a μ r r0 hr H B hBdef hdep hbd j (by omega) _
      (hit j (by omega))
  · simp [smOk, osx5PrePost, Sm.ok, slRok]
  refine hmain.mono ?_ ?_
  · have hs : ∀ j ∈ Finset.range (osx5A a 0+1), ((v 0 +' k 1).cost+smCost (osx5PreEnv c1 b) (osx5PreBody b)
        (smIter (osx5PreEnv c1 b) (osx5PreBody b) 6 (smRun (osx5PreEnv c1 b) [] (m3init a μ r0)) j)+7)
        ≤ 130 + c1*(((osx5A a 5+2)^osx5A a 0*2^osx5A a 5+1)*(osx5A a 0+4)) := by
      intro j hj
      have hj' : j ≤ osx5A a 0 := by simp at hj; omega
      have := osx5_pre_iter_cost (d := d) (P := P) c1 b a μ r0 H hstd0 B hBdef j hj' _ (hit j (by omega))
      simp only [Expr.cost]
      omega
    have hsum := Finset.sum_le_sum hs
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    unfold m3cost
    have c2 : smCost (osx5PreEnv c1 b) osx5PrePost (smIter (osx5PreEnv c1 b) (osx5PreBody b) 6
        (smRun (osx5PreEnv c1 b) [] (m3init a μ r0)) (osx5A a 0+1)) ≤ 30 := by
      simp [smCost, Sm.cost, Expr.cost, osx5PrePost]
    simp only [osx5PreFn, Expr.cost, smCost] at *
    have hX : 4 ≤ ((osx5A a 5+2)^osx5A a 0*2^osx5A a 5+1)*(osx5A a 0+4) := by
      nlinarith [Nat.zero_le ((osx5A a 5+2)^osx5A a 0*2^osx5A a 5)]
    generalize ((osx5A a 5+2)^osx5A a 0*2^osx5A a 5+1)*(osx5A a 0+4) = X at *
    nlinarith
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, gm, gr, gc⟩ := hit _ le_rfl
    simp only [m3fin, osx5PrePost, smRun, Sm.step, slEv, Function.update_apply] at h1 h2 h3
    simp only [smRun] at gm gr gc
    refine ⟨?_, ?_, ?_⟩
    · simp only [osx5PreFn]; rw [h1]; simp
    · simp only [osx5PreFn]; rw [h2, gm]; rfl
    · simp only [osx5PreFn]
      intro z hz
      rcases hz with hz | hz
      · exact h3 (gr (hr hz))
      · exact h3 (gc hz)

theorem osx5_pre_done (c1 : ℕ) : ∃ (s : ℕ → Stmt) (c : ℕ), ∀ P p b, P[p]? = some (s b) →
    osx5ScanFn.Spec c1 P b → osx5PreFn.Spec c P p :=
  ⟨osx5PreS, c1+200, fun P p b hp hF => osx5_pre_spec c1 b hF hp⟩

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
# shells X5: the `unit` leaf (program, environment, memory frame)

`unit(n, ws, cat, L, nmax, sh, pre)`; registers `0..6` arguments, `7 priv, 8 pw, 9 ptr, 10 len,
11 idx, 12 g, 13 path, 14 priv', 15 call result`. A straight-line block, run with a zero-length
loop.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

def osx5UPre (b1 b2 b3 b4 : ℕ) : List Sm :=
  [.ld 7 (v 1), .ld 8 (v 1 +' k 2), .ld 9 (v 2 +' (v 3 *' k 2)),
   .ld 10 (v 2 +' (v 3 *' k 2) +' k 1),
   .call b1 [v 9, v 10, v 3 +' k 2, v 0, v 8, v 7] 11,
   .set 12 (k 0), .cset (.lt (v 11) (v 10)) 12 (k 1),
   .set 13 (v 1 +' k 3), .cset (.lt (v 11) (v 10)) 13 (v 9 +' (v 11 *' (v 3 +' k 2))),
   .set 14 (v 12 *' v 7),
   .call b2 [v 1 +' k 3, v 3 +' k 2, k 1] 15, .call b2 [v 5, v 4, k 0] 15,
   .call b3 [v 0, v 8, v 3, v 13, v 14, v 5, v 1 +' v 3 +' k 5] 15,
   .call b4 [v 3, v 2, v 13, v 12, v 6, v 0] 15]
def osx5UPost : List Sm := [.set 0 (k 0)]
def osx5UnitS (b1 b2 b3 b4 : ℕ) : Stmt :=
  smStmt (osx5UPre b1 b2 b3 b4) ;; (Stmt.for 16 (k 0) (smStmt []) ;; smStmt osx5UPost)

def osx5UFn (b1 b2 b3 b4 : ℕ) (p : ℕ) : OS5Fn :=
  if p = b1 then osx5FindFn else if p = b2 then osx5FillFn else if p = b3 then osx5ShaFn
  else osx5PreFn
def osx5UCs (c1 c2 c3 c4 b1 b2 b3 b4 : ℕ) (p : ℕ) : ℕ :=
  if p = b1 then c1 else if p = b2 then c2 else if p = b3 then c3 else c4
def osx5UEnv (c1 c2 c3 c4 b1 b2 b3 b4 : ℕ) : SmEnv :=
  osx5Env (osx5UFn b1 b2 b3 b4) (osx5UCs c1 c2 c3 c4 b1 b2 b3 b4)

section
variable (b1 b2 b3 b4 : ℕ) (hd : b1 ≠ b2 ∧ b1 ≠ b3 ∧ b1 ≠ b4 ∧ b2 ≠ b3 ∧ b2 ≠ b4 ∧ b3 ≠ b4)
include hd

theorem osx5UFn_1 : osx5UFn b1 b2 b3 b4 b1 = osx5FindFn := by simp [osx5UFn]
theorem osx5UFn_2 : osx5UFn b1 b2 b3 b4 b2 = osx5FillFn := by
  obtain ⟨h12, -⟩ := hd; simp [osx5UFn, Ne.symm h12]
theorem osx5UFn_3 : osx5UFn b1 b2 b3 b4 b3 = osx5ShaFn := by
  obtain ⟨h12, h13, h14, h23, -⟩ := hd; simp [osx5UFn, Ne.symm h13, Ne.symm h23]
theorem osx5UFn_4 : osx5UFn b1 b2 b3 b4 b4 = osx5PreFn := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hd
  simp [osx5UFn, Ne.symm h14, Ne.symm h24, Ne.symm h34]
theorem osx5UCs_1 (c1 c2 c3 c4 : ℕ) : osx5UCs c1 c2 c3 c4 b1 b2 b3 b4 b1 = c1 := by simp [osx5UCs]
theorem osx5UCs_2 (c1 c2 c3 c4 : ℕ) : osx5UCs c1 c2 c3 c4 b1 b2 b3 b4 b2 = c2 := by
  obtain ⟨h12, -⟩ := hd; simp [osx5UCs, Ne.symm h12]
theorem osx5UCs_3 (c1 c2 c3 c4 : ℕ) : osx5UCs c1 c2 c3 c4 b1 b2 b3 b4 b3 = c3 := by
  obtain ⟨h12, h13, h14, h23, -⟩ := hd; simp [osx5UCs, Ne.symm h13, Ne.symm h23]
theorem osx5UCs_4 (c1 c2 c3 c4 : ℕ) : osx5UCs c1 c2 c3 c4 b1 b2 b3 b4 b4 = c4 := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hd
  simp [osx5UCs, Ne.symm h14, Ne.symm h24, Ne.symm h34]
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
# shells X5: the `unit` leaf (calls)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

section

variable {lim : Limits} {P : Program} {d B : ℕ} {c1 c2 c3 c4 b1 b2 b3 b4 : ℕ}

theorem osx5U_step (F : OS5Fn) (b x : ℕ) (es : List Expr) (s : SlSt)
    (hfn : osx5UFn b1 b2 b3 b4 b = F) :
    Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) (.call b es x) s =
      ⟨Function.update s.ρ x (F.O (es.map (slEv s.ρ)) s.μ), F.M (es.map (slEv s.ρ)) s.μ,
        F.R (es.map (slEv s.ρ)) s.r⟩ := by
  have := osx5_step_call (fn := osx5UFn b1 b2 b3 b4) (cs := osx5UCs c1 c2 c3 c4 b1 b2 b3 b4) b x es s
  rw [hfn] at this
  exact this

theorem osx5U_cost (F : OS5Fn) (c b x : ℕ) (es : List Expr) (s : SlSt)
    (hfn : osx5UFn b1 b2 b3 b4 b = F) (hcs : osx5UCs c1 c2 c3 c4 b1 b2 b3 b4 b = c) :
    Sm.cost (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) (.call b es x) s =
      (es.map Expr.cost).sum+2+c * F.T (es.map (slEv s.ρ)) := by
  have := osx5_cost_call (fn := osx5UFn b1 b2 b3 b4) (cs := osx5UCs c1 c2 c3 c4 b1 b2 b3 b4) b x es s
  rw [hfn, hcs] at this
  exact this

theorem osx5U_ok (F : OS5Fn) (c b x : ℕ) (es : List Expr) (s : SlSt)
    (hfn : osx5UFn b1 b2 b3 b4 b = F) (hcs : osx5UCs c1 c2 c3 c4 b1 b2 b3 b4 b = c)
    (hF : F.Spec c P b) (hstd : Std lim) (hdep : d < lim.depth)
    (hes : ∀ e ∈ es, slRok s.ρ B e) (hy : F.hyp lim (d+1) (es.map (slEv s.ρ)) s.μ s.r)
    (hRs : s.r ⊆ F.R (es.map (slEv s.ρ)) s.r) :
    Sm.ok (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) lim P d B (.call b es x) s := by
  have := osx5_ok_call (lim := lim) (P := P) (d := d) (B := B) (fn := osx5UFn b1 b2 b3 b4)
    (cs := osx5UCs c1 c2 c3 c4 b1 b2 b3 b4) b x es (by rw [hfn, hcs]; exact hF) hstd hdep s hes
    (by rw [hfn]; exact hy) (by rw [hfn]; exact hRs)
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

/-!
# shells X5: the `unit` leaf (the three memories and their frame)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

def osx5UM1 (μ : ℕ → ℤ) (ws L : ℕ) : ℕ → ℤ := osx5FillFn.M [ws+3, L+2, 1] μ
def osx5UM2 (μ : ℕ → ℤ) (ws L sh nmax : ℕ) : ℕ → ℤ := osx5FillFn.M [sh, nmax, 0] (osx5UM1 μ ws L)
def osx5UM3 (μ : ℕ → ℤ) (n pw ws L path pv sh nmax : ℕ) : ℕ → ℤ :=
  osx5ShaFn.M [n, pw, L, path, pv, sh, ws+L+5] (osx5UM2 μ ws L sh nmax)

theorem osx5UM1_apply (μ : ℕ → ℤ) (ws L y : ℕ) :
    osx5UM1 μ ws L y = if ws+3 ≤ y ∧ y < ws+3+(L+2) then 0 else μ y := by
  simp [osx5UM1, osx5FillFn, osx5A]

theorem osx5UM2_apply (μ : ℕ → ℤ) (ws L sh nmax y : ℕ) :
    osx5UM2 μ ws L sh nmax y = if sh ≤ y ∧ y < sh+nmax then -1 else osx5UM1 μ ws L y := by
  simp [osx5UM2, osx5FillFn, osx5A]

theorem osx5UM3_eq (μ : ℕ → ℤ) (n pw ws L path pv sh nmax : ℕ) :
    osx5UM3 μ n pw ws L path pv sh nmax =
      osx5ShMem (osx5UM2 μ ws L sh nmax) n L path pv sh (ws+L+5) (L+1) := by
  simp [osx5UM3, osx5ShaFn, osx5A]

theorem osx5ShMem_out (μ0 : ℕ → ℤ) (n L path priv dst dummy : ℕ) (y : ℕ)
    (h1 : y < dst ∨ dst+n ≤ y) (h2 : y ≠ dummy) :
    ∀ e, osx5ShMem μ0 n L path priv dst dummy e y = μ0 y := by
  intro e
  induction e with
  | zero => rfl
  | succ e ih =>
    simp only [osx5ShMem]
    rw [osx5DecMem_other _ _ _ _ _ _ _ h1 h2]
    exact ih

section

variable (μ : ℕ → ℤ) (n pw ws L path pv sh nmax : ℕ) (hnn : n ≤ nmax)
  (hd12 : osx5Disj ws (L+6) sh nmax)

include hnn hd12

theorem osx5UM_frame (y : ℕ) (hy1 : y < ws ∨ ws+L+6 ≤ y) (hy2 : y < sh ∨ sh+nmax ≤ y) :
    osx5UM2 μ ws L sh nmax y = μ y ∧ osx5UM3 μ n pw ws L path pv sh nmax y = μ y := by
  have e2 : osx5UM2 μ ws L sh nmax y = μ y := by
    rw [osx5UM2_apply, osx5UM1_apply, if_neg (by omega), if_neg (by omega)]
  refine ⟨e2, ?_⟩
  rw [osx5UM3_eq, osx5ShMem_out _ _ _ _ _ _ _ _ (by omega) (by omega), e2]


theorem osx5UM_new (j : ℕ) (hj : j < L+2) :
    osx5UM2 μ ws L sh nmax (ws+3+j) = 0 := by
  have hd := hd12; unfold osx5Disj at hd
  rw [osx5UM2_apply, osx5UM1_apply, if_neg (by omega), if_pos (by omega)]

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
# shells X5: the `unit` leaf (data of one unit)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

theorem osx5First_spec (len : ℕ) (p : ℕ → Prop) (h : osx5First len p < len) : p (osx5First len p) := by
  unfold osx5First at h ⊢
  by_cases hx : ∃ i, i < len ∧ p i
  · rw [dif_pos hx]; exact (Nat.find_spec hx).2
  · rw [dif_neg hx] at h; omega

theorem osx5Sub_le (n a b : ℕ) (ha : a < 2^n) (hb : b < 2^n) (h : osx5Sub n a b) : a ≤ b := by
  induction n generalizing a b with
  | zero => simp at ha hb; omega
  | succ n ih =>
    have h0 := h 0 (by omega)
    have hh : osx5Sub n (a/2) (b/2) := by
      intro i hi
      have := h (i+1) (by omega)
      simpa [Nat.div_div_eq_div_mul, pow_succ, mul_comm] using this
    have := ih (a/2) (b/2) (by rw [pow_succ] at ha; omega) (by rw [pow_succ] at hb; omega) hh
    simp at h0
    omega

def osx5UIdx (a : List ℕ) (μ : ℕ → ℤ) : ℕ :=
  osx5FindIdx μ (osx5Ptr μ (osx5A a 2) (osx5A a 3)) (osx5Len μ (osx5A a 2) (osx5A a 3))
    (osx5A a 3+2) (osx5A a 0) (μ (osx5A a 1)).toNat
def osx5UPath (a : List ℕ) (μ : ℕ → ℤ) : ℕ :=
  if osx5UIdx a μ < osx5Len μ (osx5A a 2) (osx5A a 3) then
    osx5Ptr μ (osx5A a 2) (osx5A a 3)+osx5UIdx a μ*(osx5A a 3+2) else osx5A a 1+3
def osx5UPv (a : List ℕ) (μ : ℕ → ℤ) : ℕ :=
  if osx5UIdx a μ < osx5Len μ (osx5A a 2) (osx5A a 3) then (μ (osx5A a 1)).toNat else 0
def osx5UG (a : List ℕ) (μ : ℕ → ℤ) : ℕ :=
  if osx5UIdx a μ < osx5Len μ (osx5A a 2) (osx5A a 3) then 1 else 0

theorem osx5UnitMem_eq (a : List ℕ) (μ : ℕ → ℤ) :
    osx5UnitFn.M a μ = osx5PreFn.M [osx5A a 3, osx5A a 2, osx5UPath a μ, osx5UG a μ, osx5A a 6,
      osx5A a 0] (osx5UM3 μ (osx5A a 0) (μ (osx5A a 1+2)).toNat (osx5A a 1) (osx5A a 3)
        (osx5UPath a μ) (osx5UPv a μ) (osx5A a 5) (osx5A a 4)) := by
  simp only [osx5UnitFn, osx5UnitMem, osx5UM3, osx5UM2, osx5UM1, osx5UPath, osx5UPv, osx5UG, osx5UIdx]
  by_cases h : osx5FindIdx μ (osx5Ptr μ (osx5A a 2) (osx5A a 3)) (osx5Len μ (osx5A a 2) (osx5A a 3))
    (osx5A a 3+2) (osx5A a 0) (μ (osx5A a 1)).toNat < osx5Len μ (osx5A a 2) (osx5A a 3) <;>
  simp [h, osx5A]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the `unit` leaf (hypotheses bundle and path cells)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

/-- The unit's guard, as used by the proofs. -/
structure osx5UH (lim : Limits) (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) : Prop where
  nn : osx5A a 0 ≤ osx5A a 4
  ws3 : osx5Rd lim μ r0 (osx5A a 1) 3 (2^osx5A a 0)
  pw : μ (osx5A a 1+2) = ((2^osx5A a 0 : ℕ) : ℤ)
  pv : μ (osx5A a 1) < 2^osx5A a 0
  sp1 : osx5A a 1+osx5A a 3+6 ≤ lim.space
  sp2 : osx5A a 5+osx5A a 4 ≤ lim.space
  sp3 : osx5A a 6+osx5A a 3+1 ≤ lim.space
  cat : osx5CatOk lim μ r0 (osx5A a 3) (osx5A a 2) (osx5A a 0)
  mono : osx5CatMono μ (osx5A a 2) (osx5A a 3)
  d12 : osx5Disj (osx5A a 1) (osx5A a 3+6) (osx5A a 5) (osx5A a 4)
  d13 : osx5Disj (osx5A a 1) (osx5A a 3+6) (osx5A a 6) (osx5A a 3+1)
  d23 : osx5Disj (osx5A a 5) (osx5A a 4) (osx5A a 6) (osx5A a 3+1)
  dt : ∀ t ≤ osx5A a 3, osx5Disj (osx5A a 1) (osx5A a 3+6) (osx5A a 2) (2*(osx5A a 3+1)) ∧
      osx5Disj (osx5A a 5) (osx5A a 4) (osx5A a 2) (2*(osx5A a 3+1)) ∧
      osx5Disj (osx5A a 6) (osx5A a 3+1) (osx5A a 2) (2*(osx5A a 3+1)) ∧
      osx5Disj (osx5A a 1) (osx5A a 3+6) (osx5Ptr μ (osx5A a 2) t)
        (osx5Len μ (osx5A a 2) t*(osx5A a 3+2)) ∧
      osx5Disj (osx5A a 5) (osx5A a 4) (osx5Ptr μ (osx5A a 2) t)
        (osx5Len μ (osx5A a 2) t*(osx5A a 3+2)) ∧
      osx5Disj (osx5A a 6) (osx5A a 3+1) (osx5Ptr μ (osx5A a 2) t)
        (osx5Len μ (osx5A a 2) t*(osx5A a 3+2))

/-- Outside the two scratch areas. -/
def osx5UOut (a : List ℕ) (y : ℕ) : Prop :=
  (y < osx5A a 1 ∨ osx5A a 1+osx5A a 3+6 ≤ y) ∧ (y < osx5A a 5 ∨ osx5A a 5+osx5A a 4 ≤ y)

section

variable {lim : Limits} {a : List ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}

theorem osx5U_out_cat (H : osx5UH lim a μ r0) (i : ℕ) (hi : i < 2*(osx5A a 3+1)) :
    osx5UOut a (osx5A a 2+i) := by
  obtain ⟨e1, e2, -⟩ := H.dt 0 (by omega)
  unfold osx5Disj at e1 e2
  unfold osx5UOut; constructor <;> omega

theorem osx5U_out_ent (H : osx5UH lim a μ r0) (t : ℕ) (ht : t ≤ osx5A a 3) (i : ℕ)
    (hi : i < osx5Len μ (osx5A a 2) t) (k : ℕ) (hk : k < osx5A a 3+2) :
    osx5UOut a (osx5Ptr μ (osx5A a 2) t+i*(osx5A a 3+2)+k) := by
  obtain ⟨-, -, -, e1, e2, -⟩ := H.dt t ht
  have := osx5_entry_lt (osx5Ptr μ (osx5A a 2) t) _ (osx5A a 3+2) i k hi hk
  unfold osx5Disj at e1 e2
  unfold osx5UOut; constructor <;> omega

theorem osx5U_cat_same (H : osx5UH lim a μ r0) (i : ℕ) (hi : i < 2*(osx5A a 3+1)) :
    osx5UM2 μ (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4) (osx5A a 2+i) = μ (osx5A a 2+i) ∧
    ∀ pw path pv, osx5UM3 μ (osx5A a 0) pw (osx5A a 1) (osx5A a 3) path pv (osx5A a 5) (osx5A a 4)
      (osx5A a 2+i) = μ (osx5A a 2+i) := by
  obtain ⟨o1, o2⟩ := osx5U_out_cat H i hi
  exact ⟨(osx5UM_frame μ (osx5A a 0) 0 (osx5A a 1) (osx5A a 3) 0 0 (osx5A a 5) (osx5A a 4) H.nn H.d12 _ o1 o2).1,
    fun pw path pv => (osx5UM_frame μ (osx5A a 0) pw (osx5A a 1) (osx5A a 3) path pv (osx5A a 5) (osx5A a 4) H.nn H.d12 _ o1 o2).2⟩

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
# shells X5: the `unit` leaf (the path and its private mask)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

def osx5UR2 (r : Set ℤ) (ws L sh nmax : ℕ) : Set ℤ :=
  (r ∪ m3cells (ws+3) (L+2)) ∪ m3cells sh nmax

section

variable {lim : Limits} {a : List ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}

theorem osx5U_path_disj (H : osx5UH lim a μ r0) (j : ℕ) (hj : j < osx5A a 3+1) :
    (osx5UPath a μ+j < osx5A a 5 ∨ osx5A a 5+osx5A a 0 ≤ osx5UPath a μ+j) ∧
      osx5UPath a μ+j ≠ osx5A a 1+osx5A a 3+5 := by
  have hd := H.d12; have hnn := H.nn
  unfold osx5Disj at hd
  by_cases hfd : osx5UIdx a μ < osx5Len μ (osx5A a 2) (osx5A a 3)
  · obtain ⟨o1, o2⟩ := osx5U_out_ent H (osx5A a 3) le_rfl _ hfd j (by omega)
    simp only [osx5UPath, if_pos hfd, ← add_assoc]
    omega
  · simp only [osx5UPath, if_neg hfd]
    omega

theorem osx5U_path_rd (H : osx5UH lim a μ r0) :
    osx5Rd lim (osx5UM2 μ (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4))
      (osx5UR2 r0 (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4)) (osx5UPath a μ) (osx5A a 3+1)
      (2^osx5A a 0-1) := by
  by_cases hfd : osx5UIdx a μ < osx5Len μ (osx5A a 2) (osx5A a 3)
  · simp only [osx5UPath, if_pos hfd]
    refine osx5Rd_xfer ((H.cat.2 (osx5A a 3) le_rfl).2 _ hfd) (by omega) le_rfl (fun i hi => ?_)
      (fun z hz => Or.inl (Or.inl hz))
    obtain ⟨o1, o2⟩ := osx5U_out_ent H (osx5A a 3) le_rfl _ hfd i (by omega)
    exact (osx5UM_frame μ (osx5A a 0) 0 (osx5A a 1) (osx5A a 3) 0 0 (osx5A a 5) (osx5A a 4) H.nn
      H.d12 _ o1 o2).1
  · simp only [osx5UPath, if_neg hfd]
    intro i hi
    have := H.sp1
    have hz := osx5UM_new μ (osx5A a 0) (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4)
      H.nn H.d12 i (by omega)
    refine ⟨by omega, Or.inl (Or.inr ?_), by rw [hz], by rw [hz]; positivity⟩
    simp only [m3cells, Set.mem_ofPred_eq]; push_cast; omega

theorem osx5U_pv_lt (H : osx5UH lim a μ r0) : osx5UPv a μ < 2^osx5A a 0 := by
  by_cases hfd : osx5UIdx a μ < osx5Len μ (osx5A a 2) (osx5A a 3)
  · simp only [osx5UPv, if_pos hfd]
    have := H.pv
    obtain ⟨-, -, h0, -⟩ := H.ws3 0 (by omega)
    simp only [add_zero] at h0
    have h2 : (0:ℤ) < 2^osx5A a 0 := by positivity
    have hc : ((2^osx5A a 0 : ℕ) : ℤ) = (2:ℤ)^osx5A a 0 := by push_cast; rfl
    omega
  · simp only [osx5UPv, if_neg hfd]; positivity

theorem osx5U_path_mono (H : osx5UH lim a μ r0) :
    (∀ e < osx5A a 3, osx5UM2 μ (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4)
        (osx5UPath a μ+(osx5A a 3-e)) ≤
      osx5UM2 μ (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4) (osx5UPath a μ+(osx5A a 3-e-1))) ∧
    osx5UM2 μ (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4) (osx5UPath a μ) ≤
      ((osx5UPv a μ : ℕ) : ℤ) := by
  by_cases hfd : osx5UIdx a μ < osx5Len μ (osx5A a 2) (osx5A a 3)
  · have hfr : ∀ k < osx5A a 3+2, osx5UM2 μ (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4)
        (osx5Ptr μ (osx5A a 2) (osx5A a 3)+osx5UIdx a μ*(osx5A a 3+2)+k) =
        μ (osx5Ptr μ (osx5A a 2) (osx5A a 3)+osx5UIdx a μ*(osx5A a 3+2)+k) := by
      intro k hk
      obtain ⟨o1, o2⟩ := osx5U_out_ent H (osx5A a 3) le_rfl _ hfd k hk
      exact (osx5UM_frame μ (osx5A a 0) 0 (osx5A a 1) (osx5A a 3) 0 0 (osx5A a 5) (osx5A a 4) H.nn
        H.d12 _ o1 o2).1
    simp only [osx5UPath, osx5UPv, if_pos hfd]
    refine ⟨fun e he => ?_, ?_⟩
    · rw [hfr _ (by omega), hfr _ (by omega)]
      exact H.mono _ hfd e he
    · have h0 := hfr 0 (by omega)
      simp only [add_zero] at h0
      rw [h0]
      have hsp : osx5Sub (osx5A a 0)
          (μ (osx5Ptr μ (osx5A a 2) (osx5A a 3)+osx5UIdx a μ*(osx5A a 3+2))).toNat (μ (osx5A a 1)).toNat :=
        osx5First_spec _ _ hfd
      obtain ⟨-, -, c0, c1⟩ := (H.cat.2 (osx5A a 3) le_rfl).2 _ hfd 0 (by omega)
      obtain ⟨-, -, w0, -⟩ := H.ws3 0 (by omega)
      simp only [add_zero] at c0 c1 w0
      have hpv := H.pv
      have h2 : (0:ℤ) < 2^osx5A a 0 := by positivity
      have hc : ((2^osx5A a 0 : ℕ) : ℤ) = (2:ℤ)^osx5A a 0 := by push_cast; rfl
      have hle := osx5Sub_le _ _ _ (by omega) (by omega) hsp
      omega
  · simp only [osx5UPath, osx5UPv, if_neg hfd]
    have := fun j (hj : j < osx5A a 3+2) => osx5UM_new μ (osx5A a 0) (osx5A a 1) (osx5A a 3) (osx5A a 5)
      (osx5A a 4) H.nn H.d12 j hj
    refine ⟨fun e he => ?_, ?_⟩
    · rw [this _ (by omega), this _ (by omega)]
    · have := this 0 (by omega)
      simp only [add_zero] at this
      rw [this]; simp

theorem osx5U_sha_hyp (H : osx5UH lim a μ r0) (d : ℕ) (hstd : Std lim)
    (hdep : d+3 ≤ lim.depth)
    (hw : ((2^osx5A a 0*2+osx5A a 0+osx5A a 4+osx5A a 3+16 : ℕ) : ℤ) ≤ lim.word) :
    osx5ShaFn.hyp lim (d+1) [osx5A a 0, (μ (osx5A a 1+2)).toNat, osx5A a 3, osx5UPath a μ,
      osx5UPv a μ, osx5A a 5, osx5A a 1+osx5A a 3+5]
      (osx5UM2 μ (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4))
      (osx5UR2 r0 (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4)) := by
  obtain ⟨hs1, hs2⟩ := hstd
  have := H.sp1; have := H.sp2; have := H.nn
  have hd := H.d12; unfold osx5Disj at hd
  obtain ⟨hm1, hm2⟩ := osx5U_path_mono H
  simp only [osx5ShaFn, osx5A_c0, osx5A_cs]
  refine ⟨by omega, by rw [H.pw]; exact Int.toNat_natCast _, osx5U_pv_lt H, osx5U_path_rd H, by omega, by omega, by omega,
    fun j hj => (osx5U_path_disj H j hj).1, fun j hj => (osx5U_path_disj H j hj).2, by omega, hm1, hm2, ?_⟩
  have : (2^osx5A a 0*2+osx5A a 0+osx5A a 3+16 : ℕ) ≤ 2^osx5A a 0*2+osx5A a 0+osx5A a 4+osx5A a 3+16 := by omega
  exact le_trans (by exact_mod_cast this) hw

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
# shells X5: the `unit` leaf (the hypotheses of the `pre` call)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

section

variable {lim : Limits} {a : List ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}

/-- The memory after `sha`, for the unit. -/
abbrev osx5UM3a (a : List ℕ) (μ : ℕ → ℤ) : ℕ → ℤ :=
  osx5UM3 μ (osx5A a 0) (μ (osx5A a 1+2)).toNat (osx5A a 1) (osx5A a 3) (osx5UPath a μ)
    (osx5UPv a μ) (osx5A a 5) (osx5A a 4)

theorem osx5U_path3 (H : osx5UH lim a μ r0) (j : ℕ) (hj : j < osx5A a 3+1) :
    osx5UM3a a μ (osx5UPath a μ+j) = osx5UM2 μ (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4)
      (osx5UPath a μ+j) := by
  unfold osx5UM3a
  rw [osx5UM3_eq]
  exact osx5ShMem_other _ _ _ _ _ _ _ (fun j hj => (osx5U_path_disj H j hj).1)
    (fun j hj => (osx5U_path_disj H j hj).2) _ j (by omega)

theorem osx5U_ptr3 (H : osx5UH lim a μ r0) (t : ℕ) (ht : t ≤ osx5A a 3) :
    osx5Ptr (osx5UM3a a μ) (osx5A a 2) t = osx5Ptr μ (osx5A a 2) t ∧
    osx5Len (osx5UM3a a μ) (osx5A a 2) t = osx5Len μ (osx5A a 2) t := by
  have h0 := (osx5U_cat_same H (2*t) (by omega)).2 (μ (osx5A a 1+2)).toNat (osx5UPath a μ) (osx5UPv a μ)
  have h1 := (osx5U_cat_same H (2*t+1) (by omega)).2 (μ (osx5A a 1+2)).toNat (osx5UPath a μ) (osx5UPv a μ)
  simp only [osx5Ptr, osx5Len, osx5UM3a]
  rw [h0, add_assoc, h1]
  exact ⟨rfl, rfl⟩

theorem osx5U_pre_hyp (H : osx5UH lim a μ r0) (d : ℕ) (hstd : Std lim)
    (hdep : d+3 ≤ lim.depth)
    (hw : ((2^osx5A a 0*2+osx5A a 0+osx5A a 4+osx5A a 3+16 : ℕ) : ℤ) ≤ lim.word) :
    osx5PreFn.hyp lim (d+1) [osx5A a 3, osx5A a 2, osx5UPath a μ, osx5UG a μ, osx5A a 6, osx5A a 0]
      (osx5UM3a a μ) (osx5UR2 r0 (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4)) := by
  obtain ⟨hs1, hs2⟩ := hstd
  have := H.sp1; have := H.sp3; have := H.nn
  have hsub : r0 ⊆ osx5UR2 r0 (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4) :=
    fun z hz => Or.inl (Or.inl hz)
  simp only [osx5PreFn, osx5A_c0, osx5A_cs]
  refine ⟨by omega, ?_, ⟨?_, ?_⟩, ?_, by omega, ?_, ?_⟩
  · unfold osx5UG; split_ifs <;> omega
  · refine osx5Rd_xfer H.cat.1 le_rfl le_rfl (fun i hi => ?_) hsub
    exact ((osx5U_cat_same H i hi).2 _ _ _)
  · intro t ht
    obtain ⟨e1, e2⟩ := osx5U_ptr3 H t ht
    rw [e1, e2]
    refine ⟨(H.cat.2 t ht).1, fun i hi => ?_⟩
    refine osx5Rd_xfer ((H.cat.2 t ht).2 i hi) le_rfl le_rfl (fun k hk => ?_) hsub
    obtain ⟨o1, o2⟩ := osx5U_out_ent H t ht i hi k (by omega)
    exact (osx5UM_frame μ (osx5A a 0) _ (osx5A a 1) (osx5A a 3) (osx5UPath a μ) (osx5UPv a μ)
      (osx5A a 5) (osx5A a 4) H.nn H.d12 _ o1 o2).2
  · refine osx5Rd_xfer (osx5U_path_rd H) le_rfl le_rfl (fun i hi => ?_) le_rfl
    exact osx5U_path3 H i hi
  · intro t ht
    obtain ⟨e1, e2⟩ := osx5U_ptr3 H t ht
    obtain ⟨-, -, f3, -, -, f6⟩ := H.dt t ht
    refine ⟨?_, by rw [e1, e2]; exact f6, ?_⟩
    · exact f3
    · have hd := H.d13; unfold osx5Disj at hd ⊢
      by_cases hfd : osx5UIdx a μ < osx5Len μ (osx5A a 2) (osx5A a 3)
      · simp only [osx5UPath, if_pos hfd]
        have := (H.dt (osx5A a 3) le_rfl).2.2.2.2.2
        unfold osx5Disj at this
        have hm : (osx5UIdx a μ+1)*(osx5A a 3+2) ≤ osx5Len μ (osx5A a 2) (osx5A a 3)*(osx5A a 3+2) :=
          Nat.mul_le_mul_right _ hfd
        rw [Nat.succ_mul] at hm
        omega
      · simp only [osx5UPath, if_neg hfd]; omega
  · have : (2^osx5A a 0*2+osx5A a 0+osx5A a 3+16 : ℕ) ≤ 2^osx5A a 0*2+osx5A a 0+osx5A a 4+osx5A a 3+16 := by omega
    exact le_trans (by exact_mod_cast this) hw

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
# shells X5: the `unit` leaf (register stages)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

def osx5US1 : List Sm :=
  [.ld 7 (v 1), .ld 8 (v 1 +' k 2), .ld 9 (v 2 +' (v 3 *' k 2)),
   .ld 10 (v 2 +' (v 3 *' k 2) +' k 1)]
def osx5US2 : List Sm :=
  [.set 12 (k 0), .cset (.lt (v 11) (v 10)) 12 (k 1),
   .set 13 (v 1 +' k 3), .cset (.lt (v 11) (v 10)) 13 (v 9 +' (v 11 *' (v 3 +' k 2))),
   .set 14 (v 12 *' v 7)]

/-- Registers after the loads. -/
def osx5UR1 (a : List ℕ) (μ : ℕ → ℤ) (s : SlSt) : Prop :=
  s.ρ 0 = osx5A a 0 ∧ s.ρ 1 = osx5A a 1 ∧ s.ρ 2 = osx5A a 2 ∧ s.ρ 3 = osx5A a 3 ∧
  s.ρ 4 = osx5A a 4 ∧ s.ρ 5 = osx5A a 5 ∧ s.ρ 6 = osx5A a 6 ∧ s.ρ 7 = (μ (osx5A a 1)).toNat ∧
  s.ρ 8 = (μ (osx5A a 1+2)).toNat ∧ s.ρ 9 = (μ (osx5A a 2+osx5A a 3*2)).toNat ∧
  s.ρ 10 = (μ (osx5A a 2+osx5A a 3*2+1)).toNat
def osx5UR2' (a : List ℕ) (μ : ℕ → ℤ) (s : SlSt) : Prop :=
  osx5UR1 a μ s ∧ s.ρ 11 = osx5UIdx a μ
def osx5UR3 (a : List ℕ) (μ : ℕ → ℤ) (s : SlSt) : Prop :=
  osx5UR2' a μ s ∧ s.ρ 12 = osx5UG a μ ∧ s.ρ 13 = osx5UPath a μ ∧ s.ρ 14 = osx5UPv a μ

theorem osx5UPtr_eq (μ : ℕ → ℤ) (cat L : ℕ) : osx5Ptr μ cat L = (μ (cat+L*2)).toNat := by
  simp [osx5Ptr, Nat.mul_comm]
theorem osx5ULen_eq (μ : ℕ → ℤ) (cat L : ℕ) : osx5Len μ cat L = (μ (cat+L*2+1)).toNat := by
  simp [osx5Len, Nat.mul_comm, add_assoc]

section

variable {lim : Limits} {P : Program} {d B : ℕ} {c1 c2 c3 c4 b1 b2 b3 b4 : ℕ}
  {a : List ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}

theorem osx5U_stage1 (H : osx5UH lim a μ r0) (hB : B = lim.word.toNat) (hstd : Std lim)
    (s : SlSt) (h0 : s.ρ 0 = osx5A a 0) (h1 : s.ρ 1 = osx5A a 1) (h2 : s.ρ 2 = osx5A a 2)
    (h3 : s.ρ 3 = osx5A a 3) (h4 : s.ρ 4 = osx5A a 4) (h5 : s.ρ 5 = osx5A a 5)
    (h6 : s.ρ 6 = osx5A a 6) (hm : s.μ = μ) (hr : s.r = r0) :
    smOk (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) lim P d B osx5US1 s ∧
      osx5UR1 a μ (smRun (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) osx5US1 s) ∧
      (smRun (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) osx5US1 s).μ = μ ∧
      (smRun (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) osx5US1 s).r = r0 := by
  obtain ⟨hs1, hs2⟩ := hstd
  have hsp := H.sp1
  obtain ⟨w0a, w0b, w0c, -⟩ := H.ws3 0 (by omega)
  obtain ⟨w2a, w2b, w2c, -⟩ := H.ws3 2 (by omega)
  obtain ⟨q1a, q1b, q1c, q1d⟩ := H.cat.1 (osx5A a 3*2) (by omega)
  obtain ⟨q2a, q2b, q2c, q2d⟩ := H.cat.1 (osx5A a 3*2+1) (by omega)
  simp only [← add_assoc] at q2a q2b q2c
  simp only [add_zero] at w0a w0b w0c
  have e1 : ((osx5A a 1+2 : ℕ) : ℤ) = ((osx5A a 1 : ℕ) : ℤ) + 2 := by push_cast; rfl
  subst hm hr
  simp [smOk, smRun, osx5US1, osx5UR1, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, h0, h1,
    h2, h3, h4, h5, h6]
  push_cast at w2b q1b q2b
  refine ⟨⟨by omega, w0b, w0c⟩, ⟨⟨by omega, by omega⟩, by omega, w2b, w2c⟩,
    ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega, q1b, q1c⟩,
    ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega, by omega⟩, by omega, q2b, q2c⟩

theorem osx5U_call1 (H : osx5UH lim a μ r0) (hB : B = lim.word.toNat) (hstd : Std lim)
    (hd : b1 ≠ b2 ∧ b1 ≠ b3 ∧ b1 ≠ b4 ∧ b2 ≠ b3 ∧ b2 ≠ b4 ∧ b3 ≠ b4)
    (hF : osx5FindFn.Spec c1 P b1) (hdep : d+3 ≤ lim.depth)
    (hw : ((2^osx5A a 0*2+osx5A a 0+osx5A a 4+osx5A a 3+16 : ℕ) : ℤ) ≤ lim.word)
    (s : SlSt) (hR : osx5UR1 a μ s) (hm : s.μ = μ) (hr : s.r = r0) :
    Sm.ok (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) lim P d B
      (.call b1 [v 9, v 10, v 3 +' k 2, v 0, v 8, v 7] 11) s ∧
    osx5UR2' a μ (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
      (.call b1 [v 9, v 10, v 3 +' k 2, v 0, v 8, v 7] 11) s) ∧
    (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
      (.call b1 [v 9, v 10, v 3 +' k 2, v 0, v 8, v 7] 11) s).μ = μ ∧
    (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
      (.call b1 [v 9, v 10, v 3 +' k 2, v 0, v 8, v 7] 11) s).r = r0 := by
  obtain ⟨hs1, hs2⟩ := hstd
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hR
  have hsp := H.sp1
  have hnn := H.nn
  rw [osx5U_step osx5FindFn b1 11 _ s (osx5UFn_1 b1 b2 b3 b4 hd)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine osx5U_ok osx5FindFn c1 b1 11 _ s (osx5UFn_1 b1 b2 b3 b4 hd) (osx5UCs_1 b1 b2 b3 b4 hd c1 c2 c3 c4)
      hF ⟨hs1, hs2⟩ (by omega) ?_ ?_ ?_
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok, slEv, g3] <;> omega
    · simp only [osx5FindFn, List.map_cons, List.map_nil, slEv, g0, g3, g7, g8, g9, g10, hm, hr,
        osx5A_c0, osx5A_cs]
      obtain ⟨-, -, w0c, -⟩ := H.ws3 0 (by omega)
      simp only [add_zero] at w0c
      obtain ⟨-, -, -, q2d⟩ := H.cat.1 (osx5A a 3*2+1) (by omega)
      simp only [← add_assoc] at q2d
      have hpv := H.pv
      have hc : ((2^osx5A a 0 : ℕ) : ℤ) = (2:ℤ)^osx5A a 0 := by push_cast; rfl
      refine ⟨by omega, by rw [H.pw]; exact Int.toNat_natCast _, by omega, fun i hi => ?_,
        le_trans (by exact_mod_cast (by omega : 2^osx5A a 0*2+osx5A a 0+16 ≤
          2^osx5A a 0*2+osx5A a 0+osx5A a 4+osx5A a 3+16)) hw, by omega⟩
      have := (H.cat.2 (osx5A a 3) le_rfl).2 i (by rw [osx5ULen_eq]; exact hi)
      rw [osx5UPtr_eq] at this
      exact osx5Rd_xfer this (by omega) le_rfl (fun _ _ => rfl) (fun z hz => hz)
    · simp [osx5FindFn]
  · simp only [osx5UR2', osx5UR1, osx5FindFn, List.map_cons, List.map_nil, slEv, g0, g3, g7, g8, g9, g10,
      hm, osx5A_c0, osx5A_cs, Function.update_apply]
    simp [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, osx5UIdx, osx5UPtr_eq, osx5ULen_eq]
  · simp [hm, osx5FindFn]
  · simp [hr, osx5FindFn]

theorem osx5U_stage2 (H : osx5UH lim a μ r0) (hB : B = lim.word.toNat) (hstd : Std lim)
    (hw : ((2^osx5A a 0*2+osx5A a 0+osx5A a 4+osx5A a 3+16 : ℕ) : ℤ) ≤ lim.word)
    (s : SlSt) (hR : osx5UR2' a μ s) :
    smOk (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) lim P d B osx5US2 s ∧
      osx5UR3 a μ (smRun (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) osx5US2 s) ∧
      (smRun (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) osx5US2 s).μ = s.μ ∧
      (smRun (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) osx5US2 s).r = s.r := by
  obtain ⟨⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩, g11⟩ := hR
  obtain ⟨hs1, hs2⟩ := hstd
  have hsp := H.sp1
  have hlen := osx5ULen_eq μ (osx5A a 2) (osx5A a 3)
  have hptr := osx5UPtr_eq μ (osx5A a 2) (osx5A a 3)
  have hbd : 2^osx5A a 0 ≤ B := by
    have hBz : ((B : ℕ) : ℤ) = lim.word := by rw [hB]; exact Int.toNat_of_nonneg (by omega)
    have : ((2^osx5A a 0 : ℕ) : ℤ) ≤ (B : ℤ) := by
      rw [hBz]; refine le_trans (by exact_mod_cast (by omega : 2^osx5A a 0 ≤ 2^osx5A a 0*2+osx5A a 0+osx5A a 4+osx5A a 3+16)) hw
    exact_mod_cast this
  have hpvl := osx5U_pv_lt H
  by_cases hfd : osx5UIdx a μ < osx5Len μ (osx5A a 2) (osx5A a 3)
  · obtain ⟨-, -, -, -⟩ := (H.cat.2 (osx5A a 3) le_rfl).2 _ hfd 0 (by omega)
    obtain ⟨c0, -⟩ := (H.cat.2 (osx5A a 3) le_rfl).2 _ hfd 0 (by omega)
    have hm : (osx5UIdx a μ)*(osx5A a 3+2) ≤ osx5Ptr μ (osx5A a 2) (osx5A a 3)+osx5UIdx a μ*(osx5A a 3+2) :=
      Nat.le_add_left _ _
    simp only [osx5UPv, if_pos hfd] at hpvl
    have hfd' := hfd
    rw [hlen] at hfd'
    simp [smOk, smRun, osx5US2, osx5UR3, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, Function.update_apply,
      g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, hlen, hptr, hfd, hfd', osx5UG, osx5UPath, osx5UPv, osx5UR2', osx5UR1]
    simp only [add_zero] at c0
    rw [hptr] at c0
    have hc : ((2^osx5A a 0 : ℕ) : ℤ) = (2:ℤ)^osx5A a 0 := by push_cast; rfl
    have hpv := H.pv
    have hbz : ((2^osx5A a 0 : ℕ) : ℤ) ≤ (B : ℤ) := by exact_mod_cast hbd
    refine ⟨by omega, ⟨by omega, by omega⟩, ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩
  · have hfd' := hfd
    rw [hlen] at hfd'
    simp [smOk, smRun, osx5US2, osx5UR3, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, Function.update_apply,
      g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, hlen, hptr, hfd, hfd', osx5UG, osx5UPath, osx5UPv, osx5UR2', osx5UR1]
    exact ⟨by omega, by omega⟩

theorem osx5U_fill1 (H : osx5UH lim a μ r0) (hB : B = lim.word.toNat) (hstd : Std lim)
    (hd : b1 ≠ b2 ∧ b1 ≠ b3 ∧ b1 ≠ b4 ∧ b2 ≠ b3 ∧ b2 ≠ b4 ∧ b3 ≠ b4)
    (hF : osx5FillFn.Spec c2 P b2) (hdep : d+3 ≤ lim.depth)
    (s : SlSt) (hR : osx5UR3 a μ s) :
    Sm.ok (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) lim P d B
      (.call b2 [v 1 +' k 3, v 3 +' k 2, k 1] 15) s ∧
    osx5UR3 a μ (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
      (.call b2 [v 1 +' k 3, v 3 +' k 2, k 1] 15) s) ∧
    (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
      (.call b2 [v 1 +' k 3, v 3 +' k 2, k 1] 15) s).μ = osx5FillFn.M [osx5A a 1+3, osx5A a 3+2, 1] s.μ ∧
    (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
      (.call b2 [v 1 +' k 3, v 3 +' k 2, k 1] 15) s).r = s.r ∪ m3cells (osx5A a 1+3) (osx5A a 3+2) := by
  obtain ⟨hs1, hs2⟩ := hstd
  obtain ⟨⟨⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩, g11⟩, g12, g13, g14⟩ := hR
  have hsp := H.sp1
  have hB1 : 1 ≤ B := by omega
  have hsB : lim.space ≤ B := by omega
  rw [osx5U_step osx5FillFn b2 15 _ s (osx5UFn_2 b1 b2 b3 b4 hd)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine osx5U_ok osx5FillFn c2 b2 15 _ s (osx5UFn_2 b1 b2 b3 b4 hd) (osx5UCs_2 b1 b2 b3 b4 hd c1 c2 c3 c4)
      hF ⟨hs1, hs2⟩ (by omega) ?_ ?_ ?_
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl <;> simp [slRok, slEv, g1, g3] <;> omega
    · simp only [osx5FillFn, List.map_cons, List.map_nil, slEv, g1, g3, osx5A_c0, osx5A_cs]
      refine ⟨by omega, by omega⟩
    · simp [osx5FillFn]
  · simp only [osx5UR3, osx5UR2', osx5UR1, Function.update_apply]
    simp [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14]
  · simp [slEv, g1, g3, osx5A_c0, osx5A_cs]
  · simp [slEv, g1, g3, osx5FillFn, osx5A]

theorem osx5U_fill2 (H : osx5UH lim a μ r0) (hB : B = lim.word.toNat) (hstd : Std lim)
    (hd : b1 ≠ b2 ∧ b1 ≠ b3 ∧ b1 ≠ b4 ∧ b2 ≠ b3 ∧ b2 ≠ b4 ∧ b3 ≠ b4)
    (hF : osx5FillFn.Spec c2 P b2) (hdep : d+3 ≤ lim.depth)
    (s : SlSt) (hR : osx5UR3 a μ s) :
    Sm.ok (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) lim P d B
      (.call b2 [v 5, v 4, k 0] 15) s ∧
    osx5UR3 a μ (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
      (.call b2 [v 5, v 4, k 0] 15) s) ∧
    (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
      (.call b2 [v 5, v 4, k 0] 15) s).μ = osx5FillFn.M [osx5A a 5, osx5A a 4, 0] s.μ ∧
    (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
      (.call b2 [v 5, v 4, k 0] 15) s).r = s.r ∪ m3cells (osx5A a 5) (osx5A a 4) := by
  obtain ⟨hs1, hs2⟩ := hstd
  obtain ⟨⟨⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩, g11⟩, g12, g13, g14⟩ := hR
  have hsp := H.sp2
  have hB1 : 1 ≤ B := by omega
  have hsB : lim.space ≤ B := by omega
  rw [osx5U_step osx5FillFn b2 15 _ s (osx5UFn_2 b1 b2 b3 b4 hd)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine osx5U_ok osx5FillFn c2 b2 15 _ s (osx5UFn_2 b1 b2 b3 b4 hd) (osx5UCs_2 b1 b2 b3 b4 hd c1 c2 c3 c4)
      hF ⟨hs1, hs2⟩ (by omega) ?_ ?_ ?_
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl <;> simp [slRok, slEv, g1, g3] <;> omega
    · simp only [osx5FillFn, List.map_cons, List.map_nil, slEv, g4, g5, osx5A_c0, osx5A_cs]
      refine ⟨by omega, by omega⟩
    · simp [osx5FillFn]
  · simp only [osx5UR3, osx5UR2', osx5UR1, Function.update_apply]
    simp [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14]
  · simp [slEv, g4, g5, osx5A_c0, osx5A_cs]
  · simp [slEv, g4, g5, osx5FillFn, osx5A]

theorem osx5U_sha (H : osx5UH lim a μ r0) (hB : B = lim.word.toNat) (hstd : Std lim)
    (hd : b1 ≠ b2 ∧ b1 ≠ b3 ∧ b1 ≠ b4 ∧ b2 ≠ b3 ∧ b2 ≠ b4 ∧ b3 ≠ b4)
    (hF : osx5ShaFn.Spec c3 P b3) (hdep : d+3 ≤ lim.depth)
    (hw : ((2^osx5A a 0*2+osx5A a 0+osx5A a 4+osx5A a 3+16 : ℕ) : ℤ) ≤ lim.word)
    (s : SlSt) (hR : osx5UR3 a μ s)
    (hm : s.μ = osx5UM2 μ (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4))
    (hr : s.r = osx5UR2 r0 (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4)) :
    Sm.ok (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) lim P d B
      (.call b3 [v 0, v 8, v 3, v 13, v 14, v 5, v 1 +' v 3 +' k 5] 15) s ∧
    osx5UR3 a μ (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
      (.call b3 [v 0, v 8, v 3, v 13, v 14, v 5, v 1 +' v 3 +' k 5] 15) s) ∧
    (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
      (.call b3 [v 0, v 8, v 3, v 13, v 14, v 5, v 1 +' v 3 +' k 5] 15) s).μ = osx5UM3a a μ ∧
    (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
      (.call b3 [v 0, v 8, v 3, v 13, v 14, v 5, v 1 +' v 3 +' k 5] 15) s).r = s.r := by
  obtain ⟨hs1, hs2⟩ := hstd
  obtain ⟨⟨⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩, g11⟩, g12, g13, g14⟩ := hR
  have hsp := H.sp1
  have hB1 : 1 ≤ B := by omega
  have hsB : lim.space ≤ B := by omega
  rw [osx5U_step osx5ShaFn b3 15 _ s (osx5UFn_3 b1 b2 b3 b4 hd)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine osx5U_ok osx5ShaFn c3 b3 15 _ s (osx5UFn_3 b1 b2 b3 b4 hd) (osx5UCs_3 b1 b2 b3 b4 hd c1 c2 c3 c4)
      hF ⟨hs1, hs2⟩ (by omega) ?_ ?_ ?_
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok, slEv, g1, g3] <;> omega
    · simp only [List.map_cons, List.map_nil, slEv, g0, g1, g3, g5, g8, g13, g14, hm, hr]
      exact osx5U_sha_hyp H d ⟨hs1, hs2⟩ hdep hw
    · simp [osx5ShaFn]
  · simp only [osx5UR3, osx5UR2', osx5UR1, Function.update_apply]
    simp [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14]
  · simp [slEv, g0, g1, g3, g5, g8, g13, g14, osx5ShaFn, osx5A, hm, osx5UM3a, osx5UM3]
  · simp [osx5ShaFn]

theorem osx5U_pre (H : osx5UH lim a μ r0) (hB : B = lim.word.toNat) (hstd : Std lim)
    (hd : b1 ≠ b2 ∧ b1 ≠ b3 ∧ b1 ≠ b4 ∧ b2 ≠ b3 ∧ b2 ≠ b4 ∧ b3 ≠ b4)
    (hF : osx5PreFn.Spec c4 P b4) (hdep : d+3 ≤ lim.depth)
    (hw : ((2^osx5A a 0*2+osx5A a 0+osx5A a 4+osx5A a 3+16 : ℕ) : ℤ) ≤ lim.word)
    (s : SlSt) (hR : osx5UR3 a μ s) (hm : s.μ = osx5UM3a a μ)
    (hr : s.r = osx5UR2 r0 (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4)) :
    Sm.ok (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) lim P d B
      (.call b4 [v 3, v 2, v 13, v 12, v 6, v 0] 15) s ∧
    (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
      (.call b4 [v 3, v 2, v 13, v 12, v 6, v 0] 15) s).μ = osx5UnitFn.M a μ ∧
    (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
      (.call b4 [v 3, v 2, v 13, v 12, v 6, v 0] 15) s).r = s.r ∪ m3cells (osx5A a 6) (osx5A a 3+1) := by
  obtain ⟨hs1, hs2⟩ := hstd
  obtain ⟨⟨⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩, g11⟩, g12, g13, g14⟩ := hR
  have hB1 : 1 ≤ B := by omega
  have hsB : lim.space ≤ B := by omega
  rw [osx5U_step osx5PreFn b4 15 _ s (osx5UFn_4 b1 b2 b3 b4 hd)]
  refine ⟨?_, ?_, ?_⟩
  · refine osx5U_ok osx5PreFn c4 b4 15 _ s (osx5UFn_4 b1 b2 b3 b4 hd) (osx5UCs_4 b1 b2 b3 b4 hd c1 c2 c3 c4)
      hF ⟨hs1, hs2⟩ (by omega) ?_ ?_ ?_
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok]
    · simp only [List.map_cons, List.map_nil, slEv, g0, g2, g3, g6, g12, g13, hm, hr]
      exact osx5U_pre_hyp H d ⟨hs1, hs2⟩ hdep hw
    · simp [osx5PreFn]
  · simp only [List.map_cons, List.map_nil, slEv, g0, g2, g3, g6, g12, g13, hm]
    rw [osx5UnitMem_eq]
  · simp [osx5PreFn, hr, slEv, g3, g6, osx5A]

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
# shells X5: the `unit` leaf (costs of the calls)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

section

variable {c1 c2 c3 c4 b1 b2 b3 b4 : ℕ}
  (hd : b1 ≠ b2 ∧ b1 ≠ b3 ∧ b1 ≠ b4 ∧ b2 ≠ b3 ∧ b2 ≠ b4 ∧ b3 ≠ b4)
  {a : List ℕ} {μ : ℕ → ℤ} (s : SlSt)
include hd

theorem osx5U_cost1 (hR : osx5UR1 a μ s) : Sm.cost (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
    (.call b1 [v 9, v 10, v 3 +' k 2, v 0, v 8, v 7] 11) s ≤
      10+c1*(((μ (osx5A a 2+osx5A a 3*2+1)).toNat+1)*(osx5A a 0+2)) := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hR
  rw [osx5U_cost osx5FindFn c1 b1 11 _ s (osx5UFn_1 b1 b2 b3 b4 hd) (osx5UCs_1 b1 b2 b3 b4 hd c1 c2 c3 c4)]
  simp [osx5FindFn, slEv, Expr.cost, g0, g3, g8, g10, osx5A_c0, osx5A_cs, osx5A]

theorem osx5U_cost2a (hR : osx5UR3 a μ s) : Sm.cost (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
    (.call b2 [v 1 +' k 3, v 3 +' k 2, k 1] 15) s ≤ 10+c2*(osx5A a 3+2+1) := by
  obtain ⟨⟨⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩, g11⟩, g12, g13, g14⟩ := hR
  rw [osx5U_cost osx5FillFn c2 b2 15 _ s (osx5UFn_2 b1 b2 b3 b4 hd) (osx5UCs_2 b1 b2 b3 b4 hd c1 c2 c3 c4)]
  simp [osx5FillFn, slEv, Expr.cost, g1, g3, osx5A]

theorem osx5U_cost2b (hR : osx5UR3 a μ s) : Sm.cost (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
    (.call b2 [v 5, v 4, k 0] 15) s ≤ 10+c2*(osx5A a 4+1) := by
  obtain ⟨⟨⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩, g11⟩, g12, g13, g14⟩ := hR
  rw [osx5U_cost osx5FillFn c2 b2 15 _ s (osx5UFn_2 b1 b2 b3 b4 hd) (osx5UCs_2 b1 b2 b3 b4 hd c1 c2 c3 c4)]
  simp [osx5FillFn, slEv, Expr.cost, g4, g5, osx5A]

theorem osx5U_cost3 (hR : osx5UR3 a μ s) : Sm.cost (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
    (.call b3 [v 0, v 8, v 3, v 13, v 14, v 5, v 1 +' v 3 +' k 5] 15) s ≤
      20+c3*((osx5A a 3+1)*(osx5A a 0+3)+1) := by
  obtain ⟨⟨⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩, g11⟩, g12, g13, g14⟩ := hR
  rw [osx5U_cost osx5ShaFn c3 b3 15 _ s (osx5UFn_3 b1 b2 b3 b4 hd) (osx5UCs_3 b1 b2 b3 b4 hd c1 c2 c3 c4)]
  simp [osx5ShaFn, slEv, Expr.cost, g0, g3, osx5A]

theorem osx5U_cost4 (hR : osx5UR3 a μ s) : Sm.cost (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
    (.call b4 [v 3, v 2, v 13, v 12, v 6, v 0] 15) s ≤
      10+c4*((osx5A a 3+1)*(((osx5A a 0+2)^osx5A a 3*2^osx5A a 0+1)*(osx5A a 3+4)+4)) := by
  obtain ⟨⟨⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩, g11⟩, g12, g13, g14⟩ := hR
  rw [osx5U_cost osx5PreFn c4 b4 15 _ s (osx5UFn_4 b1 b2 b3 b4 hd) (osx5UCs_4 b1 b2 b3 b4 hd c1 c2 c3 c4)]
  simp [osx5PreFn, slEv, Expr.cost, g0, g3, osx5A]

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
# shells X5: the `unit` leaf (the run of the block)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

section

variable {lim : Limits} {P : Program} {d B : ℕ} {c1 c2 c3 c4 b1 b2 b3 b4 : ℕ}
  {a : List ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}

theorem osx5_unit_run (H : osx5UH lim a μ r0) (hB : B = lim.word.toNat) (hstd : Std lim)
    (hd : b1 ≠ b2 ∧ b1 ≠ b3 ∧ b1 ≠ b4 ∧ b2 ≠ b3 ∧ b2 ≠ b4 ∧ b3 ≠ b4)
    (h1 : osx5FindFn.Spec c1 P b1) (h2 : osx5FillFn.Spec c2 P b2) (h3 : osx5ShaFn.Spec c3 P b3)
    (h4 : osx5PreFn.Spec c4 P b4) (hdep : d+3 ≤ lim.depth)
    (hw : ((2^osx5A a 0*2+osx5A a 0+osx5A a 4+osx5A a 3+16 : ℕ) : ℤ) ≤ lim.word) :
    smOk (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) lim P d B (osx5UPre b1 b2 b3 b4) (m3init a μ r0) ∧
    smCost (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) (osx5UPre b1 b2 b3 b4) (m3init a μ r0) ≤
      (30+(10+c1*(((μ (osx5A a 2+osx5A a 3*2+1)).toNat+1)*(osx5A a 0+2)))+40
        +(10+c2*(osx5A a 3+2+1))+(10+c2*(osx5A a 4+1))+(20+c3*((osx5A a 3+1)*(osx5A a 0+3)+1))
        +(10+c4*((osx5A a 3+1)*(((osx5A a 0+2)^osx5A a 3*2^osx5A a 0+1)*(osx5A a 3+4)+4)))) ∧
    (smRun (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) (osx5UPre b1 b2 b3 b4) (m3init a μ r0)).μ =
      osx5UnitFn.M a μ ∧
    (smRun (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) (osx5UPre b1 b2 b3 b4) (m3init a μ r0)).r =
      ((r0 ∪ m3cells (osx5A a 1+3) (osx5A a 3+2)) ∪ m3cells (osx5A a 5) (osx5A a 4)) ∪
        m3cells (osx5A a 6) (osx5A a 3+1) := by
  have hP : osx5UPre b1 b2 b3 b4 = osx5US1 ++ (Sm.call b1 [v 9, v 10, v 3 +' k 2, v 0, v 8, v 7] 11 ::
      (osx5US2 ++ (Sm.call b2 [v 1 +' k 3, v 3 +' k 2, k 1] 15 :: Sm.call b2 [v 5, v 4, k 0] 15 ::
        Sm.call b3 [v 0, v 8, v 3, v 13, v 14, v 5, v 1 +' v 3 +' k 5] 15 ::
        [Sm.call b4 [v 3, v 2, v 13, v 12, v 6, v 0] 15]))) := rfl
  rw [hP]
  obtain ⟨ok1, R1, m1, r1⟩ := osx5U_stage1 (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) (b1 := b1)
    (b2 := b2) (b3 := b3) (b4 := b4) (P := P) (d := d) H hB hstd (m3init a μ r0) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl
  obtain ⟨okc1, R2, m2, r2⟩ := osx5U_call1 (c2 := c2) (c3 := c3) (c4 := c4) (P := P) (d := d) H hB hstd hd h1 hdep hw _ R1 m1 r1
  obtain ⟨ok2, R3, m3, r3⟩ := osx5U_stage2 (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) (b1 := b1)
    (b2 := b2) (b3 := b3) (b4 := b4) (P := P) (d := d) H hB hstd hw _ R2
  obtain ⟨okf1, R4, m4, r4⟩ := osx5U_fill1 (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) (P := P) (d := d) (B := B) H hB hstd hd h2 hdep _ R3
  obtain ⟨okf2, R5, m5, r5⟩ := osx5U_fill2 (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) (P := P) (d := d) (B := B) H hB hstd hd h2 hdep _ R4
  obtain ⟨oksh, R6, m6, r6⟩ := osx5U_sha (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) (P := P) (d := d) (B := B) H hB hstd hd h3 hdep hw _ R5 (by rw [m5, m4, m3, m2]; rfl) (by rw [r5, r4, r3, r2]; rfl)
  obtain ⟨okpre, m7, r7⟩ := osx5U_pre (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) (P := P) (d := d) (B := B) H hB hstd hd h4 hdep hw _ R6 m6 (by rw [r6, r5, r4, r3, r2]; rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [osx5_smOk_append]
    refine ⟨ok1, okc1, ?_⟩
    rw [osx5_smOk_append]
    exact ⟨ok2, okf1, okf2, oksh, okpre, trivial⟩
  · rw [osx5_smCost_append]
    simp only [smCost]
    rw [osx5_smCost_append]
    simp only [smCost]
    have e1 : smCost (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) osx5US1 (m3init a μ r0) ≤ 30 := by
      simp [smCost, Sm.cost, Expr.cost, osx5US1]
    have e2 : ∀ s : SlSt, smCost (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) osx5US2 s ≤ 40 := by
      intro s; simp [smCost, Sm.cost, Expr.cost, Cn.cost, osx5US2]
    have k1 := osx5U_cost1 (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) hd _ R1
    have k2 := osx5U_cost2a (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) hd _ R3
    have k3 := osx5U_cost2b (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) hd _ R4
    have k4 := osx5U_cost3 (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) hd _ R5
    have k5 := osx5U_cost4 (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) hd _ R6
    have e3 := e2 (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) (Sm.call b1 [v 9, v 10, Expr.op Op.add (v 3) (k 2), v 0, v 8, v 7] 11) (smRun (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) osx5US1 (m3init a μ r0)))
    omega
  · rw [smRun_append]; simp only [smRun]; rw [smRun_append]; simp only [smRun]
    exact m7
  · rw [smRun_append]; simp only [smRun]; rw [smRun_append]; simp only [smRun]
    rw [r7, r6, r5, r4, r3, r2]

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
# shells X5: the `unit` leaf (spec)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

theorem osx5U_w1 (L n A len : ℕ) (hA : 1 ≤ A) (hl : len ≤ A) :
    (len+1)*(n+2) ≤ (L+3)^3*((n+2)^2*A) := by
  have hq : 2 ≤ n+2 := by omega
  have h1 : (len+1)*(n+2) ≤ 2*(A*(n+2)) := by nlinarith
  have h2 : 2*(A*(n+2)) ≤ (n+2)*(A*(n+2)) := Nat.mul_le_mul_right _ hq
  have h3 : (n+2)*(A*(n+2)) = (n+2)^2*A := by ring
  have h4 : (n+2)^2*A ≤ (L+3)^3*((n+2)^2*A) := Nat.le_mul_of_pos_left _ (by positivity)
  omega

theorem osx5U_w2 (L n A : ℕ) (hA : 1 ≤ A) : (L+1)*(n+3)+1 ≤ (L+3)^3*((n+2)^2*A) := by
  have hq : n+3 ≤ (n+2)^2 := by nlinarith
  have h1 : (L+1)*(n+3)+1 ≤ (L+3)*(n+3) := by nlinarith
  have h2 : (L+3)*(n+3) ≤ (L+3)*(n+2)^2 := Nat.mul_le_mul_left _ hq
  have h3 : (L+3)*(n+2)^2 ≤ (L+3)*(n+2)^2*((L+3)^2*A) := Nat.le_mul_of_pos_right _ (by positivity)
  have h4 : (L+3)*(n+2)^2*((L+3)^2*A) = (L+3)^3*((n+2)^2*A) := by ring
  omega

theorem osx5U_w3 (L n A : ℕ) (hA : 1 ≤ A) :
    (L+1)*((A+1)*(L+4)+4) ≤ (L+3)^3*((n+2)^2*A) := by
  have h1 : (A+1)*(L+4)+4 ≤ A*(2*(L+4)+4) := by nlinarith
  have h2 : (L+1)*((A+1)*(L+4)+4) ≤ (L+1)*(A*(2*(L+4)+4)) := Nat.mul_le_mul_left _ h1
  have h3 : (L+1)*(A*(2*(L+4)+4)) = A*((L+1)*(2*L+12)) := by ring
  have h4 : (L+1)*(2*L+12) ≤ (L+3)^3 := by
    have e : (L+3)^3 = L*L*L + 9*(L*L) + 27*L + 27 := by ring
    rw [e]; nlinarith [Nat.zero_le (L*L*L), Nat.zero_le (L*L)]
  have h5 : A*((L+1)*(2*L+12)) ≤ A*(L+3)^3 := Nat.mul_le_mul_left _ h4
  have h6 : A*(L+3)^3 ≤ (L+3)^3*((n+2)^2*A) := by
    have : 1 ≤ (n+2)^2 := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.zero_le ((L+3)^3*A)]
  omega

theorem osx5U_arith (c1 c2 c3 c4 n L nmax len : ℕ) (hl : len ≤ (n+2)^L*2^n) :
    30+(10+c1*((len+1)*(n+2)))+40+(10+c2*(L+2+1))+(10+c2*(nmax+1))+(20+c3*((L+1)*(n+3)+1))
      +(10+c4*((L+1)*(((n+2)^L*2^n+1)*(L+4)+4))) + 36 ≤
    (c1+2*c2+c3+c4+300)*(h2Q3OSReqW n L+nmax+L+2) := by
  have hA0 : 0 < (n+2)^L*2^n := by positivity
  have hA : 1 ≤ (n+2)^L*2^n := hA0
  have hW : h2Q3OSReqW n L = (L+3)^3*((n+2)^2*((n+2)^L*2^n)) := by
    unfold h2Q3OSReqW; ring
  have hWp : 1 ≤ h2Q3OSReqW n L := by
    have : 0 < (L+3)^3*((n+2)^2*((n+2)^L*2^n)) := by positivity
    omega
  have x1 := osx5U_w1 L n _ len hA hl
  have x2 := osx5U_w2 L n _ hA
  have x3 := osx5U_w3 L n _ hA
  rw [← hW] at x1 x2 x3
  have k1 := Nat.mul_le_mul_left c1 (x1.trans (by omega : h2Q3OSReqW n L ≤ h2Q3OSReqW n L+nmax+L+2))
  have k2 := Nat.mul_le_mul_left c2 (by omega : L+2+1 ≤ h2Q3OSReqW n L+nmax+L+2)
  have k3 := Nat.mul_le_mul_left c2 (by omega : nmax+1 ≤ h2Q3OSReqW n L+nmax+L+2)
  have k4 := Nat.mul_le_mul_left c3 (x2.trans (by omega : h2Q3OSReqW n L ≤ h2Q3OSReqW n L+nmax+L+2))
  have k5 := Nat.mul_le_mul_left c4 (x3.trans (by omega : h2Q3OSReqW n L ≤ h2Q3OSReqW n L+nmax+L+2))
  have e : (c1+2*c2+c3+c4+300)*(h2Q3OSReqW n L+nmax+L+2) = c1*(h2Q3OSReqW n L+nmax+L+2)
      + c2*(h2Q3OSReqW n L+nmax+L+2) + c2*(h2Q3OSReqW n L+nmax+L+2) + c3*(h2Q3OSReqW n L+nmax+L+2)
      + c4*(h2Q3OSReqW n L+nmax+L+2) + 300*(h2Q3OSReqW n L+nmax+L+2) := by ring
  rw [e]
  omega

theorem osx5CatOk_mono {lim : Limits} {μ : ℕ → ℤ} {r r0 : Set ℤ} {L cat n : ℕ} (hr : r ⊆ r0)
    (h : osx5CatOk lim μ r L cat n) : osx5CatOk lim μ r0 L cat n :=
  ⟨osx5Rd_mono hr h.1, fun t ht => ⟨(h.2 t ht).1, fun i hi => osx5Rd_mono hr ((h.2 t ht).2 i hi)⟩⟩

section

variable {P : Program}

theorem osx5_unit_spec (c1 c2 c3 c4 b1 b2 b3 b4 : ℕ)
    (hd : b1 ≠ b2 ∧ b1 ≠ b3 ∧ b1 ≠ b4 ∧ b2 ≠ b3 ∧ b2 ≠ b4 ∧ b3 ≠ b4)
    (h1 : osx5FindFn.Spec c1 P b1) (h2 : osx5FillFn.Spec c2 P b2) (h3 : osx5ShaFn.Spec c3 P b3)
    (h4 : osx5PreFn.Spec c4 P b4) {p : ℕ} (hp : P[p]? = some (osx5UnitS b1 b2 b3 b4)) :
    osx5UnitFn.Spec (c1+2*c2+c3+c4+300) P p := by
  intro lim d a μ r r0 hstd hyp hr
  obtain ⟨hdep, hnn, hws, hpw, hpv, hsp1, hsp2, hsp3, hcat, hcm, hd12, hd13, hd23, hdt, hw⟩ := hyp
  have hstd0 := hstd
  obtain ⟨hs1, hs2⟩ := hstd
  set B := lim.word.toNat with hBdef
  have hBw : ((B : ℕ) : ℤ) ≤ lim.word := by omega
  have H : osx5UH lim a μ r0 := ⟨hnn, osx5Rd_mono hr hws, hpw, hpv, hsp1, hsp2, hsp3,
    osx5CatOk_mono hr hcat, hcm, hd12, hd13, hd23, hdt⟩
  obtain ⟨okp, cst, hmem, hrr⟩ := osx5_unit_run (P := P) (d := d) (B := B) (c1 := c1) (c2 := c2)
    (c3 := c3) (c4 := c4) H hBdef hstd0 hd h1 h2 h3 h4 hdep hw
  have hmain := m3proc3_imeets (d := d) (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) hBw
    (osx5UPre b1 b2 b3 b4) osx5UPost [] 16 (k 0) 0 a μ r0 hp okp (by simp) ?_ ?_ ?_ (by simp; omega)
  rotate_left
  · intro j hj
    have : j = 0 := by omega
    subst this
    simp [smIter, slRok, slEv]
  · intro j hj; exact absurd hj (by omega)
  · simp [smOk, smIter, osx5UPost, Sm.ok, slRok]
  refine hmain.mono ?_ ?_
  · have hlen : osx5Len μ (osx5A a 2) (osx5A a 3) ≤ (osx5A a 0+2)^osx5A a 3*2^osx5A a 0 :=
      H.cat.2 (osx5A a 3) le_rfl |>.1
    rw [osx5ULen_eq] at hlen
    have := osx5U_arith c1 c2 c3 c4 (osx5A a 0) (osx5A a 3) (osx5A a 4) _ hlen
    unfold m3cost
    simp only [smIter, Finset.range_zero, Finset.sum_empty, osx5UnitFn, Expr.cost]
    simp only [smCost, Sm.cost, Expr.cost, osx5UPost]
    omega
  · rintro ret μ' r' ⟨e1, e2, e3⟩
    simp only [m3fin, osx5UPost, smIter, smRun, Sm.step, slEv, Function.update_apply] at e1 e2 e3
    refine ⟨?_, ?_, ?_⟩
    · simp only [osx5UnitFn]; rw [e1]; simp
    · simp only [osx5UnitFn] at e2 ⊢; rw [e2]; exact hmem
    · simp only [osx5UnitFn]
      refine fun z hz => e3 ?_
      rw [hrr]
      rcases hz with ((hz | hz) | hz) | hz
      · exact Or.inl (Or.inl (Or.inl (hr hz)))
      all_goals simp_all

theorem osx5_unit_done (c1 c2 c3 c4 : ℕ) : ∃ (s : ℕ → ℕ → ℕ → ℕ → Stmt) (c : ℕ),
    ∀ P p b1 b2 b3 b4, P[p]? = some (s b1 b2 b3 b4) →
      (b1 ≠ b2 ∧ b1 ≠ b3 ∧ b1 ≠ b4 ∧ b2 ≠ b3 ∧ b2 ≠ b4 ∧ b3 ≠ b4) → osx5FindFn.Spec c1 P b1 →
      osx5FillFn.Spec c2 P b2 → osx5ShaFn.Spec c3 P b3 → osx5PreFn.Spec c4 P b4 →
      osx5UnitFn.Spec c P p :=
  ⟨osx5UnitS, c1+2*c2+c3+c4+300, fun P p b1 b2 b3 b4 hp hd h1 h2 h3 h4 =>
    osx5_unit_spec c1 c2 c3 c4 b1 b2 b3 b4 hd h1 h2 h3 h4 hp⟩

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
# shells X5, `req`: the row pass computes the unit size and the private mask
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

/-- The private mask of the sites `l` (`j`-th site private iff its letter is `0`). -/
def osx5rPM (μ : ℕ → ℤ) (qw : ℕ) (l : List ℕ) : ℕ :=
  ∑ j ∈ Finset.range l.length, if μ (qw+l.getD j 0) = 0 then 2^j else 0

theorem osx5r_row_eq (μ : ℕ → ℤ) (row qw f : ℕ) : ∀ m,
    osx5Row μ row qw f m = ((h2MUnitSites m (fun i => μ (row+i)) f).length,
      osx5rPM μ qw (h2MUnitSites m (fun i => μ (row+i)) f))
  | 0 => by simp [osx5Row, h2MUnitSites, osx5rPM]
  | m+1 => by
    have ih := osx5r_row_eq μ row qw f m
    have hs : h2MUnitSites (m+1) (fun i => μ (row+i)) f =
        h2MUnitSites m (fun i => μ (row+i)) f ++ (if μ (row+m) = (f : ℤ) then [m] else []) := by
      unfold h2MUnitSites
      rw [List.range_succ, List.filter_append]
      by_cases h : μ (row+m) = (f : ℤ) <;> simp [h]
    simp only [osx5Row, ih]
    rw [hs]
    by_cases h : μ (row+m) = (f : ℤ)
    · simp only [h, ite_true, List.append_nil]
      simp only [osx5rPM, List.length_append, List.length_singleton]
      refine Prod.ext rfl ?_
      show _ + _ = _
      rw [Finset.sum_range_succ]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [List.getD_append _ _ _ _ hj]
      · rw [List.getD_append_right _ _ _ _ (le_refl _)]
        simp
    · simp [h]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the shell decoding `osx5ShMem` marks every shell
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

theorem osx5r_decmem_hit (μ : ℕ → ℤ) (n m dv dst dummy j : ℕ) (hj : j < n) (hb : osx5Bit m j) :
    osx5DecMem μ n m dv dst dummy (dst+j) = (dv : ℤ) := by
  unfold osx5DecMem
  rw [if_pos ⟨j, hj, rfl, hb⟩]

theorem osx5r_decmem_miss (μ : ℕ → ℤ) (n m dv dst dummy j : ℕ) (hj : j < n) (hb : ¬ osx5Bit m j)
    (hd : dummy ≠ dst+j) : osx5DecMem μ n m dv dst dummy (dst+j) = μ (dst+j) := by
  unfold osx5DecMem
  rw [if_neg, if_neg]
  · rintro ⟨h, -⟩; exact hd h.symm
  · rintro ⟨j', hj', h, hb'⟩
    have : j' = j := by omega
    subst this; exact hb hb'

theorem osx5r_decmem_out (μ : ℕ → ℤ) (n m dv dst dummy y : ℕ) (h1 : ∀ j < n, y ≠ dst+j)
    (h2 : y ≠ dummy) : osx5DecMem μ n m dv dst dummy y = μ y := by
  unfold osx5DecMem
  rw [if_neg, if_neg]
  · rintro ⟨h, -⟩; exact h2 h
  · rintro ⟨j', hj', h, -⟩; exact h1 j' hj' h

/-- Cell `dst+j` after `e` decodings: the first level whose mask has bit `j`, if any. -/
theorem osx5r_shmem_val (μ0 : ℕ → ℤ) (n L path priv dst dummy j E : ℕ) (hj : j < n)
    (hd : dummy ≠ dst+j)
    (hdis : ∀ d d', d < E → d' < E → osx5Bit (osx5ShMask μ0 L path priv d) j →
      osx5Bit (osx5ShMask μ0 L path priv d') j → d = d') :
    ∀ e, e ≤ E → (∀ d < e, osx5Bit (osx5ShMask μ0 L path priv d) j →
        osx5ShMem μ0 n L path priv dst dummy e (dst+j) = (d : ℤ)) ∧
      ((∀ d < e, ¬ osx5Bit (osx5ShMask μ0 L path priv d) j) →
        osx5ShMem μ0 n L path priv dst dummy e (dst+j) = μ0 (dst+j))
  | 0, _ => ⟨fun d hd' => absurd hd' (by omega), fun _ => rfl⟩
  | e+1, hE => by
    have ih := osx5r_shmem_val μ0 n L path priv dst dummy j E hj hd hdis e (by omega)
    by_cases hb : osx5Bit (osx5ShMask μ0 L path priv e) j
    · refine ⟨fun d hde hbd => ?_, fun h => absurd hb (h e (by omega))⟩
      have : d = e := hdis d e (by omega) (by omega) hbd hb
      subst this
      show osx5DecMem _ _ _ _ _ _ _ = _
      exact osx5r_decmem_hit _ _ _ _ _ _ _ hj hb
    · have hst : osx5ShMem μ0 n L path priv dst dummy (e+1) (dst+j) =
          osx5ShMem μ0 n L path priv dst dummy e (dst+j) :=
        osx5r_decmem_miss _ _ _ _ _ _ _ hj hb hd
      refine ⟨fun d hde hbd => ?_, fun h => ?_⟩
      · rw [hst]
        have : d < e := by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hde with h | h
          · exact h
          · subst h; exact absurd hbd hb
        exact ih.1 d this hbd
      · rw [hst]
        exact ih.2 fun d hde => h d (by omega)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the shell masks of a path are the masks of `U.shell`
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

theorem osx5r_hw_level {n : ℕ} (L : ℕ) (p : Hist n) (t : ℕ) (ht : t ≤ L) :
    h2q3s2aHw L p (L-t) = (h2Q3Mask (histLevel L p t) : ℤ) := by
  rcases Nat.eq_or_lt_of_le ht with rfl | hlt
  · simp [histLevel, h2q3s2a_hw_zero]
  · have e : L - t = (L-t-1)+1 := by omega
    rw [e, h2q3s2a_hw_succ L p _ (by omega)]
    simp only [histLevel, if_neg (show t ≠ L by omega)]
    congr 3; omega

/-- The shell masks, from the words of the path. -/
theorem osx5r_shmask (U : UnitSpec) (q : Word U.n) (p : Hist U.n) (hfp : U.fullPath q = some p)
    (μ0 : ℕ → ℤ) (path : ℕ) (hw : ∀ k, k < U.L+2 → μ0 (path+k) = h2q3s2aHw U.L p k)
    (d : Fin (U.L+1)) :
    osx5ShMask μ0 U.L path (h2Q3Mask (privSet q)) d.val = h2Q3Mask (U.shell q d) := by
  obtain ⟨hmem, hsub⟩ := U.fullPath_spec hfp
  have hs : U.sizes U.L ≤ U.h := U.hsize
  unfold osx5ShMask UnitSpec.shell
  rw [hfp]
  simp only
  by_cases hd : d.val < U.L
  · rw [if_pos hd, if_pos hd]
    have e1 : μ0 (path+(U.L-d.val-1)) = (h2Q3Mask (histLevel U.L p (d.val+1)) : ℤ) := by
      rw [hw _ (by omega), show U.L-d.val-1 = U.L-(d.val+1) by omega,
        osx5r_hw_level U.L p _ (by omega)]
    have e2 : μ0 (path+(U.L-d.val)) = (h2Q3Mask (histLevel U.L p d.val) : ℤ) := by
      rw [hw _ (by omega), osx5r_hw_level U.L p _ (by omega)]
    rw [e1, e2]
    have hm := U.histLevel_mono hs hmem (a := d.val) (b := d.val+1) (by omega) (by omega)
    have := h2q3s2a_mask_sdiff hm
    simp only [Int.toNat_natCast]
    omega
  · rw [if_neg hd, if_neg hd]
    have e0 : μ0 path = (h2Q3Mask p.1 : ℤ) := by
      have := hw 0 (by omega)
      rw [add_zero] at this
      rw [this, h2q3s2a_hw_zero]
    rw [e0]
    have := h2q3s2a_mask_sdiff hsub
    simp only [Int.toNat_natCast] at *
    omega

theorem osx5r_shell_disj (U : UnitSpec) (q : Word U.n) (p : Hist U.n) (hfp : U.fullPath q = some p)
    (j : Fin U.n) (d d' : Fin (U.L+1)) (h1 : j ∈ U.shell q d) (h2 : j ∈ U.shell q d') :
    d = d' := by
  obtain ⟨hmem, hsub⟩ := U.fullPath_spec hfp
  have hs : U.sizes U.L ≤ U.h := U.hsize
  have notin : ∀ d' : Fin (U.L+1), j ∈ U.shell q d' → j ∉ histLevel U.L p d'.val := by
    intro d' h
    unfold UnitSpec.shell at h
    rw [hfp] at h
    simp only at h
    by_cases hd : d'.val < U.L
    · rw [if_pos hd] at h; exact (Finset.mem_sdiff.1 h).2
    · rw [if_neg hd] at h
      have : d'.val = U.L := by omega
      rw [this, U.histLevel_top]
      exact (Finset.mem_sdiff.1 h).2
  have up : ∀ d : Fin (U.L+1), d.val < U.L → j ∈ U.shell q d → j ∈ histLevel U.L p (d.val+1) := by
    intro d hd h
    unfold UnitSpec.shell at h
    rw [hfp] at h
    simp only at h
    rw [if_pos hd] at h
    exact (Finset.mem_sdiff.1 h).1
  have key : ∀ d d' : Fin (U.L+1), d.val < d'.val → j ∈ U.shell q d → j ∈ U.shell q d' → False := by
    intro d d' hlt h1 h2
    have := up d (by omega) h1
    exact notin d' h2 (U.histLevel_mono hs hmem (a := d.val+1) (b := d'.val) (by omega) (by omega) this)
  rcases lt_trichotomy d.val d'.val with h | h | h
  · exact (key d d' h h1 h2).elim
  · exact Fin.ext h
  · exact (key d' d h h2 h1).elim

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: first-index and frame lemmas
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

theorem osx5r_first_spec (len : ℕ) (p : ℕ → Prop) : h2q3s2aFirst len p (osx5First len p) := by
  unfold osx5First h2q3s2aFirst
  by_cases h : ∃ i, i < len ∧ p i
  · rw [dif_pos h]
    refine Or.inr ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun i hi hp => ?_⟩
    exact Nat.find_min h hi ⟨by have := (Nat.find_spec h).1; omega, hp⟩
  · rw [dif_neg h]
    exact Or.inl ⟨rfl, fun i hi hp => h ⟨i, hi, hp⟩⟩

theorem osx5r_first_congr {len idx : ℕ} {p p' : ℕ → Prop} (h : h2q3s2aFirst len p idx)
    (hc : ∀ i, i < len → (p i ↔ p' i)) : h2q3s2aFirst len p' idx := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, fun i hi hp => h2 i hi ((hc i hi).2 hp)⟩
  · exact Or.inr ⟨h1, (hc idx h1).1 h2, fun i hi hp => h3 i hi ((hc i (by omega)).2 hp)⟩

theorem osx5r_first_lt {len : ℕ} {p : ℕ → Prop} : osx5First len p ≤ len := by
  rcases osx5r_first_spec len p with ⟨h, -⟩ | ⟨h, -⟩ <;> omega

theorem osx5r_shmem_frame (μ0 : ℕ → ℤ) (n L path priv dst dummy y : ℕ)
    (h1 : ∀ j < n, y ≠ dst+j) (h2 : y ≠ dummy) :
    ∀ e, osx5ShMem μ0 n L path priv dst dummy e y = μ0 y
  | 0 => rfl
  | e+1 => by
    show osx5DecMem _ _ _ _ _ _ _ = _
    rw [osx5r_decmem_out _ _ _ _ _ _ _ h1 h2]
    exact osx5r_shmem_frame μ0 n L path priv dst dummy y h1 h2 e

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the unit memory, with the find index as a parameter
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

/-- Memory after the two fills. -/
def osx5rM2 (μ : ℕ → ℤ) (ws L nmax sh : ℕ) : ℕ → ℤ := fun y =>
  if sh ≤ y ∧ y < sh+nmax then ((0 : ℕ) : ℤ)-1
  else if ws+3 ≤ y ∧ y < ws+3+(L+2) then ((1 : ℕ) : ℤ)-1 else μ y

def osx5rPath (μ : ℕ → ℤ) (ws cat L idx : ℕ) : ℕ :=
  if idx < osx5Len μ cat L then osx5Ptr μ cat L+idx*(L+2) else ws+3

/-- `osx5UnitMem` with the find index as a parameter. -/
def osx5rMem (μ : ℕ → ℤ) (n ws cat L nmax sh pre idx : ℕ) : ℕ → ℤ := fun y =>
  let path := osx5rPath μ ws cat L idx
  let g : ℕ := if idx < osx5Len μ cat L then 1 else 0
  let μ3 := osx5ShMem (osx5rM2 μ ws L nmax sh) n L path (if idx < osx5Len μ cat L then (μ ws).toNat else 0)
    sh (ws+L+5) (L+1)
  if pre ≤ y ∧ y < pre+L+1 then osx5PreVal μ3 L cat path g (y-pre) else μ3 y

theorem osx5r_unitMem_eq (μ : ℕ → ℤ) (n ws cat L nmax sh pre : ℕ) :
    osx5UnitMem μ n ws cat L nmax sh pre =
      osx5rMem μ n ws cat L nmax sh pre
        (osx5FindIdx μ (osx5Ptr μ cat L) (osx5Len μ cat L) (L+2) n (μ ws).toNat) := by
  funext y
  unfold osx5UnitMem osx5rMem osx5rPath osx5rM2
  simp only [osx5PreFn, osx5ShaFn, osx5FillFn, osx5A, List.getD_cons_zero, List.getD_cons_succ,
    decide_eq_true_eq]

theorem osx5r_m2_other (μ : ℕ → ℤ) (ws L nmax sh y : ℕ) (h1 : ¬ (sh ≤ y ∧ y < sh+nmax))
    (h2 : ¬ (ws+3 ≤ y ∧ y < ws+3+(L+2))) : osx5rM2 μ ws L nmax sh y = μ y := by
  unfold osx5rM2; rw [if_neg h1, if_neg h2]

theorem osx5r_m2_sh (μ : ℕ → ℤ) (ws L nmax sh j : ℕ) (hj : j < nmax) :
    osx5rM2 μ ws L nmax sh (sh+j) = -1 := by
  unfold osx5rM2; rw [if_pos ⟨by omega, by omega⟩]; simp

theorem osx5r_m2_ws (μ : ℕ → ℤ) (ws L nmax sh k : ℕ) (hk : k < L+2)
    (hd : sh+nmax ≤ ws+3 ∨ ws+3+(L+2) ≤ sh) : osx5rM2 μ ws L nmax sh (ws+3+k) = 0 := by
  unfold osx5rM2
  rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩]; simp

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the context of a unit and the shell cells
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

/-- The cells a unit writes (besides the header at `ws`). -/
def osx5rW (U : UnitSpec) (ws nmax sh pre y : ℕ) : Prop :=
  (ws+3 ≤ y ∧ y < ws+3+(U.L+2)) ∨ y = ws+U.L+5 ∨ (sh ≤ y ∧ y < sh+nmax) ∨
    (pre ≤ y ∧ y < pre+U.L+1)

/-- The facts a unit needs from memory: the private mask, the catalogs, the layout. -/
structure OSX5RCtx (U : UnitSpec) (q : Word U.n) (μ : ℕ → ℤ) (ws cat nmax sh pre : ℕ) : Prop where
  hn : U.n ≤ nmax
  hpr : μ ws = ((h2Q3Mask (privSet q) : ℕ) : ℤ)
  hlen : ∀ t ≤ U.L, osx5Len μ cat t = (U.catalog t).length
  hwd : ∀ t ≤ U.L, ∀ i (hi : i < (U.catalog t).length), ∀ k < U.L+2,
    μ (osx5Ptr μ cat t+i*(U.L+2)+k) = h2q3s2aHw U.L (U.catalog t)[i] k
  hro : ∀ y, (cat ≤ y ∧ y < cat+2*(U.L+1) ∨ ∃ t ≤ U.L, osx5Ptr μ cat t ≤ y ∧
    y < osx5Ptr μ cat t+(U.catalog t).length*(U.L+2)) → ¬ osx5rW U ws nmax sh pre y
  hd1 : sh+nmax ≤ pre ∨ pre+U.L+1 ≤ sh
  hd2 : ws+U.L+6 ≤ sh ∨ sh+nmax ≤ ws
  hd3 : ws+U.L+6 ≤ pre ∨ pre+U.L+1 ≤ ws

variable {U : UnitSpec} {q : Word U.n} {μ : ℕ → ℤ} {ws cat nmax sh pre : ℕ}

theorem OSX5RCtx.m2_ro (h : OSX5RCtx U q μ ws cat nmax sh pre) (y : ℕ)
    (hy : cat ≤ y ∧ y < cat+2*(U.L+1) ∨ ∃ t ≤ U.L, osx5Ptr μ cat t ≤ y ∧
      y < osx5Ptr μ cat t+(U.catalog t).length*(U.L+2)) :
    osx5rM2 μ ws U.L nmax sh y = μ y := by
  have := h.hro y hy
  unfold osx5rW at this
  exact osx5r_m2_other _ _ _ _ _ _ (by omega) (by omega)

theorem OSX5RCtx.m3_ro (h : OSX5RCtx U q μ ws cat nmax sh pre) (path priv : ℕ) (y : ℕ)
    (hy : cat ≤ y ∧ y < cat+2*(U.L+1) ∨ ∃ t ≤ U.L, osx5Ptr μ cat t ≤ y ∧
      y < osx5Ptr μ cat t+(U.catalog t).length*(U.L+2)) :
    osx5ShMem (osx5rM2 μ ws U.L nmax sh) U.n U.L path priv sh (ws+U.L+5) (U.L+1) y = μ y := by
  have := h.hro y hy
  unfold osx5rW at this
  rw [osx5r_shmem_frame _ _ _ _ _ _ _ _ (fun j hj => by have := h.hn; omega) (by omega),
    h.m2_ro y hy]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the shell cells of a unit
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

variable {U : UnitSpec} {q : Word U.n} {μ : ℕ → ℤ} {ws cat nmax sh pre : ℕ}

theorem osx5r_bit_iff (s : Finset (Fin U.n)) (j : Fin U.n) :
    osx5Bit (h2Q3Mask s) j.val ↔ j ∈ s := by
  unfold osx5Bit
  rw [h2q3s2a_mask_bit s j.val j.isLt]
  simp

/-- The cell `sh+j` after the decodings, given the masks. -/
theorem osx5r_shell_cell (μ0 : ℕ → ℤ) (path priv dst dummy : ℕ) (q : Word U.n) (p : Hist U.n)
    (hfp : U.fullPath q = some p)
    (hmask : ∀ d : Fin (U.L+1), osx5ShMask μ0 U.L path priv d.val = h2Q3Mask (U.shell q d))
    (j : Fin U.n) (hd : dummy ≠ dst+j.val) (h0 : μ0 (dst+j.val) = -1) (e : Fin (U.L+1)) :
    j ∈ U.shell q e ↔ osx5ShMem μ0 U.n U.L path priv dst dummy (U.L+1) (dst+j.val) = (e.val : ℤ) := by
  have hdis : ∀ d d', d < U.L+1 → d' < U.L+1 → osx5Bit (osx5ShMask μ0 U.L path priv d) j.val →
      osx5Bit (osx5ShMask μ0 U.L path priv d') j.val → d = d' := by
    intro d d' hd hd' b1 b2
    have e1 := hmask ⟨d, hd⟩
    have e2 := hmask ⟨d', hd'⟩
    simp only at e1 e2
    rw [e1, osx5r_bit_iff] at b1
    rw [e2, osx5r_bit_iff] at b2
    exact congrArg Fin.val (osx5r_shell_disj U q p hfp j _ _ b1 b2)
  have hv := osx5r_shmem_val μ0 U.n U.L path priv dst dummy j.val (U.L+1) j.isLt hd hdis (U.L+1) le_rfl
  have bitE : osx5Bit (osx5ShMask μ0 U.L path priv e.val) j.val ↔ j ∈ U.shell q e := by
    rw [hmask e, osx5r_bit_iff]
  constructor
  · intro h
    exact hv.1 e.val e.isLt (bitE.2 h)
  · intro h
    by_contra hn
    by_cases hex : ∃ d < U.L+1, osx5Bit (osx5ShMask μ0 U.L path priv d) j.val
    · obtain ⟨d, hd1, hb⟩ := hex
      have := hv.1 d hd1 hb
      rw [this] at h
      have : d = e.val := by exact_mod_cast h
      subst this
      exact hn (bitE.1 hb)
    · push_neg at hex
      rw [hv.2 hex, h0] at h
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
# shells X5, `req`: the shell cells of a unit
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

variable {U : UnitSpec} {q : Word U.n} {μ : ℕ → ℤ} {ws cat nmax sh pre : ℕ}

theorem OSX5RCtx.shell_cells (h : OSX5RCtx U q μ ws cat nmax sh pre) (idx : ℕ)
    (hF : h2q3s2aFirst (U.catalog U.L).length
      (h2q3s2aFp U.n (h2Q3Mask (privSet q)) (h2q3s2aMs U)) idx)
    (j : Fin U.n) (e : Fin (U.L+1)) :
    j ∈ U.shell q e ↔ osx5rMem μ U.n ws cat U.L nmax sh pre idx (sh+j.val) = (e.val : ℤ) := by
  have hn := h.hn
  have hj := j.isLt
  have hlenL := h.hlen U.L le_rfl
  have hpre : ¬ (pre ≤ sh+j.val ∧ sh+j.val < pre+U.L+1) := by
    have := h.hd1; omega
  have hdum : ws+U.L+5 ≠ sh+j.val := by have := h.hd2; omega
  have hm2 : osx5rM2 μ ws U.L nmax sh (sh+j.val) = -1 := osx5r_m2_sh _ _ _ _ _ _ (by omega)
  unfold osx5rMem
  simp only [if_neg hpre]
  by_cases hlt : idx < (U.catalog U.L).length
  · have hfp := (h2q3s2a_fullPath_of_first U q idx hF).2 hlt
    have hlt' : idx < osx5Len μ cat U.L := by rw [hlenL]; exact hlt
    simp only [if_pos hlt']
    have hpt : (μ ws).toNat = h2Q3Mask (privSet q) := by rw [h.hpr]; simp
    refine osx5r_shell_cell _ _ _ _ _ q _ hfp (fun d => ?_) j hdum hm2 e
    have hP : osx5rPath μ ws cat U.L idx = osx5Ptr μ cat U.L+idx*(U.L+2) := by
      unfold osx5rPath; rw [if_pos hlt']
    rw [hpt]
    refine osx5r_shmask U q _ hfp _ _ (fun k hk => ?_) d
    have hc : osx5Ptr μ cat U.L+idx*(U.L+2)+k < osx5Ptr μ cat U.L+(U.catalog U.L).length*(U.L+2) := by
      exact h2q3s2a_cell_lt (c := osx5Ptr μ cat U.L) (top := osx5Ptr μ cat U.L+(U.catalog U.L).length*(U.L+2))
        hlt hk (by rw [Nat.mul_comm])
    rw [hP, h.m2_ro _ (Or.inr ⟨U.L, le_rfl, by omega, hc⟩)]
    exact h.hwd U.L le_rfl idx hlt k hk
  · have hidx : idx = (U.catalog U.L).length := by
      rcases hF with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact h1
      · exact absurd h1 hlt
    have hfp := (h2q3s2a_fullPath_of_first U q idx hF).1 hidx
    have hlt' : ¬ idx < osx5Len μ cat U.L := by rw [hlenL]; exact hlt
    simp only [if_neg hlt']
    have hshell : U.shell q e = ∅ := by unfold UnitSpec.shell; rw [hfp]
    rw [hshell]
    have hd2 := h.hd2
    have hz : ∀ k, k < U.L+2 → osx5rM2 μ ws U.L nmax sh (ws+3+k) = 0 := fun k hk =>
      osx5r_m2_ws _ _ _ _ _ _ hk (by omega)
    have hmz : ∀ d, osx5ShMask (osx5rM2 μ ws U.L nmax sh) U.L (osx5rPath μ ws cat U.L idx) 0 d = 0 := by
      intro d
      have hP : osx5rPath μ ws cat U.L idx = ws+3 := by unfold osx5rPath; rw [if_neg hlt']
      rw [hP]
      unfold osx5ShMask
      by_cases hd : d < U.L
      · rw [if_pos hd, hz (U.L-d-1) (by omega), hz (U.L-d) (by omega)]
        simp
      · rw [if_neg hd]
        have := hz 0 (by omega)
        simp only [add_zero] at this
        rw [this]; simp
    have hv := osx5r_shmem_val (osx5rM2 μ ws U.L nmax sh) U.n U.L (osx5rPath μ ws cat U.L idx) 0 sh
      (ws+U.L+5) j.val (U.L+1) hj hdum (fun d d' _ _ b1 b2 => by
        rw [hmz] at b1; simp [osx5Bit] at b1) (U.L+1) le_rfl
    rw [hv.2 (fun d _ hb => by rw [hmz] at hb; simp [osx5Bit] at hb), hm2]
    simp only [Finset.notMem_empty, false_iff]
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
# shells X5, `req`: the prefix cells of a unit
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

variable {U : UnitSpec} {q : Word U.n} {μ : ℕ → ℤ} {ws cat nmax sh pre : ℕ}

theorem OSX5RCtx.pre_cells (h : OSX5RCtx U q μ ws cat nmax sh pre) (idx : ℕ)
    (hF : h2q3s2aFirst (U.catalog U.L).length
      (h2q3s2aFp U.n (h2Q3Mask (privSet q)) (h2q3s2aMs U)) idx)
    (t : Fin (U.L+1)) :
    osx5rMem μ U.n ws cat U.L nmax sh pre idx (pre+t.val) = h2Q3Prefix U t.val q := by
  have ht := t.isLt
  have hlenL := h.hlen U.L le_rfl
  unfold osx5rMem
  simp only
  rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
  set μ3 := osx5ShMem (osx5rM2 μ ws U.L nmax sh) U.n U.L (osx5rPath μ ws cat U.L idx)
    (if idx < osx5Len μ cat U.L then (μ ws).toNat else 0) sh (ws+U.L+5) (U.L+1) with hμ3
  have hm3 : ∀ y, (cat ≤ y ∧ y < cat+2*(U.L+1) ∨ ∃ t ≤ U.L, osx5Ptr μ cat t ≤ y ∧
      y < osx5Ptr μ cat t+(U.catalog t).length*(U.L+2)) → μ3 y = μ y := fun y hy =>
    h.m3_ro _ _ y hy
  have hptr : osx5Ptr μ3 cat t.val = osx5Ptr μ cat t.val := by
    unfold osx5Ptr; rw [hm3 (cat+2*t.val) (Or.inl ⟨by omega, by omega⟩)]
  have hln : osx5Len μ3 cat t.val = osx5Len μ cat t.val := by
    unfold osx5Len; rw [hm3 (cat+2*t.val+1) (Or.inl ⟨by omega, by omega⟩)]
  by_cases hlt : idx < (U.catalog U.L).length
  · have hfp := (h2q3s2a_fullPath_of_first U q idx hF).2 hlt
    have hlt' : idx < osx5Len μ cat U.L := by rw [hlenL]; exact hlt
    have hP : osx5rPath μ ws cat U.L idx = osx5Ptr μ cat U.L+idx*(U.L+2) := by
      unfold osx5rPath; rw [if_pos hlt']
    simp only [if_pos hlt'] at hμ3 ⊢
    have hlt1 := h.hlen t.val (by omega)
    let A : UnitAct U := ⟨t.val, by omega, fun _ => 0, fun _ _ => rfl⟩
    have hcell : ∀ i k, i < (U.catalog U.L).length → k < U.L+2 →
        osx5Ptr μ cat U.L+i*(U.L+2)+k < osx5Ptr μ cat U.L+(U.catalog U.L).length*(U.L+2) :=
      fun i k hi hk => h2q3s2a_cell_lt (c := osx5Ptr μ cat U.L)
        (top := osx5Ptr μ cat U.L+(U.catalog U.L).length*(U.L+2)) hi hk (by rw [Nat.mul_comm])
    have hcell2 : ∀ i k, i < (U.catalog t.val).length → k < U.L+2 →
        osx5Ptr μ cat t.val+i*(U.L+2)+k < osx5Ptr μ cat t.val+(U.catalog t.val).length*(U.L+2) :=
      fun i k hi hk => h2q3s2a_cell_lt (c := osx5Ptr μ cat t.val)
        (top := osx5Ptr μ cat t.val+(U.catalog t.val).length*(U.L+2)) hi hk (by rw [Nat.mul_comm])
    have hz : ∀ k, k ≤ U.L → μ (osx5rPath μ ws cat U.L idx+k) =
        h2q3s2aHw U.L (U.catalog U.L)[idx] k := fun k hk => by
      rw [hP]; exact h.hwd U.L le_rfl idx hlt k (by omega)
    have hpj := osx5r_first_spec (osx5Len μ3 cat t.val)
      (fun i => ∀ k < t.val+1, μ3 (osx5Ptr μ3 cat t.val+i*(U.L+2)+k) =
        μ3 (osx5rPath μ ws cat U.L idx+(U.L-t.val)+k))
    rw [hln, hlt1] at hpj
    have hF2 : h2q3s2aFirst (U.catalog A.j).length (h2q3s2aPp μ (osx5Ptr μ cat t.val) (U.L+2) A.j
        (osx5rPath μ ws cat U.L idx+(U.L-A.j)))
        (osx5First (U.catalog t.val).length (fun i => ∀ k < t.val+1,
          μ3 (osx5Ptr μ3 cat t.val+i*(U.L+2)+k) =
            μ3 (osx5rPath μ ws cat U.L idx+(U.L-t.val)+k))) := by
      refine osx5r_first_congr hpj (fun i hi => ?_)
      unfold h2q3s2aPp
      rw [hptr]
      refine forall_congr' fun k => imp_congr_right fun hk => ?_
      rw [hm3 _ (Or.inr ⟨t.val, by omega, by omega, hcell2 i k hi (by omega)⟩),
        hm3 _ (Or.inr ⟨U.L, le_rfl, by omega, ?_⟩)]
      · rw [hP, show osx5Ptr μ cat U.L+idx*(U.L+2)+(U.L-t.val)+k =
          osx5Ptr μ cat U.L+idx*(U.L+2)+(U.L-t.val+k) by ring]
        exact hcell idx _ hlt (by omega)
    have key := h2q3s2a_prefix_of_first U A q idx hlt hfp μ (osx5Ptr μ cat t.val)
      (osx5rPath μ ws cat U.L idx) _ (fun i hi k hk => h.hwd t.val (by omega) i hi k (by omega)) hz hF2
    unfold osx5PreVal
    rw [hptr, hln, hlt1]
    have hpi : h2Q3Prefix U t.val q = (match A.prefixIdx q with | none => (-1 : ℤ) | some p => (p.val : ℤ)) := by
      unfold h2Q3Prefix UnitAct.prefixIdx
      rw [hfp, Option.bind_some]
      rcases hx : List.finIdxOf? (histTrunc U.L t.val (U.catalog U.L)[idx]) (U.catalog t.val) with _ | k
      · simp [hx, A]
      · simp [hx, A]
    rw [hpi]
    refine Eq.trans ?_ key.symm
    unfold osx5ScanIdx
    simp only [one_mul, hptr, hln, hlt1]
    rfl
  · have hidx : idx = (U.catalog U.L).length := by
      rcases hF with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact h1
      · exact absurd h1 hlt
    have hfp := (h2q3s2a_fullPath_of_first U q idx hF).1 hidx
    have hlt' : ¬ idx < osx5Len μ cat U.L := by rw [hlenL]; exact hlt
    simp only [if_neg hlt', mul_zero] at hμ3 ⊢
    unfold osx5PreVal h2Q3Prefix
    rw [hfp]
    simp only [zero_mul]
    have := osx5r_first_lt (len := 0) (p := fun i => ∀ k < t.val+1,
      μ3 (osx5Ptr μ3 cat t.val+i*(U.L+2)+k) = μ3 (osx5rPath μ ws cat U.L idx+(U.L-t.val)+k))
    unfold osx5ScanIdx
    rw [show osx5First 0 _ = 0 by omega]
    simp

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the frame of a unit
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

variable {U : UnitSpec} {q : Word U.n} {μ : ℕ → ℤ} {ws cat nmax sh pre : ℕ}

theorem osx5r_mem_frame (hn : U.n ≤ nmax) (n ws cat L nmax sh pre idx y : ℕ) (hnn : n ≤ nmax)
    (h1 : ¬ (ws+3 ≤ y ∧ y < ws+3+(L+2))) (h2 : y ≠ ws+L+5) (h3 : ¬ (sh ≤ y ∧ y < sh+nmax))
    (h4 : ¬ (pre ≤ y ∧ y < pre+L+1)) (μ : ℕ → ℤ) :
    osx5rMem μ n ws cat L nmax sh pre idx y = μ y := by
  unfold osx5rMem
  simp only
  rw [if_neg (by omega), osx5r_shmem_frame _ _ _ _ _ _ _ _ (fun j hj => by omega) h2,
    osx5r_m2_other _ _ _ _ _ _ h3 h1]

theorem OSX5RCtx.catMono (h : OSX5RCtx U q μ ws cat nmax sh pre) : osx5CatMono μ cat U.L := by
  intro i hi e he
  have hlenL := h.hlen U.L le_rfl
  rw [hlenL] at hi
  have hs : U.sizes U.L ≤ U.h := U.hsize
  have hmem : (U.catalog U.L)[i] ∈ U.catalog U.L := List.getElem_mem hi
  have w1 := h.hwd U.L le_rfl i hi (U.L-e) (by omega)
  have w2 := h.hwd U.L le_rfl i hi (U.L-e-1) (by omega)
  rw [w1, w2, osx5r_hw_level U.L _ e (by omega),
    show U.L-e-1 = U.L-(e+1) by omega, osx5r_hw_level U.L _ (e+1) (by omega)]
  have hm := U.histLevel_mono hs hmem (a := e) (b := e+1) (by omega) (by omega)
  have := h2q3s2a_mask_sdiff hm
  exact_mod_cast (by omega : h2Q3Mask (histLevel U.L (U.catalog U.L)[i] e) ≤
    h2Q3Mask (histLevel U.L (U.catalog U.L)[i] (e+1)))

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the catalog facts of one unit, read from memory
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

/-- The catalog of one unit at `catF`, below `e` (`H2Q3OCatAt` for one `(τ,f)`). -/
structure OSX5RU (live : Set ℤ) (mem : ℕ → ℤ) (U : UnitSpec) (catF e : ℕ) : Prop where
  hE : catF+2*(U.L+1) ≤ e
  hIdx : oracleLightDenseSpan live catF (2*(U.L+1))
  cats : ∀ t : Fin (U.L+1), ∃ ptr : ℕ,
    Seg mem (catF+2*t.val) [(ptr : ℤ), ((U.catalog t.val).length : ℤ)] ∧
    Seg mem ptr ((U.catalog t.val).flatMap (h2Q3HistWords U.L)) ∧
    ptr+(U.L+2)*(U.catalog t.val).length ≤ e ∧
    oracleLightDenseSpan live ptr ((U.L+2)*(U.catalog t.val).length)

variable {live : Set ℤ} {mem : ℕ → ℤ} {U : UnitSpec} {catF e : ℕ}

theorem OSX5RU.read (h : OSX5RU live mem U catF e) (t : ℕ) (ht : t ≤ U.L) :
    osx5Len mem catF t = (U.catalog t).length ∧ osx5Ptr mem catF t+(U.catalog t).length*(U.L+2) ≤ e ∧
    (∀ i (hi : i < (U.catalog t).length), ∀ k < U.L+2,
      mem (osx5Ptr mem catF t+i*(U.L+2)+k) = h2q3s2aHw U.L (U.catalog t)[i] k) ∧
    oracleLightDenseSpan live (osx5Ptr mem catF t) ((U.L+2)*(U.catalog t).length) := by
  obtain ⟨ptr, hs1, hs2, hs3, hs4⟩ := h.cats ⟨t, by omega⟩
  have e0 : mem (catF+2*t) = (ptr : ℤ) := by
    have := hs1 0 (by simp); simpa using this
  have e1 : mem (catF+2*t+1) = ((U.catalog t).length : ℤ) := by
    have := hs1 1 (by simp); simpa using this
  have hp : osx5Ptr mem catF t = ptr := by unfold osx5Ptr; rw [e0]; simp
  have hl : osx5Len mem catF t = (U.catalog t).length := by
    unfold osx5Len; rw [e1]; simp
  refine ⟨hl, by rw [hp]; linarith [hs3, Nat.mul_comm (U.L+2) (U.catalog t).length], fun i hi k hk => ?_, by
    rw [hp]; exact hs4⟩
  rw [hp]
  exact h2q3s2a_cat_get U.L mem ptr _ hs2 i hi k hk

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the unit context from the catalog facts
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

variable {live : Set ℤ} {mem μ : ℕ → ℤ} {U : UnitSpec} {q : Word U.n} {catF e ws nmax shS preS : ℕ}

theorem OSX5RU.ptr_eq (h : OSX5RU live mem U catF e) (hμ : ∀ y < e, μ y = mem y) (t : ℕ)
    (ht : t ≤ U.L) : osx5Ptr μ catF t = osx5Ptr mem catF t ∧ osx5Len μ catF t = osx5Len mem catF t := by
  have := h.hE
  unfold osx5Ptr osx5Len
  rw [hμ _ (by omega), hμ _ (by omega)]
  exact ⟨rfl, rfl⟩

theorem OSX5RU.ctx (h : OSX5RU live mem U catF e) (hμ : ∀ y < e, μ y = mem y)
    (hn : U.n ≤ nmax) (hpr : μ ws = ((h2Q3Mask (privSet q) : ℕ) : ℤ))
    (l1 : e ≤ shS) (l2 : shS+nmax ≤ preS) (l3 : preS+U.L+1 ≤ ws) :
    OSX5RCtx U q μ ws catF nmax shS preS := by
  have hE := h.hE
  refine ⟨hn, hpr, fun t ht => ?_, fun t ht i hi k hk => ?_, fun y hy => ?_, Or.inl l2, ?_, ?_⟩
  · rw [(h.ptr_eq hμ t ht).2]; exact (h.read t ht).1
  · rw [(h.ptr_eq hμ t ht).1]
    obtain ⟨r1, r2, r3, -⟩ := h.read t ht
    rw [hμ _ ?_, r3 i hi k hk]
    have := h2q3s2a_cell_lt (c := osx5Ptr mem catF t) (top := osx5Ptr mem catF t+(U.catalog t).length*(U.L+2))
      hi hk (by rw [Nat.mul_comm])
    omega
  · unfold osx5rW
    rcases hy with hy | ⟨t, ht, hy1, hy2⟩
    · omega
    · rw [(h.ptr_eq hμ t ht).1] at hy1 hy2
      have := (h.read t ht).2.1
      omega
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
# shells X5, `req`: the hypothesis of the `unit` leaf
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

variable {live : Set ℤ} {mem μ : ℕ → ℤ} {U : UnitSpec} {q : Word U.n} {catF e ws nmax shS preS : ℕ}

theorem osx5r_hw_bound {n : ℕ} (L : ℕ) (p : Hist n) (k : ℕ) (hk : k < L+2) :
    0 ≤ h2q3s2aHw L p k ∧ h2q3s2aHw L p k ≤ ((2^n - 1 : ℕ) : ℤ) := by
  have hm : ∀ s : Finset (Fin n), 0 ≤ ((h2Q3Mask s : ℕ) : ℤ) ∧ ((h2Q3Mask s : ℕ) : ℤ) ≤ ((2^n-1 : ℕ) : ℤ) := by
    intro s
    have := h2q3s2a_mask_lt s
    refine ⟨by positivity, ?_⟩
    exact_mod_cast (by omega : h2Q3Mask s ≤ 2^n-1)
  rcases k with _ | j
  · rw [h2q3s2a_hw_zero]; exact hm _
  · rw [h2q3s2a_hw_succ L p j (by omega)]; exact hm _

theorem OSX5RU.idx_val (h : OSX5RU live mem U catF e) (i : ℕ) (hi : i < 2*(U.L+1)) :
    ∃ v : ℕ, mem (catF+i) = (v : ℤ) ∧ v ≤ e := by
  obtain ⟨t, rfl | rfl⟩ : ∃ t, i = 2*t ∨ i = 2*t+1 := ⟨i/2, by omega⟩
  · obtain ⟨ptr, hs1, hs2, hs3, hs4⟩ := h.cats ⟨t, by omega⟩
    refine ⟨ptr, by simpa using hs1 0 (by simp), by nlinarith [Nat.zero_le ((U.L+2)*(U.catalog t).length)]⟩
  · obtain ⟨ptr, hs1, hs2, hs3, hs4⟩ := h.cats ⟨t, by omega⟩
    refine ⟨(U.catalog t).length, by simpa [add_assoc] using hs1 1 (by simp), ?_⟩
    nlinarith [Nat.zero_le ptr, Nat.mul_le_mul_right (U.catalog t).length (show 1 ≤ U.L+2 by omega)]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the `unit` hypothesis holds
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

variable {live : Set ℤ} {mem μ : ℕ → ℤ} {U : UnitSpec} {q : Word U.n} {catF e ws nmax shS preS : ℕ}

theorem OSX5RU.unitHyp {lim : Limits} {d : ℕ} {r : Set ℤ} (h : OSX5RU live mem U catF e)
    (hs : Std lim) (hd : d+3 ≤ lim.depth) (hμ : ∀ y < e, μ y = mem y) (hr : live ⊆ r)
    (hctx : OSX5RCtx U q μ ws catF nmax shS preS) (hws : osx5Rd lim μ r ws 3 (2^U.n))
    (hw2 : μ (ws+2) = ((2^U.n : ℕ) : ℤ)) (hw0 : μ ws < ((2^U.n : ℕ) : ℤ)) (hn : U.n ≤ nmax)
    (l1 : e ≤ shS) (l2 : shS+nmax ≤ preS) (l3 : preS+U.L+1 ≤ ws)
    (hsp : ws+U.L+6 ≤ lim.space) (hsp2 : shS+nmax ≤ lim.space) (hsp3 : preS+U.L+1 ≤ lim.space)
    (hword : ((2^U.n*2+U.n+nmax+U.L+16 : ℕ) : ℤ) ≤ lim.word) :
    osx5UnitFn.hyp lim d [U.n, ws, catF, U.L, nmax, shS, preS] μ r := by
  have hE := h.hE
  have hS1 := hs.1
  simp only [osx5UnitFn, osx5A, List.getD_cons_zero, List.getD_cons_succ]
  refine ⟨hd, hn, hws, hw2, ?_, hsp, hsp2, hsp3, ?_, hctx.catMono, Or.inr (by omega),
    Or.inr (by omega), Or.inl l2, fun t ht => ?_, hword⟩
  · exact_mod_cast hw0
  · refine ⟨?_, fun t ht => ?_⟩
    · intro i hi
      obtain ⟨v, hv, hve⟩ := h.idx_val i hi
      refine ⟨by omega, ?_, by rw [hμ _ (by omega), hv]; positivity, ?_⟩
      · exact hr (by simpa using h.hIdx i (by omega) (by omega))
      · rw [hμ _ (by omega), hv]
        have : (v : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : v ≤ lim.space)) hS1
        omega
    · obtain ⟨r1, r2, r3, r4⟩ := h.read t ht
      rw [(h.ptr_eq hμ t ht).2, (h.ptr_eq hμ t ht).1, r1] at *
      refine ⟨?_, fun i hi k hk => ?_⟩
      · have := h2Q3S_cat_len U t ht
        exact this
      · have hc := h2q3s2a_cell_lt (c := osx5Ptr mem catF t) (top := osx5Ptr mem catF t+(U.catalog t).length*(U.L+2))
          hi hk (by rw [Nat.mul_comm])
        refine ⟨by omega, ?_, ?_, ?_⟩
        · have hlt : i*(U.L+2)+k < (U.L+2)*(U.catalog t).length := by
            have h' := h2q3s2a_cell_lt (c := 0) (LL := U.L+2) hi hk (le_refl _)
            simp only [zero_add] at h'
            exact h'
          have := r4 ((i*(U.L+2)+k : ℕ) : ℤ) (by positivity) (by exact_mod_cast hlt)
          apply hr
          rw [show ((osx5Ptr mem catF t + i*(U.L+2) + k : ℕ) : ℤ) =
            (osx5Ptr mem catF t : ℤ) + ((i*(U.L+2)+k : ℕ) : ℤ) by push_cast; ring]
          exact this
        · rw [hμ _ (by omega), r3 i hi k hk]
          exact (osx5r_hw_bound U.L _ k hk).1
        · rw [hμ _ (by omega), r3 i hi k hk]
          exact (osx5r_hw_bound U.L _ k hk).2
  · obtain ⟨r1, r2, r3, r4⟩ := h.read t ht
    rw [(h.ptr_eq hμ t ht).2, (h.ptr_eq hμ t ht).1, r1]
    refine ⟨Or.inr (by omega), Or.inr (by omega), Or.inr (by omega), Or.inr (by omega),
      Or.inr (by omega), Or.inr (by omega)⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: what the `unit` memory holds
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

variable {μ : ℕ → ℤ} {U : UnitSpec} {q : Word U.n} {cat ws nmax sh pre : ℕ}

theorem OSX5RCtx.find_first (h : OSX5RCtx U q μ ws cat nmax sh pre) :
    h2q3s2aFirst (U.catalog U.L).length (h2q3s2aFp U.n (h2Q3Mask (privSet q)) (h2q3s2aMs U))
      (osx5FindIdx μ (osx5Ptr μ cat U.L) (osx5Len μ cat U.L) (U.L+2) U.n (μ ws).toNat) := by
  have hl := h.hlen U.L le_rfl
  unfold osx5FindIdx
  rw [hl]
  have hpt : (μ ws).toNat = h2Q3Mask (privSet q) := by rw [h.hpr]; simp
  rw [hpt]
  refine osx5r_first_congr (osx5r_first_spec _ _) (fun i hi => ?_)
  have hw := h.hwd U.L le_rfl i hi 0 (by omega)
  rw [add_zero, h2q3s2a_hw_zero] at hw
  have : (μ (osx5Ptr μ cat U.L+i*(U.L+2))).toNat = h2q3s2aMs U i := by
    rw [hw]; unfold h2q3s2aMs; rw [dif_pos hi]; simp
  unfold osx5Sub h2q3s2aFp
  rw [this]

theorem OSX5RCtx.unit_sem (h : OSX5RCtx U q μ ws cat nmax sh pre) :
    (∀ (j : Fin U.n) (e : Fin (U.L+1)), j ∈ U.shell q e ↔
      osx5UnitMem μ U.n ws cat U.L nmax sh pre (sh+j.val) = (e.val : ℤ)) ∧
    (∀ t : Fin (U.L+1), osx5UnitMem μ U.n ws cat U.L nmax sh pre (pre+t.val) = h2Q3Prefix U t.val q) ∧
    (∀ y, ¬ (ws+3 ≤ y ∧ y < ws+3+(U.L+2)) → y ≠ ws+U.L+5 → ¬ (sh ≤ y ∧ y < sh+nmax) →
      ¬ (pre ≤ y ∧ y < pre+U.L+1) → osx5UnitMem μ U.n ws cat U.L nmax sh pre y = μ y) := by
  rw [osx5r_unitMem_eq]
  have hF := h.find_first
  refine ⟨fun j e => h.shell_cells _ hF j e, fun t => h.pre_cells _ hF t, fun y h1 h2 h3 h4 => ?_⟩
  exact osx5r_mem_frame h.hn _ _ _ _ _ _ _ _ _ h.hn h1 h2 h3 h4 μ

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the world of the loop over units, and the loop state
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

/-- The loop parameters. -/
structure OSX5RP where
  S : ℕ
  rowA : ℕ
  qwA : ℕ
  F : ℕ
  L : ℕ
  nmax : ℕ
  ws : ℕ
  cat : ℕ
  sh : ℕ
  pre : ℕ
  z : ℕ
  τ : ℕ

namespace OSX5RP
variable (p : OSX5RP)
def catF (f : ℕ) : ℕ := p.cat+(p.τ*p.F+f)*(p.L+1)*2
def shS (f : ℕ) : ℕ := p.sh+(p.z*p.F+f)*p.nmax
def preS (f : ℕ) : ℕ := p.pre+(p.z*p.F+f)*(p.L+1)
def rowArgs (f : ℕ) : List ℕ := [p.S, p.rowA, p.qwA, f, p.ws]
def unitArgs (n f : ℕ) : List ℕ := [n, p.ws, p.catF f, p.L, p.nmax, p.shS f, p.preS f]

/-- One unit step. -/
def step (f : ℕ) (s : (ℕ → ℤ) × Set ℤ) : (ℕ → ℤ) × Set ℤ :=
  let n := osx5RowFn.O (p.rowArgs f) s.1
  (osx5UnitFn.M (p.unitArgs n f) (osx5RowFn.M (p.rowArgs f) s.1),
    osx5UnitFn.R (p.unitArgs n f) (osx5RowFn.R (p.rowArgs f) s.2))

def run (s0 : (ℕ → ℤ) × Set ℤ) : ℕ → (ℕ → ℤ) × Set ℤ
  | 0 => s0
  | j+1 => step p j (run s0 j)

end OSX5RP

/-- Facts about memory, below `e ≤ sh`, for the units of one request. -/
structure OSX5RW (p : OSX5RP) (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ) (T R e : ℕ)
    (U : Fin p.F → UnitSpec) (q : ∀ f, Word (U f).n) : Prop where
  std : Std lim
  hF0 : 0 < p.F
  hFS : p.F ≤ p.S
  hzR : p.z < R
  hτT : p.τ < T
  hsp : p.ws+4*(p.S+p.L+2) ≤ lim.space
  lay1 : p.cat+T*p.F*(p.L+1)*2 ≤ e
  lay2 : e ≤ p.sh
  lay3 : p.sh+R*p.F*p.nmax ≤ p.pre
  lay4 : p.pre+R*p.F*(p.L+1) ≤ p.ws
  rowB : p.rowA+p.S ≤ p.sh
  qwB : p.qwA+p.S ≤ p.sh
  rowD : osx5Rd lim mem live p.rowA p.S (p.S+4)
  qwD : osx5Rd lim mem live p.qwA p.S (p.S+4)
  hUL : ∀ f, (U f).L = p.L
  hUn : ∀ f, (U f).n ≤ p.S ∧ (U f).n ≤ p.nmax
  rowSem : ∀ f : Fin p.F, osx5Row mem p.rowA p.qwA f.val p.S =
    ((U f).n, h2Q3Mask (privSet (q f)))
  catU : ∀ f : Fin p.F, OSX5RU live mem (U f) (p.catF f.val) e
  wordR : ((2^p.S*2+p.S+16 : ℕ) : ℤ) ≤ lim.word
  wordU : ∀ f, ((2^(U f).n*2+(U f).n+p.nmax+p.L+16 : ℕ) : ℤ) ≤ lim.word

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the unit lemmas with the depth `L` as a variable
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

variable {live : Set ℤ} {mem μ : ℕ → ℤ} {U : UnitSpec} {q : Word U.n} {catF e ws nmax shS preS L : ℕ}

theorem OSX5RU.unitHyp' {lim : Limits} {d : ℕ} {r : Set ℤ} (h : OSX5RU live mem U catF e)
    (hL : U.L = L)
    (hs : Std lim) (hd : d+3 ≤ lim.depth) (hμ : ∀ y < e, μ y = mem y) (hr : live ⊆ r)
    (hctx : OSX5RCtx U q μ ws catF nmax shS preS) (hws : osx5Rd lim μ r ws 3 (2^U.n))
    (hw2 : μ (ws+2) = ((2^U.n : ℕ) : ℤ)) (hw0 : μ ws < ((2^U.n : ℕ) : ℤ)) (hn : U.n ≤ nmax)
    (l1 : e ≤ shS) (l2 : shS+nmax ≤ preS) (l3 : preS+L+1 ≤ ws)
    (hsp : ws+L+6 ≤ lim.space) (hsp2 : shS+nmax ≤ lim.space) (hsp3 : preS+L+1 ≤ lim.space)
    (hword : ((2^U.n*2+U.n+nmax+L+16 : ℕ) : ℤ) ≤ lim.word) :
    osx5UnitFn.hyp lim d [U.n, ws, catF, L, nmax, shS, preS] μ r := by
  subst hL
  exact h.unitHyp hs hd hμ hr hctx hws hw2 hw0 hn l1 l2 l3 hsp hsp2 hsp3 hword

theorem OSX5RCtx.unit_sem' (h : OSX5RCtx U q μ ws catF nmax shS preS) (hL : U.L = L) :
    (∀ (j : Fin U.n) (e : Fin (U.L+1)), j ∈ U.shell q e ↔
      osx5UnitMem μ U.n ws catF L nmax shS preS (shS+j.val) = (e.val : ℤ)) ∧
    (∀ t : Fin (U.L+1), osx5UnitMem μ U.n ws catF L nmax shS preS (preS+t.val) =
      h2Q3Prefix U t.val q) ∧
    (∀ y, ¬ (ws+3 ≤ y ∧ y < ws+3+(L+2)) → y ≠ ws+L+5 → ¬ (shS ≤ y ∧ y < shS+nmax) →
      ¬ (preS ≤ y ∧ y < preS+L+1) → osx5UnitMem μ U.n ws catF L nmax shS preS y = μ y) := by
  subst hL
  exact h.unit_sem

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the loop invariant and the row step
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

theorem osx5r_row_congr (μ μ' : ℕ → ℤ) (row qw f : ℕ) : ∀ m,
    (∀ i < m, μ (row+i) = μ' (row+i) ∧ μ (qw+i) = μ' (qw+i)) →
    osx5Row μ row qw f m = osx5Row μ' row qw f m
  | 0, _ => rfl
  | m+1, h => by
    have ih := osx5r_row_congr μ μ' row qw f m (fun i hi => h i (by omega))
    obtain ⟨h1, h2⟩ := h m (by omega)
    simp only [osx5Row, ih, h1, h2]

/-- The loop invariant after `j` units. -/
def OSX5RInv (p : OSX5RP) (mem : ℕ → ℤ) (live : Set ℤ) (U : Fin p.F → UnitSpec)
    (q : ∀ f, Word (U f).n) (j : ℕ) (s : (ℕ → ℤ) × Set ℤ) : Prop :=
  (∀ y, ¬ (p.ws ≤ y ∧ y < p.ws+p.L+6) → ¬ (p.shS 0 ≤ y ∧ y < p.shS 0+j*p.nmax) →
    ¬ (p.preS 0 ≤ y ∧ y < p.preS 0+j*(p.L+1)) → s.1 y = mem y) ∧
  live ⊆ s.2 ∧
  ∀ f (hf : f < p.F), f < j →
    (∀ i < p.nmax, ((p.shS f+i : ℕ) : ℤ) ∈ s.2) ∧ (∀ i < p.L+1, ((p.preS f+i : ℕ) : ℤ) ∈ s.2) ∧
    (∀ (jj : Fin (U ⟨f, hf⟩).n) (e : Fin ((U ⟨f, hf⟩).L+1)), jj ∈ (U ⟨f, hf⟩).shell (q ⟨f, hf⟩) e ↔
      s.1 (p.shS f+jj.val) = (e.val : ℤ)) ∧
    ∀ t : Fin ((U ⟨f, hf⟩).L+1), s.1 (p.preS f+t.val) =
      h2Q3Prefix (U ⟨f, hf⟩) t.val (q ⟨f, hf⟩)

variable {p : OSX5RP} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {T R e : ℕ}
  {U : Fin p.F → UnitSpec} {q : ∀ f, Word (U f).n}

theorem OSX5RW.shS_ge (W : OSX5RW p lim mem live T R e U q) (f : ℕ) : p.sh ≤ p.shS f := by
  unfold OSX5RP.shS; omega

theorem OSX5RW.shS_le (W : OSX5RW p lim mem live T R e U q) (f : ℕ) (hf : f < p.F) :
    p.shS f+p.nmax ≤ p.pre := by
  have := W.lay3
  unfold OSX5RP.shS
  have h1 : (p.z*p.F+f+1)*p.nmax ≤ R*p.F*p.nmax := by
    apply Nat.mul_le_mul_right
    have : (p.z+1)*p.F ≤ R*p.F := Nat.mul_le_mul_right _ W.hzR
    nlinarith
  nlinarith

theorem OSX5RW.preS_le (W : OSX5RW p lim mem live T R e U q) (f : ℕ) (hf : f < p.F) :
    p.preS f+(p.L+1) ≤ p.ws := by
  have := W.lay4
  unfold OSX5RP.preS
  have h1 : (p.z*p.F+f+1)*(p.L+1) ≤ R*p.F*(p.L+1) := by
    apply Nat.mul_le_mul_right
    have : (p.z+1)*p.F ≤ R*p.F := Nat.mul_le_mul_right _ W.hzR
    nlinarith
  nlinarith

theorem OSX5RW.preS_ge (W : OSX5RW p lim mem live T R e U q) (f : ℕ) : p.pre ≤ p.preS f := by
  unfold OSX5RP.preS; omega

theorem OSX5RW.low (W : OSX5RW p lim mem live T R e U q) (j : ℕ) (s : (ℕ → ℤ) × Set ℤ)
    (hI : OSX5RInv p mem live U q j s) (y : ℕ) (hy : y < p.sh) : s.1 y = mem y := by
  apply hI.1 y
  · have := W.lay2; have := W.lay3; have := W.lay4; omega
  · have := W.shS_ge 0; omega
  · have := W.preS_ge 0; have := W.lay3; omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the row call of one iteration
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

variable {p : OSX5RP} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {T R e : ℕ}
  {U : Fin p.F → UnitSpec} {q : ∀ f, Word (U f).n}

theorem OSX5RW.row_hyp (W : OSX5RW p lim mem live T R e U q) {j : ℕ} {s : (ℕ → ℤ) × Set ℤ}
    (hI : OSX5RInv p mem live U q j s) (hj : j < p.F) (d : ℕ) :
    osx5RowFn.hyp lim d (p.rowArgs j) s.1 s.2 := by
  simp only [osx5RowFn, OSX5RP.rowArgs, osx5A, List.getD_cons_zero, List.getD_cons_succ]
  have hsp := W.hsp
  have hS1 := W.std.1
  refine ⟨by omega, fun i hi => ?_, fun i hi => ?_, by have := W.hFS; omega, W.wordR⟩
  · obtain ⟨a, b, c, d'⟩ := W.rowD i hi
    have := W.rowB
    refine ⟨a, hI.2.1 b, by rw [W.low j s hI _ (by omega)]; exact c, by rw [W.low j s hI _ (by omega)]; exact d'⟩
  · obtain ⟨a, b, c, d'⟩ := W.qwD i hi
    have := W.qwB
    refine ⟨a, hI.2.1 b, by rw [W.low j s hI _ (by omega)]; exact c, by rw [W.low j s hI _ (by omega)]; exact d'⟩

theorem OSX5RW.row_out (W : OSX5RW p lim mem live T R e U q) {j : ℕ} {s : (ℕ → ℤ) × Set ℤ}
    (hI : OSX5RInv p mem live U q j s) (hj : j < p.F) :
    osx5RowFn.O (p.rowArgs j) s.1 = (U ⟨j, hj⟩).n ∧
    osx5RowFn.M (p.rowArgs j) s.1 p.ws = ((h2Q3Mask (privSet (q ⟨j, hj⟩)) : ℕ) : ℤ) ∧
    osx5RowFn.M (p.rowArgs j) s.1 (p.ws+1) = (((U ⟨j, hj⟩).n : ℕ) : ℤ) ∧
    osx5RowFn.M (p.rowArgs j) s.1 (p.ws+2) = ((2^(U ⟨j, hj⟩).n : ℕ) : ℤ) ∧
    (∀ y, ¬ (p.ws ≤ y ∧ y < p.ws+3) → osx5RowFn.M (p.rowArgs j) s.1 y = s.1 y) := by
  have hrow : osx5Row s.1 p.rowA p.qwA j p.S = ((U ⟨j, hj⟩).n, h2Q3Mask (privSet (q ⟨j, hj⟩))) := by
    rw [← W.rowSem ⟨j, hj⟩]
    apply osx5r_row_congr
    intro i hi
    have := W.rowB; have := W.qwB
    exact ⟨W.low j s hI _ (by omega), W.low j s hI _ (by omega)⟩
  simp only [osx5RowFn, OSX5RP.rowArgs, osx5A, List.getD_cons_zero, List.getD_cons_succ, osx5RowMem,
    hrow]
  refine ⟨trivial, by simp, by simp, by simp, fun y hy => ?_⟩
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the unit call of one iteration
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

variable {p : OSX5RP} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {T R e : ℕ}
  {U : Fin p.F → UnitSpec} {q : ∀ f, Word (U f).n}

theorem OSX5RW.mu1_low (W : OSX5RW p lim mem live T R e U q) {j : ℕ} {s : (ℕ → ℤ) × Set ℤ}
    (hI : OSX5RInv p mem live U q j s) (hj : j < p.F) :
    ∀ y < e, osx5RowFn.M (p.rowArgs j) s.1 y = mem y := by
  intro y hy
  have := W.lay2; have := W.lay3; have := W.lay4
  rw [(W.row_out hI hj).2.2.2.2 y (by omega), W.low j s hI y (by omega)]

theorem OSX5RW.unit_ctx (W : OSX5RW p lim mem live T R e U q) {j : ℕ} {s : (ℕ → ℤ) × Set ℤ}
    (hI : OSX5RInv p mem live U q j s) (hj : j < p.F) :
    OSX5RCtx (U ⟨j, hj⟩) (q ⟨j, hj⟩) (osx5RowFn.M (p.rowArgs j) s.1) p.ws (p.catF j) p.nmax
      (p.shS j) (p.preS j) :=
  (W.catU ⟨j, hj⟩).ctx (W.mu1_low hI hj) (W.hUn ⟨j, hj⟩).2 (W.row_out hI hj).2.1
    (by have := W.shS_ge j; have := W.lay2; omega) (by have := W.shS_le j hj; have := W.preS_ge j; omega)
    (by have := W.preS_le j hj; rw [W.hUL ⟨j, hj⟩]; omega)

theorem OSX5RW.unit_hyp (W : OSX5RW p lim mem live T R e U q) {j : ℕ} {s : (ℕ → ℤ) × Set ℤ}
    (hI : OSX5RInv p mem live U q j s) (hj : j < p.F) (d : ℕ) (hd : d+3 ≤ lim.depth) :
    osx5UnitFn.hyp lim d (p.unitArgs (osx5RowFn.O (p.rowArgs j) s.1) j)
      (osx5RowFn.M (p.rowArgs j) s.1) (osx5RowFn.R (p.rowArgs j) s.2) := by
  obtain ⟨o1, o2, o3, o4, o5⟩ := W.row_out hI hj
  have hrel : osx5RowFn.O (p.rowArgs j) s.1 = (U ⟨j, hj⟩).n := o1
  unfold OSX5RP.unitArgs
  rw [hrel]
  have hsp := W.hsp
  have hS1 := W.std.1
  have hmk := h2q3s2a_mask_lt (privSet (q ⟨j, hj⟩))
  have hpw : (U ⟨j, hj⟩).n < 2^(U ⟨j, hj⟩).n := Nat.lt_two_pow_self
  have := W.shS_ge j; have := W.lay2; have := W.shS_le j hj; have := W.preS_le j hj
  have := W.preS_ge j
  have := W.hUn ⟨j, hj⟩
  refine (W.catU ⟨j, hj⟩).unitHyp' (W.hUL ⟨j, hj⟩) W.std hd (W.mu1_low hI hj) ?_ (W.unit_ctx hI hj)
    ?_ o4 ?_ (W.hUn ⟨j, hj⟩).2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (W.wordU ⟨j, hj⟩)
  · exact hI.2.1.trans Set.subset_union_left
  · intro i hi
    have hws3 : ((p.ws+i : ℕ) : ℤ) ∈ osx5RowFn.R (p.rowArgs j) s.2 := by
      right
      simp only [OSX5RP.rowArgs, osx5A, List.getD_cons_zero, List.getD_cons_succ, m3cells]
      constructor <;> push_cast <;> omega
    refine ⟨by omega, hws3, ?_, ?_⟩
    · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · rw [add_zero, o2]; positivity
      · rw [o3]; positivity
      · rw [o4]; positivity
    · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · rw [add_zero, o2]; exact_mod_cast hmk.le
      · rw [o3]; exact_mod_cast hpw.le
      · rw [o4]
  · rw [o2]; exact_mod_cast hmk

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the invariant is preserved by one iteration
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

variable {p : OSX5RP} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {T R e : ℕ}
  {U : Fin p.F → UnitSpec} {q : ∀ f, Word (U f).n}

theorem OSX5RW.step_mem (W : OSX5RW p lim mem live T R e U q) {j : ℕ} {s : (ℕ → ℤ) × Set ℤ}
    (hI : OSX5RInv p mem live U q j s) (hj : j < p.F) :
    (p.step j s).1 = osx5UnitMem (osx5RowFn.M (p.rowArgs j) s.1) (U ⟨j, hj⟩).n p.ws (p.catF j) p.L
      p.nmax (p.shS j) (p.preS j) := by
  have := (W.row_out hI hj).1
  unfold OSX5RP.step
  simp only [osx5UnitFn, OSX5RP.unitArgs, osx5A, List.getD_cons_zero, List.getD_cons_succ, this]

theorem OSX5RW.step_set (W : OSX5RW p lim mem live T R e U q) {j : ℕ} {s : (ℕ → ℤ) × Set ℤ}
    (hI : OSX5RInv p mem live U q j s) (hj : j < p.F) :
    (p.step j s).2 = (s.2 ∪ m3cells p.ws 3) ∪ m3cells (p.ws+3) (p.L+2) ∪ m3cells (p.shS j) p.nmax ∪
      m3cells (p.preS j) (p.L+1) := by
  have := (W.row_out hI hj).1
  unfold OSX5RP.step
  simp only [osx5UnitFn, osx5RowFn, OSX5RP.unitArgs, OSX5RP.rowArgs, osx5A, List.getD_cons_zero,
    List.getD_cons_succ]

theorem OSX5RW.inv_step (W : OSX5RW p lim mem live T R e U q) {j : ℕ} {s : (ℕ → ℤ) × Set ℤ}
    (hI : OSX5RInv p mem live U q j s) (hj : j < p.F) : OSX5RInv p mem live U q (j+1) (p.step j s) := by
  have hsem := (W.unit_ctx hI hj).unit_sem' (W.hUL ⟨j, hj⟩)
  obtain ⟨sem1, sem2, sem3⟩ := hsem
  have hmem := W.step_mem hI hj
  have hset := W.step_set hI hj
  obtain ⟨o1, o2, o3, o4, o5⟩ := W.row_out hI hj
  have hsj : p.shS j = p.shS 0+j*p.nmax := by unfold OSX5RP.shS; ring
  have hpj : p.preS j = p.preS 0+j*(p.L+1) := by unfold OSX5RP.preS; ring
  have hsj1 : ∀ f, f < j → p.shS f+p.nmax ≤ p.shS j := by
    intro f hf; unfold OSX5RP.shS
    have : (p.z*p.F+f+1)*p.nmax ≤ (p.z*p.F+j)*p.nmax := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hpj1 : ∀ f, f < j → p.preS f+(p.L+1) ≤ p.preS j := by
    intro f hf; unfold OSX5RP.preS
    have : (p.z*p.F+f+1)*(p.L+1) ≤ (p.z*p.F+j)*(p.L+1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hlay := W.lay2; have := W.lay3; have := W.lay4; have := W.shS_ge j; have := W.preS_ge j
  have := W.shS_le j hj; have := W.preS_le j hj
  refine ⟨fun y h1 h2 h3 => ?_, ?_, fun f hf hfj => ?_⟩
  · have e1 : (j+1)*p.nmax = j*p.nmax+p.nmax := by ring
    have e2 : (j+1)*(p.L+1) = j*(p.L+1)+(p.L+1) := by ring
    rw [hmem, sem3 y (by omega) (by omega) (by omega) (by omega), o5 y (by omega)]
    exact hI.1 y h1 (by omega) (by omega)
  · rw [hset]
    exact hI.2.1.trans (fun x hx => Or.inl (Or.inl (Or.inl (Or.inl hx))))
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hfj with hlt | rfl
    · obtain ⟨m1, m2, m3, m4⟩ := hI.2.2 f hf hlt
      have hsf := hsj1 f hlt
      have hpf := hpj1 f hlt
      have hLf : (U ⟨f, hf⟩).L = p.L := W.hUL _
      have hnf := (W.hUn ⟨f, hf⟩).2
      have hsf0 := W.shS_ge f
      have hpf0 := W.preS_ge f
      have hpf1 := W.preS_le f hf
      have hsf1 := W.shS_le f hf
      have sub : s.2 ⊆ (p.step j s).2 := by
        rw [hset]; exact fun x hx => Or.inl (Or.inl (Or.inl (Or.inl hx)))
      refine ⟨fun i hi => sub (m1 i hi), fun i hi => sub (m2 i hi), fun jj e' => ?_, fun t => ?_⟩
      · rw [hmem, sem3 _ (by omega) (by omega) (by omega) (by omega), o5 _ (by omega)]
        exact m3 jj e'
      · rw [hmem, sem3 _ (by omega) (by omega) (by omega) (by omega), o5 _ (by omega)]
        exact m4 t
    · refine ⟨fun i hi => ?_, fun i hi => ?_, fun jj e' => ?_, fun t => ?_⟩
      · rw [hset]; left; right; constructor <;> push_cast <;> omega
      · rw [hset]; right; constructor <;> push_cast <;> omega
      · rw [hmem]; exact sem1 jj e'
      · rw [hmem]; exact sem2 t

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the program

Registers: `0 r₀, 1 z, 2 cat, 3 sh, 4 pre, 5 ws`, `6 dsc, 7 geo, 8 S, 9 qwTab, 10 F, 11 L, 12 nmax,
13 partTab, 14 pickTab, 15 τ, 16 rowA, 17 qwA, 18 cat+τF(L+1)2, 19 sh+zF·nmax,
21 pre+zF(L+1), 20 f, 22 n, 23 catF, 24 shS, 25 preS, 26 unit result`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def osx5rPre : List Sm :=
  [.ld 6 (v 0 +' k 2), .ld 7 (v 0 +' k 3), .ld 8 (v 6), .ld 9 (v 6 +' k 7), .ld 10 (v 7),
   .ld 11 (v 7 +' k 2), .ld 12 (v 7 +' k 3), .ld 13 (v 7 +' k 4), .ld 14 (v 7 +' k 5),
   .ld 15 (v 14 +' v 1), .set 16 (v 13 +' (v 15 *' v 8)), .set 17 (v 9 +' (v 1 *' v 8)),
   .set 18 (v 2 +' (((v 15 *' v 10) *' (v 11 +' k 1)) *' k 2)),
   .set 19 (v 3 +' ((v 1 *' v 10) *' v 12)),
   .set 21 (v 4 +' ((v 1 *' v 10) *' (v 11 +' k 1)))]

def osx5rBody (b1 b2 : ℕ) : List Sm :=
  [.call b1 [v 8, v 16, v 17, v 20, v 5] 22,
   .set 23 (v 18 +' ((v 20 *' (v 11 +' k 1)) *' k 2)),
   .set 24 (v 19 +' (v 20 *' v 12)),
   .set 25 (v 21 +' (v 20 *' (v 11 +' k 1))),
   .call b2 [v 22, v 5, v 23, v 11, v 12, v 24, v 25] 26]

def osx5rS (b1 b2 : ℕ) : Stmt :=
  smStmt osx5rPre ;; (Stmt.for 20 (v 10) (smStmt (osx5rBody b1 b2)) ;; smStmt [])

def osx5rEnv (b1 b2 c1 c2 : ℕ) : SmEnv :=
  osx5Env (fun b => if b = b1 then osx5RowFn else osx5UnitFn) (fun b => if b = b1 then c1 else c2)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the header reads
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- A readable header cell. -/
def osx5rLd (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ) (a v : ℕ) : Prop :=
  a < lim.space ∧ ((a : ℕ) : ℤ) ∈ live ∧ mem a = (v : ℤ)

/-- The header cells of the record, geometry and descriptor read by `sreq`. -/
structure OSX5RH (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ) (p : OSX5RP)
    (r₀ dsc geo partTab pickTab qwTab : ℕ) : Prop where
  c2 : osx5rLd lim mem live (r₀+2) dsc
  c3 : osx5rLd lim mem live (r₀+3) geo
  cS : osx5rLd lim mem live dsc p.S
  cq : osx5rLd lim mem live (dsc+7) qwTab
  cF : osx5rLd lim mem live geo p.F
  cL : osx5rLd lim mem live (geo+2) p.L
  cn : osx5rLd lim mem live (geo+3) p.nmax
  cp : osx5rLd lim mem live (geo+4) partTab
  ck : osx5rLd lim mem live (geo+5) pickTab
  ct : osx5rLd lim mem live (pickTab+p.z) p.τ
  hrowA : p.rowA = partTab+p.τ*p.S
  hqwA : p.qwA = qwTab+p.z*p.S

variable {lim : Limits} {P : Program} {d : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {p : OSX5RP}
  {r₀ dsc geo partTab pickTab qwTab : ℕ}

def osx5rS0 (p : OSX5RP) (r₀ : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) : SlSt :=
  m3init [r₀, p.z, p.cat, p.sh, p.pre, p.ws] mem live

theorem osx5r_pre_ok (E : SmEnv) (B : ℕ) (hB : lim.space ≤ B) (H : OSX5RH lim mem live p r₀ dsc geo partTab pickTab qwTab)
    (hb1 : p.τ*p.S ≤ B) (hb2 : p.z*p.S ≤ B) (hb3 : p.τ*p.F*(p.L+1)*2 ≤ B) (hb4 : p.z*p.F*p.nmax ≤ B)
    (hb5 : p.z*p.F*(p.L+1) ≤ B) (hb6 : partTab+p.τ*p.S ≤ B) (hb7 : qwTab+p.z*p.S ≤ B) (hb8 : p.cat+p.τ*p.F*(p.L+1)*2 ≤ B)
    (hb9 : p.sh+p.z*p.F*p.nmax ≤ B) (hb10 : p.pre+p.z*p.F*(p.L+1) ≤ B)
    (hb11 : p.L+1 ≤ B) (hb12 : p.τ*p.F ≤ B) (hb13 : p.z*p.F ≤ B) (hb14 : p.τ*p.F*(p.L+1) ≤ B)
    (hb15 : p.z*p.F*(p.L+1) ≤ B) (hb16 : p.L < B) (hB2 : 2 ≤ B) (hB7 : 7 ≤ B) (hB5 : 5 ≤ B) (hB3 : 3 ≤ B) (hB4 : 4 ≤ B) (hB1 : 1 ≤ B) :
    smOk E lim P d B osx5rPre (osx5rS0 p r₀ mem live) := by
  obtain ⟨a2, l2, c2⟩ := H.c2
  obtain ⟨a3, l3, c3⟩ := H.c3
  obtain ⟨aS, lS, cS⟩ := H.cS
  obtain ⟨aq, lq, cq⟩ := H.cq
  obtain ⟨aF, lF, cF⟩ := H.cF
  obtain ⟨aL, lL, cL⟩ := H.cL
  obtain ⟨an, ln, cn⟩ := H.cn
  obtain ⟨ap, lp, cp⟩ := H.cp
  obtain ⟨ak, lk, ck⟩ := H.ck
  obtain ⟨atx, ltx, ct⟩ := H.ct
  have hS1 := hB
  simp [osx5rPre, osx5rS0, smOk, Sm.ok, Sm.step, slRok, slEv, m3init, Function.update_apply, c2, c3,
    cS, cq, cF, cL, cn, cp, ck, ct]
  push_cast at l2 l3 lS lq lF lL ln lp lk ltx
  and_intros <;> first | omega | assumption

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the word bounds of the program's arithmetic
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

variable {p : OSX5RP} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {T R e : ℕ}
  {U : Fin p.F → UnitSpec} {q : ∀ f, Word (U f).n}

theorem OSX5RW.hB (W : OSX5RW p lim mem live T R e U q) : lim.space ≤ lim.word.toNat := by
  have := W.std.1; omega

theorem OSX5RW.ws_le (W : OSX5RW p lim mem live T R e U q) : p.ws ≤ lim.word.toNat := by
  have := W.hB; have := W.hsp; omega

theorem OSX5RW.tFL (W : OSX5RW p lim mem live T R e U q) :
    p.τ*p.F*(p.L+1)*2 ≤ lim.word.toNat ∧ p.τ*p.F*(p.L+1) ≤ lim.word.toNat ∧ p.τ*p.F ≤ lim.word.toNat ∧
      p.cat+p.τ*p.F*(p.L+1)*2 ≤ lim.word.toNat := by
  have h1 : p.τ*p.F*(p.L+1)*2 ≤ T*p.F*(p.L+1)*2 :=
    Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ W.hτT.le))
  have h2 : p.τ*p.F*(p.L+1) ≤ p.τ*p.F*(p.L+1)*2 := Nat.le_mul_of_pos_right _ (by norm_num)
  have h3 : p.τ*p.F ≤ p.τ*p.F*(p.L+1) := Nat.le_mul_of_pos_right _ (by omega)
  have := W.lay1; have := W.lay2; have := W.lay3; have := W.lay4; have := W.ws_le
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem OSX5RW.zFL (W : OSX5RW p lim mem live T R e U q) :
    p.z*p.F*p.nmax ≤ lim.word.toNat ∧ p.z*p.F*(p.L+1) ≤ lim.word.toNat ∧ p.z*p.F ≤ lim.word.toNat ∧
      p.sh+p.z*p.F*p.nmax ≤ lim.word.toNat ∧ p.pre+p.z*p.F*(p.L+1) ≤ lim.word.toNat := by
  have h1 : p.z*p.F*p.nmax ≤ R*p.F*p.nmax :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ W.hzR.le)
  have h2 : p.z*p.F*(p.L+1) ≤ R*p.F*(p.L+1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ W.hzR.le)
  have h3 : p.z*p.F ≤ p.z*p.F*(p.L+1) := Nat.le_mul_of_pos_right _ (by omega)
  have := W.lay1; have := W.lay2; have := W.lay3; have := W.lay4; have := W.ws_le
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem OSX5RW.pre_ok (W : OSX5RW p lim mem live T R e U q) {P : Program} {d : ℕ} (E : SmEnv)
    {r₀ dsc geo partTab pickTab qwTab : ℕ} (H : OSX5RH lim mem live p r₀ dsc geo partTab pickTab qwTab) :
    smOk E lim P d lim.word.toNat osx5rPre (osx5rS0 p r₀ mem live) := by
  obtain ⟨t1, t2, t3, t4⟩ := W.tFL
  obtain ⟨z1, z2, z3, z4, z5⟩ := W.zFL
  have h100 : 100 ≤ lim.word.toNat := by have := W.std.2; omega
  have := W.hB; have := W.lay1; have := W.lay2; have := W.lay3; have := W.lay4; have := W.hsp
  have := H.hrowA; have := H.hqwA; have := W.rowB; have := W.qwB; have := W.hFS
  have hL : p.L < lim.word.toNat := by
    have := W.lay1; have := W.hτT
    have : p.L+1 ≤ T*p.F*(p.L+1)*2 := by
      have hT : 1 ≤ T*p.F := Nat.mul_pos (by omega) W.hF0
      nlinarith
    omega
  exact osx5r_pre_ok E _ W.hB H (hb1 := by omega) (hb2 := by omega) (hb3 := t1) (hb4 := z1)
    (hb5 := z2) (hb6 := by omega) (hb7 := by omega) (hb8 := t4) (hb9 := z4) (hb10 := z5)
    (hb11 := by omega) (hb12 := t3) (hb13 := z3) (hb14 := t2) (hb15 := z2) (hb16 := hL)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end

end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section
theorem frontierL2WB_cells_done (pairC : ℕ) : L2WBCells pairC := by
  obtain ⟨s,k,hS⟩ := l2wb_sizePoly_done pairC
  refine ⟨2*s+4,2*k,fun x _ hp hn source plan D hG hOut => ?_⟩
  rcases hOut with ⟨-,rfl⟩|⟨inst,hW,hGood⟩
  · simp
  obtain ⟨hA,hQ⟩ := hS x hp plan hG
  set pars := foldedScratchOracleTask.pars x
  have hE := l2w_entries_le_done hGood
  have hC := l2w_panel_crude_done hGood
  have hL := l2wb_len_le_entries D (fun J hJ => by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hJ
    have := (hGood.2.2.1 ⟨j,hj⟩)
    exact ⟨this.2.1,this.2.2.2.1⟩)
  have hSz := l2wb_size_le_work D
  generalize hEd : l2wEntries D = E at hE hC hL
  generalize hAd : polyBound s k pars = A at hA hQ
  generalize hQd : (l2wAction.rows*l2wAction.inner*l2wAction.cols)^(l2Win x hp+1) = Q at hQ hC
  have hEA : E ≤ A := hE.trans hA
  have hMul := l2wb_polyBound_mul s k pars
  rw [hAd] at hMul
  have m1 : E*(2*Q+2*E) ≤ A*(2*A+2*A) := Nat.mul_le_mul hEA (by omega)
  have hA1 := h2Q_polyBound_pos s k pars
  rw [hAd] at hA1
  have e1 := h2Q_polyBound_succ (2*s) (2*k) pars
  have e2 := h2Q_polyBound_succ (2*s+1) (2*k) pars
  have e3 := h2Q_polyBound_succ (2*s+2) (2*k) pars
  have e4 := h2Q_polyBound_succ (2*s+3) (2*k) pars
  have hAA : A ≤ A*A := Nat.le_mul_of_pos_right _ hA1
  have h4 : A*(2*A+2*A) = 4*(A*A) := by ring
  calc 9*D.length+(D.map l2wbSize).sum ≤ 9*E+E*(2*Q+2*E) := by omega
    _ ≤ 13*(A*A) := by omega
    _ ≤ polyBound (2*s+4) (2*k) pars := by
        rw [show 2*s+4 = 2*s+3+1 by omega,e4,e3,e2,e1,← hMul]; omega
end
end Frontier
end APSPResearch

end
