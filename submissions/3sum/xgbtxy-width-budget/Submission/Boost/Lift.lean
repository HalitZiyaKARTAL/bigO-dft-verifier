/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.LiftReady

noncomputable section
open scoped Classical
namespace Boost.Lift
open Finset

variable {I : Type} {n len cost : I → ℕ} {e : I → Val}

def flag (p : Prop) := Val.num (if p then 1 else 0)

theorem any_bound (pl : Poly n len) (fl : FastN n e len) (hc : ∀ i, 0 < cost i)
    {P : ∀ i, Fin (len i) → Prop}
    (body : Can (n ∘ Sigma.fst) (ext e len) (cost ∘ Sigma.fst) (fun z => flag (P z.1 z.2))) :
    Can n e (fun i => len i * cost i) (fun i => flag (∃ j, P i j)) := by
  let hit (i : I) (j : Fin (len i)) : ℤ := if P i j then 1 else 0
  let count (i : I) := ∑ j, hit i j
  have sum := Can.sumBound pl fl hit hc body
  have eqn (i : I) : count i = ((univ.filter (P i)).card : ℤ) := by
    simp [count, hit]
  have pc : Poly n (fun i => (count i).natAbs) := by
    apply pl.mono
    intro i
    rw [eqn, Int.natAbs_natCast]
    simpa using card_le_univ (univ.filter (P i))
  have fc : FastZ n (fun i => .num (count i)) count := Can.id
  have hf := (FastZ.const 0).lt fc (by simpa using Poly.const (n := n) 0) pc
  apply ((sum.comp hf).le (by simp)).congr
  intro i
  have he : 0 < count i ↔ ∃ j, P i j := by
    rw [eqn, Int.natCast_pos, Finset.card_pos]
    simp [Finset.Nonempty]
  by_cases hp : ∃ j, P i j <;> simp [he, hp, flag]

theorem any_slow (sl : Slow n len) (fl : FastN n e len) (hc : ∀ i, 0 < cost i)
    {P : ∀ i, Fin (len i) → Prop}
    (body : Can (n ∘ Sigma.fst) (ext e len) (cost ∘ Sigma.fst) (fun z => flag (P z.1 z.2))) :
    Can n e cost (fun i => flag (∃ j, P i j)) :=
  (any_bound (P := P) sl.poly fl hc body).mono (.mul sl)

variable {l : ℕ} {D : Domain} {κ b m : ℕ} {s : ℕ → ℕ} {u : I → Input κ}

def time (κ b l : ℕ) (s : ℕ → ℕ) (n : ℕ) := 2^dim κ b n * meter l (s n)

theorem time_pos (κ b l : ℕ) (s : ℕ → ℕ) (n : ℕ) : 0 < time κ b l s n := by
  unfold time meter
  positivity

theorem run_carries (C : Cover l D) (hb : 0 < b) (hp : 4*2^b < C.p)
    (h : TrialOK C m (2^b)) (hs : Short id s)
    (fs : FastN (Input.n (κ := κ)) Input.env (s ∘ Input.n))
    (safe : ∀ n, Safe C m (2^b) n (dim κ b n) (s n))
    (fu : access u e) {x y z : ∀ i, Fin (colors (u i).n)}
    (fx : FastN (size u) e (fun i => (x i).val)) (fy : FastN (size u) e (fun i => (y i).val))
    (fz : FastN (size u) e (fun i => (z i).val)) :
    Can (size u) e (time κ b l s ∘ size u) (fun i => flag (∃ q : Fin (2^width κ b (u i).n),
      (trial b (u i) (x i).val (y i).val (z i).val q.val).yes)) := by
  let n := size u
  let len := fun i => 2^width κ b (n i)
  have pl : Poly n len := (width_short κ b n).pow 2
  have fl : FastN n e len := (FastN.const 2).pow (width_fast κ b) (width_short κ b n).slow
  have hc : ∀ i, 0 < meter l (s (n i)) := fun _ => pow_pos (by decide) _
  have hle (i : I) : len i * meter l (s (n i)) ≤ time κ b l s (n i) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  refine Can.le ?_ hle
  apply any_bound pl fl hc
  let v := fun j : Idx len => u j.1
  have fv : access v (ext e len) := Fast.extend fu len
  have hs' : Short (size v) (s ∘ size v) := hs.comp (size v)
  have fs' : FastN (size v) (ext e len) (s ∘ size v) := Fast.comp fv (fs.pull v)
  have sc := (colors_short n).comp (Sigma.fst : Idx len → I)
  exact h (fun j : Idx len => trial b (v j) (x j.1).val (y j.1).val (z j.1).val j.2.val)
    (ready hb fv (Fast.extend fx len) (sc.mono fun j => (x j.1).isLt.le)
      (Fast.extend fy len) (sc.mono fun j => (y j.1).isLt.le)
      (Fast.extend fz len) (sc.mono fun j => (z j.1).isLt.le)
      (FastN.idx (n := n) (e := e) (len := len)) pl.index)
    hs' fs' (fun _ => safe _) (fun _ => bounded _ _ _ _ _ hb) (fun _ => tags ..)
    (fun _ => modes _ _ _ _ _ hb hp) (fun _ => sound hb _ _ _ _ _)

end Boost.Lift

namespace Boost
open Lift

theorem lift_ok {l : ℕ} {D : Domain} (C : Cover l D) (κ b m : ℕ) (s : ℕ → ℕ)
    (hb : 0 < b) (hp : 4*2^b < C.p) (h : TrialOK C m (2^b)) (hs : Short id s)
    (fs : FastN (Input.n (κ := κ)) Input.env (s ∘ Input.n))
    (safe : ∀ n, Safe C m (2^b) n (Lift.dim κ b n) (s n)) :
    Can (Input.n (κ := κ)) Input.env (fun i => 2^(Lift.dim κ b i.n) * meter l (s i.n)) Input.out := by
  let n := Input.n (κ := κ)
  let len := fun i => colors (n i)
  let cost := time κ b l s ∘ n
  let env := Input.env (κ := κ)
  have hc : ∀ i, 0 < cost i := fun _ => time_pos ..
  have sl : Slow n len := (colors_short n).slow
  have fl : FastN n env len := colors_fast
  suffices hh : Can n env cost (fun u => flag (∃ x y z : Fin (len u), ∃ q : Fin (2^width κ b u.n),
      (trial b u x.val y.val z.val q.val).yes)) by
    apply hh.congr
    intro i
    change flag _ = flag i.yes
    exact congrArg flag (propext (input_iff i hb).symm)
  apply any_slow sl fl hc
  let len₁ := len ∘ (Sigma.fst : Idx len → Input κ)
  let len₂ := len₁ ∘ (Sigma.fst : Idx len₁ → Idx len)
  apply any_slow (sl.comp Sigma.fst) (Fast.extend fl len) (fun z => hc z.1)
  apply any_slow ((sl.comp Sigma.fst).comp Sigma.fst) (Fast.extend (Fast.extend fl len) len₁)
    (fun z => hc z.1.1)
  let u := fun z : Idx len₂ => z.1.1.1
  have fu : access u (ext (ext (ext env len) len₁) len₂) :=
    Fast.extend (Fast.extend (Fast.extend (Can.id (n := n) (e := env)) len) len₁) len₂
  exact run_carries C hb hp h hs fs safe fu (x := fun z => z.1.1.2) (y := fun z => z.1.2)
    (z := fun z => z.2)
    (Fast.extend (Fast.extend (FastN.idx (n := n) (e := env) (len := len)) len₁) len₂)
    (Fast.extend (FastN.idx (n := n ∘ Sigma.fst) (e := ext env len) (len := len₁)) len₂)
    (FastN.idx (n := n ∘ Sigma.fst ∘ Sigma.fst) (e := ext (ext env len) len₁) (len := len₂))

end Boost
