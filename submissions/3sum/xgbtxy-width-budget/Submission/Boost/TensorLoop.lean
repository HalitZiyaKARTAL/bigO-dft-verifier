/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Algebra

noncomputable section
namespace Boost

variable {I : Type} {n len b : I → ℕ} {e : I → Val}

private theorem loop_time (hb : ∀ i, 0 < b i) :
    Within n (fun i => ∑ _j : Fin (len i), (b i + 1)) (fun i => len i * b i) := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_add, mul_one]
  exact Within.add (f := fun i => len i * b i) (g := len) (.of_le fun _ => le_rfl)
    (.of_le fun i => Nat.le_mul_of_pos_right _ (hb i))

theorem Can.tabBound (hl : Poly n len) (fl : FastN n e len)
    (f : ∀ i, Fin (len i) → Val) (hb : ∀ i, 0 < b i)
    (body : Can (n ∘ Sigma.fst) (ext e len) (b ∘ Sigma.fst) (fun j => f j.1 j.2)) :
    Can n e (fun i => len i * b i) (fun i => .tab (f i)) := by
  have h := Can.tab (e := e) hl f (b ∘ Sigma.fst) body
  exact (Can.comp (Fast.pair .id fl) h).mono (by rw [zero_add]; exact loop_time hb)

theorem Can.iterBound (hl : Poly n len) (fl : FastN n e len)
    (f : I → ℕ → Val) (init : Fast n e (fun i => f i 0)) (hb : ∀ i, 0 < b i)
    (body : Can (n ∘ Sigma.fst) (fun j : Idx len => .pair (ext e len j) (f j.1 j.2.val))
      (b ∘ Sigma.fst) (fun j => f j.1 (j.2.val+1))) :
    Can n e (fun i => len i * b i) (fun i => f i (len i)) := by
  have h := Can.iter (e := e) hl f (b ∘ Sigma.fst) body
  exact (Can.comp (Fast.pair (Fast.pair .id fl) init) h).mono (by rw [zero_add]; exact loop_time hb)

theorem Can.histBound (hl : Poly n len) (fl : FastN n e len)
    (key : ∀ i, Fin (len i) → ℕ) (weight : ∀ i, Fin (len i) → ℤ)
    (hk : Poly (n ∘ Sigma.fst) (fun j : Idx len => key j.1 j.2)) (hb : ∀ i, 0 < b i)
    (body : Can (n ∘ Sigma.fst) (ext e len) (b ∘ Sigma.fst)
      (fun j => .pair (.nat (key j.1 j.2)) (.num (weight j.1 j.2)))) :
    Can n e (fun i => len i * b i) (fun i => .hist (key i) (weight i)) := by
  have h := Can.hist (e := e) hl key weight (b ∘ Sigma.fst) hk body
  exact (Can.comp (Fast.pair .id fl) h).mono (by rw [zero_add]; exact loop_time hb)

theorem Can.histFast (hl : Poly n len) (fl : FastN n e len)
    (key : ∀ i, Fin (len i) → ℕ) (weight : ∀ i, Fin (len i) → ℤ)
    (hk : Poly (n ∘ Sigma.fst) (fun j : Idx len => key j.1 j.2))
    (body : Fast (n ∘ Sigma.fst) (ext e len)
      (fun j => .pair (.nat (key j.1 j.2)) (.num (weight j.1 j.2)))) :
    Can n e len (fun i => .hist (key i) (weight i)) :=
  (Can.histBound (b := fun _ => 1) hl fl key weight hk (fun _ => Nat.one_pos)
    (Fast.any body _)).le fun _ => by simp

theorem Can.sumBound (hl : Poly n len) (fl : FastN n e len)
    (weight : ∀ i, Fin (len i) → ℤ) (hb : ∀ i, 0 < b i)
    (body : Can (n ∘ Sigma.fst) (ext e len) (b ∘ Sigma.fst)
      (fun j => .num (weight j.1 j.2))) :
    Can n e (fun i => len i * b i) (fun i => .num (∑ j, weight i j)) := by
  have h := Can.histBound hl fl (fun _ _ => 0) weight (.const 0) hb
    ((Can.pair (Can.const 0) body).le (by simp))
  have r := Can.read (n := n) (fun i k => Val.num (∑ j, if (0 : ℕ) = k then weight i j else 0))
    (fun _ => 0) (.const 0)
  have hs := Can.comp (Can.pair h (Can.const 0)) r
  simpa only [if_true, add_zero] using hs

theorem Can.sum (hl : Poly n len) (fl : FastN n e len)
    (weight : ∀ i, Fin (len i) → ℤ)
    (body : FastZ (n ∘ Sigma.fst) (ext e len) (fun j => weight j.1 j.2)) :
    Can n e len (fun i => .num (∑ j, weight i j)) :=
  (Can.sumBound (b := fun _ => 1) hl fl weight (fun _ => Nat.one_pos)
    (Fast.any body _)).le fun _ => by simp

end Boost
