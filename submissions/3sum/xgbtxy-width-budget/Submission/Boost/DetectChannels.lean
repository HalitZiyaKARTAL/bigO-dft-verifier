/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.DetectMeasure
import Submission.Boost.Batch

noncomputable section
open scoped Classical
namespace Boost.Detect

open Finset

variable {l : ℕ} {D : Domain} {I : Type}

abbrev Axes (K : ℕ) := Fin (2*K+1) × Fin (2*K+1)

def width (K : ℕ) := Fintype.card (Axes K)

def exponent (K : ℕ) (side : Axes K → Fin (2*K+1)) (j : ℕ) : ℕ :=
  if h : j < width K then (side ((Fintype.equivFin (Axes K)).symm ⟨j,h⟩)).val else 0

theorem exponent_le (K : ℕ) (side : Axes K → Fin (2*K+1)) (j : ℕ) :
    exponent K side j ≤ 2*K := by
  unfold exponent
  split
  · exact Nat.le_of_lt_succ (Fin.isLt _)
  · exact Nat.zero_le _

def powers {n : ℕ} (K : ℕ) (side : Axes K → Fin (2*K+1)) (u : Fin n → ℤ)
    (j : Fin (width K)) (a : Fin n) := u a ^ exponent K side j.val

theorem powers_at {n : ℕ} (K : ℕ) (side : Axes K → Fin (2*K+1)) (u : Fin n → ℤ)
    (c : Axes K) : powers K side u ((Fintype.equivFin (Axes K)) c) =
      fun a => u a ^ (side c).val := by
  funext a
  unfold powers exponent width
  rw [dif_pos ((Fintype.equivFin (Axes K)) c).isLt]
  simp

theorem powers_ok {n : I → ℕ} {e : I → Val} (K : ℕ) (side : Axes K → Fin (2*K+1))
    (u : ∀ i, Fin (n i) → ℤ)
    (hf : FastZ (n ∘ Sigma.fst) (ext e n) (fun j => u j.1 j.2))
    (hp : Poly (n ∘ Sigma.fst) (fun j : Idx n => (u j.1 j.2).natAbs)) :
    Weights n (fun _ => width K) e (fun i => powers K side (u i)) := by
  let len : I → ℕ := fun _ => width K
  let J := Idx (n ∘ (Sigma.fst : Idx len → I))
  let p (a : J) : Idx n := ⟨a.1.1,a.2⟩
  let env := ext (ext e len) (n ∘ (Sigma.fst : Idx len → I))
  have he : Fast (n ∘ Sigma.fst ∘ p) env (ext e n ∘ p) :=
    Fast.pair (Fast.fst (Can.fst _ _)) (Can.snd _ _)
  have hv : Value (n ∘ Sigma.fst ∘ p) env (fun a => u a.1.1 a.2) :=
    ⟨Fast.comp he (Fast.pull hf p), hp.comp p⟩
  have hj : FastN (n ∘ Sigma.fst ∘ p) env (fun a => a.1.2.val) := Fast.snd (Can.fst _ _)
  constructor
  · exact hj.table (k := width K) (fun a => a.1.2.isLt)
      (fun a j => .num (u a.1.1 a.2 ^ exponent K side j))
      (fun j => (hv.pow (exponent K side j)).fast)
  · apply ((hv.poly.add (.const 1)).pow (2*K)).mono
    intro a
    simp only [powers, Int.natAbs_pow]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (exponent_le K side _))

variable (C : Cover l D)

def recMode {n d j : ℕ} (T : Trial n d) (r : Record D n j) : ℤ := T.l r.1 + T.r r.2.1

theorem moment_channels {n d j : ℕ} (T : Trial n d) (G : Rows C.p j d)
    (q : Request C n j) (k : ℕ) :
    (∑ r ∈ records C T G q, recMode T r ^ k) =
      ∑ t ∈ range (k+1), channel C T G q (fun a => T.l a ^ t) (fun b => T.r b ^ (k-t)) *
        (k.choose t : ℤ) := by
  simp only [recMode, add_pow, channel, sum_mul]
  rw [sum_comm]

theorem records_poly {n d j : I → ℕ} (T : ∀ i, Trial (n i) (d i))
    (G : ∀ i, Rows C.p (j i) (d i)) (q : ∀ i, Request C (n i) (j i)) (sj : Short n j) :
    Poly n (fun i => (records C (T i) (G i) (q i)).card) := by
  have pw := sj.pow (Fintype.card D.W)
  apply ((Poly.self n).mul ((Poly.self n).mul (pw.mul pw))).mono
  intro i
  simpa [Record, Fintype.card_fun] using card_le_univ (records C (T i) (G i) (q i))

theorem channel_poly {n d j : I → ℕ} (T : ∀ i, Trial (n i) (d i))
    (G : ∀ i, Rows C.p (j i) (d i)) (q : ∀ i, Request C (n i) (j i)) (sj : Short n j)
    (pl : Poly (n ∘ Sigma.fst) (fun z : Idx n => ((T z.1).l z.2).natAbs))
    (pr : Poly (n ∘ Sigma.fst) (fun z : Idx n => ((T z.1).r z.2).natAbs)) (a b : ℕ) :
    Poly n (fun i => (channel C (T i) (G i) (q i)
      (fun x => (T i).l x ^ a) (fun y => (T i).r y ^ b)).natAbs) := by
  obtain ⟨kl,hl⟩ := pl.pow a
  obtain ⟨kr,hr⟩ := pr.pow b
  have pn := (Poly.self n).add (.const 2)
  apply ((records_poly C T G q sj).mul ((pn.pow kl).mul (pn.pow kr))).mono
  intro i
  unfold channel
  refine (Int.natAbs_sum_le _ _).trans ?_
  rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun r _ => ?_
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
  exact Nat.mul_le_mul (hl ⟨i,r.1⟩) (hr ⟨i,r.2.1⟩)

end Boost.Detect
