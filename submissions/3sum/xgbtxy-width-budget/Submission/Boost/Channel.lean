/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Routing

noncomputable section
open scoped Classical
open Finset
namespace Boost

variable {l : ℕ} {D : Domain} {C : Cover l D} {I A : Type} {n d j k J : I → ℕ}
  {e : I → Val} {env : A → Val} {T : ∀ i, Trial (n i) (d i)}
  {G : ∀ i, Rows C.p (j i) (d i)} {f g : ∀ i, Fin (k i) → Fin (n i) → ℤ}

theorem Weights.pull (hf : Weights n k e f) (u : A → I) (h : Fast (n ∘ u) env (e ∘ u)) :
    Weights (n ∘ u) (k ∘ u) env (fun i => f (u i)) := by
  let a (z : Idx (k ∘ u)) : Idx k := ⟨u z.1,z.2⟩
  let b (z : Idx ((n ∘ u) ∘ (Sigma.fst : Idx (k ∘ u) → A))) :
      Idx (n ∘ (Sigma.fst : Idx k → I)) := ⟨a z.1,z.2⟩
  have ha : Fast ((n ∘ u) ∘ Sigma.fst) (ext env (k ∘ u)) (ext e k ∘ a) :=
    Fast.pair (Fast.extend h _) FastN.idx
  exact ⟨Fast.comp (Fast.pair (Fast.extend ha _) (Can.snd _ _)) (Fast.pull hf.fast b), hf.poly.comp b⟩

namespace Bulk

theorem poly (C : Cover l D) (T : ∀ i, Trial (n i) (d i)) (G : ∀ i, Rows C.p (j i) (d i))
    (q : ∀ i, Request C (n i) (j i)) (sj : Short n j)
    (hf : Weights n k e f) (hg : Weights n k e g) :
    Poly (n ∘ Sigma.fst) (fun z : Idx k =>
      (channel C (T z.1) (G z.1) (q z.1) (f z.1 z.2) (g z.1 z.2)).natAbs) := by
  obtain ⟨a,ha⟩ := hf.poly
  obtain ⟨b,hb⟩ := hg.poly
  have pc := (Poly.self n).mul ((Poly.self n).mul ((sj.pow (Fintype.card D.W)).mul (sj.pow (Fintype.card D.W))))
  have pw : Poly n (fun i => (n i + 2)^a * (n i + 2)^b) :=
    Poly.mul ⟨a,fun _ => le_rfl⟩ ⟨b,fun _ => le_rfl⟩
  apply ((pc.mul pw).comp Sigma.fst).mono
  rintro ⟨i,y⟩
  let R := records C (T i) (G i) (q i)
  have hcard : R.card ≤ n i * (n i * (Fintype.card D.W ^ j i * Fintype.card D.W ^ j i)) := by
    simpa [Record, Fintype.card_fun] using card_le_univ R
  unfold channel
  refine (Int.natAbs_sum_le _ _).trans ?_
  have hle := Nat.mul_le_mul_right ((n i + 2)^a * (n i + 2)^b) hcard
  refine le_trans ?_ hle
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro r _
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (ha ⟨⟨i,y⟩,r.1⟩) (hb ⟨⟨i,y⟩,r.2.1⟩)

theorem unscale (C : Cover l D) (K : Kernel l D)
    (T : ∀ i, Trial (n i) (d i)) (G : ∀ i, Rows C.p (j i) (d i))
    (q : ∀ i, Request C (n i) (j i)) (sj : Short n j) (fj : FastN n e j)
    (sk : Slow n k) (fk : FastN n e k) (hf : Weights n k e f) (hg : Weights n k e g)
    (h : FastZ (n ∘ Sigma.fst) (ext e k) (fun a =>
      (K.scale : ℤ)^j a.1 * channel C (T a.1) (G a.1) (q a.1) (f a.1 a.2) (g a.1 a.2))) :
    Fast n e (fun i => answers C (T i) (G i) (q i) (f i) (g i)) := by
  have xp := poly C T G q sj hf hg
  let scale (a : Idx k) := (K.scale : ℤ)^j a.1
  have fs : FastZ (n ∘ Sigma.fst) (ext e k) scale := by
    simpa only [scale, Nat.cast_pow] using
      (FastN.cast (Fast.extend ((FastN.const K.scale).pow fj sj.slow) k))
  have ps : Poly (n ∘ Sigma.fst) (fun a : Idx k => (scale a).natAbs) := by
    simpa only [scale, Int.natAbs_pow, Int.natAbs_natCast, Function.comp_def] using
      (sj.pow K.scale).comp (Sigma.fst : Idx k → I)
  unfold answers
  apply Fast.tab fk sk
  apply (h.div fs (by simpa only [Int.natAbs_mul] using ps.mul xp) ps).congr
  intro z
  have hs : K.scale ≠ 0 := K.pos.ne'
  simp [scale,hs]

end Bulk
end Boost
