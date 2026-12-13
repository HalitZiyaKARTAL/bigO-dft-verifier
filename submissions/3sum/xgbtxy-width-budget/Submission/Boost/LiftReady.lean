/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.LiftFast
import Submission.Boost.Solve

noncomputable section
open scoped Classical
namespace Boost.Lift
open Finset ThreeSum.TernarySignedDigits

variable {I : Type} {n d : I → ℕ} {e : I → Val} {κ b : ℕ}

theorem feed (g : ℕ) (fd : FastN n e d) (sd : Short n d)
    (S : ∀ i, Finset (Fin (n i))) (V : ∀ i, Fin (n i) → Fin (d i) → ℤ)
    (mask : FastP (n ∘ Sigma.fst) (ext e n) (fun z => z.2 ∈ S z.1))
    (digit : FastZ (n ∘ Sigma.fst ∘ Sigma.fst) (ext (ext e n) (d ∘ Sigma.fst))
      (fun z => V z.1.1 z.1.2 z.2)) (bound : ∀ i a k, (V i a k).natAbs ≤ g) :
    Feed n d e S V (fun i j => mode g (V i j)) where
  mask := mask
  digit := digit
  small := ⟨g, bound⟩
  mode := mode_fast g (v := fun z : Idx n => V z.1 z.2) (Fast.extend fd n)
    (sd.comp Sigma.fst) digit
  poly := mode_poly g (v := fun z : Idx n => V z.1 z.2) (sd.comp Sigma.fst) fun _ _ => bound ..

variable {u : I → Input κ} {s t w q : I → ℕ}

theorem side_ext (fs : FastN n e s) (ss : Short n s) :
    FastP (n ∘ Sigma.fst) (ext e n) (fun z => side (s z.1) z.2.val) :=
  side_fast (Fast.extend fs n) (ss.comp Sigma.fst) FastN.idx (Poly.self n).index

theorem ready (hb : 0 < b) (fu : access u e)
    (fs : FastN (size u) e s) (ss : Short (size u) s)
    (ft : FastN (size u) e t) (st : Short (size u) t)
    (fw : FastN (size u) e w) (sw : Short (size u) w)
    (fq : FastN (size u) e q) (pq : Poly (size u) q) :
    Ready (size u) (fun i => dim κ b (u i).n) e
      (fun i => trial b (u i) (s i) (t i) (w i) (q i)) := by
  let n := size u
  let d := fun i => dim κ b (u i).n
  have sd : Short n d := dim_short κ b n
  have fd : FastN n e d := dim_fast κ b
  let base (z : Idx (d ∘ Sigma.fst : Idx n → ℕ)) := z.1.1
  have fu' : access (u ∘ base) (ext (ext e n) (d ∘ Sigma.fst)) :=
    Fast.extend (Fast.extend fu n) (d ∘ Sigma.fst)
  have fi : FastN (size (u ∘ base)) (ext (ext e n) (d ∘ Sigma.fst)) (fun z => z.1.2.val) :=
    Fast.extend (FastN.idx (n := n) (e := e) (len := n)) (d ∘ Sigma.fst)
  have fj : FastN (size (u ∘ base)) (ext (ext e n) (d ∘ Sigma.fst)) (fun z => z.2.val) :=
    FastN.idx (n := n ∘ Sigma.fst) (e := ext e n) (len := d ∘ Sigma.fst)
  have fq' : FastN (size (u ∘ base)) (ext (ext e n) (d ∘ Sigma.fst)) (q ∘ base) :=
    Fast.extend (Fast.extend fq n) (d ∘ Sigma.fst)
  have fz := (digit_fast 2 fq pq (.const 0) (.const 0)).eq (.const 0)
    ((Poly.const 2).mono fun _ => (digit_lt (by decide) _ _).le) (.const 0)
  refine ⟨sd, fd, ?_, ?_, ?_⟩
  · refine feed (2^b) fd sd _ (fun i => left b (u i)) ?_ ?_ fun i => left_bound hb (u i)
    · simp only [trial, mem_filter, mem_univ, true_and]
      exact (side_ext fs ss).and (side_ext ft st)
    · exact left_fast (b := b) (u := u ∘ base) (idx := fun z => z.1.2) (coord := fun z => z.2) fu' fi fj
  · refine feed (2^b) fd sd _ (fun i => right b (u i)) ?_ ?_ fun i => right_bound hb (u i)
    · simp only [trial, mem_filter, mem_univ, true_and]
      exact (side_ext fs ss).not.and (side_ext fw sw)
    · exact right_fast (b := b) (u := u ∘ base) (idx := fun z => z.1.2) (coord := fun z => z.2) fu' fi fj
  · refine feed (2^b) fd sd _ (fun i => target b (u i) (q i)) ?_ ?_ fun i => target_bound hb (u i) (q i)
    · simp only [trial, mem_filter, mem_univ, true_and]
      exact (side_ext ft st).not.and ((side_ext fw sw).not.and (Fast.extend fz n))
    · exact target_fast (b := b) (u := u ∘ base) (idx := fun z => z.1.2) (coord := fun z => z.2) fu' fi fj
        fq' (pq.comp base)

theorem sound (hb : 0 < b) (u : Input κ) (s t w q : ℕ) : (trial b u s t w q).Sound :=
  fun i _ j _ k _ => (scalar_eq_iff u q hb i j k).mp

end Boost.Lift
