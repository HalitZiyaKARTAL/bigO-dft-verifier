/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.RawMath

noncomputable section
open scoped Classical
namespace Boost.Raw
open Finset

variable {I : Type} {n d j : I → ℕ} {e : I → Val} {l : ℕ} {D : Domain}
  {x : ∀ i, Fin (j i) → D.W}

theorem source_fast (sj : Short n j) (fj : FastN n e j) (fx : FastV n e x) :
    FastP n e (fun i => source D (x i)) := by
  let bad (i : I) (k : Fin (j i)) : ℤ := if x i k ∉ D.src then 1 else 0
  let count (i : I) := ∑ k, bad i k
  have eqn (i : I) : count i = ((univ.filter fun k => x i k ∉ D.src).card : ℤ) := by
    simp only [count, bad, Finset.sum_boole]
  have pc : Poly n (fun i => (count i).natAbs) := by
    apply sj.poly.mono
    intro i
    rw [eqn, Int.natAbs_natCast]
    simpa using card_le_univ (univ.filter fun k => x i k ∉ D.src)
  have fx' : FastV (n ∘ Sigma.fst) (ext e j) (s := j ∘ Sigma.fst) (fun z => x z.1) :=
    Fast.extend fx j
  have fk := fx'.get (fun z => z.2) FastN.idx (sj.poly.comp Sigma.fst)
  have fc : FastZ n e count :=
    (Can.sum sj.poly fj bad (fk.toInt fun a => if a ∉ D.src then 1 else 0)).fast sj.slow
  apply (fc.eq (.const 0) pc (by simpa using Poly.const (n := n) 0)).congr
  intro i
  have he : count i = 0 ↔ source D (x i) := by
    rw [eqn]
    simp [source, filter_eq_empty_iff]
  by_cases h : source D (x i) <;> simp [he, h]

variable (C : Cover l D) [NeZero C.p] {μ : ∀ i, Sequence C (j i)}
  {G : ∀ i, Rows C.p (j i) (d i)} {S : ∀ i, Finset (Fin (n i))}
  {V : ∀ i, Fin (n i) → Fin (d i) → ℤ} {f w : ∀ i, Fin (n i) → ℤ}

theorem label_fast (m : Map C) (sj : Short n j) (fj : FastN n e j)
    (fμ : FastV n e μ) (fx : FastV n e x) : FastV n e (fun i => label C m (μ i) (x i)) := by
  apply FastV.tab fj sj.slow
  have fμ' : FastV (n ∘ Sigma.fst) (ext e j) (s := j ∘ Sigma.fst) (fun z => μ z.1) :=
    Fast.extend fμ j
  have fx' : FastV (n ∘ Sigma.fst) (ext e j) (s := j ∘ Sigma.fst) (fun z => x z.1) :=
    Fast.extend fx j
  exact (fμ'.get (fun z => z.2) FastN.idx (sj.poly.comp Sigma.fst)).zip
    (fx'.get (fun z => z.2) FastN.idx (sj.poly.comp Sigma.fst)) m

theorem hist_can (feed : Feed n d e S V w) (sd : Short n d) (fd : FastN n e d)
    (hg : MatrixOK n d e j G) (ff : FastZ (n ∘ Sigma.fst) (ext e n) (fun a => f a.1 a.2)) :
    Can n e n (fun i => hist C (G i) (S i) (V i) (f i)) := by
  let key := fun i a => Radix.code (hash (G i) (V i a))
  let weight := fun i a => if a ∈ S i then f i a else 0
  have hk := feed.hash_fast sd fd hg
  have fk := Radix.code_fast (hg.short.comp Sigma.fst) (Fast.extend hg.len n) hk
  have pk := Radix.code_poly (hg.short.comp (Sigma.fst : Idx n → I))
    (fun z => hash (G z.1) (V z.1 z.2))
  have fw : FastZ (n ∘ Sigma.fst) (ext e n) (fun z => weight z.1 z.2) :=
    feed.mask.iteZ ff (.const 0)
  exact Can.histFast (Poly.self n) Can.size key weight pk (Fast.pair fk fw)

theorem agg_fast (m : Map C) (sj : Short n j) (fj : FastN n e j) (fμ : FastV n e μ)
    (fx : FastV n e x) (fh : Fast n e (fun i => hist C (G i) (S i) (V i) (f i))) :
    FastZ n e (fun i => aggregate C m (μ i) (G i) (S i) (V i) (f i) (x i)) := by
  have fk := Radix.code_fast sj fj (label_fast C m sj fj fμ fx)
  have pk := Radix.code_poly sj (fun i => label C m (μ i) (x i))
  have fr : FastZ n e (fun i => lookup C (G i) (S i) (V i) (f i) (Radix.code (label C m (μ i) (x i)))) :=
    Fast.read (arr := fun i k => Val.num (lookup C (G i) (S i) (V i) (f i) k)) fh fk pk
  apply ((source_fast sj fj fx).iteZ fr (.const 0)).congr
  intro i
  exact congrArg Val.num (lookup_eq C (G i) m (μ i) (S i) (V i) (f i) (x i))

theorem agg_arg (m : Map C) (sj : Short n j) (fj : FastN n e j) (fμ : FastV n e μ)
    (fh : Fast n e (fun i => hist C (G i) (S i) (V i) (f i))) :
    FastZ (n ∘ Sigma.fst) (fun z : Σ i, Fin (j i) → D.W => .pair (e z.1) (vec z.2))
      (fun z => aggregate C m (μ z.1) (G z.1) (S z.1) (V z.1) (f z.1) z.2) := by
  let π := Sigma.fst (β := fun i => Fin (j i) → D.W)
  let env := fun z : Σ i, Fin (j i) → D.W => Val.pair (e z.1) (vec z.2)
  have he : Fast (n ∘ π) env (e ∘ π) := Can.fst _ _
  exact agg_fast C m (μ := fun z => μ (π z)) (x := fun z => z.2)
    (G := fun z => G (π z)) (S := fun z => S (π z)) (V := fun z => V (π z)) (f := fun z => f (π z))
    (sj.comp π) (Fast.comp he (fj.pull π)) (Fast.comp he (fμ.pull π)) (Can.snd _ _)
    (Fast.comp he (fh.pull π))

end Boost.Raw
