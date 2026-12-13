/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section
open scoped Classical
namespace Boost

structure Domain where
  W : Type
  [finite : Fintype W]
  [eq : DecidableEq W]
  src : Finset W
  tgt : Finset W
  add : W → W → W → Prop

attribute [instance] Domain.finite Domain.eq

structure Cover (l : ℕ) (D : Domain) where
  p : ℕ
  prime : Nat.Prime p
  prime_lb : 2^(1375127*l) ≤ p
  prime_ub : p ≤ 2^(1375140*l)
  maps : ℕ
  maps_le : maps ≤ 2^l
  left : Fin maps → D.W → ZMod p
  right : Fin maps → D.W → ZMod p
  target : Fin maps → D.W → ZMod p
  allowed : Fin maps → Finset D.W
  sub : ∀ i, allowed i ⊆ D.tgt
  fibers : ∀ i v, ((allowed i).filter (fun z => target i z = v)).card ≤ 2^(819548*l)
  total : ∀ i, (allowed i).card ≤ 2^(2194680*l)
  source : D.src.card ≤ 2^(1379020*l)
  splits : ∀ z ∈ D.tgt,
    ((D.src ×ˢ D.src).filter (fun xy => D.add xy.1 xy.2 z)).card ≤ 2^(555584*l)
  hom : ∀ i x y z, D.add x y z → left i x + right i y = target i z
  full : ∀ a b, ∃ i, ∃ x ∈ D.src, ∃ y ∈ D.src, ∃ z ∈ allowed i,
    D.add x y z ∧ left i x = a ∧ right i y = b

structure Kernel (l : ℕ) (D : Domain) where
  rel : D.W → D.W → Prop
  refl : ∀ x, rel x x
  trans : ∀ x y z, rel x y → rel y z → rel x z
  cost : D.W → ℕ
  cut : ℕ
  mono : ∀ x y, rel x y → cost x ≤ cost y
  maxCost : ∀ x, cost x ≤ 2^l
  bank : ∃ a : ℝ, 0 ≤ a ∧
    (∑ x : D.W, Real.exp (a * ((cut : ℝ) - cost x))) ≤ 2^(2106639*l)
  near : ∃ b : ℝ, 0 ≤ b ∧ ∀ z ∈ D.tgt,
    (∑ x : D.W, if rel x z then Real.exp (b * ((cost x : ℝ) - cut)) else 0) ≤ 2^(189754*l)
  terms : ℕ
  small : terms ≤ 2^l
  fw : Fin terms → D.W → D.W → ℤ
  bw : Fin terms → D.W → D.W → ℤ
  fw_supp : ∀ i u x, fw i u x ≠ 0 → rel x u
  bw_supp : ∀ i z u, bw i z u ≠ 0 → rel u z
  scale : ℕ
  pos : 0 < scale
  correct : ∀ x ∈ D.src, ∀ y ∈ D.src, ∀ z ∈ D.tgt,
    (∑ i : Fin terms, ∑ u : D.W, bw i z u * (fw i u x * fw i u y)) =
      if D.add x y z then (scale : ℤ) else 0

structure Block (l : ℕ) where
  D : Domain
  C : Cover l D
  K : Kernel l D

end Boost
