/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.TensorMath
import Submission.Boost.TensorTime
import Submission.Boost.TensorLoop
import Submission.Boost.Tables

noncomputable section
open scoped Classical
namespace Boost.Tensor

variable {I R A B : Type} {n s J : I → ℕ} {e : I → Val} {l : ℕ} {D : Domain}
  {K : Kernel l D} {d : R → Val}

theorem fast_update [Fintype A] {x : ∀ i, Fin (s i) → A} {j : ∀ i, Fin (s i)}
    (ss : Short n s) (fs : FastN n e s) (hx : FastV n e x)
    (hj : FastN n e (fun i => (j i).val)) (a : A) :
    FastV (s := s) n e (fun i => Function.update (x i) (j i) a) := by
  apply FastV.tab fs ss.slow
  have hk : FastN (n ∘ Sigma.fst) (ext e s) (fun t => (j t.1).val) := Fast.extend hj s
  have u : FastV (n ∘ Sigma.fst) (ext e s) (fun t => x t.1) := Fast.extend hx s
  have eq := FastN.eq FastN.idx hk ss.poly.index
    ((ss.poly.comp Sigma.fst).mono fun t => (j t.1).isLt.le)
  apply (FastP.ite eq (FastF.const a)
    (FastV.get u (fun t => t.2) FastN.idx (ss.poly.comp Sigma.fst))).congr
  intro t
  by_cases h : t.2 = j t.1
  · simp [h]
  · simp [h, Function.update_of_ne, (show t.2.val ≠ (j t.1).val from mt Fin.ext h)]

theorem fast_fixed_sum [Fintype A] (g : I → A → ℤ) (h : ∀ a, FastZ n e (fun i => g i a)) :
    FastZ n e (fun i => ∑ a, g i a) := by
  suffices ∀ t : Finset A, FastZ n e (fun i => ∑ a ∈ t, g i a) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using FastZ.const (n := n) (e := e) 0
  | @insert a t ha ih => simpa only [Finset.sum_insert ha] using FastZ.add (h a) ih

theorem Eval.product [Fintype A] {P : ∀ i, (Fin (s i) → A) → Prop}
    {f g : ∀ i, (Fin (s i) → A) → ℤ} (hf : Eval n e P f) (hg : Eval n e P g) :
    Eval n e P (fun i u => f i u * g i u) := by
  intro R p d x he hx hp
  exact FastZ.mul (hf p x he hx hp) (hg p x he hx hp)

theorem Eval.step {P : ∀ i, (Fin (s i) → D.W) → Prop}
    {h : ∀ i, (Fin (s i) → D.W) → ℤ} (ev : Eval n e P h)
    (ss : Short n s) (fs : FastN n e s) (v : ∀ i, Fin (s i) → Fin K.terms)
    (fv : FastV n e v) (j : ∀ i, Fin (s i)) (fj : FastN n e (fun i => (j i).val))
    (cl : ∀ i u x, P i u → below K u x → P i x)
    (M : Fin K.terms → D.W → D.W → ℤ) (supp : ∀ t u x, M t u x ≠ 0 → K.rel x u) :
    Eval n e P (fun i u => ∑ a, M (v i (j i)) (u (j i)) a * h i (Function.update u (j i) a)) := by
  intro R p d u he hu hp
  have fj' : FastN (n ∘ p) d (fun r => (j (p r)).val) := pullFast p he fj
  have fv' : FastV (n ∘ p) d (fun r => v (p r)) := pullFast p he fv
  have ft := FastV.get fv' (fun r => j (p r)) fj' (ss.poly.comp p)
  have fx := FastV.get hu (fun r => j (p r)) fj' (ss.poly.comp p)
  apply fast_fixed_sum
  intro a
  have hm : FastZ (n ∘ p) d (fun r => M (v (p r) (j (p r))) (u r (j (p r))) a) :=
    FastF.table ft (fun r t => .num (M t (u r (j (p r))) a)) fun t =>
      FastF.toInt fx (fun x => M t x a)
  have fu := fast_update (ss.comp p) (pullFast p he fs) hu fj' a
  apply Can.cond (FastF.test fx (K.rel a))
  · apply FastZ.mul (Fast.pull hm Subtype.val)
    exact ev (p ∘ Subtype.val) (fun r => Function.update (u r.val) (j (p r.val)) a)
      (Fast.pull he Subtype.val) (Fast.pull fu Subtype.val)
      (fun r => cl _ _ _ (hp r.val) (below_update r.property))
  · apply (Can.const 0).congr
    intro r
    have hzero : M (v (p r.val) (j (p r.val))) (u r.val (j (p r.val))) a = 0 :=
      Classical.byContradiction fun hne => r.property (supp _ _ _ hne)
    simp [hzero]

variable {z : ∀ i, Fin (J i) → Fin (s i) → D.W}
  {h f g : ∀ i, (Fin (s i) → D.W) → ℤ}

structure Task (n : I → ℕ) (e : I → Val) {s J : I → ℕ} {D : Domain}
    (z : ∀ i, Fin (J i) → Fin (s i) → D.W) : Prop where
  ss : Short n s
  fs : FastN n e s
  pj : Poly n J
  fj : FastN n e J
  tgt : ∀ i q j, z i q j ∈ D.tgt
  fz : FastV (n ∘ Sigma.fst) (ext e J) (fun j => z j.1 j.2)

theorem Task.transport (t : Task n e z) (p : R → I) (he : Fast (n ∘ p) d (e ∘ p)) :
    Task (n ∘ p) d (fun u => z (p u)) where
  ss := t.ss.comp p
  fs := pullFast p he t.fs
  pj := t.pj.comp p
  fj := pullFast p he t.fj
  tgt := fun u => t.tgt (p u)
  fz := Fast.comp (Fast.pair (Fast.extend he (J ∘ p)) FastN.idx)
    (Fast.pull t.fz fun u : Idx (J ∘ p) => ⟨p u.1, u.2⟩)

structure Ready (K : Kernel l D) (n : I → ℕ) (e : I → Val) {s J : I → ℕ}
    (z : ∀ i, Fin (J i) → Fin (s i) → D.W) (h : ∀ i, (Fin (s i) → D.W) → ℤ) : Prop where
  global : Eval n e (fun _ => cheap K) h
  localEval : Eval (n ∘ Sigma.fst) (ext e J) (fun j => below K (z j.1 j.2)) (fun j => h j.1)

theorem Ready.fromAll (hf : FastZ (n ∘ Sigma.fst)
    (fun j : Σ i, Fin (s i) → D.W => .pair (e j.1) (vec j.2)) (fun j => h j.1 j.2)) :
    Ready K n e z h where
  global := Eval.fromAll (fun _ => cheap K) hf
  localEval := by
    intro R p d x he hx _
    exact Fast.comp (Fast.pair (Fast.fst he) hx) (Fast.pull hf fun u => ⟨(p u).1, x u⟩)

theorem Ready.product (hf : Ready K n e z f) (hg : Ready K n e z g) :
    Ready K n e z (fun i u => f i u * g i u) where
  global := hf.global.product hg.global
  localEval := hf.localEval.product hg.localEval

theorem Ready.step (t : Task n e z) (ev : Ready K n e z h)
    (v : ∀ i, Fin (s i) → Fin K.terms) (fv : FastV n e v)
    (j : ∀ i, Fin (s i)) (fj : FastN n e (fun i => (j i).val))
    (M : Fin K.terms → D.W → D.W → ℤ) (supp : ∀ t u x, M t u x ≠ 0 → K.rel x u) :
    Ready K n e z (fun i u => ∑ a, M (v i (j i)) (u (j i)) a * h i (Function.update u (j i) a)) where
  global := ev.global.step t.ss t.fs v fv j fj (fun _ _ _ => cheap_of_below) M supp
  localEval := ev.localEval.step (t.ss.comp Sigma.fst) (Fast.extend t.fs J)
    (fun p => v p.1) (Fast.extend fv J) (fun p => j p.1) (Fast.extend fj J)
    (fun _ _ _ => below_trans) M supp

theorem Ready.answers (t : Task n e z) (ev : Ready K n e z h) :
    Can n e J (fun i => .tab (fun q => .num (h i (z i q)))) := by
  have hb := ev.localEval id (fun u => z u.1 u.2) .id t.fz (fun _ _ => K.refl _)
  exact (Can.tabBound (b := fun _ => 1) t.pj t.fj (fun i q => .num (h i (z i q))) (fun _ => Nat.one_pos)
    (Fast.any hb _)).le fun _ => by simp

end Boost.Tensor
