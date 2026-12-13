/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Pull
import Submission.Boost.Digits

noncomputable section
open scoped Classical
namespace Boost.Score

def count (d : ℕ) := (d*d)*(d*d)

def key {d : ℕ} (a b c z : Fin d) : Fin (count d) :=
  finProdFinEquiv (finProdFinEquiv (a,b),finProdFinEquiv (c,z))

def coords {d : ℕ} (left : Bool) (x : Fin (count d)) : Fin d × Fin d :=
  let y : Fin (d*d) × Fin (d*d) := finProdFinEquiv.symm x
  finProdFinEquiv.symm (if left then y.1 else y.2)

def weight {n d : ℕ} (left : Bool) (V : Fin n → Fin d → ℤ) (x : Fin (count d)) (a : Fin n) : ℤ :=
  V a (coords left x).1 * V a (coords left x).2

theorem weight_left {n d : ℕ} (V : Fin n → Fin d → ℤ) (a b c z : Fin d) (r : Fin n) :
    weight true V (key a b c z) r = V r a * V r b := by
  simp only [weight,coords,key,Equiv.symm_apply_apply,if_true]

theorem weight_right {n d : ℕ} (V : Fin n → Fin d → ℤ) (a b c z : Fin d) (r : Fin n) :
    weight false V (key a b c z) r = V r c * V r z := by
  simp [weight,coords,key]

variable {I : Type} {n d : I → ℕ} {e : I → Val}

theorem count_slow (sd : Slow n d) : Slow n (fun i => count (d i)) :=
  (sd.mul sd).mul (sd.mul sd)

theorem count_fast (fd : FastN n e d) : FastN n e (fun i => count (d i)) :=
  (fd.mul fd).mul (fd.mul fd)

theorem split_fast (pd : Poly n d) (fd : FastN n e d) (x : ∀ i, Fin (d i * d i))
    (fx : FastN n e (fun i => (x i).val)) :
    FastN n e (fun i => (finProdFinEquiv.symm (x i)).1.val) ∧
    FastN n e (fun i => (finProdFinEquiv.symm (x i)).2.val) := by
  have px : Poly n (fun i => (x i).val) := (pd.mul pd).mono fun i => (x i).isLt.le
  exact ⟨fx.div fd px pd,fx.mod fd px pd⟩

theorem coords_fast (pd : Poly n d) (fd : FastN n e d) (x : ∀ i, Fin (count (d i)))
    (fx : FastN n e (fun i => (x i).val)) (left : Bool) :
    FastN n e (fun i => (coords left (x i)).1.val) ∧
    FastN n e (fun i => (coords left (x i)).2.val) := by
  have h := split_fast (pd.mul pd) (fd.mul fd) x fx
  cases left
  · exact split_fast pd fd (fun i => (finProdFinEquiv.symm (x i)).2) h.2
  · exact split_fast pd fd (fun i => (finProdFinEquiv.symm (x i)).1) h.1

theorem key_fast (fd : FastN n e d) (a b c z : ∀ i, Fin (d i))
    (ha : FastN n e (fun i => (a i).val)) (hb : FastN n e (fun i => (b i).val))
    (hc : FastN n e (fun i => (c i).val)) (hz : FastN n e (fun i => (z i).val)) :
    FastN n e (fun i => (key (a i) (b i) (c i) (z i)).val) :=
  (hz.add (fd.mul hc)).add ((fd.mul fd).mul (hb.add (fd.mul ha)))

theorem weights {S : ∀ i, Finset (Fin (n i))} {V : ∀ i, Fin (n i) → Fin (d i) → ℤ}
    {w : ∀ i, Fin (n i) → ℤ} (pd : Poly n d) (fd : FastN n e d)
    (hf : Feed n d e S V w) (left : Bool) :
    Weights n (fun i => count (d i)) e (fun i => weight left (V i)) := by
  let k := fun i => count (d i)
  let J := Idx (n ∘ (Sigma.fst : Idx k → I))
  let p : J → I := fun a => a.1.1
  let u : J → Val := ext (ext e k) (n ∘ Sigma.fst)
  have hu' : Fast (n ∘ Sigma.fst) (ext e k) (e ∘ Sigma.fst) := Can.fst _ _
  have hu : Fast (n ∘ p) u (e ∘ p) := Fast.extend hu' (n ∘ Sigma.fst)
  have fx : FastN (n ∘ p) u (fun a => a.1.2.val) :=
    Fast.extend (FastN.idx (n := n) (e := e) (len := k)) (n ∘ Sigma.fst)
  have fa : FastN (n ∘ p) u (fun a => a.2.val) := Can.snd _ _
  have fd' : FastN (n ∘ p) u (d ∘ p) := Fast.comp hu (Fast.pull fd p)
  have hf' := hf.pull p hu
  have h := coords_fast (pd.comp p) fd' (fun a => a.1.2) fx left
  constructor
  · exact (hf'.entry (fun a => a.2) (fun a => (coords left a.1.2).1) fa h.1).mul
      (hf'.entry (fun a => a.2) (fun a => (coords left a.1.2).2) fa h.2)
  · obtain ⟨g,hg⟩ := hf.small
    apply (Poly.const (g*g)).mono
    intro a
    unfold weight
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (hg _ _ _) (hg _ _ _)

end Boost.Score
