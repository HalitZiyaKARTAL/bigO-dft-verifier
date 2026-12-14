/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.TensorStage
import Submission.Boost.RadixMath
import Submission.Boost.Digits

noncomputable section
open scoped Classical
namespace Boost.Tensor

variable {l : ℕ} {D : Domain} {K : Kernel l D} {A : Type} [Fintype A]

section Grid

variable {s J : ℕ}

def bucket (a : Fin s → Finset A) (h : (Fin s → A) → ℤ) : Val :=
  .hist (fun k => Radix.code ((Radix.enum a k).val)) (fun k => h ((Radix.enum a k).val))

theorem bucket_eq (a : Fin s → Finset A) (h : (Fin s → A) → ℤ) (x : Fin s → A)
    (hx : ∀ i, x i ∈ a i) :
    (∑ k, if Radix.code ((Radix.enum a k).val) = Radix.code x
      then h ((Radix.enum a k).val) else 0) = h x := by
  rw [Finset.sum_eq_single ((Radix.enum a).symm ⟨x,hx⟩)]
  · simp
  · intro k _ hk
    apply if_neg
    intro he
    apply hk
    exact (Equiv.eq_symm_apply (Radix.enum a)).mpr (Subtype.ext (Radix.code_injective he))
  · simp

def enabled (K : Kernel l D) (priv : Bool) (c : Group l s) : Prop :=
  if priv then ¬ low K c else low K c

def cell (K : Kernel l D) (priv : Bool) (a : Fin s → Finset D.W) (h : (Fin s → D.W) → ℤ)
    (c : Group l s) : Val :=
  if enabled K priv c then bucket (tile K a c) h else .num 0

def grid (K : Kernel l D) (priv : Bool) (a : Fin s → Finset D.W) (h : (Fin s → D.W) → ℤ) : Val :=
  .tab (fun k => cell K priv a h (Radix.all s k))

def store (K : Kernel l D) (z : Fin J → Fin s → D.W) (h : (Fin s → D.W) → ℤ) : Val :=
  .pair (grid K false (fun _ => Finset.univ) h) (.tab (fun q => grid K true (near K (z q)) h))

end Grid

variable {I : Type} {n s J : I → ℕ} {e : I → Val} {x : ∀ i, Fin (s i) → D.W}
  {c : ∀ i, Group l (s i)} {a : ∀ i, Fin (s i) → Finset D.W}

theorem fast_tags (K : Kernel l D) (ss : Short n s) (fs : FastN n e s) (fx : FastV n e x) :
    FastV n e (fun i => tags K (x i)) := by
  apply FastV.tab fs ss.slow
  exact FastF.map (FastV.get (v := fun j : Idx s => x j.1) (Fast.extend fx s)
    (fun j => j.2) FastN.idx (ss.poly.comp Sigma.fst)) (tag K)

theorem fast_low (K : Kernel l D) (ss : Short n s) (fs : FastN n e s) (fc : FastV n e c) :
    FastP n e (fun i => low K (c i)) := by
  have fb := FastF.toNat (FastV.get (v := fun j : Idx s => c j.1) (Fast.extend fc s)
    (fun j => j.2) FastN.idx (ss.poly.comp Sigma.fst)) Fin.val
  have ft : FastN n e (fun i => ∑ j, (c i j).val) := by
    apply ((Can.sum ss.poly fs (fun i j => ((c i j).val : ℤ)) (FastN.cast fb)).fast ss.slow).congr
    intro i
    simp [Val.nat]
  have pt : Poly n (fun i => ∑ j, (c i j).val) := by
    apply (ss.poly.mul (.const (2^l))).mono
    intro i
    calc
      _ ≤ ∑ _j : Fin (s i), 2^l := Finset.sum_le_sum (fun j _ => Nat.le_of_lt_succ (c i j).isLt)
      _ = _ := by simp
  exact FastN.le ft (fs.mul (.const K.cut)) pt (ss.poly.mul (.const K.cut))

theorem fast_enabled (K : Kernel l D) (priv : Bool) (ss : Short n s) (fs : FastN n e s)
    (fc : FastV n e c) : FastP n e (fun i => enabled K priv (c i)) := by
  cases priv
  · exact fast_low K ss fs fc
  · exact FastP.not (fast_low K ss fs fc)

theorem fast_tile (K : Kernel l D) (ss : Short n s) (fs : FastN n e s) (fa : FastV n e a)
    (fc : FastV n e c) : FastV n e (fun i => tile K (a i) (c i)) := by
  apply FastV.tab fs ss.slow
  exact FastF.zip (FastV.get (v := fun j : Idx s => a j.1) (Fast.extend fa s)
      (fun j => j.2) FastN.idx (ss.poly.comp Sigma.fst))
    (FastV.get (v := fun j : Idx s => c j.1) (Fast.extend fc s)
      (fun j => j.2) FastN.idx (ss.poly.comp Sigma.fst))
    (fun t b => t.filter (fun u => tag K u = b))

theorem fast_near (K : Kernel l D) (ss : Short n s) (fs : FastN n e s) (fx : FastV n e x) :
    FastV n e (fun i => near K (x i)) := by
  apply FastV.tab fs ss.slow
  exact FastF.map (FastV.get (v := fun j : Idx s => x j.1) (Fast.extend fx s)
    (fun j => j.2) FastN.idx (ss.poly.comp Sigma.fst))
    (fun u => Finset.univ.filter (fun v => K.rel v u))

end Boost.Tensor
