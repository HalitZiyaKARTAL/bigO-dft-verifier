import Submission.Sharp.CSwitch

set_option autoImplicit false

namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
open scoped Kronecker
variable {X I J : Type} {n m l : ℕ}

set_option synthInstance.maxSize 1024
variable {τ σ : ℕ}
variable {ζ : ℂ}
variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] {a d h : ℕ}

variable [AddCommGroup X] (T : Tone X)

namespace Switch
open Slide
variable {K : Type} [Fintype K] [DecidableEq K] {f : Flag K}
  {p z H : ℕ}

omit [AddCommGroup X] in
theorem diag (f : Flag K) {u : X → ℂ} (v : ∀ x, CWeak ζ τ (u x)) :
    CRate ζ f (tensor fun _ : I => Matrix.diagonal u) 0 (Fintype.card I*τ) := by
  rw [tensor_diagonal]
  apply CRate.diagonal
  intro x
  rw [←card_univ]
  exact CWeak.prod _ fun _ _ => v _

theorem strip (c : Fintype.card X ≤ 2^n) (u : CBound ζ T.matrix σ)
    (h : CRate ζ f (tensor fun _ : I => W T) p τ) :
    CRate ζ f ((1 : Sq (I → Bool)) ⊗ₖ tensor (fun _ : I => (T.matrix ⊗ₖ T.matrix)))
      p (Fintype.card I*(n+σ) + τ + Fintype.card I*σ) := by
  have v : CRate ζ f (tensor fun _ : I => Matrix.reindex (row X) (Equiv.refl _) (W T)) p τ :=
    (h.reindex ((Equiv.refl I).arrowCongr (row X)) (Equiv.refl _)).of_eq rfl
  have r : ∀ x, CWeak ζ σ (diagR T x) := fun _ => u _ _
  have l : ∀ x, CWeak ζ (n+σ) (diagL T x) := fun x => (CWeak.nat c).mul (r x)
  have y := (((diag f l).mul v).mul (diag f r))
  simp only [tensor_mul,peel,zero_add,add_zero] at y
  let α := Equiv.arrowProdEquivProdArrow I (fun _ => Bool) (fun _ => X × X)
  apply (y.reindex α α).of_eq
  rw [tensor_kron (fun _ => (1:Sq Bool)) (fun _ => T.matrix ⊗ₖ T.matrix),tensor_one]

theorem strip_batch (c : Fintype.card X ≤ 2^n) (u : CBound ζ T.matrix σ)
    (h : CBatch ζ (tensor fun _ : I => W T) p z H τ) :
    CBatch ζ (tensor fun _ : I => (T.matrix ⊗ₖ T.matrix))
      p (z+Fintype.card I) H (Fintype.card I*(n+σ) + τ + Fintype.card I*σ) := by
  obtain ⟨K,fi,di,f,a,s,l,r⟩ := h
  exact CBatch.fold (I:=I → Bool) ⟨K,fi,di,f,a,s,l,strip T c u r⟩
    Fintype.card_pos (by simp)

theorem strip_profile {M : ℕ} {v : Product.Profile M} (c : Fintype.card X ≤ 2^n)
    (u : CBound ζ T.matrix σ) (rep : Product.Rep T.matrix v)
    (h : CBatch ζ (tensor fun _ : I => W T) p z H τ) :
    CBatch ζ (Product.tone ((2*Fintype.card I) • v)).matrix
      p (z+Fintype.card I) H (Fintype.card I*(n+σ) + τ + Fintype.card I*σ) := by
  have m := (rep.kron rep).tensor I
  rw [← two_smul ℕ v,←mul_smul,mul_comm (Fintype.card I)] at m
  exact m.batch (Product.standard _) (strip_batch T c u h)
end Switch

omit [AddCommGroup X] in
omit [DecidableEq X] in
theorem CRate.uncurry [Fintype J] [DecidableEq J] {A : Sq X} {K : Type}
    [Fintype K] [DecidableEq K] {f : Flag K}
    (h : CRate ζ f (tensor fun _ : I => tensor fun _ : J => A) n τ) :
    CRate ζ f (tensor fun _ : I × J => A) n τ := by
  let d := (Equiv.curry I J X).symm
  apply (h.reindex d d).of_eq
  ext x y
  rw [tensor_apply,Fintype.prod_prod_type]
  rfl
end
end Sharp.Abel
