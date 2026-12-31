import Submission.Sharp.HPrice

set_option autoImplicit false

namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {X Y Z I J : Type} {n : ℕ}
variable {τ : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable [Fintype X] [Fintype J]

theorem HCircuit.select {S : J → Type} (A : ∀ i, Matrix (S i) X ℚ) (g : J → ℕ)
    (h : ∀ i, HCircuit (A i) (g i) τ) (r : Y → J) (v : ∀ y, S (r y)) :
    HCircuit (Matrix.of fun y x => A (r y) (v y) x) (∑ i, g i) τ := by
  intro V _ _ a
  refine (HMake.all univ (fun i => Set.range (act (A i) a)) g (fun i _ => h i V a)).output ?_
  rintro _ ⟨y,rfl⟩
  exact ⟨r y,mem_univ _,v y,rfl⟩
variable [Fintype I] [DecidableEq I] {f : Flag I}

theorem HFlagged.select {S : J → Type} (A : ∀ i, Matrix (S i) X ℚ) (g : J → ℕ)
    (h : ∀ i, HFlagged f (A i) (g i) τ) (r : Y → J) (v : ∀ y, S (r y)) :
    HFlagged f (Matrix.of fun y x => A (r y) (v y) x) (∑ i, g i) τ := by
  choose M spec p using h
  refine ⟨_,?_,HCircuit.select (S:=fun i => I × S i) M g p
    (fun y : I × Y => r y.2) (fun y => (y.1,v y.2))⟩
  intro i j le
  ext y x
  have e := congrArg (fun B : Matrix (S (r y)) X ℚ => B (v y) x) (spec (r y) i j le)
  by_cases ij : i = j <;> simpa [Flag.change_apply,ij] using e

theorem HFlagged.pad [Fintype Z] {A : Matrix Y X ℚ}
    (c : Z → X) (hc : Function.Injective c)
    (outside : ∀ y x, A y x ≠ 0 → ∃ z, c z = x)
    (h : HFlagged f (A.submatrix id c) n τ) [Fintype Y] : HFlagged f A n τ := by
  classical
  let D : Matrix Z X ℚ := Matrix.of fun z x => if c z = x then 1 else 0
  have p : HFlagged f D 0 0 := by
    apply HFlagged.cheap
    · intro z x
      simp only [D,Matrix.of_apply]
      split
      · exact Weak.one
      · exact Weak.zero
    intro i j k hj hk
    simp [D] at hj hk
    exact hj.symm.trans hk
  apply (h.mul p).of_eq
  ext y x
  rw [Matrix.mul_apply]
  by_cases inside : ∃ z, c z = x
  · obtain ⟨z,rfl⟩ := inside
    simp [D,hc.eq_iff,mul_ite]
  · rw [show A y x = 0 by by_contra ne;exact inside (outside y x ne)]
    exact sum_eq_zero fun z _ => by simp [D,show c z ≠ x from fun e => inside ⟨z,e⟩]

theorem HFlagged.assemble {S T : J → Type} [∀ j, Fintype (S j)] [∀ j, Fintype (T j)]
    (A : Matrix Y X ℚ) (r : ∀ j, S j → Y) (c : ∀ j, T j → X)
    (cr : ∀ y, ∃ j u, r j u = y)
    (ic : ∀ j, Function.Injective (c j))
    (supp : ∀ j u x, A (r j u) x ≠ 0 → ∃ v, c j v = x)
    (g : J → ℕ)
    (h : ∀ j, HFlagged f (A.submatrix (r j) (c j)) (g j) τ) :
    HFlagged f A (∑ j, g j) τ := by
  choose t z e using cr
  have b (j : J) : HFlagged f (A.submatrix (r j) id) (g j) τ :=
    HFlagged.pad (c j) (ic j) (supp j) (h j)
  apply (HFlagged.select (S:=S) _ _ b t z).of_eq
  ext y x
  simp [e]

theorem HFlagged.extend {A : Matrix X X ℚ} [Fintype Z]
    (i : Z → X) (inj : Function.Injective i)
    (h : HFlagged f (A.submatrix i i) n τ)
    (inward : ∀ z x, A (i z) x ≠ 0 → ∃ z', i z' = x)
    (w : ∀ x, (¬∃ z, i z = x) → ∀ y, Weak τ (A x y))
    (outer : ∀ x, (¬∃ z, i z = x) → ∀ y, A x y ≠ 0 → x = y) :
    HFlagged f A n τ := by
  classical
  let B := Matrix.of fun x y => if ∃ z, i z = x then 0 else A x y
  have hb : HFlagged f B 0 τ := by
    apply HFlagged.cheap
    · intro x y
      simp only [B,Matrix.of_apply]
      split
      · exact Weak.zero
      · exact w x ‹_› y
    intro x y z hy hz
    by_cases hx : ∃ a, i a = x
    · simp [B,hx] at hy
    exact (outer x hx y (by simpa [B,hx] using hy)).symm.trans
      (outer x hx z (by simpa [B,hx] using hz))
  have hi : HFlagged f (A.submatrix i id) n τ := HFlagged.pad i inj inward h
  obtain ⟨M,hm,cm⟩ := hi
  obtain ⟨N,hn,cn⟩ := hb
  let r (x : X) := if h : ∃ z, i z = x then Sum.inl h.choose else Sum.inr x
  let W := Matrix.of fun a b : I × X =>
    Sum.elim (fun z => M (a.1,z) b) (fun x => N (a.1,x) b) (r a.2)
  refine ⟨W,?_,?_⟩
  · intro j k le
    ext x y
    by_cases e : ∃ z, i z = x
    · have a := congrArg (fun T : Matrix Z X ℚ => T e.choose y) (hm j k le)
      by_cases jk : j = k <;> simpa [Flag.change_apply,W,r,e,jk,e.choose_spec] using a
    · have a := congrArg (fun T : Matrix X X ℚ => T x y) (hn j k le)
      by_cases jk : j = k <;> simpa [Flag.change_apply,W,r,B,e,jk] using a
  · intro V _ _ v
    apply ((cm V v).both (cn V v)).output
    rintro _ ⟨⟨j,x⟩,rfl⟩
    cases e : r x with
    | inl z => exact .inl ⟨(j,z),by simp [act,W,e]⟩
    | inr y => exact .inr ⟨(j,y),by simp [act,W,e]⟩
end
end Sharp
