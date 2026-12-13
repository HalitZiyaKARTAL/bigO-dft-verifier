/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Fast

noncomputable section
open scoped Classical
namespace Boost

variable {I A B C : Type} {n f s : I → ℕ} {e : I → Val} {k : ℕ}

theorem FastN.table (hf : FastN n e f) (hk : ∀ i, f i < k) (tab : I → ℕ → Val)
    (h : ∀ a, Fast n e (fun i => tab i a)) : Fast n e (fun i => tab i (f i)) := by
  have hp : Poly n f := (Poly.const k).mono (fun i => (hk i).le)
  suffices ha : ∀ l : ℕ, Fast n e (fun i => if f i < l then tab i (f i) else .num 0) by
    simpa [hk] using ha k
  intro l
  induction l with
  | zero => simpa using (Can.const (n := n) (e := e) 0)
  | succ l ih =>
    apply ((hf.eq (.const l) hp (.const l)).ite (h l) ih).congr
    intro i
    by_cases he : f i = l
    · simp [he]
    · simp [he, show f i < l+1 ↔ f i < l by omega]

theorem FastN.lookup (hf : FastN n e f) (hk : ∀ i, f i < k) (g : ℕ → ℕ) :
    FastN n e (fun i => g (f i)) := hf.table hk (fun _ v => .nat (g v)) fun _ => .const _

variable [Fintype A] [Fintype B] [Fintype C] {x : I → A} {y : I → B}

theorem enc_lt (a : A) : enc a < Fintype.card A := ((Fintype.equivFin A) a).isLt

theorem enc_injective : Function.Injective (enc (A := A)) :=
  fun _ _ he => (Fintype.equivFin A).injective (Fin.ext he)

theorem enc_poly (n : I → ℕ) (x : I → A) : Poly n (fun i => enc (x i)) :=
  (Poly.const (Fintype.card A)).mono fun i => (enc_lt (x i)).le

theorem FastF.const (a : A) : FastF n e (fun _ => a) := Can.const _

theorem FastF.table (hx : FastF n e x) (tab : I → A → Val) (h : ∀ a, Fast n e (fun i => tab i a)) :
    Fast n e (fun i => tab i (x i)) := by
  let table (i : I) (j : ℕ) := if hj : j < Fintype.card A then
    tab i ((Fintype.equivFin A).symm ⟨j,hj⟩) else .num 0
  have he (j : ℕ) : Fast n e (fun i => table i j) := by
    by_cases hj : j < Fintype.card A
    · simpa only [table,dif_pos hj] using h ((Fintype.equivFin A).symm ⟨j,hj⟩)
    · simpa only [table,dif_neg hj] using (Can.const (e := e) (n := n) 0)
  apply (FastN.table (f := fun i => enc (x i)) hx (fun i => enc_lt _) table he).congr
  intro i
  simp [table,enc]

theorem FastF.toNat (hx : FastF n e x) (g : A → ℕ) : FastN n e (fun i => g (x i)) :=
  hx.table (fun _ a => .nat (g a)) fun _ => Can.const _

theorem FastF.toInt (hx : FastF n e x) (g : A → ℤ) : FastZ n e (fun i => g (x i)) :=
  hx.table (fun _ a => .num (g a)) fun _ => Can.const _

theorem FastF.test (hx : FastF n e x) (g : A → Prop) : FastP n e (fun i => g (x i)) :=
  hx.toInt (fun a => if g a then 1 else 0)

theorem FastF.ofNat (x : I → A) (g : ℕ → A) (hf : FastN n e f) (hk : ∀ i, f i < k)
    (heq : ∀ i, g (f i) = x i) : FastF n e x := by
  apply (hf.lookup hk (fun v => enc (g v))).congr
  intro i
  simp [heq,item]

theorem FastF.map (hx : FastF n e x) (g : A → B) : FastF n e (fun i => g (x i)) :=
  hx.toNat (fun a => enc (g a))

theorem FastF.zip (hx : FastF n e x) (hy : FastF n e y) (g : A → B → C) :
    FastF n e (fun i => g (x i) (y i)) :=
  hx.table (fun i a => item (g a (y i))) fun a => hy.map (g a)

theorem FastF.eq {z : I → A} (hx : FastF n e x) (hz : FastF n e z) : FastP n e (fun i => x i = z i) := by
  simpa only [enc_injective.eq_iff] using FastN.eq hx hz (enc_poly n x) (enc_poly n z)

variable {v : ∀ i, Fin (s i) → A}

theorem FastV.get (hv : FastV n e v) (j : ∀ i, Fin (s i)) (hj : FastN n e (fun i => (j i).val))
    (ps : Poly n s) : FastF n e (fun i => v i (j i)) :=
  Fast.get (f := fun i t => item (v i t)) hv j hj ps

theorem FastV.tab (fs : FastN n e s) (ss : Slow n s) (v : ∀ i, Fin (s i) → A)
    (body : FastF (n ∘ Sigma.fst) (ext e s) (fun j => v j.1 j.2)) : FastV n e v :=
  Fast.tab fs ss (fun i t => item (v i t)) body

end Boost
