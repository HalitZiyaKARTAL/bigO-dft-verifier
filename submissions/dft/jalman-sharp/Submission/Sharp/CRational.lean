import Submission.Sharp.CRate
import Submission.Sharp.ScheduleRegular
import Submission.Sharp.HRate
import Mathlib.Algebra.Module.Rat

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 1024

-- Sharp.CSchedule
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
open scoped Kronecker
variable {X I : Type} {n l : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable {ζ : ℂ}

def word {I X : Type} [Fintype X] [DecidableEq X]
    (V : I → Matrix X X ℂ) (w : List I) := (w.map V).prod

def batchTensor {k : ℕ} {X : Fin k → Type}
    (B : ∀ i, Matrix (X i) (X i) ℂ) : Matrix (∀ i, X i) (∀ i, X i) ℂ :=
  Matrix.of fun x y => ∏ i, B i (x i) (y i)

namespace Schedule
variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]

structure Step (I X : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] where
  active : Finset I
  R : Matrix (active × X) (active × X) ℂ
  mono : Matrix I I ℂ

def Step.inside (s : Step I X) : Matrix (I × X) (I × X) ℂ :=
  Matrix.of fun a b =>
    if u : a.1 ∈ s.active then
      if v : b.1 ∈ s.active then s.R (⟨a.1,u⟩,a.2) (⟨b.1,v⟩,b.2) else 0
    else if a = b then 1 else 0

def Step.eval (s : Step I X) : Matrix (I × X) (I × X) ℂ := (s.mono ⊗ₖ 1) * s.inside

def Step.ValidBounded (ζ : ℂ) {k : ℕ} (s : Step I X) (V : Fin k → Matrix X X ℂ) (p : ℕ) : Prop :=
  Sparse s.mono 1 ∧ (∀ i j, CWeak ζ 1 (s.mono i j)) ∧ s.R * s.R = 1 ∧
    ∃ (n : ℕ) (P : Fin n → Matrix s.active s.active ℂ) (w : Fin n → List (Fin k)),
      n ≤ 2^p ∧ (∀ i, Sparse (P i) 1) ∧ (∀ i j l, CWeak ζ 1 (P i j l)) ∧
      (∀ i, (w i).length ≤ p) ∧
      s.R = ∑ i, P i ⊗ₖ word V (w i)
end Schedule
end
end Sharp.Abel

/-! # Sparse calls and the initial triangular Fourier batch -/
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
open scoped Kronecker
variable {X I : Type} {m : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable {ζ : ℂ}
open Sharp.Abel.Schedule
def Schedule.ComplexShort : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ (ζ : ℂ) (r : ℕ), 1 ≤ r →
    ∀ (X : Type) [Fintype X] [DecidableEq X] (V : Fin (r*r) → Matrix X X ℂ),
    (∀ i, V i * V i = 1) → (∀ i j, V i * V j = V j * V i) →
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (s : List (Step I X)),
      0 < Fintype.card I ∧ Fintype.card I ≤ 2^(C*r*r) ∧
      s.length ≤ 2^(C*(r.log2+1)^2) ∧
      (s.map fun z => Real.sqrt (z.active.card : ℝ)).sum ≤ C * Real.sqrt (Fintype.card I) ∧
      (∀ z ∈ s, z.ValidBounded ζ V (C*r)) ∧
      (s.map Step.eval).prod = (1 : Matrix I I ℂ) ⊗ₖ word V (List.finRange (r*r))

def SparseCall (ζ : ℂ) (c h m r b p H : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (A : Matrix X X ℂ),
    Fintype.card X ≤ tower h (m+2) →
    Sparse A (2^(c*r*(b.sqrt+1))) → CBound ζ A (tower h (m+2)) →
    CPrice ζ A (p*r*(b.sqrt+1)) (tower H (m+2)) (tower H (m+2))

def Wide : Prop :=
  ∃ c h : ℕ, 1 ≤ c ∧ ∀ p H : ℕ, 1 ≤ p →
  ∃ d e : ℕ, 1 ≤ d ∧ ∀ (ζ : ℂ) (m r b : ℕ), 1 ≤ b → b ≤ r → r*r ≤ m →
    SparseCall ζ c h m r b p H →
    ∀ (X : Fin (r*r) → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
      (B : ∀ i, Matrix (X i) (X i) ℂ),
      Fintype.card (∀ i, X i) ≤ 2^m →
      (∀ i, Fintype.card (X i) ≤ 2^b) →
      (∀ i, CBound ζ (B i) m) → (∀ i, B i * B i = 1) →
      CPrice ζ (batchTensor B) (d*r*(b.sqrt+1)) (tower e (m+2)) (tower e (m+2))
end
end Sharp.Abel

-- Sharp.CCast
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
open scoped Kronecker
variable {X Y Z I J : Type} {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def cx (A : Matrix X Y ℚ) : Matrix X Y ℂ := A.map (fun a => (a:ℂ))
@[simp] theorem cx_apply (A : Matrix X Y ℚ) (x : X) (y : Y) :
    cx A x y = (A x y:ℂ) := rfl

@[simp] theorem cx_one [DecidableEq I] :
    cx (1 : Matrix I I ℚ) = 1 := by ext; simp [Matrix.one_apply,apply_ite (fun x : ℚ => (x:ℂ))]
@[simp] theorem cx_mul [Fintype Y] (A : Matrix X Y ℚ) (B : Matrix Y Z ℚ) :
    cx (A*B) = cx A * cx B := by ext; simp [Matrix.mul_apply]
@[simp] theorem cx_kron (A : Matrix X Y ℚ) (B : Matrix I J ℚ) :
    cx (A ⊗ₖ B) = cx A ⊗ₖ cx B := by ext; simp
theorem cx_sparse [Fintype X] [Fintype Y] {A : Matrix X Y ℚ} (h : Sharp.Sparse A n) :
    Sparse (cx A) n := by
  simpa [Sharp.Sparse,Sparse] using h

namespace Schedule
open Sharp.Schedule (pack pack_commutes Together)
open Sharp.Schedule.Regular (Bits)
variable [Fintype X] [DecidableEq X] {k : ℕ} {V : Fin k → Matrix X X ℂ}

structure Valid (V : Fin k → Matrix X X ℂ) : Prop where
  sq : ∀ i, V i * V i = 1
  together : Together V

theorem Valid.toggle (h : Valid V) (i : Fin k) (s : Bits k) :
    pack V (Sharp.Schedule.Bit.toggle i s) = V i * pack V s := by
  rw [Sharp.Schedule.Bit.toggle]
  split
  · rename_i u
    have e := h.together.adding (notMem_erase i s)
    rw [insert_erase u] at e
    rw [e,← mul_assoc,h.sq,one_mul]
  exact h.together.adding ‹_›
open Sharp.Schedule (Kind)
theorem Valid.action (h : Valid V) (w : List (Fin k)) (s : Bits k) :
    ∑ t, (Sharp.Clock.word (Sharp.Schedule.Regular.flip k) w s t:ℂ) • pack V t = pack V s * word V w := by
  induction w generalizing s with
  | nil =>
    simp [word,Sharp.Clock.word,Matrix.one_apply,apply_ite (fun x : ℚ => (x:ℂ)),ite_smul]
  | cons i w ih =>
    have e (t : Bits k) :
        Sharp.Clock.word (Sharp.Schedule.Regular.flip k) (i::w) s t = Sharp.Clock.word (Sharp.Schedule.Regular.flip k) w (Sharp.Schedule.Bit.toggle i s) t := by
      change (Sharp.Schedule.Bit.op i Kind.invertBit * Sharp.Clock.word (Sharp.Schedule.Regular.flip k) w) s t = _
      rw [Sharp.Schedule.Bit.action]
      exact one_mul _
    simp_rw [e]
    rw [ih,h.toggle,(pack_commutes (s:=s) (fun j _ => h.together i j)).eq,mul_assoc]
    rfl
end Schedule
end
end Sharp.Abel

/-! # Extension of rational circuits to complex scalars -/
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section

variable {X Y I : Type} {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {τ : ℕ}
variable {ζ : ℂ}

section
variable [Module ℚ V]

theorem wire_rat {S : Set V} {x : V} (h : HWire S x τ) : CWire ζ S x τ := by
  rcases h with h|⟨y,e,a,b,h⟩
  · exact .inl h
  exact .inr ⟨y,e,_,CWeak.rat b,h.trans (Rat.cast_smul_eq_qsmul ℂ a y).symm⟩

theorem make_rat {S T : Set V} (h : HMake S T n τ) : CMake ζ S T n τ := by
  induction h with
  | free a => exact .free fun _ e => wire_rat (a _ e)
  | add a b => exact .add (wire_rat a) (wire_rat b)
  | both _ _ a b => exact .both a b
  | trans _ _ a b => exact .trans a b
  | mono _ h a => exact .mono a h
  | grow _ h a => exact .grow a h
end

variable [Fintype X] {A : Matrix Y X ℚ} [Fintype I] [DecidableEq I]
    {f : Sharp.Flag I}

theorem circuit_rat (h : HCircuit A n τ) : CCircuit ζ (cx A) n τ := by
  intro V _ _ v
  let : Module ℚ V := Module.compHom V (algebraMap ℚ ℂ)
  have e : act (cx A) v = Sharp.act A v := by
    funext i
    exact sum_congr rfl fun j _ => Rat.cast_smul_eq_qsmul ℂ _ _
  rw [e]
  exact make_rat (h V v)

def cf (f : Sharp.Flag I) : Flag I :=
  ⟨cx f.U,cx f.V,by rw [←cx_mul,f.uv,cx_one],by rw [←cx_mul,f.vu,cx_one],f.rank,f.len,f.lt⟩

@[simp] theorem cf_flat (I : Type) [Fintype I] [DecidableEq I] :
    cf (Sharp.Flag.flat I) = Flag.flat I := by simp [cf,Sharp.Flag.flat,Flag.flat]
omit [Fintype X] in
theorem spec_rat {M : Matrix (I × Y) (I × X) ℚ} (h : f.Spec M A) :
    (cf f).Spec (cx M) (cx A) := by
  intro i j e
  have q : (cf f).change (cx M) i j = cx (f.change M i j) := by
    ext
    simp [cf,Flag.change,Sharp.Flag.change,block,Sharp.block,Matrix.sum_apply]
  rw [q,h _ _ e]
  split
  · rfl
  · ext; simp

theorem flagged_rat (h : HFlagged f A n τ) : CFlagged ζ (cf f) (cx A) n τ := by
  obtain ⟨M,s,c⟩ := h
  exact ⟨_,spec_rat s,circuit_rat c⟩

theorem rate_rat {A : Matrix X X ℚ} (h : HRate f A n τ) : CRate ζ (cf f) (cx A) n τ :=
  flagged_rat h
end
end Sharp.Abel
