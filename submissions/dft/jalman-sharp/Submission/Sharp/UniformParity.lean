import Submission.Sharp.UniformTile
import Submission.Sharp.RowSubset

set_option autoImplicit false

set_option maxHeartbeats 120000
set_option maxRecDepth 7800
set_option synthInstance.maxSize 1100

/-! # Running each slot simultaneously across the control coordinates -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
open Marker

namespace Team
variable {L g : ℕ}

abbrev Pad (g L : ℕ) := Fin g → Fin L
end Team
end
end Sharp.Uniform

/-! # Active words preserve the activation mask and remain involutions -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
open Marker

namespace Team
variable {I : Type} [Fintype I] [DecidableEq I] {i : I} {k L g : ℕ}

variable {s : Slot k L}

def mask (s : Slot k L) {g : ℕ} (u : Pad g L) :=
  univ.filter fun i => u i ∈ s.active

@[simp] theorem mem_mask {u : Pad g L} {i : Fin g} : i ∈ mask s u ↔ u i ∈ s.active := by
  simp [mask]

abbrev Fiber (s : Slot k L) {g : ℕ} (f : Finset (Fin g)) := {u : Pad g L // mask s u = f}

theorem active {f : Finset (Fin g)} (u : Fiber s f) (i : Fin g) :
    u.val i ∈ s.active ↔ i ∈ f := by rw [← mem_mask,u.property]
end Team
end
end Sharp.Uniform

/-! # Computing the action of one active slot on its mask fiber -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
open Marker

namespace Team
variable {I : Type} [Fintype I] [DecidableEq I] {i j : I} {k L g : ℕ}

open Function
variable {s : Slot k L} {f : Finset (Fin g)}

def head (i : f) (u : Fiber s f) : s.active :=
  ⟨u.val i,(active _ _).mpr i.property⟩

def touch (s : Slot k L) {f : Finset (Fin g)} (i : f) (t : Fin s.n) : Sq (Fiber s f) :=
  Matrix.of fun u v => if update u.val i (v.val i) = v.val
    then s.P t (head i u) (head i v) else 0

theorem touch_ne {i : f} {t : Fin s.n} {u v : Fiber s f} (h : touch s i t u v ≠ 0) :
    update u.val i (v.val i) = v.val ∧ s.P t (head i u) (head i v) ≠ 0 := by
  rw [touch,Matrix.of_apply] at h
  split at h
  · exact ⟨by assumption,h⟩
  · contradiction

theorem touch_sparse (i : f) {t : Fin s.n} (sp : Sparse (s.P t) 1) :
    Sparse (touch s i t) 1 := by
  constructor
  · refine Sharp.width.of_single ?_
    intro u v w hv hw
    obtain ⟨a,b⟩ := touch_ne hv
    obtain ⟨c,d⟩ := touch_ne hw
    have e : v.val i = w.val i := congrArg Subtype.val (sp.rows.single _ _ _ b d)
    rw [e] at a
    exact Subtype.ext (a.symm.trans c)
  · refine Sharp.width.of_single ?_
    intro u v w hv hw
    obtain ⟨a,b⟩ := touch_ne hv
    obtain ⟨c,d⟩ := touch_ne hw
    have e : v.val i = w.val i := congrArg Subtype.val (sp.cols.single _ _ _ b d)
    apply Subtype.ext
    funext j
    by_cases q : j=i.val
    · exact q.symm ▸ e
    simpa [q] using congrFun (a.trans c.symm) j
end Team
end
end Sharp.Uniform

/-! # The parity support of a product of stamped involutions -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
open Marker

namespace Team
variable {I : Type} [Fintype I] [DecidableEq I] {i j : I}

variable {d m : ℕ}

def hits (F : Fin d → Finset I) (x : I) : ℕ := ∑ j, if x ∈ F j then 1 else 0

def support (F : Fin d → Finset I) := univ.filter fun x => hits F x % 2 = 1

theorem support_le (F : Fin d → Finset I) (le : ∀ j, (F j).card ≤ m) :
    (support F).card ≤ d*m := by
  rw [support,card_filter]
  calc
    _ ≤ ∑ x, hits F x := sum_le_sum fun x _ => by split <;> omega
    _ = ∑ j, (F j).card := by
      unfold hits
      rw [sum_comm]
      exact sum_congr rfl fun j _ => by simp
    _ ≤ d*m := by simpa using sum_le_sum (s:=univ) (fun i _ => le i)
end Team
end
end Sharp.Uniform
