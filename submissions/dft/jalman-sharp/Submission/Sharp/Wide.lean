import Submission.Sharp.WideBudget
import Submission.Sharp.CCommon

set_option autoImplicit false

set_option maxHeartbeats 1300000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 2048

/-! # Summing costs over the active controls -/
namespace Sharp.Abel.Wide
open Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X I J L : Type} {n p q b : ℕ}
open Sharp.Abel.Schedule
variable {ζ : ℂ} {C a τ : ℕ}
variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]

theorem extend [Fintype J] [DecidableEq J] {f : Flag J}
    (s : Step I X) (h : CFlagged ζ f s.R n τ) : CFlagged ζ f s.inside n τ := by
  let i : (s.active × X) → (I × X) := fun y => (y.1.val,y.2)
  have inj : Function.Injective i := by
    intro a b e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (@Prod.snd I X) e)
  apply CFlagged.extend i inj
  · apply h.of_eq
    ext ⟨a,x⟩ ⟨b,y⟩
    simp [i,Step.inside,a.property,b.property]
  · rintro ⟨a,x⟩ ⟨b,y⟩ nz
    have hb : b ∈ s.active := by
      by_contra out
      simp [i,Step.inside,a.property,out] at nz
    exact ⟨(⟨b,hb⟩,y),rfl⟩
  · rintro ⟨a,x⟩ out ⟨b,y⟩
    have ha : a ∉ s.active := fun e => out ⟨(⟨a,e⟩,x),rfl⟩
    simp only [Step.inside,Matrix.of_apply,dite_eq_right ha]
    split
    · exact CWeak.one
    · exact CWeak.zero
  · rintro ⟨a,x⟩ out ⟨b,y⟩ nz
    have ha : a ∉ s.active := fun e => out ⟨(⟨a,e⟩,x),rfl⟩
    by_contra ne
    simp [Step.inside,ha,ne] at nz

theorem step_budget (s : Step I X) (u : Sparse s.mono 1) (b : CBound ζ s.mono 1) (h : CPrice ζ s.R n a τ) :
    CBudget ζ s.eval (s.active.card * Fintype.card X * n) a (1+τ) := by
  obtain ⟨J,fj,dj,f,p,q,w,g⟩ := h.budget
  have v := ((u.hcheap b).copyRight X).flag f
  rw [mul_zero,mul_zero] at v
  rw [Fintype.card_prod,Fintype.card_coe] at g
  exact (v.mul (extend s g)).budget p q w (by rw [zero_add])

theorem book (S : List (Step I X))
    (h : ∀ z ∈ S, CBudget ζ z.eval (z.active.card * Fintype.card X * n) a τ) :
    CBudget ζ (S.map Step.eval).prod
      ((S.map fun z => z.active.card).sum * Fintype.card X * n) (a^S.length) (S.length*τ) := by
  induction S with
  | nil => simpa using (CCircuit.one (ζ:=ζ) (X:= I × X)).budget_one
  | cons z S ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.prod_cons,List.length_cons,pow_succ',Nat.succ_mul,add_comm (S.length*τ),
      add_mul,add_mul]
    exact (h z (List.mem_cons_self ..)).mul (ih (fun j hj => h _ (List.mem_cons_of_mem _ hj)))

theorem active_bound (S : List (Step I X))
    (u : (S.map fun z => Real.sqrt (z.active.card : ℝ)).sum ≤ C * Real.sqrt (Fintype.card I)) :
    (S.map fun z => z.active.card).sum ≤ C * Fintype.card I := by
  have aux (L : List (Step I X)) :
      (((L.map fun z => z.active.card).sum:ℕ) : ℝ) ≤
        (L.map fun z => Real.sqrt (z.active.card : ℝ)).sum * Real.sqrt (Fintype.card I) := by
    induction L with
    | nil => simp
    | cons z L ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.cast_add,add_mul]
      apply add_le_add _ ih
      have h := Real.sqrt_le_sqrt (show (z.active.card : ℝ) ≤ Fintype.card I from
        by exact_mod_cast card_le_univ z.active)
      exact (Real.mul_self_sqrt (by positivity : 0 ≤ (z.active.card:ℝ))).symm.le.trans
        (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
  have b := (aux S).trans (mul_le_mul_of_nonneg_right u (Real.sqrt_nonneg _))
  rw [mul_assoc,Real.mul_self_sqrt (by positivity)] at b
  exact_mod_cast b
end
end Sharp.Abel.Wide

/-! # A single active step with elementary bounds -/
namespace Sharp.Abel.Wide
open Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {I : Type} {n p b d m : ℕ}
open Sharp.Abel.Schedule
variable {ζ : ℂ} {H C r : ℕ}
variable [Fintype I] [DecidableEq I]

namespace Context
variable (s : Context C m r b)

include s

theorem step {D : Fin (r*r) → Type}
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Nonempty (D i)]
    {B : ∀ i, Square (D i)} {z : Step I (∀ i, D i)}
    (call : SparseCall ζ (offer C) (depth C) m r b p H)
    (ci : Fintype.card I ≤ 2^(C*r*r)) (hp : 1 ≤ p)
    (d : Fintype.card (∀ i, D i) ≤ 2^m) (cap : ∀ i, Fintype.card (D i) ≤ 2^b)
    (bounds : ∀ i, CBound ζ (B i) m) (sq : ∀ i, B i * B i = 1)
    (h : z.ValidBounded ζ (put B) (C*r)) :
    CBudget ζ z.eval (z.active.card * Fintype.card (∀ i, D i) * (5*p*r*(b.sqrt+1)))
      (tower (bill C H) (m+2)) (1+tower (bill C H) (m+2)) := by
  obtain ⟨u,v,_,n,P,w,num,sp,ph,len,eq⟩ := h
  have a : Fintype.card z.active ≤ 2^(C*r*r) :=
    by rw [Fintype.card_coe]; exact (card_le_univ _).trans ci
  have one : 1 ≤ roomSize C m := le_trans (by decide : 1 ≤ 3) s.supply.room.base
  have y (i) : CBound ζ (P i) (roomSize C m) := fun j l => (ph i j l).mono one

  apply step_budget z u v
  rw [eq]
  exact s.collected_price call a d
    (gather num s.calls sp y len cap (fun i => (bounds i).grow weak) sq s.supply
      (s.enough a d)) hp
omit [DecidableEq I] in
theorem schedule_batch {l : ℕ} (H : ℕ)
    (len : l ≤ 2^(C*(r.log2+1)^2)) (ci : Fintype.card I ≤ 2^(C*r*r)) :
    tower (bill C H) (m+2)^l * Fintype.card I ≤ tower (finalDepth C H) (m+2) :=
  (tower.mul' (tower.pow' (le_refl (tower (bill C H) (m+2))) (len.trans s.steps))
    (ci.trans s.controls)).trans (tower.depth _ (by unfold finalDepth bill;omega))

theorem schedule_height {l : ℕ} (H : ℕ)
    (len : l ≤ 2^(C*(r.log2+1)^2)) :
    l*(1+tower (bill C H) (m+2)) ≤ tower (finalDepth C H) (m+2) :=
  (tower.mul' (len.trans s.steps) (tower.add' (tower.const 1 _)
    (le_refl (tower (bill C H) (m+2))))).trans (tower.depth _
      (by unfold finalDepth bill;omega))
end Context
end
end Sharp.Abel.Wide

/-! # Wide involutory tensor products from a short schedule -/
namespace Sharp.Abel
open Wide
open Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X I : Type} {p b m : ℕ}

theorem wide (short : Schedule.ComplexShort) : Wide := by
  obtain ⟨C,hc,source⟩ := short
  refine ⟨offer C,depth C,Nat.mul_pos (by omega) hc,?_⟩
  intro p H hp
  refine ⟨C*(5*p),finalDepth C H,Nat.mul_pos hc (Nat.mul_pos (by decide) hp),?_⟩
  intro ζ m r b h1 h2 hm call X _ _ _ B dim cap bounds sq
  have s : Context C m r b := ⟨hc,h1,h2,hm⟩
  obtain ⟨I,fi,di,S,pos,ci,len,vol,valid,eq⟩ :=
    source ζ r s.rpos (∀ i, X i) (put B) (put_sq sq) (put_comm B)
  have u := book S (fun z hz => s.step call ci hp dim cap bounds sq (valid z hz))
  rw [eq,word_all sq] at u
  have size := active_bound S vol
  have cost := u.fold (m:=Fintype.card (∀ i, X i) * (C*(5*p)*r*(b.sqrt+1))) pos (by
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ size)).trans
    exact le_of_eq (by ring))
  exact ((cost.price le_rfl).mono le_rfl (s.schedule_batch H len ci)).grow
    (s.schedule_height H len)
end
end Sharp.Abel
