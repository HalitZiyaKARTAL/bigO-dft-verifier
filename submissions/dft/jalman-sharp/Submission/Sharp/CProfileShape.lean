import Submission.Sharp.CPairRates

set_option autoImplicit false

namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {Z : Type} {m l : ℕ}

set_option synthInstance.maxSize 1024

variable {t e a b d h M : ℕ}

namespace Product
variable {v : Profile M} {K : Type} [Fintype K] [DecidableEq K] {f : Flag K}

def convertDigit {d m : ℕ} [NeZero d] (e : d = m) : ZMod d ≃ Fin m :=
  Equiv.ofBijective (fun a => ⟨a.val,e ▸ a.val_lt⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => ZMod.val_injective _ (congrArg Fin.val h),by rw [ZMod.card,Fintype.card_fin,e]⟩)

theorem shape (s : Cyclic.Shape) (u : ∀ i < s.l, s.r i ≤ M) :
    ∃ v : Profile M, Rep s.matrix v := by
  let c (i : Fin s.l) : Fin M := ⟨s.r i - 2,by
    have := s.good i i.isLt
    have := u i i.isLt
    omega⟩
  let v : Profile M := fun i => Fintype.card {a // c a = i}
  let Z := Σ i, Fin (v i)
  let z : Z ≃ Fin s.l :=
    (Equiv.sigmaCongrRight fun i => (Fintype.equivFin {a // c a = i}).symm).trans
      (Equiv.sigmaFiberEquiv c)
  have r (a : Z) : rad a.1 = s.r (z a) := by
    have h : c (z a) = a.1 := ((Fintype.equivFin {b // c b = a.1}).symm a.2).property
    rw [← h]
    change s.r (z a)-2+2 = _
    exact Nat.sub_add_cancel (s.good _ (z a).isLt)
  let f : (∀ a : Z, ZMod (rad a.1)) ≃ s.Coord :=
    Equiv.piCongr z (fun a => convertDigit (r a))
  let g : Space v ≃ (∀ a : Z, ZMod (rad a.1)) :=
    (Equiv.piCurry fun i (_ : Fin (v i)) => ZMod (rad i)).symm
  refine ⟨v,(g.trans f).trans s.decode.symm,?_⟩
  intro x y
  change s.fourier (s.decode (s.decode.symm (f (g x)))) (s.decode (s.decode.symm (f (g y)))) = _
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,Cyclic.Shape.fourier,chi_formula]
  rw [← Equiv.prod_comp z, Fintype.prod_sigma]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  have e (t : Space v) (a : Z) : (f (g t) (z a)).val = (t a.1 a.2).val := by
    unfold f
    rw [Equiv.piCongr_apply_apply]
    rfl
  rw [e,e,← r]
  rfl

theorem shape_size (s : Cyclic.Shape) (r : Rep s.matrix v) :
    bits v ≤ s.N.log2 ∧ s.N.log2 ≤ 2*bits v := by
  have l := size_lower v
  have h := size_upper v
  rw [r.count,Fintype.card_fin] at l h
  have e := s.good.extent_pos.ne'
  exact ⟨(Nat.le_log2 e).mpr l, Nat.le_of_lt_succ ((Nat.log2_lt e).mpr (h.trans_lt
    (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self _))))⟩
end Product
end
end Sharp.Abel
