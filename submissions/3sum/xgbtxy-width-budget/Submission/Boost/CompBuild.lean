/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.CompArray

namespace Boost.RAM

variable {B n r len : ℕ} {p : Cmd} {e : Val} {cost key : Fin len → ℕ}
  {val : Fin len → Val} {weight : Fin len → ℤ}

def tabCell (val : Fin len → Val) (i j : ℕ) : Val :=
  if h : j < len then if j < i then val ⟨j,h⟩ else .num 0 else .num 0

def Cmd.tabPatch (r : ℕ) : Cmd := .bin .plus (r+6) r (r+3)

theorem Patch.tab (i : Fin len) : Patch B r i.val i.val (val i)
    (tabCell val i.val i.val) (tabCell val (i.val+1) i.val) (.tabPatch r) 1 := by
  intro H s base hp _ hi hv _
  have fr : Frame (r+5) s (s.put (r+6) (Arith.plus.eval (s.reg r) (s.reg (r+3)))) :=
    Frame.put _ _ (by omega)
  refine ⟨_,.bin s .plus _ _ _,fr,?_,?_⟩
  · rw [put_self, hp, hi,Int.natCast_add]; rfl
  · simp only [tabCell,dif_pos i.isLt, if_pos (Nat.lt_succ_self _)]
    rw [put_other _ _ _ (by omega)]; exact hv.next fr

theorem Eval.tab (hb : 1 < B) (hl : len ≤ B)
    (body : ∀ i : Fin len, Eval B n (r+5) (.pair e (.nat i.val)) (val i) p (cost i)) :
    Eval B n r (.pair e (.nat len)) (.tab val) (.build r p (.tabPatch r)) (buildCost cost 1) := by
  have hfinal : Val.tab val = .arr (tabCell val len) := by
    unfold Val.tab; congr 1; funext j; by_cases hj : j < len <;> simp [tabCell,hj]
  rw [hfinal]
  intro s H hs he
  refine Eval.build (key := Fin.val) (cell := tabCell val) hb hl (fun i => i.isLt.trans_le hl)
    (fun j => by simp [tabCell]) ?_ body (fun i => Patch.tab i) hs he
  intro i j hj
  have hiff : j < i.val+1 ↔ j < i.val := by omega
  simp only [tabCell,hiff]

def histSum (key : Fin len → ℕ) (weight : Fin len → ℤ) (i j : ℕ) : ℤ :=
  ∑ a : Fin len, if a.val < i then (if key a = j then weight a else 0) else 0

theorem hist_step (key : Fin len → ℕ) (weight : Fin len → ℤ) (i : Fin len) (j : ℕ) :
    histSum key weight (i.val+1) j = histSum key weight i.val j +
      (if key i = j then weight i else 0) := by
  let f := fun a => if key a = j then weight a else 0
  have heq : ∀ a : Fin len, (if a.val < i.val+1 then f a else 0) =
      (if a.val < i.val then f a else 0) + (if a = i then f a else 0) := by
    intro a
    by_cases h : a = i
    · subst a; simp
    · have : a.val ≠ i.val := fun e => h (Fin.ext e)
      simp [h,show a.val < i.val+1 ↔ a.val < i.val by omega]
  change (∑ a : Fin len, if a.val < i.val+1 then f a else 0) = _
  simp only [heq,Finset.sum_add_distrib, Finset.sum_ite_eq',Finset.mem_univ, if_true]
  rfl

def histCell (key : Fin len → ℕ) (weight : Fin len → ℤ) (i j : ℕ) : Val :=
  .num (histSum key weight i j)

def Cmd.histPatch (r : ℕ) : Cmd :=
  .unpack (r+5) (r+6) (r+5) (r+7) ;;ₘ .bin .plus (r+6) r (r+6) ;;ₘ
  .load (r+7) (r+6) ;;ₘ .bin .plus (r+5) (r+7) (r+5)

theorem Patch.hist (hb : 1 < B) (i : Fin len) (hk : key i < B) :
    Patch B r i.val (key i) (.pair (.nat (key i)) (.num (weight i)))
      (histCell key weight i.val (key i)) (histCell key weight (i.val+1) (key i)) (.histPatch r) 7 := by
  intro H s base hp hle _ hv hc
  obtain ⟨v,a,fa,hk',hw⟩ := unpack_run hb hv (i := r+6) (j := r+5) (k := r+7)
    (by omega) (le_refl _) (by omega) (by omega) (by omega) (by omega)
  let w := v.put (r+6) (Arith.plus.eval (v.reg r) (v.reg (r+6)))
  have fw : Frame (r+5) s w := fa.set _ (by omega)
  have addr : w.reg (r+6) = ↑(base+key i : ℕ) := by
    dsimp only [w]; rw [put_self,fa.reg _ (by omega),hp,hk'.num_eq,Int.natCast_add]; rfl
  have haddr : base + key i < s.hp := by omega
  have haddr' := haddr.trans_le fw.le
  let x := w.put (r+7) (w.mem (base+key i))
  have hx : x.reg (r+7) = histSum key weight i.val (key i) := by
    dsimp only [x]; rw [put_self,fw.mem _ haddr]; exact hc.num_eq
  have hx' : x.reg (r+5) = weight i := by
    dsimp only [x,w]; rw [put_other _ _ _ (by omega),put_other _ _ _ (by omega),hw.num_eq]
  refine ⟨_,a.seq ((Runs.bin v .plus (r+6) r (r+6)).seq
    ((Runs.load (r+7) (r+6) addr haddr').seq (.bin x .plus (r+5) (r+7) (r+5)))),
    (fw.set _ (by omega)).set _ (le_refl _),?_,?_⟩
  · rw [put_other _ _ _ (by omega)]
    dsimp only [x]; rw [put_other _ _ _ (by omega),addr]
  · rw [put_self x (r+5),hx,hx',histCell,hist_step,if_pos rfl]; exact .num _

theorem Eval.hist (hb : 1 < B) (hl : len ≤ B) (hk : ∀ i, key i < B)
    (body : ∀ i : Fin len, Eval B n (r+5) (.pair e (.nat i.val))
      (.pair (.nat (key i)) (.num (weight i))) p (cost i)) :
    Eval B n r (.pair e (.nat len)) (.hist key weight) (.build r p (.histPatch r)) (buildCost cost 7) := by
  have hfinal : Val.hist key weight = .arr (histCell key weight len) := by
    unfold Val.hist; congr 1; funext j; simp [histCell,histSum]
  rw [hfinal]
  intro s H hs he
  refine Eval.build (cell := histCell key weight) hb hl hk
    (fun j => by simp [histCell,histSum]) ?_ body (fun i => Patch.hist hb i (hk i)) hs he
  intro i j hj
  simp only [histCell,hist_step,if_neg hj,add_zero]

end Boost.RAM
