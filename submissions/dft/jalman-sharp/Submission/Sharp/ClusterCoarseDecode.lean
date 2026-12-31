import Submission.Sharp.ClusterCoarseExtract

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

/-! # Viewing any family of bit toggles as ordinary adjacency -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster

variable {n : ℕ}

namespace Coarse
open Walsh Lift Sites
variable {a t : ℕ}
variable {I W Y : Type}

def tick [DecidableEq I] (i : I) : Bits I := fun j => if j=i then 1 else 0

@[simp] theorem tick_apply [DecidableEq I] (i j : I) : tick i j = if j=i then 1 else 0 := rfl

structure Toggle (I W Y : Type) [DecidableEq I] where
  view : W ≃ Bits I × Y
  step : I → Equiv.Perm W
  flips : ∀ i w, view (step i w) = ((view w).1+tick i,(view w).2)

namespace Toggle
variable [DecidableEq I] (L : Toggle I W Y)

def label (e : I ≃ Fin n) : W ≃ Cube n × Y :=
  L.view.trans ((e.arrowCongr (Equiv.refl _)).prodCongr (Equiv.refl _))

theorem label_flip (e : I ≃ Fin n) (w : W) (i : I) :
    L.label e (L.step i w) = Stars.flip (e i) (L.label e w) := by
  simp only [label,Stars.flip,Equiv.trans_apply,L.flips,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply]
  refine Prod.ext ?_ rfl
  funext j
  obtain ⟨a,rfl⟩ := e.surjective j
  simp [Equiv.arrowCongr_apply,bit]
variable [DecidableEq W]

theorem direct [Fintype I] [DecidableEq Y] (e : I ≃ Fin n) :
    (∑ i, perm (L.step i)) = Matrix.reindex (L.label e).symm (L.label e).symm (Stars.raw n Y) := by
  ext x y
  rw [Matrix.reindex_apply,Matrix.submatrix_apply,Stars.raw_apply,← e.sum_comp,Matrix.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  simp only [Equiv.symm_symm,← L.label_flip,(L.label e).injective.eq_iff,perm_apply]
end Toggle
end Coarse
end Cluster
end
end Sharp

/-! # The row and column control bits -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster

namespace Coarse
open Walsh Lift Sites
variable {q a h t : ℕ}
variable {S : Type} [DecidableEq S]

abbrev Column (q : ℕ) := Fin (q^4)
abbrev Entry (q : ℕ) := Word q × Column q
abbrev Pin (S : Type) (q : ℕ) := (S × Column q) × Fin 5 × Fin q
abbrev Mark (S : Type) (q : ℕ) := S × Word q
abbrev Aux (S : Type) (q : ℕ) := Bits (Pin S q) × Bits (Mark S q)
abbrev Frame (S : Type) (q : ℕ) := Aux S q × Bits (Entry q)

def code (s : S) (e : Entry q) : Bits (Pin S q) :=
  fun v => if v.1=(s,e.2) ∧ v.2.2=e.1 v.2.1 then 1 else 0

def probe (s : S) (i : Word q) (j : Column q) (y : Bits (Pin S q)) :=
  ∑ t : Fin 5, y ((s,j),t,i t)

def stripe (s : S) (i : Word q) (y : Bits (Pin S q)) : Bits (Entry q) :=
  fun e => if e.1=i then probe s i e.2 y else 0
omit [DecidableEq S] in
theorem stripe_add (s : S) (i : Word q) (y z : Bits (Pin S q)) :
    stripe s i (y+z) = stripe s i y + stripe s i z := by
  funext e
  by_cases h : e.1=i <;> simp [stripe,h,probe,sum_add_distrib]

theorem five_sum (i l : Word q) :
    (∑ t, if i t = l t then (1:ZMod 2) else 0) =
      if EvenDiff i l then 1 else 0 := by
  have eq : (∑ t, if i t = l t then (1:ZMod 2) else 0) + ∑ t, diff i l t = 1 := by
    rw [← sum_add_distrib]
    have w (t : Fin 5) : (if i t = l t then (1:ZMod 2) else 0)+diff i l t=1 := by
      by_cases h : i t=l t <;> simp [diff,h]
    simp_rw [w]
    decide
  by_cases e : EvenDiff i l
  · rw [ite_eq_left e]
    rwa [show ∑ t, diff i l t=0 from e,add_zero] at eq
  · rw [ite_eq_right e]
    rw [Binary.dichotomy _ e] at eq
    exact add_right_cancel (eq.trans (zero_add _).symm)

theorem probe_code (s : S) (i : Word q) (j k : Column q) (l : Word q) :
    probe s i j (code s (l,k)) =
      if j=k then (if EvenDiff i l then 1 else 0) else 0 := by
  by_cases h : j=k
  · simpa [h,probe,code] using five_sum i l
  · simp [h,probe,code]

theorem stripe_code (s : S) (i l : Word q) (j : Column q) :
    stripe s i (code s (l,j)) = if EvenDiff i l then tick (i,j) else 0 := by
  funext e
  rcases e with ⟨a,b⟩
  by_cases u : a=i <;> by_cases v : b=j <;> by_cases w : EvenDiff i l <;>
    simp [stripe,probe_code,u,v,w]

theorem stripe_away {s u : S} (ne : s≠u) (i : Word q) (e : Entry q) :
    stripe s i (code u e) = 0 := by
  funext k
  simp [stripe,probe,code,ne]

theorem code_split (s : S) (l : Word q) (j : Column q) :
    code s (l,j) = ∑ t : Fin 5, tick ((s,j),t,l t) := by
  funext v
  rcases v with ⟨w,t,a⟩
  rw [Finset.sum_apply,sum_eq_single_of_mem t (mem_univ _)]
  · simp [code]
  · intro i _ ne
    simp [Ne.symm ne]
end Coarse
end Cluster
end
end Sharp

/-! # Recovering the sum of conjugates with the restricted equality tensor -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster

variable {X : Type}

namespace Coarse
open Walsh Lift Sites
variable {q p a : ℕ}
variable [Fintype X] (U V : Word q → Op X)

def weigh (U : Word q → Op X) (w : Word q → ℚ) := ∑ i, w i • U i

def bill (U V : Word q → Op X) (p : Leaf q) :=
  bracket (weigh U (first p)) (bracket (weigh U (second p)) (weigh V (indicator p)))

def residue (U V : Word q → Op X) (p : Leaf q) :=
  (2:ℚ) • weigh V (indicator p) - bill U V p

theorem count_labels (l : Word q) : (∑ p : Leaf q, indicator p l) = 1024 := by
  rw [Fintype.sum_sigma]
  have z (v : Pair 5) : (∑ a : live v → Fin q, indicator ⟨v,a⟩ l) = 1 := by
    simp [indicator]
  simp only [z,sum_const,card_univ,Fintype.card_prod,Binary.card,nsmul_eq_mul]
  norm_num
omit [Fintype X] in
theorem plain_total :
    (∑ p : Leaf q, weigh V (indicator p)) = (1024:ℚ) • ∑ l, V l := by
  unfold weigh
  rw [sum_comm,Finset.smul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_smul,count_labels]

theorem bill_expansion (p : Leaf q) :
    bill U V p = ∑ l, ∑ i, ∑ j,
      (first p i * second p j * indicator p l) • bracket (U i) (bracket (U j) (V l)) := by
  unfold bill weigh
  rw [sum_bracket,sum_bracket]
  refine sum_congr rfl fun l _ => ?_
  rw [bracket_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [bracket_sum,sum_bracket]
  refine sum_congr rfl fun j _ => ?_
  rw [scale_bracket,scale_bracket,bracket_scale,bracket_scale,bracket_scale,
    smul_smul,smul_smul]
variable {U V}

theorem restricted (all : ∀ i j, Commute (U i) (U j))
    (quiet : ∀ i l, ¬EvenDiff i l → Commute (U i) (V l))
    (i j l : Word q) :
    (∑ p : Leaf q, first p i * second p j * indicator p l) •
        bracket (U i) (bracket (U j) (V l)) =
      if i=l ∧ j=l then (1024:ℚ) • bracket (U i) (bracket (U j) (V l)) else 0 := by
  by_cases hi : EvenDiff i l
  · by_cases hj : EvenDiff j l
    · rw [decomposition hi hj]
      split <;> simp
    · rw [bracket_zero (quiet j l hj)]
      simp [bracket]
  · rw [exchange (all i j),bracket_zero (quiet i l hi)]
    simp [bracket]

theorem bill_total (all : ∀ i j, Commute (U i) (U j))
    (quiet : ∀ i l, ¬EvenDiff i l → Commute (U i) (V l)) :
    (∑ p : Leaf q, bill U V p) = (1024:ℚ) • ∑ l, bracket (U l) (bracket (U l) (V l)) := by
  simp_rw [bill_expansion]
  rw [sum_comm,Finset.smul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm,sum_eq_single_of_mem l (mem_univ _)]
  · rw [sum_comm,sum_eq_single_of_mem l (mem_univ _),← Finset.sum_smul,restricted all quiet]
    · simp
    · intro j _ ne
      rw [← Finset.sum_smul,restricted all quiet]
      simp [ne]
  · intro i _ ne
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_smul,restricted all quiet]
    simp [ne]

theorem recover [DecidableEq X] (all : ∀ i j, Commute (U i) (U j))
    (quiet : ∀ i l, ¬EvenDiff i l → Commute (U i) (V l)) (sq : ∀ i, U i * U i = 1) :
    (∑ p : Leaf q, residue U V p) = (2048:ℚ) • ∑ i, U i * V i * U i := by
  unfold residue
  rw [sum_sub_distrib,← Finset.smul_sum,plain_total,bill_total all quiet]
  simp_rw [twice (sq _),← Finset.smul_sum,sum_sub_distrib]
  rw [smul_smul,smul_smul,smul_sub,mul_comm (1024:ℚ)]
  rw [show (2:ℚ)*1024=2048 by norm_num]
  abel
end Coarse
end Cluster
end
end Sharp

/-! # A shared circuit for the leaf residues -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster

variable {X : Type}

namespace Coarse
open Walsh Lift Sites
variable {q h : ℕ}
variable [Fintype X]

theorem weigh_comm {A B : Word q → Op X} (h : ∀ i j, Commute (A i) (B j))
    (v w : Word q → ℚ) : Commute (weigh A v) (weigh B w) :=
  Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
    ((h i j).smul_left _).smul_right _

theorem bracket_comm {A B C : Op X} (h : Commute A B) (g : Commute A C) :
    Commute A (bracket B C) := (h.mul_right g).sub_right (g.mul_right h)
end Coarse
end Cluster
end
end Sharp

/-! # Row and column permutations and their conjugates -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster

variable {X : Type}

namespace Coarse
open Walsh Lift Sites
variable {q p h : ℕ}
variable {S : Type} [DecidableEq S]
set_option synthInstance.maxSize 1024

theorem clear_bits {I : Type} (x : Bits I) : x+x=0 := by
  funext i
  exact CharTwo.add_self_eq_zero _

def row (s : S) (i : Word q) : Equiv.Perm (Frame S q) where
  toFun z := ((z.1.1,z.1.2+tick (s,i)),z.2+stripe s i z.1.1)
  invFun z := ((z.1.1,z.1.2+tick (s,i)),z.2+stripe s i z.1.1)
  left_inv z := by simp [add_assoc,clear_bits]
  right_inv z := by simp [add_assoc,clear_bits]

def addY (u : Bits (Pin S q)) : Equiv.Perm (Frame S q) :=
  Equiv.addRight ((u,0),0)

def column (s : S) (e : Entry q) := addY (code s e)

def shuttle (s : S) (e : Entry q) : Equiv.Perm (Frame S q) :=
  Equiv.addRight ((code s e,0),tick e)

theorem row_square (s : S) (i : Word q) : row s i * row s i = 1 := by
  apply Equiv.ext
  intro z
  simp [row,add_assoc,clear_bits]

theorem rows_comm (s u : S) (i l : Word q) : Commute (row s i) (row u l) := by
  apply Equiv.ext
  intro z
  simp [row,add_right_comm]

theorem col_quiet (s u : S) (i : Word q) (e : Entry q)
    (h : stripe s i (code u e) = 0) : Commute (row s i) (column u e) := by
  apply Equiv.ext
  intro z
  simp [row,column,addY,stripe_add,h]

theorem row_column (s : S) (i : Word q) (j : Column q) :
    row s i * column s (i,j) * row s i = shuttle s (i,j) := by
  apply Equiv.ext
  intro z
  rcases z with ⟨⟨y,z⟩,x⟩
  simp [row,column,shuttle,addY,stripe_add,stripe_code,even_self,
    ← add_assoc,show ∀ x y : Bits (Entry q), x+y+y=x by
      intro x y; rw [add_assoc,clear_bits,add_zero]]
  simp [add_assoc,clear_bits]
variable [Fintype S]

def rowOp (s : S) (i : Word q) := perm (row s i)

def colOp (s : S) (l : Word q) := ∑ j, perm (column s (l,j))

theorem perm_comm {X : Type} [Fintype X] [DecidableEq X] {P Q : Equiv.Perm X}
    (h : Commute P Q) : Commute (perm P) (perm Q) := by
  show _*_=_*_
  rw [← perm_comp,← perm_comp,h.eq]

theorem rowOp_comm (s u : S) (i l : Word q) : Commute (rowOp s i) (rowOp u l) :=
  perm_comm (rows_comm _ _ _ _)

theorem rowOp_square (s : S) (i : Word q) : rowOp s i * rowOp s i = 1 := by
  rw [rowOp,← perm_comp,row_square,perm_one]

theorem colOp_away {s u : S} (ne : s≠u) (i l : Word q) :
    Commute (rowOp s i) (colOp u l) :=
  Commute.sum_right _ _ _ fun j _ => perm_comm (col_quiet s u i (l,j) (stripe_away ne i (l,j)))

theorem colOp_ne {i l : Word q} (s : S) (ne : ¬EvenDiff i l) :
    Commute (rowOp s i) (colOp s l) := by
  apply Commute.sum_right
  intro j _
  exact perm_comm (col_quiet _ _ _ _ (by rw [stripe_code,ite_eq_right ne]))

theorem full_motion (s : S) (q : ℕ) :
    (∑ i : Word q, rowOp s i * colOp s i * rowOp s i) =
      ∑ e : Entry q, perm (shuttle s e) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [colOp,mul_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [rowOp,← perm_comp,← perm_comp,row_column]

theorem all_residues (s : S) (q : ℕ) :
    (∑ p : Leaf q, residue (rowOp s) (colOp s) p) =
      (2048:ℚ) • ∑ e : Entry q, perm (shuttle s e) := by
  rw [recover (rowOp_comm s s) (fun _ _ ne => colOp_ne s ne) (rowOp_square s),full_motion]
end Coarse
end Cluster
end
end Sharp

/-! # Cancelling the residual column moves by one input and output relabelling -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster
open scoped Kronecker

namespace Coarse
open Walsh Lift Sites
variable {q p : ℕ}
variable {S : Type} [DecidableEq S]
set_option synthInstance.maxSize 1024
variable [Fintype S]

omit [Fintype S] [DecidableEq S] in
theorem entry_count (q : ℕ) : Fintype.card (Entry q) = q^9 := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
    ← pow_add]

def indexing (q : ℕ) : Entry q ≃ Fin (q^9) :=
  Fintype.equivFinOfCardEq (entry_count q)

def arrange (q : ℕ) : Cube (q^9) ≃ Bits (Entry q) :=
  (indexing q).symm.arrowCongr (Equiv.refl _)

theorem arrange_flip (e : Entry q) (x : Cube (q^9)) :
    arrange q (x+bit (indexing q e)) = arrange q x + tick e := by
  funext u
  simp [arrange,Equiv.arrowCongr_apply,bit]

def guide (s : S) (x : Bits (Entry q)) : Bits (Pin S q) :=
  ∑ e, x e • code s e
omit [Fintype S] in
theorem guide_tick (s : S) (e : Entry q) (x : Bits (Entry q)) :
    guide s (x+tick e) = guide s x + code s e := by
  simp [guide,add_smul,ite_smul,sum_add_distrib]

def dest (s : S) (q : ℕ) : Aux S q × Cube (q^9) ≃ Frame S q where
  toFun z := ((z.1.1+guide s (arrange q z.2),z.1.2),arrange q z.2)
  invFun z := ((z.1.1-guide s z.2,z.1.2),(arrange q).symm z.2)
  left_inv z := by simp
  right_inv z := by simp
omit [Fintype S] in
theorem dest_flip (s : S) (e : Entry q) (z : Aux S q) (x : Cube (q^9)) :
    shuttle s e (dest s q (z,x)) = dest s q (z,x+bit (indexing q e)) := by
  simp [dest,shuttle,arrange_flip,guide_tick,add_assoc]

theorem decode (s : S) (q : ℕ) :
    (∑ p : Leaf q, residue (rowOp s) (colOp s) p).submatrix (dest s q) (dest s q) =
      (2048:ℚ) • ((1 : Op (Aux S q)) ⊗ₖ adj (q^9)) := by
  rw [all_residues]
  ext ⟨z,x⟩ ⟨v,y⟩
  simp only [Matrix.submatrix_apply,Matrix.smul_apply,Matrix.sum_apply,perm_apply,dest_flip,
    (dest s q).injective.eq_iff,Prod.mk.injEq,Matrix.kroneckerMap_apply,adj_apply,
    Matrix.one_apply,smul_eq_mul]
  rw [← (indexing q).sum_comp (fun i => if x = y + bit i then (1:ℚ) else 0)]
  by_cases e : z=v <;> simp [e]
end Coarse
end Cluster
end
end Sharp
