import Mathlib.Combinatorics.Nullstellensatz
import Submission.Sharp.BoundarySelector
import Submission.Sharp.HClockHidden
import Submission.Sharp.HTower

set_option autoImplicit false

-- Sharp.HBoundaryForward
namespace Sharp.Clock
open Finset
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
variable {τ : ℕ}
variable {X : Type} [DecidableEq X] [Fintype X] {A P : Mat X} {n s : ℕ}

theorem hextra_gate (ha : HCircuit A s τ) (i j : X) :
    HCircuit (A + Matrix.single i j 1) (s+1) τ := by
  intro V _ _ v
  let S := Set.range v ∪ Set.range (act A v)
  have w : HMake S {act A v i + v j} 1 0 :=
    .add (.base (.inr ⟨i,rfl⟩)) (.base (.inl ⟨j,rfl⟩))
  apply (ha V v).keep.trans (t:=0)
  apply w.keep.output
  rintro _ ⟨k,rfl⟩
  rw [act_add]
  by_cases e : i = k
  · subst k
    right
    simp [act,Matrix.single_apply,ite_smul]
  · exact .inl (.inr ⟨k,by simp [act,e]⟩)

theorem hcomplete_aux (ha : HCircuit A s τ) (budget : (loose A).card ≤ n) :
    ∃ R : Mat X, IsUnit R ∧ HCircuit R (s+n) τ ∧
      ∀ x v, R *ᵥ x = A *ᵥ v → A *ᵥ x = A *ᵥ v := by
  induction n generalizing A s with
  | zero =>
    refine ⟨A,?_,ha,fun _ _ h => h⟩
    by_contra no
    obtain ⟨j,hj⟩ := loose_col no
    exact (Nat.not_lt_of_ge budget) (card_pos.mpr ⟨j,hj⟩)
  | succ n ih =>
    by_cases yes : IsUnit A
    · exact ⟨A,yes,ha.mono (by omega),fun _ _ h => h⟩
    obtain ⟨i,hi⟩ := missing_row yes
    obtain ⟨j,hj⟩ := loose_col yes
    have cut := fewer hi hj
    obtain ⟨R,inv,cost,h⟩ := ih (hextra_gate ha i j) (by omega)
    refine ⟨R,inv,cost.mono (by omega),?_⟩
    intro x v e
    obtain ⟨w,hw⟩ := extra_solve i hj v
    exact (extra_forces hi j ((h x w (e.trans hw.symm)).trans hw)).1

theorem hcomplete (ha : HCircuit A s τ) :
    ∃ R : Mat X, IsUnit R ∧ HCircuit R (s+Fintype.card X) τ ∧
      ∀ x v, R *ᵥ x = A *ᵥ v → A *ᵥ x = A *ᵥ v :=
  hcomplete_aux ha (card_le_univ _)
variable {V : Type} [AddCommGroup V] [Module ℚ V]

omit [DecidableEq X] in
theorem hrow_add {S : Set V} {a b : X → V} (ha : Set.range a ⊆ S) (hb : Set.range b ⊆ S) :
    HMake S (Set.range (fun x => a x + b x)) (Fintype.card X) 0 := by
  rw [← show (∑ _ : X, 1) = Fintype.card X by simp]
  exact HMake.collect _ fun x => .add (.base (ha ⟨x,rfl⟩)) (.base (hb ⟨x,rfl⟩))

theorem hforward_cost (hp : HCircuit P s τ) (n : ℕ) :
    HCircuit (shifted (step n) P)⁻¹ (n*(s+Fintype.card X)) (n*τ) := by
  intro R _ _ v
  let u := act (shifted (step n) P)⁻¹ v
  have next (i : Fin n) : HMake (Set.range v ∪ partialRows u i.val)
      (Set.range (fun x : X => u (i,x))) (s+Fintype.card X) τ := by
    by_cases z : i.val = 0
    · refine (HMake.of_sub ?_).mono (Nat.zero_le _)
      rintro _ ⟨x,rfl⟩
      dsimp only [u]
      rw [forward_eq,step_head P _ _ z,add_zero]
      exact .inl ⟨_,rfl⟩
    let j : Fin n := ⟨i.val-1,by omega⟩
    have e : j.val+1=i.val := by dsimp only [j]; omega
    have p : HMake (Set.range v ∪ partialRows u i.val)
        (Set.range (act P (fun y => u (j,y)))) s τ := by
      refine (hp R _).input ?_
      rintro _ ⟨x,rfl⟩
      exact .inr ⟨j,by omega,x,rfl⟩
    apply p.keep.trans (t:=0)
    have eq : (fun x => u (i,x)) = fun x => v (i,x) + act P (fun y => u (j,y)) x := by
      funext x
      unfold u
      rw [forward_eq,step_tail _ _ e]
    rw [eq]
    apply hrow_add _ Set.subset_union_right
    rintro _ ⟨x,rfl⟩
    exact .inl (.inl ⟨_,rfl⟩)
  have prev (k : ℕ) (le : k ≤ n) : HMake (Set.range v) (partialRows u k)
      (k*(s+Fintype.card X)) (k*τ) := by
    induction k with
    | zero =>
      rw [zero_mul,zero_mul]
      exact HMake.of_sub (by rintro _ ⟨i,h,_⟩; omega)
    | succ k ih =>
      let i : Fin n := ⟨k,le⟩
      rw [Nat.succ_mul,Nat.succ_mul]
      apply ((ih (by omega)).keep.trans (next i).keep).output
      rintro _ ⟨j,h,x,rfl⟩
      by_cases hj : j.val < k
      · exact .inl (.inr ⟨j,hj,x,rfl⟩)
      · have eq : j = i := Fin.ext (by dsimp only [i]; omega)
        subst j
        exact .inr ⟨_,rfl⟩
  apply (prev n le_rfl).output
  rintro _ ⟨⟨i,x⟩,rfl⟩
  exact ⟨i,i.isLt,x,rfl⟩
end
end Sharp.Clock

-- Sharp.HOutput
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {X Y : Type} {n m : ℕ}

set_option synthInstance.maxSize 1024
variable {τ σ : ℕ}

theorem HWire.bits_le {S : Set ℚ} {y : ℚ} (h : HWire S y τ)
    (b : ∀ x ∈ S, bits x + 1 ≤ σ+1) : bits y ≤ σ+τ := by
  rcases h with rfl | ⟨x,hx,a,u,rfl⟩
  · exact Weak.iff.mp Weak.zero
  rw [add_comm]
  exact Weak.iff.mp (u.mul (Weak.iff.mpr (Nat.le_of_succ_le_succ (b _ hx))))

theorem HMake.bits_le {S T : Set ℚ} (h : HMake S T n τ)
    (b : ∀ x ∈ S, bits x ≤ σ) : ∀ y ∈ T, bits y + 1 ≤ (σ+1+τ)*2^n := by
  induction h generalizing σ with
  | free v =>
    intro y e
    have p := (v y e).bits_le (σ:=σ) (fun _ i => Nat.succ_le_succ (b _ i))
    simpa only [pow_zero,mul_one,add_right_comm σ 1] using Nat.succ_le_succ p
  | @add S x y t u v =>
    rintro z rfl
    have a := u.bits_le (σ:=σ) (fun _ i => Nat.succ_le_succ (b _ i))
    have c := v.bits_le (σ:=σ) (fun _ i => Nat.succ_le_succ (b _ i))
    have e := Weak.iff.mp ((Weak.iff.mpr a).add (Weak.iff.mpr c))
    rw [pow_one];omega
  | @both S T U n m t a c i j =>
    intro x p
    rcases p with p|p
    · exact (i b x p).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)))
    · exact (j b x p).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)))
  | @trans S T U n m s t a c i j =>
    have v (x : ℚ) (hx : x ∈ T) : bits x ≤ (σ+1+s)*2^n-1 := Nat.le_sub_one_of_lt (i b x hx)
    intro y hy
    apply (j v _ hy).trans
    rw [pow_add,←mul_assoc,←add_assoc,add_mul (σ+1+s)]
    apply Nat.mul_le_mul_right
    have up : 1 ≤ (σ+1+s)*2^n := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
    exact Nat.add_le_add (by omega) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  | mono _ le ih =>
    intro y hy
    exact (ih b y hy).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le))
  | grow _ le ih =>
    intro y hy
    exact (ih b y hy).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left le _))

theorem HCircuit.entries [Fintype X] {A : Matrix Y X ℚ} (h : HCircuit A n τ) :
    HBound A ((1+τ)*2^n) := by
  classical
  intro i j
  let v := (Pi.single j 1 : X → ℚ)
  have hv (x : ℚ) (hx : x ∈ Set.range v) : bits x ≤ 0 := by
    obtain ⟨u,rfl⟩ := hx
    apply Weak.iff.mp
    unfold v
    rw [Pi.single_apply]
    split
    · exact Weak.one
    · exact Weak.zero
  have b := (h ℚ v).bits_le hv (act A v i) ⟨i,rfl⟩
  have e : act A v i = A i j := by simp [act,v,Pi.single_apply,mul_ite]
  rw [e] at b
  exact Weak.iff.mpr ((Nat.le_succ _).trans b)
end
end Sharp

-- Sharp.HBoundaryFeedback
namespace Sharp.Clock
open Finset
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
variable {τ : ℕ}
variable {X : Type} [DecidableEq X] [Fintype X] {A : Mat X} {n s : ℕ}
variable {P : Mat X}

def companionHeight (n : ℕ) := n*(invHeight n n + n*((0+0+1)+n+1)+1)

theorem companion_height (n : ℕ) : HBound (companion n) (companionHeight n) := by
  have p : HBound (pascal n) n := by
    intro i j
    exact Weak.nat ((Nat.choose_le_two_pow j.val i.val).trans
      (Nat.pow_le_pow_right (by decide) j.isLt.le))
  have t : HBound (step n) 0 := by
    intro i j
    simp only [step,Matrix.of_apply]
    split
    · exact Weak.one
    · exact Weak.zero
  have w := p.inv.mul (((HBound.one (t:=0)).add t).mul p)
  rw [Fintype.card_fin] at w
  exact w

def closedHeight (n s τ : ℕ) :=
  let p := (1+τ)*2^(s+n)
  let c := companionHeight n
  let z := 0+(c+p)+1
  let l := n*n
  0+l*(l*(0+invHeight l z+1)+(c+p)+1)+1

def feedbackHeight (n s τ : ℕ) :=
  let t := n*τ
  let u := τ+companionHeight n
  let w := closedHeight n s τ
  t+(0+(u+((w+0)+t)))

theorem last_height (X : Type) [DecidableEq X] (n : ℕ) [NeZero n] :
    HBound (takeLast X n) 0 := by
  intro i j
  simp only [takeLast,Matrix.of_apply]
  split
  · exact Weak.one
  · exact Weak.zero

theorem closed_height (hp : HCircuit P (s+Fintype.card X) τ) [NeZero (Fintype.card X)] :
    let n := Fintype.card X
    let L := takeLast X n
    let F := injectLast n P
    let R := shifted (companion n) P
    HBound (1 + L * R⁻¹ * F) (closedHeight n s τ) := by
  let n := Fintype.card X
  have a := hp.entries
  have c := companion_height n
  have g := (HBound.one (t:=0)).sub (c.kron a)
  have f : HBound (injectLast n P) (companionHeight n + (1+τ)*2^(s+n)) :=
    fun i j => (c _ _).mul (a _ _)
  have z := (HBound.one (t:=0)).add (((last_height X n).mul g.inv).mul f)
  rw [Fintype.card_prod,Fintype.card_fin] at z
  exact z

theorem htakeLast_cheap (X : Type) [Fintype X] [DecidableEq X] (n : ℕ) [NeZero n] :
    HCircuit (takeLast X n) 0 0 := by
  apply HCircuit.cheap (last_height _ _)
  intro i j k u v
  simp [takeLast] at u v
  exact Prod.ext (u.1.trans v.1.symm) (u.2.symm.trans v.2)
omit [DecidableEq X] in
theorem hinjectLast_cheap (hp : HCircuit P s τ) (n : ℕ) [NeZero n] :
    HCircuit (injectLast n P) s (τ+companionHeight n) := by
  intro V _ _ v
  apply (hp V v).relabel
  rintro _ ⟨p,rfl⟩
  have e : act (injectLast n P) v p = companion n p.1 (finalIndex n) • act P v p.2 := by
    simp only [act,injectLast,Matrix.of_apply,smul_sum,smul_smul]
  exact .inr ⟨_,⟨p.2,rfl⟩,_,companion_height n _ _,e⟩

theorem hinverse_cost (ha : HCircuit A s τ) (unit : IsUnit A) (pos : 1 ≤ Fintype.card X) :
    HFlagged (packetFlag (Fintype.card X)) A⁻¹
      (Fintype.card X * (3*s + 7*Fintype.card X)) (feedbackHeight (Fintype.card X) s τ) := by
  let n := Fintype.card X
  let _ : NeZero n := ⟨Nat.ne_of_gt pos⟩
  let P := (1 : Mat X) - A
  let B := shifted (step n) P
  let R := shifted (companion n) P
  let F := injectLast n P
  let L := takeLast X n
  have spec : (packetFlag n).Spec R A := packet_spec n A
  refine ⟨R⁻¹,flagged_inverse spec unit,?_⟩
  have a : IsUnit B := flagged_unit (ordinary_spec n P) isUnit_one
  have r : IsUnit R := flagged_unit spec unit
  have cp : HCircuit P (s+n) τ := by simpa [P,n] using (HCircuit.one.sub ha)
  have cb : HCircuit B⁻¹ (n*((s+n)+n)) (n*τ) := hforward_cost cp n
  have cf : HCircuit F (s+n) (τ+companionHeight n) := hinjectLast_cheap cp n
  have cl : HCircuit L 0 0 := htakeLast_cheap _ _
  have cd : HCircuit (1 + L * R⁻¹ * F) (n*n) (closedHeight n s τ) := HCircuit.dense (closed_height cp)
  rw [correction B R F L a r (closed_eq P n)]
  rw [Matrix.mul_assoc B⁻¹]
  conv => arg 1; lhs; rw [← Matrix.mul_one B⁻¹]
  rw [← Matrix.mul_add]
  apply (cb.mul (HCircuit.one.add (cf.mul ((cd.mul cl).mul cb)))).mono
  rw [Fintype.card_prod,Fintype.card_fin]
  dsimp only [n]
  linarith only [Nat.mul_le_mul_right (s+Fintype.card X) pos]

theorem hcompletion_cost (ha : HCircuit A s τ) (pos : 1 ≤ Fintype.card X) :
    ∃ B : Mat X, HFlagged (packetFlag (Fintype.card X)) B
      (Fintype.card X * (3*s + 10*Fintype.card X)) (feedbackHeight (Fintype.card X) (s+Fintype.card X) τ) ∧
      ∀ v, A *ᵥ (B *ᵥ (A *ᵥ v)) = A *ᵥ v := by
  obtain ⟨R,r,c,e⟩ := hcomplete ha
  refine ⟨R⁻¹,(hinverse_cost c r pos).mono (le_of_eq (by ring)),?_⟩
  intro v
  apply e
  rw [Matrix.mulVec_mulVec,R.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp r),
    Matrix.one_mulVec]
end
end Sharp.Clock

/-! # Bounded mixing weights from the combinatorial Nullstellensatz -/
namespace Sharp.Clock
open Finset MvPolynomial
open scoped Matrix
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
variable {n l : ℕ} {M : Mat (Fin l)} {E : Fin n → Finset (Fin l)}

theorem grid_eval {I : Type} [Finite I] (p : MvPolynomial I ℚ) (hp : p ≠ 0)
    (h : p.totalDegree ≤ n) : ∃ w : I → ℚ, (∀ i, Weak n (w i)) ∧ eval w p ≠ 0 := by
  classical
  obtain ⟨m,hm,t⟩ := Finset.exists_mem_eq_sup p.support (support_nonempty.mpr hp)
    (fun m => Finsupp.degree m)
  have z : totalDegree p = Finsupp.degree m := t
  let S := (range (n+1)).image fun u : ℕ => (u:ℚ)
  have a : S.card = n+1 := by
    unfold S
    rw [card_image_of_injective _ (Nat.cast_injective (R:=ℚ)), card_range]
  have b (i : I) : m i < S.card := by
    rw [a]
    exact Nat.lt_succ_of_le ((Finsupp.le_degree i m).trans (z.symm.le.trans h))
  obtain ⟨w,u,v⟩ := combinatorial_nullstellensatz_exists_eval_nonzero
    p m (mem_support_iff.mp hm) z (fun _ => S) b
  refine ⟨w,fun i => ?_,v⟩
  obtain ⟨k,hk,e⟩ := mem_image.mp (u i)
  rw [← e]
  exact Weak.nat ((Nat.le_of_lt_succ (mem_range.mp hk)).trans Nat.lt_two_pow_self.le)

theorem formal_degree (E : Fin n → Finset (Fin l)) (M : Mat (Fin l)) (i j : Fin n) :
    (formalMix E M i j).totalDegree ≤ 2 := by
  have b (x : Fin n) (y : Fin l) (a : Bool) :
      (branch E (X : Edge n l → RingVars n l) a x y).totalDegree ≤ 1 := by
    simp only [branch,Matrix.of_apply]
    split <;> simp
  rw [formalMix,extendMix,Matrix.add_apply]
  apply (totalDegree_add ..).trans
  apply max_le
  · rw [Matrix.diagonal_apply]
    split <;> simp
  rw [Matrix.mul_apply]
  apply totalDegree_finsetSum_le
  intro k _
  apply (totalDegree_mul ..).trans
  refine Nat.add_le_add ?_ (b j k false)
  rw [Matrix.mul_apply]
  apply totalDegree_finsetSum_le
  intro u _
  apply (totalDegree_mul ..).trans
  rw [Matrix.map_apply,totalDegree_C,add_zero]
  exact b i u true

def gridSize (n : ℕ) := (2^n*2^n)*(n*2)

theorem test_degree (E : Fin n → Finset (Fin l)) (M : Mat (Fin l)) (p : Test n) :
    (testPoly E M p).totalDegree ≤ n*2 := by
  rw [testPoly,Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with u|u
  all_goals
    rw [u]
    simp only [Units.smul_def,Units.val_neg,Units.val_one,one_smul,neg_smul,
      MvPolynomial.totalDegree_neg]
    apply (totalDegree_finsetProd ..).trans
    refine (sum_le_card_nsmul _ _ 2 (fun _ _ => formal_degree ..)).trans ?_
    rw [smul_eq_mul,card_univ,Fintype.card_coe]
    exact Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq (Fintype.card_fin _))

theorem grid_degree (E : Fin n → Finset (Fin l)) (M : Mat (Fin l)) :
    (∏ p, testPoly E M p).totalDegree ≤ gridSize n := by
  apply (totalDegree_finsetProd ..).trans
  refine (sum_le_card_nsmul _ _ (n*2) (fun _ _ => test_degree ..)).trans ?_
  rw [card_univ,smul_eq_mul]
  apply Nat.mul_le_mul_right
  refine (Fintype.card_subtype_le _).trans ?_
  simp [Fintype.card_prod]

theorem bounded_weights (good : Neighbors E) (pos : 0 < l) (full : Full M) :
    ∃ w : Edge n l → ℚ, (∀ i, Weak (gridSize n) (w i)) ∧ Full (extendMix E M w) := by
  have h (p : Test n) : testPoly E M p ≠ 0 := by
    obtain ⟨w,z⟩ := route good pos full p.2
    have nz := (detect_det _ (matchSize p.2)).mp z
    rw [← test_eval E M p w] at nz
    exact fun e => nz (by rw [e,map_zero])
  have all : (∏ p, testPoly E M p) ≠ 0 := prod_ne_zero_iff.mpr (fun p _ => h p)
  obtain ⟨w,bound,nz⟩ := grid_eval _ all (grid_degree E M)
  rw [map_prod,prod_ne_zero_iff] at nz
  refine ⟨w,bound,?_⟩
  intro s t eq
  let p : Test n := ⟨(s,t),eq⟩
  have u := nz p (mem_univ _)
  rw [test_eval] at u
  exact (detect_det _ (matchSize eq)).mpr u
end
end Sharp.Clock

-- Sharp.HBoundaryMixing
namespace Sharp.Clock
open Finset
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
variable {τ σ : ℕ}
variable {n l : ℕ} {M : Mat (Fin l)} {E : Fin n → Finset (Fin l)}

theorem branch_height (w : Edge n l → ℚ) (bnd : ∀ i, Weak σ (w i)) (b : Bool) :
    HBound (branch E w b) σ := by
  intro i j
  simp only [branch,Matrix.of_apply]
  split
  · exact bnd _
  · exact Weak.zero

theorem htranspose_degree (good : Neighbors E) (w : Edge n l → ℚ) (bnd : ∀ i, Weak σ (w i)) (b : Bool) :
    HCircuit ((branch E w b)ᵀ) (12*n) σ := by
  apply (HCircuit.sparse (branch_height (E:=E) w bnd b |>.transpose)).mono
  calc
    ∑ j, (univ.filter fun i => (branch E w b)ᵀ j i ≠ 0).card =
        ∑ i, (univ.filter fun j => branch E w b i j ≠ 0).card := by
      simp only [card_filter,Matrix.transpose_apply]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      exact Finset.card_filter (fun i => branch E w b i j ≠ 0) univ
    _ ≤ ∑ _i : Fin n, 12 := sum_le_sum (fun i _ => branch_degree good w b i)
    _ = _ := by simp [mul_comm]

theorem hextend_cost (good : Neighbors E) (w : Edge n l → ℚ) (bnd : ∀ i, Weak σ (w i)) (c : HCircuit M (200*l) τ)
    (shrink : 8*l ≤ 7*n) : HCircuit (extendMix E M w) (200*n) (σ+(σ+τ+σ)) := by
  have u := HCircuit.bound (branch_height (E:=E) w bnd true) (branch_degree good w true)
  have v := htranspose_degree good w bnd false
  apply ((HCircuit.diagonal (fun i => bnd (.inl i))).add ((u.mul c).mul v)).mono
  rw [Fintype.card_fin]
  omega

theorem hmixing (n : ℕ) (pos : 1 ≤ n) :
    ∃ M : Mat (Fin n), Full M ∧ HCircuit M (200*n) (n*(3*gridSize n)) := by
  revert pos
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro pos
    by_cases small : n=1
    · subst n
      exact ⟨1,full_one,(HCircuit.one.mono (Nat.zero_le _)).grow (Nat.zero_le _)⟩
    obtain ⟨l,hl,shrink,E,good⟩ := inner_size (show 2 ≤ n by omega)
    obtain ⟨M,full,c⟩ := ih l (by omega) hl
    obtain ⟨w,bnd,ok⟩ := bounded_weights good hl full
    refine ⟨_,ok,(hextend_cost good w bnd c shrink).grow ?_⟩
    have less : l+1 ≤ n := by omega
    have le : l ≤ n := by omega
    have a : gridSize l ≤ gridSize n := by unfold gridSize;gcongr
    apply le_trans _ (Nat.mul_le_mul_right (3*gridSize n) less)
    have v := Nat.mul_le_mul_left l (Nat.mul_le_mul_left 3 a)
    nlinarith only [v]
end
end Sharp.Clock

-- Sharp.HBoundarySelector
namespace Sharp.Clock
open Finset
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
variable {τ : ℕ}

def selectorHeight (r K τ : ℕ) := (0+τ+feedbackHeight r ((2*K+5)*r+r) (τ+τ))+0
section
variable {u v n : ℕ}

theorem htimeWire_cheap (D : Type) [Fintype D] [DecidableEq D]
    (w : Fin u → Fin n → Option (Fin v)) : HCircuit (timeWire D w) 0 0 := by
  apply HCircuit.cheap
  · intro i j
    simp only [timeWire,Matrix.of_apply]
    split
    · exact Weak.one
    · exact Weak.zero
  intro p q r h k
  simp [timeWire] at h k
  exact Prod.ext (Option.some.inj (h.1.symm.trans k.1)) (h.2.symm.trans k.2)
end

variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D]
  {Q V : Mat D} {M : Mat (Fin n)} {f : Fin n → D → Bool}
variable {K : ℕ} {T : Mat (Slot n D)}

theorem hside_cost (ct : HCircuit T (n*Fintype.card D) 0) (b : Bool) :
    HCircuit (physicalSide b T) (2*n*Fintype.card D) 0 := by
  cases b
  · apply (HCircuit.one.sub ct).mono
    simp only [Fintype.card_prod,Fintype.card_fin]
    exact le_of_eq (by ring)
  · exact ct.mono (Nat.mul_le_mul_right _ (by omega))

theorem hleg_cost (cm : HCircuit M (K*n) τ) (ct : HCircuit T (n*Fintype.card D) 0) (b : Bool) :
    HCircuit (physicalLeg M T b) ((K+2)*Fintype.card (Frame n D)) τ := by
  have p := (cm.copyRight D).mul (hside_cost ct b)
  have h := (htimeWire_cheap D (shiftIndex b)).mul (p.copies (Fin (2*n)))
  simp only [zero_add,add_zero] at h
  apply h.mono
  simp only [Fintype.card_prod,Fintype.card_fin]
  exact le_of_eq (by ring)

theorem hsystem_cost (cm : HCircuit M (K*n) τ) (ct : HCircuit T (n*Fintype.card D) 0) :
    HCircuit (system M T) ((2*K+5)*Fintype.card (Frame n D)) (τ+τ) := by
  apply ((hleg_cost cm ct true).add (hleg_cost cm ct false)).mono
  exact le_of_eq (by ring)

theorem htransfer_cost (cm : HCircuit M (K*n) τ) (ct : HCircuit T (n*Fintype.card D) 0)
    (h : 1 ≤ frames n D) :
    ∃ B : Mat (Frame n D), Corrects (system M T) B ∧
      HFlagged (packetFlag (frames n D)) (transfer M T B)
        (Fintype.card (Fin (frames n D) × Fin n) * (n * Fintype.card D) * (14*K+54)) (selectorHeight (frames n D) K τ) := by
  obtain ⟨B,p,e⟩ := hcompletion_cost (hsystem_cost cm ct) h
  refine ⟨B,e,?_⟩
  let F := packetFlag (frames n D)
  have r := (htimeWire_cheap D (readIndex (n:=n))).flag F
  have q := (htimeWire_cheap D (padIndex (n:=n))).flag F
  have l := (hleg_cost cm ct true).flag F
  apply (((r.mul l).mul p).mul q).mono
  simp only [frames,Fintype.card_prod,Fintype.card_fin]
  exact le_of_eq (by ring)

def HSelector : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (D : Type) [Fintype D] [DecidableEq D], 1 ≤ Fintype.card D →
    ∀ (Q V : Mat D), Q*V = 1 → V*Q = 1 → ∀ f : Fin n → D → Bool,
    HCircuit (hides Q V f) (n * Fintype.card D) 0 →
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (F : Flag I),
      0 < Fintype.card I ∧ Fintype.card I ≤ 2*n*n*n*Fintype.card D ∧
      F.len ≤ Fintype.card I ∧
      HFlagged F (hides Q V (initial f)) (Fintype.card I * (n * Fintype.card D) * (14*200+54)) (selectorHeight (frames n D) 200 (n*(3*gridSize n)))

theorem hselector : HSelector := by
  intro n hn D fd dd hd Q V qv vq f ct
  obtain ⟨M,good,cm⟩ := hmixing n hn
  have h : 1 ≤ frames n D := by
    rw [frames_eq]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hn) hn) hd
  obtain ⟨B,corr,p⟩ := htransfer_cost cm ct h
  have w := p.nest (transfer_spec qv vq good corr)
  refine ⟨Fin (frames n D) × Fin n,inferInstance,inferInstance,bothFlags n D,?_,?_,?_,w⟩
  · simp only [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_pos h hn
  · simp only [Fintype.card_prod,Fintype.card_fin,frames_eq]
    exact le_of_eq (by ring)
  · simp only [Fintype.card_prod,Fintype.card_fin]
    exact le_rfl
end
end Sharp.Clock

-- Sharp.HBoundaryCap
namespace Sharp.Clock
open Finset
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
variable {τ : ℕ}

attribute [local irreducible] tower
variable {n m s e : ℕ}
open tower in
theorem companion_bound (a : n ≤ tower e m) :
    companionHeight n ≤ tower (e+16) m := by
    have i := one m
    have v := zero m
    have c := mul' a (add' (add' (add' (add v v) i) a) i)
    exact elevate (mul' a (add' (add' (invBound a a) c) i)) (by omega)
open tower in
theorem closed_bound (a : n ≤ tower e m) (b : s ≤ tower e m) (t : τ ≤ tower e m) :
    closedHeight n s τ ≤ tower (e+50) m := by
  have i := one m
  have v := zero m
  have c := companion_bound a
  have p := mul' (add' i t) (twicePow (add b a))
  have z := add' (add' v (add' c p)) i
  have l := mul a a
  have w := mul' l (add' (add' v (invBound' l z)) i)
  exact elevate (add' (add' v (mul' l (add' (add' w (add' c p)) i))) i) (by omega)
open tower in
theorem feedback_bound (a : n ≤ tower e m) (b : s ≤ tower e m) (t : τ ≤ tower e m) :
    feedbackHeight n s τ ≤ tower (e+60) m := by
  have w := closed_bound a b t
  have q := add' t (companion_bound a)
  have k := mul a t
  have z := zero m
  exact elevate (add' k (add' z (add' q (add' (add' w z) k)))) (by omega)
open tower in
theorem selector_bound (m : ℕ) :
    selectorHeight (frames (labels m) (Long m)) 200 (labels m*(3*gridSize (labels m))) ≤
      tower 300 (m+2) := by
  have a := dim m
  have z := zero (m+2)
  have j := const 2 (m+2)
  have k := const 3 (m+2)
  have r : labels m ≤ tower 7 (m+2) :=
    le_trans (by unfold labels; omega : labels m ≤ 5*m) (mul' (const 5 _) a)
  have p := twicePow r
  have f : frames (labels m) (Long m) ≤ tower 30 (m+2) := by
    rw [frames_eq,long_volume]
    exact elevate (mul' (mul' (mul' j r) r) (mul' (mul' k a) (twicePow a))) (by omega)
  have u := mul' r (mul' k (mul' (mul p p) (mul' r j)))
  have b := add' (mul' (add' (mul' j (const 200 _)) (const 5 _)) f) f
  have t := feedback_bound (e:=220) (elevate f (by decide)) (elevate b (by decide))
    (elevate (add u u) (by decide))
  exact elevate (add' (add' (add' z u) t) z) (by omega)
end
end Sharp.Clock

-- Sharp.HClockBoundary
namespace Sharp.Clock
open Finset
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500

attribute [local irreducible] tower
variable {m : ℕ}

def HBoundary : Prop :=
  ∃ B e : ℕ, ∀ m : ℕ, 1 ≤ m →
    HReady _ (bridge (Fin m) m) e m B (tower e (m+2))

theorem left_height (i : Fin m) : Weak m.factorial (leftWeight i.val) :=
  ((Weak.cast _).mono (Nat.factorial_le i.isLt.le)).inv

theorem right_height (i : Fin m) : Weak m.factorial (rightWeight i.val) := by
  simpa [rightWeight,leftWeight] using
    (((Weak.one (t:=0)).neg.pow i.val).mul (left_height i))
theorem hboundary (sel : HSelector) : HBoundary := by
  let K := 14*200+54
  refine ⟨15*(K+1),305,?_⟩
  intro m hm
  have hn : 1 ≤ labels m := by unfold labels; omega
  have hd : 1 ≤ Fintype.card (Long m) := by
    rw [long_volume]
    exact Nat.mul_pos (by omega) (by positivity)
  obtain ⟨I,fi,di,F,pos,card,len,p⟩ := sel (labels m) hn _ hd _ _
    (cancel _ _) (undo_left _ _) (slots m) (hhidden_cheap m)
  have v := ((HFlagged.one F).sub p).submatrix output input (input_inj m)
  have u := (((HFlagged.diagonal F (fun p : Fin m × Space (Fin m) m =>
      (left_height p.2.1).inv)).mul v).mul
        (HFlagged.diagonal F (fun p : Fin m × Space (Fin m) m => (right_height p.2.1).inv)))
  have w := (u.of_eq (extract m)).fold
  refine ⟨I × Fin m,inferInstance,inferInstance,_,_,?_,?_,?_,w.grow ?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_pos pos hm
  · rw [Fintype.card_prod,Fintype.card_fin]
    exact tower.elevate (aux_bound card) (by decide)
  · change F.len * 1 ≤ _
    exact (Nat.mul_le_mul len hm).trans (tower.elevate (aux_bound card) (by decide))
  · have c := tower.fct (tower.dim m)
    exact tower.elevate (tower.add' (tower.add' c
      (tower.add' (tower.zero _) (selector_bound m))) c) (by decide)
  · simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_finset,zero_add,add_zero]
    have h : labels m ≤ 5*m := by unfold labels; omega
    have s := Nat.mul_le_mul_right (3*m*2^m*Fintype.card I*(K+1)) h
    dsimp [K] at s ⊢
    linarith only [s]
end
end Sharp.Clock

-- Sharp.HClockCost
namespace Sharp.Clock
open Finset
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
variable {τ σ : ℕ}

def turnHeight (m τ σ : ℕ) := m.factorial+τ+m.factorial+σ
def answerHeight (m τ σ : ℕ) := turnHeight m τ σ + m + turnHeight m τ σ
variable {h m : ℕ}
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {f : Flag I} {g : Flag J} {n s p b : ℕ}

theorem henter_cheap (m h : ℕ) : HCircuit (enter (Fin m) m h) 0 m.factorial := by
  apply HCircuit.cheap
  · intro i j
    simp only [enter,Matrix.of_apply]
    split
    · exact right_height _
    · exact Weak.zero
  intro r p q a b
  by_cases e : r.1.val = h-1-p.1.val ∧ r.2 = p.2
  · by_cases z : r.1.val = h-1-q.1.val ∧ r.2 = q.2
    · exact Prod.ext (Fin.ext (by omega)) (e.2.symm.trans z.2)
    · exact (b (ite_eq_right z)).elim
  · exact (a (ite_eq_right e)).elim

theorem hleave_cost (m h : ℕ) : HCircuit (leave (Fin m) m h) (m*2^m) m.factorial := by
  have a : HBound (leave (Fin m) m h) m.factorial := by
    intro i j
    simp only [leave,Matrix.of_apply]
    split
    · exact left_height _
    · exact Weak.zero
  apply (HCircuit.budget a).mono
  rw [← volume m m]
  apply (card_le_card_of_injOn Prod.snd _ _).trans (card_le_univ (univ : Finset (Space (Fin m) m)))
  · intro a _
    exact mem_univ _
  rintro ⟨p,x⟩ hp ⟨q,y⟩ hq e
  change x = y at e
  subst y
  have get (z : Space (Fin m) h) (hz : leave (Fin m) m h z x ≠ 0) :
      z.1.val = x.1.val % h ∧ z.2 = x.2 := by
    by_contra no
    exact hz (ite_eq_right no)
  have a := get p (mem_filter.mp hp).2
  have b := get q (mem_filter.mp hq).2
  exact Prod.ext (Prod.ext (Fin.ext (a.1.trans b.1.symm)) (a.2.trans b.2.symm)) rfl

theorem hclosure (fit : h ≤ m)
    (bh : HFlagged f (bridge (Fin m) m) n τ) (op : HFlagged f (openClock (Fin m) h) s σ) :
    HFlagged f (cyclic (Fin m) h) (Fintype.card I * (m*2^m) + n + Fintype.card I * (h*2^m) + s) (turnHeight m τ σ) := by
  rw [wrap fit (Fintype.card_fin m)]
  have u := ((hleave_cost m h).flag f).mul bh
  have v := (HFlagged.one f).add (u.mul ((henter_cheap m h).flag f))
  simpa only [turnHeight,mul_zero,add_zero,zero_add,volume] using v.mul op

theorem hto_zeta [NeZero h] (cy : HFlagged f (cyclic (Fin m) h) n τ) :
    HFlagged (f.prod (Flag.flat (Fin h))) (zeta (Fin m)) n τ := by
  have u := cy.submatrix (turn (Fin m) h) (turn (Fin m) h) (turn (Fin m) h).injective
  rw [rotate] at u
  exact u.fold

theorem hto_walsh (z : HFlagged f (zeta (Fin m)) n τ) :
    HFlagged f (walsh m) (2*n) (τ+m+τ) := by
  have u := z.submatrix (complement (Fin m)) (complement (Fin m)) (complement (Fin m)).injective
  rw [reversed] at u
  rw [factor,sign,two_mul]
  have w (x : Finset (Fin m)) : Weak m ((-2:ℚ)^x.card) := by
    have le : x.card ≤ m := (card_le_univ _).trans_eq (Fintype.card_fin _)
    exact (Weak.two.neg.pow x.card).mono (by simpa)
  exact (z.mul (HFlagged.diagonal f w)).mul u

theorem hcombine [NeZero h] (fit : h ≤ m)
    (bh : HFlagged f (bridge (Fin m) m) (Fintype.card I * (m*2^m) * b) τ)
    (op : HFlagged g (openClock (Fin m) h) (Fintype.card J * (h*2^m) * p) σ) :
    HFlagged ((f.prod g).prod (Flag.flat (Fin h))) (walsh m)
      (Fintype.card (I × J) * 2^m * (2*((b+2)*m+h*p))) (answerHeight m τ σ) := by
  apply (hto_walsh (hto_zeta (hclosure fit (bh.left g) (HFlagged.right f op)))).mono
  simp only [Fintype.card_prod]
  have q := Nat.mul_le_mul_left (2*(Fintype.card I*Fintype.card J)*2^m) fit
  linarith
end
end Sharp.Clock
