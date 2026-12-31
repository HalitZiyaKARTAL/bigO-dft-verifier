import Submission.Sharp.ClockWrap
import Submission.Sharp.SparseOps
import Submission.Sharp.ClockBound
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.MvPolynomial.Funext

set_option autoImplicit false

set_option maxHeartbeats 800000
set_option maxRecDepth 5000

/-! # Full square minors and prescribed values on a row set -/
namespace Sharp.Clock
open Finset
open scoped Matrix Kronecker
noncomputable section
variable {X : Type} [DecidableEq X] [Fintype X] {A : Mat X} {s : ℕ}

def OnCols (t : Finset X) (x : X → ℚ) := ∀ j, j ∉ t → x j = 0
def Detect (M : Mat X) (s t : Finset X) :=
  ∀ x : X → ℚ, OnCols t x → (∀ i ∈ s, (M *ᵥ x) i = 0) → x = 0
def Full (M : Mat X) := ∀ s t : Finset X, s.card = t.card → Detect M s t

def extend0 (t : Finset X) (v : t → ℚ) (j : X) : ℚ := if h : j ∈ t then v ⟨j,h⟩ else 0
omit [Fintype X] in
theorem extend_on (t : Finset X) (v : t → ℚ) : OnCols t (extend0 t v) := by
  intro i hi
  simp [extend0,hi]
omit [Fintype X] in
theorem extend_val (t : Finset X) (v : t → ℚ) (i : t) : extend0 t v i = v i := by
  simp [extend0,i.property]
omit [Fintype X] in
theorem restrict_eq {t : Finset X} {v : X → ℚ} (hv : OnCols t v) :
    extend0 t (fun j => v j) = v := by
  funext i
  by_cases e : i ∈ t
  · simp [extend0,e]
  · simp [extend0,e,hv _ e]

def minor {s t : Finset X} (M : Mat X) (e : t ≃ s) : Mat t :=
  M.submatrix (fun i => (e i).val) Subtype.val

theorem restrict_mul {s t : Finset X} (M : Mat X) (e : t ≃ s) (v : t → ℚ) (i : t) :
    (minor M e *ᵥ v) i = (M *ᵥ extend0 t v) (e i) := by
  simp only [minor,Matrix.mulVec,dotProduct,Matrix.submatrix_apply]
  have h : ∑ j ∈ t, M (e i) j * extend0 t v j = ∑ j, M (e i) j * extend0 t v j := by
    exact sum_subset (subset_univ _) (fun j _ hj => by rw [extend_on t v _ hj,mul_zero])
  rw [← h,← sum_attach t]
  change _ = ∑ j : t, M (e i) j * extend0 t v j
  exact sum_congr rfl fun j _ => by rw [extend_val]

theorem detect_iff {s t : Finset X} (M : Mat X) (e : t ≃ s) :
    Detect M s t ↔ IsUnit (minor M e) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro h x y eq
    have z : extend0 t (x-y) = 0 := by
      apply h _ (extend_on _ _)
      intro i hi
      obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
      have u := restrict_mul M e (x-y) j
      rw [hj,Matrix.mulVec_sub,eq,sub_self] at u
      exact u.symm
    apply sub_eq_zero.mp
    funext j
    exact (extend_val t _ j).symm.trans (congrFun z _)
  intro inj x hx hz
  let y : t → ℚ := fun j => x j
  have r : extend0 t y = x := restrict_eq hx
  have z : y = 0 := by
    apply inj
    rw [Matrix.mulVec_zero]
    funext i
    rw [restrict_mul,r]
    exact hz _ (e i).property
  rw [← r,z]
  funext j
  simp [extend0]

theorem detect_det {s t : Finset X} (M : Mat X) (e : t ≃ s) :
    Detect M s t ↔ (minor M e).det ≠ 0 := by
  rw [detect_iff M e,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]

def matchSize {s t : Finset X} (e : s.card = t.card) : t ≃ s :=
  Fintype.equivOfCardEq (by simp [e])

theorem interpolate {s t : Finset X} (full : Full A) (le : s.card = t.card) (y : X → ℚ) :
    ∃ x, OnCols t x ∧ ∀ i ∈ s, (A *ᵥ x) i = y i := by
  let e := matchSize le
  have u := (detect_iff A e).mp (full _ _ le)
  obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr u (fun j => y (e j))
  refine ⟨extend0 t v,extend_on t _,?_⟩
  intro i hi
  obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
  have b := restrict_mul A e v j
  rw [hv,hj] at b
  simpa [hj] using b.symm
end
end Sharp.Clock

/-! # Estimates for a lossless neighbor map
For j ≤ n/2 and an inner layer of size at least 3n/4,
twelve independent choices per vertex give failure fraction ≤ 2⁻ʲ. -/
namespace Sharp.Clock
open Finset
noncomputable section
variable {n l j : ℕ}

theorem one_more_pow (k : ℕ) : (k+1)^k ≤ 3*k^k := by
  by_cases e : k=0
  · subst k
    decide
  have a := Real.one_add_inv_pow_le_exp (n:=k)
  have b : ((k:ℝ)+1)^k ≤ 3*(k:ℝ)^k := by
    have eq : (k:ℝ)+1 = (1+(k:ℝ)⁻¹)*k := by
      rw [add_mul,one_mul,inv_mul_cancel₀ (by exact_mod_cast e)]
    rw [eq,mul_pow]
    exact mul_le_mul_of_nonneg_right (a.trans Real.exp_one_lt_three.le) (by positivity)
  exact_mod_cast b

theorem fact_lower (j : ℕ) : j^j ≤ 3^j*j.factorial := by
  induction j with
  | zero => decide
  | succ j ih =>
    have v := (one_more_pow j).trans (Nat.mul_le_mul_left _ ih)
    rw [pow_succ,Nat.factorial_succ,pow_succ]
    exact (Nat.mul_le_mul_right (j+1) v).trans (le_of_eq (by ring))

theorem choose_bound (n j : ℕ) : n.choose j * j^j ≤ (3*n)^j := by
  have u := Nat.descFactorial_le_pow n j
  rw [Nat.descFactorial_eq_factorial_mul_choose] at u
  rw [mul_pow]
  exact (Nat.mul_le_mul_left (n.choose j) (fact_lower j)).trans
    ((le_of_eq (by ring)).trans (Nat.mul_le_mul_left (3^j) u))

theorem power_ratio (h : 3*j ≤ 2*l) : 36*j^10 ≤ l^10 := by
  have b := Nat.pow_le_pow_left h 10
  rw [mul_pow,mul_pow] at b
  norm_num at b
  omega

theorem layer_estimate (h : 3*n ≤ 4*l) (s : 2*j ≤ n) :
    2^j*(n.choose j*l.choose j)*((j^12)^j) ≤ (l^12)^j := by
  have a : 2*(3*n)*(3*l)*j^10 ≤ l^12 := by
    have u := Nat.mul_le_mul_right (2*3*(3*l)*j^10) (show n ≤ 2*l by omega)
    have v := Nat.mul_le_mul_left (l*l) (power_ratio (show 3*j ≤ 2*l by omega))
    linarith only [u,v]
  calc
    2^j*(n.choose j*l.choose j)*((j^12)^j) =
        2^j*(n.choose j*j^j)*(l.choose j*j^j)*(j^10)^j := by
      rw [show j^12 = j*j*j^10 by ring,mul_pow,mul_pow]
      ring
    _ ≤ 2^j*((3*n)^j)*((3*l)^j)*(j^10)^j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (choose_bound n j))
        (choose_bound l j))
    _ = (2*(3*n)*(3*l)*j^10)^j := by simp only [mul_pow]
    _ ≤ (l^12)^j := Nat.pow_le_pow_left a j

theorem layer_total (h : 3*n ≤ 4*l) (s : 2*j ≤ n) :
    2^j*(n.choose j*l.choose j*((j^12)^j*(l^12)^(n-j))) ≤ (l^12)^n := by
  have e := Nat.mul_le_mul_right ((l^12)^(n-j)) (layer_estimate h s)
  rw [← pow_add,Nat.add_sub_of_le (by omega : j ≤ n)] at e
  simpa only [mul_assoc] using e

theorem strict_geom (K r : ℕ) (pos : 0 < K) (a : ℕ → ℕ)
    (h : ∀ i < r, 2^(i+1)*a i ≤ K) : ∑ i ∈ range r, a i < K := by
  induction r generalizing a with
  | zero => simpa using pos
  | succ r ih =>
    have next := ih (fun i => 2*a (i+1)) (by
      intro i hi
      rw [← mul_assoc,← pow_succ]
      exact h (i+1) (by omega))
    rw [← mul_sum] at next
    have p := h 0 (by omega)
    norm_num at p
    rw [sum_range_succ']
    omega
end
end Sharp.Clock

/-! # A neighbor map with twelve choices at each input
The proof counts all choice functions with a small neighborhood, then
uses Hall's theorem on any subset of at most half the vertices. -/
namespace Sharp.Clock
open Finset
noncomputable section
variable {n l j : ℕ}

abbrev Choices (n l : ℕ) := Fin n → Fin 12 → Fin l

def confined (s : Finset (Fin n)) (t : Finset (Fin l)) : Finset (Choices n l) :=
  Fintype.piFinset fun i =>
    if i ∈ s then Fintype.piFinset (fun _ : Fin 12 => t) else univ

theorem confined_card (s : Finset (Fin n)) (t : Finset (Fin l)) :
    (confined s t).card = (t.card^12)^s.card * (l^12)^(n-s.card) := by
  have b : (univ.filter fun i => i ∉ s) = sᶜ := by ext; simp
  rw [confined,Fintype.card_piFinset]
  simp only [apply_ite Finset.card,Fintype.card_piFinset,prod_const,card_univ,
    Fintype.card_fun,Fintype.card_fin]
  rw [prod_ite,prod_const,prod_const,b,filter_mem_eq_inter,univ_inter,card_compl,Fintype.card_fin]

def pairs (n l j : ℕ) :=
  (univ.powersetCard j : Finset (Finset (Fin n))) ×ˢ
    (univ.powersetCard j : Finset (Finset (Fin l)))

def deficient (n l j : ℕ) : Finset (Choices n l) :=
  (pairs n l j).biUnion fun p => confined p.1 p.2

theorem deficient_card (n l j : ℕ) :
    (deficient n l j).card ≤ n.choose j*l.choose j*((j^12)^j*(l^12)^(n-j)) := by
  apply card_biUnion_le.trans
  calc
    ∑ p ∈ pairs n l j, (confined p.1 p.2).card =
        ∑ _ ∈ pairs n l j, (j^12)^j*(l^12)^(n-j) := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨a,b⟩ := mem_product.mp hp
      rw [confined_card,(mem_powersetCard.mp a).2,(mem_powersetCard.mp b).2]
    _ ≤ _ := by simp [pairs,card_powersetCard]

def badMaps (n l : ℕ) := (range (n/2)).biUnion fun i => deficient n l (i+1)

theorem bad_card (h : 3*n ≤ 4*l) (pos : 0 < l) :
    (badMaps n l).card < Fintype.card (Choices n l) := by
  apply lt_of_le_of_lt card_biUnion_le
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  apply strict_geom _ _ (by positivity)
  intro i hi
  exact (Nat.mul_le_mul_left _ (deficient_card n l _)).trans (layer_total h (by omega))

def Neighbors (E : Fin n → Finset (Fin l)) : Prop :=
  (∀ i, (E i).card ≤ 12) ∧
  ∀ s : Finset (Fin n), 2*s.card ≤ n → s.card ≤ (s.biUnion E).card

theorem exists_neighbors (h : 3*n ≤ 4*l) (pos : 0 < l) :
    ∃ E : Fin n → Finset (Fin l), Neighbors E := by
  obtain ⟨f,no⟩ : ∃ f, f ∉ badMaps n l := by
    by_contra! w
    exact ((card_lt_iff_ne_univ _).mp (bad_card h pos)) (eq_univ_of_forall w)
  let E := fun i => univ.image (f i)
  refine ⟨E,fun i => card_image_le.trans (by simp),?_⟩
  intro s small
  by_contra! lt
  obtain ⟨t,sub,_,ct⟩ := exists_subsuperset_card_eq (subset_univ (s.biUnion E)) lt.le
    (by rw [card_fin]; omega)
  have c : f ∈ confined s t := by
    rw [confined,Fintype.mem_piFinset]
    intro i
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi,Fintype.mem_piFinset]
      intro a
      exact sub (mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ (mem_univ a)⟩)
    · rw [ite_eq_right hi]
      exact mem_univ _
  apply no
  refine mem_biUnion.mpr ⟨s.card-1,mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s.card)]
  exact mem_biUnion.mpr ⟨(s,t),mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
    mem_powersetCard.mpr ⟨subset_univ _,ct⟩⟩,c⟩

theorem neighbors_match {E : Fin n → Finset (Fin l)} (good : Neighbors E)
    {s : Finset (Fin n)} (le : 2*s.card ≤ n) (pos : 0 < l) :
    ∃ f : Fin n → Fin l, Set.InjOn f s ∧ ∀ i ∈ s, f i ∈ E i := by
  have h (a : Finset s) : a.card ≤ (a.biUnion fun i => E i).card := by
    let u := a.image (fun i : s => i.val)
    have c : u.card = a.card := card_image_of_injective _ Subtype.val_injective
    have v : a.card ≤ s.card := (card_le_univ _).trans_eq (Fintype.card_coe _)
    have w : u.biUnion E = a.biUnion (fun i => E i) := by
      ext i
      simp [u]
    rw [← c,← w]
    exact good.2 _ (by omega)
  obtain ⟨g,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp h
  let f := fun i : Fin n => if e : i ∈ s then g ⟨i,e⟩ else ⟨0,pos⟩
  refine ⟨f,?_,?_⟩
  · intro i hi j hj e
    have a : i ∈ s := hi
    have b : j ∈ s := hj
    simp [f,a,b] at e
    exact congrArg Subtype.val (inj e)
  intro i hi
  simpa [f,hi] using mem ⟨i,hi⟩
end
end Sharp.Clock

/-! # Routing a minor through an inner mixing matrix
The intersection of its row and column sets passes along direct
diagonal wires. The two unmatched sets are disjoint and equal in size,
so each uses at most half of the outer vertices. -/
namespace Sharp.Clock
open Finset
open scoped Matrix
noncomputable section
variable {n l : ℕ} {M : Mat (Fin l)} {E : Fin n → Finset (Fin l)}
  {s t : Finset (Fin n)} {g : Fin n → Fin l}

abbrev Edge (n l : ℕ) := Fin n ⊕ (Bool × Fin n × Fin l)

def branch {R : Type} [Zero R] (E : Fin n → Finset (Fin l)) (w : Edge n l → R)
    (b : Bool) : Matrix (Fin n) (Fin l) R :=
  Matrix.of fun i j => if j ∈ E i then w (.inr (b,i,j)) else 0

def extendMix {R : Type} [CommRing R] (E : Fin n → Finset (Fin l)) (M : Matrix (Fin l) (Fin l) R)
    (w : Edge n l → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal (fun i => w (.inl i)) + branch E w true * M * (branch E w false)ᵀ

def paths (s : Finset (Fin n)) (g : Fin n → Fin l) : Matrix (Fin n) (Fin l) ℚ :=
  Matrix.of fun i j => if i ∈ s ∧ g i = j then 1 else 0

theorem path_pull (s : Finset (Fin n)) (g : Fin n → Fin l) (x : Fin l → ℚ) (i : Fin n) :
    (paths s g *ᵥ x) i = if i ∈ s then x (g i) else 0 := by
  by_cases h : i ∈ s <;> simp [Matrix.mulVec,paths,dotProduct,h,ite_mul]

theorem path_push (inj : Set.InjOn g s) (x : Fin n → ℚ) {i : Fin n} (hi : i ∈ s) :
    ((paths s g)ᵀ *ᵥ x) (g i) = x i := by
  rw [Matrix.mulVec,dotProduct,sum_eq_single_of_mem i (mem_univ _)]
  · simp [paths,hi]
  intro j _ ne
  have bad : ¬ (j ∈ s ∧ g j = g i) := fun e => ne (inj e.1 hi e.2)
  simp [paths,bad]

theorem path_image (s : Finset (Fin n)) (g : Fin n → Fin l) (x : Fin n → ℚ) :
    OnCols (s.image g) ((paths s g)ᵀ *ᵥ x) := by
  intro j no
  rw [Matrix.mulVec,dotProduct]
  exact sum_eq_zero fun i _ => by
    have bad : ¬ (i ∈ s ∧ g i = j) := fun e => no (mem_image.mpr ⟨_,e⟩)
    simp [paths,bad]

theorem unmatched (eq : s.card = t.card) :
    (s \ t).card = (t \ s).card ∧ 2*(s \ t).card ≤ n ∧ 2*(t \ s).card ≤ n := by
  have u : (s \ t).card = (t \ s).card := by rw [card_sdiff,card_sdiff,inter_comm,eq]
  have d : Disjoint (s \ t) (t \ s) := disjoint_sdiff.mono_left sdiff_subset
  have v := card_le_univ ((s \ t) ∪ (t \ s))
  rw [card_union_of_disjoint d,Fintype.card_fin] at v
  omega

theorem route_detect {f : Fin n → Fin l} (full : Full M)
    (eq : s.card = t.card) (a : Set.InjOn f ↑(s \ t)) (b : Set.InjOn g ↑(t \ s)) :
    Detect (Matrix.diagonal (fun i => if i ∈ s ∩ t then (1:ℚ) else 0) +
      paths (s \ t) f * M * (paths (t \ s) g)ᵀ) s t := by
  intro x support zero
  let y := (paths (t \ s) g)ᵀ *ᵥ x
  have u (i : Fin n) (hi : i ∈ s) :
      (if i ∈ s ∩ t then (1:ℚ) else 0) * x i +
        (if i ∈ s \ t then (M *ᵥ y) (f i) else 0) = 0 := by
    have h := zero i hi
    rwa [Matrix.add_mulVec,Pi.add_apply,Matrix.mulVec_diagonal,← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec,path_pull] at h
  have z : y = 0 := by
    apply full ((s \ t).image f) ((t \ s).image g) _ _ (path_image _ _ x)
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨h,k⟩ := mem_sdiff.mp hj
      simpa [h,k,y] using u j h
    rw [card_image_of_injOn a,card_image_of_injOn b]
    exact (unmatched eq).1
  funext i
  by_cases it : i ∈ t
  · by_cases is : i ∈ s
    · simpa [is,it] using u i is
    · exact (path_push b x (mem_sdiff.mpr ⟨it,is⟩)).symm.trans (congrFun z _)
  exact support i it

def routeWeights (s t : Finset (Fin n)) (f g : Fin n → Fin l) : Edge n l → ℚ
  | .inl i => if i ∈ s ∩ t then 1 else 0
  | .inr (true,i,j) => paths (s \ t) f i j
  | .inr (false,i,j) => paths (t \ s) g i j

theorem route_branch {w : Edge n l → ℚ} {b : Bool} (ok : ∀ i ∈ s, g i ∈ E i)
    (e : ∀ i j, w (.inr (b,i,j)) = paths s g i j) : branch E w b = paths s g := by
  ext i j
  rw [branch,Matrix.of_apply,e]
  by_cases h : j ∈ E i
  · rw [ite_eq_left h]
  have no : ¬ (i ∈ s ∧ g i = j) := fun a => h (a.2 ▸ ok i a.1)
  simp [h,paths,no]

theorem route (good : Neighbors E) (pos : 0 < l) (full : Full M) (eq : s.card = t.card) :
    ∃ w, Detect (extendMix E M w) s t := by
  obtain ⟨_,u,v⟩ := unmatched eq
  obtain ⟨f,fi,fm⟩ := neighbors_match good u pos
  obtain ⟨g,gi,gm⟩ := neighbors_match good v pos
  refine ⟨routeWeights s t f g,?_⟩
  rw [extendMix,route_branch (b:=true) fm (fun _ _ => rfl),
    route_branch (b:=false) gm (fun _ _ => rfl)]
  exact route_detect full eq fi gi
end
end Sharp.Clock

/-! # Choosing rational weights for all minors simultaneously -/
namespace Sharp.Clock
open Finset
open scoped Matrix
noncomputable section
variable {n l : ℕ} {M : Mat (Fin l)} {E : Fin n → Finset (Fin l)}

open MvPolynomial

abbrev RingVars (n l : ℕ) := MvPolynomial (Edge n l) ℚ

def formalMix (E : Fin n → Finset (Fin l)) (M : Mat (Fin l)) :
    Matrix (Fin n) (Fin n) (RingVars n l) :=
  extendMix E (M.map C) X

theorem branch_eval (E : Fin n → Finset (Fin l)) (w : Edge n l → ℚ) (b : Bool) :
    (branch E X b).map (eval w) = branch E w b := by
  ext i j
  simp [branch,apply_ite (eval w)]

theorem formal_eval (E : Fin n → Finset (Fin l)) (M : Mat (Fin l)) (w : Edge n l → ℚ) :
    (formalMix E M).map (eval w) = extendMix E M w := by
  have mc : (M.map (C : ℚ →+* RingVars n l)).map (eval w) = M := by
    ext i j
    simp
  rw [formalMix,extendMix,extendMix,Matrix.map_add _ (map_add (eval w)),Matrix.map_mul,
    Matrix.map_mul,mc,Matrix.transpose_map,branch_eval,branch_eval]
  congr 1
  ext i j
  simp [Matrix.diagonal_apply,apply_ite (eval w)]

abbrev Test (n : ℕ) :=
  {p : Finset (Fin n) × Finset (Fin n) // p.1.card = p.2.card}

def testPoly (E : Fin n → Finset (Fin l)) (M : Mat (Fin l)) (p : Test n) : RingVars n l :=
  ((formalMix E M).submatrix (fun i => (matchSize p.2 i).val) Subtype.val).det

theorem test_eval (E : Fin n → Finset (Fin l)) (M : Mat (Fin l)) (p : Test n)
    (w : Edge n l → ℚ) :
    eval w (testPoly E M p) = (minor (extendMix E M w) (matchSize p.2)).det := by
  rw [testPoly,RingHom.map_det,RingHom.mapMatrix_apply,← formal_eval E M w]
  rfl
end
end Sharp.Clock

/-! # A linear-size rational mixing circuit
The inner width shrinks by at least an eighth. For a minor, Hall's
condition is needed only up to half the outer width. -/
namespace Sharp.Clock
open Finset
open scoped Matrix
noncomputable section
variable {n l : ℕ} {E : Fin n → Finset (Fin l)} {s t : Finset (Fin n)}

theorem branch_degree (good : Neighbors E) (w : Edge n l → ℚ) (b : Bool) (i : Fin n) :
    (univ.filter fun j => branch E w b i j ≠ 0).card ≤ 12 := by
  apply le_trans _ (good.1 i)
  apply card_le_card
  intro j h
  by_contra no
  exact (mem_filter.mp h).2 (ite_eq_right no)

theorem inner_size (large : 2 ≤ n) :
    ∃ l : ℕ, 0 < l ∧ 8*l ≤ 7*n ∧ ∃ E : Fin n → Finset (Fin l), Neighbors E := by
  by_cases h : 4 ≤ n
  · exact ⟨n-n/4,by omega,by omega,exists_neighbors (by omega) (by omega)⟩
  refine ⟨n-1,by omega,by omega,fun _ => univ,fun i => by simp; omega,?_⟩
  intro s le
  by_cases h : s.Nonempty
  · have eq : (s.biUnion fun _ => (univ : Finset (Fin (n-1)))) = univ := by
      obtain ⟨i,hi⟩ := h
      exact eq_univ_of_forall fun _ => mem_biUnion.mpr ⟨i,hi,mem_univ _⟩
    rw [eq,card_fin]
    omega
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

theorem full_one : Full (1 : Mat (Fin 1)) := by
  intro s t h x hx zero
  funext i
  by_cases hi : i ∈ t
  · obtain ⟨j,hj⟩ := card_pos.mp (h.symm ▸ card_pos.mpr ⟨_,hi⟩ : 0 < s.card)
    simpa [Subsingleton.elim j i] using zero j hj
  exact hx i hi
end
end Sharp.Clock
