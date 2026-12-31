import Submission.Sharp.ActionWeight
import Mathlib.Algebra.BigOperators.Ring.Finset
import Submission.Sharp.ActionRate
import Mathlib.Algebra.Ring.Fin

set_option autoImplicit false

set_option maxRecDepth 5000

/-! # Grid transversals and isolated symbol changes -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
namespace Cluster
variable {T : Type} {d K R : ℕ}

abbrev Slot (d : ℕ) := Fin d × Fin d
abbrev Grid (d : ℕ) (T : Type) := Slot d → T
abbrev Choice (d : ℕ) := Fin d → Fin d

def Move [Zero T] [One T] (f : Choice d) (x y : Grid d T) : Prop :=
  ∀ s, if s.2 = f s.1 then x s = 0 ∧ y s = 1 else x s = y s

structure Isolation (d : ℕ) (T : Type) [Zero T] [One T] [Fintype T] where
  family : Finset (Choice d)
  source : Finset (Grid d T)
  target : source ↪ Grid d T
  active : source → family
  good : ∀ x, Move (active x).1 x.1 (target x)
  unique : ∀ (x y : source) (f : Choice d), f ∈ family →
    Move f x.1 (target y) → x=y ∧ f=(active x).1
  count : family.card ≤ (Fintype.card T)^d
  bound : Fintype.card (Grid d T) ≤ 10000 * source.card

abbrev Pool (d K R : ℕ) := Fin R → Fin d → Fin K ↪ Fin d

def Located (u : Pool d K R) (f : Choice d) :=
  ∃ (c : Fin R) (s : Fin d → Fin K), ∀ i, f i = u c i (s i)
variable [Zero T] [One T]

theorem Move.source_unique {f : Choice d} {x y z : Grid d T}
    (u : Move f x z) (v : Move f y z) : x=y := by
  funext s
  have ux := u s
  have vy := v s
  by_cases e : s.2 = f s.1
  · rw [ite_eq_left e] at ux vy
    exact ux.1.trans vy.1.symm
  · rw [ite_eq_right e] at ux vy
    exact ux.trans vy.symm
end Cluster
end
end Sharp

/-! # Ordered-pair sampling from an arbitrary distribution -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
namespace Cluster

namespace Draw
variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq I] {D B : ℕ}

def refresh (i : I) (w : (I → A) × A) :=
  (Function.update w.1 i w.2,w.1 i)
omit [Fintype A] [Fintype I] in
theorem refresh_inv (i : I) : Function.Involutive (refresh (A:=A) i) := by
  rintro ⟨f,x⟩
  simp [refresh]

theorem resample (i : I) (g : (I → A) → ℕ) :
    Fintype.card A * (∑ w, g w) = ∑ w, ∑ x, g (Function.update w i x) := by
  have p := Equiv.sum_comp (refresh_inv (A:=A) i).toPerm (fun z => g z.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at p
  simpa [refresh,Function.Involutive.toPerm,mul_sum] using p.symm

theorem pairs {i j : I} (ne : i ≠ j) (cost : A → A → ℕ) :
    Fintype.card A ^ 2 * (∑ f : I → A, cost (f i) (f j)) =
      Fintype.card (I → A) * (∑ x, ∑ y, cost x y) := by
  rw [pow_two,mul_assoc,resample j]
  have e : (∑ w : I → A, ∑ x : A, cost (Function.update w j x i)
      (Function.update w j x j)) = ∑ w : I → A, ∑ x : A, cost (w i) x := by
    simp [ne]
  rw [e,resample i]
  simp
variable [Nonempty A]

theorem pair_bound {i j : I} (ne : i ≠ j) (cost : A → A → ℕ)
    (bound : D * (∑ x, ∑ y, cost x y) ≤ Fintype.card A ^ 2 * B) :
    D * (∑ f : I → A, cost (f i) (f j)) ≤ Fintype.card (I → A) * B := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Fintype.card_pos (α:=A)) 2)
  rw [mul_left_comm,pairs ne,mul_left_comm D,mul_left_comm _ (Fintype.card (I → A)) B]
  exact Nat.mul_le_mul_left _ bound

theorem sample (I : Type) [Fintype I] [DecidableEq I] (cost : A → A → ℕ)
    (bound : D * (∑ x, ∑ y, cost x y) ≤ Fintype.card A ^ 2 * B) :
    ∃ f : I → A, D * (∑ i, ∑ j ∈ univ.erase i, cost (f i) (f j)) ≤
      Fintype.card I * ((Fintype.card I - 1) * B) := by
  let size := Fintype.card (I → A)
  have one (i : I) :
      (∑ f : I → A, ∑ j ∈ univ.erase i, D * cost (f i) (f j)) ≤
        size * ((Fintype.card I-1)*B) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _ ∈ univ.erase i, size * B := by
        refine sum_le_sum fun j hj => ?_
        rw [← mul_sum]
        exact pair_bound (mem_erase.mp hj).1.symm cost bound
      _ = _ := by rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,smul_eq_mul]; ring
  have both :
      (∑ f : I → A, D * (∑ i, ∑ j ∈ univ.erase i, cost (f i) (f j))) ≤
        ∑ _ : I → A, Fintype.card I * ((Fintype.card I-1)*B) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine (sum_le_sum (fun i _ => one i)).trans_eq ?_
    rw [sum_const,sum_const,card_univ,card_univ,smul_eq_mul,smul_eq_mul]
    unfold size
    ring
  obtain ⟨f,_,h⟩ := exists_le_of_sum_le univ_nonempty both
  exact ⟨f,h⟩
end Draw
end Cluster
end
end Sharp

/-! # Common starts and the overlap moment of transversals -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
namespace Cluster
variable {T : Type} {d : ℕ}

namespace Draw

def sites (f : Choice d) : Finset (Slot d) := univ.image fun i => (i,f i)

@[simp] theorem mem_sites {s : Slot d} {f : Choice d} : s ∈ sites f ↔ s.2 = f s.1 := by
  rcases s with ⟨i,j⟩
  simp [sites,eq_comm]

@[simp] theorem site_count (f : Choice d) : (sites f).card = d := by
  have inj : Function.Injective (fun i => (i,f i)) := fun _ _ e => congrArg Prod.fst e
  rw [sites,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

def moment (a : ℕ) (f g : Choice d) := a^(sites f ∩ sites g).card

theorem moment_prod (a : ℕ) (f g : Choice d) :
    moment a f g = ∏ i, if f i = g i then a else 1 := by
  let E := univ.filter fun i => f i = g i
  have inj : Function.Injective (fun i => (i,f i)) := fun _ _ e => congrArg Prod.fst e
  have he : sites f ∩ sites g = E.image (fun i => (i,f i)) := by
    ext ⟨i,j⟩
    simp [E]
    constructor
    · rintro ⟨rfl,h⟩
      exact ⟨h,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨rfl,h⟩
  rw [moment,he,card_image_of_injective _ inj,← prod_filter,prod_const]
variable [Fintype T] [DecidableEq T]

def cylinder (q : T) (S : Finset (Slot d)) : Finset (Grid d T) :=
  univ.filter fun x => ∀ i ∈ S, x i = q

theorem cylinder_count (q : T) (S : Finset (Slot d)) :
    Fintype.card T ^ S.card * (cylinder q S).card = Fintype.card (Grid d T) := by
  let v (i : Slot d) (x : T) := if i ∈ S → x = q then (1:ℕ) else 0
  have ok (x : Grid d T) :
      (∏ i, v i (x i)) = if ∀ i ∈ S, x i = q then 1 else 0 := by
    simp only [v,prod_boole,mem_univ,forall_true_left]
  have mass (i : Slot d) :
      (if i ∈ S then Fintype.card T else 1) * (∑ x, v i x) = Fintype.card T := by
    by_cases h : i ∈ S <;> simp [v,h]
  rw [cylinder,card_filter]
  simp_rw [← ok]
  rw [← Fintype.prod_sum (κ:=fun _ : Slot d => T) v]
  have m : (∏ i : Slot d, if i ∈ S then Fintype.card T else 1) =
      Fintype.card T ^ S.card := by rw [← prod_filter]; simp
  rw [← m,← prod_mul_distrib]
  simp only [mass,prod_const,card_univ,Grid,Fintype.card_fun]

theorem common_count (q : T) (f g : Choice d) :
    (Fintype.card T ^ d)^2 * (cylinder q (sites f ∪ sites g)).card =
      moment (Fintype.card T) f g * Fintype.card (Grid d T) := by
  have e := card_union_add_card_inter (sites f) (sites g)
  rw [site_count,site_count] at e
  rw [← cylinder_count q (sites f ∪ sites g),moment,pow_two,← pow_add,← e,pow_add]
  ring
end Draw
end Cluster
end
end Sharp

/-! # Losses from collisions at either endpoint -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
namespace Cluster
variable {T : Type} {d : ℕ}

namespace Draw
variable [Fintype T] [DecidableEq T] [Zero T] [One T]

def finish (f : Choice d) (x : Grid d T) : Grid d T :=
  fun i => if i ∈ sites f then 1 else x i

def restore (f : Choice d) (y : Grid d T) : Grid d T :=
  fun i => if i ∈ sites f then 0 else y i
omit [Fintype T] [DecidableEq T] in
theorem restore_move {f : Choice d} {x y : Grid d T} (h : Move f x y) :
    restore f y = x := by
  funext s
  have e := h s
  simp only [restore,mem_sites]
  split
  next p => rw [ite_eq_left p] at e; exact e.1.symm
  next p => rw [ite_eq_right p] at e; exact e.symm

theorem start_move {f : Choice d} {x : Grid d T} (h : x ∈ cylinder 0 (sites f)) :
    Move f x (finish f x) := by
  intro s
  split
  next p => exact ⟨(mem_filter.mp h).2 _ (mem_sites.mpr p),ite_eq_left (mem_sites.mpr p)⟩
  next p => exact (ite_eq_right (mt mem_sites.mp p)).symm

def danger (T : Type) [Fintype T] [DecidableEq T] [Zero T] [One T] (f g : Choice d) :=
  cylinder (0:T) (sites f ∪ sites g) ∪
    (cylinder (1:T) (sites f ∪ sites g)).image (restore f)
omit [Fintype T] [DecidableEq T] in
theorem begin_zero {f : Choice d} {x y : Grid d T} (h : Move f x y)
    {s : Slot d} (u : s ∈ sites f) : x s = 0 := by
  have v := h s
  rw [ite_eq_left (mem_sites.mp u)] at v
  exact v.1
omit [Fintype T] [DecidableEq T] in
theorem end_one {f : Choice d} {x y : Grid d T} (h : Move f x y)
    {s : Slot d} (u : s ∈ sites f) : y s = 1 := by
  have v := h s
  rw [ite_eq_left (mem_sites.mp u)] at v
  exact v.2

theorem collision_start {f g : Choice d} {x y z : Grid d T}
    (h : Move f x y) (v : Move g x z) : x ∈ danger T f g := by
  apply mem_union_left
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  exact fun s u => (mem_union.mp u).elim (begin_zero h) (begin_zero v)

theorem collision_end {f g : Choice d} {x y z : Grid d T}
    (h : Move f x y) (v : Move g z y) : x ∈ danger T f g := by
  apply mem_union_right
  refine mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,?_⟩,restore_move h⟩
  exact fun s u => (mem_union.mp u).elim (end_one h) (end_one v)

theorem danger_count (T : Type) [Fintype T] [DecidableEq T] [Zero T] [One T]
    (f g : Choice d) :
    (Fintype.card T ^ d)^2 * (danger T f g).card ≤
      moment (Fintype.card T) f g * (2 * Fintype.card (Grid d T)) := by
  refine (Nat.mul_le_mul_left _
    ((card_union_le ..).trans (Nat.add_le_add le_rfl card_image_le))).trans_eq ?_
  rw [mul_add,common_count,common_count]
  ring
end Draw
end Cluster
end
end Sharp

/-! # Collecting the isolated grid moves -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 150000
namespace Cluster
variable {T : Type} {d : ℕ}

namespace Draw
variable [Fintype T] [DecidableEq T] [Zero T] [One T]
variable {I : Type} [Fintype I] [DecidableEq I]

def kept (T : Type) [Zero T] [One T] [Fintype T] [DecidableEq T]
    (F : I → Choice d) (i : I) :=
  cylinder (0:T) (sites (F i)) \
    (univ.erase i).biUnion (fun j => danger T (F i) (F j))

def survivors (T : Type) [Zero T] [One T] [Fintype T] [DecidableEq T]
    (F : I → Choice d) := univ.biUnion (kept T F)
variable {F : I → Choice d} {i j : I} {x y : Grid d T}

theorem kept_move (u : x ∈ kept T F i) : Move (F i) x (finish (F i) x) :=
  start_move (mem_sdiff.mp u).1

theorem same_index (u : x ∈ kept T F i) (h : x ∈ danger T (F i) (F j)) : i=j := by
  by_contra ne
  exact (mem_sdiff.mp u).2 (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩,h⟩)

theorem only_start (u : x ∈ kept T F i) (v : Move (F j) x y) : i=j :=
  same_index u (collision_start (kept_move u) v)

theorem only_end (u : x ∈ kept T F i) (v : Move (F j) y (finish (F i) x)) : i=j :=
  same_index u (collision_end (kept_move u) v)

theorem kept_size (T : Type) [Zero T] [One T] [Fintype T] [DecidableEq T] (F : I → Choice d) :
    (survivors T F).card = ∑ i, (kept T F i).card := by
  apply card_biUnion
  intro i _ j _ ne
  exact disjoint_left.mpr fun _ a b => ne (only_start a (kept_move b))

theorem losses (T : Type) [Zero T] [One T] [Fintype T] [DecidableEq T] (F : I → Choice d) :
    (∑ i, (cylinder (0:T) (sites (F i))).card) ≤
      (survivors T F).card + ∑ i, ∑ j ∈ univ.erase i, (danger T (F i) (F j)).card := by
  rw [kept_size,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let U := (univ.erase i).biUnion (fun j => danger T (F i) (F j))
  have sub : cylinder (0:T) (sites (F i)) ⊆ kept T F i ∪ U := by
    intro x hx
    by_cases e : x ∈ U
    · exact mem_union_right _ e
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,e⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add le_rfl card_biUnion_le))

def owner (x : survivors T F) : I := (mem_biUnion.mp x.2).choose

theorem valid_owner (x : survivors T F) : x.1 ∈ kept T F (owner x) :=
  (mem_biUnion.mp x.2).choose_spec.2

def destination (x : survivors T F) := finish (F (owner x)) x.1

theorem inject : Function.Injective (destination (T:=T) (F:=F)) := by
  intro u v e
  have a : Move (F (owner u)) u.1 (destination u) := kept_move (valid_owner u)
  have b : Move (F (owner v)) v.1 (destination u) := e.symm ▸
    (show Move (F (owner v)) v.1 (destination v) from kept_move (valid_owner v))
  have q := only_end (valid_owner u) b
  rw [← q] at b
  exact Subtype.ext (a.source_unique b)

theorem unique_edge (x y : survivors T F) (f : Choice d) (mem : f ∈ univ.image F)
    (h : Move f x.1 (destination y)) : x = y ∧ f = F (owner x) := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp mem
  have a := only_start (valid_owner x) h
  have b := only_end (valid_owner y) h
  have v := kept_move (valid_owner y)
  change Move (F j) x.1 (finish (F (owner y)) y.1) at h
  rw [← b] at h
  exact ⟨Subtype.ext (h.source_unique v),congrArg F a.symm⟩
omit [DecidableEq T] [DecidableEq I] in
theorem assemble (F : I → Choice d) (U : Finset (Grid d T)) (v : U → Grid d T)
    (o : U → I) (inj : Function.Injective v)
    (good : ∀ x, Move (F (o x)) x.1 (v x))
    (unique : ∀ x y f, f ∈ univ.image F → Move f x.1 (v y) → x = y ∧ f = F (o x))
    (few : Fintype.card I ≤ Fintype.card T ^ d)
    (mass : Fintype.card (Grid d T) ≤ 10000 * U.card) :
    ∃ p : Isolation d T, p.family = univ.image F := by
  have u : (univ.image F).card ≤ Fintype.card T ^ d := card_image_le.trans (by rwa [card_univ])
  let A : U → (univ.image F) := fun x => ⟨F (o x), mem_image_of_mem F (mem_univ (o x))⟩
  exact ⟨⟨univ.image F,U,⟨v,inj⟩,A,good,unique,u,mass⟩,rfl⟩

theorem pack (T : Type) [Zero T] [One T] [Fintype T] [DecidableEq T]
    (F : I → Choice d) (few : Fintype.card I ≤ Fintype.card T ^ d)
    (mass : Fintype.card (Grid d T) ≤ 10000 * (survivors T F).card) :
    ∃ p : Isolation d T, p.family = univ.image F := by
  have ok (x : survivors T F) := kept_move (valid_owner x)
  exact assemble F (survivors T F) destination owner inject ok unique_edge few mass
end Draw
end Cluster
end
end Sharp

/-! # From an expected overlap bound to a list with few conflicts -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
namespace Cluster
variable {T : Type} {d : ℕ}

namespace Draw
variable {A : Type} [Fintype A] [Nonempty A]

def Bounded (a : ℕ) (F : A → Choice d) :=
  (∑ u, ∑ v, moment a (F u) (F v)) ≤ Fintype.card A^2 * 32

def draws (a d : ℕ) := a^d/128+1

theorem choose_draws (T : Type) [Fintype T] [DecidableEq T] [Zero T] [One T]
    {F : A → Choice d} (good : Bounded (Fintype.card T) F) :
    let i := draws (Fintype.card T) d
    ∃ g : Fin i → A, (Fintype.card T ^ d)^2 *
        (∑ x, ∑ y ∈ univ.erase x, (danger T (F (g x)) (F (g y))).card) ≤
      i * ((i-1) * (64*Fintype.card (Grid d T))) := by
  let cost (x y : A) := (danger T (F x) (F y)).card
  let q := Fintype.card T ^ d
  let N := Fintype.card (Grid d T)
  have b : q^2 * (∑ x, ∑ y, cost x y) ≤ Fintype.card A ^ 2 * (64*N) := by
    simp_rw [mul_sum]
    calc
      _ ≤ ∑ x, ∑ y, moment (Fintype.card T) (F x) (F y) * (2*N) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => danger_count T _ _
      _ ≤ (Fintype.card A^2*32) * (2*N) := by
        simp_rw [← sum_mul]
        exact Nat.mul_le_mul_right _ good
      _ = _ := by ring
  simpa only [Fintype.card_fin] using sample (Fin (draws (Fintype.card T) d)) cost b

theorem convert_mass {q m N kept lost starts : ℕ} (pos : 0 < q) (few : 128*(m-1) ≤ q)
    (many : q ≤ 128*m) (b : q^2 * lost ≤ m * ((m-1)*(64*N))) (e : q*starts=m*N)
    (h : starts ≤ kept + lost) : N ≤ 10000*kept := by
  have low : 2*lost ≤ starts := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q^2 by positivity)
    rw [mul_left_comm,pow_two,mul_assoc q q starts,e]
    calc
      _ ≤ 2 * (m*((m-1)*(64*N))) := by rw [← pow_two]; exact Nat.mul_le_mul_left _ b
      _ = 128*(m-1) * (m*N) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ few
  have z : starts ≤ 2*kept := by omega
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ ≤ 128*m*N := Nat.mul_le_mul_right _ many
    _ = q*(128*starts) := by rw [mul_left_comm q, e,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
end Draw
end Cluster
end
end Sharp

/-! # Independent choices within rows -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
namespace Cluster
variable {d K : ℕ}

namespace Draw

theorem moment_mono {a b : ℕ} (h : a ≤ b) (f g : Choice d) :
    moment a f g ≤ moment b f g := Nat.pow_le_pow_left h _

theorem mass_four {I : Type} [DecidableEq I] [Fintype I] (u : I) :
    (∑ v, if u=v then 4 else 1 : ℕ) = Fintype.card I + 3 := by
  have eq (v : I) : (if u=v then 4 else 1 : ℕ) = 1 + if u=v then 3 else 0 := by
    split <;> decide
  simp_rw [eq]
  simp [sum_add_distrib]

theorem relative (K d : ℕ) (hk : 1 ≤ K) :
    ((K:ℝ)+3)^d ≤ (K:ℝ)^d * Real.exp ((d:ℝ) * (3/K)) := by
  rw [Real.exp_nat_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have t := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (3/(K:ℝ)))
    (show (0:ℝ) ≤ K by positivity)
  refine le_trans ?_ t
  rw [mul_add,mul_one,mul_div_cancel₀ _ (by positivity),add_comm]

theorem independent (hd : 1 ≤ d) : (d+3)^d ≤ d^d*27 := by
  have h := relative d d hd
  rw [mul_div_cancel₀ _ (by positivity)] at h
  have t : Real.exp 3 ≤ 27 := by
    have b : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have u := pow_le_pow_left₀ (Real.exp_pos 1).le b 3
    rw [← Real.exp_nat_mul] at u
    norm_num at u
    exact u
  exact_mod_cast h.trans (mul_le_mul_of_nonneg_left t (by positivity))

theorem clustered (p : ℕ) (hk : 1 ≤ K) (big : 3*d ≤ p*K) :
    (K+3)^d ≤ K^d * 2^(2*p) := by
  have h := relative K d hk
  have u : (d:ℝ) * (3/K) ≤ p := by
    rw [← mul_div_assoc,mul_comm]
    exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast big)
  have t : Real.exp p ≤ (2:ℝ)^(2*p) := by
    rw [pow_mul]
    have b : Real.exp 1 ≤ 2^2 := Real.exp_one_lt_d9.le.trans (by norm_num)
    simpa only [← Real.exp_nat_mul,mul_one] using pow_le_pow_left₀ (Real.exp_pos 1).le b p
  exact_mod_cast h.trans (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr u).trans t)
    (by positivity))

theorem full_sum (f : Choice d) : ∑ g, moment 4 f g = (d+3)^d := by
  simp_rw [moment_prod]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin d => Fin d)
      (fun i j => if f i=j then 4 else 1)]
  simp [mass_four]
end Draw
end Cluster
end
end Sharp

/-! # Isolation from bounded overlap, including binary grids -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
namespace Cluster
variable {T : Type} {d : ℕ}

namespace Draw
variable {A : Type} [Fintype A] [Nonempty A]

theorem isolate (T : Type) [Fintype T] [DecidableEq T] [Zero T] [One T]
    {F : A → Choice d} (h : Bounded (Fintype.card T) F) :
    ∃ p : Isolation d T, ∀ f ∈ p.family, f ∈ Set.range F := by
  let q := Fintype.card T^d
  let l := draws (Fintype.card T) d
  obtain ⟨g,b⟩ := choose_draws T h
  let U : Fin l → Choice d := F ∘ g
  have pos : 0 < q := pow_pos Fintype.card_pos _
  have few : 128*(l-1) ≤ q := by change 128*(q/128+1-1) ≤ q; omega
  have many : q ≤ 128*l := by change q ≤ 128*(q/128+1); omega
  have small : Fintype.card (Fin l) ≤ q := by rw [Fintype.card_fin]; omega
  have raw : q * (∑ i, (cylinder (0:T) (sites (U i))).card) =
      l * Fintype.card (Grid d T) := by
    have e (i : Fin l) : q * (cylinder (0:T) (sites (U i))).card =
        Fintype.card (Grid d T) := by
      simpa [q] using cylinder_count (0:T) (sites (U i))
    rw [mul_sum]
    simp only [e,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have den := convert_mass pos few many b raw (losses T U)
  obtain ⟨p,hp⟩ := pack T U small den
  refine ⟨p,?_⟩
  intro f hf
  rw [hp] at hf
  obtain ⟨i,_,rfl⟩ := mem_image.mp hf
  exact ⟨g i,rfl⟩
omit [Nonempty A] in
theorem Bounded.mono {a b : ℕ} {F : A → Choice d}
    (h : Bounded a F) (le : b ≤ a) : Bounded b F :=
  le_trans (sum_le_sum (fun _ _ => sum_le_sum (fun _ _ => moment_mono le _ _))) h

theorem independent_bound (hd : 1 ≤ d) : Bounded 4 (id : Choice d → Choice d) := by
  unfold Bounded
  simp only [id_eq,full_sum,sum_const,card_univ,smul_eq_mul]
  have e : Fintype.card (Choice d) = d^d := by simp [Choice]
  rw [e]
  exact (Nat.mul_le_mul_left _ (independent hd)).trans
    (by rw [pow_two,← mul_assoc]; exact Nat.mul_le_mul_left _ (by decide))
end Draw

theorem binary (h : 1 ≤ d) : Nonempty (Isolation d (ZMod 2)) := by
  let _ : Nonempty (Choice d) := ⟨id⟩
  obtain ⟨p,_⟩ := Draw.isolate (ZMod 2) ((Draw.independent_bound h).mono
    (show Fintype.card (ZMod 2) ≤ 4 by rw [ZMod.card]; decide))
  exact ⟨p⟩
end Cluster
end
end Sharp
