import Submission.Sharp.ClusterRoute
import Submission.Sharp.LiftAddress

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

/-! # The surviving highest rises form one isolated term per source -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster

variable {d : ℕ}

namespace Slots

def ceiling (f : Choice d) (v : Board d) (s : Slot d) :=
  height (v s) + if s ∈ Draw.sites f then 2 else 0

theorem ceiling_sum (f : Choice d) (v : Board d) :
    ∑ s, ceiling f v s = level v + 2*d := by
  simp only [ceiling,sum_add_distrib,level,← sum_filter]
  rw [filter_univ_mem,sum_const,smul_eq_mul,Draw.site_count,mul_comm]

theorem exact_move {f : Choice d} {v u : Board d} (h : Move f v u) :
    level u = level v + 2*d := by
  rw [← ceiling_sum f,level]
  refine sum_congr rfl fun s _ => ?_
  have m := h s
  by_cases e : s ∈ Draw.sites f
  · rw [ite_eq_left (Draw.mem_sites.mp e)] at m
    rw [ceiling,ite_eq_left e,m.1,m.2]
    decide
  · rw [ite_eq_right (mt Draw.mem_sites.mpr e)] at m
    rw [ceiling,ite_eq_right e,m,add_zero]

theorem transition_move {f : Choice d} {v u : Board d} (x : Cube d)
    (h : Move f v u) : transition f x u v = (-1)^d := by
  rw [transition_entry]
  trans ∏ s : Slot d, if s ∈ Draw.sites f then (-1:ℚ) else 1
  · refine prod_congr rfl fun s _ => ?_
    have m := h s
    by_cases e : s ∈ Draw.sites f
    · rw [ite_eq_left (Draw.mem_sites.mp e)] at m
      rw [ite_eq_left e,ite_eq_left e,m.1,m.2,top]
    · rw [ite_eq_right (mt Draw.mem_sites.mpr e)] at m
      rw [ite_eq_right e,ite_eq_right e,m,ite_eq_left rfl]
  · rw [← prod_filter,filter_univ_mem,prod_const,Draw.site_count]

theorem transition_ne {f : Choice d} {v u : Board d} {x : Cube d}
    (nz : transition f x u v ≠ 0) (rise : level v + 2*d ≤ level u) :
    Move f v u := by
  have same (s : Slot d) (e : s ∉ Draw.sites f) : u s = v s := by
    by_contra ne
    apply nz
    rw [transition_entry]
    exact prod_eq_zero (mem_univ s) (by rw [ite_eq_right e,ite_eq_right ne])
  have bound (s : Slot d) : height (u s) ≤ ceiling f v s := by
    by_cases e : s ∈ Draw.sites f
    · rw [ceiling,ite_eq_left e]
      exact (endpoints _ _).1
    · rw [ceiling,ite_eq_right e,same s e,add_zero]
  intro s
  by_cases e : s ∈ Draw.sites f
  · rw [ite_eq_left (Draw.mem_sites.mp e)]
    apply (endpoints _ _).2
    by_contra! lt
    have bad : level u < level v + 2*d := by
      rw [← ceiling_sum f,level]
      exact sum_lt_sum (fun i _ => bound i) ⟨s,mem_univ _, by rwa [ceiling,ite_eq_left e]⟩
    exact bad.not_ge rise
  · rw [ite_eq_right (mt Draw.mem_sites.mpr e)]
    exact (same s e).symm

theorem isolated (P : Isolation d Letter) (f : P.family) (x : Cube d)
    (v u : P.source) (le : level v.1 ≤ level u.1) :
    transition f.1 x (P.target u) v.1 =
      if u=v ∧ f=P.active v then (-1)^d else 0 := by
  split
  next h =>
    rcases h with ⟨rfl,rfl⟩
    exact transition_move x (P.good _)
  next h =>
    by_contra ne
    have m := transition_ne ne (by rw [exact_move (P.good u)]; omega)
    obtain ⟨e,y⟩ := P.unique v u f.1 f.2 m
    exact h ⟨e.symm,Subtype.ext y⟩
end Slots
end Cluster
end
end Sharp

/-! # Routing and the shears leave the required transports -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster
open scoped Kronecker
variable {n d K R : ℕ}
open Lift
variable {G : Type} [Group G] {C p t : ℕ}

namespace Layout
variable {A : Action n d C G} {P : Isolation d Letter} (L : Layout A P K R p t)
variable [DecidableEq G] {k w : ℕ} (a : Fin w → G)
open Slots

theorem reroute_inj : Function.Injective (L.reroute (k:=k) a) := by
  rintro ⟨u,v,x⟩ ⟨s,z,y⟩ h
  simp only [reroute,Prod.mk.injEq] at h
  rcases h with ⟨⟨rfl,rfl⟩,h⟩
  exact congrArg (fun y => (u,v,y)) ((L.route a k u v).injective h)

theorem reroute_eq {v : Board d} (f : P.family) (j : Fin n)
    (h : Spell f.1 (A.x j) v) (z : Registers R p) (x y : Bank k (Fin t) w) :
    L.route a k v (z + L.touch f) x = L.route a k v z y ↔ x = L.carry a k f z j y := by
  rw [← L.route_cancel a f j h,Equiv.Perm.mul_apply]
  exact (L.route a k v (z+L.touch f)).eq_symm_apply.symm

theorem reroute_entry (k : ℕ) (f : P.family) (j : Fin n) :
    ((L.stencil f j) ⊗ₖ (1 : Matrix (Bank k (Fin t) w) (Bank k (Fin t) w) ℚ)).submatrix
      (L.reroute a) (L.reroute a) =
      check f.1 (A.x j) ⊗ₖ perm (L.motion a k f j) := by
  ext ⟨u,s,x⟩ ⟨v,z,y⟩
  simp only [Matrix.submatrix_apply,reroute,stencil,Matrix.kroneckerMap_apply,perm_apply,motion,
    Equiv.coe_fn_mk,Equiv.coe_addRight,Prod.mk.injEq,Matrix.one_apply,check_eq,
    Matrix.diagonal_apply]
  by_cases uv : u=v
  · subst u
    by_cases h : Spell f.1 (A.x j) v
    · by_cases sz : s=z+L.touch f
      · subst s
        simp only [L.reroute_eq a f j h,true_and,ite_true,h,one_mul]
      · simp [sz]
    · simp [h]
  · simp [uv]

def routed (k : ℕ) :=
  (L.bundle ⊗ₖ (1 : Matrix (Bank k (Fin t) w) (Bank k (Fin t) w) ℚ)).submatrix (L.reroute a) (L.reroute a)

theorem routed_eq (k : ℕ) : L.routed a k =
    ∑ f : P.family, ∑ j, check f.1 (A.x j) ⊗ₖ perm (L.motion a k f j) := by
  simp_rw [← L.reroute_entry a]
  ext u v
  simp [routed,bundle,Matrix.sum_apply,sum_mul]
variable [NeZero k]

def core (k : ℕ) [NeZero k] :=
  (layer d true ⊗ₖ (1 : Matrix (Registers R p × Bank k (Fin t) w) (Registers R p × Bank k (Fin t) w) ℚ)) * L.routed a k *
    (layer d false ⊗ₖ (1 : Matrix (Registers R p × Bank k (Fin t) w) (Registers R p × Bank k (Fin t) w) ℚ))

theorem core_eq : L.core a k =
    ∑ f : P.family, ∑ j, transition f.1 (A.x j) ⊗ₖ perm (L.motion a k f j) := by
  rw [core,routed_eq]
  simp only [Finset.mul_sum,Finset.sum_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,transition]
end Layout
end Cluster
end
end Sharp

/-! # Recover all addressed transports on a constant fraction of the board space -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster

variable {n d K R : ℕ}
open Lift
variable {G : Type} [Group G] {C p t : ℕ}

namespace Layout
variable {A : Action n d C G} {P : Isolation d Letter} (L : Layout A P K R p t)
variable [DecidableEq G] {k w : ℕ} (a : Fin w → G)
open Slots

abbrev Seed (P : Isolation d Letter) (R p : ℕ) := P.source × Registers R p

def first (x : Seed P R p × Bank k (Fin t) w) :
    Board d × Registers R p × Bank k (Fin t) w :=
  (x.1.1.1,x.1.2,x.2)

def last (x : Seed P R p × Bank k (Fin t) w) :
    Board d × Registers R p × Bank k (Fin t) w :=
  (P.target x.1.1,x.1.2+L.touch (P.active x.1.1),x.2)

theorem first_inj : Function.Injective (first (P:=P) (R:=R) (p:=p) (k:=k) (t:=t) (w:=w)) := by
  rintro ⟨⟨u,v⟩,x⟩ ⟨⟨s,z⟩,y⟩ h
  simp only [first,Prod.mk.injEq] at h
  exact Prod.ext (Prod.ext (Subtype.ext h.1) h.2.1) h.2.2
variable [NeZero k]

def harvest (k : ℕ) [NeZero k] :=
  ((-1:ℚ)^d) • (L.core a k).submatrix L.last (first (P:=P))
omit [NeZero k] in
theorem motion_block (u : P.source) (s z : Registers R p) (x y : Bank k (Fin t) w)
    (j : Fin n) :
    perm (L.motion a k (P.active u) j) (s+L.touch (P.active u),x) (z,y) =
      if s=z then perm (L.carry a k (P.active u) s j) x y else 0 := by
  by_cases e : s=z <;> simp [perm_apply,motion,e]

theorem harvest_block (i j : Seed P R p) (le : level j.1.1 ≤ level i.1.1) :
    block (L.harvest a k) i j =
      if i=j then ∑ v, perm (L.carry a k (P.active i.1) i.2 v) else 0 := by
  rcases i with ⟨u,s⟩
  rcases j with ⟨v,z⟩
  ext x y
  simp only [block,harvest,Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,core_eq,
    Matrix.sum_apply,last,first,Matrix.kroneckerMap_apply,isolated P _ _ v u le,Prod.mk.injEq]
  by_cases e : u=v
  · subst v
    rw [sum_eq_single_of_mem (P.active u) (mem_univ _)]
    · simp only [L.motion_block a,ite_true,and_true,true_and]
      by_cases g : s=z
      · subst z
        rw [ite_eq_left rfl,Matrix.sum_apply,mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [← mul_assoc,← mul_pow]
        simp
      · simp [g]
    · intro f _ ne
      simp [ne]
  · simp [e]
end Layout
end Cluster
end
end Sharp

/-! # Six Walsh calls for the pair of binary layers -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster

variable {d : ℕ}

namespace Slots

def outer (b : Bool) (x : ZMod 2) : ℚ :=
  if x=0 then 1/8 else if b then 1/10 else -1/10

def inner (b : Bool) (x : ZMod 2) : ℚ :=
  if x=0 then 1 else if b then -10/6 else 10/6

def left (x : ZMod 2) : ℚ := if x=0 then 3 else 1

def right (x : ZMod 2) : ℚ := if x=0 then 1 else 2

theorem sum_bits (M N : Matrix (ZMod 2) (ZMod 2) ℚ) (x y : ZMod 2) :
    (M*N) x y = M x 0 * N 0 y + M x 1 * N 1 y := by
  rw [Matrix.mul_apply]
  exact Fin.sum_univ_two (fun z => M x z * N z y)

theorem tilt_factor (b : Bool) :
    tilt b = Matrix.diagonal (outer b) * Walsh.base *
      Matrix.diagonal left * Walsh.base * Matrix.diagonal right *
      Walsh.base * Matrix.diagonal (inner b) := by
  ext u v
  simp only [sum_bits]
  cases b <;> rcases Walsh.cases_bit u with rfl|rfl <;>
    rcases Walsh.cases_bit v with rfl|rfl <;>
      norm_num [Matrix.diagonal_apply,left,right,inner,outer,tilt,Walsh.base,Walsh.pair]

def rising (d : ℕ) (b : Bool) : Matrix (Slot d → ZMod 2) (Slot d → ZMod 2) ℚ :=
  tensor fun _ => tilt b
end Slots
end Cluster
end
end Sharp

/-! # Cost of decoding the cluster bundle as cube adjacency -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster

variable {n d R : ℕ}
open Lift
variable {G : Type} [Group G] {p t : ℕ}

namespace Layout
variable {P : Isolation d Letter}
variable [DecidableEq G]

variable [Fintype G] {q : ℕ}

def overhead (G : Type) [Fintype G] (n d t R p : ℕ) (P : Isolation d Letter) :=
  let q := t * Lift.width G n d
  Fintype.card (Seed P R p) * period n (2*d) q ^ q * 2^(65*exponent n (2*d) q)
end Layout
end Cluster
end
end Sharp
