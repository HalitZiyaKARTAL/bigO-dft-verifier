import Submission.Sharp.ClusterIsolation
import Submission.Sharp.LiftBank
import Submission.Sharp.DigitPack

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

/-! # Products of commuting permutations indexed by finite sets -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster
variable {I J G X Y : Type} [Group G]

def roll (f : I → G) (S : Finset I) := (S.toList.map f).prod

theorem roll_congr {f g : I → G} {S : Finset I} (h : ∀ i ∈ S, f i=g i) :
    roll f S = roll g S := by
  unfold roll
  exact congrArg List.prod (List.map_congr_left (fun i hi => h i (mem_toList.mp hi)))

theorem pairwise_map (f : I → G) (h : ∀ i j, Commute (f i) (f j)) (l : List I) :
    (l.map f).Pairwise Commute := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.pairwise_cons]
    refine ⟨?_,ih⟩
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact h a j

theorem roll_union [DecidableEq I] (f : I → G) (h : ∀ i j, Commute (f i) (f j))
    {S T : Finset I} (dis : Disjoint S T) : roll f (S ∪ T) = roll f S * roll f T := by
  have p : S.toList.Disjoint T.toList := List.disjoint_iff_ne.mpr
    (fun _ hi _ hj => disjoint_iff_ne.mp dis _ (mem_toList.mp hi) _ (mem_toList.mp hj))
  have perm : (S ∪ T).toList.Perm (S.toList ++ T.toList) := by
    rw [List.perm_ext_iff_of_nodup (nodup_toList _) ((nodup_toList S).append (nodup_toList T) p)]
    simp
  unfold roll
  rw [(perm.map f).prod_eq' (pairwise_map f h _),List.map_append,List.prod_append]

theorem roll_image [DecidableEq I] (f : I → G) (h : ∀ i j, Commute (f i) (f j))
    (u : J → I) (inj : Function.Injective u) (S : Finset J) :
    roll f (S.image u) = roll (fun j => f (u j)) S := by
  have p : (S.image u).toList.Perm (S.toList.map u) := by
    rw [List.perm_ext_iff_of_nodup (nodup_toList _) ((nodup_toList S).map inj)]
    simp
  unfold roll
  rw [(p.map f).prod_eq' (pairwise_map f h _),List.map_map]
  rfl

theorem roll_inv (f : I → G) (h : ∀ i j, Commute (f i) (f j)) (S : Finset I) :
    (roll f S)⁻¹ = roll (fun i => (f i)⁻¹) S := by
  unfold roll
  induction S.toList with
  | nil => simp
  | cons i l ih =>
    have c : Commute (f i) (l.map f).prod := by
      apply Commute.list_prod_right
      intro g hg
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
      exact h i j
    rw [List.map_cons,List.prod_cons,c.eq,mul_inv_rev,ih,List.map_cons,List.prod_cons]

theorem follow (q : X → Y) (f : I → Equiv.Perm X) (g : I → Equiv.Perm Y)
    (h : ∀ i x, q (f i x) = g i (q x)) (S : Finset I) (x : X) :
    q (roll f S x) = roll g S (q x) := by
  unfold roll
  induction S.toList with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,Equiv.Perm.mul_apply,h,ih,
      Equiv.Perm.mul_apply]
end Cluster
end
end Sharp

/-! # Uniform row offsets for clustered transversals

A cluster uses a cyclic interval of K slots in each row. Independent
uniform rotations suffice to make samples in different clusters
independent uniform choices.
-/
namespace Sharp
open Finset
noncomputable section
namespace Cluster
variable {d K R : ℕ}

namespace Draw
variable [NeZero d] (h : K ≤ d)

abbrev Positions (d K : ℕ) := Fin d → Fin K

def locate (f : Choice d) (s : Positions d K) : Choice d :=
  fun i => f i + Fin.castLE h (s i)

def expense (f g : Choice d) :=
  ∑ s : Positions d K, ∑ t : Positions d K, moment 4 (locate h f s) (locate h g t)

def pool (F : Fin R → Choice d) : Pool d K R := fun c i =>
  ⟨fun t => F c i + Fin.castLE h t,
    fun _ _ eq => Fin.castLE_injective h (add_left_cancel eq)⟩

@[simp] theorem size_positions (d K : ℕ) : Fintype.card (Positions d K) = K^d := by
  simp [Positions]
omit [NeZero d] in
theorem self_sum (f : Choice d) (s : Positions d K) :
    (∑ t : Positions d K, moment 4 (locate h f s) (locate h f t)) = (K+3)^d := by
  simp_rw [moment_prod]
  have e (i : Fin d) (t : Positions d K) :
      locate h f s i = locate h f t i ↔ s i = t i :=
    (add_right_inj _).trans (Fin.castLE_injective h).eq_iff
  simp only [e]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin d => Fin K) (fun i j => if s i=j then 4 else 1)]
  simp [mass_four]
omit [NeZero d] in
theorem diagonal_expense (f : Choice d) : expense h f f = K^d * (K+3)^d := by
  simp [expense,self_sum]

theorem rotated (u : Choice d) (t : Positions d K) :
    (∑ g : Choice d, moment 4 u (locate h g t)) = (d+3)^d := by
  let e : Equiv.Perm (Choice d) := Equiv.addRight (fun i => Fin.castLE h (t i))
  exact (Equiv.sum_comp e (moment 4 u)).trans (full_sum u)

theorem cross_sum (f : Choice d) : (∑ g, expense h f g) = (K^d)^2 * (d+3)^d := by
  unfold expense
  rw [sum_comm]
  have one (s : Positions d K) :
      (∑ g : Choice d, ∑ t : Positions d K, moment 4 (locate h f s) (locate h g t)) =
      K^d * (d+3)^d := by
    rw [sum_comm]
    simp [rotated]
  simp only [one,sum_const,card_univ,size_positions,smul_eq_mul]
  ring

theorem rotated_bound (hd : 1 ≤ d) :
    1 * (∑ f, ∑ g, expense h f g) ≤
      Fintype.card (Choice d)^2 * ((K^d)^2*27) := by
  simp only [one_mul,cross_sum,sum_const,card_univ,smul_eq_mul]
  have e : Fintype.card (Choice d) = d^d := by simp [Choice]
  rw [e]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (independent hd))).trans_eq (by ring)
end Draw
end Cluster
end
end Sharp

/-! # A dense isolation using few independent clusters -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster
variable {T : Type} {d K R : ℕ}

namespace Draw
variable [NeZero d] (h : K ≤ d)

def draw (F : Fin R → Choice d) (x : Fin R × Positions d K) := locate h (F x.1) x.2
omit [NeZero d] in
theorem total_expense (F : Fin R → Choice d) :
    (∑ x, ∑ y, moment 4 (draw h F x) (draw h F y)) = ∑ i, ∑ j, expense h (F i) (F j) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [Fintype.sum_prod_type]
  rw [sum_comm]
  rfl
omit [NeZero d] in
theorem split_expense (F : Fin R → Choice d) :
    (∑ i, ∑ j, expense h (F i) (F j)) =
      (∑ i, ∑ j ∈ univ.erase i, expense h (F i) (F j)) + R * (K^d * (K+3)^d) := by
  have e (i : Fin R) : (∑ j, expense h (F i) (F j)) =
      (∑ j ∈ univ.erase i, expense h (F i) (F j)) + K^d*(K+3)^d := by
    rw [← sum_erase_add _ _ (mem_univ i),diagonal_expense]
  simp_rw [e]
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
omit [NeZero d] in
theorem low_expense {F : Fin R → Choice d}
    (cross : (∑ i, ∑ j ∈ univ.erase i, expense h (F i) (F j)) ≤
      R * ((R-1)*((K^d)^2*27))) (diag : (K+3)^d ≤ K^d * R) :
    Bounded 4 (draw h F) := by
  rw [Bounded,total_expense,split_expense,Fintype.card_prod,Fintype.card_fin,size_positions]
  have v := cross.trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.sub_le R 1)))
  refine (Nat.add_le_add v (Nat.mul_le_mul_left R (Nat.mul_le_mul_left (K^d) diag))).trans ?_
  calc
    _ = (R*K^d)^2 * 28 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by decide)

theorem available {p : ℕ} (hk : 1 ≤ K) (size : 3*d ≤ p*K) :
    ∃ F : Fin (2^(2*p)) → Choice d, Bounded 4 (draw h F) := by
  obtain ⟨F,small⟩ := sample (Fin (2^(2*p))) _ (rotated_bound h (hk.trans h))
  rw [one_mul,Fintype.card_fin] at small
  exact ⟨F,low_expense h small (clustered p hk size)⟩
end Draw

theorem clustered (T : Type) [Fintype T] [DecidableEq T] [Zero T] [One T]
    (small : Fintype.card T ≤ 4) {p : ℕ} (hk : 1 ≤ K) (le : K ≤ d) (size : 3*d ≤ p*K) :
    ∃ (u : Pool d K (2^(2*p))) (P : Isolation d T), ∀ f ∈ P.family, Located u f := by
  let _ : NeZero d := ⟨by omega⟩
  let _ : NeZero K := ⟨by omega⟩
  obtain ⟨F,g⟩ := Draw.available le hk size
  obtain ⟨P,valid⟩ := Draw.isolate T (g.mono small)
  refine ⟨Draw.pool le F,P,?_⟩
  intro f hf
  obtain ⟨⟨c,t⟩,rfl⟩ := valid f hf
  exact ⟨c,t,fun _ => rfl⟩
end Cluster
end
end Sharp

/-! # Cluster registers and internal edge labels -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster

variable {n d K R : ℕ}
open Lift
abbrev Letter := ZMod 2 × ZMod 2
abbrev Board (d : ℕ) := Grid d Letter

def star (x : ZMod 2) : Letter := (x,1+x)

theorem letters_card : Fintype.card Letter = 4 := by
  rw [Fintype.card_prod,ZMod.card]

theorem boards_card (d : ℕ) : Fintype.card (Board d) = 4^(d*d) := by
  unfold Board Grid Slot
  rw [Fintype.card_fun,letters_card,Fintype.card_prod,Fintype.card_fin]

theorem Isolation.sources (P : Isolation d Letter) : Nonempty P.source := by
  apply Fintype.card_pos_iff.mp
  rw [Fintype.card_coe]
  have b := P.bound
  have v : 0 < Fintype.card (Grid d Letter) := Fintype.card_pos
  omega
variable {G : Type} [Group G] {C p t : ℕ}

structure Layout (A : Action n d C G) (P : Isolation d Letter) (K R p t : ℕ) where
  pool : Pool d K R
  cluster : P.family → Fin R
  pos : P.family → Fin d → Fin K
  ok : ∀ f i, f.1 i = pool (cluster f) i (pos f i)
  edgeBit : (A.edges × Fin K × Fin K) ↪ Fin p
  regs : Fin t ≃ (P.family × Cube p)

theorem layout {A : Action n d C G} {P : Isolation d Letter} {u : Pool d K R}
    (h : A.edges.card * K^2 ≤ p) (num : t = P.family.card * 2^p)
    (located : ∀ f ∈ P.family, Located u f) : Nonempty (Layout A P K R p t) := by
  choose c v e using fun f : P.family => located f.1 f.2
  have size : Fintype.card (A.edges × Fin K × Fin K) ≤ Fintype.card (Fin p) := by
    rwa [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Fintype.card_fin,
      ← pow_two]
  obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le size
  have eq : Fintype.card (Fin t) = Fintype.card (P.family × Cube p) := by
    rwa [Fintype.card_fin,Fintype.card_prod,Fintype.card_coe,Binary.card]
  exact ⟨⟨u,c,v,e,w,Fintype.equivOfCardEq eq⟩⟩

namespace Layout
variable {A : Action n d C G} {P : Isolation d Letter} (L : Layout A P K R p t)

def coord (f : P.family) (e : A.edges) : Fin p :=
  L.edgeBit (e,L.pos f e.1.1,L.pos f e.1.2)

def mark (f : P.family) (z : Registers R p) : Fin t :=
  L.regs.symm (f,(z (L.cluster f)).1)

def delta (f : P.family) : Pair p :=
  (fun i => if ∃ e : A.edges, L.coord f e = i then 1 else 0,0)

def touch (f : P.family) : Registers R p :=
  fun c => if c=L.cluster f then L.delta f else 0

theorem flips (f : P.family) (e : A.edges) :
    (L.touch f (L.cluster f)).1 (L.coord f e) = 1 := by
  simp only [touch,ite_true,delta]
  exact ite_eq_left ⟨e,rfl⟩

theorem match_slot {f g : P.family} {e u : A.edges} {s : Slot d}
    (same : L.cluster f = L.cluster g) (bits : L.coord f e = L.coord g u)
    (inF : s ∈ Draw.sites f.1) (endpoint : e.1.1=s.1 ∨ e.1.2=s.1) :
    s ∈ Draw.sites g.1 := by
  have b := L.edgeBit.injective bits
  have eu : e=u := congrArg Prod.fst b
  subst u
  have pos : L.pos f s.1 = L.pos g s.1 := by
    rcases endpoint with q|q
    · rw [← q]
      exact congrArg (fun a => a.2.1) b
    · rw [← q]
      exact congrArg (fun a => a.2.2) b
  exact Draw.mem_sites.mpr ((Draw.mem_sites.mp inF).trans
    (by rw [L.ok f,L.ok g,same,pos]))

theorem quiet {f g : P.family} {e : A.edges} {s : Slot d}
    (inF : s ∈ Draw.sites f.1) (outG : s ∉ Draw.sites g.1)
    (endpoint : e.1.1=s.1 ∨ e.1.2=s.1) :
    (L.touch g (L.cluster f)).1 (L.coord f e) = 0 := by
  by_cases h : L.cluster f = L.cluster g
  · have v : ¬∃ u : A.edges, L.coord g u = L.coord f e := by
      rintro ⟨u,hu⟩
      exact outG (L.match_slot h hu.symm inF endpoint)
    simp only [touch,ite_eq_left h,delta,ite_eq_right v]
  · simp [touch,h]
end Layout
end Cluster
end
end Sharp

/-! # Comparison tests on the edge labels -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster

variable {n d K R : ℕ}
open Lift
variable {G : Type} [Group G] {C p t : ℕ}

namespace Layout
variable {A : Action n d C G} {P : Isolation d Letter} (L : Layout A P K R p t)

def Test (r : P.family × Cube p) (s : Slot d) (z : Registers R p) (u : ZMod 2) : Prop :=
  ∀ e : A.edges, e.1.1=s.1 ∨ e.1.2=s.1 →
    (z (L.cluster r.1)).1 (L.coord r.1 e) = r.2 (L.coord r.1 e) + u

theorem exclusive {r : P.family × Cube p} {s v : Slot d} {z : Registers R p}
    (agree : L.Test r s z 0) (disagree : L.Test r v z 1) :
    (s.1,v.1) ∉ A.edges := by
  intro e
  let u : A.edges := ⟨(s.1,v.1),e⟩
  have h := (agree u (Or.inl rfl)).symm.trans (disagree u (Or.inr rfl))
  exact zero_ne_one (add_left_cancel h)

theorem steady {r : P.family × Cube p} {s : Slot d} {g : P.family}
    (inR : s ∈ Draw.sites r.1.1) (outG : s ∉ Draw.sites g.1)
    (z : Registers R p) (u : ZMod 2) :
    L.Test r s (z + L.touch g) u ↔ L.Test r s z u := by
  unfold Test
  apply forall_congr'
  intro e
  apply forall_congr'
  intro inc
  rw [Pi.add_apply,Prod.fst_add,Pi.add_apply,L.quiet inR outG inc,add_zero]

theorem agrees (f : P.family) (s : Slot d) (z : Registers R p) :
    L.Test (L.regs (L.mark f z)) s z 0 := by
  rw [mark,L.regs.apply_symm_apply]
  intro e _
  exact (add_zero _).symm

theorem disagrees (f : P.family) (s : Slot d) (z : Registers R p) :
    L.Test (L.regs (L.mark f z)) s (z+L.touch f) 1 := by
  rw [mark,L.regs.apply_symm_apply]
  intro e _
  simp only [Pi.add_apply,Prod.fst_add,L.flips]

theorem disjoint (f : P.family) (s : Slot d) (z : Registers R p) :
    ¬ L.Test (L.regs (L.mark f z)) s (z+L.touch f) 0 :=
  fun h => L.exclusive h (L.disagrees f s z) (A.loops s.1)
variable [DecidableEq G] {k w : ℕ} (a : Fin w → G)
open scoped Classical

def gate (k : ℕ) (z : Registers R p) (s : Slot d) (r : P.family × Cube p) :
    Equiv.Perm (Tape k w) :=
  if s ∈ Draw.sites r.1.1 then
    if L.Test r s z 0 then shift k a (A.a s.1)
    else if L.Test r s z 1 then shift k a (A.b s.1) else 1
  else 1

theorem gate_initial (k : ℕ) (f : P.family) (i : Fin d) (z : Registers R p) :
    L.gate a k z (i,f.1 i) (L.regs (L.mark f z)) = shift k a (A.a i) := by
  have h : (i,f.1 i) ∈ Draw.sites (L.regs (L.mark f z)).1.1 := by simp [mark]
  rw [gate,ite_eq_left h,ite_eq_left (L.agrees f _ z)]

theorem gate_final (k : ℕ) (f : P.family) (i : Fin d) (z : Registers R p) :
    L.gate a k (z+L.touch f) (i,f.1 i) (L.regs (L.mark f z)) = shift k a (A.b i) := by
  have h : (i,f.1 i) ∈ Draw.sites (L.regs (L.mark f z)).1.1 := by simp [mark]
  rw [gate,ite_eq_left h,ite_eq_right (L.disjoint f _ z),ite_eq_left (L.disagrees f _ z)]

theorem gate_away {f : P.family} {s : Slot d} (out : s ∉ Draw.sites f.1)
    (k : ℕ) (z : Registers R p) (r : P.family × Cube p) :
    L.gate a k (z+L.touch f) s r = L.gate a k z s r := by
  by_cases h : s ∈ Draw.sites r.1.1
  · simp only [gate,ite_eq_left h,L.steady h out]
  · simp only [gate,ite_eq_right h]
end Layout
end Cluster
end
end Sharp

/-! # Commutation and triangularity of guarded slot permutations -/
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

theorem choices (k : ℕ) (z : Registers R p) (s : Slot d) (r : P.family × Cube p) :
    L.gate a k z s r = 1 ∨
    (L.Test r s z 0 ∧ L.gate a k z s r = shift k a (A.a s.1)) ∨
    (L.Test r s z 1 ∧ L.gate a k z s r = shift k a (A.b s.1)) := by
  unfold gate
  split_ifs <;> simp_all

theorem gate_commute (k : ℕ) (z : Registers R p) (s v : Slot d) (r : P.family × Cube p) :
    Commute (L.gate a k z s r) (L.gate a k z v r) := by
  rcases L.choices a k z s r with h|⟨ps,h⟩|⟨ps,h⟩
  · rw [h]; exact Commute.one_left _
  · rw [h]
    rcases L.choices a k z v r with g|⟨_,g⟩|⟨pv,g⟩
    · rw [g]; exact Commute.one_right _
    · rw [g]; exact commute (A.comm_a _ _) _
    · rw [g]; exact commute (A.comm_ab _ _ (L.exclusive ps pv)) _
  · rw [h]
    rcases L.choices a k z v r with g|⟨pv,g⟩|⟨_,g⟩
    · rw [g]; exact Commute.one_right _
    · rw [g]; exact (commute (A.comm_ab _ _ (L.exclusive pv ps)) _).symm
    · rw [g]; exact commute (A.comm_b _ _) _

def wheel (k : ℕ) (z : Registers R p) (s : Slot d) : Equiv.Perm (Bank k (Fin t) w) :=
  parallel fun i => L.gate a k z s (L.regs i)

theorem wheel_commute (k : ℕ) (z : Registers R p) (s v : Slot d) :
    Commute (L.wheel a k z s) (L.wheel a k z v) :=
  comm_parallel fun _ => L.gate_commute _ _ _ _ _ _

theorem wheel_away {f : P.family} {s : Slot d} (out : s ∉ Draw.sites f.1)
    (k : ℕ) (z : Registers R p) : L.wheel a k (z+L.touch f) s = L.wheel a k z s := by
  unfold wheel
  exact congrArg parallel (funext fun i => L.gate_away a out k z (L.regs i))

theorem wheel_tri (k : ℕ) (z : Registers R p) (s : Slot d) :
    Tri (L.wheel a k z s) 1 := by
  apply tri_parallel
  intro i
  rcases L.choices a k z s (L.regs i) with h|⟨_,h⟩|⟨_,h⟩
  · rw [h]; exact tri_one
  · rw [h]; exact shift_tri _ _
  · rw [h]; exact shift_tri _ _

theorem wheel_inv_tri (k : ℕ) (z : Registers R p) (s : Slot d) :
    Tri ((L.wheel a k z s)⁻¹ : Equiv.Perm (Bank k (Fin t) w)) 1 := by
  apply tri_parallel_inverse
  intro i
  rcases L.choices a k z s (L.regs i) with h|⟨_,h⟩|⟨_,h⟩
  · rw [h,inv_one]; exact tri_one
  · rw [h]; exact inverse_tri _ _
  · rw [h]; exact inverse_tri _ _
end Layout
end Cluster
end
end Sharp

/-! # The motion of a full slot move and its addressed component -/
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

def track (k : ℕ) (f : P.family) (z : Registers R p) (x : Cube d) :=
  via (fun i => L.wheel a k z (i,f.1 i)) x

def carry (k : ℕ) (f : P.family) (z : Registers R p) (j : Fin n) :=
  (L.track a k f (z+L.touch f) (A.x j))⁻¹ * L.track a k f z (A.x j)

theorem track_inverse (k : ℕ) (f : P.family) (z : Registers R p) (x : Cube d) :
    (L.track a k f z x)⁻¹ = via (fun i => (L.wheel a k z (i,f.1 i))⁻¹) x :=
  roll_inv (fun i => L.wheel a k z (i,f.1 i)) (fun _ _ => L.wheel_commute _ _ _ _ _)
    (Binary.mask x)

theorem carry_tri (k : ℕ) (f : P.family) (z : Registers R p) (j : Fin n) :
    Tri (L.carry a k f z j) (2*d) := by
  rw [carry,track_inverse,two_mul]
  exact (tri_via _ (fun _ => L.wheel_inv_tri a k _ _) _).mul
    (tri_via _ (fun _ => L.wheel_tri a k _ _) _)

theorem follows_left (f : P.family) (z : Registers R p) (x : Cube d)
    (y : Bank k (Fin t) w) :
    project (L.mark f z) (L.track a k f z x y) =
      via (fun i => shift k a (A.a i)) x (project (L.mark f z) y) := by
  apply follow (project (L.mark f z)) (fun i => L.wheel a k z (i,f.1 i))
    (fun i => shift k a (A.a i)) _ (Binary.mask x) y
  intro i v
  rw [wheel,project_parallel,L.gate_initial]

theorem follows_right (f : P.family) (z : Registers R p) (x : Cube d)
    (y : Bank k (Fin t) w) :
    project (L.mark f z) ((L.track a k f (z+L.touch f) x)⁻¹ y) =
      via (fun i => (shift k a (A.b i))⁻¹) x (project (L.mark f z) y) := by
  rw [track_inverse]
  apply follow (project (L.mark f z)) (fun i => (L.wheel a k (z+L.touch f) (i,f.1 i))⁻¹)
    (fun i => (shift k a (A.b i))⁻¹) _ (Binary.mask x) y
  intro i v
  rw [wheel,project_inverse,L.gate_final]

theorem carried (f : P.family) (z : Registers R p) (j : Fin n)
    (y : Bank k (Fin t) w) :
    project (L.mark f z) (L.carry a k f z j y) =
      program A a k j (project (L.mark f z) y) := by
  rw [carry,Equiv.Perm.mul_apply,follows_right,follows_left,program,Equiv.Perm.mul_apply]
end Layout
end Cluster
end
end Sharp

/-! # Two binary rises on each grid position -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster
open scoped Kronecker
variable {d : ℕ}

namespace Slots

def tilt (positive : Bool) : Matrix (ZMod 2) (ZMod 2) ℚ :=
  Matrix.of fun y x => if x=y then 1 else if x=0 then (if positive then 1 else -1) else 0

def atom (b : Bool) : Matrix Letter Letter ℚ := tilt b ⊗ₖ tilt b

def layer (d : ℕ) (b : Bool) : Matrix (Board d) (Board d) ℚ :=
  tensor fun _ => atom b

theorem tilt_inv : tilt true * tilt false = 1 := by
  ext x y
  rw [Matrix.mul_apply,Matrix.one_apply]
  change (∑ z : Fin 2, tilt true x z * tilt false z y) = _
  rw [Fin.sum_univ_two]
  change tilt true x (0 : ZMod 2) * tilt false 0 y + tilt true x 1 * tilt false 1 y = _
  rcases Walsh.cases_bit x with rfl|rfl <;> rcases Walsh.cases_bit y with rfl|rfl <;>
    norm_num [tilt]

theorem atom_inv : atom true * atom false = 1 := by
  rw [atom,atom,← Matrix.mul_kronecker_mul,tilt_inv,Matrix.one_kronecker_one]

def height (x : Letter) : ℕ := x.1.val + x.2.val

def level (x : Board d) : ℕ := ∑ s, height (x s)

theorem endpoints (x y : Letter) : height y ≤ height x + 2 ∧
    (height x + 2 ≤ height y → x = 0 ∧ y = 1) := by
  revert x y
  decide

theorem star_eq (b : ZMod 2) : star b = star 1 ↔ b=1 :=
  ⟨fun h => congrArg Prod.fst h,fun h => congrArg star h⟩

theorem top (b : ZMod 2) : atom true 1 (star b) * atom false (star b) 0 = -1 := by
  rcases Walsh.cases_bit b with rfl|rfl <;>
    simp [atom,star,tilt,CharTwo.add_self_eq_zero]

def Spell (f : Choice d) (x : Cube d) (w : Board d) : Prop :=
  ∀ s ∈ Draw.sites f, w s = star (x s.1)

instance (f : Choice d) (x : Cube d) (w : Board d) : Decidable (Spell f x w) := by
  unfold Spell
  infer_instance

def require (f : Choice d) (x : Cube d) (s : Slot d) (v : Letter) : ℚ :=
  if s ∈ Draw.sites f → v = star (x s.1) then 1 else 0

def check (f : Choice d) (x : Cube d) : Matrix (Board d) (Board d) ℚ :=
  tensor fun s => Matrix.diagonal (require f x s)

theorem check_eq (f : Choice d) (x : Cube d) : check f x =
    Matrix.diagonal (fun w => if Spell f x w then 1 else 0) := by
  rw [check,tensor_diagonal]
  congr 1
  funext w
  simp only [require,prod_boole,mem_univ,forall_true_left,Spell]

def transition (f : Choice d) (x : Cube d) :=
  layer d true * check f x * layer d false

theorem transition_entry (f : Choice d) (x : Cube d) (u v : Board d) :
    transition f x u v = ∏ s,
      if s ∈ Draw.sites f then
        atom true (u s) (star (x s.1)) * atom false (star (x s.1)) (v s)
      else if u s = v s then 1 else 0 := by
  rw [transition,layer,layer,check,tensor_mul,tensor_mul,tensor_apply]
  refine prod_congr rfl fun s _ => ?_
  by_cases p : s ∈ Draw.sites f
  · rw [ite_eq_left p,Matrix.mul_apply,sum_eq_single_of_mem (star (x s.1)) (mem_univ _)]
    · simp [Matrix.mul_diagonal,require,p]
    · intro y _ ne
      simp [Matrix.mul_diagonal,require,p,ne]
  · have e : Matrix.diagonal (require f x s) = 1 := by
      ext
      simp [Matrix.diagonal_apply,Matrix.one_apply,require,p]
    rw [ite_eq_right p,e,mul_one,atom_inv,Matrix.one_apply]
end Slots
end Cluster
end
end Sharp

/-! # On a prescribed word the untoggled wheel products cancel -/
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

def lit (v : Board d) := univ.filter fun s => v s = star 1

def route (k : ℕ) (v : Board d) (z : Registers R p) :
    Equiv.Perm (Bank k (Fin t) w) :=
  roll (L.wheel a k z) (lit v)

theorem mask_sites {f : Choice d} {x : Cube d} {v : Board d} (h : Spell f x v) :
    lit v ∩ Draw.sites f = (Binary.mask x).image (fun i => (i,f i)) := by
  ext ⟨i,j⟩
  by_cases e : j=f i
  · subst j
    have q := h (i,f i) (by simp)
    simp only [lit,mem_inter,mem_filter,mem_univ,true_and,q,star_eq,Draw.mem_sites,
      and_true,mem_image,Prod.mk.injEq]
    rcases Walsh.cases_bit (x i) with le|le <;> simp [le]
  · simp [e,Ne.symm e]

theorem route_split {v : Board d} {x : Cube d} (f : P.family)
    (h : Spell f.1 x v) (k : ℕ) (z : Registers R p) :
    L.route a k v z =
      roll (L.wheel a k z) (lit v \ Draw.sites f.1) * L.track a k f z x := by
  have le := L.wheel_commute a k z
  have dis : Disjoint (lit v \ Draw.sites f.1) (lit v ∩ Draw.sites f.1) := by
    rw [disjoint_left]
    exact fun _ g q => (mem_sdiff.mp g).2 (mem_inter.mp q).2
  rw [route]
  conv_lhs => rw [← sdiff_union_inter (lit v) (Draw.sites f.1)]
  rw [roll_union _ le dis,mask_sites h,
    roll_image _ le _ (fun i j h => congrArg Prod.fst h)]
  rfl

theorem route_cancel {v : Board d} (f : P.family) (j : Fin n)
    (h : Spell f.1 (A.x j) v) (k : ℕ) (z : Registers R p) :
    (L.route a k v (z+L.touch f))⁻¹ * L.route a k v z = L.carry a k f z j := by
  have e : roll (L.wheel a k (z+L.touch f)) (lit v \ Draw.sites f.1) =
      roll (L.wheel a k z) (lit v \ Draw.sites f.1) :=
    roll_congr fun _ m => L.wheel_away a (mem_sdiff.mp m).2 k z
  rw [route_split _ _ f h,route_split _ _ f h,e,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  rfl

def reroute (v : Board d × Registers R p × Bank k (Fin t) w) :
    (Board d × Registers R p) × Bank k (Fin t) w :=
  ((v.1,v.2.1),L.route a k v.1 v.2.1 v.2.2)

def motion (k : ℕ) (f : P.family) (j : Fin n) :
    Equiv.Perm (Registers R p × Bank k (Fin t) w) where
  toFun v := (v.1+L.touch f,L.carry a k f v.1 j v.2)
  invFun v := (v.1-L.touch f,(L.carry a k f (v.1-L.touch f) j).symm v.2)
  left_inv v := by simp
  right_inv v := by simp

def stencil (f : P.family) (j : Fin n) :=
  check f.1 (A.x j) ⊗ₖ perm (Equiv.addRight (L.touch f))

def bundle := ∑ f : P.family, ∑ j, L.stencil f j
end Layout
end Cluster
end
end Sharp
