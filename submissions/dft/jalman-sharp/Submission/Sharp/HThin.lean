import Submission.Sharp.HClusterBundle
import Submission.Sharp.ClusterResult
import Submission.Sharp.HCoarseGrid

set_option autoImplicit false

set_option synthInstance.maxSize 1024

-- Sharp.HClusterShear
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
namespace Cluster

variable {d : ℕ}
variable {τ : ℕ}

namespace Slots
variable {m t : ℕ}

theorem bits_hprice (h : HExactHyp m t τ) (hd : d^2 ≤ m) :
    HPrice (Walsh.H (Slot d)) (d*t) 1 τ := by
  let e : Fin (d^2) ≃ Slot d :=
    Fintype.equivOfCardEq (by simp [Slot,pow_two])
  rw [← Walsh.relabel e,Walsh.mask_reindex]
  refine HPrice.reindex (HPrice.reindex ((h _ hd).price ?_) _ _) _ _
  rw [Fintype.card_finset,Fintype.card_fin,pow_two,Nat.sqrt_eq,mul_assoc]

theorem rising_hprice (h : HExactHyp m t τ) (hd : d^2 ≤ m) (b : Bool) :
    HPrice (rising d b) (3*d*t) 1 (3*τ+32*d^2) := by
  have w := bits_hprice h hd
  have v (u : ZMod 2 → ℚ) (w : ∀ x, Weak 8 (u x)) : HPrice (tensor fun _ : Slot d => Matrix.diagonal u) 0 1 (d^2*8) := by
    rw [tensor_diagonal]
    apply HPrice.diagonal
    intro x
    have g := Weak.prod (univ : Finset (Slot d)) (v:=fun i => u (x i)) (fun i _ => w _)
    simpa [Slot,pow_two] using g
  have e8 : Weak 4 8 := by unfold Weak Ram.bounded; decide
  have e6 : Weak 4 6 := by unfold Weak Ram.bounded; decide
  have e10 : Weak 4 10 := by unfold Weak Ram.bounded; decide
  have oo (x : ZMod 2) : Weak 8 (outer b x) := by
    unfold outer; split_ifs
    · exact (Weak.one (t:=4)).div e8
    · exact (Weak.one (t:=4)).div e10
    · exact (Weak.one (t:=4)).neg.div e10
  have ii (x : ZMod 2) : Weak 8 (inner b x) := by
    unfold inner; split_ifs
    · exact Weak.one
    · exact e10.neg.div e6
    · exact e10.div e6
  have ll (x : ZMod 2) : Weak 8 (left x) := by
    unfold left; split_ifs <;> unfold Weak Ram.bounded <;> decide
  have rr (x : ZMod 2) : Weak 8 (right x) := by
    unfold right; split_ifs <;> unfold Weak Ram.bounded <;> decide
  have a := ((((((v (outer b) oo).mul w).mul (v left ll)).mul w).mul (v right rr)).mul w).mul (v (inner b) ii)
  simp only [Walsh.H,tensor_mul,← tilt_factor,one_mul] at a
  exact (a.mono (by ring_nf; exact le_rfl) le_rfl).grow (le_of_eq (by ring))

theorem layer_hprice (h : HExactHyp m t τ) (hd : d^2 ≤ m) (b : Bool) :
    HPrice (layer d b) (6*d*t) 1 (6*τ+64*d^2) := by
  let e := Equiv.arrowProdEquivProdArrow (Slot d) (fun _ => ZMod 2) (fun _ => ZMod 2)
  have w := rising_hprice h hd b
  have a := (w.copyRight (Slot d → ZMod 2)).mul (w.copies (Slot d → ZMod 2))
  rw [← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,rising,← tensor_kron] at a
  exact ((a.reindex e.symm e.symm).mono (by ring_nf; exact le_rfl) le_rfl).grow (le_of_eq (by ring))
end Slots
end Cluster
end
end Sharp

-- Sharp.HClusterAddress
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
namespace Cluster

variable {n d K R : ℕ}
variable {τ ρ : ℕ}
open Lift
variable {G : Type} [Group G] {C p t : ℕ}

namespace Layout
variable {A : Action n d C G} {P : Isolation d Letter} (L : Layout A P K R p t)
variable [DecidableEq G] {k w : ℕ} (a : Fin w → G)
variable [NeZero k] {m z u r : ℕ}

def harvestHeight (d τ ρ : ℕ) := (6*τ+64*d^2+ρ)+(6*τ+64*d^2)

theorem route_hprice (h : HPrice L.bundle u r ρ) : HPrice (L.routed a k) u r ρ := by
  have g := (h.copyRight (Bank k (Fin t) w)).budget
  apply (g.submatrix (L.reroute a) (L.reroute a) (L.reroute_inj a)).price
  simp only [Fintype.card_prod,mul_assoc,le_refl]

theorem core_hprice (h : HPrice L.bundle u r ρ) (ex : HExactHyp m z τ) (hd : d^2 ≤ m) :
    HPrice (L.core a k) (12*d*z+u) r (harvestHeight d τ ρ) := by
  have f (b : Bool) := (Slots.layer_hprice ex hd b).copyRight (Registers R p × Bank k (Fin t) w)
  exact (((f true).mul (L.route_hprice a h)).mul (f false)).mono
    (by ring_nf; exact le_rfl) (by simp)

theorem harvest_hprice (h : HPrice L.bundle u r ρ) (ex : HExactHyp m z τ) (hd : d^2 ≤ m) :
    HPrice (L.harvest a k) (10000*(12*d*z+u)) r (harvestHeight d τ ρ) := by
  have g := (L.core_hprice (k:=k) a h ex hd).budget
  refine HPrice.smul (σ:=0) ?_ (by simpa using (Weak.one (t:=0)).neg.pow d)
  apply (g.submatrix L.last (first (P:=P)) first_inj).price
  unfold Seed
  simp only [Fintype.card_prod,Fintype.card_coe]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ P.bound)).trans ?_
  exact le_of_eq (by ring)
variable [Fintype G] {q side batch : ℕ}

theorem hlocal_address (hn : 1 ≤ n) (choice : Fits n (2*d) q k side batch)
    (num : t*Lift.width G n d=q) (h : HPrice L.bundle u r ρ) (ex : HExactHyp m z τ) (hd : d^2 ≤ m) :
    HPrice (adj n) (10000*(12*d*z+u)+5) (r * Fintype.card (Seed P R p) * k^q * 2^batch) (harvestHeight d τ ρ+q*(n*sliceHeight k batch)) := by
  have := P.sources
  obtain ⟨a,c,ok,small⟩ := pick_program A k choice.even
  exact haddress hn A a choice (D:=Fin t) (by rwa [Fintype.card_fin]) ok small
    (fun i : Seed P R p => Slots.level i.1.1) (fun i => L.mark (P.active i.1) i.2)
    (fun i => L.carry a k (P.active i.1) i.2) (fun _ _ => L.carry_tri a k _ _ _)
    (fun _ _ => L.carried a _ _ _) (L.harvest_hprice a h ex hd) (L.harvest_block a)

def toll (G : Type) [Fintype G] (n d t : ℕ) :=
  let q := t * Lift.width G n d
  q * (n * sliceHeight (period n (2*d) q) (65*exponent n (2*d) q))

theorem hdecode (hn : 1 ≤ n) (h : HPrice L.bundle u r ρ) (ex : HExactHyp m z τ) (hd : d^2 ≤ m) :
    HPrice (adj n) (10000*(12*d*z+u)+5) (r * overhead G n d t R p P) (harvestHeight d τ ρ + toll G n d t) := by
  simpa only [overhead,toll,mul_assoc] using
    L.hlocal_address hn (fits n (2*d) (t*Lift.width G n d)) rfl h ex hd
end Layout
end Cluster
end
end Sharp

-- Sharp.HClusterToll
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
namespace Cluster

variable {n d R : ℕ}
variable {τ : ℕ}

namespace Size
open Ordered Layout
attribute [local irreducible] Sharp.tower
variable {p q b t u h m e : ℕ} {G : Type} [Fintype G]

theorem slice {k y : ℕ} (hk : k ≤ tower e y) (hm : m ≤ tower e y) :
    Lift.sliceHeight k m ≤ tower (e+50) y := by
  have a := tower.const 1 y
  have z := (Nat.zero_le _).trans a
  have w := tower.add' (tower.mul' hk (tower.add' hk a)) a
  have l := tower.mul' (tower.pow hk hk) (tower.add' (tower.mul' hk w) a)
  have d := tower.pow' (tower.const 2 y) hm
  have c := tower.mul' (tower.pow' (tower.add' (tower.add hk hk) a) d)
    (tower.add' (tower.add' w (tower.add l l)) a)
  have j := tower.add' (tower.add' c z) a
  exact depth (tower.mul' (tower.pow' (tower.const 7 y) hm)
    (tower.mul' d (tower.add' j a))) (by omega)

theorem toll_bound (hn : n ≤ 2^d) (g : Fintype.card G ≤ tower 20 (d+2))
    (hq : q ≤ 8*d) (eq : p=q*b) (P : Isolation d Letter)
    (num : t=P.family.card * 2^p) :
    Layout.toll G n d t ≤ tower (b+150) (d+2) := by
  have a := tower.const 2 (d+2)
  have nd := hn.trans (tower.pow' a (dim d))
  have axes := tower.mul' (multiplicity hq eq P num) (width_bound hn g)
  have ex := tower.add' (tower.add' (tower.add' nd (tower.mul' a (dim d))) axes) (tower.const 1 _)
  have side := tower.pow' a (tower.mul' (tower.const 64 _) ex)
  have period := tower.mul side side
  have count := tower.mul' (tower.const 65 _) ex
  have price := slice (e:=b+80) (depth period (by omega)) (depth count (by omega))
  exact depth (tower.mul' axes (tower.mul' nd price)) (by omega)

theorem hmult_bound (hn : n ≤ 2^d) (hq : q ≤ 8*d) (eq : p=q*b)
    (P : Isolation d Letter) : hmult P.family.card n p ≤ tower (b+30) (d+2) := by
  have a := P.count
  rw [letters_card] at a
  have j := a.trans (tower.pow' (tower.const 4 _) (dim d))
  have nd := hn.trans (tower.pow' (tower.const 2 _) (dim d))
  have z := (Nat.zero_le 1).trans (tower.const 1 (d+2))
  have f := pairs hq eq
  have w := tower.add' (tower.add' z (tower.add' z (tower.add f f))) (tower.const 1 _)
  exact depth (tower.mul' (tower.mul' j nd) w) (by omega)

theorem hbundle_bound (hn : n ≤ 2^d) (hq : q ≤ 8*d) (e : R=2^q) (eq : p=q*b)
    (P : Isolation d Letter) (τ : ℕ) :
    hbundle R (tower (scope m b) (d+2)) (hmult P.family.card n p) τ ≤
      capBits (scope m b+24) (d+2) τ := by
  have a := tower.const 1 (d+2)
  have p := capBits.bigger a τ
  have j := capBits.add (capBits.seed (d+2) τ) p
  have z := tower.add' (tower.mul' (count hq e) (tower.add' (hmult_bound hn hq eq P) a)) a
  have h := capBits.add (capBits.mul' j z) (capBits.mul
    (le_refl (tower (scope m b) (d+2))) j)
  have u := tower.pow' (tower.const 9 (d+2)) (tower.const 4 _)
  exact capBits.upper (capBits.mul u (capBits.add h p)) (by unfold scope; omega)

theorem address_bound (hn : n ≤ 2^d) (g : Fintype.card G ≤ tower 20 (d+2))
    (hq : q ≤ 8*d) (e : R=2^q) (eq : p=q*b) (P : Isolation d Letter)
    (num : t=P.family.card * 2^p) (τ : ℕ) :
    harvestHeight d τ (hbundle R (tower (scope m b) (d+2)) (hmult P.family.card n p) τ) +
      Layout.toll G n d t ≤ capBits (scope m b+100) (d+2) τ := by
  have a := capBits.mul (tower.const 6 _) (capBits.seed (d+2) τ)
  have u := capBits.bigger (tower.mul' (tower.const 64 _)
    (tower.pow' (dim d) (tower.const 2 _))) τ
  have v := capBits.add a u
  have w := hbundle_bound (m:=m) hn hq e eq P τ
  exact capBits.upper (capBits.add (capBits.add (capBits.add v w) v)
    (capBits.bigger (toll_bound hn g hq eq P num) τ)) (by unfold scope; omega)
end Size
end Cluster
end
end Sharp

-- Sharp.HClusterStep
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
namespace Cluster

variable {n d K : ℕ}
variable {τ : ℕ}
open Sampling Tuning
attribute [local irreducible] Sharp.tower
variable {c m q b l s z a : ℕ}

theorem hstage (sh : HShared c m) (hc : 1≤c) (hk : 1≤K) (le : K≤d)
    (hn : 1≤n) (bound : n+1≤2^l) (large : 10000000≤l) (hd : d=2*l)
    (hq : q=Tuning.bits d K) (hb : b=pairs K) (hz : 1≤z) (hs : 1≤s) (ha : 1≤a)
    (ex : HExactHyp (calls c b*d^2) z τ)
    (sp : HSparseHyp (2^(c*q)) (room m b d) s a τ) :
    HPrice (adj n) (calls c b*d*z+loss c*s) (charge (room m b d) c a) (capBits (Size.scope m b+100) (d+2) τ) := by
  classical
  have qpos : 1≤q := hq ▸ bits_pos _ _
  have bpos : 1≤b := hb ▸ pair_pos hk
  have small : q ≤ 8*d := hq ▸ bits_bound hk le
  have qa := half_lower (d:=d) hk
  have pools : ∃ (u : Pool d K (2^q)) (P : Isolation d Letter), ∀ f ∈ P.family, Located u f := by
    rw [hq]
    exact clustered Letter letters_card.le hk le qa
  obtain ⟨u,P,loc⟩ := pools
  obtain ⟨G,g,fi,card,⟨A⟩⟩ := finiteAction large bound
  rw [← hd] at card A
  let t := P.family.card * 2^(q*b)
  have size : A.edges.card * K^2 ≤ q*b := by
    rw [hq,hb]
    exact edges_fit hk A.small
  obtain ⟨L⟩ := layout (A:=A) (u:=u) (t:=t) size rfl loc
  have high : n ≤ 2^d := (Nat.le_succ n).trans <|
    bound.trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨big,low,tags⟩ := Size.local_bound (m:=m) (b:=b) small rfl rfl
  have layer : d^2 ≤ calls c b*d^2 := Nat.le_mul_of_pos_left _ (calls_pos _ _)
  have narrow : HExactHyp (c*q^2*b) z τ :=
    fun k e => ex k (e.trans (exact_size small))
  have g := L.hbundlePrice sh hc qpos bpos (Nat.one_le_pow _ _ (by decide)) le_rfl rfl hz hs ha
    big low tags narrow sp
  have raw := L.hdecode hn g ex layer
  have est := Size.overhead_bound high (Size.group high card) small rfl (b:=b) rfl P (t:=t) rfl
  refine (raw.mono (cost (hk.trans le) hz small)
    (Nat.mul_le_mul_left _ (Size.depth est (by unfold Size.scope; omega)))).grow ?_
  exact Size.address_bound high (Size.group high card) small rfl rfl P rfl τ
end Cluster
end
end Sharp

-- Sharp.HClusterChild
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
namespace Cluster

variable {n d : ℕ}
variable {τ : ℕ}

namespace Recurrence
open Tuning
attribute [local irreducible] Sharp.tower
variable {c r q z H b m C a D : ℕ}
variable {M : ℕ}

theorem hdirect (n : ℕ) : HPrice (adj n) n 1 n := by
  rw [← Lift.flip_sum]
  have w (i : Fin n) : Sparse (Lift.perm (Lift.flip i)) 1 :=
    Ordered.signed_sparse (Lift.flip i) (fun _ => 1)
  have b : HBound (∑ i : Fin n, Lift.perm (Lift.flip i)) n := by
    have v := HBound.all (I:=Fin n) (D:=fun i => Lift.perm (Lift.flip i))
      (fun _ => Lift.perm_height (τ:=0) _)
    simpa using v
  apply ((Sparse.sum _ 1 w).happlies b).price
  rw [Fintype.card_fin,mul_one]

theorem hsmall (hz : 1≤z) (eq : d=2*Nat.clog 2 (n+1))
    (few : d ≤ width c r + 20000000) :
    HPrice (adj n) (factor c r b*d*z) 1 n := by
  apply (hdirect n).mono _ le_rfl
  by_cases e : n=0
  · exact e ▸ Nat.zero_le _
  · have p : 0 < Nat.clog 2 (n+1) := Nat.clog_pos (by decide) (by omega)
    have le : Nat.clog 2 (n+1) ≤ width c r+20000000 := by omega
    have a := (Nat.le_succ n).trans (Nat.le_pow_clog (by decide : 1 < 2) (n+1))
    have u : n ≤ factor c r b := (a.trans (Nat.pow_le_pow_right (by decide) le)).trans
      (Nat.le_add_left _ _)
    exact (u.trans (Nat.le_mul_of_pos_right _ (by omega))).trans (Nat.le_mul_of_pos_right _ hz)

def HIterate (M F c r C z d τ : ℕ) :=
  ∀ n, d=2*Nat.clog 2 (n+1) → HExactHyp (C*d^2) z τ →
    HPrice (adj n) (C*d*z) (labels M c r d) (fuel F d τ)

theorem hchild {F : ℕ} (sp : HFromAdj r H) (hf : 1 ≤ F) (hc : 1≤c) (hr : 1≤r) (hk : width c r≤d)
    (eq : q=Tuning.bits d (width c r)) (hC : 1≤C) (hM : 1≤M) (hz : 1≤z)
    (ih : ∀ j, j<d → HIterate M F c r C z j τ)
    (ex : HExactHyp (C*d^2) z τ) :
    HSparseHyp (2^(c*q)) (room m b d) (r*(C*next c r q*z))
      (tower H (2^(c*q)+room m b d+2)*(labels M c r (next c r q))^r)
      (tower H (2^(c*q)+room m b d+2)*(fuel F (next c r q) τ+1)) := by
  have hp := Nat.mul_pos (Nat.mul_pos hC (next_pos c r q)) hz
  have bad := child_lt hc hr hk eq
  apply sp _ _ _ _ _ (Nat.one_le_pow _ _ (by decide)) (room_lower ..) hp (labels_pos hM)
  intro n hn
  have e := child_size hn
  have lt := lt_of_le_of_lt e bad
  have v := ih _ lt n rfl (fun k f =>
    ex k (f.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lt.le 2))))
  refine (v.mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C e))
    (Nat.pow_le_pow_right hM (Nat.pow_le_pow_right (branch_pos ..) e))).grow (fuel.mono hf e)
end Recurrence
end Cluster
end
end Sharp

-- Sharp.HClusterMain
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
namespace Cluster

variable {n d : ℕ}
variable {τ : ℕ}

namespace Recurrence
open Tuning
attribute [local irreducible] Sharp.tower
variable {c r q z H b m C a E : ℕ}
variable {M : ℕ}

theorem hloop {F : ℕ} (sh : HShared c m) (sp : HFromAdj r H)
    (hc : 1≤c) (hr : 1≤r) (hb : b=pairs (width c r))
    (hC : C=factor c r b) (hM : M=tower (reserve m b c H) (E+2))
    (hF : F=tower (reserve m b c H+100) (E+2))
    (hz : 1≤z) (e : d≤E) : HIterate M F c r C z d τ := by
  have fpos : 1≤F := by rw [hF]; exact (show 1≤E+2 by omega).trans (tower.input ..)
  have mpos : 1≤M := by rw [hM]; exact (show 1≤E+2 by omega).trans (tower.input ..)
  have cpos : 1≤C := hC ▸ factor_pos _ _ _
  have cap : 2*calls c b ≤ C := hC ▸ calls_bound _ _ _
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro n eq ex
    by_cases few : d ≤ width c r + 20000000
    · have p := hsmall (b:=b) hz eq few
      rw [← hC] at p
      apply (p.mono le_rfl (labels_pos mpos)).grow
      apply le_trans _ (fuel.contains fpos)
      rw [hF]
      have v : n ≤ 2^d := (Nat.le_succ _).trans
        ((Nat.le_pow_clog (by decide) (n+1)).trans (Nat.pow_le_pow_right (by decide) (by omega)))
      exact v.trans ((tower.pow' (tower.const 2 _) (Size.dim d)).trans
        (tower.both (by omega) (Nat.add_le_add_right e _)))
    have hk : width c r ≤ d := by omega
    have large : 10000000 ≤ Nat.clog 2 (n+1) := by omega
    have hn : 1≤n := by
      by_contra! neg
      rw [show n=0 by omega] at large
      simp at large
    have inner : ∀ j, j<d → HIterate M F c r C z j τ :=
      fun j hj => ih j hj (hj.le.trans e)
    let q := Tuning.bits d (width c r)
    have g := hchild (q:=q) (m:=m) (b:=b) sp fpos hc hr hk rfl cpos mpos hz inner ex
    have hs := Nat.mul_pos hr (Nat.mul_pos (Nat.mul_pos cpos (next_pos c r q)) hz)
    have a := labels_pos (c:=c) (r:=r) (d:=next c r q) mpos
    have ha := Nat.mul_pos ((show 1≤2^(c*q)+room m b d+2 from Nat.succ_pos _).trans (tower.input H _))
      (pow_pos a r)
    have h : HExactHyp (calls c b*d^2) z τ :=
      fun k le => ex k (le.trans (Nat.mul_le_mul_right _ (show calls c b ≤ C by omega)))
    have zup : τ ≤ tower H (2^(c*q)+room m b d+2)*(fuel F (next c r q) τ+1) :=
      (fuel.seed fpos).trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _
        ((Nat.succ_pos _).trans (tower.input _ _))))
    have price := hstage sh hc (width_pos c r) hk hn (Nat.le_pow_clog (by decide) _) large eq
      rfl hb hz hs ha (h.grow zup) g
    have lo : room m b d ≤ M := by rw [hM]; exact room_upper e
    have hi : tower H (2^(c*q)+room m b d+2) ≤ M := by
      rw [hM]
      exact sparse_upper (bits_bound (width_pos ..) hk) e
    refine (price.mono (total hk rfl cap) (charge_bound mpos lo hi (child_lt hc hr hk rfl))).grow ?_
    apply fuel.next fpos (child_lt hc hr hk rfl)
    · rw [hF]
      exact tower.both (by unfold reserve;omega) (Nat.add_le_add_right e _)
    · rw [hF]
      rw [hM] at hi
      exact hi.trans (tower.depth _ (by omega))
end Recurrence
open Recurrence Tuning

theorem hadjPrice {c h c' h' : ℕ}
    (hs : HShared c h) (hs' : HFromAdj c' h') (hc : 1 ≤ c) (hc' : 1 ≤ c') :
    ∃ C H : ℕ, 1 ≤ C ∧ ∀ n t d τ : ℕ, 1 ≤ t → d = 2 * Nat.clog 2 (n+1) →
      HExactHyp (C*d^2) t τ → HReady (Cube n) (adj n) H d (C*d*t) (capBits H (d+2) τ) := by
  let b := pairs (Recurrence.width c c')
  let N := reserve h b c h'
  refine ⟨factor c c' b,N+branching c c'+125,factor_pos ..,?_⟩
  intro n t d τ ht e ex
  have g := hloop (E:=d) (d:=d) (b:=b) hs hs' hc hc' rfl rfl rfl rfl ht le_rfl n e ex
  refine ((g.mono le_rfl ((cap N c c' d).trans (tower.depth _ (by omega)))).grow ?_).ready
  exact capBits.upper (fuel.upper (le_refl (tower (N+100) (d+2)))) (by omega)
end Cluster
end
end Sharp

-- Sharp.HThin
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {X : Type} {n m l : ℕ}

variable {τ : ℕ}
open Cluster
attribute [local irreducible] tower

def HAdjacent : Prop :=
  ∃ C H : ℕ, 1 ≤ C ∧ ∀ n t d τ : ℕ, 1 ≤ t → d = 2 * Nat.clog 2 (n+1) →
    HExactHyp (C*d^2) t τ → HReady (Cube n) (adj n) H d (C*d*t) (capBits H (d+2) τ)

theorem hadjacency : HAdjacent := by
  obtain ⟨_,_,hc,g⟩ := Cluster.Mix.hsupplied
  exact Cluster.hadjPrice g hfromAdj hc (by decide)

def HThin : Prop :=
  ∃ C e : ℕ, 1 ≤ C ∧ ∀ m t d τ a : ℕ, 1 ≤ d → C*d^2 ≤ m → 1 ≤ t → HExactHyp m t τ →
    ∀ (X : Type) [Fintype X] [DecidableEq X] (A : Matrix X X ℚ),
    Fintype.card X ≤ 2^(3*m) → Sparse A (2^d) → HBound A (tower a (m+2)) →
    HReady X A e m (C*d*t) (capBits (e+a) (m+2) τ)

namespace Stars
variable {t d H a : ℕ}

theorem arrowHeight.cap (hd : d ≤ m) (hl : t ≤ 14*d) :
    arrowHeight (2^d) (capBits H (t+2) τ) (tower a (m+2)) ≤
      capBits (H+70+a) (m+2) τ := by
  have j := tower.const 2 (m+2)
  have l := tower.const 1 (m+2)
  have x : d ≤ tower 0 (m+2) := by rw [tower_zero]; omega
  have k := tower.add' (tower.mul' j (tower.pow' j x)) l
  have i := tower.add' (hl.trans (tower.mul' (tower.const 14 _) x)) j
  have b := capBits.input i H τ
  have u := capBits.mul (tower.const 36 _) b
  have v := capBits.bigger (tower.mul' (tower.const 48 _) k) τ
  have r := capBits.bigger (tower.const 6 (m+2)) τ
  have z := tower.mul' (tower.const 4 _) (tower.mul' k (tower.add' (le_refl (tower a (m+2))) l))
  exact capBits.upper (capBits.add (capBits.add (capBits.add u v) r)
    (capBits.bigger z τ)) (by omega)
end Stars

theorem hthin (h : HAdjacent) : HThin := by
  obtain ⟨C,H,hC,h⟩ := h
  refine ⟨20000*C,H+70,by omega,?_⟩
  intro m t d τ a hd fit ht sub X _ _ A sz hs hb
  have dm : d ≤ m := le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    ((Nat.le_mul_of_pos_left _ (by omega : 0 < 20000*C)).trans fit)
  rcases isEmpty_or_nonempty X with emp|ne
  · refine ((((HCircuit.dense hb).price (n:=0) (by simp)).mono (Nat.zero_le _)
      (show 1 ≤ tower (H+70) (m+2) by have := tower.const (H+70) (m+2); omega)).grow ?_).ready
    exact capBits.upper (capBits.bigger le_rfl τ) (by omega)
  let n := (2*2^d+1)*(2*2^d+1)
  let l := 2*Nat.clog 2 (n+1)
  obtain ⟨pos,small⟩ := Thin.bits n hd rfl
  have b : C*l^2 ≤ m :=
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_left small 2)).trans
      ((by nlinarith [Nat.zero_le (C*d^2)] : C*(14*d)^2 ≤ 20000*C*d^2).trans fit)
  have p := h n t l τ ht rfl (fun k hk => sub k (hk.trans b))
  have low : 1 ≤ C*l*t := Nat.mul_pos (Nat.mul_pos hC pos) ht
  have w := Stars.hreduce_price hb hs sz p.price low
  refine ((w.mono ?_ ((Thin.aux dm small).trans
      (tower.depth _ (by omega)))).grow (Stars.arrowHeight.cap dm small)).ready
  exact (Nat.mul_le_mul_left 1120 (Nat.mul_le_mul_right t (Nat.mul_le_mul_left C small))).trans
    (by nlinarith [Nat.zero_le (C*d*t)])
end
end Sharp
