import Submission.Sharp.HCap
import Submission.Sharp.ClusterBundle

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 1024

-- Sharp.HSharedBound
namespace Sharp
open Finset
noncomputable section

variable {X Y I J : Type} {n : ℕ}

variable {τ : ℕ}

namespace Shared
open Marker Digit Cell Majority Walsh Binary
variable {C : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] {q h b : ℕ}

variable {S : Spectrum X} {Z₀ : X → Sq C}
variable {T : Type} [Fintype T] [DecidableEq T]
variable {c : ℕ}
open Roster
theorem henough_access (e : Enough Y c) (size : Fintype.card Y = 2^32)
    [Nonempty C] [Nonempty X] [Nonempty Y] (a : Request J S C b Z₀)
    (pq : 1 ≤ q) (few : Fintype.card J ≤ 2^q)
    (f : Family I (2*q)) (card : Fintype.card I = 4*q^2)
    (aux : Fintype.card (Aux I Y q b) ≤ reserve c q b) (light : a.Light) :
    HAccess (Sample f Y b) a c q := by
  classical
  have room : q ≤ Fintype.card I := by rw [card]; nlinarith
  obtain ⟨p⟩ := pack f pq room few size
  have d := full_fits (C:=C) (X:=X) aux
  have eq : width q b = Fintype.card I*b := by rw [width,card]
  constructor
  · intro T ft dt g n τ pn sparse cell priv
    rw [eq] at cell
    have h := hbatch_rate a f p pq few size card light pn
      (fun M u w => (sparse _ M d (u.mono (e.terms q)) _ w).grow (quota.left ..)) cell priv
    exact ((hrate_out a f h).mono (e.budget n)).grow (e.allow ..)
  · intro T ft dt g n τ ns cell priv
    rw [eq] at cell
    have pn : 1 ≤ n := le_trans (Nat.two_pow_pos _) ns
    have h := hbatch_paid a f p pq few size card light pn ((e.terms q).trans ns) cell priv
    exact ((hpaid_out a f h).mono (e.budget n)).grow (e.allow ..)
  · intro n r τ pn pr sparse cell priv
    rw [eq] at cell
    have h := hbatch_price a f p pq few size card light pn pr
      (fun M u w => (sparse _ M d (u.mono (e.terms q)) _ w).grow (quota.left ..)) cell priv
    exact ((hprice_out a f h).mono (e.budget n) (e.volume pr f aux)).grow (e.allow ..)

theorem henough_bound [Nonempty Y] (e : Enough Y c) (size : Fintype.card Y = 2^32) :
    HSharing c := by
  classical
  intro q b pq pb
  obtain ⟨f⟩ := obtain_family (show 1 ≤ 2*q by omega)
  have u := fits size e.tag e.cells pq pb
  refine ⟨Sample f Y b,inferInstance,inferInstance,sample_pos (Y:=Y) (b:=b) f,
    (sample_le (Y:=Y) (b:=b) f).trans u,?_⟩
  intro C X J fc dc nc fx dx nx fj S Z₀ a few
  exact henough_access e size a pq few f (grid_card q) u

theorem hbound_given (Y : Type) [Fintype Y] [DecidableEq Y] [Nonempty Y] (size : Fintype.card Y = 2^32) :
    ∃ c : ℕ, 1 ≤ c ∧ HSharing c := by
  let c := Fintype.card (Option (Kind Y)) + 142 + (Fintype.card Y + 34) + 10000*parts Y
  have one : 1 ≤ c := by unfold c; omega
  have ok : Enough Y c := by constructor <;> unfold c <;> omega
  exact ⟨c,one,henough_bound ok size⟩

theorem hbound : ∃ c : ℕ, 1 ≤ c ∧ HSharing c :=
  hbound_given (Fin (2^32)) (Fintype.card_fin _)
end Shared
end
end Sharp

-- Sharp.HClusterRequestRate
namespace Sharp
open Finset
noncomputable section

variable {I : Type} {n m : ℕ}

variable {τ σ : ℕ}

def HExactHyp (m t τ : ℕ) := ∀ j, j ≤ m → HCircuit (walsh j) (2^j * j.sqrt * t) τ

theorem HExactHyp.restrict {t : ℕ} (h : HExactHyp n t τ) (le : m ≤ n) :
    HExactHyp m t τ := fun j e => h j (e.trans le)

theorem HExactHyp.grow {t : ℕ} (h : HExactHyp n t τ) (le : τ ≤ σ) :
    HExactHyp n t σ := fun _ e => (h _ e).grow le

namespace Cluster
variable {R d : ℕ}

namespace Cross
open Walsh Lift
variable {τ : ℕ}
variable {p : ℕ}
variable {I : Type} [Fintype I] [DecidableEq I] {f : Flag I}
variable {C : Type} [Fintype C] [DecidableEq C] {q b s a : ℕ}

theorem hwalsh_rate (ex : HExactHyp n a τ) (le : p≤n) :
    HRate f (walsh p) (p.sqrt*a) τ := by
  apply (ex p le).rate
  rw [Fintype.card_finset,Fintype.card_fin,mul_assoc]

theorem hB_rate (g : HRate f (walsh p) s τ) : HRate f (B p) (s+s) (τ+τ) := by
  have w := Walsh.hrate (I:=Fin p) g (Fintype.card_fin _)
  have v := (w.copyRight (Cube p)).mul (w.copies (Cube p))
  rw [← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul] at v
  exact v.reindex (Equiv.refl _) (Equiv.prodComm _ _)

theorem hchirp_rate (g : HRate f (walsh p) s τ) : HRate f (chirp p) (s+s) (τ+τ) := by
  have d : D p * D p = 1 := by
    rw [D,Matrix.diagonal_mul_diagonal]
    simp only [phase,same]
    rfl
  have v := HRate.diagonal (τ:=0) (v:=phase (p:=p)) f (fun _ => HBound.walshH _ _ _)
  have h : HRate f (D p * B p * D p) (s+s) (τ+τ) :=
    by simpa [D] using ((v.mul (hB_rate g)).mul v)
  rwa [← by_chirp,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (D p) (D p),
    d,Matrix.one_mul,Matrix.mul_one] at h

theorem hon_register_rate {M : Matrix (Pair p) (Pair p) ℚ}
    (g : HRate f M s τ) (i : Fin R) : HRate f (onRegister i M) s τ := by
  let e := Equiv.funSplitAt i (Pair p)
  refine ((g.copyRight ({j // j≠i} → Pair p)).reindex e.symm e.symm).of_eq ?_
  ext x y
  have h : (fun j : {j // j≠i} => x j.1) = (fun j => y j.1) ↔ ∀ j, j≠i → x j=y j :=
    ⟨fun t j ne => congrFun t ⟨j,ne⟩,fun t => funext fun j => t _ j.2⟩
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,e,
    Equiv.funSplitAt_apply,Matrix.kroneckerMap_apply,Matrix.one_apply,h,onRegister,Matrix.of_apply]
  split <;> simp

theorem hrequest_rate (P : Fin R → Equiv.Perm C) (w : Fin R → C → ℚ)
    (g : HRate f (walsh (q*b)) s τ) (i : Fin R) :
    HRate f ((request q b P w).K q i) (s+s) (τ+τ+q*b) := by
  rw [request_chirp]
  exact (hon_register_rate (hchirp_rate g) i).smul (Weak.two_pow _).inv

theorem phase_height (x : Pair p) : Weak 0 (phase x) := HBound.walshH _ _ _

theorem B_height (p : ℕ) : HBound (B p) 0 := fun _ _ =>
  (HBound.walshH _ _ _).mul (HBound.walshH _ _ _)

theorem volume_height (p : ℕ) : Weak (p+p) (volume p) := (Weak.two_pow p).mul (Weak.two_pow p)

theorem req_light (P : Fin R → Equiv.Perm C) (w : Fin R → C → ℚ)
    (e : ∀ i x, w i x = 1 ∨ w i x = -1) : (request q b P w).Light := by
  constructor
  · exact fun i => HBound.signed _ (fun x => Weak.sign (e i x))
  · exact (HBound.tensor0 (fun _ => B_height _)).grow (Nat.zero_le _)
  · apply (HBound.tensor (fun _ : Fin R => (B_height (q*b)).smul (volume_height _).inv)).grow
    rw [Fintype.card_fin,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Binary.card,
      ←pow_add,←pow_mul,add_zero,mul_comm]
    exact Nat.lt_two_pow_self.le
end Cross
end Cluster
end
end Sharp

-- Sharp.HClusterCharge
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X I : Type}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {τ σ : ℕ}

namespace Cluster
open scoped Kronecker
variable {R : ℕ}

namespace Ordered
variable {I : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] {h a b p q : ℕ}
    {U V : Fin R → Matrix X X ℚ}

def HCharges (U : Fin R → Matrix X X ℚ) (h p a τ : ℕ) :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I],
    Fintype.card I ≤ (2^R)^h →
    ∀ (P : Fin R → Equiv.Perm I) (w : Fin R → I → ℚ),
      (∀ i x, w i x = 1 ∨ w i x = -1) →
      HPrice (∑ i, signed (P i) (w i) ⊗ₖ U i) p a τ

omit [DecidableEq X] in
theorem HCharges.joint (g : HCharges U (h+1) p a τ) [Nonempty I]
    (bound : Fintype.card I ≤ (2^R)^h)
    (P : Fin R → Equiv.Perm I) (w : Fin R → I → ℚ)
    (signs : ∀ i x, w i x = 1 ∨ w i x = -1) :
    HPrice (plain (fun i => signed (P i) (w i) ⊗ₖ U i)) p a τ ∧
    HPrice (tagged (fun i => signed (P i) (w i) ⊗ₖ U i)) p a τ := by
  constructor
  · have v := g I (bound.trans (Nat.pow_le_pow_right (by positivity) (Nat.le_succ h))) P w signs
    exact v.copies _
  · have size : Fintype.card (Cube R × I) ≤ (2^R)^(h+1) := by
      rw [Fintype.card_prod,Binary.card,pow_succ']
      exact Nat.mul_le_mul_left _ bound
    have sg (i : Fin R) (x : Cube R × I) :
        gammaSign i x.1 * w i x.2 = 1 ∨ gammaSign i x.1 * w i x.2 = -1 := by
      rcases gammaSign_unit i x.1 with e|e <;> rcases signs i x.2 with f|f <;>
        norm_num [e,f]
    have v := g _ size (fun i => (gammaPerm i).prodCongr (P i))
      (fun i x => gammaSign i x.1 * w i x.2) sg
    rw [tagged,← assoc]
    simp_rw [gamma,signed_kron]
    exact v.reindex _ _
omit [DecidableEq X] in
theorem hsplit (g₁ : HPrice (plain U) p a τ) (g₂ : HPrice (tagged U) p a τ)
    (f₁ : HPrice (plain V) q b σ) (f₂ : HPrice (tagged V) q b σ)
    (cross : ∀ i j, i≠j → Commute (U i) (V j)) :
    HPrice (∑ i, U i * V i) (4*(p+q)+3) ((a*b)^4 * 2^R) (4*(τ+σ)+1) := by
  have v := ((((g₁.mul f₁).sub (f₁.mul g₁)).add (g₂.mul f₂)).add (f₂.mul g₂)).smul (show Weak 1 (1/2) by rw [one_div]; exact Weak.two.inv)
  rw [← ordered _ _ cross] at v
  exact ((v.fold Fintype.card_pos).mono (by omega) (by rw [Binary.card]; exact le_of_eq (by ring))).grow (by omega)
omit [DecidableEq X] in
theorem HCharges.step (g : HCharges U (h+1) p a τ) (f : HCharges V (h+1) q b σ)
    (cross : ∀ i j, i≠j → Commute (U i) (V j)) :
    HCharges (fun i => U i * V i) h (4*(p+q)+3) ((a*b)^4 * 2^R) (4*(τ+σ)+1) := by
  intro I fi di ni size P w signs
  obtain ⟨g₁,g₂⟩ := g.joint size P w signs
  obtain ⟨f₁,f₂⟩ := f.joint size (fun _ => Equiv.refl I) (fun _ _ => 1) (fun _ _ => Or.inl rfl)
  simp_rw [signed_one] at f₁ f₂
  have commute (i j : Fin R) (ne : i≠j) :
      Commute (signed (P i) (w i) ⊗ₖ U i) ((1 : Matrix I I ℚ) ⊗ₖ V j) := by
    show _ * _ = _ * _
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,
      (cross i j ne).eq]
  have v := Ordered.hsplit g₁ g₂ f₁ f₂ commute
  simp only [← Matrix.mul_kronecker_mul,Matrix.mul_one] at v
  exact v
omit [DecidableEq X] in
theorem HCharges.finish (g : HCharges U h p a τ) : HPrice (∑ i, U i) p a τ := by
  have v := g Unit (by rw [Fintype.card_unit]; exact Nat.one_le_pow _ _ (by positivity))
    (fun _ => Equiv.refl Unit) (fun _ _ => 1) (fun _ _ => Or.inl rfl)
  simp_rw [signed_one] at v
  have e : (∑ i, (1 : Matrix Unit Unit ℚ) ⊗ₖ U i) =
      (1 : Matrix Unit Unit ℚ) ⊗ₖ ∑ i, U i := by
    ext x y
    simp [Matrix.sum_apply,mul_sum]
  rw [e] at v
  exact (v.fold Fintype.card_pos).mono le_rfl (by simp)
omit [DecidableEq X] in
theorem HCharges.mono {h' : ℕ} (g : HCharges U h p a τ) (depth : h'≤h)
    (cost : p≤q) (size : a≤b) : HCharges U h' q b τ := by
  intro I fi di ni e P w signs
  exact (g I (e.trans (Nat.pow_le_pow_right (by positivity) depth)) P w signs).mono cost size
omit [DecidableEq X] in
theorem HCharges.grow (g : HCharges U h p a τ) (le : τ ≤ σ) : HCharges U h p a σ := by
  intro I fi di ni e P w signs
  exact (g I e P w signs).grow le
end Ordered
end Cluster
end
end Sharp

-- Sharp.HClusterFive
namespace Sharp
open Finset
noncomputable section

variable {X : Type} {l : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {τ : ℕ}

namespace Cluster
variable {R : ℕ}

namespace Ordered
variable [Fintype X] [DecidableEq X] {a p : ℕ} {U V : Fin R → Matrix X X ℚ}

open Layout Private
omit [DecidableEq X] in
theorem HCharges.until {r : ℕ} (hr : r<4) (hp : 1≤p) (ha : 2^R≤a)
    (g : HCharges U (4-r) (11^r*p) (a^(9^r)) (9^r*(τ+1))) (f : HCharges V 4 p a τ)
    (cross : ∀ i j, i≠j → Commute (U i) (V j)) :
    HCharges (fun i => U i * V i) (4-(r+1)) (11^(r+1)*p) (a^(9^(r+1))) (9^(r+1)*(τ+1)) := by
  have pa : 0<a := lt_of_lt_of_le (by positivity) ha
  have lp : p ≤ 11^r*p := Nat.le_mul_of_pos_left _ (by positivity)
  have la : a ≤ a^(9^r) := Nat.le_self_pow (by positivity) _
  rw [show 4-r = 4-(r+1)+1 by omega] at g
  have z := g.step (f.mono (by omega) lp la) cross
  refine (z.mono le_rfl ?_ ?_).grow ?_
  · rw [pow_succ',mul_assoc]
    omega
  · apply (Nat.mul_le_mul_left _ (ha.trans la)).trans
    rw [pow_succ (9:ℕ),pow_mul,← pow_two,← pow_mul]
    exact le_of_eq (pow_succ _ 8).symm
  · have lt : τ+1 ≤ 9^r*(τ+1) := Nat.le_mul_of_pos_left _ (by positivity)
    rw [pow_succ',mul_assoc]
    omega
variable {W : Type} [Fintype W] [DecidableEq W] {l : ℕ}

theorem hfive (hp : 1≤p) (ha : 2^R≤a)
    (M N S : Fin R → Slice W l)
    (g : HCharges (fun i => place i (M i)) 4 p a τ)
    (f : HCharges (fun i => place i (N i)) 4 p a τ)
    (e : HCharges (fun i => place i (S i)) 4 p a τ) :
    HPrice (∑ i, place i (M i) * place i (N i) * place i (S i) *
      place i (N i) * place i (M i)) (11^4*p) (a^(9^4)) (9^4*(τ+1)) := by
  have start : HCharges (fun i => place i (M i)) (4-0) (11^0*p) (a^(9^0)) (9^0*(τ+1)) := by simpa only [Nat.sub_zero,pow_zero,one_mul,pow_one] using g.grow (Nat.le_succ _)
  have g₁ := start.until (r:=0) (by decide) hp ha f (fun _ _ ne => place_comm ne _ _)
  have g₂ := g₁.until (r:=1) (by decide) hp ha e (fun i j ne => by
    rw [place_mul]
    exact place_comm ne _ _)
  have g₃ := g₂.until (r:=2) (by decide) hp ha f (fun i j ne => by
    rw [place_mul,place_mul]
    exact place_comm ne _ _)
  have g₄ := g₃.until (r:=3) (by decide) hp ha g (fun i j ne => by
    rw [place_mul,place_mul,place_mul]
    exact place_comm ne _ _)
  exact g₄.finish
end Ordered
end Cluster
end
end Sharp

-- Sharp.HClusterMix
namespace Sharp
open Finset
noncomputable section

variable {X : Type} {n : ℕ}

variable {τ σ : ℕ}

namespace Cluster
variable {K R a r t u s c q b : ℕ}
attribute [local irreducible] Sharp.tower

theorem HSparseHyp.grow (h : HSparseHyp t u s a τ) (le : τ ≤ σ) :
    HSparseHyp t u s a σ :=
  fun X _ _ _ A e sp k w => (h X A e sp k w).grow (Nat.mul_le_mul_right _ (Nat.succ_le_succ le))

def HShared (c h : ℕ) : Prop :=
  ∀ (q b R t s a τ : ℕ), 1 ≤ q → 1 ≤ b → 1 ≤ R → R ≤ 2^q → 1 ≤ t → 1 ≤ s → 1 ≤ a →
  ∀ (C : Type) [Fintype C] [DecidableEq C] [Nonempty C]
    (P : Fin R → Equiv.Perm C) (w : Fin R → C → ℚ),
    (∀ i x, w i x = 1 ∨ w i x = -1) →
    HExactHyp (c*q^2*b) t τ →
    HSparseHyp (2^(c*q)) (tower h (q+b+Fintype.card C+2)) s a τ →
    HPrice (mix (q*b) P w) (c*q*b.sqrt*t+c*s) (tower h (q+b+Fintype.card C+2) * a^c)
      (capBits h (q+b+Fintype.card C+2) τ)

theorem Cross.hrequest_price {C : Type} [Fintype C] [DecidableEq C] (P : Fin R → Equiv.Perm C)
    (w : Fin R → C → ℚ) (g : HPrice ((request q b P w).target q) s a τ) :
    HPrice (mix (q*b) P w) s a (τ+q*b) := by
  have h := g.smul (Weak.two_pow (q*b))
  rwa [request_target,smul_smul,mul_inv_cancel₀ (by positivity),one_smul] at h

namespace Mix
open Cross
def room (c q b r : ℕ) := tower (c+240) (q+b+r+2)

theorem more (c q b r : ℕ) : labels c q b r ≤ room c q b r := tower.depth _ (by omega)

theorem mix_height (hr : 1≤r) (hr' : R≤2^q) :
    Sharp.Shared.totalCap c q b (Fintype.card (Registers R (q*b))) (τ+τ+q*b)+q*b ≤
    capBits (c+240) (q+b+r+2) τ := by
  let n := q+b+r+2
  let e := c+40
  have ql : q ≤ tower 0 n := by rw [tower_zero]; omega
  have bl : b ≤ tower 0 n := by rw [tower_zero]; omega
  have reg : Fintype.card (Registers R (q*b)) ≤ tower e n :=
    (Nat.le_mul_of_pos_left _ hr).trans
      ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (full_size hr'))
  have z := capBits.seed n τ
  have v := capBits.bigger (tower.mul ql bl) τ
  have small : τ+τ+q*b ≤ capBits e n τ :=
    capBits.upper (capBits.add (capBits.add z z) v) (by unfold e; omega)
  have y := Sharp.Shared.totalCap.cap ((tower.const c n).trans
    (tower.depth _ (show c≤e by unfold e;omega))) reg
    (ql.trans (tower.depth _ (Nat.zero_le _))) (bl.trans (tower.depth _ (Nat.zero_le _))) small
  exact capBits.upper (capBits.add y v) (by unfold e; omega)

theorem hsupply (data : Sharp.Shared.HSharing c) (hc : 1≤c) : HShared (8*c) (c+240) := by
  intro q b R t s a τ hq hb _ cap _ hs ha C _ _ _ P w signs ex sp
  obtain ⟨K,fi,di,_,_,access⟩ := data q b hq hb
  have line := access C (Registers R (q*b)) (Fin R) (frequencies R (q*b)) _
    (request q b P w) (by rwa [Fintype.card_fin]) (req_light _ _ signs)
  have h := rate (t:=t) (s:=s) hq hb
  have large : 8*q*b.sqrt*t+s ≥ s := Nat.le_add_left _ _
  have tall : τ ≤ τ+τ+q*b := by omega
  have enough : HSparseHyp (2^(c*q))
      (Sharp.Shared.reserve c q b * (Fintype.card C * Fintype.card (Registers R (q*b))))
      (cost q b t s) a (τ+τ+q*b) := by
    intro X _ _ _ M order thin u v
    exact ((sp.grow tall) X M (order.trans ((full_size cap).trans (more ..))) (thin.mono (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right q (by omega)))) u v).mono large le_rfl
  have call : HRate (Flag.flat Unit) (walsh (Sharp.Shared.width q b)) (cost q b t s) (τ+τ+q*b) :=
    ((hwalsh_rate ex (cell_small hc)).mono ((Nat.le_add_right _ _).trans h)).grow tall
  have reg := hwalsh_rate (f:=Flag.flat Unit) ex ((private_small q b).trans (cell_small hc))
  have e := Nat.mul_le_mul_right t (Nat.sqrt_le_sqrt (private_small q b))
  have extra (i : Fin R) : HRate (Flag.flat Unit) ((request q b P w).K q i) (cost q b t s) (τ+τ+q*b) :=
    (hrequest_rate P w reg i).mono ((Nat.add_le_add e e).trans h)
  have g := line.price _ _ _ (hs.trans large) ha enough call extra
  exact ((hrequest_price P w g).mono (price ..)
    (Nat.mul_le_mul ((reserve_size Fintype.card_pos).trans (more ..)) (Nat.pow_le_pow_right ha (by omega)))).grow (mix_height Fintype.card_pos cap)

theorem hsupplied : ∃ c h : ℕ, 1 ≤ c ∧ HShared c h := by
  obtain ⟨c,h,bound⟩ := Sharp.Shared.hbound
  exact ⟨8*c,c+240,by omega,hsupply bound h⟩
end Mix
end Cluster
end
end Sharp

-- Sharp.HClusterLeaves
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X I : Type} {m : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {τ σ : ℕ}

namespace Cluster
variable {d R : ℕ}

namespace Ordered
variable {I : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] {h a b q : ℕ}
    {V : Fin R → Matrix X X ℚ}

open Layout
variable {s t u c m : ℕ}

theorem hdiagonal_leaf [Nonempty X] (v : Fin R → X → ℚ) (w : ∀ i x, Weak σ (v i x))
    (sp : HSparseHyp t u s a τ)
    (le : R ≤ t) (bound : (2^R)^h * Fintype.card X ≤ u) :
    HCharges (fun i => Matrix.diagonal (v i)) h s a ((τ+1)*(R*(σ+1)+1)) := by
  intro I fi di ni size P ω signs
  apply sp
  · rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_right _ size).trans bound
  · exact (Sparse.sum _ 1 (fun i => (signed_sparse (P i) (ω i)).kron (diag_sparse (v i)))).mono
      (by rwa [Fintype.card_fin,mul_one])
  · have a := HBound.all (fun i => (HBound.signed (P i) (τ:=0)
      (fun x => Weak.sign (signs i x))).kron (HBound.diagonal (w i)))
    simpa only [Fintype.card_fin,zero_add] using a

theorem hwave_leaf (sh : HShared c m) (hq : 1 ≤ q) (hb : 1 ≤ b) (hr : 1 ≤ R)
    (cap : R ≤ 2^q) (ht : 1 ≤ t) (hs : 1 ≤ s) (ha : 1 ≤ a)
    (ex : HExactHyp (c*q^2*b) t τ)
    (sp : HSparseHyp (2^(c*q)) (allow d R q b h m) s a τ) :
    HCharges (wave d (q*b) (R:=R)) h (c*q*b.sqrt*t+c*s) (allow d R q b h m * a^c) (allow d R q b h m * (τ+1)) := by
  intro I fi di ni size P w signs
  let V (i : Fin R) := (P i).prodCongr (Equiv.refl (Board d))
  let ω (i : Fin R) (x : I × Board d) := w i x.1
  have upper : tower m (q+b+Fintype.card (I × Board d)+2) ≤ allow d R q b h m := by
    rw [allow,Fintype.card_prod]
    exact tower.mono m (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ size) _) _)
  have sp' : HSparseHyp (2^(c*q)) (tower m (q+b+Fintype.card (I × Board d)+2)) s a τ :=
    fun X _ _ _ A e small => sp X A (e.trans upper) small
  have g := sh q b R t s a τ hq hb hr cap ht hs ha _ V ω (fun i x => signs i x.1) ex sp'
  simp_rw [wave_eq]
  rw [← assoc]
  have e (i : Fin R) : signed (P i) (w i) ⊗ₖ (1 : Matrix (Board d) (Board d) ℚ) =
      signed (V i) (ω i) := by
    rw [← signed_one,signed_kron]
    simp [V,ω]
  simp_rw [e]
  exact ((g.reindex _ _).mono le_rfl (Nat.mul_le_mul_right _ upper)).grow (Nat.mul_le_mul_right _ upper)
end Ordered
end Cluster
end
end Sharp

-- Sharp.HClusterBundle
namespace Sharp
open Finset
noncomputable section

variable {X : Type} {n m : ℕ}

variable {τ σ : ℕ}

namespace Cluster

variable {d K R : ℕ}
open Lift
variable {G : Type} [Group G] {C p t : ℕ}

namespace Layout
variable {A : Action n d C G} {P : Isolation d Letter} (L : Layout A P K R p t)
open Ordered Private
variable {c m q b z s a u : ℕ}

def hmult (j n p : ℕ) := j*n*(0+(0+(p+p))+1)
def hbundle (R u σ τ : ℕ) := 9^4*((τ+1)*(R*(σ+1)+1)+u*(τ+1)+1)

theorem multiplier_height (i : Fin R) (x : Board d) (y : Pair p) :
    Weak (hmult P.family.card n p) (L.multiplier i x y) := by
  have e (v : P.family × Fin n) : Weak 0 (L.amplitude i v x) := by
    unfold amplitude
    split
    · exact Weak.indicator _
    · exact Weak.zero
  unfold multiplier Cross.spectrum hmult
  have b := Weak.sum univ (v:=fun v : P.family × Fin n =>
      L.amplitude i v x * Cross.character (L.delta v.1) y)
    (fun v _ => (e v).mul ((Cross.B_height _ _ _).div (Cross.volume_height _)))
  simpa only [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using b

theorem hbundlePrice (sh : HShared c m) (hc : 1 ≤ c) (hq : 1 ≤ q) (hb : 1 ≤ b)
    (hr : 1 ≤ R) (cap : R ≤ 2^q) (pairs : p=q*b) (hz : 1 ≤ z) (hs : 1 ≤ s) (ha : 1 ≤ a)
    (high : allow d R q b 4 m ≤ u) (low : cover d R p 4 ≤ u) (tags : 2^R ≤ u)
    (ex : HExactHyp (c*q^2*b) z τ) (sp : HSparseHyp (2^(c*q)) u s a τ) :
    HPrice L.bundle (11^4*(c*q*b.sqrt*z+c*s)) ((u*a^c)^(9^4))
      (hbundle R u (hmult P.family.card n p) τ) := by
  subst p
  have pos : 0<u := lt_of_lt_of_le (by positivity) tags
  have b₁ : s ≤ c*q*b.sqrt*z+c*s :=
    (Nat.le_mul_of_pos_left _ hc).trans (Nat.le_add_left _ _)
  have b₂ : a ≤ u*a^c :=
    (Nat.le_self_pow (show c≠0 by omega) a).trans (Nat.le_mul_of_pos_left _ pos)
  have b₃ : 2^R ≤ u*a^c := tags.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have rank : R ≤ 2^(c*q) :=
    cap.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hc))
  have d₁ (v : Fin R → Board d × Registers R (q*b) → ℚ)
      (w : ∀ i x, Weak (hmult P.family.card n (q*b)) (v i x)) :=
    ((hdiagonal_leaf v w sp rank low).mono (le_refl 4) b₁ b₂).grow
      (Nat.le_add_right _ (u*(τ+1)))
  have small : HSparseHyp (2^(c*q)) (allow d R q b 4 m) s a τ :=
    fun X _ _ _ B e sparse => sp X B (e.trans high) sparse
  have d₂ := (hwave_leaf sh hq hb hr cap hz hs ha ex small).mono
    (le_refl 4) le_rfl (Nat.mul_le_mul_right _ high)
  rw [L.bundle_factor]
  apply hfive (hs.trans b₁) b₃ (fun _ _ => Cross.D (q*b)) (fun _ _ => chirp (q*b))
    (fun i u => Matrix.diagonal (L.multiplier i u))
  · simp_rw [Cross.D,place_diagonal]
    exact d₁ _ (fun _ _ => (Cross.phase_height _).mono (Nat.zero_le _))
  · exact d₂.grow ((Nat.mul_le_mul_right _ high).trans (Nat.le_add_left ..))
  · simp_rw [place_diagonal]
    exact d₁ _ (fun i x => L.multiplier_height i _ _)
end Layout
end Cluster
end
end Sharp
