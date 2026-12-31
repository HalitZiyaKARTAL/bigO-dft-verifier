import Submission.Sharp.HInverse
import Submission.Sharp.SharedBound

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 1024

-- Sharp.HExpression
namespace Sharp
open Finset
noncomputable section

variable {X : Type} {n : ℕ}

variable {τ σ : ℕ}
variable [Fintype X] [DecidableEq X]

namespace Shared
open Marker
inductive HFormula (ok : Sq X → Prop) : Sq X → ℕ → ℕ → Prop
  | leaf {A} : ok A → HFormula ok A 1 0
  | scale {A i τ σ} {c : ℚ} : Weak σ c → HFormula ok A i τ → HFormula ok (c • A) i (τ+σ)
  | mul {A B i j τ σ} : HFormula ok A i τ → HFormula ok B j σ → HFormula ok (A*B) (i+j) (τ+σ)
  | add {A B i j τ σ} : HFormula ok A i τ → HFormula ok B j σ → HFormula ok (A+B) (i+j+1) (τ+σ)
  | sub {A B i j τ σ} : HFormula ok A i τ → HFormula ok B j σ → HFormula ok (A-B) (i+j+1) (τ+σ)
  | mono {A i j τ} : HFormula ok A i τ → i ≤ j → HFormula ok A j τ
  | grow {A i τ σ} : HFormula ok A i τ → τ ≤ σ → HFormula ok A i σ

namespace HFormula
variable {ok : Sq X → Prop} {A B : Sq X}

omit [DecidableEq X] in
theorem of_eq (h : HFormula ok A n τ) (e : A = B) : HFormula ok B n τ := e ▸ h
end HFormula
end Shared
end
end Sharp

/-! # Dyadic heights of the majority expansions -/
namespace Sharp
open Finset
noncomputable section

variable {I : Type} {n m : ℕ}

namespace Majority
open Pack
variable {r a h q j : ℕ}

namespace Pack
def Light (p : Pack) (n : ℕ) : Prop := ∀ i, Weak n (p.weight i)

namespace Light
variable {p t : Pack}

theorem grow (v : p.Light n) (le : n ≤ m) : p.Light m := fun i => (v i).mono le

theorem zero : Pack.zero.Light n := fun i => Empty.elim i
theorem one : Pack.one.Light n := fun _ => Weak.one
theorem atom (z : Letter) : (Pack.atom z).Light n := fun _ => Weak.one

theorem plus (v : p.Light n) (w : t.Light n) : (p.plus t).Light n := by
  rintro (i|i)
  · exact v i
  · exact w i

theorem scale (v : p.Light n) {c : ℚ} (w : Weak m c) : (p.scale c).Light (m+n) :=
  fun i => w.mul (v i)

theorem minus (v : p.Light n) (w : t.Light n) : (p.minus t).Light n := by
  apply v.plus
  simpa using w.scale (Weak.one (t:=0)).neg

theorem times (v : p.Light n) (w : t.Light m) : (p.times t).Light (n+m) :=
  fun i => (v i.1).mul (w i.2)

theorem many [Fintype I] {u : I → Pack} (v : ∀ i, (u i).Light n) :
    (Pack.many u).Light n := fun i => v i.1 i.2

theorem chain {u : Fin n → Pack} (v : ∀ i, (u i).Light 1) :
    (Pack.chain n u).Light n := by
  induction n with
  | zero => exact one
  | succ n ih =>
    rw [Pack.chain]
    exact ((v 0).times (ih (u:=fun i => u i.succ) fun i => v _)).grow (by omega)

theorem half : Weak 1 (1/2) := by rw [one_div]; exact Weak.two.inv

theorem select (z : Letter) (b : Bool) : (Majority.select z b).Light 1 := by
  unfold Majority.select
  apply scale (n:=0) _ half
  split
  · exact one.minus (atom _)
  · exact one.plus (atom _)

theorem erase (z : Letter) (b : Bool) : (Majority.erase z b).Light 1 := by
  have w := (atom (n:=0) z).scale half
  unfold Majority.erase
  split
  · exact w
  · exact one.minus w

theorem vote (w : Signs n) : Weak 0 (Majority.vote w) := by
  unfold Majority.vote
  split_ifs
  · exact Weak.one
  · exact Weak.one.neg
  · exact Weak.zero

theorem major (r n a : ℕ) : (Majority.major r n a).Light n := by
  apply many
  intro w
  simpa only [mainTerm,Nat.zero_add] using (chain (u:=fun i : Fin n => Majority.select (r+i.val,a) (w i))
    (fun _ => select _ _)).scale (vote w)

theorem tail (r n a : ℕ) : (Majority.tail r n a).Light (n+1) := by
  apply many
  intro w
  split
  · exact zero
  · rw [add_comm n 1]
    exact scale (chain (u:=fun i : Fin n => Majority.erase (r+i.val,a) (w i)) (fun _ => erase _ _)) ((vote w).sub (Weak.one (t:=0)))

theorem good (h q : ℕ) : (Majority.good h q).Light (q*(h+1)) := by
  induction q generalizing h with
  | zero => exact one
  | succ q ih =>
    rw [Majority.good,Nat.succ_mul]
    apply many
    intro j
    exact ((ih (h-(j.val+1))).grow (Nat.mul_le_mul_left q (by omega))).times
      (((major _ (j.val+1) _).grow (by omega)).minus ((major _ j.val _).grow (by omega)))

theorem bad (h q : ℕ) : (Majority.bad h q).Light (q*(h+1)) := by
  induction q generalizing h with
  | zero => exact zero
  | succ q ih =>
    rw [Majority.bad,Nat.succ_mul]
    apply ((tail 0 h q).grow (Nat.le_add_left ..)).plus
    apply many
    intro j
    exact ((ih (h-(j.val+1))).grow (Nat.mul_le_mul_left q (by omega))).times
      (((tail _ (j.val+1) _).grow (by omega)).minus ((tail _ j.val _).grow (by omega)))
end Light
end Pack
end Majority
end
end Sharp

-- Sharp.HTagStack
namespace Sharp
open Finset
noncomputable section

variable {X Y Z : Type} {n m : ℕ}

variable {τ σ : ℕ}

theorem HBound.signed [DecidableEq X] (e : Equiv.Perm X) {v : X → ℚ}
    (w : ∀ i, Weak τ (v i)) : HBound (Cluster.signed e v) τ := by
  intro i j
  simp only [Cluster.signed,Matrix.of_apply]
  split
  · exact w _
  · exact Weak.zero

theorem HBound.gamma (i : Fin n) : HBound (Cluster.gamma i) τ :=
  signed _ (fun x => Weak.sign (Cluster.gammaSign_unit i x))

theorem HBound.mul1 [Fintype Y] {A : Matrix X Y ℚ} {B : Matrix Y Z ℚ}
    [Fintype X] (ha : HBound A τ) (hb : HBound B σ) (sp : Sparse A 1) :
    HBound (A * B) (τ+σ) := by
  classical
  intro i j
  rw [Matrix.mul_apply]
  by_cases p : ∃ z, A i z ≠ 0
  · obtain ⟨z,hz⟩ := p
    rw [sum_eq_single_of_mem z (mem_univ _)]
    · exact (ha i _).mul (hb _ j)
    intro k _ ne
    rw [show A i k = 0 by by_contra e; exact ne (sp.rows.single _ _ _ e hz),zero_mul]
  · have h : ∀ z, A i z = 0 := by simpa using p
    simp only [h,zero_mul,sum_const_zero]
    exact Weak.zero

namespace Shared
open Marker
variable {T D L : Type} [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D]
    [Fintype L] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable {ok : Sq (Y × X) → Prop}

def HFree (ok : Sq (Y × X) → Prop) (A : L → Sq X) (n τ : ℕ) :=
  ∀ T : L → Sq Y, (∀ i, Sparse (T i) 1) → (∀ i, HBound (T i) 0) →
    HFormula ok (join T A) n (n*τ)
omit [DecidableEq X] in
theorem hsplit {G T : L → Sq Y} (tags : Tags G)
    (gt : ∀ i, HBound (G i) 0) (ts : ∀ i, Sparse (T i) 1)
    (tt : ∀ i, HBound (T i) 0)
    (tg : ∀ i j, Commute (T i) (G j)) (A B : L → Sq X)
    (cross : ∀ i j, Commute (A i) (B j))
    (u : HFree ok A n τ)
    (v : HFormula ok (plain Y B) m (m*τ))
    (w : HFormula ok (join G B) m (m*τ))
    (one : 1 ≤ τ) :
    HFormula ok (join T (fun i => A i * B i)) (4*(n+m)+3) ((4*(n+m)+3)*τ) := by
  rw [tags.ordered T A B tg (fun i j _ => cross i j)]
  have e := u T ts tt
  have f := u (fun i => G i * T i) (fun i => (tags.sparse i).mul (ts i))
    (fun i => (gt i).mul1 (tt i) (tags.sparse i))
  unfold plain at v
  have half : Weak 1 (1/2) := by rw [one_div]; exact Weak.two.inv
  apply (((((e.mul v).sub (v.mul e)).add (f.mul w)).add (w.mul f)).scale half).mono (by omega) |>.grow
  simp only [add_mul,mul_assoc]
  omega
omit [Fintype L] in
theorem signs_height (ι : L ↪ Fin n) (k : Option D) (i : L) :
    HBound (signs ι k i) 0 :=
  (HBound.gamma _).put _
end Shared
end
end Sharp

/-! # Bounded coefficients on the digit, marker and spectral registers -/
namespace Sharp
open Finset
noncomputable section

variable {X Y I J : Type}

variable {τ σ ρ ξ : ℕ}

theorem Weak.indicator (p : Prop) [Decidable p] : Weak τ (if p then 1 else 0) := by
  split
  · exact Weak.one
  · exact Weak.zero

theorem HBound.wire [DecidableEq Y] (e : X ↪ Y) : HBound (Sharp.wire e) τ :=
  fun _ _ => Weak.indicator _

theorem HBound.tensor0 [Fintype I] {D : I → Matrix Y X ℚ} (h : ∀ i, HBound (D i) 0) :
    HBound (Sharp.tensor D) 0 := by
  simpa only [mul_zero] using HBound.tensor h

theorem HBound.walshH (I : Type) [Fintype I] : HBound (Walsh.H I) 0 := by
  apply HBound.tensor0
  intro i u v
  simp only [Walsh.base,Matrix.of_apply,Walsh.pair]
  split
  · exact Weak.one.neg
  · exact Weak.one

theorem HBound.lift [Fintype X] [DecidableEq X] {S : Spectrum X}
    (u : HBound S.U τ) (v : HBound S.V σ) {A : X → Matrix I J ℚ} (w : ∀ i, HBound (A i) ρ) :
    HBound (S.lift A) (Fintype.card X*(σ+ρ+τ+1)) := by
  intro i j
  change Weak _ (S.scalar (fun k => A k i.1 j.1) i.2 j.2)
  rw [Spectrum.scalar_apply,←card_univ]
  exact Weak.sum _ fun k _ => ((v i.2 k).mul (w k i.1 j.1)).mul (u k j.2)

namespace Shared
open Marker Digit Cell Majority Walsh Binary
variable {C : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] {b : ℕ}

variable {S : Spectrum X} {Z₀ : X → Sq C}

theorem rise_height (A : Finset I) : HBound (rise A) 0 := by
  apply HBound.tensor0
  intro i
  split
  · exact fun _ _ => Weak.indicator _
  · exact HBound.one

theorem flip_height (A : Finset I) : HBound (flip A) 0 := by
  apply HBound.tensor0
  intro i
  split
  · exact fun _ _ => Weak.indicator _
  · exact HBound.one
omit [DecidableEq X] in
theorem pair_height (e f : X ↪ Y) : HBound (wire e * (wire f).transpose) 0 :=
  (HBound.wire (τ:=0) e).mul1 (HBound.wire (τ:=0) f).transpose (wire.sparse _)
omit [Fintype Y] in
theorem gain_height {A : Finset I} (a d : Cut A Y) : Weak 0 (gain a d) := by
  unfold gain
  apply Weak.mono (t:=(univ : Finset I).card * 0) (Weak.prod (I:=I) univ ?_) (by simp)
  intro i _
  unfold coeff
  split
  · unfold stepWeight
    split
    · exact Weak.zero
    · exact Weak.one.neg
  · exact Weak.one
omit [Fintype Y] in
theorem hue_height (u v : Y) (x y : Cube b) (z : Row Y b) : Weak 0 (hue u v x y z) := by
  unfold hue
  split
  · exact Weak.one
  · exact (HBound.walshH _ _ _).mul (HBound.walshH _ _ _)

theorem Term.dye_height (e : Term S Z₀ I Y b) (k : Kind Y) (ξ : X) :
    HBound (e.dye k ξ) 0 := by
  unfold dye action atom
  refine (HBound.one (X:=C) (t:=0)).kron ((rise_height (e.selected {k})).kron ((HBound.one (X:=I → Y) (t:=0)).kron (t:=0) (s:=0) ?_))
  apply HBound.tensor0
  intro i
  unfold restrict
  split
  · exact HBound.diagonal (fun z => hue_height _ _ _ _ z)
  · exact HBound.one
omit [DecidableEq C] [DecidableEq Y] in
theorem Term.head_height (e : Term S Z₀ I Y b) (p : HBound e.P τ) (d : HBound e.d 0) :
    HBound (S.lift (fun _ => e.head)) τ := by
  rw [Spectrum.lift_const]
  exact (p.kron ((HBound.one (t:=0)).kron (d.kron (HBound.one (t:=0))))).kron (HBound.one (t:=0))
end Shared
end
end Sharp

-- Sharp.HTagGroups
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X Y : Type} {n l : ℕ}

variable {τ : ℕ}

namespace Shared
open Marker
variable {T D L : Type} [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D]
    [Fintype L] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable {ok : Sq (Y × X) → Prop}

namespace Groups
variable (g : Groups L D X)

structure HLeaves (ok : Sq (Y × X) → Prop) (τ : ℕ) : Prop where
  first : HFree ok g.head 3 τ
  empty : HFree ok (g.pieces ∅) 1 τ
  each : ∀ k, HFree ok (g.pieces {k}) 3 τ
variable {g} {P : Sq (Stack D n × X) → Prop}

omit [DecidableEq X] in
theorem hcollect (h : g.HLeaves P τ) (one : 1 ≤ τ) (ι : L ↪ Fin n) (s : Finset D)
    (T : L → Sq (Stack D n)) (ts : ∀ i, Sparse (T i) 1) (tt : ∀ i, HBound (T i) 0)
    (tg : ∀ k ∈ s, ∀ i j, Commute (T i) (signs ι (some k) j)) :
    HFormula P (join T (g.pieces s)) (20^s.card) (20^s.card*τ) := by
  induction s using Finset.induction_on generalizing T with
  | empty => simpa only [card_empty,pow_zero] using h.empty T ts tt
  | @insert k s ne ih =>
    have v : HFormula P (plain (Stack D n) (g.pieces s)) (20^s.card) (20^s.card*τ) :=
      ih (fun _ => 1) (fun _ => Sparse.one) (fun _ => HBound.one) (fun _ _ _ _ => Commute.one_left _)
    have w := ih (signs ι (some k)) (signs_ok ι (some k)).sparse (signs_height ι (some k))
      (fun l hl => Shared.separate ι (by
        intro e
        have := Option.some.inj e
        exact ne (this.symm ▸ hl)))
    have eq : g.pieces (insert k s) = fun i => g.pieces {k} i * g.pieces s i :=
      funext fun i => g.product i k s ne
    rw [eq,card_insert_of_notMem ne]
    exact ((Shared.hsplit (signs_ok ι (some k)) (signs_height ι _) ts tt (tg k (mem_insert_self ..)) _ _
      (fun i j => g.separate i j k s) (h.each k) v w one).mono (step _)).grow (Nat.mul_le_mul_right _ (step _))
omit [DecidableEq X] in
theorem hcombine (h : g.HLeaves P τ) (one : 1 ≤ τ) (le : Fintype.card L ≤ n) :
    HFormula P ((1:Sq (Stack D n)) ⊗ₖ (∑ i, g.run i)) (20^(Fintype.card D+1)) (20^(Fintype.card D+1)*τ) := by
  obtain ⟨ι⟩ : Nonempty (L ↪ Fin n) := Function.Embedding.nonempty_of_card_le
    (by rwa [Fintype.card_fin])
  have v : HFormula P (plain (Stack D n) (g.pieces univ)) (20^(Fintype.card D)) (20^(Fintype.card D)*τ) := by
    rw [← card_univ]
    exact hcollect h one ι _ _ (fun _ => Sparse.one) (fun _ => HBound.one) (fun _ _ _ _ => Commute.one_left _)
  have w := hcollect h one ι univ (signs ι none) (signs_ok ι none).sparse (signs_height ι none)
    (fun _ _ => Shared.separate ι (by simp))
  rw [card_univ] at w
  rw [←plain_eq]
  exact ((Shared.hsplit (signs_ok ι none) (signs_height ι none) (fun _ => Sparse.one) (fun _ => HBound.one)
    (fun _ _ => Commute.one_left _) _ _ (fun i j => g.left i j _) h.first v w one).mono (step _)).grow (Nat.mul_le_mul_right _ (step _))
end Groups
end Shared
end
end Sharp

-- Sharp.HTagTransform
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X Y Z : Type} {n : ℕ}

variable {τ σ : ℕ}

namespace Shared
open Marker
variable {T L : Type} [Fintype T] [DecidableEq T] [Fintype L] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y]

variable {ok : Sq (Y × X) → Prop}

def HSparseLaw (ok : Sq (Y × X) → Prop) (Z : Sq X) (n τ : ℕ) : Prop :=
  ∀ M, Sparse M n → HBound M (n*(τ+1)) → Commute M ((1 : Sq Y) ⊗ₖ Z) → ok M
omit [DecidableEq X] in
theorem hsummed {Z : Sq X} (law : HSparseLaw ok Z n τ) {A : L → Sq X}
    (size : Fintype.card L ≤ n) (small : ∀ i, Sparse (A i) 1)
    (w : ∀ i, HBound (A i) τ) (comm : ∀ i, Commute (A i) Z) : HFree ok A 1 σ := by
  intro T ts tt
  apply HFormula.grow _ (Nat.zero_le _)
  apply HFormula.leaf
  apply law
  · exact (Sparse.sum _ 1 (fun i => (ts i).kron (small i))).mono (by simpa using size)
  · exact (HBound.all (fun i => (tt i).kron (w i))).grow (Nat.mul_le_mul size (by simp))
  · change _*_=_*_
    unfold join
    rw [sum_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    exact (kron_comm (Commute.one_right (T i)) (comm i)).eq

theorem htransform {A B : L → Sq X} {M : Sq X} {c : ℚ}
    (eq : ∀ i, A i * M = M * B i) (sq : M * M = c • 1) (ne : c ≠ 0)
    (common : ok ((1:Sq Y) ⊗ₖ M)) (s : HFree ok B 1 τ) (w : Weak τ c) :
    HFree ok A 3 τ := by
  intro T ts tt
  let N := (1:Sq Y) ⊗ₖ M
  have h : join T A * N = N * join T B := by
    unfold join
    rw [sum_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold N
    rw [←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,eq,mul_one,one_mul]
  have g : N*N = c • (1:Sq (Y × X)) := by
    unfold N
    rw [←Matrix.mul_kronecker_mul,one_mul,sq,
      Matrix.kronecker_smul,Matrix.one_kronecker_one]
  have u : HFormula ok N 1 0 := .leaf common
  apply ((HFormula.scale w.inv ((u.mul (s T ts tt)).mul u)).grow (by omega)).of_eq
  rw [←h,mul_assoc,g,Algebra.mul_smul_comm,mul_one,inv_smul_smul₀ ne]
end Shared
end
end Sharp

-- Sharp.HSharedSynth
namespace Sharp
open Finset
noncomputable section

variable {X Y I : Type} {n : ℕ}

variable {τ σ : ℕ}

namespace Shared
open Marker Digit Cell Majority Walsh Binary
variable {C : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] {h b : ℕ}

variable {S : Spectrum X} {Z₀ : X → Sq C}
variable {T L : Type} [Fintype L] [Fintype T] [DecidableEq T]

theorem hleaves {ok : Sq (T × Room C I Y b X) → Prop}
    (law : HSparseLaw ok (refOp S Z₀ I Y b) n τ)
    (changes : ∀ k : Kind Y, ok (tag T (changeOp S C I b k)))
    (E : L → Term S Z₀ I Y b) (size : Fintype.card L ≤ n)
    (c : Fintype.card I*b ≤ τ)
    (dye : ∀ i k, HBound (S.lift ((E i).dye k)) τ)
    (head : ∀ i, HBound (S.lift (fun _ => (E i).head)) τ) :
    (assemble E).HLeaves ok τ := by
  constructor
  · intro R rs rt
    have h := hsummed (σ:=τ) law size (fun i => (E i).head_sp) head
      (fun i => (E i).head_ref) R rs rt
    exact (h.mono (by decide)).grow (by omega)
  · have empty : (assemble E).pieces ∅ = fun _ => (1 : Sq (Room C I Y b X)) := by
      funext i
      change S.lift ((E i).group ∅) = 1
      rw [funext (E i).group_empty,S.lift_one]
    rw [empty]
    exact hsummed law size (fun _ => Sparse.one) (fun _ => HBound.one) (fun _ => .one_left _)
  · intro k
    have d : HFree ok (fun i => S.lift ((E i).dye k)) 1 τ :=
      hsummed law size (fun i => ((E i).dye_pattern k).sparse) (fun i => dye i k) (fun i => (E i).dye_ref k)
    exact htransform (A:=(assemble E).pieces {k}) (fun i => (E i).conjugate k)
      (changeSq k) (by unfold factor; positivity) (changes k) d ((Weak.two_pow _).mono c)

def spectra (x : ℕ) := x*(x+0+x+1)

theorem hsynthesize {ok : Sq (Tag Y n × Room C I Y b X) → Prop}
    (law : HSparseLaw ok (refOp S Z₀ I Y b) n τ)
    (changes : ∀ k : Kind Y, ok (tag (Tag Y n) (changeOp S C I b k)))
    (u : HBound S.U (Fintype.card X)) (v : HBound S.V (Fintype.card X))
    (one : 1 ≤ τ) (c : Fintype.card I*b ≤ τ) (x : spectra (Fintype.card X) ≤ τ)
    (E : L → Term S Z₀ I Y b) (size : Fintype.card L ≤ n)
    (w : ∀ i, HBound (E i).P τ) (d : ∀ i, HBound (E i).d 0) :
    HFormula ok (tag (Tag Y n) (S.lift (total E))) (charge Y) (charge Y*τ) := by
  rw [←assembled]
  apply Groups.hcombine _ one size
  exact hleaves law changes E size c
    (fun i k => (HBound.lift u v ((E i).dye_height k)).grow x)
    (fun i => (E i).head_height (w i) (d i))
end Shared
end
end Sharp

-- Sharp.HSharedFormula
namespace Sharp
open Finset
noncomputable section

variable {X Y I J : Type}

namespace Shared
open Marker Digit Cell Majority Walsh Binary
variable {C : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] {q h b : ℕ}

variable {S : Spectrum X} {Z₀ : X → Sq C}

structure Request.Light (a : Request J S C b Z₀) : Prop where
  coeff : ∀ i, HBound (a.P i) 1
  left : HBound S.U (Fintype.card X)
  right : HBound S.V (Fintype.card X)

def allowance (q b x : ℕ) := q*(2*q+1)+1+width q b+spectra x
open Roster
omit [DecidableEq C] [Fintype J] in
theorem Roster.weight_bound (f : Family I (2*q))
    (a : Request J S C b Z₀) (h : a.Light) (z : (negative f).Job J) :
    HBound ((negative f).weight z • a.P z.1) (allowance q b (Fintype.card X)) :=
  ((h.coeff z.1).smul (Pack.Light.bad (2*q) q z.2.2)).grow (by unfold allowance; omega)

theorem hformula (a : Request J S C b Z₀) (f : Family I (2*q))
    (p : Packing ((negative f).sites (J:=J)) Y)
    (pq : 1 ≤ q) (few : Fintype.card J ≤ 2^q) (size : Fintype.card Y = 2^32)
    (card : Fintype.card I = 4*q^2) (light : a.Light)
    {ok : Sq (Full C I Y q b X) → Prop}
    (law : HSparseLaw ok (refOp S Z₀ I Y b) (length q) (allowance q b (Fintype.card X)))
    (changes : ∀ k : Kind Y, ok (tag (Tag Y (length q)) (changeOp S C I b k)))
    (middle : ok (middleOp a f p)) :
    HFormula ok (goal a f Y) (parts Y) (parts Y*allowance q b (Fintype.card X)) := by
  classical
  let r := allowance q b (Fintype.card X)
  have one : 1 ≤ r := by unfold r allowance; omega
  have u : Fintype.card I*b ≤ r := by rw [card]; unfold r allowance width; omega
  have x : spectra (Fintype.card X) ≤ r := Nat.le_add_left ..
  have main (z : (positive f).Main J Y) :
      HBound (((positive f).direct a z).P) r :=
    (((light.coeff z.1.1).smul (Pack.Light.good (2*q) q z.1.2.2)).smul
      (gain_height z.2.1 z.2.2)).grow (by unfold r allowance;omega)
  have direct := hsynthesize law changes light.left light.right one u x
    ((positive f).direct a (Y:=Y)) ((positive f).main_card pq few size) main
    (fun z => pair_height (plug z.2.1) (plug z.2.2))
  have back := hsynthesize law changes light.left light.right one u x ((negative f).collect a p)
    ((negative f).arm_card pq few size) (fun _ => HBound.one)
    (fun z => pair_height (plug z.2) (p.slice z.1))
  have send := hsynthesize law changes light.left light.right one u x ((negative f).spread a p)
    ((negative f).arm_card pq few size) (fun _ => HBound.one)
    (fun z => pair_height (p.slice z.1) (plug z.2))
  apply ((direct.sub ((back.mul (.leaf middle)).mul send)).grow
    (by unfold parts; simp only [add_mul,one_mul]; omega)).of_eq
  unfold goal middleOp
  rw [←tag_mul,←tag_mul,←tag_sub,←Spectrum.lift_mul,←Spectrum.lift_mul,←lift_sub]
  exact congrArg (tag _) (congrArg S.lift (funext (cancel a f p)))
end Shared
end
end Sharp
