import Submission.Sharp.UniformZCast
import Submission.Sharp.UniformZCostCopy
import Submission.Sharp.CTagGroups
import Submission.Sharp.UniformCut

set_option autoImplicit false

set_option maxRecDepth 7800

/-! # Composing partial monomial matrices without common denominators -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 340000
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
    {X Y Z : ι → Type} {x : Space b X} {y : Space b Y} {z : Space b Z}

theorem Money.unique [∀ i, Fintype (X i)] {u : ∀ i, X i → ℂ}
    (x : Space b X) (h : Money x.scan (fun j => u j.1 j.2))
    (uniq : ∀ i v w, u i v ≠ 0 → u i w ≠ 0 → v=w) :
    Money b (fun i => ∑ t, u i t) := by
  classical
  have p : Pred x (fun i v => u i v ≠ 0) := Pred.ofScan h.isZero.neg
  let R i := ∃ v, u i v ≠ 0
  apply Money.cases p.some
  · let e := restricted b R
    let v (j : Subtype R) := j.property.choose
    have nz (j : Subtype R) : u j.val (v j) ≠ 0 := j.property.choose_spec
    have seen := (p.via e).find (u:=v) nz (fun j w a => uniq j.val w (v j) a (nz j))
    refine (h.via (x.select e v seen)).congr fun j => ?_
    symm
    exact sum_eq_single_of_mem (v j) (mem_univ _)
      fun w _ ne => by_contra fun z => ne (uniq _ _ _ z (nz j))
  · refine Money.zero.congr fun j => ?_
    exact (sum_eq_zero fun t _ => not_not.mp (fun z => j.property ⟨t,z⟩)).symm

theorem Entry.leftMono [∀ i, Fintype (X i)]
    {A : Mat X X} {B : Mat X Z} (h : Entry x x A) (g : Entry x z B)
    (p : ∀ i, Abel.Sparse (A i) 1) :
    Entry x z (fun i => A i * B i) := by
  constructor
  intro κ c f e u v a l
  let y := x.via e
  let r := y.base.next e
  refine (Money.unique y (u:=fun i t => A (f i) (u i) t * B (f i) t (v i))
    ((h.get r _ _ (draw y.base a) y.token).mul (g.get r _ _ y.token (draw y.base l))) ?_).congr
    fun _ => (Matrix.mul_apply ..).symm
  intro i t w s z
  exact (p _).rows.single _ _ _ (left_ne_zero_of_mul s) (left_ne_zero_of_mul z)
variable [∀ i, Fintype (X i)]

structure Lines (y : Space b Y) (x : Space b X) (M : Matrices Y X) : Prop where
  coeff : Entry (x.via y.base) (x.via y.base) (fun j => M j.1 j.2)
  sparse : ∀ i j, Abel.Sparse (M i j) 1

namespace Lines
variable {M N : Matrices Y X}

theorem one [∀ i, DecidableEq (X i)] : Lines y x (fun _ _ => 1) :=
  ⟨Entry.one,fun _ _ => Abel.Sparse.one⟩

theorem mul (h : Lines y x M) (g : Lines y x N) :
    Lines y x (fun i j => M i j*N i j) :=
  ⟨h.coeff.leftMono g.coeff (fun j => h.sparse _ _), fun i j => by
    simpa only [Nat.one_mul] using (h.sparse i j).mul (g.sparse i j)⟩

theorem kron [∀ i, Fintype (Z i)] {U : Matrices Y Z} (h : Lines y x M) (g : Lines y z U) :
    Lines y (x.prod z) (fun i j => M i j ⊗ₖ U i j) :=
  ⟨h.coeff.kron g.coeff,fun i j => by
    simpa only [Nat.one_mul] using (h.sparse i j).kron (g.sparse i j)⟩
end Lines
end
end Sharp.Uniform.Zed

/-! # Using the binary adjacency bank for sparse sums in a Fourier calculation -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 180000
variable {ι : Type} {mode : Bool} {b : Bench mode ι}

set_option synthInstance.maxSize 2600
variable {X Y I : ι → Type} {x : Space b X} {y : Space b Y} {l : Space b I}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    {d k u W : ι → ℕ} {A : Matrices Y X}

theorem lines (p : Stock l d k u W) (h : Lines y x A)
    (fit : ∀ i, y.n i ≤ k i) (live : ∀ i, 0 < x.n i) (size : ∀ i, x.n i ≤ 2^u i) :
    Copies x l d (fun i => ∑ t, A i t) W := by
  let r (i : ι) (t : Y i) := Matrix.of fun v w => collapse (A i t v w)
  have ok : Uniform.Lines y x r := by
    refine ⟨h.coeff.rat,fun i t => rat_sparse ?_⟩
    rw [show Abel.cx (r i t) = A i t from h.coeff.eq ⟨i,t⟩]
    exact h.sparse i t
  refine (Copies.cast (p ok fit live size)).run.congr fun i => ?_
  congr 1
  ext v w
  simp only [Abel.cx_apply,Matrix.sum_apply,Rat.cast_sum]
  exact sum_congr rfl fun t _ => h.coeff.exact ⟨i,t⟩ v w
end
end Sharp.Uniform.Zed

/-! # Uniform ordered sums with arbitrary computable partial monomial tags -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 340000
open Abel.Shared
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {X Y T L : ι → Type} {x : Space b X}
    {y : Space b Y} {t : Space b T} {l : Space b L} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] [∀ i, Fintype (T i)]
    [∀ i, DecidableEq (T i)] [∀ i, Fintype (L i)] {r : Tariff ι} {k : ι → ℕ} {m n : ℕ}
    {A B : Matrices L X} {G R : Matrices L T}

theorem scHalf : b.Computes sc (fun _ => (1/2:ℂ)) :=
  (Weight.half (b:=b)).scalar.congr fun _ => by norm_num

def Joined (r : Tariff ι) (y : Space b Y) (l : Space b L) (t : Space b T)
    (x : Space b X) (A : Matrices L X) (n : ℕ) : Prop :=
  ∀ {R : Matrices L T}, Lines l t R → Cost r (t.prod x) y (fun i => Abel.Shared.join (R i) (A i)) n

namespace Joined
omit [∀ i, DecidableEq (X i)] in
theorem split (tags : ∀ i, Tags (G i)) (g : Lines l t G)
    (z : Lines l t R) (comm : ∀ i j h, Commute (R i j) (G i h)) (cross : ∀ i j h, Commute (A i j) (B i h))
    (a : Joined r y l t x A n)
    (v : Cost r (t.prod x) y (fun i => plain (T i) (B i)) m)
    (w : Cost r (t.prod x) y (fun i => Abel.Shared.join (G i) (B i)) m) :
    Cost r (t.prod x) y (fun i => Abel.Shared.join (R i) (fun j => A i j * B i j)) (4*(n+m)+4) := by
  have e := a z
  have p := a (g.mul z)
  refine ((((((e.mul v).sub (v.mul e)).add (p.mul w)).add (w.mul p)).smul scHalf).mono
    (by omega)).congr fun i => ?_
  exact ((tags i).ordered (R i) (A i) (B i) (comm i) (fun j k _ => cross i j k)).symm
end Joined
end
end Sharp.Uniform.Zed

/-! # Constant-length uniform synthesis of grouped sums -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 340000
open Abel.Shared
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {X Y T L : ι → Type} {x : Space b X}
    {y : Space b Y} {t : Space b T} {l : Space b L} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] [∀ i, Fintype (T i)]
    [∀ i, DecidableEq (T i)] [∀ i, Fintype (L i)] {r : Tariff ι} {k u : ι → ℕ} {m : ℕ}
    {R : Matrices L T}

variable {D : Type} [Fintype D] [DecidableEq D]
    {kn : b.PolyWord k} {cap : Small b.size fun i => 2^k i}
    {big : Small b.size fun i => (2^k i)^Fintype.card (Option D)}

theorem Lines.tags (D : Type) [Fintype D] [DecidableEq D]
    (h : b.PolyWord k) (cap : Small b.size fun i => 2^k i)
    (large : Small b.size fun i => (2^k i)^Fintype.card (Option D))
    (s : ∀ i, l.n i ≤ k i) (t : Option D) :
    Lines l (stack D h cap large) (fun i => signs (place l s i) t) := by
  have g := Uniform.Lines.tags D h cap large s t
  exact ⟨Entry.cast g.coeff,fun _ _ => Abel.cx_sparse (g.sparse _ _)⟩

abbrev Register (D : Type) (k : ι → ℕ) := fun i => Stack D (k i)

structure Leaves (r : Tariff ι) (y : Space b Y) (l : Space b L) (t : Space b T)
    (x : Space b X) (g : ∀ i, Groups (L i) D (X i)) : Prop where
  first : Joined r y l t x (fun i => (g i).head) 4
  empty : Joined r y l t x (fun i => (g i).pieces ∅) 1
  each : ∀ k, Joined r y l t x (fun i => (g i).pieces {k}) 4

namespace Leaves

theorem step (m : ℕ) : 4*(4+32^m)+4 ≤ 32^(m+1) := by
  rw [pow_succ]
  have : 0 < (32:ℕ)^m := Nat.pow_pos (by decide)
  omega
variable {g : ∀ i, Groups (L i) D (X i)}

omit [∀ i, DecidableEq (X i)] in
theorem collect (h : Leaves r y l (stack D kn cap big) x g)
    (fit : ∀ i, l.n i ≤ k i) (s : Finset D) {R : Matrices L (Register D k)}
    (ts : Lines l (stack D kn cap big) R)
    (tg : ∀ w ∈ s, ∀ i j j', Commute (R i j) (signs (place l fit i) (some w) j')) :
    Cost r ((stack D kn cap big).prod x) y
      (fun i => Abel.Shared.join (R i) ((g i).pieces s)) (32^s.card) := by
  induction s using Finset.induction_on generalizing R with
  | empty => simpa only [card_empty,pow_zero] using h.empty ts
  | @insert w s ne ih =>
    have v : Cost r ((stack D kn cap big).prod x) y
        (fun i => plain (Stack D (k i)) ((g i).pieces s)) (32^s.card) :=
      ih (R:=fun _ _ => 1) Lines.one (fun _ _ _ _ _ => Commute.one_left _)
    have known := Lines.tags D kn cap big fit (some w)
    have u := ih known (fun a ha i => Abel.Shared.separate (place l fit i) (by
      intro e
      have := Option.some.inj e
      exact ne (this.symm ▸ ha)))
    rw [card_insert_of_notMem ne]
    refine ((Joined.split (fun i => signs_ok (place l fit i) (some w)) known ts
      (tg w (mem_insert_self ..)) (fun i j j' => (g i).separate j j' w s)
      (h.each w) v u).mono (step _)).congr fun i => ?_
    rw [show (g i).pieces (insert w s) =
      fun j => (g i).pieces {w} j * (g i).pieces s j from funext fun j => (g i).product j w s ne]
omit [∀ i, DecidableEq (X i)] in
theorem combine (h : Leaves r y l (stack D kn cap big) x g)
    (fit : ∀ i, l.n i ≤ k i) :
    Cost r ((stack D kn cap big).prod x) y
      (fun i => (1:Abel.Sq (Stack D (k i))) ⊗ₖ (∑ j, (g i).run j)) (32^(Fintype.card D+1)) := by
  have known := Lines.tags D kn cap big fit none
  have v : Cost r ((stack D kn cap big).prod x) y
      (fun i => plain (Stack D (k i)) ((g i).pieces univ)) (32^(Fintype.card D)) := by
    rw [← card_univ]
    exact h.collect fit univ (R:=fun _ _ => 1) Lines.one (fun _ _ _ _ _ => Commute.one_left _)
  have w := h.collect fit univ known (fun _ _ i => Abel.Shared.separate (place l fit i) (by simp))
  rw [card_univ] at w
  refine ((Joined.split (R:=fun _ _ => 1) (fun i => signs_ok (place l fit i) none)
    known Lines.one (fun _ _ _ => Commute.one_left _) (fun i j j' => (g i).left j j' _)
    h.first v w).mono (step _)).congr fun i => ?_
  exact plain_eq _ (g i).run
end Leaves
end
end Sharp.Uniform.Zed
