import Submission.Sharp.CPaid
import Submission.Sharp.CRational
import Submission.Sharp.HSharedFormula

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 1024

-- Sharp.CFormula
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
open scoped Kronecker
variable {X Y I : Type} {n : ℕ}

variable {τ σ : ℕ}
variable {ζ : ℂ}

section
variable [Fintype X] [DecidableEq X]

namespace Shared

inductive CFormula (ζ : ℂ) (ok : Sq X → Prop) : Sq X → ℕ → ℕ → Prop
  | leaf {A} : ok A → CFormula ζ ok A 1 0
  | scale {A i τ σ} {c : ℂ} : CWeak ζ σ c → CFormula ζ ok A i τ → CFormula ζ ok (c • A) i (τ+σ)
  | mul {A B i j τ σ} : CFormula ζ ok A i τ → CFormula ζ ok B j σ → CFormula ζ ok (A*B) (i+j) (τ+σ)
  | add {A B i j τ σ} : CFormula ζ ok A i τ → CFormula ζ ok B j σ → CFormula ζ ok (A+B) (i+j+1) (τ+σ)
  | sub {A B i j τ σ} : CFormula ζ ok A i τ → CFormula ζ ok B j σ → CFormula ζ ok (A-B) (i+j+1) (τ+σ)
  | mono {A i j τ} : CFormula ζ ok A i τ → i ≤ j → CFormula ζ ok A j τ
  | grow {A i τ σ} : CFormula ζ ok A i τ → τ ≤ σ → CFormula ζ ok A i σ

namespace CFormula
variable {ok : Sq X → Prop} {A B : Sq X}

omit [DecidableEq X] in
theorem of_eq (h : CFormula ζ ok A n τ) (e : A = B) : CFormula ζ ok B n τ := e ▸ h
end CFormula
end Shared
end

section
variable [Fintype I] [DecidableEq I] [Fintype X] {f : Flag I} {A R : Sq X} {p : ℕ}

namespace Shared.CFormula
variable {ok : Sq X → Prop}

theorem paid (h : CFormula ζ ok A n τ) (hp : 1 ≤ p)
    (law : ∀ M, ok M → CPaid ζ f R M p σ) : CPaid ζ f R A (n*p) (n*σ+τ) := by
  induction h with
  | leaf e => simpa using law _ e
  | scale w _ ih => rw [← Nat.add_assoc]; exact ih.smul w
  | mul _ _ u v => simp only [add_mul]; rw [add_add_add_comm]; exact u.mul v
  | add _ _ u v =>
    simp only [add_mul,one_mul]
    exact ((u.add v).mono (by omega)).grow (by omega)
  | sub _ _ u v =>
    simp only [add_mul,one_mul]
    exact ((u.sub v).mono (by omega)).grow (by omega)
  | mono _ le ih => exact (ih.mono (Nat.mul_le_mul_right _ le)).grow (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _)
  | grow _ le ih => exact ih.grow (Nat.add_le_add_left le _)
end Shared.CFormula
end

namespace Shared
variable {T D L : Type} [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D]
    [Fintype L] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def join (T : L → Sq Y) (A : L → Sq X) := ∑ i, T i ⊗ₖ A i

structure Tags (G : L → Sq Y) : Prop where
  sq : ∀ i, G i * G i = 1
  anti : ∀ i j, i ≠ j → G j * G i = -(G i * G j)
  sparse : ∀ i, Sparse (G i) 1

namespace Tags
variable {G : L → Sq Y}

omit [Fintype L] [DecidableEq X] in
theorem mixed (tags : Tags G) (i j : L) (A B : Sq X) (D : Sq Y)
    (comm : Commute D (G j)) (cross : i ≠ j → Commute A B) [DecidableEq L] :
    (D ⊗ₖ A) * ((1:Sq Y) ⊗ₖ B) - ((1:Sq Y) ⊗ₖ B) * (D ⊗ₖ A) +
    ((G i * D) ⊗ₖ A) * (G j ⊗ₖ B) + (G j ⊗ₖ B) * ((G i * D) ⊗ₖ A) =
    if j=i then (2:ℂ) • (D ⊗ₖ (A*B)) else 0 := by
  simp only [←Matrix.mul_kronecker_mul,one_mul,mul_one]
  rw [mul_assoc (G i),comm.eq,←mul_assoc (G i),←mul_assoc (G j)]
  by_cases e : j=i
  · subst j
    rw [ite_eq_left rfl,tags.sq,one_mul]
    ext u v
    simp [Matrix.smul_apply]
    ring
  · rw [ite_eq_right e,tags.anti _ _ (Ne.symm e),(cross (Ne.symm e)).eq,sub_self,zero_add]
    ext u v
    simp
omit [DecidableEq X] in
theorem ordered (tags : Tags G) (T : L → Sq Y) (A B : L → Sq X)
    (comm : ∀ i j, Commute (T i) (G j)) (cross : ∀ i j, i ≠ j → Commute (A i) (B j)) :
    join T (fun i => A i * B i) =
    (1/2:ℂ) • (join T A * join (fun _ => 1) B - join (fun _ => 1) B * join T A +
      join (fun i => G i * T i) A * join G B + join G B * join (fun i => G i * T i) A) := by
  classical
  let u := fun i => T i ⊗ₖ A i
  let v := fun i => (1:Sq Y) ⊗ₖ B i
  let a := fun i => (G i*T i) ⊗ₖ A i
  let b := fun i => G i ⊗ₖ B i
  have prod (x y : L → Sq (Y × X)) :
      (∑ i, x i) * (∑ i, y i) = ∑ i, ∑ j, x i * y j := by rw [sum_mul]; simp [mul_sum]
  have rev (x y : L → Sq (Y × X)) :
      (∑ i, y i) * (∑ i, x i) = ∑ i, ∑ j, y j * x i := by rw [prod,sum_comm]
  have h (i j : L) : u i * v j - v j * u i + a i * b j + b j * a i =
      if j=i then (2:ℂ) • (T i ⊗ₖ (A i * B j)) else 0 :=
    tags.mixed i j (A i) (B j) (T i) (comm i j) (cross i j)
  unfold join
  rw [prod u v,rev u v,prod a b,rev a b]
  simp_rw [←sum_sub_distrib,←sum_add_distrib,h]
  simp [smul_sum,smul_smul]
end Tags

def plain (Y : Type) [DecidableEq Y] (A : L → Sq X) :=
  join (fun _ => (1 : Sq Y)) A
omit [Fintype X] [DecidableEq X] in
theorem plain_eq (Y : Type) [DecidableEq Y] (A : L → Sq X) :
    plain Y A = (1:Sq Y) ⊗ₖ (∑ i, A i) := by
  unfold plain join
  ext
  simp [Matrix.sum_apply,mul_sum]
end Shared
end
end Sharp.Abel

-- Sharp.CTagStack
namespace Sharp
open Abel
open scoped Classical
open Finset
noncomputable section

variable {X Y Z : Type} {n m l : ℕ}

variable {τ σ : ℕ}
variable {ζ : ℂ}

theorem CBound.mul1 [Fintype Y] {A : Matrix X Y ℂ} {B : Matrix Y Z ℂ}
    [Fintype X] (ha : CBound ζ A τ) (hb : CBound ζ B σ) (sp : Abel.Sparse A 1) :
    CBound ζ (A * B) (τ+σ) := by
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
    exact CWeak.zero

namespace Abel
namespace Shared
variable {T D L : Type} [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D]
    [Fintype L] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable {ok : Sq (Y × X) → Prop}

def CFree (ζ : ℂ) (ok : Sq (Y × X) → Prop) (A : L → Sq X) (n τ : ℕ) :=
  ∀ T : L → Sq Y, (∀ i, Sparse (T i) 1) → (∀ i, CBound ζ (T i) 0) →
    CFormula ζ ok (join T A) n (n*τ)
omit [DecidableEq X] in
theorem hsplit {G T : L → Sq Y} (tags : Tags G)
    (gt : ∀ i, CBound ζ (G i) 0) (ts : ∀ i, Sparse (T i) 1)
    (tt : ∀ i, CBound ζ (T i) 0)
    (tg : ∀ i j, Commute (T i) (G j)) (A B : L → Sq X)
    (cross : ∀ i j, Commute (A i) (B j))
    (u : CFree ζ ok A n τ)
    (v : CFormula ζ ok (plain Y B) m (m*τ))
    (w : CFormula ζ ok (join G B) m (m*τ))
    (one : 1 ≤ τ) :
    CFormula ζ ok (join T (fun i => A i * B i)) (4*(n+m)+3) ((4*(n+m)+3)*τ) := by
  rw [tags.ordered T A B tg (fun i j _ => cross i j)]
  have e := u T ts tt
  have f := u (fun i => G i * T i) (fun i => (tags.sparse i).mul (ts i))
    (fun i => (gt i).mul1 (tt i) (tags.sparse i))
  unfold plain at v
  have half : CWeak ζ 1 (1/2) := CWeak.half
  apply (((((e.mul v).sub (v.mul e)).add (f.mul w)).add (w.mul f)).scale half).mono (by omega) |>.grow
  simp only [add_mul,mul_assoc]
  omega

abbrev Stack (D : Type) (n : ℕ) := Sharp.Shared.Stack D n

def signs (ι : L ↪ Fin n) (k : Option D) (i : L) : Sq (Stack D n) := cx (Sharp.Shared.signs ι k i)
omit [Fintype L] in
theorem signs_ok (ι : L ↪ Fin n) (k : Option D) : Tags (signs ι k) := by
  have h := Sharp.Shared.signs_ok ι k
  constructor
  · intro i
    rw [signs,←cx_mul,h.sq,cx_one]
  · intro i j ne
    rw [signs,signs,←cx_mul,←cx_mul,h.anti _ _ ne]
    ext; simp only [cx_apply, Matrix.neg_apply, Rat.cast_neg]
  · exact fun i => cx_sparse (h.sparse i)
omit [Fintype L] in
theorem separate (ι : L ↪ Fin n) {k l : Option D} (ne : k ≠ l) (i j : L) :
    Commute (signs ι k i) (signs ι l j) := by
  change _ * _ = _ * _
  rw [signs,signs,←cx_mul,←cx_mul,(Sharp.Shared.separate ι ne i j).eq]
omit [Fintype L] in
theorem signs_height (ι : L ↪ Fin n) (k : Option D) (i : L) :
    CBound ζ (signs ι k i) 0 :=
  fun x y => CWeak.rat (Sharp.Shared.signs_height ι k i x y)
end Shared
end Abel
end
end Sharp

-- Sharp.CTagGroups
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
open scoped Kronecker
variable {X Y : Type} {n m l : ℕ}

variable {τ : ℕ}
variable {ζ : ℂ}

namespace Shared
variable {T D L : Type} [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D]
    [Fintype L] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable {ok : Sq (Y × X) → Prop}

structure Groups (L D X : Type) [Fintype X] [DecidableEq D] where
  head : L → Sq X
  pieces : Finset D → L → Sq X
  left : ∀ i j s, Commute (head i) (pieces s j)
  separate : ∀ i j k s, Commute (pieces {k} i) (pieces s j)
  product : ∀ i k s, k ∉ s → pieces (insert k s) i = pieces {k} i * pieces s i

namespace Groups
variable (g : Groups L D X)

def run (i : L) := g.head i * g.pieces univ i

theorem step (m : ℕ) : 4*(3+20^m)+3 ≤ 20^(m+1) := by
  rw [pow_succ]
  have : 0 < (20:ℕ)^m := Nat.pow_pos (by decide)
  omega

structure CLeaves (ζ : ℂ) (ok : Sq (Y × X) → Prop) (τ : ℕ) : Prop where
  first : CFree ζ ok g.head 3 τ
  empty : CFree ζ ok (g.pieces ∅) 1 τ
  each : ∀ k, CFree ζ ok (g.pieces {k}) 3 τ
variable {g} {P : Sq (Stack D n × X) → Prop}

omit [DecidableEq X] in
theorem hcollect (h : g.CLeaves ζ P τ) (one : 1 ≤ τ) (ι : L ↪ Fin n) (s : Finset D)
    (T : L → Sq (Stack D n)) (ts : ∀ i, Sparse (T i) 1) (tt : ∀ i, CBound ζ (T i) 0)
    (tg : ∀ k ∈ s, ∀ i j, Commute (T i) (signs ι (some k) j)) :
    CFormula ζ P (join T (g.pieces s)) (20^s.card) (20^s.card*τ) := by
  induction s using Finset.induction_on generalizing T with
  | empty => simpa only [card_empty,pow_zero] using h.empty T ts tt
  | @insert k s ne ih =>
    have v : CFormula ζ P (plain (Stack D n) (g.pieces s)) (20^s.card) (20^s.card*τ) :=
      ih (fun _ => 1) (fun _ => Sparse.one) (fun _ => CBound.one) (fun _ _ _ _ => Commute.one_left _)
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
theorem hcombine (h : g.CLeaves ζ P τ) (one : 1 ≤ τ) (le : Fintype.card L ≤ n) :
    CFormula ζ P ((1:Sq (Stack D n)) ⊗ₖ (∑ i, g.run i)) (20^(Fintype.card D+1)) (20^(Fintype.card D+1)*τ) := by
  obtain ⟨ι⟩ : Nonempty (L ↪ Fin n) := Function.Embedding.nonempty_of_card_le
    (by rwa [Fintype.card_fin])
  have v : CFormula ζ P (plain (Stack D n) (g.pieces univ)) (20^(Fintype.card D)) (20^(Fintype.card D)*τ) := by
    rw [← card_univ]
    exact hcollect h one ι _ _ (fun _ => Sparse.one) (fun _ => CBound.one) (fun _ _ _ _ => Commute.one_left _)
  have w := hcollect h one ι univ (signs ι none) (signs_ok ι none).sparse (signs_height ι none)
    (fun _ _ => Shared.separate ι (by simp))
  rw [card_univ] at w
  rw [←plain_eq]
  exact ((Shared.hsplit (signs_ok ι none) (signs_height ι none) (fun _ => Sparse.one) (fun _ => CBound.one)
    (fun _ _ => Commute.one_left _) _ _ (fun i j => g.left i j _) h.first v w one).mono (step _)).grow (Nat.mul_le_mul_right _ (step _))
end Groups
end Shared
end
end Sharp.Abel
