import Submission.Sharp.UniformHigh
import Submission.Sharp.UniformZWave

set_option autoImplicit false

set_option maxRecDepth 7800
set_option synthInstance.maxSize 2600

/-! # Terms of the first ordered sum before mixing -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 440000
variable {ι : Type} {mode : Bool} {b : Bench mode ι}

variable {D I X : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    {x : Space b X} {r : Space b I} {s : Space b D}
    {S : ∀ i, Abel.Spectrum (X i)} {G : ∀ i, Abel.Tone (D i)}

variable {C W J T : ι → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (W i)] [∀ i, Fintype (J i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    {z : Space b C} {w : Space b W} {j : Space b J} {t : Space b T} {ρ : Tariff ι}

open Abel.Cell (Seat)
open Abel.Shared (Line)
variable {q : ι → ℕ} {h : b.PolyWord q} {a : ∀ i, J i → Line (S i) (G i) (q i)}
    {P : Matrices J C}

variable {Q : ι → Type} [∀ i, Fintype (Q i)] {u : Space b Q}
    {m e : ∀ i, J i → Finset (Fin (q i))} {wCap : Small b.size (fun i => Fintype.card Y ^ q i)}

open Abel.Shared (Program Low budget dense)
attribute [local irreducible] Abel.Shared.digit Abel.Shared.count Abel.Shared.rounds budget dense
  Abel.Shared.Branch.tags tower
variable {A B F : ι → Type} [∀ i, Fintype (A i)]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    {l : Space b A} {y : Space b B} {g : Space b F}
    {goal : ∀ i, J i → X i → ℂ} {next : ∀ i, A i → X i → ℂ}
    {p : ∀ i, Program (q i) 0 (S i) (G i) (goal i) (next i)}
    {head tail : Matrices A B}
    {cap : Small b.size fun i => 2^q i}
variable {se : ∀ i, F i → Seat (I i) (q i)} {V : Abel.Digit.Device Y U}
  {H₀ : Hall r s Y (fun i => budget Y (q i))}

namespace Prepared
variable (prep : Prepared h x s j l p)

include prep
omit [(i : ι) → DecidableEq (F i)] [∀ i, Fintype (A i)] in
theorem lowRun (F₀ : Feed ρ t H₀ (y.prod z) (letters h Y wCap) x S G)
    (o : Seats g r h se) (sg : Trit.Signed V)
    (P₀ : Lines j z P) (L₁ : Lines l y head) (L₂ : Lines l y tail)
    (cap : Small b.size fun i => 2^q i)
    (sz : ∀ i, g.n i ≤ 2^q i) (few : ∀ i, j.n i ≤ 2^(Abel.Shared.Branch.tags*q i)) :
    Built ρ t H₀ (y.prod z) (letters h Y wCap) x S
      (fun i => (p i).lowSum V (se i) (P i) (head i) (tail i)) (calls Y) := by
  let w := letters h Y wCap
  let a₀ := lowSpace h cap
  let b₀ := g.prod (j.prod a₀)
  let π := Func.fst g (j.prod a₀)
  let π₁ := (Func.snd g (j.prod a₀)).comp (Func.fst j a₀)
  let π₂ := (Func.snd g (j.prod a₀)).comp (Func.snd j a₀)
  have fit (i : ι) : b₀.n i * (w.n i * w.n i) ≤ budget Y (q i) := by
    rw [←b₀.card,←w.card]
    exact Abel.Shared.budget_normal ((g.card i).le.trans (sz i)) ((j.card i).le.trans (few i))
  let B₀ := Σ i, F i × J i × Low (q i)
  let z₁ (i : B₀) := i.2.2.1
  let z₂ (i : B₀) := i.2.2.2
  have token := π₁.get b₀.base Sigma.snd b₀.token
  obtain ⟨m,n⟩ := lowMasks (h:=draw b₀.base h)
    (cap:=(cap.reindex _).trans b₀.base.size) (v:=z₂) (π₂.get b₀.base _ b₀.token)
  obtain ⟨coef,tags⟩ := prep.low b₀.base z₂ m n
  obtain ⟨first,second⟩ := prep.ids b₀.base z₁ token z₂ m n
  have ids₁ : Func b₀ l (fun i t => (p i).first t.2.1 t.2.2) :=
    ⟨fun e u z => draw (b₀.select e u z) first⟩
  have ids₂ : Func b₀ l (fun i t => (p i).second t.2.1 t.2.2) :=
    ⟨fun e u z => draw (b₀.select e u z) second⟩
  have ctl : Lines b₀ (y.prod z)
      (fun i t => (p i).lowP (P i t.2.1) t.2.1 (head i) (tail i) t.2.2) :=
    (((L₁.pick ids₁).mul (L₂.pick ids₂)).kron (P₀.pick π₁)).scale
      (v:=fun i (t : F i × J i × Low (q i)) => (p i).alpha t.2.2) coef
  have go := F₀.normal (j:=b₀) (a:=fun i t => (p i).line t.2.1)
    (m:=fun i t => (p i).keep t.2.2) fit sg ctl (o.pick π) (prep.line b₀.base z₁ token) tags
  exact go.of_eq fun _ _ => by
    simp only [Fintype.sum_prod_type,Program.lowSum,Program.lowAt]
end Prepared
end
end Sharp.Uniform.Zed

/-! # Independent left and right copies of one recursive alphabet -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 180000
variable {ι : Type} {mode : Bool} {b : Bench mode ι}

open Abel.Shared (Tags kron_comm)
variable {A B : ι → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, DecidableEq (B i)] {l : Space b A} {y : Space b B}
    {g : Matrices A B}

def firstTag (g : Matrices A B) : Matrices A (fun i => B i × B i) :=
  fun i j => g i j ⊗ₖ (1:Abel.Sq (B i))

def secondTag (g : Matrices A B) : Matrices A (fun i => B i × B i) :=
  fun i j => (1:Abel.Sq (B i)) ⊗ₖ g i j
omit [(i : ι) → Fintype (A i)] in
theorem Lines.first (h : Lines l y g) : Lines l (y.prod y) (firstTag g) := h.kron Lines.one
omit [(i : ι) → Fintype (A i)] in
theorem Lines.second (h : Lines l y g) : Lines l (y.prod y) (secondTag g) := Lines.one.kron h
omit [(i : ι) → Fintype (A i)] in
theorem first_ok (h : ∀ i, Tags (g i)) (i : ι) : Tags (firstTag g i) := by
  constructor
  · intro j
    unfold firstTag
    rw [←Matrix.mul_kronecker_mul,(h i).sq,one_mul,Matrix.one_kronecker_one]
  · intro j k ne
    unfold firstTag
    rw [←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,(h i).anti j k ne]
    ext
    simp
  · exact fun j => ((h i).sparse j).kron Abel.Sparse.one
omit [(i : ι) → Fintype (A i)] in
theorem second_ok (h : ∀ i, Tags (g i)) (i : ι) : Tags (secondTag g i) := by
  constructor
  · intro j
    unfold secondTag
    rw [←Matrix.mul_kronecker_mul,(h i).sq,one_mul,Matrix.one_kronecker_one]
  · intro j k ne
    unfold secondTag
    rw [←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,(h i).anti j k ne]
    ext
    simp
  · exact fun j => Abel.Sparse.one.kron ((h i).sparse j)
omit [(i : ι) → Fintype (A i)] in
theorem paired (g : Matrices A B) (i : ι) (j k : A i) :
    Commute (secondTag g i j) (firstTag g i k) := kron_comm (.one_left _) (.one_right _)
end
end Sharp.Uniform.Zed

/-! # Extending one recursive result to both required matching calls -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 440000
variable {ι : Type} {mode : Bool} {b : Bench mode ι}

variable {D I X : ι → Type} [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {Y : Type} [Fintype Y] [DecidableEq Y]
    {x : Space b X} {r : Space b I} {s : Space b D} {S : ∀ i, Abel.Spectrum (X i)}
    {G : ∀ i, Abel.Tone (D i)}

variable {C W J T : ι → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (W i)] [∀ i, Fintype (J i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    {z : Space b C} {w : Space b W} {j : Space b J} {t : Space b T} {k : ι → ℕ} {ρ : Tariff ι}

open Abel.Shared (tag)

variable {H : Hall r s Y k}
open Abel.Cell (area)
open Abel.Shared (Line)
variable {q : ι → ℕ} {h : b.PolyWord q} {a : ∀ i, J i → Line (S i) (G i) (q i)}

open Abel.Shared (budget dense sumOf)
attribute [local irreducible] Abel.Shared.digit Abel.Shared.count Abel.Shared.rounds budget dense
  Abel.Shared.Branch.tags tower
variable {A B : ι → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    {y : Space b B} {next : ∀ i, A i → X i → ℂ} {head : Matrices A B}
    {cap : Small b.size fun i => 2^q i}

variable {d₀ W₀ : ι → ℕ}

open Abel.Shared.Program (counterpart)
omit [∀ i, DecidableEq (C i)] [∀ i, DecidableEq (W i)] in
theorem Built.wave {n : ℕ}
    {A : ∀ i, X i → Abel.Sq (Abel.Shared.Store (C i) (I i) (W i) Y (D i))}
    (a : Built ρ t H z w x S A n) :
    Wave x (H.store z w) (t.prod H.tags) ρ.d S A (fun i => n*ρ.price i) :=
  Copies.flatten (y:=H.tags) (x:=H.room z w x) (A:=fun i => (S i).lift (A i))
    a.cost.copies

namespace Wave
variable (v : Wave x y t d₀ S (fun i => sumOf (head i) (next i)) W₀)

include v
omit [∀ i, DecidableEq (B i)] in
theorem alongRight (z : Space b C) :
    Wave x (y.prod z) t d₀ S
      (fun i => sumOf (fun j => head i j ⊗ₖ (1 : Abel.Sq (C i))) (next i)) W₀ := by
  refine (v.right z).of_eq fun i ξ => ?_
  ext
  simp [sumOf,Matrix.sum_apply,sum_mul,mul_assoc]
omit [∀ i, DecidableEq (B i)] in
theorem alongLeft (z : Space b C) :
    Wave x (z.prod y) t d₀ S
      (fun i => sumOf (fun j => (1 : Abel.Sq (C i)) ⊗ₖ head i j) (next i)) W₀ := by
  refine (v.pad z).of_eq fun i ξ => ?_
  ext
  simp only [tag,sumOf,Matrix.sum_apply,Matrix.kroneckerMap_apply,
    Matrix.smul_apply,mul_sum,smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem pair (z : Space b C) (H : Hall r s Y k) (h : b.PolyWord q)
    (cap : Small b.size fun i => Fintype.card Y ^ q i) :
    Wave x (H.store ((y.prod y).prod z) (letters h Y cap)) (t.prod H.tags) d₀ S
      (fun i => counterpart (C i) (I i) Y (D i) (firstTag head i) (next i) (q i)) W₀ ∧
    Wave x (H.store ((y.prod y).prod z) (letters h Y cap)) (t.prod H.tags) d₀ S
      (fun i => counterpart (C i) (I i) Y (D i) (secondTag head i) (next i) (q i)) W₀ := by
  let area := H.area (letters h Y cap)
  exact ⟨(((v.alongRight y).alongRight z).pad area).expand H.tags,
    (((v.alongLeft y).alongRight z).pad area).expand H.tags⟩
end Wave
end
end Sharp.Uniform.Zed

/-! # Combining shared phases with two applications of the same child -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 440000
variable {ι : Type} {mode : Bool} {b : Bench mode ι}

open Abel.Cell (Grid)
variable {D I X : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    {x : Space b X} {r : Space b I} {s : Space b D}
    {S : ∀ i, Abel.Spectrum (X i)} {G : ∀ i, Abel.Tone (D i)}

variable {C W J T : ι → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (W i)] [∀ i, Fintype (J i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    {z : Space b C} {j : Space b J} {t : Space b T} {ρ : Tariff ι}

open Abel.Shared (atom tag)

open Abel.Cell (Seat area)
open Abel.Shared (Line)
variable {q : ι → ℕ} {h : b.PolyWord q} {a : ∀ i, J i → Line (S i) (G i) (q i)}
    {P : Matrices J C} {d : ∀ i, J i ↪ W i}

open Abel.Cell (Digits)
variable {wCap : Small b.size (fun i => Fintype.card Y ^ q i)}

open Abel.Shared (Program budget dense digit sumOf)
attribute [local irreducible] Abel.Shared.digit Abel.Shared.count Abel.Shared.rounds budget dense
  Abel.Shared.Branch.tags tower
variable {A B F : ι → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] {l : Space b A} {y : Space b B}
    {g : Space b F} {goal : ∀ i, J i → X i → ℂ} {next : ∀ i, A i → X i → ℂ}
    {p : ∀ i, Program (q i) 0 (S i) (G i) (goal i) (next i)} {head : Matrices A B}
    {cap : Small b.size fun i => 2^q i}

variable {se : ∀ i, F i → Seat (I i) (q i)} {V : Abel.Digit.Device Y U}
    {H₀ : Hall r s Y (fun i => budget Y (q i))} {W₀ : ι → ℕ}

def fee (Y : Type) [Fintype Y] := 4*calls Y + secondCost Y
def joined (Y : Type) [Fintype Y] (p d : ℕ) := fee Y * p + 6*d + 4
omit [∀ i, DecidableEq (F i)] in
theorem Prepared.merge (a₀ : Prepared h x s j l p)
    (F₀ : Feed ρ t H₀ ((y.prod y).prod z) (letters h Y wCap) x S G)
    (o : Seats g r h se) (sg : Trit.Signed V) (P₀ : Lines j z P)
    (data : Lines l y head) (tags : ∀ i, Abel.Shared.Tags (head i))
    (cap : Small b.size fun i => 2^q i)
    (mix : Small b.size (fun i => Fintype.card (Y ⊕ U) ^ q i))
    (small : 2^(dense*digit) * Fintype.card U ≤ Fintype.card Y)
    (sz : ∀ i, g.n i ≤ 2^q i) (few : ∀ i, j.n i ≤ 2^(Abel.Shared.Branch.tags*q i))
    (child : Wave x y t ρ.d S (fun i => sumOf (head i) (next i)) W₀) :
    Wave x (H₀.store ((y.prod y).prod z) (letters h Y wCap)) (t.prod H₀.tags) ρ.d S
      (fun i ξ => atom (tag (B i × B i) (sumOf (P i) (goal i) ξ))
        (∑ v, Abel.Shared.rise (area (se i v))) (1:Abel.Sq (Digits Y (q i)))
        (1:Abel.Sq (Grid (I i) Y (D i))))
      (fun i => joined Y (ρ.price i) (W₀ i)) := by
  have low := a₀.lowRun F₀ o sg P₀ data.first data.second cap sz few
  have high := a₀.highRun F₀ o sg P₀ mix small cap sz few
  obtain ⟨a,b⟩ := child.pair z H₀ h wCap
  have v := ((low.wave.average a).average b).add high.wave
  refine (v.mono ?_).of_eq (fun i => (p i).aggregate V (se i) (P i)
    (first_ok tags i) (second_ok tags i) (paired head i))
  intro i
  exact le_of_eq (by unfold joined fee; ring)
end
end Sharp.Uniform.Zed

/-! # Summing variable per-entry prices through the sharing recursion -/
namespace Sharp.Uniform.Zed.Share
open OAI.PowerSaving RAM Ty Bench
open Finset
open Abel.Shared

noncomputable section
set_option maxHeartbeats 340000

attribute [local irreducible] digit rounds count budget dense Branch.tags
  tower Zed.calls Zed.fee load
variable {α : Type} [Fintype α] [DecidableEq α] {C h k n q b a : ℕ}

def factor (α : Type) [Fintype α] := 512*(2*Zed.fee α + 16)
def series (q n : ℕ) := 2*65536^n + q*4096^n
def localFee (q b a k : ℕ) := 2*a*((widthAt q b k).sqrt+1)

def price (α : Type) [Fintype α] (q b a : ℕ) : ℕ → ℕ
  | 0 => 2
  | n+1 => factor α * (a*unitRoot q b) * series q n

theorem local_pos (pos : 1 ≤ a) : 1 ≤ localFee q b a k :=
  Nat.mul_pos (Nat.mul_pos (by decide) pos) (Nat.succ_pos _)

theorem step (n : ℕ) :
    65536^(n+1) + 4096*series q n ≤ series q (n+1) := by
  simp only [series,pow_succ]
  rw [←Nat.mul_assoc q (4096^n) 4096]
  omega

theorem series_le (h : 1 ≤ q) : series q (rounds q) ≤ 3*65536^(rounds q) := by
  have a : q * 4096^(rounds q) ≤ 65536^(rounds q) := by
    apply (Nat.mul_le_mul_right _ (rounds_two h)).trans
    rw [←mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  rw [series]
  omega
omit [DecidableEq α] in
theorem increment {u d p : ℕ} (pos : 1 ≤ u) (le : p ≤ 2*u) :
    2*(256*Zed.joined α p d) ≤ factor α*u + 4096*d := by
  have h := Nat.mul_le_mul_left (Zed.fee α) le
  unfold Zed.joined factor
  linarith only [h,pos,Nat.zero_le d]
omit [DecidableEq α] in
theorem charge (qpos : 1 ≤ q) (apos : 1 ≤ a) (n : ℕ) :
    2*(256*Zed.joined α (localFee q b a (reps q n)) (price α q b a n)) ≤
      price α q b a (n+1) := by
  let u := a*unitRoot q b
  have hu : 1 ≤ u := Nat.mul_pos apos (Nat.succ_pos _)
  cases n with
  | zero =>
    have l : localFee q b a (reps q 0) ≤ 2*(u*q) := by
      rw [localFee,reps]
      unfold u
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2*a) (last_width (b:=b) qpos)
    have p := Nat.mul_le_mul_left (Zed.fee α) l
    have g := Nat.mul_pos hu qpos
    rw [price,price,series,pow_zero,pow_zero,mul_one,mul_one]
    change 2*(256*Zed.joined α _ 2) ≤ factor α*u*(2+q)
    unfold Zed.joined factor
    linarith only [p,g,hu,Nat.zero_le (Zed.fee α*u)]
  | succ n =>
    have l : localFee q b a (reps q (n+1)) ≤ 2*(u*65536^(n+1)) := by
      rw [localFee,reps]
      unfold u
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2*a) (root_width q b (n+1))
    refine (increment (Nat.mul_pos hu (by positivity)) l).trans ?_
    rw [price,price]
    exact le_trans (le_of_eq (by unfold u; ring))
      (Nat.mul_le_mul_left (factor α*(a*unitRoot q b)) (step (q:=q) n))
omit [DecidableEq α] in
theorem final (hp : 1 ≤ q) (hb : 1 ≤ b) (k : 12*factor α ≤ C) :
    2*price α q b a (rounds q + 1) ≤ C*a*((Abel.Shared.width q b 0).sqrt+1) := by
  have e : Abel.Shared.width q b 0 = widthAt q b (digit^(rounds q)) := by
    rw [Abel.Shared.width,count_top,widthAt]
  rw [e,price]
  calc
    _ ≤ 2*(factor α*(a*unitRoot q b)*(3*65536^(rounds q))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (series_le hp))
    _ = 6*factor α*a*(unitRoot q b * 65536^(rounds q)) := by ring
    _ ≤ 6*factor α*a*(2*((widthAt q b (digit^(rounds q))).sqrt+1)) :=
      Nat.mul_le_mul_left _ (width_back hp hb _)
    _ = 12*factor α*a*((widthAt q b (digit^(rounds q))).sqrt+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ k)
omit [DecidableEq α] in
theorem price_le (l : n ≤ rounds q+1) (pos : 1 ≤ a) :
    price α q b a n ≤ price α q b a (rounds q+1) := by
  cases n with
  | zero =>
    rw [price,price]
    have h : 1 ≤ a*unitRoot q b := Nat.mul_pos pos (Nat.succ_pos _)
    have f : 1 ≤ factor α := by unfold factor; omega
    exact (show 2 ≤ series q (rounds q) by
      have : 0 < (65536:ℕ)^rounds q := by positivity
      unfold series; omega).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos f h))
  | succ n =>
    rw [price,price,series,series]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))
end
end Sharp.Uniform.Zed.Share

/-! # A variable reserve for all sharing levels -/
namespace Sharp.Uniform.Zed.Share
open OAI.PowerSaving RAM Ty Bench
open Finset
open Abel.Shared

noncomputable section
set_option maxHeartbeats 340000

attribute [local irreducible] digit rounds count budget dense Branch.tags
  tower Zed.calls Zed.fee load
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {C h k n q b a : ℕ}

structure Large (α β : Type) [Fintype α] [Fintype β] (h : ℕ) : Prop where
  base : 100 ≤ h
  fixed : symbols α + 5 ≤ h
  slope : 3*(Fintype.card α+1) ≤ h
  load : Abel.Shared.load α + 2 ≤ h
  letters : Fintype.card (α ⊕ β) ≤ h

def stages (h : ℕ) := 2*h+8
def spare (h q : ℕ) := 2^(stages h * q)
def broad (h q : ℕ) := 2^((h+3)*q)

def buffer (α : Type) [Fintype α] (q b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (n+1)*Abel.Shared.fixed α q + Abel.Shared.slope α q b*(q+2*digit^n)

def slots (α : Type) [Fintype α] (h q b t n : ℕ) :=
  t * 2^(spare h q + buffer α q b n)
omit [DecidableEq α] in
theorem buffer_step (n : ℕ) :
    buffer α q b n + (Abel.Shared.fixed α q + slope α q b*reps q n) ≤
      buffer α q b (n+1) := by
  cases n with
  | zero =>
    rw [buffer,reps,buffer,zero_add,zero_add,one_mul]
    exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
  | succ n =>
    rw [buffer,reps,buffer]
    have t : 2*digit^n ≤ digit^(n+1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (by unfold digit;decide)
    have y := Nat.mul_le_mul_left (slope α q b) t
    linarith only [y]
omit [DecidableEq α] in
theorem buffer_mono : Monotone (buffer α q b) :=
  monotone_nat_of_le_succ fun n => (Nat.le_add_right ..).trans (buffer_step n)
omit [DecidableEq α] in
theorem slots_mono {t : ℕ} : Monotone (slots α h q b t) :=
  fun _ _ l => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_left (buffer_mono l) _))
omit [DecidableEq α] in
theorem slots_step {t : ℕ} (n : ℕ) :
    slots α h q b t n * 2^(Abel.Shared.fixed α q + slope α q b*reps q n) ≤
      slots α h q b t (n+1) := by
  rw [slots,slots,Nat.mul_assoc,←pow_add,Nat.add_assoc]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_left (buffer_step n) _))
omit [DecidableEq α] [DecidableEq β] in
theorem top (g : Large α β h) (l : h ≤ q) :
    buffer α q b (rounds q + 1) ≤ 2^(h*q) + h * Abel.Shared.width q b 0 := by
  have a := g.slope
  have p : 8 ≤ q := by have := g.base; omega
  rw [buffer]
  exact Nat.add_le_add (labels_size p (by omega) (g.fixed.trans l) g.load)
    (field_size (by omega) g.slope)
omit [DecidableEq α] [DecidableEq β] in
theorem slots_top {t : ℕ} (g : Large α β h) (l : h ≤ q) (m : stages h + 1 ≤ C) :
    slots α h q b t (rounds q+1) ≤ t*reserve C q b := by
  have p : 1 ≤ q := by have := g.base;omega
  have k : h ≤ stages h := by unfold stages; omega
  have u : h ≤ C := by omega
  have y : spare h q + 2^(h*q) ≤ 2^(C*q) := by
    apply (Nat.add_le_add le_rfl (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right q k))).trans
    rw [spare,←two_mul,←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by
      have e := Nat.mul_le_mul_right q m
      rw [Nat.succ_mul] at e
      omega)
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  have v := Nat.mul_le_mul_right (Abel.Shared.width q b 0) u
  have r := top (b:=b) g l
  omega
end
end Sharp.Uniform.Zed.Share

/-! # Absorbing setup for direct and ordinary sparse evaluation -/
namespace Sharp.Uniform.Zed.Share
open OAI.PowerSaving RAM Ty Bench
open Finset
open Abel.Shared
open Pro9.B10.Q64 (Y)
noncomputable section
set_option maxHeartbeats 340000

attribute [local irreducible] digit rounds count budget dense Branch.tags
  tower Zed.calls Zed.fee load
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {C h k n q b a : ℕ}

open Pro9.B10.Q64

theorem radix (u : 1 ≤ q) (n : ℕ) : 1 ≤ reps q n := by
  cases n with
  | zero => exact u
  | succ n => rw [reps]; exact Nat.one_le_pow _ _ (by unfold digit; decide)

theorem local_width (u : 1 ≤ q) (v : 1 ≤ k) : b ≤ widthAt q b k :=
  (Nat.le_mul_of_pos_left _ v).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos u u))
omit [DecidableEq α] [DecidableEq β] in
theorem local_large (g : Large α β h) (l : h ≤ q) (e : stages h + 1 ≤ C)
    (w : 2^(C*q) ≤ b) (u : 1 ≤ k) (p : 1 ≤ a) :
    2*budget α q ≤ localFee q b a k := by
  have m : 1 ≤ q := by have := g.base; omega
  apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide : 0 < (2:ℕ)) p))
  apply le_trans _ (Nat.le_succ _)
  apply Nat.le_sqrt.mpr
  apply le_trans _ (w.trans (local_width m u))
  rw [budget,←pow_succ',←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have f : 2*load α + 2 ≤ C := by have := g.load; unfold stages at e; omega
  have v := Nat.mul_le_mul_right q f
  rw [Nat.add_mul,Nat.mul_assoc] at v
  omega
omit [DecidableEq α] [DecidableEq β] in
theorem logarithm (g : Large α β h) (l : h ≤ q) :
    Y (budget α q * budget α q) ≤ q^3 := by
  rw [budget,←pow_add,Y,logK,Nat.log2_two_pow]
  have p := g.load
  have a := Nat.mul_le_mul_right q (by omega : load α ≤ q)
  have b := Nat.mul_le_mul_left (q*q) (by have := g.base;omega : 3 ≤ q)
  have m : 1 ≤ q := by have := g.base;omega
  have v := Nat.mul_pos m m
  rw [pow_succ,pow_two]
  omega
omit [DecidableEq α] [DecidableEq β] in
set_option exponentiation.threshold 280 in
theorem local_small (g : Large α β h) (l : h ≤ q) (e : 280 ≤ C)
    (w : q^C ≤ b) (u : 1 ≤ k) (p : 1 ≤ a) :
    8128*starCost (budget α q) ≤ localFee q b a k := by
  have z : 100 ≤ q := g.base.trans l
  have m : 1 ≤ q := by omega
  apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide : 0 < (2:ℕ)) p))
  apply le_trans _ (Nat.le_succ _)
  have c : 8128 ≤ q^2 := (show 8128 ≤ (100:ℕ)^2 by decide).trans (Nat.pow_le_pow_left z 2)
  apply (Nat.mul_le_mul c (Nat.pow_le_pow_left (logarithm g l) 46)).trans
  apply Nat.le_sqrt.mpr
  rw [←pow_mul,←pow_add,←pow_add]
  exact (Nat.pow_le_pow_right m e).trans (w.trans (local_width m u))
omit [DecidableEq α] [DecidableEq β] in
theorem bag (g : Large α β h) (l : h ≤ q) :
    matchBits (budget α q) (broad h q) ≤ spare h q := by
  have z := g.base.trans l
  have a : budget α q ≤ 2^(h*q) := by
    rw [budget]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right q (by have := g.load;omega))
  have b : budget α q ≤ broad h q :=
    a.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
  have c : 1 ≤ broad h q := Nat.one_le_pow _ _ (by decide)
  have m : budget α q + 3 + (budget α q + (broad h q+1)) ≤ 2^3 * broad h q := by omega
  rw [matchBits,Stars.extra]
  apply (Nat.mul_le_mul m a).trans
  rw [broad,spare,stages,←pow_add,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.add_mul (2*h),Nat.add_mul,Nat.mul_assoc]
  omega
end
end Sharp.Uniform.Zed.Share
