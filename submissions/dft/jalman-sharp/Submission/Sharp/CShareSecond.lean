import Submission.Sharp.CShareMix

set_option autoImplicit false

set_option maxHeartbeats 1300000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 2048

/-! # Only matching labels survive a round trip through packed digits -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X J W : Type} {b d : ℕ}
variable {C M A : Type} [Fintype C] [DecidableEq C] [Fintype M] [DecidableEq M]
  [Fintype W] [DecidableEq W] [Fintype A] [DecidableEq A] [Fintype J]

theorem match_sum [Fintype X] (a b : J → Sq X)
    (h : ∀ i j, i ≠ j → a i * b j = 0) :
    (∑ i, a i) * (∑ j, b j) = ∑ i, a i * b i := by
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,sum_eq_single_of_mem i (mem_univ _)]
  exact fun j _ ne => h i j ne.symm

def core (d : J ↪ W) (P : J → Sq C) (F : J → Sq M) (B : J → Sq A) :=
  ∑ i, atom (P i) (F i) (pin (d i) (d i)) (B i)
omit [DecidableEq C] [DecidableEq M] [DecidableEq A] in
theorem core_mul (d : J ↪ W) (P Q : J → Sq C) (F G : J → Sq M) (B D : J → Sq A) :
    core d P F B * core d Q G D =
    core d (fun j => P j * Q j) (fun j => F j * G j) (fun j => B j * D j) := by
  unfold core
  rw [match_sum]
  · simp only [atom_mul,pin_mul]
  · intro i j ne
    rw [atom_mul,pin_zero _ _ _ _ (d.injective.ne ne)]
    simp [atom]

def readout (C : Type) [DecidableEq C] (d : J ↪ W) (E : J → Sq M)
    (B : J → W → Sq A) :=
  ∑ i, ∑ u, atom (1:Sq C) (E i) (pin u (d i)) (B i u)

def writein (C : Type) [DecidableEq C] (d : J ↪ W) (E : J → Sq M)
    (B : J → W → Sq A) :=
  ∑ i, ∑ u, atom (1:Sq C) (E i) (pin (d i) u) (B i u)
omit [DecidableEq M] [DecidableEq A] in
theorem read_core (d : J ↪ W) (P : J → Sq C) (E F : J → Sq M)
    (B : J → W → Sq A) (D : J → Sq A) :
    readout C d E B * core d P F D =
      ∑ i, ∑ u, atom (P i) (E i * F i) (pin u (d i)) (B i u * D i) := by
  unfold readout core
  rw [match_sum]
  · simp only [sum_mul,atom_mul,one_mul,pin_mul]
  · intro i j ne
    rw [sum_mul]
    refine sum_eq_zero fun u _ => ?_
    rw [atom_mul,pin_zero _ _ _ _ (d.injective.ne ne)]
    simp [atom]
omit [DecidableEq M] in
theorem matched (d : J ↪ W) (P : J → Sq C) (E F : J → Sq M)
    (B D : J → W → Sq A) (s : J → ℂ) (e : ∀ j, E j * F j * E j = E j) :
    readout C d E B * core d P F (fun j => s j • (1:Sq A)) * writein C d E D =
      ∑ i, ∑ u, ∑ v, atom (s i • P i) (E i) (pin u v) (B i u * D i v) := by
  rw [read_core,writein,match_sum]
  · simp only [sum_mul,mul_sum,atom_mul,mul_one,pin_mul,e,Matrix.mul_smul,
      atom_transfer]
    exact sum_congr rfl fun _ _ => sum_comm
  · intro i j ne
    rw [sum_mul]
    refine sum_eq_zero fun u _ => ?_
    rw [mul_sum]
    refine sum_eq_zero fun v _ => ?_
    rw [atom_mul,pin_zero _ _ _ _ (d.injective.ne ne)]
    simp [atom]
end
end Sharp.Abel.Shared

/-! # One common cell transform on all packed labels -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y I J W U : Type} {n p q k d m : ℕ}
open Sharp.Walsh Sharp.Abel.Cell
variable {C D R : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] [Fintype W] [DecidableEq W]
    [Fintype R] [DecidableEq R] [AddCommGroup D] [Fintype D] [DecidableEq D] {G : Tone D}
    {S : Spectrum X} {Z₀ : X → Sq C} {V : Digit.Device Y R} {ζ : ℂ} {τ σ : ℕ}

variable {T : Type} [Fintype T] [DecidableEq T] {f : Flag T} {h : ℕ}

def spread (t : Seat I q) (a : Line S G q) := scatter t a (fun _ => Pair.blank S G)

theorem triple_grid (V : Digit.Device Y R) (u v : Y) (e : V.A u v = 1)
    (t : Seat I q) (a : Line S G q) (ξ : X) :
    moves V (fun _ => (none,some u)) (spread t a) ξ *
    moves V (fun _ => (some u,some v)) (spread t a) ξ *
    moves V (fun _ => (some v,none)) (spread t a) ξ =
      Line.value a ξ • (1:Sq (Grid I Y D)) := by
  have h : (∏ i, (spread t a i).value ξ) = Line.value a ξ := by
    rw [Line.value,← prod_scatter t]
    refine prod_congr rfl fun i _ => ?_
    by_cases g : i ∈ area t
    · obtain ⟨j,_,rfl⟩ := mem_image.mp g
      simp [spread]
    · simp [spread,scatter_out t _ _ g]
  rw [moves,moves,moves,tensor_mul,tensor_mul]
  simp only [triple V G _ _ e]
  rw [tensor_smul,tensor_one,←h]
  rfl

def beat (V : Digit.Device Y R) (d : J ↪ W) (P : J → Sq C) (E : J → Sq (Bits I))
    (t : J → Seat I q) (a : J → Line S G q) (k : Kind Y) (ξ : X) :=
  core d P E (fun j => moves V (fun _ => k) (spread (t j) (a j)) ξ)

theorem beat_work (l : Permit ζ f (Stack (Kind Y) n) I W Y S Z₀ G m τ n h p σ)
    (V : Digit.Device Y R) (d : J ↪ W) (small : Fintype.card J ≤ n)
    (P : J → Sq C) (E : J → Sq (Bits I))
    (sp : ∀ j, Sparse (P j) 1) (se : ∀ j, Sparse (E j) 1)
    (pb : ∀ j, CBound ζ (P j) h) (eb : ∀ j, CBound ζ (E j) 0)
    (comm : ∀ j ξ, Commute (P j) (Z₀ ξ))
    (t : J → Seat I q) (a : J → Line S G q) (k : Kind Y) :
    work ζ f S Z₀ n p σ (beat V d P E t a k) 3 := by
  let U (j : J) : Channel ζ S Z₀ G I W h := {
    P := P j
    E := E j
    d := pin (d j) (d j)
    a := spread (t j) (a j)
    ps := sp j
    es := se j
    ds := pin_one _ _
    pb := pb j
    eb := eb j
    db := pin_bound _ _
    comm := comm j }
  apply (channel l small (fun _ => 1) U (fun _ => .one) (fun _ => .one) V k).of_eq
  refine (plain_eq _ _).trans ?_
  rw [←S.lift_sum]
  rfl

theorem middle_work (l : Permit ζ f (Stack (Kind Y) n) I W Y S Z₀ G m τ n h p σ)
    (V : Digit.Device Y R) (d : J ↪ W) (small : Fintype.card J ≤ n)
    (P : J → Sq C) (sp : ∀ j, Sparse (P j) 1)
    (pb : ∀ j, CBound ζ (P j) h) (comm : ∀ j ξ, Commute (P j) (Z₀ ξ))
    (t : J → Seat I q) (a : J → Line S G q) :
    work ζ f S Z₀ n p σ (fun ξ =>
      core d P (fun j => flip (area (t j)))
        (fun j => Line.value (a j) ξ • (1 : Sq (Grid I Y D)))) 9 := by
  obtain ⟨u,v,ne,edge⟩ := V.edge
  have e := V.orient u v ne edge
  have p1 := beat_work l V d small P (fun j => flip (area (t j)))
    sp (fun _ => flip_sparse _) pb (fun _ => flip_height _) comm t a (none,some u)
  have p2 (k : Kind Y) := beat_work l V d small (fun _ => (1:Sq C)) (fun _ => 1)
    (fun _ => .one) (fun _ => .one) (fun _ => .one) (fun _ => .one)
    (fun _ _ => .one_left _) t a k
  apply ((p1.mul (p2 (some u,some v))).mul (p2 (some v,none))).of_eq
  intro ξ
  simp only [beat,core_mul,mul_one,triple_grid V _ _ e]
end
end Sharp.Abel.Shared

/-! # Routed sums for the ordinary and erased slots -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y I J : Type} {n p q d m : ℕ}
open Sharp.Walsh Sharp.Abel.Cell
variable {C D R : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] [Fintype R] [DecidableEq R]
    [AddCommGroup D] [Fintype D] [DecidableEq D] {G : Tone D} {S : Spectrum X} {Z₀ : X → Sq C}
    {V : Digit.Device Y R} {ζ : ℂ} {τ σ : ℕ}

variable {T : Type} [Fintype T] [DecidableEq T] {f : Flag T} {h : ℕ}

abbrev Plate (C I Y D : Type) (q : ℕ) := Store C I (Digits Y q) Y D

def panel (t : Seat I q) (P : Sq C)
    (A : Digits Y q → Digits Y q → Sq (Grid I Y D)) : Sq (Plate C I Y D q) :=
  ∑ u, ∑ v, atom P (rise (area t)) (pin u v) (A u v)

theorem normal_work
    (l : Permit ζ f (Stack (Kind Y) n) I (Digits Y q) Y S Z₀ G m τ n h p σ)
    (small : Fintype.card J * (Fintype.card (Digits Y q) * Fintype.card (Digits Y q)) ≤ n)
    (r : q * Block.price R ≤ h) (V : Digit.Device Y R)
    (P : J → Sq C) (sp : ∀ j, Sparse (P j) 1) (pb : ∀ j, CBound ζ (P j) h)
    (comm : ∀ j ξ, Commute (P j) (Z₀ ξ))
    (t : J → Seat I q) (a : J → Line S G q) (c : J → Finset (Fin q)) :
    work ζ f S Z₀ n p σ (fun ξ =>
      ∑ j, panel (t j) (P j) (packet (t j) V (a j) ξ ∅ (c j))) (repeats Y) := by

  have sm : Fintype.card (J × Digits Y q × Digits Y q) ≤ n := by
    simpa only [Fintype.card_prod] using small
  have v := routes l sm r V (fun i => P i.1) (fun _ => sp _) (fun _ => pb _)
    (fun _ => comm _) (fun i => t i.1) (fun i => a i.1)
    (fun i => i.2.1) (fun i => i.2.2) (fun i => Block.normal V (c i.1))
    (fun i => i.2.1) (fun i => i.2.2) (fun _ _ => Block.normal_bound _ _ _ _ _ _)
  exact v.of_eq fun ξ => by simp only [Fintype.sum_prod_type,panel,packet_plain]

def leftSide (t : Seat I q) (V : Digit.Device Y R) (a : Line S G q) (ξ : X)
    (e : Finset (Fin q)) (r : Fin q → Y ⊕ R) :=
  fun u => route t V a ξ (Block.left V e) u r

def rightSide (t : Seat I q) (V : Digit.Device Y R) (a : Line S G q) (ξ : X)
    (e c : Finset (Fin q)) (r : Fin q → Y ⊕ R) :=
  fun v => route t V a ξ (Block.right V e c) r v

theorem edged_work
    (l : Permit ζ f (Stack (Kind Y) n) I (Digits Y q) Y S Z₀ G m τ n h p σ)
    (small : Fintype.card J * Fintype.card (Digits Y q) ≤ n)
    (r : q * Block.price R ≤ h) (V : Digit.Device Y R)
    (d : J ↪ Digits Y q) (t : J → Seat I q) (a : J → Line S G q)
    (e c : J → Finset (Fin q)) (w : J → Fin q → Y ⊕ R) :
    work ζ f S Z₀ n p σ (fun ξ =>
      readout C d (fun j => rise (area (t j)))
        (fun j => leftSide (t j) V (a j) ξ (e j) (w j))) (repeats Y) ∧
    work ζ f S Z₀ n p σ (fun ξ =>
      writein C d (fun j => rise (area (t j)))
        (fun j => rightSide (t j) V (a j) ξ (e j) (c j) (w j))) (repeats Y) := by
  have sm : Fintype.card (J × Digits Y q) ≤ n := by
    simpa only [Fintype.card_prod] using small
  constructor
  · have v := routes l sm r V (fun _ => 1) (fun _ => .one) (fun _ => .one)
      (fun _ _ => .one_left _) (fun i => t i.1) (fun i => a i.1)
      (fun i => i.2) (fun i => d i.1) (fun i => Block.left V (e i.1))
      (fun i => i.2) (fun i => w i.1) (fun _ _ => Block.left_bound _ _ _ _ _ _)
    exact v.of_eq fun ξ => by rw [Fintype.sum_prod_type];rfl

  · have v := routes l sm r V (fun _ => 1) (fun _ => .one) (fun _ => .one)
      (fun _ _ => .one_left _) (fun i => t i.1) (fun i => a i.1)
      (fun i => d i.1) (fun i => i.2) (fun i => Block.right V (e i.1) (c i.1))
      (fun i => w i.1) (fun i => i.2) (fun _ _ => Block.right_bound _ _ _ _ _ _ _)
    exact v.of_eq fun ξ => by rw [Fintype.sum_prod_type];rfl
end
end Sharp.Abel.Shared

/-! # The second calculation via a packing of erased digits -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y I J L : Type} {n p q d m : ℕ}
open Sharp.Walsh Sharp.Abel.Cell
variable {C D R : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] [Fintype R] [DecidableEq R]
    [AddCommGroup D] [Fintype D] [DecidableEq D] {G : Tone D} {S : Spectrum X} {Z₀ : X → Sq C}
    {V : Digit.Device Y R} {ζ : ℂ} {τ σ : ℕ}

variable {T : Type} [Fintype T] [DecidableEq T] {f : Flag T} {h : ℕ}

def secondCost (Y : Type) [Fintype Y] := repeats Y + 9 + repeats Y

theorem second_work
    (l : Permit ζ f (Stack (Kind Y) n) I (Digits Y q) Y S Z₀ G m τ n h p σ)
    (single : Fintype.card (Digits Y q) ≤ n)
    (sq : Fintype.card (Digits Y q) * Fintype.card (Digits Y q) ≤ n)
    (r : q * Block.price R ≤ h) (V : Digit.Device Y R)
    (P : J → Sq C) (sp : ∀ j, Sparse (P j) 1) (pb : ∀ j, CBound ζ (P j) h)
    (comm : ∀ j ξ, Commute (P j) (Z₀ ξ))
    (t : J → Seat I q) (a v : J → Line S G q)
    (e c : J → Finset (Fin q)) (d : (Σ j, Mid Y R (e j)) ↪ Digits Y q) :
    work ζ f S Z₀ n p σ (fun ξ =>
      ∑ j, panel (t j) (Line.value (v j) ξ • P j)
        (packet (t j) V (a j) ξ (e j) (c j))) (secondCost Y) := by

  have sz := Fintype.card_le_of_embedding d
  obtain ⟨L,B⟩ := edged_work l ((Nat.mul_le_mul_right _ sz).trans sq) r V d
    (fun i => t i.1) (fun i => a i.1) (fun i => e i.1) (fun i => c i.1) (fun i => i.2.val)
  have M := middle_work l V d (sz.trans single) (fun i => P i.1) (fun _ => sp _)
    (fun _ => pb _) (fun _ => comm _) (fun i => t i.1) (fun i => v i.1)
  apply ((L.mul M).mul B).of_eq
  intro ξ
  rw [matched d _ (fun i => rise (area (t i.1))) (fun i => flip (area (t i.1))) _ _ (fun i => Line.value (v i.1) ξ) (fun _ => rise_flip _),
    Fintype.sum_sigma]
  apply sum_congr rfl
  intro j _
  rw [sum_comm,panel]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  dsimp only [leftSide,rightSide]
  rw [←atom_sum,packed_packet]
end
end Sharp.Abel.Shared
