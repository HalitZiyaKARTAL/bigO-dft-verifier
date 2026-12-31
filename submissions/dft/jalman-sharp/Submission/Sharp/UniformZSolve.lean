import Submission.Sharp.SchedulePanels
import Submission.Sharp.UniformZRate
import Submission.Sharp.PRowsFlatten

set_option autoImplicit false

set_option maxRecDepth 7800

/-! # Generating marker placements with extraction loss at most 256 -/
namespace Sharp.Uniform.RosterBuild
open OAI.PowerSaving RAM Ty Bench
open Finset
open Cluster Marker Majority Shared
open TinySearch (At)
noncomputable section
set_option maxHeartbeats 1500000
variable {ι κ μ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {g : μ → κ} {n : ι → ℕ}

def Tight {n : ℕ} (F : Strips n) : Prop :=
  Fintype.card (Grid n Bit) ≤ 256 * (Draw.survivors Bit F).card

theorem tight_exists {n : ℕ} (pos : 1 ≤ n) : ∃ F : Strips n, Tight F := by
  let _ : Nonempty (Choice n) := ⟨id⟩
  have ok := (Draw.independent_bound pos).mono (show Fintype.card Bit ≤ 4 by
    rw [ZMod.card]; decide)
  have s := Draw.choose_draws Bit ok
  simp only [ZMod.card,id_eq] at s
  obtain ⟨F,e⟩ := s
  refine ⟨F,?_⟩
  have _np := Nat.two_pow_pos n
  have few : 128 * (rounds n - 1) ≤ 2^n := by unfold rounds Draw.draws; omega
  have many : 2^n ≤ 128 * rounds n := by unfold rounds Draw.draws; omega
  have raw : 2^n * (∑ i : Fin (rounds n), (Draw.cylinder (0:Bit) (Draw.sites (F i))).card) =
      rounds n * Fintype.card (Grid n Bit) := by
    have y (i : Fin (rounds n)) : 2^n * (Draw.cylinder (0:Bit) (Draw.sites (F i))).card =
        Fintype.card (Grid n Bit) := by
      simpa [ZMod.card] using Draw.cylinder_count (0:Bit) (Draw.sites (F i))
    rw [mul_sum]
    simp only [y,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Draw.convert_tight (Nat.two_pow_pos n) few many e raw (Draw.losses Bit F)

theorem find_tight (s : Size b n) :
    ∃ F : ∀ i, Strips (n i), At s.lists F ∧ ∀ i, Tight (F i) := by
  refine TinySearch.pick (P:=fun _ F => Tight F) ?_ fun i => tight_exists (s.pos i)
  constructor
  intro κ c f e F v
  have w : At (s.via e).lists F := ⟨v⟩
  have mask := survives_mask w
  have size := (s.via e).grid.size.congr fun i => ((s.via e).grid.card i).symm
  exact Decides.le size ((WordIn.wc 256).mul mask.card)

theorem tight_family (s : Size b n) :
    ∃ a : Panels s, ∀ i, Fintype.card (Grid (n i) Bit) ≤ 256*Fintype.card (a.family i).Source := by
  obtain ⟨F,h,e⟩ := find_tight s
  have g (i : ι) : Mass (F i) :=
    (e i).trans (Nat.mul_le_mul_right _ (by decide : 256 ≤ (10000:ℕ)))
  refine ⟨{family := fun i => panels (s.pos i) (g i)
           source := Pred.sub (survives_mask h)
           src := Pred.forget (survives_mask h)
           dst := target_func h
           ids := Pred.sub (id_mask h)
           choice := fun _ => Subtype.val
           read := Pred.forget (id_mask h)
           placement := fun _ _ => rfl},?_⟩
  intro i
  change Fintype.card (Grid (n i) Bit) ≤ 256*Fintype.card (Draw.survivors Bit (F i))
  rw [Fintype.card_coe]
  exact e _

theorem Panels.seats {s : Size b n} (a : Panels s) :
    Zed.Seats a.ids s.plane s.word (fun i => Abel.Shared.seats (a.family i)) := by
  constructor
  intro κ c f e p z
  let r := e.next a.ids.base
  let g := s.via r
  have pos : c.PolyWord (fun i => (p i).val) := z
  have w := a.read.get r (fun i => (f i).2) (draw e a.ids.token)
  have v := Space.read (x:=g.row) (y:=g.row) (cap:=g.lines)
    (v:=fun i => a.choice (f i).1 (f i).2) (u:=p) w pos
  refine (Space.pair (x:=g.row) (y:=g.row) (u:=p) pos v).congr fun i => ?_
  change g.plane.rank i (p i,a.choice (f i).1 (f i).2 (p i)) =
    g.plane.rank i (Abel.Shared.seats (a.family (f i).1) (f i).2 (p i))
  rw [Abel.Shared.seats,a.placement]
  have eq : Marker.line (s.pos (f i).1) (p i).val = p i :=
    Fin.ext (Nat.mod_eq_of_lt (p i).isLt)
  change g.plane.rank i (p i,a.choice (f i).1 (f i).2 (p i)) =
    g.plane.rank i (Marker.line (s.pos (f i).1) (p i).val,
      a.choice (f i).1 (f i).2 (Marker.line (s.pos (f i).1) (p i).val))
  rw [eq]
end
end Sharp.Uniform.RosterBuild

/-! # Cell-register sizes at each height -/
namespace Sharp.Uniform.Zed.Share
open OAI.PowerSaving RAM Ty Bench
open Finset
open Abel.Shared

noncomputable section
set_option maxHeartbeats 340000
set_option synthInstance.maxSize 2600

attribute [local irreducible] digit rounds count budget dense Branch.tags
  tower Zed.calls Zed.fee load
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {h k n q b a : ℕ}

def frameBits (α : Type) [Fintype α] (q b k : ℕ) := Abel.Shared.fixed α q + slope α q b*k
omit [DecidableEq α] in
theorem frame_le (n : ℕ) : frameBits α q b (reps q n) ≤ buffer α q b (n+1) :=
  (Nat.le_add_left ..).trans (buffer_step n)

theorem small_width (l : 3 ≤ q) (w : b ≤ 2^q) :
    Abel.Shared.width q b 0 ≤ 2^(35*q) := by
  rw [Abel.Shared.width,count_top,digit,←pow_mul]
  have a := Branch.rounds_bound l
  apply (Nat.mul_le_mul (square_exp _)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left 32 (show rounds q ≤ q by omega))) w)).trans
  rw [←pow_add,←pow_add]
  exact le_of_eq (congrArg _ (by omega))
omit [DecidableEq α] [DecidableEq β] in
theorem small_frame (g : Large α β h) (l : h ≤ q) (w : b ≤ 2^q)
    (n : ℕ) (k : n ≤ rounds q) :
    frameBits α q b (reps q n) + (budget α q + 2^(8*q)) ≤ broad h q := by
  have r := g.base
  have p : 1 ≤ q := by omega
  have y : h * Abel.Shared.width q b 0 ≤ 2^(h*q) := by
    apply (Nat.mul_le_mul (l.trans Nat.lt_two_pow_self.le)
      (small_width (by omega) w)).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide)
      (by rw [show q + 35*q = 36*q by omega]
          exact Nat.mul_le_mul_right _ (by omega))
  have a := (frame_le (α:=α) (q:=q) (b:=b) n).trans
    ((buffer_mono (Nat.succ_le_succ k)).trans (top g l))
  have v : budget α q ≤ 2^(h*q) := by
    rw [budget]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right q (by have := g.load;omega))
  have u : 2^(8*q) ≤ 2^(h*q) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  apply le_trans (b:=2^(h*q)*2^2) (by omega)
  rw [broad,Nat.add_mul,pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

abbrev Album (n : ℕ) := Stack Empty n

theorem album_card (n : ℕ) : Fintype.card (Album n) = 2^n := by
  change Fintype.card (Stack Empty n) = _
  rw [stack_card,Fintype.card_option,Fintype.card_empty,zero_add,one_mul]
variable {D : Type} [Fintype D]

theorem room (g : Fintype.card D ≤ 2^b) :
    Fintype.card (Tag α (budget α q)) *
      (2^(q*q) * (Fintype.card (Abel.Cell.Digits α q) *
        Fintype.card (Abel.Cell.Grid (Rows q) α (Fin k → D)))) *
      (Fintype.card (Album (budget α q))*Fintype.card (Album (budget α q))) ≤
        2^frameBits α q b k := by
  have s : Fintype.card (Tag α (budget α q)) = 2^(symbols α * budget α q) :=
    stack_card _
  rw [s,album_card]
  apply (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
    (Nat.mul_le_mul le_rfl (Nat.mul_le_mul digits_size (grid_le g)))) le_rfl).trans
  simp only [←pow_add,frameBits,Abel.Shared.fixed]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.add_mul (symbols α)]
  omega
end
end Sharp.Uniform.Zed.Share

/-! # Uniform setup for the auxiliary dimensions -/
namespace Sharp.Uniform.Zed.Share
open OAI.PowerSaving RAM Ty Bench
open Finset
open Abel.Shared

noncomputable section
set_option maxHeartbeats 340000
set_option synthInstance.maxSize 2600

attribute [local irreducible] digit rounds count budget dense Branch.tags
  tower Zed.calls Zed.fee load
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {h : ℕ}
    {ι κ : Type} {b : Bench false ι} {c : Bench false κ} {f : κ → ι} {q B t u l : ι → ℕ}

structure Pack (b : Bench false ι) (α β : Type) [Fintype α] [Fintype β] (h : ℕ)
    (q B t : ι → ℕ) : Prop where
  constants : Large α β h
  big : ∀ i, h ≤ q i
  words : b.PolyWord q
  bits : b.PolyWord B
  initial : b.PolyWord t
  pos : ∀ i, 1 ≤ t i
  room : Small b.size (fun i => slots α h (q i) (B i) (t i) (rounds (q i)+1))

namespace Pack

theorem tier : h ≤ stages h := by unfold stages; omega

variable (p : Pack b α β h q B t)

include p
omit [DecidableEq α] [DecidableEq β] in
theorem via (e : c.PolyReads b f) :
    Pack c α β h (q ∘ f) (B ∘ f) (t ∘ f) :=
  ⟨p.constants,fun _ => p.big _,draw e p.words,draw e p.bits,draw e p.initial,
    fun _ => p.pos _,(p.room.reindex _).trans e.size⟩
omit [DecidableEq α] [DecidableEq β] in
theorem wide (i : ι) : 100 ≤ q i := p.constants.base.trans (p.big i)
omit [DecidableEq α] [DecidableEq β] in
theorem good (i : ι) : 1 ≤ q i := le_trans (by decide) (p.wide i)
omit [DecidableEq α] [DecidableEq β] in
theorem steps : b.PolyWord (fun i => rounds (q i)) :=
  ((p.words.logarithm p.words.small).add (.wc 1)).congr fun _ => by rw [rounds]
omit [DecidableEq α] [DecidableEq β] in
theorem spare_cap :
    Small b.size (fun i => 2^spare h (q i)) :=
  p.room.mono fun i => (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)).trans
    (Nat.le_mul_of_pos_left _ (p.pos i))
omit [DecidableEq α] [DecidableEq β] in
theorem spare_small :
    Small b.size (fun i => spare h (q i)) :=
  p.spare_cap.mono fun _ => Nat.lt_two_pow_self.le
omit [DecidableEq α] [DecidableEq β] in
theorem small {d : ℕ} (r : d ≤ stages h) :
    Small b.size (fun i => 2^(2^(d*q i))) :=
  p.spare_cap.mono fun i => Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ r))
omit [DecidableEq α] [DecidableEq β] in
theorem markerSize : RosterBuild.Size b q :=
  ⟨p.words,p.good,p.small (by have := p.constants.base;unfold stages;omega)⟩
omit [DecidableEq α] [DecidableEq β] in
theorem key : Small b.size (fun i => 2^budget α (q i)) := by
  unfold budget
  exact p.small (by have := p.constants.load;unfold stages;omega)
omit [DecidableEq α] [DecidableEq β] in
theorem keyWord : b.PolyWord (fun i => budget α (q i)) := by
  rw [show (fun i => budget α (q i)) = fun i => 2^(load α*q i) from funext fun _ => by rw [budget]]
  exact powerPoly (.wc 2) ((WordIn.wc _).mul p.words)
    (p.key.mono fun i => by rw [budget]; exact Nat.lt_two_pow_self.le)
omit [DecidableEq α] [DecidableEq β] in
theorem letterCap {δ : Type} [Fintype δ] (hδ : Fintype.card δ ≤ h) :
    Small b.size (fun i => Fintype.card δ ^ q i) := by
  refine p.spare_small.mono fun i => ?_
  unfold spare
  rw [pow_mul]
  exact Nat.pow_le_pow_left ((hδ.trans (Pack.tier (h := h))).trans Nat.lt_two_pow_self.le) _
omit [DecidableEq α] [DecidableEq β] in
theorem writeCap : Small b.size (fun i => Fintype.card α ^ q i) :=
  p.letterCap (by have := p.constants.slope; omega)
omit [DecidableEq α] [DecidableEq β] in
theorem readCap : Small b.size (fun i => Fintype.card (α ⊕ β) ^ q i) :=
  p.letterCap p.constants.letters
omit [DecidableEq α] [DecidableEq β] in
theorem digitPower (a : b.PolyWord u) (le : ∀ i, u i ≤ rounds (q i)) :
    b.PolyWord (fun i => digit^u i) := by
  refine powerPoly (.wc digit) a ((p.markerSize.bits.pow 32).mono fun i => ?_)
  rw [digit,←pow_mul,←pow_mul,Nat.mul_comm 32]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ ((le i).trans (Nat.le_of_succ_le
      (Branch.rounds_bound (by have := p.wide i;omega)))))
omit [DecidableEq α] [DecidableEq β] in
theorem countWord (w : b.PolyWord l) :
    b.PolyWord (fun i => count (q i) (l i)) :=
  (iteN (Decides.lt w p.steps) (p.digitPower (p.steps.sub w) (fun _ => Nat.sub_le ..))
    p.words).congr fun _ => (count_rule ..).symm
omit [DecidableEq α] [DecidableEq β] in
theorem topWord : b.PolyWord (fun i => Abel.Shared.width (q i) (B i) 0) :=
  (p.words.mul p.words).mul ((p.countWord (.wc 0)).mul p.bits)
end Pack
end
end Sharp.Uniform.Zed.Share

/-! # Computing level-dependent copy counts -/
namespace Sharp.Uniform.Zed.Share
open OAI.PowerSaving RAM Ty Bench
open Finset
open Abel.Shared

noncomputable section
set_option maxHeartbeats 340000
set_option synthInstance.maxSize 2600

attribute [local irreducible] digit rounds count budget dense Branch.tags
  tower Zed.calls Zed.fee load
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {C h A : ℕ}
    {ι : Type} {b : Bench false ι} {q B t n l : ι → ℕ}

namespace Pack
variable (p : Pack b α β h q B t)

include p
omit [DecidableEq α] [DecidableEq β] in
theorem bufferWord (w : b.PolyWord n) (l : ∀ i, n i ≤ rounds (q i)+1) :
    b.PolyWord (fun i => buffer α (q i) (B i) (n i)) := by
  have y : b.PolyWord (fun i => Abel.Shared.fixed α (q i)) :=
    (((WordIn.wc 8).add (p.words.mul p.words)).add
      ((WordIn.wc _).mul p.words)).add ((WordIn.wc _).mul p.keyWord)
  have d : b.PolyWord (fun i => Abel.Shared.slope α (q i) (B i)) :=
    (WordIn.wc _).mul ((p.words.mul p.words).mul p.bits)
  have a := p.digitPower (w.sub (.wc 1)) (fun i => by have := l i;omega)
  have v := (w.mul y).add (d.mul (p.words.add ((WordIn.wc 2).mul a)))
  refine (iteN (Decides.eq w (.wc 0)) (.wc 0) v).congr fun i => ?_
  cases e : n i with
  | zero => simp [buffer]
  | succ n => simp [buffer]
omit [DecidableEq β] [DecidableEq α] in
theorem slots_cap (l : ∀ i, n i ≤ rounds (q i)+1) :
    Small b.size (fun i => slots α h (q i) (B i) (t i) (n i)) :=
  p.room.mono fun _ => slots_mono (l _)
omit [DecidableEq α] [DecidableEq β] in
theorem slotsWord (w : b.PolyWord n) (l : ∀ i, n i ≤ rounds (q i)+1) :
    b.PolyWord (fun i => slots α h (q i) (B i) (t i) (n i)) := by
  have e := powerPoly (.wc 2) ((WordIn.wc (stages h)).mul p.words) p.spare_small
  have m := powerPoly (.wc 2) (e.add (p.bufferWord w l))
    ((p.slots_cap l).mono fun i => Nat.le_mul_of_pos_left _ (p.pos i))
  exact p.initial.mul m
omit [DecidableEq α] [DecidableEq β] in
theorem totalWord :
    b.PolyWord (fun i => slots α h (q i) (B i) (t i) (rounds (q i)+1)) :=
  p.slotsWord (p.steps.add (.wc 1)) (fun _ => le_rfl)
omit [DecidableEq α] [DecidableEq β] in
theorem slots_pos (i : ι) (n : ℕ) : 0 < slots α h (q i) (B i) (t i) n :=
  Nat.mul_pos (p.pos _) (Nat.two_pow_pos _)
omit [DecidableEq α] [DecidableEq β] in
theorem frameCap (k : ∀ i, n i ≤ rounds (q i)) :
    Small b.size (fun i => 2^frameBits α (q i) (B i) (reps (q i) (n i))) := by
  refine (p.slots_cap (n:=fun i => n i + 1) (fun i => Nat.succ_le_succ (k i))).mono ?_
  intro i
  apply le_trans _ (Nat.le_mul_of_pos_left _ (p.pos i))
  exact Nat.pow_le_pow_right (by decide) ((frame_le _).trans (Nat.le_add_left ..))
omit [DecidableEq α] [DecidableEq β] in
theorem bankCap (k : ∀ i, n i ≤ rounds (q i)) :
    Small b.size (fun i => 2^(slope α (q i) (B i) * reps (q i) (n i))) :=
  (p.frameCap k).mono fun _ => Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)
omit [DecidableEq α] [DecidableEq β] in
theorem priceWord :
    b.PolyWord (fun i => C*A*((Abel.Shared.width (q i) (B i) 0).sqrt+1)) :=
  (WordIn.wc _).mul ((Pro8.SpinBlock.sqrt p.topWord).add (.wc 1))
end Pack
end
end Sharp.Uniform.Zed.Share

/-! # Physical parameters of the homogeneous recursive phase calculation -/
namespace Sharp.Uniform.Zed.Share
open OAI.PowerSaving RAM Ty Bench
open Finset
open Abel.Shared
open Pro9.B10.Q64 (Y)
noncomputable section
set_option maxHeartbeats 340000
set_option synthInstance.maxSize 2600

attribute [local irreducible] digit rounds count budget dense Branch.tags
  tower Zed.calls Zed.fee load
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {C h A : ℕ} {ι κ : Type} {b : Bench false ι} {c : Bench false κ} {f : κ → ι}
  {q B t n u l : ι → ℕ}
open Abel.Cell (Grid Digits)
variable {D T : ι → Type} [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
    {s : Space b D} {G : ∀ i, Abel.Tone (D i)} {v : Space b T}

structure Equipment (α β : Type) [Fintype α] [Fintype β] (h C A : ℕ)
    (q B : ι → ℕ) (s : Space b D) (G : ∀ i, Abel.Tone (D i)) (v : Space b T) : Prop where
  pack : Pack b α β h q B v.n
  group : GroupOps s
  size : ∀ i, Fintype.card (D i) ≤ 2^B i
  unit : ∀ i, 1 ≤ B i
  work : 1 ≤ A
  high : stages h + 1 ≤ C
  low : 280 ≤ C
  rate : 12*factor α ≤ C
  children : Child s G v q B A

def Enough (α : Type) [Fintype α] (C : ℕ) (q B m : ι → ℕ) :=
  (∀ i, 2^(C*q i) ≤ B i) ∨ (∀ i, q i ^ C ≤ B i ∧ B i ≤ 2^q i ∧
    m i ≤ 2^(budget α (q i) + 2^(8*q i)))

namespace Equipment

theorem index_lt (e : ∀ i, l i + n i = rounds (q i)) (i : ι) :
    l i ≤ rounds (q i) := by have := e i; omega

theorem length_le (e : ∀ i, l i + n i = rounds (q i)) (i : ι) :
    n i ≤ rounds (q i) := by have := e i; omega

variable (p : Equipment α β h C A q B s G v)

include p
omit [∀ (i : ι), Nonempty (T i)] [DecidableEq α] [DecidableEq β] in
theorem via (e : c.PolyReads b f) :
    Equipment α β h C A (q ∘ f) (B ∘ f) (s.via e) (fun i => G (f i)) (v.via e) :=
  ⟨p.pack.via e,p.group.via e,fun _ => p.size _,fun _ => p.unit _,
    p.work,p.high,p.low,p.rate,fun y => p.children (y.next e)⟩

abbrev album : Space b (fun i => Album (budget α (q i))) :=
  stack Empty p.pack.keyWord p.pack.key (p.pack.key.pow _)
omit [∀ i, Nonempty (T i)] [DecidableEq α] [DecidableEq β] in
theorem album_n (i : ι) : p.album.n i = 2^(budget α (q i)) :=
  (p.album.card i).symm.trans (album_card _)

abbrev display : Space b (fun i => Rows (q i)) := p.pack.markerSize.plane

abbrev paper : Space b (fun i => Digits α (q i)) := letters p.pack.words α p.pack.writeCap

omit [DecidableEq β] [∀ i, Nonempty (T i)] in
theorem gridCap (e : ∀ i, l i + n i = rounds (q i)) :
    FiniteBudget b (fun i => Grid (Rows (q i)) α (Fin (count (q i) (l i)) → D i)) := by
  refine (p.pack.bankCap (Equipment.length_le e)).mono fun i => ?_
  exact (grid_le (Y:=α) (q:=q i) (k:=count (q i) (l i)) (p.size i)).trans_eq
    (by rw [count_at (e i)])
omit [∀ (i : ι), Nonempty (T i)] [DecidableEq α] [DecidableEq β] in
theorem rows (i : ι) : Nonempty (Rows (q i)) :=
  ⟨⟨⟨0,p.pack.good i⟩,⟨0,p.pack.good i⟩⟩⟩
omit [DecidableEq β] [∀ i, Nonempty (T i)] in
theorem cellCap (e : ∀ i, l i + n i = rounds (q i)) :
    Small b.size (fun i => s.n i ^ count (q i) (l i)) := by
  have a := p.gridCap e
  have b' := a.one p.rows
  have u := b'.one (fun _ => inferInstance)
  exact u.mono fun i => by rw [Fintype.card_fun,Fintype.card_fin,s.card]

abbrev cell (w : b.PolyWord l) (e : ∀ i, l i + n i = rounds (q i)) :=
  (Space.fin (p.pack.countWord w)).arr s (p.cellCap e)

omit [DecidableEq β] [∀ i, Nonempty (T i)] in
theorem hall [∀ i, Nonempty (Rows (q i))]
    (w : b.PolyWord l) (e : ∀ i, l i + n i = rounds (q i)) :
    Hall p.display (p.cell w e) α (fun i => budget α (q i)) :=
  ⟨⟨p.group.power _ (p.cellCap e),p.gridCap e⟩,
    p.pack.keyWord,p.pack.markerSize.grids,p.pack.key⟩

def tariff (p : Equipment α β h C A q B s G v) (n : ι → ℕ) : Tariff ι :=
  ⟨fun _ => 0,fun i => localFee (q i) (B i) A (reps (q i) (n i)),
    fun _ => local_pos p.work⟩
end Equipment
end
end Sharp.Uniform.Zed.Share

/-! # Running a prepared scalar hierarchy -/
namespace Sharp.Uniform.Zed.Share
open OAI.PowerSaving RAM Ty Bench
open Finset
open Abel.Shared

noncomputable section
set_option maxHeartbeats 340000
set_option synthInstance.maxSize 2600

attribute [local irreducible] digit rounds count budget dense Branch.tags
  tower Zed.calls Zed.fee load

def Solve : Prop :=
  ∀ {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    {c k : ℕ} {ι : Type} {b : Bench false ι} {D T U X C J : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
    [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Nonempty (C i)]
    [∀ i, Fintype (J i)]
    {s : Space b D} {G : ∀ i, Abel.Tone (D i)} {t : Space b T} {y : Space b U}
    {x : Space b X} {z : Space b C} {j : Space b J}
    {q B : ι → ℕ} {A : ℕ} {V : Abel.Digit.Device α β}
    {S : ∀ i, Abel.Spectrum (X i)} {P : Matrices J C}
    {goal : ∀ i, J i → X i → ℂ},
    Trit.Signed V →
    2^(dense*digit) * Fintype.card β ≤ Fintype.card α →
    ∀ p : Equipment α β k c A q B s G t,
    ((∀ i, 2^(c*q i) ≤ B i) ∨ (∀ i, q i ^ c ≤ B i ∧ B i ≤ 2^q i ∧
      z.n i*x.n i ≤ 2^(2^(8*q i)))) →
    (∀ i, t.n i * reserve c (q i) (B i) ≤ y.n i) →
    Lines j z P →
    Series p.pack.words x s j S G goal →
    Copies (z.prod x) y (fun _ => 0)
      (fun i => (S i).lift (sumOf (P i) (goal i)))
      (fun i => c*A*((Abel.Shared.width (q i) (B i) 0).sqrt+1))
end
end Sharp.Uniform.Zed.Share
