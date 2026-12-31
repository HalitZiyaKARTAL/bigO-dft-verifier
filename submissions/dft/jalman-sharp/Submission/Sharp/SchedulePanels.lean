import Submission.Sharp.UniformCut
import Submission.Sharp.ScheduleSearch

set_option autoImplicit false

set_option maxHeartbeats 1500000
set_option maxRecDepth 7800

/-! # Enumerating small lists of binary grid transversals -/
namespace Sharp.Uniform.RosterBuild
open OAI.PowerSaving RAM Ty Bench
open Finset
open Cluster Marker Majority Shared

noncomputable section
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {n : ι → ℕ}

abbrev rounds (n : ℕ) := Draw.draws 2 n
abbrev Strips (n : ℕ) := Fin (rounds n) → Choice n

def Mass {n : ℕ} (F : Strips n) : Prop :=
  Fintype.card (Grid n Bit) ≤ 10000 * (Draw.survivors Bit F).card

theorem rounds_small (n : ℕ) : rounds n ≤ 2^n := by
  unfold rounds Draw.draws
  have := Nat.two_pow_pos n
  omega

def makeIso {n : ℕ} {I T : Type} [Fintype T] [Zero T] [One T] [Fintype I]
    (F : I → Choice n) (U : Finset (Grid n T)) (v : U → Grid n T) (o : U → I)
    (inj : Function.Injective v) (good : ∀ x, Move (F (o x)) x.1 (v x))
    (unique : ∀ x y f, f ∈ univ.image F → Move f x.1 (v y) → x = y ∧ f = F (o x))
    (few : Fintype.card I ≤ Fintype.card T ^ n)
    (mass : Fintype.card (Grid n T) ≤ 10000 * U.card) : Isolation n T :=
  ⟨univ.image F,U,⟨v,inj⟩,fun x => ⟨F (o x),mem_image_of_mem F (mem_univ _)⟩,
    good,unique,card_image_le.trans (by rwa [card_univ]),mass⟩

def makeStrips {n : ℕ} {I T : Type} [Fintype T] [DecidableEq T] [Zero T] [One T]
    [Fintype I] [DecidableEq I] (F : I → Choice n)
    (few : Fintype.card I ≤ Fintype.card T ^ n)
    (mass : Fintype.card (Grid n T) ≤ 10000 * (Draw.survivors T F).card) :
    Isolation n T :=
  makeIso F (Draw.survivors T F) Draw.destination Draw.owner Draw.inject
    (fun x => Draw.kept_move (Draw.valid_owner x)) Draw.unique_edge few mass

def isolation {n : ℕ} {F : Strips n} (e : Mass F) : Isolation n Bit :=
  makeStrips F (by rw [Fintype.card_fin,ZMod.card]; exact rounds_small n) e

def makePanels {n : ℕ} (pos : 1 ≤ n) (p : Isolation n Bit) :
    Family (Cluster.Slot n) n where
  Id := p.family
  pick := fun j => Marker.pick pos j.val
  count := by simpa [ZMod.card] using p.count
  Source := p.source
  src := Function.Embedding.subtype _
  dst := p.target
  bound := by simpa using p.bound
  isolate := exposed pos p

def panels {n : ℕ} (pos : 1 ≤ n) {F : Strips n} (e : Mass F) :
    Family (Cluster.Slot n) n := makePanels pos (isolation e)

structure Size (b : Bench mode ι) (n : ι → ℕ) : Prop where
  word : b.PolyWord n
  pos : ∀ i, 1 ≤ n i
  room : Small b.size fun i => 2^(2^(3*n i))

namespace Size
variable (s : Size b n)

include s

theorem via (e : c.PolyReads b f) : Size c (n ∘ f) :=
  ⟨draw e s.word,fun _ => s.pos _, (s.room.reindex f).trans e.size⟩

theorem bits : Small b.size fun i => 2^n i := by
  apply s.room.mono
  intro i
  exact Nat.pow_le_pow_right (by decide)
    ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by decide) (by omega)))

theorem grids : Small b.size fun i => 2^(n i * n i) := by
  apply s.room.mono
  intro i
  have l : n i ≤ 2^n i := Nat.lt_two_pow_self.le
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.mul_le_mul l l).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem lines : Small b.size fun i => n i ^ n i := by
  apply s.grids.mono
  intro i
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

theorem all_lists : Small b.size fun i => (n i ^ n i) ^ rounds (n i) := by
  apply s.room.mono
  intro i
  have l : n i ≤ 2^n i := Nat.lt_two_pow_self.le
  apply (Nat.pow_le_pow_left (Nat.pow_le_pow_left l (n i)) _).trans
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [← mul_assoc]
  apply (Nat.mul_le_mul (Nat.mul_le_mul l l) (rounds_small (n i))).trans
  rw [← pow_add,← pow_add,show n i + n i + n i = 3*n i by omega]

theorem round_word : b.PolyWord fun i => rounds (n i) :=
  ((powerPoly (.wc 2) s.word s.bits).div (.wc 128)).add (.wc 1)

def row := Space.fin s.word
def plane := s.row.prod s.row
def grid : Space b (fun i => Grid (n i) Bit) := s.plane.arr Space.z2 s.grids
def linespace : Space b (fun i => Choice (n i)) := s.row.arr s.row s.lines
def trials := Space.fin s.round_word
def lists : Space b (fun i => Strips (n i)) := s.trials.arr s.linespace s.all_lists
end Size
end
end Sharp.Uniform.RosterBuild

/-! # Testing candidates by counting isolated starts -/
namespace Sharp.Uniform.RosterBuild
open OAI.PowerSaving RAM Ty Bench
open Finset
open Cluster Marker Majority Shared
open TinySearch (At)
noncomputable section
variable {ι κ μ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {d : Bench mode μ}
    {f : κ → ι} {g : μ → κ} {n : ι → ℕ}

variable {s : Size b n} {x y : ∀ i, Grid (n i) Bit} {a u : ∀ i, Choice (n i)}
  {F : ∀ i, Strips (n i)} {j : ∀ i, Fin (rounds (n i))} {S : ∀ i, Finset (Cluster.Slot (n i))}

theorem plane_mask (h : At s.linespace a) : Mask s.plane (fun i => Draw.sites (a i)) := by
  constructor
  intro κ c f e z w
  have v : At (s.via e).plane z := ⟨w⟩
  have l : At (s.via e).linespace (fun i => a (f i)) := h.via e
  exact (v.right.eq (l.read v.left)).of_iff fun _ => Draw.mem_sites

theorem cylinder_mask (h : Mask s.plane S) (t : Bit) :
    Mask s.grid (fun i => Draw.cylinder t (S i)) := by
  constructor
  intro κ c f e u z
  have l : At (s.via e).grid u := ⟨z⟩
  refine (Pred.all (x:=(s.via e).plane) (P:=fun i v => v ∈ S (f i) → u i v = t) ?_).of_iff
    (fun _ => by simp [Draw.cylinder])
  constructor
  intro μ d g w v m
  have p := h.get (w.next e) v m
  have l' : At ((s.via e).via w).grid (fun i => u (g i)) := l.via w
  have r : At ((s.via e).via w).plane v := ⟨m⟩
  have t' : At (Space.z2 (b:=d)) (fun _ => t) := ⟨.wc t.val⟩
  exact (p.both ((l'.read r).eq t').neg).neg.of_iff fun _ => by simp

theorem restore_at (h : At s.linespace a) (l : At s.grid x) :
    At s.grid (fun i => Draw.restore (a i) (x i)) := by
  constructor
  refine Space.build (x:=s.plane) (y:=Space.z2) (v:=fun i => Draw.restore (a i) (x i)) ?_
  intro κ c f e u w
  have r : At (s.via e).plane u := ⟨w⟩
  have v : At (s.via e).grid (fun i => x (f i)) := l.via e
  have p := (plane_mask h).get e u w
  exact (ZWord.branch p ZWord.zero ⟨(v.read r).word⟩).val

theorem finish_at (h : At s.linespace a) (l : At s.grid x) :
    At s.grid (fun i => Draw.finish (a i) (x i)) := by
  constructor
  refine Space.build (x:=s.plane) (y:=Space.z2) (v:=fun i => Draw.finish (a i) (x i)) ?_
  intro κ c f e u w
  have r : At (s.via e).plane u := ⟨w⟩
  have v : At (s.via e).grid (fun i => x (f i)) := l.via e
  have p := (plane_mask h).get e u w
  exact (ZWord.branch p ZWord.one ⟨(v.read r).word⟩).val

theorem danger_mask (h : At s.linespace a) (l : At s.linespace u) :
    Mask s.grid (fun i => Draw.danger Bit (a i) (u i)) := by
  have union := (plane_mask h).union (plane_mask l)
  refine (cylinder_mask union 0).union ?_
  have m := cylinder_mask union 1
  constructor
  intro κ c f e x v
  have w : At (s.via e).grid x := ⟨v⟩
  refine (Pred.some (x:=(s.via e).grid)
    (P:=fun i y => y ∈ Draw.cylinder (1:Bit) (Draw.sites (a (f i)) ∪ Draw.sites (u (f i))) ∧
      Draw.restore (a (f i)) y = x i) ?_).of_iff fun _ => mem_image
  constructor
  intro μ d g k y r
  have a' : At (s.via (k.next e)).linespace (fun i => a (f (g i))) := h.via (k.next e)
  have y' : At (s.via (k.next e)).grid y := ⟨r⟩
  have x' : At (s.via (k.next e)).grid (fun i => x (g i)) := w.via k
  exact (m.get (k.next e) y r).both ((restore_at a' y').eq x')

theorem kept_mask (h : At s.lists F) (l : At s.trials j) :
    Mask s.grid (fun i => Draw.kept Bit (F i) (j i)) := by
  have z : At s.linespace (fun i => F i (j i)) := h.read l
  refine (cylinder_mask (plane_mask z) 0).diff ?_
  constructor
  intro κ c f e x v
  have w : At (s.via e).grid x := ⟨v⟩
  refine (Pred.some (x:=(s.via e).trials)
    (P:=fun i k => k ≠ j (f i) ∧ x i ∈ Draw.danger Bit (F (f i) (j (f i))) (F (f i) k))
    ?_).of_iff fun i => by simp [mem_biUnion]
  constructor
  intro μ d g t k r
  have u : At (s.via (t.next e)).trials k := ⟨r⟩
  have h' : At (s.via (t.next e)).lists (fun i => F (f (g i))) := h.via (t.next e)
  have z' : At (s.via (t.next e)).linespace (fun i => F (f (g i)) (j (f (g i)))) :=
    z.via (t.next e)
  exact (u.eq (l.via (t.next e))).neg.both
    ((danger_mask z' (h'.read u)).mem (u:=fun i => x (g i)) (draw t w.word))

theorem survives_mask (h : At s.lists F) :
    Mask s.grid (fun i => Draw.survivors Bit (F i)) := by
  constructor
  intro κ c f e x v
  have h' : At (s.via e).lists (fun i => F (f i)) := h.via e
  have w : At (s.via e).grid x := ⟨v⟩
  refine (Pred.some (x:=(s.via e).trials)
    (P:=fun i k => x i ∈ Draw.kept Bit (F (f i)) k)
    ?_).of_iff fun _ => by simp [Draw.survivors]
  constructor
  intro μ d g t k r
  have u : At (s.via (t.next e)).trials k := ⟨r⟩
  have h'' : At (s.via (t.next e)).lists (fun i => F (f (g i))) := h'.via t
  exact (kept_mask h'' u).mem (u:=fun i => x (g i)) (draw t w.word)
end
end Sharp.Uniform.RosterBuild

/-! # Computing the source, destination and marker sets -/
namespace Sharp.Uniform.RosterBuild
open OAI.PowerSaving RAM Ty Bench
open Finset
open Cluster Marker Majority Shared
open TinySearch (At)
noncomputable section
variable {ι κ μ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {d : Bench mode μ}
    {f : κ → ι} {g : μ → κ} {n : ι → ℕ}

variable {s : Size b n} {x : ∀ i, Grid (n i) Bit} {a u : ∀ i, Choice (n i)}
    {F : ∀ i, Strips (n i)} {j : ∀ i, Fin (rounds (n i))}

theorem id_mask (h : At s.lists F) :
    Mask s.linespace (fun i => univ.image (F i)) := by
  constructor
  intro κ c f e x v
  have w : At (s.via e).linespace x := ⟨v⟩
  refine (Pred.some (x:=(s.via e).trials) (P:=fun i j => F (f i) j = x i)
    ?_).of_iff fun _ => by simp
  constructor
  intro μ d g t k r
  have u : At (s.via (t.next e)).trials k := ⟨r⟩
  have h' : At (s.via (t.next e)).lists (fun i => F (f (g i))) := h.via (t.next e)
  exact (h'.read u).eq (w.via t)

theorem owner_at (h : At s.lists F)
    {v : ∀ i, Draw.survivors Bit (F i)}
    (w : At s.grid (fun i => (v i).val)) :
    At s.trials (fun i => Draw.owner (v i)) := by
  have p : Pred s.trials (fun i j => (v i).val ∈ Draw.kept Bit (F i) j) := by
    constructor
    intro κ c f e z a
    have z' : At (s.via e).trials z := ⟨a⟩
    have h' : At (s.via e).lists (fun i => F (f i)) := h.via e
    exact (kept_mask h' z').mem (u:=fun i => (v (f i)).val) (draw e w.word)
  exact ⟨p.find (fun i => Draw.valid_owner (v i))
    (fun i j e => Draw.only_start e (Draw.kept_move (Draw.valid_owner (v i))))⟩

theorem target_func (h : At s.lists F) :
    Func (Pred.sub (survives_mask h)) s.grid
      (fun _ => Draw.destination) := by
  constructor
  intro κ c f e z a
  have h' : At (s.via e).lists (fun i => F (f i)) := h.via e
  have w : At (s.via e).grid (fun i => (z i).val) :=
    ⟨(Pred.forget (survives_mask h)).get e z a⟩
  have r := owner_at (v:=z) h' w
  exact (finish_at (h'.read r) w).word

/-- An indexed placement family with computable labels at both endpoints. -/
structure Panels (s : Size b n) where
  family : ∀ i, Family (Cluster.Slot (n i)) (n i)
  source : Space b (fun i => (family i).Source)
  src : Func source s.grid (fun i => (family i).src)
  dst : Func source s.grid (fun i => (family i).dst)
  ids : Space b (fun i => (family i).Id)
  choice : ∀ i, (family i).Id → Choice (n i)
  read : Func ids s.linespace choice
  placement : ∀ i j, (family i).pick j = Marker.pick (s.pos i) (choice i j)
end
end Sharp.Uniform.RosterBuild
