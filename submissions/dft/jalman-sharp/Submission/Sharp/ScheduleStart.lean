import Submission.Sharp.ScheduleGate
import Submission.Sharp.ScheduleMargins

set_option autoImplicit false

set_option maxHeartbeats 1100000
set_option maxRecDepth 6500

/-! # Layers of independent controls
The operator under a control can still act on other bits, called its host.
All these hosts are disjoint and avoid the new controls. -/
namespace Sharp.Schedule
open Finset

open scoped Matrix Kronecker
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I]

structure Deck (J I X : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] (h : ℕ) where
  pin : J ↪ I
  host : J → Finset I
  act : J → Data I X
  size : ∀ i, (host i).card = h
  apart : ∀ i j, i ≠ j → Disjoint (host i) (host j)
  fresh : ∀ i j, pin i ∉ host j
  idle : ∀ i a, a ∉ host i → Idle (act i) a
  together : Together act
  squares : ∀ i, act i * act i = 1

namespace Deck
variable {J : Type} [Fintype J] [DecidableEq J] {h j : ℕ} {A : Deck J I X h}

open Kind

def pins (A : Deck J I X h) := univ.map A.pin
def hosts (A : Deck J I X h) := univ.biUnion A.host
def all (A : Deck J I X h) := A.hosts ∪ A.pins
def block (A : Deck J I X h) (i : J) := insert (A.pin i) (A.host i)
def letter (A : Deck J I X h) (i : J) := gate (A.pin i) (A.act i)
def toggles (A : Deck J I X h) (i : J) := Bit.op (A.pin i) invertBit
omit [DecidableEq J] in
theorem mem_pins (A : Deck J I X h) (i : J) : A.pin i ∈ A.pins :=
  mem_map.mpr ⟨i,mem_univ _,rfl⟩
omit [DecidableEq J] in
theorem host_sub (A : Deck J I X h) (i : J) : A.host i ⊆ A.hosts :=
  fun _ u => mem_biUnion.mpr ⟨i,mem_univ _,u⟩
omit [DecidableEq J] in
theorem disjoint (A : Deck J I X h) : Disjoint A.hosts A.pins := by
  refine disjoint_left.mpr fun a ha ma => ?_
  obtain ⟨i,_,rfl⟩ := mem_map.mp ma
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp ha
  exact A.fresh i j hj
omit [DecidableEq J] in
@[simp] theorem pins_size (A : Deck J I X h) : A.pins.card = Fintype.card J := by
  simp [pins]
omit [DecidableEq J] in
@[simp] theorem hosts_size (A : Deck J I X h) : A.hosts.card = Fintype.card J*h := by
  rw [hosts,card_biUnion (fun i _ j _ ne => A.apart i j ne)]
  simp [A.size]
omit [DecidableEq J] in
theorem all_size (A : Deck J I X h) : A.all.card = Fintype.card J*(h+1) := by
  rw [all,card_union_of_disjoint A.disjoint,A.pins_size,A.hosts_size,mul_add,mul_one]
omit [DecidableEq J] in
theorem block_sub (A : Deck J I X h) (i : J) : A.block i ⊆ A.all :=
  insert_subset (mem_union_right _ (A.mem_pins i)) ((A.host_sub i).trans subset_union_left)
omit [Fintype J] [DecidableEq J] in
theorem block_size (A : Deck J I X h) (i : J) : (A.block i).card = h+1 := by
  rw [block,card_insert_of_notMem (A.fresh i i),A.size]
omit [Fintype J] [DecidableEq J] in
theorem block_apart (A : Deck J I X h) (i j : J) (ne : i ≠ j) :
    Disjoint (A.block i) (A.block j) := by
  rw [block,block,disjoint_insert_left,disjoint_insert_right]
  exact ⟨by simp [A.pin.injective.ne ne,A.fresh],A.fresh _ _,A.apart i j ne⟩
omit [Fintype J] [DecidableEq J] in
theorem idle_letter (A : Deck J I X h) (i : J) (a : I) (u : a ∉ A.block i) :
    Idle (A.letter i) a := by
  simp only [block,mem_insert,not_or] at u
  exact (A.idle i a u.2).gate_idle (Ne.symm u.1)
omit [Fintype J] [DecidableEq J] in
theorem letters (A : Deck J I X h) : Together A.letter := by
  intro i j
  by_cases e : i = j
  · rw [e]
    exact Commute.refl _
  exact (A.idle i _ (A.fresh j i)).gates (A.idle j _ (A.fresh i j)) (A.pin.injective.ne e)
    (A.together i j)
omit [Fintype J] [DecidableEq J] in
theorem letter_square (A : Deck J I X h) (i : J) :
    A.letter i * A.letter i = 1 := (A.idle i _ (A.fresh i i)).gate_square
omit [Fintype J] [DecidableEq J] in
theorem changes (A : Deck J I X h) : Together A.toggles := by
  intro i j
  by_cases e : i=j
  · rw [e]
    exact Commute.refl _
  exact Bit.commute (A.pin.injective.ne e) _ _

theorem release (A : Deck J I X h) :
    (control X (pack A.toggles univ) * pack A.letter univ)^3 = pack A.act univ := by
  rw [hom_pack]
  apply Together.cube _ A.letters _ _ A.together
  · exact fun i => (A.idle i _ (A.fresh i i)).gate_cube (A.squares i)
  · exact fun i j => (A.changes i j).map (control X)
  intro i j ne
  exact ((A.idle j _ (A.fresh i j)).gate_idle (A.pin.injective.ne ne.symm) invertBit).symm
end Deck
end
end Sharp.Schedule

/-! # Batches of 512 controls
A nonterminal pass can use two halves. Each half has a fresh bit for
every batch. The same pool supplies both halves in succession. -/
namespace Sharp.Schedule
open Finset

open scoped Matrix Kronecker
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I]
variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] {h t j : ℕ}
    {A : Deck J I X h}

structure Batch (K J : Type) where
  group : K → Finset J
  size : ∀ i, (group i).card = 512
  apart : ∀ i j, i ≠ j → Disjoint (group i) (group j)

namespace Batch

def area (G : Batch K J) := univ.biUnion G.group

def row (e : Bool × K × Fin 512 ≃ J) (b : Bool) (i : K) : Fin 512 ↪ J :=
  ⟨fun j => e (b,i,j),fun _ _ eq => (Prod.mk.inj (Prod.mk.inj (e.injective eq)).2).2⟩

def half (e : Bool × K × Fin 512 ≃ J) (b : Bool) : Batch K J where
  group i := univ.map (row e b i)
  size i := by simp
  apart i j ne := by
    refine disjoint_left.mpr fun x u v => ?_
    obtain ⟨p,_,rfl⟩ := mem_map.mp u
    obtain ⟨q,_,w⟩ := mem_map.mp v
    exact ne (Prod.mk.inj (Prod.mk.inj (e.injective w.symm)).2).1
omit [DecidableEq K] in
theorem split (h : Fintype.card J = 1024*Fintype.card K) :
    ∃ G H : Batch K J, G.area ∪ H.area = univ ∧ Disjoint G.area H.area := by
  let e : Bool × K × Fin 512 ≃ J := Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,h]
    ring)
  refine ⟨half e false,half e true,?_,?_⟩
  · apply eq_univ_of_forall
    intro x
    obtain ⟨⟨b,i,j⟩,rfl⟩ := e.surjective x
    cases b
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_map.mpr ⟨j,mem_univ _,rfl⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_map.mpr ⟨j,mem_univ _,rfl⟩⟩)
  refine disjoint_left.mpr fun x u v => ?_
  obtain ⟨i,_,p⟩ := mem_biUnion.mp u
  obtain ⟨j,_,q⟩ := mem_biUnion.mp v
  obtain ⟨a,_,rfl⟩ := mem_map.mp p
  obtain ⟨b,_,w⟩ := mem_map.mp q
  exact Bool.noConfusion (Prod.mk.inj (e.injective w)).1
omit [Fintype I] [DecidableEq K] in
theorem allocate {D : Finset I} (h : 2*Fintype.card K ≤ D.card) :
    ∃ (p : K ↪ I) (E : Finset I), univ.map p ⊆ D ∧ E ⊆ D ∧
      Disjoint (univ.map p) E ∧ Fintype.card K ≤ E.card := by
  obtain ⟨f⟩ : Nonempty (K ↪ D) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_coe]; omega)
  let p : K ↪ I := f.trans (Function.Embedding.subtype _)
  have u : univ.map p ⊆ D := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (f i).property
  refine ⟨p,D \ univ.map p,u,sdiff_subset,disjoint_sdiff,?_⟩
  rw [card_sdiff_of_subset u,card_map,card_univ]
  omega
end Batch

namespace Deck

def groupBits (A : Deck J I X h) (s : Finset J) := s.biUnion A.block
omit [Fintype J] [DecidableEq J] in
theorem group_size (A : Deck J I X h) (s : Finset J) :
    (A.groupBits s).card = s.card*(h+1) := by
  rw [groupBits,card_biUnion (fun i _ j _ ne => A.block_apart i j ne)]
  simp [A.block_size]
omit [DecidableEq J] in
theorem group_sub (A : Deck J I X h) (s : Finset J) : A.groupBits s ⊆ A.all :=
  biUnion_subset.mpr fun i _ => A.block_sub i
omit [Fintype J] [DecidableEq J] in
theorem group_apart (A : Deck J I X h) {s t : Finset J} (dis : Disjoint s t) :
    Disjoint (A.groupBits s) (A.groupBits t) :=
  (disjoint_biUnion_left _ _ _).mpr fun i hi => (disjoint_biUnion_right _ _ _).mpr
    fun j hj => A.block_apart i j (by rintro rfl; exact disjoint_left.mp dis hi hj)

def down (A : Deck J I X h) (G : Batch K J) (p : K ↪ I)
    (off : Disjoint A.all (univ.map p)) : Deck K I X (512*(h+1)) where
  pin := p
  host i := A.groupBits (G.group i)
  act i := pack A.letter (G.group i)
  size i := by rw [A.group_size,G.size]
  apart i j ne := A.group_apart (G.apart _ _ ne)
  fresh i j no := disjoint_left.mp off (A.group_sub (G.group j) no) (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  idle i a u k := (pack_commutes (fun j hj =>
    (A.idle_letter j a (fun v => u (mem_biUnion.mpr ⟨j,hj,v⟩)) k).symm)).symm
  together := A.letters.groups G.group
  squares i := A.letters.square A.letter_square _
omit [DecidableEq K] in
theorem down_host (A : Deck J I X h) (G : Batch K J) (p : K ↪ I)
    (off : Disjoint A.all (univ.map p)) : (A.down G p off).hosts ⊆ A.all :=
  biUnion_subset.mpr fun _ _ => A.group_sub _

theorem down_value (A : Deck J I X h) (G : Batch K J) (p : K ↪ I)
    (off : Disjoint A.all (univ.map p)) :
    pack (A.down G p off).act univ = pack A.letter G.area :=
  (A.letters.biUnion G.group G.apart univ).symm
end Deck
end
end Sharp.Schedule

/-! # Certificates for networks
The direct paths cost at most a. The paths entering or leaving a port
may have an additional allowance b. Chaining two networks adds a and
keeps b, since a prefix or suffix includes at most one partial network. -/
namespace Sharp.Schedule
open Finset
open Clock (Mat)
open scoped Matrix Kronecker
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ} {V : Fin k → Mat X}

variable {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}

structure Ticket (V : Fin k → Mat X) (A : Data I X)
    (D H : Finset I) (p a b f : ℝ) (n : ℕ) : Prop where
  base : 0 ≤ a
  excess : 0 ≤ b
  get : ∃ P : Net (Finset I) k, P.Solves V A ∧ P.direct.Scope D ∧
    P.direct.Meter H p ∧ P.direct.Bound a ∧ P.Radius (b+a) ∧ P.load ≤ f ∧ P.n ≤ n

namespace Ticket
open Paths Net
variable {D E H S : Finset I} {A B : Data I X} {a b p f a' b' p' f' : ℝ} {n n' : ℕ}

theorem weaken (t : Ticket V A D H p a b f n) (u : p ≤ p') (v : a ≤ a') (w : b ≤ b')
    (g : f ≤ f') (m : n ≤ n') : Ticket V A D H p' a' b' f' n' := by
  obtain ⟨P,s,c,h,l,r,o,z⟩ := t.get
  exact ⟨t.base.trans v,t.excess.trans w,P,s,c,h.mono u,l.mono v,r.mono (add_le_add w v),
    o.trans g,z.trans m⟩

theorem lift (t : Ticket V A D H p a b f n)
    (sub : D ⊆ S ∪ E) (ambient : H ⊆ S) (dis : Disjoint E S) (scope : D ⊆ H ∪ E) :
    Ticket V A (S ∪ E) S p a b f n := by
  obtain ⟨P,s,c,h,l,r,o,z⟩ := t.get
  exact ⟨t.base,t.excess,P,s,c.mono sub,h.lift (c.mono scope) ambient dis,l,r,o,z⟩

theorem widen (t : Ticket V A D H p a b f n) (sub : D ⊆ E) :
    Ticket V A E H p a b f n := by
  obtain ⟨P,s,c,h,l,r,o,z⟩ := t.get
  exact ⟨t.base,t.excess,P,s,c.mono sub,h,l,r,o,z⟩

theorem mul (t : Ticket V A D H p a b f n) (u : Ticket V B D H p' a' b f' n') :
    Ticket V (A*B) D H (p+p') (a+a') b (f+f') (n+n') := by
  obtain ⟨P,s,c,h,l,r,o,z⟩ := t.get
  obtain ⟨Q,s',c',h',l',r',o',z'⟩ := u.get
  have ha := t.base
  have hb := u.base
  have hc := t.excess
  refine ⟨add_nonneg ha hb,hc,Q.seq P,s'.seq s,c.join c',h.join h',l.join l',
    r'.seq r l' l ?_ ?_ ?_ ?_ ?_,?_,?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · rw [seq_load,add_comm]; exact add_le_add o o'
  · exact (Nat.add_le_add z' z).trans (Nat.add_comm ..).le

theorem one (V : Fin k → Mat X) (D H : Finset I) {b : ℝ} (hb : 0 ≤ b) :
    Ticket V 1 D H 0 0 b 0 0 := by
  let t := emptyArc (Finset I) k
  have e : t.eval V = 1 := Matrix.one_kronecker_one
  have r : (atom t).Radius 0 := atom_radius t (by simp [t,emptyArc])
  refine ⟨le_rfl,hb,atom t,e ▸ atom_solves V t,?_,?_,r.direct,r.mono (by simpa),?_,le_rfl⟩
  · intro u hu y x nz
    obtain rfl : u=t := List.mem_singleton.mp hu
    have eq : y=x := by simpa [t,emptyArc,Matrix.one_apply] using nz
    rw [eq]
    exact fun _ _ => Iff.rfl
  · intro u hu y x nz
    obtain rfl : u=t := List.mem_singleton.mp hu
    have eq : y=x := by simpa [t,emptyArc,Matrix.one_apply] using nz
    simp [eq,t,emptyArc]
  · simp

theorem many {J : Type} [DecidableEq J] {g : J → Data I X} (s : Finset J)
    (v : Together g) (hb : 0 ≤ b) (h : ∀ i ∈ s, Ticket V (g i) D H p a b f n) :
    Ticket V (pack g s) D H (s.card*p) (s.card*a) b (s.card*f) (s.card*n) := by
  induction s using Finset.induction_on with
  | empty => simpa using one V D H hb
  | @insert i s u ih =>
    rw [v.adding u,card_insert_of_notMem u,Nat.cast_add,Nat.cast_one,
      add_mul,add_mul,add_mul,add_mul,one_mul,one_mul,one_mul,one_mul]
    rw [add_comm _ p,add_comm _ a,add_comm _ f,add_comm _ n]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem cube (t : Ticket V A D H p a b f n) : Ticket V (A^3) D H (3*p) (3*a) b (3*f) (3*n) := by
  rw [pow_succ,pow_two]
  convert (t.mul t).mul t using 1 <;> ring

theorem bracket (t : Ticket V A D (H ∪ S) p a b f n) (dis : Disjoint H S)
    (d : ℕ) (pos : 0 ≤ p) :
    Ticket V A D H (p + 512*window d S.card) (p + 512*window d S.card + 512*window d H.card)
      (b+a) (f+2*rent d) (n+2) := by
  obtain ⟨P,s,c,h,l,r,o,z⟩ := t.get
  have nn : 0 ≤ p + 512*window d S.card + 512*window d H.card := by
    unfold window
    positivity
  have nb := add_nonneg t.excess t.base
  refine ⟨nn,nb,P.bracket (test d H S),s.bracket _,bracket_scope c _,bracket_meter h dis,
    bracket_full h dis,(r.bracket nb _).mono (le_add_of_nonneg_right nn),?_,?_⟩
  · rw [bracket_load]
    change rent d + _ + rent d ≤ _
    linarith
  · change 1 + P.n + 1 ≤ _
    omega
end Ticket
end
end Sharp.Schedule

/-! # The optional branch
Only an insertion calls the inner operator. Its change of score pays for
the 512 units in the inner operator's meter. -/
namespace Sharp.Schedule
open Finset
open Clock (Mat word)
open scoped Matrix Kronecker
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ} {V : Fin k → Mat X}

variable {I : Type} [Fintype I] [DecidableEq I]
open Kind
def bitArc (k : ℕ) (i : I) (a : Kind) : Arc (Finset I) k :=
  ⟨Bit.op i a,[],1,Bit.signed i a,by simp⟩

namespace Paths

theorem rise_meter {H : Finset I} {i : I} (hi : i ∈ H) :
    (Net.atom (bitArc k i rise)).direct.Meter H (1-512) := by
  intro u hu y x nz
  obtain rfl : u = bitArc k i rise := List.mem_singleton.mp hu
  rw [Bit.rise_score hi nz]
  simp [bitArc]

theorem rise_scope {H : Finset I} {i : I} (hi : i ∈ H) :
    (Net.atom (bitArc k i rise)).direct.Scope H := by
  intro u hu y x nz
  obtain rfl : u = bitArc k i rise := List.mem_singleton.mp hu
  exact Bit.support nz hi

theorem Meter.enlarge {P : Paths (Finset I) k} {H S : Finset I} {p : ℝ}
    (u : P.Meter H p) (h : P.Scope H) (sub : H ⊆ S) : P.Meter S p :=
  u.lift (D:=∅) (by simpa using h) sub (by simp)
end Paths

namespace Ticket
open Paths Net
variable {H S : Finset I} {A : Data I X} {a b p f : ℝ} {n : ℕ}

theorem enlarge (t : Ticket V A H H p a b f n) (sub : H ⊆ S) :
    Ticket V A S S p a b f n := by
  obtain ⟨P,s,c,h,l,r,o,z⟩ := t.get
  exact ⟨t.base,t.excess,P,s,c.mono sub,h.enlarge c sub,l,r,o,z⟩

theorem optional (t : Ticket V A H H 512 a b f n) (i : I) :
    Ticket V (gate i A) (insert i H) (insert i H) 1 (1+a) b f n := by
  let S := insert i H
  have hi : i ∈ S := mem_insert_self ..
  have u : H ⊆ S := subset_insert ..
  let Y := bitArc k i rise
  let Z := bitArc k i stay
  obtain ⟨P,s,c,h,l,r,o,z⟩ := t.get
  have sc := c.mono u
  have mt := h.enlarge c u
  have ry := atom_radius Y (show (Y.cost:ℝ) ≤ 1 by simp [Y,bitArc])
  have mz : Paths.mass (P.seq (atom Y)).direct ≤ 1/2 := by
    change Paths.mass (join [Y] P.direct) ≤ _
    rw [mass_join,mass_cons,mass_nil,add_zero]
    change (1/2:ℝ)^1 * Paths.mass P.direct ≤ _
    rw [pow_one]
    linarith [P.mass]
  have ha := t.base
  have hb := t.excess
  refine ⟨by linarith,hb,Net.plus Z (P.seq (atom Y)) le_rfl mz,
    (s.seq (atom_solves V Y)).plus Z le_rfl mz,?_,?_,?_,?_,?_,?_⟩
  · intro v hv y x nz
    rcases List.mem_cons.mp hv with rfl|mem
    · rw [Bit.stay_ne nz]
      exact fun _ _ => Iff.rfl
    exact ((rise_scope hi).join sc) v mem y x nz
  · have g : (P.seq (atom Y)).direct.Meter S 1 :=
      ((rise_meter hi).join mt).mono (by norm_num)
    intro v hv y x nz
    rcases List.mem_cons.mp hv with rfl|mem
    · rw [Bit.stay_ne nz]
      simp [Z,bitArc]
    exact g _ mem y x nz
  · intro v hv y x nz
    rcases List.mem_cons.mp hv with rfl|mem
    · simpa [Z,bitArc]
    exact (ry.direct.join l) v mem y x nz
  · refine (r.seq ry l ry.direct ?_ ?_ ?_ ?_ ?_).plus Z _ mz ?_
    all_goals try simp only [Z,bitArc,Nat.cast_one]
    all_goals linarith
  · change (P.seq (atom Y)).load ≤ f
    rw [seq_load,atom_load,add_zero]
    exact o
  · exact z

theorem primary (V : Fin k → Mat X) (w : List (Fin k)) (u : w.length ≤ 1) :
    Ticket V (datum (Finset I) (word V w)) ∅ ∅ 512 1 0 0 0 := by
  let t : Arc (Finset I) k := ⟨1,w,1,Signed.one,u⟩
  have r := atom_radius t (show (t.cost:ℝ) ≤ 1 by simp [t])
  have c : (atom t).direct.Scope ∅ := by
    intro v hv y x nz
    obtain rfl : v=t := List.mem_singleton.mp hv
    have eq : y=x := by simpa [t,Matrix.one_apply] using nz
    rw [eq]
    exact fun _ _ => Iff.rfl
  refine ⟨by norm_num,le_rfl,atom t,atom_solves V t,c,
    meter_frozen (r.direct.mono (by norm_num)) c (by simp),r.direct,?_,by simp,le_rfl⟩
  simpa using r
end Ticket
end
end Sharp.Schedule

/-! # Programs for the inner operators at all depths
Calling the 512 letters in series and testing before and after the
group builds a new inner operator. -/
namespace Sharp.Schedule
open Finset
open Clock (Mat)
open scoped Matrix Kronecker
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ} {V : Fin k → Mat X}

variable {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}

namespace Deck
variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] {h j : ℕ}
    {A : Deck J I X h}

def Programs (A : Deck J I X h) (V : Fin k → Mat X) (j : ℕ) :=
  ∀ i d, Ticket V (A.act i) (A.host i) (A.host i) 512 (innerCost d h) (innerExtra d h)
    (fee d) (stock j)
omit [Fintype J] [DecidableEq J] in
theorem Programs.letter_run (u : A.Programs V j) (i : J) (d : ℕ) :
    Ticket V (A.letter i) (A.block i) (A.block i) 1 (1+innerCost d h)
      (innerExtra d h) (fee d) (stock j) := (u i d).optional (A.pin i)
omit [Fintype J] in
theorem Programs.group_raw (u : A.Programs V j) (s : Finset J) (hs : s.card = 512) (d : ℕ) :
    Ticket V (pack A.letter s) (A.groupBits s) (A.groupBits s)
      512 (512*(1+innerCost d h)) (innerExtra d h) (512*fee d) (512*stock j) := by
  have e := Ticket.many s A.letters (inner_nn d h) (fun i hi =>
    (u.letter_run i d).enlarge (S:=A.groupBits s)
      (fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩))
  simpa only [hs,Nat.cast_ofNat,mul_one] using e
omit [Fintype J] in
theorem Programs.group (u : A.Programs V j) (s : Finset J) (hs : s.card = 512) (d : ℕ) :
    Ticket V (pack A.letter s) (A.groupBits s) (A.groupBits s) 512
      (innerCost d (512*(h+1))) (innerExtra d (512*(h+1))) (fee d) (stock (j+1)) := by
  have w := u.group_raw s hs (d+1)
  have v := Ticket.bracket (H:=A.groupBits s) (S:=∅)
    (by rw [union_empty]; exact w) (by simp) d (by norm_num)
  have e : window d 0 = 0 := by simp [window]
  rw [card_empty,e,mul_zero,add_zero,A.group_size,hs] at v
  exact v.weaken le_rfl (inner_abs _ _) (inner_room _ _) (fee_room _) (stock_room _)
omit [DecidableEq K] in
theorem Programs.down_program (u : A.Programs V j) (G : Batch K J) (p : K ↪ I)
    (off : Disjoint A.all (univ.map p)) : (A.down G p off).Programs V (j+1) :=
  fun i d => u.group (G.group i) (G.size i) d
end Deck
end
end Sharp.Schedule

/-! # Releasing a whole layer
The complement of all the controls at once is one permutation. It
carries an empty word and requires no ports. -/
namespace Sharp.Schedule
open Finset
open Clock (Mat)
open scoped Matrix Kronecker
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ} {V : Fin k → Mat X}

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Deck
variable {J : Type} [Fintype J] [DecidableEq J] {h t : ℕ} {A : Deck J I X h}

open Kind Paths Net
omit [Fintype J] in
theorem thin_toggles (A : Deck J I X h) (s : Finset J) :
    Signed (pack A.toggles s) := by
  induction s using Finset.induction_on with
  | empty => rw [pack_empty]; exact Signed.one
  | @insert i s no ih =>
    rw [A.changes.adding no]
    exact (Bit.signed (A.pin i) invertBit).mul ih

theorem toggles_safe (A : Deck J I X h) (s : Finset J) {y x : Finset I}
    (nz : pack A.toggles s y x ≠ 0) : FixedOff A.pins y x := by
  induction s using Finset.induction_on generalizing y with
  | empty =>
    have e : y=x := by simpa [Matrix.one_apply] using nz
    rw [e]
    exact fun _ _ => Iff.rfl
  | @insert i s no ih =>
    rw [A.changes.adding no,Matrix.mul_apply] at nz
    obtain ⟨z,_,u⟩ := exists_ne_zero_of_sum_ne_zero nz
    exact (Bit.support (left_ne_zero_of_mul u) (A.mem_pins i)).trans
      (ih (right_ne_zero_of_mul u))

theorem complement (A : Deck J I X h) (V : Fin k → Mat X)
    {D : Finset I} (sub : A.pins ⊆ D) {b : ℝ} (hb : 0 ≤ b) :
    Ticket V (control X (pack A.toggles univ)) D A.hosts 0 0 b 0 0 := by
  let t : Arc (Finset I) k := ⟨pack A.toggles univ,[],0,A.thin_toggles _,le_rfl⟩
  have r := atom_radius t (show (t.cost:ℝ) ≤ 0 by simp [t])
  have c : (atom t).direct.Scope A.pins := by
    intro u hu y x nz
    obtain rfl : u=t := List.mem_singleton.mp hu
    exact A.toggles_safe univ nz
  exact ⟨le_rfl,hb,atom t,atom_solves V t,c.mono sub,meter_frozen r.direct c A.disjoint.symm,
    r.direct,r.mono (by simpa),by simp,le_rfl⟩

theorem open_pass (A : Deck J I X h) {a b p f : ℝ} {n : ℕ} {D : Finset I}
    (v : Ticket V (pack A.letter univ) D A.hosts p a b f n) (sub : A.pins ⊆ D) :
    Ticket V (pack A.act univ) D A.hosts (3*p) (3*a) b (3*f) (3*n) := by
  have w := ((A.complement V sub v.excess).mul v).cube
  rw [A.release,zero_add,zero_add,zero_add,zero_add] at w
  exact w
end Deck
end
end Sharp.Schedule

/-! # Recursive passes
A pass of length 1024 times the next length runs two batches of three
shorter passes. At every level we test both the host and the current
bits at both endpoints. -/
namespace Sharp.Schedule
open Finset
open Clock (Mat)
open scoped Matrix Kronecker
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ} {V : Fin k → Mat X}

variable {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}

namespace Deck
variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] {h t j : ℕ}
    {A : Deck J I X h}

def Layer (I : Type) [Fintype I] [DecidableEq I] (V : Fin k → Mat X) (t : ℕ) :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] {h j d : ℕ} {A : Deck J I X h} {D : Finset I},
  A.Programs V j → Fintype.card J = 1024^t → Disjoint A.all D → Fintype.card J ≤ D.card →
    Ticket V (pack A.letter univ) (A.all ∪ D) A.hosts (passMeter d (1024^t))
      (passCost d (1024^t) h) (passExtra d (1024^t) h) (fee d) (stock (j+2*t+1))

theorem zero_pass (I : Type) [Fintype I] [DecidableEq I] (V : Fin k → Mat X) : Layer I V 0 := by
  intro J _ _ h j d A D u size _ _
  rw [pow_zero] at size
  have e := Ticket.many univ A.letters (inner_nn (d+1) h) (fun i _ =>
    (u.letter_run i (d+1)).enlarge (A.block_sub i))
  rw [card_univ,size,Nat.cast_one,one_mul,one_mul,one_mul,one_mul] at e
  have v := (e.widen (subset_union_left (s₂:=D))).bracket A.disjoint d (by norm_num)
  rw [A.pins_size,A.hosts_size,size] at v
  rw [pow_zero,mul_zero,add_zero]
  exact v.weaken (base_meter _) (pass_abs _ _ _ (base_meter _)) (base_room _ _)
    (by linarith only [fee_room d,fee_nn (d+1)]) (by have g := stock_room j; omega)

theorem Layer.half (ih : Layer I V t) (u : A.Programs V j) (G : Batch K J)
    {D E : Finset I} (p : K ↪ I) (size : Fintype.card K = 1024^t)
    (off : Disjoint A.all D) (ps : univ.map p ⊆ D) (es : E ⊆ D)
    (free : Disjoint (univ.map p) E) (len : Fintype.card K ≤ E.card) (d : ℕ) :
    Ticket V (pack A.letter G.area) (A.all ∪ D) A.all
      (3*passMeter (d+1) (1024^t)) (3*passCost (d+1) (1024^t) (512*(h+1)))
      (passExtra (d+1) (1024^t) (512*(h+1))) (3*fee (d+1)) (3*stock (j+1+2*t+1)) := by
  let B := A.down G p (off.mono_right ps)
  have bh : B.hosts ⊆ A.all := A.down_host G p _
  have bp : B.pins ⊆ D := ps
  have be : Disjoint B.all E := disjoint_union_left.mpr ⟨off.mono bh es,free⟩
  have x := ih (d:=d+1) (u.down_program G p (off.mono_right ps)) size be len
  have w := B.open_pass x (subset_union_right.trans subset_union_left)
  rw [A.down_value] at w
  have scope : B.all ∪ E ⊆ B.hosts ∪ D :=
    union_subset (union_subset subset_union_left (bp.trans subset_union_right))
      (es.trans subset_union_right)
  exact w.lift (scope.trans (union_subset_union bh (Subset.refl _))) bh off.symm scope

theorem Layer.next (ih : Layer I V t) : Layer I V (t+1) := by
  intro J _ _ h j d A D u size off len
  rw [pow_succ',show (1024:ℕ)^t = Fintype.card (Fin (1024^t)) from (Fintype.card_fin _).symm] at size
  obtain ⟨G,H,split,dis⟩ := Batch.split size
  obtain ⟨p,E,ps,es,free,room⟩ := Batch.allocate (K:=Fin (1024^t))
    (D:=D) (by omega)
  have g := ih.half u G p (Fintype.card_fin _) off ps es free room d
  have h' := ih.half u H p (Fintype.card_fin _) off ps es free room d
  have x := g.mul h'
  rw [← A.letters.union dis,split] at x
  have v := x.bracket A.disjoint d (by linarith only [meter_nn (d+1) (1024^t)])
  rw [A.pins_size,A.hosts_size,size,Fintype.card_fin] at v
  rw [pow_succ']
  exact v.weaken (next_meter _ _) (pass_abs _ _ _ (next_meter _ _)) (next_room _ _ _)
    (next_fee _) (next_stock _ _)

theorem pass (I : Type) [Fintype I] [DecidableEq I] (V : Fin k → Mat X) (t : ℕ) : Layer I V t := by
  induction t with
  | zero => exact zero_pass I V
  | succ t ih => exact ih.next
end Deck
end
end Sharp.Schedule

/-! # The initial layer
Pad the primary letters with identity operators. The controls occupy
one side of a disjoint sum and the other side is the reserve. -/
namespace Sharp.Schedule
open Finset
open Clock (Mat word)
open scoped Matrix Kronecker
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ} {V : Fin k → Mat X}

namespace Start
variable {m t : ℕ}

abbrev Bits (m : ℕ) := Fin m ⊕ Fin m
abbrev Labels (m : ℕ) := Finset (Bits m)

def primary (k : ℕ) (i : Fin m) : List (Fin k) := if h : i.val < k then [⟨i,h⟩] else []

def op (V : Fin k → Mat X) (i : Fin m) : Data (Bits m) X :=
  datum (Labels m) (word V (primary k i))

theorem primary_short (k : ℕ) (i : Fin m) : (primary k i).length ≤ 1 := by
  unfold primary
  split <;> simp

theorem primary_eq (le : k ≤ m) (i : Fin k) : primary k (Fin.castLEEmb le i) = [i] := by
  change primary k (Fin.castLE le i) = _
  simp [primary]

theorem primary_id {i : Fin m} (le : k ≤ m) (no : i ∉ univ.map (Fin.castLEEmb le)) :
    primary k i = [] := by
  have u : ¬ i.val < k := fun lt => no (mem_map.mpr ⟨⟨i.val,lt⟩,mem_univ _,rfl⟩)
  simp [primary,u]
variable (sq : ∀ i, V i * V i = 1) (comm : ∀ i j, V i * V j = V j * V i)

include comm in
theorem ops : Together (op (m:=m) V) := by
  intro i j
  apply Commute.map
  unfold primary
  split <;> split <;> simp [word]
  exact comm _ _
include sq in
theorem involutive (i : Fin m) : op V i * op V i = 1 := by
  rw [op,← map_mul]
  unfold primary
  split <;> simp [word,sq]

def deck (m : ℕ) (sq : ∀ i, V i * V i = 1) (comm : ∀ i j, V i * V j = V j * V i) :
    Deck (Fin m) (Bits m) X 0 where
  pin := Function.Embedding.inl
  host _ := ∅
  act := op V
  size _ := rfl
  apart _ _ _ := by simp
  fresh _ _ := by simp
  idle _ _ _ _ := (across _ _).symm
  together := ops comm
  squares := involutive sq

theorem deck_program : (deck m sq comm).Programs V 0 := by
  intro i d
  exact (Ticket.primary (I:=Bits m) V _ (primary_short k i)).weaken le_rfl
    (inner_large _ _) (inner_nn _ _) (fee_nn _) (Nat.zero_le _)

theorem deck_room :
    Fintype.card (Fin m) ≤ (deck m sq comm).allᶜ.card := by
  rw [card_compl,Deck.all_size]
  simp [Bits]

theorem value (le : k ≤ m) :
    pack (deck m sq comm).act univ = (1 : Mat (Labels m)) ⊗ₖ word V (List.finRange k) := by
  let s := univ.map (Fin.castLEEmb le)
  have a : Together V := fun i j => comm i j
  have e : pack V univ = word V (List.finRange k) := by
    have id : (List.finRange k).toFinset = univ := by ext; simp
    rw [← id,a.list _ (List.nodup_finRange _)]
    rfl
  have red : pack (op V) sᶜ = 1 := by
    apply pack_trivial
    intro i hi
    rw [op,primary_id le (mem_compl.mp hi)]
    exact map_one _
  change pack (op V) univ = datum (Labels m) (word V (List.finRange k))
  have b : Together (op (m:=m) V) := ops comm
  rw [← union_compl s,b.union disjoint_compl_right,red,mul_one,← e,hom_pack]
  rw [b.image]
  apply pack_congr
  intro i _
  rw [op,primary_eq]
  simp [word]
include sq comm in
theorem network (t : ℕ) (le : k ≤ 1024^t) :
    ∃ P : Net (Labels (1024^t)) k,
      P.Solves V ((1 : Mat (Labels (1024^t))) ⊗ₖ word V (List.finRange k)) ∧
      P.Radius (passExtra 0 (1024^t) 0 + 3*passCost 0 (1024^t) 0) ∧
      P.load ≤ 3*fee 0 ∧ P.n ≤ 3*stock (0+2*t+1) := by
  let A := deck (1024^t) sq comm
  have q := Deck.pass _ V t (d:=0) (deck_program sq comm) (Fintype.card_fin _)
    disjoint_compl_right (deck_room sq comm)
  have w := A.open_pass q (subset_union_right.trans subset_union_left)
  obtain ⟨P,s,_,_,_,r,l,n⟩ := w.get
  rw [value sq comm le] at s
  exact ⟨P,s,r,l,n⟩
end Start
end
end Sharp.Schedule
