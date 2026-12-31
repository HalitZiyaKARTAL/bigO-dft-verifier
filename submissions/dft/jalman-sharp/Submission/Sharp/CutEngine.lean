import Submission.Sharp.ScheduleShort

set_option autoImplicit false

set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

/-! # Telescoping adjacent thresholds in a short-product network -/
namespace Sharp.Abel.Cut
open Finset Sharp.Schedule
open Sharp.Clock (Mat word)
open scoped Matrix Kronecker
noncomputable section
variable {L X : Type} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X]
  {k : ℕ} {V : Fin k → Mat X}
variable {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}
open Paths Net

/-- When raising the threshold by one, a new path first visits a port
removed at this level. Its prefix uses the old direct paths. Its suffix
uses the new ones. This gives one factorization per old port. -/
def Bridge (V : Fin k → Mat X) (P Q : Net L k) :=
  ∃ (s : Fin P.n → Finset L) (u : Fin P.n → Paths L k),
    (∀ i, s i ⊆ (P.port i).live) ∧ (∀ i, ∃ j, u i = Q.post j) ∧
    eval V Q.direct - eval V P.direct =
      ∑ i, eval V (u i) * cut X (s i) * eval V (P.pre i)
variable {P Q R T : Net L k}

theorem Bridge.atom (V : Fin k → Mat X) (a : Arc L k) :
    Bridge V (Net.atom a) (Net.atom a) := by
  refine ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
  simp +instances [Net.atom]

theorem Bridge.plus (h : Bridge V P Q) (a : Arc L k) (cost : 1 ≤ a.cost)
    (p : mass P.direct ≤ 1/2) (q : mass Q.direct ≤ 1/2) :
    Bridge V (Net.plus a P cost p) (Net.plus a Q cost q) := by
  obtain ⟨s,u,l,r,e⟩ := h
  exact ⟨s,u,l,r,by
    change eval V (a::Q.direct) - eval V (a::P.direct) = _
    rw [eval_cons,eval_cons,add_sub_add_left_eq_sub]
    exact e⟩

theorem Bridge.seq (h : Bridge V P Q) (k' : Bridge V R T) :
    Bridge V (P.seq R) (Q.seq T) := by
  obtain ⟨s,u,l,r,e⟩ := h
  obtain ⟨w,v,a,b,f⟩ := k'
  refine ⟨merge s w,merge (fun i => join T.direct (u i)) v,?_,?_,?_⟩
  · intro i
    induction i using Fin.addCases <;> simp only [Net.seq,merge_l,merge_r]
    · exact l _
    · exact a _
  · intro i
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨j,z⟩ := r i
      exact ⟨j.castAdd T.n,by simp only [Net.seq,merge_l,z]⟩
    | right i =>
      obtain ⟨j,z⟩ := b i
      exact ⟨j.natAdd Q.n,by simp only [Net.seq,merge_r,z]⟩
  · have expand : eval V T.direct * eval V Q.direct - eval V R.direct * eval V P.direct =
        eval V T.direct * (eval V Q.direct - eval V P.direct) +
        (eval V T.direct - eval V R.direct) * eval V P.direct := by
      rw [Matrix.mul_sub,Matrix.sub_mul,sub_add_sub_cancel]
    dsimp +instances only [Net.seq]
    rw [Fin.sum_univ_add (a:=P.n) (b:=R.n),eval_join,eval_join,expand,e,f,
      Matrix.mul_sum,Matrix.sum_mul]
    simp only [merge_l,merge_r,eval_join,Matrix.mul_assoc]

theorem Bridge.mark (V : Fin k → Mat X) {s t : Port L} (sub : t.live ⊆ s.live) :
    Bridge V (Net.mark s k) (Net.mark t k) := by
  refine ⟨fun _ => s.live \ t.live,fun _ => [emptyArc L k],
    fun _ => sdiff_subset,fun _ => ⟨(0 : Fin 1),rfl⟩,?_⟩
  have b : mask t.liveᶜ - mask s.liveᶜ = mask (s.live \ t.live) := by
    ext i j
    by_cases u : i = j
    · subst j
      by_cases a : i ∈ t.live
      · simp [mask_entry,a,sub a]
      · by_cases e : i ∈ s.live <;> simp [mask_entry,e,a]
    · simp [mask_entry,u]
  simp +instances [Net.mark,Arc.eval,passArc,emptyArc,word,cut]
  rw [← b]
  ext i j
  simp [Matrix.kroneckerMap_apply,sub_mul]

theorem Bridge.bracket (h : Bridge V P Q) {s t : Port L} (sub : t.live ⊆ s.live) :
    Bridge V (P.bracket s) (Q.bracket t) :=
  ((Bridge.mark V sub).seq h).seq (Bridge.mark V sub)

theorem bad_sub (d : ℕ) (S : Finset I) : bad (d+1) S ⊆ bad d S := by
  intro i h
  refine mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt ?_ (mem_filter.mp h).2⟩
  unfold window
  gcongr
  norm_num

theorem test_sub (d : ℕ) (H S : Finset I) :
    (test (d+1) H S).live ⊆ (test d H S).live :=
  union_subset_union (bad_sub d H) (bad_sub d S)
end
end Sharp.Abel.Cut

/-! # Linked networks at all thresholds -/
namespace Sharp.Abel.Cut
open Finset Sharp.Schedule
open Sharp.Clock (Mat)
open scoped Matrix Kronecker
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ} {V : Fin k → Mat X}

variable {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}

abbrev Level := ℕ → ℝ

def windows (d n : ℕ) : Level := fun i => window (i+d) n
def rents (d : ℕ) : Level := fun i => rent (i+d)

/-- A certificate valid simultaneously at every additive offset to
the base threshold. The witnesses are linked at consecutive levels. -/
structure Cascade (V : Fin k → Mat X) (A : Data I X)
    (D H : Finset I) (p a b f : Level) (n : ℕ) : Prop where
  base : 0 ≤ a
  excess : 0 ≤ b
  get : ∃ P : ℕ → Net (Finset I) k,
    (∀ i, Bridge V (P i) (P (i+1))) ∧ ∀ i,
      (P i).Solves V A ∧ (P i).direct.Scope D ∧
      (P i).direct.Meter H (p i) ∧ (P i).direct.Bound (a i) ∧
      (P i).Radius (b i+a i) ∧ (P i).load ≤ f i ∧ (P i).n ≤ n

namespace Cascade
open Paths Net
variable {D E H S : Finset I} {A B : Data I X} {a b p f a' b' p' f' : Level} {n n' : ℕ}

theorem weaken (t : Cascade V A D H p a b f n) (u : p ≤ p') (v : a ≤ a') (w : b ≤ b')
    (g : f ≤ f') (m : n ≤ n') : Cascade V A D H p' a' b' f' n' := by
  obtain ⟨P,e,y⟩ := t.get
  refine ⟨t.base.trans v,t.excess.trans w,P,e,?_⟩
  intro i
  obtain ⟨s,c,h,l,r,o,z⟩ := y i
  exact ⟨s,c,h.mono (u i),l.mono (v i),r.mono (add_le_add (w i) (v i)),
    o.trans (g i),z.trans m⟩

theorem lift (t : Cascade V A D H p a b f n)
    (sub : D ⊆ S ∪ E) (ambient : H ⊆ S) (dis : Disjoint E S) (scope : D ⊆ H ∪ E) :
    Cascade V A (S ∪ E) S p a b f n := by
  obtain ⟨P,e,y⟩ := t.get
  refine ⟨t.base,t.excess,P,e,?_⟩
  intro i
  obtain ⟨s,c,h,l,r,o,z⟩ := y i
  exact ⟨s,c.mono sub,h.lift (c.mono scope) ambient dis,l,r,o,z⟩

theorem widen (t : Cascade V A D H p a b f n) (sub : D ⊆ E) :
    Cascade V A E H p a b f n := by
  obtain ⟨P,e,y⟩ := t.get
  refine ⟨t.base,t.excess,P,e,?_⟩
  intro i
  obtain ⟨s,c,h,l,r,o,z⟩ := y i
  exact ⟨s,c.mono sub,h,l,r,o,z⟩

theorem enlarge (t : Cascade V A H H p a b f n) (sub : H ⊆ S) :
    Cascade V A S S p a b f n := by
  obtain ⟨P,e,y⟩ := t.get
  refine ⟨t.base,t.excess,P,e,?_⟩
  intro i
  obtain ⟨s,c,h,l,r,o,z⟩ := y i
  exact ⟨s,c.mono sub,h.enlarge c sub,l,r,o,z⟩

theorem mul (t : Cascade V A D H p a b f n) (u : Cascade V B D H p' a' b f' n') :
    Cascade V (A*B) D H (p+p') (a+a') b (f+f') (n+n') := by
  obtain ⟨P,e,y⟩ := t.get
  obtain ⟨Q,e',y'⟩ := u.get
  refine ⟨add_nonneg t.base u.base,t.excess,fun i => (Q i).seq (P i),
    fun i => (e' i).seq (e i),?_⟩
  intro i
  obtain ⟨s,c,h,l,r,o,z⟩ := y i
  obtain ⟨s',c',h',l',r',o',z'⟩ := y' i
  have ha : 0 ≤ a i := t.base i
  have hb : 0 ≤ a' i := u.base i
  have hc : 0 ≤ b i := t.excess i
  simp only [Pi.add_apply]
  refine ⟨s'.seq s,c.join c',h.join h',l.join l',
    r'.seq r l' l ?_ ?_ ?_ ?_ ?_,?_,?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · rw [seq_load,add_comm]; exact add_le_add o o'
  · exact (Nat.add_le_add z' z).trans (Nat.add_comm ..).le

theorem basic (V : Fin k → Mat X) (t : Arc (Finset I) k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (c : (atom t).direct.Scope D) (l : ∀ i, (t.cost:ℝ) ≤ a i)
    (m : ∀ i, (atom t).direct.Meter H (p i)) :
    Cascade V (t.eval V) D H p a b 0 0 := by
  refine ⟨ha,hb,fun _ => atom t,fun _ => Bridge.atom V t,?_⟩
  intro i
  have v := atom_radius t (l i)
  exact ⟨atom_solves V t,c,m i,v.direct,
    v.mono (le_add_of_nonneg_left (hb i)),by simp,le_rfl⟩

theorem one (V : Fin k → Mat X) (D H : Finset I) {b : Level} (hb : 0 ≤ b) :
    Cascade V 1 D H 0 0 b 0 0 := by
  let t := emptyArc (Finset I) k
  have e : t.eval V = 1 := Matrix.one_kronecker_one
  rw [←e]
  refine basic V t le_rfl hb ?_ (fun _ => by simp [t,emptyArc]) ?_
  · intro u hu y x nz
    obtain rfl : u=t := List.mem_singleton.mp hu
    have eq : y=x := by simpa [t,emptyArc,Matrix.one_apply] using nz
    rw [eq]
    exact fun _ _ => Iff.rfl
  · intro _ u hu y x nz
    obtain rfl : u=t := List.mem_singleton.mp hu
    have eq : y=x := by simpa [t,emptyArc,Matrix.one_apply] using nz
    simp [eq,t,emptyArc]
theorem many {J : Type} [DecidableEq J] {g : J → Data I X} (s : Finset J)
    (v : Together g) (hb : 0 ≤ b) (h : ∀ i ∈ s, Cascade V (g i) D H p a b f n) :
    Cascade V (pack g s) D H (s.card*p) (s.card*a) b (s.card*f) (s.card*n) := by
  induction s using Finset.induction_on with
  | empty => simpa using one V D H hb
  | @insert i s u ih =>
    rw [v.adding u,card_insert_of_notMem u,Nat.cast_add,Nat.cast_one,
      add_mul,add_mul,add_mul,add_mul,one_mul,one_mul,one_mul,one_mul]
    rw [add_comm _ p,add_comm _ a,add_comm _ f,add_comm _ n]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem cube (t : Cascade V A D H p a b f n) : Cascade V (A^3) D H (3*p) (3*a) b (3*f) (3*n) := by
  rw [pow_succ,pow_two]
  convert (t.mul t).mul t using 1 <;> ring
end Cascade
end
end Sharp.Abel.Cut

/-! # Optional branches and thresholded endpoints -/
namespace Sharp.Abel.Cut
open Finset Sharp.Schedule
open Sharp.Clock (Mat word)
open scoped Matrix Kronecker
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ} {V : Fin k → Mat X}

variable {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}

namespace Cascade
open Paths Net
variable {D H S : Finset I} {A : Data I X} {a b p f : Level} {n : ℕ}
open Kind

theorem bracket (t : Cascade V A D (H ∪ S) p a b f n) (dis : Disjoint H S)
    (d : ℕ) (pos : 0 ≤ p) :
    Cascade V A D H (p + 512*windows d S.card) (p + 512*windows d S.card + 512*windows d H.card)
      (b+a) (f+2*rents d) (n+2) := by
  obtain ⟨P,e,y⟩ := t.get
  have nn (i : ℕ) : 0 ≤ p i + 512*window (i+d) S.card + 512*window (i+d) H.card := by
    have := show 0 ≤ p i from pos i
    unfold window
    positivity
  have nb := add_nonneg t.excess t.base
  refine ⟨nn,nb,fun i => (P i).bracket (test (i+d) H S),?_,?_⟩
  · intro i
    apply (e i).bracket
    rw [show i+1+d = i+d+1 by omega]
    exact test_sub _ _ _
  intro i
  obtain ⟨s,c,h,l,r,o,z⟩ := y i
  refine ⟨s.bracket _,bracket_scope c _,bracket_meter h dis,
    bracket_full h dis,(r.bracket (nb i) _).mono (le_add_of_nonneg_right (nn i)),?_,?_⟩
  · rw [bracket_load]
    change rent (i+d) + _ + rent (i+d) ≤ f i + 2*rent (i+d)
    linarith
  · change 1 + (P i).n + 1 ≤ _
    omega

theorem optional (t : Cascade V A H H 512 a b f n) (i : I) :
    Cascade V (gate i A) (insert i H) (insert i H) 1 (1+a) b f n := by
  let S := insert i H
  have hi : i ∈ S := mem_insert_self ..
  have u : H ⊆ S := subset_insert ..
  let Y := bitArc k i rise
  let Z := bitArc k i stay
  obtain ⟨Q,e,y⟩ := t.get
  have light (P : Net (Finset I) k) : Paths.mass (P.seq (atom Y)).direct ≤ 1/2 := by
    change Paths.mass (join [Y] P.direct) ≤ _
    rw [mass_join,mass_cons,mass_nil,add_zero]
    change (1/2:ℝ)^1 * Paths.mass P.direct ≤ _
    rw [pow_one]
    linarith [P.mass]
  refine ⟨add_nonneg zero_le_one t.base,t.excess,
    fun j => Net.plus Z ((Q j).seq (atom Y)) le_rfl (light _),
    fun j => ((e j).seq (Bridge.atom V Y)).plus Z le_rfl _ _,?_⟩
  intro j
  let P := Q j
  obtain ⟨s,c,h,l,r,o,z⟩ := y j
  have sc := c.mono u
  have mt := h.enlarge c u
  have ry := atom_radius Y (show (Y.cost:ℝ) ≤ 1 by simp [Y,bitArc])
  have mz := light P
  have ha : 0 ≤ a j := t.base j
  have hb : 0 ≤ b j := t.excess j
  simp only [Pi.add_apply,Pi.one_apply]
  refine ⟨(s.seq (atom_solves V Y)).plus Z le_rfl mz,?_,?_,?_,?_,?_,?_⟩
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
  · change (P.seq (atom Y)).load ≤ f j
    rw [seq_load,atom_load,add_zero]
    exact o
  · exact z

theorem primary (V : Fin k → Mat X) (w : List (Fin k)) (u : w.length ≤ 1) :
    Cascade V (datum (Finset I) (word V w)) ∅ ∅ 512 1 0 0 0 := by
  let t : Arc (Finset I) k := ⟨1,w,1,Signed.one,u⟩
  have r := atom_radius t (show (t.cost:ℝ) ≤ 1 by simp [t])
  have c : (atom t).direct.Scope ∅ := by
    intro v hv y x nz
    obtain rfl : v=t := List.mem_singleton.mp hv
    have eq : y=x := by simpa [t,Matrix.one_apply] using nz
    rw [eq]
    exact fun _ _ => Iff.rfl
  refine basic V t zero_le_one le_rfl c (fun _ => by simp [t]) ?_
  intro i
  change (atom t).direct.Meter ∅ (512:ℝ)
  exact meter_frozen (r.direct.mono (by norm_num)) c (by simp)
end Cascade
end
end Sharp.Abel.Cut

/-! # Compiled layers for all threshold offsets -/
namespace Sharp.Abel.Cut
open Finset Sharp.Schedule
open Sharp.Clock (Mat)
open scoped Matrix Kronecker
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ} {V : Fin k → Mat X}

variable {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}

def innerCosts (d h : ℕ) : Level := fun i => innerCost (i+d) h
def innerExtras (d h : ℕ) : Level := fun i => innerExtra (i+d) h
def meters (d n : ℕ) : Level := fun i => passMeter (i+d) n
def passCosts (d n h : ℕ) : Level := fun i => passCost (i+d) n h
def passExtras (d n h : ℕ) : Level := fun i => passExtra (i+d) n h
def fees (d : ℕ) : Level := fun i => fee (i+d)
variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] {h t j : ℕ}
    {A : Deck J I X h}

def Compiled (A : Deck J I X h) (V : Fin k → Mat X) (j : ℕ) :=
  ∀ i d, Cascade V (A.act i) (A.host i) (A.host i) 512 (innerCosts d h) (innerExtras d h)
    (fees d) (stock j)
omit [Fintype J] [DecidableEq J] in
theorem Compiled.letter_run (u : Compiled A V j) (i : J) (d : ℕ) :
    Cascade V (A.letter i) (A.block i) (A.block i) 1 (1+innerCosts d h)
      (innerExtras d h) (fees d) (stock j) := (u i d).optional (A.pin i)
omit [Fintype J] in
theorem Compiled.group_raw (u : Compiled A V j) (s : Finset J) (hs : s.card = 512) (d : ℕ) :
    Cascade V (pack A.letter s) (A.groupBits s) (A.groupBits s)
      512 (512*(1+innerCosts d h)) (innerExtras d h) (512*fees d) (512*stock j) := by
  have e := Cascade.many s A.letters (b:=innerExtras d h) (fun i => inner_nn (i+d) h) (fun i hi =>
    (u.letter_run i d).enlarge (S:=A.groupBits s)
      (fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩))
  simpa only [hs,Nat.cast_ofNat,mul_one] using e
omit [Fintype J] in
theorem Compiled.group (u : Compiled A V j) (s : Finset J) (hs : s.card = 512) (d : ℕ) :
    Cascade V (pack A.letter s) (A.groupBits s) (A.groupBits s) 512
      (innerCosts d (512*(h+1))) (innerExtras d (512*(h+1))) (fees d) (stock (j+1)) := by
  have w := u.group_raw s hs (d+1)
  have v := Cascade.bracket (H:=A.groupBits s) (S:=∅)
    (by rw [union_empty]; exact w) (by simp) d (fun _ => by change (0:ℝ) ≤ 512; norm_num)
  have e : windows d 0 = 0 := by funext; simp [windows,window]
  rw [card_empty,e,mul_zero,add_zero,A.group_size,hs] at v
  exact v.weaken le_rfl (fun i => inner_abs (i+d) _) (fun i => inner_room (i+d) _)
    (fun i => fee_room (i+d)) (stock_room _)
omit [DecidableEq K] in
theorem Compiled.down_program (u : Compiled A V j) (G : Batch K J) (p : K ↪ I)
    (off : Disjoint A.all (univ.map p)) : Compiled (A.down G p off) V (j+1) :=
  fun i d => u.group (G.group i) (G.size i) d
open Paths Net

theorem complement (A : Deck J I X h) (V : Fin k → Mat X)
    {D : Finset I} (sub : A.pins ⊆ D) {b : Level} (hb : 0 ≤ b) :
    Cascade V (control X (pack A.toggles univ)) D A.hosts 0 0 b 0 0 := by
  let t : Arc (Finset I) k := ⟨pack A.toggles univ,[],0,A.thin_toggles _,le_rfl⟩
  have r := atom_radius t (show (t.cost:ℝ) ≤ 0 by simp [t])
  have c : (atom t).direct.Scope A.pins := by
    intro u hu y x nz
    obtain rfl : u=t := List.mem_singleton.mp hu
    exact A.toggles_safe univ nz
  exact Cascade.basic V t le_rfl hb (c.mono sub) (fun _ => by simp [t])
    (fun _ => meter_frozen r.direct c A.disjoint.symm)

theorem open_pass (A : Deck J I X h) {a b p f : Level} {n : ℕ} {D : Finset I}
    (v : Cascade V (pack A.letter univ) D A.hosts p a b f n) (sub : A.pins ⊆ D) :
    Cascade V (pack A.act univ) D A.hosts (3*p) (3*a) b (3*f) (3*n) := by
  have w := ((complement A V sub v.excess).mul v).cube
  rw [A.release,zero_add,zero_add,zero_add,zero_add] at w
  exact w
end
end Sharp.Abel.Cut

/-! # The recursive pass with linked thresholds -/
namespace Sharp.Abel.Cut
open Finset Sharp.Schedule
open Sharp.Clock (Mat word)
open scoped Matrix Kronecker
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ} {V : Fin k → Mat X}

variable {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}
variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  {h t m j : ℕ} {A : Deck J I X h}

def Layer (I : Type) [Fintype I] [DecidableEq I] (V : Fin k → Mat X) (t : ℕ) :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] {h j d : ℕ} {A : Deck J I X h} {D : Finset I},
  Compiled A V j → Fintype.card J = 1024^t → Disjoint A.all D → Fintype.card J ≤ D.card →
    Cascade V (pack A.letter univ) (A.all ∪ D) A.hosts (meters d (1024^t))
      (passCosts d (1024^t) h) (passExtras d (1024^t) h) (fees d) (stock (j+2*t+1))

theorem zero_pass (I : Type) [Fintype I] [DecidableEq I] (V : Fin k → Mat X) : Layer I V 0 := by
  intro J _ _ h j d A D u size _ _
  rw [pow_zero] at size
  have e := Cascade.many univ A.letters (b:=innerExtras (d+1) h)
    (fun i => inner_nn (i+d+1) h) (fun i _ =>
    (u.letter_run i (d+1)).enlarge (A.block_sub i))
  rw [card_univ,size,Nat.cast_one,one_mul,one_mul,one_mul,one_mul] at e
  have v := (e.widen (subset_union_left (s₂:=D))).bracket A.disjoint d (fun _ => by change (0:ℝ) ≤ 1; norm_num)
  rw [A.pins_size,A.hosts_size,size] at v
  rw [pow_zero,mul_zero,add_zero]
  exact v.weaken (fun i => base_meter (i+d))
    (fun i => pass_abs (i+d) _ _ (base_meter (i+d))) (fun i => base_room (i+d) _)
    (fun i => by
      change fee (i+d+1)+2*rent (i+d) ≤ fee (i+d)
      linarith only [fee_room (i+d),fee_nn (i+d+1)]) (by have g := stock_room j; omega)

theorem Layer.half (ih : Layer I V t) (u : Compiled A V j) (G : Batch K J)
    {D E : Finset I} (p : K ↪ I) (size : Fintype.card K = 1024^t)
    (off : Disjoint A.all D) (ps : univ.map p ⊆ D) (es : E ⊆ D)
    (free : Disjoint (univ.map p) E) (len : Fintype.card K ≤ E.card) (d : ℕ) :
    Cascade V (pack A.letter G.area) (A.all ∪ D) A.all
      (3*meters (d+1) (1024^t)) (3*passCosts (d+1) (1024^t) (512*(h+1)))
      (passExtras (d+1) (1024^t) (512*(h+1))) (3*fees (d+1)) (3*stock (j+1+2*t+1)) := by
  let B := A.down G p (off.mono_right ps)
  have bh : B.hosts ⊆ A.all := A.down_host G p _
  have bp : B.pins ⊆ D := ps
  have be : Disjoint B.all E := disjoint_union_left.mpr ⟨off.mono bh es,free⟩
  have x := ih (d:=d+1) (u.down_program G p (off.mono_right ps)) size be len
  have w := open_pass B x (subset_union_right.trans subset_union_left)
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
  have v := x.bracket A.disjoint d (fun i => by
    change (0:ℝ) ≤ 3*passMeter (i+d+1) (1024^t)+3*passMeter (i+d+1) (1024^t)
    linarith only [meter_nn (i+d+1) (1024^t)])
  rw [A.pins_size,A.hosts_size,size,Fintype.card_fin] at v
  rw [pow_succ']
  exact v.weaken (fun i => next_meter (i+d) _)
    (fun i => pass_abs (i+d) _ _ (next_meter (i+d) _)) (fun i => next_room (i+d) _ _)
    (fun i => next_fee (i+d)) (next_stock _ _)

theorem pass (I : Type) [Fintype I] [DecidableEq I] (V : Fin k → Mat X) (t : ℕ) : Layer I V t := by
  induction t with
  | zero => exact zero_pass I V
  | succ t ih => exact ih.next
open Start
variable (sq : ∀ i, V i * V i = 1) (comm : ∀ i j, V i * V j = V j * V i)

theorem initial_program : Compiled (deck m sq comm) V 0 := by
  intro i d
  exact (Cascade.primary (I:=Bits m) V _ (primary_short k i)).weaken le_rfl
    (fun j => inner_large (j+d) _) (fun j => inner_nn (j+d) _)
    (fun j => fee_nn (j+d)) (Nat.zero_le _)
include sq comm in
theorem linked (t : ℕ) (le : k ≤ 1024^t) :
    ∃ P : ℕ → Net (Labels (1024^t)) k,
      (∀ i, Bridge V (P i) (P (i+1))) ∧ ∀ i,
      (P i).Solves V ((1 : Mat (Labels (1024^t))) ⊗ₖ word V (List.finRange k)) ∧
      (P i).Radius (passExtra i (1024^t) 0 + 3*passCost i (1024^t) 0) ∧
      (P i).load ≤ 3*fee i ∧ (P i).n ≤ 3*stock (0+2*t+1) := by
  let A := deck (1024^t) sq comm
  have q := pass _ V t (d:=0) (initial_program sq comm) (Fintype.card_fin _)
    disjoint_compl_right (deck_room sq comm)
  have w := open_pass A q (subset_union_right.trans subset_union_left)
  obtain ⟨P,j,h⟩ := w.get
  refine ⟨P,j,?_⟩
  intro i
  obtain ⟨s,_,_,_,r,l,n⟩ := h i
  rw [value sq comm le] at s
  exact ⟨s,r,l,n⟩
end
end Sharp.Abel.Cut

/-! # Quantitative levels for a single bottleneck -/
namespace Sharp.Abel.Cut
open Finset Sharp.Schedule
open Sharp.Clock (Mat word)
open scoped Matrix Kronecker
noncomputable section
variable {L X : Type} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X]
  {k : ℕ} {V : Fin k → Mat X}
variable {d : ℕ}
open Start Paths

def size (b : ℕ) := magnitude (b.sqrt+1)
def levels (b : ℕ) := 2*size b
abbrev Extra (b : ℕ) := Labels (size b)

def radius (b d : ℕ) := 1000000000000 * (b.sqrt+1) * (d+1)
def ports (b : ℕ) := 2^(62*(b.sqrt+1))
variable {b : ℕ}

theorem size_pos (b : ℕ) : 0 < size b := by unfold size magnitude; positivity

theorem levels_pos (b : ℕ) : 0 < levels b := Nat.mul_pos (by decide) (size_pos b)

theorem levels_le (hb : 1 ≤ b) : levels b ≤ 8192*b := by
  have a : 1 ≤ b.sqrt := Nat.sqrt_pos.mpr hb
  have e := padding (r:=b.sqrt+1) (by omega)
  unfold levels size
  have u : (b.sqrt+1)*(b.sqrt+1) ≤ 4*b := by
    nlinarith only [Nat.sqrt_le b,a]
  omega

theorem extra_card (b : ℕ) : Fintype.card (Extra b) = 2^levels b := by
  simp [Extra,Labels,Bits,levels,two_mul]
omit [DecidableEq L] in
theorem netsmall {P : Net L k} {d : ℕ} (a : P.load ≤ 3*fee d) :
    (∑ i, (P.port i).live.card) * 2^(10*d) ≤ Fintype.card L := by
  have e : (∑ i, ((P.port i).live.card:ℝ)) ≤ Fintype.card L * P.load := by
    rw [Net.load,mul_sum]
    exact sum_le_sum fun i _ => (P.port i).smaller
  have r : rent d * (2:ℝ)^(10*d) = 1/1024 := by
    rw [rent,pow_succ',pow_mul,show (2:ℝ)^10=1024 by norm_num,one_div,inv_pow]
    field_simp
  have v : P.load * (2:ℝ)^(10*d) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right a (by positivity)).trans
    unfold fee
    rw [mul_assoc,mul_assoc,r]
    norm_num
  have y := (mul_le_mul_of_nonneg_right e (show 0 ≤ (2:ℝ)^(10*d) by positivity)).trans
    ((mul_assoc _ _ _).le.trans (mul_le_of_le_one_right (by positivity) v))
  exact_mod_cast y

theorem no_ports {P : Net L k} {A : Mat (L × X)} (h : P.Solves V A)
    (none : (∑ i, (P.port i).live.card) = 0) : Paths.eval V P.direct = A := by
  obtain ⟨W,e,u⟩ := h
  have z (i) : (P.port i).live = ∅ :=
    card_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp none i (mem_univ _))
  have f (i) : W i = 0 := by
    rw [e i,z]
    simp [cut,mask]
  simpa only [Net.val,f,Matrix.mul_zero,sum_const_zero,add_zero] using u

theorem radius_le (b d : ℕ) :
    passExtra d (size b) 0 + 3*passCost d (size b) 0 ≤ (radius b d:ℝ) := by
  unfold passExtra passCost span radius size
  push_cast
  simp only [mul_one]
  have g := sqrt_bound (r:=b.sqrt+1) (by omega)
  push_cast at g
  have m := mul_le_mul_of_nonneg_left g (show 0 ≤ (d:ℝ)+8 by positivity)
  have z := mul_nonneg (show 0 ≤ (d:ℝ) by positivity)
    (show 0 ≤ (b.sqrt:ℝ)+1 by positivity)
  linarith only [m,z,Nat.cast_nonneg (α:=ℝ) b.sqrt]

structure Engine (V : Fin k → Mat X) (b : ℕ) where
  net : ℕ → Net (Extra b) k
  step : ∀ i, Bridge V (net i) (net (i+1))
  rad : ∀ i, (net i).Radius (radius b i)
  num : ∀ i, (net i).n ≤ ports b
  vol : ∀ i, (∑ j, ((net i).port j).live.card) * 2^(10*i) ≤ Fintype.card (Extra b)
  full : eval V (net (levels b)).direct =
    (1 : Mat (Extra b)) ⊗ₖ word V (List.finRange k)

theorem engine {b : ℕ} (le : k ≤ b) (sq : ∀ i, V i * V i = 1)
    (comm : ∀ i j, V i * V j = V j * V i) : Nonempty (Engine V b) := by
  have fit : k ≤ size b := le.trans ((Nat.lt_succ_sqrt b).le.trans (covers _))
  obtain ⟨P,e,h⟩ := linked sq comm (height (b.sqrt+1)) fit
  have s (i) := netsmall (h i).2.2.1
  refine ⟨⟨P,e,fun i => (h i).2.1.mono (radius_le _ _),?_,s,?_⟩⟩
  · intro i
    exact (h i).2.2.2.trans ((count _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (level_le (by omega)))))
  · apply no_ports (h _).1
    by_contra nz
    have high : 2^levels b < (2:ℕ)^(10*levels b) :=
      Nat.pow_lt_pow_right (by decide) (by have := levels_pos b; omega)
    have y := high.trans_le ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero nz)).trans (s _))
    exact (Nat.lt_irrefl _ (y.trans_eq (extra_card b)))
end
end Sharp.Abel.Cut
