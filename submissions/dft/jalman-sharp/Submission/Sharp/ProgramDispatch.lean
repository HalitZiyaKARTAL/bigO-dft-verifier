import Submission.Sharp.ProgramCases
import Submission.Sharp.ProgramFuse

set_option autoImplicit false

set_option maxRecDepth 7200

/-! # Numbering the root, compressed labels and final singleton -/
namespace Sharp.Uniform.Zed.Tree
open Finset Abel.Shared Abel.Shared.Branch

open scoped Classical
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 180000
set_option synthInstance.maxSize 540
variable {ι κ μ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {d : Bench mode μ}
    {f : κ → ι} {g : μ → κ} {q l k n : ι → ℕ}

attribute [local irreducible] digit rounds count

def span (n q l : ℕ) := if l ≤ rounds q then n * Fintype.card (Leaf q l) else 1

theorem limit {J : Type} [Fintype J] {q l n : ℕ}
    (big : 128 ≤ q) (u : Fintype.card J = n) (h : n ≤ 2^q) :
    span n q l ≤ 2^(tags*q) := by
  rw [span]
  split
  next e =>
    have g : l ≤ q := e.trans ((Nat.le_succ _).trans (rounds_bound (by omega)))
    have w := label_card (J:=J) (q:=q) (u.le.trans h) g
    rw [Fintype.card_prod,u] at w
    exact (Nat.mul_le_mul_left _ (shape_card_bound q l)).trans w
  next => exact Nat.one_le_pow _ _ (by decide)

theorem last_span (q n : ℕ) : span n q (rounds q+1) = 1 :=
  ite_eq_right (Nat.not_succ_le_self _)

theorem base_span (q n : ℕ) : span n q 0 = n := by
  rw [span,ite_eq_left (Nat.zero_le _),root_count,mul_one]
variable {J : ι → Type} (j : Space b J) (t : Depth b q l)

theorem span_eq (i) : span (j.n i) (q i) (l i) = (j.prod t.leaves).n i := by
  rw [span,ite_eq_left (t.le i),t.leaves.card]
  rfl

def enc (i) : (J i × Leaf (q i) (l i)) ≃ Fin (span (j.n i) (q i) (l i)) :=
  ((j.prod t.leaves).id i).trans (finCongr (span_eq j t i).symm)

theorem enc_rank (i) (v) : (enc j t i v).val = (j.prod t.leaves).rank i v := rfl

theorem src {w : b.PolyWord fun i => span (j.n i) (q i) (l i)} :
    Func (Space.fin w) (j.prod t.leaves) (fun i => (enc j t i).symm) := by
  constructor
  intro κ c f e u h
  refine h.congr ?_
  intro i
  rw [←enc_rank,Equiv.apply_symm_apply]
  rfl

theorem dst {w : b.PolyWord fun i => span (j.n i) (q i) (l i)} :
    Func (j.prod t.leaves) (Space.fin w) (fun i => enc j t i) :=
  ⟨fun _ _ h => h⟩
variable (h : Allow b q)

def levels := Space.fin (h.rounds_word.add (.wc 1))

theorem deck : Depth (levels h).scan (fun i => q i.1) (fun i => i.2.val) :=
  ⟨h.via (levels h).base,(levels h).token,fun i => Nat.le_of_lt_succ i.2.isLt⟩

def atLevel (i : ι) (k : ℕ) (u : k ≤ rounds (q i)) :
    J i × Leaf (q i) k ≃ Fin (span (j.n i) (q i) k) :=
  enc (j.via (levels h).base) (deck h) ⟨i,⟨k,Nat.lt_succ_of_le u⟩⟩

theorem at_level_eq {f : κ → ι} {l : κ → ℕ} (e : c.PolyReads b f)
    (t : Depth c (fun i => q (f i)) l) (i : κ) :
    atLevel j h (f i) (l i) (t.le i) = enc (j.via e) t i := rfl

theorem at_level_root (i : ι) (v : J i) :
    (atLevel j h i 0 (Nat.zero_le _) (v,root (q i))).val = j.rank i v := by
  let a : Σ i, Fin (rounds (q i)+1) := ⟨i,⟨0,Nat.succ_pos _⟩⟩
  let x := (deck h).leaves
  have u : x.n a = 1 := (x.card a).symm.trans (root_count _)
  have p : x.rank a (root (q i)) = 0 := by
    have e := (x.id a (root (q i))).isLt
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (e.trans_eq u))
  change x.rank a (root (q i)) + x.n a * j.rank i v = _
  rw [p,u,one_mul,zero_add]
include h in
theorem span_word (w : b.PolyWord l) :
    b.PolyWord fun i => span (j.n i) (q i) (l i) := by
  have d := Decides.le w h.rounds_word
  apply casesN d
  · let e := restricted b (fun i => l i ≤ rounds (q i))
    let t : Depth (b.onlyWhere (fun i => l i ≤ rounds (q i)))
        (fun i => q i.val) (fun i => l i.val) :=
      ⟨h.via e,draw e w,fun i => i.property⟩
    exact ((j.via e).prod t.leaves).size.congr fun i => (span_eq _ t i).symm
  · exact (WordIn.wc 1).congr fun i => (ite_eq_right i.property).symm
end
end Sharp.Uniform.Zed.Tree

/-! # The prepared terminal program, including the high-degree corrections -/
namespace Sharp.Uniform.Zed
open Finset Abel.Moment
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 1500
variable {ι κ μ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {d : Bench mode μ}
    {f : κ → ι} {g : μ → κ} {q m k n : ι → ℕ}

namespace Cert
open Abel.Shared (Program Pair lone value_lone select_terminal)
attribute [local irreducible] tower
section
variable {X J D Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup D] [Fintype D]
  [DecidableEq D] {S : Abel.Spectrum X} {G : Abel.Tone D} {q m : ℕ}
  {goal : J → X → ℂ} {child : Z → X → ℂ}

def ended (a : Data q m) (h : Good a) (u : 128 ≤ q)
    (r : ∀ x y, G.χ x y ^ m = 1) (v : J → Pair S G) (e : ∀ j, goal j = (v j).value)
    (z : Z) (c : ∀ i ξ, child i ξ = 1) : Program q 0 S G goal child where
  line j i := (v j).scale (residue a i)
  first _ _ := z
  second _ _ := z
  phases j _ := lone (v j) q
  keep := Prod.fst
  extra _ := ∅
  alpha t := if t.2=∅ then (weight a t.1 : ℂ) else 0
  beta t := -(correction (weight a) t.val : ℂ)
  wa := by
    intro t
    split
    · exact CWeak.rat ((height a _).mono (tower.depth _ (by decide)))
    · exact CWeak.zero
  wb t := (CWeak.rat (correction_height (height a) t.val)).neg
  eq := by
    intro j ξ H E C hC
    have hpos : 0 < q := by omega
    simp only [Pair.value_scale] at hC
    have p : (v j).value ξ ^ m = 1 := r _ _
    rw [Fintype.sum_prod_type]
    simp only [c,mul_one,ite_mul,zero_mul,sum_ite_eq',mem_univ,
      ite_eq_left (by trivial : True),value_lone _ _ hpos,e j]
    exact select_terminal h.2.1 h.2.2 p H E C hC
end
end Cert
open Abel.Shared (Program Pair count rounds digit)
attribute [local irreducible] digit rounds count tower
variable {D X J Z : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {x : Space b X} {s : Space b D} {j : Space b J} {z : Space b Z}
    {S : ∀ i, Abel.Spectrum (X i)} {G : ∀ i, Abel.Tone (D i)}
    {goal : ∀ i, J i → X i → ℂ} {child : ∀ i, Z i → X i → ℂ}

theorem terminal_ready (t : Cert.Scope b q m) (g : GroupOps s)
    (r : ∀ i a d, (G i).χ a d ^ m i = 1)
    (v : ∀ i, J i → Pair (S i) (G i))
    (pv : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, ∀ e : c.PolyReads b f,
      ∀ u : ∀ i, J (f i), c.PolyWord (fun i => j.rank (f i) (u i)) →
      Trace (x.via e) (s.via e) (fun i => v (f i) (u i)))
    (e : ∀ i j, goal i j = (v i j).value)
    (k : ∀ i, Z i) (bnd : b.PolyWord fun i => z.rank i (k i))
    (tr : ∀ i u ξ, child i u ξ = 1) :
    ∃ p : ∀ i, Program (q i) 0 (S i) (G i) (goal i) (child i),
      Prepared t.word x s j z p := by
  obtain ⟨a,h,u⟩ := Cert.search t
  refine ⟨fun i => Cert.ended (a i) (u i) (t.big i) (r i) (v i) (e i) (k i) (tr i),?_⟩
  constructor
  · intro κ c f w i y
    constructor
    intro μ d g' w' j y'
    let h' := Cert.Ready.via h (w'.next w)
    exact ((pv w i y).via w').scale (g.via (w'.next w)) (h'.res_word (u:=j) y')
  · intro κ c f w z m n
    have d : c.Decides (fun i => (z i).2 = ∅) :=
      (Decides.eq n.card (.wc 0)).of_iff fun _ => card_eq_zero.symm
    exact ⟨Money.branch d (Money.cast ((Cert.Ready.via h w).value
      (fun _ => (u _).1) m)) Money.zero,m⟩
  · intro κ c f w i y z m n
    exact ⟨draw w bnd,draw w bnd⟩
  · intro κ c f w z m
    exact ⟨(Money.cast ((Cert.Ready.via h w).correction_weight
      (fun _ => (u _).1) m)).neg,Mask.empty _⟩
  · intro κ c f w i y z m
    constructor
    intro μ d g' w' j y'
    apply Trace.cases (Decides.eq y' (.wc 0))
    · refine (((pv w i y).via w').via (restricted d _)).congr fun i => ?_
      exact (ite_eq_left i.property).symm
    · refine Trace.blank.congr fun i => ?_
      exact (ite_eq_right i.property).symm
end
end Sharp.Uniform.Zed

/-! # Effective access to one contiguous sublist of a character list -/
namespace Sharp.Uniform.Zed
open Finset Abel.Moment
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 1500
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {l k n : ι → ℕ}

open Abel.Shared (Pair count rounds digit)
attribute [local irreducible] digit rounds count tower
variable {D X J Z : ι → Type} [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {x : Space b X}
    {s : Space b D} {j : Space b J} {z : Space b Z} {S : ∀ i, Abel.Spectrum (X i)}
    {G : ∀ i, Abel.Tone (D i)}

namespace Tree
open Abel.Shared (chi_zero)
section
variable {D : Type} [AddCommGroup D] [Fintype D] [DecidableEq D]
  {n k l : ℕ}

def pad (e : l*k=n) (r : Fin l) (a : Fin k → D) : Fin n → D :=
  fun i => if ((block e).symm i).1 = r then a ((block e).symm i).2 else 0

theorem pad_χ (e : l*k=n) (r : Fin l) (a : Fin k → D) (G : Abel.Tone D)
    (x : Fin n → D) :
    (G.power (Fin n)).χ x (pad e r a) =
    (G.power (Fin k)).χ (fun i => x (block e (r,i))) a := by
  rw [Abel.Tone.power_χ,←Equiv.prod_comp (block e),Fintype.prod_prod_type,Abel.Tone.power_χ]
  rw [prod_eq_single_of_mem r (mem_univ _)]
  · simp [pad]
  · intro i _ u
    simp [pad,u,chi_zero]
end

variable {hn : b.PolyWord n} {hk : b.PolyWord k}
    {cn : Small b.size fun i => s.n i ^ n i} {ck : Small b.size fun i => s.n i ^ k i}
    {r : ∀ i, Fin (l i)}

omit [(i : ι) → Fintype (D i)] [(i : ι) → DecidableEq (D i)] in
theorem pad_word (u : GroupOps s) (e : ∀ i, l i*k i=n i)
    (y : b.PolyWord fun i => (r i).val) {a : ∀ i, Fin (k i) → D i}
    (w : b.PolyWord fun i => ((Space.fin hk).arr s ck).rank i (a i)) :
    b.PolyWord fun i => ((Space.fin hn).arr s cn).rank i (pad (e i) (r i) (a i)) := by
  refine Space.build (x:=Space.fin hn) (y:=s) (v:=fun i => pad (e i) (r i) (a i)) ?_
  intro κ c f v j p
  have h : c.PolyWord (fun i => (j i).val) := p
  have t := draw v hk
  have fst := (h.div t).congr (fun i => (first_block (e _) (j i)).symm)
  have snd := (h.residue t).congr (fun i => (last_block (e _) (j i)).symm)
  have x := Space.read (x:=Space.fin t) (y:=s.via v)
    (cap:=(ck.reindex _).trans v.size) (u:=fun i => ((block (e _)).symm (j i)).2)
    (v:=fun i => a (f i)) (draw v w) snd
  refine (iteN (Decides.eq fst (draw v y)) x (draw v u.zero)).congr ?_
  intro i
  simp only [pad,←Fin.ext_iff]
  split <;> rfl

theorem cut_tracks (u : GroupOps s) (e : ∀ i, l i*k i=n i)
    (y : b.PolyWord fun i => (r i).val) {a : ∀ i, X i → Fin (n i) → D i}
    (p : Tracks x ((Space.fin hn).arr s cn) S (fun i => (G i).power (Fin (n i))) a) :
    Tracks x ((Space.fin hk).arr s ck) S (fun i => (G i).power (Fin (k i)))
      (fun i ξ j => a i ξ (block (e i) (r i,j))) := by
  constructor
  intro κ c f v z w
  have b' := pad_word (hn:=draw v hn) (hk:=draw v hk) (cn:=(cn.reindex _).trans v.size)
    (ck:=(ck.reindex _).trans v.size) (r:=fun i => r (f i))
    (u.via v) (fun i => e (f i)) (draw v y) (a:=z) w
  exact (p.get v (fun i => pad (e _) (r _) (z i)) b').congr fun _ _ => pad_χ ..

theorem cut_trace (u : GroupOps s) (e : ∀ i, l i*k i=n i)
    (y : b.PolyWord fun i => (r i).val)
    {a : ∀ i, Pair (S i) ((G i).power (Fin (n i)))}
    (p : Trace x ((Space.fin hn).arr s cn) a) :
    Trace x ((Space.fin hk).arr s ck)
      (fun i => (a i).slice (block (e i)) (r i)) :=
  ⟨cut_tracks (r:=r) u e y p.left,cut_tracks (r:=r) u e y p.right⟩
end Tree
end
end Sharp.Uniform.Zed

/-! # Generating all slot characters directly from the original request -/
namespace Sharp.Uniform.Zed
open Finset Abel.Moment
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 1500
variable {ι κ μ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {d : Bench mode μ}
    {f : κ → ι} {g : μ → κ} {q l k n : ι → ℕ}

open Abel.Shared (Line Pair count rounds digit)
attribute [local irreducible] digit rounds count tower
variable {D X J Z : ι → Type} [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {x : Space b X}
    {s : Space b D} {j : Space b J} {z : Space b Z} {S : ∀ i, Abel.Spectrum (X i)}
    {G : ∀ i, Abel.Tone (D i)}

namespace Tree
variable {hn : b.PolyWord n} {hk : b.PolyWord k}
    {cn : Small b.size fun i => s.n i ^ n i} {ck : Small b.size fun i => s.n i ^ k i}
    {t : Depth b q l}

theorem portion_trace (t : Depth b q l) (u : GroupOps s)
    (e : ∀ i, digit^(l i)*k i=n i)
    {a : ∀ i, Line (S i) ((G i).power (Fin (n i))) (q i)}
    (h : Guided x ((Space.fin hn).arr s cn) a) (r : ι → ℕ) (v : b.PolyWord r) :
    Trace x ((Space.fin hk).arr s ck)
      (fun i => portion (a i) (positive (l i)) (e i) (r i)) := by
  let P i := r i / digit^(l i) < q i
  have y : b.Decides P := Decides.lt (v.div t.scale) t.word
  apply Trace.cases y
  · let w := restricted b P
    let j (i : {i // P i}) : Fin (q i.val) := ⟨_,i.property⟩
    let d (i : {i // P i}) : Fin (digit^(l i.val)) :=
      ⟨r i.val % digit^(l i.val),Nat.mod_lt _ (positive _)⟩
    have p := h.get w j (draw w (v.div t.scale))
    refine (cut_trace (hn:=draw w hn) (hk:=draw w hk)
      (cn:=cn.reindex Subtype.val) (ck:=ck.reindex Subtype.val)
      (a:=fun i => a i.val (j i)) (r:=d) (u.via w) (fun i => e i.val)
      (draw w (v.residue t.scale)) p).congr ?_
    intro i
    unfold portion
    rw [dite_eq_left (show r i.val/digit^(l i.val) < q i.val from i.property)]
  · refine Trace.blank.congr fun i => ?_
    unfold portion
    rw [dite_eq_right (show ¬r i.val/digit^(l i.val) < q i.val from i.property)]

theorem box_trace {D' : ι → Type}
    [∀ i, AddCommGroup (D' i)] [∀ i, Fintype (D' i)] [∀ i, DecidableEq (D' i)]
    {s' : Space b D'} {G' : ∀ i, Abel.Tone (D' i)}
    (t : Depth b q l)
    {a : ∀ i, ℕ → Pair (S i) (G' i)}
    (read : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, ∀ e : c.PolyReads b f,
      ∀ r : κ → ℕ, c.PolyWord r →
        Trace (x.via e) (s'.via e) (fun i => a (f i) (r i)))
    {p : ∀ i, Leaf (q i) (l i)} (v : b.PolyWord fun i => t.leaves.rank i (p i))
    {j : ∀ i, Fin (q i)} (w : b.PolyWord fun i => (j i).val) :
    Trace x s' (fun i => write (a i) (p i) (j i)) := by
  let P i := ∃ k : Fin (size (q i) (l i)), k.val ∈ box (p i) (j i)
  have g := Depth.box_test (t:=t) (s:=p) (t.unpack v) (u:=j) w
  apply Trace.cases (P:=P) g.some
  · let e := restricted b P
    let k (i : {i // P i}) := i.property.choose
    have ok (i : {i // P i}) : (k i).val ∈ box (p i.val) (j i.val) := i.property.choose_spec
    have z : (b.onlyWhere P).PolyWord fun i => (k i).val :=
      (g.via e).find (u:=k) ok fun i t y =>
        Fin.ext (card_le_one.mp (box_small _ _) _ y _ (ok i))
    exact (read e _ z).congr fun i => (write_at _ _ _ (ok i)).symm
  · refine Trace.blank.congr ?_
    intro i
    have empty : ¬ (box (p i.val) (j i.val)).Nonempty := by
      rintro ⟨k,u⟩
      have b := mem_range.mp (in_range _ (mem_filter.mp u).1)
      exact i.property ⟨⟨k,b⟩,u⟩
    rw [write,dite_eq_right empty]
variable {hw : b.PolyWord fun i => count (q i) 0}
    {cw : Small b.size fun i => s.n i ^ count (q i) 0}

theorem effective_row (t : Depth b q l) (u : GroupOps s)
    (e : ∀ i, digit^(l i)*k i=count (q i) 0)
    {a : ∀ i, Input (S i) (G i) (q i)}
    (h : Guided x ((Space.fin hw).arr s cw) a)
    {p : ∀ i, Leaf (q i) (l i)} (v : b.PolyWord fun i => t.leaves.rank i (p i)) :
    Guided x ((Space.fin hk).arr s ck) (fun i => row (a i) (p i) (e i)) := by
  constructor
  intro κ c f y j w
  refine box_trace (t.via y) (a:=fun i => portion (a (f i)) (positive _) (e (f i)))
    ?_ (p:=fun i => p (f i)) (draw y v) (j:=j) w
  intro μ d g z r v'
  let w := z.next y
  exact portion_trace (hn:=draw w hw) (hk:=draw w hk)
    (cn:=(cw.reindex _).trans w.size) (ck:=(ck.reindex _).trans w.size)
    (t.via w) (u.via w) (fun i => e (f (g i))) (a:=fun i => a (f (g i))) (h.via w) r v'
end Tree
end
end Sharp.Uniform.Zed

/-! # Accessing the initial lists from an arbitrary level and term code -/
namespace Sharp.Uniform.Zed
open Finset Abel.Moment
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 1500
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {q m l k : ι → ℕ}

open Abel.Shared (count rounds digit)
attribute [local irreducible] digit rounds count tower
variable {D X J : ι → Type} [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {x : Space b X}
    {s : Space b D} {j : Space b J} {S : ∀ i, Abel.Spectrum (X i)} {G : ∀ i, Abel.Tone (D i)}

namespace Tree
variable {Y : ι → Type} {y : Space b Y} {a : ∀ i, J i → Input (S i) (G i) (q i)}

structure Source (m : ι → ℕ) (x : Space b X) (s : Space b D) (j : Space b J)
    (a : ∀ i, J i → Input (S i) (G i) (q i)) : Prop where
  scope : Cert.Scope b q m
  group : GroupOps s
  order : ∀ i u v, (G i).χ u v ^ m i = 1
  size : ∀ i, j.n i ≤ 2^q i
  wide : b.PolyWord (fun i => count (q i) 0)
  room : Small b.size (fun i => s.n i ^ count (q i) 0)
  lists : Listed x ((Space.fin wide).arr s room) j a

namespace Source
variable (h : Source m x s j a)

include h

theorem via (e : c.PolyReads b f) : Source (fun i => m (f i))
    (x.via e) (s.via e) (j.via e) (fun i => a (f i)) :=
  ⟨h.scope.via e,h.group.via e,fun _ => h.order _,fun _ => h.size _,draw e h.wide,
    (h.room.reindex f).trans e.size,h.lists.via e⟩

theorem rows (t : Depth b q l) {hw : b.PolyWord k}
    {ck : Small b.size fun i => s.n i ^ k i}
    (e : ∀ i, digit^(l i) * k i = count (q i) 0)
    {src : ∀ i, Y i → J i × Leaf (q i) (l i)}
    (fwd : Func y (j.prod t.leaves) src) :
    Listed x ((Space.fin hw).arr s ck) y
      (fun i v => row (a i (src i v).1) (src i v).2 (e i)) := by
  have w := fwd.get y.base Sigma.snd y.token
  have j' := Space.fst (x:=j.via y.base) (y:=t.leaves.via y.base)
    (a:=fun i => src i.1 i.2) w
  have p' := Space.snd (x:=j.via y.base) (y:=t.leaves.via y.base)
    (a:=fun i => src i.1 i.2) w
  exact effective_row (hk:=draw y.base hw) (ck:=ck.reindex Sigma.fst)
    (hw:=draw y.base h.wide) (cw:=h.room.reindex Sigma.fst)
    (t.via y.base) (h.group.via y.base) (fun i => e i.1)
    (a:=fun i => a i.1 (src i.1 i.2).1)
    (h.lists.get y.base (fun i => (src i.1 i.2).1) j')
    (p:=fun i => (src i.1 i.2).2) p'
end Source
end Tree
end
end Sharp.Uniform.Zed

/-! # Uniform metadata for the two kinds of recursion step -/
namespace Sharp.Uniform.Zed
open Finset Abel.Moment
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 1500
variable {ι κ μ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {d : Bench mode μ}
    {f : κ → ι} {g : μ → κ} {q m l k : ι → ℕ}

open Abel.Shared (Line Low count rounds digit)
attribute [local irreducible] digit rounds count tower
variable {D X J Z : ι → Type} [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {x : Space b X}
    {s : Space b D} {j : Space b J} {z : Space b Z} {S : ∀ i, Abel.Spectrum (X i)}
    {G : ∀ i, Abel.Tone (D i)} {child : ∀ i, Z i → X i → ℂ}

namespace Tree
variable {Y : ι → Type} {y : Space b Y} {a : ∀ i, J i → Input (S i) (G i) (q i)}
    {t : Depth b q l} {src : ∀ i, Y i → J i × Leaf (q i) (l i)}
    {dst : ∀ i, J i × Leaf (q i) (l i+1) → Z i}
    {main : ∀ i, Y i → X i → ℂ}

theorem Rule.send {u : ∀ i, l i < rounds (q i)}
    {p : ∀ i, Choice (q i) (l i)} (v : Rule t u p)
    (fwd : Func y (j.prod t.leaves) src)
    (bwd : Func (j.prod (t.next u).leaves) z dst)
    (e : c.PolyReads b f) (r : ∀ i, Y (f i))
    (w : c.PolyWord (fun i => y.rank (f i) (r i))) (d : ∀ i, Low (q (f i)))
    (v₁ : Mask (Space.fin (draw e t.word)) (fun i => (d i).1))
    (v₂ : Mask (Space.fin (draw e t.word)) (fun i => (d i).2)) :
    let s i := src (f i) (r i)
    let b i := p (f i) (s i).2 (d i)
    c.PolyWord (fun i => z.rank (f i) (dst (f i) ((s i).1,(b i).1))) ∧
    c.PolyWord (fun i => z.rank (f i) (dst (f i) ((s i).1,(b i).2))) := by
  let s i := src (f i) (r i)
  have h := fwd.get e r w
  have x := Space.fst (x:=j.via e) (y:=t.leaves.via e) (a:=s) h
  have g := Space.snd (x:=j.via e) (y:=t.leaves.via e) (a:=s) h
  obtain ⟨l₁,k₁⟩ := v.get e (fun i => (s i).2) g d v₁ v₂
  let b i := p (f i) (s i).2 (d i)
  have pass (m : ∀ i, Leaf (q (f i)) (l (f i)+1))
      (r : c.PolyWord (fun i => (t.next u).leaves.rank (f i) (m i))) :=
    bwd.get e (fun i => ((s i).1,m i))
      (Space.pair (x:=j.via e) (y:=(t.next u).leaves.via e)
        (u:=fun i => (s i).1) (v:=m) x r)
  exact ⟨pass (fun i => (b i).1) l₁, pass (fun i => (b i).2) k₁⟩

namespace Source
variable (h : Source m x s j a) {hw : b.PolyWord k}
    {ck : Small b.size fun i => s.n i ^ k i}

include h

theorem next (t : Depth b q l) (u : ∀ i, l i < rounds (q i))
    (e : ∀ i, k i = rest (q i) (l i))
    (fwd : Func y (j.prod t.leaves) src)
    (bwd : Func (j.prod (t.next u).leaves) z dst)
    (st : ∀ i v, main i v = value (a i (src i v).1) (t.le i) (src i v).2)
    (nd : ∀ i v, child i (dst i v) = value (a i v.1) ((t.next u).le i) v.2) :
    PreparedRow t.word x ((Space.fin hw).arr s ck) y z S
      (fun i => (G i).power (Fin (k i))) main child := by
  obtain ⟨p,v⟩ := rule t u
  have g (i) : digit^(l i) * k i = count (q i) 0 := by rw [e];exact product (t.le i)
  let b i r := row (a i (src i r).1) (src i r).2 (g i)
  let z' (i : ι) (r : Y i) (d : Low (q i)) :=
    let s := src i r
    let y := p i s.2 d
    (dst i (s.1,y.1),dst i (s.1,y.2))
  refine ready_advance t.word b z' ?_ ?_ (h.rows t g fwd) (fun e r w d u₁ u₂ =>
    v.send fwd bwd e r w d u₁ u₂)
  · intro i r
    exact (st i r).trans (row_value _ (t.le i) _ (g i) (e i)).symm
  · intro i r d ξ
    dsimp only [z']
    rw [nd,nd]
    exact row_split _ (u i) _ (g i) (e i) _ (v.fits i _ d) ξ

theorem terminal (t : Depth b q l) (u : ∀ i, l i = rounds (q i))
    (e : ∀ i, k i = q i)
    (fwd : Func y (j.prod t.leaves) src)
    (st : ∀ i v, main i v = value (a i (src i v).1) (t.le i) (src i v).2)
    (z₀ : ∀ i, Z i) (w : b.PolyWord fun i => z.rank i (z₀ i))
    (nd : ∀ i v ξ, child i v ξ = 1) :
    PreparedRow t.word x ((Space.fin hw).arr s ck) y z S
      (fun i => (G i).power (Fin (k i))) main child := by
  have eq : k = q := funext e
  subst k
  have g (i) : digit^(l i) * 1 = count (q i) 0 := by
    rw [←last_rest (u i)]
    exact product (t.le i)
  let b' i r := row (a i (src i r).1) (src i r).2 (g i)
  have p : Listed x (singles s) y b' :=
    h.rows t (hw:=.wc 1) (ck:=s.size.small.mono fun _ => by rw [pow_one]) g fwd
  have r i := Abel.Shared.lifted_order (I:=Fin (q i)) (h.order i)
  refine terminal_ready h.scope (h.group.power (Space.fin hw) ck) r
    (fun i v => Line.merge (b' i v)) ?_ ?_ z₀ w nd
  · intro κ c f e v t'
    exact together_trace (s:=s.via e) (draw e hw) (cq:=(ck.reindex _).trans e.size)
      (a:=fun i => b' (f i) (v i)) (p.get e v t')
  · intro i v
    rw [st,← row_value _ _ _ (g i) (last_rest (u i)).symm]
    exact funext fun ξ => (Line.merge_value _ ξ).symm
end Source
end Tree
end
end Sharp.Uniform.Zed

/-! # Numbered target functions at every depth -/
namespace Sharp.Uniform.Zed
open Finset Abel.Moment
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 1500
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {q l : ι → ℕ}

open Abel.Shared (Line count rounds digit)
attribute [local irreducible] digit rounds count tower
variable {D X J : ι → Type} [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {j : Space b J}
    {S : ∀ i, Abel.Spectrum (X i)} {G : ∀ i, Abel.Tone (D i)}

namespace Tree
variable (j : Space b J) (h : Allow b q) (a : ∀ i, J i → Input (S i) (G i) (q i))

def atValue (i : ι) (l : ℕ) (u : Fin (span (j.n i) (q i) l)) : X i → ℂ :=
  if e : l ≤ rounds (q i) then
    let r := (atLevel j h i l e).symm u
    value (a i r.1) e r.2
  else fun _ => 1

def first (i : ι) : J i ≃ Fin (span (j.n i) (q i) 0) :=
  (j.id i).trans (finCongr (base_span _ _).symm)

theorem at_initial (i : ι) (u : J i) :
    atValue j h a i 0 (first j i u) = Line.value (a i u) := by
  have e : first j i u = atLevel j h i 0 (Nat.zero_le _) (u,root (q i)) :=
    Fin.ext (at_level_root j h i u).symm
  rw [atValue,dite_eq_left (Nat.zero_le _),e,Equiv.symm_apply_apply]
  exact initial _ _

theorem at_last (i : ι) (u : Fin (span (j.n i) (q i) (rounds (q i)+1))) (ξ : X i) :
    atValue j h a i (rounds (q i)+1) u ξ = 1 := by
  rw [atValue,dite_eq_right (Nat.not_succ_le_self _)]

theorem from_code {l : κ → ℕ} (e : c.PolyReads b f)
    (t : Depth c (fun i => q (f i)) l) (i : κ)
    (u : Fin (span (j.n (f i)) (q (f i)) (l i))) :
    atValue j h a (f i) (l i) u =
      value (a (f i) ((enc (j.via e) t i).symm u).1) (t.le i)
        ((enc (j.via e) t i).symm u).2 := by
  rw [atValue,dite_eq_left (t.le i),at_level_eq j h e t]
  rfl

theorem to_code {l : κ → ℕ} (e : c.PolyReads b f)
    (t : Depth c (fun i => q (f i)) l) (i : κ)
    (u : J (f i) × Leaf (q (f i)) (l i)) :
    atValue j h a (f i) (l i) (enc (j.via e) t i u) =
      value (a (f i) u.1) (t.le i) u.2 := by
  refine (from_code j h a e t i (enc (j.via e) t i u)).trans ?_
  rw [Equiv.symm_apply_apply]
end Tree
end
end Sharp.Uniform.Zed

/-! # Constructing the requested metadata at a variable level -/
namespace Sharp.Uniform.Zed
open Finset Abel.Moment
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 1500
variable {ι κ μ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {d : Bench mode μ}
    {f : κ → ι} {q m l : ι → ℕ}

open Abel.Shared (count rounds digit)
attribute [local irreducible] digit rounds count tower
variable {D X J Z : ι → Type} [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {x : Space b X}
    {s : Space b D} {j : Space b J} {z : Space b Z} {S : ∀ i, Abel.Spectrum (X i)}
    {G : ∀ i, Abel.Tone (D i)}

namespace Tree
variable {a : ∀ i, J i → Input (S i) (G i) (q i)}

theorem pass (h : Source m x s j a) (e : c.PolyReads b f)
    {l : κ → ℕ} (t : Depth c (fun i => q (f i)) l)
    (w : c.PolyWord (fun i => span (j.n (f i)) (q (f i)) (l i)))
    (w' : c.PolyWord (fun i => span (j.n (f i)) (q (f i)) (l i+1)))
    (hw : c.PolyWord (fun i => count (q (f i)) (l i)))
    (ck : Small c.size (fun i => s.n (f i) ^ count (q (f i)) (l i))) :
    PreparedRow t.word (x.via e) ((Space.fin hw).arr (s.via e) ck)
      (Space.fin w) (Space.fin w') (fun i => S (f i))
      (fun i => (G (f i)).power (Fin (count (q (f i)) (l i))))
      (fun i => atValue j h.scope.toAllow a (f i) (l i))
      (fun i => atValue j h.scope.toAllow a (f i) (l i+1)) := by
  let P i := l i < rounds (q (f i))
  have d : c.Decides P := Decides.lt t.level t.rounds_word
  apply dispatch t.toAllow d
  · let v := restricted c P
    let m := v.next e
    let t' := t.via v
    have u (i : {i // P i}) : l i.val < rounds (q (f i.val)) := i.property
    refine (h.via m).next t' u (hw:=draw v hw) (ck:=ck.reindex Subtype.val) ?_
      (src (j.via m) t' (w:=draw v w)) (dst (j.via m) (t'.next u) (w:=draw v w'))
      (from_code j h.scope.toAllow a m t') (to_code j h.scope.toAllow a m (t'.next u))
    intro i
    rw [Abel.Shared.count_rule,ite_eq_left (u i)]
    rfl
  · let v := restricted c (fun i => ¬P i)
    let m := v.next e
    let t' := t.via v
    have u (i : {i // ¬ P i}) : l i.val = rounds (q (f i.val)) :=
      le_antisymm (t.le i.val) (le_of_not_gt i.property)
    have post (i : {i // ¬P i}) : span (j.n (f i.val)) (q (f i.val)) (l i.val+1) = 1 := by
      rw [u i,last_span]
    let stop (i : {i // ¬P i}) : Fin (span (j.n (f i.val)) (q (f i.val)) (l i.val+1)) :=
      ⟨0,by rw [post];decide⟩
    refine (h.via m).terminal t' u (hw:=draw v hw) (ck:=ck.reindex Subtype.val) ?_
      (src (j.via m) t' (w:=draw v w)) (from_code j h.scope.toAllow a m t') stop (.wc 0) ?_
    · intro i
      rw [Abel.Shared.count_rule,ite_eq_right (show ¬ l i.val < rounds (q (f i.val)) from i.property)]
    · intro i v ξ
      have z : ¬ l i.val+1 ≤ rounds (q (f i.val)) := by rw [u i];omega
      rw [atValue,dite_eq_right z]
end Tree
end
end Sharp.Uniform.Zed
