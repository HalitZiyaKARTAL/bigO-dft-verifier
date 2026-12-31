import Submission.Sharp.CyclicInterpret
import Submission.Sharp.ScheduleSearch
import Submission.Sharp.CyclicSpectators

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

/-! # Uniform layout of the coefficient alphabet and its residue multipliers -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Sharp.Abel
namespace Synthesis
open Sharp.Uniform.TinySearch (At)
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {R B n : ι → ℕ}

structure Alphabet (b : Bench mode ι) (R B : ι → ℕ) : Prop where
  r : b.PolyWord R
  size : b.PolyWord B
  pos : ∀ i, 0 < R i
  nonempty : ∀ i, 0 < B i
  cap : Small b.size fun i => (R i+1)^B i
  mask : Small b.size fun i => 2^(R i-1)
  phase : b.Computes sc fun i => knot (R i)

namespace Alphabet
variable (g : Alphabet b R B)

include g in
theorem via (e : c.PolyReads b f) : Alphabet c (R ∘ f) (B ∘ f) :=
  ⟨draw e g.r,draw e g.size,fun _ => g.pos _,fun _ => g.nonempty _,
    (g.cap.reindex _).trans e.size,(g.mask.reindex _).trans e.size,pull e g.phase⟩

abbrev index := Space.fin g.size
abbrev powers := Space.fin (g.r.add (.wc 1))
abbrev digits : Space b (fun i => Digits (R i) (B i)) := g.index.arr g.powers g.cap
abbrev chip : Space b (fun i => Chip (R i) (B i)) := g.index.prod g.digits
abbrev factors := Space.fin (g.r.sub (.wc 1))
abbrev masks : Space b (fun i => Mask (R i)) := g.factors.arr (Space.fin (.wc 2)) g.mask
abbrev tiles : Space b (fun i => Tile (R i) (B i)) := g.index.prod (g.index.prod g.masks)

theorem zero : At g.chip (fun i => Chip.nil (R i) (g.nonempty i)) := by
  refine At.pair (x:=g.index) (y:=g.digits) (u:=fun i => ⟨0,g.nonempty i⟩) (z:=fun i _ => Fin.last (R i))
    ⟨.wc 0⟩ ⟨Space.build ?_⟩
  exact fun e _ _ => draw e g.r

theorem power (h : b.PolyWord n) :
    At g.chip (fun i => Chip.single (g.pos i) (g.nonempty i) (n i)) := by
  let v i := (Chip.single (g.pos i) (g.nonempty i) (n i)).2
  refine At.pair (x:=g.index) (y:=g.digits) (u:=fun i => ⟨0,g.nonempty i⟩) (z:=v) ⟨.wc 0⟩ ⟨Space.build ?_⟩
  intro κ d f e u a
  have w : d.PolyWord (fun i => (u i).val) := a
  refine (iteN (Decides.eq w (.wc 0)) (draw e (h.residue g.r)) (draw e g.r)).congr ?_
  intro i
  simp only [v,Chip.single]
  split <;> rfl
end Alphabet

variable {g : Alphabet b R B} {u v : ∀ i, Chip (R i) (B i)}

theorem denominator (h : At g.chip u) : b.PolyWord (fun i => (u i).den) :=
  h.left.word.add (.wc 1)

theorem exponent_word {l : ∀ i, Fin (B i)} (h : At g.chip u)
    (k : b.PolyWord fun i => (l i).val) :
    b.PolyWord (fun i => ((u i).2 (l i)).val) :=
  (h.right.read (u:=l) ⟨k⟩).word

theorem scalar (h : At g.chip u) : b.Computes sc (fun i => (u i).number) := by
  have a : b.Computes sc (fun i => numerator (knot (R i)) (u i).2) := by
    refine g.index.sumScalar (v:=fun i j => term (knot (R i)) ((u i).2 j)) ?_
    have e := g.index.base
    have z : At (g.via e).chip (fun j => u j.1) := h.via e
    have k := exponent_word (g:=g.via e) (l:=Sigma.snd) z g.index.token
    exact branchScalar (Decides.lt k (draw e g.r)) (powScalar (pull e g.phase) k) Can.zero
  exact (a.mul ((natScalar (denominator h)).inv fun i => (u i).den_ne)).congr fun _ =>
    (div_eq_mul_inv ..).symm
end Synthesis
end
end Sharp.Cyclic

/-! # RAM tests of equalities in the cyclotomic coefficient alphabet -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Sharp.Abel
namespace Synthesis
open Sharp.Uniform.TinySearch (At)
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {R B : ι → ℕ}

variable {g : Alphabet b R B} {u v : ∀ i, Chip (R i) (B i)}

theorem parity_word {l : ∀ i, Mask (R i)} (h : At g.masks l) :
    b.PolyWord fun i => parity (l i) := by
  let e := g.factors.base
  have k : At (g.via e).masks (fun j => l j.1) := h.via e
  refine (g.factors.sum (v:=fun i t => (l i t).val) ?_).residue (.wc 2)
  exact (k.read (u:=Sigma.snd) ⟨g.factors.token⟩).word

theorem offset_word {l : ∀ i, Mask (R i)} (h : At g.masks l) :
    b.PolyWord fun i => offset (l i) := by
  let e := g.factors.base
  have k : At (g.via e).masks (fun j => l j.1) := h.via e
  refine g.factors.sum (v:=fun i t => (t.val+1)*(l i t).val) ?_
  exact (g.factors.token.add (.wc 1)).mul (k.read (u:=Sigma.snd) ⟨g.factors.token⟩).word
variable {r : ∀ i, Fin (R i)}

theorem hit_word (a : At g.chip u) (d : At g.chip v) (bit : ℕ)
    (p : b.PolyWord (fun i => (r i).val)) {z : ∀ i, Tile (R i) (B i)} (h : At g.tiles z) :
    b.PolyWord (fun i => Tally.hit (g.pos i) (u i).2 (v i).2 bit (r i) (z i)) := by
  have x := exponent_word (l:=fun i => (z i).1) a h.left.word
  have y := exponent_word (l:=fun i => (z i).2.1) d h.right.left.word
  have w : At g.masks (fun i => (z i).2.2) := h.right.right
  have k := ((x.add y).add (offset_word w)).residue g.r
  have e : b.Decides (fun i => Tally.bucket (g.pos i) (u i).2 (v i).2 (z i) = r i) :=
    (Decides.eq k p).of_iff fun _ => Fin.ext_iff
  have t := ((Decides.lt x g.r).both (Decides.lt y g.r)).both
    ((Decides.eq (parity_word w) (.wc bit)).both e)
  exact iteN t (.wc 1) (.wc 0)

theorem count_word (a : At g.chip u) (d : At g.chip v) (bit : ℕ)
    (p : b.PolyWord (fun i => (r i).val)) :
    b.PolyWord (fun i => Tally.count (g.pos i) (u i).2 (v i).2 bit (r i)) := by
  let e := g.tiles.base
  refine g.tiles.sum (v:=fun i z => Tally.hit (g.pos i) (u i).2 (v i).2 bit (r i) z) ?_
  exact hit_word (g:=g.via e) (r:=fun i => r i.1) (z:=Sigma.snd)
    (a.via e) (d.via e) bit (draw e p) ⟨g.tiles.token⟩
variable {x y z t : ∀ i, Chip (R i) (B i)}

theorem score_word (a : At g.chip u) (d : At g.chip v) (l : At g.chip x) (m : At g.chip y)
    (q : At g.chip z) (k : At g.chip t) (j h : ℕ) (p : b.PolyWord (fun i => (r i).val)) :
    b.PolyWord fun i => score (g.pos i) (u i) (v i) (x i) (y i) (z i) (t i) j h (r i) := by
  have A := (denominator a).mul (denominator d)
  have C := (denominator l).mul (denominator m)
  have E := (denominator q).mul (denominator k)
  exact (((C.mul E).mul (count_word (r:=r) a d j p)).add
    ((A.mul E).mul (count_word (r:=r) l m j p))).add ((A.mul C).mul (count_word (r:=r) q k h p))

theorem test6 (a : At g.chip u) (d : At g.chip v) (l : At g.chip x) (m : At g.chip y)
    (q : At g.chip z) (k : At g.chip t) :
    b.Decides fun i => (u i).number*(v i).number+(x i).number*(y i).number =
      (z i).number*(t i).number := by
  refine (Pred.all (x:=Space.fin g.r)
    (P:=fun i j => score (g.pos i) (u i) (v i) (x i) (y i) (z i) (t i) 0 1 j =
      score (g.pos i) (u i) (v i) (x i) (y i) (z i) (t i) 1 0 j) ?_).of_iff
        (fun i => binary_test (g.pos i) ..)
  constructor
  intro κ c f e r w
  have F := score_word (g:=g.via e) (r:=r) (a.via e) (d.via e) (l.via e)
    (m.via e) (q.via e) (k.via e)
  exact Decides.eq (F 0 1 w) (F 1 0 w)

theorem test5 (a : At g.chip u) (d : At g.chip v) (l : At g.chip x) (m : At g.chip y)
    (q : At g.chip z) :
    b.Decides fun i => (u i).number*(v i).number+(x i).number*(y i).number =
      (z i).number :=
  (test6 a d l m q (g.power (.wc 0))).of_iff fun _ => by simp [Chip.single_eq]

theorem test2 (a : At g.chip u) (d : At g.chip v) :
    b.Decides fun i => (u i).number = (v i).number :=
  (test5 a (g.power (.wc 0)) g.zero g.zero d).of_iff fun _ => by
    simp [Chip.single_eq,Chip.nil_eq]
end Synthesis
end
end Sharp.Cyclic

/-! # Numbering all gate lists and coefficient certificates -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Sharp.Abel
namespace Synthesis
open Sharp.Uniform.TinySearch (At)
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
  {R B n s : ι → ℕ}

def chipSize (R B : ℕ) := B*(R+1)^B
def linkSize (R B n s : ℕ) := (n+s)*chipSize R B
def codeSize (R B n s : ℕ) := (linkSize R B n s * linkSize R B n s)^s
def sheetSize (R B n : ℕ) := chipSize R B ^ n
def tableSize (R B n s : ℕ) := sheetSize R B n ^ (n+s)

structure Catalog (b : Bench mode ι) (R B n s : ι → ℕ) : Prop where
  alphabet : Alphabet b R B
  width : b.PolyWord n
  length : b.PolyWord s
  code : Small b.size fun i => codeSize (R i) (B i) (n i) (s i)
  sheet : Small b.size fun i => sheetSize (R i) (B i) (n i)
  table : Small b.size fun i => tableSize (R i) (B i) (n i) (s i)

namespace Catalog
variable (g : Catalog b R B n s)

include g in
theorem via (e : c.PolyReads b f) : Catalog c (R ∘ f) (B ∘ f) (n ∘ f) (s ∘ f) :=
  ⟨g.alphabet.via e,draw e g.width,draw e g.length,(g.code.reindex _).trans e.size,
    (g.sheet.reindex _).trans e.size,(g.table.reindex _).trans e.size⟩

abbrev start := Space.fin g.width
abbrev steps := Space.fin g.length
abbrev registers := Space.fin (g.width.add g.length)
abbrev operand := g.registers.prod g.alphabet.chip
abbrev gates := g.steps.arr (g.operand.prod g.operand) g.code
abbrev forms := g.start.arr g.alphabet.chip g.sheet
abbrev rows := g.registers.arr g.forms g.table
abbrev space : Space b (fun i => Witness (R i) (B i) (n i) (s i)) := g.gates.prod g.rows
end Catalog

structure Seen (g : Catalog b R B n s) (v : ∀ i, Witness (R i) (B i) (n i) (s i)) : Prop where
  data : At g.space v

namespace Seen
variable {g : Catalog b R B n s} {v : ∀ i, Witness (R i) (B i) (n i) (s i)}
variable {a : ∀ i, Fin (s i)} {j : ∀ i, Fin (n i)} {q : ∀ i, Fin (n i+s i)}

theorem via (h : Seen g v) (e : c.PolyReads b f) : Seen (g.via e) (fun i => v (f i)) :=
  ⟨h.data.via e⟩

theorem cmd (h : Seen g v) (w : b.PolyWord (fun i => (a i).val)) :
    At (g.operand.prod g.operand) (fun i => (v i).1 (a i)) :=
  h.data.left.read (u:=a) ⟨w⟩

theorem left (h : Seen g v) (w : b.PolyWord (fun i => (a i).val)) :
    b.PolyWord (fun i => ((v i).L (a i)).val) :=
  (h.cmd (a:=a) w).left.left.word

theorem right (h : Seen g v) (w : b.PolyWord (fun i => (a i).val)) :
    b.PolyWord (fun i => ((v i).U (a i)).val) :=
  (h.cmd (a:=a) w).right.left.word

theorem first (h : Seen g v) (w : b.PolyWord (fun i => (a i).val)) :
    At g.alphabet.chip (fun i => (v i).a (a i)) :=
  (h.cmd (a:=a) w).left.right

theorem second (h : Seen g v) (w : b.PolyWord (fun i => (a i).val)) :
    At g.alphabet.chip (fun i => (v i).b (a i)) :=
  (h.cmd (a:=a) w).right.right

theorem value (h : Seen g v) (w : b.PolyWord (fun i => (q i).val))
    (k : b.PolyWord (fun i => (j i).val)) :
    At g.alphabet.chip (fun i => (v i).2 (q i) (j i)) :=
  (h.data.right.read (u:=q) ⟨w⟩).read (u:=j) ⟨k⟩
end Seen
end Synthesis
end
end Sharp.Cyclic

/-! # One finite tower bounds the entire exhaustive search -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Sharp.Abel
namespace Synthesis

def allowance (A n : ℕ) := n*(n.log2.sqrt+1)*A
def stages (A n : ℕ) := allowance A n+n
def height (h n : ℕ) := tower h (n.log2+2)
def alphabetSize (A h n : ℕ) := 2^Raw.lim (height h n) (stages A n)
def order (M : ℕ) := (2*M).factorial

def charge (t s B R n : ℕ) :=
  t + (2^s + (B + ((R+1)^B + (2^(R-1) +
    (codeSize R B n s + (sheetSize R B n + tableSize R B n s))))))

def setup (A h n M : ℕ) :=
  charge (height h n) (stages A n) (alphabetSize A h n) (order M) n

def Elementary (f : ℕ → ℕ → ℕ) : Prop :=
  ∃ k, ∀ n M, f n M ≤ tower k (n+M+2)

namespace Elementary
variable {x y : ℕ → ℕ → ℕ}

theorem const (a : ℕ) : Elementary (fun _ _ => a) := ⟨a,fun _ _ => tower.const ..⟩
theorem size : Elementary (fun n _ => n) := ⟨0,fun n m => by simp;omega⟩
theorem cap : Elementary (fun _ m => m) := ⟨0,fun n m => by simp;omega⟩

theorem mono (u : Elementary x) (h : ∀ n M, y n M ≤ x n M) : Elementary y := by
  obtain ⟨k,c⟩ := u
  exact ⟨k,fun n m => le_trans (h n m) (c n m)⟩

theorem add (u : Elementary x) (v : Elementary y) :
    Elementary (fun n m => x n m + y n m) := by
  obtain ⟨j,f⟩ := u
  obtain ⟨k,g⟩ := v
  exact ⟨_,fun n m => tower.add' (f n m) (g n m)⟩

theorem mul (u : Elementary x) (v : Elementary y) :
    Elementary (fun n m => x n m * y n m) := by
  obtain ⟨j,f⟩ := u
  obtain ⟨k,g⟩ := v
  exact ⟨_,fun n m => tower.mul' (f n m) (g n m)⟩

theorem pow (u : Elementary x) (v : Elementary y) :
    Elementary (fun n m => x n m ^ y n m) := by
  obtain ⟨j,f⟩ := u
  obtain ⟨k,g⟩ := v
  exact ⟨_,fun n m => tower.pow' (f n m) (g n m)⟩

theorem fact (u : Elementary x) : Elementary (fun n m => (x n m).factorial) := by
  obtain ⟨j,f⟩ := u
  exact ⟨_,fun n m => tower.fct (f n m)⟩

theorem two (u : Elementary x) : Elementary (fun n m => 2^x n m) := by
  obtain ⟨j,f⟩ := u
  exact ⟨_,fun n m => tower.twicePow (f n m)⟩

theorem total (A h : ℕ) : Elementary (setup A h) := by
  have Q : Elementary (fun n _ => n.log2.sqrt) :=
    size.mono fun n _ => (Nat.sqrt_le_self _).trans (Nat.log2_le_self _)
  have S : Elementary (fun n _ => stages A n) :=
    ((size.mul (Q.add (const 1))).mul (const A)).add size
  have T : Elementary (fun n _ => height h n) :=
    ⟨h,fun n m => tower.mono h (Nat.add_le_add_right
      ((Nat.log2_le_self n).trans (Nat.le_add_right ..)) _)⟩
  have R : Elementary (fun _ m => order m) := ((const 2).mul cap).fact
  have B : Elementary (fun n _ => alphabetSize A h n) :=
    ((((T.add T).add (const 1)).mul S.two)).two
  have D := (R.add (const 1)).pow B
  have M : Elementary (fun _ m => 2^(order m-1)) := R.two.mono fun _ _ =>
    Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have U := B.mul D
  have V := (size.add S).mul U
  have F := U.pow size
  exact T.add (S.two.add (B.add (D.add (M.add
    (((V.mul V).pow S).add (F.add (F.pow (size.add S))))))))
end Elementary
end Synthesis
end
end Sharp.Cyclic

/-! # Polynomial setup for a leaf, assuming room for one fixed tower -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Sharp.Abel
namespace Synthesis

variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {n s : ι → ℕ}

variable {M : ι → ℕ}

theorem tower_code (h : ℕ) (m : b.PolyWord n)
    (c : Small b.size fun i => tower h (n i)) :
    b.PolyWord fun i => tower h (n i) := by
  induction h with
  | zero => exact m
  | succ h ih =>
    exact powerPoly (.wc 2) (ih (c.mono fun _ => Nat.lt_two_pow_self.le)) c

theorem stage_code (A : ℕ) (m : b.PolyWord n) :
    b.PolyWord fun i => stages A (n i) :=
  ((m.mul ((TinySearch.sqrt_word (m.logarithm m.small)).add (.wc 1))).mul (.wc A)).add m

theorem budget_code (A h : ℕ) (m : b.PolyWord n)
    (t : Small b.size fun i => height h (n i))
    (s : Small b.size fun i => 2^stages A (n i))
    (q : Small b.size fun i => alphabetSize A h (n i)) :
    b.PolyWord fun i => alphabetSize A h (n i) := by
  have u := tower_code h ((m.logarithm m.small).add (.wc 2)) t
  have w := powerPoly (.wc 2) (stage_code A m) s
  exact powerPoly (.wc 2) (((u.add u).add (.wc 1)).mul w) q

theorem split {u a d : ι → ℕ} (g : Small u fun i => a i + d i) :
    Small u a ∧ Small u d :=
  ⟨g.mono fun _ => Nat.le_add_right ..,g.mono fun _ => Nat.le_add_left ..⟩

theorem catalog (A h : ℕ) (m : b.PolyWord n)
    (r : b.PolyWord fun i => order (M i)) (z : b.Computes sc fun i => knot (order (M i)))
    (t : Small b.size fun i => setup A h (n i) (M i)) :
    Catalog b (fun i => order (M i)) (fun i => alphabetSize A h (n i))
      n (fun i => stages A (n i)) := by
  unfold setup charge at t
  obtain ⟨a,t⟩ := split t
  obtain ⟨v,t⟩ := split t
  obtain ⟨q,t⟩ := split t
  obtain ⟨u,t⟩ := split t
  obtain ⟨c,t⟩ := split t
  obtain ⟨g,t⟩ := split t
  obtain ⟨w,t⟩ := split t
  exact ⟨⟨r,budget_code A h m a v q,fun _ => Nat.factorial_pos _,fun _ => Nat.two_pow_pos _,
    u,c,z⟩,m,stage_code A m,g,w,t⟩
end Synthesis
end
end Sharp.Cyclic

/-! # Bounded verification and selection of a correct witness -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Sharp.Abel
namespace Synthesis
open Sharp.Uniform.TinySearch (At)
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
  {R B n s : ι → ℕ}
variable {g : Catalog b R B n s} {v : ∀ i, Witness (R i) (B i) (n i) (s i)}
variable {F : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ}

structure Known (g : Catalog b R B n s) (F : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) : Prop where
  entry : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, ∀ e : c.PolyReads b f,
    ∀ l r : ∀ i, Fin (n (f i)), c.PolyWord (fun i => (l i).val) →
      c.PolyWord (fun i => (r i).val) →
      ∃ z, At (g.via e).alphabet.chip z ∧ ∀ i, (z i).number = F (f i) (l i) (r i)

theorem Known.via (a : Known g F) (e : c.PolyReads b f) :
    Known (g.via e) (fun i => F (f i)) := ⟨fun z => a.entry (z.next e)⟩

namespace Seen
variable (h : Seen g v)

include h

theorem start :
    b.Decides fun i => ∀ x y, (v i).row (Witness.input (s i) x) y = basis x y := by
  refine Pred.all (x:=g.start) ?_
  constructor
  intro κ c f e x a
  refine Pred.all (x:=(g.via e).start) ?_
  constructor
  intro μ d t u y k
  let m := u.next e
  have z := (h.via m).value (q:=fun i => Witness.input _ (x (t i))) (j:=y) (draw u a) k
  have g' := (g.via m).alphabet
  have eq : d.Decides (fun i => x (t i) = y i) :=
    (Decides.eq (draw u a) k).of_iff fun _ => Fin.ext_iff
  have q := test2 z (g'.power (.wc 0))
  have p := test2 z g'.zero
  refine ((eq.both q.neg).neg.both (eq.neg.both p.neg).neg).of_iff ?_
  intro i
  by_cases z : x (t i) = y i <;> simp [basis,Witness.row,z,Chip.single_eq,Chip.nil_eq]

theorem gates :
    b.Decides fun i => ∀ a, ((v i).L a).val < n i+a.val ∧ ((v i).U a).val < n i+a.val ∧
      ∀ j, ((v i).a a).number * (v i).row ((v i).L a) j +
        ((v i).b a).number * (v i).row ((v i).U a) j = (v i).row (Witness.target (n i) a) j := by
  refine Pred.all (x:=g.steps) ?_
  constructor
  intro κ c f e a w
  have g' := g.via e
  have y := h.via e
  have dst := g'.width.add w
  have l := y.left (a:=a) w
  have r := y.right (a:=a) w
  refine (Decides.lt l dst).both ((Decides.lt r dst).both (Pred.all (x:=g'.start) ?_))
  constructor
  intro μ d t u j k
  have z := y.via u
  exact test5 (g:=(g'.via u).alphabet) ((y.first (a:=a) w).via u)
    (z.value (q:=fun i => (v (f (t i))).L (a (t i))) (j:=j) (draw u l) k)
    ((y.second (a:=a) w).via u)
    (z.value (q:=fun i => (v (f (t i))).U (a (t i))) (j:=j) (draw u r) k)
    (z.value (q:=fun i => Witness.target _ (a (t i))) (j:=j) (draw u dst) k)

theorem finish (u : Known g F) :
    b.Decides fun i => ∀ x y, (v i).row (Witness.output (s i) x) y = F i x y := by
  refine Pred.all (x:=g.start) ?_
  constructor
  intro κ c f e x a
  refine Pred.all (x:=(g.via e).start) ?_
  constructor
  intro μ d t w y k
  let m := w.next e
  obtain ⟨z,l,p⟩ := u.entry m (fun i => x (t i)) y (draw w a) k
  have loc := (draw m g.length).add (draw w a)
  have val := (h.via m).value (q:=fun i => Witness.output _ (x (t i))) (j:=y) loc k
  exact (test2 val l).of_iff fun i => by rw [p];rfl

theorem validate (u : Known g F) : b.Decides fun i => (v i).Valid (F i) :=
  h.start.both (h.gates.both (h.finish u))
end Seen

theorem Known.search (u : Known g F)
    (exists' : ∀ i, ∃ v : Witness (R i) (B i) (n i) (s i), v.Valid (F i)) :
    ∃ v : ∀ i, Witness (R i) (B i) (n i) (s i), Seen g v ∧ ∀ i, (v i).Valid (F i) := by
  have h : Pred g.space (fun i v => v.Valid (F i)) := by
    constructor
    intro κ c f e v a
    exact (Seen.validate (g:=g.via e) (v:=v) ⟨⟨a⟩⟩ (u.via e))
  obtain ⟨v,k,p⟩ := TinySearch.pick h exists'
  exact ⟨v,⟨k⟩,p⟩
end Synthesis
end
end Sharp.Cyclic

/-! # Generating a plan from the successful finite search -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Sharp.Abel
namespace Synthesis

variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
  {R B n s : ι → ℕ}
variable {g : Catalog b R B n s} {v : ∀ i, Witness (R i) (B i) (n i) (s i)}
variable {F : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ}

theorem port_mark {u : ι → ℕ} (w : b.PolyWord n) (h : b.PolyWord u) :
    Mark b (finRank n) (fun i => Witness.port (n i) (u i)) := by
  have p := Decides.lt h w
  refine ⟨(iteN p (.wc 1) ((h.sub w).add (.wc 2))).congr ?_,
    (iteN p h (.wc 0)).congr ?_⟩
  · intro i
    unfold Witness.port
    split <;> rfl
  intro i
  unfold Witness.port
  split <;> rfl

theorem Seen.gate (h : Seen g v) (a : ∀ i, Fin (s i))
    (w : b.PolyWord fun i => (a i).val) :
    GenBox b (finRank n) fun i => (v i).gate (a i) := by
  refine ⟨GenHead.linear (scalar (h.first (a:=a) w)) (scalar (h.second (a:=a) w)),?_⟩
  intro κ c f e j r _
  exact port_mark (draw e g.width) (iteN (Decides.eq r (.wc 0))
    (draw e (h.left (a:=a) w)) (draw e (h.right (a:=a) w)))

theorem Seen.generate (h : Seen g v) (u : ∀ i, (v i).Valid (F i)) :
    Gen b (finRank n) (finRank n) (fun i => Witness.plan (u i)) := by
  refine ⟨g.length,?_,?_⟩
  · intro κ c f e j w q
    let a (i : κ) : Fin (s (f i)) := ⟨j i,q i⟩
    exact ((h.via e).gate a w).congr fun i => (Witness.plan_box (u _) (a i)).symm
  intro κ c f e a w
  exact port_mark (draw e g.width) ((draw e g.length).add w)

theorem Known.run (h : Known g F)
    (exists' : ∀ i, ∃ v : Witness (R i) (B i) (n i) (s i), v.Valid (F i)) :
    Does g.start g.start (fun _ => 0) (fun i => (F i).mulVec) s := by
  obtain ⟨v,k,p⟩ := h.search exists'
  exact ⟨fun i => Witness.plan (p i),k.generate p,fun i =>
    ⟨Witness.eval (p i),Witness.within (p i),(Witness.price (p i)).le⟩⟩
end Synthesis
end
end Sharp.Cyclic

/-! # Testing an output against the exact tensor Fourier matrix -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Sharp.Abel
namespace Synthesis

def phase (s : Shape) (R : ℕ) (x y : Fin s.N) :=
  ∑ a : Fin s.l, R/s.r a * ((s.decode x a).val * (s.decode y a).val)

theorem phase_eq {R : ℕ} (s : Shape) (p : 0 < R) (d : ∀ i < s.l, s.r i ∣ R)
    (x y : Fin s.N) : knot R ^ phase s R x y = s.matrix x y := by
  rw [phase,← prod_pow_eq_pow_sum,Shape.matrix,Matrix.of_apply,Shape.fourier]
  exact prod_congr rfl fun a _ => by
    rw [pow_mul,show knot R^(R/s.r a) = knot (s.r a) from root_factor p (d a a.isLt)]

variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {R B s : ι → ℕ}

variable {X : ι → Shape} {x y : ∀ i, Fin (X i).N}

theorem phase_word (h : Shape.Info b X) (q : b.PolyWord R)
    (a : b.PolyWord fun i => (x i).val) (w : b.PolyWord fun i => (y i).val) :
    b.PolyWord fun i => phase (X i) (R i) (x i) (y i) := by
  let v (i : ι) (j : Fin (X i).l) :=
    R i / (X i).r j * (((X i).decode (x i) j).val * ((X i).decode (y i) j).val)
  have code (u : ∀ i, Fin (X i).N) (k : b.PolyWord fun i => (u i).val) :
      h.axes.scan.PolyWord fun j => ((X j.1).decode (u j.1) j.2).val := by
    have e : b.PolyWord (fun i => h.space.rank i ((X i).decode (u i))) :=
      k.congr fun i => congrArg Fin.val ((X i).decode.symm_apply_apply (u i)).symm
    exact (h.via h.axes.base).read (a:=Sigma.snd)
      (v:=fun j => (X j.1).decode (u j.1)) (draw h.axes.base e) h.axes.token
  exact h.axes.sum (v:=v) (((draw h.axes.base q).div h.order).mul ((code x a).mul (code y w)))

theorem known (h : Shape.Info b X) (g : Catalog b R B (fun i => (X i).N) s)
    (d : ∀ i j, j < (X i).l → (X i).r j ∣ R i) :
    Known g (fun i => (X i).matrix) := by
  constructor
  intro κ c f e x y u v
  let k := (g.via e).alphabet
  have q := phase_word (x:=x) (y:=y) (h.via e) k.r u v
  refine ⟨_,k.power q,?_⟩
  intro i
  rw [Chip.single_eq]
  exact phase_eq _ (k.pos i) (d (f i)) _ _
end Synthesis
end
end Sharp.Cyclic
