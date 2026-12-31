import Submission.Sharp.ScheduleSearch
import Submission.Sharp.ScheduleShort

set_option autoImplicit false

set_option maxHeartbeats 1300000
set_option maxRecDepth 7200

/-! # Computing entries of the translation matrices and of the terms -/
namespace Sharp.Uniform.TinySearch
open OAI.PowerSaving RAM Ty Bench
open Finset
open Sharp.Schedule.Regular (Bits)
open scoped Matrix Kronecker
noncomputable section
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {U K N T M : ι → ℕ}

variable {s : Setup b U K N T M} {a : ∀ i, Board (K i) (N i) (T i) (M i)}
    {z : ∀ i, Trace (K i) (N i) (T i) (M i)} {u : ∀ i, Raw (K i) (N i) (M i)}
    {g₀ : ∀ i, Grid (N i)} {l : ∀ i, Bits (K i)} {j : ∀ i, Fin (M i)} {x y : ∀ i, Fin (N i)}

theorem parse_entry (h : At s.grid g₀) : Entry s.nSpace s.nSpace (fun i => parse (g₀ i)) := by
  constructor
  intro κ c f e x y a r
  exact scalar_at (s:=s.via e) (h.via e) (x:=x) (y:=y) a r

theorem shifted_entry (h : At s.masks l) : Entry s.masks s.masks (fun i => shiftMat (l i)) := by
  constructor
  intro κ c f e x y a r
  have l' := mask_at (s:=s.via e) (h.via e)
  have u := mask_at (s:=s.via e) (l:=x) ⟨a⟩
  have v : At (s.via e).masks (fun i => xorBits (l (f i)) (x i)) :=
    ⟨((l'.diff u).union (u.diff l')).rank (s.via e).bit_space⟩
  exact (Weight.branch (v.eq (v:=y) ⟨r⟩) Weight.one Weight.zero).congr
    fun _ => (shift_word ..).symm

theorem complement_entry (s : Setup b U K N T M) :
    Entry s.masks s.masks
      (fun i => Clock.word (shifts (K i)) (List.finRange (K i))) := by
  constructor
  intro κ c f e x y a r
  have u := mask_at (s:=s.via e) (l:=x) ⟨a⟩
  have v : At (s.via e).masks (fun i => (x i)ᶜ) :=
    ⟨u.compl.rank (s.via e).bit_space⟩
  exact (Weight.branch (v.eq (v:=y) ⟨r⟩) Weight.one Weight.zero).congr
    fun _ => (total_shift ..).symm

theorem target_entry (s : Setup b U K N T M) :
    Entry s.points s.points (fun i => target (K i) (N i)) :=
  Entry.one.kron (complement_entry s)

theorem part_entry (h : At s.raw u) (w : b.PolyWord fun i => (j i).val) :
    Entry s.points s.points (fun i => part ((u i).2.2 (j i))) :=
  (parse_entry (coefficient_at h w)).kron (shifted_entry (letters_at h w))

theorem whole_entry (h : At s.raw u) : Entry s.points s.points (fun i => whole (u i)) := by
  constructor
  intro κ c f e x y a r
  let m := (s.via e).mSpace
  let z := m.base.next e
  have v := part_entry (s:=s.via z) (h.via z) (j:=Sigma.snd) m.token
  refine (Weight.sum m (v:=fun i j => part ((u (f i)).2.2 j) (x i) (y i))
    ?_ (.wc 2) (fun _ => by decide) (fun _ _ => (part_limit _ _ _).den)).congr ?_
  · exact v.get (PolyReads.along m.scan id) _ _ (draw m.base a) (draw m.base r)
  intro i
  exact (Matrix.sum_apply ..).symm
end
end Sharp.Uniform.TinySearch

/-! # Checking the local conditions on a stage -/
namespace Sharp.Uniform.TinySearch
open OAI.PowerSaving RAM Ty Bench
open Finset
open Sharp.Schedule.Regular (Bits)
open scoped Matrix Kronecker
noncomputable section
variable {ι κ μ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {g : μ → κ} {U K N T M : ι → ℕ}

variable {s : Setup b U K N T M} {a : ∀ i, Board (K i) (N i) (T i) (M i)}
    {z : ∀ i, Trace (K i) (N i) (T i) (M i)} {u : ∀ i, Raw (K i) (N i) (M i)}
    {l : ∀ i, Bits (K i)} {j : ∀ i, Fin (M i)} {t : ∀ i, Fin (T i)} {x y : ∀ i, Fin (N i)}

theorem inside_entry (h : At s.raw u) : Entry s.points s.points (fun i => inside (u i)) := by
  constructor
  intro κ c f e x y a r
  have g := whole_entry h
  have m := active_at h
  have l := m.get e (fun i => (x i).1) (Space.fst (x:=s.nSpace.via e) (y:=s.masks.via e) a)
  have j := m.get e (fun i => (y i).1) (Space.fst (x:=s.nSpace.via e) (y:=s.masks.via e) r)
  have id : Entry s.points s.points (fun _ => 1) := Entry.one
  exact (Weight.branch (l.both j) (g.get e x y a r) (id.get e x y a r)).congr
    fun _ => (inside_value ..).symm

theorem step_entry (h : At s.raw u) : Entry s.points s.points (fun i => step (u i)) := by
  have first : Entry s.points s.points
      (fun i => parse (u i).2.1 ⊗ₖ (1 : Sq (Bits (K i)))) :=
    (parse_entry (control_at h)).kron Entry.one
  exact first.mul (inside_entry h) (.wc 4) (fun _ => by decide)
    (fun _ _ _ _ => ((mono_limit _ _ _).den).mul (inside_limit _ _ _).den)

def cutSpace (h : At s.raw u) : Space b (fun i => (u i).1 × Bits (K i)) :=
  (Pred.sub (active_at h)).prod s.masks

theorem unwrap_func (h : At s.raw u) :
    Func (cutSpace h) s.points (fun i => unwrap (u i).1 (K i)) := by
  have p : Pred s.nSpace (fun i x => x ∈ (u i).1) := active_at h
  constructor
  intro κ c f e v w
  have a := Space.fst (x:=p.sub.via e) (y:=s.masks.via e) (a:=v) w
  have b := Space.snd (x:=p.sub.via e) (y:=s.masks.via e) (a:=v) w
  exact Space.pair (x:=s.nSpace.via e) (y:=s.masks.via e) (p.forget.get e _ a) b

theorem cut_entry (h : At s.raw u) :
    Entry (cutSpace h) (cutSpace h) (fun i => ((decode (u i)).step (shifts (K i))).R) :=
  ((whole_entry h).submatrix (unwrap_func h) (unwrap_func h)).congr fun _ => (cut_value _).symm

theorem square_test (h : At s.raw u) :
    b.Decides fun i =>
      ((decode (u i)).step (shifts (K i))).R * ((decode (u i)).step (shifts (K i))).R = 1 := by
  have a := cut_entry h
  have w := a.mul a (.wc 4) (fun _ => by decide)
    (fun _ _ _ _ => (cut_limit _ _ _).den.mul (cut_limit _ _ _).den)
  exact matrices w Entry.one

theorem terms_test (h : At s.raw u) {p : ι → ℕ} (r : b.PolyWord p) :
    b.Decides fun i => admissible (u i) (p i) := by
  have a : Pred s.mSpace (fun i j => testTerm ((u i).2.2 j) (p i)) := by
    constructor
    intro κ c f e t w
    have z : At (s.via e).raw (fun i => u (f i)) := h.via e
    have g := sparse (parse_entry (coefficient_at z (j:=t) w))
    have l := (mask_at (letters_at z (j:=t) w)).card
    exact g.both (Decides.le l (draw e r))
  exact (sparse (parse_entry (control_at h))).both a.all
end
end Sharp.Uniform.TinySearch

/-! # Validating the full product with polynomial setup work -/
namespace Sharp.Uniform.TinySearch
open OAI.PowerSaving RAM Ty Bench
open Finset

open scoped Matrix Kronecker
noncomputable section
variable {ι κ μ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ}
  {d : Bench mode μ} {f : κ → ι} {g : μ → κ}
  {U K N T M : ι → ℕ}
variable {s : Setup b U K N T M} {a : ∀ i, Board (K i) (N i) (T i) (M i)}
    {z : ∀ i, Trace (K i) (N i) (T i) (M i)} {u : ∀ i, Raw (K i) (N i) (M i)}
    {j : ∀ i, Fin (M i)} {t : ∀ i, Fin (T i)} {x y : ∀ i, Fin (N i)}

theorem prefix_entry (h : At s.trace z) {v : ∀ i, Fin (T i+1)}
    (r : b.PolyWord fun i => (v i).val) :
    Entry s.points s.points (fun i => value (z i) (v i)) := by
  constructor
  intro κ c f e x y a q
  exact value_at (s:=s.via e) (h.via e) (t:=fun i => v (f i)) (draw e r)
    (x:=x) (y:=y) ⟨a⟩ ⟨q⟩

theorem transition (h : At s.board a) (w : At s.trace z)
    (r : b.PolyWord fun i => (t i).val) :
    b.Decides fun i =>
      value (z i) (t i).succ = value (z i) (t i).castSucc * step (a i (t i)) := by
  have d := powerPoly (.wc 4) r (s.den_space fun i => (t i).isLt.le)
  have v := prefix_entry w (v:=fun i => (t i).castSucc) r
  have u := prefix_entry w (v:=fun i => (t i).succ) (r.add (.wc 1))
  have g := step_entry (stage_at h r)
  exact matrices u (v.mul g (d.mul (.wc 4)) (fun _ => by positivity)
    (fun i _ _ _ => (value_den (z i) (t i).castSucc _ _).mul (step_limit _ _ _).den))

theorem trace_test (h : At s.board a) (w : At s.trace z) :
    b.Decides fun i => verifies (a i) (z i) := by
  have start := matrices (prefix_entry w (v:=fun _ => 0) (.wc 0)) Entry.one
  have finish := matrices (prefix_entry w (v:=fun i => Fin.last (T i)) s.stages) (target_entry s)
  have test : Pred s.tSpace (fun i j =>
      value (z i) j.succ = value (z i) j.castSucc * step (a i j)) := by
    constructor
    intro κ c f e u r
    exact transition (s:=s.via e) (h.via e) (w.via e) (t:=u) r
  exact start.both (test.all.both finish)

theorem regular_test (h : At s.board a) :
    b.Decides fun i => (tile (a i)).Regular := by
  have d : Pred s.tSpace (fun i j =>
      ((decode (a i j)).step (shifts (K i))).R * ((decode (a i j)).step (shifts (K i))).R = 1) := by
    constructor
    intro κ c f e v w
    exact square_test (stage_at (s:=s.via e) (h.via e) (t:=v) w)
  have u : Pred s.trace (fun i y => verifies (a i) y) := by
    constructor
    intro κ c f e v w
    exact trace_test (s:=s.via e) (h.via e) (z:=v) ⟨w⟩
  exact d.all.both (u.some.of_iff fun _ => (verified _).symm)

theorem area_word (h : At s.board a) : b.PolyWord fun i => (tile (a i)).area := by
  have v := stage_at (s:=s.via s.tSpace.base) (h.via s.tSpace.base) (t:=Sigma.snd) s.tSpace.token
  exact s.tSpace.sum (v:=fun i j => (a i j).1.card.sqrt) (sqrt_word (active_at v).card)

theorem accepted_test (h : At s.board a) {p : ι → ℕ} (r : b.PolyWord p) (C : ℕ) :
    b.Decides fun i => accepted (a i) C (p i) := by
  have test : Pred s.tSpace (fun i j => admissible (a i j) (p i)) := by
    constructor
    intro κ c f e v w
    exact terms_test (stage_at (s:=s.via e) (h.via e) (t:=v) w) (draw e r)
  have z := area_word h
  have c := Decides.le (z.mul z) ((WordIn.wc (C^2)).mul s.labels)
  exact test.all.both ((c.of_iff fun i => by rw [pow_two]).both (regular_test h))

theorem board_pred (s : Setup b U K N T M) {p : ι → ℕ} (r : b.PolyWord p) (C : ℕ) :
    Pred s.board (fun i v => accepted v C (p i)) :=
  ⟨fun e v w => accepted_test (s:=s.via e) (a:=v) ⟨w⟩ (draw e r) C⟩
end
end Sharp.Uniform.TinySearch

/-! # Fitting the search in the polynomial setup budget -/
namespace Sharp.Uniform.TinySearch
open OAI.PowerSaving RAM Ty Bench
open Finset

open scoped Matrix Kronecker
noncomputable section
variable {ι κ μ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {d : Bench mode μ}
    {f : κ → ι} {N T : ι → ℕ}

def widthCap (C r : ℕ) := 2^(C*r*r)
def stageCap (C r : ℕ) := 2^(C*(r.log2+1)^2)
variable {r C n t : ℕ}

theorem log_le (h : 1 ≤ r) : r.log2+1 ≤ r :=
  (Nat.log2_lt (by omega)).mpr Nat.lt_two_pow_self

theorem stage_le (C : ℕ) (h : 1 ≤ r) : stageCap C r ≤ widthCap C r := by
  apply Nat.pow_le_pow_right (by decide)
  rw [pow_two,← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (log_le h)) (log_le h)

theorem letterCap (C : ℕ) (h : 1 ≤ r) : 2^(C*r) ≤ widthCap C r :=
  Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ h)

theorem sizes (v : 1 ≤ C) (h : 1 ≤ r) (a : n ≤ widthCap C r) (d : t ≤ widthCap C r) :
    RangeOK (widthCap C r) (r*r) n t (2^(C*r)) := by
  have e : r*r ≤ C*r*r :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ v)
  have u : 2^(r*r) ≤ widthCap C r := Nat.pow_le_pow_right (by decide) e
  exact ⟨(show 2^1 ≤ 2^(r*r) from Nat.pow_le_pow_right (by decide) (by nlinarith)).trans u,
    Nat.lt_two_pow_self.le.trans u,a,d,letterCap _ h,u⟩

theorem budget_eq (C r : ℕ) :
    2^(2^(100*C*r*r)) = 2^((widthCap C r)^100) := by
  unfold widthCap
  rw [← pow_mul,show 100*C*r*r=C*r*r*100 by ring]

structure Search (b : Bench mode ι) (C : ℕ) (r : ι → ℕ) : Prop where
  pos : 1 ≤ C
  word : b.PolyWord r
  lo : ∀ i, 1 ≤ r i
  small : Small b.size (fun i => 2^(widthCap C (r i)^100))

namespace Search
variable {R : ι → ℕ} (s : Search b C R)

include s

theorem via (e : c.PolyReads b f) : Search c C (R ∘ f) :=
  ⟨s.pos,draw e s.word,fun _ => s.lo _,(s.small.reindex f).trans e.size⟩

theorem small_width : Small b.size (fun i => widthCap C (R i)) := by
  refine s.small.mono fun i => ?_
  have w := sizes s.pos (s.lo i) (n:=0) (t:=0) (Nat.zero_le _) (Nat.zero_le _)
  exact ((Low.first (le_refl _)).high).finish w.two (by decide)

theorem width : b.PolyWord (fun i => widthCap C (R i)) :=
  powerPoly (.wc 2) (((WordIn.wc C).mul s.word).mul s.word) s.small_width

theorem length : b.PolyWord (fun i => C*R i) := (WordIn.wc C).mul s.word

theorem terms : b.PolyWord (fun i => 2^(C*R i)) :=
  powerPoly (.wc 2) s.length (s.small_width.mono fun i => letterCap C (s.lo i))

theorem params (a : b.PolyWord N) (w : b.PolyWord T)
    (n : ∀ i, N i ≤ widthCap C (R i)) (t : ∀ i, T i ≤ widthCap C (R i)) :
    Setup b (fun i => widthCap C (R i)) (fun i => R i*R i) N T (fun i => 2^(C*R i)) :=
  ⟨fun i => sizes s.pos (s.lo i) (n i) (t i),s.small,s.word.mul s.word,a,w,s.terms⟩

theorem pow_small (w : ∀ i, N i ≤ R i) : Small b.size (fun i => 2^(N i)) := by
  refine s.small_width.mono fun i => Nat.pow_le_pow_right (by decide) ?_
  exact (w i).trans ((Nat.le_mul_of_pos_left _ s.pos).trans (Nat.le_mul_of_pos_right _ (s.lo i)))
end Search
end
end Sharp.Uniform.TinySearch

/-! # Searching for the size and length of the template -/
namespace Sharp.Uniform.TinySearch
open OAI.PowerSaving RAM Ty Bench
open Finset

open scoped Matrix Kronecker
noncomputable section
variable {ι κ μ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {d : Bench mode μ}
    {f : κ → ι}

variable {R : ι → ℕ} {C : ℕ}

abbrev ShapeCode (C r : ℕ) := Fin (widthCap C r+1) × Fin (widthCap C r+1)

def fits (C r : ℕ) (a : ShapeCode C r) :=
  shape C r a.1.val a.2.val ∧
  ∃ u : Board (r*r) a.1.val a.2.val (2^(C*r)), accepted u C (C*r)

theorem fits_some (h : Found C) (r : ℕ) (hr : 1 ≤ r) : ∃ a, fits C r a := by
  obtain ⟨n,t,w,u,v⟩ := h r hr
  have ht : t ≤ widthCap C r := w.2.2.trans (stage_le _ hr)
  exact ⟨(⟨n,Nat.lt_succ_of_le w.2.1⟩,⟨t,Nat.lt_succ_of_le ht⟩),w,u,v⟩

namespace Search
variable (s : Search b C R)

def sides : Space b (fun i => Fin (widthCap C (R i)+1)) :=
  Space.fin (s.width.add (.wc 1))

def shapes : Space b (fun i => ShapeCode C (R i)) := s.sides.prod s.sides
include s

theorem logarithm : b.PolyWord (fun i => (R i).log2) := by
  have d : Pred (Space.fin s.word)
      (fun i j => 2^j.val ≤ R i ∧ R i < 2^(j.val+1)) := by
    constructor
    intro κ c f e j a
    have w : c.PolyWord fun i => (j i).val := a
    have v := s.via e
    have lo := powerPoly (.wc 2) w (v.pow_small (fun i => (j i).isLt.le))
    have hi := powerPoly (.wc 2) (w.add (.wc 1)) (v.pow_small (fun i => (j i).isLt))
    exact (Decides.le lo v.word).both (Decides.lt v.word hi)
  let u (i : ι) : Fin (R i) := ⟨(R i).log2,log_le (s.lo i)⟩
  have r (i : ι) : R i ≠ 0 := Nat.ne_zero_of_lt (s.lo i)
  refine d.find (u:=u) (fun i => ⟨Nat.log2_self_le (r i),Nat.lt_log2_self⟩) ?_
  intro i y a
  apply Fin.ext
  have l := (Nat.log2_lt (r i)).mpr a.2
  have j := mt (Nat.log2_lt (n:=R i) (k:=y.val) (r i)).mp (not_lt.mpr a.1)
  change y.val = (R i).log2
  omega

theorem stage_cap : b.PolyWord (fun i => stageCap C (R i)) := by
  have l := s.logarithm.add (.wc 1)
  have p := (WordIn.wc C).mul (l.mul l)
  have v : b.PolyWord fun i => C*((R i).log2+1)^2 := p.congr fun i => by rw [pow_two]
  exact powerPoly (.wc 2) v (s.small_width.mono fun i => stage_le C (s.lo i))

theorem shape_test : Pred s.shapes (fun i a => fits C (R i) a) := by
  constructor
  intro κ c f e u h
  have r : At (s.via e).shapes u := ⟨h⟩
  have a : c.PolyWord fun i => (u i).1.val := r.left.word
  have w : c.PolyWord fun i => (u i).2.val := r.right.word
  have q := (s.via e).params a w (fun i => Nat.le_of_lt_succ (u i).1.isLt)
    (fun i => Nat.le_of_lt_succ (u i).2.isLt)
  have j := (Decides.le (.wc 1) a).both
    ((Decides.le a (draw e s.width)).both (Decides.le w (draw e s.stage_cap)))
  exact j.both (board_pred q (draw e s.length) C).some
end Search
end
end Sharp.Uniform.TinySearch
