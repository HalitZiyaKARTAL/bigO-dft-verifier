import Submission.Sharp.CyclicInverse

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

/-! # From a transform shear to two ordinary transforms -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset

theorem back_back {r : ℕ} (u : Fin r) : back r (back r u) = u := by
  apply Fin.ext
  change (r - (r - u.val)%r) % r = u.val
  by_cases t : u.val = 0
  · simp [t]
  rw [Nat.mod_eq_of_lt (show r-u.val < r by omega),Nat.sub_sub_self u.isLt.le,
    Nat.mod_eq_of_lt u.isLt]

theorem rev_add (r : ℕ) (v w : Fin r → ℂ) : rev r (v+w) = rev r v + rev r w := by
  ext u
  simp [rev,adj,fft,mul_add,sum_add_distrib]

theorem dft_neg (r : ℕ) (v : Fin r → ℂ) : dft r (-v) = -dft r v := by
  ext u
  simp [dft]

def flip2 (x : Fin 2) : Fin 2 := pick 1 0 x

def exchange {X : Type} (z : X × Fin 2 → ℂ) (u : X × Fin 2) := z (u.1,flip2 u.2)

def adjust (r : ℕ) (v : Fin r → ℂ) (u : Fin r) : ℂ := -(r:ℂ) * v (back r u)
def lower (r : ℕ) (v : Fin r → ℂ) (u : Fin r) : ℂ := -(r:ℂ)⁻¹ * v (back r u)

theorem lower_adjust (r : ℕ) (v : Fin r → ℂ) : lower r (adjust r v) = v := by
  ext u
  have p : (r:ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt u.isLt)
  simp [lower,adjust,back_back,p]

theorem adjust_lower (r : ℕ) (v : Fin r → ℂ) : adjust r (lower r v) = v := by
  ext u
  have p : (r:ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt u.isLt)
  simp [lower,adjust,back_back,p]

theorem lower_dft (r : ℕ) (v : Fin r → ℂ) : lower r (dft r v) = -rev r v := by
  ext u
  simp [lower,rev,adj_eq]

def duo (r : ℕ) (v : Fin r × Fin 2 → ℂ) (u : Fin r × Fin 2) :=
  dft r (fun a => v (a,u.2)) u.1

theorem pair_trick (r : ℕ) (v : Fin r × Fin 2 → ℂ) :
    side 0 (adjust r) (exchange (boost (dft r) (exchange
      (boost (fun z => -rev r z) (exchange (boost (dft r) v)))))) = duo r v := by
  let a (u : Fin r) := v (u,0)
  let b (u : Fin r) := v (u,1)
  have t : b + -rev r (a+dft r b) = -rev r a := by
    rw [rev_add,rev_left]
    abel
  have q : a+dft r b+dft r (b + -rev r (a+dft r b)) = dft r b := by
    rw [t,dft_neg,rev_right]; abel
  have k : adjust r (b + -rev r (a+dft r b)) = dft r a := by
    rw [t,← lower_dft,adjust_lower]
  ext ⟨u,j⟩
  fin_cases j <;> simp [exchange,flip2,side,boost,pick,duo]
  · exact congrFun k u
  · exact congrFun q u
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
variable {X : ι → Type} {x : Space b X}
variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {M : ι → ℕ} {n : ℕ}

open Function
variable {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {s : Space b I}
variable {r : ι → ℕ} {hr : b.PolyWord r}

theorem swap_acts (s : Space b I) (x : Space b X) (M : ι → ℕ) :
    Slices s (x.prod (bits b)) M 1 (fun _ => exchange) := by
  have t : Func (bits b) (bits b) (fun _ => flip2) := by
    constructor
    intro κ c f e u w
    have d := Space.eq (x:=(bits b).via e) (u:=u) (u':=fun _ => 0) w (.wc 0)
    exact (iteN d (.wc 1) (.wc 0)).congr fun i => by simp [Space.rank,bits,Space.fin,flip2,pick]; split <;> rfl
  exact Slices.ofActs (Acts.read ((Func.fst x (bits b)).pair ((Func.snd x _).comp t))) s

theorem lower_undo (p : ∀ i, 0 < r i) :
    Undo s (Space.fin hr) M 1 (fun i => lower (r i)) := by
  have a : b.Computes sc fun i => -(r i:ℂ) := negScalar (natScalar hr)
  have w : b.Computes sc fun i => -(r i:ℂ)⁻¹ :=
    negScalar ((natScalar hr).inv fun i => Nat.cast_ne_zero.2 (p i).ne')
  exact ⟨_,Slices.ofActs (Acts.route (back_func hr) (Coeffs.const w)) s,
    Slices.ofActs (Acts.route (back_func hr) (Coeffs.const a)) s,
    fun _ => adjust_lower _,fun _ => lower_adjust _⟩

theorem AddOn.duo (h : AddOn s (Space.fin hr) M n (fun i => dft (r i)))
    (p : ∀ i, 0 < r i) (pm : ∀ i, 1 ≤ M i) (inh : ∀ i, Nonempty (I i)) :
    Slices s ((Space.fin hr).prod (bits b)) M (3*n+6) (fun i => Cyclic.duo (r i)) := by
  have a := lower_undo (s:=s) (M:=M) (hr:=hr) p
  have g : AddOn s (Space.fin hr) M (1+n+1) (fun i z => -rev (r i) z) :=
    (h.post a pm inh).congr fun i z u => congrFun (lower_dft (r i) z) u
  have t := swap_acts s (Space.fin hr) M
  have j : Slices s (Space.fin hr) M 1 (fun i => adjust (r i)) :=
    Slices.ofActs (Acts.route (back_func hr) (Coeffs.const (negScalar (natScalar hr)))) s
  have u := (j.side pm 0).comp (t.comp (h.slices.comp (t.comp
    (g.slices.comp (t.comp h.slices)))))
  exact (u.pad (show _ ≤ 3*n+6 by omega)).congr fun i z v => congrFun (pair_trick (r i) z) v
end
end Sharp.Cyclic

/-! # Parallel transfers between two disjoint intervals -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset

structure Span (r n a d : ℕ) : Prop where
  left : ∀ u < n, a+u < r
  right : ∀ u < n, d+u < r
  disj : a+n ≤ d ∨ d+n ≤ a

def bend {r : ℕ} (n a d : ℕ) (c : ℂ) (v : Fin r → ℂ) (j : Fin r) :=
  if a ≤ j.val ∧ j.val-a < n then v j + c * line v (d+(j.val-a)) else v j

namespace Span
variable {r n a d : ℕ} (s : Span r n a d)

include s in
theorem swap : Span r n d a := ⟨s.right,s.left,s.disj.symm⟩

def lo (u : Fin n) : Fin r := ⟨a+u.val,s.left u u.isLt⟩
def hi (u : Fin n) : Fin r := ⟨d+u.val,s.right u u.isLt⟩

def lift (z : Fin n × Fin 2) : Fin r := pick (s.lo z.1) (s.hi z.1) z.2

theorem inj : Function.Injective s.lift := by
  rintro ⟨u,i⟩ ⟨v,j⟩ e
  have t := congrArg Fin.val e
  have := s.disj
  fin_cases i <;> fin_cases j <;> simp [lift,pick,lo,hi] at t ⊢ <;>
    first | exact Fin.ext t | omega

theorem bend_lo (c : ℂ) (v : Fin r → ℂ) (u : Fin n) :
    bend n a d c v (s.lo u) = v (s.lo u) + c*v (s.hi u) := by
  simp [bend,lo,hi,line,u.isLt,s.right u u.isLt]

theorem bend_hi (c : ℂ) (v : Fin r → ℂ) (u : Fin n) :
    bend n a d c v (s.hi u) = v (s.hi u) := by
  have := s.disj
  exact ite_eq_right (show ¬ (a ≤ d+u.val ∧ d+u.val-a < n) by omega)
include s in
theorem bend_undo (c : ℂ) (v : Fin r → ℂ) :
    bend n a d (-c) (bend n a d c v) = v := by
  funext i
  by_cases t : a ≤ i.val ∧ i.val-a < n
  · let u : Fin n := ⟨i.val-a,t.2⟩
    have e : s.lo u = i := Fin.ext (Nat.add_sub_of_le t.1)
    rw [← e,s.bend_lo,s.bend_lo,s.bend_hi]
    ring
  simp [bend,t]
end Span

variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
variable {M r n a d : ι → ℕ} {hr : b.PolyWord r} {hn : b.PolyWord n}
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] {s : Space b I}

theorem span_func (ha : b.PolyWord a) (hd : b.PolyWord d) (g : ∀ i, Span (r i) (n i) (a i) (d i)) :
    Func ((Space.fin hn).prod (bits b)) (Space.fin hr) (fun i => (g i).lift) := by
  constructor
  intro κ c f e u w
  have i := (Func.fst (Space.fin hn) (bits b)).get e u w
  have j := (Func.snd (Space.fin hn) (bits b)).get e u w
  have t := Space.eq (x:=(bits b).via e) (u:=fun i => (u i).2) (u':=fun _ => 0) j (.wc 0)
  refine (iteN t ((draw e ha).add i) ((draw e hd).add i)).congr ?_
  intro k
  simp only [Space.rank,Space.fin,Span.lift,pick]
  split <;> rfl

theorem bend_acts (hn : b.PolyWord n) (ha : b.PolyWord a) (hd : b.PolyWord d)
    (g : ∀ i, Span (r i) (n i) (a i) (d i)) (p : ∀ i, 2 ≤ M i)
    {z : ℂ} (hc : ((Space.fin hn).scan).Computes sc fun _ => z) (nz : z ≠ 0) :
    Acts (Space.fin hr) M 7 (fun i => bend (n i) (a i) (d i) z) := by
  have h := shear_nz (s:=Space.fin hn) p hc (fun _ => nz)
  refine h.embed (span_func (hn:=hn) ha hd g) (fun i => (g i).inj)
    (fun i => le_trans (by decide) (p i)) ?_ ?_
  · rintro i v ⟨u,j⟩
    fin_cases j <;> simp [shears,shear,Span.lift,pick,(g i).bend_hi,(g i).bend_lo]
  intro i v u ne
  refine ite_eq_right ?_
  intro t
  let w : Fin (n i) := ⟨u.val-a i,t.2⟩
  exact ne ⟨(w,0),by rw [Span.lift,pick_zero]; exact Fin.ext (Nat.add_sub_of_le t.1)⟩

theorem bend_undo (hn : b.PolyWord n) (ha : b.PolyWord a) (hd : b.PolyWord d)
    (g : ∀ i, Span (r i) (n i) (a i) (d i)) (p : ∀ i, 2 ≤ M i) :
    Undo s (Space.fin hr) M 7 (fun i => bend (n i) (a i) (d i) 1) := by
  have u := bend_acts (hr:=hr) hn ha hd g p Can.one one_ne_zero
  have v := bend_acts (hr:=hr) hn ha hd g p (negScalar Can.one) (neg_ne_zero.mpr one_ne_zero)
  exact ⟨_,Slices.ofActs u s,Slices.ofActs v s,fun i => (g i).bend_undo 1,
    fun i z => by simpa using (g i).bend_undo (-1) z⟩
end
end Sharp.Cyclic

/-! # Folding residues into the first coordinates and spreading back -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset

def width (r m d : ℕ) := min m (r-d)

theorem width_span {r m d : ℕ} (mr : m ≤ r) (md : m ≤ d) :
    Span r (width r m d) 0 d := by
  unfold width
  constructor
  · intro u h; omega
  · intro u h; omega
  · omega

def up {r : ℕ} (m : ℕ) : ℕ → (Fin r → ℂ) → Fin r → ℂ
  | 0,v => v
  | j+1,v => bend (width r m ((j+1)*m)) 0 ((j+1)*m) 1 (up m j v)

def down {r : ℕ} (m : ℕ) : ℕ → (Fin r → ℂ) → Fin r → ℂ
  | 0,v => v
  | j+1,v => bend (width r m ((j+1)*m)) ((j+1)*m) 0 1 (down m j v)
section
variable {r m : ℕ} (j : ℕ) (v : Fin r → ℂ)

theorem up_high {a : ℕ} (ha : m ≤ a) : line (up m j v) a = line v a := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [up]
    simp only [line] at ih ⊢
    split
    · rename_i h
      rw [dite_eq_left h,dite_eq_left h] at ih
      simp only [bend,Nat.sub_zero]
      rw [ite_eq_right (show ¬ (0 ≤ a ∧ a < width r m ((j+1)*m)) by unfold width; omega)]
      exact ih
    · rfl

theorem up_low (u : Fin r) (hu : u.val < m) :
    up m j v u = ∑ a ∈ range (j+1), line v (a*m+u) := by
  induction j with
  | zero => simp [up]
  | succ j ih =>
    rw [up,bend,sum_range_succ,ih,one_mul,Nat.sub_zero]
    have t : m ≤ (j+1)*m+u.val := by rw [Nat.succ_mul]; omega
    rw [up_high _ _ t]
    by_cases h : (j+1)*m+u.val < r
    · rw [ite_eq_left (by unfold width; omega)]
    · rw [ite_eq_right (by unfold width; omega)]
      simp [line,h]

theorem down_low {u : ℕ} (hu : u < m) : line (down m j v) u = line v u := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [down]
    simp only [line] at ih ⊢
    split
    · rename_i h
      rw [dite_eq_left h,dite_eq_left h] at ih
      rw [bend,ite_eq_right (by dsimp only; rw [Nat.succ_mul]; omega)]
      exact ih
    · rfl

theorem down_value (pm : 0 < m) (z : ∀ a : Fin r, m ≤ a.val → v a = 0) (u : Fin r) :
    down m j v u = if u.val < (j+1)*m then line v (u.val%m) else v u := by
  induction j with
  | zero =>
    rw [down,zero_add,one_mul]
    split
    · rename_i h; rw [Nat.mod_eq_of_lt h,line_at]
    · rfl
  | succ j ih =>
    rw [down,bend,ih,one_mul,zero_add]
    let d := (j+1)*m
    have md : m ≤ d := by unfold d; rw [Nat.succ_mul]; omega
    change (if d ≤ u.val ∧ u.val-d < width r m d then
      (if u.val < d then _ else _) + line (down m j v) (u.val-d) else
      if u.val < d then _ else _) = _
    rw [show (j+1+1)*m = d+m from Nat.succ_mul ..]
    by_cases lo : u.val < d
    · rw [ite_eq_right (by omega),ite_eq_left lo,ite_eq_left (by omega)]
    rw [ite_eq_right lo]
    by_cases hi : u.val < d+m
    · have t : u.val-d < m := by omega
      have q : u.val%m = u.val-d := by
        nth_rw 1 [show u.val = (u.val-d)+(j+1)*m by change _ = _+d; omega]
        rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt t]
      rw [ite_eq_left (by unfold width; omega),ite_eq_left hi,z u (by omega),
        zero_add,down_low _ _ t,q]
    · rw [ite_eq_right (by unfold width; omega),ite_eq_right hi]
end

variable {ι : Type} {mode : Bool} {b : Bench mode ι}
variable {M r m : ι → ℕ} {hr : b.PolyWord r}
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] {s : Space b I}

theorem reversible_fold (hm : b.PolyWord m) (mr : ∀ i, m i ≤ r i)
    (p : ∀ i, 2 ≤ M i) (j : ℕ) :
    Undo s (Space.fin hr) M (7*j) (fun i => up (m i) j) ∧
    Undo s (Space.fin hr) M (7*j) (fun i => down (m i) j) := by
  induction j with
  | zero => exact ⟨Undo.refl ..,Undo.refl ..⟩
  | succ j ih =>
    rw [Nat.mul_succ]
    have hd : b.PolyWord (fun i => (j+1)*m i) := (WordIn.wc (j+1)).mul hm
    have hw := hm.minimum (hr.sub hd)
    have h (i : ι) := width_span (mr i) (show m i ≤ (j+1)*m i by rw [Nat.succ_mul]; omega)
    exact ⟨(bend_undo hw (.wc 0) hd h p).comp ih.1,
      (bend_undo hw hd (.wc 0) (fun i => (h i).swap) p).comp ih.2⟩
end
end Sharp.Cyclic

/-! # A shear by a product through a shorter cyclic transform -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset

theorem sum_blocks (f : ℕ → ℂ) (j m : ℕ) :
    ∑ a ∈ range (j*m), f a = ∑ b ∈ range j, ∑ c ∈ range m, f (b*m+c) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]
section
variable {r m : ℕ}

def first (mr : m ≤ r) (v : Fin r → ℂ) : Fin m → ℂ := v ∘ Fin.castLE mr
def pad (r : ℕ) (v : Fin m → ℂ) (u : Fin r) := line v u

theorem line_big (v : Fin m → ℂ) (u : ℕ) (h : m ≤ u) : line v u = 0 :=
  dite_eq_right (not_lt.mpr h)

theorem sum_line (v : Fin r → ℂ) (mr : r ≤ m) (f : ℕ → ℂ) :
    ∑ a : Fin r, f a * v a = ∑ a ∈ range m, f a * line v a := by
  rw [← sum_subset (range_mono mr) (f:=fun a => f a * line v a) (by
    intro a _ h
    rw [line_big _ a (not_lt.mp (mt mem_range.mpr h)),mul_zero])]
  rw [← Fin.sum_univ_eq_sum_range]
  simp

theorem up_freq (mr : m ≤ r) (high : r ≤ 8*m) (v : Fin r → ℂ) (a : Fin m) :
    dft m (first mr (up m 7 v)) a = ∑ b : Fin r, knot m ^ (a.val*b.val) * v b := by
  rw [sum_line v high (fun b => knot m ^ (a.val*b)),sum_blocks]
  change (∑ c : Fin m, knot m ^ (a.val*c.val) * up m 7 v (Fin.castLE mr c)) = _
  rw [sum_comm (s:=range 8)]
  simp_rw [← Fin.sum_univ_eq_sum_range (n:=m)]
  refine sum_congr rfl ?_
  intro c _
  rw [up_low (m:=m) 7 v (Fin.castLE mr c) c.isLt,mul_sum]
  refine sum_congr rfl ?_
  intro b _
  have t : knot m ^ (a.val*(b*m+c.val)) = knot m ^ (a.val*c.val) := by
    rw [Nat.mul_add,pow_add,← Nat.mul_assoc,Nat.mul_comm _ m,pow_mul,
      knot_full (Nat.zero_lt_of_lt a.isLt),one_pow,one_mul]
  rw [t]
  rfl

theorem down_adj (high : r ≤ 8*m) (pm : 0 < m) (v : Fin m → ℂ) (u : Fin r) :
    down m 7 (pad r (adj m v)) u =
      ∑ a : Fin m, (knot m)⁻¹ ^ (u.val*a.val) * v a := by
  rw [down_value 7 (pad r (adj m v)) pm (fun a h => line_big _ _ h),
    ite_eq_left (lt_of_lt_of_le u.isLt high),line,
    dite_eq_left (lt_of_le_of_lt (Nat.mod_le u.val m) u.isLt),pad,line]
  dsimp only
  rw [dite_eq_left (Nat.mod_lt _ pm)]
  unfold adj fft
  refine sum_congr rfl ?_
  intro a _
  change (knot m)⁻¹ ^ (u.val%m*a.val) * _ = _
  rw [pow_mul,power_mod (show (knot m)⁻¹ ^ m = 1 from (root_primitive m pm).inv.pow_eq_one),pow_mul]

def stripe (D : Fin m → ℂ) (v : Fin r → ℂ) (u : Fin r) :=
  ∑ a : Fin m, (knot m)⁻¹ ^ (u.val*a.val) *
    (D a * ∑ b : Fin r, knot m ^ (a.val*b.val) * v b)
end

variable {ι : Type} {mode : Bool} {b : Bench mode ι}
variable {M m r : ι → ℕ} {hr : b.PolyWord r} {hm : b.PolyWord m}
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] {s : Space b I}
  {n : ℕ}

theorem AddOn.pad {T : ∀ i, (Fin (m i) → ℂ) → Fin (m i) → ℂ}
    (h : AddOn s (Space.fin hm) M n T) (p : ∀ i, 1 ≤ M i) (mr : ∀ i, m i ≤ r i) :
    AddOn s (Space.fin hr) M n (fun i z => Cyclic.pad (r i) (T i (first (mr i) z))) := by
  have t : Func (Space.fin hm) (Space.fin hr) (fun i => Fin.castLE (mr i)) :=
    ⟨fun _ _ w => w⟩
  refine h.embed t (fun _ _ _ g => Fin.castLE_injective _ g) p ?_ ?_
  · intro i z u
    exact line_at _ u
  intro i z u ne
  exact line_big _ _ (not_lt.mp fun e => ne ⟨⟨u.val,e⟩,rfl⟩)

theorem AddOn.stripe (h : Slices s (Space.fin hm) M n (fun i => dft (m i)))
    (p : ∀ i, 2 ≤ M i) (inh : ∀ i, Nonempty (I i))
    (pm : ∀ i, 0 < m i) (mr : ∀ i, m i ≤ r i) (high : ∀ i, r i ≤ 8*m i)
    {D : ∀ i, Fin (m i) → ℂ} (a : Coeffs (Space.fin hm) D)
    (sm : ∀ i u, ‖D i u‖ ≤ 1) :
    AddOn s (Space.fin hr) M (4*n+214) (fun i => Cyclic.stripe (r:=r i) (D i)) := by
  have k (i : ι) : 1 ≤ M i := le_trans (by decide) (p i)
  have t := ((AddOn.diag (s:=s) p a sm).pre (h.reversible pm) k).post
    (h.reversible_adj pm) k inh
  have u := t.pad (hr:=hr) k mr
  have v := reversible_fold (s:=s) (hr:=hr) hm mr p 7
  have g := (u.pre v.1 k).post v.2 k inh
  have ge : 7*7+(7*7+((n+1)+((n+1)+14+(n+1))+(n+1))+7*7)+7*7 = 4*n+214 := by omega
  rw [ge] at g
  refine g.congr ?_
  intro i z w
  rw [down_adj (high i) (pm i)]
  unfold Cyclic.stripe
  exact sum_congr rfl fun a _ => by rw [up_freq (mr i) (high i)]
end
end Sharp.Cyclic
