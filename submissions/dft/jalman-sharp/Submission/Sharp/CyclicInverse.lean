import Submission.Sharp.CyclicScalar
import Mathlib.Tactic.FinCases

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

/-! # A cyclic factor is a single transform layer -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset

def F (r : ℕ) : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun a b => knot r ^ (a.val*b.val)

def single (r : ℕ) (p : 0 < r) : Panel (Fin r) where
  n := 1
  key _ := ⟨0,p⟩
  order _ _ := r
  digit a _ := a.val
  src := id
  coeff _ := 1

theorem single_good {r M : ℕ} (p : 0 < r) (h : r ≤ M) : (single r p).Good M where
  stable _ := rfl
  same _ := rfl
  cap _ _ := h
  bound a _ := a.isLt
  unique _ _ _ h := Fin.ext (congrFun h (0 : Fin 1))
  full _ d hd := by
    change Fin 1 → ℕ at d
    exact ⟨⟨d 0,hd (0 : Fin 1)⟩,rfl,funext fun a => congrArg d (Subsingleton.elim _ _)⟩

theorem single_mat (r : ℕ) (p : 0 < r) : (single r p).mat = F r := by
  apply Matrix.ext_iff_mulVec.mpr
  intro z
  ext u
  rw [Panel.eval]
  refine sum_congr rfl ?_
  intro y _
  rw [ite_eq_left (by rfl)]
  change (∏ _a : Fin 1, knot r ^ (u.val*y.val)) * (1 * z y) = knot r ^ (u.val*y.val) * z y
  simp
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
variable {M r : ι → ℕ}

theorem single_flow (h : b.PolyWord r) (p : ∀ i, 0 < r i) (u : ∀ i, r i ≤ M i) :
    Flow (Space.fin h) M 1 (fun i => F (r i)) := by
  have t : Made (Space.fin h) (fun i => single (r i) (p i)) :=
    ⟨.wc 1,⟨fun _ _ _ => .wc 0⟩,Func.id _,Coeffs.one,fun e _ v _ _ => ⟨draw e h,v⟩⟩
  exact (Flow.step t (fun i => single_good (p i) (u i))).congr fun _ => single_mat ..

theorem single_acts (h : b.PolyWord r) (p : ∀ i, 0 < r i) (u : ∀ i, r i ≤ M i) :
    Acts (Space.fin h) M 1 (fun i => dft (r i)) := (single_flow h p u).acts
end
end Sharp.Cyclic

/-! # Shears on a pair of coordinates -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
variable {M : ι → ℕ} {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {s : Space b X} {x y z : (Σ i, X i) → ℂ}

abbrev bits (b : Bench mode ι) : Space b (fun _ => Fin 2) := Space.fin (.wc 2)

def pick {α : Type} (x y : α) (a : Fin 2) := if a = 0 then x else y

@[simp] theorem pick_zero {α : Type} (x y : α) : pick x y 0 = x := ite_eq_left rfl
@[simp] theorem pick_one {α : Type} (x y : α) : pick x y 1 = y := ite_eq_right (by decide)

theorem diag_pair (a : s.scan.Computes sc x) (d : s.scan.Computes sc y) :
    Acts (s.prod (bits b)) M 1 (fun i v u => pick (x ⟨i,u.1⟩) (y ⟨i,u.1⟩) u.2 * v u) := by
  apply Acts.diag
  constructor
  intro κ c f e u w
  have t := Space.eq (x:=(bits b).via e) (u:=fun i => (u i).2) (u':=fun _ => 0)
    ((Func.snd s (bits b)).get e u w) (.wc 0)
  let v := s.select e (fun i => (u i).1) ((Func.fst s (bits b)).get e u w)
  exact branchScalar t (pull v a) (pull v d)

theorem F_two : dft 2 = fun v => pick (v 0 + v 1) (v 0 - v 1) := by
  funext v i
  change (∑ j : Fin 2, knot 2 ^ (i.val*j.val) * v j) = _
  rw [Fin.sum_univ_two,knot_two]
  fin_cases i <;> simp [pick]
  ring

theorem hadamard (p : ∀ i, 2 ≤ M i) :
    Acts (bits b) M 1 (fun _ v => pick (v 0 + v 1) (v 0 - v 1)) :=
  (single_acts (.wc 2) (fun _ => by decide) p).congr fun _ _ _ => by rw [F_two]

def shear (z : ℂ) (v : Fin 2 → ℂ) := pick (v 0 + z*v 1) (v 1)

def shears {X : Type} (z : X → ℂ) (v : X × Fin 2 → ℂ) (u : X × Fin 2) :=
  shear (z u.1) (fun a => v (u.1,a)) u.2

theorem shear_nz (p : ∀ i, 2 ≤ M i) (a : s.scan.Computes sc z) (nz : ∀ i, z i ≠ 0) :
    Acts (s.prod (bits b)) M 7 (fun i => shears fun a => z ⟨i,a⟩) := by
  have h := (hadamard (b:=b) p).copies s
  have u := diag_pair (s:=s) (M:=M) (constNat (b:=s.scan) 10) ((constNat 8).mul a)
  have v := diag_pair (s:=s) (M:=M) (constNat (b:=s.scan) 3) (negScalar Can.one)
  have w := diag_pair (s:=s) (M:=M) (constNat (b:=s.scan) 2) Can.one
  have t := diag_pair (s:=s) (M:=M) ((constNat (b:=s.scan) 80).inv (fun _ => by
      change ((80 : ℕ) : ℂ) ≠ 0; norm_num))
    (((constNat 48).mul a).inv (fun i => mul_ne_zero (by
      change ((48 : ℕ) : ℂ) ≠ 0; norm_num) (nz i)))
  refine (t.comp (h.comp (w.comp (h.comp (v.comp (h.comp u)))))).congr ?_
  rintro i g ⟨k,j⟩
  fin_cases j <;> simp only [shears,shear,pick_zero,pick_one]
  · change (↑(80:ℕ) : ℂ)⁻¹ * _ = _
    norm_num
    ring
  · change ((↑(48:ℕ) : ℂ) * z ⟨i,k⟩)⁻¹ * _ = _
    have r := nz ⟨i,k⟩
    norm_num
    field_simp
    ring

theorem shear_small (p : ∀ i, 2 ≤ M i) (a : s.scan.Computes sc z) (sm : ∀ i, ‖z i‖ ≤ 1) :
    Acts (s.prod (bits b)) M 14 (fun i => shears fun a => z ⟨i,a⟩) := by
  have g : s.scan.Computes sc (fun _ => (2:ℂ)) := (constNat 2).congr fun _ => by norm_num
  have h := shear_nz p (negScalar g) (fun _ => by norm_num)
  have v : s.scan.Computes sc (fun i => z i + 2) := a.add g
  have u := shear_nz p v (fun i => by
    intro e
    have t := sm i
    rw [eq_neg_of_add_eq_zero_left e,norm_neg] at t
    norm_num at t)
  refine (h.comp u).congr ?_
  rintro i t ⟨j,k⟩
  fin_cases k <;> simp [shears,shear,pick]
  ring
end
end Sharp.Cyclic

/-! # Scheduling identical operations on independent inputs -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
variable {X Y : ι → Type} {x : Space b X} {y : Space b Y} {P : ι → Prop}
variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {M : ι → ℕ} {m n : ℕ}

variable {T U : ∀ i, (X i → ℂ) → X i → ℂ}
variable [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {V : ∀ i, (Y i → ℂ) → Y i → ℂ}
open Function
variable {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {s : Space b I}

def Slices (s : Space b I) (x : Space b X) (M : ι → ℕ) (n : ℕ)
    (T : ∀ i, (X i → ℂ) → X i → ℂ) : Prop :=
  Acts (s.prod x) M n (fun i z u => T i (fun a => z (u.1,a)) u.2)

namespace Slices

theorem ofActs (h : Acts x M n T) (s : Space b I) : Slices s x M n T := h.copies s

theorem acts (h : Slices s x M n T) :
    Acts (s.prod x) M n (fun i z u => T i (fun a => z (u.1,a)) u.2) := h

theorem refl (s : Space b I) (x : Space b X) (M : ι → ℕ) : Slices s x M 0 (fun _ => id) :=
  ofActs (Acts.refl x M) s

theorem congr (h : Slices s x M n T) (eq : ∀ i z u, T i z u = U i z u) :
    Slices s x M n U :=
  (show T = U from funext fun i => funext fun z => funext (eq i z)) ▸ h

theorem comp (h : Slices s x M n T) (g : Slices s x M m U) :
    Slices s x M (m+n) (fun i z => T i (U i z)) := h.acts.comp g.acts

theorem pad (h : Slices s x M m T) (le : m ≤ n) : Slices s x M n T := h.acts.pad le

theorem embed {E : ∀ i, X i → Y i} (h : Slices s x M n T)
    (t : Func x y E) (j : ∀ i, Injective (E i)) (p : ∀ i, 1 ≤ M i)
    (act : ∀ i z u, V i z (E i u) = T i (z ∘ E i) u)
    (rest : ∀ i z v, (¬∃ u, E i u = v) → V i z v = z v) :
    Slices s y M n V := by
  let D (i : ι) (u : I i × X i) := (u.1,E i u.2)
  have g : Func (s.prod x) (s.prod y) D :=
    (Func.fst s x).pair ((Func.snd s x).comp t)
  refine h.acts.embed g ?_ p (fun i z u => act i (fun a => z (u.1,a)) u.2) ?_
  · intro i a b hab
    simp [D,(j i).eq_iff] at hab
    exact Prod.ext hab.1 hab.2
  · intro i z v hv
    refine rest i (fun a => z (v.1,a)) v.2 ?_
    rintro ⟨u,hu⟩
    exact hv ⟨(v.1,u),Prod.ext rfl hu⟩

theorem cases (d : b.Decides P)
    (l : Slices (s.via (restricted b P)) (x.via (restricted b P)) (M ∘ Subtype.val) n
      (fun i => T i.val))
    (r : Slices (s.via (restricted b fun i => ¬P i)) (x.via (restricted b fun i => ¬P i))
      (M ∘ Subtype.val) n (fun i => T i.val)) : Slices s x M n T :=
  Acts.cases d l.acts r.acts
end Slices

def boost {X : Type} (T : (X → ℂ) → X → ℂ) (v : X × Fin 2 → ℂ) (u : X × Fin 2) : ℂ :=
  pick (v (u.1,0) + T (fun a => v (a,1)) u.1) (v (u.1,1)) u.2

def AddOn (s : Space b I) (x : Space b X) (M : ι → ℕ) (n : ℕ)
    (T : ∀ i, (X i → ℂ) → X i → ℂ) : Prop :=
  Slices s (x.prod (bits b)) M n (fun i => boost (T i))

namespace AddOn

theorem slices (h : AddOn s x M n T) :
    Slices s (x.prod (bits b)) M n (fun i => boost (T i)) := h

theorem congr (h : AddOn s x M n T) (eq : ∀ i z u, T i z u = U i z u) :
    AddOn s x M n U :=
  (show T = U from funext fun i => funext fun z => funext (eq i z)) ▸ h

theorem diag {z : ∀ i, X i → ℂ} (p : ∀ i, 2 ≤ M i) (a : Coeffs x z)
    (sm : ∀ i u, ‖z i u‖ ≤ 1) :
    AddOn s x M 14 (fun i v u => z i u * v u) :=
  Slices.ofActs (shear_small (z:=fun j => z j.1 j.2) p a.scan (fun j => sm j.1 j.2)) s

theorem zero (s : Space b I) (x : Space b X) (M : ι → ℕ) :
    AddOn s x M 0 (fun _ _ _ => 0) := by
  refine (Slices.refl _ _ _).congr ?_
  rintro i z ⟨u,a⟩
  fin_cases a <;> simp [boost,pick]

theorem add (h : AddOn s x M m T) (g : AddOn s x M n U) :
    AddOn s x M (m+n) (fun i z u => T i z u + U i z u) := by
  refine (g.slices.comp h.slices).congr ?_
  rintro i z ⟨u,a⟩
  fin_cases a <;> simp [boost,pick,add_assoc]

theorem embed {E : ∀ i, X i → Y i} (h : AddOn s x M n T)
    (t : Func x y E) (j : ∀ i, Injective (E i)) (p : ∀ i, 1 ≤ M i)
    (act : ∀ i z u, V i z (E i u) = T i (z ∘ E i) u)
    (rest : ∀ i z v, (¬∃ u, E i u = v) → V i z v = 0) :
    AddOn s y M n V := by
  let D (i : ι) (u : X i × Fin 2) := (E i u.1,u.2)
  have g : Func (x.prod (bits b)) (y.prod (bits b)) D :=
    ((Func.fst x _).comp t).pair (Func.snd x _)
  refine h.slices.embed g ?_ p ?_ ?_
  · intro i a b hab
    simp [D,(j i).eq_iff] at hab
    exact Prod.ext hab.1 hab.2
  · rintro i z ⟨u,a⟩
    simp [boost,D,act,Function.comp_def]
  rintro i z ⟨u,a⟩ hu
  have r : ¬∃ w, E i w = u := by
    rintro ⟨v,hv⟩
    exact hu ⟨(v,a),Prod.ext hv rfl⟩
  fin_cases a <;> simp [boost,pick,rest _ _ _ r]
end AddOn
end
end Sharp.Cyclic

/-! # Reversible changes of coordinates around a shear -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {f : κ → ι}
variable {X : ι → Type} {x : Space b X}
variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {M : ι → ℕ} {m n : ℕ}
  {A B : ∀ i, Matrix (X i) (X i) ℂ}
variable {T U : ∀ i, (X i → ℂ) → X i → ℂ}

open Function
variable {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {s : Space b I}
variable {W : ∀ i, (X i → ℂ) → X i → ℂ}

def side {X : Type} (d : Fin 2) (T : (X → ℂ) → X → ℂ) (z : X × Fin 2 → ℂ)
    (u : X × Fin 2) : ℂ := if u.2 = d then T (fun a => z (a,d)) u.1 else z u

theorem Slices.side (h : Slices s x M n T) (p : ∀ i, 1 ≤ M i) (d : Fin 2) :
    Slices s (x.prod (bits b)) M n (fun i => Cyclic.side d (T i)) := by
  let e (i : ι) (u : X i) := (u,d)
  have t : Func x (x.prod (bits b)) e :=
    (Func.id x).pair (z:=bits b) (H:=fun _ _ => d) (by constructor; intros; exact .wc d.val)
  refine h.embed t (fun _ _ _ g => congrArg Prod.fst g) p ?_ ?_
  · intro i z u
    simp [Cyclic.side,e,Function.comp_def]
  rintro i z ⟨u,a⟩ ne
  exact ite_eq_right (show a ≠ d from fun q => ne ⟨u,Prod.ext rfl q.symm⟩)

theorem Slices.additive (h : Slices s x M n T) (i : ι) (w : I i) (z z' : X i → ℂ) :
    T i (z+z') = T i z + T i z' := by
  obtain ⟨A,_,t⟩ := h.acts
  let f (z : X i → ℂ) (p : I i × X i) := z p.2
  have g := Matrix.mulVec_add (A i) (f z) (f z')
  rw [t,t,t] at g
  exact funext fun a => congrFun g (w,a)

def Undo (s : Space b I) (x : Space b X) (M : ι → ℕ) (n : ℕ)
    (T : ∀ i, (X i → ℂ) → X i → ℂ) : Prop :=
  ∃ U, Slices s x M n T ∧ Slices s x M n U ∧
    (∀ i z, U i (T i z) = z) ∧ (∀ i z, T i (U i z) = z)

namespace Undo

theorem refl (s : Space b I) (x : Space b X) (M : ι → ℕ) : Undo s x M 0 (fun _ => id) :=
  ⟨_,Slices.refl s x M,Slices.refl s x M,fun _ _ => rfl,fun _ _ => rfl⟩

theorem comp (h : Undo s x M n T) (g : Undo s x M m U) :
    Undo s x M (m+n) (fun i z => T i (U i z)) := by
  obtain ⟨A,t,u,v,w⟩ := h
  obtain ⟨B,t',u',v',w'⟩ := g
  refine ⟨_,t.comp t',(u'.comp u).pad (Nat.add_comm _ _).le,?_,?_⟩
  · intro i z; rw [v,v']
  · intro i z; dsimp only; rw [w',w]

theorem diag {z : ∀ i, X i → ℂ} (a : Coeffs x z) (nz : ∀ i u, z i u ≠ 0) :
    Undo s x M 1 (fun i v u => z i u * v u) := by
  have t : Coeffs x fun i u => (z i u)⁻¹ := ⟨fun e u v => (a.get e u v).inv fun _ => nz _ _⟩
  refine ⟨_,Slices.ofActs (Acts.diag a) s,Slices.ofActs (Acts.diag t) s,?_,?_⟩
  · intro i v; exact funext fun u => inv_mul_cancel_left₀ (nz i u) _
  · intro i v; exact funext fun u => mul_inv_cancel_left₀ (nz i u) _
end Undo

namespace AddOn

theorem pre (h : AddOn s x M n T) (g : Undo s x M m U) (p : ∀ i, 1 ≤ M i) :
    AddOn s x M (m+n+m) (fun i z => T i (U i z)) := by
  obtain ⟨W,t,u,v,_⟩ := g
  refine ((u.side p 1).comp (h.slices.comp (t.side p 1))).congr ?_
  rintro i z ⟨a,j⟩
  fin_cases j <;> simp [side,boost,pick,v]

theorem post (h : AddOn s x M n T) (g : Undo s x M m U) (p : ∀ i, 1 ≤ M i)
    (inh : ∀ i, Nonempty (I i)) :
    AddOn s x M (m+n+m) (fun i z => U i (T i z)) := by
  obtain ⟨W,t,u,_,v⟩ := g
  refine ((t.side p 0).comp (h.slices.comp (u.side p 0))).congr ?_
  rintro i z ⟨a,j⟩
  fin_cases j <;> simp [side,boost,pick]
  have r := t.additive i (Classical.choice (inh i)) (W i (fun a => z (a,0)))
    (T i (fun a => z (a,1)))
  rw [v] at r
  exact congrFun r a
end AddOn
end
end Sharp.Cyclic

/-! # Inverting a cyclic transform by rescaling and reversing its rows -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset

def line {r : ℕ} (v : Fin r → ℂ) : Line := fun i => if h : i < r then v ⟨i,h⟩ else 0

@[simp] theorem line_at {r : ℕ} (v : Fin r → ℂ) (a : Fin r) : line v a = v a := by
  simp [line]

def fft (r : ℕ) (z : ℂ) (v : Fin r → ℂ) (u : Fin r) := ∑ a, z^(u.val*a.val)*v a

theorem fft_read (r : ℕ) (z : ℂ) (v : Line) (u : Fin r) :
    fft r z (fun a => v a) u = freq r z v u := by
  rw [freq,RAM.range_sum,← Fin.sum_univ_eq_sum_range]
  rfl

theorem fft_inv {r : ℕ} {z : ℂ} (t : PrimRoot z r) (v : Fin r → ℂ) (u : Fin r) :
    (r:ℂ)⁻¹ * fft r z⁻¹ (fft r z v) u = v u := by
  have h := freq_inv t (line v) u u.isLt
  simp only [← fft_read _ _ _ u] at h
  simp only [← fft_read,line_at] at h
  exact h

theorem fft_scale (r : ℕ) (z c : ℂ) (v : Fin r → ℂ) (u : Fin r) :
    fft r z (fun j => c * v j) u = c * fft r z v u := by
  unfold fft
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

def back (r : ℕ) (u : Fin r) : Fin r :=
  ⟨(r-u.val)%r,Nat.mod_lt _ (Nat.zero_lt_of_lt u.isLt)⟩

theorem fft_back {r : ℕ} {z : ℂ} (t : PrimRoot z r) (v : Fin r → ℂ) (u : Fin r) :
    fft r z v (back r u) = fft r z⁻¹ v u := by
  have p := t.ne_zero (Nat.ne_zero_of_lt u.isLt)
  have q : z ^ (back r u).val = z⁻¹ ^ u.val := by
    rw [inv_pow]
    apply eq_inv_of_mul_eq_one_left
    change z ^ ((r-u.val)%r) * _ = _
    rw [power_mod t.pow_eq_one,← pow_add,Nat.sub_add_cancel u.isLt.le,t.pow_eq_one]
  unfold fft
  refine sum_congr rfl fun j _ => ?_
  rw [pow_mul,q,pow_mul]

def adj (r : ℕ) := fft r (knot r)⁻¹
def rev (r : ℕ) (z : Fin r → ℂ) := fun u => (r:ℂ)⁻¹ * adj r z u

theorem adj_eq (r : ℕ) (z : Fin r → ℂ) (a : Fin r) :
    adj r z a = dft r z (back r a) :=
  (fft_back (root_primitive r (Nat.zero_lt_of_lt a.isLt)) z a).symm

theorem rev_left (r : ℕ) (z : Fin r → ℂ) : rev r (dft r z) = z :=
  funext fun a => fft_inv (root_primitive r (Nat.zero_lt_of_lt a.isLt)) z a

theorem rev_right (r : ℕ) (z : Fin r → ℂ) : dft r (rev r z) = z := by
  funext a
  have h := fft_inv (root_primitive r (Nat.zero_lt_of_lt a.isLt)).inv z a
  rw [inv_inv] at h
  exact (fft_scale r (knot r) (r:ℂ)⁻¹ _ a).trans h
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
variable {X : ι → Type} {x : Space b X}
variable {M : ι → ℕ} {n : ℕ}

open Function
variable {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {s : Space b I}
variable {r : ι → ℕ} {hr : b.PolyWord r}

theorem back_func (hr : b.PolyWord r) :
    Func (Space.fin hr) (Space.fin hr) (fun i => back (r i)) :=
  ⟨fun e _ v => ((draw e hr).sub v).residue (draw e hr)⟩

theorem Slices.adj (h : Slices s (Space.fin hr) M n (fun i => dft (r i))) :
    Slices s (Space.fin hr) M (n+1) (fun i => Cyclic.adj (r i)) :=
  ((Slices.ofActs (Acts.read (back_func hr)) s).comp h).congr fun _ _ _ => (adj_eq ..).symm

theorem Slices.rev (h : Slices s (Space.fin hr) M n (fun i => dft (r i)))
    (p : ∀ i, 0 < r i) :
    Slices s (Space.fin hr) M (n+1) (fun i => Cyclic.rev (r i)) := by
  have t : b.Computes sc (fun i => (r i : ℂ)⁻¹) :=
    (natScalar hr).inv fun i => Nat.cast_ne_zero.2 (p i).ne'
  refine ((Slices.ofActs (Acts.route (back_func hr) (Coeffs.const t)) s).comp h).congr ?_
  intro i z u
  rw [Cyclic.rev,adj_eq]

theorem Slices.reversible (h : Slices s (Space.fin hr) M n (fun i => dft (r i)))
    (p : ∀ i, 0 < r i) : Undo s (Space.fin hr) M (n+1) (fun i => dft (r i)) :=
  ⟨_,h.pad (Nat.le_succ _),h.rev p,fun _ => rev_left _,fun _ => rev_right _⟩

theorem Slices.reversible_adj (h : Slices s (Space.fin hr) M n (fun i => dft (r i)))
    (p : ∀ i, 0 < r i) : Undo s (Space.fin hr) M (n+1) (fun i => Cyclic.adj (r i)) := by
  have t : b.Computes sc (fun i => (r i : ℂ)⁻¹) :=
    (natScalar hr).inv fun i => Nat.cast_ne_zero.2 (p i).ne'
  refine ⟨_,h.adj,(Slices.ofActs (Acts.diag (x:=Space.fin hr) (Coeffs.const t)) s).comp h,?_,?_⟩
  · intro i z
    funext a
    exact (fft_scale (r i) (knot (r i)) (r i : ℂ)⁻¹ _ a).symm.trans (congrFun (rev_right _ z) a)
  intro i z
  funext a
  exact (fft_scale (r i) (knot (r i))⁻¹ (r i : ℂ)⁻¹ _ a).trans (congrFun (rev_left _ z) a)
end
end Sharp.Cyclic
