import Submission.Sharp.CyclicStripe
import Submission.Sharp.UniformScalars

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

/-! # Fixed sixteen-way decomposition of a cyclic shear -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset

def front (r m d : ℕ) (u : Fin r) :=
  knot (16*m) ^ (d*u.val) * chirp (knot (2*r)) u

def rear (r m d : ℕ) (u : Fin r) :=
  chirp (knot (2*r)) u * (knot (16*m))⁻¹ ^ (d*u.val)

def spectrum (r m d : ℕ) (a : Fin m) :=
  ((16*m : ℕ) : ℂ)⁻¹ * freq (16*m) (knot (16*m)) (chirpFilter r (16*m) (knot (2*r))) (a.val*16+d)

def sectionMap (r m d : ℕ) (z : Fin r → ℂ) (u : Fin r) :=
  rear r m d u * stripe (spectrum r m d) (fun b => front r m d b * z b) u
variable {r m : ℕ}

theorem knot16 (pm : 0 < m) : knot (16*m) ^ 16 = knot m := by
  have t := root_factor (show 0 < 16*m by omega) (show m ∣ 16*m from dvd_mul_left ..)
  rwa [Nat.mul_div_cancel _ pm] at t

theorem harm {z y : ℂ} (e : z^16=y) (a d b : ℕ) :
    z ^ ((a*16+d)*b) = y ^ (a*b) * z ^ (d*b) := by
  rw [Nat.add_mul,pow_add,Nat.mul_comm a 16,Nat.mul_assoc,pow_mul,e]

theorem seed_freq (h : r ≤ 8*m) (d : ℕ) (v : Fin r → ℂ) (a : Fin m) :
    freq (16*m) (knot (16*m)) (chirpSeed r (knot (2*r)) (line v)) (a.val*16+d) =
      ∑ b : Fin r, knot m ^ (a.val*b.val) * (front r m d b * v b) := by
  rw [freq,RAM.range_sum]
  rw [← sum_subset (range_mono (show r ≤ 16*m by omega)) (f:=fun j =>
      knot (16*m) ^ ((a.val*16+d)*j) * chirpSeed r (knot (2*r)) (line v) j) (by
    intro b _ t
    simp [chirpSeed,mt mem_range.mpr t])]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl ?_
  intro b _
  rw [chirpSeed,ite_eq_left b.isLt,line_at,harm (knot16 (Nat.zero_lt_of_lt a.isLt))]
  unfold front
  ring

theorem sections_sum (h : r ≤ 8*m) (v : Fin r → ℂ) (u : Fin r) :
    ∑ d ∈ range 16, sectionMap r m d v u = dft r v u := by
  let n := 16*m
  let z := knot (2*r)
  let w := knot n
  have hh : 2*r ≤ n := by unfold n; omega
  have p : 0 < r := Nat.zero_lt_of_lt u.isLt
  have k : chirp z u * ((n:ℂ)⁻¹ * fetchC n w (chirpFilter r n z)
        (chirpSeed r z (line v)) u) = freq r (knot r) (line v) u :=
    bluestein_freq r n p hh false (line v) u u.isLt
  have o : freq r (knot r) (line v) u = dft r v u := by
    rw [← fft_read]
    simp only [line_at]
    rfl
  rw [← o,← k,fetchC,freq,RAM.range_sum]
  rw [show n = m*16 from Nat.mul_comm ..,sum_blocks,sum_comm (s:=range m)]
  simp only [Finset.mul_sum]
  refine sum_congr rfl ?_
  intro d _
  rw [sectionMap,stripe,Finset.mul_sum,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl ?_
  intro a _
  unfold w z n
  rw [pointC]
  rw [show m*16=16*m from Nat.mul_comm ..,seed_freq h d v a]
  have e : (knot (16*m))⁻¹ ^ 16 = (knot m)⁻¹ := by
    rw [inv_pow,knot16 (Nat.zero_lt_of_lt a.isLt)]
  rw [Nat.mul_comm u.val (a.val*16+d),harm e,Nat.mul_comm a.val u.val]
  unfold rear spectrum
  ring

theorem spectrum_small (p : 0 < r) (d : ℕ) (a : Fin m) : ‖spectrum r m d a‖ ≤ 1 := by
  have h : 0 < 16*m := by have := a.isLt; omega
  have g : 0 < 2*r := by omega
  rw [spectrum,norm_mul,norm_inv,Complex.norm_natCast,freq,RAM.range_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) ?_
  simp only [chirpFilter,chirp,norm_mul,norm_inv,norm_pow,knot_norm h,knot_norm g,one_pow,
    inv_one,mul_one,sum_const,card_range,nsmul_eq_mul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr h.ne')]
end
end Sharp.Cyclic

/-! # Uniform generation of the shorter transform replacements -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
variable {M m r : ι → ℕ} {hr : b.PolyWord r} {hm : b.PolyWord m}
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] {s : Space b I}
  {n : ℕ}

section
variable (p : ∀ i, 0 < r i) (pm : ∀ i, 0 < m i)
  (a : b.Computes sc fun i => knot (2*r i))
  (g : b.Computes sc fun i => knot (16*m i))

include a g in
theorem front_code (d : ℕ) : Coeffs (Space.fin hr) (fun i => front (r i) (m i) d) := by
  constructor
  intro κ c f e u v
  exact (powScalar (pull e g) ((WordIn.wc d).mul v)).mul (powScalar (pull e a) (v.mul v))
include a g pm in
theorem rear_code (d : ℕ) : Coeffs (Space.fin hr) (fun i => rear (r i) (m i) d) := by
  constructor
  intro κ c f e u v
  have t := g.inv (fun i => knot_nz (Nat.mul_pos (by decide : 0 < 16) (pm i)))
  exact (powScalar (pull e a) (v.mul v)).mul (powScalar (pull e t) ((WordIn.wc d).mul v))
include p a g pm in
theorem spectrum_code (hr : b.PolyWord r) (d : ℕ) :
    Coeffs (Space.fin hm) (fun i => spectrum (r i) (m i) d) := by
  constructor
  intro κ c f e u v
  let N i := 16*m (f i)
  have hn : c.PolyWord N := (WordIn.wc 16).mul (draw e hm)
  have hi : c.Computes sc (fun i => (N i : ℂ)⁻¹) :=
    (natScalar hn).inv fun i => Nat.cast_ne_zero.2 (Nat.mul_pos (by decide) (pm (f i))).ne'
  let step (i : κ) (j : ℕ) := knot (N i) ^ (((u i).val*16+d)*j) *
    chirpFilter (r (f i)) (N i) (knot (2*r (f i))) j
  have q : (c.scan N).Computes sc (fun j => step j.i j.j) := by
    let t := PolyReads.scan c N
    have k := scanIndex hn
    have w := powScalar (pull (t.next e) g) ((draw t ((v.mul (.wc 16)).add (.wc d))).mul k)
    have z := iteN (Decides.lt k (draw (t.next e) hr)) k ((draw t hn).sub k)
    have r := powScalar (pull (t.next e) a) (z.mul z)
    exact w.mul (r.inv fun j =>
      pow_ne_zero _ (knot_nz (Nat.mul_pos (by decide) (p (f j.i)))))
  refine (hi.mul (sumScalars hn step q)).congr ?_
  intro i
  unfold spectrum freq
  rw [RAM.range_sum]
include p a g pm in
theorem Slices.sectionMap (h : Slices s (Space.fin hm) M n (fun i => dft (m i)))
    (k : ∀ i, 2 ≤ M i) (inh : ∀ i, Nonempty (I i))
    (mr : ∀ i, m i ≤ r i) (high : ∀ i, r i ≤ 8*m i) (d : ℕ) :
    AddOn s (Space.fin hr) M (4*n+218) (fun i => Cyclic.sectionMap (r i) (m i) d) := by
  have l (i : ι) : 1 ≤ M i := le_trans (by decide) (k i)
  have r₁ (i : ι) := knot_nz (Nat.mul_pos (by decide : 0 < 16) (pm i))
  have r₂ (i : ι) := knot_nz (Nat.mul_pos (by decide : 0 < 2) (p i))
  have z := AddOn.stripe (hr:=hr) h k inh pm mr high (spectrum_code p pm a g hr d)
    (fun i => spectrum_small (p i) d)
  have u := Undo.diag (s:=s) (M:=M) (front_code (hr:=hr) a g d)
    (fun i _ => mul_ne_zero (pow_ne_zero _ (r₁ i)) (pow_ne_zero _ (r₂ i)))
  have v := Undo.diag (s:=s) (M:=M) (rear_code (hr:=hr) pm a g d)
    (fun i _ => mul_ne_zero (pow_ne_zero _ (r₂ i)) (pow_ne_zero _ (inv_ne_zero (r₁ i))))
  rw [show 4*n+218=1+(1+(4*n+214)+1)+1 by omega]
  exact (z.pre u l).post v l inh
include p a g pm in
theorem Slices.lift_shear (h : Slices s (Space.fin hm) M n (fun i => dft (m i)))
    (k : ∀ i, 2 ≤ M i) (inh : ∀ i, Nonempty (I i))
    (mr : ∀ i, m i ≤ r i) (high : ∀ i, r i ≤ 8*m i) :
    AddOn s (Space.fin hr) M (16*(4*n+218)) (fun i => dft (r i)) := by
  have each := Slices.sectionMap (hr:=hr) p pm a g h k inh mr high
  have all (j : ℕ) : AddOn s (Space.fin hr) M (j*(4*n+218))
      (fun i z u => ∑ d ∈ range j, Cyclic.sectionMap (r i) (m i) d z u) := by
    induction j with
    | zero =>
      rw [zero_mul]
      exact (AddOn.zero ..).congr fun _ _ _ => by simp
    | succ j ih =>
      rw [Nat.succ_mul]
      exact (ih.add (each j)).congr fun _ _ _ => (sum_range_succ ..).symm
  exact (all 16).congr fun i z u => sections_sum (high i) z u
end
end
end Sharp.Cyclic

/-! # Tensoring schedules that already carry independent copies -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
section
variable {J : Type} [Fintype J] {X I : J → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (I i)]

def copies {X I : Type} [DecidableEq I] (A : Matrix X X ℂ) : Matrix (I × X) (I × X) ℂ :=
  Matrix.of fun x y => if x.1 = y.1 then A x.2 y.2 else 0

theorem copies_apply {X I : Type} [DecidableEq I] [Fintype I] [Fintype X]
    (A : Matrix X X ℂ) (v : I × X → ℂ) (u : I × X) :
    (copies A).mulVec v u = A.mulVec (fun a => v (u.1,a)) u.2 := by
  simp [Matrix.mulVec,dotProduct,copies,Fintype.sum_prod_type,ite_mul]

def weave (I X : J → Type) : (∀ i, I i) × (∀ i, X i) ≃ (∀ i, I i × X i) where
  toFun u j := (u.1 j,u.2 j)
  invFun t := (fun j => (t j).1,fun j => (t j).2)
  left_inv _ := rfl
  right_inv _ := rfl
variable [DecidableEq J] [∀ i, Fintype (I i)]

theorem copies_product (A : ∀ j, Matrix (X j) (X j) ℂ) (v : (∀ i, I i) × (∀ i, X i) → ℂ)
    (u : (∀ i, I i) × (∀ i, X i)) :
    (family (fun j => copies (I:=I j) (A j))).mulVec (v ∘ (weave I X).symm) (weave I X u) =
      (family A).mulVec (fun a => v (u.1,a)) u.2 := by
  rw [← copies_apply]
  unfold Matrix.mulVec dotProduct
  rw [← Equiv.sum_comp (weave I X)]
  refine sum_congr rfl ?_
  intro a _
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  congr 1
  simp only [copies,family_apply,Matrix.of_apply,Fintype.prod_ite_zero,weave,Equiv.coe_fn_mk]
  by_cases h : u.1 = a.1
  · simp [h]
  · simp [h,← funext_iff]
end

variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
variable {l : ι → ℕ} {X : ∀ i, Fin (l i) → Type}
  {len : b.PolyWord l} {x : Space (Space.fin len).scan (fun i => X i.1 i.2)}
variable {I : ∀ i, Fin (l i) → Type}
  {s : Space (Space.fin len).scan (fun i => I i.1 i.2)}

theorem Table.prod (g : Table I s) (h : Table X x) :
    Table (fun i a => I i a × X i a) (s.prod x) where
  good i a := le_trans (g.good i a) (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide)
    (h.good i a)))
  cap := (g.cap.mul h.cap).mono fun i => by
    simp [Space.prod,prod_mul_distrib]

theorem Table.weave (g : Table I s) (h : Table X x) :
    Func (g.space.prod h.space) (g.prod h).space (fun i => Cyclic.weave (I i) (X i)) where
  get {κ c f} e u v := by
    have l := (Func.fst g.space h.space).get e u v
    have r := (Func.snd g.space h.space).get e u v
    let t := g.prod h
    refine (t.info.via e).build (v:=fun i => t.enc (f i)
      (Cyclic.weave (I (f i)) (X (f i)) (u i))) ?_
    intro μ d z q a w
    have m := (Space.fin len).select (q.next e) a w
    exact Space.pair (x:=s.via m) (y:=x.via m)
      (u:=fun i => (u (z i)).1 (a i)) (v:=fun i => (u (z i)).2 (a i))
      (g.select (q.next e) (u:=fun i => (u (z i)).1) (a:=a) (draw q l) w)
      (h.select (q.next e) (u:=fun i => (u (z i)).2) (a:=a) (draw q r) w)
variable [∀ i a, Fintype (I i a)] [∀ i a, DecidableEq (I i a)]
  [∀ i a, Fintype (X i a)] [∀ i a, DecidableEq (X i a)]
  {M : ι → ℕ} {n : ℕ} {A : ∀ i a, Matrix (X i a) (X i a) ℂ}

theorem Table.slices (g : Table I s) (h : Table X x) (p : ∀ i, 1 ≤ M i)
    (k : Slices s x (fun j => M j.1) n (fun j => (A j.1 j.2).mulVec)) :
    Slices g.space h.space M n (fun i => (family (A i)).mulVec) := by
  let B i a := copies (I:=I i a) (A i a)
  have t : Flow (s.prod x) (fun j => M j.1) n (fun j => B j.1 j.2) :=
    Acts.flow (k.acts.congr fun _ _ _ => (copies_apply ..).symm)
  have u := (g.prod h).flow (A:=B) t
  exact u.acts.rename' (E:=fun i => Cyclic.weave (I i) (X i)) (g.weave h) p
    (fun i v w => (copies_product (A i) v w).symm)
end
end Sharp.Cyclic

/-! # Reindexing and grouping independent inputs -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
variable {X Y : ι → Type} {x : Space b X} {y : Space b Y}
variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {M : ι → ℕ} {n : ℕ}

variable {T : ∀ i, (X i → ℂ) → X i → ℂ}
variable [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {V : ∀ i, (Y i → ℂ) → Y i → ℂ}
open Function
variable {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {s : Space b I}
variable {p : ∀ i, 1 ≤ M i}

namespace Slices

theorem number (h : Slices s x M n T) (p : ∀ i, 1 ≤ M i) {k : ι → ℕ}
    {hk : b.PolyWord k} (eq : ∀ i, s.n i = k i) :
    Slices (Space.fin hk) x M n T := by
  let e i := (s.id i).trans (finCongr (eq i))
  have t : Func s (Space.fin hk) (fun i => e i) := ⟨fun _ _ v => v⟩
  let E i := Equiv.prodCongr (e i) (Equiv.refl (X i))
  have u : Func (s.prod x) ((Space.fin hk).prod x) (fun i => E i) :=
    ((Func.fst s x).comp t).pair (Func.snd s x)
  exact h.acts.rename (E:=E) u p fun _ _ _ => rfl

theorem extra (h : Slices s x M n T) (p : ∀ i, 1 ≤ M i)
    {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] (t : Space b J) :
    Slices (t.prod s) x M n T := by
  let E i := Equiv.prodAssoc (J i) (I i) (X i)
  have u : Func ((t.prod s).prod x) (t.prod (s.prod x)) (fun i => E i) :=
    ((Func.fst (t.prod s) x).comp (Func.fst t s)).pair
      (((Func.fst (t.prod s) x).comp (Func.snd t s)).pair (Func.snd _ _))
  exact (h.acts.copies t).rename' (E:=E) u p fun _ _ _ => rfl

theorem multiple (h : Slices s x M n T) (p : ∀ i, 1 ≤ M i) {k : ι → ℕ} {hk : b.PolyWord k}
    (d : ∀ i, s.n i ∣ k i) : Slices (Space.fin hk) x M n T :=
  (h.extra p (Space.fin (hk.div s.size))).number p fun i => Nat.div_mul_cancel (d i)

theorem reindex {E : ∀ i, X i ≃ Y i} (h : Slices s x M n T)
    (t : Func x y fun i => E i) (p : ∀ i, 1 ≤ M i)
    (act : ∀ i z u, V i z (E i u) = T i (z ∘ E i) u) :
    Slices s y M n V :=
  h.embed t (fun i => (E i).injective) p act
    fun i _ v ne => False.elim (ne ((E i).surjective v))

theorem recode {y : Space b X} (h : Slices s x M n T) (t : Func x y (fun _ => id))
    (p : ∀ i, 1 ≤ M i) : Slices s y M n T :=
  h.reindex (E:=fun _ => Equiv.refl _) t p fun _ _ _ => rfl

theorem paired {r : ι → ℕ} {hr : b.PolyWord r}
    (h : Slices s ((Space.fin hr).prod (bits b)) M n (fun i => duo (r i)))
    (p : ∀ i, 1 ≤ M i) : Slices (s.prod (bits b)) (Space.fin hr) M n (fun i => dft (r i)) := by
  let x := Space.fin hr
  let t := bits b
  let E i := Equiv.prodAssoc (I i) (Fin 2) (Fin (r i)) |>.trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))
  have u : Func ((s.prod t).prod x) (s.prod (x.prod t)) (fun i => E i) :=
    ((Func.fst (s.prod t) x).comp (Func.fst s t)).pair
      ((Func.snd (s.prod t) x).pair ((Func.fst (s.prod t) x).comp (Func.snd s t)))
  exact h.acts.rename' (E:=E) u p fun _ _ _ => rfl
end Slices
end
end Sharp.Cyclic

/-! # Dyadic copy counts for repeated replacement rounds -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset

def J (h r : ℕ) := 2^(r.log2*(h+1))

theorem J_pos (h r : ℕ) : 0 < J h r := Nat.two_pow_pos _
theorem J_cap (h : ℕ) {r : ℕ} (p : 0 < r) : J h r ≤ r^(h+1) := by
  rw [J,pow_mul]
  exact Nat.pow_le_pow_left (Nat.log2_self_le p.ne') _

theorem J_two (h : ℕ) {r : ℕ} (p : 2 ≤ r) : 2 ≤ J h r := by
  have q : 1 ≤ r.log2 := (Nat.le_log2 (by omega : r ≠ 0)).mpr p
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ r.log2 * (h+1) from
    Nat.mul_pos q (Nat.succ_pos _))

namespace Shape
variable (s : Shape)

def work (h : ℕ) := ∏ a : Fin s.l, J h (s.r a)

theorem two (a : Fin s.l) : 2 ≤ s.r a := s.good a a.isLt
theorem pos (a : Fin s.l) : 0 < s.r a := lt_of_lt_of_le (by decide) (s.two a)

theorem work_pos (h : ℕ) : 0 < s.work h := prod_pos fun _ _ => J_pos ..

theorem work_cap (h : ℕ) : s.work h ≤ s.N^(h+1) := by
  rw [work,N,extent_prod,← prod_pow]
  exact prod_le_prod fun a _ => J_cap _ (s.pos a)

theorem work_dvd (h : ℕ) {r : ℕ} (t : s.N ≤ r) : s.work h ∣ J h r := by
  have pr := lt_of_lt_of_le s.good.extent_pos t
  have c : ∑ a : Fin s.l, (s.r a).log2 ≤ r.log2 := by
    apply (Nat.le_log2 pr.ne').mpr
    rw [← prod_pow_eq_pow_sum]
    refine le_trans ?_ t
    rw [N,extent_prod]
    exact prod_le_prod fun a _ => Nat.log2_self_le (s.pos a).ne'
  simp only [work,J,prod_pow_eq_pow_sum,← sum_mul]
  exact Nat.pow_dvd_pow _ (Nat.mul_le_mul_right _ c)

theorem doubled_dvd (h : ℕ) {r : ℕ} (pr : 2 ≤ r) (t : s.N ≤ r) :
    s.work h * 2 ∣ J (h+1) r := by
  rw [show J (h+1) r = J h r * 2^r.log2 by rw [J,J,Nat.mul_succ,pow_add]]
  exact mul_dvd_mul (s.work_dvd _ t) (Nat.pow_dvd_pow 2 (show 1 ≤ r.log2 from
    (Nat.le_log2 (by omega : r ≠ 0)).mpr pr))
end Shape

variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
variable {s : ι → Shape} {M r : ι → ℕ} {n : ℕ}

theorem J_word (h : ℕ) (g : b.PolyWord r) (p : ∀ i, 0 < r i) :
    b.PolyWord fun i => J h (r i) :=
  ((g.logarithm g.small).mul (.wc (h+1))).pow2
    ((g.small.pow _).mono fun i => J_cap h (p i))

namespace Shape.Info
variable (g : Info b s)

abbrev axes := Space.fin g.len

theorem order : g.axes.scan.PolyWord fun j => (s j.1).r j.2 :=
  g.get g.axes.base Sigma.snd g.axes.token

theorem input : Table (fun i a => Fin ((s i).r a)) (Space.fin g.order) :=
  ⟨fun i a => (s i).two a,g.cap.mono fun i => by
    change (∏ a : Fin (s i).l, (s i).r a) ≤ _
    rw [N,extent_prod]⟩

theorem copies (h : ℕ) :
    Table (fun i a => Fin (J h ((s i).r a)))
      (Space.fin (J_word h g.order (fun j => (s j.1).pos j.2))) :=
  ⟨fun i a => J_two h ((s i).two a),
    (g.cap.pow (h+1)).mono (fun i => (s i).work_cap h)⟩

theorem work_eq (h : ℕ) (i : ι) : (g.copies h).space.n i = (s i).work h := by
  change ((g.copies h).shape i).N = _
  rw [N,extent_prod]
  exact prod_congr rfl (fun a _ => (g.copies h).size i a)
include g in
theorem count (h : ℕ) : b.PolyWord fun i => (s i).work h :=
  (g.copies h).space.size.congr (g.work_eq h)

theorem toCoord : Func g.input.space g.space (fun _ => id) := by
  constructor
  intro κ c f e u v
  refine (g.via e).build (v:=u) ?_
  intro μ d z t a w
  exact g.input.select (t.next e) (u:=fun j => u (z j)) (a:=a) (draw t v) w

theorem family (h : ℕ) (p : ∀ i, 1 ≤ M i)
    (k : Slices (Space.fin (J_word h g.order (fun j => (s j.1).pos j.2))) (Space.fin g.order)
      (fun j => M j.1) n (fun j => dft ((s j.1).r j.2))) :
    Slices (Space.fin (g.count h)) g.space M n
      (fun i => (Matrix.of (s i).fourier).mulVec) := by
  have v := (g.copies h).slices (A:=fun i a => F ((s i).r a)) g.input p k
  exact (v.number (hk:=g.count h) p (g.work_eq h)).recode g.toCoord p
end Shape.Info
end
end Sharp.Cyclic
