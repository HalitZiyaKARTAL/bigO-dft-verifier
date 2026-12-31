import Submission.Sharp.CProfileShape
import Submission.Sharp.UniformPanelTop
import Submission.Sharp.CyclicScalar

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 2600

/-! # Effective representation of products indexed by order multiplicities -/
namespace Sharp.Uniform.Zed.Profile
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Sharp.Abel
open Finset

noncomputable section
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
  {M : ι → ℕ} {v u : ∀ i, Product.Profile (M i)}

/-- Direct access to each multiplicity without padding absent cyclic orders. -/
structure Info (b : Bench mode ι) (v : ∀ i, Product.Profile (M i)) : Prop where
  bound : b.PolyWord M
  get : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
    ∀ a : ∀ j, Fin (M (f j)), c.PolyWord (fun j => (a j).val) →
      c.PolyWord (fun j => v (f j) (a j))
  cap : Small b.size fun i => Fintype.card (Product.Space (v i))

namespace Info
variable (g : Info b v)

include g in
theorem via (e : c.PolyReads b f) : Info c (M:=M ∘ f) (fun j => v (f j)) :=
  ⟨draw e g.bound,fun t => g.get (t.next e),(g.cap.reindex f).trans e.size⟩

abbrev orders := Space.fin g.bound

def family : Bundle g.orders (fun i a => Fin (v i a)) :=
  ⟨v,fun _ _ => Equiv.refl _,fun e => g.get e⟩

abbrev axes := g.family.sig

abbrev shape (i : ι) : Cyclic.Shape where
  l := g.axes.n i
  r k := if h : k < g.axes.n i then Product.rad (((g.axes.id i).symm ⟨k,h⟩).1) else 2
  good k hk := by simp only [dite_eq_left hk,Product.rad];omega

theorem orderAt (i : ι) (x : Σ a : Fin (M i), Fin (v i a)) :
    (g.shape i).r (g.axes.id i x) = Product.rad x.1 := by
  simp

def encode (i : ι) : Product.Space (v i) ≃ (g.shape i).Coord :=
  (Equiv.piCurry (fun a : Fin (M i) => fun _ : Fin (v i a) =>
    ZMod (Product.rad a))).symm.trans
      (Equiv.piCongr (g.axes.id i) fun x => Product.convertDigit (g.orderAt i x).symm)

theorem encoded (i : ι) (x : Product.Space (v i)) (a : Σ j : Fin (M i), Fin (v i j)) :
    (g.encode i x (g.axes.id i a)).val = (x a.1 a.2).val := by
  unfold encode
  rw [Equiv.trans_apply,Equiv.piCongr_apply_apply]
  rfl

theorem card (i : ι) : Fintype.card (Product.Space (v i)) = (g.shape i).N :=
  (Fintype.card_congr (g.encode i)).trans (g.shape i).card

theorem unpack (e : c.PolyReads b f) {k : ∀ j, Fin (g.axes.n (f j))}
    (w : c.PolyWord fun j => (k j).val) :
    let a := fun j => (g.axes.id (f j)).symm (k j)
    (c.PolyWord fun j => (a j).1.val) ∧ (c.PolyWord fun j => (a j).2.val) := by
  let a := fun j => (g.axes.id (f j)).symm (k j)
  have h : c.PolyWord fun j => (g.family.via e).sig.rank j (a j) :=
    w.congr fun j => by
      change _ = (g.axes.id (f j) ((g.axes.id (f j)).symm (k j))).val
      rw [Equiv.apply_symm_apply]
  exact ⟨Bundle.fst (d:=g.family.via e) (p:=a) h,Bundle.snd (d:=g.family.via e) (p:=a) h⟩

theorem info : Cyclic.Shape.Info b g.shape := by
  refine ⟨g.axes.size,?_,g.cap.mono fun i => (g.card i).ge⟩
  intro κ c f e a w
  exact (((g.unpack e (k:=a) w).1).add (.wc 2)).congr fun i => by
    simp only [shape,dite_eq_left (a i).isLt]
    rfl

def space : Space b (fun i => Product.Space (v i)) := g.info.space.rename g.encode

theorem read {x : ∀ i, Product.Space (v i)} {a : ∀ i, Fin (M i)}
    {k : ∀ i, Fin (v i (a i))} (w : b.PolyWord fun i => g.space.rank i (x i))
    (p : b.PolyWord fun i => (a i).val) (t : b.PolyWord fun i => (k i).val) :
    b.PolyWord fun i => (x i (a i) (k i)).val := by
  have s := Bundle.pair (d:=g.family) (u:=a) (v:=k) p t
  exact (g.info.read (v:=fun i => g.encode i (x i))
    (a:=fun i => g.axes.id i ⟨a i,k i⟩) w s).congr fun i => g.encoded i _ _

theorem build (x : ∀ i, Product.Space (v i))
    (w : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
      ∀ a : ∀ j, Fin (M (f j)), c.PolyWord (fun j => (a j).val) →
        ∀ k : ∀ j, Fin (v (f j) (a j)), c.PolyWord (fun j => (k j).val) →
          c.PolyWord fun j => (x (f j) (a j) (k j)).val) :
    b.PolyWord fun i => g.space.rank i (x i) := by
  refine g.info.build (v:=fun i => g.encode i (x i)) ?_
  intro κ c f e k p
  let a := fun j => (g.axes.id (f j)).symm (k j)
  obtain ⟨v,t⟩ := g.unpack e (k:=k) p
  refine (w e (fun j => (a j).1) v (fun j => (a j).2) t).congr ?_
  intro j
  have h := g.encoded (f j) (x (f j)) (a j)
  unfold a at h
  rw [Equiv.apply_symm_apply] at h
  exact h.symm
include g in
theorem bits : b.PolyWord fun i => Product.bits (v i) := by
  have p : g.orders.scan.PolyWord (fun j => Product.rad j.2) := g.orders.token.add (.wc 2)
  exact g.orders.sum (v:=fun i a => v i a * Product.weights a)
    ((g.get g.orders.base _ g.orders.token).mul (p.logarithm p.small))
end Info
end
end Sharp.Uniform.Zed.Profile

/-! # Group operations, multiplicity arithmetic and the character table -/
namespace Sharp.Uniform.Zed.Profile
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Sharp.Abel
open Finset

noncomputable section
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
  {M : ι → ℕ} {v u : ∀ i, Product.Profile (M i)}

theorem neg_val {d : ℕ} [NeZero d] (a : ZMod d) : (-a).val = (d-a.val)%d := by
  by_cases z : a = 0
  · simp [z]
  have : NeZero a := ⟨z⟩
  have l : 0 < a.val := Nat.pos_of_ne_zero (fun h => z (ZMod.val_injective d (h.trans ZMod.val_zero.symm)))
  rw [ZMod.val_neg_of_ne_zero,Nat.mod_eq_of_lt (by have := NeZero.pos d;omega : d-a.val<d)]

namespace Info
variable (g : Info b v)

theorem ops : GroupOps g.space := by
  refine ⟨g.build (fun _ => 0) ?_,⟨?_⟩,⟨?_⟩⟩
  · intro κ c f e a p k t
    exact (WordIn.wc 0).congr (fun _ => ZMod.val_zero.symm)
  · intro κ c f e x w
    refine (g.via e).build (fun i => -(x i)) ?_
    intro μ d r h a p k t
    have y := (g.via (h.next e)).read (x:=fun i => x (r i)) (a:=a) (k:=k) (draw h w) p t
    have b := p.add (.wc 2)
    exact ((b.sub y).residue b).congr fun _ => (neg_val _).symm
  · intro κ c f e x w
    have y := (Func.fst g.space g.space).get e x w
    have z := (Func.snd g.space g.space).get e x w
    refine (g.via e).build (fun i => (x i).1 + (x i).2) ?_
    intro μ d r h a p k t
    have y' := (g.via (h.next e)).read (x:=fun i => (x (r i)).1) (a:=a) (k:=k) (draw h y) p t
    have z' := (g.via (h.next e)).read (x:=fun i => (x (r i)).2) (a:=a) (k:=k) (draw h z) p t
    exact ((y'.add z').residue (p.add (.wc 2))).congr fun _ => (ZMod.val_add ..).symm

theorem chi (m : b.PolyWord (fun i => Product.order (M i)))
    (z : b.Computes sc (fun i => knot (Product.order (M i))))
    {x y : ∀ i, Product.Space (v i)}
    (p : b.PolyWord fun i => g.space.rank i (x i))
    (t : b.PolyWord fun i => g.space.rank i (y i)) :
    b.Computes sc fun i => (Product.tone (v i)).χ (x i) (y i) := by
  refine Cyclic.prodFin g.bound (fun i a =>
    ∏ k, Product.entry (Product.rad a) (x i a k) (y i a k)) ?_
  have q : g.orders.scan.PolyWord (fun j => Product.rad j.2) := g.orders.token.add (.wc 2)
  have a := Cyclic.phaseScalar (pull g.orders.base z) (draw g.orders.base m)
    (fun i => Nat.factorial_pos _) q (fun j => Nat.dvd_factorial (NeZero.pos _)
      (Product.rad_le _))
  have l := g.get g.orders.base _ g.orders.token
  let w := Space.fin l
  refine Cyclic.prodFin l (fun j k =>
    Product.entry (Product.rad j.2) (x j.1 j.2 k) (y j.1 j.2 k)) ?_
  let f := w.base.next g.orders.base
  have h := g.via f
  have v := draw w.base g.orders.token
  exact Cyclic.powScalar (pull w.base a)
    ((h.read (x:=fun j => x j.1.1) (a:=fun j => j.1.2) (k:=Sigma.snd) (draw f p) v w.token).mul
      (h.read (x:=fun j => y j.1.1) (a:=fun j => j.1.2) (k:=Sigma.snd) (draw f t) v w.token))
variable {n : ι → ℕ}

include g

theorem below (a : ∀ i, u i ≤ v i) :
    Small b.size fun i => Fintype.card (Product.Space (u i)) := by
  apply g.cap.mono
  intro i
  rw [Product.size,Product.size]
  exact prod_le_prod fun k _ => Nat.pow_le_pow_right (NeZero.pos _) (a i k)

theorem mul (p : b.PolyWord n) (cap : Small b.size fun i => g.space.n i ^ n i) :
    Info b (fun i => n i • v i) := by
  refine ⟨g.bound,fun e a w => (draw e p).mul (g.get e a w),cap.mono ?_⟩
  intro i
  rw [←g.space.card,Product.size,Product.size,←prod_pow]
  exact le_of_eq (prod_congr rfl fun k _ => by simp [mul_comm (n i),pow_mul])

theorem div (p : b.PolyWord n) : Info b (M:=M) (fun i a => v i a / n i) :=
  ⟨g.bound,fun e a w => (g.get e a w).div (draw e p),g.below fun _ _ => Nat.div_le_self ..⟩
end Info
end
end Sharp.Uniform.Zed.Profile

/-! # Concatenation of ordered frequency digits and compatible transforms -/
namespace Sharp.Uniform.Zed.Profile
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Sharp.Abel
open Finset
open scoped Kronecker
noncomputable section
variable {ι κ : Type} {f : κ → ι} {M : ι → ℕ} {u : ∀ i, Product.Profile (M i)}

open Product (rad)
section
variable {m : ℕ} {w a d e z r : Product.Profile m}

def cut (h : w = a+d) : Product.Space w ≃ Product.Space a × Product.Space d :=
  let x (i : Fin m) : (Fin ((a+d) i) → ZMod (rad i)) ≃
      (Fin (a i) → ZMod (rad i)) × (Fin (d i) → ZMod (rad i)) :=
    (finSumFinEquiv.symm.arrowCongr (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  (Equiv.cast (congrArg Product.Space h)).trans
    ((Equiv.piCongrRight x).trans (Equiv.arrowProdEquivProdArrow (Fin m) _ _))

theorem cut_fst (h : w = a+d) (x : Product.Space w) (i : Fin m) (k : Fin (a i)) :
    (cut h x).1 i k = x i ⟨k,by rw [h]; exact k.isLt.trans_le (Nat.le_add_right ..)⟩ := by
  subst w
  rfl

theorem cut_snd (h : w = a+d) (x : Product.Space w) (i : Fin m) (k : Fin (d i)) :
    (cut h x).2 i k = x i ⟨a i+k,by rw [h]; exact Nat.add_lt_add_left k.isLt _⟩ := by
  subst w
  rfl

def frame (h : w = a+d) (A : Sq (Product.Space a)) (D : Sq (Product.Space d)) :
    Sq (Product.Space w) :=
  (A ⊗ₖ D).submatrix (cut h) (cut h)

theorem frame_mul (h : w = a+d) (A B : Sq (Product.Space a)) (D E : Sq (Product.Space d)) :
    frame h A D * frame h B E = frame h (A*B) (D*E) := by
  unfold frame
  rw [Matrix.submatrix_mul_equiv,Matrix.mul_kronecker_mul]

theorem frame_one (h : w = a+d) : frame h 1 1 = 1 := by
  ext x y
  change (1 : Sq (Product.Space a)) (cut h x).1 (cut h y).1 *
    (1 : Sq (Product.Space d)) (cut h x).2 (cut h y).2 = _
  simp only [Matrix.one_apply]
  by_cases z : x = y
  · simp [z]
  by_cases l : (cut h x).1 = (cut h y).1
  · have u : (cut h x).2 ≠ (cut h y).2 := fun u => z ((cut h).injective (Prod.ext l u))
    simp [z,u]
  simp [z,l]

abbrev F (w : Product.Profile m) := (Product.tone w).matrix

theorem frame_fourier (h : w = a+d) : frame h (F a) (F d) = F w := by
  subst w
  ext x y
  change (Product.tone a).χ (cut rfl x).1 (cut rfl y).1 *
    (Product.tone d).χ (cut rfl x).2 (cut rfl y).2 = (Product.tone (a+d)).χ x y
  rw [Product.chi_formula,Product.chi_formula,Product.chi_formula,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  let l : Fin (a i) ⊕ Fin (d i) ≃ Fin ((a+d) i) := finSumFinEquiv
  rw [← Equiv.prod_comp l (fun k => Product.entry (rad i) (x i k) (y i k)),Fintype.prod_sum_type]
  rfl

theorem frame_assoc (h : w = a+r) (g : r = d+e) (s : w = z+e) (p : z = a+d)
    (A : Sq (Product.Space a)) (D : Sq (Product.Space d)) (E : Sq (Product.Space e)) :
    frame h A (frame g D E) = frame s (frame p A D) E := by
  have f (x : Product.Space w) : (cut h x).1 = (cut p (cut s x).1).1 := by
    funext i k
    simp only [cut_fst]
  have q (x : Product.Space w) : (cut g (cut h x).2).1 = (cut p (cut s x).1).2 := by
    funext i k
    simp only [cut_fst,cut_snd]
  have u (x : Product.Space w) : (cut g (cut h x).2).2 = (cut s x).2 := by
    funext i k
    simp only [cut_snd]
    apply congrArg (x i)
    apply Fin.ext
    simp only [p,Pi.add_apply,add_assoc]
  ext x y
  simp only [frame,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,mul_assoc]
  rw [f x,f y,q x,q y,u x,u y]

theorem vacant : F (0 : Product.Profile m) = 1 := by
  ext x y
  have t : x = y := by funext i k; exact Fin.elim0 k
  change (Product.tone (0 : Product.Profile m)).χ x y = _
  simp [Product.chi_formula,Matrix.one_apply,t]
end
end
end Sharp.Uniform.Zed.Profile
