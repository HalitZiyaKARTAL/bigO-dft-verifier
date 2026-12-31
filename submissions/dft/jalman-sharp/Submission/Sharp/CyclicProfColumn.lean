import Submission.Sharp.CyclicProfSplit
import Submission.Sharp.UniformZCostCopy
import Submission.Sharp.CClosurePeel
import Submission.Sharp.UniformCyclicChart

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 2600

/-! # Reindexing powers of homogeneous profiles -/
namespace Sharp.Uniform.Zed.Profile
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Sharp.Abel
open Finset

noncomputable section
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {M : ι → ℕ} {v : ∀ i, Product.Profile (M i)}

section
variable {m : ℕ} (n : ℕ) (w : Product.Profile m)

def expand : Product.Space (n • w) ≃ (Fin n → Product.Space w) :=
  let c (a : Fin m) : Fin n × Fin (w a) ≃ Fin ((n • w) a) := finProdFinEquiv
  let e (a : Fin m) : (Fin ((n • w) a) → ZMod (Product.rad a)) ≃
      (Fin n → Fin (w a) → ZMod (Product.rad a)) :=
    ((c a).symm.arrowCongr (Equiv.refl _)).trans (Equiv.curry _ _ _)
  (Equiv.piCongrRight e).trans (Equiv.piComm _)

theorem expanded (x y : Product.Space (n • w)) :
    Abel.tensor (fun _ : Fin n => (Product.tone w).matrix) (expand n w x) (expand n w y) =
    (Product.tone (n • w)).matrix x y := by
  change (∏ j, (Product.tone w).χ (expand n w x j) (expand n w y j)) = _
  simp_rw [Product.chi_formula]
  rw [prod_comm]
  change _ = ∏ a, ∏ k, Product.entry (Product.rad a) (x a k) (y a k)
  refine prod_congr rfl fun a _ => ?_
  let z : Fin n × Fin (w a) ≃ Fin ((n • w) a) := finProdFinEquiv
  rw [← Equiv.prod_comp z (fun k => Product.entry (Product.rad a) (x a k) (y a k)),
    Fintype.prod_prod_type]
  rfl
end

variable {T : ι → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
  {t : Space b T} {W : ι → ℕ}

def Solves (g : Info b v) (t : Space b T) (W : ι → ℕ) :=
  Zed.Copies g.space t (fun _ => 0) (fun i => (Product.tone (v i)).matrix) W

namespace Solves

theorem mono {g : Info b v} {V : ι → ℕ} (h : Solves g t W) (a : ∀ i, W i ≤ V i) :
    Solves g t V := Zed.Copies.mono h a
end Solves

namespace Info
variable (g : Info b v) {n : ι → ℕ}

theorem product (p : b.PolyWord n) (cap : Small b.size fun i => g.space.n i ^ n i) :
    Func (g.mul p cap).space ((Space.fin p).arr g.space cap) (fun i => expand (n i) (v i)) := by
  constructor
  intro κ c f e x w
  refine Space.build (x:=(Space.fin p).via e) (y:=g.space.via e)
    (cap:=(cap.reindex _).trans e.size) (v:=fun i => expand (n (f i)) (v (f i)) (x i)) ?_
  intro μ d r l j q
  refine (g.via (l.next e)).build (fun i => expand _ _ (x (r i)) (j i)) ?_
  intro μ' d' r' l' a b k t
  let m := l'.next (l.next e)
  have s := g.get m a b
  have y := t.add (s.mul (draw l' q))
  exact ((g.mul p cap).via m).read (x:=fun i => x (r (r' i))) (a:=a)
    (k:=fun i => finProdFinEquiv (j (r' i),k i)) (draw l' (draw l w)) b y

theorem shape_entry (i : ι) (x y : Product.Space (v i)) :
    (g.shape i).matrix (g.space.id i x) (g.space.id i y) = (Product.tone (v i)).matrix x y := by
  change (g.shape i).fourier ((g.shape i).decode ((g.shape i).decode.symm (g.encode i x)))
    ((g.shape i).decode ((g.shape i).decode.symm (g.encode i y))) = _
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,Cyclic.Shape.fourier]
  rw [← Equiv.prod_comp (g.axes.id i),Fintype.prod_sigma]
  change _ = ∏ a, ∏ k, Product.entry (Product.rad a) (x a k) (y a k)
  refine prod_congr rfl fun a _ => prod_congr rfl fun k _ => ?_
  rw [g.encoded,g.encoded,g.orderAt]
  rfl
end Info

section
variable {b : Bench false ι} {n : ι → ℕ} {t : Space b T} (g : Info b v)

theorem Info.basis (m : b.PolyWord (fun i => Product.order (M i)))
    (z : b.Computes sc (fun i => knot (Product.order (M i)))) :
    Basis g.space (fun i => Product.tone (v i)) :=
  ⟨g.ops,fun e a d p q => (g.via e).chi (draw e m) (pull e z) (x:=a) (y:=d) p q⟩

theorem Info.power (p : b.PolyWord n) (cap : Small b.size fun i => g.space.n i ^ n i) :
    Fourier g.space (fun i => Product.tone (v i)) t n W ↔ Solves (g.mul p cap) t W := by
  let F := fun i => expand (n i) (v i)
  let H := fun i => Equiv.prodCongr (Equiv.refl (T i)) (F i)
  have e : Func (t.prod (g.mul p cap).space) (t.prod ((Space.fin p).arr g.space cap))
      (fun i => H i) := (Func.id t).prod (g.product p cap)
  constructor
  · rintro ⟨_,_,h⟩
    refine (h.run.perm (r:=H) (s:=H) e e).congr ?_
    intro i
    ext a d
    exact congrArg (_ * ·) (expanded _ _ a.2 d.2)
  · intro h
    refine ⟨p,cap,((Zed.Copies.run h).perm (r:=fun i => (H i).symm)
      (s:=fun i => (H i).symm) e.inv e.inv).congr ?_⟩
    intro i
    ext a d
    obtain ⟨a,rfl⟩ := (H i).surjective a
    obtain ⟨d,rfl⟩ := (H i).surjective d
    rw [Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact congrArg (_ * ·) (expanded _ _ a.2 d.2).symm
end
end
end Sharp.Uniform.Zed.Profile

/-! # Applying a transform inside a profile with arbitrary external copies -/
namespace Sharp.Uniform.Zed.Profile
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Sharp.Abel
open Finset

noncomputable section
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
  {M : ι → ℕ} {v u : ∀ i, Product.Profile (M i)}
variable {r : ∀ i, Product.Profile (M i)} {T : ι → Type} [∀ i, Fintype (T i)]
    [∀ i, DecidableEq (T i)] {t : Space b T} {W : ι → ℕ}

namespace Info
variable (g : Info b v) (x : Info b u) (y : Info b r)

include g x in
theorem sub : Info b (fun i => v i - u i) :=
  ⟨g.bound,fun e a p => (g.get e a p).sub (x.get e a p),
    g.below fun _ _ => Nat.sub_le ..⟩

theorem split (h : ∀ i, v i = u i + r i) :
    Func g.space (x.space.prod y.space) (fun i => cut (h i)) := by
  constructor
  intro κ c f e s w
  refine Space.pair (x:=x.space.via e) (y:=y.space.via e)
    (u:=fun i => (cut (h (f i)) (s i)).1) (v:=fun i => (cut (h (f i)) (s i)).2) ?_ ?_
  · refine (x.via e).build _ ?_
    intro μ d p t a z k m
    refine ((g.via (t.next e)).read (x:=fun i => s (p i)) (a:=a)
      (k:=fun i => ⟨k i,by
        rw [h]
        exact (k i).isLt.trans_le (Nat.le_add_right ..)⟩) (draw t w) z m).congr (fun i => by rw [cut_fst])
  · refine (y.via e).build _ ?_
    intro μ d p t a z k m
    have q := (x.get (t.next e) a z).add m
    refine ((g.via (t.next e)).read (x:=fun i => s (p i)) (a:=a)
      (k:=fun i => ⟨u (f (p i)) (a i) + k i,by
        rw [h]
        exact Nat.add_lt_add_left (k i).isLt _⟩) (draw t w) z q).congr
        (fun i => by rw [cut_snd])
include x in
theorem holdLeft (h : ∀ i, v i = u i + r i)
    {D : ∀ i, Sq (Product.Space (r i))}
    (a : Zed.Copies y.space t (fun _ => 0) D W) :
    Zed.Copies g.space t (fun _ => 0) (fun i => frame (h i) 1 (D i)) W := by
  let p := ((Func.id t).prod (g.split x y h)).comp (Func.interchange t x.space y.space)
  let q i := (Equiv.prodCongr (Equiv.refl (T i)) (cut (h i))).trans
    (interchange (T i) (Product.Space (u i)) (Product.Space (r i)))
  refine ((a.run.copy x.space).perm (r:=q) (s:=q) p p).congr ?_
  intro i
  ext l k
  exact mul_left_comm _ _ _
include y in
theorem holdRight (h : ∀ i, v i = u i + r i)
    {D : ∀ i, Sq (Product.Space (u i))}
    (a : Zed.Copies x.space t (fun _ => 0) D W) :
    Zed.Copies g.space t (fun _ => 0) (fun i => frame (h i) (D i) 1) W := by
  let p := ((Func.id t).prod (g.split x y h)).comp (Func.assoc t x.space y.space).inv
  let q i := (Equiv.prodCongr (Equiv.refl (T i)) (cut (h i))).trans
    (Equiv.prodAssoc (T i) (Product.Space (u i)) (Product.Space (r i))).symm
  refine ((a.run.right y.space).perm (r:=q) (s:=q) p p).congr ?_
  intro i
  ext l k
  exact mul_assoc _ _ _
end Info
end
end Sharp.Uniform.Zed.Profile

/-! # A loop over decreasing multiplicity profiles -/
namespace Sharp.Uniform.Zed.Profile
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Sharp.Abel
open Finset
open scoped Kronecker
noncomputable section
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {M : ι → ℕ}
    {v : ∀ i, Product.Profile (M i)}

structure Stream {m : ℕ} (w : Product.Profile m) where
  rem : ℕ → Product.Profile m
  start : rem 0 = w
  dec : ∀ k, rem (k+1) ≤ rem k

namespace Stream
variable {m : ℕ} {w : Product.Profile m} (s : Stream w)

abbrev active (k : ℕ) := s.rem k - s.rem (k+1)
abbrev past (k : ℕ) := w - s.rem k

theorem small (k : ℕ) : s.rem k ≤ w := by
  induction k with
  | zero => exact s.start.le
  | succ k ih => exact (s.dec k).trans ih

theorem split (k : ℕ) : w = s.past k + s.rem k := by
  ext i
  exact (Nat.sub_add_cancel (s.small k i)).symm

theorem pieces (k : ℕ) : s.rem k = s.active k + s.rem (k+1) := by
  ext i
  exact (Nat.sub_add_cancel (s.dec k i)).symm

theorem append (k : ℕ) : s.past (k+1) = s.past k + s.active k := by
  ext i
  change w i - s.rem (k+1) i = w i - s.rem k i + (s.rem k i - s.rem (k+1) i)
  have prev : s.rem k i ≤ w i := s.small k i
  have desc : s.rem (k+1) i ≤ s.rem k i := s.dec k i
  omega

def advance (k : ℕ) : Sq (Product.Space w) :=
  frame (s.split k) 1 (frame (s.pieces k) (F (s.active k)) 1)

def progress (k : ℕ) : Sq (Product.Space w) :=
  frame (s.split k) (F (s.past k)) 1

def finish (k : ℕ) : Sq (Product.Space w) :=
  frame (s.split k) 1 (F (s.rem k))

theorem begin : s.progress 0 = 1 := by
  have e : F (s.past 0) = 1 := by
    rw [past,s.start,show w - w = 0 from funext fun i => Nat.sub_self _]
    exact vacant
  rw [progress,e,frame_one]

theorem step (k : ℕ) : s.advance k * s.progress k = s.progress (k+1) := by
  rw [advance,progress,frame_mul,one_mul,mul_one,
    frame_assoc _ _ (s.split (k+1)) (s.append k),frame_fourier,progress]

theorem end_eq (k : ℕ) : s.finish k * s.progress k = F w := by
  rw [finish,progress,frame_mul,one_mul,mul_one,frame_fourier]
end Stream

variable {T : ι → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] {t : Space b T}
    {V : ι → ℕ}

theorem sequence (g : Info b v) (s : ∀ i, Stream (v i)) {n : ι → ℕ}
    (hn : b.PolyWord n) (R : ∀ i, Fin (n i) → ℕ)
    (pre : Info (Space.fin hn).scan (M:=fun j => M j.1) (fun j => (s j.1).rem j.2))
    (post : Info (Space.fin hn).scan (M:=fun j => M j.1) (fun j => (s j.1).rem (j.2+1)))
    (last : Info b (fun i => (s i).rem (n i)))
    (loops : Solves (pre.sub post) (t.via (Space.fin hn).base) (fun j => R j.1 j.2))
    (res : Solves last t V) : Solves g t (fun i => V i + ∑ j, R i j) := by
  let p := Space.fin hn
  let a := g.via p.base
  have mid := pre.holdRight (pre.sub post) post (fun j => (s j.1).pieces j.2) loops
  have run := a.holdLeft (a.sub pre) pre (fun j => (s j.1).split j.2) mid
  have final := g.holdLeft (g.sub last) last (fun i => (s i).split (n i)) res
  let x := t.prod g.space
  let stage i k := (1 : Sq (T i)) ⊗ₖ (s i).progress k
  let move i k := (1 : Sq (T i)) ⊗ₖ (s i).advance k
  have start (i : ι) : act (stage i 0) = id := by
    simp only [stage,Stream.begin,Matrix.one_kronecker_one,Zed.act_one]
  have step (i : ι) (k : Fin (n i)) :
      act (stage i (k.val+1)) = act (move i k) ∘ act (stage i k) := by
    dsimp only [move,stage]
    rw [← Zed.act_mul,←Matrix.mul_kronecker_mul,one_mul,Stream.step]
  have partialRun : Zed.Per x (fun _ => 0) (fun i => stage i (n i)) (fun i => ∑ j, R i j) := by
    refine (Does.repeat (x:=x) (d:=fun _ => 0) hn (fun i k => act (stage i k))
      (fun i k => act (move i k)) (fun i k => R i k * x.n i) start step run).mono ?_
    intro i
    rw [sum_mul]
  refine (final.run.mul partialRun).congr ?_
  intro i
  change ((1 : Sq (T i)) ⊗ₖ (s i).finish (n i)) * ((1 : Sq (T i)) ⊗ₖ (s i).progress (n i)) = _
  rw [←Matrix.mul_kronecker_mul,one_mul,Stream.end_eq]
end
end Sharp.Uniform.Zed.Profile

/-! # A direct fallback for profiles with few active digits -/
namespace Sharp.Uniform.Zed.Profile
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Sharp.Abel
open Finset
open scoped Kronecker
noncomputable section
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {M : ι → ℕ} {v : ∀ i, Product.Profile (M i)}

section
variable {m : ℕ} (w : Product.Profile m)

def direct : Stream w where
  rem k a := w a - (k - a.val * Product.bits w)
  start := by ext; simp
  dec k a := by dsimp;omega

theorem direct_end : (direct w).rem (m*Product.bits w) = 0 := by
  ext a
  have e := Nat.mul_le_mul_right (Product.bits w) a.isLt
  rw [Nat.succ_mul] at e
  have x := Product.part w a
  change w a - (m * Product.bits w - a.val * Product.bits w) = 0
  omega

theorem direct_size (k : Fin (m*Product.bits w)) :
    Fintype.card (Product.Space ((direct w).active k)) ≤ 2*m := by
  let n := Product.bits w
  have p : 0 < n := Nat.pos_of_mul_pos_left (show 0 < m*n from Nat.zero_lt_of_lt k.isLt)
  let a : Fin m := ⟨k/n,(Nat.div_lt_iff_lt_mul p).mpr k.isLt⟩
  have h (i : Fin m) : i ≠ a → (direct w).active k i = 0 := by
    intro t
    have ne : k.val/n ≠ i.val := fun e => t (Fin.ext e.symm)
    have z : k.val < i.val*n ∨ (i.val+1)*n ≤ k.val := by
      rcases lt_or_gt_of_ne ne with l|l
      · exact Or.inl ((Nat.div_lt_iff_lt_mul p).mp l)
      · exact Or.inr ((Nat.le_div_iff_mul_le p).mp l)
    have b : w i ≤ n := Product.part _ _
    change w i - (k.val - i.val*n) - (w i - (k.val+1-i.val*n)) = 0
    rw [Nat.succ_mul] at z
    omega
  rw [Product.size,prod_eq_single a]
  · apply le_trans _ (Product.rad_le a)
    nth_rw 2 [←pow_one (Product.rad a)]
    apply Nat.pow_le_pow_right (NeZero.pos _)
    change w a - (k.val - a.val*n) - (w a - (k.val+1-a.val*n)) ≤ 1
    omega
  · exact fun i _ t => by rw [h i t,pow_zero]
  simp
end

variable {T : ι → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
  (t : Space b T) (g : Info b v)
  (p : b.PolyWord fun i => Product.order (M i))
  (z : b.Computes sc fun i => knot (Product.order (M i)))

include p z in
theorem dense : Solves g t g.space.n := by
  let x := g.space
  let s := x.via x.base
  have e := s.base.next x.base
  have a := (g.via e).chi (draw e p) (pull e z)
    (x:=fun j => j.1.2) (y:=fun j => j.2) (draw s.base x.token) s.token
  have q := Does.dot (d:=fun _ => 0) (g:=s) (x:=s) (a:=fun j : Σ i, Product.Space (v i) => F (v j.1) j.2) (Func.id s) a
  have r : Zed.Per x (fun _ => 0) (fun i => F (v i)) x.n := by
    refine (Does.collect (x:=x) (g:=x) (d:=fun _ => 0) (W:=fun i _ => x.n i)
      (T:=fun i => act (F (v i))) q).mono ?_
    intro i
    simp [x.card i]
  exact r.copy t
variable {n : ι → ℕ}

include g in
theorem direct_info (hn : b.PolyWord n) :
    Info b (M:=M) (fun i => (direct (v i)).rem (n i)) := by
  refine ⟨g.bound,?_,g.below fun i => (direct (v i)).small _⟩
  intro κ c f e a w
  exact (g.get e a w).sub ((draw e hn).sub (w.mul (draw e g.bits)))

def directRate (m bits : ℕ) := m * bits * (2*m)
include p z in
theorem slow : Solves g t (fun i => directRate (M i) (Product.bits (v i))) := by
  let l i := M i*Product.bits (v i)
  have hl : b.PolyWord l := g.bound.mul g.bits
  let y := Space.fin hl
  have pre := direct_info (g.via y.base) y.token
  have post := direct_info (g.via y.base) (y.token.add (.wc 1))
  have last := direct_info g hl
  have loops := (dense (t.via y.base) (pre.sub post) (draw y.base p)
    (pull y.base z)).mono (V:=fun j : Σ i, Fin (l i) => 2*M j.1) (fun j =>
      by rw [←(pre.sub post).space.card];exact direct_size _ j.2)
  have res : Solves last t (fun _ => 0) := by
    refine ((Zed.Per.one (x:=last.space) (d:=fun _ => 0) (W:=fun _ => 0)).copy t).congr ?_
    intro i
    have h : F ((direct (v i)).rem (l i)) = 1 := by
      unfold l
      rw [direct_end,vacant]
    change _ = _ ⊗ₖ F ((direct (v i)).rem (l i))
    rw [h]
  refine (sequence g (fun i => direct (v i)) hl (fun i _ => 2*M i)
    pre post last loops res).mono ?_
  intro i
  simp [directRate,l]
end
end Sharp.Uniform.Zed.Profile

/-! # Uniform Fourier transforms within a bit capacity and a copy allowance -/
namespace Sharp.Uniform.Zed.Profile
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Sharp.Abel
open Finset Filter

noncomputable section
variable {ι κ : Type} {b : Bench false ι} {c : Bench false κ} {f : κ → ι} {M n : ι → ℕ}
    {v : ∀ i, Product.Profile (M i)} {j N₀ A : ℕ} {Z U : ℕ → ℕ}

def Good {m : ℕ} (w : Product.Profile m) := ∀ a, 0 < w a → Product.rad a ≤ m

theorem Good.sub {m : ℕ} {x y : Product.Profile m} (h : Good x) (e : y ≤ x) :
    Good y := fun a p => h a (p.trans_le (e a))

theorem Good.mul {m : ℕ} {w : Product.Profile m} (h : Good w) (n : ℕ) :
    Good (n • w) := fun a p => h a (Nat.pos_of_mul_pos_left (show 0 < n*w a from p))

theorem Info.order_bound (g : Info b v) (p : ∀ i, Good (v i)) (i : ι) :
    ∀ a < (g.shape i).l, (g.shape i).r a ≤ M i := by
  intro a h
  let y := (g.axes.id i).symm ⟨a,h⟩
  have z := (g.orderAt i y).trans_le (p i y.1 (Nat.zero_lt_of_lt y.2.isLt))
  unfold y at z
  rw [Equiv.apply_symm_apply] at z
  exact z

structure Regime (b : Bench false ι) (v : ∀ i, Product.Profile (M i))
    (n : ι → ℕ) (j N₀ : ℕ) : Prop extends Info b v where
  width : b.PolyWord n
  room : Small b.size fun i => 2^(n i)
  order : b.PolyWord (fun i => Product.order (M i))
  knot : b.Computes sc (fun i => OAI.PowerSaving.knot (Product.order (M i)))
  low : ∀ i, 2 ≤ M i
  valid : ∀ i, Good (v i)
  high : ∀ i, M i ≤ Cyclic.logs j (n i)
  large : ∀ i, N₀ ≤ n i
  size : ∀ i, 2*Product.bits (v i) ≤ n i

def Achieves (Z : ℕ → ℕ) : Prop :=
  ∃ A j N₀ : ℕ, 1 ≤ A ∧
    ∀ {ι : Type} {b : Bench false ι} {M n : ι → ℕ} {v : ∀ i, Product.Profile (M i)}
      {T : ι → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
      (g : Regime b v n j N₀) (t : Space b T),
      (∀ i, 2^(Z (n i)) ≤ t.n i) →
      Solves g.toInfo t (fun i => A*((n i).sqrt+1))

namespace Regime
variable (g : Regime b v n j N₀)

include g

theorem via (e : c.PolyReads b f) : Regime c (M:=M ∘ f) (fun j => v (f j)) (n ∘ f) j N₀ :=
  ⟨g.toInfo.via e,draw e g.width,(g.room.reindex _).trans e.size,draw e g.order,pull e g.knot,
    fun _ => g.low _,fun _ => g.valid _,fun _ => g.high _,fun _ => g.large _,fun _ => g.size _⟩

theorem N_le (i : ι) : (g.shape i).N ≤ 2^(n i) :=
  (g.toInfo.card i).ge.trans ((Product.size_upper _).trans
    (Nat.pow_le_pow_right (by decide) (g.size i)))

theorem restrict {l D : ℕ} (a : ∀ i, M i ≤ Cyclic.logs l (n i))
    (d : ∀ i, D ≤ n i) : Regime b v n l D :=
  {g with high:=a,large:=d}
end Regime

theorem Achieves.mono (a : Achieves Z) (h : ∀ᶠ n in atTop, Z n ≤ U n) : Achieves U := by
  obtain ⟨A,j,N₀,p,m⟩ := a
  obtain ⟨K,w⟩ := eventually_atTop.mp h
  refine ⟨A,j,N₀+K,p,?_⟩
  intro ι b M n v T _ _ _ g t cap
  exact m (g.restrict g.high fun i => (Nat.le_add_right ..).trans (g.large i)) t fun i =>
    (Nat.pow_le_pow_right (by decide) (w _ ((Nat.le_add_left ..).trans (g.large i)))).trans (cap i)
end
end Sharp.Uniform.Zed.Profile

/-! # Effective collection of cyclic axes by their common radix -/
namespace Sharp.Uniform.Zed.Profile
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Sharp.Abel
open Finset Filter

noncomputable section
variable {ι κ : Type} {b : Bench false ι} {c : Bench false κ} {f : κ → ι} {M : ι → ℕ}
    {v : ∀ i, Product.Profile (M i)} {j k : ℕ}

variable {s : ι → Cyclic.Shape}

structure Radices (b : Bench false ι) (s : ι → Cyclic.Shape) (M : ι → ℕ) : Prop where
  info : Cyclic.Shape.Info b s
  word : b.PolyWord M
  high : ∀ i a, a < (s i).l → (s i).r a ≤ M i

namespace Radices
variable (r : Radices b s M)

abbrev axes := Space.fin r.info.len
abbrev keys := Space.fin r.word

def key (i : ι) (a : Fin (s i).l) : Fin (M i) := ⟨(s i).r a-2,by
  have := (s i).good a a.isLt
  have := r.high i a a.isLt
  omega⟩

theorem select : Pred (r.axes.via r.keys.base) (fun j a => r.key j.1 a = j.2) := by
  constructor
  intro κ c f e a w
  have h := (r.info.get (e.next r.keys.base) a w).sub (.wc 2)
  refine (Decides.eq h (draw e r.keys.token)).of_iff ?_
  intro i
  exact Fin.ext_iff

abbrev block (i : ι) : Product.Profile (M i) := fun k => r.select.sub.n ⟨i,k⟩

def reorder (i : ι) : (Σ k : Fin (M i), Fin (r.block i k)) ≃ Fin (s i).l :=
  (Equiv.sigmaCongrRight fun k => (r.select.sub.id ⟨i,k⟩).symm).trans
    (Equiv.sigmaFiberEquiv (r.key i))

theorem radix (i : ι) (a : Σ k : Fin (M i), Fin (r.block i k)) :
    Product.rad a.1 = (s i).r (r.reorder i a) := by
  have h : r.key i (r.reorder i a) = a.1 := ((r.select.sub.id ⟨i,a.1⟩).symm a.2).property
  rw [←h]
  exact Nat.sub_add_cancel ((s i).good _ (r.reorder i a).isLt)

theorem good (i : ι) : Good (r.block i) := by
  intro k live
  let a : Σ k : Fin (M i), Fin (r.block i k) := ⟨k,0,live⟩
  exact (r.radix i a).le.trans (r.high _ _ (r.reorder i a).isLt)

def coord (i : ι) : Product.Space (r.block i) ≃ (s i).Coord :=
  (Equiv.piCurry (fun k : Fin (M i) => fun _ : Fin (r.block i k) =>
    ZMod (Product.rad k))).symm.trans
      (Equiv.piCongr (r.reorder i) fun a => Product.convertDigit (r.radix i a))

theorem read (i : ι) (x : Product.Space (r.block i)) (a : Σ k : Fin (M i), Fin (r.block i k)) :
    (r.coord i x (r.reorder i a)).val = (x a.1 a.2).val := by
  unfold coord
  rw [Equiv.trans_apply,Equiv.piCongr_apply_apply]
  rfl

def move (i : ι) : Product.Space (r.block i) ≃ Fin (s i).N :=
  (r.coord i).trans (s i).decode.symm

theorem matrix (i : ι) (x y : Product.Space (r.block i)) :
    (s i).matrix (r.move i x) (r.move i y) = (Product.tone (r.block i)).matrix x y := by
  change (s i).fourier ((s i).decode ((s i).decode.symm (r.coord i x)))
    ((s i).decode ((s i).decode.symm (r.coord i y))) = _
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,Cyclic.Shape.fourier]
  rw [← Equiv.prod_comp (r.reorder i),Fintype.prod_sigma]
  change _ = ∏ a, ∏ k, Product.entry (Product.rad a) (x a k) (y a k)
  refine prod_congr rfl fun a _ => prod_congr rfl fun k _ => ?_
  rw [r.read,r.read,←r.radix]
  rfl

theorem card (i : ι) : Fintype.card (Product.Space (r.block i)) = (s i).N :=
  (Fintype.card_congr (r.move i)).trans (Fintype.card_fin _)

theorem size (i : ι) : Product.bits (r.block i) ≤ (s i).N.log2 :=
  (Nat.le_log2 (s i).good.extent_pos.ne').mpr ((Product.size_lower _).trans (r.card i).le)

theorem data : Info b r.block :=
  ⟨r.word,fun e a w => draw (r.keys.select e a w) r.select.sub.size,
    r.info.cap.mono fun i => (r.card i).le⟩

theorem chosen (e : c.PolyReads b f)
    (a : ∀ j, Fin (M (f j))) (p : c.PolyWord (fun j => (a j).val))
    (k : ∀ j, Fin (r.block (f j) (a j))) (q : c.PolyWord (fun j => (k j).val)) :
    c.PolyWord (fun j => (r.reorder (f j) ⟨a j,k j⟩).val) := by
  let v := fun j => (r.select.sub.id ⟨f j,a j⟩).symm (k j)
  refine r.select.forget.get (r.keys.select e a p) v (q.congr ?_)
  intro j
  unfold Space.rank v
  rw [Equiv.apply_symm_apply]

theorem backward : Func (Space.fin r.info.total) r.data.space (fun i => (r.move i).symm) := by
  constructor
  intro κ c f e x w
  apply (r.data.via e).build
  intro μ d h t a p k q
  let m := t.next e
  have y : d.PolyWord fun i => (r.info.via m).space.rank i
      ((s (f (h i))).decode (x (h i))) :=
    (draw t w).congr (fun i => by
      change _ = ((s (f (h i))).decode.symm ((s (f (h i))).decode (x (h i)))).val
      rw [Equiv.symm_apply_apply]
      rfl)
  refine ((r.info.via m).read (v:=fun i => (s (f (h i))).decode (x (h i)))
    (a:=fun i => r.reorder (f (h i)) ⟨a i,k i⟩) y (r.chosen m a p k q)).congr ?_
  intro i
  have z := r.read (f (h i)) ((r.move (f (h i))).symm (x (h i))) ⟨a i,k i⟩
  change (r.coord (f (h i)) ((r.coord (f (h i))).symm
    ((s (f (h i))).decode (x (h i)))) (r.reorder (f (h i)) ⟨a i,k i⟩)).val = _ at z
  rw [Equiv.apply_symm_apply] at z
  exact z
end Radices
end
end Sharp.Uniform.Zed.Profile

/-! # Moving homogeneous copies back to the mixed-radix ordering -/
namespace Sharp.Uniform.Zed.Profile
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Sharp.Abel
open Finset Filter
open scoped Kronecker
noncomputable section
variable {ι : Type} {b : Bench false ι} {M n : ι → ℕ} {v u : ∀ i, Product.Profile (M i)} {j : ℕ}

variable {s : ι → Cyclic.Shape}
variable {T : ι → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
  {t : Space b T} {W J : ι → ℕ}

theorem Radices.returnToChart (r : Radices b s M)
    (h : Solves r.data t W) :
    Zed.Per (t.prod (Space.fin r.info.total)) (fun _ => 0)
      (fun i => (1 : Sq (T i)) ⊗ₖ (s i).matrix) W := by
  let e i := Equiv.prodCongr (Equiv.refl (T i)) (r.move i).symm
  have p := (Func.id t).prod r.backward
  refine ((Zed.Copies.run h).perm (r:=e) (s:=e) p p).congr ?_
  intro i
  ext a d
  obtain ⟨u,eu⟩ := (r.move i).surjective a.2
  obtain ⟨z,ez⟩ := (r.move i).surjective d.2
  change (1 : Sq (T i)) a.1 d.1 *
    (Product.tone (r.block i)).matrix ((r.move i).symm a.2) ((r.move i).symm d.2) =
      (1 : Sq (T i)) a.1 d.1 * (s i).matrix a.2 d.2
  rw [←eu,←ez,Equiv.symm_apply_apply,Equiv.symm_apply_apply,r.matrix]

def packing (m j : ℕ) : Fin (m*j) ≃ (Fin j × Fin m) :=
  finProdFinEquiv.symm.trans (Equiv.prodComm _ _)

theorem packCode (x : b.PolyWord n) (y : b.PolyWord J) :
    Func (Space.fin (x.mul y)) ((Space.fin y).prod (Space.fin x))
      (fun i => packing (n i) (J i)) := by
  let u := Space.fin x
  let t := Space.fin y
  have h : Func (u.prod t) (Space.fin (x.mul y))
      (fun _ => finProdFinEquiv) := ⟨fun _ _ v => v⟩
  have z := Func.inv (E:=fun _ => finProdFinEquiv) h
  exact z.comp ((Func.snd u t).pair (Func.fst u t))

theorem packed (s : Cyclic.Shape) (j : ℕ) :
    act (((1 : Sq (Fin j)) ⊗ₖ s.matrix).submatrix (packing s.N j) (packing s.N j)) =
      Cyclic.columns s j := by
  rw [Zed.act_perm,Zed.act_kron]
  rfl

theorem Radices.columns (r : Radices b s M) (y : b.PolyWord J)
    (h : Solves r.data (Space.fin y) W) :
    Does (Space.fin (r.info.total.mul y)) (Space.fin (r.info.total.mul y)) (fun _ => 0)
      (fun i => Cyclic.columns (s i) (J i))
      (fun i => W i*((s i).N * J i)) := by
  let e i := packing (s i).N (J i)
  have p := packCode r.info.total y
  have z := (r.returnToChart h).perm (r:=e) (s:=e) p p
  exact Does.congr z (fun i => packed _ _)
end
end Sharp.Uniform.Zed.Profile
