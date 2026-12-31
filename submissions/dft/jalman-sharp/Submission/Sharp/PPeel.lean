import Submission.Sharp.PSplit
import Submission.Sharp.CyclicScalar

set_option autoImplicit false

set_option maxRecDepth 7800
set_option synthInstance.maxSize 3600

/-! # Removing switch phases and retaining the private bits as copy labels -/
namespace Sharp.Uniform.Zed.Panel.Dephase
open OAI.PowerSaving RAM Ty Bench
open Finset
open scoped Kronecker
open Sharp.Abel (Sq Tone)
open Sharp.Abel.Switch (W row diagL diagR)
open Sharp.Abel.RowBatch (power)
noncomputable section
set_option maxHeartbeats 900000
variable {D : Type} [AddCommGroup D] [Fintype D] [DecidableEq D]
    {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X]
    {m n : ℕ}

abbrev unrow (X : Type) [AddCommGroup X] (m : ℕ) :
    Equiv.Perm (Fin m → Abel.Switch.Wire X) :=
  Equiv.arrowCongr (Equiv.refl _) (row X).symm

theorem single (T : Tone X) (x y : Abel.Switch.Wire X) :
    diagL T x * W T ((row X).symm x) y * diagR T y =
    ((1 : Sq Bool) ⊗ₖ (T.matrix ⊗ₖ T.matrix)) x y := by
  have p := congrArg (fun A : Sq (Abel.Switch.Wire X) => A x y) (Abel.Switch.peel T)
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.reindex_apply,
    Matrix.submatrix_apply] at p
  exact p

def scalars (m : ℕ) (f : Abel.Switch.Wire X → ℂ) (u : Fin m → Abel.Switch.Wire X) := ∏ i, f (u i)

theorem arrays (T : Tone X) (m : ℕ) :
    Matrix.diagonal (scalars m (diagL T)) *
      (power m (W T)).submatrix (unrow X m) (Equiv.refl _) *
      Matrix.diagonal (scalars m (diagR T)) =
    power m ((1 : Sq Bool) ⊗ₖ (T.matrix ⊗ₖ T.matrix)) := by
  ext x y
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.submatrix_apply,Equiv.refl_apply,
    scalars,scalars,power,power,Abel.tensor_apply,Abel.tensor_apply,←prod_mul_distrib,←prod_mul_distrib]
  exact prod_congr rfl fun i _ => single T (x i) (y i)

def place (b : Fin 2) (a : Fin m) (k : Fin n) : Fin (2*m*n) :=
  finProdFinEquiv (finProdFinEquiv (b,a),k)

theorem place_onto (p : Fin (2*m*n)) : ∃ b : Fin 2, ∃ a : Fin m, ∃ k : Fin n, place b a k = p := by
  obtain ⟨⟨v,k⟩,rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨b,a⟩,rfl⟩ := finProdFinEquiv.surjective v
  exact ⟨b,a,k,rfl⟩

theorem pages (d m n : ℕ) : (2*(d^n*d^n))^m = 2^m*d^(2*m*n) := by
  rw [mul_pow,←pow_add,←pow_mul]
  congr 2
  ring

def page (z : (Fin m → Bool) × (Fin (2*m*n) → D)) (a : Fin m) : Abel.Switch.Wire (Fin n → D) :=
  (z.1 a,fun k => z.2 (place 0 a k),fun k => z.2 (place 1 a k))
omit [AddCommGroup D] [Fintype D] [DecidableEq D] in
theorem inject : Function.Injective (page (m:=m) (n:=n) (D:=D)) := by
  intro x y h
  refine Prod.ext (funext fun i => congrArg Prod.fst (congrFun h i)) ?_
  funext p
  obtain ⟨b,a,k,rfl⟩ := place_onto p
  have t := congrFun h a
  fin_cases b
  · exact congrFun (congrArg (fun u => u.2.1) t) k
  · exact congrFun (congrArg (fun u => u.2.2) t) k

def pagesEquiv (D : Type) [Fintype D] (m n : ℕ) :
    ((Fin m → Bool) × (Fin (2*m*n) → D)) ≃ (Fin m → Abel.Switch.Wire (Fin n → D)) :=
  Equiv.ofBijective page ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inject,by simp only [Abel.Switch.Wire,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
      Fintype.card_fin];exact (pages _ _ _).symm⟩)

theorem product (F : Fin (2*m*n) → ℂ) :
    ∏ j, F j = ∏ a : Fin m, ((∏ k : Fin n, F (place 0 a k)) *
      (∏ k : Fin n, F (place 1 a k))) := by
  rw [←Equiv.prod_comp finProdFinEquiv,Fintype.prod_prod_type,
    ←Equiv.prod_comp finProdFinEquiv,Fintype.prod_prod_type,Fin.prod_univ_two,prod_mul_distrib]
  rfl

theorem relabel (T : Tone D) (m n : ℕ) :
    (power m ((1 : Sq Bool) ⊗ₖ ((T.power (Fin n)).matrix ⊗ₖ (T.power (Fin n)).matrix))).submatrix
      (pagesEquiv D m n) (pagesEquiv D m n) =
    (1 : Sq (Fin m → Bool)) ⊗ₖ power (2*m*n) T.matrix := by
  ext x y
  rw [Matrix.submatrix_apply,power,power,Abel.tensor_apply,Matrix.kroneckerMap_apply,
    Abel.tensor_apply,product]
  change (∏ i : Fin m, (1 : Sq Bool) (x.1 i) (y.1 i) *
    ((∏ k : Fin n, T.matrix (x.2 (place 0 i k)) (y.2 (place 0 i k))) *
      (∏ k : Fin n, T.matrix (x.2 (place 1 i k)) (y.2 (place 1 i k))))) = _
  rw [prod_mul_distrib]
  congr 1
  exact congrArg (fun A : Sq (Fin m → Bool) => A x.1 y.1) Abel.tensor_one
end
end Sharp.Uniform.Zed.Panel.Dephase

/-! # Uniform row relabeling and phase products on a switch -/
namespace Sharp.Uniform.Zed.Panel.Dephase
open OAI.PowerSaving RAM Ty Bench
open Finset

open Sharp.Abel (Tone)
open Sharp.Abel.Switch (row pol diagL diagR)

noncomputable section
set_option maxHeartbeats 900000
variable {ι κ : Type} {b : Bench false ι} {c : Bench false κ} {f : κ → ι} {D X : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {m n : ι → ℕ}
    {h : b.PolyWord m} {w : b.PolyWord n} {s : Space b D} {x : Space b X} {G : ∀ i, Tone (D i)}
    {H : ∀ i, Tone (X i)}

theorem via (g : Basis s G) (e : c.PolyReads b f) :
    Basis (s.via e) (fun i => G (f i)) :=
  ⟨g.group.via e,fun t => g.compute (t.next e)⟩

theorem arrayBasis (g : Basis s G) (w : b.PolyWord n) (cap : Small b.size fun i => s.n i ^ n i) :
    Basis ((Space.fin w).arr s cap) (fun i => (G i).power (Fin (n i))) := by
  refine ⟨g.group.power _ _,?_⟩
  intro κ c f e u v p q
  let y := Space.fin (draw e w)
  let z := y.base.next e
  refine Cyclic.prodFin (draw e w) (fun i a => (G (f i)).χ (u i a) (v i a)) ?_
  refine g.compute z (fun i => u i.1 i.2) (fun i => v i.1 i.2) ?_ ?_
  · exact Space.read (x:=(Space.fin w).via z) (y:=s.via z)
      (cap:=(cap.reindex _).trans z.size) (u:=Sigma.snd) (v:=fun i => u i.1)
      (draw y.base p) y.token
  · exact Space.read (x:=(Space.fin w).via z) (y:=s.via z)
      (cap:=(cap.reindex _).trans z.size) (u:=Sigma.snd) (v:=fun i => v i.1)
      (draw y.base q) y.token

abbrev wire (x : Space b X) := (Space.fixed Bool).prod (x.prod x)
omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem polar (g : GroupOps x) {u : ∀ i, X i} {e : ι → Bool}
    (p : Color b e) (q : b.PolyWord fun i => x.rank i (u i)) :
    b.PolyWord fun i => x.rank i (pol (e i) (u i)) := by
  refine (iteN (p.read true) (g.neg q) q).congr ?_
  intro i
  cases e i <;> simp [pol]
omit [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem readWire {u : ∀ i, Abel.Switch.Wire (X i)}
    (p : b.PolyWord fun i => (wire x).rank i (u i)) :
    Color b (fun i => (u i).1) ∧ (b.PolyWord fun i => x.rank i (u i).2.1) ∧
    b.PolyWord fun i => x.rank i (u i).2.2 := by
  have h := Space.fst (x:=Space.fixed Bool) (y:=x.prod x) (a:=u) p
  have q := Space.snd (x:=Space.fixed Bool) (y:=x.prod x) (a:=u) p
  exact ⟨Color.ofFixed h,Space.fst (x:=x) (y:=x) (a:=fun i => (u i).2) q,
    Space.snd (x:=x) (y:=x) (a:=fun i => (u i).2) q⟩
omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem rowCode (g : GroupOps x) :
    Func (wire x) (wire x) (fun i => (row (X i)).symm) := by
  constructor
  intro κ c f e u p
  obtain ⟨z,a,d⟩ := readWire (x:=x.via e) (u:=u) p
  have r := g.via e
  exact Space.pair (x:=Space.fixed Bool) (y:=(x.via e).prod (x.via e)) (z.map Bool.not).rank
    (Space.pair (x:=x.via e) (y:=x.via e) (polar r z d) (polar r z a))

theorem right (g : Basis x H) {u : ∀ i, Abel.Switch.Wire (X i)}
    (p : b.PolyWord fun i => (wire x).rank i (u i)) :
    b.Computes sc fun i => diagR (H i) (u i) := by
  obtain ⟨z,a,d⟩ := readWire (x:=x) (u:=u) p
  exact g.compute (PolyReads.along b id) (fun i => pol (u i).1 (u i).2.1)
    (fun i => (u i).2.2) (polar g.group z a) d

theorem left (g : Basis x H) {u : ∀ i, Abel.Switch.Wire (X i)}
    (p : b.PolyWord fun i => (wire x).rank i (u i)) :
    b.Computes sc fun i => diagL (H i) (u i) :=
  ((Cyclic.natScalar x.size).mul (right g (u:=u) p)).congr fun i => by rw [diagL,x.card]
end
end Sharp.Uniform.Zed.Panel.Dephase

/-! # Charging the diagonal phases and row permutation -/
namespace Sharp.Uniform.Zed.Panel.Dephase
open OAI.PowerSaving RAM Ty Bench
open Finset
open scoped Kronecker
open Sharp.Abel (Sq Tone)
open Sharp.Abel.Switch (W row diagL diagR)
open Sharp.Abel.RowBatch (power)
noncomputable section
set_option maxHeartbeats 900000
variable {ι κ : Type} {b : Bench false ι} {c : Bench false κ} {f : κ → ι} {D X : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {m R : ι → ℕ}
    {h : b.PolyWord m} {s : Space b D} {x : Space b X} {H : ∀ i, Tone (X i)}

variable {T : ι → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    {t : Space b T} {big : Small b.size fun i => (2*(x.n i*x.n i))^m i}

abbrev chart (h : b.PolyWord m) (x : Space b X)
    (big : Small b.size fun i => (2*(x.n i*x.n i))^m i) :=
  (Space.fin h).arr (wire x) big
omit [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem factors {F : ∀ i, Abel.Switch.Wire (X i) → ℂ}
    (code : ∀ {κ : Type} {c : Bench false κ} {f : κ → ι} (_e : c.PolyReads b f)
      (u : ∀ i, Abel.Switch.Wire (X (f i))), (c.PolyWord fun i => (wire x).rank (f i) (u i)) →
        c.Computes sc fun i => F (f i) (u i)) :
    (chart h x big).scan.Computes sc fun j => scalars (m j.1) (F j.1) j.2 := by
  let y := chart h x big
  let a := Space.fin (draw y.base h)
  let z := a.base.next y.base
  refine Cyclic.prodFin (draw y.base h) (fun i j => F i.1 (i.2 j)) ?_
  exact code z (fun i => i.1.2 i.2)
    (Space.read (x:=(Space.fin h).via z) (y:=(wire x).via z)
      (cap:=(big.reindex _).trans z.size) (v:=fun i => i.1.2) (u:=Sigma.snd)
      (draw a.base y.token) a.token)

theorem run (g : Basis x H)
    (p : Copies (chart h x big) t (fun _ => 0)
      (fun i => power (m i) (W (H i))) R) :
    Copies (chart h x big) t (fun _ => 0)
      (fun i => power (m i) ((1 : Sq Bool) ⊗ₖ ((H i).matrix ⊗ₖ (H i).matrix)))
      (fun i => R i+4) := by
  let y := chart h x big
  let L i := scalars (m i) (diagL (H i))
  let K i := scalars (m i) (diagR (H i))
  have l : Zed.Per y (fun _ => 0) (fun i => Matrix.diagonal (L i)) (fun _ => 1) := by
    refine Zed.Per.diag (v:=L) (factors (F:=fun i => diagL (H i)) ?_)
    intro κ c f e u a
    exact left (via g e) (u:=u) a
  have r : Zed.Per y (fun _ => 0) (fun i => Matrix.diagonal (K i)) (fun _ => 1) := by
    refine Zed.Per.diag (v:=K) (factors (F:=fun i => diagR (H i)) ?_)
    intro κ c f e u a
    exact right (via g e) (u:=u) a
  have z : Func y y (fun i => unrow (X i) (m i)) :=
    Func.arr (E:=fun i => (row (X i)).symm) (rowCode g.group)
  let E i := Equiv.prodCongr (Equiv.refl (T i)) (unrow (X i) (m i))
  have mid : Copies y t (fun _ => 0) (fun i =>
      (power (m i) (W (H i))).submatrix (unrow (X i) (m i)) (Equiv.refl _)) R := by
    refine (p.run.perm (r:=E) (s:=fun _ => Equiv.refl _)
      ((Func.id t).prod z) (Func.id (t.prod y))).congr ?_
    intro i
    ext a d
    rfl
  have l' : Copies y t (fun _ => 0) (fun i => Matrix.diagonal (L i)) (fun _ => 1) := l.copy t
  have r' : Copies y t (fun _ => 0) (fun i => Matrix.diagonal (K i)) (fun _ => 1) := r.copy t
  exact (((l'.mul mid).mul r').mono (V:=fun i => R i+4) (fun _ => by omega)).congr fun i => arrays (H i) (m i)
end
end Sharp.Uniform.Zed.Panel.Dephase

/-! # Effective packing of two character arrays and a private bit per switch -/
namespace Sharp.Uniform.Zed.Panel.Dephase
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 900000
variable {ι κ : Type} {b : Bench false ι} {c : Bench false κ} {f : κ → ι} {D X : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {m n : ι → ℕ}
    {h : b.PolyWord m} {w : b.PolyWord n} {s : Space b D} {x : Space b X}

variable {cap : Small b.size fun i => s.n i ^ n i}
    {large : Small b.size fun i => (2*(s.n i^n i*s.n i^n i))^m i}
    {bits : Small b.size fun i => 2^m i}
    {full : Small b.size fun i => s.n i ^ (2*m i*n i)}

abbrev length (h : b.PolyWord m) (w : b.PolyWord n) := ((WordIn.wc 2).mul h).mul w
omit [∀ i, DecidableEq (D i)] in
theorem small (large : Small b.size fun i => (2*(s.n i^n i*s.n i^n i))^m i) :
    (Small b.size fun i => 2^m i) ∧ (Small b.size fun i => s.n i ^ (2*m i*n i)) := by
  have u : ∀ i, 0 < s.n i := fun i => by rw [←s.card];exact Fintype.card_pos
  constructor
  · apply large.mono
    intro i
    rw [pages]
    exact Nat.le_mul_of_pos_right _ (pow_pos (u i) _)
  · apply large.mono
    intro i
    rw [pages]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
omit [∀ i, AddCommGroup (D i)] [∀ i, DecidableEq (D i)] in
theorem arrange :
    Func (((Space.fin h).arr (Space.fixed Bool) bits).prod ((Space.fin (length h w)).arr s full))
      (chart h ((Space.fin w).arr s cap) large)
      (fun i => pagesEquiv (D i) (m i) (n i)) := by
  let x := (Space.fin w).arr s cap
  let y := (Space.fin h).arr (Space.fixed Bool) bits
  let a := (Space.fin (length h w)).arr s full
  constructor
  intro κ c f e u p
  have bu := (Func.fst y a).get e u p
  have au := (Func.snd y a).get e u p
  refine Space.build (x:=(Space.fin h).via e) (y:=(wire x).via e)
    (cap:=(large.reindex _).trans e.size) (v:=fun i => page (u i)) ?_
  intro μ d g t j q
  let z := t.next e
  have bit := Space.read (x:=(Space.fin h).via z) (y:=Space.fixed Bool)
    (cap:=(bits.reindex _).trans z.size) (u:=j) (v:=fun i => (u (g i)).1) (draw t bu) q
  have half (k : Fin 2) : d.PolyWord (fun i =>
      (x.via z).rank i (fun l => (u (g i)).2 (place k (j i) l))) := by
    refine Space.build (x:=(Space.fin w).via z) (y:=s.via z)
      (cap:=(cap.reindex _).trans z.size)
      (v:=fun i l => (u (g i)).2 (place k (j i) l)) ?_
    intro ν r v l t' ht
    let base := l.next z
    have pk := (draw l q).add ((draw base h).mul (.wc k.val))
    have pl := ht.add ((draw base w).mul pk)
    exact Space.read (x:=(Space.fin (length h w)).via base) (y:=s.via base)
      (cap:=(full.reindex _).trans base.size)
      (u:=fun i => place k (j (v i)) (t' i)) (v:=fun i => (u (g (v i))).2)
      (draw l (draw t au)) pl
  exact Space.pair (x:=Space.fixed Bool) (y:=(x.via z).prod (x.via z)) bit
    (Space.pair (x:=x.via z) (y:=x.via z) (half 0) (half 1))
end
end Sharp.Uniform.Zed.Panel.Dephase

/-! # Recovering the Fourier tensor from the switch powers -/
namespace Sharp.Uniform.Zed.Panel
open OAI.PowerSaving RAM Ty Bench
open Dephase
open scoped Kronecker
open Sharp.Abel (Sq)
open Sharp.Abel.RowBatch (power)
noncomputable section
set_option maxHeartbeats 1100000

theorem peel : Peel := by
  intro ι b D T U _ _ _ _ _ _ _ _ s G t y m n R h w cap large g _ _ bound paid
  obtain ⟨bits,full⟩ := Dephase.small (s:=s) (n:=n) (m:=m) large
  let flags := (Space.fin h).arr (Space.fixed Bool) bits
  let flat := (Space.fin (Dephase.length h w)).arr s full
  let E i := pagesEquiv (D i) (m i) (n i)
  have a := Dephase.run (h:=h) (big:=large) (t:=t) (arrayBasis g w cap) paid
  have p := arrange (s:=s) (h:=h) (w:=w) (cap:=cap) (large:=large) (bits:=bits) (full:=full)
  have u : Copies (flags.prod flat) t (fun _ => 0)
      (fun i => (1 : Sq (Fin (m i) → Bool)) ⊗ₖ power (2*m i*n i) (G i).matrix)
      (fun i => R i + 4) :=
    (a.perm (E:=E) p).congr fun i => relabel (G i) _ _
  refine ⟨Dephase.length h w,full,u.merged.cover y ?_ bound⟩
  intro i
  rw [←Space.card]
  exact Fintype.card_pos
end
end Sharp.Uniform.Zed.Panel
