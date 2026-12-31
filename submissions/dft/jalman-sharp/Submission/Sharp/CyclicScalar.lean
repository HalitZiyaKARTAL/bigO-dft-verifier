import Submission.Sharp.CyclicActs

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

/-! # Extra independent copies of a schedule -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset

namespace Panel
variable {X Y : Type} {M : ℕ}

def copies (P : Panel X) (Y : Type) : Panel (Y × X) where
  n := P.n
  key u := (u.1,P.key u.2)
  order u := P.order u.2
  digit u := P.digit u.2
  src u := (u.1,P.src u.2)
  coeff u := P.coeff u.2

theorem copies_good {P : Panel X} (h : P.Good M) : (P.copies Y).Good M where
  stable x := Prod.ext rfl (h.stable _)
  same x := h.same _
  cap x := h.cap _
  bound x := h.bound _
  unique x y hk hd := by
    simp [copies] at hk
    exact Prod.ext hk.1 (h.unique _ _ hk.2 hd)
  full x d hd := by
    obtain ⟨y,p,q⟩ := h.full x.2 d hd
    exact ⟨(x.1,y),Prod.ext rfl p,q⟩

theorem copies_eval [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (P : Panel X) (v : Y × X → ℂ) (u : Y × X) :
    (P.copies Y).mat.mulVec v u = P.mat.mulVec (fun a => v (u.1,a)) u.2 := by
  rw [eval,Fintype.sum_prod_type,sum_eq_single u.1]
  · rw [eval]
    refine sum_congr rfl ?_
    intro x _
    by_cases h : P.key u.2 = P.key x <;> simp [copies,h]
    exact Or.inl rfl
  · intro i _ t
    simp [copies,Ne.symm t]
  · simp
end Panel

variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
variable {X Y : ι → Type} {x : Space b X} {y : Space b Y}
variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {M : ι → ℕ} {n : ℕ}
    {A B : ∀ i, Matrix (X i) (X i) ℂ}

variable {T : ∀ i, (X i → ℂ) → X i → ℂ}
variable [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]

omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Fintype (Y i)]
    [∀ i, DecidableEq (Y i)] in
theorem Made.copies {L : ∀ i, Panel (X i)} (h : Made x L) (y : Space b Y) :
    Made (y.prod x) (fun i => (L i).copies (Y i)) := by
  refine ⟨h.len,(Func.fst y x).pair ((Func.snd y x).comp h.key),
    (Func.fst y x).pair ((Func.snd y x).comp h.src),⟨?_⟩,?_⟩
  · intro κ c f e u v
    exact h.coeff.get e (fun i => (u i).2) ((Func.snd y x).get e u v)
  intro κ c f e u v a w
  exact h.get e (fun i => (u i).2) ((Func.snd y x).get e u v) a w

theorem Acts.copies (h : Acts x M n T) (y : Space b Y) :
    Acts (y.prod x) M n (fun i z u => T i (fun a => z (u.1,a)) u.2) := by
  induction n generalizing T with
  | zero =>
    obtain ⟨A,p,q⟩ := h
    refine (Acts.refl _ _).congr ?_
    intro i z u
    rw [← q,p i,Matrix.one_mulVec]; rfl
  | succ n ih =>
    obtain ⟨A,⟨B,L,t,w,g,eq⟩,q⟩ := h
    have u := ih t.acts
    have v := (Flow.step (w.copies y) (fun i => Panel.copies_good (g i))).acts
    refine (v.comp u).congr ?_
    intro i z a
    rw [Panel.copies_eval,← q,eq i,← Matrix.mulVec_mulVec]
end
end Sharp.Cyclic

/-! # Applying a layer to an arbitrary subset of the coordinates -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Function
variable {X Y : Type} {e : X → Y} {M : ℕ}

namespace Panel
variable (P : Panel X)

def expand (e : X → Y) : Panel Y where
  n := P.n
  key := extend e (e ∘ P.key) id
  order := extend e P.order (fun _ _ => 1)
  digit := extend e P.digit (fun _ _ => 0)
  src := extend e (e ∘ P.src) id
  coeff := extend e P.coeff (fun _ => 1)

theorem expand_good (h : P.Good M) (p : 1 ≤ M) (j : Injective e) :
    (P.expand e).Good M where
  stable x := by
    by_cases t : ∃ u, e u = x
    · obtain ⟨u,rfl⟩ := t
      simp [expand,j.extend_apply,h.stable]
    · simp [expand,extend_apply' _ _ _ t]
  same x := by
    by_cases t : ∃ u, e u = x
    · obtain ⟨u,rfl⟩ := t
      simp [expand,j.extend_apply,h.same]
    · simp [expand,extend_apply' _ _ _ t]
  cap x a := by
    by_cases t : ∃ u, e u = x
    · obtain ⟨u,rfl⟩ := t
      simpa [expand,j.extend_apply] using h.cap u a
    · simpa [expand,extend_apply' _ _ _ t] using p
  bound x a := by
    by_cases t : ∃ u, e u = x
    · obtain ⟨u,rfl⟩ := t
      simpa [expand,j.extend_apply] using h.bound u a
    · simp [expand,extend_apply' _ _ _ t]
  unique x y hk hd := by
    by_cases t : ∃ u, e u = x
    · obtain ⟨u,rfl⟩ := t
      by_cases v : ∃ w, e w = y
      · obtain ⟨w,rfl⟩ := v
        simp only [expand,j.extend_apply,comp_apply,j.eq_iff] at hk hd
        exact congrArg e (h.unique u w hk hd)
      · exact (v ⟨P.key u,by simpa [expand,j.extend_apply,extend_apply' _ _ _ v] using hk⟩).elim
    by_cases v : ∃ w, e w = y
    · obtain ⟨w,rfl⟩ := v
      exact (t ⟨P.key w,by simpa [expand,j.extend_apply,extend_apply' _ _ _ t] using hk.symm⟩).elim
    simpa [expand,extend_apply' _ _ _ t,extend_apply' _ _ _ v] using hk
  full x d hd := by
    by_cases t : ∃ u, e u = x
    · obtain ⟨u,rfl⟩ := t
      obtain ⟨w,hw,eq⟩ := h.full u d (by simpa [expand,j.extend_apply] using hd)
      exact ⟨e w,by simp [expand,j.extend_apply,hw],by simpa [expand,j.extend_apply] using eq⟩
    refine ⟨x,rfl,funext fun a => ?_⟩
    have lt := hd a
    simp [expand,extend_apply' _ _ _ t] at lt ⊢
    omega
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem expand_apply (j : Injective e) (v : Y → ℂ) (x : X) :
    (P.expand e).mat.mulVec v (e x) = P.mat.mulVec (v ∘ e) x := by
  rw [eval,eval]
  symm
  refine Fintype.sum_of_injective e j _ _ ?_ ?_
  · intro y t
    have t' : ¬∃ u, e u = y := t
    have ne : e (P.key x) ≠ y := fun f => t' ⟨_,f⟩
    simp [expand,j.extend_apply,extend_apply' _ _ _ t',ne]
  · intro y
    by_cases h : P.key x = P.key y <;> simp [point,expand,j.extend_apply,j.eq_iff,h]
    exact Or.inl rfl
omit [Fintype X] [DecidableEq X] in
theorem expand_rest (j : Injective e) (v : Y → ℂ) {y : Y} (t : ¬∃ u, e u = y) :
    (P.expand e).mat.mulVec v y = v y := by
  rw [eval,sum_eq_single y]
  · simp [point,expand,extend_apply' _ _ _ t]
  · intro z _ ne
    by_cases h : ∃ u, e u = z
    · obtain ⟨u,rfl⟩ := h
      have ne' : y ≠ e (P.key u) := fun f => t ⟨_,f.symm⟩
      simp [expand,j.extend_apply,extend_apply' _ _ _ t,ne']
    · simp [expand,extend_apply' _ _ _ t,extend_apply' _ _ _ h,Ne.symm ne]
  · simp
end Panel
end
end Sharp.Cyclic

/-! # Polynomial setup of a partially active layer -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
variable {X Y : ι → Type} {x : Space b X} {y : Space b Y}
open Function
variable {E : ∀ i, X i → Y i} {v : ∀ i, Y i}

theorem fiber (t : Func x y E) (z : b.PolyWord fun i => y.rank i (v i)) :
    Pred x (fun i u => E i u = v i) where
  get e u w := Space.eq (x:=y.via e) (u:=fun i => E _ (u i)) (u':=fun _ => v _)
    (t.get e u w) (draw e z)

theorem preimage (t : Func x y E) (j : ∀ i, Injective (E i))
    (z : b.PolyWord fun i => y.rank i (v i))
    (s : ∀ i, ∃ u, E i u = v i) :
    ∃ u : ∀ i, X i, (b.PolyWord fun i => x.rank i (u i)) ∧ ∀ i, E i (u i) = v i := by
  choose u hu using s
  exact ⟨u,(fiber t (v:=v) z).find hu (fun i a h => j i (h.trans (hu i).symm)),hu⟩

theorem func_expand (t : Func x y E) (j : ∀ i, Injective (E i))
    {F : ∀ i, X i → X i} (a : Func x x F) :
    Func y y (fun i => extend (E i) (E i ∘ F i) id) where
  get {κ c f} e u w := by
    let p k := ∃ z, E (f k) z = u k
    refine casesN (fiber (t.via e) (v:=u) w).some ?_ ?_
    · let q := restricted c p
      obtain ⟨v,l,m⟩ := preimage (t.via (q.next e)) (fun _ => j _) (v:=fun i : Subtype p => u i.val)
        (draw q w) Subtype.property
      refine (t.get (q.next e) (fun i => F _ (v i)) (a.get (q.next e) v l)).congr ?_
      intro i
      rw [← m i,(j _).extend_apply]; rfl
    · exact (draw (restricted c (fun k => ¬p k)) w).congr fun i => by
        rw [extend_apply' _ _ _ i.property]; rfl

theorem Made.expand {L : ∀ i, Panel (X i)} (h : Made x L)
    (t : Func x y E) (j : ∀ i, Injective (E i)) :
    Made y (fun i => (L i).expand (E i)) := by
  refine ⟨h.len,func_expand t j h.key,func_expand t j h.src,⟨?_⟩,?_⟩
  · intro κ c f e u w
    let p k := ∃ z, E (f k) z = u k
    refine casesM (fiber (t.via e) (v:=u) w).some ?_ ?_
    · let q := restricted c p
      obtain ⟨v,l,m⟩ := preimage (t.via (q.next e)) (fun _ => j _) (v:=fun i : Subtype p => u i.val)
        (draw q w) Subtype.property
      exact (h.coeff.get (q.next e) v l).congr fun i => by
        simp only [Panel.expand,← m i,(j _).extend_apply]
    · exact Can.one.congr fun i => by simp only [Panel.expand,extend_apply' _ _ _ i.property]
  intro κ c f e u w a s
  let p k := ∃ z, E (f k) z = u k
  let q := restricted c p
  obtain ⟨v,l,m⟩ := preimage (t.via (q.next e)) (fun _ => j _) (v:=fun i : Subtype p => u i.val)
    (draw q w) Subtype.property
  have d := (fiber (t.via e) (v:=u) w).some
  have g := h.get (q.next e) v l (fun i => a i.val) (draw q s)
  refine ⟨casesN d (g.1.congr ?_) ((WordIn.wc 1).congr ?_),
    casesN d (g.2.congr ?_) ((WordIn.wc 0).congr ?_)⟩
  · intro i; simp only [Panel.expand,← m i,(j _).extend_apply]
  · intro i; simp only [Panel.expand,extend_apply' _ _ _ i.property]
  · intro i; simp only [Panel.expand,← m i,(j _).extend_apply]
  · intro i; simp only [Panel.expand,extend_apply' _ _ _ i.property]
end
end Sharp.Cyclic

/-! # Embedding a schedule into a larger space -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
variable {X Y : ι → Type} {x : Space b X} {y : Space b Y}
variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {M : ι → ℕ} {n : ℕ}
    {A B : ∀ i, Matrix (X i) (X i) ℂ}

variable {T : ∀ i, (X i → ℂ) → X i → ℂ}
variable [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {V : ∀ i, (Y i → ℂ) → Y i → ℂ}
open Function

namespace Acts

theorem expand {E : ∀ i, X i → Y i} (h : Acts x M n T)
    (t : Func x y E) (j : ∀ i, Injective (E i)) (p : ∀ i, 1 ≤ M i) :
    Acts y M n (fun i z => extend (E i) (T i (z ∘ E i)) z) := by
  induction n generalizing T with
  | zero =>
    obtain ⟨A,v,q⟩ := h
    refine (refl _ _).congr ?_
    intro i z u
    by_cases a : ∃ w, E i w = u
    · obtain ⟨w,rfl⟩ := a
      rw [(j i).extend_apply,← q,v i,Matrix.one_mulVec]; rfl
    rw [extend_apply' _ _ _ a]; rfl
  | succ n ih =>
    obtain ⟨A,⟨B,L,r,w,g,eq⟩,q⟩ := h
    have a := ih r.acts
    have d := (Flow.step (w.expand t j) (fun i => Panel.expand_good _ (g i) (p i) (j i))).acts
    refine (d.comp a).congr ?_
    intro i z u
    by_cases a : ∃ w, E i w = u
    · obtain ⟨w,rfl⟩ := a
      rw [Panel.expand_apply _ (j i),(j i).extend_apply,← q,eq i,← Matrix.mulVec_mulVec]
      rw [show (extend (E i) ((B i).mulVec (z ∘ E i)) z) ∘ E i =
          (B i).mulVec (z ∘ E i) from funext fun a => (j i).extend_apply _ _ a]
    rw [Panel.expand_rest _ (j i) _ a,extend_apply' _ _ _ a,extend_apply' _ _ _ a]

theorem embed {E : ∀ i, X i → Y i} (h : Acts x M n T)
    (t : Func x y E) (j : ∀ i, Injective (E i)) (p : ∀ i, 1 ≤ M i)
    (act : ∀ i z u, V i z (E i u) = T i (z ∘ E i) u)
    (rest : ∀ i z v, (¬∃ u, E i u = v) → V i z v = z v) :
    Acts y M n V := by
  refine (h.expand t j p).congr ?_
  intro i z u
  by_cases a : ∃ w, E i w = u
  · obtain ⟨w,rfl⟩ := a
    rw [(j i).extend_apply,act]
  rw [extend_apply' _ _ _ a,rest _ _ _ a]

theorem rename {E : ∀ i, X i ≃ Y i} (h : Acts x M n T)
    (t : Func x y fun i => E i) (p : ∀ i, 1 ≤ M i)
    (act : ∀ i z u, V i z (E i u) = T i (z ∘ E i) u) :
    Acts y M n V :=
  h.embed t (fun i => (E i).injective) p act
    fun i _ v ne => False.elim (ne ((E i).surjective v))

theorem rename' {E : ∀ i, Y i ≃ X i} (h : Acts x M n T)
    (t : Func y x fun i => E i) (p : ∀ i, 1 ≤ M i)
    (act : ∀ i z u, V i z u = T i (z ∘ (E i).symm) (E i u)) :
    Acts y M n V :=
  h.rename (E:=fun i => (E i).symm) t.inv p fun i z u => by rw [act,Equiv.apply_symm_apply]
end Acts
end
end Sharp.Cyclic

/-! # Parallel products of independent layers -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset

namespace Panel
variable {I : Type} [Fintype I] {X : I → Type} (P : ∀ i, Panel (X i))
  {n : ℕ} (e : (Σ i, Fin (P i).n) ≃ Fin n)

def merge : Panel (∀ i, X i) where
  n := n
  key x i := (P i).key (x i)
  order x a := (P (e.symm a).1).order (x (e.symm a).1) (e.symm a).2
  digit x a := (P (e.symm a).1).digit (x (e.symm a).1) (e.symm a).2
  src x i := (P i).src (x i)
  coeff x := ∏ i, (P i).coeff (x i)

theorem merge_good {M : ℕ} (h : ∀ i, (P i).Good M) : (merge P e).Good M where
  stable x := funext fun i => (h i).stable (x i)
  same x := funext fun a => congrFun ((h _).same _) (e.symm a).2
  cap x a := (h _).cap _ (e.symm a).2
  bound x a := (h _).bound _ (e.symm a).2
  unique x y hk hd := by
    funext i
    refine (h i).unique _ _ (congrFun hk i) ?_
    funext a
    have H (b : Σ i, Fin (P i).n) :
        (P (e.symm (e b)).1).digit (x (e.symm (e b)).1) (e.symm (e b)).2 =
        (P (e.symm (e b)).1).digit (y (e.symm (e b)).1) (e.symm (e b)).2 :=
      congrFun hd (e b)
    have g := H ⟨i,a⟩
    rw [e.symm_apply_apply] at g
    exact g
  full x d hd := by
    change Fin n → ℕ at d
    have lt (b : Σ i, Fin (P i).n) : d (e b) <
        (P (e.symm (e b)).1).order (x (e.symm (e b)).1) (e.symm (e b)).2 := hd (e b)
    have H (i : I) := (h i).full (x i) (fun a => d (e ⟨i,a⟩)) (fun a => by
      have g := lt ⟨i,a⟩
      rw [e.symm_apply_apply] at g
      exact g)
    choose y hy eq using H
    refine ⟨y,funext hy,?_⟩
    funext a
    change Fin n at a
    change (P _).digit _ (e.symm a).2 = _
    rw [eq]
    simp

theorem merge_point (x y : ∀ i, X i) :
    (merge P e).point x y = ∏ i, (P i).point (x i) (y i) := by
  let f (a : Σ i, Fin (P i).n) := knot ((P a.1).order (x a.1) a.2) ^
    ((P a.1).digit (x a.1) a.2 * (P a.1).digit (y a.1) a.2)
  exact (Equiv.prod_comp e.symm f).trans (Fintype.prod_sigma f)
variable [DecidableEq I] [∀ i, DecidableEq (X i)]

omit [DecidableEq I] in
theorem merge_block :
    (merge P e).block = family (fun i => (P i).block) := by
  ext x y
  simp only [block,Matrix.of_apply,family_apply,merge_point,Fintype.prod_ite_zero]
  simp [merge,funext_iff]
omit [DecidableEq I] in
theorem merge_weight :
    (merge P e).weight = family (fun i => (P i).weight) := by
  ext x y
  simp only [weight,Matrix.of_apply,family_apply,Fintype.prod_ite_zero]
  simp [merge,funext_iff]

theorem merge_mat [∀ i, Fintype (X i)] :
    (merge P e).mat = family (fun i => (P i).mat) := by
  rw [mat,merge_block,merge_weight,family_mul]; rfl
end Panel
end
end Sharp.Cyclic

/-! # Uniform product coordinates with variable bases -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
variable {l : ι → ℕ} {X : ∀ i, Fin (l i) → Type}
  {len : b.PolyWord l} {x : Space (Space.fin len).scan (fun i => X i.1 i.2)}

structure Table {l : ι → ℕ} (X : ∀ i, Fin (l i) → Type) {len : b.PolyWord l}
    (x : Space (Space.fin len).scan (fun i => X i.1 i.2)) : Prop where
  good : ∀ i a, 2 ≤ x.n ⟨i,a⟩
  cap : Small b.size fun i => ∏ a, x.n ⟨i,a⟩

namespace Table
variable (h : Table X x)

def shape (i : ι) : Shape where
  l := l i
  r a := if p : a < l i then x.n ⟨i,⟨a,p⟩⟩ else 2
  good a ha := by dsimp only; rw [dite_eq_left ha]; exact h.good i ⟨a,ha⟩

theorem size (i : ι) (a : Fin (l i)) : (h.shape i).r a = x.n ⟨i,a⟩ := by
  simp [shape]

theorem info : Shape.Info b h.shape := by
  refine ⟨len,?_,h.cap.mono ?_⟩
  · intro κ c f e a v
    exact (draw ((Space.fin len).select e a v) x.size).congr fun i => (h.size _ _).symm
  intro i
  change extent _ (l i) ≤ _
  rw [Shape.extent_prod]
  exact le_of_eq (prod_congr rfl fun a _ => h.size i a)

def enc (i : ι) : (∀ a, X i a) ≃ (h.shape i).Coord :=
  Equiv.piCongrRight fun a => (x.id ⟨i,a⟩).trans (finCongr (h.size i a).symm)

def space : Space b (fun i => ∀ a, X i a) := h.info.space.rename h.enc

theorem select (e : c.PolyReads b f)
    {u : ∀ i a, X (f i) a} (s : c.PolyWord fun i => h.space.rank (f i) (u i))
    {a : ∀ i, Fin (l (f i))} (t : c.PolyWord fun i => (a i).val) :
    c.PolyWord fun i => x.rank ⟨f i,a i⟩ (u i (a i)) :=
  (h.info.via e).read (v:=fun i => h.enc (f i) (u i)) (a:=a) s t

theorem func {F : ∀ i a, X i a → X i a} (p : Func x x fun j => F j.1 j.2) :
    Func h.space h.space fun i u a => F i a (u a) where
  get {κ c f} e u s := by
    refine (h.info.via e).build (v:=fun i => h.enc (f i) (fun a => F (f i) a (u i a))) ?_
    intro μ d g t a v
    exact p.get ((Space.fin len).select (t.next e) a v) (fun i => u (g i) (a i))
      (h.select (t.next e) (u:=fun i => u (g i)) (a:=a) (draw t s) v)
end Table
end
end Sharp.Cyclic

/-! # Polynomial generation of a product schedule -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
variable {l : ι → ℕ} {X : ∀ i, Fin (l i) → Type}
  {len : b.PolyWord l} {x : Space (Space.fin len).scan (fun i => X i.1 i.2)}

theorem prodScalars {n : ι → ℕ} (hn : b.PolyWord n) (v : ι → ℕ → ℂ)
    (h : (b.scan n).Computes sc fun j => v j.i j.j) :
    b.Computes sc fun i => ∏ j ∈ range (n i), v i j := by
  let state (i : ι) (j : ℕ) := ∏ k ∈ range j, v i k
  refine loop (t:=sc) hn state ?_ ?_
  · exact Can.one.congr fun _ => by simp [state]
  let a := b.climbs n sc state
  have e : a.PolyReads (b.scan n) id := ⟨Can.first.pair Can.second.fst, Small.self _⟩
  have u : a.Computes sc (fun j => state j.i j.j) :=
    PolyMoves.token (t:=sc) b n b.size state
  exact (u.mul (pull e h)).congr fun _ => (prod_range_succ ..).symm

theorem prodFin (len : b.PolyWord l) (v : ∀ i, Fin (l i) → ℂ)
    (h : (Space.fin len).scan.Computes sc fun j => v j.1 j.2) :
    b.Computes sc fun i => ∏ j, v i j := by
  let u (i : ι) (k : ℕ) := if t : k < l i then v i ⟨k,t⟩ else 0
  refine (prodScalars len u ?_).congr ?_
  · let e := (Space.fin len).select (PolyReads.scan b l) (fun j => ⟨j.j,j.hj⟩) (scanIndex len)
    exact (pull e h).congr fun j => by unfold u; rw [dite_eq_left j.hj]
  intro i
  rw [← Fin.prod_univ_eq_prod_range]
  exact prod_congr rfl fun j _ => dite_eq_left j.isLt

namespace Table
variable (h : Table X x) {L : ∀ i a, Panel (X i a)}

theorem coeff {F : ∀ i a, X i a → ℂ} (p : Coeffs x fun j => F j.1 j.2) :
    Coeffs h.space fun i u => ∏ a, F i a (u a) where
  get {κ c f} e u s := by
    let y := Space.fin (draw e len)
    exact prodFin (draw e len) (fun i a => F (f i) a (u i a))
      (p.get ((Space.fin len).select (y.base.next e) Sigma.snd y.token)
        (fun j => u j.1 j.2)
        (h.select (y.base.next e) (u:=fun j => u j.1) (a:=Sigma.snd) (draw y.base s) y.token))

def axes (p : Made x fun j => L j.1 j.2) :
    Bundle (Space.fin len) (fun i a => Fin (L i a).n) :=
  ⟨fun i a => (L i a).n,fun _ _ => Equiv.refl _,
    fun e a v => draw ((Space.fin len).select e a v) p.len⟩

theorem made (p : Made x fun j => L j.1 j.2) :
    Made h.space fun i => Panel.merge (L i) ((axes (L:=L) p).sig.id i) := by
  let g := axes (L:=L) p
  refine ⟨g.sig.size,h.func (F:=fun i a => (L i a).key) p.key,
    h.func (F:=fun i a => (L i a).src) p.src,h.coeff (F:=fun i a => (L i a).coeff) p.coeff,?_⟩
  intro κ c f e u v a w
  let j (k : κ) := (g.sig.id (f k)).symm (a k)
  have r : c.PolyWord (fun k => (g.via e).sig.rank k (j k)) :=
    w.congr fun k => congrArg Fin.val ((g.sig.id (f k)).apply_symm_apply (a k)).symm
  have s := Bundle.fst (d:=g.via e) (p:=j) r
  have t := Bundle.snd (d:=g.via e) (p:=j) r
  exact p.get ((Space.fin len).select e (fun k => (j k).1) s) (fun k => u k (j k).1)
    (h.select e (u:=u) (a:=fun k => (j k).1) v s) (fun k => (j k).2) t
variable [∀ i a, Fintype (X i a)] [∀ i a, DecidableEq (X i a)]
  {M : ι → ℕ} {n : ℕ} {A : ∀ i a, Matrix (X i a) (X i a) ℂ}

theorem flow (p : Flow x (fun j => M j.1) n (fun j => A j.1 j.2)) :
    Flow h.space M n (fun i => family (A i)) := by
  induction n generalizing A with
  | zero =>
    intro i
    dsimp only
    rw [show A i = fun _ => 1 from funext fun a => p ⟨i,a⟩]
    exact family_one
  | succ n ih =>
    obtain ⟨B,L,t,u,v,eq⟩ := p
    let L' i a := L ⟨i,a⟩
    refine ⟨_,_,ih (A:=fun i a => B ⟨i,a⟩) t,h.made (L:=L') u,
      fun i => Panel.merge_good _ _ (fun a => v ⟨i,a⟩),?_⟩
    intro i
    rw [Panel.merge_mat,family_mul]
    exact congrArg family (funext fun a => eq ⟨i,a⟩)
end Table
end
end Sharp.Cyclic

/-! # Scalar powers and phases during setup -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
variable {n r : ι → ℕ} {u v : ι → ℂ}

theorem constNat (k : ℕ) : b.Computes sc fun _ => (k : ℂ) :=
  ⟨0,Can.natC k⟩

theorem natScalar (g : b.PolyWord n) : b.Computes sc fun i => (n i : ℂ) := by
  let state (_i : ι) (j : ℕ) := (j : ℂ)
  refine loop (t:=sc) g state (Can.zero.congr fun _ => Nat.cast_zero.symm) ?_
  let a := b.climbs n sc state
  have t : a.Computes sc (fun j => state j.i j.j) :=
    PolyMoves.token (t:=sc) b n b.size state
  exact (t.add Can.one).congr fun _ => (Nat.cast_succ _).symm

theorem negScalar (g : b.Computes sc u) : b.Computes sc fun i => -u i :=
  (Can.zero.sub g).congr fun _ => zero_sub _

theorem powScalar (h : b.Computes sc u) (g : b.PolyWord n) :
    b.Computes sc fun i => u i ^ n i := by
  let state (i : ι) (j : ℕ) := u i ^ j
  refine loop (t:=sc) g state (Can.one.congr fun _ => (pow_zero _).symm) ?_
  let a := b.climbs n sc state
  have e : a.PolyReads b During.i := ⟨Can.first, Small.self _⟩
  have t : a.Computes sc (fun j => state j.i j.j) :=
    PolyMoves.token (t:=sc) b n b.size state
  exact (t.mul (pull e h)).congr fun _ => (pow_succ ..).symm

theorem phaseScalar (h : b.Computes sc (fun i => knot (n i)))
    (g : b.PolyWord n) (p : ∀ i, 0 < n i) (k : b.PolyWord r) (d : ∀ i, r i ∣ n i) :
    b.Computes sc fun i => knot (r i) :=
  (powScalar h (g.div k)).congr fun i => root_factor (p i) (d i)

theorem branchScalar {P : ι → Prop} [DecidablePred P] (d : b.Decides P)
    (l : b.Computes sc u) (r : b.Computes sc v) :
    b.Computes sc fun i => if P i then u i else v i :=
  branchM d (pull (restricted _ _) l) (pull (restricted _ _) r)

theorem knot_full {n : ℕ} (p : 0 < n) : knot n ^ n = 1 :=
  (root_primitive n p n).2 dvd_rfl

theorem knot_nz {n : ℕ} (p : 0 < n) : knot n ≠ 0 := by
  intro h
  have e := knot_full p
  rw [h,zero_pow p.ne'] at e
  exact zero_ne_one e

theorem knot_mod {n : ℕ} (p : 0 < n) (j : ℕ) : knot n ^ (j%n) = knot n ^ j := by
  nth_rw 2 [← Nat.mod_add_div j n]
  rw [pow_add,pow_mul,knot_full p,one_pow,mul_one]

theorem knot_norm {n : ℕ} (p : 0 < n) : ‖knot n‖ = 1 :=
  (pow_left_inj₀ (norm_nonneg _) zero_le_one p.ne').mp
    (by rw [← norm_pow,knot_full p,norm_one,one_pow])

theorem knot_two : knot 2 = -1 := by
  have t : knot 4 ^ 2 = knot 2 := root_factor (by decide : 0 < 4) (by decide : 2 ∣ 4)
  have h : knot 4 = Complex.I := root_four
  rw [← t,h,sq,Complex.I_mul_I]
end
end Sharp.Cyclic
