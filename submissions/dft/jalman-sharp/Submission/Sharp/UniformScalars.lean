import Submission.Sharp.UniformPredicate
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

/-! # Rational constants with polynomial setup arithmetic

Support tests use integer arithmetic and never inspect a complex input.
A fraction need not be in lowest terms. The denominator is positive.
-/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Sharp.Ram (Fraction FractionWords)
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ}
    {f : κ → ι} {P : ι → Prop} {u v : ι → ℚ}

def Weight (b : Bench mode ι) (u : ι → ℚ) :=
  ∃ r : ι → Fraction, FractionWords b r ∧ ∀ i, 0 < (r i).2 ∧ (r i).val = u i

namespace Weight

theorem via (h : Weight b u) (e : c.PolyReads b f) : Weight c (fun i => u (f i)) := by
  obtain ⟨r,p,q⟩ := h
  exact ⟨fun i => r (f i),⟨⟨draw e p.pair.pos,draw e p.pair.neg⟩,draw e p.den⟩,fun i => q _⟩

theorem congr (h : Weight b u) (e : ∀ i, u i = v i) : Weight b v := (funext e : u = v) ▸ h

theorem scalar (h : Weight b u) : b.Computes sc (fun i => (u i : ℂ)) := by
  obtain ⟨r,p,q⟩ := h
  exact (Ram.polyFraction p (fun i => (q i).1)).congr fun i => by rw [(q i).2]

theorem cases (t : b.Decides P)
    (l : Weight (b.onlyWhere P) (fun i => u i.val))
    (r : Weight (b.onlyWhere fun i => ¬P i) (fun i => u i.val)) :
    Weight b u := by
  classical
  obtain ⟨a,p,d⟩ := l
  obtain ⟨s,q,e⟩ := r
  let v i := if h : P i then a ⟨i,h⟩ else s ⟨i,h⟩
  have get (z : Fraction → ℕ)
      (l : (b.onlyWhere P).PolyWord fun i => z (a i))
      (r : (b.onlyWhere fun i => ¬P i).PolyWord fun i => z (s i)) :
      b.PolyWord fun i => z (v i) :=
    casesN t (l.congr fun i => by simp [v,i.property]) (r.congr fun i => by simp [v,i.property])
  refine ⟨v,⟨⟨get (·.1.1) p.pair.pos q.pair.pos,get (·.1.2) p.pair.neg q.pair.neg⟩,
    get (·.2) p.den q.den⟩,?_⟩
  intro i
  unfold v
  split
  next h => exact d ⟨i,h⟩
  next h => exact e ⟨i,h⟩

theorem branch [DecidablePred P] (t : b.Decides P) (h : Weight b u) (j : Weight b v) :
    Weight b (fun i => if P i then u i else v i) :=
  cases t ((h.via (restricted b P)).congr fun i => (ite_eq_left i.property).symm)
    ((j.via (restricted b _)).congr fun i => (ite_eq_right i.property).symm)

theorem pair {p q d : ι → ℕ} (a : b.PolyWord p) (v : b.PolyWord q) (s : b.PolyWord d)
    (pos : ∀ i, 0 < d i) : Weight b (fun i => ((p i:ℚ) - q i) / d i) :=
  ⟨fun i => ((p i,q i),d i),⟨⟨a,v⟩,s⟩,fun i => ⟨pos i,rfl⟩⟩

theorem nat {n} (a : b.PolyWord n) : Weight b (fun i => (n i : ℚ)) :=
  (pair a (.wc 0) (.wc 1) (fun _ => by decide)).congr fun i => by simp

theorem zero : Weight b (fun _ => 0) := (nat (.wc 0)).congr fun _ => by simp

theorem one : Weight b (fun _ => 1) := (nat (.wc 1)).congr fun _ => by simp

theorem neg (h : Weight b u) : Weight b (fun i => -u i) := by
  obtain ⟨x,p,d⟩ := h
  exact (pair p.pair.neg p.pair.pos p.den (fun i => (d i).1)).congr fun i => by
    rw [← (d i).2, Fraction.val,← neg_div,neg_sub]

theorem add (h : Weight b u) (j : Weight b v) : Weight b (fun i => u i + v i) := by
  obtain ⟨x,p,d⟩ := h
  obtain ⟨y,q,e⟩ := j
  have sum := (p.pair.smul q.den).add (q.pair.smul p.den)
  refine (pair sum.pos sum.neg (p.den.mul q.den)
    (fun i => Nat.mul_pos (d i).1 (e i).1)).congr ?_
  intro i
  rw [← (d i).2,← (e i).2]
  have u0 : ((x i).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (d i).1.ne'
  have v0 : ((y i).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (e i).1.ne'
  simp only [Fraction.val,Ram.plus,Ram.scale,Nat.cast_mul,Nat.cast_add]
  field_simp
  ring

theorem sub (h : Weight b u) (j : Weight b v) : Weight b (fun i => u i - v i) :=
  (h.add j.neg).congr fun _i => (sub_eq_add_neg ..).symm

theorem mul (h : Weight b u) (j : Weight b v) : Weight b (fun i => u i * v i) := by
  obtain ⟨x,p,d⟩ := h
  obtain ⟨y,q,e⟩ := j
  have prod := p.pair.mul q.pair
  refine (pair prod.pos prod.neg (p.den.mul q.den)
    (fun i => Nat.mul_pos (d i).1 (e i).1)).congr ?_
  intro i
  rw [← (d i).2,← (e i).2]
  simp only [Fraction.val,Ram.times,Nat.cast_mul,Nat.cast_add,div_mul_div_comm]
  ring

theorem isZero (h : Weight b u) : b.Decides fun i => u i = 0 := by
  obtain ⟨x,p,d⟩ := h
  refine (Decides.eq p.pair.pos p.pair.neg).of_iff ?_
  intro i
  rw [← (d i).2,Fraction.val,div_eq_zero_iff,sub_eq_zero]
  simp [(d i).1.ne']

theorem eq (h : Weight b u) (j : Weight b v) : b.Decides fun i => u i = v i :=
  (h.sub j).isZero.of_iff fun _ => sub_eq_zero.symm
end Weight
end
end Sharp.Uniform

/-! # Summing rational data with a common denominator

No rational reduction algorithm is required. Once an integer is known
to clear every denominator, the two nonnegative parts can be divided
separately. Their remainders agree, hence the discarded terms cancel.
-/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Sharp.Ram (Fraction)
open Finset
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

def Den (D : ℕ) (r : ℚ) := ∃ p q : ℕ, D*r = (p:ℚ)-q

namespace Den
variable {D E : ℕ} {r s : ℚ}

theorem zero (D : ℕ) : Den D 0 := ⟨0,0,by simp⟩

theorem one (D : ℕ) : Den D 1 := ⟨D,0,by simp⟩

theorem add (h : Den D r) (g : Den D s) : Den D (r+s) := by
  obtain ⟨p,q,t⟩ := h
  obtain ⟨a,b,u⟩ := g
  refine ⟨p+a,q+b,?_⟩
  rw [mul_add,t,u,Nat.cast_add,Nat.cast_add]
  ring

theorem neg (h : Den D r) : Den D (-r) := by
  obtain ⟨p,q,t⟩ := h
  exact ⟨q,p,by rw [mul_neg,t,neg_sub]⟩

theorem mul (h : Den D r) (g : Den E s) : Den (D*E) (r*s) := by
  obtain ⟨p,q,t⟩ := h
  obtain ⟨a,b,u⟩ := g
  refine ⟨p*a+q*b,p*b+q*a,?_⟩
  rw [Nat.cast_mul,mul_mul_mul_comm,t,u]
  push_cast
  ring

theorem sum {X : Type} (S : Finset X) (a : X → ℚ) (h : ∀ i ∈ S, Den D (a i)) :
    Den D (∑ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero _
  | @insert i T p ih =>
    rw [sum_insert p]
    exact (h _ (mem_insert_self ..)).add (ih fun _ hu => h _ (mem_insert_of_mem hu))

theorem divide {x y d : ℕ} (pos : 0 < d) (h : Den 1 (((x:ℚ)-y)/d)) :
    ((x:ℚ)-y)/d = ((x/d:ℕ):ℚ) - (y/d:ℕ) := by
  obtain ⟨p,q,h⟩ := h
  rw [Nat.cast_one,one_mul] at h
  have nz : (d:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  have e : x+d*q = y+d*p := by
    apply Nat.cast_injective (R:=ℚ)
    push_cast
    have e := (div_eq_iff nz).mp h
    linear_combination e
  have t := congrArg (· / d) e
  rw [Nat.add_mul_div_left _ _ pos,Nat.add_mul_div_left _ _ pos] at t
  have c := congrArg (fun n : ℕ => (n:ℚ)) t
  simp only [Nat.cast_add] at c
  rw [h]
  linear_combination -c

theorem clear {x : Fraction} (p : 0 < x.2) (h : Den D x.val) :
    D*x.val = ((D*x.1.1/x.2:ℕ):ℚ) - (D*x.1.2/x.2:ℕ) := by
  have eq : D*x.val = (((D*x.1.1:ℕ):ℚ) - (D*x.1.2:ℕ)) / x.2 := by
    simp [Fraction.val,mul_sub,← mul_div_assoc]
  rw [eq]
  apply divide p
  obtain ⟨u,v,e⟩ := h
  exact ⟨u,v,by rw [Nat.cast_one,one_mul,← eq,e]⟩
end Den

namespace Weight
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
    {X : ι → Type} [∀ i, Fintype (X i)] {x : Space b X} {D : ι → ℕ}
    {v : ∀ i, X i → ℚ}

theorem sum (x : Space b X) (h : Weight x.scan (fun j => v j.1 j.2))
    (hd : b.PolyWord D) (pos : ∀ i, 0 < D i) (den : ∀ i u, Den (D i) (v i u)) :
    Weight b (fun i => ∑ u, v i u) := by
  obtain ⟨r,p,g⟩ := h
  let a i u := D i * (r ⟨i,u⟩).1.1 / (r ⟨i,u⟩).2
  let c i u := D i * (r ⟨i,u⟩).1.2 / (r ⟨i,u⟩).2
  have hD := draw x.base hd
  have L := x.sum (v:=a) ((hD.mul p.pair.pos).div p.den)
  have R := x.sum (v:=c) ((hD.mul p.pair.neg).div p.den)
  refine (pair L R hd pos).congr ?_
  intro i
  have nz : (D i:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pos i).ne'
  rw [div_eq_iff nz,mul_comm _ (D i:ℚ),mul_sum,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro u _
  have eq : (r ⟨i,u⟩).val = v i u := (g _).2
  rw [← eq]
  exact (Den.clear (g _).1 (eq.symm ▸ den i u)).symm
end Weight
end
end Sharp.Uniform

/-! # Computing coefficients and supports of rational matrices -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 6000

abbrev Mat {ι : Type} (X Y : ι → Type) := ∀ i, Matrix (X i) (Y i) ℚ
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ}
    {X Y Z W : ι → Type} {x : Space b X} {y : Space b Y} {z : Space b Z} {w : Space b W}
    {f : κ → ι} {A B : Mat X Y}

structure Entry (x : Space b X) (y : Space b Y) (A : Mat X Y) : Prop where
  get : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
    ∀ u : ∀ j, X (f j), ∀ v : ∀ j, Y (f j), c.PolyWord (fun j => x.rank (f j) (u j)) →
      c.PolyWord (fun j => y.rank (f j) (v j)) → Weight c (fun j => A (f j) (u j) (v j))

namespace Entry

theorem via (h : Entry x y A) (e : c.PolyReads b f) :
    Entry (x.via e) (y.via e) (fun j => A (f j)) :=
  ⟨fun t => h.get (t.next e)⟩

theorem congr (h : Entry x y A) (e : ∀ i, A i = B i) : Entry x y B :=
  (funext e : A = B) ▸ h

theorem zero : Entry x y (fun _ => 0) := ⟨fun _ _ _ _ _ => Weight.zero⟩

theorem one [∀ i, DecidableEq (X i)] : Entry x x (fun _ => 1) := by
  constructor
  intro κ c f e u v a l
  exact (Weight.branch (Space.eq (x:=x.via e) a l) Weight.one Weight.zero).congr fun i =>
    (Matrix.one_apply ..).symm

theorem transpose (h : Entry x y A) : Entry y x (fun i => (A i).transpose) :=
  ⟨fun e u v a l => h.get e v u l a⟩

theorem submatrix {F : ∀ i, Z i → X i} {G : ∀ i, W i → Y i}
    (h : Entry x y A) (r : Func z x F) (s : Func w y G) :
    Entry z w (fun i => (A i).submatrix (F i) (G i)) :=
  ⟨fun e u v a l => h.get e _ _ (r.get e u a) (s.get e v l)⟩

theorem kron {M : Mat Z W} (h : Entry x y A) (g : Entry z w M) :
    Entry (x.prod z) (y.prod w) (fun i => A i ⊗ₖ M i) := by
  constructor
  intro κ c f e u v a l
  exact (h.get e (fun j => (u j).1) (fun j => (v j).1)
    (Space.fst (x:=x.via e) (y:=z.via e) a)
    (Space.fst (x:=y.via e) (y:=w.via e) l)).mul
    (g.get e (fun j => (u j).2) (fun j => (v j).2)
      (Space.snd (x:=x.via e) (y:=z.via e) a)
      (Space.snd (x:=y.via e) (y:=w.via e) l))

theorem mul [∀ i, Fintype (Y i)] {M : Mat Y Z} {D : ι → ℕ}
    (h : Entry x y A) (g : Entry y z M) (d : b.PolyWord D) (pos : ∀ i, 0 < D i)
    (den : ∀ i u v k, Den (D i) (A i u k * M i k v)) :
    Entry x z (fun i => A i * M i) := by
  constructor
  intro κ c f e u v a l
  let t := (y.via e).base
  have k := (y.via e).token
  refine (Weight.sum (y.via e) (v:=fun j p => A (f j) (u j) p * M (f j) p (v j))
    ?_ (draw e d) (fun j => pos _) (fun _ _ => den ..)).congr fun j => (Matrix.mul_apply ..).symm
  exact (h.get (t.next e) _ _ (draw t a) k).mul (g.get (t.next e) _ _ k (draw t l))
end Entry
end
end Sharp.Uniform

/-! # Uniform scalar operations and pointwise linear combinations -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
  {X Y : ι → Type} {x : Space b X} {y : Space b Y} {d : ι → ℕ}

theorem Does.linearCell {u v : ∀ i, X i} {a r : ι → ℂ}
    (ha : b.Computes sc a) (hr : b.Computes sc r)
    (hu : b.PolyWord fun i => x.rank i (u i)) (hv : b.PolyWord fun i => x.rank i (v i)) :
    Does x Space.unit d (fun i z _ => a i * z (u i) + r i * z (v i)) (fun _ => 1) := by
  let h i := Head.linear (a i) (r i)
  let l i (t : ℕ) := some (if t = 0 then u i else v i)
  let q i := Plan.call (h i) (l i)
  have g : Gen b x.rank (finRank fun i => (h i).outputs) q := by
    refine Gen.call (GenHead.linear ha hr) l ?_
    intro κ c f e j t _
    have flag := Decides.eq t (.wc 0)
    refine Mark.input (u:=fun k => if j k = 0 then u (f k) else v (f k))
      ((iteN flag (draw e hu) (draw e hv)).congr ?_)
    intro k
    split <;> rfl
  let pick (i : ι) (_ : Unit) : Fin (h i).outputs := ⟨0,by simp [h,Head.outputs]⟩
  refine ⟨_,g.post pick (fun _ _ _ => .wc 0),fun i => ⟨?_,?_,?_⟩⟩
  · funext z _
    simp [q,h,l,Head.act]
  · exact (Plan.call_within (show (h i).Within (d i) from trivial) _).post _
  · unfold q; rw [Plan.post_price,Plan.call_price]
    exact le_rfl

theorem Does.linear [∀ i, Fintype (Y i)] {u v : ∀ i, Y i → X i} {a r : ∀ i, Y i → ℂ}
    (ha : y.scan.Computes sc fun j => a j.1 j.2)
    (hr : y.scan.Computes sc fun j => r j.1 j.2)
    (hu : Func y x u) (hv : Func y x v) :
    Does x y d (fun i z t => a i t * z (u i t) + r i t * z (v i t)) y.n := by
  refine (Does.collect (W:=fun _ _ => 1) ?_).mono (fun i => ?_)
  · exact Does.linearCell ha hr (hu.get y.base _ y.token) (hv.get y.base _ y.token)
  · simp [y.card i]

theorem Does.diag [∀ i, Fintype (Y i)] {u : ∀ i, Y i → X i} {a : ∀ i, Y i → ℂ}
    (ha : y.scan.Computes sc fun j => a j.1 j.2) (hu : Func y x u) :
    Does x y d (fun i z t => a i t * z (u i t)) y.n := by
  exact (Does.linear (r:=fun _ _ => 0) ha Can.zero hu hu).congr fun i => by simp
end
end Sharp.Uniform

/-! # Serial composition and conditional choice of programs -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 6500
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
  {X Y : ι → Type} {x : Space b X} {y : Space b Y} {d W : ι → ℕ} {P : ι → Prop}

theorem Gen.cases {q : ∀ i, Plan (X i) (Y i)} {x : Rank X} {y : Rank Y}
    (t : b.Decides P)
    (l : Gen (b.onlyWhere P) (x.via Subtype.val) (y.via Subtype.val) (fun i => q i.val))
    (r : Gen (b.onlyWhere fun i => ¬P i) (x.via Subtype.val) (y.via Subtype.val)
      (fun i => q i.val)) : Gen b x y q := by
  refine ⟨casesN t l.len r.len,?_,?_⟩
  · intro κ c f e j v p
    exact GenBox.cases (decidesVia t e)
      (l.box (restrictMap e P) _ (draw (restricted c _) v) (fun i => p i.val))
      (r.box (restrictMap e (fun i => ¬P i)) _ (draw (restricted c _) v) (fun i => p i.val))
  · intro κ c f e u v
    exact Mark.cases (decidesVia t e)
      (l.read (restrictMap e P) (fun i => u i.val) (draw (restricted c _) v))
      (r.read (restrictMap e (fun i => ¬P i)) (fun i => u i.val) (draw (restricted c _) v))

theorem Does.cases {T : Transform X Y} (t : b.Decides P)
    (l : Does (x.via (restricted b P)) (y.via (restricted b P)) (fun i => d i.val)
      (fun i => T i.val) (fun i => W i.val))
    (r : Does (x.via (restricted b fun i => ¬P i)) (y.via (restricted b fun i => ¬P i))
      (fun i => d i.val) (fun i => T i.val) (fun i => W i.val)) :
    Does x y d T W := by
  classical
  obtain ⟨u,g,m⟩ := l
  obtain ⟨v,h,n⟩ := r
  let q (i : ι) : Plan (X i) (Y i) := if p : P i then u ⟨i,p⟩ else v ⟨i,p⟩
  refine ⟨q,Gen.cases t (g.congr fun i => by simp [q,i.property])
    (h.congr fun i => by simp [q,i.property]),?_⟩
  intro i
  unfold q
  split
  next p => exact m ⟨i,p⟩
  next p => exact n ⟨i,p⟩

theorem Does.repeat {n : ι → ℕ} (hn : b.PolyWord n)
    (e : ∀ i, ℕ → Transfer (X i) (X i))
    (A : ∀ i, Fin (n i) → Transfer (X i) (X i))
    (W : ∀ i, Fin (n i) → ℕ)
    (start : ∀ i, e i 0 = _root_.id)
    (step : ∀ i, ∀ j : Fin (n i), e i (j.val+1) = A i j ∘ e i j)
    (h : Does (x.via (Space.fin hn).base) (x.via (Space.fin hn).base)
      (fun j => d j.1) (fun j => A j.1 j.2) (fun j => W j.1 j.2)) :
    Does x x d (fun i => e i (n i)) (fun i => ∑ j, W i j) := by
  obtain ⟨q,g,t⟩ := h
  let r i (j : Fin (n i)) := q ⟨i,j⟩
  have stages : Stages x r :=
    ⟨hn,fun a j v => g.via ((Space.fin hn).select a j v)⟩
  refine ⟨_,stages.gen,fun i => ⟨?_,Plan.Within.series (fun j => (t ⟨i,j⟩).2.1),?_⟩⟩
  · suffices ∀ k, k ≤ n i → (Plan.first (r i) k).eval = e i k from this _ le_rfl
    intro k
    induction k with
    | zero => intro _; rw [start]; funext v; exact Plan.first_initial _ _
    | succ k ih =>
      intro hk
      let j : Fin (n i) := ⟨k,hk⟩
      funext v
      rw [step i j,Plan.first_step _ _ j,ih (Nat.le_of_succ_le hk)]
      exact congrFun (t ⟨i,j⟩).1 _
  · rw [Plan.series_price]
    exact Finset.sum_le_sum fun j _ => (t ⟨i,j⟩).2.2
end
end Sharp.Uniform

/-! # Parallel programs and addition -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
    {X Y I : ι → Type} {x : Space b X} {y : Space b Y} {g : Space b I}
    {d V W : ι → ℕ} {T U : Transform X Y}

def Bundle.const (g : Space b I) (y : Space b Y) : Bundle g (fun i _ => Y i) :=
  ⟨fun i _ => y.n i,fun i _ => y.id i,fun e _ _ => draw e y.size⟩

theorem Does.stack [∀ i, Fintype (I i)] {A : ∀ i, I i → Transfer (X i) (Y i)}
    {L : ∀ i, I i → ℕ}
    (h : Does (x.via g.base) (y.via g.base) (fun j => d j.1) (fun j => A j.1 j.2)
      (fun j => L j.1 j.2)) :
    Does x (g.prod y) d (fun i v p => A i p.1 v p.2) (fun i => ∑ t, L i t) := by
  let a := Bundle.const g y
  have r := Does.together (x:=x) (a:=a) (d:=d) (T:=A) (W:=L) h
  have m : Func (g.prod y) a.sig (fun _ p => ⟨p.1,p.2⟩) := by
    constructor
    intro κ c f e u v
    have l := Space.fst (x:=g.via e) (y:=y.via e) (a:=u) v
    have t := Space.snd (x:=g.via e) (y:=y.via e) (a:=u) v
    exact Bundle.pair (d:=a.via e) (v:=fun j => (u j).2) l t
  exact r.post m

theorem Does.zip (p : Does x y d T W) (q : Does x y d U V) :
    Does x ((Space.fixed Bool).prod y) d
      (fun i v z => if z.1 then U i v z.2 else T i v z.2)
      (fun i => W i + V i) := by
  let g : Space b (fun _ => Bool) := Space.fixed Bool
  let a i (k : Bool) := if k then U i else T i
  let l i (k : Bool) := if k then V i else W i
  let P (j : Σ _ : ι, Bool) := j.2 = true
  have test : g.scan.Decides P :=
    Space.eq (x:=g.via g.base) (u:=Sigma.snd) (u':=fun _ => true) g.token
      (.wc ((Fintype.equivFin Bool) true).val)
  have run : Does (x.via g.base) (y.via g.base) (fun j => d j.1)
      (fun j => a j.1 j.2) (fun j => l j.1 j.2) := by
    refine Does.cases test ?_ ?_
    · let e := (restricted g.scan P).next g.base
      refine ((q.via e).mono ?_).congr ?_
      · intro i; exact (ite_eq_left (show i.val.2 = true from i.property)).ge
      · intro i; exact (ite_eq_left (show i.val.2 = true from i.property)).symm
    · let e := (restricted g.scan (fun i => ¬P i)).next g.base
      refine ((p.via e).mono ?_).congr ?_
      · intro i; exact (ite_eq_right (show ¬i.val.2 = true from i.property)).ge
      · intro i; exact (ite_eq_right (show ¬i.val.2 = true from i.property)).symm
  refine ((Does.stack (g:=g) (x:=x) (y:=y) (d:=d) (A:=a) (L:=l) run).mono ?_).congr ?_
  · intro i; simp [l,add_comm]
  · intro i; funext v z; simp [a]; cases z.1 <;> rfl

theorem Does.mix [∀ i, Fintype (Y i)] (p : Does x y d T W) (q : Does x y d U V)
    {a r : ∀ i, Y i → ℂ} (ha : y.scan.Computes sc fun j => a j.1 j.2)
    (hr : y.scan.Computes sc fun j => r j.1 j.2) :
    Does x y d (fun i v j => a i j * T i v j + r i j * U i v j)
      (fun i => W i + V i + y.n i) := by
  let g : Space b (fun _ => Bool) := Space.fixed Bool
  have f (k : Bool) : Func y (g.prod y) (fun _ z => (k,z)) :=
    Func.pair (z:=y) (H:=fun _ => _root_.id) (y:=g) (F:=fun _ _ => k)
      ⟨fun _ _ _ => .wc ((Fintype.equivFin Bool) k).val⟩ (Func.id y)
  exact (p.zip q).seq (Does.linear ha hr (f false) (f true))

theorem Does.add [∀ i, Fintype (Y i)] (p : Does x y d T W) (q : Does x y d U V) :
    Does x y d (fun i v j => T i v j + U i v j) (fun i => W i+V i+y.n i) := by
  exact (p.mix q (a:=fun _ _ => 1) (r:=fun _ _ => 1) Can.one Can.one).congr
    fun i => by simp
end
end Sharp.Uniform

/-! # Realizing rational matrix identities with uniform arrays -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open scoped Kronecker
open Finset
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
section
variable {X Y Z : Type} [Fintype Y]

def act (A : Matrix X Y ℚ) : Transfer Y X := fun v i => ∑ j, (A i j:ℂ)*v j

@[simp] theorem act_zero : act (0 : Matrix X Y ℚ) = fun _ _ => 0 := by
  funext v i; simp [act]

theorem act_mul [Fintype Z] (A : Matrix X Y ℚ) (B : Matrix Y Z ℚ) :
    act (A*B) = act A ∘ act B := by
  funext v i
  simp only [act,Function.comp_apply,Matrix.mul_apply,Rat.cast_sum,Rat.cast_mul,
    sum_mul,mul_sum,mul_assoc]
  exact sum_comm

theorem act_mix (A B : Matrix X Y ℚ) (a r : ℚ) :
    act (a • A+r • B) = fun v j => (a:ℂ)*act A v j + (r:ℂ)*act B v j := by
  funext v i
  simp only [act,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Rat.cast_add,Rat.cast_mul,
    mul_sum,add_mul,sum_add_distrib,mul_assoc]

theorem act_kron [Fintype X] [DecidableEq X] (A : Matrix Z Y ℚ) :
    act ((1 : Matrix X X ℚ) ⊗ₖ A) = fun v i => act A (fun y => v (i.1,y)) i.2 := by
  funext v i
  rw [act,Fintype.sum_prod_type,sum_eq_single i.1]
  · simp [act]
  · intro j _ h; simp [Ne.symm h]
  · simp

theorem act_perm [Fintype Z] {W : Type}
    (A : Matrix X Y ℚ) (r : W → X) (s : Z ≃ Y) :
    act (A.submatrix r s) = fun v i => act A (v ∘ s.symm) (r i) := by
  funext v i
  simp only [act,Matrix.submatrix_apply]
  rw [← Equiv.sum_comp s (fun j => (A (r i) j:ℂ)*(v ∘ s.symm) j)]
  simp
end

variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {X Y Z I : ι → Type}
    {x : Space b X} {y : Space b Y} {z : Space b Z} {t : Space b I} {f : κ → ι} {d W V : ι → ℕ}
    {A B : Mat X Y}

def Work (x : Space b X) (y : Space b Y) (d : ι → ℕ) [∀ i, Fintype (Y i)]
    (A : Mat X Y) (W : ι → ℕ) := Does y x d (fun i => act (A i)) W

namespace Work
variable [∀ i, Fintype (Y i)]

theorem via (h : Work x y d A W) (e : c.PolyReads b f) :
    Work (x.via e) (y.via e) (d ∘ f) (fun j => A (f j)) (W ∘ f) :=
  Does.via h e

theorem congr (h : Work x y d A W) (eq : ∀ i, A i = B i) :
    Work x y d B W := (funext eq : A = B) ▸ h

theorem mono (h : Work x y d A W) (le : ∀ i, W i ≤ V i) : Work x y d A V :=
  Does.mono h le

theorem zero : Work x y d (fun _ => 0) W :=
  (Does.zero y x).congr fun _ => act_zero.symm

theorem mul [∀ i, Fintype (Z i)] {M : Mat Y Z}
    (h : Work x y d A W) (g : Work y z d M V) :
    Work x z d (fun i => A i * M i) (fun i => W i+V i) :=
  ((Does.seq g h).congr fun _ => (act_mul ..).symm).mono fun _ => Nat.add_comm .. |>.le

theorem perm [∀ i, Fintype (I i)] {r : ∀ i, Z i → X i} {s : ∀ i, I i ≃ Y i}
    (h : Work x y d A W) (hr : Func z x r) (hs : Func t y (fun i => s i)) :
    Work z t d (fun i => (A i).submatrix (r i) (s i)) W :=
  ((Does.pre h hs.inv).post hr).congr fun _ => (act_perm ..).symm
variable [∀ i, Fintype (X i)]

theorem mix (h : Work x y d A W) (g : Work x y d B V)
    {a r : ι → ℚ} (ha : Weight b a) (hr : Weight b r) :
    Work x y d (fun i => a i • A i+r i • B i) (fun i => W i+V i+x.n i) :=
  (Does.mix h g (a:=fun i _ => (a i:ℂ)) (r:=fun i _ => (r i:ℂ))
    (pull x.base ha.scalar) (pull x.base hr.scalar)).congr fun _ => (act_mix ..).symm

theorem add (h : Work x y d A W) (g : Work x y d B V) :
    Work x y d (fun i => A i+B i) (fun i => W i+V i+x.n i) :=
  (h.mix g Weight.one Weight.one).congr fun _ => by simp

theorem sub (h : Work x y d A W) (g : Work x y d B V) :
    Work x y d (fun i => A i-B i) (fun i => W i+V i+x.n i) :=
  (h.mix g Weight.one Weight.one.neg).congr fun _ => by simp [sub_eq_add_neg]

theorem smul (h : Work x y d A W) {a : ι → ℚ} (ha : Weight b a) :
    Work x y d (fun i => a i • A i) (fun i => W i+x.n i) := by
  exact ((h.mix (zero (W:=fun _ => 0)) ha Weight.zero).congr fun i =>
    by simp).mono fun _ => by simp
end Work
end
end Sharp.Uniform

/-! # Diagonal matrices and sums of setup scalars -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 5500
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {n d : ι → ℕ}

theorem sumScalars (hn : b.PolyWord n) (x : ι → ℕ → ℂ)
    (h : (b.scan n).Computes sc fun j => x j.i j.j) :
    b.Computes sc fun i => ∑ j ∈ range (n i), x i j := by
  let state (i : ι) (j : ℕ) := ∑ k ∈ range j, x i k
  refine loop (t:=sc) hn state ?_ ?_
  · exact Can.zero.congr fun _ => by simp [state]
  let a := b.climbs n sc state
  have e : a.PolyReads (b.scan n) id := ⟨Can.first.pair Can.second.fst, Small.self _⟩
  have v : a.Computes sc (fun j => state j.i j.j) :=
    PolyMoves.token (t:=sc) b n b.size state
  exact (v.add (pull e h)).congr fun _ => (sum_range_succ ..).symm
variable {X : ι → Type} [∀ i, Fintype (X i)] {x : Space b X}

theorem Space.sumScalar (x : Space b X) {v : ∀ i, X i → ℂ}
    (h : x.scan.Computes sc fun j => v j.1 j.2) :
    b.Computes sc fun i => ∑ u, v i u := by
  let e := PolyReads.scan b x.n
  let u (j : During x.n) := (x.id j.i).symm ⟨j.j,j.hj⟩
  have m := x.select e u ((scanIndex x.size).congr fun i => by simp [u,Space.rank])
  let f i (k : ℕ) := if p : k < x.n i then v i ((x.id i).symm ⟨k,p⟩) else 0
  refine (sumScalars x.size f ?_).congr ?_
  · exact (pull m h).congr fun j => by unfold f; rw [dite_eq_left j.hj]
  · intro i
    rw [← Fin.sum_univ_eq_sum_range,← Equiv.sum_comp (x.id i).symm (v i)]
    exact sum_congr rfl fun j _ => dite_eq_left j.isLt

theorem act_diag {X : Type} [Fintype X] [DecidableEq X] (v : X → ℚ) :
    act (Matrix.diagonal v) = fun u i => (v i:ℂ)*u i := by
  funext u i
  rw [act,sum_eq_single i]
  · simp
  · intro j _ h
    simp [Matrix.diagonal,Ne.symm h]
  · simp

theorem Work.diag [∀ i, DecidableEq (X i)] {v : ∀ i, X i → ℚ}
    (h : x.scan.Computes sc fun j => (v j.1 j.2:ℂ)) :
    Work x x d (fun i => Matrix.diagonal (v i)) x.n :=
  (Does.diag (a:=fun i u => (v i u:ℂ)) h (Func.id x)).congr fun _ => (act_diag _).symm
end
end Sharp.Uniform
