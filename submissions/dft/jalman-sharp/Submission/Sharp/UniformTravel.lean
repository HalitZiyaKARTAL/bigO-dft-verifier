import Submission.Sharp.UniformAlphabet

set_option autoImplicit false

set_option maxRecDepth 7800

/-! # Entrywise ordered products by finite trajectories -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 150000

namespace Walk
variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}

def travel (A : Fin n → Matrix X X ℚ) (p : Fin (n+1) → X) :=
  ∏ i, A i (p i.castSucc) (p i.succ)

def term (A : Fin n → Matrix X X ℚ) (x y : X) (p : Fin (n+1) → X) :=
  if p 0 = x ∧ p (Fin.last n) = y then travel A p else 0
omit [Fintype X] [DecidableEq X] in
theorem tail (A : Fin (n+1) → Matrix X X ℚ) (x : X) (p : Fin (n+1) → X) :
    travel A (Fin.cons x p) = A 0 x (p 0) * travel (fun i => A i.succ) p := by
  unfold travel
  rw [Fin.prod_univ_succ]
  simp [Fin.castSucc_succ]

theorem path (A : Fin n → Matrix X X ℚ) (x y : X) :
    (∑ p, term A x y p) = (List.ofFn A).prod x y := by
  induction n generalizing x with
  | zero =>
    rw [← (Fin.consEquiv (n:=0) (fun _ => X)).sum_comp,Fintype.sum_prod_type]
    rw [sum_eq_single_of_mem x (mem_univ _)]
    · simp [term,travel,Matrix.one_apply]
    intro a _ e
    simp [term,e]
  | succ n ih =>
    rw [← (Fin.consEquiv (n:=n+1) (fun _ => X)).sum_comp,Fintype.sum_prod_type,
      List.ofFn_succ,List.prod_cons,Matrix.mul_apply]
    simp_rw [← ih,mul_sum]
    rw [sum_comm (f:=fun z p => A 0 x z * term (fun i => A i.succ) z y p),
      sum_eq_single_of_mem x (mem_univ _)]
    · apply sum_congr rfl
      intro p _
      rw [sum_eq_single_of_mem (p 0) (mem_univ _)]
      · change term A x y (Fin.cons x p) = _
        simp [term,tail,mul_ite]
      intro z _ e
      simp [term,Ne.symm e]
    intro a _ e
    simp [term,e]
omit [Fintype X] in
theorem denominator (x y : X) (p : Fin (n+1) → X) {A : Fin n → Matrix X X ℚ}
    (d : ∀ i u v, Ink (A i u v)) : Den (2^n) (term A x y p) := by
  unfold term
  split
  · let F i := A i (p i.castSucc) (p i.succ)
    have e : ∀ s : Finset (Fin n), Den (2^s.card) (∏ i ∈ s, F i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [prod_empty];exact Den.one _
      | insert i s ne ih =>
        rw [card_insert_of_notMem ne,pow_succ',prod_insert ne]
        obtain ⟨z,v⟩ := d i (p i.castSucc) (p i.succ)
        exact Den.mul (show Den 2 (F i) from by unfold F; rw [← v]; exact TinySearch.digit_den z) ih
    simpa [F,travel] using e univ
  exact Den.zero _
end Walk
end
end Sharp.Uniform

/-! # The setup algorithm for an ordered product on a small control space -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 140000

namespace Walk
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {x : Space b X} {n : ι → ℕ} {A : Matrices (fun i => Fin (n i)) X}

structure Valid (x : Space b X) (n : ι → ℕ)
    (A : Matrices (fun i => Fin (n i)) X) : Prop where
  len : b.PolyWord n
  radix : Small b.size (fun i => 4^n i)
  space : Small b.size (fun i => x.n i^(n i+1))
  ink : ∀ i j u v, Ink (A i j u v)
  coeff : Entry (x.via (Space.fin len).base) (x.via (Space.fin len).base) (fun j => A j.1 j.2)

namespace Valid
variable (a : Valid x n A)

include a in
omit [(i : ι) → Fintype (X i)] [(i : ι) → DecidableEq (X i)] in
theorem via (e : c.PolyReads b f) :
    Valid (x.via e) (fun j => n (f j)) (fun j => A (f j)) := by
  let y := Space.fin (draw e a.len)
  let r := (Space.fin a.len).select (y.base.next e) Sigma.snd y.token
  exact ⟨draw e a.len,(a.radix.reindex _).trans e.size,(a.space.reindex _).trans e.size,
    fun _ => a.ink _,a.coeff.via r⟩

abbrev edges := Space.fin a.len
abbrev points := Space.fin (a.len.add (.wc 1))
abbrev paths := a.points.arr x a.space
omit [(i : ι) → Fintype (X i)] [(i : ι) → DecidableEq (X i)] in
theorem read {p : ∀ i, Fin (n i+1) → X i} (h : b.PolyWord fun i => a.paths.rank i (p i))
    {j : ∀ i, Fin (n i+1)} (s : b.PolyWord fun i => (j i).val) :
    b.PolyWord fun i => x.rank i (p i (j i)) :=
  Space.read (x:=a.points) (y:=x) (cap:=a.space) (u:=j) (v:=p) h s
omit [∀ i, DecidableEq (X i)] [∀ i, Fintype (X i)] in
theorem along {p : ∀ i, Fin (n i+1) → X i} (h : b.PolyWord fun i => a.paths.rank i (p i)) :
    Weight b (fun i => travel (A i) (p i)) := by
  let y := a.edges
  let r := a.via y.base
  have l := r.read (p:=fun j => p j.1) (draw y.base h) (j:=fun j => j.2.castSucc) y.token
  have v := r.read (p:=fun j => p j.1) (draw y.base h) (j:=fun j => j.2.succ) (y.token.add (.wc 1))
  exact Weight.prodInk (u:=fun i j => A i j (p i j.castSucc) (p i j.succ))
    y (a.coeff.get (PolyReads.along y.scan id) _ _ l v) (fun _ _ => a.ink ..) a.radix
omit [∀ i, Fintype (X i)] in
theorem value {p : ∀ i, Fin (n i+1) → X i} (h : b.PolyWord fun i => a.paths.rank i (p i))
    {u v : ∀ i, X i} (l : b.PolyWord fun i => x.rank i (u i))
    (r : b.PolyWord fun i => x.rank i (v i)) :
    Weight b (fun i => term (A i) (u i) (v i) (p i)) := by
  have start := a.read (p:=p) h (j:=fun _ => 0) (.wc 0)
  have stop := a.read (p:=p) h (j:=fun _ => Fin.last _) a.len
  exact Weight.branch ((Space.eq (x:=x) start l).both (Space.eq (x:=x) stop r)) (a.along h) Weight.zero
include a in
theorem entry : Entry x x (fun i => (List.ofFn (A i)).prod) := by
  constructor
  intro κ c f e u v l r
  let q := a.via e
  let y := q.paths
  have z := (q.via y.base).value (p:=Sigma.snd) y.token
    (u:=fun j => u j.1) (v:=fun j => v j.1) (draw y.base l) (draw y.base r)
  have den := powerPoly (.wc 2) q.len
    (q.radix.mono fun _ => Nat.pow_le_pow_left (by decide) _)
  exact (Weight.sum (v:=fun i => term (A (f i)) (u i) (v i)) y z den
    (fun _ => Nat.two_pow_pos _) (fun i p => denominator _ _ p (q.ink i))).congr
      fun _ => path _ _ _
end Valid
end Walk
end
end Sharp.Uniform
