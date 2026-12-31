import Submission.Sharp.ActionGraph
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Perm

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

/-! # Selecting and tagging the nonzero codewords -/
namespace Sharp
open Finset
noncomputable section
namespace Sampling
variable {l b : ℕ}
open Binary
variable {n : ℕ}

abbrev Code (h : Checks l) := {x : Cube (2*l) // syndrome h x = 0}

def origin (h : Checks l) : Code h := ⟨0,syndrome_zero h⟩

theorem code_size (h : Checks l) : 2^l ≤ Fintype.card (Code h) := by
  classical
  let rep (y : Cube l) : Cube (2*l) :=
    if e : ∃ x, syndrome h x = y then e.choose else 0
  have ok (x : Cube (2*l)) : syndrome h (rep (syndrome h x)) = syndrome h x := by
    have t : ∃ u, syndrome h u = syndrome h x := ⟨x,rfl⟩
    simp only [rep,dite_eq_left t,t.choose_spec]
  let f (x : Cube (2*l)) : Cube l × Code h :=
    (syndrome h x,⟨x+rep (syndrome h x),by rw [syndrome_add,ok,cancel]⟩)
  have hf : Function.Injective f := by
    intro x y eq
    have e : syndrome h x = syndrome h y := congrArg Prod.fst eq
    have v : x + rep (syndrome h x) = y + rep (syndrome h y) :=
      congrArg (fun t => t.2.1) eq
    rw [e] at v
    exact add_right_cancel v
  have sz := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod,Binary.card,Binary.card] at sz
  conv_lhs at sz => rw [two_mul,pow_add]
  exact Nat.le_of_mul_le_mul_left sz (by positivity)

structure Messages (h : Checks l) (n : ℕ) where
  word : Fin n ↪ Cube (2*l)
  kernel : ∀ i, syndrome h (word i) = 0
  ne : ∀ i, word i ≠ 0

theorem messages (h : Checks l) (hn : n+1 ≤ 2^l) : Nonempty (Messages h n) := by
  classical
  let M := {x : Code h // x ≠ origin h}
  have b : Fintype.card (Fin n) ≤ Fintype.card M := by
    unfold M
    rw [Fintype.card_fin,Fintype.card_subtype_compl (fun x => x = origin h),
      Fintype.card_subtype_eq]
    have k := code_size h
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le b
  let g : Fin n → Cube (2*l) := fun i => (f i).1.1
  have inj : Function.Injective g := fun _ _ e => f.injective (Subtype.ext (Subtype.ext e))
  exact ⟨⟨⟨g,inj⟩,fun i => (f i).1.2,fun i e => (f i).2 (Subtype.ext e)⟩⟩
variable {h : Checks l} (m : Messages h n)

def Messages.tag (x : Cube (2*l)) : Cube n :=
  fun i => if m.word i = x then 1 else 0

@[simp] theorem Messages.tag_zero : m.tag 0 = 0 := by
  funext i
  simp [tag,m.ne]

@[simp] theorem Messages.tag_word (i : Fin n) : m.tag (m.word i) = bit i := by
  funext j
  simp [tag,bit]
end Sampling
end
end Sharp

/-! # Admissible triples and the two unlabelled moves -/
namespace Sharp
open Finset
noncomputable section
namespace Sampling
variable {l : ℕ}
open Binary

open scoped Classical
variable {h : Checks l} {e : Edges l}

@[ext] structure State (h : Checks l) (e : Edges l) where
  s : Cube l
  t : Cube l
  w : Cube (2*l)
  valid : syndrome h w = s+t
  sep : Separate e s t

namespace State

def encode (z : State h e) := (z.s,z.t,z.w)

theorem inj_encode : Function.Injective (encode (h:=h) (e:=e)) := by
  intro x y e
  simp only [encode,Prod.mk.injEq] at e
  exact State.ext e.1 e.2.1 e.2.2

instance finite (h : Checks l) (e : Edges l) : Fintype (State h e) :=
  Fintype.ofInjective _ inj_encode

theorem size (h : Checks l) (e : Edges l) : Fintype.card (State h e) ≤ 2^(4*l) := by
  refine (Fintype.card_le_of_injective _ inj_encode).trans_eq ?_
  rw [Fintype.card_prod,Fintype.card_prod,Binary.card,Binary.card,← pow_add,← pow_add]
  congr 1
  omega

def start (h : Checks l) (e : Edges l) : State h e := ⟨0,0,0,by simp,sep_left e _⟩

def ax (h : Checks l) (e : Edges l) (u : Cube (2*l)) (t : Cube l) :=
  if Separate e (syndrome h u) t then u else 0

def bx (h : Checks l) (e : Edges l) (u : Cube (2*l)) (s : Cube l) :=
  if Separate e s (syndrome h u) then u else 0

def A (u : Cube (2*l)) (z : State h e) : State h e where
  s := z.s + syndrome h (ax h e u z.t)
  t := z.t
  w := z.w + ax h e u z.t
  valid := by rw [syndrome_add,z.valid,add_right_comm]
  sep := z.sep.add_left (by unfold ax; split <;> simp_all)

def B (u : Cube (2*l)) (z : State h e) : State h e where
  s := z.s
  t := z.t + syndrome h (bx h e u z.s)
  w := z.w + bx h e u z.s
  valid := by rw [syndrome_add,z.valid,add_assoc]
  sep := z.sep.add_right (by unfold bx; split <;> simp_all)
variable (u v : Cube (2*l)) (z : State h e)

@[simp] theorem AA : A u (A u z) = z := by
  apply State.ext <;> simp [A,cancel_right]

@[simp] theorem BB : B u (B u z) = z := by
  apply State.ext <;> simp [B,cancel_right]

theorem Acomm : A u (A v z) = A v (A u z) := by
  apply State.ext <;> simp [A,add_right_comm]

theorem Bcomm : B u (B v z) = B v (B u z) := by
  apply State.ext <;> simp [B,add_right_comm]

theorem sameAx (p : Separate e (syndrome h u) (syndrome h v)) :
    ax h e u (B v z).t = ax h e u z.t := by
  have r : Separate e (syndrome h u) (syndrome h (bx h e v z.s)) := by
    unfold bx
    split <;> simp_all
  simp [ax,B,r.plus_right]

theorem sameBx (p : Separate e (syndrome h u) (syndrome h v)) :
    bx h e v (A u z).s = bx h e v z.s := by
  have r : Separate e (syndrome h (ax h e u z.t)) (syndrome h v) := by
    unfold ax
    split <;> simp_all
  simp [bx,A,r.plus_left]

theorem AB (p : Separate e (syndrome h u) (syndrome h v)) :
    A u (B v z) = B v (A u z) := by
  apply State.ext
  · exact congrArg (fun t => z.s + syndrome h t) (sameAx u v z p)
  · exact congrArg (fun t => z.t + syndrome h t) (sameBx u v z p).symm
  · change z.w + bx h e v z.s + ax h e u (B v z).t =
      z.w + ax h e u z.t + bx h e v (A u z).s
    rw [sameAx u v z p,sameBx u v z p,add_right_comm]
end State
end Sampling
end
end Sharp

/-! # The label cocycle on admissible squares

A coordinate test that holds at both ends of an edge does not change
the label. On an admissible square one coordinate test must hold on
both entire parallel edges. -/
namespace Sharp
open Finset
noncomputable section
namespace Sampling
variable {l a : ℕ}
open Binary
variable {n : ℕ}
open scoped Classical
variable {h : Checks l} {e : Edges l}

namespace State
variable (m : Messages h n)

def Near (z : State h e) (x : Code h) :=
  wt (z.w+x.1) ≤ 4*radius l

def Small (z : State h e) :=
  wt z.s ≤ 2*radius l ∧ wt z.t ≤ 2*radius l

def F (z : State h e) : Cube n :=
  if Small z then ∑ x : Code h, if Near z x then m.tag x.1 else 0 else 0

theorem F_code (good : Expands h) (z : State h e) (s0 : z.s = 0) (t0 : z.t = 0) :
    F m z = m.tag z.w := by
  have hs : Small z := by simp [Small,s0,t0,zero_wt]
  let c : Code h := ⟨z.w,by rw [z.valid,s0,t0,add_zero]⟩
  have hc : Near z c := by simp [Near,c,cancel,zero_wt]
  rw [F,ite_eq_left hs,sum_eq_single c,ite_eq_left hc]
  · intro x _ neq
    refine ite_eq_right fun p => ?_
    have le := detect good (z.w+x.1) (by unfold Near at p; omega)
    rw [syndrome_add,x.2,z.valid,s0,t0,add_zero,add_zero,zero_wt] at le
    have same := cancel_iff.mp (eq_zero (x:=z.w+x.1) (by omega))
    exact neq (Subtype.ext same.symm)
  · exact fun h => False.elim (h (mem_univ _))

theorem Near.next (good : Expands h) (large : 1 ≤ radius l) {z y : State h e}
    {x : Code h} (p : Near z x) (other : Small y)
    (step : wt (z.w + y.w) ≤ 1) : Near y x := by
  unfold Near at *
  have t := triangle (z.w+y.w) (z.w+x.1)
  rw [add_comm z.w y.w] at t step
  rw [← add_assoc,cancel_right] at t
  have u := detect good (y.w+x.1) (by omega)
  rw [syndrome_add,x.2,add_zero,y.valid] at u
  have a := triangle y.s y.t
  unfold Small at other
  omega

theorem F_edge (good : Expands h) (large : 1 ≤ radius l) {z y : State h e}
    (small : Small z ↔ Small y) (step : wt (z.w + y.w) ≤ 1) : F m z = F m y := by
  unfold F
  by_cases p : Small z
  · rw [ite_eq_left p,ite_eq_left (small.mp p)]
    apply sum_congr rfl
    intro x _
    have r : Near z x ↔ Near y x :=
      ⟨fun a => a.next good large (small.mp p) step,
       fun a => a.next good large p (by rw [add_comm]; exact step)⟩
    rw [r]
  · rw [ite_eq_right p,ite_eq_right (p ∘ small.mpr)]

theorem F_A (good : Expands h) (large : 1 ≤ radius l) (z : State h e)
    (i : Fin (2*l)) (p : wt z.s ≤ 2*radius l)
    (r : wt (A (bit i) z).s ≤ 2*radius l) : F m z = F m (A (bit i) z) := by
  apply F_edge m good large
  · exact ⟨fun q => ⟨r,q.2⟩,fun q => ⟨p,q.2⟩⟩
  · change wt (z.w + (z.w + ax h e (bit i) z.t)) ≤ 1
    rw [cancel_left]
    unfold ax
    split <;> simp [bit_wt,zero_wt]

theorem F_B (good : Expands h) (large : 1 ≤ radius l) (z : State h e)
    (i : Fin (2*l)) (p : wt z.t ≤ 2*radius l)
    (r : wt (B (bit i) z).t ≤ 2*radius l) : F m z = F m (B (bit i) z) := by
  apply F_edge m good large
  · exact ⟨fun q => ⟨q.1,r⟩,fun q => ⟨q.1,p⟩⟩
  · change wt (z.w + (z.w + bx h e (bit i) z.s)) ≤ 1
    rw [cancel_left]
    unfold bx
    split <;> simp [bit_wt,zero_wt]

theorem square (good : Expands h) (wide : NoHole e) (large : 1 ≤ radius l)
    (z : State h e) {i j : Fin (2*l)} (away : (i,j) ∉ graph h e) :
    F m (A (bit i) z) + F m (B (bit j) (A (bit i) z)) = F m z + F m (B (bit j) z) := by
  have perm := AB _ _ z (commute_away away)
  by_cases s : wt z.s ≤ 2*radius l ∧ wt (A (bit i) z).s ≤ 2*radius l
  · have s' : wt (A (bit i) (B (bit j) z)).s ≤ 2*radius l := by
      rw [perm]
      exact s.2
    rw [← perm,← F_A m good large z i s.1 s.2,← F_A m good large (B (bit j) z) i s.1 s']
  · have t : wt z.t ≤ 2*radius l ∧ wt (B (bit j) z).t ≤ 2*radius l := by
      by_cases p : wt z.s ≤ 2*radius l
      · have r : ¬wt (A (bit i) z).s ≤ 2*radius l := fun e => s ⟨p,e⟩
        have t1 := (noRectangle wide (A (bit i) z).sep).resolve_left r
        have t2 := (noRectangle wide (B (bit j) (A (bit i) z)).sep).resolve_left r
        rw [← perm] at t2
        exact ⟨t1,t2⟩
      · exact ⟨(noRectangle wide z.sep).resolve_left p,
          (noRectangle wide (B (bit j) z).sep).resolve_left p⟩
    have t' : wt (B (bit j) (A (bit i) z)).t ≤ 2*radius l := by
      rw [← perm]
      exact t.2
    rw [← F_B m good large (A (bit i) z) j t.1 t',← F_B m good large z j t.1 t.2,cancel,cancel]
end State
end Sampling
end
end Sharp

/-! # The interface of a finite action -/
namespace Sharp
open Finset
noncomputable section

def letters {d : ℕ} (w : Cube d) := (Binary.mask w).toList

def via {d : ℕ} {G : Type} [Monoid G] (a : Fin d → G) (w : Cube d) :=
  ((letters w).map a).prod

theorem letters_length {d : ℕ} (w : Cube d) : (letters w).length ≤ d := by
  simpa [letters] using card_le_univ (Binary.mask w)

theorem letters_sum {d : ℕ} (w : Cube d) : ((letters w).map bit).sum = w := by
  rw [letters,← List.sum_toFinset _ (nodup_toList _),toList_toFinset]
  exact Binary.bit_sum w

structure Action (n d C : ℕ) (G : Type) [Group G] where
  edges : Finset (Fin d × Fin d)
  loops : ∀ i, (i,i) ∈ edges
  small : edges.card ≤ d*C
  a : Fin d → G
  b : Fin d → G
  aa : ∀ i, a i * a i = 1
  bb : ∀ i, b i * b i = 1
  comm_a : ∀ i j, Commute (a i) (a j)
  comm_b : ∀ i j, Commute (b i) (b j)
  comm_ab : ∀ i j, (i,j) ∉ edges → Commute (a i) (b j)
  x : Fin n ↪ Cube d
  readout : G → Cube n
  read : ∀ j g, readout (via b (x j) * via a (x j) * g) = readout g + bit j
end
end Sharp

/-! # Permutations of the labelled state space -/
namespace Sharp
open Finset
noncomputable section
namespace Sampling
variable {l : ℕ}
open Binary
variable {n : ℕ}
open scoped Classical
variable {h : Checks l} {e : Edges l}

namespace State
variable (m : Messages h n)

abbrev GroupOn (h : Checks l) (e : Edges l) (n : ℕ) :=
  Equiv.Perm (State h e × Cube n)

theorem group_bound (h : Checks l) (e : Edges l) (n : ℕ) :
    Fintype.card (GroupOn h e n) ≤ (2^(2*(2*l)+n)).factorial := by
  unfold GroupOn
  rw [Fintype.card_perm,Fintype.card_prod,Binary.card,pow_add]
  apply Nat.factorial_le
  have h' := size h e
  rw [show 2*(2*l) = 4*l by omega]
  exact Nat.mul_le_mul_right _ h'

def left (i : Fin (2*l)) : GroupOn h e n :=
  Function.Involutive.toPerm (fun p => (A (bit i) p.1,p.2))
    (by rintro ⟨z,t⟩; simp [AA])

def rightFun (i : Fin (2*l)) (p : State h e × Cube n) : State h e × Cube n :=
  (B (bit i) p.1,p.2 + F m p.1 + F m (B (bit i) p.1))

theorem twiceRight (i : Fin (2*l)) (p : State h e × Cube n) :
    rightFun m i (rightFun m i p) = p := by
  simp [rightFun,cancel_right]

def right (i : Fin (2*l)) : GroupOn h e n :=
  Function.Involutive.toPerm _ (twiceRight m i)

theorem left_apply (i : Fin (2*l)) (p : State h e × Cube n) :
    left i p = (A (bit i) p.1,p.2) := rfl

theorem right_apply (i : Fin (2*l)) (p : State h e × Cube n) :
    right m i p = (B (bit i) p.1,p.2 + F m p.1 + F m (B (bit i) p.1)) := rfl

theorem left_twice (i : Fin (2*l)) : left i * left i = (1 : GroupOn h e n) := by
  apply Equiv.ext
  intro z
  simp [left_apply]

theorem right_twice (i : Fin (2*l)) : right m i * right m i = (1 : GroupOn h e n) :=
  Equiv.ext (twiceRight m i)

theorem left_commute (i j : Fin (2*l)) : Commute (left i : GroupOn h e n) (left j) := by
  apply Equiv.ext
  intro z
  simp only [Equiv.Perm.mul_apply,left_apply,Acomm (bit i) (bit j)]

theorem right_commute (i j : Fin (2*l)) : Commute (right m i : GroupOn h e n) (right m j) := by
  apply Equiv.ext
  intro z
  simp only [Equiv.Perm.mul_apply,right_apply,cancel_right,Bcomm (bit i) (bit j)]

theorem left_right_commute (good : Expands h) (wide : NoHole e) (large : 1 ≤ radius l)
    (i j : Fin (2*l)) (away : (i,j) ∉ graph h e) :
    Commute (left i : GroupOn h e n) (right m j) := by
  apply Equiv.ext
  intro z
  simp only [Equiv.Perm.mul_apply,left_apply,right_apply]
  rw [AB _ _ _ (commute_away away),add_assoc,add_assoc,square m good wide large _ away]
end State
end Sampling
end
end Sharp

/-! # Transport on the distinguished fibre -/
namespace Sharp
open Finset
noncomputable section
namespace Sampling
variable {l a : ℕ}
open Binary
variable {n : ℕ}
open scoped Classical
variable {h : Checks l} {e : Edges l}

namespace State
variable (m : Messages h n)

def front (h : Checks l) (e : Edges l) (x : Cube (2*l)) : State h e :=
  ⟨syndrome h x,0,x,by simp,sep_right e _⟩

def rear (h : Checks l) (e : Edges l) (x : Cube (2*l)) : State h e :=
  ⟨0,syndrome h x,x,by simp,sep_left e _⟩

theorem front_step (x u : Cube (2*l)) : A u (front h e x) = front h e (x+u) := by
  apply State.ext <;> simp [A,ax,front,syndrome_add]

theorem rear_step (x u : Cube (2*l)) : B u (rear h e x) = rear h e (x+u) := by
  apply State.ext <;> simp [B,bx,rear,syndrome_add]

theorem same (x : Cube (2*l)) (hx : syndrome h x = 0) : front h e x = rear h e x := by
  apply State.ext <;> simp [front,rear,hx]

theorem front_zero : front h e 0 = start h e := by
  apply State.ext <;> simp [front,start]

theorem rear_zero : rear h e 0 = start h e := by
  apply State.ext <;> simp [rear,start]

theorem left_path (L : List (Fin (2*l))) (x : Cube (2*l)) (y : Cube n) :
    ((L.map (fun i => left i : Fin (2*l) → GroupOn h e n)).prod) (front h e x,y) =
      (front h e (x+(L.map bit).sum),y) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.prod_cons,Equiv.Perm.mul_apply,ih,left_apply,front_step,
      List.sum_cons]
    rw [add_assoc,add_comm _ (bit a)]

theorem right_path (L : List (Fin (2*l))) (x : Cube (2*l)) (y : Cube n) :
    ((L.map (fun i => right m i : Fin (2*l) → GroupOn h e n)).prod) (rear h e x,y) =
      (rear h e (x+(L.map bit).sum),y+F m (rear h e x)+F m (rear h e (x+(L.map bit).sum))) := by
  induction L with
  | nil => simp [cancel_right]
  | cons a L ih =>
    simp only [List.map_cons,List.prod_cons,Equiv.Perm.mul_apply,ih,right_apply,rear_step,
      List.sum_cons,cancel_right]
    rw [add_assoc x,add_comm _ (bit a)]

theorem transport (good : Expands h) (i : Fin n) (y : Cube n) :
    (via (right m) (m.word i) * via left (m.word i) : GroupOn h e n) (start h e,y) =
      (start h e,y+bit i) := by
  rw [Equiv.Perm.mul_apply]
  have p := left_path (h:=h) (e:=e) (letters (m.word i)) 0 y
  rw [letters_sum,zero_add,front_zero,same _ (m.kernel i)] at p
  rw [via,via,p,right_path,letters_sum,cancel,rear_zero]
  rw [F_code m good (rear h e (m.word i)) rfl (m.kernel i),F_code _ good (start h e) rfl rfl]
  change (_,y + m.tag (m.word i) + m.tag 0) = _
  simp
end State
end Sampling
end
end Sharp

/-! # Extending a distinguished fibre readout to every orbit

A representative point is chosen from the inverse image of the
distinguished fibre. Postcomposition by any translation of that
fibre leaves the chosen point fixed.
-/
namespace Sharp
open Finset
noncomputable section

namespace OrbitRead
variable {X : Type} [Nonempty X] {n : ℕ}

def pre (z : X) (g : Equiv.Perm (X × Cube n)) (p : X × Cube n) : Prop := (g p).1 = z

def value (z : X) (g : Equiv.Perm (X × Cube n)) : Cube n :=
  (g (Classical.epsilon (pre z g))).2

theorem translate (z : X) (v : Equiv.Perm (X × Cube n)) (u : Cube n)
    (p : ∀ y, v (z,y) = (z,y+u)) (g : Equiv.Perm (X × Cube n)) :
    value z (v*g) = value z g + u := by
  have h : pre z (v*g) = pre z g := by
    funext a
    apply propext
    change (v (g a)).1 = z ↔ (g a).1 = z
    generalize g a = b
    rcases b with ⟨x,y⟩
    constructor
    · intro h
      have eq := p ((v (x,y)).2+u)
      rw [Binary.cancel_right,← h,Prod.mk.eta] at eq
      exact (congrArg Prod.fst (v.injective eq).symm).trans h
    · intro e
      change x = z at e
      rw [e,p]
  have hit : ∃ a, pre z g a := by
    obtain ⟨a,r⟩ := g.surjective (z,0)
    exact ⟨a,congrArg Prod.fst r⟩
  have r : (g (Classical.epsilon (pre z g))).1 = z := Classical.epsilon_spec hit
  unfold value
  rw [h,Equiv.Perm.mul_apply]
  generalize g (Classical.epsilon (pre z g)) = b at r ⊢
  cases b with
  | mk x y =>
    change x = z at r
    rw [r,p]
end OrbitRead
end
end Sharp

/-! # Finite permutation action -/
namespace Sharp
open Finset
noncomputable section
open Sampling Sampling.State
open scoped Classical

theorem finiteAction {l n : ℕ} (large : 10000000 ≤ l) (hn : n+1 ≤ 2^l) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      Fintype.card G ≤ (2^(2*(2*l)+n)).factorial ∧
      Nonempty (Action n (2*l) linksConstant G) := by
  have r : 1 ≤ radius l := by unfold radius; omega
  obtain ⟨h,good⟩ := expands l (by omega)
  obtain ⟨e,wide⟩ := noHole l (by omega)
  obtain ⟨m⟩ := messages h hn
  let _ : Nonempty (State h e) := ⟨start h e⟩
  refine ⟨GroupOn h e n,inferInstance,inferInstance,group_bound h e n,⟨?_⟩⟩
  exact {
    edges := graph h e
    loops := diagonal h e
    small := graph_bound h e
    a := left
    b := right m
    aa := left_twice
    bb := right_twice m
    comm_a := left_commute
    comm_b := right_commute m
    comm_ab := left_right_commute m good wide r
    x := m.word
    readout := OrbitRead.value (start h e)
    read := fun j => OrbitRead.translate _ _ _ (transport m good j) }
end
end Sharp
