import Submission.Sharp.PRound
import Submission.Sharp.PSequence

set_option autoImplicit false

set_option maxRecDepth 7800

/-! # The setup program on one simultaneous stage -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 360000
open Sharp.Uniform.Zed.Team

set_option synthInstance.maxSize 2400
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {m d k L g : ι → ℕ} {w : ι → Token} {I J C : ι → Type} [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Fintype (J i)]
    [∀ i, DecidableEq (J i)] [∀ i, Nonempty (C i)] {s : Space b I} {z : Space b C}
    {j : Space b J} {r : ∀ i, Recipe (m i) (I i) (C i) (J i)} {o : ∀ i, Slot (k i) (L i)}

open Sharp.Uniform.Recipe
variable {T : ι → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] {t : Space b T}
    {H : Sheet s w} {p u n W : ι → ℕ}

namespace Press
variable (l : Press b o g) (P : Typeset d z j)
    (val : ∀ i, (o i).Valid (d i)) (good : ∀ i, (r i).ZExact (w i))
    {F : ∀ i, Finset (Fin (g i))} (M : Mask l.frame.index F)

include val good in
omit [(i : ι) → DecidableEq (J i)] [∀ (i : ι), Nonempty (C i)] in
theorem unroll
    (q : Copies (((l.slice M).prod z).prod H.page) t n
      (fun i => (P.next l M r i).zProduct (w i)) W) :
    Copies ((l.slice M).prod (z.prod H.page)) t n
      (fun i => pin (mask (o i)) (F i)
        (field (o i) (rows ((r i).zValue (w i)) (g i) (k i)))) W := by
  refine (q.perm (Func.assoc (l.slice M) z H.page).inv).congr fun i => ?_
  dsimp only [Typeset.next]
  rw [zRoll_product _ _ _ _ _ (good i) (val i)]
  rfl

theorem vacant {X Y : ι → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    {x : Space b X} {z : Space b Y} {A : ∀ i, Abel.Sq (X i × Y i)}
    (v : ∀ i, ¬0 < x.n i) :
    Copies (x.prod z) t n A W := by
  refine Per.congr Per.zero ?_
  intro i
  ext u
  exact (v i (by rw [← x.card]; exact Fintype.card_pos_iff.mpr ⟨u.2.1⟩)).elim
variable (D : ι → ℕ → ℕ)
    (go : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι} (e : c.PolyReads b f)
      {F : ∀ i, Finset (Fin (g (f i)))} (M : Mask (l.frame.via e).index F),
      (∀ i, Nonempty (Fiber (o (f i)) (F i))) →
      Copies ((((l.via e).slice M).prod (z.via e)).prod (H.via e).page)
        (t.via e) (fun i => n (f i)) (fun i =>
          ((P.via e).next (l.via e) M (fun i => r (f i)) i).zProduct (w (f i)))
        (fun i => D (f i) (F i).card))
include go good val in
theorem step (M : Mask l.frame.index F) :
    Copies ((l.slice M).prod (z.prod H.page)) t n
      (fun i => pin (mask (o i)) (F i)
        (field (o i) (rows ((r i).zValue (w i)) (g i) (k i))))
      (fun i => D i (F i).card) := by
  apply Press.unroll l P val good M
  let X := l.slice M
  let R i := 0 < X.n i
  apply Copies.cases (Decides.lt (.wc 0) X.size)
  · let e := restricted b R
    have pos (i : Subtype R) : Nonempty (Fiber (o i.val) (F i.val)) := by
      apply Fintype.card_pos_iff.mp
      exact (X.card i.val).symm ▸ i.property
    exact go e (F:=fun i => F i.val) (M.via e) pos
  · let e := restricted b fun i => ¬ R i
    refine vacant (x:=(X.prod z).via e) (z:=H.page.via e) ?_
    intro i p
    exact i.property (Nat.pos_of_mul_pos_right (show 0 < X.n i.val * z.n i.val from p))
end Press
end
end Sharp.Uniform.Zed

/-! # Recovering the full simultaneous action by variable-length batching -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 360000
open Sharp.Uniform.Zed.Team
open Sharp.Uniform.Team (fee due due_le)

set_option synthInstance.maxSize 2400
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {m d k L g : ι → ℕ} {w : ι → Token} {I J C : ι → Type} [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Fintype (J i)]
    [∀ i, DecidableEq (J i)] [∀ i, Nonempty (C i)] {s : Space b I} {z : Space b C}
    {j : Space b J} {r : ∀ i, Recipe (m i) (I i) (C i) (J i)} {o : ∀ i, Slot (k i) (L i)}

open Sharp.Uniform.Recipe
variable {T : ι → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] {t : Space b T}
    {H : Sheet s w} {p u n W h : ι → ℕ}

namespace Press
variable (l : Press b o g) (P : Typeset d z j)
    (val : ∀ i, (o i).Valid (d i)) (good : ∀ i, (r i).ZExact (w i))

def Resolved (l : Press b o g) (P : Typeset d z j) (H : Sheet s w)
    (t : Space b T) (n : ι → ℕ) (r : ∀ i, Recipe (m i) (I i) (C i) (J i))
    (D : ι → ℕ → ℕ) : Prop :=
  ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι} (e : c.PolyReads b f)
      {F : ∀ i, Finset (Fin (g (f i)))} (M : Mask (l.frame.via e).index F),
      (∀ i, Nonempty (Fiber (o (f i)) (F i))) →
      Copies ((((l.via e).slice M).prod (z.via e)).prod (H.via e).page)
        (t.via e) (fun i => n (f i)) (fun i =>
          ((P.via e).next (l.via e) M (fun i => r (f i)) i).zProduct (w (f i)))
        (fun i => D (f i) (F i).card)
include good val in
theorem sliced (D : ι → ℕ → ℕ) (go : Press.Resolved l P H t n r D) :
    Copies (l.masks.part.prod ((z.prod H.page).via l.frame.all.base))
      (t.via l.frame.all.base) (fun i => n i.1)
      (fun i => pin (mask (o i.1)) i.2
        (field (o i.1) (rows ((r i.1).zValue (w i.1)) (g i.1) (k i.1))))
      (fun i => D i.1 i.2.card) := by
  let B := l.frame.all
  have A : Mask (l.frame.via B.base).index Sigma.snd :=
    Mask.fromRank (cap:=(l.frame.via B.base).cap) B.token
  refine Press.step (l.via B.base) (P.via B.base)
    (H:=H.via B.base) (t:=t.via B.base) (n:=fun i => n i.1)
    (r:=fun i => r i.1) (F:=Sigma.snd)
    (fun i => val i.1) (fun i => good i.1) (fun i => D i.1) ?_ A
  intro κ c f e F M pos
  exact go (e.next B.base) (F:=F) M pos
include good val in
theorem paid (pos : ∀ i, 0 < L i) (ink : ∀ i, (o i).Inked)
    (go : Press.Resolved l P H t n r (fun i => fee (p i) (u i) (h i))) :
    Copies (l.controls.prod (z.prod H.page)) t n
      (fun i => layer (o i) (rows ((r i).zValue (w i)) (g i) (k i)))
      (fun i => 1 + due (o i) (g i) (p i) (u i) (h i)) := by
  have mQ := Uniform.Per.sparse (d:=n) (W:=fun _ => 1) (l.diagonal ink)
    (fun i => Sparse.tensor _ (fun _ => (val i).mono))
  have m : Per l.controls n (fun i => Abel.RowBatch.power (g i) (Abel.cx (o i).mono))
      (fun _ => 1) := by
    refine (Per.cast mQ).congr fun i => ?_
    ext u v
    simp [Abel.RowBatch.power]
  refine Copies.mul ((m.right (z.prod H.page)).copy t) ?_
  refine Copies.pieces l.masks (R:=fun i j => fee (p i) (u i) (h i) j.card)
    (fun i => safe_all _ _) ?_ ?_
  · intro i
    rw [← l.controls.card]
    exact due_le _ _ _ _ _ (pos i)
  · exact Press.sliced l P val good (fun i => fee (p i) (u i) (h i)) go
end Press
end
end Sharp.Uniform.Zed

/-! # A full round of concurrent short schedules -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 360000
open Sharp.Uniform.Zed.Team
open Sharp.Uniform.Team (fee due account)

set_option synthInstance.maxSize 2400
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {m d g : ι → ℕ} {w : ι → Token}
    {I J C : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (C i)] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Nonempty (C i)]
    {s : Space b I} {z : Space b C} {j : Space b J} {r : ∀ i, Recipe (m i) (I i) (C i) (J i)}

open Sharp.Uniform.Recipe
variable {T U : ι → Type}
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    {t : Space b T} {y : Space b U} {H : Sheet s w}
    {p u n W h : ι → ℕ}
variable {R : ι → ℕ} {B : ℕ}
    {A : ∀ i, Tile (R i*R i)}

namespace Round
variable (l : Round b A g B) (P : Typeset (fun i => B*R i) z j)

def Settled (l : Round b A g B) (P : Typeset (fun i => B*R i) z j)
    (H : Sheet s w) (t : Space b T) (n : ι → ℕ)
    (r : ∀ i, Recipe (m i) (I i) (C i) (J i)) (p u h : ι → ℕ) : Prop :=
  Press.Resolved l.stage (P.via l.keys.base) (H.via l.keys.base)
    (t.via l.keys.base) (fun i => n i.1) (fun i => r i.1)
    (fun i => fee (p i.1) (u i.1) (h i.1))
variable (good : ∀ i, (r i).ZExact (w i)) (fit : ∀ i, m i ≤ g i*(R i*R i))
    (go : l.Settled P H t n r p u h)

include go good fit in
theorem run :
    Copies (z.prod H.page) (t.prod l.pads) n (fun i => (r i).zProduct (w i))
      (fun i => ∑ j, (1 + due ((A i).stage j) (g i) (p i) (u i) (h i))) := by
  have stage := Press.paid l.stage (P.via l.keys.base)
    (H:=H.via l.keys.base) (t:=t.via l.keys.base)
    (n:=fun i => n i.1) (r:=fun i => r i.1)
    (p:=fun i => p i.1) (u:=fun i => u i.1) (h:=fun i => h i.1)
    (fun i => (l.valid i.1).valid i.2) (fun i => good i.1)
    (fun i => (l.valid i.1).pos) (fun i => l.ink i.1 i.2) go
  have result := Copies.ofFn (x:=l.pads.prod (z.prod H.page)) (t:=t) (d:=n)
    (G:=fun i j => layer ((A i).stage j)
      (rows ((r i).zValue (w i)) (g i) (R i*R i)))
    (R:=fun i j => 1 + due ((A i).stage j) (g i) (p i) (u i) (h i))
    l.known.len stage
  exact (result.congr (l.game good fit)).merged
include go good fit in
theorem finish (y : Space b U) (pos : ∀ i, 0 < t.n i)
    (room : ∀ i, t.n i*(A i).size^g i ≤ y.n i) (den : ∀ i, 0 < h i)
    (budget : ∀ i, 2*(B*((g i).sqrt+1)*p i + (A i).len*(u i+2*h i)) ≤ W i*h i) :
    Copies (z.prod H.page) y n (fun i => (r i).zProduct (w i)) W := by
  refine ((l.run P good fit go).cover y (fun i => Nat.mul_pos (pos i) (l.pads_pos i)) room).mono ?_
  intro i
  apply Nat.le_of_mul_le_mul_right _ (den i)
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ (account (l.valid i) _ _ _ _)).trans (budget i)
end Round
end
end Sharp.Uniform.Zed

/-! # Families of smaller products with a common price envelope -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 360000
open Sharp.Uniform.Zed.Team

set_option synthInstance.maxSize 2400
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {m d k L g : ι → ℕ} {w : ι → Token} {I J C : ι → Type}
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Nonempty (C i)]
    {s : Space b I} {z : Space b C} {j : Space b J} {a : Bands.Frame b m}
    {r : ∀ i, Recipe (m i) (I i) (C i) (J i)}
    {o : ∀ i, Slot (k i) (L i)}
open Sharp.Uniform.Recipe
variable {T U : ι → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Fintype (U i)]
    [∀ i, DecidableEq (U i)] {t : Space b T} {H : Sheet s w} {n : ι → ℕ}

structure Suite (H : Sheet s w) (t : Space b T) (n N Z K Q : ι → ℕ) (needInk : Prop)
    (price : ι → ℕ → ℕ) : Prop where
  run : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι} (e : c.PolyReads b f)
    {C J : κ → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Nonempty (C i)]
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {m : κ → ℕ} {a : Bands.Frame c m} {z : Space c C} {j : Space c J}
    {r : ∀ i, Recipe (m i) (I (f i)) (C i) (J i)},
    Known r a (s.via e) z j → (∀ i, (r i).ZExact (w (f i))) →
    (∀ i, m i ≤ N (f i)) → (∀ i, z.n i ≤ Z (f i)) → (∀ i, j.n i ≤ K (f i)) →
    (∀ i l v, ((r i).A l v).card ≤ Q (f i)) →
    (needInk → ∀ i, (r i).Inked) →
    Copies (z.prod (H.via e).page) (t.via e) (fun i => n (f i))
      (fun i => (r i).zProduct (w (f i))) (fun i => price (f i) (m i))
variable {N Z K Q : ι → ℕ} {needInk : Prop} {price : ι → ℕ → ℕ}

theorem Suite.via (q : Suite H t n N Z K Q needInk price) (e : c.PolyReads b f) :
    Suite (H.via e) (t.via e) (n ∘ f) (N ∘ f) (Z ∘ f) (K ∘ f) (Q ∘ f)
      needInk (price ∘ f) :=
  ⟨fun v => q.run (v.next e)⟩

def menuSize (d K : ℕ) := 2^d*(K+1)^d

namespace Typeset
variable (P : Typeset d z j) (l : Press b o g)
    (q : Known r a s z j) (good : ∀ i, (r i).ZExact (w i))
    (ink : ∀ i, (r i).Inked) (pure : needInk → ∀ i, (r i).Pure)
    (support : ∀ i v x, ((r i).A v x).card ≤ Q i)
    (val : ∀ i, (o i).Valid (d i)) (ok : ∀ i, (o i).Inked)
    (sq : ∀ i v,
      let U := ((o i).cstep (rows ((r i).zValue (w i)) (g i) (k i) v)).R
      U*U=1)
    (suite : Suite H t n g (fun i => L i^g i*z.n i)
      (fun i => menuSize (d i) (j.n i)) (fun i => d i*Q i) needInk price)
omit [∀ i, DecidableEq (J i)] in
include q good ink pure support val ok sq suite in
theorem route {F : ∀ i, Finset (Fin (g i))} (M : Mask l.frame.index F)
    (pos : ∀ i, Nonempty (Fiber (o i) (F i))) :
    Copies (((l.slice M).prod z).prod H.page) t n
      (fun i => (P.next l M r i).zProduct (w i)) (fun i => price i (F i).card) := by
  let := pos
  have known := P.rollKnown l M q ink val
  have exact' (i : ι) : (P.next l M r i).ZExact (w i) :=
    zRoll_exact _ _ _ _ _ (good i) (val i) (sq i)
  have res := suite.run (PolyReads.along b id) (a:=M.frame) (j:=P.menu l)
    (z:=(l.slice M).prod z) (r:=P.next l M r)
    known exact'
    (fun i => (M.count i).le.trans ((card_le_univ _).trans (Fintype.card_fin _).le))
    (fun i => Nat.mul_le_mul_right _ ((l.eqMask M).le i))
    (fun i => Nat.mul_le_mul_right _ (val i).bound)
    (fun i => roll_area _ _ _ _ _ (support i))
    (fun v i => (pure v i).roll (ok i) _)
  exact res.mono fun i => by rw [M.count]; exact Nat.le_refl _
end Typeset
end
end Sharp.Uniform.Zed

/-! # Varying the problem dimensions within a common envelope -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 360000
open Sharp.Uniform.Zed.Team

set_option synthInstance.maxSize 2400
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {m d k L g : ι → ℕ} {w : ι → Token} {I J C : ι → Type}
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Nonempty (C i)]
    {s : Space b I} {z : Space b C} {j : Space b J} {a : Bands.Frame b m}
    {r : ∀ i, Recipe (m i) (I i) (C i) (J i)}
    {o : ∀ i, Slot (k i) (L i)}
open Sharp.Uniform.Recipe
variable {T U : ι → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Fintype (U i)]
    [∀ i, DecidableEq (U i)] {t : Space b T} {H : Sheet s w} {u n : ι → ℕ}

variable {N Z K Q : ι → ℕ} {needInk : Prop} {price : ι → ℕ → ℕ}

theorem Suite.limit {N' Z' K' Q' : ι → ℕ} {price' : ι → ℕ → ℕ}
    (v : Suite H t n N Z K Q needInk price)
    (dim : ∀ i, N' i ≤ N i) (ctl : ∀ i, Z' i ≤ Z i)
    (terms : ∀ i, K' i ≤ K i) (size : ∀ i, Q' i ≤ Q i)
    (pay : ∀ i z, z ≤ N' i → price i z ≤ price' i z) :
    Suite H t n N' Z' K' Q' needInk price' := by
  constructor
  intro κ c f e C J _ _ _ _ _ m a z j r q exact' M X Y U V
  refine (v.run e q exact' (fun i => (M i).trans (dim _)) (fun i => (X i).trans (ctl _))
    (fun i => (Y i).trans (terms _)) (fun i u w => (U i u w).trans (size _)) V).mono ?_
  exact fun i => pay _ _ (M i)

namespace Typeset
variable (P : Typeset d z j) (l : Press b o g)
    (q : Known r a s z j) (good : ∀ i, (r i).ZExact (w i))
    (ink : ∀ i, (r i).Inked) (pure : needInk → ∀ i, (r i).Pure)
    (support : ∀ i v x, ((r i).A v x).card ≤ Q i)
    (val : ∀ i, (o i).Valid (d i)) (ok : ∀ i, (o i).Inked)
    (sq : ∀ i v,
      let U := ((o i).cstep (rows ((r i).zValue (w i)) (g i) (k i) v)).R
      U*U=1)
    (suite : Suite H t n g (fun i => L i^g i*z.n i)
      (fun i => menuSize (d i) (j.n i)) (fun i => d i*Q i) needInk price)
include q good ink pure support val ok sq suite in
theorem resolve : Press.Resolved l P H t n r price := by
  intro κ c f e F M pos
  exact Typeset.route (P.via e) (l.via e)
    (H:=H.via e) (t:=t.via e) (n:=n ∘ f) (price:=price ∘ f)
    (Q:=Q ∘ f) (r:=fun i => r (f i)) (needInk:=needInk)
    (q.via e) (fun _ => good _) (fun _ => ink _) (fun w _ => pure w _)
    (fun _ => support _) (fun _ => val _) (fun _ => ok _) (fun _ => sq _)
    (suite.via e) M pos
end Typeset
end
end Sharp.Uniform.Zed

/-! # Reducing one ordered product to a uniform family of shorter products -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 360000
open Sharp.Uniform.Zed.Team
open Sharp.Uniform.Team (fee)

set_option synthInstance.maxSize 2400
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {m g : ι → ℕ} {w : ι → Token} {I J C : ι → Type} [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Fintype (J i)]
    [∀ i, DecidableEq (J i)] [∀ i, Nonempty (C i)] {s : Space b I} {z : Space b C}
    {j : Space b J} {a : Bands.Frame b m} {r : ∀ i, Recipe (m i) (I i) (C i) (J i)}

open Sharp.Uniform.Recipe
variable {T U : ι → Type}
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    {t : Space b T} {y : Space b U} {H : Sheet s w}
    {p u n W h : ι → ℕ}
variable {R : ι → ℕ} {B : ℕ}
    {A : ∀ i, Tile (R i*R i)}
variable {Q : ι → ℕ} {needInk : Prop} {price : ι → ℕ → ℕ}

namespace Round
variable (l : Round b A g B) (P : Typeset (fun i => B*R i) z j)
    (q : Known r a s z j) (good : ∀ i, (r i).ZExact (w i))
    (ink : ∀ i, (r i).Inked) (pure : needInk → ∀ i, (r i).Pure)
    (support : ∀ i v x, ((r i).A v x).card ≤ Q i)
    (suite : Suite H t n g (fun i => (A i).size^g i*z.n i)
      (fun i => menuSize (B*R i) (j.n i)) (fun i => B*R i*Q i) needInk
      (fun i => fee (p i) (u i) (h i)))

include q good ink pure support suite in
theorem settle : l.Settled P H t n r p u h := by
  intro κ c f e' F M pos
  let f' : (Σ j, Fin (A j).len) → ι := Sigma.fst
  let e : l.keys.scan.PolyReads b f' := l.keys.base
  exact Typeset.resolve (b:=l.keys.scan) (r:=fun i => r (f' i)) (P.via e) l.stage
    (s:=s.via e) (z:=z.via e) (j:=j.via e) (a:=a.via e)
    (w:=w ∘ f') (m:=m ∘ f')
    (H:=H.via e) (t:=t.via e) (n:=n ∘ f')
    (Q:=Q ∘ f') (needInk:=needInk)
    (price:=(fun i => fee (p i) (u i) (h i)) ∘ f')
    (q.via e) (fun i => good i.1) (fun i => ink i.1) (fun v i => pure v i.1)
    (fun i => support i.1) (fun i => (l.valid i.1).valid i.2)
    (fun i => l.ink i.1 i.2) (fun i => l.square good i.1 i.2) (suite.via e) e' (F:=F) M pos
include l P q good ink pure support suite in
theorem pass (fit : ∀ i, m i ≤ g i*(R i*R i)) (y : Space b U) (pos : ∀ i, 0 < t.n i)
    (room : ∀ i, t.n i*(A i).size^g i ≤ y.n i) (den : ∀ i, 0 < h i)
    (budget : ∀ i, 2*(B*((g i).sqrt+1)*p i + (A i).len*(u i+2*h i)) ≤ W i*h i) :
    Copies (z.prod H.page) y n (fun i => (r i).zProduct (w i)) W :=
  l.finish P (H:=H) good fit (l.settle P (H:=H) q good ink pure support suite) y pos room den budget
end Round
end
end Sharp.Uniform.Zed

/-! # Uniform product of a list of commuting stamped involutions -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 420000
open Sharp.Uniform.Recipe
set_option synthInstance.maxSize 1400
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {v q : ι → ℕ} {w : ι → Token} {I T : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] {s : Space b I} {ρ : Tariff ι} {n : ℕ}

variable {G C J : ι → Type} [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)] [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (C i)] [∀ i, Nonempty (C i)] [∀ i, Fintype (J i)] {g : Space b G}
    {z : Space b C} {j : Space b J} {h : Sheet s w} {d : ι → ℕ} {A : ∀ i, J i → Finset (I i)}

def sweepRate (n m : ℕ) := 64 * (n+2) * (m.sqrt+1)

namespace Recipe
open Sharp.Schedule.Sweep (Low low_card)
open Sharp.Abel.Schedule.Sweep (direction)
variable {m H : ι → ℕ} {a : Bands.Frame b m}
    {r : ∀ i, Recipe (m i) (I i) (C i) (J i)}
variable (p : Known r a s z j) (good : ∀ i, (r i).ZExact (w i))
    (paid : Bulk ρ g h q d n)
    (small : ∀ i u l, ((r i).A u l).card ≤ q i)
    (few : ∀ i, m i * j.n i ≤ 2^q i)
    (fit : ∀ i, (2^m i*z.n i)*h.page.n i ≤ 2^d i)

include p good paid small few fit in
theorem button (u : b.PolyWord H) (l : Bool) :
    Cost ρ (a.room (z.prod h.page) u) g
      (fun i => Abel.Schedule.Sweep.twist ((r i).zValue (w i)) (direction l (m i) (H i))) n := by
  let : ∀ i, Nonempty (Low (m i) (H i)) := fun _ => ⟨⟨∅,by simp⟩⟩
  have f (i : ι) : ((a.low u).prod z).n i * h.page.n i ≤ 2^d i := by
    have y := low_card (m i) (H i)
    rw [(a.low u).card] at y
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ y)).trans (fit i)
  have raw := paid.apply (A:=fun i v => (r i).A v.1 v.2) (p.keys u l) p.support
    (fun i _ => small i _ _) few f
  have e := (Func.assoc (a.low u) z h.page).inv
  exact (raw.perm e e).congr fun i => zEvaluate (good i) _ _
include p good paid small few fit in
theorem powered :
    Bands.Powered a (z.prod h.page) g (fun i => (r i).zValue (w i))
      ρ.d (fun i => n*ρ.price i) := by
  constructor
  intro κ c f e j u l
  exact (button (p.via e) (fun _ => good _) (paid.via e) (fun _ => small _)
    (fun _ => few _) (fun _ => fit _) u l).copies
include p good paid small few fit in
theorem sweep [∀ i, Nonempty (G i)] (y : Space b T)
    (room : ∀ i, 2^m i*g.n i ≤ y.n i) :
    Copies (z.prod h.page) y ρ.d (fun i => (r i).zProduct (w i))
      (fun i => sweepRate n (m i)*ρ.price i) := by
  have v := powered p good paid small few fit
  refine (v.enough (fun i => (good i).square) (fun i => (good i).commute)
    y g.positive room).mono fun i => ?_
  unfold sweepRate Bands.rate Schedule.Sweep.width
  have q := Nat.mul_le_mul_left (64*((m i).sqrt+1))
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (ρ.pos i)) (n*ρ.price i))
  linarith only [q]
end Recipe
end
end Sharp.Uniform.Zed

/-! # A uniform family of final low-weight sweeps -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 360000
open Sharp.Uniform.Zed.Team
open Sharp.Uniform.Team (fee)

set_option synthInstance.maxSize 2400
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {m d : ι → ℕ} {w : ι → Token} {I J C : ι → Type} [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Fintype (J i)]
    [∀ i, DecidableEq (J i)] [∀ i, Nonempty (C i)] {s : Space b I} {z : Space b C}
    {j : Space b J} {a : Bands.Frame b m} {r : ∀ i, Recipe (m i) (I i) (C i) (J i)}

open Sharp.Uniform.Recipe
variable {T : ι → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] {t : Space b T}
    {H : Sheet s w} {h : ι → ℕ}

variable {N Z K Q : ι → ℕ}

namespace Panel
variable {G : ι → Type} [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)] [∀ i, Nonempty (G i)]
    {z' : Space b G} {ρ : Tariff ι} {q : ι → ℕ} {D : ℕ}

def unitRate (D v : ℕ) := 64*(D+2)*v

theorem rate_pos {v : ℕ} (h : 1 ≤ v) : 1 ≤ unitRate D v :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) h

theorem bottom (paid : Bulk ρ z' H q d D)
    (room : ∀ i, 2^N i * z'.n i ≤ t.n i)
    (site : ∀ i, Q i ≤ q i) (few : ∀ i, N i * K i ≤ 2^q i)
    (fit : ∀ i, 2^N i * Z i * H.page.n i ≤ 2^d i) :
    Suite H t ρ.d N Z K Q False
      (fun i => fee (unitRate D (ρ.price i)) (unitRate D (ρ.price i)) 1) := by
  constructor
  intro κ c f e C J _ _ _ _ _ m a z j r known exact' dim ctl terms size _
  have low (i) := Nat.pow_le_pow_right (by decide : 0 < 2) (dim i)
  have x := Recipe.sweep known exact' (paid.via e)
    (fun i l v => (size _ _ _).trans (site _))
    (fun i => (Nat.mul_le_mul (dim i) (terms i)).trans (few _))
    (fun i => (Nat.mul_le_mul_right _ (Nat.mul_le_mul (low i) (ctl i))).trans (fit _))
    (t.via e)
    (fun i => (Nat.mul_le_mul_right _ (low i)).trans (room _))
  refine x.mono fun i => ?_
  change sweepRate D (m i)*ρ.price (f i) ≤
    fee (unitRate D (ρ.price (f i))) (unitRate D (ρ.price (f i))) 1 (m i)
  rw [fee,Nat.div_one]
  unfold sweepRate unitRate
  exact Nat.le_of_eq (by ring)
end Panel
end
end Sharp.Uniform.Zed

/-! # Memory for two successive rounds -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 360000
open Sharp.Uniform.Zed.Team

open Sharp.Uniform.Panel (groups)
set_option synthInstance.maxSize 2400
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {m d k : ι → ℕ} {w : ι → Token} {I J C : ι → Type} [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Fintype (J i)]
    [∀ i, DecidableEq (J i)] [∀ i, Nonempty (C i)] {z : Space b C} {j : Space b J}
    {r : ∀ i, Recipe (m i) (I i) (C i) (J i)}

open Sharp.Uniform.Recipe
variable {T : ι → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] {t : Space b T}
    {n h : ι → ℕ}

variable {R : ι → ℕ} {B : ℕ}
    {A : ∀ i, Tile (R i*R i)}

namespace Panel
open Sharp.Uniform.Zed.Team

def stages (B r : ℕ) := 2^(B*(r.log2+1)^2)

theorem stages_pos {B r : ℕ} : 1 ≤ stages B r := Nat.two_pow_pos _

theorem groups_le {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) : groups r m ≤ m :=
  Nat.succ_le_of_lt ((Nat.div_lt_self hm) (by nlinarith))

theorem groups_mono {r m n : ℕ} (h : m ≤ n) : groups r m ≤ groups r n :=
  Nat.succ_le_succ (Nat.div_le_div_right h)

theorem menu_mono {d j k : ℕ} (h : j ≤ k) : menuSize d j ≤ menuSize d k :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)

theorem menu_pos {d j : ℕ} : 1 ≤ menuSize d j :=
  Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.succ_pos _))

structure Deck (b : Bench mode ι) (A : ∀ i, Tile (R i*R i)) (m : ι → ℕ) (B : ℕ) : Prop where
  big : 1 ≤ B
  low : ∀ i, 2 ≤ R i
  root : Bands.Frame b m
  round : Round b A (fun i => groups (R i) (m i)) B
  length : ∀ i, stages B (R i)*stages B (R i)*(R i*R i) ≤ (m i).sqrt
  radix : Small b.size fun i => 4^(B*R i)
  menus : Small b.size fun i => (menuSize (B*R i) 1+1)^(B*R i)
  paths : Small b.size fun i => round.pads.n i^(B*R i+1)

namespace Deck
variable (l : Deck b A m B)

include l in
theorem via (e : c.PolyReads b f) : Deck c (fun i => A (f i)) (fun i => m (f i)) B :=
  ⟨l.big,fun _ => l.low _,l.root.via e,l.round.via e,fun _ => l.length _,
    (l.radix.reindex _).trans e.size,(l.menus.reindex _).trans e.size,
    (l.paths.reindex _).trans e.size⟩
include l in
theorem hr (i : ι) : 0 < R i := Nat.lt_of_succ_lt (l.low i)
include l in
theorem hm (i : ι) : 1 ≤ m i :=
  le_trans (Nat.mul_pos (Nat.mul_pos stages_pos stages_pos) (Nat.mul_pos (l.hr i) (l.hr i)))
    ((l.length i).trans (Nat.sqrt_le_self _))
include l in
theorem mid (i : ι) : groups (R i) (m i) ≤ m i := groups_le (l.low i) (l.hm i)
variable {M : ι → ℕ} (a' : Bands.Frame b M) (le : ∀ i, M i ≤ m i)

include le a' l in
theorem nextRound : Round b A (fun i => groups (R i) (M i)) B := by
  have e (i) := groups_mono (r:=R i) (le i)
  let r := l.round.width
  have w := (a'.word.div (r.mul r)).add (.wc 1)
  exact ⟨⟨w,l.round.frame.cap.mono (fun i => Nat.pow_le_pow_right (by decide) (e i))⟩,
    r,l.round.cap.mono (fun i => Nat.pow_le_pow_right (l.round.valid i).pos (e i)),
    l.round.known,l.round.valid,l.round.ink⟩
omit [(i : ι) → Fintype (C i)]
    [(i : ι) → DecidableEq (C i)]
    [(i : ι) → Fintype (J i)]
    [(i : ι) → DecidableEq (J i)]
    [∀ (i : ι), Nonempty (C i)] in
theorem types (ctl : ∀ i, z.n i ≤ l.round.pads.n i)
    (terms : ∀ i, j.n i ≤ menuSize (B*R i) 1) : Typeset (fun i => B*R i) z j :=
  ⟨(WordIn.wc B).mul l.round.width,l.radix,
    l.menus.mono (fun _ => Nat.pow_le_pow_left (Nat.succ_le_succ (terms _)) _),
    l.paths.mono (fun i => Nat.pow_le_pow_left (ctl i) _)⟩
end Deck
end Panel
end
end Sharp.Uniform.Zed
