/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.SearchMath

noncomputable section
open scoped Classical
namespace Boost.Search

variable {I : Type} {n t len : I → ℕ} {e u v : I → Val}

def bit (p : Prop) : Val := .num (if p then 1 else 0)

theorem join (hu : Can n e t u) (hv : Can n e t v) :
    Can n e t (fun i => .pair (u i) (v i)) :=
  (hu.pair hv).mono (.add (.of_le fun _ => le_rfl) (.of_le fun _ => le_rfl))

theorem post (hu : Can n e t u) (hv : Fast n u v) : Can n e t v :=
  (hu.comp hv).le (by simp)

theorem both {p q : I → Prop} (hp : Can n e t (fun i => bit (p i)))
    (hq : Can n e t (fun i => bit (q i))) : Can n e t (fun i => bit (p i ∧ q i)) :=
  post (join hp hq) (FastP.and (p := p) (q := q) (Can.fst _ _) (Can.snd _ _))

theorem scaled {x y : I → ℕ} (a b : ℕ) (px : Poly n x) (py : Poly n y)
    (hx : Can n e t (fun i => .nat (x i))) (hy : Can n e t (fun i => .nat (y i))) :
    Can n e t (fun i => bit (a*x i ≤ b*y i)) := by
  apply post (join hx hy)
  exact FastN.le ((FastN.const a).mul (Can.fst _ _)) ((FastN.const b).mul (Can.snd _ _))
    ((Poly.const a).mul px) ((Poly.const b).mul py)

theorem fast_select (f : ∀ i, Fin (len i) → Prop) (h : ∀ i, 0 < len i)
    (fl : FastN n e len) (sl : Slow n len)
    (hf : Fast n e (fun i => .tab fun a => bit (f i a))) :
    FastN n e (fun i => (select (h i) (f i)).val) := by
  have hl : MenuImpl.Quick n e len := ⟨fl,sl⟩
  have ht := Fast.get (f := fun z : Idx len => fun a => bit (f z.1 a))
    (len := len ∘ Sigma.fst) (Fast.extend hf len) (fun z => z.2) FastN.idx (sl.poly.comp _)
  have hg : FastP (n ∘ Sigma.fst) (ext e len) (fun z => holds (f z.1) z.2.val) := by
    apply ht.congr
    intro z; simp only [bit,holds_fin]
  exact ((hl.search (fun i => holds (f i)) hg).sub (.const 1)).fast

theorem select_can (f : ∀ i, Fin (len i) → Prop) (h : ∀ i, 0 < len i)
    (fl : FastN n e len) (sl : Slow n len) (ht : ∀ i, 0 < t i)
    (tests : Can (n ∘ Sigma.fst) (ext e len) (t ∘ Sigma.fst) (fun z => bit (f z.1 z.2))) :
    Can n e t (fun i => .nat (select (h i) (f i)).val) := by
  have flags := (Can.tabBound sl.poly fl (fun i a => bit (f i a)) ht tests).mono (Within.mul sl)
  apply post (join (Fast.any Can.id t) flags)
  exact fast_select f h (Fast.comp (Can.fst _ _) fl) sl (Can.snd _ _)

variable {l m : ℕ} {D : Domain} {d j s : I → ℕ}

theorem meter_ge (l n s : ℕ) (h : n < 2^(1097334*l*s)) : n ≤ meter l s :=
  h.le.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))

theorem collision_poly {p : ℕ} (T : ∀ i, Trial (n i) (d i)) (G : ∀ i, Rows p (j i) (d i)) :
    Poly n (fun i => collisions (T i) (G i)) :=
  ((Poly.const 2).mul ((Poly.self n).pow 2)).mono fun _ => collisions_initial ..

theorem test_can (C : Cover l D) [Fact C.p.Prime]
    (hscore : ScoreOK C m) (hcount : CountOK C.p) (T : ∀ i, Trial (n i) (d i))
    (G : ∀ i, Rows C.p (j i) (d i)) (M : ∀ i, Menu C.p m (d i)) (a : ∀ i, Fin (M i).len)
    (ht : Ready n d e T) (hg : MatrixOK n d e j G)
    (hg' : MatrixOK n d e (fun i => j i+1) (fun i => step (G i) ((M i).row (a i))))
    (hj : ∀ i, j i < s i) (hn : ∀ i, n i < 2^(1097334*l*s i)) :
    Can n e (fun i => meter l (s i)) (fun i => bit (good C (T i) (G i) (M i) (a i))) := by
  let G' := fun i => step (G i) ((M i).row (a i))
  have hcost : ∀ i, n i ≤ meter l (s i) := fun i => meter_ge _ _ _ (hn i)
  obtain ⟨px,hx⟩ := hscore T G' ht hg' hj hn
  obtain ⟨py,hy⟩ := hscore T G ht hg (fun i => (hj i).le) hn
  exact both (scaled C.p 8 (collision_poly T G') (collision_poly T G)
    ((hcount T G' ht hg').le hcost) ((hcount T G ht hg).le hcost))
    (scaled (C.p^(2*m)) (scale C m) px py hx hy)

end Boost.Search
