/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.TensorGrid
import Submission.Boost.Radix

noncomputable section
open scoped Classical
namespace Boost.Tensor

variable {I : Type} {n s b : I → ℕ} {e : I → Val} {l : ℕ} {D : Domain} {K : Kernel l D}
  {a : ∀ i, Fin (s i) → Finset D.W} {c : ∀ i, Group l (s i)}
  {h : ∀ i, (Fin (s i) → D.W) → ℤ} {P : ∀ i, (Fin (s i) → D.W) → Prop}
  {x : ∀ i, Fin (s i) → D.W}

theorem write_bucket (ss : Short n s) (fs : FastN n e s) (fa : FastV n e a)
    (ev : Eval n e P h) (ok : ∀ i u, (∀ j, u j ∈ a i j) → P i u) :
    Can n e (fun i => ∏ j, (a i j).card) (fun i => bucket (a i) (h i)) := by
  let len (i : I) := ∏ j, (a i j).card
  let words (t : Idx len) := (Radix.enum (a t.1) t.2).val
  have ss' : Short (n ∘ Sigma.fst) (fun t : Idx len => s t.1) := ss.comp _
  have fs' : FastN (n ∘ Sigma.fst) (ext e len) (fun t => s t.1) := Fast.extend fs _
  have fa' : FastV (n ∘ Sigma.fst) (ext e len) (fun t => a t.1) := Fast.extend fa _
  have fw : FastV (n ∘ Sigma.fst) (ext e len) words :=
    Radix.enum_fast ss' fs' fa' (k := fun t => t.2) FastN.idx
  have fh := ev Sigma.fst words (Can.fst _ _) fw
    (fun t => ok _ _ (Radix.enum (a t.1) t.2).property)
  exact Can.histFast (Radix.length_poly ss a) (Radix.length_fast ss fs fa)
    (fun i t => Radix.code ((Radix.enum (a i) t).val))
    (fun i t => h i ((Radix.enum (a i) t).val)) (Radix.code_poly ss' words)
    (Fast.pair (Radix.code_fast ss' fs' fw) fh)

theorem read_bucket (ss : Short n s) (fs : FastN n e s)
    (fa : Fast n e (fun i => bucket (a i) (h i))) (fx : FastV n e x)
    (hx : ∀ i j, x i j ∈ a i j) : FastZ n e (fun i => h i (x i)) := by
  unfold bucket Val.hist at fa
  apply (Fast.read fa (Radix.code_fast ss fs fx) (Radix.code_poly ss x)).congr
  intro i
  exact congrArg Val.num (bucket_eq (a i) (h i) (x i) (hx i))

theorem write_cell (K : Kernel l D) (priv : Bool) (ss : Short n s) (fs : FastN n e s)
    (fa : FastV n e a) (fc : FastV n e c) (ev : Eval n e P h)
    (hb : ∀ i, enabled K priv (c i) → (∏ j, (tile K (a i) (c i) j).card) ≤ b i)
    (ok : ∀ i u, enabled K priv (c i) → (∀ j, u j ∈ tile K (a i) (c i) j) → P i u) :
    Can n e b (fun i => cell K priv (a i) (h i) (c i)) := by
  apply Can.cond (fast_enabled K priv ss fs fc)
  · let p := fun i : {i // enabled K priv (c i)} => i.val
    have fa' : FastV (n ∘ p) (e ∘ p) (fun i => tile K (a (p i)) (c (p i))) :=
      Fast.pull (fast_tile K ss fs fa fc) p
    have build := write_bucket (ss.comp p) (Fast.pull fs p) fa'
      (ev.transport p Can.id) (fun i u => ok _ u i.property)
    apply (build.le (s := b ∘ p) fun i => hb _ i.property).congr
    intro i
    simp only [cell, Function.comp_apply, p, if_pos i.property]
  · apply (Fast.any (Can.const 0) _).congr
    intro i
    simp only [cell, if_neg i.property]

theorem write_grid (K : Kernel l D) (priv : Bool) (ss : Short n s) (fs : FastN n e s)
    (fa : FastV n e a) (ev : Eval n e P h) (pos : ∀ i, 0 < b i)
    (hb : ∀ i (c : Group l (s i)), enabled K priv c → (∏ j, (tile K (a i) c j).card) ≤ b i)
    (ok : ∀ i (c : Group l (s i)) u, enabled K priv c → (∀ j, u j ∈ tile K (a i) c j) → P i u) :
    Can n e (fun i => groups l (s i) * b i) (fun i => grid K priv (a i) (h i)) := by
  let M := Fintype.card (Fin (2^l+1))
  let len := fun i => M ^ s i
  let cs (t : Idx len) : Group l (s t.1) := Radix.all (s t.1) t.2
  have ss' : Short (n ∘ Sigma.fst) (fun t : Idx len => s t.1) := ss.comp _
  have fs' : FastN (n ∘ Sigma.fst) (ext e len) (fun t => s t.1) := Fast.extend fs _
  have fa' : FastV (n ∘ Sigma.fst) (ext e len) (fun t => a t.1) := Fast.extend fa _
  have fc : FastV (n ∘ Sigma.fst) (ext e len) cs :=
    Radix.all_fast ss' fs' (A := Fin (2^l+1)) (k := fun t => t.2) FastN.idx
  have body := write_cell (b := b ∘ Sigma.fst) K priv ss' fs' fa' fc
    (ev.transport Sigma.fst (Can.fst _ _)) (fun t => hb t.1 (cs t)) (fun t => ok t.1 (cs t))
  apply (Can.tabBound (ss.pow M) (FastN.pow (.const M) fs ss.slow)
    (fun i k => cell K priv (a i) (h i) (Radix.all (s i) k)) pos body).le
  intro i
  simp only [M, groups, Fintype.card_fin, le_refl]

theorem read_grid (K : Kernel l D) (priv : Bool) (ss : Short n s) (fs : FastN n e s)
    (fg : Fast n e (fun i => grid K priv (a i) (h i))) (fx : FastV n e x)
    (hen : ∀ i, enabled K priv (tags K (x i))) (hx : ∀ i j, x i j ∈ a i j) :
    FastZ n e (fun i => h i (x i)) := by
  have ft := fast_tags K ss fs fx
  have read := Fast.get (f := fun i k => cell K priv (a i) (h i) (Radix.all (s i) k)) fg
    (fun i => (Radix.all (s i)).symm (tags K (x i))) (Radix.rank_fast ss fs ft)
    (ss.pow (Fintype.card (Fin (2^l+1))))
  have fb : Fast n e (fun i => bucket (tile K (a i) (tags K (x i))) (h i)) := by
    apply read.congr
    intro i
    simp only [Equiv.apply_symm_apply, cell, if_pos (hen i)]
  exact read_bucket ss fs fb fx (fun i => mem_tile.mpr ⟨hx i,rfl⟩)

end Boost.Tensor
