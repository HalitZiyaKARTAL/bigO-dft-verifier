/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Pull
import Submission.Boost.Radix

noncomputable section
open scoped Classical
namespace Boost
open Radix Finset

variable {I : Type} {n d j : I → ℕ} {e : I → Val}
  {S : ∀ i, Finset (Fin (n i))} {V : ∀ i, Fin (n i) → Fin (d i) → ℤ}
  {w : ∀ i, Fin (n i) → ℤ} {p : ℕ} [NeZero p] {G : ∀ i, Rows p (j i) (d i)}

instance boundedIntFintype (g : ℕ) : Fintype {z : ℤ // z.natAbs ≤ g} :=
  Fintype.ofInjective (fun z => (⟨(z.val + g).toNat, by have := z.property; omega⟩ : Fin (2*g+1)))
    (by intro x y h; apply Subtype.ext; have := x.property; have := y.property
        have he : (x.val+g).toNat = (y.val+g).toNat := congrArg Fin.val h
        omega)

theorem FastF.bounded {x : I → ℤ} {g : ℕ} (hx : FastZ n e x) (hb : ∀ i, (x i).natAbs ≤ g) :
    FastF n e (fun i => (⟨x i,hb i⟩ : {z : ℤ // z.natAbs ≤ g})) := by
  let pick (a : ℕ) : {z : ℤ // z.natAbs ≤ g} :=
    if h : ((a : ℤ) - g).natAbs ≤ g then ⟨a-g,h⟩ else ⟨0,by simp⟩
  have hd := (hx.add (.const g)).natAbs ((Poly.const (2*g)).mono fun i => by have := hb i; omega)
  apply FastF.ofNat _ pick hd (k := 2*g+1) (fun i => by have := hb i; omega)
  intro i
  have := hb i
  have he : (((x i + g).natAbs : ℤ) - g) = x i := by omega
  apply Subtype.ext
  simp only [pick,he,this,dif_pos]

theorem FastF.finSum {A : Type} [Fintype A] [AddCommMonoid A]
    (f : ∀ i, Fin (d i) → A) (sd : Slow n d) (fd : FastN n e d)
    (body : FastF (n ∘ Sigma.fst) (ext e d) (fun a => f a.1 a.2)) :
    FastF n e (fun i => ∑ k, f i k) := by
  let stage (i : I) (r : ℕ) := ∑ k ∈ initial (d i) r, f i k
  suffices h : FastF n e (fun i => stage i (d i)) by simpa only [stage,initial_full] using h
  refine Fast.iter (fun i k => item (stage i k)) fd sd ?_ ?_
  · simpa [stage, initial_zero] using (FastF.const (n := n) (e := e) (0 : A))
  · have he (a : Idx d) : stage a.1 (a.2.val+1) = f a.1 a.2 + stage a.1 a.2 := by
      simp only [stage, initial_succ, sum_insert (initial_notMem _)]
    simp_rw [he]
    exact FastF.zip (Fast.comp (Can.fst _ _) body) (Can.snd _ _) (· + ·)

theorem Feed.hash_fast (hf : Feed n d e S V w) (sd : Short n d) (fd : FastN n e d)
    (hg : MatrixOK n d e j G) : FastV (n ∘ Sigma.fst) (ext e n)
    (fun a => hash (G a.1) (V a.1 a.2)) := by
  obtain ⟨g,hg'⟩ := hf.small
  let f := (Sigma.fst : Idx n → I)
  let r := (Sigma.fst : Idx (j ∘ f) → Idx n)
  let c := (Sigma.fst : Idx (d ∘ f ∘ r) → Idx (j ∘ f))
  let env := ext (ext e n) (j ∘ f)
  let env' := ext env (d ∘ f ∘ r)
  have hg1 := hg.pull (f ∘ r) (env := env) (Can.fst _ _ |>.comp (Can.fst _ _) |>.le (by simp))
  have fr := hg1.row (fun z => z.2) (Can.snd _ _)
  have fx : FastV (n ∘ f ∘ r ∘ c) env' (fun z => G (f (r (c z))) (c z).2) :=
    Fast.extend fr (d ∘ f ∘ r)
  have fm := fx.get (fun z => z.2) (Can.snd _ _) (sd.poly.comp (f ∘ r ∘ c))
  let a (z : Idx (d ∘ f ∘ r)) : Idx (d ∘ f) := ⟨r (c z),z.2⟩
  have fv : FastZ (n ∘ f ∘ r ∘ c) env' (fun z => V (f (r (c z))) (r (c z)).2 z.2) :=
    Fast.comp (Fast.pair (Fast.comp (Can.fst _ _) (Can.fst _ _)) (Can.snd _ _)) (Fast.pull hf.digit a)
  have fvt := (FastF.bounded fv (fun z => hg' _ _ _)).map (fun v => (v.val : ZMod p))
  apply FastV.tab (Fast.extend hg.len n) (hg.short.slow.comp f)
  exact FastF.finSum (fun z k => G (f (r z)) z.2 k * (V (f (r z)) (r z).2 k : ZMod p))
    (sd.slow.comp (f ∘ r)) (Fast.extend (Fast.extend fd n) (j ∘ f)) (fm.zip fvt (· * ·))

end Boost
