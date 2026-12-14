/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Digits
import Submission.Boost.MenuMath

noncomputable section
open scoped Classical
namespace Boost.MenuImpl
open ThreeSum TernaryExtensionEncoding LightPairSearch Finset

variable {I : Type} {n len a b : I → ℕ} {e : I → Val} {pred : I → Prop}

structure Quick (n : I → ℕ) (e : I → Val) (f : I → ℕ) : Prop where
  fast : FastN n e f
  slow : Slow n f

theorem Quick.poly (ha : Quick n e a) : Poly n a := ha.slow.poly

theorem Quick.const (c : ℕ) : Quick n e (fun _ => c) := ⟨.const _, .const _⟩

theorem Quick.add (ha : Quick n e a) (hb : Quick n e b) :
    Quick n e (fun i => a i + b i) := ⟨ha.fast.add hb.fast, ha.slow.add hb.slow⟩

theorem Quick.mul (ha : Quick n e a) (hb : Quick n e b) :
    Quick n e (fun i => a i * b i) := ⟨ha.fast.mul hb.fast, ha.slow.mul hb.slow⟩

theorem Quick.sub (ha : Quick n e a) (hb : Quick n e b) : Quick n e (fun i => a i - b i) :=
  ⟨ha.fast.sub hb.fast ha.poly hb.poly, ha.slow.mono fun _ => Nat.sub_le _ _⟩

theorem Quick.div (ha : Quick n e a) (hb : Quick n e b) : Quick n e (fun i => a i / b i) :=
  ⟨ha.fast.div hb.fast ha.poly hb.poly, ha.slow.mono fun _ => Nat.div_le_self _ _⟩

theorem Quick.mod (ha : Quick n e a) (hb : Quick n e b) : Quick n e (fun i => a i % b i) :=
  ⟨ha.fast.mod hb.fast ha.poly hb.poly, ha.slow.mono fun _ => Nat.mod_le _ _⟩

theorem Quick.eq (ha : Quick n e a) (hb : Quick n e b) : FastP n e (fun i => a i = b i) :=
  ha.fast.eq hb.fast ha.poly hb.poly

theorem Quick.le (ha : Quick n e a) (hb : Quick n e b) : FastP n e (fun i => a i ≤ b i) :=
  ha.fast.le hb.fast ha.poly hb.poly

theorem Quick.lt (ha : Quick n e a) (hb : Quick n e b) : FastP n e (fun i => a i < b i) :=
  ha.fast.lt hb.fast ha.poly hb.poly

theorem Quick.ite [DecidablePred pred] (hp : FastP n e pred) (ha : Quick n e a)
    (hb : Quick n e b) : Quick n e (fun i => if pred i then a i else b i) :=
  ⟨hp.iteN ha.fast hb.fast, (ha.slow.add hb.slow).mono fun i => by split <;> omega⟩

theorem Quick.ext (ha : Quick n e a) (len : I → ℕ) :
    Quick (n ∘ Sigma.fst) (Boost.ext e len) (a ∘ Sigma.fst) :=
  ⟨Fast.extend ha.fast len, ha.slow.comp Sigma.fst⟩

theorem Quick.idx (hl : Quick n e len) :
    Quick (n ∘ Sigma.fst) (Boost.ext e len) (fun z => z.2.val) :=
  ⟨FastN.idx, hl.slow.index⟩

theorem Quick.iter (hl : Quick n e len) (stage : I → ℕ → ℕ)
    (init : Quick n e (fun i => stage i 0))
    (hs : Slow (n ∘ Sigma.fst) (fun z : Idx len => stage z.1 z.2.val))
    (hf : Slow n (fun i => stage i (len i)))
    (body : ∀ env : Idx len → Val, Fast (n ∘ Sigma.fst) env (Boost.ext e len) →
      Quick (n ∘ Sigma.fst) env (fun z => stage z.1 z.2.val) →
      Quick (n ∘ Sigma.fst) env (fun z => stage z.1 (z.2.val+1))) :
    Quick n e (fun i => stage i (len i)) := by
  refine ⟨Fast.iter (fun i k => .nat (stage i k)) hl.fast hl.slow init.fast ?_, hf⟩
  exact (body _ (Can.fst _ _) ⟨Can.snd _ _, hs⟩).fast

theorem Quick.rebase {u : I → Val} (ha : Quick n e a) (hu : Fast n u e) : Quick n u a :=
  ⟨Fast.comp hu ha.fast, ha.slow⟩

theorem Quick.sum (hl : Quick n e len) (f : I → ℕ → ℕ)
    (hf : Quick (n ∘ Sigma.fst) (Boost.ext e len) (fun z => f z.1 z.2.val)) :
    Quick n e (fun i => ∑ j ∈ range (len i), f i j) := by
  have hs : Slow n (fun i => ∑ j ∈ range (len i), f i j) := by
    obtain ⟨k, hk⟩ := hf.slow
    have hpow : Slow n (fun i => ((n i).log2+2)^k) := ⟨k, fun _ => le_rfl⟩
    apply (hl.slow.mul hpow).mono
    intro i
    calc
      _ ≤ ∑ _j ∈ range (len i), ((n i).log2+2)^k :=
        sum_le_sum fun j hj => hk ⟨i, ⟨j, mem_range.mp hj⟩⟩
      _ = _ := by simp
  refine hl.iter (fun i k => ∑ j ∈ range k, f i j) ?_ ?_ hs ?_
  · simpa using Quick.const (n := n) (e := e) 0
  · apply (hs.comp Sigma.fst).mono
    exact fun z => sum_le_sum_of_subset_of_nonneg (range_mono z.2.isLt.le) (by intros; omega)
  · intro env hu hprev
    simp only [sum_range_succ]
    exact hprev.add (hf.rebase hu)

theorem Quick.search (hl : Quick n e len) (good : I → ℕ → Prop) [∀ i, DecidablePred (good i)]
    (hg : FastP (n ∘ Sigma.fst) (Boost.ext e len) (fun z => good z.1 z.2.val)) :
    Quick n e (fun i => first (good i) (len i)) := by
  refine hl.iter (fun i k => first (good i) k) ?_ ?_ ?_ ?_
  · simp only [first]
    exact Quick.const _
  · exact hl.slow.index.mono fun _ => first_le ..
  · exact hl.slow.mono fun _ => first_le ..
  · intro env hu hprev
    simp only [first]
    have hguard := (hprev.eq (.const 0)).and (Fast.comp hu hg)
    exact Quick.ite hguard ((hl.idx.rebase hu).add (.const 1)) hprev

theorem Quick.all (hl : Quick n e len) (good : I → ℕ → Prop)
    (hg : FastP (n ∘ Sigma.fst) (Boost.ext e len) (fun z => good z.1 z.2.val)) :
    FastP n e (fun i => ∀ j < len i, good i j) := by
  have hfirst := hl.search (fun i j => ¬good i j) hg.not
  simpa only [(first_spec _ _).1, not_not] using hfirst.eq (.const 0)

theorem Quick.digit (p : ℕ) (ha : Quick n e a) (hb : Quick n e b) :
    Quick n e (fun i => codeDigits (p := p) (a i) (b i)) := by
  refine Quick.mod (b := fun _ => p) (a := fun i => a i / p^(b i)) ?_ (.const p)
  refine hb.iter (fun i k => a i / p^k) ?_ ?_ ?_ ?_
  · simpa using ha
  · exact (ha.slow.comp Sigma.fst).mono fun _ => Nat.div_le_self ..
  · exact ha.slow.mono fun _ => Nat.div_le_self ..
  · intro env hu hprev
    simp only [pow_succ, ← Nat.div_div_eq_div_mul]
    exact hprev.div (.const _)

end Boost.MenuImpl
