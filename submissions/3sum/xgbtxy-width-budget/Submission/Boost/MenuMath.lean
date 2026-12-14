/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Rows
import Submission.ThreeSum.TernaryExtensionSeedSemantics

noncomputable section
open scoped Classical
namespace Boost.MenuImpl
open ThreeSum TernaryExtensionEncoding TernaryOriginalRowMenu LightPairSearch
open LightExtensionSeedRow Finset Polynomial

variable (p : ℕ) [Fact p.Prime]

def modulusCode (t : ℕ) : ℕ :=
  first (fun c => Irreducible (monicOfCode (p := p) t c)) (p^t) - 1

theorem modulusCode_spec {t : ℕ} (ht : 0 < t) :
    modulusCode p t < p^t ∧ Irreducible (monicOfCode (p := p) t (modulusCode p t)) := by
  let good := fun c => Irreducible (monicOfCode (p := p) t c)
  obtain ⟨a, ha, hgood⟩ := exists_irreducible_code (p := p) t ht
  have hs := first_spec good (p^t)
  have hn : first good (p^t) ≠ 0 := fun h => hs.1.mp h a ha hgood
  obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hcode : modulusCode p t = c := by
    change first good (p^t) - 1 = c
    rw [hc, Nat.succ_sub_one]
  rw [hcode]
  exact ⟨(hs.2 c hc).1, (hs.2 c hc).2.1⟩

def mulCode (t c x y : ℕ) : ℕ :=
  let q := p^t
  (first (goodCode q (quotientGood (p := p) t c x y)) (q*q) - 1) % q

def cell (t c a j : ℕ) : ℕ :=
  trajectory (mulCode p t c) (a / p^t) (a % p^t) j % p

variable {p} {f : (ZMod p)[X]}

def seedIndex (hf : f.Monic) :
    (AdjoinRoot f × AdjoinRoot f) ≃ Fin ((p^f.natDegree)*(p^f.natDegree)) :=
  (Equiv.prodCongr (encodedEquiv hf) (encodedEquiv hf)).trans finProdFinEquiv

theorem trajectory_eq (hf : f.Monic) (ht : 0 < f.natDegree)
    {c : ℕ} (hc : c < p^f.natDegree) (hm : monicOfCode (p := p) f.natDegree c = f)
    (x y : AdjoinRoot f) (j : ℕ) :
    trajectory (mulCode p f.natDegree c) (encode hf x) (encode hf y) j =
      trajectory (encodedMul hf) (encode hf x) (encode hf y) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [trajectory, trajectory, ih]
    have hj := trajectory_lt (encodedMul hf) (encode_lt hf x) (encode_lt hf y)
      (fun a _ b _ => encodedMul_lt hf a b) j
    exact (first_quotient_code hf ht hc hj (encode_lt hf x) hm).2

theorem cell_eq [Fact (Irreducible f)] [Fintype (AdjoinRoot f)]
    (hf : f.Monic) (ht : 0 < f.natDegree)
    {c : ℕ} (hc : c < p^f.natDegree) (hm : monicOfCode (p := p) f.natDegree c = f)
    {d : ℕ} (seed : AdjoinRoot f × AdjoinRoot f) (j : Fin d) :
    (cell p f.natDegree c (seedIndex hf seed).val j.val : ZMod p) =
      seedRow d (constantCoefficient hf ht) seed j := by
  rcases seed with ⟨x, y⟩
  have hindex : (seedIndex hf (x,y)).val = encode hf y + p^f.natDegree * encode hf x := rfl
  unfold cell
  rw [hindex, Nat.add_mul_div_left _ _ (pow_pos (Fact.out : p.Prime).pos _),
    Nat.div_eq_of_lt (encode_lt hf y), Nat.zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (encode_lt hf y), trajectory_eq hf ht hc hm,
    trajectory_rowMenu hf ht d x y j, ZMod.natCast_zmod_val]

set_option maxHeartbeats 1000000 in
theorem even [Fact (Irreducible f)] (hf : f.Monic) {t c d k : ℕ}
    (hdeg : f.natDegree = t) (ht : 0 < t) (hc : c < p^t)
    (hm : monicOfCode (p := p) t c = f) (hs : 8*d*p^(2*k) ≤ p^t)
    (v : Fin k → Fin d → ZMod p) (hv : LinearIndependent (ZMod p) v)
    (r : Fin k → ZMod p) :
    p^k * (univ.filter (fun a : Fin ((p^t)*(p^t)) =>
      ∀ i, ∑ j : Fin d, (cell p t c a.val j.val : ZMod p) * v i j = r i)).card ≤
      2*((p^t)*(p^t)) := by
  subst t
  let _ : Fintype (AdjoinRoot f) := Fintype.ofEquiv _ (encodedEquiv hf).symm
  have hcard : Fintype.card (AdjoinRoot f) = p^f.natDegree := by
    rw [← Nat.card_eq_fintype_card, extension_card hf]
  let ℓ := constantCoefficient hf ht
  have hbound := menuEvent_nine_eighths ℓ (constantCoefficient_ne_zero hf ht) v hv r
    (by rw [ZMod.card, hcard]; exact hs)
  rw [ZMod.card, hcard, pow_two, Nat.mul_assoc 8] at hbound
  have heq : (menuEvent ℓ v r).card = (univ.filter
      (fun a : Fin ((p^f.natDegree)*(p^f.natDegree)) =>
        ∀ i, ∑ j : Fin d, (cell p f.natDegree c a.val j.val : ZMod p) * v i j = r i)).card := by
    apply card_equiv (seedIndex hf)
    intro seed
    simp only [menuEvent, mem_filter, mem_univ, true_and, cell_eq hf ht hc hm, row_eq_dot, ℓ]
    simp_rw [mul_comm]
  rw [← heq]
  omega

def make (p m d : ℕ) [Fact p.Prime] : Menu p m d where
  len := (p^menuDegree p d m)*(p^menuDegree p d m)
  pos := Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (pow_pos (Fact.out : p.Prime).pos _)
  row a j := (cell p (menuDegree p d m) (modulusCode p (menuDegree p d m)) a.val j.val : ZMod p)
  even k hk v hv r := by
    have ht := menuDegree_pos (p := p) d m
    obtain ⟨hc, hirr⟩ := modulusCode_spec p ht
    let _ : Fact (Irreducible (monicOfCode (p := p) (menuDegree p d m)
        (modulusCode p (menuDegree p d m)))) := ⟨hirr⟩
    have hs : 8*d*p^(2*k) ≤ p^menuDegree p d m := by
      refine le_trans ?_ (menu_field_lower (p := p) d m)
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ _))
        (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega))
    exact even (f := monicOfCode (p := p) (menuDegree p d m) (modulusCode p (menuDegree p d m)))
      (monicCandidate_monic _) (monicCandidate_degree _) ht hc rfl hs v hv r

end Boost.MenuImpl
