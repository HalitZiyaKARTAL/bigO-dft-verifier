/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.MenuLoops

noncomputable section
open scoped Classical
namespace Boost.MenuImpl
open ThreeSum TernaryExtensionEncoding LightPairSearch LightExtensionSeedRow
open LightPolynomialCoefficient LightPolynomialProductCheck

variable {I : Type} {n t c a b l m k x y h r : I → ℕ} {e : I → Val}

theorem Quick.coeff (p : ℕ) (ha : Quick n e a) (hb : Quick n e b)
    (hl : Quick n e l) (hm : Quick n e m) (hk : Quick n e k) :
    Quick n e (fun i => LightPolynomialCoefficient.coefficient p (codeDigits (p := p) (a i))
      (codeDigits (p := p) (b i)) (l i) (m i) (k i)) := by
  unfold LightPolynomialCoefficient.coefficient rawCoefficient
  refine Quick.mod ?_ (.const p)
  refine hl.sum (fun i => term (codeDigits (p := p) (a i)) (codeDigits (p := p) (b i))
    (m i) (k i)) ?_
  have hd := (hk.ext l).sub hl.idx
  have hp := (hl.idx.le (hk.ext l)).and (hd.lt (hm.ext l))
  exact Quick.ite hp (((ha.ext l).digit p hl.idx).mul ((hb.ext l).digit p hd)) (.const 0)

theorem Quick.product (p : ℕ) (ha : Quick n e a) (hb : Quick n e b) (hc : Quick n e c)
    (hl : Quick n e l) (hm : Quick n e m) (hk : Quick n e k) :
    FastP n e (fun i => Valid p (codeDigits (p := p) (a i)) (codeDigits (p := p) (b i))
      (codeDigits (p := p) (c i)) (l i) (m i) (k i)) := by
  unfold Valid
  apply hk.all
  exact ((hc.ext k).digit p hk.idx).eq (Quick.coeff p (ha.ext k) (hb.ext k)
    (hl.ext k) (hm.ext k) hk.idx)

theorem Quick.quotient (p : ℕ) (ht : Quick n e t) (hq : Quick n e (fun i => p^t i))
    (hc : Quick n e c) (hx : Quick n e x) (hy : Quick n e y) (hh : Quick n e h) (hr : Quick n e r) :
    FastP n e (fun i => quotientGood (p := p) (t i) (c i) (x i) (y i) (h i) (r i)) := by
  let len := fun i => 2*t i
  have hl : Quick n e len := (Quick.const 2).mul ht
  unfold quotientGood Valid
  apply hl.all
  have hhf := Quick.coeff p (hh.ext len) ((hc.add hq).ext len)
    (ht.ext len) ((ht.add (.const 1)).ext len) hl.idx
  have hexp := (hhf.add ((hr.ext len).digit p hl.idx)).mod (.const p)
  exact hexp.eq (Quick.coeff p (hx.ext len) (hy.ext len) (ht.ext len) (ht.ext len) hl.idx)

theorem Quick.mulCode (p : ℕ) (ht : Quick n e t) (hq : Quick n e (fun i => p^t i))
    (hc : Quick n e c) (hx : Quick n e x) (hy : Quick n e y) :
    Quick n e (fun i => MenuImpl.mulCode p (t i) (c i) (x i) (y i)) := by
  let len := fun i => p^t i * p^t i
  have hl : Quick n e len := hq.mul hq
  unfold MenuImpl.mulCode
  refine Quick.mod (Quick.sub ?_ (.const 1)) hq
  apply hl.search
  exact Quick.quotient p (ht.ext len) (hq.ext len) (hc.ext len) (hx.ext len) (hy.ext len)
    (hl.idx.div (hq.ext len)) (hl.idx.mod (hq.ext len))

def noFactor (p t c : ℕ) : Prop :=
  ∀ j < t, j = 0 ∨ ∀ u < p^j, ∀ v < p^(t-j), ¬Valid p
    (codeDigits (p := p) (u + p^j)) (codeDigits (p := p) (v + p^(t-j)))
    (codeDigits (p := p) (c + p^t)) (j+1) (t-j+1) (2*t)

theorem noFactor_iff {p t c : ℕ} [Fact p.Prime] (ht : 0 < t) (hc : c < p^t) :
    noFactor p t c ↔ Irreducible (monicOfCode (p := p) t c) := by
  rw [irreducible_code_iff ht]
  constructor
  · intro h j hj hjt u hu v hv heq
    exact ((h j hjt).resolve_left hj.ne' u hu v hv) ((factor_check_iff ht hjt hc hu hv).mpr heq)
  · intro h j hjt
    by_cases hj : j = 0
    · exact .inl hj
    · exact .inr fun u hu v hv hvalid => h j (Nat.pos_of_ne_zero hj) hjt u hu v hv
        ((factor_check_iff ht hjt hc hu hv).mp hvalid)

variable (p : ℕ) [Fact p.Prime]

theorem Quick.pow_le (_ht : Quick n e t) (hq : Quick n e (fun i => p^t i))
    (hk : Quick n e k) (hle : ∀ i, k i ≤ t i) : Quick n e (fun i => p^k i) :=
  ⟨(FastN.const p).pow hk.fast hk.slow,
    hq.slow.mono fun i => Nat.pow_le_pow_right (Fact.out : p.Prime).pos (hle i)⟩

theorem Quick.noFactor (ht : Quick n e t) (hq : Quick n e (fun i => p^t i)) (hc : Quick n e c) :
    FastP n e (fun i => MenuImpl.noFactor p (t i) (c i)) := by
  unfold MenuImpl.noFactor
  apply ht.all
  refine (ht.idx.eq (.const 0)).or ?_
  let l := fun z : Idx t => p^z.2.val
  let m := fun z : Idx t => p^(t z.1 - z.2.val)
  have hd := (ht.ext t).sub ht.idx
  have hl : Quick (n ∘ Sigma.fst) (Boost.ext e t) l := Quick.pow_le p
    (ht.ext t) (hq.ext t) ht.idx fun z => z.2.isLt.le
  have hm : Quick (n ∘ Sigma.fst) (Boost.ext e t) m := Quick.pow_le p
    (ht.ext t) (hq.ext t) hd fun _ => Nat.sub_le ..
  apply hl.all
  apply (hm.ext l).all
  apply FastP.not
  exact Quick.product p ((hl.idx.add (hl.ext l)).ext (m ∘ Sigma.fst))
    ((hm.ext l).idx.add ((hm.ext l).ext (m ∘ Sigma.fst)))
    ((((hc.add hq).ext t).ext l).ext (m ∘ Sigma.fst))
    (((ht.idx.add (.const 1)).ext l).ext (m ∘ Sigma.fst))
    (((hd.add (.const 1)).ext l).ext (m ∘ Sigma.fst))
    (((((Quick.const 2).mul ht).ext t).ext l).ext (m ∘ Sigma.fst))

theorem Quick.modulusCode (ht : Quick n e t) (hq : Quick n e (fun i => p^t i))
    (hpos : ∀ i, 0 < t i) : Quick n e (fun i => MenuImpl.modulusCode p (t i)) := by
  unfold MenuImpl.modulusCode
  refine Quick.sub ?_ (.const 1)
  apply hq.search
  apply (Quick.noFactor p (ht.ext _) (hq.ext _) hq.idx).congr
  intro z
  simp only [Function.comp_apply, noFactor_iff (hpos z.1) z.2.isLt]

theorem Quick.cell (ht : Quick n e t) (hq : Quick n e (fun i => p^t i)) (hc : Quick n e c)
    (ha : Quick n e a) (hk : Quick n e k) : Quick n e (fun i => MenuImpl.cell p (t i) (c i) (a i) (k i)) := by
  let stage := fun i => trajectory (MenuImpl.mulCode p (t i) (c i)) (a i / p^t i) (a i % p^t i)
  have hs (i : I) (j : ℕ) : stage i j < p^t i := by
    cases j with
    | zero => exact Nat.mod_lt _ (pow_pos (Fact.out : p.Prime).pos _)
    | succ j => exact Nat.mod_lt _ (pow_pos (Fact.out : p.Prime).pos _)
  suffices hstage : Quick n e (fun i => stage i (k i)) from hstage.mod (.const p)
  refine hk.iter stage (ha.mod hq) ((hq.slow.comp Sigma.fst).mono fun _ => (hs _ _).le)
    (hq.slow.mono fun _ => (hs _ _).le) ?_
  intro env hu hprev
  exact Quick.mulCode p ((ht.ext k).rebase hu) ((hq.ext k).rebase hu) ((hc.ext k).rebase hu)
    hprev (((ha.div hq).ext k).rebase hu)

theorem menu_ok (m : ℕ) : MenuOK p m (fun d => make p m d) := by
  intro I n d e sd fd
  have hd : Quick n e d := ⟨fd, sd⟩
  have hb := ((Quick.const 8).mul (hd.add (.const 1))).mul (.const (p^(4*m)))
  have hp := (Fact.out : p.Prime).one_lt
  let t := fun i => menuDegree p (d i) m
  have ht : Quick n e t := ⟨hb.fast.clog hb.poly p hp, (hb.poly.clog p hp).slow⟩
  have hq : Quick n e (fun i => p^t i) :=
    ⟨(FastN.const p).pow ht.fast ht.slow,
      ((Slow.const (8*p^(4*m+1))).mul (sd.add (.const 1))).mono fun _ => menu_field_upper ..⟩
  have hlen := hq.mul hq
  refine ⟨hlen.slow, hlen.fast, ?_⟩
  intro a j fa fj
  have hc := Quick.modulusCode p ht hq fun _ => menuDegree_pos ..
  have ha : Quick n e (fun i => (a i).val) := ⟨fa, hlen.slow.mono fun i => (a i).isLt.le⟩
  have hj : Quick n e (fun i => (j i).val) := ⟨fj, sd.mono fun i => (j i).isLt.le⟩
  apply (Quick.cell p ht hq hc ha hj).fast.congr
  intro i
  change Val.nat (MenuImpl.cell p (t i) _ _ _) = Val.nat ((MenuImpl.cell p (t i) _ _ _ : ZMod p).val)
  rw [ZMod.val_natCast, MenuImpl.cell, Nat.mod_mod]

end Boost.MenuImpl

namespace Boost

theorem menu_exists (p m : ℕ) [Fact p.Prime] : ∃ M : ∀ d, Menu p m d, MenuOK p m M :=
  ⟨fun d => MenuImpl.make p m d, MenuImpl.menu_ok p m⟩

end Boost
