/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.PairBasic

noncomputable section
open scoped Classical
open Finset ThreeSum.TernaryPairedPotential ThreeSum.TernaryPairedSupport
namespace Boost

variable {n d j p l m : ℕ} {D : Domain}

private theorem tagged_weight_pos [Fact p.Prime] (L R : Fin m → Fin d → ℤ)
    (s t : Fin d) (hl : ∀ i, L i s = 1 ∧ L i t = 0) (hr : ∀ i, R i s = 0 ∧ R i t = 1)
    (hind : LinearIndependent (ZMod p) (taggedEndpoints (K := ZMod p)
      (fun i k => (L i k : ZMod p)) (fun i k => (R i k : ZMod p)))) :
    0 < rowWeight (Sum.elim L R) := by
  let A : (Fin m ⊕ Fin m) → Fin d → ZMod p := fun i k => (Sum.elim L R i k : ZMod p)
  let φ : (Fin d → ZMod p) →ₗ[ZMod p] (Fin d → ZMod p) × ZMod p × ZMod p :=
    LinearMap.id.prod ((LinearMap.proj s).prod (LinearMap.proj t))
  have he : φ ∘ A = taggedEndpoints (K := ZMod p)
      (fun i k => (L i k : ZMod p)) (fun i k => (R i k : ZMod p)) := by
    funext i
    change (A i,A i s,A i t) = _
    cases i with
    | inl i => simp [A,taggedEndpoints,(hl i).1,(hl i).2]
    | inr i => simp [A,taggedEndpoints,(hr i).1,(hr i).2]
  rw [← he] at hind
  exact rowWeight_pos_of_mod_independent _ (Int.castRingHom (ZMod p)) (hind.of_comp φ)

private theorem tuple_weight_zero {C : Cover l D} {T : Trial n d} {G : Rows C.p j d}
    {q : Request C n j} (hq : q ∈ requests C T G) (hzero : potential C T G m = 0)
    (e : Fin m → ↥(records C (clean T G) G q)) :
    rowWeight (Sum.elim (fun i => T.L (e i).val.1) (fun i => T.R (e i).val.2.1)) = 0 := by
  let e' : Fin m → ↥(records C T G q) :=
    fun i => ⟨(e i).val,clean_records C T G q (e i).property⟩
  unfold potential at hzero
  have hqzero := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hzero q hq
  exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hqzero e' (mem_univ _)

theorem support_cap (C : Cover l D) [Fact C.p.Prime] (T : Trial n d) (G : Rows C.p j d)
    (m : ℕ) (htags : T.Tags) (hmodes : T.Modes C.p) (hzero : potential C T G m = 0)
    (q : Request C n j) (hq : q ∈ requests C T G) :
    (support C (clean T G) G q).card ≤ 2*C.p^m := by
  let P := ↥(records C (clean T G) G q)
  let L : P → Fin d → ZMod C.p := fun r i => (T.L r.val.1 i : ZMod C.p)
  let R : P → Fin d → ZMod C.p := fun r i => (T.R r.val.2.1 i : ZMod C.p)
  let H := Matrix.mulVecLin G
  let mode : P → ℤ := fun r => T.l r.val.1 + T.r r.val.2.1
  have hrecord (r : P) := clean_records C T G q r.property
  have hl (r : P) := (mem_records.mp (hrecord r)).1
  have hr (r : P) := (mem_records.mp (hrecord r)).2.1
  have hroot (r : P) : H (L r + R r) = hash G (T.U q.2.1) := by
    rw [map_add]
    exact record_hash_sum hq (hrecord r)
  have hmode (a b : P) (h : L a + R a = L b + R b) : mode a = mode b :=
    hmodes _ (hl a) _ (hr a) _ (hl b) _ (hr b) (congrFun h)
  have hhash (a b : P) (h : H (L a) = H (L b)) : mode a = mode b := by
    have hh : H (R a) = H (R b) := by
      have he := (hroot a).trans (hroot b).symm
      rw [map_add,map_add,h] at he
      exact add_left_cancel he
    have hL : T.L a.val.1 = T.L b.val.1 :=
      clean_eq_of_hash_eq (G := G) (V := T.L) (S := T.Ls)
        (mem_records.mp a.property).1 (mem_records.mp b.property).1 h
    have hR : T.R a.val.2.1 = T.R b.val.2.1 :=
      clean_eq_of_hash_eq (G := G) (V := T.R) (S := T.Rs)
        (mem_records.mp a.property).2.1 (mem_records.mp b.property).2.1 hh
    apply hmode
    simp only [L,R,hL,hR]
  have he : support C (clean T G) G q = physicalSupport mode := by
    ext z
    simp only [support,physicalSupport,mem_image]
    constructor
    · rintro ⟨r,hr,h⟩
      exact ⟨⟨r,hr⟩,mem_univ _,h⟩
    · rintro ⟨r,_,h⟩
      exact ⟨r.val,r.property,h⟩
  rw [he]
  conv_rhs => rw [← ZMod.card C.p]
  apply physical_support_cap L R H _ mode m hroot hmode hhash
  intro e hind
  obtain ⟨s,t,htl,htr⟩ := htags
  have hpos := tagged_weight_pos (p := C.p) (fun i => T.L (e i).val.1)
    (fun i => T.R (e i).val.2.1) s t (fun i => htl _ (hl (e i))) (fun i => htr _ (hr (e i))) hind
  exact (Nat.ne_of_gt hpos) (tuple_weight_zero hq hzero e)

end Boost
