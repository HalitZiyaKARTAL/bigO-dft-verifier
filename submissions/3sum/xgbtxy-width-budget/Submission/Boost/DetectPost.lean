/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.DetectChannels

noncomputable section
open scoped Classical
namespace Boost.Detect

open Finset

variable {l : ℕ} {D : Domain} (C : Cover l D) {I : Type}

def post {n d j : ℕ} (T : Trial n d) (G : Rows C.p j d) (q : Request C n j) : ℤ :=
  if T.u q.2.1 ∈ support C T G q then 1 else 0

def data {n d j : ℕ} (K : ℕ) (T : Trial n d) (G : Rows C.p j d) (q : Request C n j) : Val :=
  answers C T G q (powers K Prod.fst T.l) (powers K Prod.snd T.r)

variable {n d j : I → ℕ} {e : I → Val}

theorem channel_read (T : ∀ i, Trial (n i) (d i)) (G : ∀ i, Rows C.p (j i) (d i))
    (q : ∀ i, Request C (n i) (j i)) (K : ℕ)
    (h : Fast n e (fun i => data C K (T i) (G i) (q i))) (a b : ℕ) (ha : a ≤ 2*K) (hb : b ≤ 2*K) :
    FastZ n e (fun i => channel C (T i) (G i) (q i)
      (fun x => (T i).l x ^ a) (fun y => (T i).r y ^ b)) := by
  let c : Axes K := (⟨a, Nat.lt_succ_of_le ha⟩, ⟨b, Nat.lt_succ_of_le hb⟩)
  let ix : Fin (width K) := (Fintype.equivFin (Axes K)) c
  let entry (i : I) (t : Fin (width K)) := Val.num (channel C (T i) (G i) (q i)
    (powers K Prod.fst (T i).l t) (powers K Prod.snd (T i).r t))
  have hx := Fast.get (len := fun _ => width K) (f := entry) h (fun _ => ix)
    (FastN.const ix.val) (Poly.const (width K))
  apply hx.congr
  intro i
  dsimp only [entry, ix]
  rw [powers_at, powers_at]

theorem post_eval (T : ∀ i, Trial (n i) (d i)) (G : ∀ i, Rows C.p (j i) (d i))
    (q : ∀ i, Request C (n i) (j i)) (K : ℕ) (sj : Short n j)
    (pl : Poly (n ∘ Sigma.fst) (fun z : Idx n => ((T z.1).l z.2).natAbs))
    (pr : Poly (n ∘ Sigma.fst) (fun z : Idx n => ((T z.1).r z.2).natAbs))
    (ht : Value n e (fun i => (T i).u (q i).2.1))
    (h : Fast n e (fun i => data C K (T i) (G i) (q i)))
    (hs : ∀ i, (support C (T i) (G i) (q i)).card ≤ K) :
    FastZ n e (fun i => post C (T i) (G i) (q i)) := by
  have hf : FastP n e (fun i => (T i).u (q i).2.1 ∈ support C (T i) (G i) (q i)) := by
    refine membership_fast (fun i => records C (T i) (G i) (q i))
      (fun i => recMode (T i)) _ K ht hs ?_
    intro k hk
    simp_rw [moment_channels]
    apply Value.sum
    intro t htr
    have htk := mem_range.mp htr
    exact (Value.mul ⟨channel_read C T G q K h t (k-t) (by omega) (by omega),
      channel_poly C T G q sj pl pr t (k-t)⟩ (Value.const _))
  apply hf.congr
  intro i
  by_cases hm : (T i).u (q i).2.1 ∈ support C (T i) (G i) (q i) <;> simp [post, hm]

theorem post_fast (T : ∀ i, Trial (n i) (d i)) (G : ∀ i, Rows C.p (j i) (d i))
    (K : ℕ) (hr : Ready n d e T) (sj : Short n j)
    (hs : ∀ i q, q ∈ requests C (T i) (G i) → (support C (T i) (G i) q).card ≤ K) :
    FastZ (n ∘ Sigma.fst) (fun a : ReqIdx C T G =>
      .pair (ext e n ⟨a.1,a.2.val.2.1⟩) (data C K (T a.1) (G a.1) a.2.val))
      (fun a => post C (T a.1) (G a.1) a.2.val) := by
  let p : ReqIdx C T G → I := Sigma.fst
  let u (a : ReqIdx C T G) : Idx n := ⟨a.1,a.2.val.2.1⟩
  let v (z : Idx (n ∘ p)) : Idx n := ⟨p z.1,z.2⟩
  refine post_eval C (n := n ∘ p) (d := d ∘ p) (j := j ∘ p) (fun a => T (p a))
    (fun a => G (p a)) (fun a => a.2.val) K (sj.comp p)
    (hr.left.poly.comp v) (hr.right.poly.comp v) ?_ (Can.snd _ _)
    (fun a => hs _ _ a.2.property)
  exact ⟨Fast.comp (Can.fst _ _) (Fast.pull hr.target.mode u), hr.target.poly.comp u⟩

end Boost.Detect
