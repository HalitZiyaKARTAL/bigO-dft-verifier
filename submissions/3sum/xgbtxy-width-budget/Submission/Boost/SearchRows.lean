/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.SearchTests

noncomputable section
open scoped Classical
namespace Boost.Search

variable {I : Type} {n d j s : I → ℕ} {e : I → Val}
  {l m p : ℕ} {D : Domain}

theorem empty_matrix [NeZero p] (G : ∀ i, Rows p 0 (d i)) :
    Fast n e (fun i => matrix (G i)) := by
  apply Fast.tab (FastN.const 0) (Slow.const 0) (fun i a => vec (G i a))
  apply (Can.const 0).congr
  exact fun z => Fin.elim0 z.2

theorem append_row [NeZero p] (G : ∀ i, Rows p (j i) (d i)) (row : ∀ i, Fin (d i) → ZMod p)
    (hg : MatrixOK n d e j G) (hr : FastV n e row) :
    MatrixOK n d e (fun i => j i+1) (fun i => step (G i) (row i)) := by
  let len := fun i => j i+1
  have sl : Short n len := hg.short.add (.const 1)
  have fl : FastN n e len := hg.len.add (.const 1)
  refine ⟨sl,fl,Fast.tab fl sl.slow (fun i t => vec (step (G i) (row i) t)) ?_⟩
  have test : FastP (n ∘ Sigma.fst) (ext e len) (fun z => z.2.val < j z.1) :=
    FastN.lt FastN.idx (Fast.extend hg.len len) sl.poly.index (hg.short.poly.comp Sigma.fst)
  apply Can.cond test
  · let A := {z : Idx len // z.2.val < j z.1}
    let u : A → I := fun z => z.val.1
    let a : ∀ z : A, Fin (j (u z)) := fun z => ⟨z.val.2.val,z.property⟩
    have hold : MatrixOK (n ∘ u) (d ∘ u) (fun z => ext e len z.val) (j ∘ u) (fun z => G (u z)) :=
      hg.pull u (Can.fst _ _)
    apply (hold.row a (Can.snd _ _)).congr
    intro z
    change vec (G (u z) (a z)) = vec (step (G (u z)) (row (u z)) (a z).castSucc)
    simp only [step,Fin.snoc_castSucc]
  · apply (Fast.pull (Fast.extend hr len) Subtype.val).congr
    intro z
    change vec (row z.val.1) = vec (step (G z.val.1) (row z.val.1) z.val.2)
    rw [Fin.eq_last_of_not_lt z.property,step,Fin.snoc_last]

theorem menu_row [Fact p.Prime] {M : ∀ d, Menu p m d} (ok : MenuOK p m M)
    (sd : Slow n d) (fd : FastN n e d) (a : ∀ i, Fin (M (d i)).len)
    (fa : FastN n e (fun i => (a i).val)) : FastV n e (fun i => (M (d i)).row (a i)) := by
  refine FastV.tab fd sd _ ?_
  have h := (ok (sd.comp (Sigma.fst : Idx d → I)) (Fast.extend fd d)).2.2
    (fun z => a z.1) (fun z => z.2) (Fast.extend fa d) FastN.idx
  exact FastF.ofNat _ (fun x : ℕ => (x : ZMod p)) h (fun _ => ZMod.val_lt _)
    (fun _ => ZMod.natCast_zmod_val _)

variable (C : Cover l D) [Fact C.p.Prime] {M : ∀ d, Menu C.p m d}

theorem advance_can (ok : MenuOK C.p m M) (hscore : ScoreOK C m) (hcount : CountOK C.p)
    (T : ∀ i, Trial (n i) (d i)) (G : ∀ i, Rows C.p (j i) (d i))
    (ht : Ready n d e T) (hg : MatrixOK n d e j G)
    (hj : ∀ i, j i < s i) (hn : ∀ i, n i < 2^(1097334*l*s i)) :
    Can n e (fun i => meter l (s i)) (fun i => matrix (advance C (T i) (G i) (M (d i)))) := by
  let len := fun i => (M (d i)).len
  let f := fun i => good C (T i) (G i) (M (d i))
  let idx := fun i => select (M (d i)).pos (f i)
  obtain ⟨sl,fl,_⟩ := ok ht.short.slow ht.width
  have hidx : Can n e (fun i => meter l (s i)) (fun i => .nat (idx i).val) := by
    apply select_can f (fun i => (M (d i)).pos) fl sl (fun _ => Nat.pow_pos (by decide))
    have hx : Fast (n ∘ Sigma.fst) (ext e len) (e ∘ Sigma.fst) := Can.fst _ _
    have ht' := ht.pull Sigma.fst hx
    have hg' := hg.pull Sigma.fst hx
    have hr := menu_row ok ht'.short.slow ht'.width (fun z => z.2) FastN.idx
    have hg'' := append_row (fun z : Idx len => G z.1) (fun z => (M (d z.1)).row z.2) hg' hr
    have htest := test_can (I := Idx len) (n := n ∘ Sigma.fst) (d := d ∘ Sigma.fst)
      (j := j ∘ Sigma.fst) (e := ext e len) (s := s ∘ Sigma.fst) C hscore hcount
      (fun z => T z.1) (fun z => G z.1) (fun z => M (d z.1)) (fun z => z.2)
      ht' hg' hg'' (fun z => hj z.1) (fun z => hn z.1)
    exact htest
  apply post (join (Fast.any Can.id _) hidx)
  let env := fun i => (e i).pair (.nat (idx i).val)
  have hx : Fast n env e := Can.fst _ _
  have hg' : MatrixOK n d env j G := hg.pull id hx
  have hr := menu_row ok ht.short.slow (Fast.comp hx ht.width) idx (Can.snd _ _)
  exact (append_row G _ hg' hr).fast

end Boost.Search
