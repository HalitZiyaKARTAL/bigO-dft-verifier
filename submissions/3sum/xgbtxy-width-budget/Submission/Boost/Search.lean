/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.SearchRows

noncomputable section
open scoped Classical
namespace Boost

namespace Search

variable {I : Type} {n d s : I → ℕ} {e : I → Val}
  {l m : ℕ} {D : Domain} (C : Cover l D) [Fact C.p.Prime] {M : ∀ d, Menu C.p m d}

theorem rows_can (ok : MenuOK C.p m M) (hscore : ScoreOK C m) (hcount : CountOK C.p)
    (T : ∀ i, Trial (n i) (d i)) (ht : Ready n d e T) (ss : Short n s) (fs : FastN n e s)
    (hn : ∀ i, n i < 2^(1097334*l*s i)) :
    Can n e (fun i => meter l (s i)) (fun i => matrix (rows C (T i) (M (d i)) (s i))) := by
  let state := fun i j => matrix (rows C (T i) (M (d i)) j)
  have init : Fast n e (fun i => state i 0) := empty_matrix (fun i => rows C (T i) (M (d i)) 0)
  let env := fun z : Idx s => (ext e s z).pair (state z.1 z.2.val)
  let idx := fun z : Idx s => z.2.val
  let G := fun z : Idx s => rows C (T z.1) (M (d z.1)) z.2.val
  have hx : Fast (n ∘ Sigma.fst) env (ext e s) := Can.fst _ _
  have ht' := ht.pull Sigma.fst (Fast.fst hx)
  have hg : MatrixOK (n ∘ Sigma.fst) (d ∘ Sigma.fst) env idx G :=
    ⟨ss.index,Fast.snd hx,Can.snd _ _⟩
  have hstep := advance_can (s := s ∘ Sigma.fst) C ok hscore hcount (fun z => T z.1) G
    ht' hg (fun z => z.2.isLt) (fun z => hn z.1)
  have body : Can (n ∘ Sigma.fst) env ((fun i => meter l (s i)) ∘ Sigma.fst)
      (fun z => state z.1 (z.2.val+1)) := by
    apply hstep.congr
    intro z; rfl
  exact (Can.iterBound (b := fun i => meter l (s i)) ss.poly fs state init
    (fun _ => Nat.pow_pos (by decide)) body).mono (Within.mul ss.slow)

end Search

theorem trial_ok {l : ℕ} {D : Domain} (C : Cover l D) (m g : ℕ) (hm : 0 < m)
    (hp : 2*g < C.p) (hdet : (2*m).factorial*g^(2*m) < C.p)
    (hscore : ScoreOK C m) (hcount : CountOK C.p) (hprune : PruneOK C m) : TrialOK C m g := by
  intro I n d s e T ht ss fs safe bounded tags modes sound
  let _ : Fact C.p.Prime := ⟨C.prime⟩
  obtain ⟨M,ok⟩ := menu_exists C.p m
  let G := fun i => Search.rows C (T i) (M (d i)) (s i)
  have hn := fun i => (safe i).1
  have matrix_can := Search.rows_can C ok hscore hcount T ht ss fs hn
  let env := fun i => (e i).pair (matrix (G i))
  have hx : Fast n env e := Can.fst _ _
  have ht' : Ready n d env T := ht.pull id hx
  have hg : MatrixOK n d env s G := ⟨ss,Fast.comp hx fs,Can.snd _ _⟩
  have bound := fun i => Search.rows_spec C (T i) (M (d i)) hm hp hdet (bounded i) (safe i)
  have finish := hprune T G ht' hg hn tags modes sound (fun i => (bound i).1) (fun i => (bound i).2)
  exact ((Search.join (Fast.any Can.id _) matrix_can).comp finish).mono
    (.add (.of_le fun _ => le_rfl) (.of_le fun _ => le_rfl))

end Boost
