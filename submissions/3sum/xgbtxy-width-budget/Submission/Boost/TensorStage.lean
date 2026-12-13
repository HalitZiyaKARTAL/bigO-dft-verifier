/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.TensorEval

noncomputable section
open scoped Classical
namespace Boost.Tensor

variable {l : ℕ} {D : Domain} {K : Kernel l D}

structure Tape (K : Kernel l D) where
  pack : ∀ {s J : ℕ}, (Fin J → Fin s → D.W) → ((Fin s → D.W) → ℤ) → Val
  write : ∀ {I : Type} {n s J : I → ℕ} {e : I → Val}
    {z : ∀ i, Fin (J i) → Fin (s i) → D.W} {h : ∀ i, (Fin (s i) → D.W) → ℤ},
    Task n e z → Ready K n e z h →
    Can n e (fun i => meter l (s i) (J i)) (fun i => pack (z i) (h i))
  read : ∀ {I : Type} {n s J : I → ℕ} {e : I → Val}
    {z : ∀ i, Fin (J i) → Fin (s i) → D.W} {h : ∀ i, (Fin (s i) → D.W) → ℤ},
    Task n e z → Fast n e (fun i => pack (z i) (h i)) → Ready K n e z h

variable {I : Type} {n s J : I → ℕ} {e : I → Val}
  {z : ∀ i, Fin (J i) → Fin (s i) → D.W} {h f g : ∀ i, (Fin (s i) → D.W) → ℤ}

theorem Tape.transform (T : Tape K) (t : Task n e z) (ev : Ready K n e z h)
    (v : ∀ i, Fin (s i) → Fin K.terms) (fv : FastV n e v)
    (M : Fin K.terms → D.W → D.W → ℤ) (supp : ∀ t u x, M t u x ≠ 0 → K.rel x u) :
    Can n e (fun i => meter l (s i) (J i))
      (fun i => T.pack (z i) (stage (fun j => M (v i j)) (h i) (s i))) := by
  let cost := fun i => meter l (s i) (J i)
  let state (i : I) (j : ℕ) := T.pack (z i) (stage (fun k => M (v i k)) (h i) j)
  have init : Can n e cost (fun i => state i 0) := by
    apply (T.write t ev).congr
    intro i
    have aux : stage (fun k => M (v i k)) (h i) 0 = h i := funext (stage_zero _ _)
    simp only [state, aux]
  let env (i : I) := Val.pair (e i) (state i 0)
  let stepEnv (j : Idx s) := Val.pair (ext env s j) (state j.1 j.2.val)
  have body : Can (n ∘ Sigma.fst) stepEnv (cost ∘ Sigma.fst)
      (fun j => state j.1 (j.2.val+1)) := by
    have he : Fast (n ∘ Sigma.fst) stepEnv (e ∘ Sigma.fst) :=
      Fast.fst (Fast.fst (Fast.fst (Can.id (e := stepEnv))))
    have hj : FastN (n ∘ Sigma.fst) stepEnv (fun j => j.2.val) :=
      Fast.snd (Fast.fst (Can.id (e := stepEnv)))
    have tj := t.transport Sigma.fst he
    have current : Ready K (n ∘ Sigma.fst) stepEnv (fun j => z j.1)
        (fun j => stage (fun k => M (v j.1 k)) (h j.1) j.2.val) :=
      T.read tj (Can.snd _ _)
    have next := current.step tj (fun j => v j.1) (pullFast Sigma.fst he fv)
      (fun j => j.2) hj M supp
    apply (T.write tj next).congr
    intro j
    unfold state
    congr 1
    exact funext fun u => (stage_succ (fun k => M (v j.1 k)) (h j.1) j.2 u).symm
  apply serial (keep init)
  exact (Can.iterBound t.ss.poly (Fast.comp (Can.fst _ _) t.fs) state
    (Can.snd _ _) (b := cost) (fun _ => meter_pos ..) body).mono (.mul t.ss.slow)

theorem Tape.term (T : Tape K) (t : Task n e z) (hf : Ready K n e z f)
    (hg : Ready K n e z g) (v : ∀ i, Fin (s i) → Fin K.terms) (fv : FastV n e v) :
    Can n e (fun i => meter l (s i) (J i)) (fun i => .tab (fun q =>
      .num (oneTerm K (v i) (f i) (g i) (z i q)))) := by
  let F (i : I) := stage (fw K (v i)) (f i) (s i)
  let G (i : I) := stage (fw K (v i)) (g i) (s i)
  let env (i : I) := Val.pair (e i) (.pair (T.pack (z i) (F i)) (T.pack (z i) (G i)))
  have forwards : Can n e (fun i => meter l (s i) (J i)) env :=
    keep (parallel (T.transform t hf v fv K.fw K.fw_supp) (T.transform t hg v fv K.fw K.fw_supp))
  have he : Fast n env e := Can.fst _ _
  have te : Task n env z := t.transport id he
  have fe : Ready K n env z F := T.read te (Fast.fst (Can.snd _ _))
  have ge : Ready K n env z G := T.read te (Fast.snd (Can.snd _ _))
  have backwards := T.transform te (fe.product ge) v (Fast.comp he fv) K.bw K.bw_supp
  apply serial forwards
  apply serial (keep backwards)
  let out (i : I) := oneTerm K (v i) (f i) (g i)
  let final (i : I) := Val.pair (env i) (T.pack (z i) (out i))
  have tt : Task n final z := te.transport id (Can.fst _ _)
  have ready : Ready K n final z out := T.read tt (Can.snd _ _)
  exact (ready.answers tt).le fun _ => meter_ge ..

end Boost.Tensor
