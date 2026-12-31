/-
Adapted from Q64Install.lean by Halit Ziya KARTAL, Logception3 (PR 450), Apache-2.0.
This file retains the definitions and lemmas used in the exact DFT proof.
-/
prelude
import Submission.FiniteRows

open Nat (add_le_add_right le_add_right le_max_left le_max_right le_mul_of_pos_right le_of_lt
  le_refl le_trans log2_self_le lt_log2_self lt_of_le_of_lt mul_le_mul_left mul_pos ne_of_gt
  pow_le_pow_left pow_le_pow_right two_pow_pos)
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty
section
namespace Pro9.B10.Q64
open Nat Pro8.SpinBlock Pro8.ListCode64
section
open Pro8.JordanTape Pro8.WeightedAdjacency Pro8.JordanWigner Pro8.Slab
open Pro8.CliffordCNOT (Row)
noncomputable section
set_option maxHeartbeats 1200000
variable [σ:Venue]
abbrev tagTy := p w w

abbrev socket (cl : Paint) := some (p tagTy (TapeTy cl),TapeTy cl)
end
end
end Pro9.B10.Q64

section ScaledStem
namespace Dot.Weave.Stem
open Pro8.JointSelector (Line)
variable [σ:Venue]
open Pro8.JordanTape Pro9.B10 Pro9.B10.Q64 Pro8.MixedLifts
noncomputable section
omit σ in
theorem reserve {p : Nat} (hp : 0<p) (C : Nat) :
    C*(p+1)+(8*(C+1))*(3*p/4)+1 ≤ 8*(C+1)*p := by
  have h := mul_le_mul_left (8*(C+1)) (Nat.div_mul_le_self (3*p) 4)
  have g := le_mul_of_pos_right C hp
  rw [Nat.mul_comm _ 4] at h
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm C 4,Nat.mul_left_comm C 3,Nat.mul_one] at h ⊢
  omega
end
end Dot.Weave.Stem

namespace Dot.Weave.Call
open Pro8.JointSelector (Line Op)
open Pro8.JordanTape Pro9.B10 Pro9.B10.Q64 Pro8.MixedLifts
noncomputable section
set_option maxHeartbeats 2000000
variable [σ : Venue] {κ : Type}

/-- Finite labels for the tasks sharing a paid recursion. -/
structure Plan (κ : Type) where
  label : κ → Nat
  read : Nat → κ
  bounded : ∀ j, label j ≤ 2
  recover : ∀ j, read (label j) = j
  act : κ × Nat → Op
variable {plan : Plan κ} {P : κ × Nat → Nat} {valid : Nat → Prop}
def Plan.key (plan : Plan κ) (u : κ × Nat) : Nat × Nat := (plan.label u.1,u.2)

structure Frame (plan : Plan κ) (cl : Paint) (P : κ × Nat → Nat) where
  job : κ × Nat
  handle : HandlerV (socket cl)
  scalar : Nat
  room : Nat
  ok : ∀ u : κ × Nat, u.2 < job.2 → ∀ x : Line,
    (handle (plan.key u,Tape.tab (2^u.2) x)).OK
      (Tape.tab (2^u.2) (plan.act u x)) (scalar * P u) room
variable {mode : Bool} {cl : Paint} {ι : Type}
def branch (plan : Plan κ) (cl : Paint) (P : κ × Nat → Nat) : Bank (socket cl) (Frame plan cl P) :=
  ⟨fun t => 2^t.job.2, Frame.room, Frame.handle⟩

theorem use (on : κ) (f : ι → Frame plan cl P) (k : ι → Nat)
    (down : ∀ i, k i < (f i).job.2) :
    Executes mode cl ((branch plan cl P).comap f) (fun i=>2^k i) (hdr:=w) k
      (fun i=>plan.act (on,k i)) 0 (fun i=>(f i).scalar * P (on,k i)) := by
  refine ⟨.comp (.fork (.fork (.atom (.lit (plan.label on))) (.atom .fst)) (.atom .snd)) .call,7,1,?_⟩
  rintro ⟨i,x⟩
  let q:=(f i).handle
  let a:=(plan.key (on,k i),Tape.tab (2^k i) x)
  let F:=(f i).scalar*P (on,k i)
  obtain ⟨e,t,b,v⟩ := (f i).ok (on,k i) (down i) x
  constructor
  · exact e
  · change (q a).work ≤ F at t
    change 5+((q a).work+1)+1 ≤ 7+F;omega
  · change (q a).peak ≤ (f i).room at b
    change max (max (max (max (plan.label on) 0) 0) (max (q a).peak 0)) 0 ≤
      max ((2^(f i).job.2+2)^1) (f i).room
    simp only [Nat.max_zero,Nat.pow_one]
    exact Nat.max_le.mpr ⟨le_trans ((plan.bounded on).via (Nat.le_add_left ..)) (le_max_left ..),
      le_trans b (le_max_right ..)⟩
  · exact ⟨⟨⟨trivial,trivial,trivial⟩,trivial,trivial⟩,v⟩

def Finite (plan : Plan κ) (mode : Bool) (cl : Paint) : Prop :=
  ∀ {ι : Type} {r : Port} {bank : Bank r ι} {k : ι → Nat} {L : Nat} (on : κ),
    (∀ i, k i ≤ L) →
    Executes mode cl bank (fun i=>2^k i) (hdr:=w) k
      (fun i=>plan.act (on,k i)) (fun i=>2^k i) 0

def Body (plan : Plan κ) (mode : Bool) (cl : Paint) (P : κ × Nat → Nat) (valid : Nat → Prop) : Prop :=
  ∀ {ι : Type} {on : κ} (f : ι → Frame plan cl P),
    let k i := (f i).job.2
    (∀ i, valid (k i)) →
    Executes mode cl ((branch plan cl P).comap f) (fun i => 2^k i) (hdr:=w) k
      (fun i => plan.act (on,k i)) (fun i => P (on,k i))
      (fun i => (f i).scalar * (3*P (on,k i)/4))

theorem byKind (base : Finite plan mode cl) (wide:∀u,2^u.2≤P u) (run : Body plan mode cl P valid)
    (on : κ) (good:Tail valid) (f : ι → Frame plan cl P) (e : ∀ i, (f i).job.1=on) :
    Executes mode cl ((branch plan cl P).comap f) (fun i => 2^(f i).job.2) (hdr:=tagTy)
      (fun i => plan.key (f i).job)
      (fun i => plan.act (f i).job) (fun i => P (f i).job)
      (fun i => (f i).scalar*(3*P (f i).job/4)) := by
  obtain ⟨L,ok⟩ := good
  let B := (branch plan cl P).comap f
  let k i := (f i).job.2
  have get : Can mode B.B tagTy w (fun i => plan.key (f i).job) k (fun _ => 0) := Can.second
  have eq (i : ι) : (f i).job = (on,k i) := Prod.rEq (e i) rfl
  have test : Can mode B.B w w k (fun i => L-k i) (fun _ => 0) :=
    (Can.wc L).wsub Can.id ((Small.const _ L).mono fun _ => Nat.sub_le _ _)
  have action : Executes mode cl B (fun i => 2^k i) (hdr:=w) k (fun i => plan.act (on,k i))
      (fun i => P (on,k i)) (fun i => (f i).scalar*(3*P (on,k i)/4)) := by
    refine Carries.test test.anyCost ?_ ?_
    · exact run (on:=on) (fun j : {i // L-k i=0} => f j.val)
        (fun j => ok (Nat.sub_eq_zero_iff_le.mp j.property))
    · let J := {i // L-k i≠0}
      have below (j : J) : k j.val ≤ L := by have := j.property; omega
      exact Able.mono (base (bank:=B.comap (Subtype.val : J → ι)) on below)
        (fun j=>wide (on,k j.1.val)) (fun _ => Nat.zero_le _)
  simp only [eq] at get ⊢
  exact Able.mono (Executes.header (hdr:=tagTy) (head:=fun i=>plan.key (on,k i)) action get)
    (fun _=>by simp) (fun _=>(le_refl _))

theorem solve (base : Finite plan mode cl) (P : κ × Nat → Nat) (wide:∀u,2^u.2≤P u)
    (good : Tail valid) (pay : Body plan mode cl P valid) (on : κ)
    (k : ι → Nat) :
    Can mode (fun i : ι × Line => 2^k i.1) (p w (TapeTy cl)) (TapeTy cl)
      (fun i => (k i.1,Tape.tab (2^k i.1) i.2))
      (fun i => Tape.tab (2^k i.1) (plan.act (on,k i.1) i.2)) (fun i => P (on,k i.1)) := by
  let F := Frame plan cl P
  let key (f : F) := plan.label f.job.1
  have dispatch : Executes mode cl (branch plan cl P) (fun f=>2^f.job.2) (hdr:=tagTy)
      (fun f=>plan.key f.job) (fun f=>plan.act f.job) (fun f=>P f.job)
      (fun f=>f.scalar*(3*P f.job/4)) := by
    refine FiniteRows.choose (k:=fun i : F × Line=>key i.1) Can.first.fst
      (fun i=>plan.bounded i.1.job.1) ?_
    intro j _
    have pick := byKind base wide pay (plan.read j) good
      (fun i : {f : F // key f=j} => i.val)
      (fun i => (plan.recover _).symm.trans (congrArg _ i.property))
    exact Able.reindex pick (fun i : {a : F × Line // key a.1=j} => (⟨i.val.1,i.property⟩,i.val.2))
  obtain ⟨code,C,d,ok⟩ := dispatch
  let S := p tagTy (TapeTy cl)
  let idle := Code.inert (r:=none) (m:=mode) S (TapeTy cl)
  let tree := depthRun (idle.eval ()) code.eval
  let a := 8*(C+1)
  have deep : ∀ N (u : κ × Nat), u.2<N → ∀ x : Line,
      (tree N (plan.key u,Tape.tab (2^u.2) x)).OK (Tape.tab (2^u.2) (plan.act u x))
        (a*P u) (max ((2^u.2+2)^d) N) := by
    intro N
    induction N with
    | zero => intro u h;exact absurd h (Nat.not_lt_zero _)
    | succ N ih =>
      intro u h x
      let t : Frame plan cl P := ⟨u,tree N,a,max ((2^u.2+2)^d) N,fun v hv y =>
        (ih v (by omega) y).mono (le_refl _) (Nat.max_le_of_le_of_le (le_trans (pow_le_pow_left (add_le_add_right
            (pow_le_pow_right (by decide) (le_of_lt hv)) _) _) (le_max_left ..)) (le_max_right ..))⟩
      refine (((ok (t,x)).mono (le_refl _) ?_).pay (t:=1) (le_max_right _ _)).mono
        (Stem.reserve (Nat.lt_of_lt_of_le (two_pow_pos _) (wide u)) C) (le_refl _)
      show max ((2^u.2+2)^d) (max ((2^u.2+2)^d) N) ≤ max ((2^u.2+2)^d) (N+1)
      omega
  let I := ι × Line
  let B (i:I) := 2^k i.1
  let input (i:I) := (k i.1,Tape.tab (2^k i.1) i.2)
  have fuel : Small B (fun i => k i.1+1) := (Small.self B).mono fun _ => Nat.lt_two_pow_self
  have get : Can mode B (p w (TapeTy cl)) (p w S) input
      (fun i => (k i.1+1,plan.key (on,k i.1),Tape.tab (2^k i.1) i.2)) (fun i => P (on,k i.1)) :=
    (Can.first.wadd (Can.wc 1) fuel).pair (((Can.wc (plan.label on)).pair Can.first).pair Can.second)
  obtain ⟨e,he⟩ := fuel
  refine get.then_do ⟨Code.descend idle code,a+1,d+e,fun i => ?_⟩
  have h := deep (k i.1+1) (on,k i.1) (Nat.lt_succ_self _) i.2
  refine ((h.mono (le_refl _) (le_refl _)).pay
    (t:=1) (le_max_right _ _)).mono ?_ ?_
  · show a*P (on,k i.1)+1 ≤ (a+1)*(P (on,k i.1)+1)+0
    rw [Nat.succ_mul,Nat.mul_succ];omega
  · show max ((B i+2)^d) (k i.1+1)≤max ((B i+2)^(d+e)) 0
    exact le_trans (Nat.max_le_of_le_of_le
      (pow_le_pow_right (by omega) (le_add_right _ _))
      (le_trans (he i) (pow_le_pow_right (by omega) (Nat.le_add_left _ _)))) (le_max_left ..)
end
end Dot.Weave.Call
end ScaledStem
end
