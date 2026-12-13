/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.CompIR

namespace Boost.RAM

abbrev Holes := ℕ → Prop

structure Good (n : ℕ) (H : Holes) (s : State) : Prop where
  pos : 0 < s.hp
  size : s.mem 0 = n
  free : ∀ a, s.hp ≤ a → s.mem a = 0
  below : ∀ a, H a → a < s.hp

structure Frame (r : ℕ) (s v : State) : Prop where
  le : s.hp ≤ v.hp
  reg : ∀ j, j < r → v.reg j = s.reg j
  mem : ∀ j, j < s.hp → v.mem j = s.mem j
  tail : ∀ j, v.hp ≤ j → v.mem j = s.mem j

inductive Rep (B : ℕ) (H : Holes) (s : State) : ℤ → Val → Prop where
  | num (x) : Rep B H s x (.num x)
  | arr {a : ℕ} {f : ℕ → Val} (le : a + B ≤ s.hp)
      (safe : ∀ j, j < B → ¬ H (a+j))
      (items : ∀ j, j < B → Rep B H s (s.mem (a+j)) (f j)) : Rep B H s a (.arr f)

variable {n B r k j a t u : ℕ} {H G : Holes} {s v z : State} {x y : ℤ} {e f g : Val}
  {p q : Cmd}

theorem Frame.refl (r) (s) : Frame r s s := ⟨le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Frame.trans (h : Frame r s v) (l : Frame r v z) : Frame r s z :=
  ⟨h.le.trans l.le, fun j hj => (l.reg j hj).trans (h.reg j hj),
    fun j hj => (l.mem j (hj.trans_le h.le)).trans (h.mem j hj),
    fun j hj => (l.tail j hj).trans (h.tail j (l.le.trans hj))⟩

theorem Frame.lower (h : Frame r s v) (hk : k ≤ r) : Frame k s v :=
  ⟨h.le, fun j hj => h.reg j (hj.trans_le hk), h.mem, h.tail⟩

theorem Good.next (h : Good n H s) (l : Frame r s v) : Good n H v :=
  ⟨h.pos.trans_le l.le, (l.mem 0 h.pos).trans h.size,
    fun j hj => (l.tail j hj).trans (h.free j (l.le.trans hj)),
    fun j hj => (h.below j hj).trans_le l.le⟩

theorem Frame.put (s : State) (x : ℤ) (hj : r ≤ j) : Frame r s (s.put j x) := by
  refine ⟨le_refl _, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  intro k hk
  exact if_neg (show k ≠ j by omega)

theorem Frame.set (h : Frame r s v) (x : ℤ) (hj : r ≤ j) : Frame r s (v.put j x) :=
  h.trans (Frame.put _ _ hj)

theorem Frame.alloc (s : State) (B) (hj : r ≤ j) : Frame r s ((s.put j s.hp).bump B) :=
  ⟨Nat.le_add_right _ _, (Frame.put s _ hj).reg, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Frame.store (h : Frame r s v) (x : ℤ) (ha : s.hp ≤ a) (hb : a < v.hp) :
    Frame r s (v.write a x) := by
  refine ⟨h.le,h.reg,fun i hi => ?_,fun i hi => ?_⟩
  · exact (if_neg (show i ≠ a by omega)).trans (h.mem i hi)
  · exact (if_neg (show i ≠ a by change v.hp ≤ i at hi; omega)).trans (h.tail i hi)

theorem Rep.transport (h : Rep B H s x e) (hle : s.hp ≤ v.hp)
    (hm : ∀ a, a < s.hp → ¬ H a → v.mem a = s.mem a)
    (hg : ∀ a, a < s.hp → ¬ H a → ¬ G a) : Rep B G v x e := by
  induction h with
  | num x => exact .num _
  | @arr a f ha safe _ ih =>
    refine .arr (ha.trans hle) (fun j hj => hg _ (by omega) (safe j hj)) ?_
    intro j hj
    rw [hm _ (by omega) (safe j hj)]
    exact ih j hj

theorem Rep.next (h : Rep B H s x e) (l : Frame r s v) : Rep B H v x e :=
  h.transport l.le (fun a ha _ => l.mem a ha) (fun _ _ hn => hn)

theorem Rep.keep (h : Rep B H s (s.reg j) e) (l : Frame r s v) (hj : j < r) :
    Rep B H v (v.reg j) e := by
  rw [l.reg j hj]; exact h.next l

theorem Rep.put (h : Rep B H s x e) (j y) : Rep B H (s.put j y) x e :=
  h.next (Frame.put _ _ (le_refl _))

theorem Rep.store (h : Rep B H s x e) (y) (ha : H a) : Rep B H (s.write a y) x e :=
  h.transport (le_refl _) (fun b _ hb => if_neg (by rintro rfl; contradiction)) (fun _ _ hn => hn)

theorem Rep.num_eq (h : Rep B H s x (.num y)) : x = y := by cases h; rfl

theorem Rep.array {f : ℕ → Val} (h : Rep B H s x (.arr f)) :
    ∃ a : ℕ, x = a ∧ a + B ≤ s.hp ∧ ∀ j, j < B → Rep B H s (s.mem (a+j)) (f j) := by
  cases h with
  | arr le _ items => exact ⟨_, rfl, le, items⟩

theorem Rep.unpair (h : Rep B H s x (.pair e f)) (hb : 1 < B) :
    ∃ a : ℕ, x = a ∧ a+1 < s.hp ∧ Rep B H s (s.mem a) e ∧ Rep B H s (s.mem (a+1)) f := by
  obtain ⟨a,hx,ha,items⟩ := h.array
  exact ⟨a,hx,by omega, items 0 (by omega),items 1 hb⟩

@[simp] theorem put_self (s : State) (j x) : (s.put j x).reg j = x := by simp [State.put]

theorem put_other (s : State) (j x) (h : k ≠ j) : (s.put j x).reg k = s.reg k := if_neg h

def Eval (B n r : ℕ) (e f : Val) (p : Cmd) (t : ℕ) : Prop :=
  ∀ {s H}, Good n H s → Rep B H s (s.reg r) e →
    ∃ z, Runs B p s z t ∧ Frame r s z ∧ Rep B H z (z.reg r) f

theorem Eval.mono (h : Eval B n r e f p t) (h' : t ≤ u) : Eval B n r e f p u := by
  intro s H hs he
  obtain ⟨z,run,frame,hf⟩ := h hs he
  exact ⟨z,run.mono h',frame,hf⟩

theorem Eval.seq (h : Eval B n r e f p t) (l : Eval B n r f g q u) :
    Eval B n r e g (p ;;ₘ q) (t + u) := by
  intro s H hs he
  obtain ⟨v,run,fr,hf⟩ := h hs he
  obtain ⟨z,run',fr',hg⟩ := l (hs.next fr) hf
  exact ⟨z,run.seq run',fr.trans fr',hg⟩

end Boost.RAM
