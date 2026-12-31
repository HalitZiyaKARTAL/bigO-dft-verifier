prelude
import Submission.GroupPrefix
import Submission.CubeCalls

/-!
Closed cubical transforms on an arbitrary contiguous interval of local bits.
The charged row traversal and the child algorithms are from PR 450. The
header contains the full width, the first active bit and the active width.
All spectator bits are part of the arbitrary input line.
-/
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty
open Pro8 JointSelector MixedLifts JordanTape CounterSupport.Batch
open Nat (mul_le_mul_left le_of_lt le_refl le_trans)
namespace Pro9.B10.Q64.Fixed.PilotAdjacency
set_option maxHeartbeats 1600000

abbrev words := p w (p w w)
variable [σ : Venue]

/-- Lift a closed child to all slices of a larger line. Each spectator
assignment is an independent call, including the single-call case. -/
theorem lift {ι : Type} {k a h r : ι → Nat} {mode : Bool} {cl : Paint}
    (localOp fullOp : ι → Op) (fit : ∀ i, a i + h i ≤ k i) (pos : ∀ i, 0 < r i)
    (act : ∀ i x u, localOp i (Slab.slice (a i) (h i) x (Slab.row (a i) (h i) u))
      (Slab.col (a i) (h i) u) = fullOp i x u)
    (child : Can mode (fun i : ι × Line => 2^h i.1) (p w (bundle cl)) (bundle cl)
      (fun i => (h i.1,Tape.tab (2^h i.1) i.2))
      (fun i => Tape.tab (2^h i.1) (localOp i.1 i.2))
      (fun i => 2^h i.1 * r i.1)) :
    Can mode (fun i : ι × Line => 2^k i.1) (p words (bundle cl)) (bundle cl)
      (fun i => ((k i.1,a i.1,h i.1),Tape.tab (2^k i.1) i.2))
      (fun i => Tape.tab (2^k i.1) (fullOp i.1 i.2))
      (fun i => 2^k i.1 * r i.1) := by
  let bank := Bank.closed (fun i => 2^k i)
  let head : ι → words.Cell := fun i => (k i,a i,h i)
  let b := antimix mode bank (s:=words) head
  have low (i : ι) : h i ≤ k i := by have := fit i; omega
  have hi (i : ι) : a i ≤ k i := by have := fit i; omega
  have hw : Small b.size (fun i => 2^k i) := Small.self _
  have hk : b.FreeWord k := ⟨Can.first,hw.mono fun i => le_of_lt Nat.lt_two_pow_self⟩
  have ha : b.FreeWord a := ⟨Can.second.fst,hk.small.mono hi⟩
  have hh : b.FreeWord h := ⟨Can.second.snd,hk.small.mono low⟩
  let tools := fun i => SpinBlock.tools (k i)
  let H : ι → (p words SpinBlock.toolsTy).Cell := fun i => (head i,tools i)
  have prep : b.Moves (fun i => 2^k i) (p words SpinBlock.toolsTy) H :=
    Can.id.pair (SpinBlock.prepare hk hw)
  let E := FreeReads.extend b (t:=SpinBlock.toolsTy) tools
  have rd : SpinBlock.Ready (antimix mode bank (s:=p words SpinBlock.toolsTy) H) k :=
    ⟨hw,Can.second⟩
  let U i := 2^h i * r i
  have small : Small bank.B (fun i => 2^h i) :=
    hw.mono fun i => Nat.pow_le_pow_right (by decide) (low i)
  have run : Executes mode cl bank (fun i => 2^h i) (hdr:=w) h localOp U (fun _ => 0) :=
    Able.of_can (child.ambient (small.reindex Prod.fst))
  have roll := Slab.rollingCharged (a:=a) (n:=h) (head:=H) (work:=U) (fee:=fun _ => 0)
    (fun i x => localOp i x) (fun i x => fullOp i x) act (fun i => Slab.dyadic (fit i))
    (rd.power (ha.transfer E) hi) (hh.transfer E) (rd.power (hh.transfer E) low) run
  have out : Executes mode cl bank (fun i => 2^k i) (hdr:=p words SpinBlock.toolsTy) H
      fullOp (fun i => 3*2^k i+Slab.rows (k i) (h i)*U i) (fun _ => 0) :=
    (Slab.emit rd.hw roll (h:=.skip) (q:=.skip)).mono
      (fun i => by have := Slab.rows_le (k i.1) (h i.1); dsimp; omega) (fun _ => by simp)
  have done := out.header (hdr:=words) (head:=head) (U:=fun i => 2^k i) prep
  refine Can.weaken done ⟨5,fun i => ?_⟩
  change 2^k i.1 + (3*2^k i.1+Slab.rows (k i.1) (h i.1) * (2^h i.1*r i.1)) + 1 ≤
    5*(2^k i.1*r i.1+1)
  rw [Slab.rows,← Nat.mul_assoc (2^(_-_)), Nat.pow_sub_mul_pow 2 (low i.1)]
  have := Nat.le_mul_of_pos_right (2^k i.1) (pos i.1)
  omega

/-- One program takes any legal interval, including an empty interval. -/
structure Span where
  k : Nat
  a : Nat
  h : Nat
  fit : a+h ≤ k

def interval (mode : Bool) (cl : Paint) (A : Nat → Nat → Op) (e : Nat) : Prop :=
  Can mode (fun i : Span × Line => 2^i.1.k) (p words (bundle cl)) (bundle cl)
    (fun i => ((i.1.k,i.1.a,i.1.h),Tape.tab (2^i.1.k) i.2))
    (fun i => Tape.tab (2^i.1.k) (A i.1.a i.1.h i.2))
    (fun i => 2^i.1.k * Y i.1.h ^ e)
variable [Venue.Char0]

theorem ordinary (mode : Bool) (cl : Paint) : interval mode cl Binary.cube 46 := by
  apply lift (k:=Span.k) (a:=Span.a) (h:=Span.h) (r:=fun i => Y i.h ^ 46)
    (fun i => Match.Arc.cube i.h) (fun i => Binary.cube i.a i.h) Span.fit
    (fun i => Nat.pow_pos (ypos _)) (fun i => Binary.cube_row i.a i.h)
  refine ((Drive.ordinary46 mode cl).reindex (Prod.map Span.h id)).mono ?_
  intro i
  apply mul_le_mul_left
  apply Nat.pow_le_pow_left
  change grade i.1.h ≤ Y i.1.h
  unfold grade len Y logK
  omega

/-- A convenient two-word interface for contiguous low bits with an
arbitrary number of high spectator bits. -/
def first (mode : Bool) (cl : Paint) (A : Nat → Op) (e : Nat) : Prop :=
  Can mode (fun i : (Nat × Nat) × Line => 2^(i.1.1+i.1.2))
    (p (p w w) (bundle cl)) (bundle cl)
    (fun i => (i.1,Tape.tab (2^(i.1.1+i.1.2)) i.2))
    (fun i => Tape.tab (2^(i.1.1+i.1.2)) (A i.1.1 i.2))
    (fun i => 2^(i.1.1+i.1.2) * Y i.1.1 ^ e)
omit [Venue.Char0] in
theorem lowBits {mode : Bool} {cl : Paint} {A : Nat → Nat → Op} {e : Nat}
    (run : interval mode cl A e) : first mode cl (A 0) e := by
  let span (i : Nat × Nat) : Span := ⟨i.1+i.2,0,i.1,by omega⟩
  have cap : Small (fun i : (Nat × Nat) × Line => 2^(i.1.1+i.1.2)) (fun i => i.1.1+i.1.2) :=
    (Small.self _).mono fun _ => le_of_lt Nat.lt_two_pow_self
  exact (((Can.first.fst.wadd Can.first.snd cap).pair ((Can.wc 0).pair Can.first.fst)).pair
    Can.second).then_do (Can.reindex run (Prod.map span id))

theorem ordinaryFirst (mode : Bool) (cl : Paint) : first mode cl Match.Arc.cube 46 := by
  have eq : Binary.cube 0 = Match.Arc.cube := by
    funext h
    simp only [Binary.cube,Match.Arc.cube,Nat.zero_add]
  rw [← eq]
  exact lowBits (ordinary mode cl)
omit [Venue.Char0] in
theorem cube_apply (h : Nat) (x : Line) (u : Nat) :
    Match.Arc.cube h x u = Venue.S (fun j => x (u ^^^ 2^j)) h := by
  rw [Match.Arc.cube,Op.sum_apply]
  rfl
end Pro9.B10.Q64.Fixed.PilotAdjacency
