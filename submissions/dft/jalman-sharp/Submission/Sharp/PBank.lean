import Submission.Sharp.PSplit

set_option autoImplicit false

/-! # Shared-phase calls with the charge for a full family of private labels -/
namespace Sharp.Uniform.Zed.Panel
open OAI.PowerSaving RAM Ty Bench
open Finset

open Sharp.Abel (Tone)
open Sharp.Abel.RowBatch (chart)

noncomputable section
set_option maxHeartbeats 360000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 2600
open Sharp.Abel.Shared (count reserve)
local notation "vol" => Sharp.Abel.Shared.width
variable {ι κ : Type} {b : Bench false ι} {a : Bench false κ} {f : κ → ι} {D T U : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Fintype (T i)]
    [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)] [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    {s : Space b D} {G : ∀ i, Tone (D i)} {t : Space b T} {y : Space b U} {q B ord m d : ι → ℕ}
    {c A : ℕ}

structure Bank (s : Space b D) (G : ∀ i, Tone (D i)) (t : Space b T) (y : Space b U)
    (q B ord d : ι → ℕ) (c A : ℕ) : Prop where
  run : SharedTop c
  pos : 1 ≤ A
  high : 1 ≤ c
  ops : GroupOps s
  qword : b.PolyWord q
  size : b.PolyWord B
  key : b.PolyWord ord
  range : ∀ i, c ≤ q i
  wide : ∀ i, 1 ≤ B i
  bound : ∀ i, Fintype.card (D i) ≤ 2^B i
  order : ∀ i, 2 ≤ ord i
  low : ∀ i, ord i ≤ 2^(q i/4)
  root : ∀ i x z, (G i).χ x z ^ ord i = 1
  regime : (∀ i, 2^(c*q i) ≤ B i) ∨
    (∀ i, q i ^ c ≤ B i ∧ B i ≤ 2^q i ∧ d i ≤ 2^(8*q i))
  room : ∀ i, t.n i * reserve c (q i) (B i) ≤ y.n i
  child : Child s G t q B A

namespace Bank
variable (u : Bank s G t y q B ord d c A)

include u in
omit [∀ (i : ι), Nonempty (T i)] [(i : ι) → Fintype (U i)] [(i : ι) → DecidableEq (U i)] in
theorem via (e : a.PolyReads b f) :
    Bank (s.via e) (fun j => G (f j)) (t.via e) (y.via e)
      (q ∘ f) (B ∘ f) (ord ∘ f) (d ∘ f) c A :=
  ⟨u.run,u.pos,u.high,u.ops.via e,draw e u.qword,draw e u.size,draw e u.key,fun _ => u.range _,
    fun _ => u.wide _,fun _ => u.bound _,fun _ => u.order _,fun _ => u.low _,fun _ => u.root _,
    u.regime.imp (fun v _ => v _) (fun v _ => v _),fun _ => u.room _,
    fun g l => u.child (g.next e) l⟩

def tariff : Tariff ι :=
  ⟨fun _ => 0,fun i => c*A*((vol (q i) (B i) 0).sqrt+1),
    fun _ => Nat.mul_pos (Nat.mul_pos u.high u.pos) (Nat.succ_pos _)⟩
end Bank

abbrev block (s : Space b D) (w : b.PolyWord fun i => count (q i) 0)
    (cap : Small b.size fun i => s.n i ^ count (q i) 0) :=
  (Space.fin w).arr s cap

abbrev voice (G : ∀ i, Tone (D i)) (q : ι → ℕ) :=
  fun i => (G i).power (Fin (count (q i) 0))

namespace Bank
variable (u : Bank s G t y q B ord d c A)
    {w : b.PolyWord fun i => count (q i) 0}
    {cap : Small b.size fun i => s.n i ^ count (q i) 0}
    {h : b.PolyWord m}
    {large : Small b.size fun i => (2*((block s w cap).n i*(block s w cap).n i))^m i}

theorem batch : Batch u.tariff y (switchSheet h (block s w cap) (voice G q) large)
    (fun i => q i/2) d 1 := by
  intro C J _ _ _ _ z j P E p M le few size
  let x := block s w cap
  let V := voice G q
  have big : Small b.size fun i => 2^m i :=
    large.mono fun i => Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _
      (Nat.mul_pos (x.positive i) (x.positive i))) _
  have room : Small b.size fun i => (x.n i*x.n i)^m i :=
    large.mono fun i => Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by decide)) _
  have small := mask_small (h:=h) M big
  have tickets := labels_le (h:=h) M small le few (q:=q) (fun _ => by omega)
  have cost := u.run (s:=s) (G:=G) (t:=t) (y:=y) (x:=plane h x room)
    (z:=z.prod (flags h big)) (j:=(choices M small).sig) u.pos u.ops u.qword u.size u.key
    u.range u.wide u.bound u.order u.low u.root
    (u.regime.imp_right fun v i => ⟨(v i).1,(v i).2.1,by
      rw [split_count (h:=h) big room V large]
      exact (size i).trans (Nat.pow_le_pow_right (by decide) (v i).2.2)⟩)
    u.room u.child (S:=fun i => chart (V i) (m i)) (Z:=fun _ _ => 0)
    (a:=orders M p q V) (h:=w) (cap:=cap) tickets
    (order_lines (h:=h) M small p (big:=big))
    (order_guided (h:=h) M small p (cap:=room) (u.ops.power (Space.fin w) cap))
  exact (order_run (h:=h) M p (large:=large) (T:=V) (cap:=room) (big:=big)
    (fun i r => (le i r).trans (Nat.div_le_self _ _)) cost).mono fun i => (Nat.one_mul _).ge

theorem bulk : Bulk u.tariff y (switchSheet h (block s w cap) (voice G q) large)
    (fun i => q i/2) d 1 := by
  constructor
  intro κ a f e
  exact (u.via e).batch (h:=draw e h) (w:=draw e w)
    (cap:=(cap.reindex _).trans e.size) (large:=(large.reindex _).trans e.size)
end Bank
end
end Sharp.Uniform.Zed.Panel
