/-
Adapted from CheckWidth.lean and TightDrop.lean by Halit Ziya KARTAL, Logception3 (PR 450), Apache-2.0.
This file retains the definitions and lemmas used in the exact DFT proof.
-/
prelude
import Submission.MatchedChart

namespace Pro8.Mark204
structure Lot where
  k:Nat
  a:Nat
  f:Nat
  q:Nat
  i:Nat
  h:Nat
  cap:a≤k
  wide:1≤f
  nonzero:0<q
  fit:2*f*((i+1)*q)≤a
end Pro8.Mark204

open Nat (le_of_lt le_trans le_refl two_pow_pos)
set_option maxHeartbeats 3200000
section
open Nat (le_of_lt le_trans mul_le_mul_left mul_le_mul_right le_refl two_pow_pos
  pow_le_pow_left)
namespace Pro9.B10.Q64.Fixed.Tight

theorem binomial (x e n:Nat):x*(x+e)^n≤x*x^n+n*(e*(x+e)^n):=by
  induction n with
  | zero=>simp
  | succ n ih=>
    have t:=mul_le_mul_right (x+e) ih
    rw [Nat.add_mul, Nat.mul_assoc x, Nat.mul_assoc n,Nat.mul_assoc e,←Nat.pow_succ,
      Nat.mul_add (x*x^n)] at t
    have a:x*x^n≤(x+e)^(n+1):=by
      rw [Nat.pow_succ,Nat.mul_comm]
      exact Nat.mul_le_mul (pow_le_pow_left (Nat.le_add_right ..) _) (Nat.le_add_right ..)
    have b:=mul_le_mul_left e a
    rw [Nat.mul_comm (x*x^n) e] at t
    rw [Nat.pow_succ x,Nat.succ_mul,←Nat.mul_assoc x]
    rw [Nat.succ_eq_add_one] at t
    omega
end Pro9.B10.Q64.Fixed.Tight
end

section
open OAI.PowerSaving hiding Line
section
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing
open Venue hiding cat start
open Pro8.JointSelector Pro8.Bare Pro8.ChargedChart Pro8.MixedLifts
namespace Pro8.Mark204
section
noncomputable section
section

theorem replaceTotal {n r:Nat} (f g:Nat→Nat) (hr:r<n) (same:∀i,i≠r→f i=g i):
    Bill.total f n+g r=Bill.total g n+f r:=by
  let d (a:Nat) (i:Nat):=if i=r then a else 0
  have one (a:Nat):Bill.total (d a) n=a:=by
    rw [Bill.total,Ranges.pick hr];exact ite_eq_left rfl
    exact fun _ _ h=>ite_eq_right h
  rw [←one (g r),←one (f r),←Bill.add_total,←Bill.add_total]
  refine Bill.congr_total fun i _=>?_
  by_cases h:i=r
  · subst i; simp [d,Nat.add_comm]
  simp [d,h,same i h]
end
end
end
end Pro8.Mark204

section
open Pro8.CounterSupport
namespace Pro8.Mark204
open Bench Ty GrayMask GrayBank
namespace Lot

def lim (s:Lot):Nat:=s.k+2^s.a
end Lot
end Pro8.Mark204

namespace Pro8.Mark204.Lot
open Bench Ty GrayBank GrayMask
universe u

def Thin {ι:Type u} (s:ι→Lot):Prop:=∀d:Nat,∃C:Nat,∀i,d*(s i).a≤(s i).k+C

private theorem scalarDom {ι:Type u} {f g:ι→Nat} (C:Nat) (h:∀i,f i≤C*g i):Dom g f:=by
  refine ⟨C+1,fun i=>?_⟩
  rw [Nat.succ_mul,Nat.mul_succ];have:=h i;omega

theorem price {ι:Type u} {v:ι→Lot} (narrow:Thin v) (d:Nat):
    Dom (fun i=>2^(v i).k) (fun i=>((v i).lim+2)^d):=by
  obtain ⟨C,h⟩:=narrow (2*d)
  let k i:=(v i).k
  have envelope:=roomCost (k:=k) (n:=fun i=>2^(k i-k i/4)) d (fun _=>Nat.le_refl _)
  refine Dom.trans envelope (scalarDom (2^C*2^d) fun i=>?_)
  let L:=2^(v i).a
  have base:(v i).lim+2≤L*(2*(k i+2)):=by
    have u:1≤L:=Nat.two_pow_pos _
    have e:=Nat.le_mul_of_pos_left (k i) u
    dsimp [lim]
    change k i+L+2≤_
    rw [Nat.mul_left_comm,Nat.mul_add,Nat.mul_two]
    omega
  have lim:(v i).a*d≤C+(k i-k i/4):=by
    have s:=h i
    rw [Nat.mul_assoc,Nat.mul_comm d] at s
    unfold k;omega
  have bound:L^d≤2^C*(2^(k i-k i/4)+1):=by
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
    rw [←Nat.pow_add]
    unfold L
    rw [←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) lim
  apply Nat.le_trans (Nat.pow_le_pow_left base _)
  rw [Nat.mul_pow,Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul_right _ bound)
  exact Nat.le_of_eq (by ac0)
end Pro8.Mark204.Lot

namespace Pro8.CounterSupport.Batch.EdgeFrame
universe u
open Bench Ty GrayBank GrayMask Bare
set_option maxHeartbeats 1000000

structure Catalog (mask:Bool) where
  k:Nat
  bits:Nat
  tags:Nat
  active:Nat→Bool
  anchor:Nat→Nat
  fit:tags+bits≤k
  twoBits:2≤bits
  cardPos:0<Rank.before active (2^bits)
  valid:mask=true→∀x,anchor x=bit (active x)
namespace Catalog
variable {mask:Bool}
section
variable (v:Catalog mask)
def card:=Rank.before v.active (2^v.bits)
def lim:=v.k+2^v.bits
theorem bits_le:v.bits≤v.k:=by have:=v.fit;omega
theorem tags_le:v.tags≤v.k:=by have:=v.fit;omega
theorem cardCap:v.card≤2^v.bits:=
  le_trans (Nat.le_add_right ..) (Nat.le_of_eq (Rank.splitCount v.active _))
end

noncomputable section
variable [σ:Venue] {mode:Bool} {ι:Type u} {b:Bench mode ι} {V:ι→Catalog mask}
structure Plan (b:Bench mode ι) (V:ι→Catalog mask):Prop where
  tools:SpinBlock.Ready b (fun i=>(V i).k)
  hb:b.FreeWord (fun i=>(V i).bits)
  ht:b.FreeWord (fun i=>(V i).tags)
  read:∀{κ:Type u}{d:Bench mode κ}{φ:κ→ι}{x:κ→Nat}, d.FreeReads b φ→d.FreeWord x→
    d.WordIn (fun i=>(V (φ i)).lim) (fun i=>bit ((V (φ i)).active (x i))) ∧
    d.WordIn (fun i=>(V (φ i)).lim) (fun i=>(V (φ i)).anchor (x i))
namespace Plan
variable {x j:ι→Nat} (g:Plan b V)
include g
theorem link {κ:Type u} {c:Bench mode κ} {φ:κ→ι} (e:c.FreeReads b φ):Plan c (V ∘ φ):=
  ⟨g.tools.transfer e,g.hb.transfer e,g.ht.transfer e,fun t y=>g.read (t.next e) y⟩
theorem kit:Shear.Ready b (fun i=>(V i).k) (fun _=>0):=⟨g.tools,fun _=>Nat.zero_le _,.wc 0⟩
theorem sizeM:b.FreeWord (fun i=>2^(V i).bits):=g.tools.power g.hb (fun i=>(V i).bits_le)
theorem beforeM (hx:b.FreeWord x) (l:∀i,x i≤2^(V i).bits):
    b.WordIn (fun i=>(V i).lim) (fun i=>Rank.before (V i).active (x i)):=
  sumWord (hx.grain _) ((Small.self _).mono fun i=>le_trans (l i) (Nat.le_add_left ..))
    _ (g.read (FreeReads.scan b x) (scanIndex hx)).1

theorem seekM (hj:b.FreeWord j):
    b.WordIn (fun i=>(V i).lim)
      (fun i=>Rank.seek (V i).active (2^(V i).bits) (j i)):=by
  let E:=FreeReads.scan b (fun i=>2^(V i).bits)
  have y:=g.link E
  have r:=scanIndex g.sizeM
  have f:=(g.read E r).1
  have m:=y.beforeM r (fun i=>le_of_lt i.hj)
  have hit:=bothM f (sameM m ((hj.transfer E).grain _))
  refine sumWord (g.sizeM.grain _) ((Small.self _).mono fun _=>Nat.le_add_left ..) _ ?_
  refine (hit.mul (r.grain _)).congr fun i=>?_
  simp only [Rank.hit,bit,Function.comp_apply]
  split <;>simp [*]
end Plan
end

def Thin {ι:Type u} (V:ι→Catalog mask):Prop:=∀d:Nat,∃C:Nat,∀i,d*(V i).bits≤(V i).k+C

private theorem price {ι:Type u} {V:ι→Catalog mask} (thin:Thin V) (d:Nat):
    Dom (fun i=>2^(V i).k) (fun i=>((V i).lim+2)^d):=by
  let row i:Mark204.Lot:=⟨(V i).k,(V i).bits,1,1,0,0,(V i).bits_le,by decide,by decide,(V i).twoBits⟩
  exact Mark204.Lot.price (v:=row) thin d
structure Book [σ:Venue] {mode:Bool} {ι:Type u} (b:Bench mode ι) (s:ι→Catalog mask):Prop extends Plan b s where
  card:b.FreeWord fun i=>(s i).card
  rank:b.Now (Ty.a w) (fun i=>Tape.tab (2^(s i).bits) (Rank.before (s i).active))
  seek:b.Now (Ty.a w) (fun i=>Tape.tab (2^(s i).bits) (Rank.seek (s i).active (2^(s i).bits)))
  anchors:b.Now (Ty.a w) (fun i=>Tape.tab (2^(s i).bits) (s i).anchor)
section
variable [σ:Venue] {mode:Bool} {ι:Type u} {b:Bench mode ι} {s:ι→Catalog mask}

theorem Plan.book {t:Ty} {x:ι→t.Cell}
    (g:Plan b s) (thin:Thin s)
    (go:∀{d:Bench mode ι},d.FreeReads b id→Book d s→d.Moves (fun i=>2^(s i).k) t x):
    b.Moves (fun i=>2^(s i).k) t x:=by
  let S i:=(s i).lim
  let T i:=2^(s i).bits
  let E:=FreeReads.scan b T
  have p:=g.link E
  have y:=scanIndex g.sizeM
  have table (r:ι→Nat→Nat) (u:(b.scan T).WordIn (fun i=>S i.i) (fun i=>r i.i i.j)):
      b.Moves (fun i=>2^(s i).k) (Ty.a w) (fun i=>Tape.tab (T i) (r i)):=by
    obtain ⟨d,z⟩:=tabPoly (t:=w) (g.sizeM.grain S)
      ((Small.self S).mono fun _=>Nat.le_add_left ..) r u.dry
    exact Can.weaken z (price thin d)
  have r:=table (fun i=>Rank.before (s i).active) (p.beforeM y (fun i=>le_of_lt i.hj))
  have q:=table (fun i=>Rank.seek (s i).active (T i)) (p.seekM y)
  have a:=table (fun i=>(s i).anchor) (g.read E y).2
  have c:=g.beforeM g.sizeM (fun _=>le_refl _)
  obtain ⟨d,e⟩:=c.dry
  refine Pro9.B10.Sparse.hold (b:=b) (((r.pair q).pair a).pair (Can.weaken e (price thin d))) ?_
  intro D H B
  exact go H ⟨g.link H,⟨B.snd.toPoly _,(c.small.reindex id).trans H.covers⟩,
    B.fst.fst.fst,B.fst.fst.snd,B.fst.snd⟩

namespace Book
variable {x:ι→Nat} (g:Book b s)
include g

theorem link {κ:Type u} {d:Bench mode κ} {φ:κ→ι} (e:d.FreeReads b φ):
    Book d (s ∘ φ):=
  ⟨g.toPlan.link e,g.card.transfer e,g.rank.transfer e,g.seek.transfer e,g.anchors.transfer e⟩

theorem seekM (h:b.FreeWord x) :
    b.FreeWord (fun i=>Rank.seek (s i).active (2^(s i).bits) (x i%(s i).card)):=by
  have v:=Can.pick (t:=w) (n:=fun i=>2^(s i).bits)
    (fun i=>Rank.seek (s i).active (2^(s i).bits)) g.seek (h.residue g.card).toMoves
    (fun i=>Nat.lt_of_lt_of_le (Nat.mod_lt _ (s i).cardPos) (s i).cardCap)
  exact ⟨v.toPoly _,g.toPlan.sizeM.small.mono fun i=>le_of_lt (Rank.seek_lt _ (two_pow_pos _) _)⟩

theorem rankM (h:b.FreeWord x) (l:∀i,x i<2^(s i).bits):
    b.FreeWord (fun i=>Rank.before (s i).active (x i)):=by
  have v:=Can.pick (t:=w) (n:=fun i=>2^(s i).bits)
    (fun i=>Rank.before (s i).active) g.rank h.toMoves l
  exact ⟨v.toPoly _,g.card.small.mono fun i=>Rank.mono _ (le_of_lt (l i))⟩

theorem maskM (a:mask=true) (h:b.FreeWord x) (l:∀i,x i<2^(s i).bits):
    b.FreeWord (fun i=>bit ((s i).active (x i))):=by
  have v:=Can.pick (t:=w) (n:=fun i=>2^(s i).bits)
    (fun i j=>bit ((s i).active j)) (g.anchors.congr fun i=>by rw [show (s i).anchor=fun j=>bit ((s i).active j) from funext ((s i).valid a)]) h.toMoves l
  exact ⟨v.toPoly _,(Small.const _ 1).mono fun i=>by unfold bit;split<;>decide⟩
end Book
end
end Catalog
end Pro8.CounterSupport.Batch.EdgeFrame
end
end
end
