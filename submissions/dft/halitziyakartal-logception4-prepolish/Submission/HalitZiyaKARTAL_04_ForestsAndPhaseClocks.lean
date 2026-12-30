import Submission.HalitZiyaKARTAL_03_StationaryGridsAndWireLayouts




section
namespace PhaseClock
variable {I W : Type} [Add W] [Neg W] [Zero W]

scoped instance bankAdd : Add (I → W) := ⟨fun f g i => f i + g i⟩
scoped instance bankNeg : Neg (I → W) := ⟨fun f i => -f i⟩
scoped instance bankZero : Zero (I → W) := ⟨fun _ => 0⟩

theorem bankLaws (L : Laws W) : Laws (I → W) where
  assoc _ _ _ := funext fun _ => L.assoc _ _ _
  comm _ _ := funext fun _ => L.comm _ _
  rightZero _ := funext fun _ => L.rightZero _
  rightNeg _ := funext fun _ => L.rightNeg _
  negAdd _ _ := funext fun _ => L.negAdd _ _
  negNeg _ := funext fun _ => L.negNeg _
  negZero := funext fun _ => L.negZero

theorem mapNeg (L : Laws W) {f : W → W} (a : Additive f) (x : W) :
    f (-x) = -f x := by
  calc
    f (-x) = f (-x) + (f x + -f x) := by rw [L.rightNeg, L.rightZero]
    _ = (f (-x) + f x) + -f x := (L.assoc _ _ _).symm
    _ = -f x := by rw [← a, L.comm (-x), L.rightNeg, mapZero L a, L.leftZero]

theorem mapAct (L : Laws W) {f : W → W} (a : Additive f) (σ : Bool) (x : W) :
    f (act σ x) = act σ (f x) := by
  cases σ
  · exact mapNeg L a x
  · rfl

omit [Add W] [Zero W] in
theorem actComm (σ τ : Bool) (x : W) : act σ (act τ x) = act τ (act σ x) := by
  cases σ <;> cases τ <;> rfl


structure Halving (W : Type) [Add W] [Neg W] [Zero W] extends Laws W where
  half : W → W
  doubleHalf : ∀ x, half x + half x = x
  halfDouble : ∀ x, half (x+x) = x

namespace Halving
variable (L : Halving W)

include L in
theorem inject (x y : W) (h : x+x = y+y) : x = y := by
  rw [← L.halfDouble x, h, L.halfDouble]

theorem linear : Additive L.half := by
  intro x y
  apply L.inject
  rw [L.exchange (L.half x) (L.half y), L.doubleHalf, L.doubleHalf, L.doubleHalf]

theorem commutes {f : W → W} (a : Additive f) (x : W) :
    f (L.half x) = L.half (f x) := by
  apply L.inject
  rw [← a, L.doubleHalf, L.doubleHalf]

def part (σ : Bool) (x y : W) : W := L.half (x + act σ y)

theorem partAdd (σ : Bool) (x y a b : W) :
    L.part σ (x+a) (y+b) = L.part σ x y + L.part σ a b := by
  unfold part
  rw [actAdd L.toLaws, L.exchange x a, L.linear]

theorem both (x y : W) : L.part true x y + L.part false x y = x := by
  change L.half (x+y) + L.half (x + -y) = x
  rw [← L.linear, L.exchange, L.rightNeg, L.rightZero, L.halfDouble]

theorem difference (x y : W) : L.part true x y + -L.part false x y = y := by
  change L.half (x+y) + -L.half (x + -y) = y
  rw [← mapNeg L.toLaws L.linear, ← L.linear, L.negAdd, L.negNeg, L.exchange,
    L.rightNeg, L.leftZero, L.halfDouble]

theorem partZero (σ : Bool) : L.part σ 0 0 = 0 := by
  cases σ <;> simp [part, act, L.negZero, L.rightZero, mapZero L.toLaws L.linear]

theorem opposite (σ τ : Bool) (h : τ ≠ σ) (x : W) :
    L.part σ x (act τ x) = 0 := by
  cases σ <;> cases τ <;> simp_all [part, act, L.rightNeg, mapZero L.toLaws L.linear]

theorem partEig {T : W → W} (a : Additive T) (σ τ : Bool) {x y : W}
    (hx : T x = act τ x) (hy : T y = act τ y) :
    T (L.part σ x y) = act τ (L.part σ x y) := by
  unfold part
  rw [L.commutes a, a, mapAct L.toLaws a, hx, hy, actComm σ τ,
    ← actAdd L.toLaws, mapAct L.toLaws L.linear]

theorem projEig {T : W → W} (a : Additive T) (inv : ∀ x, T (T x) = x)
    (σ : Bool) (x : W) :
    T (L.part σ x (T x)) = act σ (L.part σ x (T x)) := by
  unfold part
  rw [L.commutes a, a, mapAct L.toLaws a, inv, L.comm, ← mapAct L.toLaws L.linear,
    actAdd L.toLaws]
  cases σ <;> simp [act, L.negNeg]

end Halving



structure Shift (I : Type) where
  rank : I → Nat
  prev : Nat → I → Option I
  raises : ∀ {u i j}, prev u i = some j → rank j = rank i + 1

structure Leaf (W : Type) [Add W] [Neg W] [Zero W] where
  T : W → W
  R : Nat → W → W
  linear : Additive T
  additive : ∀ t, Additive (R t)
  invol : ∀ x, T (T x) = x
  commute : ∀ t x, T (R t x) = R t (T x)


def supported (s : Shift I) (H : Nat) (x : I → W) :=
  ∀ i, H < s.rank i → x i = 0

namespace Leaf
variable (a : Leaf W) (L : Halving W) (s : Shift I)

def hit (t : Nat) (x : I → W) (i : I) : W :=
  match s.prev t i with
  | some j => a.R t (x j)
  | none => 0

def Z (t : Nat) (x : I → W) (i : I) : W := a.T (x i) + a.hit s t x i

def votes : Votes (I → W) := fun t σ x i => L.part σ (x i) (a.Z s t x i)

theorem splitV (q : Nat) : Split (a.votes L s) q := by
  intro t _ x
  exact funext fun i => L.both (x i) (a.Z s t x i)

theorem free (t : Nat) (x : I → W) :
    a.votes L s t true x + -a.votes L s t false x = a.Z s t x :=
  funext fun i => L.difference (x i) (a.Z s t x i)

include L in
theorem hitAdd (t : Nat) (x y : I → W) (i : I) :
    a.hit s t (x+y) i = a.hit s t x i + a.hit s t y i := by
  unfold hit
  split
  · exact a.additive _ _ _
  · exact (L.rightZero 0).symm

theorem voteAdd (t : Nat) (σ : Bool) : Additive (a.votes L s t σ) := by
  intro x y
  funext i
  change L.part σ (x i + y i) (a.T (x i + y i) + a.hit s t (x+y) i) =
    L.part σ (x i) (a.Z s t x i) + L.part σ (y i) (a.Z s t y i)
  rw [a.linear, a.hitAdd L, L.exchange, L.partAdd]
  rfl

def good (τ : Bool) (H k : Nat) (x : I → W) :=
  (∀ i, a.T (x i) = act τ (x i)) ∧ ∀ i, H < s.rank i + k → x i = 0

include L in
theorem hitWhen {τ : Bool} {H k : Nat} {x : I → W} (g : a.good s τ H k x)
    (t : Nat) (i : I) (h : H < s.rank i + k + 1) : a.hit s t x i = 0 := by
  unfold hit
  split
  next j hj =>
    have rank := s.raises hj
    rw [g.2 j (by omega), mapZero L.toLaws (a.additive t)]
  · rfl

include L in
theorem eigZ {τ : Bool} {x : I → W} (g : ∀ i, a.T (x i) = act τ (x i))
    (t : Nat) (i : I) : a.T (a.Z s t x i) = act τ (a.Z s t x i) := by
  unfold Z
  rw [a.linear, actAdd L.toLaws]
  congr 1
  · rw [g, mapAct L.toLaws a.linear, g]
  · unfold hit
    split
    next j _ => rw [a.commute, g, mapAct L.toLaws (a.additive t)]
    · cases τ <;> simp [act, L.negZero, mapZero L.toLaws a.linear]

def sector (q : Nat) (τ : Bool) (H : Nat) : Sector (a.votes L s) τ H q where
  Good := a.good s τ H
  step := by
    intro t k x _ g σ
    constructor
    · intro i
      exact L.partEig a.linear σ τ (g.1 i) (a.eigZ L s g.1 t i)
    · intro i hi
      change L.part σ (x i) (a.T (x i) + a.hit s t x i) = 0
      have more : H < s.rank i + k + 1 := by unfold spent at hi; split at hi <;> omega
      rw [a.hitWhen L s g t i more, L.rightZero]
      by_cases h : τ = σ
      · rw [g.2 i (by simp [spent, h] at hi; omega), mapZero L.toLaws a.linear, L.partZero]
      · rw [g.1 i, L.opposite σ τ h]
  kill := by
    intro k x h g
    exact funext fun i => g.2 i (by omega)

theorem paid {τ : Bool} {H k : Nat} {x : I → W} (g : a.good s τ H k x)
    (t : Nat) (l : Int) : supported s (H-k) (finish (a.votes L s) t 0 l x) := by
  intro i hi
  simp only [finish, ↓reduceIte, a.free]
  change a.Z s t x i + signed l x i = 0
  have zero : x i = 0 := g.2 i (by omega)
  have sl : signed l x i = 0 := by
    unfold signed
    split
    · exact zero
    · split
      · change -x i = 0
        rw [zero, L.negZero]
      · rfl
  rw [sl, L.rightZero, Z, a.hitWhen L s g t i (by omega), L.rightZero,
    zero, mapZero L.toLaws a.linear]

def request (q : Nat) : Request (I → W) (supported s) q where
  vote := a.votes L s
  ideal x i := a.T (x i)
  linear x y := funext fun i => a.linear (x i) (y i)
  splitV := a.splitV L s q
  addV t _ σ := a.voteAdd L s t σ
  sector := a.sector L s q
  decompose := by
    intro H x hx
    let f := fun σ i => L.part σ (x i) (a.T (x i))
    have both (σ : Bool) : a.good s σ H 0 (f σ) := by
      refine ⟨fun i => L.projEig a.linear a.invol σ (x i), ?_⟩
      intro i hi
      unfold f
      rw [hx i hi, mapZero L.toLaws a.linear, L.partZero]
    exact ⟨f true, f false, funext fun i => (L.both (x i) (a.T (x i))).symm,
      funext fun i => (L.difference (x i) (a.T (x i))).symm, both true, both false⟩
  paid := by
    intro τ H k t x _ _ g l
    exact a.paid L s g t l

end Leaf
#print axioms Leaf.request
#print axioms Leaf.free
end PhaseClock

namespace PhaseClock



def increment : Nat → List Nat → Option (List Nat)
  | _, [] => none
  | 0, c :: cs => some ((c+1) :: cs)
  | j+1, c :: cs => (increment j cs).map (c :: ·)

theorem incrementSum {j : Nat} {cs ds : List Nat}
    (h : increment j cs = some ds) : ds.sum = cs.sum + 1 := by
  induction j generalizing cs ds with
  | zero =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      simp [increment] at h
      subst ds
      simp only [List.sum_cons]
      omega
  | succ j ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      simp only [increment, Option.map_eq_some_iff] at h
      obtain ⟨ys, hy, rfl⟩ := h
      rw [List.sum_cons, List.sum_cons, ih hy]
      omega

structure Plan where
  b : Nat
  D : Nat
  pos : 0 < b
  size : 4096*b ≤ D

namespace Plan
variable (p : Plan)

def B := (256*p.D - 1) / (64*p.b) + 1
def threshold := (p.D - 1) / (64*p.b) + 1

theorem storage : p.B * (64*p.b) ≤ 256*p.D + 64*p.b := by
  rw [B, Nat.succ_mul]
  have h := Nat.div_mul_le_self (256*p.D - 1) (64*p.b)
  omega

theorem blockFits {t : Nat} (h : t < 256*p.D) : t / (64*p.b) < p.B := by
  exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))

def high (c : List Nat) := (c.filter (fun n => 29*p.b ≤ n)).length

theorem chargeEq (c : List Nat) : charge c p.b = p.high c * (64*p.b) := by
  induction c with
  | nil => simp [charge, high]
  | cons y ys ih =>
    unfold high at *
    rw [charge, ih, List.filter_cons]
    by_cases h : 29*p.b ≤ y
    · simp only [h, decide_true, ↓reduceIte, List.length_cons]
      rw [Nat.succ_mul _ (64*p.b), Nat.add_comm]
    · simp [h]

theorem below (c : List Nat) : charge c p.b < p.D ↔ p.high c < p.threshold := by
  have pos := p.pos
  have size := p.size
  rw [p.chargeEq, threshold, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by omega)]
  constructor <;> intro h <;> omega

theorem zeros (n : Nat) : charge (List.replicate n 0) p.b = 0 := by
  have h : ¬ 29*p.b ≤ 0 := by have := p.pos; omega
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, charge, h, ih]

def raw : List Nat → List Nat → Option (List Nat)
  | [], c => some c
  | t :: ts, c => (increment (t/(64*p.b)) c).bind (raw ts)


abbrev Count (_p : Plan) := List Nat
def start : p.Count := []
def shift : Shift p.Count where
  rank := List.length
  prev t i := some (t::i)
  raises := by intro u i j e;cases e;rfl

def accepts (ts : List Nat) :=
  match p.raw ts (List.replicate p.B 0) with
  | some cs => decide (ts.length < 118*p.D ∧ charge cs p.b < p.D)
  | none => false

variable {W : Type} [Add W] [Neg W] [Zero W]

def seed (x : W) : p.Count → W := fun i => if p.accepts i then x else 0

omit [Add W] [Neg W] in
theorem seedAt (x : W) : p.seed x p.start = x := by
  have pos := p.pos
  have lo := p.size
  simp only [seed,accepts,start,raw,zeros,List.length_nil,decide_eq_true_eq]
  split <;> first | rfl | omega

inductive Op (W : Type) [Add W] [Zero W] [Neg W]
  | ordinary (f : W → W) (add : Additive f)
  | need (a : Leaf W)

def Op.action : Op W → W → W
  | .ordinary f _ => f
  | .need a => a.T

def Op.run : List (Op W) → W → W
  | [] => id
  | a :: w => fun x => Op.run w (a.action x)

def stage (L : Halving W) : Op W → Stage (p.Count → W) (supported p.shift) (256*p.D)
  | .need a => .request (a.request L p.shift (256*p.D))
  | .ordinary f add =>
    .unitTick (fun x i => f (x i))
      (fun x y => funext fun i => add (x i) (y i))
      (by intro H x hx i hi; change f (x i) = 0; rw [hx i hi, mapZero L.toLaws add])

theorem commSeed (L : Halving W) {f : W → W} (a : Additive f) (x : W) :
    (fun i => f (p.seed x i)) = p.seed (f x) := by
  funext i
  unfold seed
  split
  · rfl
  · exact mapZero L.toLaws a

theorem idealSeed (L : Halving W) (w : List (Op W)) (x : W) :
    ideal (w.map (p.stage L)) (p.seed x) = p.seed (Op.run w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | ordinary f h =>
      change ideal (w.map (p.stage L)) (fun i => f (p.seed x i)) = _
      rw [p.commSeed L h, ih]
      rfl
    | need r =>
      change ideal (w.map (p.stage L)) (fun i => r.T (p.seed x i)) = _
      rw [p.commSeed L r.linear, ih]
      rfl
theorem exactClock (L : Halving W) (w : List (Op W)) (x : W)
    (base : w.length ≤ 20*p.D) :
    execute (w.map (p.stage L)) 0 (256*p.D) (p.seed x) =
      p.seed (Op.run w x) := by
  rw [phaseClock (bankLaws L.toLaws), p.idealSeed]

  · intro i h
    simp only [shift] at h
    unfold seed
    have a : p.accepts i = false := by
      unfold accepts
      split
      · simp [show ¬i.length < 118*p.D by omega]
      · rfl
    rw [a];rfl
  · simpa only [List.length_map] using base

#print axioms exactClock
end Plan
end PhaseClock










namespace Patch

abbrev Blocks := List (Option Nat)

def flags : Blocks → Nat
  | [] => 0
  | none :: xs => flags xs
  | some _ :: xs => flags xs + 1

def code (z : Nat) : Blocks → Nat
  | [] => 0
  | none :: xs => code z xs
  | some v :: xs => v + z * code z xs

def digit (z i c : Nat) : Nat := (i / z^c) % z

inductive Pass (z i : Nat) : Nat → Blocks → Nat → Prop where
  | done (c : Nat) : Pass z i c [] c
  | ordinary {c xs t} : Pass z i c xs t → Pass z i c (none :: xs) t
  | marked {c xs t} : Pass z i (c+1) xs t → Pass z i c (some (digit z i c) :: xs) t

variable {z i j c t u q a b : Nat} {xs ys : Blocks}

theorem flags_le_length (xs : Blocks) : flags xs ≤ xs.length := by
  induction xs with
  | nil => simp [flags]
  | cons d xs ih =>
    cases d <;> simp only [flags, List.length_cons] <;> omega

theorem Pass.finish (h : Pass z i c xs t) : t = c + flags xs := by
  induction h with
  | done => simp [flags]
  | ordinary _ ih => exact ih
  | marked _ ih => simp only [flags]; omega


theorem Pass.split (h : Pass z i c (xs ++ ys) t) :
    Pass z i c xs (c + flags xs) ∧ Pass z i (c + flags xs) ys t := by
  induction xs generalizing c with
  | nil => exact ⟨.done _, h⟩
  | cons d xs ih =>
    rw [List.cons_append] at h
    cases h with
    | ordinary ht =>
      obtain ⟨hl, hr⟩ := ih ht
      exact ⟨.ordinary hl, hr⟩
    | marked ht =>
      obtain ⟨hl, hr⟩ := ih ht
      rw [flags, ← Nat.add_assoc, Nat.add_right_comm]
      exact ⟨.marked hl, hr⟩

def erase (xs : Blocks) : List Bool := xs.map Option.isSome

def advertise (z i : Nat) : Nat → List Bool → Blocks
  | _, [] => []
  | c, false :: bs => none :: advertise z i c bs
  | c, true :: bs => some (digit z i c) :: advertise z i (c+1) bs

theorem replay (z i c : Nat) (bs : List Bool) :
    erase (advertise z i c bs) = bs ∧
    Pass z i c (advertise z i c bs) (c + flags (advertise z i c bs)) := by
  induction bs generalizing c with
  | nil => exact ⟨rfl, .done _⟩
  | cons d bs ih =>
    cases d with
    | false =>
      obtain ⟨hl, hr⟩ := ih c
      exact ⟨congrArg (List.cons false) hl, .ordinary hr⟩
    | true =>
      obtain ⟨hl, hr⟩ := ih (c+1)
      refine ⟨congrArg (List.cons true) hl, ?_⟩
      rw [advertise, flags, ← Nat.add_assoc, Nat.add_right_comm]
      exact .marked hr

theorem Pass.canonical (h : Pass z i c xs t) :
    advertise z i c (erase xs) = xs := by
  induction h with
  | done => rfl
  | ordinary _ ih => exact congrArg (List.cons none) ih
  | marked _ ih => exact congrArg (List.cons _) ih

theorem Pass.unique (h : Pass z i c xs t) (k : Pass z i c ys u)
    (same : erase xs = erase ys) : xs = ys ∧ t = u := by
  have e : xs = ys := h.canonical.symm.trans
    ((congrArg (advertise z i c) same).trans k.canonical)
  exact ⟨e, by rw [h.finish, k.finish, e]⟩


theorem Pass.recover (h : Pass z i c xs t) :
    code z xs + z^(flags xs) * (i / z^t) = i / z^c := by
  induction h with
  | done => simp [code, flags]
  | ordinary _ ih => exact ih
  | @marked c xs t _ ih =>
    rw [code, flags, Nat.pow_succ, Nat.mul_comm (z^flags xs) z,
      Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, ih, Nat.pow_succ,
      ← Nat.div_div_eq_div_mul]
    exact Nat.mod_add_div _ _

theorem Pass.decode (h : Pass z i 0 xs t) (hi : i < q) (hz : 0 < z)
    (capacity : q ≤ z^a) (accept : a ≤ t) : code z xs = i := by
  have small := Nat.lt_of_lt_of_le hi
    (Nat.le_trans capacity (Nat.pow_le_pow_right hz accept))
  have e := h.recover
  rw [Nat.div_eq_of_lt small, Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.div_one] at e
  exact e



theorem two_sweeps (h : Pass z i 0 xs t) (k : Pass z j 0 xs u)
    (hi : i < q) (hj : j < q) (hz : 0 < z)
    (capacity : q ≤ z^a) (accept : a ≤ t) :
    t = u ∧ i = j ∧ code z xs % q = i := by
  have same : t = u := h.finish.trans k.finish.symm
  have e := h.decode hi hz capacity accept
  have f := k.decode hj hz capacity (same ▸ accept)
  exact ⟨same, e.symm.trans f, by rw [e, Nat.mod_eq_of_lt hi]⟩

end Patch

namespace Patch

variable {q b D w : Nat}

def threshold (D b : Nat) := (D + 64*b - 1) / (64*b)


theorem threshold_covers (D : Nat) (hb : 0 < b) :
    D ≤ 64 * (b * threshold D b) := by
  have h : 0 < 64*b := by omega
  have lt := (Nat.div_lt_iff_lt_mul h).mp
    (Nat.lt_succ_self (threshold D b))
  change D + 64*b - 1 < (threshold D b + 1) * (64*b) at lt
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (threshold D b), Nat.mul_assoc] at lt
  omega

theorem threshold_pos (hD : 0 < D) (hb : 0 < b) : 0 < threshold D b := by
  have h := threshold_covers D hb
  apply Nat.pos_of_ne_zero
  intro he
  rw [he, Nat.mul_zero, Nat.mul_zero] at h
  omega



theorem clock_capacity (hq : q ≤ 2^w) (hd : 64*w ≤ D) (hb : 0 < b) :
    q ≤ (2^b)^(threshold D b) := by
  have h := threshold_covers D hb
  rw [← Nat.pow_mul]
  exact Nat.le_trans hq (Nat.pow_le_pow_right (by decide) (by omega))

theorem clock_matching {i j t u : Nat} {xs : Blocks}
    (h : Pass (2^b) i 0 xs t) (k : Pass (2^b) j 0 xs u)
    (hi : i < q) (hj : j < q) (hq : q ≤ 2^w) (hd : 64*w ≤ D)
    (hb : 0 < b) (accept : threshold D b ≤ t) :
    t = u ∧ i = j ∧ code (2^b) xs % q = i :=
  two_sweeps h k hi hj (Nat.pow_pos (by decide)) (clock_capacity hq hd hb) accept

theorem Pass.prefix_bits {i t : Nat} {xs ys : Blocks}
    (h : Pass (2^b) i 0 (xs ++ ys) t) (size : (xs ++ ys).length < (2^b)^3) :
    ∃ c, c < 2^(3*b) ∧ Pass (2^b) i 0 xs c ∧ Pass (2^b) i c ys t := by
  refine ⟨0 + flags xs, ?_, h.split⟩
  rw [Nat.mul_comm, Nat.pow_mul, Nat.zero_add]
  rw [List.length_append] at size
  have bound := flags_le_length xs
  omega

theorem vertex_width (b : Nat) :
    2*(257*b) + 4*b + 32*(6*b) + 3*b ≤ 1024*b := by omega

theorem rank_width {m gap : Nat} (hm : 29*b ≤ m) (hg : gap + m ≤ 64*b) :
    64*b + b + 4*b + gap + 4*(64*b-m) ≤ 244*b := by omega

theorem Pass.no_flags {i z c t : Nat} {xs : Blocks}
    (h : Pass z i c xs t) (same : c = t) : xs = List.replicate xs.length none := by
  induction h with
  | done => rfl
  | ordinary _ ih =>
    rw [List.length_cons, List.replicate_succ]
    exact congrArg (List.cons none) (ih same)
  | marked ht _ =>
    have he := ht.finish
    omega

theorem Pass.fragment_bound {i z c t : Nat} {xs : Blocks}
    (h : Pass z i c xs t) (hz : 0 < z) :
    ∀ d, some d ∈ xs → d < z := by
  induction h with
  | done => simp
  | ordinary _ ih =>
    intro d hd
    exact ih d (by simpa using hd)
  | marked _ ih =>
    intro d hd
    simp only [List.mem_cons, Option.some.injEq] at hd
    rcases hd with rfl | hd
    · exact Nat.mod_lt _ hz
    · exact ih _ hd

end Patch

namespace Patch



structure Field where
  width : Nat
  value : Nat
  fits : value < 2^width

def pack : List Field → Nat
  | [] => 0
  | x :: xs => x.value + 2^x.width * pack xs

def unpack : List Nat → Nat → List Nat
  | [], _ => []
  | w :: ws, r => r % 2^w :: unpack ws (r / 2^w)

def bits : List Field → Nat
  | [] => 0
  | x :: xs => x.width + bits xs

theorem pack_lt (xs : List Field) : pack xs < 2^bits xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [pack, bits, Nat.pow_add]
    apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left _ ih)
    rw [Nat.mul_succ]
    have h := x.fits
    omega

theorem recover_fields (xs : List Field) :
    unpack (xs.map Field.width) (pack xs) = xs.map Field.value := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, pack, unpack, List.map_cons, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt x.fits, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt x.fits, Nat.zero_add, ih]

theorem unique_fields {xs ys : List Field} (schema : xs.map Field.width = ys.map Field.width)
    (rank : pack xs = pack ys) : xs.map Field.value = ys.map Field.value := by
  rw [← recover_fields xs, ← recover_fields ys, schema, rank]

theorem marked_range {b : Nat} {xs : List Field} (bound : bits xs ≤ 244*b) :
    2^(256*b) ≤ 2^(256*b) + pack xs ∧
    2^(256*b) + pack xs < 2^(256*b) + 2^(248*b) := by
  have lt : pack xs < 2^(248*b) := Nat.lt_of_lt_of_le (pack_lt xs)
    (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left lt _⟩

end Patch

namespace Patch



def afterMark : Nat → List Bool → List Nat
  | _, [] => []
  | c, false :: bs => afterMark (c+1) bs
  | c, true :: bs => c :: afterMark 0 bs

def gaps : List Bool → List Nat
  | [] => []
  | false :: bs => gaps bs
  | true :: bs => afterMark 0 bs

def marks : List Bool → Nat
  | [] => 0
  | false :: bs => marks bs
  | true :: bs => marks bs + 1

theorem after_bound (bs : List Bool) (c : Nat) :
    (afterMark c bs).sum + marks bs ≤ bs.length + c := by
  induction bs generalizing c with
  | nil => simp [afterMark, marks]
  | cons d bs ih =>
    cases d with
    | false =>
      have h := ih (c+1)
      rw [afterMark, marks, List.length_cons]
      omega
    | true =>
      have h := ih 0
      rw [afterMark, marks, List.length_cons, List.sum_cons]
      omega

theorem gap_bound (bs : List Bool) : (gaps bs).sum + marks bs ≤ bs.length := by
  induction bs with
  | nil => decide
  | cons d bs ih =>
    cases d with
    | false =>
      rw [gaps, marks, List.length_cons]
      omega
    | true =>
      have h := after_bound bs 0
      rw [gaps, marks, List.length_cons]
      omega

theorem mask_rank_width {b : Nat} {bs : List Bool}
    (hlen : bs.length = 64*b) (hm : 29*b ≤ marks bs) :
    64*b + b + 4*b + (gaps bs).sum + 4*(64*b-marks bs) ≤ 244*b :=
  rank_width hm (hlen ▸ gap_bound bs)


theorem short_alias :
    Pass 2 1 0 [none, some 1, none] 1 ∧
    Pass 2 3 0 [none, some 1, none] 1 ∧ (1 : Nat) ≠ 3 := by
  exact ⟨.ordinary (.marked (.ordinary (.done _))),
    .ordinary (.marked (.ordinary (.done _))), by decide⟩

end Patch

#print axioms Patch.Pass.split
#print axioms Patch.Pass.unique
#print axioms Patch.replay
#print axioms Patch.Pass.recover
#print axioms Patch.clock_matching
#print axioms Patch.threshold_pos
#print axioms Patch.Pass.no_flags
#print axioms Patch.Pass.fragment_bound
#print axioms Patch.Pass.prefix_bits
#print axioms Patch.mask_rank_width
#print axioms Patch.vertex_width
#print axioms Patch.unique_fields
#print axioms Patch.marked_range
#print axioms Patch.short_alias

namespace Patch

def maskValue : List Bool → Nat
  | [] => 0
  | false :: bs => 2 * maskValue bs
  | true :: bs => 1 + 2 * maskValue bs

theorem maskBound (bs : List Bool) : maskValue bs < 2^bs.length := by
  induction bs with
  | nil => decide
  | cons d bs ih =>
    cases d <;> rw [maskValue, List.length_cons, Nat.pow_succ] <;> omega

theorem maskUnique {bs cs : List Bool} (hlen : bs.length = cs.length)
    (h : maskValue bs = maskValue cs) : bs = cs := by
  induction bs generalizing cs with
  | nil => cases cs with
    | nil => rfl
    | cons e cs => simp at hlen
  | cons d bs ih =>
    cases cs with
    | nil => simp at hlen
    | cons e cs =>
      have hl : bs.length = cs.length := Nat.succ.inj hlen
      cases d <;> cases e <;> rw [maskValue, maskValue] at h
      · rw [ih hl (by omega)]
      · exfalso; omega
      · exfalso; omega
      · rw [ih hl (by omega)]

def maskField (bs : List Bool) : Field := ⟨bs.length, maskValue bs, maskBound bs⟩



theorem patch_unique {bs cs : List Bool} {xs ys : List Field}
    (hlen : bs.length = cs.length)
    (schema : bs = cs → xs.map Field.width = ys.map Field.width)
    (rank : pack (maskField bs :: xs) = pack (maskField cs :: ys)) :
    bs = cs ∧ xs.map Field.value = ys.map Field.value := by
  simp only [pack, maskField, ← hlen] at rank
  have same := congrArg (fun r => r % 2^bs.length) rank
  have hc := maskBound cs
  rw [← hlen] at hc
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (maskBound bs)] at same
  have he := maskUnique hlen same
  rw [same] at rank
  exact ⟨he, unique_fields (schema he) (Nat.eq_of_mul_eq_mul_left
    (Nat.pow_pos (by decide)) (Nat.add_left_cancel rank))⟩

end Patch
#print axioms Patch.patch_unique
#print axioms Patch.maskUnique
#print axioms Patch.maskBound

namespace Patch.Clock

abbrev Ticks := List (Option Nat)

def bitLength (v : Nat) := if v = 0 then 0 else v.log2 + 1

theorem fits (v : Nat) : v < 2^bitLength v := by
  by_cases h : v = 0
  · subst v; decide
  · simp only [bitLength, h, ↓reduceIte]
    exact Nat.lt_log2_self




inductive Walk : Nat → Nat → Ticks → Prop where
  | done (x n : Nat) : Walk x n []
  | idle {x n xs} : Walk x (n+1) xs → Walk x n (none :: xs)
  | hidden {x y n xs} : bitLength (x ^^^ y) ≤ n → Walk y 0 xs → Walk x n (none :: xs)
  | marked {x y n xs} : bitLength (x ^^^ y) ≤ n → Walk y 0 xs → Walk x n (some y :: xs)

def mask (xs : Ticks) := xs.map Option.isSome

def later (m : Nat) : Ticks → List Nat
  | [] => []
  | none :: xs => later m xs
  | some y :: xs => (m ^^^ y) :: later y xs

def changes : Ticks → List Nat
  | [] => []
  | none :: xs => changes xs
  | some y :: xs => later y xs

def Valid (ws vs : List Nat) : Prop :=
  ∃ fs : List Field, fs.map Field.width = ws ∧ fs.map Field.value = vs

theorem validNil : Valid [] [] := ⟨[], rfl, rfl⟩

theorem validCons {v w : Nat} {ws vs : List Nat} (h : v < 2^w)
    (tail : Valid ws vs) : Valid (w :: ws) (v :: vs) := by
  obtain ⟨fs,hw,hv⟩ := tail
  exact ⟨⟨w,v,h⟩ :: fs, congrArg (List.cons w) hw, congrArg (List.cons v) hv⟩

variable {x y n m g : Nat} {xs ys : Ticks}

theorem bridge (hm : m ^^^ x < 2^g) (hw : bitLength (x ^^^ y) ≤ n)
    (hg : n ≤ g) : m ^^^ y < 2^g := by
  have hy := Nat.lt_of_lt_of_le (fits (x ^^^ y))
    (Nat.pow_le_pow_right (by decide : 2 > 0) (Nat.le_trans hw hg))
  have h := Nat.xor_lt_two_pow hm hy
  rw [Nat.xor_assoc, ← Nat.xor_assoc x x y, Nat.xor_self, Nat.zero_xor] at h
  exact h

theorem Walk.after (h : Walk x n xs) (hg : n ≤ g) (hm : m ^^^ x < 2^g) :
    Valid (afterMark g (mask xs)) (later m xs) := by
  induction h generalizing m g with
  | done => exact validNil
  | idle _ ih =>
    exact ih (Nat.succ_le_succ hg)
      (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (Nat.le_succ g)))
  | hidden hw _ ih =>
    exact ih (Nat.zero_le (g+1)) (Nat.lt_of_lt_of_le (bridge hm hw hg)
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ g)))
  | @marked x y n xs hw ht ih =>
    have reset : y ^^^ y < 2^0 := by rw [Nat.xor_self]; decide
    exact validCons (bridge hm hw hg) (ih (Nat.le_refl 0) reset)

theorem Walk.valid (h : Walk x n xs) : Valid (gaps (mask xs)) (changes xs) := by
  induction h with
  | done => exact validNil
  | idle _ ih => exact ih
  | hidden _ _ ih => exact ih
  | @marked x y n xs _ ht _ =>
    have reset : y ^^^ y < 2^0 := by rw [Nat.xor_self]; decide
    exact ht.after (Nat.le_refl 0) reset

theorem Walk.cut (h : Walk x n (xs ++ ys)) :
    Walk x n xs ∧ ∃ z k, Walk z k ys := by
  induction xs generalizing x n with
  | nil => exact ⟨.done _ _, x, n, h⟩
  | cons d xs ih =>
    rw [List.cons_append] at h
    cases h with
    | idle ht => exact ⟨.idle (ih ht).1, (ih ht).2⟩
    | hidden hw ht => exact ⟨.hidden hw (ih ht).1, (ih ht).2⟩
    | marked hw ht => exact ⟨.marked hw (ih ht).1, (ih ht).2⟩

theorem Walk.pad (h : Walk x n xs) (k : Nat) :
    Walk x n (xs ++ List.replicate k none) := by
  induction h with
  | done x n =>
    induction k generalizing n with
    | zero => exact .done _ _
    | succ k ih => exact .idle (ih (n+1))
  | idle _ ih => exact .idle ih
  | hidden hw _ ih => exact .hidden hw ih
  | marked hw _ ih => exact .marked hw ih

end Patch.Clock

namespace Patch.Clock

theorem later_pad (xs : Ticks) (m k : Nat) :
    later m (xs ++ List.replicate k none) = later m xs := by
  induction xs generalizing m with
  | nil =>
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  | cons d xs ih =>
    cases d <;> simp [later, ih]

theorem changes_pad (xs : Ticks) (k : Nat) :
    changes (xs ++ List.replicate k none) = changes xs := by
  induction xs with
  | nil =>
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  | cons d xs ih =>
    cases d <;> simp [changes, ih, later_pad]

theorem marks_pad (xs : Ticks) (k : Nat) :
    marks (mask (xs ++ List.replicate k none)) = marks (mask xs) := by
  induction xs with
  | nil =>
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  | cons d xs ih =>
    cases d
    · exact ih
    · exact congrArg Nat.succ ih

theorem receipt {x n b : Nat} {pre xs post : Ticks}
    (h : Walk x n (pre ++ (xs ++ post))) (len : xs.length ≤ 64*b)
    (enough : 29*b ≤ marks (mask xs)) :
    let k := 64*b - xs.length
    let bs := mask (xs ++ List.replicate k none)
    bs = mask xs ++ List.replicate k false ∧ bs.length = 64*b ∧
    marks bs = marks (mask xs) ∧ Valid (gaps bs) (changes xs) ∧
    64*b + b + 4*b + (gaps bs).sum + 4*(64*b - marks bs) ≤ 244*b := by
  intro k bs
  obtain ⟨z,u,hy⟩ := h.cut.2
  have hv := (hy.cut.1.pad k).valid
  rw [changes_pad] at hv
  have hl : bs.length = 64*b := by
    simp only [bs, mask, List.length_map, List.length_append, List.length_replicate, k]
    omega
  have hm : marks bs = marks (mask xs) := marks_pad xs k
  exact ⟨by simp [bs, mask], hl, hm, hv, mask_rank_width hl (hm.symm ▸ enough)⟩

end Patch.Clock

#print axioms Patch.Clock.receipt

namespace Patch.Clock

theorem Walk.delay {x n : Nat} {xs : Ticks} (k : Nat)
    (h : Walk x (n+k) xs) : Walk x n (List.replicate k none ++ xs) := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    apply Walk.idle
    exact ih (by rw [Nat.add_right_comm]; exact h)

def restore (x : Nat) : List Nat → List Nat
  | [] => []
  | v :: vs => (x ^^^ v) :: restore (x ^^^ v) vs

theorem restore_later (xs : Ticks) (m : Nat) :
    restore m (later m xs) = xs.filterMap id := by
  induction xs generalizing m with
  | nil => rfl
  | cons v xs ih =>
    cases v with
    | none => exact ih m
    | some y =>
      rw [later, restore, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, ih]
      rfl

theorem restore_marked (pre xs : Ticks) (m : Nat)
    (empty : pre = List.replicate pre.length none) :
    let ts := pre ++ some m :: xs
    m :: restore m (changes ts) = ts.filterMap id := by
  intro ts
  unfold ts
  generalize hlen : pre.length = n at empty
  rw [empty]
  clear hlen empty
  induction n with
  | zero =>
    rw [List.replicate_zero, List.nil_append, changes, restore_later]
    rfl
  | succ n ih => exact ih

end Patch.Clock

#print axioms Patch.Clock.restore_marked

namespace Patch.Clock


def contact (R : Bool → Nat → Nat → Prop) : List Bool → List Nat → List Nat → Prop
  | [], [], [] => True
  | a::bs, x::xs, y::ys => R a x y ∧ contact R bs xs ys
  | _, _, _ => False

def identityTest (flag : Bool) (input output : Nat) := flag = false ∧ input = output

theorem tail_iff (bs : List Bool) (xs ys : List Nat) :
    contact identityTest bs xs ys ↔ bs = List.replicate xs.length false ∧ xs = ys := by
  induction bs generalizing xs ys with
  | nil =>
    cases xs <;> cases ys <;> simp [contact, List.replicate_succ]
  | cons a bs ih =>
    cases xs <;> cases ys <;>
      simp [contact, identityTest, ih, List.replicate_succ] <;>
      grind



theorem partial_block (R : Bool → Nat → Nat → Prop) (ts : Ticks)
    (w u tailIn tailOut : List Nat) (spare : List Bool) :
    (contact R (mask ts) w u ∧ contact identityTest spare tailIn tailOut) ↔
    contact R (mask ts) w u ∧
      mask ts ++ spare = mask (ts ++ List.replicate tailIn.length none) ∧
      tailIn = tailOut := by
  rw [tail_iff]
  simp [mask]

end Patch.Clock

#print axioms Patch.Clock.partial_block



namespace EntryClock
open Patch.Clock
theorem scaleGuard (p : Nat) (l : 10 ≤ p) : 56*p ≤ 2^p := by
  obtain ⟨k,rfl⟩ : ∃ k, p = 10+k := ⟨p-10,by omega⟩
  clear l
  induction k with
  | zero => decide
  | succ k ih => rw [← Nat.add_assoc,Nat.pow_succ];omega

theorem scaleUpper (p b : Nat) (l : 10 ≤ p) (h : b < 2^(8*p+8)) :
    2*b ≤ 2^(16*p) := by
  rw [Nat.mul_comm]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt h))
  rw [← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem block {x y n d : Nat} (same : x/2^d = y/2^d) (paid : d ≤ n) :
    bitLength (x ^^^ y) ≤ n := by
  have e : (x ^^^ y)/2^d = 0 := by
    rw [← Nat.shiftRight_eq_div_pow,Nat.shiftRight_xor_distrib,Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow,same,Nat.xor_self]
  have h : x ^^^ y < 2^d := by
    have t := Nat.div_add_mod (x ^^^ y) (2^d)
    rw [e,Nat.mul_zero,Nat.zero_add] at t
    exact t ▸ Nat.mod_lt (x ^^^ y) (Nat.pow_pos (by decide))
  unfold bitLength
  split
  · omega
  next hz =>
    have z := Nat.log2_lt hz |>.mpr h
    omega

#print axioms block
end EntryClock

namespace EntryClock
open PhaseClock PhaseClock.Plan



def Paid (t c d : Nat) := t*c + 8*d ≤ 17*(t*d)
def fee (c : Nat) := if c = 0 then 0 else c+8

variable {t c d u v n : Nat}

theorem leaf : Paid 1 (fee 1) 1 := by unfold Paid; decide

theorem fee_triangle (h : c ≤ u+v) : fee c ≤ fee u + fee v := by
  unfold fee; grind

theorem Paid.add (a : Paid t c d) (b : Paid t u v) (h : n ≤ c+u) :
    Paid t n (d+v) := by
  have := Nat.mul_le_mul_left t h
  unfold Paid at *
  simp only [Nat.mul_add] at *
  omega

theorem Paid.reset (a : Paid t c d) (ht : 0 < t) (h : d ≤ v) : Paid t c v := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have : Paid t 0 k := by
    have := Nat.mul_le_mul_right k ht
    simp only [Nat.one_mul] at this
    unfold Paid
    rw [Nat.mul_zero]
    omega
  exact a.add this (by omega)

theorem Paid.parent (a : Paid t c d) (h : 2*t ≤ d) : Paid (2*t) (fee c) d := by
  have f := Nat.mul_le_mul_left t (show fee c ≤ c+8 by unfold fee;split <;> omega)
  rw [Nat.mul_add, Nat.mul_comm t 8] at f
  unfold Paid at *
  rw [Nat.mul_assoc,Nat.mul_assoc]
  omega

theorem Paid.bound (a : Paid t c d) (ht : 0 < t) : c ≤ 17*d := by
  apply Nat.le_of_mul_le_mul_left _ ht
  rw [Nat.mul_left_comm t]
  unfold Paid at a
  omega

variable {W : Type} [Zero W] [Add W] [Neg W]

def idle : Op W := .ordinary id (fun _ _ => rfl)

def openAt (f : W → W) (hf : Additive f) (k : Nat) (xs : List (Op W)) :=
  Op.ordinary f hf :: (List.replicate k idle ++ xs)

theorem opened (f : W → W) (hf : Additive f) (k : Nat) (xs : List (Op W)) (x : W) :
    Op.run (openAt f hf k xs) x = Op.run xs (f x) := by
  change Op.run (List.replicate k idle ++ xs) (f x) = _
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ];exact ih

def Charged (xs : List (Op W)) (degree : Nat) := xs.length ≤ 18*degree

theorem guard (p : Nat) (l : 10 ≤ p) (f : W → W) (hf : Additive f)
    (xs : List (Op W)) (h : 2^p ≤ d) (a : Paid (2^p) xs.length d) :
    Charged (openAt f hf (56*p-9) xs) d := by
  have := Nat.le_trans (scaleGuard p l) h
  have := a.bound (Nat.pow_pos (by decide))
  simp only [Charged,openAt,List.length_cons,List.length_append,List.length_replicate]
  omega

theorem upper (p b : Nat) (l : 10 ≤ p) (h : b < 2^(8*p+8))
    (f : W → W) (hf : Additive f) :
    Charged (openAt f hf (2*b) []) (2^(16*p)) := by
  have := scaleUpper p b l h
  have : 0 < (2:Nat)^(16*p) := Nat.pow_pos (by decide)
  simp only [Charged,openAt,List.length_cons,List.length_append,List.length_replicate,List.length_nil]
  omega

theorem Charged.append {xs ys : List (Op W)} (a : Charged xs d) (b : Charged ys v) :
    Charged (xs++ys) (d+v) := by
  unfold Charged at *
  rw [List.length_append]
  omega

theorem full (p : Plan) (L : Halving W) (xs : List (Op W)) (x : W)
    (a : Charged xs d) (fits : d ≤ p.D) :
    execute (xs.map (p.stage L)) 0 (256*p.D) (p.seed x) =
      p.seed (Op.run xs x) := by
  apply p.exactClock L xs x
  unfold Charged at a
  omega

#print axioms Paid.parent
#print axioms Paid.reset
#print axioms guard
#print axioms upper
#print axioms full
end EntryClock

namespace EntryClock
open Patch.Clock
variable {S T : Nat → Prop} {s t : Nat} {a b : Ticks}



def Segment (S : Nat → Prop) (s : Nat) (a : Ticks) :=
  (∀ y, some y ∈ a → S y) ∧
  ∀ x n tail, (∀ y, S y → bitLength (x ^^^ y) ≤ n+s) →
    Walk x n tail → (∀ y, S y → Walk y 0 tail) → Walk x n (a ++ tail)

theorem slack {x n m : Nat} (h : Walk x n a) (le : n ≤ m) : Walk x m a := by
  induction h generalizing m with
  | done => exact .done _ _
  | idle _ ih => exact .idle (ih (by omega))
  | hidden hw w => exact .hidden (Nat.le_trans hw le) w
  | marked hw w => exact .marked (Nat.le_trans hw le) w

theorem empty : Segment S s [] := ⟨by simp,fun _ _ _ _ w _ => w⟩

theorem tick (y : Nat) (mark : Bool) :
    Segment (· = y) 0 [if mark then some y else none] := by
  refine ⟨by cases mark <;> simp,?_⟩
  intro x n tail gap _ next
  cases mark
  · exact .hidden (gap y rfl) (next y rfl)
  · exact .marked (gap y rfl) (next y rfl)

theorem Segment.enter (h : Segment S s a) (k : Nat)
    (sub : ∀ y, S y → T y) (le : t ≤ k+s) :
    Segment T t (List.replicate k none ++ a) := by
  refine ⟨?_,?_⟩
  · intro y e; apply sub; apply h.1
    simpa using e
  intro x n tail gap w next
  rw [List.append_assoc]
  apply Walk.delay
  apply h.2
  · intro y hy
    have := gap y (sub y hy)
    omega
  · exact slack w (by omega)
  · exact fun y hy => next y (sub y hy)

def Span (S : Nat → Prop) (s : Nat) :=
  ∀ x, S x → ∀ y, S y → bitLength (x ^^^ y) ≤ s

theorem Segment.seq (i : Span S s) (h : Segment S s a) (g : Segment S s b) :
    Segment S s (a ++ b) := by
  refine ⟨?_,?_⟩
  · intro y e; exact (List.mem_append.mp e).elim (h.1 y) (g.1 y)
  intro x n tail gap w next
  rw [List.append_assoc]
  apply h.2 x n _ gap (g.2 x n _ gap w next)
  exact fun y hy => g.2 y 0 _ (by rw [Nat.zero_add]; exact i y hy) (next y hy) next

theorem join (i : Span S s) (xs : List Ticks) (h : ∀ a ∈ xs, Segment S s a) :
    Segment S s xs.flatten := by
  induction xs with
  | nil => exact empty
  | cons a xs ih => exact Segment.seq i (h a (.head _)) (ih fun b hb => h b (.tail _ hb))

theorem ballot (y : Nat) (votes : List Bool) :
    Segment (· = y) 0 (votes.map fun m => if m then some y else none) := by
  have same : Span (· = y) 0 := by
    rintro _ rfl _ rfl
    simp [bitLength]
  induction votes with
  | nil => exact empty
  | cons m ms ih => exact Segment.seq same (tick y m) ih

def region (s i y : Nat) := y / 2^s = i

theorem span (s i : Nat) : Span (region s i) s :=
  fun _ h _ g => block (h.trans g.symm) (Nat.le_refl _)

theorem parent (i k : Nat) (h : Segment (region s i) s a) :
    Segment (region (s+k) (i / 2^k)) (s+k) (List.replicate k none ++ a) := by
  apply h.enter
  · intro y e
    unfold region at *
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, e]
  · omega

theorem close (i : Nat) (hi : region s i 0) (h : Segment (region s i) s a) :
    Walk 0 0 a := by
  simpa using h.2 0 0 [] (by rw [Nat.zero_add]; exact span s i 0 hi)
    (.done _ _) (fun _ _ => .done _ _)

#print axioms ballot
#print axioms parent
#print axioms join
#print axioms close
end EntryClock

namespace EntryClock
open Patch Patch.Clock PhaseClock PhaseClock.Plan

def pad (a : Ticks) := if a = [] then [] else List.replicate 8 none ++ a

theorem length (a : Ticks) : (pad a).length = fee a.length := by
  cases a <;> simp [pad,fee] <;> omega

def expand (f : Nat → List Bool) (a : Ticks) : Ticks := a.flatMap fun
  | none => [none]
  | some i => (f i).map fun m => if m then some i else none

theorem expand_append (f : Nat → List Bool) (a b : Ticks) :
    expand f (a++b) = expand f a ++ expand f b := by
  simp [expand]

theorem expand_blank (f : Nat → List Bool) (k : Nat) :
    expand f (List.replicate k none) = List.replicate k none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,← List.singleton_append,expand_append,ih];rfl

theorem lift (f : Nat → List Bool) (s i : Nat) (a : Ticks)
    (h : Segment (region s i) s (expand f a)) :
    Segment (region (s+8) (i/256)) (s+8) (expand f (pad a)) := by
  unfold pad
  split
  · exact empty
  rw [expand_append,expand_blank]
  exact parent i 8 h

variable {W : Type} [Zero W] [Add W] [Neg W]
def emit (f : Nat → Leaf W) (a : Ticks) : List (Op W) :=
  a.map fun | none => idle | some i => .need (f i)

theorem upperRegion (p b i : Nat) (xs : List Ticks) (fit : i < 2^(2*b))
    (h : ∀ a ∈ xs, Segment (region (64*p) i) (64*p) a) :
    Segment (region (64*p+2*b) 0) (64*p+2*b)
      (List.replicate (2*b+1) none ++ xs.flatten) := by
  apply (join (span _ _) xs h).enter
  · intro y e
    unfold region at *
    rw [Nat.pow_add,← Nat.div_div_eq_div_mul,e,Nat.div_eq_of_lt fit]
  · omega

theorem receipt {pre xs post rest : Ticks} {b m s k : Nat}
    (h : Segment (region s 0) s (pre ++ (xs ++ post))) (fit : s ≤ 4*b)
    (first : xs = List.replicate k none ++ some m :: rest)
    (len : xs.length ≤ 64*b) (enough : 29*b ≤ marks (mask xs)) :
    let bs := mask (xs ++ List.replicate (64*b-xs.length) none)
    ∃ fs : List Field, fs.map Field.width = 4*b :: gaps bs ∧
      fs.map Field.value = m :: changes xs ∧
      m :: restore m (changes xs) = xs.filterMap id ∧
      64*b + b + 4*b + (gaps bs).sum + 4*(64*b - marks bs) ≤ 244*b := by
  have mem : some m ∈ xs := by rw [first];simp
  have e := h.1 m (List.mem_append_right _ (List.mem_append_left _ mem))
  have hi : region s 0 0 := by simp [region]
  have z := span _ _ 0 hi m e
  rw [Nat.zero_xor] at z
  have hm := Nat.lt_of_lt_of_le (fits m)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_trans z fit))
  obtain ⟨_,_,_,hv,cost⟩ := Patch.Clock.receipt (close 0 hi h) len enough
  obtain ⟨fs,hw,hv⟩ := validCons hm hv
  refine ⟨fs,hw,hv,?_,cost⟩
  rw [first]
  exact restore_marked _ _ _ (by simp)

#print axioms upperRegion
#print axioms receipt
end EntryClock

namespace EntryClock
open Merge Graph Lean.Grind

def demand (t c : Nat) := (t*c+(17*t-8)-1)/(17*t-8)

theorem enough {t : Nat} (ht : 0 < t) (c d : Nat) :
    demand t c ≤ d ↔ Paid t c d := by
  unfold demand Paid
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul (by omega),Nat.succ_mul d (17*t-8),Nat.mul_sub,
    Nat.mul_comm d 8, Nat.mul_left_comm d 17,Nat.mul_comm d t]
  have := Nat.mul_le_mul_right d ht
  rw [Nat.one_mul] at this
  omega

variable {X K : Type} [Ring K]

structure Meter (X : Type) where
  count : X → X → Nat
  triangle : ∀ x y z, count x z ≤ count x y + count y z
  self : ∀ x, count x x = 0

def Meter.read (m : Meter X) (w s : X → Nat) (t : Nat) (ht : 0 < t) : Merge.Read X :=
  ⟨w,s,fun x y => demand t (m.count x y), by
    intro x y z
    apply (enough ht _ _).mpr
    have ok (n : Nat) := (enough ht n _).mp (Nat.le_refl (demand t n))
    exact (ok _).add (ok _) (m.triangle x y z),by
    intro x; rw [m.self]; apply Nat.eq_zero_of_le_zero; apply (enough ht _ _).mpr
    simp [Paid]⟩

def Meter.up (m : Meter X) : Meter (Bool × X) :=
  ⟨fun x y => fee (m.count x.2 y.2),fun x y z => fee_triangle (m.triangle x.2 y.2 z.2),by intro x;simp [m.self,fee]⟩

variable (m : Meter X) (w s : X → Nat) (t : Nat) (ht : 0 < t)

theorem upgrade (v : Bool × X → Nat) {p : Bool × X → Bool} {a : Graph.Op K (Bool × X)}
    (h : Merge.Read.ok { (m.read w s t ht).retain with w := v } (2*t) p a) :
    (m.up.read v (fun x => s x.2) (2*t) (by omega)).ok (2*t) p a := by
  refine ⟨h.1.weaken ?_, h.2⟩
  intro x y hxy
  rcases hxy with ⟨e,f,g⟩
  simp only [Merge.Read.retain,Meter.read] at g f
  refine ⟨e,f,?_⟩
  have z := (enough ht (m.count x.2 y.2) (v y-v x)).mp (by omega)
  have b := (enough (t := 2*t) (by omega) _ _).mpr (z.parent (by omega))
  simp only [Meter.read,Meter.up]
  omega

theorem both {p : X → Bool} {a : Graph.Op K X} (u : (m.read w s t ht).ok t p a)
    {k : K} (half : k+k=1) :
    let z := (m.read w s t ht).parts t a
    let next := fun (v : Bool × X → Nat) => m.up.read v (fun x => s x.2) (2*t) (by omega)
    (next (fun x => if x.1 then 2*t else 0)).ok (2*t) Prod.fst (Bit.down z.lo) ∧
    (next (fun x => w x.2)).ok (2*t) (Bit.raise p) (Bit.plus z.lo z.hi (sign p) k) := by
  obtain ⟨d,r⟩ := (m.read w s t ht).merge t u half
  exact ⟨upgrade m w s t ht _ d,upgrade m w s t ht _ r⟩

#print axioms both
end EntryClock
namespace EntryClock
open Merge Graph Lean.Grind
variable {K X Y : Type} [Ring K]

def Meter.join (m : Meter X) (n : Meter Y) : Meter (X × Y) where
  count x y := m.count x.1 y.1 + n.count x.2 y.2
  triangle x y z := by
    have := m.triangle x.1 y.1 z.1
    have := n.triangle x.2 y.2 z.2
    omega
  self x := by simp [m.self,n.self]

theorem children (m : Meter X) (n : Meter Y) (w s : X → Nat) (v r : Y → Nat)
    (t : Nat) (ht : 0 < t) {a : Op K X} {b : Op K Y} {p : X → Bool} {q : Y → Bool}
    (h : (m.read w s t ht).ok t p a) (g : (n.read v r t ht).ok t q b) :
    ((m.join n).read (fun x => w x.1 + v x.2) (fun x => s x.1 + r x.2) t ht).ok t
      (parity p q) (prod (1+a) (1+b)-1) := by
  have e := Merge.Read.children _ _ t h g
  refine ⟨e.1.weaken ?_,e.2⟩
  intro x y rxy
  refine ⟨rxy.1,rxy.2.1,Nat.le_trans (Nat.add_le_add_left ?_ _) rxy.2.2⟩
  have z (c : Nat) := (enough ht c _).mp (Nat.le_refl (demand t c))
  exact (enough ht _ _).mpr ((z _).add (z _) (Nat.le_refl _))

#print axioms children
end EntryClock

namespace EntryClock
open Merge Graph Lean.Grind Patch.Clock

def changesAt : Nat → List Bool → List Bool → List Nat
  | i,x::xs,y::ys => (if x=y then [] else [i]) ++ changesAt (i+1) xs ys
  | _,_,_ => []

theorem shifts (xs ys a b : List Bool) (i : Nat) (h : xs.length = ys.length) :
    changesAt i (xs++a) (ys++b) = changesAt i xs ys ++ changesAt (i+xs.length) a b := by
  induction xs generalizing ys i with
  | nil => cases ys <;> simp_all [changesAt]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp only [List.cons_append,changesAt,ih ys (i+1) h,List.append_assoc,List.length_cons]
      rw [show i+1+xs.length = i+(xs.length+1) by omega]

theorem unchanged (a : Ticks) : (pad a).filterMap id = a.filterMap id := by
  unfold pad; split
  · subst a; rfl
  rw [List.filterMap_append];rfl



structure Forest (K : Type) [Ring K] (t s k : Nat) where
  X : Type
  pack : Pack X
  pos : 0 < t
  meter : Meter X
  w : X → Nat
  bits : X → List Bool
  level : k ≤ s
  room : pack.bits + (if k = 0 then 2 else 1) ≤ 2 * 2^(s-k)
  width : ∀ x, (bits x).length = 2^(s-k)
  p : X → Bool
  a : Op K X
  valid : (meter.read w (fun x => (bits x).count true) t pos).ok t p a
  trace : Nat → X → X → Ticks
  issued : ∀ i x y, (trace i x y).filterMap id = changesAt (i*2^(s-k)) (bits x) (bits y)
  size : ∀ i x y, (trace i x y).length = meter.count x y
  walk : ∀ f i x y, Segment (region s (i/2^k)) s (expand f (trace i x y))

namespace Forest
variable {K : Type} [Ring K] {t s k : Nat}

def point : Meter Bool :=
  ⟨fun x y => if x=y then 0 else 9,by intros; grind,by simp⟩

def seed : Forest K 1 8 8 where
  X := Bool
  pack := Pack.bit
  pos := by decide
  meter := point
  w := Bool.toNat
  bits x := [x]
  level := by decide
  room := by decide
  width _ := rfl
  issued i x y := by cases x <;> cases y <;> simp [pad,changesAt]
  p := id
  a := Block.lower 1 - 1
  valid := by
    have u := Merge.Read.seed (K := K)
    refine ⟨u.1.weaken ?_,u.2⟩
    intro x y e
    have h : x.toNat < y.toNat := e.1
    cases x <;> cases y <;> first | contradiction | (unfold Merge.Read.step; decide)
  trace i x y := if x=y then [] else pad [some i]
  size i x y := by split <;> simp_all [point,pad]
  walk f i x y := by
    split
    · exact empty
    apply lift f 0
    have hr : region 0 i = (· = i) := by funext y;simp [region]
    rw [hr]
    simpa [expand] using ballot i (f i)

theorem pairIndex (i k b : Nat) (h : b < 2) : (2*i+b)/2^(k+1) = i/2^k := by
  rw [Nat.mul_comm 2 i,Nat.pow_succ,Nat.mul_comm (2^k),← Nat.div_div_eq_div_mul,Port.div_at i h]

def double (r : Forest K t s (k+1)) : Forest K t s k where
  X := r.X × r.X
  pack := r.pack.double
  pos := r.pos
  meter := r.meter.join r.meter
  w x := r.w x.1 + r.w x.2
  bits x := r.bits x.1 ++ r.bits x.2
  level := Nat.le_of_succ_le r.level
  room := by
    have h := r.level
    have b := r.room
    simp only [Nat.succ_ne_zero,ite_false] at b
    change r.pack.bits+r.pack.bits+_ ≤ _
    rw [show s-k = s-(k+1)+1 by omega,Nat.pow_succ]
    split <;> omega
  width x := by
    have := r.level
    rw [List.length_append,r.width,r.width,show s-k = s-(k+1)+1 by omega,Nat.pow_succ]
    omega
  issued i x y := by
    have := r.level
    rw [List.filterMap_append,r.issued,r.issued,shifts _ _ _ _ _ (by rw [r.width,r.width]),r.width,
      show s-k = s-(k+1)+1 by omega,Nat.pow_succ,Nat.add_zero,Nat.add_mul,Nat.one_mul,
      Nat.mul_comm 2 i,Nat.mul_assoc,Nat.mul_comm 2]
  p := parity r.p r.p
  a := prod (1+r.a) (1+r.a)-1
  valid := by
    simp only [List.count_append]
    exact children _ _ _ _ _ _ t r.pos r.valid r.valid
  trace i x y := r.trace (2*i+0) x.1 y.1 ++ r.trace (2*i+1) x.2 y.2
  size i x y := by rw [List.length_append,r.size,r.size]; rfl
  walk f i x y := by
    rw [expand_append]
    have a := r.walk f (2*i+0) x.1 y.1
    have b := r.walk f (2*i+1) x.2 y.2
    rw [pairIndex i k 0 (by decide)] at a
    rw [pairIndex i k 1 (by decide)] at b
    exact Segment.seq (span _ _) a b

def branch (r : Forest K t s 0) {u : K} (e : u+u=1) (low : Bool) :
    Forest K (2*t) (s+8) 8 where
  X := Bool × r.X
  pack := Pack.bit.pair r.pack
  pos := Nat.mul_pos (by decide) r.pos
  meter := r.meter.up
  w x := if low then (if x.1 then 2*t else 0) else r.w x.2
  bits x := r.bits x.2
  level := by omega
  room := by
    have b := r.room
    simp only [Nat.sub_zero,ite_true] at b
    simp [Pack.pair,Pack.bit];omega
  width x := by simp [r.width]
  issued i x y := by rw [unchanged,r.issued];simp
  p := if low then Prod.fst else Bit.raise r.p
  a := let z := (r.meter.read r.w (fun x => (r.bits x).count true) t r.pos).parts t r.a
       if low then Bit.down z.lo else Bit.plus z.lo z.hi (sign r.p) u
  valid := by
    have h := both _ _ _ _ r.pos r.valid e
    cases low
    · exact h.2
    · exact h.1
  trace i x y := pad (r.trace i x.2 y.2)
  size i x y := by rw [length,r.size]; rfl
  walk f i x y := by
    have h := r.walk f i x.2 y.2
    rw [Nat.pow_zero,Nat.div_one] at h
    exact lift f s i _ h

def tree {u : K} (e : u+u=1) (low : Nat → Bool) : (h : Nat) → Forest K (2^h) (8*h+8) 8
  | 0 => seed
  | h+1 => by
    rw [Nat.pow_succ,Nat.mul_comm (2^h),Nat.mul_succ]
    exact (tree e low h).double.double.double.double.double.double.double.double.branch e (low (h+1))

#print axioms tree
end Forest
end EntryClock
namespace EntryClock.Forest
open Lean.Grind Patch.Clock PhaseClock
variable {K W : Type} [Ring K] [Zero W] [Add W] [Neg W] {p : Nat}

theorem rows (r : Forest K (2^p) (8*p+8) 8) (f : r.X → K) (y : r.X) :
    r.pack.row r.a f y (2^r.pack.bits) = r.a.app f y :=
  r.pack.eval _ r.valid.2.1 f y


theorem selected (r : Forest K (2^p) (8*p+8) 8) (l : 10 ≤ p)
    (i j : Nat) (y : r.X) (nonzero : r.pack.entry r.a j y ≠ 0)
    (phase : Nat → Leaf W) (g : W → W) (hg : Additive g) (f : Nat → List Bool) :
    let x := r.pack.get j
    let a := r.trace i x y
    let d := r.w y - r.w x
    2^p ≤ d ∧ Charged (openAt g hg (56*p-9) (emit phase a)) d ∧
    Segment (region (64*p) (i/2^(56*p))) (64*p)
      (List.replicate (56*p-8) none ++ expand f a) := by
  intro x a d
  obtain ⟨_,e,u⟩ := r.pack.nonzero _ r.valid.1 nonzero
  simp only [Meter.read] at e u
  have v : 2^p ≤ d := by unfold d x;omega
  refine ⟨v,guard p l _ _ _ v ?_,?_⟩
  · simp only [emit,List.length_map,a,r.size]
    apply (enough r.pos _ _).mp
    unfold d x
    omega
  · have h := parent _ (56*p-8) (r.walk f i x y)
    rw [show 8*p+8+(56*p-8) = 64*p by omega, Nat.div_div_eq_div_mul,
      ← Nat.pow_add, show 8+(56*p-8) = 56*p by omega] at h
    exact h

#print axioms rows
#print axioms selected
end EntryClock.Forest

namespace Rows
open Lean.Grind
variable {K : Type} [Ring K]



structure Recipe (K : Type) where
  B : Nat
  out : Nat
  rows : List (Port.Row K)

def Recipe.job (p : Recipe K) (g : Nat) := p.B*2^(2*g)

structure Correct (half : K) (g : Nat) (p : Recipe K) : Prop where
  positive : 0 < p.B
  divisor : p.B ∣ 2^(2*g)
  fit : Fits g p.B p.out p.rows
  action : ∀ x : Port.Store K, ∀ h d j, d < 2^(2*g) → j < p.B →
    Port.run (Window.arithmetic half) p.rows 0 x p.out h d j =
    Window.kernel half g (fun i => x 0 h i j) d

def direct (half : K) (g : Nat) : Recipe K := ⟨1,1,[Window.base half g]⟩

theorem direct_correct (half : K) (g : Nat) : Correct half g (direct half g) := by
  refine ⟨Nat.zero_lt_one,Nat.one_dvd _,⟨⟨Window.valid half g,trivial⟩,Nat.le_refl _,rfl⟩,?_⟩
  intro x h d j _ hj
  have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
  subst j
  exact Window.direct half g x h d

theorem radix {q i n : Nat} (p : 0 < n) (hi : i < q*n) : i/n < q :=
  (Nat.div_lt_iff_lt_mul p).mpr hi

def eval (p : Recipe K) (g : Nat) (call : Child K) (x : Tape K) :=
  applyPlan call g (x.size / p.job g) p.B p.out (p.rows.map record) x

def Answer (half : K) (g : Nat) (x z : Tape K) :=
  z.size = x.size ∧ ∀ i, i < x.size →
    get z i 0 = Window.kernel half g (fun j => get x j 0) i

theorem tile {p : Recipe K} {g : Nat} {half : K} (ok : Correct half g p)
    {n : Nat} (big : 2^(4*g) ∣ n) : p.job g ∣ n := by
  have eq : 2^(4*g) = 2^(2*g)*2^(2*g) := by rw [← Nat.pow_add,show 2*g+2*g=4*g by omega]
  rw [eq] at big
  apply Nat.dvd_trans _ big
  obtain ⟨k,h⟩ := ok.divisor
  refine ⟨k,?_⟩
  rw [Recipe.job,Nat.mul_right_comm p.B,h]

theorem compiled {p : Recipe K} {g : Nat} {half : K} (ok : Correct half g p)
    (call : Child K) (ready : Ready g half call) (x : Tape K) (big : 2^(4*g) ∣ x.size) :
    Answer half g x (eval p g call x) := by
  let H := x.size / p.job g
  have card : H*p.B*2^(2*g) = x.size := by
    rw [Nat.mul_assoc]
    exact Nat.div_mul_cancel (tile ok big)
  constructor
  · simp only [eval,applyPlan,drain,tab,Array.size_ofFn]
    exact card
  intro i hi
  rw [← card] at hi
  have pd : 0 < 2^(2*g) := Nat.pow_pos (by decide)
  have hd := Nat.mod_lt i pd
  have hj := Nat.mod_lt (i / 2^(2*g)) ok.positive
  have hh := radix ok.positive (radix pd hi)
  have e := result_at call ready p.rows ok.fit x hh hj hd
  rw [ok.action _ _ _ _ hd hj] at e
  unfold initial at e
  rw [fibre _ g _ _ (fun k => get x k 0) hd,Nat.div_add_mod',Nat.div_add_mod'] at e
  exact e

def descend (make : Nat → Recipe K) : Nat → Child K
  | 0 => fun _ _ => #[]
  | f+1 => fun g x => eval (make g) g (descend make f) x

theorem all_sizes {make : Nat → Recipe K} {half : K}
    (family : ∀ w, (∃ j : Nat, w = 2^j) → Correct half w (make w))
    (f g : Nat) (dy : ∃ j : Nat, g = 2^j) (room : g < f)
    (x : Tape K) (big : 2^(4*g) ∣ x.size) : Answer half g x (descend make f g x) := by
  induction f generalizing g x with
  | zero => omega
  | succ f ih =>
    rw [descend]
    apply compiled (family g dy) _ _ x big
    intro w lt dy z size i hi
    have dvd : 2^(4*w) ∣ z.size := by rw [size];exact Nat.dvd_refl _
    exact (ih w dy (by omega) z dvd).2 i (by rw [size];exact hi)

theorem concrete (half : K) (g : Nat) (dy : ∃ j : Nat, g = 2^j)
    (x : Tape K) (big : 2^(4*g) ∣ x.size) :
    Answer half g x (descend (direct half) (g+1) g x) :=
  all_sizes (fun w _ => direct_correct half w) _ _ dy (by omega) x big

#print axioms direct_correct
#print axioms compiled
#print axioms all_sizes
#print axioms concrete
end Rows
end


section
namespace Pair
open Lean.Grind Lean.Grind.Semiring Lean.Grind.Ring Window

theorem lifted (x y k : Nat) :
    (x ^^^ y)*2^k = (x*2^k ^^^ y*2^k) := by
  rw [← Nat.shiftLeft_eq,Nat.shiftLeft_xor_distrib,Nat.shiftLeft_eq,Nat.shiftLeft_eq]

theorem join {i g : Nat} (a : Nat) (hi : i < 2^g) :
    a*2^g + i = (a*2^g ^^^ i) := by
  simpa using (Rows.strip_mask a g 0 i (Nat.pow_pos (by decide)) hi).symm

theorem pack {i j g : Nat} (a b : Nat) (hi : i < 2^g) (hj : j < 2^g) :
    ((a*2^g+i) ^^^ (b*2^g+j)) = (a ^^^ b)*2^g + (i ^^^ j) := by
  rw [join a hi,join b hj,join _ (Nat.xor_lt_two_pow hi hj),lifted,
    Nat.xor_assoc,Nat.xor_assoc,← Nat.xor_assoc i, Nat.xor_comm i (b*2^g),Nat.xor_assoc]

theorem low {i : Nat} (a : Nat) (h : i < 2) : (a*2 ^^^ i) = a*2+i :=
  (join (g := 1) a h).symm

def code (g k u v : Nat) := (v*2^g+u)*2^k

theorem split_code {g k u v i j : Nat}
    (hi : i < 2) (hj : j < 2) (hu : u*2 < 2^g) (small : 2 ≤ 2^g) :
    code g k (u*2+i) (v*2+j) = (code g (k+1) u v ^^^ code g k i j) := by
  have a : (v*2^g+u)*2^(k+1) = (v*2*2^g+u*2)*2^k := by
    rw [Nat.pow_succ,Nat.mul_comm (2^k),← Nat.mul_assoc,Nat.add_mul,Nat.mul_right_comm v (2^g)]
  unfold code
  rw [a,← lifted,pack _ _ hu (Nat.lt_of_lt_of_le hi small),low _ hj,low _ hi]

variable {K : Type} [CommRing K]

theorem pairs (f : Nat → K) (n : Nat) :
    sum f (n*2) = sum (fun i => f (i*2+0) + f (i*2+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.succ_mul,sum,sum,ih,sum,add_assoc]; rfl

theorem add (f h : Nat → K) (n : Nat) :
    sum f n + sum h n = sum (fun i => f i + h i) n := by
  induction n with
  | zero => simp [sum,add_zero]
  | succ n ih =>
    rw [sum,sum,sum,← ih]
    grind

theorem sign_pair (n u v : Nat) (i j : Nat) (hi : i < 2) (hj : j < 2) :
    sign (K := K) (n+1) (u*2+i) (v*2+j) =
    if i = 1 ∧ j = 1 then -(sign n u v) else sign n u v := by
  rw [sign,Port.div_at _ hi,Port.div_at _ hj,Port.mod_at _ hi,Port.mod_at _ hj]

def step (a : K) (g k : Nat) (x : Nat → K) (d : Nat) :=
  a*x (d ^^^ code g k 0 0) + a*x (d ^^^ code g k 0 1) +
    (a*x (d ^^^ code g k 1 0) + (-a)*x (d ^^^ code g k 1 1))

def part (a : K) (g k n : Nat) (x : Nat → K) (d : Nat) :=
  a^n * sum (fun u => sum (fun v => sign n u v * x (d ^^^ code g k u v)) (2^n)) (2^n)

#print axioms split_code

theorem four (a s p q r t : K) : a*(s*p+s*q+(s*r+(-s)*t)) = s*(a*p+a*q+(a*r+(-a)*t)) := by grind

theorem factor (a : K) (g k n : Nat) (x : Nat → K) (d : Nat) (fit : n+1 ≤ g) :
    part a g k (n+1) x d = part a g (k+1) n (step a g k x) d := by
  unfold part
  rw [pow_succ, Nat.pow_succ, pairs,mul_assoc,scale]
  refine congrArg _ (sum_congr fun u hu => ?_)
  rw [pairs,pairs,add,scale]
  apply sum_congr
  intro v _
  have hu' : u*2 < 2^g := by
    apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) fit)
    rw [Nat.pow_succ]
    omega
  have hg : 2 ≤ 2^g := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (by omega)
  have f := @split_code g k u v
  unfold step
  simp only [sign_pair _ _ _ 0 0 (by decide) (by decide),sign_pair _ _ _ 0 1 (by decide) (by decide),
    sign_pair _ _ _ 1 0 (by decide) (by decide),sign_pair _ _ _ 1 1 (by decide) (by decide),
    f (i := 0) (j := 0) (by decide) (by decide) hu' hg,
    f (i := 0) (j := 1) (by decide) (by decide) hu' hg,
    f (i := 1) (j := 0) (by decide) (by decide) hu' hg,
    f (i := 1) (j := 1) (by decide) (by decide) hu' hg,
    Nat.xor_assoc,Nat.zero_ne_one,false_and,and_false,and_self,ite_false,ite_true]
  exact four _ _ _ _ _ _

theorem unit (a : K) (g k : Nat) (x : Nat → K) (d : Nat) : part a g k 0 x d = x d := by
  simp [part,code,sum,sign,pow_zero,one_mul,AddCommMonoid.zero_add]

theorem original (a : K) (g : Nat) (x : Nat → K) (d : Nat) :
    part a g 0 g x d = kernel a g x d := by
  simp [part,kernel,code]

#print axioms factor

def gate (a : K) (g k : Nat) : Port.Row K where
  width := 0
  size := 1
  edges := fun _ => [⟨k,0,a,code g k 0 0⟩,⟨k,0,a,code g k 0 1⟩,
    ⟨k,0,a,code g k 1 0⟩,⟨k,0,-a,code g k 1 1⟩]
  positive := by decide
  aligned := by decide

def stages (a : K) (g : Nat) : Nat → Nat → List (Port.Row K)
  | _, 0 => []
  | k, n+1 => gate a g k :: stages a g (k+1) n

theorem mask_limit {g k : Nat} (hk : k < g) (i j : Nat) (hi : i < 2) (hj : j < 2) :
    code g k i j < 2^(2*g) := by
  have lim : 2 ≤ 2^g := Nat.pow_le_pow_right (n := 2) (i := 1) (j := g) (by decide) (by omega)
  have z := Port.below hj (Nat.lt_of_lt_of_le hi lim)
  have t := Nat.mul_lt_mul_of_pos_right z (Nat.pow_pos (by decide : 0 < 2) (n := k))
  apply Nat.lt_of_lt_of_le t
  rw [Nat.mul_comm 2 _,← Nat.pow_succ,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem legal (a : K) {g k : Nat} (hk : k < g) :
    (gate a g k).Valid k (fun _ => 1) g (2^(2*g)) := by
  refine ⟨Or.inl rfl, ?_⟩
  intro i _ e he
  simp only [gate,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl <;>
    exact ⟨Nat.le_refl _,Nat.zero_lt_one,mask_limit hk _ _ (by decide) (by decide)⟩

theorem next (a : K) (g k : Nat) (x : Port.Store K) (h : Nat) :
    (fun d => (gate a g k).eval (arithmetic a) x h d 0) = step a g k (fun d => x k h d 0) := by
  funext d
  simp only [Port.Row.eval,gate,ite_true,Port.sumEdges,arithmetic,add_zero,step,add_assoc]

theorem valid (a : K) (g k n : Nat) (fit : k+n ≤ g) :
    Port.Good g (2^(2*g)) (stages a g k n) k (fun _ => 1) ∧
    Port.finalSize (stages a g k n) k (fun _ => 1) = (fun _ => 1) ∧
    (stages a g k n).length = n := by
  induction n generalizing k with
  | zero => exact ⟨trivial,rfl,rfl⟩
  | succ n ih =>
    have shape : Port.put (fun _ => 1) (k+1) (gate a g k).size = fun _ => 1 := by
      funext i
      simp [Port.put,gate]
    rw [stages,Port.Good,Port.finalSize,shape,List.length_cons]
    obtain ⟨u,v,w⟩ := ih (k+1) (by omega)
    exact ⟨⟨legal _ (by omega),u⟩,v,congrArg Nat.succ w⟩

theorem action (a : K) (g k n : Nat) (fit : k+n ≤ g) (x : Port.Store K) (h d : Nat) :
    Port.run (arithmetic a) (stages a g k n) k x (k+n) h d 0 =
      part a g k n (fun i => x k h i 0) d := by
  induction n generalizing k x with
  | zero => exact (unit a g k (fun i => x k h i 0) d).symm
  | succ n ih =>
    rw [stages,Port.run,show k+(n+1)=k+1+n by omega,ih _ (by omega),factor _ _ _ _ _ _ (by omega)]
    simp only [Port.put,ite_true]
    rw [next]

def plan (a : K) (g : Nat) : Rows.Recipe K := ⟨1,g,stages a g 0 g⟩

theorem correct (a : K) (g : Nat) : Rows.Correct a g (plan a g) := by
  obtain ⟨u,v,w⟩ := valid a g 0 g (by omega)
  refine ⟨Nat.zero_lt_one,Nat.one_dvd _,⟨u,Nat.le_of_eq w.symm,?_⟩,?_⟩
  · change Port.finalSize (stages a g 0 g) 0 (fun _ => 1) g = 1
    rw [v]
  · intro x h d j _ hj
    have z : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst j
    have e := action a g 0 g (by omega) x h d
    rw [Nat.zero_add,original] at e
    exact e

theorem invoice (a : K) (g k n J : Nat) (rate : Nat → Nat) :
    Port.bill (Port.scans J) (stages a g k n) = J*(5*n) ∧
    Port.bill (Port.price J rate) (stages a g k n) = 0 := by
  induction n generalizing k with
  | zero => simp [stages,Port.bill]
  | succ n ih =>
    obtain ⟨u,v⟩ := ih (k+1)
    rw [stages,Port.bill,Port.bill,u,v,Nat.mul_succ,Nat.mul_add,Nat.add_comm (J*(5*n))]
    exact ⟨rfl,rfl⟩

#print axioms correct
#print axioms invoice
end Pair


namespace Pair
open Lean.Grind Lean.Grind.Semiring Lean.Grind.Ring Window
variable {K : Type} [CommRing K]

def shift (m : Nat) (x : Nat → K) (d : Nat) := x (d ^^^ m)

theorem exchange (d i j : Nat) : ((d ^^^ i) ^^^ j) = ((d ^^^ j) ^^^ i) := by
  rw [Nat.xor_assoc,Nat.xor_comm i j,Nat.xor_assoc]

theorem stepShift (a : K) (g k m : Nat) (x : Nat → K) :
    step a g k (shift m x) = shift m (step a g k x) := by
  funext d
  simp only [step,shift,exchange d _ m]

theorem stepAdd (a : K) (g k : Nat) (x y : Nat → K) (d : Nat) :
    step a g k (fun i => x i + y i) d = step a g k x d + step a g k y d := by
  simp only [step,left_distrib]
  grind

theorem stepScale (a : K) (g k : Nat) (c : K) (x : Nat → K) (d : Nat) :
    step a g k (fun i => c*x i) d = c*step a g k x d := by
  simp only [step,left_distrib,← mul_assoc,CommRing.mul_comm a c,CommRing.mul_comm (-a) c]

theorem stepComm (a b : K) (g k h j : Nat) (x : Nat → K) :
    step a g k (step b h j x) = step b h j (step a g k x) := by
  funext d
  change step a g k (fun i => b*shift (code h j 0 0) x i + b*shift (code h j 0 1) x i +
    (b*shift (code h j 1 0) x i + (-b)*shift (code h j 1 1) x i)) d = _
  simp only [stepAdd,stepScale,stepShift]
  rfl

private theorem spread (a x y z w : K) (ha : a+a = 1) :
    a*(a*x+a*y+(a*z+(-a)*w)) + a*(a*y+a*x+(a*w+(-a)*z)) +
    (a*(a*z+a*w+(a*x+(-a)*y)) + (-a)*(a*w+a*z+(a*y+(-a)*x))) = x := by
  have e := congrArg (fun c => c*(c*x)) ha
  simp only [one_mul] at e
  grind

theorem stepTwice (a : K) (ha : a+a = 1) (g k : Nat) (hg : 0 < g) (x : Nat → K) :
    step a g k (step a g k x) = x := by
  have zero : code g k 0 0 = 0 := by simp [code]
  have both : code g k 1 1 = (code g k 0 1 ^^^ code g k 1 0) := by
    simp only [code,Nat.zero_mul,Nat.add_zero,Nat.zero_add,← lifted]
    exact congrArg (· * 2^k) (join 1 (show 1 < 2^g from Nat.one_lt_two_pow (by omega)))
  funext d
  simp only [step,zero,both,Nat.xor_zero,Nat.xor_assoc,Nat.xor_self]
  generalize code g k 0 1 = u
  generalize code g k 1 0 = v
  simp only [← Nat.xor_assoc u u,Nat.xor_self,Nat.zero_xor,Nat.xor_comm v u,
    show (v ^^^ (u ^^^ v)) = u by rw [Nat.xor_comm v _,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]]
  exact spread a _ _ _ _ ha


theorem passStep (a b : K) (g k n h j : Nat) (fit : n ≤ g) (x : Nat → K) :
    part a g k n (step b h j x) = step b h j (part a g k n x) := by
  induction n generalizing k x with
  | zero => simp only [funext (unit a g _ _)]
  | succ n ih =>
    rw [funext (fun d => factor a g k n (step b h j x) d fit),stepComm,ih _ (by omega),
      funext (fun d => factor a g k n x d fit)]

theorem twice (a : K) (ha : a+a = 1) (g k n : Nat) (fit : n ≤ g) (x : Nat → K) :
    part a g k n (part a g k n x) = x := by
  induction n generalizing k x with
  | zero => simp only [funext (unit a g _ _)]
  | succ n ih =>
    have e := fun (y : Nat → K) => funext (fun d => factor a g k n y d fit)
    rw [e,e,← passStep a a _ _ _ g k (by omega),stepTwice _ ha _ _ (by omega),ih _ (by omega)]

theorem restore (a : K) (ha : a+a = 1) (g : Nat) (x : Nat → K) :
    kernel a g (kernel a g x) = x := by
  rw [← funext (original _ _ _),← funext (original _ _ x),twice _ ha _ _ _ (Nat.le_refl _)]

theorem chain (a : K) (g k m n : Nat) (fit : m+n ≤ g) (x : Nat → K) :
    part a g k (m+n) x = part a g (k+m) n (part a g k m x) := by
  induction m generalizing k x with
  | zero => rw [Nat.zero_add,Nat.add_zero,funext (unit a g k x)]
  | succ m ih =>
    rw [Nat.succ_add,Nat.succ_eq_add_one] at *
    rw [funext (fun d => factor a g k (m+n) x d fit),ih _ (by omega),
      funext (fun d => factor a g k m x d (by omega)),show k+1+m = k+(m+1) by omega]

#print axioms restore
#print axioms chain
end Pair

namespace Pair
open Lean.Grind Lean.Grind.Semiring Lean.Grind.Ring Window
variable {K : Type} [CommRing K]

theorem constant (a : K) (ha : a+a=1) (g k n : Nat) (h : n ≤ g) (z : K) :
    part a g k n (fun _ => z) = fun _ => z := by
  induction n generalizing k with
  | zero => exact funext (unit a g k (fun _ => z))
  | succ n ih =>
    have fixed : step a g k (fun _ => z) = fun _ => z := by
      funext d
      simp only [step,← right_distrib,ha,one_mul]
      grind
    rw [funext (fun d => factor a g k n (fun _ => z) d h),fixed,ih _ (by omega)]

theorem mass (a : K) (ha : a+a=1) (n : Nat) :
    a^n * sum (fun u => sum (fun v => sign n u v) (2^n)) (2^n) = 1 := by
  have h := congrFun (constant a ha n 0 n (Nat.le_refl n) 1) 0
  simpa only [part,mul_one] using h

#print axioms mass
end Pair

namespace EntryClock
open Lean.Grind Pair

structure Phases (K : Type) [CommRing K] where
  T : Nat → (Nat → K) → Nat → K
  sq : ∀ i x, T i (T i x) = x
  pass : ∀ i j x, T i (T j x) = T j (T i x)
  mix : ∀ i x y (c : K), T i (fun d => x d + c*y d) =
    fun d => T i x d + c*T i y d

namespace Phases
variable {K : Type} [CommRing K]

def paired (a : K) (half : a+a=1) (g r : Nat) (fit : r ≤ g) (base : Nat → Nat) :
    Phases K where
  T i := part a g (base i) r
  sq _ := twice a half _ _ _ fit
  pass i j x := by
    suffices ∀ n k, n ≤ g → ∀ z, part a g (base i) r (part a g k n z) =
        part a g k n (part a g (base i) r z) from this r _ fit x
    intro n
    induction n with
    | zero => intro k _ z; simp only [funext (unit a g k _)]
    | succ n ih =>
      intro k h z
      rw [funext (fun d => factor a g k n z d h),ih _ (by omega),
        passStep _ _ _ _ _ _ _ fit,funext (fun d => factor a g k n (part a g (base i) r z) d h)]
  mix i x y c := by
    generalize base i = k
    induction r generalizing k x y with
    | zero => simp only [funext (unit a g k _)]
    | succ n ih =>
      have f (z : Nat → K) := funext (fun d => factor a g k n z d fit)
      simp only [f,funext (stepAdd a g k x (fun d => c*y d)),funext (stepScale a g k c y)]
      exact ih (by omega) _ _ _

variable (p : Phases K)
def code : Nat → List Bool → (Nat → K) → Nat → K
  | _,[],x => x
  | i,b::bs,x => code (i+1) bs (if b then p.T i x else x)

def run : List Nat → (Nat → K) → Nat → K
  | [],x => x
  | i::is,x => run is (p.T i x)

theorem through (i j : Nat) (bs : List Bool) (x : Nat → K) :
    p.T j (p.code i bs x) = p.code i bs (p.T j x) := by
  induction bs generalizing i x with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [code, Bool.false_eq_true, ite_false, ite_true, ih]
    rw [p.pass j i]

theorem diff (i : Nat) (u v : List Bool) (e : u.length = v.length) (x : Nat → K) :
    p.code i v (p.code i u x) = p.run (changesAt i u v) x := by
  induction u generalizing i v x with
  | nil => cases v <;> simp_all [changesAt,code,run]
  | cons b u ih =>
    cases v with
    | nil => simp at e
    | cons c v =>
      simp only [List.length_cons,Nat.succ.injEq] at e
      cases b <;> cases c <;> simp [changesAt,code,run,p.through,p.sq,ih _ _ e]

theorem cancel (i : Nat) (u : List Bool) (x : Nat → K) :
    p.code i u (p.code i u x) = x := by
  have h : changesAt i u u = [] := by
    induction u generalizing i with
    | nil => rfl
    | cons b u ih => simp [changesAt,ih]
  rw [p.diff _ _ _ rfl,h]; rfl

#print axioms paired
#print axioms diff
end Phases
end EntryClock
namespace EntryClock.Phases
open Lean.Grind Lean.Grind.Semiring Merge Patch.Clock PhaseClock
variable {K : Type} [CommRing K] (p : Phases K)

theorem combo (i : Nat) (bs : List Bool) (x y : Nat → K) (c : K) :
    p.code i bs (fun d => x d + c*y d) =
      fun d => p.code i bs x d + c*p.code i bs y d := by
  induction bs generalizing i x y with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [code,p.mix,ih]

theorem zero (i : Nat) (bs : List Bool) :
    p.code i bs (fun _ => 0) = fun _ => 0 := by
  have h := p.combo i bs (fun _ => 0) (fun _ => 0) 1
  simp only [one_mul,add_zero] at h
  funext d
  have e := congrFun h d
  grind

variable {t s k : Nat} (r : Forest K t s k) (i : Nat)

def flip (x : r.X → Nat → K) (y : r.X) :=
  p.code (i*2^(s-k)) (r.bits y) (x y)

def lifted (a : Graph.Op K r.X) (x : r.X → Nat → K) :=
  p.flip r i fun y d => a.app (fun z => p.flip r i x z d) y

theorem twiceFlip (x : r.X → Nat → K) : p.flip r i (p.flip r i x) = x :=
  funext fun _ => p.cancel _ _ _

theorem product (a b : Graph.Op K r.X) (x : r.X → Nat → K) :
    p.lifted r i (a*b) x = p.lifted r i a (p.lifted r i b x) := by
  unfold lifted
  rw [p.twiceFlip]
  rfl

def scan (x : r.X → Nat → K) (y : r.X) : Nat → Nat → K
  | 0 => fun _ => 0
  | n+1 => fun d =>
    let z := r.pack.get n
    scan x y n d + r.pack.entry r.a n y *
      p.run ((r.trace i z y).filterMap id) (x z) d

theorem row (x : r.X → Nat → K) (y : r.X) :
    p.scan r i x y (2^r.pack.bits) = p.lifted r i r.a x y := by
  have h (n : Nat) : p.scan r i x y n =
      p.code (i*2^(s-k)) (r.bits y)
        (fun d => r.pack.row r.a (fun z => p.flip r i x z d) y n) := by
    induction n with
    | zero => exact (p.zero _ _).symm
    | succ n ih =>
      simp only [scan,Pack.row,ih,flip,p.combo,r.issued,
        p.diff _ _ _ (show (r.bits (r.pack.get n)).length = (r.bits y).length by rw [r.width,r.width])]
  rw [h]
  simp only [Pack.eval _ _ r.valid.2.1]
  rfl

#print axioms product
#print axioms row
end EntryClock.Phases

namespace EntryClock
open PhaseClock Lean.Grind Lean.Grind.Semiring
variable {K I : Type} [CommRing K]

def halves (a : K) (ha : a+a=1) : Halving K where
  assoc := by intros;grind
  comm := by intros;grind
  rightZero := add_zero
  rightNeg := by intros;grind
  negAdd := by intros;grind
  negNeg := by intros;grind
  negZero := by grind
  half x := a*x
  doubleHalf x := by rw [← right_distrib,ha,one_mul]
  halfDouble x := by rw [left_distrib,← right_distrib,ha,one_mul]

def bank {W : Type} [Zero W] [Add W] [Neg W] (L : Halving W) : Halving (I → W) where
  toLaws := bankLaws L.toLaws
  half x i := L.half (x i)
  doubleHalf _ := funext fun _ => L.doubleHalf _
  halfDouble _ := funext fun _ => L.halfDouble _

abbrev Data (I K : Type) := I → Nat → K

namespace Phases
variable (p : Phases K)

theorem add (j : Nat) (x y : Nat → K) : p.T j (x+y) = p.T j x + p.T j y := by
  have e := p.mix j x y 1
  simp only [one_mul] at e
  exact e

def act (j : Nat) (x : Data I K) : Data I K := fun i => p.T j (x i)

def Stable := ∀ j m x, p.T j (Pair.shift m x) = Pair.shift m (p.T j x)

theorem stable (a : K) (ha : a+a=1) (g r : Nat) (fit : r ≤ g) (base : Nat → Nat) :
    (paired a ha g r fit base).Stable := by
  intro j m x
  change Pair.part a g (base j) r (Pair.shift m x) = Pair.shift m (Pair.part a g (base j) r x)
  generalize base j = k
  induction r generalizing k x with
  | zero => simp only [funext (Pair.unit a g k _)]
  | succ n ih =>
    have f (z : Nat → K) := funext (fun d => Pair.factor a g k n z d fit)
    rw [f,Pair.stepShift,ih (by omega),f]


end Phases

structure Defect (I K : Type) [CommRing K] where
  apply : Nat → Nat → Data I K → Data I K
  add : ∀ j t, Additive (apply j t)
  pass : ∀ (p : Phases K), p.Stable → ∀ j t x,
    p.act j (apply j t x) = apply j t (p.act j x)

namespace Phases
variable (p : Phases K)
def request (h : p.Stable) (R : Defect I K) (j : Nat) :
    Leaf (Data I K) where
  T := p.act j
  R := R.apply j
  linear x y := funext fun i => p.add j (x i) (y i)
  additive := R.add j
  invol x := funext fun i => p.sq j (x i)
  commute := R.pass p h j

#print axioms stable
#print axioms request
end Phases
end EntryClock
namespace EntryClock.Phases
open PhaseClock Lean.Grind Patch.Clock
variable {I K : Type} [CommRing K] (p : Phases K) (h : p.Stable)
  (R : Defect I K)

theorem actual (ts : Ticks) (x : Data I K) (i : I) :
    Plan.Op.run (emit (p.request h R) ts) x i = p.run (ts.filterMap id) (x i) := by
  induction ts generalizing x with
  | nil => rfl
  | cons b ts ih =>
    cases b with
    | none => exact ih x
    | some j => exact ih (p.act j x)

theorem terminal {m : Nat} (r : Forest K (2^m) (8*m+8) 8) (l : 10 ≤ m)
    (i j : Nat) (y : r.X) (nz : r.pack.entry r.a j y ≠ 0)
    (g : Data I K → Data I K) (hg : Additive g) (x : Data I K)
    (q : Plan) (L : Halving (Data I K)) (fits : r.w y - r.w (r.pack.get j) ≤ q.D) :
    let z := r.pack.get j
    let w := openAt g hg (56*m-9) (emit (p.request h R) (r.trace i z y))
    execute (w.map (q.stage L)) 0 (256*q.D) (q.seed x) =
      q.seed (fun b => p.flip r i (fun _ => p.flip r i (fun _ => g x b) z) y) := by
  intro z w
  have a := (r.selected l i j y nz (p.request h R) g hg (fun _ => [])).2.1
  rw [full q L w x a fits]
  unfold w
  rw [opened]
  apply congrArg (q.seed)
  funext b
  rw [actual,r.issued]
  exact (p.diff _ _ _ (show (r.bits z).length = (r.bits y).length by rw [r.width,r.width]) _).symm

#print axioms terminal
end EntryClock.Phases
namespace EntryClock.Phases
open PhaseClock Lean.Grind Lean.Grind.Semiring
variable {I K : Type} [CommRing K] (p : Phases K) (h : p.Stable)
  (R : Defect I K)
  {m : Nat} (r : Forest K (2^m) (8*m+8) 8) (i : Nat)
  (q : Plan) (L : Halving (Data I K))

def restrict (y : r.X) (x : r.X → Data I K) (u : I) (z : r.X) :=
  if r.w y - r.w z ≤ q.D then x z u else fun _ => 0

def weighted (y : r.X) (x : r.X → Data I K) (u : I) (d : Nat) : Nat → K
  | 0 => 0
  | n+1 =>
    let z := r.pack.get n
    let ts := emit (p.request h R) (r.trace i z y)
    let gs := openAt id (fun _ _ => rfl) (56*m-9) ts
    let out := execute (gs.map (q.stage L)) 0 (256*q.D) (q.seed (x z))
    weighted y x u d n + r.pack.entry r.a n y *
      (if r.w y - r.w z ≤ q.D then out q.start u d else 0)

theorem completeRow (l : 10 ≤ m) (y : r.X) (x : r.X → Data I K) (u : I) (d : Nat) :
    p.weighted h R r i q L y x u d (2^r.pack.bits) =
      p.lifted r i r.a (restrict r q y x u) y d := by
  rw [← p.row]
  generalize 2^r.pack.bits = n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [weighted,scan,ih]
    by_cases nz : r.pack.entry r.a n y = 0
    · simp only [nz,zero_mul]
    rw [r.issued,← p.diff _ _ _ (show (r.bits (r.pack.get n)).length = (r.bits y).length by rw [r.width,r.width])]
    by_cases fit : r.w y - r.w (r.pack.get n) ≤ q.D
    · have e := p.terminal h R r l i n y nz id (fun _ _ => rfl) (x (r.pack.get n)) q L fit
      simp only [fit,↓reduceIte,e,Plan.seedAt,flip,id_eq]
      simp [restrict,fit]
    · have z : restrict r q y x u (r.pack.get n) = fun _ => 0 := by simp [restrict,fit]
      simp only [fit,↓reduceIte,z,p.zero]

#print axioms completeRow
end EntryClock.Phases

namespace EntryClock
open PhaseClock PhaseClock.Plan Lean.Grind

structure Word (W : Type) [Zero W] [Add W] [Neg W] where
  degree : Nat
  ops : List (Op W)
  effect : W → W
  bound : Charged ops degree
  correct : ∀ x, Op.run ops x = effect x

namespace Word
variable {W : Type} [Zero W] [Add W] [Neg W]
def unit : Word W := ⟨0,[],id,Nat.le_refl _,fun _ => rfl⟩

theorem concat (a b : List (Op W)) (x : W) :
    Op.run (a++b) x = Op.run b (Op.run a x) := by
  induction a generalizing x with
  | nil => rfl
  | cons a _ ih => exact ih (a.action x)

def thenDo (a b : Word W) : Word W where
  degree := a.degree + b.degree
  ops := a.ops ++ b.ops
  effect x := b.effect (a.effect x)
  bound := a.bound.append b.bound
  correct x := by rw [concat,a.correct,b.correct]

def sequence : List (Word W) → Word W
  | [] => unit
  | w::ws => w.thenDo (sequence ws)

def openUpper (p b : Nat) (l : 10 ≤ p) (h : b < 2^(8*p+8))
    (g : W → W) (hg : Additive g) : Word W where
  degree := 2^(16*p)
  ops := openAt g hg (2*b) []
  effect := g
  bound := upper p b l h g hg
  correct x := opened g hg _ [] x

variable {I K : Type} [CommRing K] {m : Nat}

def openGuard (p : Phases K) (h : p.Stable) (R : Defect I K)
    (r : Forest K (2^m) (8*m+8) 8) (l : 10 ≤ m)
    (i j : Nat) (y : r.X) (nz : r.pack.entry r.a j y ≠ 0)
    (g : Data I K → Data I K) (hg : Additive g) : Word (Data I K) where
  degree := r.w y - r.w (r.pack.get j)
  ops := openAt g hg (56*m-9) (emit (p.request h R) (r.trace i (r.pack.get j) y))
  effect x b := p.code (i*2^(8*m+8-8)) (r.bits y)
    (p.code (i*2^(8*m+8-8)) (r.bits (r.pack.get j)) (g x b))
  bound := (r.selected l i j y nz (p.request h R) g hg (fun _ => [])).2.1
  correct x := by
    rw [opened]
    funext b
    rw [p.actual,r.issued]
    exact (p.diff _ _ _ (show (r.bits (r.pack.get j)).length = (r.bits y).length
      by rw [r.width,r.width]) _).symm

theorem shared (q : Plan) (L : Halving W) (ws : List (Word W)) (x : W)
    (fit : (sequence ws).degree ≤ q.D) :
    execute ((sequence ws).ops.map (q.stage L)) 0 (256*q.D) (q.seed x) =
      q.seed ((sequence ws).effect x) := by
  rw [full q L _ x (sequence ws).bound fit,(sequence ws).correct]

#print axioms openGuard
#print axioms shared
end Word
end EntryClock

namespace PhaseClock
variable {A : Type} [Zero A] [Add A] [Neg A] {C : Nat → A → Prop} {q : Nat}


structure Cursor (A : Type) [Zero A] [Add A] [Neg A] (C : Nat → A → Prop) (q : Nat) where
  rest : List (Stage A C q)
  balance : Int := 0
  last : Int := 0

namespace Cursor
def start (w : List (Stage A C q)) : Cursor A C q := ⟨w,0,0⟩

def value (t n : Nat) (s : Cursor A C q) (x : A) : A :=
  match s.rest with
  | [] => x
  | .unitTick _ _ _ :: _ => execute s.rest t n x
  | .request r :: w => run r.vote (execute w) n t s.balance s.last x

theorem initial (t n : Nat) (w : List (Stage A C q)) (x : A) :
    value t n (start w) x = execute w t n x := by
  cases w with
  | nil => rfl
  | cons a w => cases a <;> rfl

def sum {X : Type} (f : X → A) : List X → A
  | [] => 0
  | a::as => f a + sum f as

#print axioms initial
end Cursor
end PhaseClock

namespace EntryClock
open Graph.Paths Lean.Grind PhaseClock
variable {A V X Y W : Type} [Ring A] [DecidableEq V] [Zero W] [Add W] [Neg W]

theorem distribute (L : Laws W) (g : X → List Y) (f : Y → W) (xs : List X) :
    Cursor.sum f (xs.flatMap g) = Cursor.sum (fun x => Cursor.sum f (g x)) xs := by
  have cat (l r : List Y) : Cursor.sum f (l++r) = Cursor.sum f l + Cursor.sum f r := by
    induction l with
    | nil => exact (L.leftZero _).symm
    | cons a as ih => rw [List.cons_append,Cursor.sum,Cursor.sum,ih,L.assoc]
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,Cursor.sum,cat,ih]

def atSource (src : X → V) (v : V) (xs : List X) :=
  xs.filter fun x => decide (src x = v)

omit [Ring A] in
theorem fold (L : Laws W) (src : X → V) (mk : Path V A → X → Y) (ps : List (Path V A))
    (xs : List X) (f : Y → W) :
    Cursor.sum f (joins src mk ps xs) =
      Cursor.sum (fun p => Cursor.sum (fun x => f (mk p x)) (atSource src (tip p) xs)) ps := by
  rw [joins,distribute L]
  apply congrArg (fun g => Cursor.sum g ps)
  funext p
  unfold atSource
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : src x = tip p <;> simp [h,Cursor.sum,ih]

variable {q : Nat}


structure Chart (A V W : Type) [Ring A] [DecidableEq V] [Zero W] [Add W] [Neg W]
    (q : Nat) where
  us : List (V × A)
  es : Nat → List (Edge V A)
  vs : List (V × A)
  read : Nat → V → W → W
  act : A → W → W
  mul : ∀ a b x, act (a*b) x = act a (act b x)
  edges : ∀ t, t < q → ∀ v ∈ layer us es t,
    ∀ x, Cursor.sum (fun e => read (t+1) e.dst (act e.weight x)) (atSource Edge.src v (es t)) =
      read t v x
  exits : ∀ v ∈ layer us es q, ∀ x, Cursor.sum (fun e => act e.2 x) (atSource Prod.fst v vs) =
    read q v x

namespace Chart
variable (d : Chart A V W q) (L : Laws W) (x : W)

def rem (t : Nat) (p : Path V A) :=
  d.read t (tip p) (d.act (value p) x)

theorem seen (t : Nat) (p : Path V A) (h : p ∈ paths d.us d.es t) :
    tip p ∈ layer d.us d.es t :=
  (history _ _ _ 1 (by intros;grind) (by intros;grind) p h).1

omit [Neg W] in
theorem replace {B : Type} (xs : List B) (f g : B → W) (same : ∀ x ∈ xs, f x = g x) :
    Cursor.sum f xs = Cursor.sum g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [Cursor.sum,Cursor.sum,same _ (.head _),ih (fun y h => same y (.tail _ h))]

include L in
theorem conserve (t : Nat) (ht : t ≤ q) :
    Cursor.sum (d.rem x t) (paths d.us d.es t) =
      Cursor.sum (d.rem x 0) (paths d.us d.es 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [paths.eq_2,fold L,← ih (by omega)]
    apply replace
    intro p hp
    simpa only [rem,tip,value,d.mul] using d.edges t ht _ (d.seen t p hp) (d.act (value p) x)

def output (p : Path V A × (V × A)) := d.act (p.2.2 * value p.1) x

include L in
theorem exactSum :
    Cursor.sum (d.output x) (complete d.us d.es q d.vs) =
      Cursor.sum (d.rem x 0) (paths d.us d.es 0) := by
  rw [complete,fold L,← d.conserve L x q (Nat.le_refl _)]
  apply replace
  intro p hp
  simp only [output,d.mul,d.exits _ (d.seen q p hp),rem]

#print axioms exactSum
end Chart
end EntryClock

namespace EntryClock
open PhaseClock Graph.Paths Lean.Grind

variable {V X : Type} [DecidableEq V]
def gather (out : V → List X) : List V → List X
  | [] => []
  | v::vs => (if v ∈ vs then [] else out v) ++ gather out vs

theorem lookup (src : X → V) (out : V → List X) (tag : ∀ v, ∀ x ∈ out v, src x = v)
    (vs : List V) (v : V) :
    atSource src v (gather out vs) = if v ∈ vs then out v else [] := by
  induction vs with
  | nil => simp [gather,atSource]
  | cons a vs ih =>
    have e : atSource src v (out a) = if a=v then out a else [] := by
      unfold atSource
      split
      · next h => exact List.filter_eq_self.mpr fun x hx => by simp [tag a x hx,h]
      · next h => exact List.filter_eq_nil_iff.mpr fun x hx => by simp [tag a x hx,h]
    unfold atSource at *
    rw [gather,List.filter_append,ih]
    by_cases m : a ∈ vs
    · by_cases f : a=v
      · subst a;simp [m]
      · simp [m,Ne.symm f]
    · simp only [m,↓reduceIte,e]
      by_cases f : a=v
      · subst a;simp [m]
      · simp [f,Ne.symm f]

structure Rep (A W : Type) [Ring A] [Add W] [Zero W] where
  act : A → W → W
  make : (f : W → W) → Additive f → A
  recover : ∀ f h, act (make f h) = f
  mul : ∀ a b x, act (a*b) x = act a (act b x)
  one : ∀ x, act 1 x = x
  add : ∀ a b x, act (a+b) x = act a x + act b x
  zero : ∀ x, act 0 x = 0

structure Machine (A V W : Type) [Ring A] [DecidableEq V] [Add W] [Zero W] (q : Nat)
    (r : Rep A W) where
  next : Nat → V → List (V × A)
  stop : V → Bool
  rem : Nat → V → W → W
  step : ∀ t, t < q → ∀ v x,
    Cursor.sum (fun e => rem (t+1) e.1 (r.act e.2 x)) (next t v) = rem t v x
  deadline : ∀ v x, rem q v x = if stop v then x else 0

namespace Machine
variable {A W : Type} [Ring A] [Add W] [Zero W] [Neg W] {q : Nat}
  {r : Rep A W} (m : Machine A V W q r) (z : V)

def out (t : Nat) (v : V) : List (Edge V A) :=
  (m.next t v).map fun e => ⟨v,e.1,e.2⟩

def edges : Nat → List (Edge V A)
  | 0 => m.out 0 z
  | t+1 => gather (m.out (t+1)) ((edges t).map Edge.dst)

def exitAt (v : V) : List (V × A) := if m.stop v then [(v,1)] else []

omit [Neg W] in
theorem generated (t : Nat) (v : V)
    (h : v ∈ layer [(z,1)] (m.edges z) t) :
    atSource Edge.src v (m.edges z t) = m.out t v := by
  have tag (a : V) (x : Edge V A) (hx : x ∈ m.out t a) : x.src = a := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx; rfl
  have l := lookup Edge.src (m.out t) tag (layer [(z,1)] (m.edges z) t) v
  simp only [h,↓reduceIte] at l
  cases t with
  | zero => simpa [layer,gather,edges] using l
  | succ t => exact l

def graph (L : Laws W) : Chart A V W q where
  us := [(z,1)]
  es := m.edges z
  vs := gather m.exitAt (layer [(z,1)] (m.edges z) q)
  read := m.rem
  act := r.act
  mul := r.mul
  edges t ht v hv x := by
    rw [m.generated z t v hv,out,← m.step t ht v x]
    generalize m.next t v = xs
    induction xs <;> simp [Cursor.sum, *]
  exits v hv x := by
    have tag (a : V) (x : V × A) (hx : x ∈ m.exitAt a) : x.1 = a := by
      unfold exitAt at hx;split at hx <;> simp at hx
      subst x;rfl
    rw [lookup _ _ tag,m.deadline]
    simp only [hv,↓reduceIte,exitAt]
    split
    · simp only [Cursor.sum,L.rightZero,r.one]
    · rfl

def traceSum (L : Laws W) :=
  let d := m.graph z L
  total (fun p : Path V A × (V × A) => p.2.2 * value p.1)
    (complete d.us d.es q d.vs)

theorem evaluation (L : Laws W) (x : W) :
    r.act (m.traceSum z L) x = m.rem 0 z x := by
  let d := m.graph z L
  have sum (xs : List (Path V A × (V × A))) :
      r.act (total (fun p => p.2.2 * value p.1) xs) x = Cursor.sum (d.output x) xs := by
    induction xs with
    | nil => exact r.zero x
    | cons a xs ih => rw [total,r.add,ih,Cursor.sum];rfl
  unfold traceSum
  rw [sum,d.exactSum L x]
  change m.rem 0 z (r.act 1 x) + 0 = _
  rw [L.rightZero,r.one]

#print axioms evaluation
end Machine
end EntryClock

namespace EntryClock
open PhaseClock Lean.Grind
abbrev Tape {W : Type} [Add W] [Zero W] [Neg W] (C : Nat → W → Prop) (q : Nat) :=
  List (Stage W C q)

structure Plain (W : Type) [Add W] (C : Nat → W → Prop) where
  f : W → W
  add : Additive f
  keep : ∀ {n x}, C n x → C n (f x)

inductive Node (V W : Type) [Add W] [Zero W] [Neg W] (C : Nat → W → Prop) (q : Nat)
  | choose (done : Bool) (opts : List (Plain W C × V))
  | need (r : Request W C q) (tail : V)

abbrev State (V : Type) := Option V × Int × Int

variable {V W A : Type} [Add W] [Zero W] [Neg W] {C : Nat → W → Prop} {q : Nat}

def unfoldNode (F : V → List (Tape C q)) : Node V W C q → List (Tape C q)
  | .choose b es => (if b then [[]] else []) ++ es.flatMap fun e =>
      (F e.2).map fun w => .unitTick e.1.f e.1.add e.1.keep :: w
  | .need r v => (F v).map fun w => .request r :: w

structure Menu (V W : Type) [Add W] [Zero W] [Neg W] (C : Nat → W → Prop) (q : Nat) where
  node : V → Node V W C q
  future : V → List (Tape C q)
  law : ∀ v, future v = unfoldNode future (node v)

namespace Menu
variable (m : Menu V W C q)
def score (t n : Nat) (b l : Int) (x : W) (ws : List (Tape C q)) :=
  Cursor.sum (fun w => Cursor.value t n ⟨w,b,l⟩ x) ws

def rem (t : Nat) (s : State V) (x : W) : W :=
  match s.1 with
  | none => x
  | some v => score t (q-t) s.2.1 s.2.2 x (m.future v)

def accepts : Node V W C q → Bool
  | .choose b _ => b
  | .need .. => false

def stop (s : State V) : Bool :=
  match s.1 with
  | none => true
  | some v => accepts (m.node v)

theorem deadline (L : Laws W) (s : State V) (x : W) :
    m.rem q s x = if m.stop s then x else 0 := by
  obtain ⟨_|v,b,l⟩ := s
  · rfl
  simp only [rem,stop,m.law v,Nat.sub_self]
  suffices ∀ e : Node V W C q, score q 0 b l x (unfoldNode m.future e) = (if accepts e then x else 0) from this _
  intro e
  cases e with
  | need r v =>
    simp only [unfoldNode,score,accepts,Bool.false_eq_true,ite_false]
    generalize m.future v = xs
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [List.map_cons,Cursor.sum,ih];exact L.leftZero 0
  | choose done es =>
    have h : score q 0 b l x (unfoldNode m.future (.choose false es)) = 0 := by
      simp only [unfoldNode,Bool.false_eq_true,ite_false,List.nil_append,score]
      rw [distribute L]
      induction es with
      | nil => rfl
      | cons e es ih =>
        rw [Cursor.sum,ih,L.rightZero]
        generalize m.future e.2 = xs
        induction xs with
        | nil => rfl
        | cons a xs j => rw [List.map_cons,Cursor.sum,j];exact L.leftZero 0
    cases done
    · exact h
    · exact (congrArg (x + ·) h).trans (L.rightZero x)

variable [Ring A] (L : Laws W) (r : Rep A W)

def moves (t : Nat) (h : t < q) (l : Int) : Node V W C q → List (State V × A)
  | .choose done es =>
    (if done then [((none,0,0),1)] else []) ++
      es.map fun e => ((some e.2,0,0),r.make e.1.f e.1.add)
  | .need a v =>
    [((some v,0,0),r.make (finish a.vote t 0 l) (finishAdd L t 0 l (a.addV t h)))]

def next (t : Nat) (s : State V) : List (State V × A) :=
  if h : t < q then
    match s.1 with
    | none => [((none,0,0),1)]
    | some v =>
      let tail := moves L r t h s.2.2 (m.node v)
      match m.node v with
      | .choose .. => tail
      | .need a _ =>
        [((some v,s.2.1+1,1),r.make (a.vote t true) (a.addV t h true)),
         ((some v,s.2.1-1,-1),r.make (a.vote t false) (a.addV t h false))] ++
          if s.2.1 = 0 then tail else []
  else []

#print axioms deadline
end Menu
end EntryClock
namespace EntryClock.Menu
open PhaseClock Lean.Grind
variable {V W A : Type} [Add W] [Zero W] [Neg W] {C : Nat → W → Prop} {q : Nat}
  (m : Menu V W C q) (L : Laws W)

omit [Zero W] [Add W] [Neg W] in
theorem mapSum {B D W : Type} [Add W] [Zero W] (g : B → D) (f : D → W) (ys : List B) :
    Cursor.sum f (ys.map g) = Cursor.sum (fun y => f (g y)) ys := by
  induction ys <;> simp [Cursor.sum, *]

include L in
theorem addSum {B : Type} (xs : List B) (f g : B → W) :
    Cursor.sum (fun i => f i + g i) xs = Cursor.sum f xs + Cursor.sum g xs := by
  induction xs with
  | nil => exact (L.rightZero _).symm
  | cons a xs ih => simp only [Cursor.sum,ih];exact L.exchange _ _ _ _

include L in
theorem ballot (t n : Nat) (h : t+n+1 ≤ q) (a : Request W C q) (b l : Int)
    (x : W) (xs : List (Tape C q)) :
    let ys := xs.map (fun w => Stage.request a :: w)
    score t (n+1) b l x ys =
      (score (t+1) n (b+1) 1 (a.vote t true x) ys +
       score (t+1) n (b-1) (-1) (a.vote t false x) ys) +
      (if b = 0 then score (t+1) n 0 0 (finish a.vote t 0 l x) xs else 0) := by
  intro ys
  simp only [ys,score,mapSum]
  have first (w : Tape C q) : Cursor.value t (n+1) ⟨.request a::w,b,l⟩ x =
      (Cursor.value (t+1) n ⟨.request a::w,b+1,1⟩ (a.vote t true x) +
       Cursor.value (t+1) n ⟨.request a::w,b-1,-1⟩ (a.vote t false x)) +
       execute w (t+1) n (finish a.vote t b l x) := by simp only [Cursor.value,run]
  simp only [first]
  rw [addSum L,addSum L]
  by_cases z : b = 0
  · subst b
    simp only [ite_true]
    have e (w : Tape C q) (v : W) :
        Cursor.value (t+1) n ⟨w,0,0⟩ v = execute w (t+1) n v := Cursor.initial _ _ _ _
    simp only [e]
  · simp only [z,ite_false]
    have e (w : Tape C q) : execute w (t+1) n (finish a.vote t b l x) = 0 := by
      rw [finish];simp only [z,ite_false];exact mapZero L (executeAdd L w _ _ (by omega))
    simp only [e]
    have z0 : Cursor.sum (fun _ => (0 : W)) xs = 0 := by
      induction xs <;> simp [Cursor.sum,L.leftZero, *]
    rw [z0]

#print axioms ballot
end EntryClock.Menu
namespace EntryClock.Menu
open PhaseClock Lean.Grind
variable {V W A : Type} [Add W] [Zero W] [Neg W] {C : Nat → W → Prop} {q : Nat}
  (m : Menu V W C q) (L : Laws W) [Ring A] (r : Rep A W)

theorem choices (t : Nat) (ht : t < q) (b l : Int) (x : W) (done : Bool)
    (es : List (Plain W C × V)) :
    Cursor.sum (fun e => m.rem (t+1) e.1 (r.act e.2 x))
      (moves L r t ht l (.choose done es)) =
    score t (q-t) b l x (unfoldNode m.future (.choose done es)) := by
  have h : Cursor.sum (fun e => m.rem (t+1) e.1 (r.act e.2 x))
      (es.map fun e => ((some e.2,0,0),r.make e.1.f e.1.add)) =
      score t (q-t) b l x (unfoldNode m.future (.choose false es)) := by
    simp only [score,unfoldNode,Bool.false_eq_true,ite_false,List.nil_append]
    rw [distribute L,mapSum]
    apply Chart.replace
    intro e _
    simp only [r.recover,rem,score,mapSum]
    apply Chart.replace
    intro w _
    rw [show q-t=q-(t+1)+1 by omega]
    exact Cursor.initial _ _ _ _
  cases done
  · exact h
  · change r.act 1 x + _ = x + _
    rw [r.one];exact congrArg (x + ·) h

theorem step (t : Nat) (ht : t < q) (s : State V) (x : W) :
    Cursor.sum (fun e => m.rem (t+1) e.1 (r.act e.2 x)) (m.next L r t s) =
      m.rem t s x := by
  obtain ⟨_|v,b,l⟩ := s
  · simp [next,ht,Cursor.sum,rem,r.one,L.rightZero]
  simp only [next,ht,↓reduceDIte]
  cases hv : m.node v with
  | choose d es =>
    rw [m.choices L r t ht b l x d es]
    change _ = score _ _ _ _ _ (m.future v)
    rw [m.law v,hv]
  | need a u =>
    have law := m.law v
    rw [hv] at law
    have h := ballot L t (q-(t+1)) (by omega) a b l x (m.future u)
    rw [show q-(t+1)+1=q-t by omega] at h
    by_cases c : b=0
    · simp only [moves,c,ite_true,List.cons_append,List.nil_append,Cursor.sum,r.recover,
        L.rightZero,rem,law,unfoldNode]
      subst b
      rw [h,L.assoc];erw [r.recover];rfl
    · simp only [moves,c,ite_false,List.append_nil,Cursor.sum,r.recover,L.rightZero,
        rem,law,unfoldNode]
      rw [h];simp only [c,ite_false,L.rightZero]

def machine [DecidableEq V] : Machine A (State V) W q r where
  next := m.next L r
  stop := m.stop
  rem := m.rem
  step := m.step L r
  deadline := m.deadline L

#print axioms machine
end EntryClock.Menu

namespace EntryClock
open PhaseClock PhaseClock.Plan


structure Action (W : Type) [Add W] [Zero W] [Neg W] where
  word : Word W
  first : W → W
  add : Additive first
  body : List (Op W)
  starts : word.ops = .ordinary first add :: body

structure Program (V I W : Type) [Add W] [Zero W] [Neg W] where
  rank : V → Nat
  done : V → Bool
  opts : V → List (I × V)
  entry : I → Action W
  pays : ∀ v, ∀ e ∈ opts v, (entry e.1).word.degree + rank e.2 ≤ rank v

namespace Program
variable {V I W : Type} [Add W] [Zero W] [Neg W] (P : Program V I W)

theorem decreases (v : V) (e : I × V) (m : e ∈ P.opts v) : P.rank e.2 < P.rank v := by
  have h := P.pays v e m
  have d := (P.entry e.1).word.bound
  unfold Charged at d
  rw [(P.entry e.1).starts,List.length_cons] at d
  omega

def words (v : V) : List (List (Word W)) :=
  (if P.done v then [[]] else []) ++
  (P.opts v).attach.flatMap fun e =>
    (words e.val.2).map ((P.entry e.val.1).word :: ·)
termination_by P.rank v
decreasing_by exact P.decreases v e.val e.property

theorem words_eq (v : V) : P.words v =
    (if P.done v then [[]] else []) ++ (P.opts v).flatMap fun e =>
      (P.words e.2).map ((P.entry e.1).word :: ·) := by
  rw [words,List.flatMap_def,List.flatMap_def]
  exact congrArg (fun ls => _ ++ List.flatten ls) (List.attach_map_val (l:= P.opts v)
    (f:=fun e => (P.words e.2).map ((P.entry e.1).word :: ·)))

theorem fits (v : V) (ws : List (Word W)) (m : ws ∈ P.words v) :
    (Word.sequence ws).degree ≤ P.rank v := by
  rw [P.words_eq,List.mem_append] at m
  rcases m with h|h
  · cases e : P.done v <;> simp [e] at h
    subst ws;exact Nat.zero_le _
  · obtain ⟨e,mem,h⟩ := List.mem_flatMap.mp h
    obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp h
    exact Nat.le_trans (Nat.add_le_add_left (fits e.2 xs hx) _) (P.pays v e mem)
termination_by P.rank v
decreasing_by exact P.decreases v e mem

abbrev PC (V I : Type) := V × Option (I × Nat)

variable (q : Plan) (L : Halving W)
abbrev Body (V I W : Type) [Add W] [Zero W] [Neg W] (q : Plan) :=
  Node (PC V I) (q.Count → W) (supported q.shift) (256*q.D)

def plain (f : W → W) (a : Additive f) : Plain (q.Count → W) (supported q.shift) :=
  ⟨fun x i => f (x i),fun x y => funext fun i => a (x i) (y i),by
    intro n x h i hi; change f (x i) = 0;rw [h i hi,mapZero L.toLaws a]⟩

def choose (v : V) : Body V I W q :=
  .choose (P.done v) ((P.opts v).map fun e =>
    (plain q L (P.entry e.1).first (P.entry e.1).add,(e.2,some (e.1,0))))

def pending : Option (I × Nat) → List (Op W)
  | none => []
  | some (i,k) => (P.entry i).body.drop k

def node : PC V I → Body V I W q
  | (v,none) => P.choose q L v
  | (v,some (i,k)) =>
    let z : PC V I := (v,some (i,k+1))
    match (P.entry i).body.drop k with
    | [] => P.choose q L v
    | .ordinary f a :: _ => .choose false [(plain q L f a,z)]
    | .need r :: _ => .need (r.request L q.shift (256*q.D)) z

def alternatives (s : PC V I) :=
  (P.words s.1).map fun ws =>
    (P.pending s.2 ++ (Word.sequence ws).ops).map (q.stage L)

theorem choose_eq (v : V) : P.alternatives q L (v,none) =
    unfoldNode (P.alternatives q L) (P.choose q L v) := by
  simp only [alternatives,choose,unfoldNode,pending,List.nil_append]
  rw [P.words_eq,List.map_append,List.map_flatMap,List.flatMap_map]
  congr 1
  · cases P.done v <;> rfl
  · apply congrArg (fun f => List.flatMap f (P.opts v))
    funext e
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro ws _
    simp only [Function.comp_apply,Word.sequence,Word.thenDo,(P.entry e.1).starts,
      List.drop_zero,List.cons_append,List.map_cons]
    rfl

theorem law (s : PC V I) :
    P.alternatives q L s = unfoldNode (P.alternatives q L) (P.node q L s) := by
  obtain ⟨v,_|⟨i,k⟩⟩ := s
  · exact P.choose_eq q L v
  simp only [node,alternatives,pending]
  cases e : (P.entry i).body.drop k with
  | nil => exact P.choose_eq q L v
  | cons a xs =>
    have e' : (P.entry i).body.drop (k+1) = xs := by rw [← List.drop_drop,e]; rfl
    cases a <;> simp only [unfoldNode,alternatives,pending,e',Bool.false_eq_true,ite_false,
      List.nil_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_map,
      Function.comp_def,List.cons_append,List.map_cons] <;> rfl

def compile : Menu (PC V I) (q.Count → W) (supported q.shift) (256*q.D) :=
  ⟨P.node q L,P.alternatives q L,P.law q L⟩

theorem root (v : V) : (P.compile q L).future (v,none) =
    (P.words v).map fun ws => (Word.sequence ws).ops.map (q.stage L) := rfl

def budget (act : I → Action W) (choices : V → List (I × V)) (D : Nat)
    (cut : Nat → Bool) : Program (V × Nat) I W where
  rank := Prod.snd
  done v := cut (D-v.2)
  opts v := (choices v.1).flatMap fun e =>
    let d := (act e.1).word.degree
    if d ≤ v.2 then [(e.1,(e.2,v.2-d))] else []
  entry := act
  pays v e h := by
    obtain ⟨t,_,h⟩ := List.mem_flatMap.mp h
    by_cases a : (act t.1).word.degree ≤ v.2
    · simp [a] at h;subst e;simp [Nat.add_sub_of_le a]
    · simp [a] at h
end Program

namespace Action
open Lean.Grind
variable {W : Type} [Add W] [Zero W] [Neg W]

def upper (p b : Nat) (l : 10 ≤ p) (h : b < 2^(8*p+8))
    (g : W → W) (hg : Additive g) : Action W :=
  ⟨Word.openUpper p b l h g hg,g,hg,List.replicate (2*b) idle ++ [],rfl⟩

variable {I K : Type} [CommRing K] {m : Nat}

def guard (p : Phases K) (h : p.Stable) (R : Defect I K)
    (r : Forest K (2^m) (8*m+8) 8) (l : 10 ≤ m)
    (i j : Nat) (y : r.X) (nz : r.pack.entry r.a j y ≠ 0)
    (g : Data I K → Data I K) (hg : Additive g) : Action (Data I K) :=
  ⟨Word.openGuard p h R r l i j y nz g hg,g,hg,
    List.replicate (56*m-9) idle ++ emit (p.request h R) (r.trace i (r.pack.get j) y),rfl⟩
end Action
structure Home (I W : Type) [Add W] [Zero W] [Neg W] where
  entry : I → Action W
  uppers : Nat
  guards : Nat
  opening : Nat → I
  endpoints : Nat → Nat → List I

namespace Home
variable {I W : Type} [Add W] [Zero W] [Neg W] (H : Home I W)

abbrev Position := Nat × Nat

def choices (s : Position) : List (I × Position) :=
  ((List.range' s.1 (H.uppers-s.1)).map fun u => (H.opening u,(u+1,0))) ++
  match s.1 with
  | 0 => []
  | u+1 => (List.range' s.2 (H.guards-s.2)).flatMap fun g =>
    (H.endpoints u g).map fun i => (i,(u+1,g+1))

def program := Program.budget H.entry H.choices

end Home
#print axioms Program.compile
#print axioms Program.fits
#print axioms Home.program
#print axioms Action.guard
end EntryClock

namespace EntryClock
open Lean.Grind PhaseClock
variable {K I J : Type} [CommRing K]

def tapeRep : Rep (Graph.Op K (J × I × Nat)) (J → Data I K) where
  act a x j i d := a.app (fun v => x v.1 v.2.1 v.2.2) (j,i,d)
  make f h := {
    app x v := f (fun j i d => x (j,i,d)) v.1 v.2.1 v.2.2
    linear x y v := congrFun (congrFun (congrFun
      (h (fun j i d => x (j,i,d)) (fun j i d => y (j,i,d))) v.1) v.2.1) v.2.2 }
  recover _ _ := rfl
  mul _ _ _ := rfl
  one x := by funext j i d;exact Graph.Op.one_apply _ _
  add _ _ _ := rfl
  zero x := by funext j i d;exact Graph.Op.zero_apply _ _

variable {V W A : Type} [DecidableEq V] [Add W] [Zero W] [Neg W] [Ring A]
variable (q : Plan) (L : Halving W)
  (m : Menu V (q.Count → W) (supported q.shift) (256*q.D))
  (z : V) (r : Rep A (q.Count → W))

def operator :=
  let laws := bankLaws L.toLaws (I := q.Count)
  (m.machine laws r).traceSum (some z,0,0) laws

theorem runPaths (ws : List (List (Word W)))
    (words : m.future z = ws.map (fun u => (Word.sequence u).ops.map (q.stage L)))
    (fit : ∀ u ∈ ws, (Word.sequence u).degree ≤ q.D) (x : W) :
    r.act (operator q L m z r) (q.seed x) =
      Cursor.sum (fun u => q.seed ((Word.sequence u).effect x)) ws := by
  unfold operator
  rw [Machine.evaluation]
  change Menu.score 0 _ 0 0 _ (m.future z) = _
  rw [words,Menu.score,Menu.mapSum]
  apply Chart.replace
  intro u hu
  exact (Cursor.initial _ _ _ _).trans (Word.shared q L u x (fit u hu))

theorem readPaths (ws : List (List (Word W)))
    (words : m.future z = ws.map (fun u => (Word.sequence u).ops.map (q.stage L)))
    (fit : ∀ u ∈ ws, (Word.sequence u).degree ≤ q.D) (x : W) :
    r.act (operator q L m z r) (q.seed x) q.start =
      Cursor.sum (fun u => (Word.sequence u).effect x) ws := by
  rw [runPaths q L m z r ws words fit]
  clear words fit
  induction ws with
  | nil => rfl
  | cons u ws ih =>
    rw [Cursor.sum,Cursor.sum]
    exact (congrArg (fun y : W => q.seed ((Word.sequence u).effect x) q.start + y) ih).trans
      (congrArg (fun y : W => y + Cursor.sum (fun v => (Word.sequence v).effect x) ws) (q.seedAt _))

#print axioms tapeRep
#print axioms runPaths
#print axioms readPaths
end EntryClock
end


section
namespace EntryClock
open Lean.Grind PhaseClock
variable {V I W A : Type} [DecidableEq V] [DecidableEq I]
  [Add W] [Zero W] [Neg W] [Ring A]
  (q : Plan) (L : Halving W) (r : Rep A (q.Count → W))

theorem Program.read (P : Program V I W) (v : V) (h : P.rank v ≤ q.D) (x : W) :
    r.act (operator q L (P.compile q L) (v,none) r) (q.seed x) q.start =
      Cursor.sum (fun ws => (Word.sequence ws).effect x) (P.words v) :=
  readPaths q L _ _ r _ (P.root q L v) (fun ws m => Nat.le_trans (P.fits v ws m) h) x

theorem Home.read (H : Home I W) (cut : Nat → Bool) (x : W) :
    let P := H.program q.D cut
    let v := ((0,0),q.D)
    r.act (operator q L (P.compile q L) (v,none) r) (q.seed x) q.start =
      Cursor.sum (fun ws => (Word.sequence ws).effect x) (P.words v) :=
  Program.read q L r (H.program q.D cut) ((0,0),q.D) (Nat.le_refl _) x

#print axioms Program.read
#print axioms Home.read
end EntryClock
namespace EntryClock.Home
variable {I W : Type} [Add W] [Zero W] [Neg W] (H : Home I W)

def height (s : Position) := (H.uppers-s.1)*(H.guards+1) + (H.guards-s.2)

theorem lower (s : Position) (e : I × Position) (h : e ∈ H.choices s) :
    H.height e.2 < H.height s := by
  obtain ⟨u,g⟩ := s
  simp only [height, choices, List.mem_append] at *
  rcases h with h|h
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    rw [List.mem_range'] at ha
    have k : H.uppers-(a+1)+1 ≤ H.uppers-u := by omega
    have m := Nat.mul_le_mul_right (H.guards+1) k
    rw [Nat.succ_mul] at m
    simp only;omega
  · cases u with
    | zero => simp at h
    | succ u =>
      obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      rw [List.mem_range'] at hb
      simp only;omega

def uncut (s : Position) : List (List (Word W)) :=
  [] :: (H.choices s).attach.flatMap fun e =>
    (uncut e.val.2).map ((H.entry e.val.1).word :: ·)
termination_by H.height s
decreasing_by exact H.lower s e.val e.property

theorem uncut_eq (s : Position) : H.uncut s =
    [] :: (H.choices s).flatMap fun e =>
      (H.uncut e.2).map ((H.entry e.1).word :: ·) := by
  rw [uncut,List.flatMap_def,List.flatMap_def]
  exact congrArg (fun ls => [] :: List.flatten ls) (List.attach_map_val (l:= H.choices s)
    (f:=fun e => (H.uncut e.2).map ((H.entry e.1).word :: ·)))

def permit (D : Nat) (cut : Nat → Bool) (t : Nat) (ws : List (Word W)) :=
  decide ((Word.sequence ws).degree ≤ t) && cut (D-(t-(Word.sequence ws).degree))

theorem exactCut (D : Nat) (cut : Nat → Bool) (s : Position) (t : Nat) :
    (H.program D cut).words (s,t) = (H.uncut s).filter (permit D cut t) := by
  rw [Program.words_eq,H.uncut_eq,List.filter_cons,List.filter_flatMap]
  let P := H.program D cut
  change (if cut (D-t) then [[]] else []) ++
    ((H.choices s).flatMap fun e =>
      if (H.entry e.1).word.degree ≤ t then [(e.1,e.2,t-(H.entry e.1).word.degree)] else []).flatMap
      (fun e => (P.words e.2).map ((H.entry e.1).word :: ·)) = _
  have a : permit D cut t ([] : List (Word W)) = cut (D-t) := by
    simp [permit,Word.sequence,Word.unit]
  rw [a,List.flatMap_assoc]
  have branch (b : Bool) (xs : List (List (Word W))) :
      (if b then [] :: xs else xs) = (if b then [[]] else []) ++ xs := by cases b <;> rfl
  rw [branch _ (List.flatMap _ _)];congr 1
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro e m
  rw [List.filter_map]
  by_cases h : (H.entry e.1).word.degree ≤ t
  · simp only [h,ite_true,List.flatMap_cons,List.flatMap_nil,List.append_nil,P]
    rw [exactCut D cut e.2 _]
    congr 1
    apply List.filter_congr
    intro ws _
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,permit,Bool.and_eq_true,decide_eq_true_eq]
    simp only [Word.sequence,Word.thenDo]
    have b : (Word.sequence ws).degree ≤ t-(H.entry e.1).word.degree ↔
        (H.entry e.1).word.degree + (Word.sequence ws).degree ≤ t := by omega
    rw [b,Nat.sub_sub]
  · simp only [h,ite_false,List.flatMap_nil]
    symm
    rw [List.map_eq_nil_iff,List.filter_eq_nil_iff]
    intro ws _
    simp only [Function.comp_apply,permit,Bool.and_eq_true,decide_eq_true_eq]
    simp only [Word.sequence,Word.thenDo]
    omega
termination_by H.height s
decreasing_by exact H.lower s e m

open Lean.Grind PhaseClock

theorem readCut {A : Type} [Ring A] [DecidableEq I]
    (q : Plan) (L : Halving W) (r : Rep A (q.Count → W)) (cut : Nat → Bool) (x : W) :
    let P := H.program q.D cut
    let v := ((0,0),q.D)
    r.act (operator q L (P.compile q L) (v,none) r) (q.seed x) q.start =
      Cursor.sum (fun ws => (Word.sequence ws).effect x)
        ((H.uncut (0,0)).filter fun ws =>
          decide ((Word.sequence ws).degree ≤ q.D) && cut (Word.sequence ws).degree) := by
  refine (Home.read q L r H cut x).trans ?_
  rw [H.exactCut]
  apply congrArg _
  apply List.filter_congr
  intro ws _
  unfold permit
  by_cases h : (Word.sequence ws).degree ≤ q.D
  · rw [Nat.sub_sub_self h]
  · simp [h]

#print axioms exactCut
#print axioms readCut
end EntryClock.Home

namespace EntryClock.Home
open PhaseClock Lean.Grind
variable {I W : Type} [Add W] [Zero W] [Neg W] (H : Home I W)

abbrev Test (W : Type) := Nat → W → W

def shiftBy (i : I) (f : Test W) : Test W :=
  let w := (H.entry i).word
  fun d x => f (d+w.degree) (w.effect x)

def guardFactor (u g : Nat) (f : Test W) : Test W :=
  fun d x => f d x + Cursor.sum (fun i => H.shiftBy i f d x) (H.endpoints u g)

def upperFactor (u : Nat) (f : Test W) : Test W :=
  fun d x => f d x +
    H.shiftBy (H.opening u) ((List.range' 0 H.guards).foldr (H.guardFactor u) f) d x

def product (f : Test W) := (List.range' 0 H.uppers).foldr H.upperFactor f

def value (s : Position) (f : Test W) : Test W :=
  fun d x => Cursor.sum (fun ws =>
    let w := Word.sequence ws
    f (d+w.degree) (w.effect x)) (H.uncut s)

variable (L : Laws W)
include L

theorem sumAppend {A : Type} (xs ys : List A) (f : A → W) :
    Cursor.sum f (xs ++ ys) = Cursor.sum f xs + Cursor.sum f ys := by
  induction xs <;> simp [Cursor.sum,L.leftZero,L.assoc , *]

theorem sumFlat {A B : Type} (xs : List A) (g : A → List B) (f : B → W) :
    Cursor.sum f (xs.flatMap g) = Cursor.sum (fun x => Cursor.sum f (g x)) xs := by
  induction xs <;> simp [Cursor.sum,sumAppend L , *]

theorem value_eq (s : Position) (f : Test W) (d : Nat) (x : W) :
    H.value s f d x = f d x +
      Cursor.sum (fun e => H.shiftBy e.1 (H.value e.2 f) d x) (H.choices s) := by
  unfold value
  rw [H.uncut_eq,Cursor.sum,sumFlat L]
  simp only [Menu.mapSum,Word.sequence,Word.unit,Word.thenDo,shiftBy,Nat.add_zero,Nat.add_assoc,id]

theorem swap (x y z : W) : x + (y+z) = (x+z) + y := by rw [L.comm y z,L.assoc]

theorem guardStep (u b : Nat) (h : b < H.guards) (f : Test W) :
    H.value (u+1,b) f = H.guardFactor u b (H.value (u+1,b+1) f) := by
  funext d x
  unfold guardFactor
  rw [H.value_eq L (u+1,b),H.value_eq L (u+1,b+1) f d x]
  have step : H.guards-b = H.guards-(b+1)+1 := by omega
  simp only [choices,step,List.range'_succ,List.flatMap_cons,sumAppend L,Menu.mapSum]
  rw [← L.assoc,swap L,← L.assoc]

theorem upperStep (a : Nat) (h : a < H.uppers) (f : Test W) (d : Nat) (x : W) :
    H.value (a,H.guards) f d x = H.value (a+1,H.guards) f d x +
      H.shiftBy (H.opening a) (H.value (a+1,0) f) d x := by
  rw [H.value_eq L (a,H.guards),H.value_eq L (a+1,H.guards) f d x]
  have step : H.uppers-a = H.uppers-(a+1)+1 := by omega
  cases a <;> simp only [choices,step,List.range'_succ,Nat.sub_self,List.range'_zero,
    List.flatMap_nil,List.append_nil,List.map_cons,Cursor.sum] <;> exact swap L _ _ _

omit L in
theorem fold {A : Type} (n : Nat) (v : Nat → A) (f : Nat → A → A)
    (step : ∀ i, i < n → v i = f i (v (i+1))) :
    v 0 = (List.range' 0 n).foldr f (v n) := by
  suffices ∀ k i, i+k = n → v i = (List.range' i k).foldr f (v n) from this n 0 (Nat.zero_add n)
  intro k
  induction k with
  | zero => intro i h;rw [Nat.add_zero] at h;subst i;rfl
  | succ k ih =>
    intro i h
    rw [List.range'_succ,List.foldr_cons,step i (by omega),ih (i+1) (by omega)]

theorem product_eq (f : Test W) : H.value (0,0) f = H.product f := by
  have start : H.value (0,0) f = H.value (0,H.guards) f := by
    funext d x;rw [H.value_eq L,H.value_eq L (0,H.guards) f d x];rfl
  have stop : H.value (H.uppers,H.guards) f = f := by
    funext d x;rw [H.value_eq L]
    cases e : H.uppers <;> simp [choices,e,Cursor.sum,L.rightZero]
  have step (a : Nat) (h : a < H.uppers) :
      H.value (a,H.guards) f = H.upperFactor a (H.value (a+1,H.guards) f) := by
    funext d x
    rw [H.upperStep L a h]
    have gs := fold H.guards (fun g => H.value (a+1,g) f) (H.guardFactor a)
      (fun b hb => H.guardStep L a b hb f)
    rw [gs];rfl
  rw [start,fold H.uppers (fun a => H.value (a,H.guards) f) H.upperFactor step,stop];rfl

theorem filterSum {A : Type} (xs : List A) (p : A → Bool) (f : A → W) :
    Cursor.sum f (xs.filter p) = Cursor.sum (fun a => if p a then f a else 0) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : p a <;> simp [Cursor.sum,h,ih,L.leftZero]

def checkDegree (D : Nat) (C : Nat → Bool) : Test W :=
  fun d x => if decide (d ≤ D) && C d then x else 0

omit L in
theorem readProduct {A : Type} [Ring A] [DecidableEq I]
    (q : Plan) (l : Halving W) (r : Rep A (q.Count → W)) (cut : Nat → Bool) (x : W) :
    let P := H.program q.D cut
    let v := ((0,0),q.D)
    r.act (operator q l (P.compile q l) (v,none) r) (q.seed x) q.start =
      H.product (checkDegree q.D cut) 0 x := by
  refine (H.readCut q l r cut x).trans ?_
  rw [filterSum l.toLaws,← H.product_eq l.toLaws]
  simp only [value,checkDegree,Nat.zero_add]

#print axioms readProduct

open PhaseClock.Plan

def Realizes (T : Test W → Test W) (g : W → W) :=
  Additive g ∧ ∀ f : W → W, Additive f → T (fun _ => f) = fun _ x => f (g x)

omit L in
theorem realizesWord (i : I) : Realizes (H.shiftBy i) (H.entry i).word.effect := by
  refine ⟨?_, fun _ _ => rfl⟩
  intro x y
  simp only [← (H.entry i).word.correct]
  induction (H.entry i).word.ops generalizing x y with
  | nil => rfl
  | cons a as ih =>
    have h : Additive a.action := by
      cases a with
      | ordinary _ h => exact h
      | need r => exact r.linear
    simp only [Op.run,h x y,ih]

omit L [Zero W] [Neg W] in
theorem Realizes.seq {r s : Test W → Test W} {g h : W → W}
    (e : Realizes r g) (k : Realizes s h) : Realizes (r ∘ s) (h ∘ g) := by
  refine ⟨fun x y => by simp only [Function.comp_apply,e.1 x y,k.1 (g x) (g y)],?_⟩
  intro f hf
  simp only [Function.comp_apply,k.2 f hf]
  exact e.2 _ (fun x y => by rw [k.1 x y,hf])

theorem Realizes.plus {r s : Test W → Test W} {g h : W → W}
    (e : Realizes r g) (k : Realizes s h) :
    Realizes (fun f d x => r f d x + s f d x) (fun x => g x + h x) := by
  refine ⟨fun x y => by dsimp only;rw [e.1 x y,k.1 x y,L.exchange],?_⟩
  intro f hf
  funext d x;dsimp only;rw [e.2 f hf,k.2 f hf,hf]

omit L [Zero W] [Neg W] in
theorem realizesId : Realizes (W := W) id id := ⟨fun _ _ => rfl,fun _ _ => rfl⟩

omit L [Zero W] [Neg W] in
theorem realizesFold (xs : List Nat) (T : Nat → Test W → Test W) (a : Nat → W → W)
    (e : ∀ i, Realizes (T i) (a i)) :
    Realizes (fun f => xs.foldr T f) (fun x => xs.foldl (fun y i => a i y) x) := by
  induction xs with
  | nil => exact realizesId
  | cons i xs ih => exact (e i).seq ih

def guardMap (u g : Nat) (x : W) :=
  x + Cursor.sum (fun i => (H.entry i).word.effect x) (H.endpoints u g)

def upperMap (u : Nat) (x : W) :=
  x + (List.range' 0 H.guards).foldl (fun y g => H.guardMap u g y)
    ((H.entry (H.opening u)).word.effect x)

def ordinary (x : W) := (List.range' 0 H.uppers).foldl (fun y u => H.upperMap u y) x

theorem realizesGuard (u g : Nat) : Realizes (H.guardFactor u g) (H.guardMap u g) := by
  unfold guardFactor guardMap
  apply Realizes.plus L realizesId
  induction H.endpoints u g with
  | nil => exact ⟨fun _ _ => (L.rightZero _).symm,fun f hf => by
      funext d x;exact (mapZero L hf).symm⟩
  | cons i _ ih => exact Realizes.plus L (H.realizesWord i) ih

theorem realizesProduct : Realizes H.product H.ordinary := by
  apply realizesFold _ H.upperFactor H.upperMap
  intro u
  exact Realizes.plus L realizesId ((H.realizesWord (H.opening u)).seq
    (realizesFold _ (H.guardFactor u) (H.guardMap u) (H.realizesGuard L u)))

theorem expansion (x : W) :
    Cursor.sum (fun ws => (Word.sequence ws).effect x) (H.uncut (0,0)) = H.ordinary x := by
  change H.value (0,0) (fun _ => id) 0 x = _
  rw [H.product_eq L,(H.realizesProduct L).2 id (fun _ _ => rfl)]
  rfl
#print axioms expansion

variable [DecidableEq I] {A : Plan → Type} [∀ p, Ring (A p)] (l : Halving W)
    (r : ∀ p : Plan, Rep (A p) (p.Count → W))

def windows (x : W) : List Plan → Nat → W
  | [],_ => 0
  | p::ps,a =>
    let P := H.program p.D (fun d => decide (a ≤ d))
    let z := (((0,0),p.D),none)
    (r p).act (operator p l (P.compile p l) z (r p)) (p.seed x) p.start +
      windows x ps (max a (p.D+1))

omit L in
theorem windowSum (x : W) (ps : List Plan) (a : Nat)
    (cover : ∀ ws ∈ H.uncut (0,0), a ≤ (Word.sequence ws).degree →
      (Word.sequence ws).effect x ≠ 0 → ∃ p ∈ ps, (Word.sequence ws).degree ≤ p.D) :
    H.windows l r x ps a = Cursor.sum (fun ws =>
      if a ≤ (Word.sequence ws).degree then (Word.sequence ws).effect x else 0) (H.uncut (0,0)) := by
  induction ps generalizing a with
  | nil =>
    rw [windows]
    symm
    have zero (ys : List (List (Word W))) : Cursor.sum (fun _ => (0 : W)) ys = 0 := by
      induction ys <;> simp [Cursor.sum,l.toLaws.leftZero, *]
    refine (Chart.replace _ _ _ ?_).trans (zero _)
    intro ws hw
    split
    · next h =>
      by_cases e : (Word.sequence ws).effect x = 0
      · exact e
      · obtain ⟨_,m,_⟩ := cover ws hw h e;cases m
    · rfl
  | cons p ps ih =>
    have tail : ∀ ws ∈ H.uncut (0,0), max a (p.D+1) ≤ (Word.sequence ws).degree →
        (Word.sequence ws).effect x ≠ 0 → ∃ t ∈ ps, (Word.sequence ws).degree ≤ t.D := by
      intro ws hw h e
      obtain ⟨t,ht,b⟩ := cover ws hw (by omega) e
      rcases List.mem_cons.mp ht with rfl|m
      · omega
      · exact ⟨t,m,b⟩
    rw [windows]
    have step := H.readCut p l (r p) (fun d => decide (a ≤ d)) x
    dsimp only at step
    rw [step,filterSum l.toLaws,ih _ tail,← Menu.addSum l.toLaws]
    apply Chart.replace
    intro ws _
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    split <;> split <;> split <;> first | exact l.toLaws.rightZero _ | exact l.toLaws.leftZero _ | omega

omit L in
theorem reassemble (x : W) (ps : List Plan)
    (cover : ∀ ws ∈ H.uncut (0,0), (Word.sequence ws).effect x ≠ 0 →
      ∃ p ∈ ps, (Word.sequence ws).degree ≤ p.D) :
    H.windows l r x ps 0 = H.ordinary x := by
  rw [H.windowSum l r x ps 0 (fun ws m _ => cover ws m),← H.expansion l.toLaws]
  simp
#print axioms reassemble
end EntryClock.Home

namespace EntryClock.Home
open PhaseClock Lean.Grind
variable {I J W : Type} [Add W] [Zero W] [Neg W] (H : Home I (J → W))

def Raised (score : J → Nat) (w : Word (J → W)) :=
  ∀ x y, w.effect x y ≠ 0 → ∃ z, x z ≠ 0 ∧ score z + w.degree ≤ score y

theorem chain (score : J → Nat) (ws : List (Word (J → W))) (h : ∀ w ∈ ws, Raised score w) :
    Raised score (Word.sequence ws) := by
  induction ws with
  | nil => exact fun _ y hy => ⟨y,hy,Nat.le_refl _⟩
  | cons w ws ih =>
    intro x y hy
    obtain ⟨z,hz,hzy⟩ := ih (fun a m => h a (.tail _ m)) (w.effect x) y hy
    obtain ⟨t,ht,htz⟩ := h w (.head _) x z hz
    refine ⟨t,ht,?_⟩
    simp only [Word.sequence,Word.thenDo];omega

theorem controlled (score : J → Nat) (step : ∀ i, Raised score (H.entry i).word)
    (s : Position) (ws : List (Word (J → W))) (mem : ws ∈ H.uncut s) :
    ∀ w ∈ ws, Raised score w := by
  rw [H.uncut_eq,List.mem_cons] at mem
  rcases mem with rfl | mem
  · simp
  obtain ⟨e,h,m⟩ := List.mem_flatMap.mp mem
  obtain ⟨us,hu,rfl⟩ := List.mem_map.mp m
  intro w mw
  rcases List.mem_cons.mp mw with rfl|m'
  · exact step _
  · exact controlled score step e.2 us hu w m'
termination_by H.height s
decreasing_by exact H.lower s e h

variable [DecidableEq I] {A : Plan → Type} [∀ p, Ring (A p)] (l : Halving (J → W))
    (r : ∀ p : Plan, Rep (A p) (p.Count → J → W))

theorem scored (score : J → Nat) (step : ∀ i, Raised score (H.entry i).word)
    (ps : List Plan) (bound : ∀ y, ∃ p ∈ ps, score y ≤ p.D) (x : J → W) :
    H.windows l r x ps 0 = H.ordinary x := by
  apply H.reassemble l r x ps
  intro ws hw nz
  apply Classical.byContradiction;intro h
  apply nz
  funext y
  apply Classical.byContradiction;intro hy
  obtain ⟨z,_,b⟩ := chain score ws (H.controlled score step _ ws hw) x y hy
  obtain ⟨p,m,a⟩ := bound y
  exact h ⟨p,m,by omega⟩
#print axioms scored

def page : List Plan → Nat → (J → W) × (J → W) → (J → W) × (J → W)
  | [],_,v => v
  | p::ps,a,(x,y) =>
    let P := H.program p.D (fun d => decide (a ≤ d))
    let z := (((0,0),p.D),none)
    let u := (r p).act (operator p l (P.compile p l) z (r p)) (p.seed x) p.start
    page ps (max a (p.D+1)) (x,y+u)

theorem page_eq (ps : List Plan) (a : Nat) (x y : J → W) :
    H.page l r ps a (x,y) = (x,y+H.windows l r x ps a) := by
  induction ps generalizing a y with
  | nil => rw [page,windows,l.toLaws.rightZero]
  | cons _ _ ih =>
    rw [page,windows]
    rw [ih,l.toLaws.assoc]

theorem pageProduct (score : J → Nat) (step : ∀ i, Raised score (H.entry i).word)
    (ps : List Plan) (bound : ∀ y, ∃ p ∈ ps, score y ≤ p.D) (x y : J → W) :
    H.page l r ps 0 (x,y) = (x,y+H.ordinary x) := by
  rw [H.page_eq,H.scored l r score step ps bound]

#print axioms pageProduct
end EntryClock.Home

namespace EntryClock
open PhaseClock Lean.Grind Lean.Grind.Semiring
variable {K J : Type} [CommRing K] {m : Nat}

structure Slot (r : Forest K (2^m) (8*m+8) 8) (J : Type) where
  i : Nat
  hit : J → Bool
  dst : J → r.X
  src : J → r.X → J

namespace Slot
variable {r : Forest K (2^m) (8*m+8) 8} (s : Slot r J)
  (p : Phases K) (h : p.Stable) (R : Defect J K)

def fits (k j : Nat) :=
  let z := r.pack.get j
  let y := r.pack.get k
  decide (2^m ≤ r.w y - r.w z ∧
    56*m-9 + (r.trace s.i z y).length + 1 ≤ 18*(r.w y - r.w z))

abbrev Edge := {e : Nat × Nat // s.fits e.1 e.2}

include p h R in
theorem valid (l : 10 ≤ m) (k j : Nat) (nz : r.pack.entry r.a j (r.pack.get k) ≠ 0) :
    s.fits k j = true := by
  obtain ⟨a,b,_⟩ := r.selected l s.i j _ nz (fun _ => (p.request h R 0)) id (fun _ _ => rfl) (fun _ => [])
  simp only [Charged,openAt,List.length_cons,List.length_append,List.length_replicate,emit,List.length_map] at b
  exact decide_eq_true ⟨a,b⟩

def payload (k j : Nat) (x : Data J K) (t : J) : Nat → K :=
  if s.hit t && decide (r.pack.put (s.dst t) = k)
  then fun d => r.pack.entry r.a j (r.pack.get k) * x (s.src t (r.pack.get j)) d
  else fun _ => 0

theorem linear (k j : Nat) : Additive (s.payload k j) := by
  intro x y
  funext t d
  change _ = s.payload k j x t d + s.payload k j y t d
  unfold payload
  split
  · exact left_distrib _ _ _
  · exact (add_zero _).symm

def build (e : s.Edge) : Action (Data J K) :=
  let y := r.pack.get e.val.1
  let z := r.pack.get e.val.2
  let g := s.payload e.val.1 e.val.2
  let hg := s.linear e.val.1 e.val.2
  let ops := emit (p.request h R) (r.trace s.i z y)
  let w : Word (Data J K) := {
    degree := r.w y - r.w z
    ops := openAt g hg (56*m-9) ops
    effect x t := p.run ((r.trace s.i z y).filterMap id) (g x t)
    bound := by
      simp only [Charged,openAt,List.length_cons,List.length_append,List.length_replicate,ops,emit,List.length_map]
      exact (_root_.of_decide_eq_true e.property).2
    correct x := by
      rw [opened];funext t;exact p.actual h R _ _ _ }
  ⟨w,g,hg,List.replicate (56*m-9) idle ++ ops,rfl⟩

def Scores (score : J → Nat) := ∀ t, s.hit t = true → ∀ z,
  score (s.src t z) + r.w (s.dst t) = score t + r.w z

theorem runZero (ts : List Nat) : p.run ts (fun _ => 0) = fun _ => 0 := by
  induction ts with
  | nil => rfl
  | cons i ts ih =>
    have e : p.T i (fun _ => 0) = fun _ => 0 := p.zero i [true]
    rw [Phases.run,e,ih]

theorem raised (score : J → Nat) (hs : s.Scores score) (e : s.Edge) :
    Home.Raised score (s.build p h R e).word := by
  intro x t nz
  let z := r.pack.get e.val.2
  let y := r.pack.get e.val.1
  change p.run ((r.trace s.i z y).filterMap id) (s.payload e.val.1 e.val.2 x t) ≠ 0 at nz
  have a : s.hit t = true ∧ r.pack.put (s.dst t) = e.val.1 := by
    apply Classical.byContradiction;intro bad
    apply nz
    unfold payload
    split
    · next b => exact False.elim (bad (by simpa using b))
    · exact runZero p _
  refine ⟨s.src t z,?_,?_⟩
  · intro eq
    apply nz
    rw [payload,ite_eq_left (by simp [a]),show x (s.src t (r.pack.get e.val.2)) = _ from eq]
    simp only [show (0 : Nat → K) = fun _ => 0 from rfl,mul_zero]
    exact runZero p _
  · change score (s.src t z) + (r.w y-r.w z) ≤ score t
    have b := (_root_.of_decide_eq_true e.property).1
    have c := hs t a.1 z
    rw [show s.dst t = y by unfold y;rw [← a.2,r.pack.left]] at c
    have pos : 0 < 2^m := Nat.pow_pos (by decide)
    change 2^m ≤ r.w y - r.w z at b
    omega


def line (k : Nat) : Nat → List s.Edge
  | 0 => []
  | j+1 => if f : s.fits k j then ⟨(k,j),f⟩ :: line k j else line k j

def edges := (List.range (2^r.pack.bits)).flatMap fun k => s.line k (2^r.pack.bits)

theorem scale (c : K) (ts : List Nat) (x : Nat → K) :
    p.run ts (fun d => c*x d) = fun d => c*p.run ts x d := by
  induction ts generalizing x with
  | nil => rfl
  | cons i ts ih =>
    have z : p.T i (fun _ => 0) = fun _ => 0 := p.zero i [true]
    have b := p.mix i (fun _ => 0) x c
    simp only [z,AddCommMonoid.zero_add] at b
    rw [Phases.run,Phases.run,b,ih]

theorem lineValue (l : 10 ≤ m) (k n : Nat) (x : Data J K) (t : J) (d : Nat) :
    Cursor.sum (fun e => (s.build p h R e).word.effect x t d) (s.line k n) =
    if s.hit t && decide (r.pack.put (s.dst t) = k)
      then p.scan r s.i (fun z => x (s.src t z)) (r.pack.get k) n d else 0 := by
  induction n with
  | zero => simp [line,Cursor.sum,Phases.scan]
  | succ j ih =>
    rw [line]
    split
    · next f =>
      rw [Cursor.sum,ih]
      change p.run ((r.trace s.i (r.pack.get j) (r.pack.get k)).filterMap id)
        (s.payload k j x t) d + _ = _
      unfold payload
      split
      · rw [scale,Phases.scan];exact AddCommMonoid.add_comm _ _
      · rw [runZero,add_zero]
    · next f =>
      have z : r.pack.entry r.a j (r.pack.get k) = 0 := by
        apply Classical.byContradiction
        intro a;exact f (s.valid p h R l k j a)
      rw [ih];simp only [Phases.scan,z,zero_mul,add_zero]

theorem atCoord {B : Type} (xs : List B) (f : B → Data J K) (t : J) (d : Nat) :
    Cursor.sum f xs t d = Cursor.sum (fun i => f i t d) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (fun y => f a t d + y) ih

theorem pick (n a : Nat) (f : Nat → K) :
    Cursor.sum (fun k => if decide (a=k) then f k else 0) (List.range n) =
      if a<n then f a else 0 := by
  induction n with
  | zero => simp [Cursor.sum]
  | succ n ih =>
    have L : Laws K := ⟨by intros;grind,by intros;grind,add_zero,by intros;grind,
      by intros;grind,by intros;grind,by grind⟩
    rw [List.range_succ,Home.sumAppend L,ih]
    simp only [Cursor.sum,add_zero,decide_eq_true_eq]
    split <;> split <;> split <;> first | omega | grind

theorem entire (l : 10 ≤ m) (x : Data J K) (t : J) :
    Cursor.sum (fun e => (s.build p h R e).word.effect x) s.edges t =
      if s.hit t then p.lifted r s.i r.a (fun z => x (s.src t z)) (s.dst t)
      else fun _ => 0 := by
  have L : Laws K := ⟨by intros;grind,by intros;grind,add_zero,by intros;grind,
    by intros;grind,by intros;grind,by grind⟩
  funext d
  rw [atCoord,edges,Home.sumFlat L]
  simp only [s.lineValue p h R l,p.row]
  cases ht : s.hit t with
  | false =>
    simp only [Bool.false_and,Bool.false_eq_true,ite_false]
    generalize List.range _ = xs
    induction xs <;> simp [Cursor.sum,add_zero, *]
  | true =>
    simp only [Bool.true_and,ite_true]
    rw [pick,ite_eq_left (r.pack.bound _),r.pack.left]


def direct (r : Forest K (2^m) (8*m+8) 8) (i : Nat) : Slot r (Bool × r.X) :=
  ⟨i,Prod.fst,Prod.snd,fun _ z => (false,z)⟩

theorem directScores (i : Nat) :
    (direct r i).Scores (fun t => r.w t.2) := by
  intro t _ z; exact Nat.add_comm _ _

#print axioms raised
#print axioms entire
#print axioms directScores
end Slot
end EntryClock

namespace EntryClock
open PhaseClock Lean.Grind
variable {K J : Type} [CommRing K] {m : Nat}

structure Wiring (r : Forest K (2^m) (8*m+8) 8) (J : Type) where
  U : Nat
  G : Nat
  hit : Nat → J → Bool
  src : Nat → J → J
  slot : Nat → Nat → Slot r J

namespace Wiring
variable {r : Forest K (2^m) (8*m+8) 8} (w : Wiring r J)
  (p : Phases K) (h : p.Stable) (R : Defect J K)
  (l : 10 ≤ m) (b : Nat) (small : b < 2^(8*m+8))

abbrev Ids := Nat ⊕ (Σ v : Nat × Nat, (w.slot v.1 v.2).Edge)

def opening (u : Nat) (x : Data J K) (t : J) := if w.hit u t then x (w.src u t) else 0

theorem additive (u : Nat) : Additive (w.opening u) := by
  intro x y;funext t
  change _ = w.opening u x t + w.opening u y t
  unfold opening;split
  · rfl
  · funext d;exact (Semiring.add_zero _).symm

def home : Home w.Ids (Data J K) where
  uppers := w.U
  guards := w.G
  entry
    | .inl u => Action.upper m b l small (w.opening u) (w.additive u)
    | .inr ⟨(u,g),e⟩ => (w.slot u g).build p h R e
  opening := .inl
  endpoints u g := (w.slot u g).edges.map fun e => .inr ⟨(u,g),e⟩

theorem guardValue (u g : Nat) (x : Data J K) (t : J) :
    (w.home p h R l b small).guardMap u g x t = x t +
      let s := w.slot u g
      if s.hit t then p.lifted r s.i r.a (fun z => x (s.src t z)) (s.dst t)
      else fun _ => 0 := by
  unfold Home.guardMap home
  simp only [Menu.mapSum]
  exact congrArg (fun y => x t + y) ((w.slot u g).entire p h R l x t)

structure Scores (score : J → Nat) : Prop where
  up : ∀ u t, w.hit u t = true → score (w.src u t) + 2^(16*m) ≤ score t
  guard : ∀ u g, (w.slot u g).Scores score

theorem raised (score : J → Nat) (s : w.Scores score) (e : w.Ids) :
    Home.Raised score ((w.home p h R l b small).entry e).word := by
  rcases e with u|⟨⟨u,g⟩,e⟩
  · intro x t nz
    change w.opening u x t ≠ 0 at nz
    unfold opening at nz
    split at nz
    · next a => exact ⟨w.src u t,nz,s.up u t a⟩
    · exact False.elim (nz rfl)
  · exact (w.slot u g).raised p h R score (s.guard u g) e

def factor (u g : Nat) (x : Data J K) (t : J) :=
  let s := w.slot u g
  x t + if s.hit t then p.lifted r s.i r.a (fun z => x (s.src t z)) (s.dst t)
    else fun _ => 0

def product (x : Data J K) :=
  (List.range' 0 w.U).foldl (fun y u =>
    y + (List.range' 0 w.G).foldl (fun z g => w.factor p u g z) (w.opening u y)) x

theorem identify (x : Data J K) :
    (w.home p h R l b small).ordinary x = w.product p x := by
  have a : (w.home p h R l b small).guardMap = w.factor p :=
    funext fun u => funext fun g => funext fun z => funext (w.guardValue p h R l b small u g z)
  unfold Home.ordinary Home.upperMap
  rw [a];rfl

variable {A : Plan → Type} [∀ q, Ring (A q)] (L : Halving (Data J K))
    (ρ : ∀ q : Plan, Rep (A q) (q.Count → Data J K))

theorem page (score : J → Nat) (s : w.Scores score)
    (ps : List Plan) (bound : ∀ y, ∃ q ∈ ps, score y ≤ q.D) (x y : Data J K) :
    (w.home p h R l b small).page L ρ ps 0 (x,y) = (x,y+w.product p x) := by
  rw [Home.pageProduct _ L ρ score (w.raised p h R l b small score s) ps bound,
    w.identify p h R l b small]

def direct (r : Forest K (2^m) (8*m+8) 8) (i : Nat) :
    Wiring r (Bool × Bool × r.X) where
  U := 1
  G := 1
  hit _ t := t.1
  src _ t := (false,t.2)
  slot _ _ := ⟨i,fun t => t.2.1,fun t => t.2.2, fun t z => (t.1,false,z)⟩

def weight (r : Forest K (2^m) (8*m+8) 8) (t : Bool × Bool × r.X) :=
  (if t.1 then 2^(16*m) else 0) + r.w t.2.2

theorem directScores (i : Nat) : (direct r i).Scores (weight r) := by
  constructor
  · intro u t a
    change t.1 = true at a
    simp only [direct,weight,a,Bool.false_eq_true,ite_false,ite_true];omega
  · intro u g t _ z
    simp only [direct,weight];exact Nat.add_right_comm _ _ _

#print axioms guardValue
#print axioms page
#print axioms directScores
end Wiring
end EntryClock

namespace EntryClock.Wiring
open PhaseClock Lean.Grind
variable {K : Type} [CommRing K] {m : Nat} (r : Forest K (2^m) (8*m+8) 8)

structure Cells (X : Type) where
  upper : Nat → Bool
  guard : Nat → Nat → Bool × X

def many (u g : Nat) (idx : Nat → Nat → Nat) : Wiring r (Cells r.X) where
  U := u
  G := g
  hit a t := decide (a < u) && t.upper a
  src a t := { t with upper := fun k => if k = a then false else t.upper k }
  slot a b := {
    i := idx a b
    hit t := decide (a < u ∧ b < g) && (t.guard a b).1
    dst t := (t.guard a b).2
    src t z := { t with guard := fun k j =>
      if k = a ∧ j = b then (false,z) else t.guard k j } }

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

theorem changed (f h : Nat → Nat) (n a : Nat) (ha : a < n)
    (same : ∀ i, i ≠ a → f i = h i) :
    total f n + h a = total h n + f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total,total]
    by_cases e : n = a
    · subst a
      have k : ∀ j, j ≤ n → total f j = total h j := by
        intro j
        induction j with
        | zero => intros;rfl
        | succ j hj => intro b;rw [total,total,same j (by omega),hj (by omega)]
      rw [k n (Nat.le_refl _)];omega
    · rw [same n e]
      have := ih (by omega)
      omega

def mass (u g : Nat) (t : Cells r.X) :=
  total (fun a => if t.upper a then 2^(16*m) else 0) u +
  total (fun a => total (fun b => r.w (t.guard a b).2) g) u

theorem manyScores (u g : Nat) (idx : Nat → Nat → Nat) :
    (many r u g idx).Scores (mass r u g) := by
  constructor
  · intro a t h
    simp only [many,Bool.and_eq_true,decide_eq_true_eq] at h
    have e := changed (fun i => if (if i=a then false else t.upper i) then 2^(16*m) else 0)
      (fun i => if t.upper i then 2^(16*m) else 0) u a h.1 (by intro i ne;simp [ne])
    simp only [ite_true,Bool.false_eq_true,ite_false,Nat.add_zero] at e
    rw [ite_eq_left h.2] at e
    simp only [many,mass]
    rw [Nat.add_right_comm]; exact Nat.le_of_eq (congrArg (fun z => z + _) e)
  · intro a b t h z
    simp only [many,Bool.and_eq_true,decide_eq_true_eq] at h
    let f := fun i j => r.w (if i=a ∧ j=b then (false,z) else t.guard i j).2
    let k := fun i j => r.w (t.guard i j).2
    have e := changed (fun i => total (f i) g) (fun i => total (k i) g) u a h.1.1
      (by intro i ne;simp [f,k,ne])
    have d := changed (f a) (k a) g b h.1.2 (by intro j ne;simp [f,k,ne])
    have q : f a b = r.w z := by simp [f]
    have p : k a b = r.w (t.guard a b).2 := rfl
    simp only [many,mass]
    rw [Nat.add_assoc,Nat.add_assoc];apply congrArg (Nat.add _)
    change total (fun i => total (f i) g) u + r.w (t.guard a b).2 = total (fun i => total (k i) g) u + r.w z
    omega

theorem limit (f : Nat → Nat) (n B : Nat) (h : ∀ i, f i ≤ B) : total f n ≤ n*B := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,Nat.succ_mul];exact Nat.add_le_add ih (h n)

theorem bounded (u g B : Nat) (h : ∀ y, r.w y ≤ B) (t : Cells r.X) :
    mass r u g t ≤ u * 2^(16*m) + u * (g*B) :=
  Nat.add_le_add (limit _ _ _ (by intro i;split <;> first | exact Nat.le_refl _ | exact Nat.zero_le _))
    (limit _ _ _ (fun _ => limit _ _ _ (fun _ => h _)))

theorem manyPage (u g : Nat) (idx : Nat → Nat → Nat)
    (p : Phases K) (h : p.Stable) (R : Defect (Cells r.X) K)
    (l : 10 ≤ m) (b : Nat) (small : b < 2^(8*m+8))
    {A : Plan → Type} [∀ q, Ring (A q)] (L : Halving (Data (Cells r.X) K))
    (ρ : ∀ q : Plan, Rep (A q) (q.Count → Data (Cells r.X) K))
    (ps : List Plan) (B : Nat) (wt : ∀ y, r.w y ≤ B)
    (cap : ∃ q ∈ ps, u * 2^(16*m) + u * (g*B) ≤ q.D)
    (x y : Data (Cells r.X) K) :
    ((many r u g idx).home p h R l b small).page L ρ ps 0 (x,y) =
      (x,y+(many r u g idx).product p x) := by
  obtain ⟨q,e,bd⟩ := cap
  exact (many r u g idx).page p h R l b small L ρ _ (manyScores r u g idx) ps
    (fun t => ⟨q,e,Nat.le_trans (bounded r u g B wt t) bd⟩) x y

#print axioms manyPage
end EntryClock.Wiring

namespace EntryClock.Forest
open Lean.Grind
variable {K : Type} [Ring K] {t s k : Nat}

def Below (r : Forest K t s k) (B : Nat) := ∀ y, r.w y ≤ B

theorem twice {r : Forest K t s (k+1)} {B : Nat} (a : r.Below B) :
    r.double.Below (2*B) := by
  intro y
  change r.w y.1 + r.w y.2 ≤ 2*B
  have := a y.1
  have := a y.2
  omega

def capacity (low : Nat → Bool) : Nat → Nat
  | 0 => 1
  | m+1 => if low (m+1) then 2*2^m else 256*capacity low m

theorem branchBound {r : Forest K t s 0} {B : Nat} (a : r.Below B)
    {u : K} (e : u+u=1) (b : Bool) :
    (r.branch e b).Below (if b then 2*t else B) := by
  intro y
  change (if b then (if y.1 then 2*t else 0) else r.w y.2) ≤ _
  cases b
  · exact a y.2
  · simp;split <;> omega

theorem move {t' s' : Nat} {r : Forest K t s k} {r' : Forest K t' s' k}
    {B : Nat} (a : r.Below B) (ht : t = t') (hs : s = s') (h : HEq r' r) :
    r'.Below B := by
  subst t' s';rw [eq_of_heq h];exact a

theorem back {X Y : Type 1} (h : X = Y) (a : Y) : HEq (h.mpr a) a := by
  subst Y;rfl

theorem ceiling {u : K} (e : u+u=1) (low : Nat → Bool) (m : Nat) :
    (tree e low m).Below (capacity low m) := by
  induction m with
  | zero => intro y;change Bool.toNat y ≤ 1;cases y <;> decide
  | succ m ih =>
    rw [tree,capacity]
    have a := branchBound (twice (twice (twice (twice (twice (twice (twice (twice ih))))))))
      e (low (m+1))
    simp only [← Nat.mul_assoc] at a
    refine move a (by rw [Nat.pow_succ,Nat.mul_comm]) (by omega) ?_
    exact HEq.trans (back _ _) (HEq.trans (back _ _) (back _ _))

#print axioms ceiling
end EntryClock.Forest

namespace EntryClock.Forest
def lastLow (low : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m+1 => if low (m+1) then m+1 else lastLow low m

theorem lastPrice (low : Nat → Bool) (m : Nat) :
    capacity low m * 2^(7*lastLow low m) = 2^(8*m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [capacity,lastLow];split
    · rw [← Nat.pow_succ',← Nat.pow_add,show m+1+7*(m+1)=8*(m+1) by omega]
    · rw [Nat.mul_assoc,ih,show 8*(m+1)=8+8*m by omega,Nat.pow_add]

theorem peak (low : Nat → Bool) (u m : Nat) :
    u * 2^(16*m) + u * (2^(56*m) * capacity low m) ≤ 2 * (u * 2^(64*m)) := by
  have a : capacity low m ≤ 2^(8*m) := by
    rw [←lastPrice low m]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have p : 2^(16*m) ≤ (2:Nat)^(64*m) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have b := Nat.mul_le_mul_left (2^(56*m)) a
  rw [← Nat.pow_add,show 56*m+8*m=64*m by omega] at b
  rw [Nat.two_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ p) (Nat.mul_le_mul_left _ b)

#print axioms lastPrice
#print axioms peak
end EntryClock.Forest

namespace EntryClock.Wiring
open Lean.Grind PhaseClock
variable {K : Type} [CommRing K] {m : Nat} {a : K} (e : a+a=1) (low : Nat → Bool)
local notation "r" => Forest.tree e low m

theorem treePage (u : Nat) (idx : Nat → Nat → Nat)
    (p : Phases K) (h : p.Stable) (R : Defect (Cells (r).X) K)
    (l : 10 ≤ m) (b : Nat) (small : b < 2^(8*m+8))
    {A : Plan → Type} [∀ q, Ring (A q)] (L : Halving (Data (Cells (r).X) K))
    (ρ : ∀ q : Plan, Rep (A q) (q.Count → Data (Cells (r).X) K))
    (ps : List Plan)
    (cap : ∃ q ∈ ps, u * 2^(16*m) + u * (2^(56*m)*Forest.capacity low m) ≤ q.D)
    (x y : Data (Cells (r).X) K) :
    ((many r u (2^(56*m)) idx).home p h R l b small).page L ρ ps 0 (x,y) =
      (x,y+(many r u (2^(56*m)) idx).product p x) := by
  exact manyPage r u (2^(56*m)) idx p h R l b small L ρ ps _
    (Forest.ceiling e low m) cap x y

#print axioms treePage
end EntryClock.Wiring

namespace EntryClock.Forest
open PhaseClock

def windows (b top : Nat) (hp : 0 < b) (ht : 4096*b ≤ top)
    (a : Nat) (ha : 4096*b ≤ a) : Nat → List Plan
  | 0 => [⟨b,min top a,hp,by omega⟩]
  | n+1 => if top ≤ a then [⟨b,top,hp,ht⟩] else
    ⟨b,a,hp,ha⟩ :: windows b top hp ht (a*2) (by omega) n

theorem covers (b top : Nat) (hp : 0 < b) (ht : 4096*b ≤ top)
    (a : Nat) (ha : 4096*b ≤ a) (n : Nat) (ok : top ≤ a*2^n) :
    ∃ p ∈ windows b top hp ht a ha n, p.D = top := by
  induction n generalizing a with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at ok
    exact ⟨_,List.mem_cons_self ..,Nat.min_eq_left ok⟩
  | succ n ih =>
    rw [windows]
    split
    · exact ⟨_,List.mem_cons_self ..,rfl⟩
    · rw [Nat.pow_succ',←Nat.mul_assoc] at ok
      obtain ⟨p,u,v⟩ := ih (a*2) (by omega) ok
      exact ⟨p,List.mem_cons_of_mem _ u,v⟩

theorem lengthBound (b top : Nat) (hp : 0 < b) (ht : 4096*b ≤ top)
    (a : Nat) (ha : 4096*b ≤ a) (n : Nat) :
    (windows b top hp ht a ha n).length ≤ n+1 := by
  induction n generalizing a with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [windows]
    split
    · simp
    · exact Nat.succ_le_succ (ih _ _)

def ceilingD (m b : Nat) (low : Nat → Bool) :=
  2^(2*b) * 2^(16*m) + 2^(2*b) * (2^(56*m)*capacity low m)
def firstD (m b : Nat) (low : Nat → Bool) :=
  8 * (2^b * 2^(32*m-3*lastLow low m))

theorem height (m : Nat) (low : Nat → Bool) : lastLow low m ≤ m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih => rw [lastLow];split <;> omega

theorem enough (m b : Nat) (low : Nat → Bool) (l : 10 ≤ m) :
    4096*b ≤ ceilingD m b low ∧ 4096*b ≤ firstD m b low := by
  have u := Nat.lt_two_pow_self (n := b)
  have v : b ≤ 2^(2*b) := Nat.le_trans (Nat.le_of_lt u)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have w := height m low
  have t : 4096 ≤ 2^(16*m) := Nat.pow_le_pow_right (n:=2) (i:=12) (by decide) (by omega)
  have f : 4096 ≤ 2^(32*m-3*lastLow low m) :=
    Nat.pow_le_pow_right (n:=2) (i:=12) (by decide) (by omega)
  rw [Nat.mul_comm 4096]
  exact ⟨Nat.le_trans (Nat.mul_le_mul v t) (Nat.le_add_right ..),
    Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt u) f) (Nat.le_mul_of_pos_left _ (by decide))⟩

#print axioms covers
#print axioms enough
end EntryClock.Forest

namespace EntryClock.Forest
open PhaseClock
def plans (m b : Nat) (low : Nat → Bool) (l : 10 ≤ m) (hp : 0 < b) :=
  windows b (ceilingD m b low) hp (enough m b low l).1
    (firstD m b low) (enough m b low l).2 (2*b+64*m+1)

theorem paidCap (m b : Nat) (low : Nat → Bool) (l : 10 ≤ m) (hp : 0 < b) :
    ∃ p ∈ plans m b low l hp, ceilingD m b low ≤ p.D := by
  have z := peak low (2^(2*b)) m
  rw [show 2 * (2^(2*b) * 2^(64*m)) = (2:Nat)^(2*b+64*m+1) by rw [Nat.pow_succ',Nat.pow_add]] at z
  have a : 0 < firstD m b low := by have := (enough m b low l).2;omega
  obtain ⟨p,k,c⟩ := covers b _ hp (enough m b low l).1 _ (enough m b low l).2
    (2*b+64*m+1) (Nat.le_trans z (Nat.le_mul_of_pos_left _ a))
  exact ⟨p,k,Nat.le_of_eq c.symm⟩

#print axioms paidCap
end EntryClock.Forest

namespace EntryClock.Wiring
open Lean.Grind PhaseClock
variable {K : Type} [CommRing K] {m : Nat} {a : K} (e : a+a=1) (low : Nat → Bool)
local notation "r" => Forest.tree e low m

theorem generatedPage (idx : Nat → Nat → Nat)
    (p : Phases K) (h : p.Stable) (R : Defect (Cells (r).X) K)
    (l : 10 ≤ m) (b : Nat) (small : b < 2^(8*m+8))
    {A : Plan → Type} [∀ q, Ring (A q)] (L : Halving (Data (Cells (r).X) K))
    (ρ : ∀ q : Plan, Rep (A q) (q.Count → Data (Cells (r).X) K))
    (hp : 0 < b)
    (x y : Data (Cells (r).X) K) :
    ((many r (2^(2*b)) (2^(56*m)) idx).home p h R l b small).page L ρ (Forest.plans m b low l hp) 0 (x,y) =
      (x,y+(many r (2^(2*b)) (2^(56*m)) idx).product p x) := by
  exact treePage e low (2^(2*b)) idx p h R l b small L ρ _
    (Forest.paidCap m b low l hp) x y

#print axioms generatedPage
end EntryClock.Wiring

namespace Merge.Pack
variable {X : Type}

def vector (c : Pack X) : (n : Nat) → Pack (Fin n → X)
  | 0 => {
    bits := 0
    get := fun _ => Fin.elim0
    put := fun _ => 0
    bound := by intro;decide
    left := by intro;funext i;exact Fin.elim0 i
    right := by intro i h;omega }
  | n+1 =>
    let q := (vector c n).pair c
    let toPair := fun f : Fin (n+1) → X => (fun i : Fin n => f i.succ, f 0)
    let ofPair := fun t : (Fin n → X) × X => Fin.cases t.2 t.1
    {
      bits := q.bits
      get := fun i => ofPair (q.get i)
      put := fun f => q.put (toPair f)
      bound := fun f => q.bound _
      left := by intro f;rw [q.left];funext i;cases i using Fin.cases <;> rfl
      right := by intro i h;exact q.right i h }

theorem width (c : Pack X) (n : Nat) : (c.vector n).bits = n*c.bits := by
  induction n with
  | zero => simp [vector]
  | succ n ih => simp only [vector,pair,ih,Nat.succ_mul]
end Merge.Pack

namespace EntryClock.Wiring
open PhaseClock Lean.Grind Merge
variable {K : Type} [CommRing K] {m : Nat} (r : Forest K (2^m) (8*m+8) 8) (u g : Nat)

abbrev Fields (X : Type) (u g : Nat) := Fin u → Bool × (Fin g → Bool × X)
def codec : Pack (Fields r.X u g) :=
  (Pack.bit.pair ((Pack.bit.pair r.pack).vector g)).vector u

theorem width : (codec r u g).bits = u * (1 + g*(1+r.pack.bits)) := by
  simp only [codec,Pack.width,Pack.pair,Pack.bit]

abbrev Addr := Fin (2^(codec r u g).bits)

def put (t : Cells r.X) : Addr r u g :=
  let f : Fields r.X u g := fun a => (t.upper a,fun b => t.guard a b)
  ⟨(codec r u g).put f,(codec r u g).bound f⟩

def get (i : Addr r u g) : Cells r.X :=
  let f := (codec r u g).get i
  ⟨fun a => if h : a < u then (f ⟨a,h⟩).1 else false,
   fun a b => if h : a < u ∧ b < g then (f ⟨a,h.1⟩).2 ⟨b,h.2⟩ else (false,r.pack.get 0)⟩

theorem put_get (i : Addr r u g) : put r u g (get r u g i) = i := by
  apply Fin.ext
  simp only [put,get,Fin.isLt,dite_true,and_self,(codec r u g).right i i.isLt]

def Canon (t : Cells r.X) :=
  (∀ a, ¬ a < u → t.upper a = false) ∧
  (∀ a b, ¬ (a < u ∧ b < g) → t.guard a b = (false,r.pack.get 0))

theorem canonical (i : Addr r u g) : Canon r u g (get r u g i) := by
  constructor
  · intro a e;simp [get,e]
  · intro a b e;simp [get,e]

theorem get_put (t : Cells r.X) (h : Canon r u g t) : get r u g (put r u g t) = t := by
  simp only [put,get,(codec r u g).left]
  obtain ⟨f,q⟩ := t
  congr 1
  · funext a;split
    · rfl
    · next e => exact (h.1 a e).symm
  · funext a b;split
    · rfl
    · next e => exact (h.2 a b e).symm

variable (idx : Nat → Nat → Nat)

def physical : Wiring r (Addr r u g) :=
  let w := many r u g idx
  { U := u, G := g
    hit a i := w.hit a (get r u g i)
    src a i := put r u g (w.src a (get r u g i))
    slot a b :=
      let s := w.slot a b
      { i := s.i
        hit i := s.hit (get r u g i)
        dst i := s.dst (get r u g i)
        src i z := put r u g (s.src (get r u g i) z) } }

theorem clear (i : Addr r u g) (a : Nat) :
    get r u g ((physical r u g idx).src a i) =
      (many r u g idx).src a (get r u g i) := by
  apply get_put
  have c := canonical r u g i
  refine ⟨?_,c.2⟩
  intro k e
  simp [many,c.1 k e]

theorem replace (i : Addr r u g) (a b : Nat)
    (e : ((physical r u g idx).slot a b).hit i = true) (z : r.X) :
    get r u g (((physical r u g idx).slot a b).src i z) =
      ((many r u g idx).slot a b).src (get r u g i) z := by
  apply get_put
  have c := canonical r u g i
  refine ⟨c.1,?_⟩
  intro k j bad
  simp only [physical,many,Bool.and_eq_true,decide_eq_true_eq] at e
  have ne : ¬(k=a ∧ j=b) := by rintro ⟨rfl,rfl⟩;exact bad e.1
  simp only [many,ne,ite_false,c.2 _ _ bad]

theorem physicalScore :
    (physical r u g idx).Scores (fun i => mass r u g (get r u g i)) := by
  have s := manyScores r u g idx
  constructor
  · intro a t h;rw [clear];exact s.up a _ h
  · intro a b t h z;dsimp only;rw [replace r u g idx t a b h];exact s.guard a b _ h z

#print axioms put_get
#print axioms get_put
#print axioms physicalScore
end EntryClock.Wiring

namespace EntryClock.Home
open PhaseClock Lean.Grind
variable {K J I A : Type} [CommRing K] [Ring A] [DecidableEq I]
    (H : Home I (Data J K)) (q : Plan) (L : Halving (Data J K))
    (ρ : Rep A (q.Count → Data J K))

def accepted (cut : Nat → Bool) (x : Data J K) :=
  let P := H.program q.D cut
  ρ.act (operator q L (P.compile q L) (((0,0),q.D),none) ρ)
    (q.seed x) q.start

omit [DecidableEq I] in
theorem oneTerm {T : Type} (ys : List T) (f : T → Data J K) (y : J)
    (nz : Cursor.sum f ys y ≠ 0) : ∃ a ∈ ys, f a y ≠ 0 := by
  induction ys with
  | nil => exact False.elim (nz rfl)
  | cons a ys ih =>
    by_cases good : f a y = 0
    · have h : Cursor.sum f ys y ≠ 0 := by
        intro e
        apply nz
        change f a y + Cursor.sum f ys y = _
        rw [good,e];funext i;exact AddCommMonoid.zero_add (0 : K)
      obtain ⟨b,hb,ne⟩ := ih h
      exact ⟨b,List.mem_cons_of_mem _ hb,ne⟩
    · exact ⟨a,List.mem_cons_self ..,good⟩

theorem degree (score : J → Nat) (step : ∀ i, Raised score (H.entry i).word)
    (cut : Nat → Bool) (x : Data J K) (y : J) (nz : H.accepted q L ρ cut x y ≠ 0) :
    ∃ z d, x z ≠ 0 ∧ d ≤ q.D ∧ cut d = true ∧ score z + d ≤ score y := by
  have e := H.readCut q L ρ cut x
  dsimp only at e
  rw [accepted,e] at nz
  obtain ⟨ws,h,ne⟩ := oneTerm _ _ _ nz
  obtain ⟨hm,ok⟩ := List.mem_filter.mp h
  obtain ⟨z,hw,g⟩ := chain score ws (H.controlled score step _ ws hm) x y ne
  have a := (Bool.and_eq_true _ _).mp ok
  exact ⟨z,_,hw,of_decide_eq_true a.1,a.2,g⟩

def grade (score : J → Nat) (maxD D : Nat) (p : Bool) (x : J) : Int :=
  if p then if maxD+D < 2*score x then 1 else 0
  else if 2*score x+D < maxD then -1 else 0

theorem rise (score : J → Nat) (step : ∀ i, Raised score (H.entry i).word)
    (maxD D : Nat) (x : Data J K) (y : J)
    (nz : H.accepted q L ρ (fun d => decide (D<d)) x y ≠ 0) :
    ∃ z, x z ≠ 0 ∧ grade score maxD D false z + 1 ≤ grade score maxD D true y := by
  obtain ⟨z,d,hz,_,cut,le⟩ := H.degree q L ρ score step _ x y nz
  have a : D<d := of_decide_eq_true cut
  refine ⟨z,hz,?_⟩
  simp only [grade,Bool.false_eq_true,ite_false,ite_true]
  split <;> split <;> omega
#print axioms rise
end EntryClock.Home

namespace EntryClock.Wiring
open PhaseClock Lean.Grind
variable {K A : Type} [CommRing K] [Ring A] {m : Nat}
  (r : Forest K (2^m) (8*m+8) 8) (u g : Nat)
  (idx : Nat → Nat → Nat)
  (p : Phases K) (h : p.Stable) (R : Defect (Addr r u g) K)
  (l : 10 ≤ m) (b : Nat) (small : b < 2^(8*m+8))
  (q : Plan) (L : Halving (Data (Addr r u g) K))
  (ρ : Rep A (q.Count → Data (Addr r u g) K))

abbrev value (i : Addr r u g) := mass r u g (get r u g i)
local notation "P" => physical r u g idx
local notation "M" => home (P) p h R l b small

theorem physicalRise (maxD D : Nat) (x : Data (Addr r u g) K) (y : Addr r u g)
    (nz : (M).accepted q L ρ (fun d => decide (D<d)) x y ≠ 0) :
    ∃ z, x z ≠ 0 ∧ Home.grade (value r u g) maxD D false z + 1 ≤
        Home.grade (value r u g) maxD D true y :=
  (M).rise q L ρ _ ((P).raised p h R l b small _ (physicalScore r u g idx)) maxD D x y nz
#print axioms physicalRise
end EntryClock.Wiring

namespace Merge.Pack
variable {X Y : Type} {p : Pack X} {q : Pack Y} {f : X → Nat} {g : Y → Nat}
    {M V U : Nat}

def countBits : List Nat → Nat → Nat
  | [],_ => 0
  | b::bs,x => countBits bs (x / 2) + if x.testBit 0 then b else 0

def energy : List Nat → Nat
  | [] => 0
  | b::bs => energy bs+b^2

theorem joinEnergy (xs ys : List Nat) : energy (xs++ys) = energy xs + energy ys := by
  induction xs with
  | nil => simp [energy]
  | cons a xs ih => rw [List.cons_append,energy,ih,energy];omega

theorem joinBits (bs as' : List Nat) (x y : Nat) (hy : y < 2^bs.length) :
    countBits (bs++as') (x*2^bs.length+y) = countBits as' x + countBits bs y := by
  induction bs generalizing y with
  | nil =>
    have h : y=0 := by simp at hy;omega
    simp [countBits,h]
  | cons a bs ih =>
    rw [List.length_cons,Nat.pow_succ] at hy ⊢
    rw [List.cons_append,countBits,countBits,← Nat.mul_assoc]
    have e : (x*2^bs.length*2+y)/2 = x*2^bs.length + y/2 := by omega
    have t : (x*2^bs.length*2+y).testBit 0 = y.testBit 0 := by
      rw [Nat.testBit_zero,Nat.testBit_zero];congr 2;omega
    rw [e,t,ih _ (by omega),Nat.add_assoc]

def Beam (p : Pack X) (f : X → Nat) (M V : Nat) :=
  ∃ bs : List Nat, bs.length = p.bits ∧ energy bs = V ∧
    (∀ a ∈ bs, a ≤ M) ∧ ∀ x, countBits bs (p.put x) = f x

theorem Beam.pair (h : Beam p f M V) (k : Beam q g M U) :
    Beam (p.pair q) (fun x => f x.1+g x.2) M (V+U) := by
  obtain ⟨a,la,va,ca,ea⟩ := h
  obtain ⟨b,lb,vb,cb,eb⟩ := k
  refine ⟨b++a,by simp [la,lb,Pack.pair,Nat.add_comm],by rw [joinEnergy,va,vb,Nat.add_comm],?_,?_⟩
  · intro i hi;exact (List.mem_append.mp hi).elim (cb i) (ca i)
  · intro x
    have e := joinBits b a (p.put x.1) (q.put x.2) (by rw [lb];exact q.bound _)
    rw [lb,ea,eb] at e
    exact e

theorem Beam.bit {w : Nat} (h : w≤M) :
    Beam Pack.bit (fun x => if x then w else 0) M (w^2) := by
  refine ⟨[w],rfl,by simp [energy],by simpa,?_⟩
  intro x;cases x <;> simp [countBits,Pack.bit,Nat.testBit_zero]

theorem Beam.zero (p : Pack X) (M : Nat) : Beam p (fun _ => 0) M 0 := by
  have z (n x : Nat) : energy (List.replicate n 0) = 0 ∧ countBits (List.replicate n 0) x = 0 := by
    induction n generalizing x with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih => simp [List.replicate_succ,energy,countBits,(ih 0).1,(ih (x/2)).2]
  exact ⟨_,List.length_replicate,(z _ 0).1,by simp,fun x => (z _ _).2⟩
#print axioms Beam.pair
end Merge.Pack
end


section
namespace EntryClock.Forest
open Lean.Grind Merge Merge.Pack
variable {K : Type} [Ring K] {t s k M V : Nat}

def Weighted (r : Forest K t s k) (M V : Nat) := Beam r.pack r.w M V

theorem doubled {r : Forest K t s (k+1)} (h : r.Weighted M V) :
    r.double.Weighted M (2*V) := by
  obtain ⟨bs,a,b,c,d⟩ := Beam.pair h h
  exact ⟨bs,a,by rw [b];omega,c,fun x => (d x.swap).trans (Nat.add_comm _ _)⟩

theorem forked {r : Forest K t s 0} (h : r.Weighted M V)
    {u : K} (e : u+u=1) (b : Bool) (lim : 2*t≤M) :
    (r.branch e b).Weighted M (if b then (2*t)^2 else V) := by
  cases b
  · have a := Beam.pair (Beam.zero Pack.bit M) h
    simp only [Nat.zero_add] at a
    exact a
  · have a := Beam.pair (Beam.bit lim) (Beam.zero r.pack M)
    simp only [Nat.add_zero] at a
    exact a

theorem transport {t' s' : Nat} {r : Forest K t s k} {r' : Forest K t' s' k}
    (h : r.Weighted M V) (ht : t=t') (hs : s=s') (e : HEq r' r) :
    r'.Weighted M V := by
  subst t' s';rw [eq_of_heq e];exact h

theorem weighted {u : K} (e : u+u=1) (low : Nat → Bool) (m : Nat) (lim : 2^m ≤ M) :
    (tree e low m).Weighted M (2^(8*m-6*lastLow low m)) := by
  induction m with
  | zero =>
    have a := Beam.bit (show 1≤M by simpa using lim)
    change Beam Pack.bit Bool.toNat M 1
    have h : Bool.toNat = (fun x : Bool => if x then 1 else 0) := by funext x;cases x <;> rfl
    rw [h];exact a
  | succ m ih =>
    have l : 2^m≤M := Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) lim
    have a := forked (doubled (doubled (doubled (doubled (doubled (doubled (doubled
      (doubled (ih l))))))))) e (low (m+1)) (by rwa [← Nat.pow_succ'])
    simp only [← Nat.mul_assoc] at a
    have u : (if low (m+1) then (2*2^m)^2 else 256*2^(8*m-6*lastLow low m)) =
        2^(8*(m+1)-6*lastLow low (m+1)) := by
      rw [lastLow]
      have := height m low
      split
      · rw [← Nat.pow_succ',← Nat.pow_mul];congr 1;omega
      · rw [show 256=2^8 by decide,← Nat.pow_add];congr 1;omega
    rw [tree,← u]
    refine transport a (by rw [Nat.pow_succ,Nat.mul_comm]) (by omega) ?_
    exact HEq.trans (back _ _) (HEq.trans (back _ _) (back _ _))
#print axioms weighted
end EntryClock.Forest

namespace Merge.Pack
open EntryClock.Wiring
variable {X : Type} {p : Pack X} {f : X → Nat} {M V : Nat}

def tally : (n : Nat) → (Fin n → Nat) → Nat
  | 0,_ => 0
  | n+1,w => tally n (fun i => w i.succ) + w 0

theorem tally_total (w : Nat → Nat) (n : Nat) :
    tally n (fun i => w i) = total w n := by
  have e (w : Nat → Nat) (j : Nat) : total (fun i => w (i+1)) j + w 0 = total w (j+1) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [total,Nat.add_right_comm,ih];rfl
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [tally,← e w]
    exact congrArg (· + w 0) (ih (fun i => w (i+1)))

theorem Beam.vector (h : Beam p f M V) (n : Nat) :
    Beam (p.vector n) (fun x => tally n (fun i => f (x i))) M (n*V) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    exact Beam.zero _ _
  | succ n ih =>
    obtain ⟨bs,a,b,c,d⟩ := Beam.pair ih h
    rw [Nat.succ_mul]
    exact ⟨bs,a,b,c,fun x => d (fun i => x i.succ,x 0)⟩

theorem tally_add (n : Nat) (f g : Fin n → Nat) :
    tally n (fun i => f i+g i) = tally n f + tally n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally,tally,tally]
    have h := ih (fun i => f i.succ) (fun i => g i.succ)
    rw [h];omega
end Merge.Pack

namespace EntryClock.Wiring
open Lean.Grind Merge Merge.Pack
variable {K : Type} [CommRing K] {m : Nat}
  (r : Forest K (2^m) (8*m+8) 8) (u g : Nat)

theorem physicalBeam {V : Nat} (h : r.Weighted (2^(16*m)) V) :
    Beam (codec r u g) (fun t => mass r u g (get r u g
       ⟨(codec r u g).put t,(codec r u g).bound t⟩))
       (2^(16*m)) (u*((2^(16*m))^2+g*V)) := by
  have a := Beam.pair (Beam.zero Pack.bit _) h
  simp only [Nat.zero_add] at a
  have b := Beam.vector (Beam.pair (Beam.bit (Nat.le_refl _)) (Beam.vector a g)) u
  obtain ⟨bs,l,v,c,d⟩ := b
  refine ⟨bs,l,v,c,fun t => ?_⟩
  refine (d t).trans ?_
  simp only [mass,get,(codec r u g).left]
  rw [← tally_total,← tally_total]
  simp only [Fin.isLt,dite_true]
  rw [tally_add]
  congr 1
  apply congrArg (tally u)
  funext i
  rw [← tally_total]
  simp only [Fin.isLt,and_self,dite_true]
#print axioms physicalBeam
end EntryClock.Wiring

namespace EntryClock.Wiring
open Lean.Grind PhaseClock
variable {K : Type} [CommRing K] {m : Nat} {a : K} (e : a+a=1) (low : Nat → Bool)
local notation "F" => Forest.tree e low m
local notation "CellType" => Cells (Forest.X F)

def ordinal (m u g : Nat) := u*2^(56*m)+g

theorem pairedPage (g w home b : Nat) (fit : w ≤ g) (hp : 0 < b)
    (l : 10 ≤ m) (small : b < 2^(8*m+8))
    (R : Defect CellType K) (x y : Data CellType K) :
    let base := fun i => w*(home*2^(2*b+64*m)+i)
    let p := Phases.paired a e g w fit base
    let h := Phases.stable a e g w fit base
    let f := many F (2^(2*b)) (2^(56*m)) (ordinal m)
    let L : Halving (Data CellType K) := bank (bank (halves a e))
    let ρ := fun q : Plan => tapeRep (K:=K) (I:=CellType) (J:=q.Count)
    (f.home p h R l b small).page L ρ (Forest.plans m b low l hp) 0 (x,y) =
      (x,y+f.product p x) :=
  generatedPage e low (ordinal m) _ _ R l b small _ _ hp x y

#print axioms pairedPage
end EntryClock.Wiring

namespace EntryClock.Wiring
open PhaseClock Lean.Grind
variable {K : Type} [CommRing K] {m : Nat} (r : Forest K (2^m) (8*m+8) 8)
  (u g : Nat) (idx : Nat → Nat → Nat) (p : Phases K)

def pull (x : Data (Cells r.X) K) : Data (Addr r u g) K := fun i => x (get r u g i)
def extend (x : Data (Addr r u g) K) : Data (Cells r.X) K := fun t => x (put r u g t)

theorem retract (x : Data (Addr r u g) K) : pull r u g (extend r u g x) = x :=
  funext fun i => congrArg x (put_get r u g i)

theorem pullOpen (a : Nat) (x : Data (Cells r.X) K) :
    (physical r u g idx).opening a (pull r u g x) =
    pull r u g ((many r u g idx).opening a x) := by
  funext i
  simp only [opening,pull,clear]
  rfl

theorem pullGuard (a b : Nat) (x : Data (Cells r.X) K) :
    (physical r u g idx).factor p a b (pull r u g x) =
    pull r u g ((many r u g idx).factor p a b x) := by
  funext i
  cases ht : ((physical r u g idx).slot a b).hit i with
  | false =>
    have v : ((many r u g idx).slot a b).hit (get r u g i) = false := ht
    simp only [pull,factor,v,ht,Bool.false_eq_true,ite_false]
  | true =>
    have v : ((many r u g idx).slot a b).hit (get r u g i) = true := ht
    simp only [pull,factor,v,ht,ite_true,replace r u g idx i a b ht]
    rfl

theorem transport {A B : Type} (f : A → B) (s : A → Nat → A) (t : B → Nat → B)
    (init : A) (ns : List Nat) (eq : ∀ x a, t (f x) a = f (s x a)) :
    ns.foldl t (f init) = f (ns.foldl s init) := by
  induction ns generalizing init with
  | nil => rfl
  | cons a ns ih => rw [List.foldl_cons,List.foldl_cons,eq,ih]

theorem pullProduct (x : Data (Cells r.X) K) :
    (physical r u g idx).product p (pull r u g x) =
    pull r u g ((many r u g idx).product p x) := by
  unfold product
  apply transport
  intro y a
  rw [pullOpen]
  exact congrArg (fun z => pull r u g y + z) (transport (pull r u g)
    (fun t b => (many r u g idx).factor p a b t) (fun t b => (physical r u g idx).factor p a b t)
    _ _ (fun t b => pullGuard r u g idx p a b t))

theorem physicalPage (h : p.Stable) (R : Defect (Addr r u g) K)
    (l : 10 ≤ m) (b : Nat) (small : b < 2^(8*m+8))
    {A : Plan → Type} [∀ q, Ring (A q)] (L : Halving (Data (Addr r u g) K))
    (ρ : ∀ q : Plan, Rep (A q) (q.Count → Data (Addr r u g) K))
    (ps : List Plan) (B : Nat) (wt : ∀ y, r.w y ≤ B)
    (cap : ∃ q ∈ ps, u * 2^(16*m) + u * (g*B) ≤ q.D)
    (x y : Data (Addr r u g) K) :
    ((physical r u g idx).home p h R l b small).page L ρ ps 0 (x,y) =
      (x,y+pull r u g ((many r u g idx).product p (extend r u g x))) := by
  obtain ⟨q,e,c⟩ := cap
  have bound (t : Addr r u g) : ∃ q ∈ ps, mass r u g (get r u g t) ≤ q.D :=
    ⟨q,e,Nat.le_trans (bounded r u g B wt _) c⟩
  rw [Wiring.page _ _ _ _ _ _ _ L ρ _ (physicalScore r u g idx) ps bound,
      ← pullProduct,retract]

#print axioms pullProduct
#print axioms physicalPage
end EntryClock.Wiring

namespace EntryClock.Wiring
open Lean.Grind PhaseClock
variable {K : Type} [CommRing K] {m : Nat} {a : K} (e : a+a=1) (low : Nat → Bool)
local notation "F" => Forest.tree e low m
local notation "G" => 2^(56*m)

theorem packedPaired (g w home b : Nat) (fit : w ≤ g) (hp : 0 < b)
    (l : 10 ≤ m) (small : b < 2^(8*m+8))
    (R : Defect (Addr F (2^(2*b)) G) K) (x y : Data (Addr F (2^(2*b)) G) K) :
    let base := fun i => w*(home*2^(2*b+64*m)+i)
    let p := Phases.paired a e g w fit base
    let h := Phases.stable a e g w fit base
    let f := physical F (2^(2*b)) G (ordinal m)
    let L : Halving (Data (Addr F (2^(2*b)) G) K) := bank (bank (halves a e))
    let ρ := fun q : Plan => tapeRep (K:=K) (I:=Addr F (2^(2*b)) G) (J:=q.Count)
    (f.home p h R l b small).page L ρ (Forest.plans m b low l hp) 0 (x,y) =
      (x,y+pull F (2^(2*b)) G ((many F (2^(2*b)) G (ordinal m)).product p (extend F (2^(2*b)) G x))) :=
  physicalPage F (2^(2*b)) G (ordinal m) _ _ R l b small _ _ _ _
    (Forest.ceiling e low m) (Forest.paidCap m b low l hp) x y

#print axioms packedPaired
end EntryClock.Wiring

namespace EntryClock.Wiring
open PhaseClock Lean.Grind Merge
variable {K : Type} [CommRing K] {m : Nat} (r : Forest K (2^m) (8*m+8) 8)
    (u g : Nat)

def tape : Pack (Bool × Addr r u g) :=
  Pack.bit.pair {
    bits := (codec r u g).bits
    put := Fin.val
    get := fun i => ⟨i % 2^(codec r u g).bits,Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    bound := Fin.isLt
    left := fun i => Fin.ext (Nat.mod_eq_of_lt i.isLt)
    right := fun _ h => Nat.mod_eq_of_lt h }

abbrev PageAddr := Fin (2^(tape r u g).bits)

theorem tapeWidth : (tape r u g).bits = 1 + u*(1+g*(1+r.pack.bits)) :=
  congrArg (1+·) (width r u g)

def pageAddress (flag : Bool) (i : Addr r u g) : PageAddr r u g :=
  ⟨(tape r u g).put (flag,i),(tape r u g).bound _⟩

def splitTape (x : Data (PageAddr r u g) K) : Data (Addr r u g) K × Data (Addr r u g) K :=
  (fun i => x (pageAddress r u g false i),fun i => x (pageAddress r u g true i))

def joinTape (t : Data (Addr r u g) K × Data (Addr r u g) K) : Data (PageAddr r u g) K :=
  fun i =>
    let a := (tape r u g).get i
    (if a.1 then t.2 else t.1) a.2

theorem split_join (t : Data (Addr r u g) K × Data (Addr r u g) K) :
    splitTape r u g (joinTape r u g t) = t := by
  simp only [splitTape,joinTape,pageAddress,(tape r u g).left,ite_true,Bool.false_eq_true,ite_false]

theorem join_split (x : Data (PageAddr r u g) K) :
    joinTape r u g (splitTape r u g x) = x := by
  funext i
  have e := (tape r u g).right i i.isLt
  simp only [joinTape,splitTape]
  cases h : (tape r u g).get i with
  | mk f a =>
    rw [h] at e
    cases f <;> exact congrArg x (Fin.ext e)

theorem scatter (x : Data (PageAddr r u g) K) (y : Data (Addr r u g) K) :
    let v := splitTape r u g x
    joinTape r u g (v.1,v.2+y) = x + joinTape r u g (0,y) := by
  intro v
  have a : joinTape r u g (v.1,v.2+y) =
      joinTape r u g v + joinTape r u g (0,y) := by
    funext i d
    change _ = joinTape r u g v i d + joinTape r u g (0,y) i d
    simp only [joinTape]
    split
    · rfl
    · exact (Semiring.add_zero _).symm
  exact a.trans (congrArg (· + joinTape r u g (0,y)) (join_split r u g x))
end EntryClock.Wiring

namespace EntryClock.Wiring
open PhaseClock Lean.Grind
variable {K : Type} [CommRing K] {m : Nat} {a : K} (e : a+a=1) (low : Nat → Bool)
variable (g w home b : Nat)
local notation "F" => Forest.tree e low m
local notation "U" => 2^(2*b)
local notation "G" => 2^(56*m)

theorem packedTape (fit : w ≤ g) (hp : 0 < b) (l : 10 ≤ m) (small : b < 2^(8*m+8))
    (R : Defect (Addr F U G) K) (x : Data (PageAddr F U G) K) :
    let base := fun i => w*(home*2^(2*b+64*m)+i)
    let p := Phases.paired a e g w fit base
    let h := Phases.stable a e g w fit base
    let f := physical F U G (ordinal m)
    let L : Halving (Data (Addr F U G) K) := bank (bank (halves a e))
    let ρ := fun q : Plan => tapeRep (K:=K) (I:=Addr F U G) (J:=q.Count)
    let v := splitTape F U G x
    joinTape F U G ((f.home p h R l b small).page L ρ (Forest.plans m b low l hp) 0 v) =
      x + joinTape F U G (0,pull F U G ((many F U G (ordinal m)).product p (extend F U G v.1))) := by
  intro base p h f L ρ v
  exact (congrArg (joinTape F U G)
    (packedPaired e low g w home b fit hp l small R v.1 v.2)).trans (scatter F U G x _)


theorem tapeBound (r : Forest K (2^m) (8*m+8) 8) (b : Nat) (pos : 0 < m) :
    (tape r (2^(2*b)) (2^(56*m))).bits ≤ 3 * 2^(2*b+64*m) := by
  have h : 1+r.pack.bits ≤ 2*2^(8*m) := by
    have room := r.room
    simp only [show 8*m+8-8=8*m by omega,show (8:Nat) ≠ 0 by decide,ite_false] at room
    omega
  have i := Nat.mul_le_mul_left (2^(56*m)) h
  rw [Nat.mul_left_comm _ 2,← Nat.pow_add,show 56*m+8*m=64*m by omega] at i
  have d : 2 ≤ 2^(64*m) := Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) (by omega)
  have j : (1+(1+2^(56*m)*(1+r.pack.bits))) ≤ 3*2^(64*m) := by omega
  have k := Nat.mul_le_mul_left (2^(2*b)) j
  rw [Nat.mul_add _ 1,Nat.mul_one,Nat.mul_left_comm _ 3,← Nat.pow_add] at k
  rw [tapeWidth]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.pow_pos (by decide)) _) k

#print axioms split_join
#print axioms join_split
#print axioms tapeBound
#print axioms packedTape
end EntryClock.Wiring

namespace Merge.Pack
variable {x y a b d s : Nat}

def Edit (x y s d a b : Nat) := ∃ h l, l < 2^s ∧
  x = (h*2^d + a)*2^s + l ∧ y = (h*2^d + b)*2^s + l

def readAt (x s d : Nat) := x / 2^s % 2^d
def writeAt (x s d b : Nat) := ((x / 2^s / 2^d)*2^d + b)*2^s + x % 2^s

namespace Edit
theorem atZero (a b d : Nat) : Edit a b 0 d a b :=
  ⟨0,0,by decide,by simp,by simp⟩

theorem readWrite (e : Edit x y s d a b) (h : a < 2^d) :
    readAt x s d = a ∧ writeAt x s d b = y := by
  obtain ⟨j,l,p,rfl,rfl⟩ := e
  simp only [readAt,writeAt,Port.div_at _ p,Port.mod_at _ p,Port.div_at _ h,
    Port.mod_at _ h,and_self]

theorem suffix (e : Edit x y s d a b) (w c : Nat) (h : c < 2^w) :
    Edit (x*2^w+c) (y*2^w+c) (s+w) d a b := by
  obtain ⟨j,l,p,rfl,rfl⟩ := e
  refine ⟨j,l*2^w+c,?_,?_,?_⟩
  · rw [Nat.pow_add];exact Port.below p h
  all_goals rw [Nat.add_mul,Nat.mul_assoc,Nat.add_assoc,Nat.pow_add]

theorem above (e : Edit x y s d a b) (w c : Nat) (h : s+d ≤ w) :
    Edit (c*2^w+x) (c*2^w+y) s d a b := by
  obtain ⟨j,l,p,rfl,rfl⟩ := e
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨c*2^k+j,l,p,?_,?_⟩
  all_goals
    rw [show s+d+k=k+d+s by omega,Nat.pow_add,Nat.pow_add]
    simp only [Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]
end Edit

variable {X : Type} (c : Pack X)
theorem focus {n : Nat} (f g : Fin n → X) (i : Fin n)
    (same : ∀ k, k ≠ i → f k = g k) (e : Edit (c.put (f i)) (c.put (g i)) s d a b)
    (bound : s+d ≤ c.bits) :
    Edit ((c.vector n).put f) ((c.vector n).put g) (i.val*c.bits+s) d a b := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [vector,pair]
    cases i using Fin.cases with
    | zero =>
      have k : (fun j : Fin n => f j.succ) = fun j => g j.succ :=
        funext fun j => same _ (Fin.succ_ne_zero j)
      rw [k]
      simp only [Fin.val_zero,Nat.zero_mul,Nat.zero_add]
      exact e.above _ _ bound
    | succ i =>
      have t := ih (fun j => f j.succ) (fun j => g j.succ) i
        (fun k h => same _ (by simpa using h)) e
      rw [same 0 (Ne.symm (Fin.succ_ne_zero i)),Fin.val_succ,Nat.succ_mul,Nat.add_right_comm]
      exact t.suffix _ _ (c.bound _)

#print axioms focus
end Merge.Pack

namespace EntryClock.Wiring
open PhaseClock Lean.Grind Merge Merge.Pack
variable {K : Type} [CommRing K] {m : Nat} (r : Forest K (2^m) (8*m+8) 8)
  (u g : Nat) (idx : Nat → Nat → Nat)

def flag := Pack.bit.pair r.pack
def group := Pack.bit.pair ((flag r).vector g)
def upperOff (a : Nat) := a*(group r g).bits + ((flag r).vector g).bits
def guardOff (a b : Nat) := a*(group r g).bits + b*(flag r).bits
def row (t : Cells r.X) (a : Fin u) := (t.upper a,fun b : Fin g => t.guard a b)

theorem upperEdit (a : Fin u) (t : Cells r.X) :
    Edit (put r u g t).val (put r u g ((many r u g idx).src a t)).val
      (upperOff r g a) 1 (t.upper a).toNat 0 := by
  refine (group r g).focus (row r u g t) (row r u g ((many r u g idx).src a t))
    a ?_ ?_ ?_
  · intro k ne
    have bad : k.val ≠ a.val := fun e => ne (Fin.ext e)
    simp [row,many,bad]
  · simp only [row,many,ite_true]
    simpa only [Nat.zero_add] using! (Edit.atZero (t.upper a).toNat 0 1).suffix _ _ (((flag r).vector g).bound (fun j => t.guard a j))
  · change _ ≤ 1 + _
    omega

theorem guardEdit (a : Fin u) (b : Fin g) (t : Cells r.X) (z : r.X) :
    Edit (put r u g t).val (put r u g (((many r u g idx).slot a b).src t z)).val
      (guardOff r g a b) (flag r).bits ((flag r).put (t.guard a b)) (r.pack.put z) := by
  let next := ((many r u g idx).slot a b).src t z
  refine (group r g).focus (row r u g t) (row r u g next) a ?_ ?_ ?_
  · intro k ne
    have bad : k.val ≠ a.val := fun e => ne (Fin.ext e)
    simp [row,next,many,bad]
  · have e : Edit ((flag r).put (t.guard a b)) ((flag r).put (next.guard a b))
        0 (flag r).bits ((flag r).put (t.guard a b)) (r.pack.put z) := by
      simp only [next,many,and_self,ite_true]
      have zero : (flag r).put (false,z) = r.pack.put z := by simp [flag,Pack.pair,Pack.bit]
      rw [zero];exact Edit.atZero _ _ _
    have edit := (flag r).focus (fun j : Fin g => t.guard a j) (fun j => next.guard a j)
      b (by intro j ne;have bad : j.val ≠ b.val := fun e => ne (Fin.ext e)
            simp [next,many,bad]) e (by omega)
    exact edit.above ((flag r).vector g).bits (t.upper a).toNat
      (by dsimp only [Nat.add_zero];rw [Pack.width,← Nat.succ_mul];exact Nat.mul_le_mul_right _ b.isLt)
  · change _ ≤ 1 + ((flag r).vector g).bits
    rw [Pack.width,← Nat.succ_mul]
    exact Nat.le_trans (Nat.mul_le_mul_right _ b.isLt) (Nat.le_add_left ..)

theorem upperAddress (a : Fin u) (i : Addr r u g) :
    readAt i (upperOff r g a) 1 = ((physical r u g idx).hit a i).toNat ∧
    writeAt i (upperOff r g a) 1 0 = ((physical r u g idx).src a i).val := by
  have e := upperEdit r u g idx a (get r u g i)
  rw [put_get] at e
  have h : (physical r u g idx).hit a i = (get r u g i).upper a := by
    simp [physical,many,a.isLt]
  rw [h]
  exact e.readWrite (Pack.bit.bound _)

theorem guardAddress (a : Fin u) (b : Fin g) (i : Addr r u g) (z : r.X) :
    let s := (physical r u g idx).slot a b
    readAt i (guardOff r g a b) (1+r.pack.bits) =
      (s.hit i).toNat * 2^r.pack.bits + r.pack.put (s.dst i) ∧
    writeAt i (guardOff r g a b) (1+r.pack.bits) (r.pack.put z) = (s.src i z).val := by
  intro s
  have e := guardEdit r u g idx a b (get r u g i) z
  rw [put_get] at e
  have h : s.hit i = ((get r u g i).guard a b).1 := by
    simp [s,physical,many,a.isLt,b.isLt]
  rw [h]
  exact e.readWrite ((flag r).bound _)

#print axioms upperAddress
#print axioms guardAddress
end EntryClock.Wiring

namespace Merge.Pack
theorem chunks {a b s : Nat} (x y : Nat) (ha : a<2^s) (hb : b<2^s) :
    (x*2^s+a) ^^^ (y*2^s+b) = (x ^^^ y)*2^s + (a ^^^ b) := by
  have e := Nat.mod_add_div ((x*2^s+a) ^^^ (y*2^s+b)) (2^s)
  rw [Nat.xor_mod_two_pow,Port.mod_at _ ha,Port.mod_at _ hb,← Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_xor_distrib,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
      Port.div_at _ ha,Port.div_at _ hb,Nat.mul_comm,Nat.add_comm] at e
  exact e.symm

theorem Edit.xor {a b s d x y : Nat} (e : Edit x y s d a b) (ha : a<2^d) (hb : b<2^d) :
    x ^^^ ((a ^^^ b)*2^s) = y := by
  obtain ⟨j,l,r,rfl,rfl⟩ := e
  have eq := chunks (j*2^d+a) (j*2^d+b) r r
  rw [chunks j j ha hb,Nat.xor_self,Nat.xor_self,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at eq
  rw [← eq,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
end Merge.Pack

namespace EntryClock.Wiring
open PhaseClock Lean.Grind Merge
variable {K : Type} [CommRing K] {m : Nat} (r : Forest K (2^m) (8*m+8) 8) (u g : Nat)
    (idx : Nat → Nat → Nat)

theorem upMove (a : Fin u) (i : Addr r u g) (h : (physical r u g idx).hit a i) :
    i.val ^^^ 2^(upperOff r g a) = ((physical r u g idx).src a i).val := by
  have e := upperEdit r u g idx a (get r u g i)
  rw [put_get] at e
  have t : (get r u g i).upper a = true := by simpa [physical,many,a.isLt] using h
  rw [t] at e
  simpa using! e.xor (by decide) (by decide)

theorem guardMove (a : Fin u) (b : Fin g) (i : Addr r u g) (z : r.X)
    (h : ((physical r u g idx).slot a b).hit i) :
    let q := (physical r u g idx).slot a b
    i.val ^^^ (( (2^r.pack.bits + r.pack.put (q.dst i)) ^^^ r.pack.put z)*2^(guardOff r g a b)) =
      (q.src i z).val := by
  have e := guardEdit r u g idx a b (get r u g i) z
  rw [put_get] at e
  have t : ((get r u g i).guard a b).1 = true := by
    simpa [physical,many,a.isLt,b.isLt] using h
  have low : r.pack.put z < 2^(flag r).bits := Nat.lt_of_lt_of_le (r.pack.bound _) <|
    Nat.pow_le_pow_right (by decide) (show r.pack.bits ≤ 1+r.pack.bits by omega)
  have x := e.xor ((flag r).bound _) low
  simp only [flag,Pack.pair,Pack.bit,t,Bool.toNat_true,Nat.one_mul] at x
  exact x
#print axioms guardMove
end EntryClock.Wiring

namespace EntryClock
open PhaseClock Lean.Grind
structure Packet (K : Type) (b : Nat) where
  mask : Nat
  weight : Fin (2^b) → K

namespace Packet
variable {K : Type} [CommRing K] {b : Nat} (v : Packet K b)
def low (b z : Nat) : Fin (2^b) := ⟨z%2^b,Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
def action (x : Data (Fin (2^b)) K) (i : Fin (2^b)) (j : Nat) :=
  v.weight i * x (low b (i.val ^^^ v.mask)) j
theorem low_val (z : Fin (2^b)) : low b z.val = z := Fin.ext (Nat.mod_eq_of_lt z.isLt)
end Packet
end EntryClock
namespace EntryClock.Wiring
open PhaseClock Lean.Grind Lean.Grind.Semiring Merge
variable {K : Type} [CommRing K] {m : Nat} (r : Forest K (2^m) (8*m+8) 8) (u g : Nat)
    (idx : Nat → Nat → Nat)
local notation "B" => Pack.bits (codec r u g)
local notation "P" => physical r u g idx

def packet : (P).Ids → Packet K (B)
  | .inl a => ⟨2^(upperOff r g a),fun i => if (P).hit a i then 1 else 0⟩
  | .inr ⟨(a,b),e⟩ =>
    let q := (P).slot a b
    let j := e.val.2
    let k := e.val.1
    ⟨((2^r.pack.bits+k) ^^^ r.pack.put (r.pack.get j))*2^(guardOff r g a b),
      fun i => if q.hit i && decide (r.pack.put (q.dst i) = k)
          then r.pack.entry r.a j (r.pack.get k) else 0⟩

variable (p : Phases K) (h : p.Stable) (R : Defect (Addr r u g) K)
    (l : 10 ≤ m) (b : Nat) (small : b < 2^(8*m+8))
theorem action (y : (P).Ids) :
    (packet r u g idx y).action = (((P).home p h R l b small).entry y).first := by
  funext x i d
  cases y with
  | inl a =>
    change (packet r u g idx (.inl a)).action x i d = (P).opening a x i d
    by_cases v : (P).hit a i = true
    · have ha : a<u := by simp [physical,many] at v;exact v.1
      simp only [Packet.action,packet,opening,ite_eq_left v,one_mul,
        upMove r u g idx ⟨a,ha⟩ i v,Packet.low_val]
    · simp only [Packet.action,packet,opening,ite_eq_right v,zero_mul];rfl
  | inr t =>
    obtain ⟨⟨a,j⟩,e⟩ := t
    let q := (P).slot a j
    change (packet r u g idx (.inr ⟨(a,j),e⟩)).action x i d = q.payload e.val.1 e.val.2 x i d
    by_cases v : (q.hit i && decide (r.pack.put (q.dst i) = e.val.1)) = true
    · have v' := Bool.and_eq_true _ _ |>.mp v
      have good : a<u ∧ j<g := by
        have w := v'.1
        simp [q,physical,many] at w
        exact w.1
      have em := guardMove r u g idx ⟨a,good.1⟩ ⟨j,good.2⟩ i (r.pack.get e.val.2) v'.1
      change i.val ^^^ (((2^r.pack.bits+r.pack.put (q.dst i)) ^^^ _)*_) = _ at em
      rw [ _root_.of_decide_eq_true v'.2] at em
      unfold q at v
      simp only [Packet.action,packet,q,Slot.payload,ite_eq_left v,em,Packet.low_val]
    · unfold q at v
      simp only [Packet.action,packet,q,Slot.payload,ite_eq_right v,zero_mul]
#print axioms action
end EntryClock.Wiring

namespace EntryClock
open PhaseClock Graph.Paths Lean.Grind
variable {V X : Type} [DecidableEq V]

theorem gatherBound (f : V → List X) (k : Nat) (pool vs : List V)
    (cap : ∀ v ∈ vs, (f v).length ≤ k) (cover : vs ⊆ pool) :
    (gather f vs).length ≤ pool.length * k := by
  induction vs generalizing pool with
  | nil => simp [gather]
  | cons v vs ih =>
    have sub : ∀ a ∈ vs, (f a).length ≤ k := fun a h => cap a (by simp [h])
    rw [gather,List.length_append]
    split
    · simp only [List.length_nil,Nat.zero_add]
      exact ih pool sub (fun _ h => cover (List.mem_cons_of_mem _ h))
    · next hn =>
      have e : v ∈ pool := cover (List.mem_cons_self ..)
      have h := ih (pool.erase v) sub (by
        intro x hx
        have ne : x ≠ v := by rintro rfl;contradiction
        exact (List.mem_erase_of_ne ne).mpr (cover (List.mem_cons_of_mem _ hx)))
      have ep : pool.length = (pool.erase v).length + 1 := by
        rw [List.length_erase_of_mem e]
        have := List.length_pos_of_mem e
        omega
      rw [ep,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add h (cap v (List.mem_cons_self ..))

#print axioms gatherBound
end EntryClock

namespace EntryClock.Menu
open PhaseClock Graph.Paths Lean.Grind
variable {V W A : Type} [Add W] [Zero W] [Neg W] [Ring A]
  {C : Nat → W → Prop} {q : Nat} (m : Menu V W C q) (L : Laws W) (r : Rep A W)
def slots : Node V W C q → Nat
  | .choose b es => es.length + b.toNat
  | .need .. => 3

theorem nextBound (t : Nat) (s : State V) (k : Nat) (p : 1 ≤ k)
    (h : ∀ v, slots (m.node v) ≤ k) : (m.next L r t s).length ≤ k := by
  obtain ⟨_|v,b,l⟩ := s
  · simp only [next];split <;> simp [p]
  have a := h v
  simp only [next];split
  · cases e : m.node v with
    | choose d es => cases d <;> simp [moves,e,slots] at a ⊢ <;> omega
    | need u w => simp [moves,e,slots] at a ⊢;split <;> simp <;> omega
  · simp

#print axioms nextBound
end EntryClock.Menu

namespace EntryClock
open PhaseClock Graph.Paths Lean.Grind
variable {V A W : Type} [DecidableEq V] [Ring A] [Add W] [Zero W] [Neg W]
    {q : Nat} {r : Rep A W} (m : Machine A V W q r)

theorem gatherMem {X : Type} (f : V → List X) (vs : List V) (x : X)
    (h : x ∈ gather f vs) : ∃ v ∈ vs, x ∈ f v := by
  induction vs with
  | nil => simp [gather] at h
  | cons v vs ih =>
    rw [gather,List.mem_append] at h
    rcases h with h|h
    · exact ⟨v,List.mem_cons_self ..,by split at h <;> simp_all⟩
    · obtain ⟨w,a,b⟩ := ih h
      exact ⟨w,List.mem_cons_of_mem _ a,b⟩

omit [Neg W] in
theorem Machine.front (z : V) (t : Nat) :
    m.edges z t = gather (m.out t) (layer [(z,1)] (m.edges z) t) := by
  cases t with
  | zero => simp [Machine.edges,gather,layer]
  | succ t => rfl

omit [Neg W] in
theorem Machine.cover (z : V) (P : Nat → V → Prop) (hz : P 0 z)
    (step : ∀ t v, P t v → ∀ e ∈ m.next t v, P (t+1) e.1)
    (t : Nat) (v : V) (hv : v ∈ layer [(z,1)] (m.edges z) t) : P t v := by
  induction t generalizing v with
  | zero => simp [layer] at hv;exact hv.symm ▸ hz
  | succ t ih =>
    obtain ⟨e,a,rfl⟩ := List.mem_map.mp hv
    rw [m.front] at a
    obtain ⟨u,b,c⟩ := gatherMem _ _ _ a
    obtain ⟨f,d,rfl⟩ := List.mem_map.mp c
    exact step t u (ih u b) f d

#print axioms Machine.cover
end EntryClock

namespace EntryClock.Menu
open Lean.Grind PhaseClock Graph.Paths
variable {V W A : Type} [Add W] [Zero W] [Neg W] [Ring A]
  {C : Nat → W → Prop} {q : Nat} (m : Menu V W C q) (L : Laws W) (r : Rep A W)

def span (t : Nat) (s : State V) : Prop :=
  -(t:Int) ≤ s.2.1 ∧ s.2.1 ≤ t ∧ s.2.2 ∈ ([0,1,-1] : List Int)

theorem shift (t : Nat) (s : State V) (h : span t s)
    (e : State V × A) (a : e ∈ m.next L r t s) : span (t+1) e.1 := by
  obtain ⟨_|v,b,l⟩ := s
  · simp only [next] at a;split at a <;> simp at a
    subst e;simp [span] <;> omega
  simp only [next] at a;split at a
  · cases c : m.node v with
    | choose d es =>
      cases d <;> simp [c,moves] at a
      · obtain ⟨_,_,_,rfl⟩ := a;simp [span] <;> omega
      · rcases a with rfl|⟨_,_,_,rfl⟩ <;> simp [span] <;> omega
    | need u w =>
      simp only [span] at h
      by_cases hb : b = 0 <;> simp [c,moves,hb] at a
      · rcases a with rfl|rfl|rfl <;> simp [span] <;> omega
      · rcases a with rfl|rfl <;> simp [span] <;> omega
  · simp at a

#print axioms shift
end EntryClock.Menu

namespace EntryClock.Menu
open Lean.Grind PhaseClock Graph.Paths
variable {V W A : Type} [Add W] [Zero W] [Neg W] [Ring A]
  {C : Nat → W → Prop} {q : Nat} (m : Menu V W C q) (L : Laws W) (r : Rep A W)

def pool (t : Nat) (vs : List (Option V)) : List (State V) :=
  vs.flatMap fun v => (List.range (2*t+1)).flatMap fun (i : Nat) =>
    ([0,1,-1] : List Int).map fun l => (v,(i:Int)-t,l)

theorem poolSize (t : Nat) (vs : List (Option V)) :
    (pool t vs).length = vs.length * ((2*t+1)*3) := by
  have aux (v : Option V) (xs : List Nat) :
      (xs.flatMap fun (i : Nat) => ([0,1,-1] : List Int).map fun l => (v,(i:Int)-t,l)).length =
        xs.length * 3 := by
    induction xs <;> simp_all [Nat.succ_mul] <;> omega
  induction vs with
  | nil => simp [pool]
  | cons v vs ih =>
    unfold pool at *
    rw [List.flatMap_cons,List.length_append,aux,List.length_range,ih,List.length_cons,
        Nat.succ_mul vs.length,Nat.add_comm]

theorem inPool (t : Nat) (vs : List (Option V)) (s : State V) (h : span t s)
    (a : s.1 ∈ vs) : s ∈ pool t vs := by
  obtain ⟨v,b,l⟩ := s
  simp only [span] at h
  refine List.mem_flatMap.mpr ⟨v,a,List.mem_flatMap.mpr
    ⟨(b+t).toNat,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨l,h.2.2,?_⟩⟩⟩
  simp only [Prod.mk.injEq];exact ⟨trivial,by omega,trivial⟩

theorem emitted [DecidableEq V] (t : Nat) (z : V) (k : Nat) (p : 1 ≤ k)
    (vs : List (Option V)) (cap : ∀ v, slots (m.node v) ≤ k)
    (seen : ∀ s ∈ layer [((some z,0,0),1)] ((m.machine L r).edges (some z,0,0)) t,
       s.1 ∈ vs) :
    ((m.machine L r).edges (some z,0,0) t).length ≤ vs.length * ((2*t+1)*3) * k := by
  rw [Machine.front, ← poolSize]
  apply gatherBound
  · intro v _
    rw [Machine.out,List.length_map]
    exact m.nextBound L r t v k p cap
  · intro s a
    exact inPool t vs s ((m.machine L r).cover (some z,0,0) span
      (by simp [span]) (m.shift L r) t s a) (seen s a)

#print axioms emitted
end EntryClock.Menu

namespace EntryClock
open PhaseClock PhaseClock.Plan
variable {V I W : Type} [Add W] [Zero W] [Neg W]

theorem smallFlat {X Y : Type} (xs : List X) (f : X → List Y) (n : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ n) : (xs.flatMap f).length ≤ xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun y a => h y (List.mem_cons_of_mem _ a)))
      (h x (List.mem_cons_self ..))

theorem Program.cap (P : Program V I W) (q : Plan) (L : Halving W) (k : Nat)
    (hs : 3 ≤ k) (h : ∀ v, (P.opts v).length < k) (s : PC V I) :
    Menu.slots ((P.compile q L).node s) ≤ k := by
  obtain ⟨v,p⟩ := s
  have a := h v
  have e : Menu.slots (P.choose q L v) ≤ k := by
    cases d : P.done v <;> simp [choose,d,Menu.slots] <;> omega
  change Menu.slots (P.node q L (v,p)) ≤ k
  cases p with
  | none => exact e
  | some i =>
    obtain ⟨i,t⟩ := i
    rw [node];split
    · exact e
    · simp [Menu.slots];omega
    · exact hs

namespace Home
variable (H : Home I W)

theorem choiceCap (a : Nat) (h : ∀ u g, (H.endpoints u g).length ≤ a) (s : Position) :
    (H.choices s).length ≤ H.uppers + H.guards*a := by
  unfold choices
  rw [List.length_append,List.length_map,List.length_range']
  apply Nat.add_le_add (Nat.sub_le ..)
  cases s.1 with
  | zero => simp
  | succ u =>
    apply Nat.le_trans (smallFlat _ _ a (by intro g _;simpa using h u g))
    rw [List.length_range']
    exact Nat.mul_le_mul_right a (Nat.sub_le ..)

theorem slotCap (q : Plan) (L : Halving W) (cut : Nat → Bool)
    (a : Nat) (h : ∀ u g, (H.endpoints u g).length ≤ a)
    (s : Program.PC (Position × Nat) I) :
    Menu.slots (((H.program q.D cut).compile q L).node s) ≤
      max 3 (H.uppers + H.guards*a + 1) := by
  apply Program.cap _ _ _ _ (Nat.le_max_left ..)
  intro v
  apply Nat.lt_of_lt_of_le _ (Nat.le_max_right ..)
  apply Nat.lt_succ_of_le
  unfold program Program.budget
  apply Nat.le_trans (smallFlat _ _ 1 (by intro i _;dsimp only;split <;> simp))
  rw [Nat.mul_one]
  exact H.choiceCap a h v.1

#print axioms slotCap
end Home
end EntryClock

namespace EntryClock.Program
open PhaseClock PhaseClock.Plan Lean.Grind
variable {V I W A : Type} [Add W] [Zero W] [Neg W] [Ring A]
  (P : Program V I W) (q : Plan) (L : Halving W)
  (r : Rep A (q.Count → W)) (vs : List V) (ids : List I)

def ok (D : Nat) (v : Option (PC V I)) : Prop :=
  match v with
  | none => True
  | some (s,p) => s ∈ vs ∧ ∀ i j, p = some (i,j) →
     i ∈ ids ∧ j ≤ (P.entry i).body.length ∧ (P.entry i).body.length < 18*D

def closed (D : Nat) := ∀ v ∈ vs, ∀ e ∈ P.opts v,
  e.2 ∈ vs ∧ e.1 ∈ ids ∧ (P.entry e.1).word.degree ≤ D

theorem chosen (h : P.closed vs ids q.D) (v : V) (a : v ∈ vs)
    (t : Nat) (ht : t < 256*q.D) (l : Int) (e : State (PC V I) × A)
    (b : e ∈ Menu.moves (bankLaws L.toLaws (I := q.Count)) r t ht l (P.choose q L v)) :
    P.ok vs ids q.D e.1.1 := by
  simp only [choose,Menu.moves,List.mem_append,List.map_map] at b
  rcases b with b|b
  · split at b <;> simp at b
    subst e;trivial
  · obtain ⟨u,d,rfl⟩ := List.mem_map.mp b
    have ⟨hx,hy,hz⟩ := h v a u d
    refine ⟨hx,?_⟩
    intro i j c
    simp only [Option.some.injEq,Prod.mk.injEq] at c
    obtain ⟨rfl,rfl⟩ := c
    have k := (P.entry u.1).word.bound
    unfold Charged at k
    rw [(P.entry u.1).starts,List.length_cons] at k
    exact ⟨hy,Nat.zero_le _,by omega⟩

#print axioms chosen

theorem progress (h : P.closed vs ids q.D) (t : Nat) (s : State (PC V I))
    (a : P.ok vs ids q.D s.1) (e : State (PC V I) × A)
    (b : e ∈ (P.compile q L).next (bankLaws L.toLaws) r t s) :
    P.ok vs ids q.D e.1.1 := by
  obtain ⟨_|⟨v,_|⟨i,j⟩⟩,bal,l⟩ := s
  · simp only [Menu.next] at b;split at b <;> simp at b
    subst e;trivial
  · simp only [Menu.next] at b;split at b
    · exact P.chosen q L r vs ids h v a.1 t (by assumption) l e b
    · contradiction
  have prev := a.2 i j rfl
  simp only [Menu.next] at b;split at b
  · next ht =>
    simp only [compile,node] at b
    cases c : (P.entry i).body.drop j with
    | nil =>
      rw [c] at b
      exact P.chosen q L r vs ids h v a.1 t ht l e b
    | cons op xs =>
      have adv : P.ok vs ids q.D (some (v,some (i,j+1))) := by
        have len := congrArg List.length c
        rw [List.length_drop,List.length_cons] at len
        refine ⟨a.1,?_⟩
        intro u k eq
        simp only [Option.some.injEq,Prod.mk.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        exact ⟨prev.1,by omega,prev.2.2⟩
      cases op with
      | ordinary f g => simp [c,Menu.moves] at b;subst e;exact adv
      | need u =>
        by_cases hb : bal = 0 <;> simp [c,Menu.moves,hb] at b
        · rcases b with rfl|rfl|rfl <;> first | exact a | exact adv
        · rcases b with rfl|rfl <;> exact a
  · contradiction

#print axioms progress

def tails (D : Nat) : List (Option (I × Nat)) :=
  none :: ids.flatMap fun i => (List.range (18*D)).map fun j => some (i,j)

def counters (D : Nat) : List (Option (PC V I)) :=
  none :: vs.flatMap fun v => (tails ids D).map fun p => some (v,p)

theorem size (D : Nat) :
    (counters vs ids D).length ≤ vs.length * (ids.length * (18*D)+1)+1 := by
  have a : (tails ids D).length ≤ ids.length * (18*D) + 1 := by
    rw [tails,List.length_cons]
    exact Nat.succ_le_succ (smallFlat _ _ _ (by intro i _;simp))
  rw [counters,List.length_cons]
  exact Nat.succ_le_succ (smallFlat _ _ _ (by intro v _;simpa using a))

theorem inside (D : Nat) (p : Option (PC V I)) (h : P.ok vs ids D p) :
    p ∈ counters vs ids D := by
  obtain _|⟨v,s⟩ := p
  · exact List.mem_cons_self ..
  refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v,h.1,List.mem_map.mpr ⟨s,?_,rfl⟩⟩)
  obtain _|⟨i,j⟩ := s
  · exact List.mem_cons_self ..
  have k := h.2 i j rfl
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,k.1,List.mem_map.mpr
    ⟨j,List.mem_range.mpr (Nat.lt_of_le_of_lt k.2.1 k.2.2),rfl⟩⟩)

theorem bounded [DecidableEq V] [DecidableEq I] (v : V) (a : v ∈ vs)
    (h : P.closed vs ids q.D) (t k : Nat) (p : 3 ≤ k)
    (cap : ∀ w, Menu.slots ((P.compile q L).node w) ≤ k) :
    (((P.compile q L).machine (bankLaws L.toLaws) r).edges (some (v,none),0,0) t).length ≤
    (vs.length * (ids.length * (18*q.D)+1)+1) * ((2*t+1)*3) * k := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right k (Nat.mul_le_mul_right _ (size vs ids q.D)))
  apply Menu.emitted _ _ _ _ _ _ (by omega) _ cap
  intro s hs
  apply P.inside
  let m := (P.compile q L).machine (bankLaws L.toLaws) r
  have root : P.ok vs ids q.D (some (v,none)) := ⟨a,by simp⟩
  exact m.cover (some (v,none),0,0) (fun _ u => P.ok vs ids q.D u.1)
    root (P.progress q L r vs ids h) t s hs

#print axioms bounded
end EntryClock.Program
end


section
namespace EntryClock
open Lean.Grind PhaseClock
namespace Home
variable {I W : Type} [Add W] [Zero W] [Neg W] (H : Home I W)

def sites (D : Nat) :=
  (List.range (H.uppers+1)).flatMap fun a =>
    (List.range (H.guards+1)).flatMap fun b =>
      (List.range (D+1)).map fun d => ((a,b),d)

theorem site (D : Nat) (s : Position × Nat) : s ∈ H.sites D ↔
    s.1.1 ≤ H.uppers ∧ s.1.2 ≤ H.guards ∧ s.2 ≤ D := by
  obtain ⟨⟨a,b⟩,d⟩ := s
  simp [sites,List.mem_flatMap,Nat.lt_succ_iff]
  constructor
  · rintro ⟨_,ha,_,hb,hd,rfl,rfl⟩;exact ⟨ha,hb,hd⟩
  · rintro ⟨ha,hb,hd⟩;exact ⟨a,ha,b,hb,hd,rfl,rfl⟩

def catalog :=
  (List.range H.uppers).map H.opening ++
    (List.range H.uppers).flatMap fun a =>
      (List.range H.guards).flatMap fun g => H.endpoints a g

theorem after (s : Position) (h : s.1 ≤ H.uppers) (e : I × Position)
    (he : e ∈ H.choices s) :
    e.2.1 ≤ H.uppers ∧ e.2.2 ≤ H.guards ∧ e.1 ∈ H.catalog := by
  obtain ⟨a,b⟩ := s
  simp only [choices,List.mem_append] at he
  rcases he with he|he
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    rw [List.mem_range'] at hi
    simp only [catalog,List.mem_append]
    have x : i < H.uppers := by omega
    exact ⟨x,Nat.zero_le _,Or.inl (List.mem_map.mpr ⟨i,List.mem_range.mpr x,rfl⟩)⟩
  · cases a with
    | zero => contradiction
    | succ a =>
      obtain ⟨j,hj,k⟩ := List.mem_flatMap.mp he
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp k
      rw [List.mem_range'] at hj
      have x : j < H.guards := by omega
      exact ⟨h,x,List.mem_append.mpr (.inr (List.mem_flatMap.mpr
        ⟨a,List.mem_range.mpr h,List.mem_flatMap.mpr ⟨j,List.mem_range.mpr x,hi⟩⟩))⟩

theorem closure (D : Nat) (cut : Nat → Bool) :
    (H.program D cut).closed (H.sites D) H.catalog D := by
  intro v hv e he
  rw [site] at hv
  obtain ⟨a,ha,k⟩ := List.mem_flatMap.mp he
  have ⟨p,q,r⟩ := H.after _ hv.1 _ ha
  by_cases h : (H.entry a.1).word.degree ≤ v.2
  · simp [h] at k
    subst e
    exact ⟨(H.site _ _).mpr ⟨p,q,by simp;omega⟩,r,Nat.le_trans h hv.2.2⟩
  · simp [h] at k

#print axioms closure
end Home
end EntryClock

namespace EntryClock.Home
open Lean.Grind PhaseClock
variable {I W A : Type} [Add W] [Zero W] [Neg W] [Ring A] (H : Home I W)

def space (D a : Nat) :=
  (H.uppers+1) * ((H.guards+1)*(D+1)) *
    ((H.uppers + H.uppers*(H.guards*a)) * (18*D)+1)+1

set_option synthInstance.maxSize 256 in
theorem finite [DecidableEq I] (q : Plan) (L : Halving W)
    (r : Rep A (q.Count → W)) (cut : Nat → Bool) (a t : Nat)
    (h : ∀ u g, (H.endpoints u g).length ≤ a) :
    let P := H.program q.D cut
    (((P.compile q L).machine (bankLaws L.toLaws) r).edges
      (some (((0,0),q.D),none),0,0) t).length ≤
    H.space q.D a * ((2*t+1)*3) * max 3 (H.uppers + H.guards*a + 1) := by
  have siteCount : (H.sites q.D).length ≤ (H.uppers+1)*((H.guards+1)*(q.D+1)) := by
    unfold sites
    apply Nat.le_trans (smallFlat _ _ ((H.guards+1)*(q.D+1)) ?_)
    · simp
    intro i _
    apply Nat.le_trans (smallFlat _ _ (q.D+1) (by intro j _;simp));simp
  have allIds : H.catalog.length ≤ H.uppers + H.uppers*(H.guards*a) := by
    rw [catalog,List.length_append,List.length_map,List.length_range]
    apply Nat.add_le_add_left
    apply Nat.le_trans (smallFlat _ _ (H.guards*a) ?_)
    · simp
    intro i _
    apply Nat.le_trans (smallFlat _ _ a (by intro j _;exact h i j));simp
  apply Nat.le_trans ((H.program q.D cut).bounded q L r _ _ ((0,0),q.D)
    ((H.site _ _).mpr (by simp)) (H.closure q.D cut) t _ (Nat.le_max_left ..)
    (H.slotCap q L cut a h))
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ
    (Nat.mul_le_mul siteCount (Nat.succ_le_succ (Nat.mul_le_mul_right _ allIds)))))

#print axioms finite
end EntryClock.Home

namespace EntryClock
open Lean.Grind PhaseClock
variable {K J : Type} [CommRing K] {m : Nat} {r : Forest K (2^m) (8*m+8) 8}

theorem Slot.count (s : Slot r J) : s.edges.length ≤ 2^r.pack.bits * 2^r.pack.bits := by
  have line (k n : Nat) : (s.line k n).length ≤ n := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      rw [Slot.line]
      split
      · exact Nat.succ_le_succ ih
      · exact Nat.le_succ_of_le ih
  unfold edges
  apply Nat.le_trans (smallFlat _ _ (2^r.pack.bits) (by intro k _;exact line _ _))
  simp

theorem Wiring.count (w : Wiring r J) (p : Phases K) (h : p.Stable)
    (R : Defect J K) (l : 10 ≤ m) (b : Nat)
    (small : b < 2^(8*m+8)) (lower : 2^(8*m) ≤ b) (u g : Nat) :
    ((w.home p h R l b small).endpoints u g).length ≤ (2^b)^4 := by
  simp only [home,List.length_map]
  apply Nat.le_trans (w.slot u g).count
  rw [← Nat.pow_add,← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have a := r.room
  rw [Nat.add_sub_cancel] at a
  omega

#print axioms Wiring.count
end EntryClock

namespace EntryClock
open Graph.Paths Lean.Grind
variable {V A : Type} [DecidableEq V]
def register (pool : List (Nat × V)) (t : Nat) (v : V) : Fin (pool.length+2) := by
  let i := pool.idxOf (t,v)
  exact ⟨if i<pool.length then i else pool.length+t%2,by split <;> omega⟩

theorem distinct (pool : List (Nat × V)) (t : Nat) (v w : V) :
    register pool t v ≠ register pool (t+1) w := by
  intro e
  have x := congrArg Fin.val e
  simp only [register] at x
  split at x <;> split at x
  · next a b =>
    have h : (t,v) = (t+1,w) := by
      rw [← List.getElem_idxOf a,← List.getElem_idxOf b];exact congrArg pool.get (Fin.ext x)
    exact Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg Prod.fst h)
  all_goals omega

def markers (us : List (V × A)) (es : Nat → List (Edge V A)) (d : Nat) :=
  (List.range (d+1)).flatMap fun t => (layer us es t).map fun v => (t,v)

omit [DecidableEq V] in
theorem included {us : List (V × A)} {es : Nat → List (Edge V A)} {d t : Nat} (ht : t≤d)
    {v : V} (h : v ∈ layer us es t) :
    (t,v) ∈ markers us es d :=
  List.mem_flatMap.mpr ⟨t,List.mem_range.mpr (Nat.lt_succ_of_le ht),List.mem_map.mpr ⟨v,h,rfl⟩⟩

theorem unique {pool : List (Nat × V)} {t r : Nat} {v w : V}
    (h : (t,v) ∈ pool) (k : (r,w) ∈ pool) (e : register pool t v = register pool r w) :
    (t,v) = (r,w) := by
  have a := List.idxOf_lt_length_iff.mpr h
  have b := List.idxOf_lt_length_iff.mpr k
  have x := congrArg Fin.val e
  simp only [register,ite_eq_left a,ite_eq_left b] at x
  rw [← List.getElem_idxOf a,← List.getElem_idxOf b]
  exact congrArg pool.get (Fin.ext x)

namespace Machine
variable {W : Type} [Ring A] [Add W] [Zero W] {q : Nat} {r : Rep A W}
    (m : Machine A V W q r) (z : V)
def names := markers [(z,1)] (m.edges z) q

theorem seen {t : Nat} (ht : t<q) (e : Edge V A) (h : e∈m.edges z t) :
    (t,e.src)∈m.names z ∧ (t+1,e.dst)∈m.names z := by
  refine ⟨?_,included ht (List.mem_map.mpr ⟨e,h,rfl⟩)⟩
  rw [m.front] at h
  obtain ⟨u,hu,he⟩ := gatherMem _ _ _ h
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp he
  exact included (Nat.le_of_lt ht) hu

#print axioms seen
end Machine
end EntryClock

namespace EntryClock.Program
open PhaseClock PhaseClock.Plan Lean.Grind Graph.Paths
inductive Event (I : Type) where
  | pass
  | first (i : I)
  | blank
  | vote (j : Nat) (b : Bool)
  | complete (j : Nat) (last : Int)

structure Tickets {V I W : Type} [Add W] [Zero W] [Neg W] (P : Program V I W) where
  request : Nat → Leaf W
  trace : I → List (Option Nat)
  exact : ∀ i, (P.entry i).body = emit request (trace i)

abbrev At (V I : Type) := State (PC V I)
end EntryClock.Program
namespace EntryClock.Program
open PhaseClock PhaseClock.Plan Lean.Grind Graph.Paths
variable {V I W A : Type} [Add W] [Zero W] [Neg W] [Ring A]
    {P : Program V I W} (s : Tickets P)
    (q : Plan) (L : Halving W) (ρ : Rep A (q.Count → W))

namespace Tickets
def decideAt (P : Program V I W) (v : V) : List (At V I × Event I) :=
  (if P.done v then [((none,0,0),.pass)] else []) ++
    (P.opts v).map (fun e => ((some (e.2,some (e.1,0)),0,0),.first e.1))

def dispatch : At V I → List (At V I × Event I)
  | (none,_,_) => [((none,0,0),.pass)]
  | (some (v,none),_,_) => decideAt P v
  | (some (v,some (i,k)),a,l) =>
    let z := some (v,some (i,k+1))
    match (s.trace i).drop k with
    | [] => decideAt P v
    | none::_ => [((z,0,0),.blank)]
    | some j::_ =>
      [((some (v,some (i,k)),a+1,1),.vote j true),
       ((some (v,some (i,k)),a-1,-1),.vote j false)] ++
      if a=0 then [((z,0,0),.complete j l)] else []

def decode (t : Nat) (ht : t<256*q.D) : Event I → A
  | .pass => 1
  | .first i =>
    let b := plain q L (P.entry i).first (P.entry i).add
    ρ.make b.f b.add
  | .blank =>
    let b := plain q L id (fun _ _ => rfl)
    ρ.make b.f b.add
  | .vote j b =>
    let a := (s.request j).request L q.shift (256*q.D)
    ρ.make (a.vote t b) (a.addV t ht b)
  | .complete j l =>
    let a := (s.request j).request L q.shift (256*q.D)
    ρ.make (finish a.vote t 0 l) (finishAdd (bankLaws L.toLaws) t 0 l (a.addV t ht))

def recover (t : Nat) (ht : t<256*q.D) (e : At V I × Event I) :=
  (e.1,s.decode q L ρ t ht e.2)

theorem next (t : Nat) (ht : t<256*q.D) (x : At V I) :
    (s.dispatch x).map (s.recover q L ρ t ht) =
      (P.compile q L).next (bankLaws L.toLaws) ρ t x := by
  obtain ⟨_|⟨v,_|⟨i,k⟩⟩,a,l⟩ := x
  · rw [Menu.next,dite_eq_left ht];rfl
  · simp only [Menu.next,dite_eq_left ht,compile,node,dispatch,decideAt,choose,
      Menu.moves,List.map_append,List.map_map]
    cases P.done v <;> rfl
  · simp only [Menu.next,dite_eq_left ht,compile,node,dispatch,s.exact,emit,← List.map_drop]
    cases (s.trace i).drop k with
    | nil =>
      simp only [List.map_nil,decideAt,choose,Menu.moves,List.map_append,List.map_map]
      cases P.done v <;> rfl
    | cons o ts =>
      cases o with
      | none => rfl
      | some j => by_cases ha : a=0 <;> simp only [ha,ite_true,ite_false] <;> rfl
#print axioms next
end Tickets
end EntryClock.Program

namespace EntryClock.Program
open PhaseClock PhaseClock.Plan Lean.Grind Graph.Paths
variable {V I W A : Type} [Add W] [Zero W] [Neg W] [Ring A]
    {P : Program V I W} (s : Tickets P)
    (q : Plan) (L : Halving W) (ρ : Rep A (q.Count → W))

namespace Tickets
variable [DecidableEq V] [DecidableEq I]
def clock (P : Program V I W) := (P.compile q L).machine (bankLaws L.toLaws) ρ

def labels (z : At V I) (t : Nat) : List (Edge (At V I) (Event I)) :=
  gather (fun x => (s.dispatch x).map (fun e => ⟨x,e.1,e.2⟩))
    (layer [(z,1)] ((clock q L ρ P).edges z) t)

def translate (t : Nat) (ht : t<256*q.D) (e : Edge (At V I) (Event I)) : Edge (At V I) A :=
  ⟨e.src,e.dst,s.decode q L ρ t ht e.weight⟩

theorem literal (z : At V I) (t : Nat) (ht : t<256*q.D) :
    (s.labels q L ρ z t).map (s.translate q L ρ t ht) = (clock q L ρ P).edges z t := by
  rw [labels,Machine.front]
  generalize layer _ _ _ = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [gather,gather,List.map_append,ih]
    split
    · rfl
    rw [Machine.out,List.map_map]
    change _ = ((P.compile q L).next (bankLaws L.toLaws) ρ t x).map _ ++ _
    rw [← s.next q L ρ t ht,List.map_map]
    rfl

#print axioms literal
end Tickets
end EntryClock.Program

namespace EntryClock.Wiring
open PhaseClock Lean.Grind Lean.Grind.Semiring Merge
variable {K : Type} [CommRing K] {m : Nat} (r : Forest K (2^m) (8*m+8) 8) (u g : Nat)
    (idx : Nat → Nat → Nat)
local notation "B" => Pack.bits (codec r u g)
local notation "P" => physical r u g idx

open Program
variable (p : Phases K) (h : p.Stable) (R : Defect (Addr r u g) K)
    (l : 10 ≤ m) (b : Nat) (small : b < 2^(8*m+8))
    (q : Plan) (cut : Nat → Bool)

def rawTrace : (P).Ids → List (Option Nat)
  | .inl _ => List.replicate (2*b) none
  | .inr ⟨(a,j),e⟩ =>
    List.replicate (56*m-9) none ++
      r.trace (idx a j) (r.pack.get e.val.2) (r.pack.get e.val.1)

def schedule : Tickets (((P).home p h R l b small).program q.D cut) where
  request := p.request h R
  trace := rawTrace r u g idx b
  exact i := by
    rcases i with a|⟨⟨a,j⟩,e⟩
    · simp only [rawTrace,Home.program,Program.budget,home,Action.upper,List.append_nil,
        emit,List.map_replicate]
    · simp only [rawTrace,Home.program,Program.budget,home,Slot.build,emit,
        List.map_append,List.map_replicate]
      rfl

#print axioms schedule
end EntryClock.Wiring

namespace EntryClock
open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid
open Lean.Grind PaperCompact.Cross
variable {K : Type} [CommRing K] {b m : Nat}

structure Raw (K : Type) (b m : Nat) where
  recv : Fin m
  side : Side m
  ne : ∀ j, side = .step j → j ≠ recv
  packet : Packet K b

namespace Raw
def number : Path → Nat
  | [] => 0
  | t::p => 2*number p + t.toNat

def owner : Nat → Nat → Path
  | 0,_ => []
  | n+1,i => decide (i%2=1)::owner n (i/2)

theorem named (p : Path) : owner p.length (number p) = p ∧ number p < 2^p.length := by
  induction p with
  | nil => simp [number,owner]
  | cons t p ih =>
    rw [List.length_cons,number,owner,Nat.pow_succ]
    have a : (2*number p+t.toNat)/2 = number p := by cases t <;> simp <;> omega
    rw [a,ih.1]
    cases t <;> simp <;> omega

def width (b : Nat) := (b+3)/4
theorem bits (b : Nat) : b ≤ 4*width b := by unfold width;omega

def shape (h k : Nat) (hm : 2≤m) (ys : List (Raw K b m)) :
    Wire.Pattern K (Raw K b m) (2^h) m (2^h) (width b) k where
  height := h
  ids := number
  inject p q a c ne := by
    intro eq
    apply ne
    rw [← (named p).1,← (named q).1,a,c,eq]
  fits p a := a ▸ (named p).2
  two := hm
  owner i := some (owner h i)
  labels := ys
  recv _ e := e.recv
  side _ e := e.side
  distinct _ e := e.ne
  xorAt _ e _ := Packet.low (4*width b) e.packet.mask
  cost p e x _ := e.packet.weight (Packet.low b (x (number p)))
  offset _ _ _ := ⟨0,Nat.pow_pos (by decide)⟩
  grade _ _ f _ := if f then 1 else -1
  unit _ _ _ _ := by split <;> exact Nat.le_refl 1

theorem low_shift (b x y : Nat) :
    Packet.low b (x ^^^ (Packet.low (4*width b) y).val) =
      Packet.low b ((Packet.low b x).val ^^^ y) := by
  apply Fin.ext
  simp only [Packet.low,Nat.xor_mod_two_pow,Nat.mod_mod,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (bits b))]

variable (h k : Nat) (hm : 2≤m) (ys : List (Raw K b m))
theorem read (p : Path) (hp : p.length=h) (e : Raw K b m) (x : Reg)
    (f : Fin (2^b) → Nat → K) (d : Nat) :
    let a := (shape h k hm ys).atom p e
    a.c x * f (Packet.low b (a.src x (number p))) (d ^^^ a.mask x) =
      e.packet.action f (Packet.low b (x (number p))) d := by
  intro a
  have ho : owner h (number p) = p := hp ▸ (named p).1
  have hx : number p < 2^h := hp ▸ (named p).2
  simp only [a,Wire.Pattern.atom,Wire.shift,Wire.Pattern.wire,Wire.Pattern.projection,
    shape,ho,dite_eq_left hx,ite_true,Nat.xor_zero,low_shift,Packet.action]

#print axioms read
end Raw
end EntryClock

namespace EntryClock
open PhaseClock Lean.Grind Lean.Grind.Semiring
variable {K : Type} [CommRing K] {b : Nat}
def constantPacket (b : Nat) (c : K) : Packet K b := ⟨0,fun _ => c⟩
theorem scalar_read (c : K) (x : Data (Fin (2^b)) K) (i : Fin (2^b)) (d : Nat) :
    (constantPacket b c).action x i d = c*x i d := by
  simp [constantPacket,Packet.action,Packet.low_val]

namespace Program.Event
variable {I : Type}
def inside (half : K) (fetch : I → Packet K b) : Event I → Packet K b
  | .first i => fetch i
  | .pass | .blank => constantPacket _ 1
  | .vote _ _ => constantPacket _ half
  | .complete _ l => constantPacket _ (signed l 1)

end Program.Event
end EntryClock
namespace EntryClock.Wiring
open PhaseClock Lean.Grind Lean.Grind.Semiring Merge
variable {K : Type} [CommRing K] {m : Nat} (r : Forest K (2^m) (8*m+8) 8) (u g : Nat)
    (idx : Nat → Nat → Nat)
local notation "B" => Pack.bits (codec r u g)
local notation "P" => physical r u g idx

open Program
variable (p : Phases K) (h : p.Stable) (R : Defect (Addr r u g) K)
    (l : 10 ≤ m) (b : Nat) (small : b < 2^(8*m+8))
    (q : Plan) (cut : Nat → Bool) (half : K) (ha : half+half=1)

def correction (t : Nat) (e : Event (P).Ids) (x : q.Count → Data (Addr r u g) K)
    (c : q.Count) (i : Addr r u g) (d : Nat) : K :=
  let z := fun j => ((p.request h R j).Z q.shift t x c) i d
  match e with
  | .vote j t => half * (if t then z j else -(z j))
  | .complete j _ => z j
  | .pass | .blank | .first _ => 0

theorem split (t : Nat) (ht : t<256*q.D) (e : Event (P).Ids)
    (x : q.Count → Data (Addr r u g) K) (c : q.Count) (i : Addr r u g) (d : Nat) :
    let y := schedule r u g idx p h R l b small q cut
    let L := (bank (bank (halves half ha)) : Halving (Data (Addr r u g) K))
    let ρ := tapeRep (K:=K) (J:=q.Count) (I:=Addr r u g)
    ρ.act (y.decode q L ρ t ht e) x c i d =
      (e.inside half (packet r u g idx)).action (x c) i d +
        correction r u g idx p h R q half t e x c i d := by
  intro y L ρ
  cases e with
  | first a =>
    rw [Event.inside,action r u g idx p h R l b small,correction,add_zero]
    rfl
  | pass =>
    rw [Event.inside,scalar_read,one_mul,correction,add_zero,Tickets.decode,ρ.one]
  | blank =>
    rw [Event.inside,scalar_read,one_mul,correction,add_zero]
    rfl
  | vote j σ =>
    rw [Event.inside,scalar_read,correction,Tickets.decode,ρ.recover]
    cases σ <;> exact left_distrib _ _ _
  | complete j last =>
    rw [Event.inside,scalar_read,correction]
    change finish ((p.request h R j).votes L q.shift) t 0 last x c i d = _
    simp only [finish,ite_true,Leaf.free]
    have eq : signed last x c i d = signed last 1 * x c i d := by
      unfold signed
      split
      · exact (one_mul _).symm
      split
      · rw [Ring.neg_mul,one_mul];rfl
      · rw [zero_mul];rfl
    exact (congrArg (_ + ·) eq).trans (add_comm _ _)
#print axioms split
end EntryClock.Wiring

namespace EntryClock.Program.Tickets
open Graph.Paths Graph.Signed Graph.Signed.Stationary.Grid PhaseClock Lean.Grind
variable {V I W A K : Type} [Add W] [Zero W] [Neg W] [Ring A] [CommRing K]
  [DecidableEq V] [DecidableEq I] {b : Nat}
  {P : Program V I W} (s : Tickets P)
  (q : Plan) (L : Halving W) (ρ : Rep A (q.Count → W)) (z : At V I)

local notation "M" => clock q L ρ P
def label (pool : List (Nat × At V I)) (t : Nat) (half : K) (fetch : I → Packet K b)
    (e : Edge (At V I) (Event I)) : Raw K b (pool.length+2) where
  recv := register pool (t+1) e.dst
  side := .step (register pool t e.src)
  ne j h := by cases h;exact EntryClock.distinct _ _ _ _
  packet := e.weight.inside half fetch

def links (t : Nat) (half : K) (fetch : I → Packet K b) :=
  (s.labels q L ρ z t).map (label ((M).names z) t half fetch)

def entrants (b : Nat) (mode : Mode) :
    List (Raw K b (((M).names z).length+2)) :=
  [⟨register ((M).names z) 0 z,.start mode,by intros;contradiction,constantPacket b 1⟩]

def exits (b : Nat) (mode : Mode) :
    List (Raw K b (((M).names z).length+2)) :=
  ((M).graph z (bankLaws L.toLaws)).vs.map fun x =>
    ⟨register ((M).names z) (256*q.D) x.1,.finish mode,by intros;contradiction,constantPacket b 1⟩

theorem count (t : Nat) (ht : t<256*q.D) (half : K) (fetch : I → Packet K b) :
    (s.links q L ρ z t half fetch).length = ((M).edges z t).length := by
  unfold links
  rw [List.length_map,← s.literal q L ρ z t ht,List.length_map]

theorem numbered (t : Nat) (ht : t<256*q.D)
    (e : Edge (At V I) (Event I)) (he : e ∈ s.labels q L ρ z t) :
    (t,e.src)∈(M).names z ∧ (t+1,e.dst)∈(M).names z := by
  have m : s.translate q L ρ t ht e ∈ (M).edges z t := by
    rw [← s.literal q L ρ z t ht]
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  exact (M).seen z ht _ m
#print axioms numbered
end EntryClock.Program.Tickets

set_option synthInstance.maxSize 512
namespace EntryClock
open PhaseClock Lean.Grind Graph.Signed Program

structure Instance (K : Type) [CommRing K] where
  m : Nat
  b : Nat
  small : b < 2^(8*m+8)
  large : 10≤m
  forest : Forest K (2^m) (8*m+8) 8
  ops : Phases K
  valid : ops.Stable
  defect : Defect (Wiring.Addr forest (2^(2*b)) (2^(56*m))) K
  half : K
  hh : half+half=1

inductive Stage where
  | entry (s : Mode)
  | link (t : Nat)
  | exit (s : Mode)

namespace Instance
variable {K : Type} [CommRing K] (v : Instance K)

abbrev U := 2^(2*v.b)
abbrev G := 2^(56*v.m)
def cells := Wiring.physical v.forest v.U v.G (Wiring.ordinal v.m)
abbrev bits := (Wiring.codec v.forest v.U v.G).bits
def home := v.cells.home v.ops v.valid v.defect v.large v.b v.small
def L : Halving (Data (Fin (2^v.bits)) K) := bank (bank (halves v.half v.hh))
variable (q : Plan) (a : Nat)
def program := v.home.program q.D (fun d => decide (a≤d))
def tags : Tickets (v.program q a) :=
  Wiring.schedule v.forest v.U v.G (Wiring.ordinal v.m) v.ops v.valid v.defect v.large v.b v.small
    q (fun d => decide (a≤d))
def ρ := tapeRep (K:=K) (J:=q.Count) (I:=Fin (2^v.bits))
def z : At (Home.Position × Nat) v.cells.Ids := (some (((0,0),q.D),none),0,0)
local instance dec : DecidableEq v.cells.Ids := inferInstance
def clock := Tickets.clock q v.L (v.ρ q) (v.program q a)
def markers := ((v.clock q a).names (v.z q)).length+2
def fetch : v.cells.Ids → Packet K v.bits := Wiring.packet v.forest v.U v.G (Wiring.ordinal v.m)

def labels : EntryClock.Stage → List (Raw K v.bits (v.markers q a))
  | .entry s => Tickets.entrants (P:=v.program q a) q v.L (v.ρ q) (v.z q) v.bits s
  | .link t => (v.tags q a).links q v.L (v.ρ q) (v.z q) t v.half v.fetch
  | .exit s => Tickets.exits (P:=v.program q a) q v.L (v.ρ q) (v.z q) v.bits s

def deck (h k : Nat) (s : EntryClock.Stage) :=
  (Raw.shape h k (show 2≤v.markers q a from Nat.le_add_left _ _) (v.labels q a s)).deck

theorem exact_count (t : Nat) (ht : t<256*q.D) :
    (v.labels q a (.link t)).length = ((v.clock q a).edges (v.z q) t).length :=
  (v.tags q a).count q v.L (v.ρ q) (v.z q) t ht v.half v.fetch

theorem literal (t : Nat) (ht : t<256*q.D) :
    ((v.tags q a).labels q v.L (v.ρ q) (v.z q) t).map
      ((v.tags q a).translate q v.L (v.ρ q) t ht) =
      (v.clock q a).edges (v.z q) t :=
  (v.tags q a).literal q v.L (v.ρ q) (v.z q) t ht

def fast (h k : Nat) (st : EntryClock.Stage)
    (s : OccupiedCube.Substitute.Scalars K) := (v.deck q a h k st).fast s

def stages (mode : Mode) (q : Plan) : List EntryClock.Stage :=
  .entry mode :: (List.range (256*q.D)).map EntryClock.Stage.link ++ [.exit mode]

def sequence (mode : Mode) : List Plan → Nat → List (Plan × Nat × EntryClock.Stage)
  | [],_ => []
  | p::ps,a => (stages mode p).map (fun z => (p,a,z)) ++ sequence mode ps (max a (p.D+1))

#print axioms literal
#print axioms fast
end Instance
end EntryClock

namespace Graph.Signed.Stationary.Grid.Wire.Deck.Cell
open Merge.Pack PaperVolume
variable {H m R w : Nat}

theorem emit (i : Fin R) (bs : List Nat) (j M : Nat) (cap : ∀ a∈bs, a≤M)
    (room : j+bs.length ≤ 4*w) :
    ∃ ks : Weights H m R w,
      (∀ t ∈ ks, ∃ b : Fin (4*w), j≤b.val ∧ t.1=.reg i b) ∧
      (ks.map Prod.fst).Nodup ∧ (∀ t ∈ ks, t.2^2 ≤ M^2) ∧
      squares (bits ks) = energy bs ∧
      ∀ x, weight ks x = countBits bs (x.2.2 i / 2^j) := by
  induction bs generalizing j with
  | nil => exact ⟨[],by simp,by simp,by simp,rfl,fun _ => rfl⟩
  | cons a bs ih =>
    rw [List.length_cons] at room
    obtain ⟨ks,loc,nodup,lim,energy',read⟩ := ih (j+1) (fun b hb =>
      cap b (List.mem_cons_of_mem _ hb)) (by omega)
    let z : Fin (4*w) := ⟨j,by omega⟩
    refine ⟨(.reg i z,a)::ks,?_,?_,?_,?_,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | h
      · exact ⟨z,Nat.le_refl _,rfl⟩
      · obtain ⟨b,hb,e⟩ := loc t h
        exact ⟨b,by omega,e⟩
    · rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,nodup⟩
      intro bad
      obtain ⟨t,ht,e⟩ := List.mem_map.mp bad
      obtain ⟨b,hb,u⟩ := loc t ht
      have f : b=z := Cell.reg.inj (u.symm.trans e) |>.2
      rw [f] at hb
      exact Nat.not_succ_le_self _ hb
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | h
      · exact Nat.pow_le_pow_left (cap a (by simp)) 2
      · exact lim t h
    · simp only [bits,List.map_cons,squares,energy] at energy' ⊢
      rw [energy']
    · intro x
      have a' := read x
      simp only [weight,List.map_cons,PaperVolume.score,peek,countBits,z] at a' ⊢
      rw [a',Nat.div_div_eq_div_mul,← Nat.pow_succ]
      have h : (x.2.2 i/2^j).testBit 0 = (x.2.2 i).testBit j := by
        rw [← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,Nat.add_zero]
      rw [h]

theorem reduceBits (bs : List Nat) (x : Nat) :
    countBits bs (x%2^bs.length) = countBits bs x := by
  induction bs generalizing x with
  | nil => rfl
  | cons a bs ih =>
    rw [countBits,countBits,List.length_cons,Nat.testBit_mod_two_pow]
    have h : x%2^(bs.length+1)/2=x/2%2^bs.length := by
      rw [Nat.pow_succ,Nat.mul_comm];exact Nat.mod_mul_right_div_self x 2 _
    rw [h,ih];simp
#print axioms emit
end Graph.Signed.Stationary.Grid.Wire.Deck.Cell

namespace EntryClock.Forest
open Lean.Grind Merge Merge.Pack
variable {K : Type} [CommRing K] {m : Nat} {a : K}

def scaleAt (m b : Nat) (low : Nat → Bool) :=
  2^b * 2^(32*m-3*lastLow low m)

def priceAt (m b : Nat) (low : Nat → Bool) :=
  2^(2*b)*((2^(16*m))^2 + 2^(56*m)*2^(8*m-6*lastLow low m))

theorem calibrated (low : Nat → Bool) (b : Nat) (l : 10≤m) :
    0 < scaleAt m b low ∧ 16*(2^(16*m))^2 ≤ priceAt m b low ∧
      8*priceAt m b low ≤ 9*(scaleAt m b low)^2 := by
  have h := height m low
  have id : (scaleAt m b low)^2 = 2^(2*b)*(2^(56*m)*2^(8*m-6*lastLow low m)) := by
    rw [scaleAt,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add]
    rw [Nat.mul_comm b 2,show (32*m-3*lastLow low m)*2=56*m+(8*m-6*lastLow low m) by omega]
    rw [Nat.pow_add 2 (2*b),Nat.pow_add 2 (56*m)]
  have u : 16*(2^(16*m))^2 ≤ 2^(56*m)*2^(8*m-6*lastLow low m) := by
    rw [show 16=2^4 by decide,← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)),?_,?_⟩
  · exact Nat.le_trans u (Nat.le_trans (Nat.le_add_left _ _)
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))))
  · rw [id,priceAt,Nat.mul_left_comm 8,Nat.mul_left_comm 9]
    apply Nat.mul_le_mul_left;omega

theorem encoded (e : a+a=1) (low : Nat → Bool) (m b : Nat) :
    let r := tree e low m
    let u := 2^(2*b)
    let g := 2^(56*m)
    ∃ bs : List Nat, bs.length = (Wiring.codec r u g).bits ∧
      energy bs = priceAt m b low ∧ (∀ x∈bs, x≤2^(16*m)) ∧
      ∀ i : Wiring.Addr r u g, countBits bs i.val = Wiring.value r u g i := by
  intro r u g
  obtain ⟨bs,lb,v,c,d⟩ := Wiring.physicalBeam r u g
    (weighted e low m (Nat.pow_le_pow_right (by decide) (show m≤16*m by omega)))
  refine ⟨bs,lb,v,c,?_⟩
  intro i
  have h := d ((Wiring.codec r u g).get i.val)
  simp only [(Wiring.codec r u g).right i.val i.isLt] at h
  exact h
#print axioms encoded
end EntryClock.Forest
end


section
namespace EntryClock.Instance
open PhaseClock Lean.Grind Graph.Signed Graph.Signed.Stationary.Grid.Wire.Deck
open PaperCompact.Cross Merge.Pack
variable {K : Type} [CommRing K] (v : Instance K)

def massAt (r : Nat) := Wiring.value v.forest v.U v.G (Packet.low v.bits r)
def ceilingAt := v.massAt (2^(4*Raw.width v.bits)-1)

def Encoded (low : Nat → Bool) :=
  ∃ bs : List Nat, bs.length = v.bits ∧ energy bs = Forest.priceAt v.m v.b low ∧
    (∀ x∈bs, x≤2^(16*v.m)) ∧ ∀ i : Fin (2^v.bits),
      countBits bs i.val = Wiring.value v.forest v.U v.G i

theorem field (low : Nat → Bool) (e : v.Encoded low) (h m : Nat) (p : Path) (hp : p.length=h) :
    ∃ ks : Cell.Weights (2^h) m (2^h) (Raw.width v.bits),
      (ks.map Prod.fst).Nodup ∧ (∀ t ∈ ks, t.2^2 ≤ (2^(16*v.m))^2) ∧
      PaperVolume.squares (Cell.bits ks) = Forest.priceAt v.m v.b low ∧
      (∀ x, Cell.weight ks x = v.massAt (x.2.2 (Raw.number p))) ∧
      PaperVolume.ceiling (Cell.bits ks) = v.ceilingAt := by
  obtain ⟨bs,lb,en,cap,read⟩ := e
  let i : Fin (2^h) := ⟨Raw.number p,hp ▸ (Raw.named p).2⟩
  obtain ⟨ks,_,sep,lim,energy',fetch⟩ :=
    Cell.emit (H:=2^h) (m:=m) (w:=Raw.width v.bits) i bs 0 _ cap
      (by rw [Nat.zero_add,lb];exact Raw.bits _)
  have a (x : Control) : Cell.weight ks x = v.massAt (x.2.2 i) := by
    rw [fetch,massAt,← read,Nat.pow_zero,Nat.div_one]
    have g := Cell.reduceBits bs (x.2.2 i)
    rw [lb] at g
    exact g.symm
  refine ⟨ks,sep,lim,energy'.trans en,a,?_⟩
  let z : Control := (fun _ _ => false,fun _ => false,fun _ => 0)
  have n (ys : List Nat) : countBits ys 0 = 0 := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [countBits,Nat.testBit_zero,ih]
  have u := Cell.opposite ks z
  rw [← u,a,fetch,Nat.pow_zero,Nat.div_one,show z.2.2 i=0 by rfl,n,Nat.add_zero]
  simp only [z,complement,Cell.allOnes,i.isLt,ite_true,Nat.zero_xor]
  rfl
#print axioms field
end EntryClock.Instance

namespace Graph.Signed.Stationary.Grid.Wire.Series

def span (f : Nat → Nat) (d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f d + span f (d+1) n

theorem difference (d : Nat) : (5+(d+1))*d^5 ≤ (d+1)^6 := by
  have a : (d+1)^6 = (5+(d+1))*d^5 + (15*d^4+20*d^3+15*d^2+6*d+1) := by grind
  rw [a];exact Nat.le_add_right _ _

theorem tail (f : Nat → Nat) (d n X : Nat)
    (cost : ∀ i, d<i → f i*i^6 ≤ X) :
    5*span f (d+1) n*d^5 ≤ X := by
  induction n generalizing d with
  | zero => simp [span]
  | succ n ih =>
    have t := ih (d+1) (fun i h => cost i (by omega))
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (d+1)^6 from Nat.pow_pos (by omega))
    rw [span]
    calc
      _ = (5*(f (d+1)*(d+1)^6)+(d+1)*(5*span f (d+1+1) n*(d+1)^5))*d^5 := by
        rw [Nat.pow_succ (d+1) 5];grind
      _ ≤ (5*X+(d+1)*X)*d^5 := Nat.mul_le_mul_right _
        (Nat.add_le_add (Nat.mul_le_mul_left _ (cost _ (by omega))) (Nat.mul_le_mul_left _ t))
      _ = X*((5+(d+1))*d^5) := by grind
      _ ≤ _ := Nat.mul_le_mul_left _ (difference d)

theorem stream (f : Nat → Nat) (B n X : Nat) (pos : 0<B)
    (cost : ∀ i, B≤i → f i*i^6 ≤ X*B^6) :
    5*span f B n ≤ X*(5+B) := by
  cases n with
  | zero => simp [span]
  | succ n =>
    have u := Nat.le_of_mul_le_mul_right (cost B (Nat.le_refl _)) (Nat.pow_pos pos)
    have t := tail f B n (X*B^6) (fun i h => cost _ (by omega))
    rw [show B^6=B*B^5 from Nat.pow_succ',← Nat.mul_assoc X] at t
    have a := Nat.le_of_mul_le_mul_right t (Nat.pow_pos pos)
    rw [span,Nat.mul_add X];omega

theorem fit {C n B : Nat} (pos : 0<C) (wide : C^7 ≤ n) (rad : 484*n ≤ C*B^2) :
    16^3*C^2*n ≤ B^3 := by
  have h := Nat.pow_le_pow_left rad 3
  rw [Nat.mul_pow,Nat.mul_pow] at h
  have a : (16^3*C^2*n)^2*C^3 ≤ (B^3)^2*C^3 := by
    calc
      _ = 16^6*C^7*n^2 := by grind
      _ ≤ 484^3*n*n^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) wide)
      _ = 484^3*n^3 := by grind
      _ ≤ C^3*(B^2)^3 := h
      _ = _ := by grind
  have b := Nat.le_of_mul_le_mul_right a (Nat.pow_pos pos)
  exact Nat.le_of_not_lt fun h => Nat.not_lt_of_ge b (Nat.pow_lt_pow_left h (by decide))
#print axioms stream
#print axioms fit
end Graph.Signed.Stationary.Grid.Wire.Series

namespace Graph.Signed.Stationary.Grid.Wire.Deck
open Lean.Grind PaperCompact.Cross PaperCompact.LocalSum
open OccupiedCube.Substitute OccupiedCube.Price
variable {K Y : Type} [CommRing K] {m H R w k C : Nat}
  (v : Deck K Y H m R w k) (s : Scalars K)

def accounting (B : Nat) : Nat → List (Port.Row K)
  | 0 => []
  | n+1 => v.charge s B ++ accounting (B+1) n

theorem no_child (B n A : Nat) (rate : Nat → Nat) (hb : 2≤B) :
    Port.bill (Port.price A rate) (v.accounting s B n) = 0 := by
  induction n generalizing B with
  | zero => rfl
  | succ n ih =>
    rw [accounting,Keys.append_bill,(v.invoice s B hb rate A).1,ih (B+1) (by omega)]

theorem cost_span (A B n : Nat) :
    Series.span (fun d => 150*Port.bill (Port.scans A) (v.charge s d)) B n =
      150*Port.bill (Port.scans A) (v.accounting s B n) := by
  induction n generalizing B with
  | zero => rfl
  | succ n ih =>
    rw [Series.span,accounting,Keys.append_bill,ih,Nat.mul_add]

def allowance (A : Nat) :=
  A*(v.labels.length*(4*(constant 22875*vol (2^v.height)+1))+1+7)*(full H m R w).size

theorem stream (h : ∀ q : Path, q.length=v.height → v.Interval q C)
    (A B n : Nat) (pos : 0<C) (wide : C^7 ≤ 2^v.height) (rad : 484*2^v.height ≤ C*B^2)
    (hb : 2 ≤ B) :
    750*Port.bill (Port.scans A) (v.accounting s B n) ≤ v.allowance A*(5+B) := by
  rw [show 750=5*150 by decide,Nat.mul_assoc,← cost_span]
  apply Series.stream _ _ _ _ (by omega)
  intro d hd
  have r := Nat.le_trans (Series.fit pos wide rad) (Nat.pow_le_pow_left hd 3)
  have e := v.economy h s A d (by omega) r
  rw [Moving.budget,← Nat.mul_assoc _ (full H m R w).size] at e
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos pos (n:=3))
  calc
    _ = 150*(Port.bill (Port.scans A) (v.charge s d)*C^3*d^6) := by ac_rfl
    _ ≤ v.allowance A*(484*2^v.height)^3 := e
    _ ≤ v.allowance A*(C*B^2)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rad 3)
    _ = _ := by rw [Nat.mul_pow,← Nat.pow_mul];ac_rfl
#print axioms stream
end Graph.Signed.Stationary.Grid.Wire.Deck

namespace Graph.Signed.Stationary.Grid.Wire.Series

theorem geometric (fee : Nat → Nat) (r q c t i n : Nat) (hq : 0<q)
    (h : ∀ j, i≤j → j<i+n → c*q^j*fee j ≤ t*r^j) (hr : r ≤ q) :
    (q-r)*c*q^i*span fee i n ≤ q*t*r^i := by
  induction n generalizing i with
  | zero => simp [span]
  | succ n ih =>
    have a := h i (Nat.le_refl _) (by omega)
    have b := ih (i+1) (fun j hj hk => h j (by omega) (by omega))
    rw [Nat.pow_succ,Nat.pow_succ] at b
    have u : (q-r)*c*q^i*span fee (i+1) n ≤ t*r^i*r := by
      apply Nat.le_of_mul_le_mul_left _ hq
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans b (Nat.le_of_eq (by ac_rfl)))
    rw [span,Nat.mul_add]
    calc
      _ = (q-r)*(c*q^i*fee i)+(q-r)*c*q^i*span fee (i+1) n := by ac_rfl
      _ ≤ (q-r)*(t*r^i)+t*r^i*r := Nat.add_le_add (Nat.mul_le_mul_left _ a) u
      _ = ((q-r)+r)*(t*r^i) := by grind
      _ = _ := by rw [Nat.sub_add_cancel hr,Nat.mul_assoc]

theorem intervals (fee : Nat → Nat) (n c t : Nat)
    (first : c*fee 0 ≤ t)
    (next : ∀ j, j<n → 48*c*4^j*fee (j+1) ≤ t) :
    36*c*span fee 0 (n+1) ≤ 37*t := by
  have e := geometric (fun i => fee (i+1)) 1 4 (48*c) t 0 n (by decide)
    (fun j _ hj => by simpa using next j (by omega)) (by decide)
  have shift (i j : Nat) : span (fun d => fee (d+1)) i j = span fee (i+1) j := by
    induction j generalizing i with
    | zero => rfl
    | succ j ih => rw [span,span,ih]
  simp only [shift,Nat.pow_zero,Nat.mul_one,show 4-1=3 by decide] at e
  rw [span,Nat.mul_add,Nat.mul_assoc 36,Nat.mul_assoc 36]
  simp only [Nat.mul_assoc] at e
  omega

theorem all (fee : Nat → Nat → Nat) (n : Nat → Nat) (p t : Nat)
    (first : fee 0 0 ≤ t)
    (next : ∀ j, j<n 0 → 48*4^j*fee 0 (j+1) ≤ t)
    (low : ∀ i, i<p → 8*8^i*fee (i+1) 0 ≤ 2*t*3^i)
    (later : ∀ i, i<p → ∀ j, j<n (i+1) →
       48*(8*8^i)*4^j*fee (i+1) (j+1) ≤ 2*t*3^i) :
    81*span (fun i => span (fee i) 0 (n i+1)) 0 (p+1) ≤ 117*t := by
  let f := fun i => span (fee (i+1)) 0 (n (i+1)+1)
  have a := intervals (fee 0) (n 0) 1 t (by simpa) (fun j h => by simpa using next j h)
  have b := geometric f 3 8 (36*8) (37*(2*t)) 0 p (by decide) (fun i _ hi => by
    have h : i<p := by omega
    have e := intervals (fee (i+1)) _ (8*8^i) _ (low i h) (later i h)
    simp only [Nat.mul_assoc] at e ⊢
    exact e) (by decide)
  have shift (i j : Nat) :
      span f i j = span (fun i => span (fee i) 0 (n i+1)) (i+1) j := by
    induction j generalizing i with
    | zero => rfl
    | succ j ih => rw [span,span,ih]
  rw [shift] at b
  simp only [Nat.pow_zero,Nat.mul_one] at a b
  rw [span]
  omega
#print axioms all
end Graph.Signed.Stationary.Grid.Wire.Series

namespace Graph.Signed.Stationary.Grid.Wire.Series

def density : Nat → Nat
  | 0 => 1
  | j+1 => 96^2*(2^j)^6

def clock : Nat → Nat
  | 0 => 1
  | j+1 => 2*2^j

def copies : Nat → Nat
  | 0 => 1
  | i+1 => 2*3^i

def cap (t i j x : Nat) := (8^i*x)^2*density j ≤ (clock j*t)^2

theorem root {x y : Nat} (h : x^2 ≤ y^2) : x ≤ y :=
  Nat.le_of_not_lt fun e => Nat.not_lt_of_ge h (Nat.pow_lt_pow_left e (by decide))

theorem start {t i x : Nat} (h : cap t i 0 x) : 8^i*x ≤ t := by
  apply root; simpa [cap,density,clock] using h

theorem discount {t i j x : Nat} (h : cap t i (j+1) x) : 48*8^i*4^j*x ≤ t := by
  rw [cap,density,clock] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*2^j from Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  apply root
  rw [show 4^j=(2^j)^2 by rw [← Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]]
  exact Nat.le_trans (Nat.le_of_eq (by grind)) h

theorem tensor (fee : Nat → Nat → Nat) (n : Nat → Nat) (p t : Nat)
    (localFee : ∀ i, i≤p → ∀ j, j≤n i → cap t i j (fee i j)) :
    81*span (fun i => span (fun j => copies i*fee i j) 0 (n i+1)) 0 (p+1) ≤ 117*t := by
  apply all (fun i j => copies i*fee i j) n p t
  · simpa [copies] using start (localFee 0 (Nat.zero_le _) 0 (Nat.zero_le _))
  · intro j hj
    simpa [copies] using discount (localFee 0 (Nat.zero_le _) (j+1) hj)
  · intro i hi
    have h := start (localFee (i+1) hi 0 (Nat.zero_le _))
    rw [Nat.pow_succ] at h
    rw [copies]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans (Nat.mul_le_mul_left (2*3^i) h) (Nat.le_of_eq (by ac_rfl)))
  · intro i hi j hj
    have h := discount (localFee (i+1) hi (j+1) hj)
    rw [Nat.pow_succ 8] at h
    rw [copies]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans (Nat.mul_le_mul_left (2*3^i) h) (Nat.le_of_eq (by ac_rfl)))
#print axioms tensor
end Graph.Signed.Stationary.Grid.Wire.Series

namespace Graph.Signed.Stationary.Grid.Wire
open Lean.Grind PaperCompact.Cross OccupiedCube.Substitute Series
variable {K Y : Type} [CommRing K] {m H R w k : Nat}

theorem radius {C n B : Nat} (hc : C ≤ n) (hb : 2 ≤ B)
    (small : C*(B-1)^2 < 484*n) : C*(5+B)^2 ≤ 1040*n := by
  have e : (5+B)^2 ≤ 2*(B-1)^2+72 := by
    have h : B = B-1+1 := by omega
    have step (a : Nat) : (5+(a+1))^2 ≤ 2*a^2+72 := by
      rcases Nat.le_total a 6 with lo|hi
      · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le lo
        have g : (a+6)^2+u^2 = 2*a^2+72 := by
          have e : (a+(a+u))^2+u^2 = 2*a^2+2*(a+u)^2 := by grind
          rw [← hu] at e;exact e
        rw [show 5+(a+1)=a+6 by omega,← g];omega
      · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hi
        have g : 2*(6+u)^2+72=(5+(6+u+1))^2+u^2 := by grind
        rw [g];omega
    exact Nat.le_trans (Nat.le_of_eq (by rw [← h])) (step (B-1))
  have u := Nat.mul_le_mul_left C e
  rw [Nat.mul_add,Nat.mul_left_comm C 2,Nat.mul_comm C 72] at u
  omega

namespace Deck
variable (v : Deck K Y H m R w k) (s : Scalars K)

theorem capped {i j t A B n : Nat}
    (h : ∀ q : Path, q.length=v.height → v.Interval q (density j))
    (wide : (density j)^7 ≤ 2^v.height)
    (rad : 484*2^v.height ≤ density j*B^2)
    (small : density j*(B-1)^2 < 484*2^v.height)
    (hb : 2 ≤ B)
    (clockFee : (8^i*v.allowance A)^2 * (2^v.height) ≤ (clock j*t)^2) :
    cap t i j (Port.bill (Port.scans A) (v.accounting s B n)) := by
  have pos : 0 < density j := by
    cases j with
    | zero => exact Nat.zero_lt_one
    | succ j => exact Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (by decide)))
  have u := v.stream s h A B n pos wide rad hb
  have le : density j ≤ 2^v.height := by
    apply Nat.le_trans _ wide
    exact Nat.le_self_pow (by decide) _
  have a := radius le hb small
  apply Nat.le_trans _ clockFee
  apply Nat.le_of_mul_le_mul_left _ (show 0<750^2 by decide)
  calc
    _ = (8^i)^2*(750*Port.bill (Port.scans A) (v.accounting s B n))^2*density j := by
      simp only [Nat.mul_pow];ac_rfl
    _ ≤ (8^i)^2*(v.allowance A*(5+B))^2*density j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u 2))
    _ = (8^i*v.allowance A)^2*(density j*(5+B)^2) := by simp only [Nat.mul_pow];ac_rfl
    _ ≤ (8^i*v.allowance A)^2*(750^2*2^v.height) :=
      Nat.mul_le_mul_left _ (Nat.le_trans a (Nat.mul_le_mul_right _ (by decide)))
    _ = _ := by ac_rfl
#print axioms capped
end Deck
end Graph.Signed.Stationary.Grid.Wire

namespace Graph.Signed.Stationary.Grid.Wire.Series

def cut (C n : Nat) := ((484*n-1)/C).sqrt+1

theorem exact_cut {C n : Nat} (pos : 0<C) (wide : C^7 ≤ n) :
    let d := cut C n
    484*n ≤ C*d^2 ∧ C*(d-1)^2 < 484*n ∧ 2≤d := by
  have le := Nat.le_trans (Nat.le_self_pow (by decide : 7≠0) C) wide
  have lo := (Nat.le_div_iff_mul_le pos).mp (Nat.sqrt_le ((484*n-1)/C))
  have hi := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_sqrt ((484*n-1)/C))
  rw [Nat.mul_comm _ C] at lo hi
  simp only [Nat.succ_eq_add_one] at hi
  have r : 484*n ≤ C*(cut C n)^2 := by unfold cut;rw [Nat.pow_two];omega
  refine ⟨r,?_,?_⟩
  · simp only [cut,Nat.add_sub_cancel,Nat.pow_two];omega
  · apply Nat.le_of_not_lt
    intro e
    have u := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (show cut C n ≤ 1 by omega) 2)
    simp only [Nat.one_pow,Nat.mul_one] at u;omega

theorem positive (j : Nat) : 0 < density j := by
  cases j with
  | zero => exact Nat.zero_lt_one
  | succ j => exact Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (by decide)))

open Lean.Grind PaperCompact.Cross OccupiedCube.Substitute

structure Term (K : Type) [CommRing K] where
  Y : Type
  H : Nat
  m : Nat
  R : Nat
  w : Nat
  k : Nat
  v : Deck K Y H m R w k
  scans : Nat
  length : Nat

namespace Term
variable {K : Type} [CommRing K] (x : Term K)

def Valid (t i j : Nat) :=
  (∀ q : Path, q.length=x.v.height → x.v.Interval q (density j)) ∧
  (density j)^7 ≤ 2^x.v.height ∧
  (8^i*x.v.allowance x.scans)^2 * (2^x.v.height) ≤ (clock j*t)^2

variable (s : Scalars K)

def rows (j : Nat) := x.v.accounting s (cut (density j) (2^x.v.height)) x.length
def cost (j : Nat) := Port.bill (Port.scans x.scans) (x.rows s j)

theorem priced {t i j : Nat} (h : x.Valid t i j) :
    cap t i j (x.cost s j) ∧ ∀ rate, Port.bill (Port.price x.scans rate) (x.rows s j) = 0 := by
  obtain ⟨a,b,c⟩ := exact_cut (positive j) h.2.1
  exact ⟨x.v.capped s h.1 h.2.1 a b c h.2.2,fun rate => x.v.no_child s _ _ _ rate c⟩

theorem total (f : Nat → Nat → Term K) (n : Nat → Nat) (p t : Nat)
    (h : ∀ i, i≤p → ∀ j, j≤n i → (f i j).Valid t i j) :
    81*span (fun i => span (fun j => copies i*(f i j).cost s j) 0 (n i+1)) 0 (p+1) ≤ 117*t :=
  tensor (fun i j => (f i j).cost s j) n p t
    (fun i hi j hj => ((f i j).priced s (h i hi j hj)).1)
#print axioms total
end Term
end Graph.Signed.Stationary.Grid.Wire.Series

namespace EntryClock.Instance
open PhaseClock Lean.Grind Graph.Signed Program
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat)
attribute [local instance] dec
abbrev Vertex := At (Home.Position × Nat) v.cells.Ids
abbrev Incidence := Graph.Paths.Edge v.Vertex (Event v.cells.Ids)

def position (t : Nat) (e : v.Incidence) :=
  Tickets.label ((v.clock q a).names (v.z q)) t v.half v.fetch e

theorem member (t : Nat) (e : v.Incidence)
    (he : e∈(v.tags q a).labels q v.L (v.ρ q) (v.z q) t) :
    v.position q a t e ∈ v.labels q a (.link t) :=
  List.mem_map.mpr ⟨e,he,rfl⟩

def residual (t : Nat) (e : v.Incidence) :=
  Wiring.correction v.forest v.U v.G (Wiring.ordinal v.m) v.ops v.valid v.defect q v.half t e.weight

theorem paired (t : Nat) (ht : t<256*q.D) (e : v.Incidence)
    (x : q.Count → Data (Fin (2^v.bits)) K) (c : q.Count) (i : Fin (2^v.bits)) (d : Nat) :
    (v.ρ q).act ((v.tags q a).decode q v.L (v.ρ q) t ht e.weight) x c i d =
      (v.position q a t e).packet.action (x c) i d + v.residual q t e x c i d :=
  Wiring.split v.forest v.U v.G (Wiring.ordinal v.m) v.ops v.valid v.defect v.large v.b v.small
    q (fun d => decide (a≤d)) v.half v.hh t ht e.weight x c i d

theorem realized (t : Nat) (ht : t<256*q.D) (e : v.Incidence)
    (h k : Nat) (path : PaperCompact.Cross.Path) (hp : path.length=h) (z : Reg)
    (x : q.Count → Data (Fin (2^v.bits)) K) (c : q.Count) (d : Nat) :
    let i := Raw.number path
    let j := Packet.low v.bits (z i)
    let atom := (v.deck q a h k (.link t)).atom path (v.position q a t e)
    (v.ρ q).act ((v.tags q a).translate q v.L (v.ρ q) t ht e).weight x c j d =
      atom.c z * x c (Packet.low v.bits (atom.src z i)) (d ^^^ atom.mask z) +
        v.residual q t e x c j d := by
  intro i j atom
  refine (v.paired q a t ht e x c j d).trans ?_
  exact congrArg (· + v.residual q t e x c j d)
    (Raw.read h k (show 2≤v.markers q a from Nat.le_add_left _ _)
      (v.labels q a (.link t)) path hp (v.position q a t e) z (x c) d).symm

#print axioms realized
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Wiring Graph.Signed
variable {K : Type} [CommRing K] {m : Nat} {a : K} (e : a+a=1) (low : Nat → Bool)
    (g w homeId b : Nat) (fit : w≤g) (l : 10≤m) (small : b<2^(8*m+8))
local notation "F" => Forest.tree e low m
local notation "U₀" => 2^(2*b)
local notation "G₀" => 2^(56*m)
variable (R : Defect (Wiring.Addr (Forest.tree e low m) (2^(2*b)) (2^(56*m))) K)

def dft : Instance K where
  m := m
  b := b
  small := small
  large := l
  forest := F
  ops := Phases.paired a e g w fit (fun i => w*(homeId*2^(2*b+64*m)+i))
  valid := Phases.stable a e g w fit (fun i => w*(homeId*2^(2*b+64*m)+i))
  defect := R
  half := a
  hh := e

def dftStages (hp : 0<b) (s : Mode) :=
  sequence s (Forest.plans m b low l hp) 0

theorem physicalPage (hp : 0<b) (x : EntryClock.Data (PageAddr F U₀ G₀) K) :
    let v := dft e low g w homeId b fit l small R
    let z := splitTape F U₀ G₀ x
    joinTape F U₀ G₀ (v.home.page v.L v.ρ (Forest.plans m b low l hp) 0 z) =
      x + joinTape F U₀ G₀ (0,pull F U₀ G₀ ((many F U₀ G₀ (ordinal m)).product v.ops
        (extend F U₀ G₀ z.1))) :=
  packedTape e low g w homeId b fit hp l small R x

def dftFast (hp : 0<b) (mode : Mode) (h k : Nat)
    (s : OccupiedCube.Substitute.Scalars K) :=
  let v := dft e low g w homeId b fit l small R
  let phases := dftStages low b l hp mode
  fun i : Fin phases.length =>
    let t := phases[i]
    v.fast t.1 t.2.1 h k t.2.2 s
#print axioms dftFast
#print axioms physicalPage
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Graph.Signed Graph.Signed.Stationary.Grid.Wire
open PaperCompact.Cross
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan)
  (low : Nat → Bool) (h k : Nat) (st : EntryClock.Stage)

def lower (j : Nat) := 8*2^j*Forest.scaleAt v.m v.b low

def clipped (j : Nat) :=
  let x := v.deck q (v.lower low j + 1) h k st
  {x with
   grade := fun p _ page r => Home.grade v.massAt v.ceilingAt (v.lower low j) page (r (Raw.number p))
   unit := by intros;unfold Home.grade;split <;> split <;> decide}

theorem clipped_eq (j : Nat) (p : Path) (hp : p.length=h) (x : Control) :
    (v.clipped q low h k st j).score p x =
    Home.grade v.massAt v.ceilingAt (v.lower low j) (x.2.1 (Raw.number p)) (x.2.2 (Raw.number p)) := by
  have a : Raw.owner h (Raw.number p) = p := hp ▸ (Raw.named p).1
  rw [Deck.score,ite_eq_left (show p.length = (v.clipped q low h k st j).height from hp)]
  change Home.grade v.massAt v.ceilingAt (v.lower low j) _ (if some (Raw.owner h (Raw.number p)) =
      some p then x.2.2 (Raw.number p) else 0) = _
  rw [a,ite_eq_left rfl];rfl

theorem rated (e : v.Encoded low) (j : Nat) (p : Path) (hp : p.length=h) :
    (v.clipped q low h k st j).Interval p (Series.density (j+1)) := by
  obtain ⟨ks,sep,cap,sq,read,ceil⟩ := v.field low e h (v.markers q (v.lower low j+1)) p hp
  obtain ⟨pos,fits,upper⟩ := Forest.calibrated low v.b v.large
  rw [← sq] at fits upper
  refine .difference ks _ _ j sep cap pos fits upper ?_
  funext x
  rw [v.clipped_eq q low h k st j p hp,Deck.threshold,read,ceil]
  rfl

def schedule (A n : Nat) : (j : Nat) → Series.Term K
  | 0 => ⟨_,_,_,_,_,_,v.deck q 0 h k st,A,n⟩
  | j+1 => ⟨_,_,_,_,_,_,v.clipped q low h k st j,A,n⟩

theorem scheduled (A n : Nat) (e : v.Encoded low) (j : Nat) (p : Path) (hp : p.length=h) :
    (v.schedule q low h k st A n j).v.Interval p (Series.density j) := by
  cases j with
  | zero =>
    apply Deck.Interval.initial
    intro x
    rw [Deck.score,ite_eq_left (show p.length = (v.schedule q low h k st A n 0).v.height from hp)]
    rfl
  | succ j => exact v.rated q low h k st e j p hp
#print axioms scheduled
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Graph.Signed Graph.Signed.Stationary.Grid.Wire
open PaperCompact.Cross
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan)
  (low : Nat → Bool) (h k : Nat) (st : EntryClock.Stage)
attribute [local instance] dec

def barrier : Nat → Nat
  | 0 => 0
  | j+1 => v.lower low j + 1

def evaluation (j : Nat) :=
  v.home.accepted q v.L (v.ρ q) (fun d => decide (v.barrier low j ≤ d))

def points (j : Nat) := (v.schedule q low h k st 1 0 j).v.score

def project (p : Path) (x : Control) := Packet.low v.bits (x.2.2 (Raw.number p))

theorem point_eq (j : Nat) (p : Path) (hp : p.length=h) (x : Control) :
    v.points q low h k st (j+1) p x =
      Home.grade (Wiring.value v.forest v.U v.G) v.ceilingAt (v.lower low j)
        (x.2.1 (Raw.number p)) (v.project p x) :=
  v.clipped_eq q low h k st j p hp x

theorem endpoint (j : Nat) (p : Path) (hp : p.length=h) (x : Data (Fin (2^v.bits)) K)
    (y : Control) (hy : y.2.1 (Raw.number p) = true)
    (nz : v.evaluation q low j x (v.project p y) ≠ 0) :
    ∃ z, x z ≠ 0 ∧ ∀ r : Control, r.2.1 (Raw.number p) = false → v.project p r = z →
      v.points q low h k st j p r + 1 ≤ v.points q low h k st j p y := by
  cases j with
  | zero =>
    have step := v.cells.raised v.ops v.valid v.defect v.large v.b v.small _
      (Wiring.physicalScore v.forest v.U v.G (Wiring.ordinal v.m))
    obtain ⟨z,_,hx,_⟩ := v.home.degree q v.L (v.ρ q) _ step
      (fun d => decide (v.barrier low 0 ≤ d)) x _ nz
    refine ⟨z,hx,?_⟩
    intro r hr _
    have val (a : Control) : v.points q low h k st 0 p a =
        if a.2.1 (Raw.number p) then 1 else -1 := by
      unfold points
      rw [Deck.score,ite_eq_left (show p.length = (v.schedule q low h k st 1 0 0).v.height from hp)]
      rfl
    rw [val,val,hr,hy];decide
  | succ j =>
    obtain ⟨z,hx,hz⟩ := Wiring.physicalRise v.forest v.U v.G (Wiring.ordinal v.m)
      v.ops v.valid v.defect v.large v.b v.small q v.L (v.ρ q) v.ceilingAt
      (v.lower low j) x (v.project p y) nz
    refine ⟨z,hx,?_⟩
    intro r hr e
    rw [v.point_eq q low h k st j p hp,v.point_eq q low h k st j p hp,e,hr,hy]
    exact hz
#print axioms endpoint
end EntryClock.Instance
end


section
namespace EntryClock.Instance
open PhaseClock Lean.Grind Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid.Wire
open PaperCompact.Cross
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan)
  (low : Nat → Bool) (h k : Nat) (st : EntryClock.Stage)

def gauge (j : Nat) (x : Control) :=
  ((Stationary.leaves [] h).map (fun p => v.points q low h k st j p x)).sum

def sameExcept (p : Path) (x y : Control) :=
  ∀ r ∈ Stationary.leaves [] h, r ≠ p →
    x.2.1 (Raw.number r) = y.2.1 (Raw.number r) ∧ v.project r x = v.project r y

theorem read_same (j : Nat) (p : Path) (hp : p.length=h) (x y : Control)
    (b : x.2.1 (Raw.number p) = y.2.1 (Raw.number p)) (u : v.project p x = v.project p y) :
    v.points q low h k st j p x = v.points q low h k st j p y := by
  cases j with
  | zero =>
    have f : p.length = (v.schedule q low h k st 1 0 0).v.height := hp
    unfold points
    rw [Deck.score,Deck.score,ite_eq_left f,ite_eq_left f]
    change (if x.2.1 (Raw.number p) then (1:Int) else -1) =
      if y.2.1 (Raw.number p) then 1 else -1
    rw [b]
  | succ j =>
    rw [v.point_eq q low h k st j p hp,v.point_eq q low h k st j p hp,b,u]

theorem sum_step {X : Type} (f g : X → Int) (p : X) (xs : List X) (hp : p ∈ xs)
    (h : f p + 1 ≤ g p) (other : ∀ q ∈ xs, q ≠ p → f q = g q) :
    (xs.map f).sum + 1 ≤ (xs.map g).sum := by
  have e (a : X) (ha : a ∈ xs) : f a ≤ g a := by
    by_cases r : a=p
    · subst a;omega
    · exact Int.le_of_eq (other _ ha r)
  induction xs with
  | nil => cases hp
  | cons a xs ih =>
    have u := e a (List.mem_cons_self ..)
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    by_cases l : p∈xs
    · have r := ih l (fun q hq => other q (List.mem_cons_of_mem _ hq))
        (fun q hq => e q (List.mem_cons_of_mem _ hq))
      omega
    · have r := (List.mem_cons.mp hp).resolve_right l
      have eq := List.map_congr_left (f:=f) (g:=g) (l:=xs) (fun q hq =>
        other q (List.mem_cons_of_mem _ hq) (by intro t;exact l (t ▸ hq)))
      rw [eq,← r];omega

theorem advances (j : Nat) (p : Path) (hp : p ∈ Stationary.leaves [] h)
    (x : EntryClock.Data (Fin (2^v.bits)) K) (y : Control) (hy : y.2.1 (Raw.number p) = true)
    (nz : v.evaluation q low j x (v.project p y) ≠ 0) :
    ∃ z, x z ≠ 0 ∧ ∀ r : Control, r.2.1 (Raw.number p) = false → v.project p r = z →
      v.sameExcept h p r y → v.gauge q low h k st j r + 1 ≤ v.gauge q low h k st j y := by
  have atLeaf (t : Path) (ht : t∈Stationary.leaves [] h) : t.length=h := by
    simpa using leaf_len ht
  obtain ⟨z,hz,a⟩ := v.endpoint q low h k st j p (atLeaf p hp) x y hy nz
  refine ⟨z,hz,fun r hr e s => sum_step _ _ p _ hp (a r hr e) ?_⟩
  intro t ht ne
  exact v.read_same q low h k st j t (atLeaf t ht) r y (s t ht ne).1 (s t ht ne).2
#print axioms advances
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Graph.Signed Graph.Signed.Stationary.Grid.Wire
variable {K : Type} [CommRing K] (v : Instance K) (low : Nat → Bool) (mode : Mode)

def tagged : List Plan → Nat → List (Plan × Nat × EntryClock.Stage)
  | [],_ => []
  | q::qs,j => (stages mode q).map (fun s => (q,j,s)) ++ tagged qs (j+1)

def unpack (r : Plan × Nat × EntryClock.Stage) := (r.1,v.barrier low r.2.1,r.2.2)

theorem clock_eq (i : Nat) :
    Forest.firstD v.m v.b low * Series.clock i = v.lower low i := by
  have a : Series.clock i = 2^i := by cases i with
    | zero => rfl
    | succ i => exact Nat.pow_succ'.symm
  rw [a,Forest.firstD,lower,Forest.scaleAt];ac_rfl

theorem annotated (top : Nat) (hp : 0<v.b) (ht : 4096*v.b ≤ top) (z : Nat)
    (hz : 4096*v.b ≤ z) (n j : Nat) (eq : z=v.lower low j)
    (ok : v.barrier low j ≤ z) :
    let ps := Forest.windows v.b top hp ht z hz n
    (tagged mode ps j).map (v.unpack low) = sequence mode ps (v.barrier low j) ∧
    ∀ r ∈ tagged mode ps j, r.1.D ≤ v.lower low r.2.1 ∧ r.2.1 ≤ j+n := by
  induction n generalizing j z with
  | zero =>
    simp only [Forest.windows,tagged,sequence,List.append_nil,List.map_map,
      Function.comp_def,unpack,List.mem_map]
    refine ⟨trivial,?_⟩
    rintro _ ⟨_,_,rfl⟩
    exact ⟨Nat.le_trans (Nat.min_le_right _ _) (Nat.le_of_eq eq),Nat.le_refl _⟩
  | succ n ih =>
    rw [Forest.windows]
    split
    · next h =>
      simp only [tagged,sequence,List.append_nil,List.map_map,
        Function.comp_def,unpack,List.mem_map]
      refine ⟨trivial,?_⟩
      rintro _ ⟨_,_,rfl⟩
      exact ⟨Nat.le_trans h (Nat.le_of_eq eq),Nat.le_add_right _ _⟩
    · have next : v.barrier low (j+1) = z+1 := by rw [barrier,eq]
      have e : z*2 = v.lower low (j+1) := by rw [eq,lower,lower,Nat.pow_succ];ac_rfl
      have u := ih (z*2) (by omega) (j+1) e (by omega)
      simp only [tagged,sequence,List.map_append,List.map_map,Function.comp_def,List.mem_append]
      refine ⟨?_,?_⟩
      · rw [u.1,next,Nat.max_eq_right (show v.barrier low j ≤ z+1 by omega)];rfl
      · intro r hr
        rcases hr with a | a
        · obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
          exact ⟨Nat.le_of_eq eq,Nat.le_add_right _ _⟩
        · exact ⟨(u.2 r a).1,Nat.le_trans (u.2 r a).2 (by omega)⟩

theorem plan (hp : 0<v.b) :
    let ts := tagged mode (Forest.plans v.m v.b low v.large hp) 0
    ts.map (v.unpack low) = dftStages low v.b v.large hp mode ∧
    ∀ r ∈ ts, r.1.D ≤ Forest.firstD v.m v.b low * Series.clock r.2.1 ∧
      r.2.1 ≤ 2*v.b+64*v.m+1 := by
  have a := v.annotated low mode _ hp (Forest.enough v.m v.b low v.large).1 _
    (Forest.enough v.m v.b low v.large).2 (2*v.b+64*v.m+1) 0
    (by simpa [Series.clock] using v.clock_eq low 0) (Nat.zero_le _)
  exact ⟨a.1,fun r hr => by rw [v.clock_eq];simpa using a.2 r hr⟩
#print axioms plan
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Graph.Signed Graph.Signed.Stationary.Grid.Wire
open PaperCompact.Cross OccupiedCube.Substitute
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] {m : Nat} {a : K} (e : a+a=1) (low : Nat → Bool)
    (g w homeId b : Nat) (fit : w≤g) (l : 10≤m) (small : b<2^(8*m+8))
    (R : Defect (Wiring.Addr (Forest.tree e low m) (2^(2*b)) (2^(56*m))) K)

theorem dftEncoded : (dft e low g w homeId b fit l small R).Encoded low :=
  Forest.encoded e low m b

variable (v : Instance K) (q : Plan) (h k : Nat) (st : EntryClock.Stage) (A n j : Nat)

theorem same_graph :
    (v.schedule q low h k st A n j).v.graph = (v.deck q (v.barrier low j) h k st).graph := by
  cases j <;> rfl

theorem same_size :
    (v.schedule q low h k st A n j).v.allowance A =
    (v.deck q (v.barrier low j) h k st).allowance A := by
  cases j <;> rfl

theorem planned (s : Scalars K) (hv : v.Encoded low) (wide : (Series.density j)^7 ≤ 2^h)
    (rate : Nat → Nat) :
    let x := v.schedule q low h k st A n j
    let d := Series.cut (Series.density j) (2^h)
    Port.bill (Port.price A rate) (x.rows s j) = 0 ∧
    750*x.cost s j ≤ (v.deck q (v.barrier low j) h k st).allowance A*(5+d) := by
  intro x d
  have ht : x.v.height=h := by unfold x;cases j <;> rfl
  have ha : x.scans=A := by unfold x;cases j <;> rfl
  have r : ∀ p : Path, p.length=x.v.height → x.v.Interval p (Series.density j) :=
    fun p hp => v.scheduled q low h k st A n hv j p (by rw [← ht];exact hp)
  obtain ⟨rad,_,hd⟩ := Series.exact_cut (Series.positive j) wide
  have hh := x.v.stream s r A d x.length (Series.positive j)
    (by rw [ht];exact wide) (by rw [ht];exact rad) hd
  rw [Series.Term.cost,ha,← v.same_size low q h k st A n j]
  unfold Series.Term.rows
  rw [ht]
  exact ⟨x.v.no_child s _ _ _ rate hd,hh⟩
#print axioms dftEncoded
#print axioms planned
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Graph.Signed Graph.Signed.Stationary.Grid.Wire
open OccupiedCube.Substitute
variable {K : Type} [CommRing K] {v : Instance K} (low : Nat → Bool)

theorem wide {m b h j : Nat} (limit : j ≤ 2*b+64*m+1)
    (room : 7*(14+6*(2*b+64*m)) ≤ h) :
    (Series.density j)^7 ≤ 2^h := by
  cases j with
  | zero => simp only [Series.density,Nat.one_pow];exact Nat.pow_pos (by decide)
  | succ j =>
    rw [Series.density]
    have c := Nat.mul_le_mul_right ((2^j)^6) (show 96^2 ≤ 2^14 by decide)
    have a := Nat.pow_le_pow_left c 7
    rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_mul] at a
    rw [← Nat.pow_mul 2 j 6];exact Nat.le_trans a (Nat.pow_le_pow_right (by decide) (by omega))

theorem geometricRoom (h H : Nat) (stage : 64*v.m≤v.b) (large : 700*v.b ≤ H)
    (long : 2^H≤(2^h)^4) : 7*(14+6*(2*v.b+64*v.m)) ≤ h := by
  have l := v.large
  have a : H≤h*4 := by
    rw [← Nat.pow_mul] at long
    exact Nat.le_of_not_lt (fun e => Nat.not_lt_of_ge long (Nat.pow_lt_pow_right (by decide) e))
  omega

theorem emitted (hv : v.Encoded low) (hp : 0<v.b)
    (h k A n : Nat) (mode : Mode) (s : Scalars K) (rate : Nat → Nat)
    (room : 7*(14+6*(2*v.b+64*v.m)) ≤ h)
    (q : Plan) (a : Nat) (st : EntryClock.Stage)
    (mem : (q,a,st) ∈ dftStages low v.b v.large hp mode) :
    ∃ j, a = v.barrier low j ∧ q.D ≤ Forest.firstD v.m v.b low * Series.clock j ∧
      let x := v.schedule q low h k st A n j
      x.v.graph = (v.deck q a h k st).graph ∧
      Port.bill (Port.price A rate) (x.rows s j) = 0 ∧
      750*x.cost s j ≤ (v.deck q a h k st).allowance A*
        (5+Series.cut (Series.density j) (2^h)) := by
  have pl := v.plan low mode hp
  rw [← pl.1] at mem
  obtain ⟨⟨p,j,y⟩,hm,e⟩ := List.mem_map.mp mem
  change (p,v.barrier low j,y) = (q,a,st) at e
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
  have u := pl.2 _ hm
  exact ⟨j,rfl,u.1,v.same_graph low _ h k _ A n j,
    v.planned low _ h k _ A n j s hv (wide u.2 room) rate⟩
#print axioms emitted
end EntryClock.Instance

namespace Graph.Signed
open Lean.Grind Lean.Grind.Semiring Graph.Paths
variable {K : Type} [CommRing K] {m : Nat}

namespace Scope

def Site (P : Scope → Prop) (e : Payload K) := ∃ s, P s ∧ Covers s e
def Local (P : Scope → Prop) (q : V m → Nat) (k : Nat) (e : Move K m) :=
  q e.src = k ∧ q e.dst = k+1 ∧ e.src.1 = e.dst.1 ∧ Site P e.weight

def Positioned (q : V m → Nat) (k : Nat) : (Scope → Prop) → Family K m → Prop
  | P,.raw es => ∀ e ∈ es, Local P q k e
  | P,.join l r => Positioned q k P l ∧ Positioned q k P r
  | P,.prep i _ e => Positioned q k (fun s => P s ∧ s.sites i ∧ s.guard ≠ some i) e

theorem locate {q : V m → Nat} {k : Nat} {P : Scope → Prop} {u : Family K m}
    (h : Positioned q k P u) (w : Nat) (t : K) :
    ∀ e ∈ u.edges w t, Local P q k e := by
  induction u generalizing P with
  | raw es => exact h
  | join l r ih jh =>
    intro e he
    rw [Family.edges,List.mem_append] at he
    exact he.elim (ih h.1 e) (jh h.2 e)
  | prep i c e ih =>
    intro f hf
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hf
    obtain ⟨a,b,z,s,⟨p,g,u⟩,y⟩ := ih h v hv
    exact ⟨a,b,z,s,p,dress_ok g u _ _ _ y⟩

def Separable (P : Nat → Scope → Prop) :=
  ∀ i j, i < j → ∀ a b, P i a → P j b → a.Apart b

theorem Separable.split {P : Nat → Scope → Prop} (h : Separable P)
    {i j : Nat} (hi : i < j) {u v : Payload K} (a : Site (P i) u) (b : Site (P j) v) :
    Separated u v := by
  obtain ⟨s,x,y⟩ := a
  obtain ⟨r,z,t⟩ := b
  exact separate y t (h _ _ hi s r x z)

end Scope

namespace Shared
variable {P : Shared K m} {q : V m → Nat} {Z : Nat → Scope → Prop}

structure Raw (P : Shared K m) (q : V m → Nat) (Z : Nat → Scope → Prop) : Prop where
  separate : Scope.Separable Z
  first : ∀ u ∈ P.first, q u.1 = 0 ∧ Scope.Site (Z 0) u.2
  mid : ∀ i, i < P.depth → Scope.Positioned q i (Z (i+1)) (P.links i)
  last : ∀ u ∈ P.last, q u.1 = P.depth ∧ Scope.Site (Z (P.depth+1)) u.2

theorem Raw.check (h : Raw P q Z) (w : Nat) (t : K) : (P.plan w t).Check q := by
  constructor
  · exact fun u hu => (h.first u hu).1
  · intro i hi e he
    obtain ⟨a,b,c,d⟩ := Scope.locate (h.mid i hi) w t _ he
    refine ⟨a,b,c,?_,?_⟩
    · exact fun u hu => h.separate.split (Nat.zero_lt_succ i) (h.first u hu).2 d
    · intro j hj f hf
      exact h.separate.split (Nat.succ_lt_succ hj)
        (Scope.locate (h.mid j (Nat.lt_trans hj hi)) w t f hf).2.2.2 d
  · intro u hu
    obtain ⟨a,b⟩ := h.last u hu
    refine ⟨a,?_,?_⟩
    · exact fun v hv => h.separate.split (Nat.zero_lt_succ _) (h.first v hv).2 b
    · intro i hi e he
      exact h.separate.split (Nat.succ_lt_succ hi) (Scope.locate (h.mid i hi) w t e he).2.2.2 b

#print axioms Raw.check
end Shared
end Graph.Signed

namespace Graph.Signed.Home
open Lean.Grind Lean.Grind.Semiring Graph.Paths
variable {K : Type} [CommRing K] {m : Nat} {F R : Nat → Prop} {z : A K Data}


structure Probe (F R : Nat → Prop) (z : A K Data) : Prop where
  marker : ∀ {n} (v : V n), z*g v = g v*z
  start : ∀ {n} (v : V n), ¬ F v.1 → ∀ s, z*a s v = a s v*z
  finish : ∀ {n} (v : V n), ¬ F v.1 → ∀ s, z*b s v = b s v*z
  atom : ∀ p : Atom K, Uses p (fun i => ¬ R i) → z*act p = act p*z

def Away (R : Nat → Prop) (s : Scope) := ∀ i, s.sites i → ¬ R i

theorem Probe.payload (h : Probe F R z) {u : Payload K} (hu : Scope.Site (Away R) u) :
    z * weight u = weight u * z := by
  obtain ⟨s,e,c⟩ := hu
  exact commuteTotal z act u fun p hp => h.atom p (Scope.wider (c p hp).1 e)

theorem Probe.ends (h : Probe F R z) (s : Mode) (u : Pin K m)
    (hf : ¬ F u.1.1) (hu : Scope.Site (Away R) u.2) :
    z * run (beginTable s u) = run (beginTable s u) * z ∧
    z * run (endTable s u) = run (endTable s u) * z := by
  rw [starts,Graph.Signed.ends]
  exact ⟨prod (prod (h.marker u.1) (h.start _ hf s)) (h.payload hu),
    prod (prod (h.finish _ hf s) (h.marker u.1)) (h.payload hu)⟩

theorem Probe.prepared (h : Probe F R z) {u : Family K m} {q : V m → Nat} {k : Nat}
    (hu : Scope.Positioned q k (Away R) u) (w : Nat) (t : K) :
    z * u.code.value (Key.prep w t) = u.code.value (Key.prep w t) * z := by
  rw [Family.same,batch _ _ _ _ steps]
  apply commuteTotal
  intro e he
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
  exact prod (prod (h.marker v.dst) (h.marker v.src))
    (h.payload (Scope.locate hu w t v hv).2.2.2)


theorem raiseProbe (v : V m) (u : Payload K) (hv : F v.1) (hu : ∀ p ∈ u, Uses p R) :
    Probe F R (b .forward v * weight u) := by
  constructor
  · intro n w
    have e : (g w : A K Data) * b .forward v = b .forward v * g w := by
      apply Op.point; intro f x
      simp only [Op.mul_apply,g,b]; split <;> simp [twist] <;> grind
    exact (prod e ((bare .forward u).marker w).symm).symm
  · intro n w hw s
    have ne : w.1 ≠ v.1 := fun e => hw (e.symm ▸ hv)
    have e : (a s w : A K Data) * b .forward v = b .forward v * a s w := by
      apply Op.point; intro f x
      cases s <;> simp only [Op.mul_apply,a,b] <;> split <;> simp [Bits.flip,ne,twist] <;> grind
    exact (prod e ((bare s u).start w).symm).symm
  · intro n w hw s
    have ne : w.1 ≠ v.1 := fun e => hw (e.symm ▸ hv)
    have e : (b s w : A K Data) * b .forward v = b .forward v * b s w := by
      apply Op.point; intro f x
      cases s
      · simp only [Op.mul_apply,b,Bits.swap x.2.1 w.1 v.1,
          show Bits.flip x.2.1 v.1 w.1 = x.2.1 w.1 by simp [Bits.flip,ne],
          show Bits.flip x.2.1 w.1 v.1 = x.2.1 v.1 by simp [Bits.flip,Ne.symm ne]]
        split <;> split <;> rfl
      · simp only [Op.mul_apply,b]; split <;> simp [twist] <;> grind
    exact (prod e ((bare s u).finish w).symm).symm
  · intro p hp
    refine (prod ((direct p .forward).finish v) (commuteTotal _ act u ?_)).symm
    exact fun q hq => Compatible.comm (.inl ⟨_,_,hp,hu q hq,fun _ e => e⟩)

def cut (K : Type) [CommRing K] (test : Bits.Word → Reg → Bool) : A K Data where
  app f x := if test x.2.1 x.2.2.1 then f x else 0
  linear _ _ _ := by split <;> grind

theorem gradeProbe (K : Type) [CommRing K] (test : Bits.Word → Reg → Bool)
    (ht : ∀ x y r s, (∀ i, F i → x i = y i) → (∀ j, R j → r j = s j) → test x r = test y s) :
    Probe F R (cut K test) := by
  constructor
  · intro n v
    apply Op.point; intro f x
    simp only [Op.mul_apply,g,cut]; split <;> simp [twist] <;> grind
  · intro n v _ s
    apply Op.point; intro f x
    cases s <;> simp only [Op.mul_apply,a,cut] <;> first | rfl | split <;> simp [twist] <;> grind
  · intro n v h s
    apply Op.point; intro f x
    have e := ht (Bits.flip x.2.1 v.1) x.2.1 x.2.2.1 x.2.2.1 (by
      intro i hi
      simp [Bits.flip,show i ≠ v.1 from fun a => h (a ▸ hi)]) (fun _ _ => rfl)
    cases s <;> simp only [Op.mul_apply,b,cut,e] <;> split <;> simp [twist] <;> grind
  · intro p hp
    apply Op.point; intro f x
    have e := ht x.2.1 x.2.1 (p.src x.2.2.1) x.2.2.1 (fun _ _ => rfl)
      (fun i hi => hp.1 _ i (fun hn => hn hi))
    simp only [Op.mul_apply,act,cut,e]
    split <;> simp [mul_zero]

#print axioms Probe.prepared
#print axioms raiseProbe
#print axioms gradeProbe
end Graph.Signed.Home

namespace Graph.Signed.Home
open Lean.Grind Lean.Grind.Semiring Graph.Paths Graph.Slices
section
variable {B : Type} [Ring B] {z x y : B}

theorem diff (a : z*x=x*z) (b : z*y=y*z) : z*(x-y)=(x-y)*z := by
  rw [Ring.sub_eq_add_neg,left_distrib,right_distrib,Ring.mul_neg,Ring.neg_mul,a,b]

theorem pass {M : B} {L : Nat → B} (hm : z*M=M*z) (d : Nat)
    (hl : ∀ i, i<d → z*L i=L i*z) (u : Nat → B) (hu : ∀ i, z*u i=u i*z) :
    ∀ i, z*applyLayers M L d u i=applyLayers M L d u i*z := by
  induction d generalizing u with
  | zero => exact fun i => prod hm (hu i)
  | succ d ih =>
    have hx := hl d (Nat.lt_succ_self d)
    have hp := ih (fun i hi => hl i (by omega)) (pull (L d) u) (by
      intro n
      induction n with
      | zero => exact hu 0
      | succ n j => exact diff (hu _) (prod hx j))
    intro i
    rw [applyLayers]
    cases i with
    | zero => rw [push,mul_zero,add_zero,hp]
    | succ i => rw [push,left_distrib,right_distrib,hp,prod hx (hp i)]

theorem sweep {M J : B} {L : Nat → B} (hm : z*M=M*z) (hj : z*J=J*z) (d : Nat)
    (hl : ∀ i, i<d → z*L i=L i*z) (u : Nat → B) (hu : ∀ i, z*u i=u i*z) (i : Nat) :
    z*bracket M L d J u i = bracket M L d J u i*z :=
  diff (prod hj (pass hm d hl u hu i))
    (pass hm d hl (fun n => J*u n) (fun n => prod hj (hu n)) i)
end

variable {K : Type} [CommRing K] {m : Nat} {F R : Nat → Prop} {z : A K Data}

structure Outside (F R : Nat → Prop) (P : Shared K m) (q : V m → Nat) : Prop where
  first : ∀ u ∈ P.first, ¬ F u.1.1 ∧ Scope.Site (Away R) u.2
  mid : ∀ i, i < P.depth → Scope.Positioned q i (Away R) (P.links i)
  last : ∀ u ∈ P.last, ¬ F u.1.1 ∧ Scope.Site (Away R) u.2

theorem Probe.allCoefficients (h : Probe F R z) {P : Shared K m} {q : V m → Nat}
    (ok : Outside F R P q) (s : Mode) (w : Nat) (t : K) (j i : Nat) :
    let Q := P.plan w t
    let out := bracket (run (Q.init s)) (fun k => (P.links k).code.value (Key.prep w t))
      Q.depth (run (Q.exit s)) (pulse j 1) i
    z*out = out*z := by
  dsimp only
  apply sweep
  · rw [Plan.init_eq]
    apply commuteTotal
    intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    rw [← starts]
    exact (h.ends s u (ok.first u hu).1 (ok.first u hu).2).1
  · rw [Plan.exit_eq]
    apply commuteTotal
    intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    rw [← Graph.Signed.ends]
    exact (h.ends s u (ok.last u hu).1 (ok.last u hu).2).2
  · exact fun k hk => h.prepared (ok.mid k hk) w t
  · intro k; unfold pulse; split <;> simp [mul_zero,zero_mul,mul_one,one_mul]

#print axioms Probe.allCoefficients
end Graph.Signed.Home

namespace Threshold
variable {R : Type} [Lean.Grind.Ring R] {α β : Type}

def u (R : Type) [Lean.Grind.Ring R] : Nat → Nat → R
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 0
  | t+1, m+1 => u R t m - u R (t+1) m

theorem pair (t m : Nat) : u R (t+1) m + u R (t+1) (m+1) = u R t m := by
  conv => lhs; rhs; rw [u]
  grind

theorem low {t m : Nat} (h : m < t) : u R t m = 0 := by
  induction m generalizing t with
  | zero => cases t with
    | zero => omega
    | succ => rfl
  | succ m ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [u, ih (show m < t by omega), ih (show m < t+1 by omega)]
      grind

def sum : List α → (α → R) → R
  | [], _ => 0
  | x :: xs, f => f x + sum xs f

theorem single (x : α) (f : α → R) : sum [x] f = f x := by
  simp only [sum]
  grind
theorem add (xs : List α) (f g : α → R) :
    sum xs f + sum xs g = sum xs (fun x => f x + g x) := by
  induction xs with
  | nil => simp only [sum]; grind
  | cons x xs ih => simp only [sum]; grind
theorem append (xs ys : List α) (f : α → R) :
    sum (xs ++ ys) f = sum xs f + sum ys f := by
  induction xs with
  | nil => simp only [List.nil_append, sum]; grind
  | cons x xs ih => simp only [List.cons_append, sum, ih]; grind
theorem mapped (xs : List α) (g : α → β) (f : β → R) :
    sum (xs.map g) f = sum xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sum, ih]
theorem zeroes (xs : List α) : sum xs (fun _ => (0 : R)) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sum, ih]; grind
theorem left (xs : List α) (f : α → R) (c : R) :
    sum xs (fun x => c * f x) = c * sum xs f := by
  induction xs with
  | nil => simp only [sum]; grind
  | cons x xs ih => simp only [sum, ih]; grind
theorem right (xs : List α) (f : α → R) (c : R) :
    sum xs (fun x => f x * c) = sum xs f * c := by
  induction xs with
  | nil => simp only [sum]; grind
  | cons x xs ih => simp only [sum, ih]; grind


abbrev Mask := List Bool
def marks : Mask → Nat
  | [] => 0
  | false::m => marks m
  | true::m => marks m + 1

def hits : List (Option α) → Nat
  | [] => 0
  | none::xs => hits xs
  | some _::xs => hits xs + 1

def masks : List (Option α) → List Mask
  | [] => [[]]
  | none::xs => (masks xs).map (false :: ·)
  | some _::xs => (masks xs).map (false :: ·) ++ (masks xs).map (true :: ·)

theorem inner (xs : List (Option α)) (t : Nat) :
    sum (masks xs) (fun m => u R t (marks m)) = if t ≤ hits xs then 1 else 0 := by
  induction xs generalizing t with
  | nil =>
    rw [masks, single]
    cases t <;> simp [marks, hits, u]
  | cons x xs ih =>
    cases x with
    | none => rw [masks, mapped]; exact ih t
    | some x =>
      rw [masks, append, mapped, mapped]
      cases t with
      | zero =>
        simp only [marks, u, zeroes, Nat.zero_le, ↓reduceIte]
        have h := ih 0
        simp only [Nat.zero_le, ↓reduceIte] at h
        grind
      | succ t =>
        rw [add]
        simp only [marks, pair, hits, Nat.succ_le_succ_iff]
        exact ih t


abbrev Block (α : Type) := List (Option α)

def tuples : List (Block α) → List (List Mask)
  | [] => [[]]
  | b::bs => (masks b).flatMap (fun m => (tuples bs).map (m :: ·))

theorem bind_sum (xs : List α) (g : α → List β) (f : β → R) :
    sum (xs.flatMap g) f = sum xs (fun x => sum (g x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, append, sum, ih]

def blocks (t : Nat) (bs : List (Block α)) : List (Option Unit) :=
  bs.map fun b => if t ≤ hits b then some () else none

def eligible (t : Nat) (bs : List (Block α)) := hits (blocks t bs)

def flags : List Mask → Nat
  | [] => 0
  | m::ms => if marks m = 0 then flags ms else flags ms + 1

def factor (R : Type) [Lean.Grind.Ring R] (t : Nat) : List Mask → R
  | [] => 1
  | m::ms => if marks m = 0 then factor R t ms else u R t (marks m) * factor R t ms

def weighted (t : Nat) (f : Nat → R) (ms : List Mask) :=
  factor R t ms * f (flags ms)

theorem weighted_cons {t : Nat} (ht : 0 < t) (f : Nat → R) (m : Mask) (ms : List Mask) :
    weighted t f (m::ms) =
    u R 0 (marks m) * weighted t f ms +
    u R t (marks m) * weighted t (fun j => f (j+1)) ms := by
  simp only [weighted, factor, flags]
  cases hm : marks m with
  | zero =>
    simp only [↓reduceIte, u, low ht]
    grind
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, u]
    grind

theorem nested {t : Nat} (ht : 0 < t) (bs : List (Block α)) (f : Nat → R) :
    sum (tuples bs) (weighted t f) = sum (masks (blocks t bs)) (fun m => f (marks m)) := by
  induction bs generalizing f with
  | nil =>
    rw [tuples, single, blocks, List.map_nil, masks, single]
    simp only [weighted, factor, flags, marks]
    grind
  | cons b bs ih =>
    rw [tuples, bind_sum]
    simp only [mapped, weighted_cons ht, ← add, left, ih, right, inner]
    simp only [blocks, List.map_cons, Nat.zero_le, ↓reduceIte]
    split
    · rw [masks, append, mapped, mapped]
      simp only [marks]
      grind
    · rw [masks, mapped]
      simp only [marks]
      grind

def lambda (R : Type) [Lean.Grind.Ring R] (t a : Nat) (ms : List Mask) : R :=
  if flags ms = 0 then 1 else -(factor R t ms * u R a (flags ms))

theorem no_flags (t : Nat) (ms : List Mask) (h : flags ms = 0) :
    factor R t ms = 1 := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [flags] at h
    rw [factor]
    split
    · apply ih; split at h <;> omega
    · split at h <;> grind

theorem bypass {a : Nat} (ha : 0 < a) (t : Nat) (ms : List Mask) :
    lambda R t a ms = weighted t (u R 0) ms + weighted t (fun j => -(u R a j)) ms := by
  simp only [lambda, weighted]
  cases h : flags ms with
  | zero =>
    rw [no_flags t ms h, low ha, u]
    grind
  | succ k => rw [u]; grind

theorem negative (xs : List α) (f : α → R) :
    sum xs (fun x => -(f x)) = -sum xs f := by
  induction xs with
  | nil => simp only [sum]; grind
  | cons x xs ih => simp only [sum, ih]; grind

theorem accepted {a t : Nat} (ha : 0 < a) (ht : 0 < t) (bs : List (Block α)) :
    sum (tuples bs) (lambda R t a) = if eligible t bs < a then 1 else 0 := by
  rw [show lambda R t a = fun ms => weighted t (u R 0) ms + weighted t (fun j => -(u R a j)) ms from funext (bypass ha t)]
  rw [← add, nested ht, nested ht, negative _ (fun m => u R a (marks m)), inner, inner, eligible]
  simp only [Nat.zero_le, ↓reduceIte]
  split <;> split <;> grind

def compatible : Block α → Mask → Prop
  | [], [] => True
  | _::xs, false::m => compatible xs m
  | some _::xs, true::m => compatible xs m
  | _, _ => False

theorem mask_exact (xs : Block α) (m : Mask) : m ∈ masks xs ↔ compatible xs m := by
  induction xs generalizing m with
  | nil => cases m <;> simp [masks, compatible]
  | cons x xs ih =>
    cases m with
    | nil => cases x <;> simp [masks, compatible]
    | cons y m => cases x <;> cases y <;> simp [masks, compatible, ih]

theorem mask_bound (xs : Block α) (m : Mask) (h : m ∈ masks xs) : marks m ≤ hits xs := by
  rw [mask_exact] at h
  induction xs generalizing m with
  | nil => cases m <;> simp_all [marks, hits, compatible]
  | cons x xs ih =>
    cases m with
    | nil => simp [compatible] at h
    | cons y m =>
      cases x <;> cases y <;> simp only [compatible, marks, hits] at * <;> grind


def enough (t : Nat) : List Mask → Bool
  | [] => true
  | m::ms => (decide (marks m = 0) || decide (t ≤ marks m)) && enough t ms

def keep (t a : Nat) (ms : List Mask) :=
  decide (flags ms = 0) || (decide (a ≤ flags ms) && enough t ms)

theorem small_factor (t : Nat) (ms : List Mask) (h : enough t ms = false) :
    factor R t ms = 0 := by
  induction ms with
  | nil => simp [enough] at h
  | cons m ms ih =>
    rw [enough] at h
    rw [factor]
    split
    · apply ih
      grind
    · by_cases hl : marks m < t
      · rw [low hl]
        grind
      · have hh : enough t ms = false := by grind
        rw [ih hh]
        grind

theorem discarded (t a : Nat) (ms : List Mask) (h : keep t a ms = false) :
    lambda R t a ms = 0 := by
  unfold keep at h
  unfold lambda
  split
  · grind
  · by_cases hl : flags ms < a
    · rw [low hl]; grind
    · rw [small_factor t ms (by grind)]; grind

theorem prune (t a : Nat) (xs : List (List Mask)) :
    sum (xs.filter (keep t a)) (lambda R t a) = sum xs (lambda R t a) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons, sum]
    split
    · rw [sum, ih]
    · rw [ih, discarded t a x (by grind)]
      grind

theorem filtered_acceptance {a t : Nat} (ha : 0 < a) (ht : 0 < t) (bs : List (Block α)) :
    sum ((tuples bs).filter (keep t a)) (lambda R t a) =
    if eligible t bs < a then 1 else 0 := by
  rw [prune, accepted ha ht]

#print axioms pair
#print axioms low
#print axioms mask_exact
#print axioms mask_bound
#print axioms inner
#print axioms nested
#print axioms accepted
#print axioms filtered_acceptance

def matchAll : List (Block α) → List Mask → Prop
  | [], [] => True
  | b::bs, m::ms => compatible b m ∧ matchAll bs ms
  | _, _ => False

theorem tuples_exact (bs : List (Block α)) (ms : List Mask) :
    ms ∈ tuples bs ↔ matchAll bs ms := by
  induction bs generalizing ms with
  | nil => cases ms <;> simp [tuples, matchAll]
  | cons b bs ih =>
    cases ms with
    | nil => simp [tuples, matchAll]
    | cons m ms => simp [tuples, mask_exact, matchAll, ih]

theorem retained_exact (t a : Nat) (bs : List (Block α)) (ms : List Mask) :
    ms ∈ (tuples bs).filter (keep t a) ↔
      matchAll bs ms ∧ (flags ms = 0 ∨ a ≤ flags ms ∧ enough t ms = true) := by
  simp [tuples_exact, keep]

theorem paper {b D : Nat} (hb : 0 < b) (hD : 0 < D) (bs : List (Block α)) :
    let t := 29*b
    let a := (D + (64*b - 1)) / (64*b)
    sum ((tuples bs).filter (keep t a)) (lambda R t a) =
      if eligible t bs < a then 1 else 0 := by
  apply filtered_acceptance
  · apply (Nat.le_div_iff_mul_le (show 0 < 64*b by omega)).mpr
    omega
  · omega

#print axioms retained_exact
#print axioms paper

end Threshold



namespace PhaseClock.Plan
open Threshold
variable {α : Type} (p : Plan)

def positions : Nat → Block α → List Nat
  | _, [] => []
  | i, none :: xs => positions (i+1) xs
  | i, some _ :: xs => i :: positions (i+1) xs

def ticks : List (Block α) → List Nat
  | [] => []
  | xs::bs => positions 0 xs ++ (ticks bs).map (· + (64*p.b))

theorem short (xs : Block α) : hits xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => cases x <;> simp only [hits,List.length_cons] <;> omega

theorem shifted (ts cs ds : List Nat) (v : Nat) (ok : p.raw ts cs = some ds) :
    p.raw (ts.map (· + 64*p.b)) (v::cs) = some (v::ds) := by
  induction ts generalizing cs with
  | nil =>
    simp only [raw,Option.some.injEq] at ok
    rw [ok]
    rfl
  | cons t ts ih =>
    rw [raw, Option.bind_eq_some_iff] at ok
    obtain ⟨ys,a,e⟩ := ok
    have pos := p.pos
    rw [List.map_cons, raw, Nat.add_div_right _ (by omega),increment,a]
    exact ih ys e

theorem first (xs : Block α) (i v : Nat) (cs ts : List Nat)
    (fit : i + xs.length ≤ 64*p.b) :
    p.raw (positions i xs ++ ts) (v::cs) = p.raw ts ((v+hits xs)::cs) := by
  induction xs generalizing i v with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at fit
    cases x with
    | none => exact ih (i+1) v (by omega)
    | some x =>
      rw [positions,List.cons_append,raw,Nat.div_eq_of_lt (show i < 64*p.b by omega),increment]
      change p.raw (positions (i+1) xs ++ ts) ((v+1)::cs) = _
      rw [ih _ _ (by omega),hits,show v+1+hits xs = v+(hits xs+1) by omega]

theorem histogram (bs : List (Block α)) (cap : ∀ xs ∈ bs, xs.length ≤ 64*p.b) :
    p.raw (p.ticks bs) (List.replicate bs.length 0) = some (bs.map hits) := by
  induction bs with
  | nil => rfl
  | cons x bs ih =>
    rw [ticks,List.length_cons,List.replicate_succ,List.map_cons,
      p.first _ _ _ _ _ (by simpa using cap x (by simp)),Nat.zero_add]
    exact p.shifted _ _ _ _ (ih (fun xs hx => cap xs (List.mem_cons_of_mem _ hx)))

theorem high_hits (bs : List (Block α)) :
    p.high (bs.map hits) = eligible (29*p.b) bs := by
  unfold high eligible blocks
  induction bs with
  | nil => rfl
  | cons x bs ih =>
    by_cases h : 29*p.b ≤ hits x
    · simp [h,hits,ih]
    · simp [h,hits,ih]


theorem mass (ts cs ds : List Nat) (e : p.raw ts cs = some ds) :
    ds.sum = cs.sum + ts.length := by
  induction ts generalizing cs with
  | nil => cases e;rfl
  | cons t ts ih =>
    rw [raw,Option.bind_eq_some_iff] at e
    obtain ⟨d,f,k⟩ := e
    rw [List.length_cons,ih d k,incrementSum f]
    omega

theorem admit_hits (bs : List (Block α)) (len : bs.length = p.B)
    (cap : ∀ xs ∈ bs, xs.length ≤ 64*p.b) :
    p.accepts (p.ticks bs) = true ↔ eligible (29*p.b) bs < p.threshold := by
  have hist := p.histogram bs cap
  rw [len] at hist
  simp only [accepts,hist,decide_eq_true_eq,← p.high_hits,← p.below]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  have bound : ∀ z ∈ bs.map hits, z ≤ 64*p.b := by
    intro z hz
    obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp hz
    exact Nat.le_trans (short xs) (cap xs hx)
  have r := survivor _ _ _ bound p.size (by rw [List.length_map,len];exact p.storage) h
  have := p.mass _ _ _ hist
  omega

theorem agreement (R : Type) [Lean.Grind.Ring R] (bs : List (Block α))
    (len : bs.length = p.B) (cap : ∀ xs ∈ bs, xs.length ≤ 64*p.b) :
    sum ((tuples bs).filter (keep (29*p.b) p.threshold)) (lambda R (29*p.b) p.threshold) =
      if p.accepts (p.ticks bs) then 1 else 0 := by
  have pos := p.pos
  have ht : 0 < p.threshold := Nat.zero_lt_succ _
  rw [filtered_acceptance ht (by omega)]
  simp only [p.admit_hits bs len cap]

#print axioms histogram
#print axioms admit_hits
#print axioms agreement


end PhaseClock.Plan

namespace Chirp
open Lean.Grind Lean.Grind.Semiring Lean.Grind.Ring Window
variable {K : Type} [CommRing K]

def C (r x : Nat) : K := sign r (x%2^r) (x/2^r)

theorem signSq (r x y : Nat) : (sign r x y : K)*sign r x y = 1 := by
  induction r generalizing x y with
  | zero => simp [sign,one_mul]
  | succ r ih =>
    rw [sign]
    have h := ih (x/2) (y/2)
    split <;> grind

theorem sq (r x : Nat) : (C r x : K)*C r x = 1 := signSq ..

theorem flip (r a b z : Nat) :
    (sign r (a ^^^ b) z : K) = sign r a z * sign r b z := by
  induction r generalizing a b z with
  | zero => simp [sign,one_mul]
  | succ r ih =>
    simp only [sign,Nat.xor_div_two,Table.low,ih]
    split <;> split <;> split <;> first | omega | grind

theorem sym (r x y : Nat) : (sign r x y : K) = sign r y x := by
  induction r generalizing x y with
  | zero => rfl
  | succ r ih =>
    simp only [sign,ih (x/2) (y/2),and_comm]

theorem flipR (r z a b : Nat) :
    (sign r z (a ^^^ b) : K) = sign r z a * sign r z b := by
  rw [sym,flip,sym r a,sym r b]

def polar (r x y : Nat) : K :=
  sign r (x%2^r) (y/2^r) * sign r (y%2^r) (x/2^r)

theorem divX (r x y : Nat) : (x ^^^ y)/2^r = (x/2^r ^^^ y/2^r) := by
  rw [← Nat.shiftRight_eq_div_pow,Nat.shiftRight_xor_distrib,
    Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]

theorem prod (r x y : Nat) :
    (C r (x ^^^ y) : K) = C r x*C r y*polar r x y := by
  unfold C polar
  rw [Nat.xor_mod_two_pow,divX,flip,flipR,flipR]
  grind

theorem polarX (r x y z : Nat) :
    (polar r x (y ^^^ z) : K) = polar r x y * polar r x z := by
  unfold polar
  rw [Nat.xor_mod_two_pow,divX,flip,flipR]
  grind

theorem cancel (r m n : Nat) : (polar r m n : K)*C r (m ^^^ n) = C r m*C r n := by
  rw [prod]
  have h : (polar r m n : K) * polar r m n = 1 := by
    unfold polar
    rw [mul_assoc,← mul_assoc (sign r (n%2^r) (m/2^r)),CommRing.mul_comm (sign r (n%2^r) (m/2^r)),
      mul_assoc _ (sign r (n%2^r) (m/2^r)),signSq,mul_one,signSq]
  grind

theorem triple (r t m n : Nat) :
    (C r t : K)*C r (t ^^^ m)*C r (t ^^^ n) =
      polar r m n*C r (t ^^^ (m ^^^ n)) := by
  rw [prod r t m,prod r t n,prod r t (m ^^^ n),polarX]
  have h := sq (K:=K) r t
  have p := cancel (K:=K) r m n
  grind

#print axioms triple
end Chirp

namespace Chirp
open Lean.Grind Lean.Grind.Semiring Lean.Grind.Ring Window
variable {K : Type} [CommRing K]

theorem swap (f : Nat → Nat → K) (n k : Nat) :
    sum (fun i => sum (f i) k) n = sum (fun j => sum (fun i => f i j) n) k := by
  induction n with
  | zero =>
    simp only [sum]
    induction k with
    | zero => rfl
    | succ k ih => rw [sum,add_zero,← ih]
  | succ n ih =>
    rw [sum,ih,Pair.add]
    exact sum_congr fun _ _ => rfl

theorem extend (f : Nat → K) (n k : Nat) :
    sum f (n+k) = sum f n + sum (fun j => f (n+j)) k := by
  induction k with
  | zero => simp only [sum,add_zero]
  | succ k ih => rw [← Nat.add_assoc,sum,ih,sum,add_assoc]

theorem rectangle (f : Nat → K) (n k : Nat) :
    sum f (n*k) = sum (fun j => sum (fun i => f (j*k+i)) k) n := by
  induction n with
  | zero => rw [Nat.zero_mul];rfl
  | succ n ih => rw [Nat.succ_mul,extend,ih,sum]

theorem translate (f : Nat → K) (n t : Nat) (h : t < 2^n) :
    sum (fun i => f (i ^^^ t)) (2^n) = sum f (2^n) := by
  induction n generalizing t f with
  | zero =>
    have e : t=0 := by omega
    simp only [e,Nat.xor_zero]
  | succ n ih =>
    rw [Nat.pow_succ,Pair.pairs,Pair.pairs]
    have b := Table.half_bound h
    conv => rhs; rw [← ih _ (t/2) b]
    apply sum_congr
    intro i _
    generalize s : t/2 = k
    have ht : t=k*2+t%2 := by omega
    conv => lhs; rw [ht]
    rw [Pair.pack (g:=1) _ _ (by decide) (by omega),Pair.pack (g:=1) _ _ (by decide) (by omega)]
    have p : t%2=0 ∨ t%2=1 := by omega
    rcases p with a|a
    · rw [a];rfl
    · rw [a,add_comm];rfl

def M (r : Nat) := 2^(2*r)

theorem words (r : Nat) (f : Nat → K) :
    sum (fun t => C r t * f t) (M r) =
    sum (fun u => sum (fun v => sign r u v * f (v*2^r+u)) (2^r)) (2^r) := by
  rw [M,Nat.two_mul,Nat.pow_add,rectangle,swap]
  refine sum_congr fun u hu => sum_congr fun v _ => ?_
  rw [C,Port.mod_at v hu,Port.div_at v hu]

theorem one (a : K) (ha : a+a = 1) (r : Nat) :
    a^r*sum (C r) (M r) = 1 := by
  have e := words r (fun _ => (1:K))
  simp only [mul_one] at e
  rw [e,Pair.mass a ha]

#print axioms translate
#print axioms one
end Chirp
end
