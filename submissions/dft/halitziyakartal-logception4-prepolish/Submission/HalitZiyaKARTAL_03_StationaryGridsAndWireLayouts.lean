import Submission.HalitZiyaKARTAL_02_DenseMapsAndShells




section


namespace PaperCompact
open Lean.Grind Lean.Grind.Semiring PaperSupport PaperCutoff Graph.Slices
variable {R I K : Type} [Ring R] [Ring K] (q : Division R)
variable {a : Action R I K} {us : List R} {H : R} {ell : Nat}

theorem Action.zero (a : Action R I K) (x : I → K) (i : I) : a.act 0 x i = 0 := by
  have h := a.diff 1 1 x i
  rw [AddCommGroup.sub_self,AddCommGroup.sub_self] at h
  exact h



structure Window (s : Supplier a us H ell) where
  grade : I → Nat
  low : Nat
  high : Nat
  M : R
  L : Nat → R
  A : Nat → R
  step : Gap (fun i => grade i + s.label i) a.act 1 H
  keep : ∀ x i, a.act M x i = if low ≤ grade i ∧ grade i ≤ high then x i else 0
  down : ∀ k x i, a.act (L k) x i = if grade i + k ≤ high + (ell-1) then x i else 0
  up : ∀ k x i, a.act (A k) x i = if low + k ≤ grade i + (ell-1) then x i else 0

variable {s : Supplier a us H ell} (w : Window s)




theorem separated (u : I → Nat) (step : Gap u a.act 1 H)
    (U V : R) (k t : Nat)
    (input : ∀ x, High u t (a.act V x))
    (output : ∀ y, High u (t+k) y → ∀ i, a.act U y i = 0) :
    U * exp q H k * V = 0 := by
  let f := fun x => x*H
  have scaled : ∀ i, scale (i+1) (exp q H (i+1)) = f (exp q H i) := by
    intro i
    rw [exp,q.out,← commutes]
  have runs : ∀ i, Gap u a.act i (run f i) := by
    intro i
    induction i with
    | zero =>
      intro j x hx
      rw [run,a.unit]
      exact hx
    | succ i ih =>
      intro j x hx
      rw [run,show f (run f i) = run f i * H from rfl,a.comp,show j+(i+1)=j+1+i by omega]
      exact ih _ _ (step j x hx)
  apply q.factorial k
  rw [scaleLeft,scaleRight,run_scaled f _ (zero_mul _) (fun _ _ => right_distrib _ _ _) rfl scaled k]
  apply a.point
  intro x i
  rw [a.comp,a.comp]
  exact output _ (runs k t _ (input x)) i


theorem Window.masks (k : Nat) :
    w.M * exp q H k * w.L k = w.M * exp q H k ∧
    w.A k * (exp q H k * w.M) = exp q H k * w.M := by
  have l := separated q _ w.step w.M (1-w.L k) k (w.high+(ell-1)+1-k) (by
    intro x i hi
    dsimp only at hi
    have e : w.grade i + k ≤ w.high + (ell-1) := by omega
    rw [a.diff,a.unit,w.down,ite_eq_left e,AddCommGroup.sub_self]) (by
    intro y hy i
    rw [w.keep]
    split
    · exact hy i (by have := s.labels i; dsimp only; omega)
    · rfl)
  have r := separated q _ w.step (1-w.A k) w.M k w.low (by
    intro x i hi
    dsimp only at hi
    rw [w.keep,ite_eq_right (by omega)]) (by
    intro y hy i
    rw [a.diff,a.unit,w.up]
    split
    · exact AddCommGroup.sub_self _
    · rw [hy i (by have := s.labels i; dsimp only; omega), AddCommGroup.sub_self])
  constructor
  · rw [show w.M * exp q H k * w.L k =
        w.M * exp q H k - w.M * exp q H k * (1-w.L k) by grind (ematch := 0),l]
    grind (ematch := 0)
  · rw [show w.A k * (exp q H k * w.M) = exp q H k * w.M -
        (1-w.A k) * exp q H k * w.M by grind (ematch := 0),r]
    grind (ematch := 0)

def descent (H : R) (L : Nat → R) (x : R) (s : Nat) : Nat → R
  | 0 => L s * x
  | n+1 => L s * (x + q.inv s * (H * descent H L x (s+1) n))

def ascent (H : R) (A : Nat → R) (z : R) : Nat → R
  | 0 => z
  | k+1 => A (k+1) * (q.inv k * (H * ascent H A z k))

theorem Window.descend (x : R) (k n : Nat) :
    w.M * exp q H k * descent q H w.L x k n =
    w.M * total (shift (exp q H) k) n * x := by
  induction n generalizing k with
  | zero =>
    rw [descent,← mul_assoc,(w.masks q k).1,total]
    rfl
  | succ n ih =>
    have e : tail (shift (exp q H) k) = shift (exp q H) (k+1) := by
      funext i
      unfold tail shift
      rw [show k+(i+1)=k+1+i by omega]
    rw [descent,← mul_assoc,(w.masks q k).1,left_distrib,totalTail,e,left_distrib,
      right_distrib,← ih (k+1),show shift (exp q H) k 0 = exp q H k from rfl,exp.eq_2 q H k]
    rw [mul_assoc w.M (exp q H k) (q.inv k * _),← mul_assoc (exp q H k),
      ← q.central,mul_assoc (q.inv k),← mul_assoc (exp q H k),commutes]
    simp only [mul_assoc]

theorem Window.ascend (x : R) (k : Nat) :
    ascent q H w.A (w.M*x) k = exp q H k * w.M * x := by
  induction k with
  | zero => rw [ascent,exp,one_mul]
  | succ k ih =>
    rw [ascent,ih,← mul_assoc H,← mul_assoc H,← mul_assoc (q.inv k),← mul_assoc (q.inv k),
      ← exp,← mul_assoc,(w.masks q (k+1)).2]

theorem Window.gather (x : R) (n : Nat) :
    total (ascent q H w.A (w.M*x)) n = total (exp q H) n * (w.M*x) := by
  induction n with
  | zero => rw [total,total,w.ascend,mul_assoc]
  | succ n ih => rw [total,total,ih,w.ascend,right_distrib,mul_assoc (exp q H (n+1))]

#print axioms Window.masks
#print axioms Window.descend
#print axioms Window.gather



def store (H : R) (A : Nat → R) (z : R) : Nat → R × List R
  | 0 => (z,[])
  | k+1 =>
    let t := store H A z k
    (A (k+1) * (q.inv k * (H * t.1)),t.1::t.2)

def gatherList : List R → R
  | [] => 0
  | t::ts => gatherList ts + t

def gatherOnce (H : R) (A : Nat → R) (z : R) (n : Nat) :=
  let t := store q H A z n
  gatherList (t.1::t.2)

theorem stored (H : R) (A : Nat → R) (z : R) (n : Nat) :
    (store q H A z n).1 = ascent q H A z n ∧
    (store q H A z n).2.length = n ∧
    gatherOnce q H A z n = total (ascent q H A z) n := by
  unfold gatherOnce
  induction n with
  | zero => simp only [store,ascent,gatherList,AddCommMonoid.zero_add,total,List.length_nil,and_self]
  | succ k ih =>
    obtain ⟨a,b,c⟩ := ih
    dsimp only at c
    simp only [store,List.length_cons,b,total.eq_2,ascent.eq_2]
    rw [gatherList,c,a]
    simp

#print axioms stored



def Window.run (x exterior : R) :=
  let r := 2*(ell-1)
  let y := applyTriangle q (-H) (pageSum us) x r
  let z := gatherOnce q H w.A (w.M*x) us.length
  w.M * descent q H w.L y 0 us.length +
    (1-w.M) * applyTriangle q (pageSum us) (-H) z r + exterior

theorem Window.full (ok : Pages us) (x : R) :
    w.run q x ((1-w.M) * pageProduct us * (1-w.M) * x) = pageProduct us * x := by
  have down (y : R) : w.M * descent q H w.L y 0 us.length =
      w.M * (total (exp q H) us.length * y) := by
    have h := w.descend q y 0 us.length
    have e : shift (exp q H) 0 = exp q H := by funext k; simp [shift]
    rw [exp.eq_1,mul_one,e,mul_assoc] at h
    exact h
  obtain ⟨l,r⟩ := product q ok s
  unfold Window.run
  dsimp only
  rw [down,(stored q H w.A (w.M*x) us.length).2.2,w.gather,executable,executable,← mul_assoc (total (exp q H) us.length),l,
    ← mul_assoc (total (triangle q (pageSum us) (-H)) (2*(ell-1))),r]
  grind (ematch := 0)

#print axioms Window.full
end PaperCompact

namespace PaperCompact.Cross
open Lean.Grind Lean.Grind.Semiring
variable {J R : Type} [Ring R]

abbrev Filter (J : Type) := J → Bool
abbrev Path := List Bool
def meet (f g : Filter J) := fun i => f i && g i
def miss (f g : Filter J) := fun i => f i && !(g i)

structure Masks (J R : Type) [Ring R] where
  cut : Filter J → R
  zero : cut (fun _ => false) = 0
  partition : ∀ f g, cut f = cut (miss f g) + cut (meet f g)
def Includes (f g : Filter J) := ∀ i, f i = true → g i = true

def Nested (m : Masks J R) :=
  ∀ f g, Includes f g → m.cut g * m.cut f = m.cut f ∧ m.cut f * m.cut g = m.cut f
def freeze (P X : R) := P * X * P
theorem freezeIn {P X Z : R} (h : P*X=X*P) (z : P*Z=Z) : freeze P X * Z = X * Z := by
  rw [freeze,mul_assoc,z,h,mul_assoc,z]

theorem freezeOut {P X Z : R} (h : P*X=X*P) (z : Z*P=Z) : Z * freeze P X = Z * X := by
  rw [freeze,← mul_assoc,← mul_assoc,z,mul_assoc,← h,← mul_assoc,z]

#print axioms freezeIn
#print axioms freezeOut
end PaperCompact.Cross

namespace PaperCompact.LocalProduct
open Lean.Grind Lean.Grind.Semiring PaperCompact.Cross
variable {R : Type} [Ring R] {A B P Q X Y : R}



theorem across (cx : B*X=X*B) (cy : A*Y=Y*A)
    (p : A*P=P) (q : Q*B=Q) :
    Q * freeze B X * freeze A Y * P = Q * (X*Y) * P := by
  rw [freezeOut cx q,mul_assoc,freezeIn cy p,← mul_assoc,mul_assoc Q]

theorem continueHalf (cy : A*Y=Y*A) (p : A*P=P) (q : P*A=P) :
    P * freeze A X * freeze A Y * P = P * (X*Y) * P := by
  rw [mul_assoc,freezeIn cy p,freeze,← mul_assoc P,← mul_assoc P,q,mul_assoc,
      ← mul_assoc A,cy,mul_assoc Y,p,← mul_assoc,mul_assoc P]

def five (L R' S A B DL DR X Y nextL nextR : R) :=
    L * nextL * freeze DL Y * L +
    R' * nextR * freeze DR X * R' +
    (R'+S) * freeze B X * freeze A Y * (L+S) +
    (L+S) * freeze A Y * freeze B X * R' +
    L * freeze A Y * freeze B X * S

theorem node {L U S DL DR : R}
    (swap : Y*X=X*Y) (cx : B*X=X*B) (cy : A*Y=Y*A)
    (dl : DL*Y=Y*DL) (dr : DR*X=X*DR)
    (lp : DL*L=L) (lq : L*DL=L) (up : DR*U=U) (uq : U*DR=U)
    (la : A*L=L) (al : L*A=L) (sa : A*S=S) (sa' : S*A=S)
    (ub : B*U=U) (bu : U*B=U) (sb : B*S=S) (sb' : S*B=S) :
    five L U S A B DL DR X Y (freeze DL X) (freeze DR Y) =
    freeze (L+U+S) (X*Y) := by
  have a : A*(L+S) = L+S := by rw [left_distrib,la,sa]
  have b : (U+S)*B = U+S := by rw [right_distrib,bu,sb']
  have a' : (L+S)*A = L+S := by rw [right_distrib,al,sa']
  rw [five,continueHalf dl lp lq,continueHalf dr up uq,
      across cx cy a b,across cy cx ub a',across cy cx sb al,swap,freeze]
  grind (ematch := 0)

#print axioms node
end PaperCompact.LocalProduct

namespace PaperCompact.LocalProduct
open PaperCompact.Cross
def mark (d : Nat) := 1+(d-1)/6
def deeper (d : Nat) := d+1-mark d
theorem rounding (d : Nat) (h : 0 < d) :
    6 * mark d ≥ d ∧ 6 * deeper d ≥ 5*d ∧ mark d ≤ deeper d := by
  unfold deeper mark
  omega

theorem descend (d n r : Nat) (h : 0 < d) (u : r*(2*n) ≤ d^3) :
    r*n ≤ (deeper d)^3 := by
  have a := Nat.pow_le_pow_left (rounding d h).2.1 3
  change (5*d)^3 ≤ (6*deeper d)^3 at a
  rw [Nat.mul_pow,Nat.mul_pow] at a
  rw [Nat.mul_left_comm] at u
  omega

theorem dropSix (d : Nat) (h : 0 < d) : d^6 ≤ 3*(deeper d)^6 := by
  have a := Nat.pow_le_pow_left (rounding d h).2.1 6
  change (5*d)^6 ≤ (6*deeper d)^6 at a
  rw [Nat.mul_pow,Nat.mul_pow] at a
  omega

variable {J : Type}
def gate (u : J → Nat) (d : Nat) : Filter J := fun i => decide (d ≤ u i)
def branch (u v : J → Nat) (d : Nat) := miss (gate u d) (gate v (mark d))
def shared (u v z : J → Nat) (d : Nat) :=
  meet (meet (gate u d) (gate v (mark d))) (gate z (mark d))

theorem reaches {u v z : J → Nat} {d : Nat} (split : ∀ i, u i ≤ v i + z i) :
    Includes (branch u z d) (gate v (deeper d)) := by
  intro i h
  simp [branch,miss,gate] at h
  simp [gate,deeper]
  have := split i
  omega

theorem own {u v z : J → Nat} {d : Nat} (hd : 0 < d) (split : ∀ i, u i ≤ v i + z i) :
    Includes (branch u z d) (gate v (mark d)) := by
  intro i h
  have a := reaches split i h
  simp only [gate,decide_eq_true_eq] at a ⊢
  exact Nat.le_trans (rounding _ hd).2.2 a

#print axioms reaches
#print axioms descend
#print axioms dropSix
end PaperCompact.LocalProduct

namespace PaperCompact.LocalProduct
open PaperCompact.Cross Lean.Grind Lean.Grind.Semiring
variable {J R : Type} [Ring R] (m : Masks J R)
  {u v z : J → Nat} {d : Nat}
theorem parts (hd : 0 < d) (split : ∀ i, u i ≤ v i + z i) :
    m.cut (gate u d) =
    m.cut (branch u z d) + m.cut (branch u v d) + m.cut (shared u v z d) := by
  have a : miss (meet (gate u d) (gate v (mark d))) (gate z (mark d)) =
      branch u z d := by
    funext i
    have h := own hd split i
    unfold branch miss meet at *
    cases e : gate u d i <;> cases f : gate z (mark d) i <;> simp_all
  rw [m.partition (gate u d) (gate v (mark d)),
    m.partition (meet _ _) (gate z (mark d)),a]
  unfold branch shared
  rw [← add_assoc,add_comm (m.cut (miss (gate u d) (gate v (mark d))))]

def project (u : J → Nat) (d : Nat) := m.cut (gate u d)
def level (u v z : J → Nat) (d : Nat) (X Y N O : R) :=
  five (m.cut (branch u z d)) (m.cut (branch u v d)) (m.cut (shared u v z d))
    (project m v (mark d)) (project m z (mark d))
    (project m v (deeper d)) (project m z (deeper d)) X Y N O

theorem step (h : Nested m) (hd : 0 < d) (split : ∀ i, u i ≤ v i + z i)
    {X Y : R} (swap : Y*X=X*Y)
    (cx : ∀ k, project m z k * X = X * project m z k)
    (cy : ∀ k, project m v k * Y = Y * project m v k) :
    level m u v z d X Y (freeze (project m v (deeper d)) X)
      (freeze (project m z (deeper d)) Y) = freeze (project m u d) (X*Y) := by
  have rev (i : J) : u i ≤ z i + v i := by rw [Nat.add_comm]; exact split _
  obtain ⟨lp,lq⟩ := h _ _ (reaches (d:=d) split)
  obtain ⟨up,uq⟩ := h _ _ (reaches (d:=d) rev)
  obtain ⟨la,al⟩ := h _ _ (own hd split)
  obtain ⟨ub,bu⟩ := h _ _ (own hd rev)
  obtain ⟨sa,sa'⟩ := h (shared u v z d) (gate v (mark d)) (by
    intro i e; simp only [shared,meet,Bool.and_eq_true] at e; exact e.1.2)
  obtain ⟨sb,sb'⟩ := h (shared u v z d) (gate z (mark d)) (by
    intro i e; simp only [shared,meet,Bool.and_eq_true] at e; exact e.2)
  unfold level
  refine (node swap (cx _) (cy _) (cy _) (cx _) lp lq up uq la al sa sa' ub bu sb sb').trans ?_
  rw [← parts m hd split]
  rfl
#print axioms step
end PaperCompact.LocalProduct

namespace PaperCompact.LocalProduct
open PaperCompact.Cross Lean.Grind Lean.Grind.Semiring
variable {J R : Type} [Ring R] {m : Masks J R}

structure Bank (m : Masks J R) where
  load : Path → J → Nat
  call : Path → R

namespace Bank
variable (c : Bank m)

structure Sound (depth : Nat) : Prop where
  triangle : ∀ q : Path, q.length < depth →
    ∀ i, c.load q i ≤ c.load (false::q) i + c.load (true::q) i
  split : ∀ q : Path, q.length < depth → ∀ b : Bool,
    c.call q = c.call (b::q) * c.call ((!b)::q)
  fixed : ∀ q : Path, q.length < depth → ∀ (b : Bool) d,
    project m (c.load (b::q)) d * c.call ((!b)::q) =
    c.call ((!b)::q) * project m (c.load (b::q)) d
  leaf : ∀ q : Path, q.length = depth → ∀ i, c.load q i ≤ 1

def run (p : Path) (d : Nat) : Nat → R
  | 0 => 0
  | k+1 =>
    if 2^(k+1) < d then 0
    else level m (c.load p) (c.load (false::p)) (c.load (true::p)) d
      (c.call (false::p)) (c.call (true::p))
      (run (false::p) (deeper d) k) (run (true::p) (deeper d) k)

variable {c} {depth k : Nat} (s : c.Sound depth)
include s

theorem bound {p : Path} (len : p.length+k = depth) (i : J) :
    c.load p i ≤ 2^k := by
  induction k generalizing p with
  | zero => exact s.leaf p len i
  | succ k ih =>
    have a : ∀ b, c.load (b::p) i ≤ 2^k :=
      fun b => ih (by simp only [List.length_cons];omega)
    rw [Nat.pow_succ,Nat.mul_two]
    exact Nat.le_trans (s.triangle _ (by omega) i) (Nat.add_le_add (a false) (a true))

theorem correct (nest : Nested m) {p : Path} {d : Nat} (len : p.length+k = depth)
    (pos : 0 < d) (room : 2*2^k ≤ d^3) :
    c.run p d k = freeze (project m (c.load p) d) (c.call p) := by
  induction k generalizing p d with
  | zero =>
    have l : 1 < d := by
      by_cases h : d=1
      · subst d;contradiction
      · omega
    have e : gate (c.load p) d = fun _ => false := by
      funext i; exact decide_eq_false (Nat.not_le_of_gt (Nat.lt_of_le_of_lt (s.leaf p len i) l))
    rw [run,freeze,project,e,m.zero,zero_mul,zero_mul]
  | succ k ih =>
    rw [run]
    split
    · rename_i h
      have e : gate (c.load p) d = fun _ => false := by
        funext i; exact decide_eq_false (Nat.not_le_of_gt (Nat.lt_of_le_of_lt (bound s len i) h))
      rw [freeze,project,e,m.zero,zero_mul,zero_mul]
    · have h : p.length < depth := by omega
      have r := descend d (2^k) 2 pos (by rwa [← Nat.pow_succ'] )
      have l : 0 < deeper d := by have := (rounding _ pos).2.1;omega
      have a (b : Bool) := ih (p:=b::p) (by simp only [List.length_cons];omega) l r
      rw [a false,a true,s.split p h false]
      exact step m nest pos (s.triangle p h) ((s.split p h true).symm.trans (s.split p h false))
        (s.fixed p h true) (s.fixed p h false)

#print axioms correct
end Bank
end PaperCompact.LocalProduct

namespace PaperCompact.LocalProduct
open PaperCompact.Cross
variable {k d unit V x y z : Nat}

theorem boundStep (pos : 0 < d)
    (here : 4 * unit * z * d^6 ≤ (2^(k+1))^3 * V)
    (left : unit*x*(deeper d)^6 ≤ (2^k)^3 * V)
    (right : unit*y*(deeper d)^6 ≤ (2^k)^3 * V) :
    unit*(x+y+z)*d^6 ≤ (2^(k+1))^3 * V := by
  have g : (2^(k+1))^3 * V = 8*((2^k)^3*V) := by
    rw [show 2^(k+1) = 2*2^k from Nat.pow_succ',Nat.mul_pow,Nat.mul_assoc]
  have a (u : Nat) (e : unit*u*(deeper d)^6 ≤ (2^k)^3 * V) :
      unit*u*d^6 ≤ 3*((2^k)^3*V) := by
    have q := Nat.mul_le_mul_left (unit*u) (dropSix d pos)
    rw [Nat.mul_left_comm] at q
    exact Nat.le_trans q (Nat.mul_le_mul_left 3 e)
  rw [g,Nat.mul_assoc 4,Nat.mul_assoc 4] at here
  rw [g,Nat.mul_add,Nat.mul_add,Nat.add_mul,Nat.add_mul]
  have h := a x left
  have j := a y right
  omega

structure Sizes where
  marked : Path → Nat → Nat
  deep : Path → Nat → Nat

def localFee (s : Sizes) (p : Path) (d : Nat) :=
  3 * (s.marked (false::p) d + s.marked (true::p) d) +
  s.deep (false::p) d + s.deep (true::p) d

def cost (fee : Path → Nat → Nat) (p : Path) (d : Nat) : Nat → Nat
  | 0 => 0
  | j+1 =>
    if 2^(j+1) < d then 0 else
    cost fee (false::p) (deeper d) j + cost fee (true::p) (deeper d) j + fee p d

theorem charge {fee : Path → Nat → Nat} {height C : Nat} {p : Path}
    (atNode : ∀ (q : Path) j v, q.length+(j+1) = height → 0 < v →
      C*2^(j+1) ≤ v^3 → v ≤ 2^(j+1) →
      4*unit*fee q v*v^6 ≤ (2^(j+1))^3*V)
    (len : p.length+k = height) (pos : 0 < d) (room : C*2^k ≤ d^3) :
    unit * cost fee p d k * d^6 ≤ (2^k)^3*V := by
  induction k generalizing p d with
  | zero => simp [cost]
  | succ k ih =>
    rw [cost]
    split
    · simp
    · rename_i e
      have h : 0 < deeper d := by have := (rounding d pos).2.1; omega
      have r := descend d (2^k) C pos (by rwa [← Nat.pow_succ'])
      have u (b : Bool) := ih (p:=b::p) (by simp only [List.length_cons];omega) h r
      exact boundStep pos (atNode p k d len pos room (by omega)) (u false) (u true)

#print axioms charge
end PaperCompact.LocalProduct




namespace PaperVolume
variable {J : Type}

def sum (f : J → Nat) : List J → Nat
  | [] => 0
  | x::xs => f x + sum f xs

def pairs (xs ys : List J) := xs.flatMap (fun x => ys.map (fun y => (x,y)))
def gap (x y : Nat) := (x-y)+(y-x)
def moments (xs : List J) (p : J → Nat) (k : Nat) := sum (fun i => p i ^ k) xs

theorem add (xs : List J) (f g : J → Nat) :
    sum (fun x => f x + g x) xs = sum f xs + sum g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sum,ih,sum,sum]; omega

theorem scale (xs : List J) (f : J → Nat) (n : Nat) :
    sum (fun x => n * f x) xs = n * sum f xs := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => rw [sum,ih,sum,Nat.mul_add]

theorem const (xs : List J) (n : Nat) :
    sum (fun _ => n) xs = n * xs.length := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => rw [sum,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem append (xs ys : List J) (f : J → Nat) :
    sum f (xs++ys) = sum f xs + sum f ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => rw [List.cons_append,sum,ih,sum,Nat.add_assoc]

theorem perm {xs ys : List J} (h : xs.Perm ys) (f : J → Nat) : sum f xs = sum f ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [sum,sum,ih]
  | swap => simp only [sum]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem map {I : Type} (xs : List J) (h : J → I) (f : I → Nat) :
    sum f (xs.map h) = sum (fun i => f (h i)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,sum,ih,sum]

theorem across (xs ys : List J) (f g : J → Nat) :
    sum (fun i => f i.1 * g i.2) (pairs xs ys) = sum f xs * sum g ys := by
  induction xs with
  | nil => simp [pairs,sum]
  | cons x xs ih =>
    unfold pairs at *
    rw [List.flatMap_cons,append,map,ih,sum.eq_2 f x xs,Nat.add_mul]
    exact congrArg (· + _) (scale ys g (f x))

theorem duplicate (xs : List J) (f : J → Nat) :
    sum (fun i => f i.1) (pairs xs xs) = xs.length * sum f xs := by
  have h := across xs xs f (fun _ => 1)
  simpa only [Nat.mul_one,const,Nat.one_mul,Nat.mul_comm xs.length] using h



structure Split (xs : List J) (p l r : J → Nat) where
  swap : J × J → J × J
  both : ((pairs xs xs).map swap).Perm (pairs xs xs)
  left : ∀ x y, l (swap (x,y)).1 = l x
  right : ∀ x y, r (swap (x,y)).1 = r y
  flip : J → J
  all : (xs.map flip).Perm xs
  signs : ∀ i, (p i = l i + r i ∧ p (flip i) = gap (l i) (r i)) ∨
                (p (flip i) = l i + r i ∧ p i = gap (l i) (r i))

variable {xs : List J} {p l r : J → Nat}

theorem Split.law (s : Split xs p l r) (F : Nat → Nat) :
    2 * (xs.length * sum (fun i => F (p i)) xs) =
    sum (fun i => F (l i.1 + r i.2) + F (gap (l i.1) (r i.2))) (pairs xs xs) := by
  let k := fun x => F (p x)
  let h := fun x => F (l x + r x) + F (gap (l x) (r x))
  have a : h = fun i => k i + k (s.flip i) := by
    funext i
    unfold k h
    rcases s.signs i with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v] <;> omega
  have b := perm s.all k
  rw [map] at b
  have e : sum h xs = 2 * sum k xs := by rw [a,add,b]; omega
  have c := perm s.both (fun i => h i.1)
  rw [map,duplicate,e] at c
  have d : (fun i => h (s.swap i).1) =
      (fun i => F (l i.1 + r i.2) + F (gap (l i.1) (r i.2))) := by
    funext i
    obtain ⟨x,y⟩ := i
    unfold h
    rw [s.left,s.right]
  rw [← d,c,Nat.mul_left_comm]

theorem even (x y : Nat) :
    (x+y)^2 + (gap x y)^2 = 2 * (x^2 * 1 + 1 * y^2) ∧
    (x+y)^4 + (gap x y)^4 = 2 * (x^4 * 1 + 6*(x^2*y^2) + 1 * y^4) ∧
    (x+y)^6 + (gap x y)^6 = 2 * (x^6 * 1 + 15*(x^4*y^2) + 15*(x^2*y^4) + 1 * y^6) := by
  unfold gap
  rcases Nat.le_total x y with h|h
  · obtain ⟨z,rfl⟩ := Nat.le.dest h
    rw [Nat.sub_eq_zero_of_le h,Nat.add_sub_cancel_left,Nat.zero_add]
    grind
  · obtain ⟨z,rfl⟩ := Nat.le.dest h
    rw [Nat.sub_eq_zero_of_le h,Nat.add_sub_cancel_left,Nat.add_zero]
    grind

theorem Split.two (s : Split xs p l r) :
    xs.length * moments xs p 2 =
    moments xs l 2 * xs.length + xs.length * moments xs r 2 := by
  have h := s.law (fun x => x^2)
  simp only [(even _ _).1,scale,add,across xs xs (fun i => l i ^ 2) (fun _ => 1),
    across xs xs (fun _ => 1) (fun i => r i ^ 2)] at h
  simp only [const,Nat.one_mul] at h
  unfold moments
  omega

theorem Split.four (s : Split xs p l r) :
    xs.length * moments xs p 4 = moments xs l 4 * xs.length +
      6 * (moments xs l 2 * moments xs r 2) + xs.length * moments xs r 4 := by
  have h := s.law (fun x => x^4)
  simp only [(even _ _).2.1,scale,add,across xs xs (fun i => l i ^ 4) (fun _ => 1),
    across xs xs (fun i => l i ^ 2) (fun i => r i ^ 2),
    across xs xs (fun _ => 1) (fun i => r i ^ 4)] at h
  simp only [const,Nat.one_mul] at h
  unfold moments
  omega

theorem Split.six (s : Split xs p l r) :
    xs.length * moments xs p 6 = moments xs l 6 * xs.length +
      15 * (moments xs l 4 * moments xs r 2) + 15 * (moments xs l 2 * moments xs r 4) +
      xs.length * moments xs r 6 := by
  have h := s.law (fun x => x^6)
  simp only [(even _ _).2.2,scale,add,across xs xs (fun i => l i ^ 6) (fun _ => 1),
    across xs xs (fun i => l i ^ 4) (fun i => r i ^ 2),
    across xs xs (fun i => l i ^ 2) (fun i => r i ^ 4),
    across xs xs (fun _ => 1) (fun i => r i ^ 6)] at h
  simp only [const,Nat.one_mul] at h
  unfold moments
  omega

#print axioms Split.six
end PaperVolume


namespace PaperVolume
variable {J : Type} {xs : List J} {p l r : J → Nat} {C M a b v : Nat}



def fourth (C M v : Nat) := 3*v^2 + M*C*v
def sixth (C M v : Nat) := 15*v^3 + 15*M*C*v^2 + (M*C)^2*v

structure Bound (xs : List J) (p : J → Nat) (C M v : Nat) : Prop where
  two : C * moments xs p 2 ≤ xs.length * v
  four : C^2 * moments xs p 4 ≤ xs.length * fourth C M v
  six : C^3 * moments xs p 6 ≤ xs.length * sixth C M v

theorem mono (xs : List J) (f g : J → Nat) (h : ∀ i, f i ≤ g i) : sum f xs ≤ sum g xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons i xs ih => exact Nat.add_le_add (h i) ih

theorem atom (size : ∀ i, p i ^ 2 ≤ M) (variance : C * moments xs p 2 ≤ xs.length*v) :
    Bound xs p C M v := by
  have a : moments xs p 4 ≤ M * moments xs p 2 := by
    unfold moments
    rw [← scale]
    exact mono _ _ _ (fun i => by
      rw [show p i ^ 4 = p i ^ 2 * p i ^ 2 by grind]
      exact Nat.mul_le_mul_right _ (size i))
  have b : moments xs p 6 ≤ M^2 * moments xs p 2 := by
    unfold moments
    rw [← scale]
    exact mono _ _ _ (fun i => by
      rw [show p i ^ 6 = (p i ^ 2)^2 * p i ^ 2 by grind]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (size i) _))
  refine ⟨variance,?_,?_⟩
  · calc
      _ ≤ C^2 * (M * moments xs p 2) := Nat.mul_le_mul_left _ a
      _ = M*C * (C*moments xs p 2) := by grind
      _ ≤ M*C * (xs.length*v) := Nat.mul_le_mul_left _ variance
      _ = xs.length * (M*C*v) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  · calc
      _ ≤ C^3 * (M^2 * moments xs p 2) := Nat.mul_le_mul_left _ b
      _ = (M*C)^2 * (C*moments xs p 2) := by grind
      _ ≤ (M*C)^2 * (xs.length*v) := Nat.mul_le_mul_left _ variance
      _ = xs.length * ((M*C)^2*v) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)



theorem join (s : Split xs p l r) (h : Bound xs l C M a) (k : Bound xs r C M b) :
    Bound xs p C M (a+b) := by
  by_cases e : xs=[]
  · subst xs
    exact ⟨by simp [moments,sum],by simp [moments,sum],by simp [moments,sum]⟩
  have n := List.length_pos_iff.mpr e
  let N := xs.length
  constructor
  · apply Nat.le_of_mul_le_mul_left _ n
    calc
      _ = C * (N*moments xs p 2) := by unfold N; ac_rfl
      _ = C*moments xs l 2*N + N*(C*moments xs r 2) := by unfold N; rw [s.two]; grind
      _ ≤ N*a*N + N*(N*b) := Nat.add_le_add (Nat.mul_le_mul_right _ h.two) (Nat.mul_le_mul_left _ k.two)
      _ = _ := by unfold N; grind
  · apply Nat.le_of_mul_le_mul_left _ n
    calc
      _ = C^2 * (N*moments xs p 4) := by unfold N; ac_rfl
      _ = C^2*moments xs l 4*N + 6*((C*moments xs l 2)*(C*moments xs r 2)) +
          N*(C^2*moments xs r 4) := by unfold N; rw [s.four]; grind
      _ ≤ N*fourth C M a*N + 6*((N*a)*(N*b)) + N*(N*fourth C M b) :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ h.four)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul h.two k.two))) (Nat.mul_le_mul_left _ k.four)
      _ = _ := by unfold N fourth; grind
  · apply Nat.le_of_mul_le_mul_left _ n
    calc
      _ = C^3 * (N*moments xs p 6) := by unfold N; ac_rfl
      _ = C^3*moments xs l 6*N + 15*((C^2*moments xs l 4)*(C*moments xs r 2)) +
          15*((C*moments xs l 2)*(C^2*moments xs r 4)) + N*(C^3*moments xs r 6) :=
        by unfold N; rw [s.six]; grind
      _ ≤ N*sixth C M a*N + 15*((N*fourth C M a)*(N*b)) +
          15*((N*a)*(N*fourth C M b)) + N*(N*sixth C M b) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ h.six)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul h.four k.two)))
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul h.two k.four))) (Nat.mul_le_mul_left _ k.six)
      _ = _ := by unfold N fourth sixth; grind

theorem envelope (h : 16*M*C ≤ v) : sixth C M v ≤ 16*v^3 := by
  have h1 := Nat.mul_le_mul_right (v^2) h
  have h2 := Nat.mul_le_mul_right v (Nat.pow_le_pow_left h 2)
  unfold sixth
  grind

theorem Bound.bound (h : Bound xs p C M v) (large : 16*M*C ≤ v) :
    C^3 * moments xs p 6 ≤ xs.length * (16*v^3) :=
  Nat.le_trans h.six (Nat.mul_le_mul_left _ (envelope large))



theorem tail (xs : List J) (p : J → Nat) (keep : J → Bool)
    (d w : Nat) (h : ∀ i, keep i = true → d ≤ w*p i) :
    (xs.filter keep).length * d^6 ≤ w^6 * moments xs p 6 := by
  induction xs with
  | nil => simp [moments,sum]
  | cons i xs ih =>
    unfold moments at *
    rw [List.filter_cons,sum,Nat.mul_add]
    split
    · rename_i a
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      have b := Nat.pow_le_pow_left (h i a) 6
      rw [Nat.mul_pow] at b
      exact Nat.add_le_add b ih
    · exact Nat.le_trans ih (Nat.le_add_left _ _)

#print axioms join
#print axioms Bound.bound
#print axioms tail
end PaperVolume

namespace PaperCompact.LocalProduct
open PaperCompact.Cross PaperVolume
variable {J A : Type} [Lean.Grind.Ring A] {m : Masks J A}
  {xs : List J} {R v k d : Nat} {load : J → Nat}

theorem dense (h : 16^3*R^2*2^(k+1) ≤ d^3) (live : d ≤ 2^(k+1)) :
    16*1*R ≤ 2^k := by
  have t := Nat.le_trans h (Nat.pow_le_pow_left live 3)
  rw [show (2^(k+1))^3 = (2^(k+1))^2 * 2^(k+1) from Nat.pow_succ ..] at t
  have e := Nat.le_of_mul_le_mul_right t (Nat.pow_pos (by decide : 0<2))
  rw [Nat.pow_succ 2 k,Nat.mul_pow] at e
  apply Classical.byContradiction; intro h'
  have j := Nat.pow_le_pow_left (Nat.le_of_not_ge h') 2
  rw [Nat.mul_pow] at j
  have r := Nat.pow_le_pow_left (show 1 ≤ 2^k from Nat.pow_pos (by decide : 0<2)) 2
  omega

theorem smallList (h : Bound xs load R 1 (2^k)) (large : 16*1*R ≤ 2^k)
    {a u : Nat} (up : u*d ≤ 6*a) :
    1200*u^6*((xs.filter (gate load a)).length*R^3*d^6) ≤
      (2^(k+1))^3 * (xs.length*484^3) := by
  have l := tail xs load (gate load a) (u*d) 6 (fun i hi =>
    Nat.le_trans up (Nat.mul_le_mul_left _ (of_decide_eq_true hi)))
  have b := Nat.mul_le_mul_left (R^3) l
  rw [Nat.mul_left_comm (R^3) (6^6)] at b
  have e := Nat.le_trans b (Nat.mul_le_mul_left _ (h.bound large))
  rw [Nat.mul_pow u d] at e
  let W := (xs.filter (gate load a)).length
  calc
    _ = 1200*(R^3*(W*(u^6*d^6))) := by unfold W;ac_rfl
    _ ≤ 1200*(6^6*(xs.length*(16*(2^k)^3))) := Nat.mul_le_mul_left _ e
    _ = (1200*6^6*16)*(xs.length*(2^k)^3) := by ac_rfl
    _ ≤ (2^3*484^3)*(xs.length*(2^k)^3) :=
      Nat.mul_le_mul_right _ (by decide)
    _ = _ := by rw [Nat.pow_succ 2 k,Nat.mul_pow];ac_rfl

#print axioms smallList
end PaperCompact.LocalProduct

namespace PaperCompact.LocalProduct
open PaperCompact.Cross PaperVolume
variable {J A : Type} [Lean.Grind.Ring A] {m : Masks J A}
  {xs : List J} {R k d : Nat}

namespace Bank
variable (c : Bank m)
def sizes (xs : List J) : Sizes where
  marked p d := (xs.filter (gate (c.load p) (mark d))).length
  deep p d := (xs.filter (gate (c.load p) (deeper d))).length

def Grades (xs : List J) (R height : Nat) :=
  ∀ (p : Path) j, p.length+j = height → Bound xs (c.load p) R 1 (2^j)

def bill (xs : List J) (d k : Nat) :=
  (c.run [] d k,cost (localFee (c.sizes xs)) [] d k)

variable {c}
theorem priced (grades : c.Grades xs R k) (room : 16^3*R^2*2^k ≤ d^3) (hd : 0 < d) :
    48*R^3 * cost (localFee (c.sizes xs)) [] d k * d^6 ≤
    (2^k)^3*(xs.length*484^3) := by
  refine charge (height:=k) ?_ (Nat.zero_add _) hd room
  intro p j v len pos r live
  have h := dense r live
  have a (b : Bool) := grades (b::p) j (by simp only [List.length_cons];omega)
  have markLo (b : Bool) := smallList (d:=v) (a b) h (a:=mark v) (u:=1)
    (by rw [Nat.one_mul];exact (rounding _ pos).1)
  have deepLo (b : Bool) := smallList (d:=v) (a b) h (a:=deeper v) (u:=5)
    (rounding _ pos).2.1
  have f := markLo false
  have g := markLo true
  have x := deepLo false
  have y := deepLo true
  rw [show 4*(48*R^3)*localFee (c.sizes xs) p v*v^6 =
      192*(localFee (c.sizes xs) p v*R^3*v^6) by
        rw [← Nat.mul_assoc 4 48,Nat.mul_right_comm _ (R^3),Nat.mul_assoc 192,
          Nat.mul_assoc 192]]
  simp only [localFee,sizes,Nat.add_mul,Nat.mul_assoc 3]
  omega

#print axioms priced
end Bank
end PaperCompact.LocalProduct
end


section

namespace PaperCompact.Native
open Graph PaperCompact.Cross PaperSupport PaperCutoff Lean.Grind Lean.Grind.Semiring
variable {I J K : Type} [Ring K]

def action (K I : Type) [Ring K] : Action (Op K I) I K where
  act := Op.app
  unit x := funext (Op.one_apply x)
  diff := Op.sub_apply
  comp := Op.mul_apply
  point A eq := Op.point fun x t => by rw [eq,Op.zero_apply]

def liftDivision (q : Division K) : Division (Op K I) where
  inv k := Op.scalar (q.inv k)
  ok k := by
    apply Op.point
    intro x i
    change (@Nat.cast K Semiring.natCast (k+1)) * (q.inv k * x i) = (1 : Op K I).app x i
    rw [← mul_assoc,Op.one_apply]
    change scale (k+1) (q.inv k) * x i = _
    rw [q.ok,one_mul]

def filter (K : Type) [Ring K] (f : I → Bool) : Op K I where
  app x i := if f i then x i else 0
  linear x y i := by split <;> simp only [add_zero]

theorem read (f : I → Bool) (x : I → K) (i : I) :
    (filter K f).app x i = if f i then x i else 0 := rfl

def masks (K : Type) [Ring K] (index : I → J) : Masks J (Op K I) where
  cut f := filter K (fun i => f (index i))
  zero := Op.point fun x i => by simp [read]
  partition f g := by
    apply Op.point
    intro x i
    cases a : f (index i) <;> cases b : g (index i) <;>
      simp [read,miss,meet,a,b,add_zero,AddCommMonoid.zero_add]

theorem nested (K : Type) [Ring K] (index : I → J) : Nested (masks K index) := by
  intro f g fg
  constructor <;> apply Op.point <;> intro x i <;> cases h : f (index i)
  all_goals
    first | simp [masks,read,h,fg _ h] | simp [masks,read,h]

variable {us : List (Op K I)} {H : Op K I} {ell : Nat}
    (s : Supplier (action K I) us H ell) (grade : I → Nat) (lo hi : Nat)
    (raise : Gap (fun i => grade i + s.label i) Op.app 1 H)

def window : Window s where
  grade := grade
  low := lo
  high := hi
  M := filter K (fun i => decide (lo ≤ grade i ∧ grade i ≤ hi))
  L k := filter K (fun i => decide (grade i+k ≤ hi + (ell-1)))
  A k := filter K (fun i => decide (lo+k ≤ grade i + (ell-1)))
  step := raise
  keep x i := by simp only [action,read,decide_eq_true_eq]
  down k x i := by simp only [action,read,decide_eq_true_eq]
  up k x i := by simp only [action,read,decide_eq_true_eq]

#print axioms nested
#print axioms window
end PaperCompact.Native

namespace Graph.Signed.Stationary
open Lean.Grind Codec
variable {X : Type}

def indices (a : Codec X) (f : X → Bool) :=
  (List.finRange a.size).filter fun i => f (a.read i.val)

def retain (a : Codec X) (f : X → Bool) (h : 0 < (indices a f).length) : Codec X where
  size := (indices a f).length
  pos := h
  ok x := a.ok x ∧ f x = true
  read j := a.read ((indices a f).get ⟨j % (indices a f).length,Nat.mod_lt j h⟩).val
  rank x := ⟨(indices a f).idxOf (a.rank x) % (indices a f).length,Nat.mod_lt _ h⟩
  valid j _ := by
    have m := List.getElem_mem (l:=indices a f) (Nat.mod_lt j h)
    have lt := Nat.mod_lt j h
    exact ⟨a.valid _ (indices a f)[j % (indices a f).length].isLt,(List.mem_filter.mp m).2⟩
  read_rank x hx := by
    have k : (indices a f).idxOf (a.rank x) < (indices a f).length := by
      apply List.idxOf_lt_length_iff.mpr
      exact List.mem_filter.mpr ⟨List.mem_finRange _,by rw [a.read_rank _ hx.1,hx.2]⟩
    simp only [List.get_eq_getElem,Nat.mod_eq_of_lt k,List.getElem_idxOf k,a.read_rank _ hx.1]
  rank_read j hj := by
    have e : (indices a f).Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
    have z : a.rank (a.read (indices a f)[j]) = (indices a f)[j] :=
      Fin.ext (a.rank_read _ (indices a f)[j].isLt)
    simp only [List.get_eq_getElem,Nat.mod_eq_of_lt hj,z,e.idxOf_getElem j hj]

def rest (n : Nat) (x : Control) : Control :=
  (x.1,x.2.1,fun j => x.2.2 (n+j))

def front (w : Nat) (a : Codec Control) : Codec Control :=
  let c := a.pair (key w)
  { size := c.size, pos := c.pos
    ok := fun x => c.ok (uncons x)
    read := fun j => rebuild (c.read j)
    rank := fun x => c.rank (uncons x)
    valid := fun j hj => c.valid j hj
    read_rank := fun x hx => by rw [c.read_rank (uncons x) hx,redo]
    rank_read := fun j hj => c.rank_read j hj }

def bank (a : Codec Control) (w : Nat) : Nat → Codec Control
  | 0 => a
  | n+1 => front w (bank a w n)

variable (a : Codec Control) (w n : Nat)
theorem volume : (bank a w n).size = a.size*(2^(4*w))^n := by
  induction n with
  | zero => simp [bank]
  | succ n ih =>
    change (bank a w n).size * 2^(4*w) = _
    rw [ih,Nat.pow_succ,Nat.mul_assoc]

theorem ready (x : Control) : (bank a w n).ok x ↔
    a.ok (rest n x) ∧ ∀ i, i < n → x.2.2 i < 2^(4*w) := by
  induction n generalizing x with
  | zero => simp [bank,rest]
  | succ n ih =>
    change (bank a w n).ok (uncons x).1 ∧ x.2.2 0 < 2^(4*w) ↔ _
    have e : rest n (uncons x).1 = rest (n+1) x := by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      funext i
      simp only [rest,uncons,tail];rw [show n+i+1=n+1+i by omega]
    rw [ih,e]
    constructor
    · rintro ⟨⟨p,q⟩,t⟩
      refine ⟨p,?_⟩
      rintro (_|i) l
      · exact t
      · exact q i (by omega)
    · rintro ⟨p,q⟩
      exact ⟨⟨p,fun i l => q (i+1) (by omega)⟩,q 0 (by omega)⟩

theorem rotate_ok (i : Nat) (hi : i < n) (x : Control) (hx : (bank a w n).ok x) :
    (bank a w n).ok (rotate i x) := by
  rw [ready] at hx ⊢
  have e : rest n (rotate i x) = rest n x := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext k
    have eq : Codec.swap i (n+k) = n+k := by unfold Codec.swap;split <;> grind
    simp only [rest,rotate,eq]
  rw [e]
  refine ⟨hx.1,?_⟩
  intro j hj
  apply hx.2 (Codec.swap i j)
  unfold Codec.swap;split <;> grind

theorem aligned (i : Nat) : Key.Aligned (rotated (front w a) i) i w := by
  constructor
  · exact Nat.dvd_mul_left _ _
  intro j _ y hy
  let b := 2^(4*w)
  have t : 0 < b := Nat.pow_pos (by decide)
  have e : j%b ^^^ y < b := Nat.xor_lt_two_pow (Nat.mod_lt _ t)
    (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2*w ≤ 4*w)))
  change rotate i (rebuild (a.read ((j/b*b + (j%b ^^^ y))/b),
    (j/b*b + (j%b ^^^ y))%b)) = Key.xorKey i y (rotate i (rebuild (a.read (j/b),j%b)))
  rw [Port.div_at _ e,Port.mod_at _ e,← rotate_key,← low]

def keys : Keys (bank a w (n+1)).layout w where
  bank i := rotated (bank a w (n+1)) (selected n i)
  perm i := perm _ (selected n i) (rotate_ok a w (n+1) _ (by unfold selected;split <;> omega))

variable {K : Type} {g k : Nat}
theorem keyReady (i : Nat) (hi : i ≤ n) (hg : w < g) (hw : ∃ d, w = 2^d)
    (c : Bool) : (keys a w n).Ready g k (Expr.key (K:=K) i c) := by
  refine ⟨?_,hg,hw⟩
  change Key.Aligned (rotated (bank a w (n+1)) (selected n i)) i w
  rw [selected,ite_eq_left (Nat.lt_succ_of_le hi)]
  exact aligned ..

#print axioms keyReady
end Graph.Signed.Stationary

namespace Graph.Signed.Stationary
open Lean.Grind PaperCompact
variable {K J : Type} {g w : Nat}



structure Slice (J : Type) where
  ambient : Codec Control
  moving : Control → J
  keep : J → Bool
  live : 0 < (indices ambient (fun x => keep (moving x))).length

namespace Slice
variable (s : Slice J)

def outside := retain s.ambient (fun x => s.keep (s.moving x)) s.live
def raw (w : Nat) := bank s.ambient w 17
def compact (w : Nat) := bank s.outside w 17
def selector (x : Index Data) := s.moving (rest 17 (index x))

theorem retained (x : Control) : (s.compact w).ok x ↔
    (s.raw w).ok x ∧ s.keep (s.moving (rest 17 x)) = true := by
  rw [compact,raw,ready,ready]
  change ((_ ∧ _) ∧ _) ↔ ((_ ∧ _) ∧ _)
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

def Fixed (w k : Nat) (t : Table K) := Codec.Safe (s.raw w) k t ∧
    ∀ x, (s.raw w).ok x → ∀ e ∈ t, s.moving (rest 17 (e.src x)) = s.moving (rest 17 x)

theorem safe {k : Nat} {t : Table K} (h : s.Fixed w k t) :
    Codec.Safe (s.compact w) k t := by
  intro x hx e he
  obtain ⟨a,b⟩ := (s.retained _).mp hx
  obtain ⟨q,z⟩ := h.1 _ a e he
  exact ⟨(s.retained _).mpr ⟨q,by rw [h.2 x a e he,b]⟩,z⟩

def Legal (w g : Nat) (t : Nat → Nat → Table K) :=
  w < g ∧ (∃ d, w = 2^d) ∧ ∀ i j, i < j → j ≤ 16 → s.Fixed w (2*g) (t i j)

theorem sumReady (xs : List Nat) (f : Nat → Expr K)
    (h : ∀ i ∈ xs, (keys s.outside w 16).Ready g (2*g) (f i)) :
    (keys s.outside w 16).Ready g (2*g) (Expr.sum (xs.map f)) := by
  induction xs with
  | nil => intro i hi e he;cases he
  | cons i xs ih => exact ⟨h i (List.mem_cons_self ..),ih (fun j m => h j (List.mem_cons_of_mem _ m))⟩

variable {t : Nat → Nat → Table K}
theorem groupReady (h : s.Legal w g t) (i : Nat) (hi : i < 16) :
    (keys s.outside w 16).Ready g (2*g) (Expr.group 16 i t) := by
  have a := keyReady (K:=K) (k:=2*g) s.outside w 16 i (by omega) h.1 h.2.1 (i==0)
  refine ⟨a,?_,a⟩
  apply sumReady
  intro j hj
  rw [List.mem_range] at hj
  have b := keyReady (K:=K) (k:=2*g) s.outside w 16 (i+1+j) (by omega) h.1 h.2.1 true
  exact ⟨b,(s.safe (h.2.2 _ _ (by omega) (by omega))).fits,b⟩

theorem programReady (h : s.Legal w g t) (m : Mode) :
    (keys s.outside w 16).Ready g (2*g) (Expr.program 16 m t) := by
  cases m with
  | forward => exact s.sumReady _ _ (fun i hi => s.groupReady h i (List.mem_range.mp hi))
  | decoder => exact s.groupReady h 0 (by decide)
#print axioms programReady
end Slice
end Graph.Signed.Stationary

namespace Graph.Signed.Stationary.Slice
open Lean.Grind PaperCompact
variable {J K : Type} [CommRing K] (s : Slice J) (w g H : Nat)

def mask (K : Type) [CommRing K] (s : Slice J) := (Native.masks K s.selector).cut s.keep

theorem projected (x : Index Data → K) (z : Index Data) :
    (mask K s).app x z = if s.keep (s.selector z) then x z else 0 := rfl

def gather (x : Nat → Index Data → K) : Rows.Tape K :=
  let C := s.compact w
  let D := 2^(2*g)
  Rows.tab (H*C.size*D) fun i => x (i/(D*C.size)) (bundle (C.read ((i/D)%C.size)) (i%D))

def scatter (ys : Rows.Tape K) (h : Nat) (z : Index Data) : K :=
  let C := s.compact w
  if s.keep (s.selector z) then
    Rows.get ys ((h*C.size + (C.rank (index z)).val)*2^(2*g)+z.2.2.2) 0
  else 0

def restricted (x : Nat → Index Data → K) (h : Nat) :=
  if h < H then (mask K s).app (x h) else fun _ => 0

theorem loaded (x : Nat → Index Data → K) :
    (s.compact w).layout.Reads (2*g)
      (Rows.initial (s.compact w).size (2^(2*g)) (s.gather w g H x))
      0 (s.restricted H x) := by
  intro h d j hd hj
  change j < (s.compact w).size at hj
  have dj := Port.decode (h:=h) hj hd
  simp only [Port.flat] at dj
  have e := ((s.retained _).mp ((s.compact w).valid j hj)).2
  dsimp only [Rows.initial,gather,restricted,Codec.layout]
  split
  · next hh =>
    rw [Rows.get_tab _ _ (Port.below (Port.below hh hj) hd),dj.1,dj.2.1,dj.2.2]
    have sb (y : Control) : s.selector (bundle y d) = s.moving (rest 17 y) := rfl
    rw [projected,sb,ite_eq_left e]
  · next hh =>
    have ub : H*(s.compact w).size*2^(2*g) ≤
        (h*(s.compact w).size+j)*2^(2*g)+d :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans
        (Nat.mul_le_mul_right _ (Nat.le_of_not_lt hh)) (Nat.le_add_right ..))) (Nat.le_add_right ..)
    unfold Rows.get;rw [Array.getElem?_eq_none (by simpa only [Rows.tab,Array.size_ofFn] using ub)];rfl

def rows (m : Mode) (t : Nat → Nat → Table K) :=
  (keys s.outside w 16).compile (Expr.program 16 m t) 0 0

def array (m : Mode) (t : Nat → Nat → Table K) (call : Rows.Child K)
    (x : Nat → Index Data → K) :=
  let rs := s.rows w m t
  Rows.applyPlan call g H (s.compact w).size rs.length (rs.map Rows.record)
    (s.gather w g H x)

variable {w g H}
theorem sandwich {t : Nat → Nat → Table K} (m : Mode) (legal : s.Legal w g t)
    {c : K} {call : Rows.Child K} (ready : Rows.Ready g c call)
    (x : Nat → Index Data → K) (h : Nat) (hh : h < H) (z : Index Data)
    (hz : (s.raw w).ok (index z)) (hd : z.2.2.2 < 2^(2*g)) :
    s.scatter w g (s.array w g H m t call x) h z =
      (mask K s * (Expr.program 16 m t).value (Key.prep w c) * mask K s).app (x h) z := by
  let D := keys s.outside w 16
  let C := s.compact w
  let j := C.rank (index z)
  have l := s.programReady legal m
  have r := D.correct l (Nat.le_refl 0) c (s.loaded w g H x) h z.2.2.2 j hd j.isLt
  simp only [Nat.zero_add,restricted,ite_eq_left hh] at r
  change _ = (if s.keep (s.selector z) then
    ((Expr.program 16 m t).value (Key.prep w c)).app ((mask K s).app (x h)) z else 0)
  dsimp only [scatter,array,rows]
  split
  · next he =>
    have v := (s.retained _).mpr ⟨hz,he⟩
    have k : bundle (C.read j) z.2.2.2 = z := by
      unfold j;rw [C.read_rank _ v];rfl
    change _ = ((Expr.program 16 m t).value (Key.prep w c)).app ((mask K s).app (x h))
      (bundle (C.read j) z.2.2.2) at r
    rw [k] at r
    exact (Rows.result_at call ready _ (D.fits l) _ hh j.isLt hd).trans r
  · rfl
#print axioms sandwich
end Graph.Signed.Stationary.Slice

namespace Graph.Signed.Stationary.Slice
open Lean.Grind
variable {J K : Type} [CommRing K] (s : Slice J) {w g : Nat} {t v : Nat → Nat → Table K}

theorem invoice (m : Mode) (u : s.Legal w g t) (H : Nat) (rate : Nat → Nat) :
    Port.bill (Port.price H rate) (s.rows w m t) =
      (Expr.program 16 m t).calls*(H*(s.compact w).size*rate w) ∧
    Port.bill (Port.scans H) (s.rows w m t) =
      Keys.scans (Expr.program 16 m t)*(H*(s.compact w).size) :=
  (keys s.outside w 16).invoice (s.programReady u m) 0 0 H rate

theorem paid (u : s.Legal w g t) (p : s.Legal w g v) (H : Nat) (rate : Nat → Nat) :
    Port.bill (Port.price H rate) (s.rows w .forward t) +
    Port.bill (Port.price H rate) (s.rows w .decoder v) =
      338*(H*((indices s.ambient (fun x => s.keep (s.moving x))).length*(2^(4*w))^17)*rate w) := by
  rw [(s.invoice .forward u H rate).1,(s.invoice .decoder p H rate).1,
    (Expr.price t).1,(Expr.price v).2,← Nat.add_mul,compact,volume]
  rfl

private theorem scale {a b : Nat} (e : 600*a ≤ b) (H W r : Nat) :
    600*(338*(H*(a*W)*r)) ≤ 338*(H*(b*W)*r) := by
  have h := Nat.mul_le_mul_left 338 (Nat.mul_le_mul_right r
    (Nat.mul_le_mul_left H (Nat.mul_le_mul_right W e)))
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

theorem discount (u : s.Legal w g t) (p : s.Legal w g v) (H : Nat) (rate : Nat → Nat)
    (e : 600*s.outside.size ≤ s.ambient.size) :
    600*(Port.bill (Port.price H rate) (s.rows w .forward t) +
      Port.bill (Port.price H rate) (s.rows w .decoder v)) ≤
      338*(H*(s.raw w).size*rate w) := by
  rw [s.paid u p,raw,volume]
  exact scale e _ _ _

#print axioms paid
#print axioms discount
end Graph.Signed.Stationary.Slice



namespace PaperCompact.LocalSum
open Graph Lean.Grind Lean.Grind.Semiring Cross
variable {I J K : Type} [Ring K] {sel : I → J}

def cut (K : Type) [Ring K] (sel : I → J) (f : Filter J) := (Native.masks K sel).cut f
theorem test (sel : I → J) (f : Filter J) (x : I → K) (i : I) :
    (cut K sel f).app x i = if f (sel i) then x i else 0 := rfl

theorem branch (sel : I → J) (M : Op K I) (T A D : Filter J)
    (h : cut K sel A * M = M * cut K sel A) (q : Includes (miss T A) D)
    (x tail : I → K)
    (child : tail = (cut K sel D * M * cut K sel D).app ((cut K sel (miss T A)).app x))
    (i : I) (hi : T (sel i) = true) :
    (if A (sel i) then M.app ((cut K sel (meet T A)).app x) i else tail i) =
      M.app ((cut K sel T).app x) i := by
  let y := (cut K sel T).app x
  let l := (cut K sel (miss T A)).app x
  have fixed : M.app ((cut K sel A).app y) i = (cut K sel A).app (M.app y) i :=
    congrArg (fun u : Op K I => u.app y i) h.symm
  have arm : (cut K sel (meet T A)).app x = (cut K sel A).app y := by
    funext j
    simp only [y,test,meet]
    by_cases e : A (sel j) = true <;> simp [e]
  rw [arm,fixed,test]
  split
  · rfl
  · next missA =>
    have deep := q _ (by simp [miss,hi,missA] : miss T A (sel i) = true)
    have ins : (cut K sel D).app l = l :=
      congrArg (fun v : Op K I => v.app x) ((Native.nested K sel) _ _ q).1
    have splitY : y = fun j => l j + (cut K sel A).app y j := by
      rw [← arm]
      exact congrArg (fun v : Op K I => v.app x)
        ((Native.masks K sel).partition T A)
    rw [child,Op.mul_apply,Op.mul_apply,ins,test,ite_eq_left deep]
    change M.app l i = M.app y i
    rw [splitY,M.linear,fixed,test,ite_eq_right missA,add_zero]



abbrev markAt := LocalProduct.mark
abbrev next := LocalProduct.deeper

structure Moving (sel : I → J) (K : Type) [Ring K] where
  height : Nat
  load : Path → J → Nat
  limit : ∀ p k, p.length + k = height → ∀ j, load p j ≤ 2^k
  triangle : ∀ p b, p.length < height → ∀ j, load p j ≤ load (b::p) j + load ((!b)::p) j
  call : Path → Op K I
  split : ∀ p, p.length < height → call p = call (false::p) + call (true::p)
  fixed : ∀ p b d, p.length < height →
    let a := cut K sel (fun j => decide (markAt d ≤ load ((!b)::p) j))
    a * call (b::p) = call (b::p) * a

namespace Moving
variable (m : Moving sel K)

def tail (p : Path) (d : Nat) : Filter J := fun j => decide (d ≤ m.load p j)
def mark (p : Path) (b : Bool) (d : Nat) := m.tail ((!b)::p) (markAt d)
def fork (p : Path) (b : Bool) (d : Nat) := miss (m.tail p d) (m.mark p b d)

theorem step (p : Path) (b : Bool) (d : Nat) (hp : p.length < m.height) :
    Includes (m.fork p b d) (m.tail (b::p) (next d)) := by
  exact LocalProduct.reaches (m.triangle p b hp)

def pick (p : Path) (b : Bool) (d : Nat) (x recOut : I → K) (i : I) : K :=
  if m.mark p b d (sel i) then
    (m.call (b::p)).app ((cut K sel (meet (m.tail p d) (m.mark p b d))).app x) i
  else recOut i

def run (p : Path) : Nat → Nat → (I → K) → I → K
  | 0, _, _ => fun _ => 0
  | k+1, d, x =>
    if 2^(k+1) < d then fun _ => 0 else
    let child := fun b => run (b::p) k (next d) ((cut K sel (m.fork p b d)).app x)
    fun i => if m.tail p d (sel i) then
      m.pick p false d x (child false) i + m.pick p true d x (child true) i else 0

theorem empty (p : Path) (k d : Nat) (hp : p.length+k = m.height) (e : 2^k < d)
    (x : I → K) : (fun _ : I => (0 : K)) =
      (freeze (cut K sel (m.tail p d)) (m.call p)).app x := by
  funext i
  rw [freeze,Op.mul_apply,Op.mul_apply,test,ite_eq_right]
  exact fun h => Nat.not_le_of_lt (Nat.lt_of_le_of_lt (m.limit p k hp _) e) (of_decide_eq_true h)

theorem correct (p : Path) (k d : Nat) (hp : p.length+k = m.height) (hd : 2 ≤ d)
    (x : I → K) : m.run p k d x = (freeze (cut K sel (m.tail p d)) (m.call p)).app x := by
  induction k generalizing p d x with
  | zero => rw [run];exact m.empty _ _ _ hp hd x
  | succ k ih =>
    have bound : p.length < m.height := by omega
    have nd : 2 ≤ next d := by unfold next LocalProduct.deeper LocalProduct.mark; omega
    rw [run]
    split
    · next e => exact m.empty p _ d hp e x
    · funext i
      rw [freeze,Op.mul_apply,Op.mul_apply,test]
      dsimp only
      split
      · next hi =>
        have a (b : Bool) := branch sel (m.call (b::p)) (m.tail p d) (m.mark p b d)
          (m.tail (b::p) (next d)) (m.fixed p b d bound) (m.step p b d bound) x _
          (ih (b::p) _ (by rw [List.length_cons];omega) nd _) i hi
        rw [m.split p bound,Op.add_apply]
        exact congr (congrArg (fun y => (· + ·) y) (a false)) (a true)
      · rfl
#print axioms correct
end Moving
end PaperCompact.LocalSum

namespace PaperCompact.LocalSum.Moving
open Graph Lean.Grind Cross
variable {I J K X : Type} [Ring K] {sel : I → J} (m : Moving sel K)
  (xs : List X) (read : X → J)

def count (f : Filter J) := (xs.filter (fun x => f (read x))).length

theorem mono {f g : Filter J} (h : Includes f g) : count xs read f ≤ count xs read g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    unfold count at *
    cases a : f (read x)
    · cases b : g (read x) <;> simp [a,b,ih] <;> omega
    · simpa [a,h _ a] using ih

theorem cover {f g u : Filter J} (h : Includes (miss f g) u) :
    count xs read f ≤ count xs read g + count xs read u := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    unfold count at *
    have e := h (read x)
    simp only [miss,Bool.and_eq_true] at e
    cases a : f (read x) <;> cases b : g (read x) <;> cases c : u (read x) <;>
      simp [a,b,c] at e ⊢ <;> omega

def marks (p : Path) (d : Nat) :=
  count xs read (m.mark p false d) + count xs read (m.mark p true d)

def entrances (p : Path) (d : Nat) :=
  2*(m.marks xs read p d +
    count xs read (m.tail (false::p) (next d)) + count xs read (m.tail (true::p) (next d))) +
    3*count xs read (m.tail p d)


theorem layout (p : Path) (d : Nat) (hp : p.length < m.height) (hd : 0 < d) :
    m.entrances xs read p d ≤ 7*m.marks xs read p d := by
  have sm (b : Bool) : Includes (m.tail (b::p) (next d)) (m.mark p (!b) d) := by
    intro i hi
    simp only [tail,mark,Bool.not_not,decide_eq_true_eq] at hi ⊢
    exact Nat.le_trans (LocalProduct.rounding d hd).2.2 hi
  have cov : Includes (miss (m.tail p d) (m.mark p false d)) (m.mark p true d) :=
    fun i hi => sm false i (m.step p false d hp i hi)
  have a := cover xs read cov
  have l := mono xs read (sm false)
  have r := mono xs read (sm true)
  simp only [Bool.not_false,Bool.not_true] at l r
  unfold entrances marks
  omega

def cost (p : Path) : Nat → Nat → Nat × Nat
  | 0, _ => (0,0)
  | k+1, d =>
    if 2^(k+1) < d then (0,0) else
    let l := cost (false::p) k (next d)
    let r := cost (true::p) k (next d)
    (m.marks xs read p d + l.1 + r.1, m.entrances xs read p d + l.2 + r.2)

theorem cheap (p : Path) (k d : Nat) (hp : p.length+k = m.height) (hd : 2 ≤ d) :
    (m.cost xs read p k d).2 ≤ 7*(m.cost xs read p k d).1 := by
  induction k generalizing p d with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have nd : 2 ≤ next d := by unfold next LocalProduct.deeper LocalProduct.mark; omega
    have l := ih (false::p) _ (by rw [List.length_cons];omega) nd
    have r := ih (true::p) _ (by rw [List.length_cons];omega) nd
    have a := m.layout xs read p d (by omega) (by omega)
    rw [cost]
    split <;> dsimp only <;> omega

def budget (V k : Nat) := V*(484*2^k)^3
theorem larger (V k : Nat) : budget V (k+1) = 8*budget V k := by
  unfold budget
  rw [Nat.pow_succ 2 k,← Nat.mul_assoc 484,Nat.mul_pow (484*2^k) 2]
  change _ = 2^3 * _
  ac_rfl

theorem mark_bound {V k d R W : Nat} (hd : 0 < d)
    (h : W*R^3*(markAt d)^6 ≤ 16*V*(2^k)^3) :
    1200*(W*R^3*d^6) ≤ budget V (k+1) := by
  have a := Nat.pow_le_pow_left (LocalProduct.rounding d hd).1 6
  change d^6 ≤ (6*markAt d)^6 at a
  rw [Nat.mul_pow] at a
  have b := Nat.mul_le_mul_left (W*R^3) a
  rw [Nat.mul_left_comm (W*R^3)] at b
  rw [larger,budget,Nat.mul_pow 484,Nat.mul_left_comm V]
  rw [Nat.mul_assoc 16] at h
  omega



def Moments (R : Nat) := ∀ p k d, p.length+(k+1) = m.height → d ≤ 2^(k+1) →
    16^3*R^2*2^(k+1) ≤ d^3 → ∀ b,
    count xs read (m.mark p b d)*R^3*(markAt d)^6 ≤ 16*xs.length*(2^k)^3

theorem bound {R : Nat} (h : m.Moments xs read R) (p : Path) (k d : Nat)
    (hp : p.length+k = m.height) (hd : 2 ≤ d) (hv : 16^3*R^2*2^k ≤ d^3) :
    150*((m.cost xs read p k d).1*R^3*d^6) ≤ budget xs.length k := by
  induction k generalizing p d with
  | zero => simp [cost]
  | succ k ih =>
    rw [cost]
    split
    · simp
    · next e =>
      have ab (b : Bool) := mark_bound (by omega : 0 < d)
        (h p k d hp (Nat.le_of_not_lt e) hv b)
      have u := ab false
      have v := ab true
      have nd : 2 ≤ next d := by unfold next LocalProduct.deeper LocalProduct.mark; omega
      rw [Nat.pow_succ 2 k,Nat.mul_comm (2^k)] at hv
      have nv := LocalProduct.descend d (2^k) (16^3*R^2) (by omega) hv
      have z (b : Bool) : 150*((m.cost xs read (b::p) k (next d)).1*R^3*d^6) ≤
          3*budget xs.length k := by
        have l := ih (b::p) _ (by rw [List.length_cons];omega) nd nv
        have r := Nat.mul_le_mul_left ((m.cost xs read (b::p) k (next d)).1*R^3)
          (LocalProduct.dropSix d (by omega))
        rw [Nat.mul_left_comm _ 3] at r
        unfold next at l r ⊢
        omega
      have l := z false
      have r := z true
      rw [larger] at u v ⊢
      simp only [marks,Nat.add_mul]
      omega

theorem internal {R : Nat} (h : m.Moments xs read R) (p : Path) (k d : Nat)
    (hp : p.length+k = m.height) (hd : 2 ≤ d) (hv : 16^3*R^2*2^k ≤ d^3) :
    21*((m.cost xs read p k d).2*R^3*d^6) ≤ budget xs.length k := by
  have a := m.bound xs read h p k d hp hd hv
  have b := Nat.mul_le_mul_right (d^6) (Nat.mul_le_mul_right (R^3) (m.cheap xs read p k d hp hd))
  rw [Nat.mul_assoc 7,Nat.mul_assoc 7] at b
  omega
#print axioms bound
#print axioms internal
end PaperCompact.LocalSum.Moving

namespace PaperCompact.LocalSum.Moving
open Graph Lean.Grind Cross
variable {I J K X : Type} [Ring K] {sel : I → J} (m : Moving sel K)
  (xs : List X) (read : X → J)

theorem included {R d : Nat} (h : m.Moments xs read R) (hd : 2 ≤ d)
    (hv : 16^3*R^2*2^m.height ≤ d^3) {f : Filter J} (hf : Includes f (m.tail [] d)) :
    600*(count xs read f*R^3*d^6) ≤ budget xs.length m.height := by
  by_cases e : 2^m.height < d
  · have z := mono xs read (g:=fun _ => false) (f:=f) fun i hi =>
      False.elim ((Nat.not_le_of_lt (Nat.lt_of_le_of_lt (m.limit [] _ (Nat.zero_add _) i) e))
        (of_decide_eq_true (hf i hi)))
    have empty (u : List X) : count u read (fun _ => false) = 0 := by
      induction u with
      | nil => rfl
      | cons x u ih => unfold count at *; simp only [List.filter_cons,Bool.false_eq_true,↓reduceIte,ih]
    rw [empty] at z
    simp [Nat.eq_zero_of_le_zero z]
  · have hh : 0 < m.height := by
      by_cases h' : 0 < m.height
      · exact h'
      have hz : m.height = 0 := by omega
      rw [hz,Nat.pow_zero] at e;omega
    have a := mono xs read hf
    have cov : Includes (miss (m.tail [] d) (m.mark [] false d)) (m.mark [] true d) :=
      LocalProduct.own (by omega) (m.triangle [] false hh)
    have b := cover xs read cov
    let k := m.height - 1
    have j : k+1 = m.height := by unfold k; omega
    rw [← j] at e hv ⊢
    have ab (u : Bool) := mark_bound (by omega : 0 < d)
      (h [] k d ((Nat.zero_add _).trans j) (Nat.le_of_not_lt e) hv u)
    have z := Nat.mul_le_mul_right (d^6) (Nat.mul_le_mul_right (R^3) (Nat.le_trans a b))
    simp only [Nat.add_mul] at z
    have l := ab false
    have r := ab true
    omega

theorem permitted {R d : Nat} (h : m.Moments xs read R) (hd : 2 ≤ d)
    (hv : 16^3*R^2*2^m.height ≤ d^3) {f : Filter J} (hf : Includes f (m.tail [] d))
    (base : 484*2^m.height ≤ R*d^2) :
    600*count xs read f ≤ xs.length := by
  have a := m.included xs read h hd hv hf
  have b := Nat.mul_le_mul_left xs.length (Nat.pow_le_pow_left base 3)
  rw [Nat.mul_pow R,← Nat.pow_mul] at b
  have r : 0 < R := by
    have u := Nat.pow_pos (n:=m.height) (by decide : 0 < 2)
    by_cases x : R = 0
    · rw [x,Nat.zero_mul] at base;omega
    · omega
  have e := Nat.le_trans a b
  rw [Nat.mul_assoc (count xs read f),← Nat.mul_assoc 600] at e
  exact Nat.le_of_mul_le_mul_right e (Nat.mul_pos (Nat.pow_pos r) (Nat.pow_pos (by omega)))

end PaperCompact.LocalSum.Moving

namespace Graph.Signed.Stationary.Slice
open Lean.Grind Lean.Grind.Semiring PaperCompact PaperCompact.Cross PaperCompact.LocalSum
variable {J K : Type} [CommRing K] (s : Slice J) (m : Moving s.selector K) {w g H d R : Nat}
  {t v : Nat → Nat → Table K}

def move (d : Nat) (x : Index Data → K) :=
  (mask K s).app (m.run [] m.height d ((mask K s).app x))

theorem joined (mode : Mode) (legal : s.Legal w g t)
    {c : K} {call : Rows.Child K} (ready : Rows.Ready g c call)
    (x : Nat → Index Data → K) (h : Nat) (hh : h < H) (z : Index Data)
    (hz : (s.raw w).ok (index z)) (ha : z.2.2.2 < 2^(2*g)) (hd : 2 ≤ d)
    (hf : Includes s.keep (m.tail [] d)) :
    s.scatter w g (s.array w g H mode t call x) h z + s.move m d (x h) z =
    (mask K s * ((Expr.program 16 mode t).value (Key.prep w c) + m.call []) *
      mask K s).app (x h) z := by
  have l : mask K s * cut K s.selector (m.tail [] d) = mask K s :=
    ((Native.nested K s.selector) _ _ hf).2
  have r : cut K s.selector (m.tail [] d) * mask K s = mask K s :=
    ((Native.nested K s.selector) _ _ hf).1
  rw [s.sandwich mode legal ready x h hh z hz ha,move,
    m.correct [] _ _ (Nat.zero_add _) hd,freeze,← Op.mul_apply,← Op.mul_apply,
    ← mul_assoc,← mul_assoc,l,mul_assoc (mask K s * m.call []),r,left_distrib,right_distrib,Op.add_apply]

def baseRead (i : Fin s.ambient.size) := s.moving (s.ambient.read i.val)
def words := List.finRange s.ambient.size

theorem discounted (u : s.Legal w g t) (p : s.Legal w g v) (H : Nat) (rate : Nat → Nat)
    (h : m.Moments s.words s.baseRead R) (hd : 2 ≤ d)
    (hv : 16^3*R^2*2^m.height ≤ d^3) (hf : Includes s.keep (m.tail [] d))
    (base : 484*2^m.height ≤ R*d^2) :
    600*(Port.bill (Port.price H rate) (s.rows w .forward t) +
      Port.bill (Port.price H rate) (s.rows w .decoder v)) ≤
      338*(H*(s.raw w).size*rate w) := by
  have a := m.permitted s.words s.baseRead h hd hv hf base
  unfold words at a
  rw [List.length_finRange] at a
  exact s.discount u p H rate a

#print axioms joined
#print axioms discounted
end Graph.Signed.Stationary.Slice



namespace Graph.Signed.Stationary
open Lean.Grind Lean.Grind.Semiring PaperCompact PaperCompact.Cross PaperCompact.LocalSum
variable {J K : Type} [CommRing K]

def leaves (p : Path) : Nat → List Path
  | 0 => [p]
  | k+1 => leaves (false::p) k ++ leaves (true::p) k

theorem ancestor {p q : Path} {k : Nat} (h : q ∈ leaves p k) :
    ∃ u, q = u ++ p := by
  induction k generalizing p with
  | zero => exact ⟨[],by simpa [leaves] using h⟩
  | succ k ih =>
    rw [leaves,List.mem_append] at h
    rcases h with l|r
    · obtain ⟨u,rfl⟩ := ih l
      exact ⟨u++[false],by simp⟩
    · obtain ⟨u,rfl⟩ := ih r
      exact ⟨u++[true],by simp⟩

theorem separate {p q r : Path} {k : Nat} {b : Bool}
    (l : q ∈ leaves (b::p) k) (h : r ∈ leaves ((!b)::p) k) : q ≠ r := by
  obtain ⟨u,rfl⟩ := ancestor l
  obtain ⟨v,rfl⟩ := ancestor h
  intro e
  have a := congrArg List.reverse e
  simp only [List.reverse_append,List.reverse_cons,List.append_assoc] at a
  have z := List.append_cancel_left a
  simp at z

structure Homes (view : Control → J) (K : Type) [CommRing K] where
  height : Nat
  grade : Path → J → Int
  unit : ∀ p j, (grade p j).natAbs ≤ 1
  edits : Path → Table K
  other : ∀ p q, p ≠ q → ∀ e ∈ edits p, ∀ x,
    e.c x ≠ 0 → grade q (view (e.src x)) = grade q (view x)

namespace Homes
variable {view : Control → J} (s : Homes view K)

def sum (xs : List Path) (j : J) := (xs.map (fun p => s.grade p j)).sum
def depth (p : Path) := s.height - p.length
def gradeAt (p : Path) (j : J) := (s.sum (leaves p (s.depth p)) j).natAbs
def table (p : Path) := (leaves p (s.depth p)).flatMap s.edits

theorem total (p : Path) (k : Nat) (j : J) :
    (s.sum (leaves p k) j).natAbs ≤ 2^k := by
  induction k generalizing p with
  | zero => simpa [sum,leaves] using s.unit p j
  | succ k ih =>
    rw [leaves,Nat.pow_succ]
    unfold sum
    rw [List.map_append,List.sum_append]
    have a := ih (false::p)
    have b := ih (true::p)
    unfold sum at a b
    omega

theorem preserves (p : Path) (b : Bool) (e : Line K) (he : e ∈ s.table (b::p))
    (x : Control) (hc : e.c x ≠ 0) :
    s.gradeAt ((!b)::p) (view (e.src x)) = s.gradeAt ((!b)::p) (view x) := by
  obtain ⟨q,hq,hh⟩ := List.mem_flatMap.mp he
  unfold gradeAt sum
  congr 2
  exact List.map_congr_left (fun r hr => s.other q r (separate hq hr) e hh x hc)

theorem commute (A : Control → Bool) (t : Table K)
    (h : ∀ e ∈ t, ∀ x, e.c x ≠ 0 → A (e.src x) = A x) :
    let P := Native.filter K (fun z : Index Data => A (index z))
    P * run t = run t * P := by
  induction t with
  | nil =>
    change _ * (0 : Op K (Index Data)) = 0 * _
    rw [mul_zero,zero_mul]
  | cons e t ih =>
    have a := ih (fun f hf => h f (List.mem_cons_of_mem e hf))
    have b : let P := Native.filter K (fun z : Index Data => A (index z))
             P * execute e = execute e * P := by
      apply Op.point
      intro x z
      simp only [Op.mul_apply,Native.read,execute]
      by_cases hc : e.c (index z) = 0
      · simp [hc,zero_mul]
      · have d (y : Control) (v : Nat) : index (bundle y v) = y := rfl
        rw [d,h e (List.mem_cons_self ..) _ hc]
        split <;> simp only [mul_zero]
    dsimp only at a b ⊢
    rw [cons,left_distrib,right_distrib,b,a]

theorem divide (p : Path) (hp : p.length < s.height) :
    leaves p (s.depth p) = leaves (false::p) (s.depth (false::p)) ++
      leaves (true::p) (s.depth (true::p)) := by
  have h : s.depth p = s.depth (false::p)+1 := by unfold depth;rw [List.length_cons];omega
  rw [h,leaves];rfl

def moving : Moving (fun z => view (index z)) K where
  height := s.height
  load := s.gradeAt
  call p := run (s.table p)
  limit p k h j := by
    have e : s.depth p = k := by unfold depth;omega
    rw [gradeAt,e];exact s.total p k j
  triangle p b h j := by
    unfold gradeAt sum
    rw [s.divide p h,List.map_append,List.sum_append]
    cases b <;> simp only [Bool.not_true,Bool.not_false] <;> omega
  split p h := by unfold table;rw [s.divide p h,List.flatMap_append,append]
  fixed p b d _ := by
    apply commute (fun x => decide (markAt d ≤ s.gradeAt ((!b)::p) (view x)))
    intro e he x hx
    rw [s.preserves p b e he x hx]

#print axioms moving
end Homes
end Graph.Signed.Stationary

namespace Graph.Signed.Stationary.Homes
open Lean.Grind Lean.Grind.Semiring PaperCompact PaperCompact.Cross PaperCompact.LocalSum
variable {J K : Type} [CommRing K] {view : Control → J} (s : Homes view K) (a : Codec Control)

def frozen (p : Path) (b : Bool) (d : Nat) (x : Control) :=
  s.moving.mark p b d (view x)
def Safe (k : Nat) := ∀ p, Codec.Safe a k (s.edits p)

end Graph.Signed.Stationary.Homes

namespace PaperCompact.LocalSum.Moving
open Lean.Grind Cross PaperVolume LocalProduct
variable {I J K X A : Type} [Ring K] [Ring A] {sel : I → J} {masks : Masks X A}
  (m : Moving sel K) (xs : List X) (read : X → J)



theorem share {R : Nat} {p : Bank masks} (grades : p.Grades xs R m.height)
    (same : ∀ q i, p.load q i = m.load q (read i)) :
    m.Moments xs read R := by
  intro q k d len live room b
  have moment := grades ((!b)::q) k (by rw [List.length_cons];omega)
  have hv := moment.bound (dense room live)
  let gate := fun i => m.mark q b d (read i)
  have lower := PaperVolume.tail xs (p.load ((!b)::q)) gate (markAt d) 1 (fun i hi => by
    rw [Nat.one_mul,same]; exact of_decide_eq_true hi)
  have a := Nat.mul_le_mul_left (R^3) lower
  rw [Nat.one_pow,Nat.one_mul] at a
  have t := Nat.le_trans a hv
  unfold count
  change (xs.filter gate).length*R^3*(markAt d)^6 ≤ _
  calc
    _ = R^3*((xs.filter gate).length*(markAt d)^6) := by ac_rfl
    _ ≤ xs.length*(16*(2^k)^3) := t
    _ = _ := by ac_rfl
#print axioms share
end PaperCompact.LocalSum.Moving
end


section


namespace Graph.Signed.Stationary.Route
open Lean.Grind Lean.Grind.Semiring
abbrev Set := Control → Bool
abbrev Sources := Nat → Set
abbrev Picks := Control → List Nat
variable {K : Type} [CommRing K] (a : Codec Control) (src : Sources) (dst : Set) (loc : Picks)
def size (f : Set) := (indices a f).length

def rank (f : Set) (y : Control) := (indices a f).idxOf (a.rank y)

theorem below {f : Set} {y : Control} (hy : a.ok y) (hf : f y = true) :
    rank a f y < size a f :=
  List.idxOf_lt_length_iff.mpr (List.mem_filter.mpr
    ⟨List.mem_finRange _,by rw [a.read_rank _ hy,hf]⟩)

theorem back {f : Set} {y : Control} (hy : a.ok y) (hf : f y = true)
    (h : 0 < size a f) : (retain a f h).read (rank a f y) = y := by
  have e := below a hy hf
  simp only [rank,size] at e
  simp only [retain,rank,List.get_eq_getElem,Nat.mod_eq_of_lt e,List.getElem_idxOf e,a.read_rank _ hy]

end Graph.Signed.Stationary.Route

namespace Graph.Signed.Stationary.Route
open Lean.Grind Lean.Grind.Semiring
variable {K : Type} [CommRing K] (a : Codec Control) (k : Nat)
  (c : K) (src dst gate : Set)
abbrev Vec (K : Type) := Nat → Index Data → K

def Holds (x : Port.Bank K) (f : Vec K) :=
  ∀ y, a.ok y → src y = true → ∀ h d, d < 2^k →
    x h d (rank a src y) = f h (bundle y d)

end Graph.Signed.Stationary.Route

namespace Graph.Signed.Stationary.Homes
open Lean.Grind Lean.Grind.Semiring PaperCompact PaperCompact.Cross PaperCompact.LocalSum Route
variable {J K : Type} [CommRing K] {view : Control → J} (s : Homes view K)
  (a : Codec Control) (k : Nat) (c : K) (p : Path) (d : Nat)

def zone (y : Control) := s.moving.tail p d (view y)
def deeper (b : Bool) := s.zone (b::p) (next d)
def mark (b : Bool) := s.frozen p b d

end Graph.Signed.Stationary.Homes

namespace Graph.Signed.Stationary.Homes
open Lean.Grind PaperCompact PaperCompact.Cross PaperCompact.LocalSum Route
variable {J K : Type} [CommRing K] {view : Control → J} (s : Homes view K)
  (a : Codec Control) (p : Path) (d : Nat)

def ranks := List.finRange a.size
def readAt (view : Control → J) (i : Fin a.size) := view (a.read i.val)

end Graph.Signed.Stationary.Homes

namespace Graph.Signed.Stationary.Homes
open Lean.Grind PaperCompact PaperCompact.Cross PaperCompact.LocalSum Route
variable {J K : Type} [CommRing K] {view : Control → J}

def evalMark (c : K) (rs : List (Port.Row K)) (x : Port.Bank K) :=
  Port.run (Window.arithmetic c) rs 0 (fun _ => x) rs.length

structure Fast (s : Homes view K) (a : Codec Control) (k : Nat) (c : K) (L : Nat) where
  code : Path → Nat → Bool → List (Port.Row K)
  good : ∀ p d b, p.length < s.height →
    Port.Good 0 (2^k) (code p d b) 0 (fun _ => size a (s.mark p d b))
  square : ∀ p d b, p.length < s.height →
    Port.finalSize (code p d b) 0 (fun _ => size a (s.mark p d b)) (code p d b).length =
      size a (s.mark p d b)
  reads : ∀ p d b, p.length < s.height → ∀ {x : Port.Bank K} {f : Vec K},
    Holds a k (s.mark p d b) x f →
    Holds a k (s.mark p d b) (evalMark c (code p d b) x)
      (fun h => (s.moving.call (b::p)).app (f h))
  scans : ∀ p d b, p.length < s.height →
    Port.bill (Port.scans 1) (code p d b) ≤ L*size a (s.mark p d b)

end Graph.Signed.Stationary.Homes

namespace Graph.Signed.Stationary.Route
open Lean.Grind Lean.Grind.Semiring Port Port.Box
variable {K : Type} [CommRing K] {a : Codec Control} {k : Nat} {z : Set}

structure Leg (a : Codec Control) (k : Nat) (z : Set) (K : Type) where
  dst : Set
  gate : Set
  keep : ∀ y, z y = true → gate y = true → dst y = true
  body : Box K k (size a dst)

namespace Leg
variable (v : Leg a k z K)
def first (h : 0 < size a v.dst) : Row K where
  width := 0
  size := size a v.dst
  positive := h
  aligned := Nat.one_dvd _
  edges i :=
    let y := (retain a v.dst h).read i
    if z y && v.gate y then [⟨0,rank a z y,1,0⟩] else []

def code (p : Nat) : List (Row K) :=
  if h : 0 < size a v.dst then v.first h :: v.body.place (p+1) (p+1) else []

theorem good (p : Nat) (s : Shape) (hs : s 0 = size a z) :
    Good 0 (2^k) (v.code p) p s ∧
    size a v.dst ≤ finalSize (v.code p) p s (p+(v.code p).length) := by
  rw [code]
  split
  · next h =>
    have e := v.body.place_ok (Nat.le_refl (p+1))
      (s:=Port.put s (p+1) (v.first h).size) (by simp [Port.put,first])
    refine ⟨⟨⟨.inl rfl,?_⟩,e.1⟩,?_⟩
    · intro i hi f hf
      have t := (retain a v.dst h).valid i hi
      simp only [first] at hf
      split at hf
      · next g =>
        obtain rfl := List.mem_singleton.mp hf
        exact ⟨Nat.zero_le _,by rw [hs];exact below a t.1 ((Bool.and_eq_true ..).mp g).1,
          Nat.pow_pos (by decide)⟩
      · cases hf
    · rw [finalSize,List.length_cons,show p+((v.body.place (p+1) (p+1)).length+1)=
        p+1+(v.body.place (p+1) (p+1)).length by omega,← v.body.atTail,e.2];exact Nat.le_refl _
  · simp_all [Good]

theorem paid (p : Nat) :
    bill (scans 1) (v.code p) ≤ 2*size a v.dst+v.body.fee := by
  rw [code]
  split
  · next h =>
    have e (n : Nat) : total n (fun i => ((v.first h).edges i).length) ≤ n := by
      induction n with
      | zero => exact Nat.le_refl _
      | succ n ih =>
        rw [total];apply Nat.add_le_add ih
        simp only [first];split <;> simp
    rw [bill,place_fee,scans,Nat.one_mul,Nat.two_mul]
    exact Nat.add_le_add_right (Nat.add_le_add_left (e _) _) _
  · exact Nat.zero_le _

def act (c : K) (x : Bank K) :=
  if h : 0 < size a v.dst then v.body.eval c ((v.first h).eval (Window.arithmetic c) (fun _ => x))
  else fun _ _ _ => 0

theorem applyAt (c : K) (p : Nat) (x : Store K) (b d i : Nat) (hi : i<size a v.dst) :
    Port.run (Window.arithmetic c) (v.code p) p x (p+(v.code p).length) b d i =
      v.act c (x 0) b d i := by
  have h : 0<size a v.dst := by omega
  have u : (v.first h).eval (Window.arithmetic c) x =
      (v.first h).eval (Window.arithmetic c) (fun _ => x 0) := by
    funext l j r
    simp only [Row.eval,first,ite_true]
    split <;> rfl
  rw [act,code,dite_eq_left h,dite_eq_left h,Port.run,List.length_cons,
    show p+((v.body.place (p+1) (p+1)).length+1)=p+1+(v.body.place (p+1) (p+1)).length
      by omega,← v.body.atTail,v.body.place_eval c (Nat.le_refl _) _ _ _ _ hi]
  simp only [Port.put,ite_true,u]
#print axioms applyAt
#print axioms good
end Leg
end Graph.Signed.Stationary.Route

namespace Graph.Signed.Stationary.Route.Leg
open Lean.Grind Lean.Grind.Semiring Port Port.Box
variable {K : Type} [CommRing K] {a : Codec Control} {k : Nat} {z : Set}

abbrev Batch (a : Codec Control) (k : Nat) (z : Set) (K : Type) := List (Leg a k z K)

def build : Batch a k z K → Nat → List (Row K)
  | [], _ => []
  | v::vs, p => v.code p ++ build vs (p+(v.code p).length)

def send (y : Control) : Batch a k z K → Nat → List (Edge K)
  | [], _ => []
  | v::vs, p =>
    let t := p+(v.code p).length
    let es := send y vs t
    if v.gate y then ⟨t,rank a v.dst y,1,0⟩::es else es

def cost : Batch a k z K → Nat
  | [] => 0
  | v::vs => 2*size a v.dst + v.body.fee + cost vs

def answer (y : Control) (c : K) (x : Bank K) (b d : Nat) : Batch a k z K → K
  | [] => 0
  | v::vs => (if v.gate y then v.act c x b d (rank a v.dst y) else 0) + answer y c x b d vs

variable (xs : Batch a k z K)
theorem price (p : Nat) : bill (scans 1) (build xs p) ≤ cost xs := by
  induction xs generalizing p with
  | nil => exact Nat.le_refl _
  | cons v vs ih => rw [build,append_fee,cost];exact Nat.add_le_add (v.paid _) (ih _)

theorem issued (p : Nat) (s : Shape) (hs : s 0=size a z) :
    Good 0 (2^k) (build xs p) p s ∧
    ∀ y, a.ok y → z y = true → ∀ e ∈ send y xs p, e.src ≤ p+(build xs p).length ∧
      e.rank < finalSize (build xs p) p s e.src ∧ e.mask < 2^k := by
  induction xs generalizing p s with
  | nil => exact ⟨trivial,fun _ _ _ _ m => by cases m⟩
  | cons v vs ih =>
    have h := v.good p s hs
    have u := ih (p+(v.code p).length) _ ((earlier (v.code p) p s (Nat.zero_le p)).trans hs)
    rw [build]
    refine ⟨append_good h.1 u.1,?_⟩
    intro y hy hz e he
    rw [append_size,List.length_append,← Nat.add_assoc]
    simp only [send] at he
    split at he
    · next yes =>
      rcases List.mem_cons.mp he with rfl|m
      · have r := Nat.lt_of_lt_of_le (below a hy (v.keep y hz yes)) h.2
        exact ⟨Nat.le_add_right ..,by rw [earlier _ _ _ (Nat.le_refl _)];exact r,Nat.pow_pos (by decide)⟩
      · exact u.2 y hy hz e m
    · exact u.2 y hy hz e he

theorem evaluated (p : Nat) (x : Store K) (c : K) (b d : Nat) {y : Control}
    (hy : a.ok y) (hz : z y = true) :
    sumEdges (Window.arithmetic c) (Port.run (Window.arithmetic c) (build xs p) p x)
      b d (send y xs p) = answer y c (x 0) b d xs := by
  induction xs generalizing p x with
  | nil => rfl
  | cons v vs ih =>
    rw [build,send,answer,run_append]
    split
    · next yes =>
      rw [sumEdges,ih,old _ _ _ _ _ (Nat.zero_le p),old _ _ _ _ _ (Nat.le_refl _)]
      simp only [Nat.xor_zero,v.applyAt c p x b d _ (below a hy (v.keep y hz yes))]
      simp only [Window.arithmetic,one_mul]
    · rw [ih,old _ _ _ _ _ (Nat.zero_le p),AddCommMonoid.zero_add]

#print axioms issued
#print axioms evaluated
end Graph.Signed.Stationary.Route.Leg

namespace Graph.Signed.Stationary.Route.Leg
open Lean.Grind Lean.Grind.Semiring Port Port.Box
variable {K : Type} [CommRing K] {a : Codec Control} {k : Nat} {z : Set}
  (xs : Batch a k z K)

def last (h : 0<size a z) : Row K where
  width := 0
  size := size a z
  positive := h
  aligned := Nat.one_dvd _
  edges i := send ((retain a z h).read i) xs 0

def combine : Box K k (size a z) :=
  if h : 0<size a z then
    { rows := build xs 0 ++ [last xs h]
      good := by
        have u := issued xs 0 (fun _ => size a z) rfl
        refine append_good u.1 ⟨⟨.inl rfl,?_⟩,trivial⟩
        intro i hi
        have y := (retain a z h).valid i hi
        exact u.2 _ y.1 y.2
      square := by
        rw [append_size,List.length_append]
        simp only [List.length_cons,List.length_nil,finalSize,Nat.zero_add,Port.put,ite_true,last] }
  else Box.skip

theorem atRank (c : K) (x : Bank K) (b d : Nat) {y : Control}
    (hy : a.ok y) (hz : z y = true) :
    (combine xs).eval c x b d (rank a z y) = answer y c x b d xs := by
  have h : 0<size a z := by have := below a hy hz;omega
  rw [combine,dite_eq_left h,Box.eval]
  simp only [run_append,List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
  rw [newest]
  simp only [Row.eval,last,ite_true,back a hy hz]
  exact evaluated xs _ _ _ _ _ hy hz

theorem invoice (pair : ∀ y, a.ok y → z y = true → (send y xs 0).length = 2) :
    (combine xs).fee ≤ cost xs + 3*size a z := by
  rw [combine]
  split
  · next h =>
    have e : (last xs h).count = size a z * 2 := by
      refine Eq.trans (total_congr ?_) (total_const _ _)
      intro i hi
      have y := (retain a z h).valid i hi
      exact pair _ y.1 y.2
    simp only [Box.fee,append_fee,bill,Nat.add_zero,scans,Nat.one_mul,e]
    have r := price xs 0
    change bill (scans 1) _ + (size a z + _) ≤ _
    omega
  · exact Nat.zero_le _
#print axioms invoice
#print axioms atRank
end Graph.Signed.Stationary.Route.Leg

namespace Graph.Signed.Stationary
open Lean.Grind Lean.Grind.Semiring PaperCompact PaperCompact.Cross PaperCompact.LocalSum Route
variable {J K : Type} [CommRing K] {a : Codec Control} {k : Nat} {c : K}
  {x : Port.Bank K} {f : Vec K}

theorem Route.Leg.held {z : Route.Set} (v : Leg a k z K) (r : Holds a k z x f)
    {g : Vec K} (h : ∀ b, Holds a k v.dst b (fun u i =>
      if z (index i) && v.gate (index i) then f u i else 0) →
      Holds a k v.dst (v.body.eval c b) g) :
    Holds a k v.dst (v.act c x) g := by
  intro y hy hf
  have live : 0<size a v.dst := by have := below a hy hf;omega
  rw [act,dite_eq_left live]
  apply h _ _ y hy hf
  intro t ht he u d hd
  simp only [Port.Row.eval,first,ite_true,back a ht he,show index (bundle t d) = t by rfl]
  split
  · next g =>
    simp only [Port.sumEdges,Window.arithmetic,Nat.xor_zero,one_mul,add_zero]
    exact r _ ht ((Bool.and_eq_true ..).mp g).1 u d hd
  · rfl

namespace Homes.Fast
variable {view : Control → J} {s : Homes view K} {L : Nat}
  (u : Fast s a k c L) (p : Path) (d : Nat)

def marked (hp : p.length < s.height) (b : Bool) : Leg a k (s.zone p d) K :=
  ⟨s.mark p d b,s.mark p d b,fun _ _ h => h,
    ⟨u.code p d b,u.good p d b hp,u.square p d b hp⟩⟩

def deeper (hp : p.length < s.height) (b : Bool)
    (w : Port.Box K k (size a (s.deeper p d b))) : Leg a k (s.zone p d) K :=
  ⟨s.deeper p d b,fun y => !(s.mark p d b y),fun y h g =>
    s.moving.step p b d hp (view y) ((Bool.and_eq_true ..).mpr ⟨h,g⟩),w⟩

def list (hp : p.length < s.height)
    (w : ∀ b, Port.Box K k (size a (s.deeper p d b))) :=
  [u.marked p d hp false,deeper p d hp false (w false),
   u.marked p d hp true,deeper p d hp true (w true)]

def compiled (q : Path) : ∀ (_n v : Nat), Port.Box K k (size a (s.zone q v))
  | 0, _ => Port.Box.skip
  | n+1, v =>
    if 2^(n+1) < v then Port.Box.skip else
    if h : q.length<s.height then
      Leg.combine (u.list q v h (fun b => compiled (b::q) n (next v)))
    else Port.Box.skip

#print axioms compiled
end Homes.Fast
end Graph.Signed.Stationary

namespace Graph.Signed.Stationary.Homes.Fast
open Lean.Grind Lean.Grind.Semiring PaperCompact PaperCompact.Cross PaperCompact.LocalSum Route
variable {J K : Type} [CommRing K] {view : Control → J}
  {s : Homes view K} {a : Codec Control} {k L : Nat} {c : K}
  (u : Fast s a k c L) (p : Path) (d : Nat)

theorem live (n : Nat) (hp : p.length+n=s.height) (hd : 2≤d)
    {x : Port.Bank K} {f : Vec K} (r : Holds a k (s.zone p d) x f) :
    Holds a k (s.zone p d) ((u.compiled p n d).eval c x)
      (fun h => s.moving.run p n d (f h)) := by
  have no (p : Path) (n d : Nat) (e : p.length+n=s.height) (lt : 2^n<d)
      (y : Control) (h : s.zone p d y=true) : False :=
    Nat.not_le_of_lt (Nat.lt_of_le_of_lt (s.moving.limit p n e (view y)) lt)
      (of_decide_eq_true h)
  induction n generalizing p d x f with
  | zero => exact fun y _ h => False.elim (no p 0 d hp hd y h)
  | succ n ih =>
    by_cases lt : 2^(n+1)<d
    · exact fun y _ h => False.elim (no p _ _ hp lt y h)
    have hp' : p.length<s.height := by omega
    have nd : 2 ≤ next d := by unfold next LocalProduct.deeper LocalProduct.mark; omega
    have left (b : Bool) := (u.marked p d hp' b).held (c:=c) r
      (fun _ t => u.reads p d b hp' t)
    have right (b : Bool) := (deeper p d hp' b (u.compiled (b::p) n (next d))).held
      (c:=c) r (fun _ t => ih (b::p) (next d) (by rw [List.length_cons];omega) nd t)
    intro y hy hz h v hv
    rw [compiled,ite_eq_right lt,dite_eq_left hp',Leg.atRank _ _ _ _ _ hy hz]
    have keep : s.moving.tail p d ((fun z : Index Data => view (index z)) (bundle y v)) = true := hz
    have step (b : Bool) (z : s.mark p d b y=false) : s.deeper p d b y=true :=
      s.moving.step p b d hp' _ ((Bool.and_eq_true ..).mpr ⟨hz,congrArg (!·) z⟩)
    simp only [Moving.run,ite_eq_right lt,ite_eq_left keep]
    have one (b : Bool) :
        (if s.mark p d b y then (u.marked p d hp' b).act c x h v (rank a (s.mark p d b) y)
        else (deeper p d hp' b (u.compiled (b::p) n (next d))).act c x h v
          (rank a (s.deeper p d b) y)) =
        s.moving.pick p b d (f h)
          (s.moving.run (b::p) n (next d) ((cut K (fun z => view (index z))
            (s.moving.fork p b d)).app (f h))) (bundle y v) := by
      unfold Moving.pick
      have same : s.moving.mark p b d (view (index (bundle y v))) = s.mark p d b y := rfl
      rw [same]
      split
      · next e => exact left b y hy e h v hv
      · next e => exact right b y hy (step b (by simp_all only [Bool.not_eq_true])) h v hv
    rw [← one false,← one true]
    cases l : s.mark p d false y <;> cases t : s.mark p d true y <;>
      simp only [list,Leg.answer,marked,deeper,l,t,Bool.not_true,Bool.not_false,Bool.false_eq_true,
        ite_true,ite_false,AddCommMonoid.zero_add,add_zero]
#print axioms live
end Graph.Signed.Stationary.Homes.Fast

namespace Graph.Signed.Stationary.Homes.Fast
open Lean.Grind Lean.Grind.Semiring PaperCompact PaperCompact.Cross PaperCompact.LocalSum Route
variable {J K : Type} [CommRing K] {view : Control → J}
  {s : Homes view K} {a : Codec Control} {k L : Nat} {c : K}
  (u : Fast s a k c L) (p : Path) (d : Nat)

theorem charge (n : Nat) (hp : p.length+n = s.height) :
    (u.compiled p n d).fee ≤
      L*(s.moving.cost (ranks a) (readAt a view) p n d).1 +
      (s.moving.cost (ranks a) (readAt a view) p n d).2 := by
  induction n generalizing p d with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hp' : p.length < s.height := by omega
    rw [compiled,Moving.cost]
    by_cases e : 2^(n+1)<d
    · rw [ite_eq_left e];exact Nat.zero_le _
    simp only [ite_eq_right e,dite_eq_left hp']
    refine Nat.le_trans (Leg.invoice _ ?_) ?_
    · intro y _ _
      cases l : s.mark p d false y <;> cases t : s.mark p d true y <;>
        simp only [list,Leg.send,marked,deeper,l,t,Bool.not_true,Bool.not_false,
          Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_nil]
    · have x := ih (false::p) (next d) (by rw [List.length_cons];omega)
      have y := ih (true::p) (next d) (by rw [List.length_cons];omega)
      have j := u.scans p d false hp'
      have l := u.scans p d true hp'
      simp only [list,Leg.cost,marked,deeper,Port.Box.fee,Moving.entrances,Moving.marks,Nat.mul_add] at *
      change _ ≤ L*size a (s.mark p d false) + L*size a (s.mark p d true) +
        L*(s.moving.cost (ranks a) (readAt a view) (false::p) n (next d)).1 +
        L*(s.moving.cost (ranks a) (readAt a view) (true::p) n (next d)).1 +
        (2*size a (s.mark p d false)+2*size a (s.mark p d true)+
         2*size a (s.deeper p d false)+2*size a (s.deeper p d true)+3*size a (s.zone p d)+
          (s.moving.cost (ranks a) (readAt a view) (false::p) n (next d)).2+
          (s.moving.cost (ranks a) (readAt a view) (true::p) n (next d)).2)
      omega
#print axioms charge
end Graph.Signed.Stationary.Homes.Fast
end


section
namespace Graph.Signed.Stationary.Homes.Fast
open Lean.Grind PaperCompact PaperCompact.Cross PaperCompact.LocalSum Route
variable {J K : Type} [CommRing K] {view : Control → J}
  {s : Homes view K} {a : Codec Control} {k L : Nat} {c : K}
  (u : Fast s a k c L) (p : Path) (d : Nat)

def executeBank (p : Path) (n d : Nat) := (u.compiled p n d).eval c
theorem sandwich (hd : 2 ≤ d) {x : Port.Bank K} {f : Vec K}
    (r : Holds a k (s.zone [] d) x f) :
    Holds a k (s.zone [] d) (u.executeBank [] s.height d x) (fun h =>
      (s.moving.call []).app ((cut K (fun z : Index Data => view (index z))
        (s.moving.tail [] d)).app (f h))) := by
  intro y hy hf h v hv
  have z := u.live [] d s.height (Nat.zero_add _) hd r y hy hf h v hv
  have e : s.moving.tail [] d (view (index (bundle y v))) = true := hf
  dsimp only at z
  rw [s.moving.correct [] s.height d (Nat.zero_add _) hd,freeze,Op.mul_apply,Op.mul_apply,test,ite_eq_left e] at z
  exact z

#print axioms sandwich
end Graph.Signed.Stationary.Homes.Fast

namespace Graph.Signed.Stationary.Homes.Fast
open Lean.Grind PaperCompact PaperCompact.Cross PaperCompact.LocalSum Route
variable {J K : Type} [CommRing K] {view : Control → J}
  {s : Homes view K} {a : Codec Control} {k L : Nat} {c : K}
  (u : Fast s a k c L) (p : Path) (d : Nat)


def costRows (d : Nat) := (u.compiled [] s.height d).rows
theorem total (rate : Nat → Nat) (H : Nat) (hd : 2 ≤ d) :
    Port.bill (Port.price H rate) (u.costRows d) = 0 ∧
    Port.bill (Port.scans H) (u.costRows d) ≤
      H*(L+7)*(s.moving.cost (ranks a) (readAt a view) [] s.height d).1 := by

  have x := u.charge [] d s.height (Nat.zero_add _)
  have t := s.moving.cheap (ranks a) (readAt a view) [] s.height d (Nat.zero_add _) hd
  refine ⟨(u.compiled [] s.height d).free H rate,?_⟩
  rw [costRows,Port.Box.scans_eq,Nat.mul_assoc,Nat.add_mul]
  exact Nat.mul_le_mul_left _ (Nat.le_trans x (Nat.add_le_add_left t _))

theorem capped {R : Nat} (mom : s.moving.Moments (ranks a) (readAt a view) R)
    (hd : 2 ≤ d) (room : 16^3*R^2*2^s.height ≤ d^3) (H : Nat) :
    150*(Port.bill (Port.scans H) (u.costRows d)*R^3*d^6) ≤
      H*(L+7)*(a.size*(484*2^s.height)^3) := by
  have e := (u.total d (fun _ => 0) H hd).2
  have t := s.moving.bound _ _ mom [] _ d (Nat.zero_add _) hd room
  simp only [Moving.budget,ranks,List.length_finRange] at t
  refine Nat.le_trans (Nat.mul_le_mul_left 150 (Nat.mul_le_mul_right (d^6)
    (Nat.mul_le_mul_right (R^3) e))) ?_
  rw [Nat.mul_assoc (H*(L+7)),Nat.mul_assoc (H*(L+7)),Nat.mul_left_comm 150 (H*(L+7))]
  exact Nat.mul_le_mul_left _ t
#print axioms total
#print axioms capped
end Graph.Signed.Stationary.Homes.Fast

namespace Port.Box
open Lean.Grind Lean.Grind.Semiring
variable {K : Type} {k m g : Nat}

structure Feed (K : Type) (m : Nat) where
  weight : Nat → K
  rank : Nat → Nat
  safe : ∀ i, i < m → rank i < m

abbrev Term (K : Type) (k m : Nat) (g : Nat := 0) := Feed K m × Box K k m g

def stage : List (Term K k m g) → Nat → List (Row K)
  | [], _ => []
  | (_,b)::xs, p => b.place p 0 ++ stage xs (p+(b.place p 0).length)

def feeders : List (Term K k m g) → Nat → Nat → List (Edge K)
  | [], _, _ => []
  | (w,b)::xs, p, i =>
    ⟨b.dest p 0,w.rank i,w.weight i,0⟩ :: feeders xs (p+(b.place p 0).length) i

def expense : List (Term K k m g) → Nat
  | [] => 0
  | (_,b)::xs => b.fee + expense xs

def weighted [Ring K] (c : K) (x : Bank K) (h d i : Nat) : List (Term K k m g) → K
  | [] => 0
  | (w,b)::xs => w.weight i * b.eval c x h d (w.rank i) + weighted c x h d i xs

variable (xs : List (Term K k m g))

theorem stage_fee (p : Nat) : bill (scans 1) (stage xs p) = expense xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons t xs ih => rw [stage,append_fee,place_fee,ih,expense]

theorem stage_length (p : Nat) :
    (stage xs p).length = (xs.map (fun e => e.2.rows.length)).sum := by
  induction xs generalizing p with
  | nil => rfl
  | cons t xs ih => rw [stage,List.length_append,ih,place_length,List.map_cons,List.sum_cons]

theorem feeders_length (p i : Nat) : (feeders xs p i).length = xs.length := by
  induction xs generalizing p with
  | nil => rfl
  | cons t xs ih => rw [feeders,List.length_cons,ih,List.length_cons]

theorem stage_ok (p : Nat) (s : Shape) (hs : s 0 = m) :
    Good g (2^k) (stage xs p) p s ∧
    ∀ i, i < m → ∀ e ∈ feeders xs p i, e.src ≤ p+(stage xs p).length ∧
      e.rank < finalSize (stage xs p) p s e.src ∧ e.mask < 2^k := by
  induction xs generalizing p s with
  | nil => exact ⟨trivial,fun _ _ _ he => by cases he⟩
  | cons t xs ih =>
    let b := t.2
    let rs := b.place p 0
    let s' := finalSize rs p s
    have h₀ := Nat.zero_le p
    have h := b.place_ok h₀ hs
    have rest := ih (p+rs.length) s' ((earlier rs p s h₀).trans hs)
    rw [stage]
    refine ⟨append_good h.1 rest.1,?_⟩
    intro i hi e he
    rw [append_size,List.length_append,← Nat.add_assoc]
    rcases List.mem_cons.mp he with he|he
    · subst e
      have u := b.dest_le h₀
      exact ⟨Nat.le_trans u (Nat.le_add_right ..),
        by rw [earlier _ _ _ u,h.2];exact t.1.safe i hi,Nat.pow_pos (by decide)⟩
    · exact rest.2 i hi e he

theorem stage_eval [Ring K] (c : K) (p : Nat) (x : Store K) (h d i : Nat) (hi : i < m) :
    sumEdges (Window.arithmetic c) (run (Window.arithmetic c) (stage xs p) p x)
      h d (feeders xs p i) = weighted c (x 0) h d i xs := by
  induction xs generalizing p x with
  | nil => rfl
  | cons t xs ih =>
    rw [stage,feeders,sumEdges,weighted,run_append,ih]
    simp only [Nat.xor_zero]
    rw [old _ _ _ _ _ (t.2.dest_le (Nat.zero_le p)),t.2.place_eval c (Nat.zero_le p) x h d _ (t.1.safe i hi),
      old _ _ _ _ _ (Nat.zero_le p)]
    rfl

#print axioms stage_ok
#print axioms stage_eval
end Port.Box

namespace Port.Box
open Lean.Grind Lean.Grind.Semiring
variable {K : Type} {k m g : Nat} (xs : List (Term K k m g))

def join (hm : 0 < m) : Row K where
  width := 0
  size := m
  positive := hm
  aligned := Nat.one_dvd _
  edges := feeders xs 0

def liveMix (hm : 0 < m) : Box K k m g where
  rows := stage xs 0 ++ [join xs hm]
  good := by
    have z := stage_ok xs 0 (fun _ => m) rfl
    exact append_good z.1 ⟨⟨.inl rfl,z.2⟩,trivial⟩
  square := by
    rw [append_size,List.length_append]
    simp only [List.length_cons,List.length_nil,finalSize,Nat.zero_add,put,ite_true,join]

def mix := if h : 0 < m then liveMix xs h else skip

theorem mix_length (hm : 0 < m) :
    (mix xs).rows.length = (xs.map (fun e => e.2.rows.length)).sum + 1 := by
  rw [mix,dite_eq_left hm]
  simp only [liveMix,List.length_append,stage_length,List.length_cons,List.length_nil]

theorem mix_fee (hm : 0 < m) :
    (mix xs).fee = expense xs + m*(1+xs.length) := by
  rw [mix,dite_eq_left hm,fee,liveMix]
  simp only [append_fee,stage_fee,bill,scans,join,Row.count,feeders_length,total_const,
    Nat.one_mul,Nat.add_zero,Nat.mul_add,Nat.mul_one]

theorem mix_empty (ts : List (Term K k 0 g)) : (mix ts).rows = [] := rfl

theorem mix_eval [Ring K] (c : K) (x : Bank K) (h d i : Nat) (hi : i < m) :
    (mix xs).eval c x h d i = weighted c x h d i xs := by
  have hm := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  rw [mix,dite_eq_left hm,eval,liveMix]
  simp only [run_append,List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
  rw [newest]
  exact stage_eval xs c 0 (fun _ => x) h d i hi

#print axioms mix
#print axioms mix_eval
#print axioms mix_fee
end Port.Box

namespace Port.Box
open Lean.Grind Lean.Grind.Semiring OccupiedCube.Triangle
variable {K : Type} [CommRing K] {k m n : Nat}

structure Fan (K : Type) (k m n : Nat) where
  body : Body K k m
  step : Nat → Nat → Nat
  inside : ∀ i, i<m → ∀ a, a<n → step i a < m

structure Frame (k m : Nat) where
  src : Chart.Map
  dst : Chart.Map
  left : Chart.Fits src m k
  right : Chart.Fits dst m k
  perm : Chart.Inverse dst m

namespace Fan
variable (f : Fan K k m n) (g : Frame k m) (c : K)

def Sound := ∀ (x : Bank K) h d i, d<2^k → i<m →
  f.body.box.eval c x h d i = sum (fun j => x h d (f.step i j)) n

def prog (f : Fan K k m n) (g : Frame k m) := f.body.rechart g.src g.dst g.left g.right
def fromRank (i a : Nat) := g.src.rank (f.step (g.dst.rank i) a)
def shift (i a : Nat) := g.dst.mask i ^^^ g.src.mask (f.step (g.dst.rank i) a)

omit [CommRing K] in
theorem safe {i a : Nat} (hi : i<m) (ha : a<n) :
    f.fromRank g i a < m ∧ f.shift g i a < 2^k := by
  have x := g.right _ hi
  have y := g.left _ (f.inside _ x.1 _ ha)
  exact ⟨y.1,Nat.xor_lt_two_pow x.2 y.2⟩

def atEdge (x : Bank K) (h d i a : Nat) :=
  x h (d ^^^ f.shift g i a) (f.fromRank g i a)

theorem run (ok : f.Sound c) (x : Bank K) (h d i : Nat) (hd : d<2^k) (hi : i<m) :
    (f.prog g).eval c x h d i = sum (f.atEdge g x h d i) n := by
  have v := g.right i hi
  rw [prog,Body.read _ g.left g.right _ _ _ _ _ hd hi,Chart.Map.view,
    ok _ _ _ _ (Nat.xor_lt_two_pow hd v.2) v.1]
  apply sum_congr
  intro a _
  simp only [Chart.Map.view,atEdge,shift,fromRank,Nat.xor_assoc]

omit [CommRing K] in
theorem cost : (f.prog g).fee = f.body.box.fee :=
  f.body.fee_eq g.left g.right g.perm

omit [CommRing K] in
theorem live : (f.prog g).rows.length ≠ 0 := by
  simp [prog,Body.rechart,Chart.wrap]

include f in
omit [CommRing K] in
theorem pos : 0 < m := f.body.size ▸ f.body.last.positive

#print axioms run
#print axioms cost
end Fan
end Port.Box

namespace Port.Box.Fan
open Lean.Grind Lean.Grind.Semiring OccupiedCube.Triangle
variable {K : Type} [CommRing K] {k m n : Nat}
  (f : Fan K k m n) (g : Frame k m) (c : K)

abbrev Pairing (K : Type) := (Nat → K) × (Nat → K)
def outer (s : Pairing K) : Term K k m := (⟨s.1,id,fun _ h => h⟩,(f.prog g).weigh s.2)
def terms (ss : List (Pairing K)) := ss.map (f.outer g)

def value (i j : Nat) : List (Pairing K) → K
  | [] => 0
  | s::ss => s.1 i * s.2 j + value i j ss

def action (weight : Nat → Nat → K) (x : Bank K) (h d i : Nat) :=
  sum (fun j => weight i j * f.atEdge g x h d i j) n

theorem eval (ok : f.Sound c) (ss : List (Pairing K)) (x : Bank K) (h d i : Nat)
    (hd : d<2^k) (hi : i<m) :
    weighted c x h d i (f.terms g ss) =
      f.action g (fun r j => value r (f.fromRank g r j) ss) x h d i := by
  induction ss with
  | nil =>
    simp only [terms,List.map_nil,weighted,action,value,zero_mul]
    suffices ∀ a, (0:K) = sum (fun _ => 0) a from this n
    intro a
    induction a with
    | zero => rfl
    | succ a ih => rw [sum,← ih,add_zero]
  | cons s ss ih =>
    change s.1 i * ((f.prog g).weigh s.2).eval c x h d i + weighted c x h d i (f.terms g ss) = _
    rw [weigh_eval _ c _ (f.live g) _ _ _ _ hd hi,f.run g c ok _ _ _ _ hd hi,ih]
    rw [action,action,← sum_left,← sum_add]
    apply sum_congr
    intro j _
    simp only [atEdge,times,value,right_distrib,mul_assoc]

theorem charge (ss : List (Pairing K)) :
    expense (f.terms g ss) = ss.length * f.body.box.fee := by
  induction ss with
  | nil => rw [List.length_nil,Nat.zero_mul];rfl
  | cons s ss ih =>
    change ((f.prog g).weigh s.2).fee + expense (f.terms g ss) = _
    rw [weigh_fee,cost,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem compile (ss : List (Pairing K)) :
    (mix (f.terms g ss)).fee = ss.length*f.body.box.fee + m*(1+ss.length) := by
  rw [mix_fee _ f.pos,charge,terms,List.length_map]

#print axioms eval
#print axioms compile
end Port.Box.Fan

namespace Graph.Signed.Stationary.Slice
open Lean.Grind PaperCompact PaperCompact.Cross PaperCompact.LocalSum Route
variable {J K : Type} [CommRing K] (s : Slice J)
  (u : Homes (fun y => s.moving (rest 17 y)) K)
  {w g H d L : Nat} {t : Nat → Nat → Table K} {c : K}

theorem fastLink (mode : Mode) (legal : s.Legal w g t)
    {call : Rows.Child K} (ready : Rows.Ready g c call)
    (x : Nat → Index Data → K) (h : Nat) (hh : h < H) (z : Index Data)
    (hz : (s.raw w).ok (index z)) (ha : z.2.2.2 < 2^(2*g)) (hd : 2 ≤ d)
    (same : u.moving.tail [] d = s.keep) (fast : u.Fast (s.raw w) (2*g) c L)
    {bank : Port.Bank K} (r : Holds (s.raw w) (2*g) (u.zone [] d) bank x) :
    s.scatter w g (s.array w g H mode t call x) h z +
    (if s.keep (s.selector z) then
      fast.executeBank [] u.height d bank h z.2.2.2 (rank (s.raw w) (u.zone [] d) (index z))
     else 0) =
    (mask K s * ((Expr.program 16 mode t).value (Key.prep w c) + run (u.table [])) *
      mask K s).app (x h) z := by
  have sub : Includes s.keep (u.moving.tail [] d) := by rw [same];exact fun _ hf => hf
  have tr := s.joined u.moving mode legal ready x h hh z hz ha hd sub
  simp only [move,projected] at tr
  refine Eq.trans (congrArg (_ + ·) ?_) tr
  split
  · next keep =>
    have yes : u.zone [] d (index z) = true := by rw [Homes.zone,same];exact keep
    have cutInput : Holds (s.raw w) (2*g) (u.zone [] d) bank (fun h => (mask K s).app (x h)) := by
      intro i hi hf h v hv
      have k : s.keep (s.selector (bundle i v)) = true := by
        rw [Homes.zone,same] at hf;exact hf
      rw [r i hi hf h v hv];dsimp only;rw [projected,ite_eq_left k]
    exact fast.live [] d u.height (Nat.zero_add _) hd cutInput (index z) hz yes h _ ha
  · rfl
#print axioms fastLink
end Graph.Signed.Stationary.Slice

namespace Graph.Signed.Stationary
open Lean.Grind Lean.Grind.Semiring Port.Box Route
open OccupiedCube.Triangle
variable {K : Type} [CommRing K] {k m : Nat}


structure Packet (K : Type) (k m : Nat) where
  n : Nat
  fan : Fan K k m n
  chart : Frame k m
  coeff : List (Fan.Pairing K)
  line : Nat → Line K

namespace Packet
variable (p : Packet K k m) (a : Codec Control) (F : Route.Set)

def raw := (List.range p.n).map p.line
def ops := p.fan.terms p.chart p.coeff
def source (i j : Nat) := p.fan.fromRank p.chart i j
def mask (i j : Nat) := p.fan.shift p.chart i j
def weight (i j : Nat) := Fan.value i (p.source i j) p.coeff


def Match := ∀ y, a.ok y → F y = true → ∀ j, j < p.n →
    let i := rank a F y
    let l := p.line j
    p.weight i j = l.c y ∧ (l.c y ≠ 0 →
    a.ok (l.src y) ∧ F (l.src y) = true ∧
      p.source i j = rank a F (l.src y) ∧ p.mask i j = l.mask y)

variable (c : K)
theorem lineSum (f : Index Data → K) (z : Index Data) :
    (run p.raw).app f z = sum (fun j => (execute (p.line j)).app f z) p.n := by
  suffices ∀ n, (run ((List.range n).map p.line)).app f z =
      sum (fun j => (execute (p.line j)).app f z) n from this _
  intro n
  induction n with
  | zero => exact Op.zero_apply ..
  | succ n ih =>
    rw [List.range_succ,List.map_append,append,Op.add_apply,ih,sum]
    exact congrArg (_ + ·) (congrArg (fun v : A K Data => v.app f z) (pure_run _))

theorem one {p : Packet K k (size a F)} (ok : p.fan.Sound c) (matchAt : p.Match a F)
    {x : Port.Bank K} {f : Vec K} (r : Holds a k F x f)
    {y : Control} (hy : a.ok y) (hf : F y = true) (h d : Nat) (hd : d < 2^k) :
    weighted c x h d (rank a F y) p.ops = (run p.raw).app (f h) (bundle y d) := by
  have hi := below a hy hf
  rw [ops,p.fan.eval p.chart c ok _ _ _ _ _ hd hi,lineSum]
  apply sum_congr
  intro j hj
  have e := matchAt y hy hf j hj
  change p.weight _ j * x h (d ^^^ p.mask _ j) (p.source _ j) =
    (p.line j).c y * f h (bundle ((p.line j).src y) (d ^^^ (p.line j).mask y))
  rw [e.1]
  by_cases z : (p.line j).c y = 0
  · rw [z,zero_mul,zero_mul]
  obtain ⟨v,b,t,u⟩ := e.2 z
  have w := (p.fan.safe p.chart hi hj).2
  change p.mask _ j < _ at w
  rw [t,r _ v b _ _ (Nat.xor_lt_two_pow hd w),u]

#print axioms one
end Packet
end Graph.Signed.Stationary

namespace Port.Box
variable {K : Type} {k m : Nat}
theorem expense_append (xs ys : List (Term K k m)) :
    expense (xs++ys) = expense xs + expense ys := by
  induction xs with
  | nil => simp [expense]
  | cons t us ih => rw [List.cons_append,expense,expense,ih,Nat.add_assoc]

end Port.Box
namespace Graph.Signed.Stationary.Packet
open Lean.Grind Lean.Grind.Semiring Port.Box Route
variable {K : Type} [CommRing K] {k m : Nat} (a : Codec Control) (F : Route.Set)
  (ps : List (Packet K k m))

def emit := mix (ps.flatMap ops)
def charge (p : Packet K k m) := p.coeff.length * (p.fan.body.box.fee + m)

theorem fee (hm : 0 < m) :
    (emit ps).fee = (ps.map charge).sum + m := by
  rw [emit,mix_fee _ hm]
  induction ps with
  | nil => simp [expense]
  | cons p ps ih =>
    have r : p.ops.length = p.coeff.length := List.length_map _
    rw [List.flatMap_cons,expense_append,List.length_append,List.map_cons,List.sum_cons,r,
      ops,p.fan.charge,charge]
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_comm m p.coeff.length] at ih ⊢
    omega

theorem cap (D B : Nat) (hl : ps.length ≤ B) (hp : ∀ p ∈ ps,
    p.fan.body.box.fee ≤ D*m ∧ p.coeff.length ≤ 4) :
    (emit ps).fee ≤ (B*(4*(D+1))+1)*m := by
  by_cases hm : 0 < m
  · have e : (ps.map charge).sum ≤ ps.length * (4*((D+1)*m)) := by
      induction ps with
      | nil => simp
      | cons p ps ih =>
        obtain ⟨x,y⟩ := hp p (.head _)
        rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ (4*_)]
        refine Nat.add_le_add (Nat.mul_le_mul y ?_) (ih (by rw [List.length_cons] at hl;omega) (fun q h => hp q (.tail _ h)))
        rw [Nat.succ_mul]
        exact Nat.add_le_add_right x _
    rw [fee _ hm,Nat.succ_mul,Nat.mul_assoc B,Nat.mul_assoc 4]
    exact Nat.add_le_add_right (Nat.le_trans e (Nat.mul_le_mul_right _ hl)) _
  · have z : m=0 := by omega
    subst m
    exact Nat.zero_le _

theorem append_eval (xs ys : List (Term K k m)) (c : K) (x : Port.Bank K) (h d i : Nat) :
    weighted c x h d i (xs++ys) = weighted c x h d i xs + weighted c x h d i ys := by
  induction xs with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons q xs ih => rw [List.cons_append,weighted,weighted,ih,add_assoc]

variable (ps : List (Packet K k (size a F))) (c : K)
theorem reads (ok : ∀ p ∈ ps, p.fan.Sound c ∧ p.Match a F)
    {x : Port.Bank K} {f : Vec K} (r : Holds a k F x f) :
    Holds a k F ((emit ps).eval c x) (fun h => (run (ps.flatMap raw)).app (f h)) := by
  intro y hy hf h d hd
  rw [emit,mix_eval _ _ _ _ _ _ (below a hy hf)]
  induction ps with
  | nil => exact (Op.zero_apply ..).symm
  | cons p ps ih =>
    obtain ⟨u,v⟩ := ok p (.head _)
    rw [List.flatMap_cons,List.flatMap_cons,append_eval,append]
    dsimp only
    rw [Op.add_apply,
      one a F c u v r hy hf h d hd,ih (fun q t => ok q (.tail _ t))]

#print axioms reads
#print axioms cap
end Graph.Signed.Stationary.Packet

namespace Graph.Signed.Stationary
open Lean.Grind Lean.Grind.Semiring PaperCompact.Cross Route
variable {K J : Type} [CommRing K] {k m D B : Nat}
  {view : Control → J} {s : Homes view K} {a : Codec Control} {c : K}

theorem sameEdges {u v : Table K} (e : u.Perm v) : run u = run v := by
  induction e with
  | nil => rfl
  | cons _ _ ih => rw [cons,cons,ih]
  | swap => rw [cons,cons,cons _ (_::_),cons,← add_assoc,← add_assoc,add_comm (execute _) (execute _)]
  | trans _ _ a b => exact a.trans b




structure Supply (s : Homes view K) (a : Codec Control) (k : Nat) (c : K) (D B : Nat) where
  slots : ∀ (p : Path) (d : Nat) (b : Bool), List (Packet K k (size a (s.mark p d b)))
  bounded : ∀ p d b, p.length < s.height → (slots p d b).length ≤ B
  cover : ∀ p d b, p.length < s.height → 0 < size a (s.mark p d b) →
    ((slots p d b).flatMap Packet.raw).Perm (s.table (b::p))
  local_ok : ∀ p d b, p.length < s.height → ∀ v ∈ slots p d b,
    v.fan.Sound c ∧ v.Match a (s.mark p d b) ∧
    v.fan.body.box.fee ≤ D*size a (s.mark p d b) ∧ v.coeff.length ≤ 4

namespace Supply
variable (u : Supply s a k c D B)
def program : Homes.Fast s a k c (B*(4*(D+1))+1) where
  code p d b := (Packet.emit (u.slots p d b)).rows
  good p d b _ := (Packet.emit (u.slots p d b)).good
  square p d b _ := (Packet.emit (u.slots p d b)).square
  reads p d b hp _ _ t := by
    have e := Packet.reads a (s.mark p d b) (u.slots p d b) c (by
      intro v hv
      have z := u.local_ok p d b hp v hv
      exact ⟨z.1,z.2.1⟩) t
    intro y hy hf
    have live := Nat.lt_of_le_of_lt (Nat.zero_le _) (below a hy hf)
    rw [sameEdges (u.cover p d b hp live)] at e
    exact e y hy hf
  scans p d b hp := Packet.cap _ D B (u.bounded p d b hp)
    (fun v hv => (u.local_ok p d b hp v hv).2.2)

#print axioms program
end Supply
end Graph.Signed.Stationary

namespace OccupiedCube.Dense.Program
open Graph.Signed Parity Price Port.Box Lean.Grind
variable {K : Type} [CommRing K] {n k M D : Nat} {c : K} (p : Program n c k M D)
  (hm : (Codec.word n).size ∣ M)

def fan (hm : (Codec.word n).size ∣ M) : Fan K k M n where
  body := p.body
  step := target n
  inside := by
    intro i hi j _
    obtain ⟨t,ht⟩ := hm
    rw [ht,Nat.mul_comm] at hi ⊢
    exact Port.below ((Nat.div_lt_iff_lt_mul (Codec.word n).pos).mpr hi)
      ((Codec.word n).rank _).isLt

theorem checked : (p.fan hm).Sound c := by
  intro x h d i hd hi
  simp only [fan,p.body_eq]
  exact p.sound x h d i hd hi

theorem invoice {N : Nat} (h : n ≤ N) :
    (p.fan hm).body.box.fee ≤ (constant D * vol N)*M := by
  simp only [fan,p.body_eq]
  rw [Nat.mul_comm _ M]
  exact Nat.le_trans p.fee (Nat.mul_le_mul_left _
    (Nat.le_trans (bound D n) (Nat.mul_le_mul_left _ (vol_mono h))))

#print axioms checked
#print axioms invoice
end OccupiedCube.Dense.Program
end


section
namespace Graph.Signed.Stationary.Grid
open PaperCompact.Cross Route
variable {X Y Z : Type}

theorem weave (xs : List X) (f : X → Y) (g : X → List Y) :
    (xs.map f ++ xs.flatMap g).Perm (xs.flatMap (fun i => f i :: g i)) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,List.cons_append,List.cons_append]
    apply List.Perm.cons
    rw [← List.append_assoc]
    exact (List.perm_append_comm.append_right _).trans (by
      rw [List.append_assoc];exact ih.append_left _)

theorem exchange (xs : List X) (ys : List Y) (f : X → Y → Z) :
    (ys.flatMap (fun y => xs.map (fun x => f x y))).Perm
      (xs.flatMap (fun x => ys.map (f x))) := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    rw [List.flatMap_cons]
    exact (ih.append_left _).trans (weave xs (fun x => f x y) (fun x => ys.map (f x)))

def home (xs : List Path) (i : Nat) := if h : i<xs.length then xs[i] else []

theorem count (xs : List Path) : (List.range xs.length).map (home xs) = xs := by
  refine List.ext_getElem (by simp) ?_
  intro i hi hj
  rw [List.getElem_map,List.getElem_range,home,dite_eq_left hj]

variable {K J : Type} [Lean.Grind.CommRing K] {k m : Nat}
    {view : Control → J} {s : Homes view K} (xs : List Path) (ys : List Y)
    (f : Path → Y → Line K)

theorem covered (rect : ∀ x ∈ xs, s.edits x = ys.map (f x))
    (pack : Y → Packet K k m)
    (raw : ∀ y, (pack y).raw = (List.range xs.length).map (fun i => f (home xs i) y)) :
    ((ys.map pack).flatMap Packet.raw).Perm (xs.flatMap s.edits) := by
  have eq : xs.flatMap s.edits = xs.flatMap (fun x => ys.map (f x)) := by
    simp only [List.flatMap_def];exact congrArg List.flatten (List.map_congr_left rect)
  rw [List.flatMap_map,eq]
  have e : (fun y => (pack y).raw) = fun y => xs.map (fun x => f x y) := by
    funext y
    rw [raw]
    simpa only [List.map_map, Function.comp_def] using congrArg (List.map (fun x => f x y)) (count xs)
  rw [e]
  exact exchange xs ys f

#print axioms covered
end Graph.Signed.Stationary.Grid

namespace Graph.Signed.Stationary.Grid
open Port Chart
variable {X Y : Type} {a : Codec X} {b : Codec Y} {k : Nat}

structure Recode (a : Codec X) (b : Codec Y) where
  put : X → Y
  get : Y → X
  forward : ∀ x, a.ok x → b.ok (put x)
  backward : ∀ y, b.ok y → a.ok (get y)
  left : ∀ x, a.ok x → get (put x) = x
  right : ∀ y, b.ok y → put (get y) = y

namespace Recode
variable (t : Recode a b)
def dst (i : Nat) := (b.rank (t.put (a.read i))).val
def src (j : Nat) := (a.rank (t.get (b.read j))).val

theorem st (i : Nat) (hi : i<a.size) : t.src (t.dst i) = i := by
  rw [src,dst,b.read_rank _ (t.forward _ (a.valid _ hi)),t.left _ (a.valid _ hi),a.rank_read _ hi]

theorem ts (j : Nat) (hj : j<b.size) : t.dst (t.src j) = j := by
  rw [dst,src,a.read_rank _ (t.backward _ (b.valid _ hj)),t.right _ (b.valid _ hj),b.rank_read _ hj]

theorem pair (i j : Nat) (hi : i<a.size) (hj : j<b.size) : j=t.dst i ↔ i=t.src j :=
  ⟨by rintro rfl;exact (t.st i hi).symm,by rintro rfl;exact (t.ts j hj).symm⟩

include t in
theorem equal : a.size=b.size := by
  let f := fun i j => if j=t.dst i then 1 else 0
  calc
    a.size = total a.size (fun i => total b.size (f i)) := by
      refine (show a.size = total a.size (fun _ => 1) by rw [total_const,Nat.mul_one]).trans ?_
      apply total_congr
      intro i _
      simp only [f,delta,ite_eq_left (show t.dst i < b.size from (b.rank _).isLt)]
    _ = b.size := by
      rw [Port.Chart.swap]
      refine Eq.trans ?_ (show total b.size (fun _ => 1) = b.size by rw [total_const,Nat.mul_one])
      apply total_congr
      intro j hj
      rw [total_congr (g:=fun i => if i=t.src j then 1 else 0) (by
        intro i hi; simp only [f,t.pair i j hi hj]),delta,
        ite_eq_left (show t.src j < a.size from (a.rank _).isLt)]

#print axioms equal
end Recode
end Graph.Signed.Stationary.Grid

namespace Graph.Signed.Stationary.Grid.Recode
open Port Chart OccupiedCube OccupiedCube.Parity OccupiedCube.Dense
variable {X Y : Type} {a : Codec X} {b : Codec Y} {k n : Nat}
  (t : Recode a b) (f : Y → Nat)

def frame (hf : ∀ y, b.ok y → f y < 2^k) : Box.Frame k a.size where
  src := ⟨t.src,fun i => f (b.read i)⟩
  dst := ⟨t.dst,fun i => f (t.put (a.read i))⟩
  left _ hi := ⟨(a.rank _).isLt,hf _ (b.valid _ (t.equal ▸ hi))⟩
  right _ hi := ⟨Nat.lt_of_lt_of_eq (b.rank _).isLt t.equal.symm,hf _ (t.forward _ (a.valid _ hi))⟩
  perm := ⟨t.src,fun _ _ => Nat.lt_of_lt_of_eq (b.rank _).isLt t.equal.symm,
    fun _ _ => (a.rank _).isLt,fun i j hi hj => t.pair i j hi (t.equal ▸ hj)⟩

variable {u : Codec Y} (r : Recode a (flat u n))
def toggleAt (y : Y × Word) (j : Nat) := (y.1,toggle y.2 j)

theorem valid {x : X} (hx : a.ok x) {j : Nat} (hj : j<n) :
    (flat u n).ok (toggleAt (r.put x) j) :=
  ⟨(r.forward _ hx).1,Codec.flip_ok (r.forward _ hx).2 hj⟩

theorem chartStep {x : X} (hx : a.ok x) {j : Nat} (hj : j<n) :
    (flat u n).read (target n (r.dst (a.rank x).val) j) = toggleAt (r.put x) j := by
  have ht : r.dst (a.rank x).val < (flat u n).size := ((flat u n).rank _).isLt
  rw [← canonical _ _ _ _ ht,reread _ _ _ _ ht hj,dst,a.read_rank _ hx,
    (flat u n).read_rank _ (r.forward _ hx)]
  rfl

include r in
theorem cardinal : (Codec.word n).size ∣ a.size := by
  rw [r.equal]
  exact Nat.dvd_mul_left _ _

#print axioms frame
#print axioms chartStep
end Graph.Signed.Stationary.Grid.Recode

namespace Graph.Signed.Stationary.Grid
open Lean.Grind Port OccupiedCube OccupiedCube.Dense OccupiedCube.Parity Route
variable {K X : Type} [CommRing K] {a : Codec Control} {F : Route.Set} {n k : Nat}
  {v : Codec X} {pos : 0 < size a F} {t : Nat → Line K}

structure Layout (a : Codec Control) (F : Route.Set) (pos : 0 < size a F)
    (v : Codec X) (n k : Nat) where
  iso : Recode (retain a F pos) (flat v n)
  shift : X × Word → Nat
  safe : ∀ y, (flat v n).ok y → shift y < 2^k

namespace Layout
variable (l : Layout a F pos v n k)
def source (y : Control) (i : Nat) := l.iso.get (Recode.toggleAt (l.iso.put y) i)

def mask (y : Control) (i : Nat) :=
  l.shift (l.iso.put y) ^^^ l.shift (Recode.toggleAt (l.iso.put y) i)

def loc (j : Nat) := (retain a F pos).read j

theorem canonicalRank (y : Control) (hy : a.ok y) (hf : F y) :
    ((retain a F pos).rank y).val = rank a F y := Nat.mod_eq_of_lt (below a hy hf)

theorem physical (y : Control) (hy : a.ok y) (hf : F y) (i : Nat) (hi : i<n) :
    let j := rank a F y
    let g := l.iso.frame l.shift l.safe
    let r := target n (g.dst.rank j) i
    a.ok (l.source y i) ∧ F (l.source y i) ∧
    g.src.rank r = rank a F (l.source y i) ∧ g.dst.mask j ^^^ g.src.mask r = l.mask y i := by
  have h : (retain a F pos).ok y := ⟨hy,hf⟩
  have e : (retain a F pos).ok (l.source y i) := l.iso.backward _ (l.iso.valid h hi)
  refine ⟨e.1,e.2,?_⟩
  simp only [Recode.frame,Recode.src,← canonicalRank (pos:=pos) _ hy hf,
    l.iso.chartStep h hi,(retain a F pos).read_rank _ h]
  exact ⟨canonicalRank _ e.1 e.2,rfl⟩

#print axioms physical
end Layout
end Graph.Signed.Stationary.Grid

namespace Graph.Signed.Stationary.Grid
open OccupiedCube OccupiedCube.Parity
variable {X : Type} {a : Codec X} {n : Nat}

structure Pivot (a : Codec X) (n : Nat) where
  move : Nat → X → X
  read : X → Word
  keep : ∀ j, j<n → ∀ x, a.ok x → a.ok (move j x)
  bit : ∀ j, j<n → ∀ x, a.ok x → read (move j x) = toggle (read x) j
  bounded : ∀ x, a.ok x → (Codec.word n).ok (read x)
  twice : ∀ j, j<n → ∀ x, a.ok x → move j (move j x) = x
  comm : ∀ i, i<n → ∀ j, j<n → ∀ x, a.ok x → move i (move j x) = move j (move i x)

namespace Pivot
variable (p : Pivot a n)

def act (w : Word) (x : X) : Nat → X
  | 0 => x
  | j+1 => let r := act w x j; if w j then p.move j r else r

theorem valid (w : Word) {x : X} (hx : a.ok x) (m : Nat) (hm : m ≤ n) :
    a.ok (p.act w x m) := by
  induction m with
  | zero => exact hx
  | succ j ih =>
    rw [act]
    split
    · exact p.keep j hm _ (ih (by omega))
    · exact ih (by omega)


theorem through (w : Word) {x : X} (hx : a.ok x) {j : Nat} (hj : j<n)
    (m : Nat) (hm : m≤n) :
    p.act w (p.move j x) m = p.move j (p.act w x m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [act,act,ih (by omega)]
    split
    · exact p.comm m hm j hj _ (p.valid w hx m (by omega))
    · rfl

theorem undo (w : Word) {x : X} (hx : a.ok x) (m : Nat) (hm : m≤n) :
    p.act w (p.act w x m) m=x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [act,act]
    split
    · rw [through _ _ (p.valid w hx m (by omega)) hm _ (by omega),ih (by omega),
        p.twice _ hm _ hx]
    · exact ih (by omega)

theorem before (w : Word) (x : X) {i m : Nat} (h : m≤i) :
    p.act (toggle w i) x m=p.act w x m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [act,act,ih (by omega),show toggle w i m=w m by simp [toggle,show m≠i by omega]]

theorem atBit (w : Word) {x : X} (hx : a.ok x) {i m : Nat} (h : i<m) (hm : m≤n) :
    p.act (toggle w i) x m = p.move i (p.act w x m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [act,act]
    by_cases z : m=i
    · subst m
      rw [before _ _ _ (Nat.le_refl _),show toggle w i i = !(w i) by simp [toggle]]
      cases w i <;> simp [p.twice _ hm _ (p.valid w hx i (by omega))]
    · rw [ih (by omega) (by omega),show toggle w i m=w m by simp [toggle,z]]
      split
      · exact p.comm m hm i (by omega) _ (p.valid w hx m (by omega))
      · rfl

#print axioms atBit
#print axioms undo
end Pivot
end Graph.Signed.Stationary.Grid

namespace Graph.Signed.Stationary.Grid.Pivot
open OccupiedCube OccupiedCube.Parity OccupiedCube.Dense
variable {X : Type} {a : Codec X} {n : Nat} (p : Pivot a n)

theorem readAct {x : X} (hx : a.ok x) (w : Word) (i m : Nat) (hm : m≤n) :
    p.read (p.act w x m) i = if i<m then xor (p.read x i) (w i) else p.read x i := by
  induction m with
  | zero => simp [act]
  | succ m ih =>
    rw [act]
    by_cases h : i=m
    · subst i
      cases e : w m
      · simp [ih (by omega)]
      · simp [p.bit m hm _ (p.valid w hx m (by omega)),toggle,ih (by omega)]
    · have e : i<m+1 ↔ i<m := by omega
      split
      · rw [p.bit m hm _ (p.valid w hx m (by omega))]
        simp [toggle,h,e,ih (by omega)]
      · simp only [ih (by omega),e]

def clear (x : X) := p.act (p.read x) x n
def quiet (x : X) := (List.range n).all (fun j => !p.read x j)

theorem quiet_iff {x : X} (hx : a.ok x) : p.quiet x ↔ p.read x = blank := by
  rw [quiet,List.all_eq_true]
  constructor
  · intro h
    funext j
    by_cases k : j<n
    · simpa [blank] using h j (List.mem_range.mpr k)
    · exact (Codec.word_ok _ _).mp (p.bounded _ hx) j (by omega)
  · intro h j _
    rw [h];rfl

theorem cleared {x : X} (hx : a.ok x) : p.quiet (p.clear x) := by
  apply (p.quiet_iff (x:=p.clear x) (p.valid _ hx _ (Nat.le_refl _))).mpr
  funext i
  rw [clear,p.readAct hx _ _ _ (Nat.le_refl _)]
  split
  · simp [blank]
  · exact (Codec.word_ok _ _).mp (p.bounded _ hx) i (by omega)

theorem restore {x : X} (hx : a.ok x) (hq : p.quiet x) {w : Word} (hw : (Codec.word n).ok w) :
    p.read (p.act w x n) = w := by
  funext i
  rw [p.readAct hx _ _ _ (Nat.le_refl _),(p.quiet_iff hx).mp hq]
  split
  · simp [blank]
  · exact ((Codec.word_ok _ _).mp hw i (by omega)).symm

#print axioms cleared
#print axioms restore
end Graph.Signed.Stationary.Grid.Pivot

namespace Graph.Signed.Stationary.Grid.Pivot
open OccupiedCube OccupiedCube.Parity OccupiedCube.Dense
variable {X : Type} {a : Codec X} {n : Nat} (p : Pivot a n)

theorem nonempty : 0 < (indices a p.quiet).length := by
  let x := a.read 0
  have h : a.ok x := a.valid _ a.pos
  have e : a.rank (p.clear x) ∈ indices a p.quiet := List.mem_filter.mpr
    ⟨List.mem_finRange _,by
      rw [a.read_rank _ (show a.ok (p.clear x) from p.valid _ h _ (Nat.le_refl _))]
      exact p.cleared h⟩
  exact List.length_pos_of_mem e

def rest := retain a p.quiet p.nonempty

def split : Recode a (flat p.rest n) where
  put x := (p.clear x,p.read x)
  get y := p.act y.2 y.1 n
  forward x h := ⟨⟨p.valid _ h _ (Nat.le_refl _),p.cleared h⟩,p.bounded _ h⟩
  backward _ h := p.valid _ h.1.1 _ (Nat.le_refl _)
  left _ h := p.undo _ h _ (Nat.le_refl _)
  right y h := by
    have e := p.restore h.1.1 h.1.2 h.2
    exact Prod.ext (by change p.clear _ = y.1;rw [clear,e,p.undo _ h.1.1 _ (Nat.le_refl _)]) e

variable (q : Pivot p.rest n)

def both : Recode a (flat (flat q.rest n) n) where
  put x := (q.split.put (p.clear x),p.read x)
  get y := p.act y.2 (q.split.get y.1) n
  forward _ h := ⟨q.split.forward _ (p.split.forward _ h).1,p.bounded _ h⟩
  backward _ h := p.valid _ (q.split.backward _ h.1).1 _ (Nat.le_refl _)
  left x h := by
    rw [q.split.left _ (show p.rest.ok (p.clear x) from (p.split.forward _ h).1)]
    exact p.undo _ h _ (Nat.le_refl _)
  right y h := by
    have a := q.split.backward _ h.1
    have e := p.restore a.1 a.2 h.2
    refine Prod.ext ?_ e
    rw [clear,e,p.undo _ a.1 _ (Nat.le_refl _),q.split.right _ h.1]

theorem edge {x : X} (hx : a.ok x) {i : Nat} (hi : i<n) :
    (p.both q).get (Recode.toggleAt ((p.both q).put x) i) = p.move i x := by
  simp only [both,Recode.toggleAt]
  rw [q.split.left _ (show p.rest.ok (p.clear x) from (p.split.forward _ hx).1),
    clear,p.atBit _ (p.valid _ hx _ (Nat.le_refl _)) hi (Nat.le_refl _)]
  rw [p.undo _ hx _ (Nat.le_refl _)]

#print axioms both
#print axioms edge
end Graph.Signed.Stationary.Grid.Pivot

namespace Graph.Signed.Stationary.Grid.Pivot
open OccupiedCube OccupiedCube.Parity OccupiedCube.Dense
variable {X : Type} {a : Codec X} {n k : Nat} (p : Pivot a n) (δ : Nat → X → Nat)

def disp (y : X) : Nat → Nat
  | 0 => 0
  | j+1 => disp y j ^^^ (if p.read y j then δ j y else 0)

theorem safe (hδ : ∀ j, j<n → ∀ y, a.ok y → δ j y < 2^k) {y : X} (hy : a.ok y)
    (m : Nat) (hm : m≤n) : p.disp δ y m < 2^k := by
  induction m with
  | zero => exact Nat.pow_pos (by decide)
  | succ j ih =>
    rw [disp]
    apply Nat.xor_lt_two_pow (ih (by omega))
    split
    · exact hδ _ hm _ hy
    · exact Nat.pow_pos (by decide)

theorem diff {y : X} (hy : a.ok y) {i : Nat} (hi : i<n)
    (same : ∀ j, j<n → δ j (p.move i y) = δ j y) :
    p.disp δ y n ^^^ p.disp δ (p.move i y) n = δ i y := by
  suffices ∀ m, m≤n → p.disp δ y m ^^^ p.disp δ (p.move i y) m =
      if i<m then δ i y else 0 by simpa [hi] using this n (Nat.le_refl _)
  intro m hm
  induction m with
  | zero => simp [disp]
  | succ m ih =>
    have shuffle (x u b c : Nat) : x ^^^ b ^^^ (u ^^^ c) = x ^^^ u ^^^ (b ^^^ c) := by
      rw [Nat.xor_assoc,← Nat.xor_assoc b,Nat.xor_comm b u,Nat.xor_assoc,Nat.xor_assoc]
    rw [disp,disp,shuffle,ih (by omega),p.bit _ hi _ hy,same m hm]
    by_cases z : m=i
    · subst m;cases e : p.read y i <;> simp [toggle,e]
    · simp [toggle,z,show i<m+1 ↔ i<m by omega]

#print axioms diff
end Graph.Signed.Stationary.Grid.Pivot

namespace Graph.Signed.Stationary.Grid
open Lean.Grind Lean.Grind.Semiring Port.Box.Fan OccupiedCube.Triangle OccupiedCube.Parity
variable {X K : Type} [CommRing K] (n : Nat) (x : X → Word) (w : Nat → X → K)

theorem difference (f g : Nat → K) {i : Nat} (hi : i<n)
    (h : ∀ j, j<n → j≠i → f j=g j) : sum f n - sum g n = f i - g i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum,sum]
    by_cases z : n=i
    · subst n
      rw [sum_congr _ (fun j hj => h j (by omega) (by omega))]
      grind
    · rw [h _ (by omega) z]
      have := ih (by omega) (fun j hj => h j (by omega))
      grind

def totalAt (y : X) := sum (fun j => w j y) n
def signedAt (y : X) := sum (fun j => if x y j then w j y else -w j y) n
def onesAt (K : Type) [CommRing K] (y : X) := sum (fun j => if x y j then (1:K) else 0) n

theorem recover {i : Nat} (hi : i<n) (y z : X) (bits : x z=toggle (x y) i)
    (same : ∀ j, j<n → j≠i → w j y = w j z) (c : K) (hc : c+c=1) :
    c*((totalAt n w y-totalAt n w z) + (onesAt n x K y-onesAt n x K z)*
      (signedAt n x w y-signedAt n x w z)) = w i y := by
  have eq (j : Nat) (hj : j≠i) : x y j=x z j := by rw [bits];simp [toggle,hj]
  unfold totalAt signedAt onesAt
  rw [difference _ _ _ hi same,difference _ _ _ hi (by
    intro j _ hj;rw [eq j hj]),difference _ _ _ hi (by
    intro j hj h;rw [eq j h,same j hj h])]
  rw [bits]
  cases e : x y i <;> simp [toggle,e] <;> grind

variable (read : Nat → X) (c : K)
def coeffs : List (Pairing K) :=
  let d := totalAt n w ∘ read
  let e := signedAt n x w ∘ read
  let a := onesAt n x K ∘ read
  [(fun i => d i+a i*e i,fun _ => c),(fun _ => -c,fun j => d j-a j*e j),
   (fun i => -c*a i,e),(fun i => -c*e i,a)]

theorem localWeight (hc : c+c=1) (b i j : Nat) (hb : b<n)
    (h : x (read j) = toggle (x (read i)) b)
    (same : ∀ r, r<n → r≠b → w r (read i) = w r (read j)) :
    value i j (coeffs n x w read c) = w b (read i) := by
  have eq := recover n x w hb _ _ h same c hc
  simp only [value,coeffs,Function.comp_apply]
  grind

#print axioms localWeight
end Graph.Signed.Stationary.Grid

namespace Graph.Signed.Stationary.Grid
open Lean.Grind Route Port.Box OccupiedCube OccupiedCube.Dense OccupiedCube.Price OccupiedCube.Parity
variable {K : Type} [CommRing K] {a : Codec Control} {F : Route.Set} {n k D : Nat}
    {pos : 0 < size a F} {t : Nat → Line K} {c : K}


structure Column (a : Codec Control) (F : Route.Set) (pos : 0 < size a F)
    (k n : Nat) (t : Nat → Line K) where
  outer : Codec Control
  space : Layout a F pos (flat outer n) n k
  localAt : ∀ y, a.ok y → F y → ∀ i, i<n →
    let z := space.source y i
    (∀ j, j<n → j≠i → (t j).c y=(t j).c z) ∧
    ((t i).c y ≠ 0 → z = (t i).src y ∧ space.mask y i = (t i).mask y)

namespace Column
variable (u : Column a F pos k n t) (p : Program n c k (size a F) D)
def pairs (c : K) := coeffs n (fun y => (u.space.iso.put y).2) (fun i => (t i).c) (retain a F pos).read c

def packet : Packet K k (size a F) :=
  ⟨n,p.fan u.space.iso.cardinal,u.space.iso.frame u.space.shift u.space.safe,u.pairs c,t⟩

theorem checked (hc : c+c=1) : (u.packet p).Match a F := by
  intro y hy hf i hi
  obtain ⟨sa,sf,eq,dis⟩ := u.space.physical y hy hf i hi
  obtain ⟨other,r⟩ := u.localAt y hy hf i hi
  simp only [Packet.weight,Packet.source,Packet.mask,packet,Fan.fromRank,Fan.shift,Program.fan]
  constructor
  · rw [eq]
    have b := u.space.iso.right _ (u.space.iso.valid (x:=y) ⟨hy,hf⟩ hi)
    refine (localWeight n (fun y => (u.space.iso.put y).2) (fun i => (t i).c) (retain a F pos).read c hc i _ _ hi ?_ ?_).trans ?_
    · rw [back a hy hf pos,back a sa sf pos,Layout.source,b];rfl
    · rw [back a hy hf pos,back a sa sf pos];exact other
    · rw [back a hy hf pos]
  · intro w
    obtain ⟨z,m⟩ := r w
    rw [eq,dis,← z,← m]
    exact ⟨sa,sf,rfl,rfl⟩

#print axioms checked
end Column
end Graph.Signed.Stationary.Grid

namespace Graph.Signed.Stationary.Grid
open Lean.Grind PaperCompact.Cross Route OccupiedCube OccupiedCube.Dense
open OccupiedCube.Substitute OccupiedCube.Price
variable {K J Y : Type} [CommRing K] {k D N : Nat}
  {a : Codec Control} {view : Control → J} {s : Homes view K}

structure Single (s : Homes view K) (a : Codec Control) (k N : Nat) (ys : List Y) where
  entry : Path → Y → Line K
  rows : ∀ x : Path, x.length = s.height → s.edits x = ys.map (entry x)
  total : 2^s.height ≤ N
  col : ∀ p d b, p.length < s.height → ∀ pos : 0 < size a (s.mark p d b), ∀ y,
    let xs := leaves (b::p) (s.depth (b::p))
    Column a (s.mark p d b) pos k xs.length (fun i => entry (home xs i) y)
namespace Single
variable {ys : List Y} (u : Single s a k N ys) (w : Scalars K)

def make (sel : Selector w k D) (hd : 22875 ≤ D) {n : Nat} {F : Route.Set} {t : Nat → Line K}
    {pos : 0 < size a F} (v : Column a F pos k n t) :=
  have r : 2^(2*n) ∣ size a F := by
    change _ ∣ (retain a F pos).size
    rw [v.space.iso.equal]
    change _ ∣ v.outer.size * (Codec.word n).size * (Codec.word n).size
    rw [word_size,Nat.mul_assoc,← Nat.pow_add,Nat.two_mul]
    exact Nat.dvd_mul_left _ _
  v.packet (sibling w sel hd n _ pos r)

theorem depth (p : Path) (h : Nat) : (leaves p h).length = 2^h ∧
    ∀ x ∈ leaves p h, x.length = p.length+h := by
  induction h generalizing p with
  | zero => simp [leaves]
  | succ h ih =>
    rw [leaves,List.length_append,(ih _).1,(ih _).1,Nat.pow_succ,Nat.mul_two]
    refine ⟨rfl,?_⟩
    intro x hx
    rcases List.mem_append.mp hx with l|r
    · have := (ih _).2 _ l;rw [List.length_cons] at this;omega
    · have := (ih _).2 _ r;rw [List.length_cons] at this;omega

def supply (sel : Selector w k D) (hd : 22875 ≤ D) :
    Stationary.Supply s a k w.c (constant D * vol N) ys.length where
  slots p d b := if e : p.length < s.height ∧ 0 < size a (s.mark p d b)
    then ys.map (fun y => make w sel hd (u.col p d b e.1 e.2 y)) else []
  bounded p d b _ := by split <;> simp
  cover p d b hp pos := by
    rw [dite_eq_left (And.intro hp pos)]
    apply covered _ ys u.entry _ _ (fun _ => rfl)
    intro x hx
    exact u.rows x (by rw [(depth _ _).2 _ hx,Homes.depth,List.length_cons];omega)
  local_ok p d b hp := by
    split
    next e =>
      intro q hq
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hq
      have le : (leaves (b::p) (s.depth (b::p))).length ≤ N := by
        rw [(depth _ _).1]
        exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)) u.total
      have hm := (u.col p d b hp e.2 y).space.iso.cardinal
      unfold make
      exact ⟨Program.checked _ hm,Column.checked _ _ w.hc,Program.invoice _ hm le,Nat.le_refl _⟩
    next => simp

def compile (sel : Selector w k D) (hd : 22875 ≤ D) :
    Homes.Fast s a k w.c (ys.length*(4*(constant D*vol N+1))+1) :=
  (u.supply w sel hd).program

#print axioms compile
end Single
end Graph.Signed.Stationary.Grid
end


section
namespace Graph.Signed.Stationary.Grid.Pivot
open Lean.Grind Route OccupiedCube.Dense
variable {K : Type} [CommRing K] {a : Codec Control} {F : Route.Set}
  {pos : 0<size a F} {n k : Nat} {t : Nat → Line K}
  (p : Pivot (retain a F pos) n) (q : Pivot p.rest n) (δ : Nat → Control → Nat)

def build (safe : ∀ j, j<n → ∀ y, (retain a F pos).ok y → δ j y < 2^k)
    (same : ∀ i, i<n → ∀ y, (retain a F pos).ok y → ∀ j, j<n → δ j (p.move i y)=δ j y)
    (localAt : ∀ i, i<n → ∀ y, (retain a F pos).ok y →
      (∀ j, j<n → j≠i → (t j).c y=(t j).c (p.move i y)) ∧
      ((t i).c y ≠ 0 → p.move i y = (t i).src y ∧ δ i y = (t i).mask y)) :
    Column a F pos k n t where
  outer := q.rest
  space := ⟨p.both q,fun r => p.disp δ ((p.both q).get r) n,
    fun _ hr => p.safe δ safe ((p.both q).backward _ hr) _ (Nat.le_refl _)⟩
  localAt y hy hf i hi := by
    have h : (retain a F pos).ok y := ⟨hy,hf⟩
    simp only [Layout.source,Layout.mask,p.edge q h hi,(p.both q).left _ h,
      p.diff δ h hi (same i hi y h)]
    exact localAt i hi y h

#print axioms build
end Graph.Signed.Stationary.Grid.Pivot

namespace Graph.Signed.Stationary.Grid.Single
open Lean.Grind PaperCompact.Cross Route OccupiedCube OccupiedCube.Dense
open OccupiedCube.Substitute OccupiedCube.Price
variable {K J Y : Type} [CommRing K] {k N : Nat} {a : Codec Control}
    {view : Control → J} {s : Homes view K} {ys : List Y} (w : Scalars K)

def runCost (N b : Nat) := b*(4*(constant 22875*vol N+1))+1

def marked (u : Single s a k N ys) : Homes.Fast s a k w.c (runCost N ys.length) :=
  u.compile w (Shell.selector w k 22875) (Nat.le_refl _)

theorem bare (n k : Nat) (x : Port.Bank K) (p d i : Nat) (hd : d<2^k)
    (hi : i<(chart n).size) (J : Nat) (rate : Nat → Nat) :
    let b := (Dense.build w (Shell.selector w k 22875) (Nat.le_refl _) n).box
    b.eval w.c x p d i = Triangle.sum (fun j => x p d (Dense.target n i j)) n ∧
    Port.bill (Port.scans J) b.rows ≤ J*((chart n).size * (constant 22875 * F n^42)) ∧
    Port.bill (Port.price J rate) b.rows = 0 :=
  Dense.finished w _ (Nat.le_refl _) _ x p d i hd hi J rate

#print axioms marked
#print axioms bare
end Graph.Signed.Stationary.Grid.Single

namespace Graph.Signed.Stationary.Grid
open Lean.Grind Route OccupiedCube.Parity
variable {K : Type} [CommRing K] {m n H R w k : Nat}

inductive Side (m : Nat) where
  | start : Mode → Side m
  | step : Fin m → Side m
  | finish : Mode → Side m

structure Wire (m : Nat) where
  atHome : V m
  side : Side m
  distinct : ∀ b, side = .step b → b ≠ atHome.2
  chip : Reg

namespace Wire
variable (a b : Wire m)

def head : Line K := match a.side with
  | .start s => after (G a.atHome) (S s a.atHome)
  | .step j => after (G a.atHome) (G (a.atHome.1,j))
  | .finish s => after (B s a.atHome) (G a.atHome)

def line (u : Atom K) := after a.head (Signed.lift u)

def localMark (x : Bits.Word) : Bits.Word :=
  let y := Bits.flip x a.atHome.2.val
  match a.side with
  | .step j => Bits.flip y j.val
  | _ => y

def localPage (x : Bool) : Bool := match a.side with
  | .finish .forward => !x
  | _ => x

def ink (x : Nat → Bits.Word) := fun i =>
  if i=a.atHome.1 then a.localMark (x i) else x i
def page (x : Bits.Word) := fun i =>
  if i=a.atHome.1 then a.localPage (x i) else x i
def shift (x : Reg) : Reg := fun i => x i ^^^ a.chip i
def move (x : Control) : Control := (a.ink x.1,a.page x.2.1,a.shift x.2.2)
def digit (x : Control) := x.1 a.atHome.1 a.atHome.2.val

theorem twice (x : Control) : a.move (a.move x) = x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    simp only [move,ink]
    split
    · unfold localMark;cases a.side <;> simp [Bits.twice]
      rw [Bits.swap (Bits.flip _ _),Bits.twice,Bits.twice]
    · rfl
  · funext i
    simp only [move,page]
    split
    · unfold localPage;cases a.side <;> try rfl
      next s => cases s <;> simp
    · rfl
  · funext i;simp [move,shift,Nat.xor_assoc]

theorem comm (x : Control) (h : a.atHome.1≠b.atHome.1) :
    a.move (b.move x) = b.move (a.move x) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i;simp only [move,ink];split <;> split <;> grind
  · funext i;simp only [move,page];split <;> split <;> grind
  · funext i;simp only [move,shift,Nat.xor_assoc];rw [Nat.xor_comm (b.chip i)]

theorem change (x : Control) : a.digit (a.move x) = !a.digit x := by
  simp only [move,digit,ink,ite_true,localMark]
  cases e : a.side <;> try simp [Bits.flip]
  next j =>
    have ne : a.atHome.2.val ≠ j.val := fun he => a.distinct j e (Fin.ext he.symm)
    simp [ne]

theorem away (x : Control) (h : a.atHome.1≠b.atHome.1) :
    b.digit (a.move x) = b.digit x := by simp [digit,move,ink,Ne.symm h]

def partner (hm : 2≤m) : V m :=
  (a.atHome.1,if a.atHome.2.val=0 then ⟨1,hm⟩ else ⟨0,by omega⟩)

def swap (hm : 2≤m) (x : Control) : Control := (mark (a.partner hm) x.1,x.2)
def bit (hm : 2≤m) (x : Control) := x.1 a.atHome.1 (a.partner hm).2.val

theorem spared (hm : 2≤m) (x : Control) (h : a=b ∨ a.atHome.1≠b.atHome.1) :
    b.digit (a.swap hm x) = b.digit x := by
  rcases h with rfl|h
  · simp only [swap,digit,mark,partner,ite_true,Bits.flip]
    split <;> simp_all
  · simp [swap,digit,mark,partner,Ne.symm h]

theorem head_src (x : Control) :
    (a.head : Line K).src x = (a.ink x.1,a.page x.2.1,x.2.2) := by
  unfold head ink page localMark localPage
  cases a.side with
  | start s =>
    simp [after,G,S];rfl
  | step j =>
    simp [after,G];funext i;simp only [mark];split <;> rfl
  | finish s =>
    cases s <;> simp [after,B,G] <;> first | rfl | exact ⟨rfl,rfl⟩

theorem head_weight (x y : Control)
    (e : x.1 a.atHome.1 = y.1 a.atHome.1) (f : x.2.1 a.atHome.1 = y.2.1 a.atHome.1) :
    (a.head : Line K).c x = (a.head : Line K).c y := by
  unfold head
  cases a.side with
  | start s => cases s <;> simp [after,G,S,e,f]
  | step j => simp [after,G,mark,e]
  | finish s => cases s <;> simp [after,B,G,e,f]

theorem line_src (u : Atom K) (x : Control) :
    (a.line u).src x = (a.ink x.1,a.page x.2.1,u.src x.2.2) ∧
    (a.line u).c x = (a.head : Line K).c x * u.c x.2.2 ∧
    (a.line u).mask x = u.mask x.2.2 := by
  have z : (a.head : Line K).mask x = 0 := by
    unfold head;cases a.side with
    | start s => simp [after,G,S]
    | step j => simp [after,G]
    | finish s => cases s <;> simp [after,B,G]
  simp only [line,after,Signed.lift,head_src,z,Nat.zero_xor,and_self]
#print axioms line_src
end Wire
end Graph.Signed.Stationary.Grid

namespace Graph.Signed.Stationary.Grid
open Lean.Grind Route OccupiedCube.Parity
variable {K : Type} [CommRing K] {m n H R w k : Nat}

namespace Wire
variable {a : Codec Control} (l : Nat → Wire m)
structure Room (a : Codec Control) (n : Nat) (l : Nat → Wire m) : Prop where
  two : 2 ≤ m
  separate : ∀ i, i<n → ∀ j, j<n → i≠j → (l i).atHome.1 ≠ (l j).atHome.1
  keep : ∀ i, i<n → ∀ x, a.ok x → a.ok ((l i).move x)
  free : ∀ i, i<n → ∀ x, a.ok x → a.ok ((l i).swap two x)

namespace Room
variable {l} (r : Room a n l)
def main : Pivot a n where
  move i := (l i).move
  read x j := if j<n then (l j).digit x else false
  keep := r.keep
  bounded x _ := (Codec.word_ok _ _).mpr fun j h => ite_eq_right (Nat.not_lt.mpr h)
  bit i hi x _ := by
    funext j
    by_cases e : j=i
    · subst j;simp [hi,toggle,Wire.change]
    · by_cases hj : j<n
      · simp [hj,e,toggle,away _ _ _ (r.separate i hi j hj (Ne.symm e))]
      · simp [hj,e,toggle]
  twice i _ x _ := Wire.twice _ _
  comm i hi j hj x _ := by
    by_cases e : i=j
    · subst j;rfl
    · exact Wire.comm _ _ _ (r.separate i hi j hj e)

theorem same_read (i : Nat) (hi : i<n) (x : Control) :
    r.main.read ((l i).swap r.two x) = r.main.read x := by
  funext j
  simp only [main]
  split
  · next hj =>
    apply spared
    by_cases e : i=j
    · subst j;exact .inl rfl
    · exact .inr (r.separate i hi j hj e)
  · rfl

def spare : Pivot r.main.rest n where
  move i := (l i).swap r.two
  read x j := if j<n then (l j).bit r.two x else false
  keep i hi x hx := by
    have e := r.free _ hi _ hx.1
    refine ⟨e,(r.main.quiet_iff e).mpr ?_⟩
    rw [r.same_read i hi]
    exact (r.main.quiet_iff hx.1).mp hx.2
  bounded x _ := (Codec.word_ok _ _).mpr fun j h => ite_eq_right (Nat.not_lt.mpr h)
  bit i hi x _ := by
    funext j
    by_cases e : j=i
    · subst j;simp [hi,toggle,Wire.bit,swap,mark,partner,Bits.flip]
    · by_cases hj : j<n
      · simp [hj,e,toggle,Wire.bit,swap,mark,partner,r.separate j hj i hi e]
      · simp [hj,e,toggle]
  twice i _ x _ := Prod.ext (Signed.same _ _) rfl
  comm i _ j _ x _ := Prod.ext (Signed.order _ _ _) rfl
#print axioms spare
end Room
end Wire
end Graph.Signed.Stationary.Grid

namespace Graph.Signed.Stationary.Grid
open Lean.Grind Route OccupiedCube.Parity
variable {K : Type} [CommRing K] {m n H R w k : Nat}

namespace Wire
variable {l : Nat → Wire m} {a : Codec Control} {F : Route.Set}
  {pos : 0 < size a F}

structure Ink (l : Nat → Wire m) (n k : Nat) (u : Nat → Atom K) where
  site : Nat → Nat → Prop
  keys : Nat → Prop
  uses : ∀ i, i<n → Uses (u i) (site i)
  apart : ∀ i, i<n → ∀ j, j<n → i≠j → ∀ b, site j b → (l i).chip b = 0
  fixed : ∀ i, i<n → ∀ b, keys b → (l i).chip b = 0
  data : Nat → Reg → Nat
  safe : ∀ i, i<n → ∀ x, data i x < 2^k
  fromKey : ∀ i, i<n → ∀ x y, (∀ b, keys b → x b=y b) → data i x = data i y
  source : ∀ i, i<n → ∀ x, (u i).c x ≠ 0 →
    (l i).shift x = (u i).src x ∧ data i x = (u i).mask x

namespace Ink
variable {u : Nat → Atom K} (e : Ink l n k u)
  (r : Room (retain a F pos) n l)

include e r in
theorem other (i : Nat) (hi : i<n) (j : Nat) (hj : j<n) (h : j≠i) (x : Control) :
    ((l j).line (u j)).c x = ((l j).line (u j)).c ((l i).move x) := by
  have ne := r.separate j hj i hi h
  have z := (e.uses j hj).2 x.2.2 ((l i).shift x.2.2) (fun b hb => by
    rw [shift,e.apart i hi j hj (Ne.symm h) b hb,Nat.xor_zero])
  rw [(line_src ..).2.1,(line_src ..).2.1]
  rw [head_weight (l j) x ((l i).move x) (by simp [move,ink,ne]) (by simp [move,page,ne]),z.1];rfl

def column : Column a F pos k n (fun i => (l i).line (u i)) :=
  Pivot.build r.main r.spare (fun i x => e.data i x.2.2)
    (fun i hi x _ => e.safe i hi x.2.2)
    (fun i hi x _ j hj => e.fromKey j hj _ _ (fun b hb => by
      change x.2.2 b ^^^ (l i).chip b = _
      rw [e.fixed i hi b hb,Nat.xor_zero]))
    (fun i hi x _ => by
      refine ⟨fun j hj h => e.other r i hi j hj h x,?_⟩
      intro w
      have nz : (u i).c x.2.2 ≠ 0 := by
        intro bad
        apply w
        rw [(line_src ..).2.1,bad,Semiring.mul_zero]
      have z := e.source i hi _ nz
      rw [(line_src ..).1,(line_src ..).2.2]
      exact ⟨Prod.ext rfl (Prod.ext rfl z.1),z.2⟩)

#print axioms column
end Ink
end Wire
end Graph.Signed.Stationary.Grid

namespace Graph.Signed.Stationary.Grid
open Lean.Grind Route OccupiedCube.Parity
variable {K : Type} [CommRing K] {m n H R w k : Nat}

namespace Wire
variable (a : Wire m)
theorem legal (hi : a.atHome.1 < H) (hc : (Codec.regs R w).ok a.chip)
    {x : Control} (hx : (Codec.all H m R w).ok x) :
    (Codec.all H m R w).ok (a.move x) := by
  have e := a.head_src (K:=Int) x
  refine ⟨?_,?_,?_⟩
  · change (Codec.marks H m).ok (a.ink x.1)
    have f := congrArg Prod.fst e
    rw [← show _ = a.ink x.1 from f]
    unfold head
    cases a.side with
    | start s => exact Codec.mark_ok _ hi hx.1
    | step j => exact Codec.mark_ok (a.atHome.1,j) hi (Codec.mark_ok _ hi hx.1)
    | finish s => cases s <;> exact Codec.mark_ok _ hi hx.1
  · change (Codec.word H).ok (a.page x.2.1)
    rw [← show _ = a.page x.2.1 from congrArg (fun y : Control => y.2.1) e]
    unfold head
    cases a.side with
    | start s => exact hx.2.1
    | step j => exact hx.2.1
    | finish s =>
      cases s
      · exact Codec.flip_ok hx.2.1 hi
      · exact hx.2.1
  · have u := hx.2.2
    change (Codec.regs R w).ok x.2.2 at u
    change (Codec.regs R w).ok (a.shift x.2.2)
    rw [Codec.regs,Codec.bank_ok] at u hc ⊢
    exact ⟨fun i hi => Nat.xor_lt_two_pow (u.1 i hi) (hc.1 i hi),
      fun i h => by rw [shift,u.2 i h,hc.2 i h,Nat.xor_zero]⟩

theorem legalSwap (hm : 2≤m) (hi : a.atHome.1 < H)
    {x : Control} (hx : (Codec.all H m R w).ok x) :
    (Codec.all H m R w).ok (a.swap hm x) :=
  ⟨Codec.mark_ok (a.partner hm) hi hx.1,hx.2⟩

open PaperCompact.Cross
theorem noRepeat (p : Path) (d : Nat) : (leaves p d).Nodup := by
  induction d generalizing p with
  | zero => simp [leaves]
  | succ d ih =>
    rw [leaves,List.nodup_append]
    exact ⟨ih _,ih _,fun _ h _ g => separate (b:=false) h g⟩

theorem atLeaf (xs : List Path) {i : Nat} (hi : i<xs.length) : home xs i ∈ xs := by
  rw [home,dite_eq_left hi];exact List.getElem_mem hi

theorem unique {xs : List Path} (u : xs.Nodup) {i j : Nat} (hi : i<xs.length)
    (hj : j<xs.length) (ne : i≠j) : home xs i ≠ home xs j := by
  rw [home,home,dite_eq_left hi,dite_eq_left hj]
  have v := List.pairwise_iff_getElem.mp u
  by_cases lt : i<j
  · exact v i j hi hj lt
  · exact Ne.symm (v j i hj hi (by omega))
#print axioms legal
end Wire
end Graph.Signed.Stationary.Grid

namespace Graph.Signed.Stationary.Grid.Wire
open Lean.Grind Route PaperCompact.Cross
variable {K Y : Type} [CommRing K] {m n H R w k : Nat}

structure Deck (K Y : Type) [CommRing K] (H m R w k : Nat) where
  height : Nat
  ids : Path → Nat
  inject : ∀ p q : Path, p.length = height → q.length = height → p≠q → ids p≠ids q
  fits : ∀ p : Path, p.length = height → ids p < H
  two : 2 ≤ m
  owner : Nat → Option Path
  labels : List Y
  wire : Path → Y → Wire m
  whereAt : ∀ p y, (wire p y).atHome.1 = ids p
  chip : ∀ p y, (Codec.regs R w).ok (wire p y).chip
  privateBit : ∀ p y i, owner i ≠ some p → (wire p y).chip i = 0
  atom : Path → Y → Atom K
  localRead : ∀ p y, Uses (atom p y) (fun i => owner i = some p ∨ owner i = none)
  source : ∀ p y x, (atom p y).c x ≠ 0 → (wire p y).shift x = (atom p y).src x
  data : Path → Y → Reg → Nat
  matchesData : ∀ p y x, (atom p y).c x ≠ 0 → data p y x = (atom p y).mask x
  safe : ∀ p y x, data p y x < 2^k
  keys : ∀ p y x z, (∀ i, owner i = none → x i = z i) → data p y x = data p y z
  grade : Path → Bits.Word → Bool → Reg → Int
  unit : ∀ p a b z, (grade p a b z).natAbs ≤ 1

namespace Deck
variable (v : Deck K Y H m R w k)

def visible (q : Path) (x : Reg) : Reg := fun i => if v.owner i = some q then x i else 0
def score (q : Path) (x : Control) : Int :=
  if q.length = v.height then v.grade q (x.1 (v.ids q)) (x.2.1 (v.ids q)) (v.visible q x.2.2) else 0
def entry (p : Path) (y : Y) := (v.wire p y).line (v.atom p y)
theorem away_score {p q : Path} (hp : p.length = v.height) (ne : p ≠ q)
    (y : Y) (x : Control) :
    v.score q ((v.wire p y).move x) = v.score q x ∧
    v.score q ((v.wire p y).swap v.two x) = v.score q x := by
  unfold score
  split
  · next hq =>
    have h := Ne.symm (v.inject p q hp hq ne)
    have e : v.visible q ((v.wire p y).shift x.2.2) = v.visible q x.2.2 := by
      funext i
      simp only [visible,shift]
      split
      · next a => rw [v.privateBit _ _ _ (by grind),Nat.xor_zero]
      · rfl
    simp only [move,ink,page,swap,mark,partner,v.whereAt,ite_eq_right h,e,and_self]
  · exact ⟨rfl,rfl⟩

def homes : Homes (id : Control → Control) K where
  height := v.height
  grade := v.score
  unit p x := by unfold score;split;exact v.unit _ _ _ _;decide
  edits p := if p.length = v.height then v.labels.map (v.entry p) else []
  other p q ne e he x hx := by
    split at he
    · next hp =>
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp he
      have law := (v.wire p y).line_src (v.atom p y) x
      have nz : (v.atom p y).c x.2.2 ≠ 0 := by
        intro h;apply hx;rw [entry,law.2.1,h,Semiring.mul_zero]
      rw [entry,law.1,← v.source p y _ nz]
      exact (v.away_score hp ne y x).1
    · cases he
#print axioms homes
end Deck
end Graph.Signed.Stationary.Grid.Wire

namespace Graph.Signed.Stationary.Grid.Wire
open Lean.Grind Route PaperCompact PaperCompact.Cross PaperCompact.LocalSum
variable {K Y : Type} [CommRing K] {m n H R w k : Nat}

namespace Deck
variable (v : Deck K Y H m R w k)
def wires (y : Y) (xs : List Path) (i : Nat) := v.wire (home xs i) y

def payload (y : Y) (p : Path) (d : Nat) :
    let xs := leaves p d
    Ink (v.wires y xs) xs.length k (fun i => v.atom (home xs i) y) where
  site j b := v.owner b = some (home (leaves p d) j) ∨ v.owner b = none
  keys b := v.owner b = none
  uses _ _ := v.localRead _ _
  apart i hi j hj h b g := by
    have ne := unique (noRepeat p d) hi hj h
    exact v.privateBit _ _ _ (by grind)
  fixed _ _ _ hb := v.privateBit _ _ _ (by grind)
  data i := v.data (home (leaves p d) i) y
  safe _ _ := v.safe _ _
  fromKey _ _ := v.keys _ _
  source _ _ _ h := ⟨v.source _ _ _ h,v.matchesData _ _ _ h⟩

theorem preserves {p : Path} {b : Bool} {q : Path} {d : Nat}
    (hq : q ∈ leaves (b::p) (v.homes.depth (b::p))) (z x : Control)
    (eq : ∀ r, q≠r → v.score r z = v.score r x) :
    v.homes.mark p d b z = v.homes.mark p d b x := by
  have he : v.homes.gradeAt ((!b)::p) z = v.homes.gradeAt ((!b)::p) x := by
    unfold Homes.gradeAt Homes.sum
    congr 2
    exact List.map_congr_left fun r hr => eq r (separate hq hr)
  change decide (markAt d ≤ v.homes.gradeAt ((!b)::p) z) =
      decide (markAt d ≤ v.homes.gradeAt ((!b)::p) x)
  rw [he]

theorem retained (p : Path) (d : Nat) (b : Bool) (hp : p.length < v.homes.height)
    (pos : 0 < size (Codec.all H m R w) (v.homes.mark p d b)) (y : Y) :
    let xs := leaves (b::p) (v.homes.depth (b::p))
    Room (retain (Codec.all H m R w) (v.homes.mark p d b) pos) xs.length (v.wires y xs) := by
  intro xs
  have hit (i : Nat) (hi : i<xs.length) : (home xs i).length = v.height := by
    change _ = v.homes.height
    rw [(Single.depth _ _).2 _ (atLeaf xs hi),Homes.depth,List.length_cons];omega
  have legalAt (i : Nat) (hi : i<xs.length) : (v.wires y xs i).atHome.1 < H := by
    rw [wires,v.whereAt];exact v.fits _ (hit i hi)
  refine ⟨v.two,?_,?_,?_⟩
  · intro i hi j hj ne
    rw [wires,wires,v.whereAt,v.whereAt]
    exact v.inject _ _ (hit i hi) (hit j hj) (unique (noRepeat _ _) hi hj ne)
  · intro i hi x hx
    refine ⟨legal _ (legalAt i hi) (v.chip _ _) hx.1,?_⟩
    exact (v.preserves (atLeaf xs hi) _ x (fun r ne =>
      (v.away_score (hit i hi) ne y x).1)).trans hx.2
  · intro i hi x hx
    refine ⟨legalSwap _ _ (legalAt i hi) hx.1,?_⟩
    exact (v.preserves (atLeaf xs hi) _ x (fun r ne =>
      (v.away_score (hit i hi) ne y x).2)).trans hx.2

def single : Single v.homes (Codec.all H m R w) k (2^v.height) v.labels where
  entry := v.entry
  rows x hx := by rw [homes];simp only [ite_eq_left (show x.length=v.height from hx)]
  total := Nat.le_refl _
  col p d b hp pos y := (v.payload y _ _).column (v.retained p d b hp pos y)

#print axioms single
end Deck
end Graph.Signed.Stationary.Grid.Wire

namespace Graph.Signed.Stationary.Grid.Wire
open Lean.Grind Route PaperCompact.Cross
variable {K Y : Type} [CommRing K] {m n H R w k : Nat}

open OccupiedCube.Dense OccupiedCube.Substitute OccupiedCube.Price

def signedTable (a : Wire m) (e : Atom K) := match a.side with
  | .start s => beginTable s (a.atHome,[e])
  | .step j => stepTable ⟨(a.atHome.1,j),a.atHome,[e]⟩
  | .finish s => endTable s (a.atHome,[e])

theorem singleton (a : Wire m) (e : Atom K) : a.signedTable e = [a.line e] := by
  unfold signedTable line head
  cases a.side <;> rfl

namespace Deck
variable (v : Deck K Y H m R w k)
theorem signed (p : Path) (hp : p.length=v.height) :
    v.homes.edits p = v.labels.flatMap (fun y => (v.wire p y).signedTable (v.atom p y)) := by
  simp only [homes,ite_eq_left hp,singleton]
  generalize v.labels = l
  induction l with
  | nil => rfl
  | cons y l ih => rw [List.flatMap_cons,List.map_cons,ih];rfl

def fast (s : Scalars K) :
    Homes.Fast v.homes (Codec.all H m R w) k s.c
      (v.labels.length*(4*(constant 22875*vol (2^v.height)+1))+1) :=
  Single.marked s v.single

#print axioms signed
#print axioms fast
end Deck
end Graph.Signed.Stationary.Grid.Wire

namespace Graph.Signed.Stationary.Grid.Wire
open Lean.Grind Route PaperCompact.Cross
variable {K Y : Type} [CommRing K] {m n H R w k : Nat}

structure Pattern (K Y : Type) (H m R w k : Nat) where
  height : Nat
  ids : Path → Nat
  inject : ∀ p q : Path, p.length = height → q.length = height → p≠q → ids p≠ids q
  fits : ∀ p : Path, p.length = height → ids p < H
  two : 2 ≤ m
  owner : Nat → Option Path
  labels : List Y
  recv : Path → Y → Fin m
  side : Path → Y → Side m
  distinct : ∀ p y b, side p y = .step b → b ≠ recv p y
  xorAt : Path → Y → Fin R → Fin (2^(4*w))
  cost : Path → Y → Reg → Reg → K
  offset : Path → Y → Reg → Fin (2^k)
  grade : Path → Bits.Word → Bool → Reg → Int
  unit : ∀ p a b z, (grade p a b z).natAbs ≤ 1

namespace Pattern
variable (v : Pattern K Y H m R w k)
def projection (p : Option Path) (x : Reg) : Reg := fun i => if v.owner i = p then x i else 0
def wire (p : Path) (y : Y) : Wire m where
  atHome := (v.ids p,v.recv p y)
  side := v.side p y
  distinct := v.distinct p y
  chip i := if v.owner i = some p then if h : i<R then (v.xorAt p y ⟨i,h⟩).val else 0 else 0

omit [CommRing K] in
theorem equal (p : Option Path) (x z : Reg) (h : ∀ i, v.owner i = p → x i=z i) :
    v.projection p x = v.projection p z := by
  funext i
  unfold projection
  split
  · exact h i (by assumption)
  · rfl

def atom (p : Path) (y : Y) : Atom K where
  src := (v.wire p y).shift
  c x := v.cost p y (v.projection (some p) x) (v.projection none x)
  mask x := (v.offset p y (v.projection none x)).val

omit [CommRing K] in
theorem localRead (p : Path) (y : Y) :
    Uses (v.atom p y) (fun i => v.owner i = some p ∨ v.owner i = none) := by
  constructor
  · intro x i hi
    simp [atom,shift,wire,show v.owner i ≠ some p from fun e => hi (.inl e)]
  · intro x z hz
    have a := v.equal (some p) x z fun i h => hz i (.inl h)
    have b := v.equal none x z fun i h => hz i (.inr h)
    simp only [atom,a,b,true_and]
    intro i hi
    rw [shift,shift,hz i hi]

def deck : Deck K Y H m R w k where
  height := v.height
  ids := v.ids
  inject := v.inject
  fits := v.fits
  two := v.two
  owner := v.owner
  labels := v.labels
  wire := v.wire
  whereAt _ _ := rfl
  chip p y := by
    rw [Codec.regs,Codec.bank_ok]
    constructor
    · intro i hi
      change (v.wire p y).chip i < 2^(4*w)
      simp only [wire,dite_eq_left hi]
      split
      · exact Fin.isLt _
      · exact Nat.pow_pos (by decide)
    · intro i hi
      simp [wire,Nat.not_lt.mpr hi]
  privateBit _ _ _ hi := by simp [wire,hi]
  atom := v.atom
  localRead := v.localRead
  source _ _ _ _ := rfl
  data p y x := (v.offset p y (v.projection none x)).val
  matchesData _ _ _ _ := rfl
  safe _ _ _ := Fin.isLt _
  keys _ _ x z h := by rw [v.equal none x z h]
  grade := v.grade
  unit := v.unit

theorem safe : v.deck.homes.Safe (Codec.all H m R w) k := by
  intro p x hx e he
  change e ∈ (if p.length=v.deck.height then v.labels.map (v.deck.entry p) else []) at he
  split at he
  · next hp =>
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp he
    have law := (v.wire p y).line_src (v.atom p y) x
    change (Codec.all H m R w).ok (((v.wire p y).line (v.atom p y)).src x) ∧
      ((v.wire p y).line (v.atom p y)).mask x < 2^k
    rw [law.1,law.2.2]
    exact ⟨legal _ (v.fits _ hp) (v.deck.chip p y) hx,(v.offset p y _).isLt⟩
  · cases he
#print axioms safe
#print axioms deck
end Pattern
end Graph.Signed.Stationary.Grid.Wire

namespace Graph.Signed.Stationary.Grid.Wire
open Lean.Grind Route PaperCompact.Cross
variable {K Y : Type} [CommRing K] {m n H R w k : Nat}

open Graph.Signed.Stationary.Homes OccupiedCube.Substitute OccupiedCube.Price PaperCompact PaperCompact.LocalSum
namespace Deck
variable (v : Deck K Y H m R w k) (s : Scalars K) (d : Nat)

def graph : Table K :=
  (leaves [] v.height).flatMap (fun p =>
    v.labels.flatMap fun y => (v.wire p y).signedTable (v.atom p y))

theorem exact_graph : v.homes.table [] = v.graph := by
  change (leaves [] v.height).flatMap v.homes.edits = _
  rw [graph,List.flatMap_def,List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left fun p hp => v.signed p
    (by simpa using (Single.depth [] v.height).2 p hp))

def read := (v.fast s).executeBank [] v.height d
def charge := (v.fast s).costRows d

theorem result (hd : 2≤d) {x : Port.Bank K} {f : Vec K}
    (r : Holds (Codec.all H m R w) k (v.homes.zone [] d) x f) :
    Holds (Codec.all H m R w) k (v.homes.zone [] d) (v.read s d x)
      (fun h => (run v.graph).app ((cut K (fun z : Index Data => index z)
        (v.homes.moving.tail [] d)).app (f h))) := by
  rw [← v.exact_graph]
  exact (v.fast s).sandwich d hd r

theorem invoice (hd : 2≤d) (rate : Nat → Nat) (B : Nat) :
    Port.bill (Port.price B rate) (v.charge s d) = 0 ∧
    Port.bill (Port.scans B) (v.charge s d) ≤
      B*(v.labels.length*(4*(constant 22875*vol (2^v.height)+1))+1+7)*
        (v.homes.moving.cost (ranks (Codec.all H m R w))
          (readAt (Codec.all H m R w) id) [] v.height d).1 :=
  (v.fast s).total d rate B hd
#print axioms result
#print axioms invoice
end Deck
end Graph.Signed.Stationary.Grid.Wire
end


section
namespace Graph.Signed.Stationary.Grid.Wire
open Lean.Grind Route PaperCompact.Cross
variable {K Y : Type} [CommRing K] {m n H R w k : Nat}

def cellXor (i src dst : Nat) : Reg := fun j => if j=i then dst ^^^ src else 0

def Realizes (u : Atom K) (bits : Reg) : Prop :=
  ∀ x, u.c x ≠ 0 → (fun i => x i ^^^ bits i) = u.src x ∧ u.mask x = 0

theorem source_unit (i src dst : Nat) (c : K) :
    Realizes (Signed.unit i src dst c) (cellXor i src dst) := by
  intro x hx
  have h : x i = dst := by
    apply Classical.byContradiction; intro e
    apply hx
    simp [Signed.unit,localEdit,e]
  refine ⟨?_,rfl⟩
  funext j
  by_cases a : j = i
  · subst j;simp [cellXor,Signed.unit,localEdit,put,h,← Nat.xor_assoc]
  · simp [cellXor,Signed.unit,localEdit,put,a]

theorem combine {p q : Atom K} {u v : Reg} (hp : Realizes p u) (hq : Realizes q v) :
    Realizes (Scope.product p q) (fun i => u i ^^^ v i) := by
  intro x h
  have a := hp x (fun e => h (by simp only [Scope.product,e,Semiring.zero_mul]))
  have b := hq (p.src x) (fun e => h (by simp only [Scope.product,e,Semiring.mul_zero]))
  constructor
  · change _ = q.src (p.src x)
    rw [← b.1,← a.1]
    funext i;exact (Nat.xor_assoc ..).symm
  · simp only [Scope.product,a.2,b.2,Nat.xor_zero]

theorem guard_terminal (i j src dst : Nat) (c : K) :
    let e := Scope.product (Signed.unit i 0 1 (1:K)) (Signed.unit j src dst c)
    Realizes e (fun b => cellXor i 0 1 b ^^^ cellXor j src dst b) ∧
      Uses e (fun b => b = i ∨ b = j) := by
  refine ⟨combine (source_unit _ _ _ _) (source_unit _ _ _ _),?_⟩
  apply Scope.used
  · exact Scope.wider (oneSite ..) (fun _ h => .inl h)
  · exact Scope.wider (oneSite ..) (fun _ h => .inr h)
#print axioms guard_terminal
end Graph.Signed.Stationary.Grid.Wire




namespace PaperVolume
variable {J : Type} {xs : List J} {M : Nat}

structure Bit (J : Type) where
  weight : Nat
  read : J → Bool

def score : List (Bit J) → J → Nat
  | [], _ => 0
  | b::bs, i => score bs i + if b.read i then b.weight else 0

def ceiling : List (Bit J) → Nat
  | [] => 0
  | b::bs => ceiling bs + b.weight

def squares : List (Bit J) → Nat
  | [] => 0
  | b::bs => squares bs + b.weight^2

def load (bs : List (Bit J)) (i : J) := gap (2*score bs i) (ceiling bs)


def Bits (xs : List J) (M : Nat) : List (Bit J) → Prop
  | [] => True
  | b::bs => Bits xs M bs ∧ b.weight^2 ≤ M ∧
    ∃ flip : J → J, (xs.map flip).Perm xs ∧
      ∀ i, score bs (flip i) = score bs i ∧ b.read (flip i) = !(b.read i)

theorem bitSplit (b : Bit J) (bs : List (Bit J)) (flip : J → J) (perm : (xs.map flip).Perm xs)
    (ok : ∀ i, score bs (flip i) = score bs i ∧ b.read (flip i) = !(b.read i)) :
    Nonempty (Split xs (load (b::bs)) (load bs) (fun _ => b.weight)) := by
  refine ⟨⟨id,by rw [List.map_id],fun _ _ => rfl,fun _ _ => rfl,flip,perm,?_⟩⟩
  intro i
  unfold load gap
  rw [score,score,ceiling,(ok i).1,(ok i).2]
  cases h : b.read i <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] <;> omega

theorem weighted (bs : List (Bit J)) (ok : Bits xs M bs) :
    Bound xs (load bs) 1 M (squares bs) := by
  induction bs with
  | nil =>
    apply atom
    · intro i; simp [load,gap,score,ceiling]
    · simp [moments,load,gap,score,ceiling,squares,const]
  | cons b bs ih =>
    obtain ⟨earlier,h,flip,a,e⟩ := ok
    obtain ⟨s⟩ := bitSplit b bs flip a e
    apply join s (ih earlier)
    apply atom (fun _ => h)
    rw [moments,const,Nat.one_mul,Nat.mul_comm]
    exact Nat.le_refl _


def grade (bs : List (Bit J)) (page : J → Bool) (D : Nat) (i : J) :=
  if page i then
    if ceiling bs+D < 2*score bs i then 1 else 0
  else
    if 2*score bs i+D < ceiling bs then 1 else 0

theorem gradeCost (xs : List J) (bs : List (Bit J)) (page : J → Bool) (D : Nat) :
    D^6 * moments xs (grade bs page D) 2 ≤ moments xs (load bs) 6 := by
  unfold moments
  rw [← scale]
  apply mono
  intro i
  by_cases h : grade bs page D i = 0
  · simp [h]
  · have a : grade bs page D i = 1 := by unfold grade at h ⊢; grind
    have b : D ≤ load bs i := by
      unfold grade at h
      unfold load gap
      split at h <;> split at h <;> omega
    rw [a,Nat.one_pow,Nat.mul_one]
    exact Nat.pow_le_pow_left b _

theorem compare (v S j : Nat) (h : 8*v ≤ 9*S^2) :
    (96^2 * (2^j)^6) * (16*v^3) ≤ (8*2^j*S)^6 := by
  have a := Nat.pow_le_pow_left h 3
  rw [Nat.mul_pow,Nat.mul_pow] at a
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8^3)
  calc
    _ = (96^2 * 16 * (2^j)^6) * (8^3*v^3) := by ac_rfl
    _ ≤ (96^2 * 16 * (2^j)^6) * (9^3*(S^2)^3) := Nat.mul_le_mul_left _ a
    _ = (96^2 * 16 * 9^3) * ((2^j)^6*S^6) := by grind
    _ ≤ (8^3 * 8^6) * ((2^j)^6*S^6) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by rw [Nat.mul_pow (8*2^j) S,Nat.mul_pow 8 (2^j)]; ac_rfl

theorem sparse (bs : List (Bit J)) (page : J → Bool) (ok : Bits xs M bs)
    (S j : Nat) (pos : 0 < S) (enough : 16*M ≤ squares bs)
    (fit : 8*squares bs ≤ 9*S^2) :
    (96^2 * (2^j)^6) * moments xs (grade bs page (8*2^j*S)) 2 ≤ xs.length := by
  have a := (weighted bs ok).bound (by simpa using enough)
  rw [Nat.one_pow,Nat.one_mul] at a
  let D := 8*2^j*S
  let C := 96^2 * (2^j)^6
  have positive : 0 < D := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) pos
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos positive (n:=6))
  calc
    _ = C * (D^6*moments xs (grade bs page D) 2) := by unfold C D; ac_rfl
    _ ≤ C * moments xs (load bs) 6 := Nat.mul_le_mul_left _ (gradeCost xs bs page D)
    _ ≤ C * (xs.length * (16*(squares bs)^3)) := Nat.mul_le_mul_left _ a
    _ = xs.length * (C * (16*(squares bs)^3)) := by ac_rfl
    _ ≤ xs.length * D^6 := Nat.mul_le_mul_left _ (compare _ _ j fit)
    _ = _ := Nat.mul_comm _ _

#print axioms weighted
#print axioms sparse
end PaperVolume

namespace PaperVolume

variable {J A : Type} {xs : List J}

structure Bank (xs : List J) : Prop where
  once : xs.Nodup
  all : ∀ i, i ∈ xs

theorem inject {I : Type} (f : J → I) (hf : ∀ a b, f a = f b → a = b)
    (h : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2⟩
    intro e
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp e
    exact h.1 (hf y x eq ▸ hy)

theorem Bank.twice (h : Bank xs) : Bank (pairs xs xs) := by
  have distinct (ys : List J) (d : ys.Nodup) : (pairs ys xs).Nodup := by
    unfold pairs
    induction ys with
    | nil => simp
    | cons y ys ih =>
      rw [List.nodup_cons] at d
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨inject _ (by intro a b e; exact congrArg Prod.snd e) h.once,ih d.2,?_⟩
      intro a ha b hb eq
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      obtain ⟨z,hz,e⟩ := List.mem_flatMap.mp hb
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp e
      have v : y = z := congrArg Prod.fst eq
      exact d.1 (v.symm ▸ hz)
  refine ⟨distinct xs h.once,?_⟩
  intro x
  exact List.mem_flatMap.mpr ⟨x.1,h.all _,List.mem_map.mpr ⟨x.2,h.all _,rfl⟩⟩

theorem Bank.permutation (h : Bank xs) (f : J → J) (e : ∀ i, f (f i) = i) :
    (xs.map f).Perm xs := by
  have d := inject f (fun a b eq => by rw [← e a,eq,e]) h.once
  exact (List.perm_ext_iff_of_nodup d h.once).mpr fun i =>
    ⟨fun _ => h.all i,fun _ => List.mem_map.mpr ⟨f i,h.all _,e i⟩⟩


#print axioms Bank.permutation
end PaperVolume

namespace Graph.Signed.Stationary.Grid.Wire
open Lean.Grind PaperCompact.Cross
variable {K Y : Type} [CommRing K] {m H R w k : Nat}

def patch {A : Type} (b : Nat → Bool) (x y : Nat → A) := fun i => if b i then y i else x i

theorem patch_ok {A : Type} {a : Codec A} {z : A} {n : Nat} {x y : Nat → A}
    (b : Nat → Bool) (hx : (Codec.bank a z n).ok x) (hy : (Codec.bank a z n).ok y) :
    (Codec.bank a z n).ok (patch b x y) := by
  rw [Codec.bank_ok] at *
  exact ⟨fun i hi => by unfold patch; split;exact hy.1 i hi;exact hx.1 i hi,
    fun i hi => by simp [patch,hx.2 i hi,hy.2 i hi]⟩

theorem undo_patch {A : Type} (b : Nat → Bool) (x y : Nat → A) :
    patch b (patch b x y) (patch b y x) = x := by
  funext i
  cases h : b i <;> simp [patch,h]

theorem leaf_len {p q : Path} {n : Nat} (h : q ∈ leaves p n) :
    q.length = p.length + n := by
  induction n generalizing p with
  | zero => simp [leaves] at h; simp [h]
  | succ n ih =>
    rw [leaves,List.mem_append] at h
    rcases h with l|l <;> have e := ih l <;> rw [List.length_cons] at e <;> omega

namespace Deck
variable (v : Deck K Y H m R w k)
abbrev full (H m R w : Nat) := Codec.all H m R w
variable (ts : List Path)

def mix (x y : Control) : Control :=
  let b := fun i => decide (i ∈ ts.map v.ids)
  (patch b x.1 y.1,patch b x.2.1 y.2.1,
    patch (fun i => decide (v.owner i ∈ ts.map some)) x.2.2 y.2.2)

theorem mix_ok {x y : Control} (hx : (full H m R w).ok x) (hy : (full H m R w).ok y) :
    (full H m R w).ok (v.mix ts x y) :=
  ⟨patch_ok _ hx.1 hy.1,patch_ok _ hx.2.1 hy.2.1,patch_ok _ hx.2.2 hy.2.2⟩

theorem undo (x y : Control) : v.mix ts (v.mix ts x y) (v.mix ts y x) = x := by
  simp only [mix,undo_patch]

theorem mix_score (ht : ∀ t ∈ ts, List.length t = v.height)
    (q : Path) (x y : Control) :
    v.score q (v.mix ts x y) = if q ∈ ts then v.score q y else v.score q x := by
  by_cases hq : q.length = v.height
  · have e : v.ids q ∈ ts.map v.ids ↔ q ∈ ts := by
      constructor
      · intro h
        obtain ⟨t,ht',he⟩ := List.mem_map.mp h
        by_cases hn : t=q
        · exact hn ▸ ht'
        · exact False.elim (v.inject t q (ht _ ht') hq hn he)
      · exact fun h => List.mem_map.mpr ⟨q,h,rfl⟩
    have r : v.visible q (v.mix ts x y).2.2 =
        if q ∈ ts then v.visible q y.2.2 else v.visible q x.2.2 := by
      funext i
      by_cases g : v.owner i = some q <;> by_cases u : q ∈ ts <;>
        simp [mix,patch,visible,g,u]
    simp only [score,hq,ite_true,r]
    simp only [mix,patch,e,decide_eq_true_eq]
    split <;> rfl
  · simp [score,hq]
#print axioms mix_score
end Deck
end Graph.Signed.Stationary.Grid.Wire

namespace Graph.Signed.Stationary.Grid.Wire.Deck
open Lean.Grind PaperCompact.Cross PaperVolume
variable {K Y : Type} [CommRing K] {m H R w k : Nat}
  (v : Deck K Y H m R w k) (ts : List Path)

abbrev Rank (H m R w : Nat) := Fin (full H m R w).size
abbrev atRank (i : Rank H m R w) := (full H m R w).read i.val

theorem physical (i : Rank H m R w) : (full H m R w).ok (atRank i) :=
  (full H m R w).valid i i.isLt

theorem allRanks (H m R w : Nat) : Bank (Homes.ranks (full H m R w)) :=
  ⟨List.nodup_finRange _,List.mem_finRange⟩

def blend (i j : Rank H m R w) := (full H m R w).rank (v.mix ts (atRank i) (atRank j))

theorem recover (i j : Rank H m R w) :
    atRank (v.blend ts i j) = v.mix ts (atRank i) (atRank j) :=
  (full H m R w).read_rank _ (v.mix_ok ts (physical i) (physical j))

theorem twice (i j : Rank H m R w) :
    v.blend ts (v.blend ts i j) (v.blend ts j i) = i := by
  rw [blend,v.recover,v.recover,v.undo]
  exact Fin.ext ((full H m R w).rank_read _ i.isLt)

def pairSwap (ij : Rank H m R w × Rank H m R w) :=
  (v.blend ts ij.1 ij.2,v.blend ts ij.2 ij.1)

theorem reorder :
    let xs := Homes.ranks (full H m R w)
    ((pairs xs xs).map (v.pairSwap ts)).Perm (pairs xs xs) :=
  (allRanks H m R w).twice.permutation _ (fun _ => Prod.ext (v.twice ts _ _) (v.twice ts _ _))

def subtotal (i : Rank H m R w) : Int := v.homes.sum ts (atRank i)

theorem selected (ht : ∀ t ∈ ts, List.length t = v.height) (i j : Rank H m R w) :
    v.subtotal ts (v.blend ts i j) = v.subtotal ts j := by
  unfold subtotal Homes.sum
  rw [recover]
  exact congrArg List.sum (List.map_congr_left fun q hq => by
    rw [homes]; dsimp only;rw [v.mix_score ts ht,ite_eq_left hq])

theorem stays (ht : ∀ t ∈ ts, List.length t = v.height)
    (us : List Path) (away : ∀ t ∈ us, t ∉ ts) (i j : Rank H m R w) :
    v.subtotal us (v.blend ts i j) = v.subtotal us i := by
  unfold subtotal Homes.sum
  rw [recover]
  exact congrArg List.sum (List.map_congr_left fun q hq => by
    rw [homes]; dsimp only;rw [v.mix_score ts ht,ite_eq_right (away q hq)])

#print axioms reorder
end Graph.Signed.Stationary.Grid.Wire.Deck

namespace Graph.Signed.Stationary.Grid.Wire.Deck
open Lean.Grind PaperCompact.Cross PaperVolume
variable {K Y : Type} [CommRing K] {m H R w k : Nat}
  (v : Deck K Y H m R w k) (ts : List Path)

def complement (z x : Control) : Control :=
  (fun i j => (x.1 i j) ^^ (z.1 i j),fun i => (x.2.1 i) ^^ (z.2.1 i),
   fun i => x.2.2 i ^^^ z.2.2 i)

theorem complement_ok {x z : Control} (hz : (full H m R w).ok z)
    (hx : (full H m R w).ok x) : (full H m R w).ok (complement z x) := by
  have a := hx.1
  have b := hz.1
  have c := hx.2.2
  have d := hz.2.2
  change (Codec.marks H m).ok x.1 at a
  change (Codec.marks H m).ok z.1 at b
  change (Codec.regs R w).ok x.2.2 at c
  change (Codec.regs R w).ok z.2.2 at d
  rw [Codec.marks,Codec.bank_ok] at a b
  rw [Codec.regs,Codec.bank_ok] at c d
  refine ⟨(Codec.bank_ok _ _ _ _).mpr ⟨?_,?_⟩,(Codec.word_ok _ _).mpr ?_,
    (Codec.bank_ok _ _ _ _).mpr ⟨?_,?_⟩⟩
  · intro i hi
    rw [Codec.word_ok]
    intro j hj
    simp [complement,(Codec.word_ok _ _).mp (a.1 i hi) j hj,(Codec.word_ok _ _).mp (b.1 i hi) j hj]
  · intro i hi; simp [complement,a.2 i hi,b.2 i hi]
  · intro i hi
    simp [complement,(Codec.word_ok H _).mp hx.2.1 i hi,(Codec.word_ok H _).mp hz.2.1 i hi]
  · exact fun i hi => Nat.xor_lt_two_pow (c.1 i hi) (d.1 i hi)
  · intro i hi;simp [complement,c.2 i hi,d.2 i hi]

theorem inverse_mask (z x : Control) :
    v.mix ts (v.mix ts x (complement z x)) (complement z (v.mix ts x (complement z x))) = x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i j
    by_cases h : i ∈ ts.map v.ids <;>
      simp only [mix,patch,complement,decide_eq_true_eq,h] <;> simp
  · funext i
    by_cases h : i ∈ ts.map v.ids <;>
      simp only [mix,patch,complement,decide_eq_true_eq,h] <;> simp
  · funext i
    by_cases h : v.owner i ∈ ts.map some <;>
      simp only [mix,patch,complement,decide_eq_true_eq,h] <;> simp [Nat.xor_assoc]

def mirror (z : Control) (i : Rank H m R w) :=
  (full H m R w).rank (v.mix ts (atRank i) (complement z (atRank i)))

theorem mirror_read {z : Control} (hz : (full H m R w).ok z) (i : Rank H m R w) :
    atRank (v.mirror ts z i) = v.mix ts (atRank i) (complement z (atRank i)) :=
  (full H m R w).read_rank _ (v.mix_ok ts (physical i) (complement_ok hz (physical i)))

theorem reflects {z : Control} (hz : (full H m R w).ok z) :
    let xs := Homes.ranks (full H m R w)
    (xs.map (v.mirror ts z)).Perm xs := by
  apply (allRanks H m R w).permutation
  intro i
  rw [mirror,v.mirror_read ts hz,v.inverse_mask]
  exact Fin.ext ((full H m R w).rank_read _ i.isLt)

#print axioms reflects
end Graph.Signed.Stationary.Grid.Wire.Deck

namespace Graph.Signed.Stationary.Grid.Wire.Deck
open Lean.Grind PaperCompact.Cross PaperVolume
variable {K Y : Type} [CommRing K] {m H R w k : Nat}
  (v : Deck K Y H m R w k)

def mass (ts : List Path) (i : Rank H m R w) := (v.subtotal ts i).natAbs

def Reverses (z : Control) :=
  ∀ q : Path, q.length = v.height → ∀ i : Rank H m R w,
    v.score q (complement z (atRank i)) = -v.score q (atRank i)

theorem subtract_mask {z : Control} (hz : (full H m R w).ok z) (rev : v.Reverses z)
    (ls rs : List Path) (hr : ∀ r ∈ rs, List.length r = v.height)
    (away : ∀ t ∈ ls, t ∉ rs) (i : Rank H m R w) :
    v.subtotal (ls++rs) (v.mirror rs z i) = v.subtotal ls i - v.subtotal rs i := by
  have a : v.subtotal ls (v.mirror rs z i) = v.subtotal ls i := by
    unfold subtotal Homes.sum
    rw [v.mirror_read rs hz]
    exact congrArg List.sum (List.map_congr_left fun q hq => by
      rw [homes];dsimp only;rw [v.mix_score rs hr,ite_eq_right (away q hq)])
  have b (us : List Path) (h : ∀ q ∈ us, q ∈ rs) :
      v.subtotal us (v.mirror rs z i) = -v.subtotal us i := by
    induction us with
    | nil => simp [subtotal,Homes.sum]
    | cons q us ih =>
      have hq := h q (by simp)
      have u := ih (fun r he => h r (List.mem_cons_of_mem q he))
      simp only [subtotal,Homes.sum,List.map_cons,List.sum_cons] at u ⊢
      rw [u]
      have e : v.homes.grade q (atRank (v.mirror rs z i)) = -v.homes.grade q (atRank i) := by
        rw [homes];dsimp only;rw [v.mirror_read rs hz,v.mix_score rs hr,ite_eq_left hq,rev q (hr _ hq)]
      rw [e];omega
  have c := b rs (fun _ h => h)
  unfold subtotal Homes.sum at a c ⊢
  rw [List.map_append,List.sum_append,a,c];omega

def splitBank {z : Control} (hz : (full H m R w).ok z) (rev : v.Reverses z)
    (ls rs : List Path) (hr : ∀ r ∈ rs, List.length r = v.height)
    (away : ∀ t ∈ ls, t ∉ rs) :
    Split (Homes.ranks (full H m R w)) (v.mass (ls++rs)) (v.mass ls) (v.mass rs) where
  swap := v.pairSwap rs
  both := v.reorder rs
  left i j := congrArg Int.natAbs (v.stays rs hr ls away i j)
  right i j := congrArg Int.natAbs (v.selected rs hr i j)
  flip := v.mirror rs z
  all := v.reflects rs hz
  signs i := by
    have a : v.subtotal (ls++rs) i = v.subtotal ls i + v.subtotal rs i := by
      unfold subtotal Homes.sum;rw [List.map_append,List.sum_append]
    simp only [mass,a,v.subtract_mask hz rev ls rs hr away,gap]
    omega
#print axioms splitBank
end Graph.Signed.Stationary.Grid.Wire.Deck

namespace Graph.Signed.Stationary.Grid.Wire.Deck
open Lean.Grind PaperCompact.Cross PaperVolume PaperCompact PaperCompact.LocalSum
open OccupiedCube.Substitute OccupiedCube.Price Homes
variable {K Y : Type} [CommRing K] {m H R w k C : Nat}
  (v : Deck K Y H m R w k)

def Sparse (C : Nat) :=
  ∀ q : Path, q.length = v.height →
    C * moments (ranks (full H m R w)) (fun i => (v.score q (atRank i)).natAbs) 2 ≤
    (ranks (full H m R w)).length

theorem estimate {z : Control} (hz : (full H m R w).ok z) (rev : v.Reverses z)
    (h : v.Sparse C) (p : Path) (n : Nat) (hp : p.length + n = v.height) :
    Bound (ranks (full H m R w)) (v.mass (leaves p n)) C 1 (2^n) := by
  induction n generalizing p with
  | zero =>
    have a : v.mass (leaves p 0) = fun i => (v.score p (atRank i)).natAbs := by
      funext i; simp [mass,subtotal,leaves,Homes.sum,homes]
    rw [a]
    apply PaperVolume.atom
    · intro i
      have b : (v.score p (atRank i)).natAbs ≤ 1 := v.homes.unit p _
      simpa using Nat.pow_le_pow_left b 2
    · simpa using h p hp
  | succ n ih =>
    have a := ih (false::p) (by rw [List.length_cons];omega)
    have b := ih (true::p) (by rw [List.length_cons];omega)
    rw [leaves,Nat.pow_succ,show 2^n*2=2^n+2^n by omega]
    exact join (v.splitBank hz rev _ _ (fun _ he => by
      have h' := leaf_len he;rw [List.length_cons] at h';omega)
      (fun _ he hu => separate he hu rfl)) a b

def loadBank : LocalProduct.Bank
    (Native.masks K (fun i : Index Data => (full H m R w).rank (index i))) where
  load q i := v.homes.gradeAt q (atRank i)
  call q := run (v.homes.table q)

theorem moment {z : Control} (hz : (full H m R w).ok z) (rev : v.Reverses z)
    (h : v.Sparse C) :
    v.homes.moving.Moments (ranks (full H m R w)) (readAt (full H m R w) id) C := by
  apply v.homes.moving.share _ _ (p:=v.loadBank) _ (fun _ _ => rfl)
  intro p n hp
  change p.length+n=v.homes.height at hp
  have e : v.homes.depth p = n := by unfold Homes.depth;omega
  change Bound _ (v.mass (leaves p (v.homes.depth p))) _ _ _
  rw [e]
  exact v.estimate hz rev h p n hp

theorem priced {z : Control} (hz : (full H m R w).ok z) (rev : v.Reverses z)
    (h : v.Sparse C) (s : Scalars K) (B d : Nat) (hd : 2 ≤ d)
    (room : 16^3*C^2*2^v.height ≤ d^3) :
    150*(Port.bill (Port.scans B) (v.charge s d)*C^3*d^6) ≤
      B*(v.labels.length*(4*(constant 22875*vol (2^v.height)+1))+1+7)*
        Moving.budget (full H m R w).size v.height := by
  have e := (v.invoice s d hd (fun _ => 0) B).2
  have u := v.homes.moving.bound _ _ (v.moment hz rev h) [] v.height d (Nat.zero_add _) hd room
  simp only [Homes.ranks,List.length_finRange] at u
  refine Nat.le_trans (Nat.mul_le_mul_left 150 (Nat.mul_le_mul_right (d^6)
    (Nat.mul_le_mul_right (C^3) e))) ?_
  simp only [Nat.mul_assoc]
  rw [Nat.mul_left_comm 150 B,Nat.mul_left_comm 150]
  simp only [Nat.mul_assoc] at u
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ u)
#print axioms priced
end Graph.Signed.Stationary.Grid.Wire.Deck

namespace Graph.Signed.Stationary.Grid.Wire.Deck
open Lean.Grind PaperCompact.Cross PaperVolume
variable {m H R w : Nat}

inductive Cell (H m R w : Nat)
  | mark (i : Fin H) (j : Fin m)
  | reg (i : Fin R) (j : Fin (4*w))
  deriving DecidableEq

namespace Cell

def peek (x : Control) : Cell H m R w → Bool
  | .mark i j => x.1 i j
  | .reg i j => (x.2.2 i).testBit j

def hot : Cell H m R w → Control
  | .mark i j => (fun a b => decide (a=i.val ∧ b=j.val),fun _ => false,fun _ => 0)
  | .reg i j => (fun _ _ => false,fun _ => false,fun a => if a=i.val then 2^j.val else 0)

theorem hot_ok (c : Cell H m R w) : (full H m R w).ok c.hot := by
  refine ⟨(Codec.bank_ok _ _ _ _).mpr ⟨?_,?_⟩,(Codec.word_ok _ _).mpr ?_,
    (Codec.bank_ok _ _ _ _).mpr ⟨?_,?_⟩⟩
  · intro a _
    apply (Codec.word_ok _ _).mpr
    intro b hb
    cases c <;> simp [hot] <;> omega
  · intro a ha
    funext b
    cases c <;> simp [hot] <;> omega
  · intro a _;cases c <;> rfl
  · intro a _
    change c.hot.2.2 a < 2^(4*w)
    cases c with
    | mark _ _ => exact Nat.pow_pos (by decide)
    | reg i j =>
      dsimp only [hot]
      split
      · exact Nat.pow_lt_pow_right (by decide) j.isLt
      · exact Nat.pow_pos (by decide)
  · intro a ha;cases c <;> simp [hot] <;> omega

def allOnes (H m R w : Nat) : Control :=
  (fun i j => decide (i < H ∧ j < m),fun i => decide (i < H),
   fun i => if i < R then 2^(4*w)-1 else 0)

theorem all_ok (H m R w : Nat) : (full H m R w).ok (allOnes H m R w) := by
  refine ⟨(Codec.bank_ok _ _ _ _).mpr ⟨?_,?_⟩,(Codec.word_ok _ _).mpr ?_,
    (Codec.bank_ok _ _ _ _).mpr ⟨?_,?_⟩⟩
  · intro a _
    apply (Codec.word_ok _ _).mpr
    intro b hb;simp [allOnes,Nat.not_lt.mpr hb]
  · intro a ha;funext b;simp [allOnes,Nat.not_lt.mpr ha]
  · intro a ha;simp [allOnes,Nat.not_lt.mpr ha]
  · intro a ha
    change (allOnes H m R w).2.2 a < 2^(4*w)
    simp only [allOnes,ha,ite_true]
    have : 0 < 2^(4*w) := Nat.pow_pos (by decide)
    omega
  · intro a ha;simp [allOnes,Nat.not_lt.mpr ha]

theorem hot_read (x : Control) (c t : Cell H m R w) :
    peek (complement c.hot x) t = if c=t then !(peek x t) else peek x t := by
  cases c <;> cases t <;> simp [peek,hot,complement,Nat.testBit_xor]
  · grind
  · split <;> simp [Nat.testBit_two_pow] <;> grind

theorem all_read (x : Control) (c : Cell H m R w) :
    peek (complement (allOnes H m R w) x) c = !(peek x c) := by
  cases c <;> simp [peek,allOnes,complement,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
#print axioms hot_read
end Cell
end Graph.Signed.Stationary.Grid.Wire.Deck

namespace Graph.Signed.Stationary.Grid.Wire.Deck.Cell
open PaperCompact.Cross PaperVolume
variable {m H R w : Nat}
abbrev Weights (H m R w : Nat) := List (Cell H m R w × Nat)

def bits (ks : Weights H m R w) : List (Bit (Rank H m R w)) :=
  ks.map (fun t => ⟨t.2,fun i => peek (atRank i) t.1⟩)

def toggleCell (c : Cell H m R w) (i : Rank H m R w) :=
  (full H m R w).rank (complement c.hot (atRank i))

theorem toggle_read (c : Cell H m R w) (i : Rank H m R w) :
    atRank (toggleCell c i) = complement c.hot (atRank i) :=
  (full H m R w).read_rank _ (complement_ok c.hot_ok (physical i))

theorem toggle_perm (c : Cell H m R w) :
    let xs := Homes.ranks (full H m R w)
    (xs.map (toggleCell c)).Perm xs := by
  apply (allRanks H m R w).permutation
  intro i
  rw [toggleCell,toggle_read]
  have h : complement c.hot (complement c.hot (atRank i)) = atRank i := by
    simp [complement,Nat.xor_assoc]
  rw [h]
  exact Fin.ext ((full H m R w).rank_read _ i.isLt)

theorem keep (ks : Weights H m R w) (c : Cell H m R w) (i : Rank H m R w)
    (hc : c ∉ ks.map Prod.fst) :
    PaperVolume.score (bits ks) (toggleCell c i) = PaperVolume.score (bits ks) i := by
  induction ks with
  | nil => rfl
  | cons a ks ih =>
    rw [List.map_cons,List.mem_cons,not_or] at hc
    simp only [bits,List.map_cons,PaperVolume.score,toggle_read,hot_read,ite_eq_right hc.1]
    exact congrArg (fun n => n + if peek (atRank i) a.1 then a.2 else 0) (ih hc.2)

theorem independent (ks : Weights H m R w) (M : Nat)
    (sep : (ks.map Prod.fst).Nodup) (cap : ∀ t ∈ ks, t.2^2 ≤ M) :
    PaperVolume.Bits (Homes.ranks (full H m R w)) M (bits ks) := by
  induction ks with
  | nil => trivial
  | cons a ks ih =>
    rw [List.map_cons,List.nodup_cons] at sep
    refine ⟨ih sep.2 (fun t ht => cap t (List.mem_cons_of_mem _ ht)),cap a (by simp),
      toggleCell a.1,toggle_perm _,fun i => ⟨keep ks _ i sep.1,?_⟩⟩
    simp [toggle_read,hot_read]

def weight (ks : Weights H m R w) (x : Control) :=
  PaperVolume.score (ks.map (fun t => ⟨t.2,fun y => peek y t.1⟩)) x

theorem rank_weight (ks : Weights H m R w) (i : Rank H m R w) :
    weight ks (atRank i) = PaperVolume.score (bits ks) i := by
  induction ks with
  | nil => rfl
  | cons a ks ih =>
    simp only [bits,weight,List.map_cons,PaperVolume.score] at *
    rw [ih]

theorem opposite (ks : Weights H m R w) (x : Control) :
    weight ks (complement (allOnes H m R w) x) + weight ks x = ceiling (bits ks) := by
  induction ks with
  | nil => rfl
  | cons a ks ih =>
    simp only [bits,weight,List.map_cons,PaperVolume.score,ceiling,all_read] at *
    cases h : peek x a.1 <;> simp <;> omega
#print axioms independent
end Graph.Signed.Stationary.Grid.Wire.Deck.Cell

namespace Graph.Signed.Stationary.Grid.Wire.Deck
open Lean.Grind PaperCompact.Cross PaperVolume PaperCompact.LocalSum
open OccupiedCube.Substitute OccupiedCube.Price Cell
variable {K Y : Type} [CommRing K] {m H R w k C : Nat}
  (v : Deck K Y H m R w k)

def threshold (ks : Weights H m R w) (p D : Nat) (x : Control) : Int :=
  if x.2.1 p then
    if ceiling (bits ks)+D < 2*Cell.weight ks x then 1 else 0
  else
    if 2*Cell.weight ks x+D < ceiling (bits ks) then -1 else 0

theorem flip_grade (ks : Weights H m R w) (p D : Nat) (x : Control) (hp : p<H) :
    threshold ks p D (complement (allOnes H m R w) x) = -threshold ks p D x := by
  have a := opposite ks x
  have h : (complement (allOnes H m R w) x).2.1 p = !(x.2.1 p) := by
    simp [complement,allOnes,hp]
  unfold threshold
  rw [h]
  cases x.2.1 p <;> simp <;> split <;> split <;> omega

theorem magnitude (ks : Weights H m R w) (p D : Nat) :
    (fun i => (threshold ks p D (atRank i)).natAbs) =
      PaperVolume.grade (bits ks) (fun i => (atRank i).2.1 p) D := by
  funext i
  unfold threshold PaperVolume.grade
  rw [rank_weight]
  split <;> split <;> rfl

inductive Interval (q : Path) : Nat → Prop
  | initial (eqn : ∀ x, v.score q x = if x.2.1 (v.ids q) then 1 else -1) : Interval q 1
  | difference (ks : Weights H m R w) (M S j : Nat)
      (sep : (ks.map Prod.fst).Nodup) (cap : ∀ t ∈ ks, t.2^2 ≤ M)
      (pos : 0 < S) (enough : 16*M ≤ squares (bits ks))
      (fit : 8*squares (bits ks) ≤ 9*S^2)
      (eqn : v.score q = threshold ks (v.ids q) (8*2^j*S)) :
      Interval q (96^2*(2^j)^6)

theorem laws (h : ∀ q : Path, q.length=v.height → v.Interval q C) :
    v.Reverses (allOnes H m R w) ∧ v.Sparse C := by
  constructor
  · intro q hq i
    have hp := v.fits q hq
    cases h q hq with
    | initial e =>
      simp only [e,complement,allOnes,decide_eq_true hp,Bool.xor_true]
      cases (atRank i).2.1 (v.ids q) <;> rfl
    | difference ks M S j _ _ _ _ _ e =>
      rw [e];exact flip_grade _ _ _ _ hp
  · intro q hq
    cases h q hq with
    | initial e =>
      have a (i : Rank H m R w) : (v.score q (atRank i)).natAbs = 1 := by rw [e];split <;> rfl
      simp [moments,a,PaperVolume.const]
    | difference ks M S j sep cap pos enough fit e =>
      rw [e,magnitude]
      exact sparse _ _ (Cell.independent ks M sep cap) S j pos enough fit

theorem economy (h : ∀ q : Path, q.length=v.height → v.Interval q C)
    (s : Scalars K) (B d : Nat) (hd : 2 ≤ d) (room : 16^3*C^2*2^v.height ≤ d^3) :
    150*(Port.bill (Port.scans B) (v.charge s d)*C^3*d^6) ≤
      B*(v.labels.length*(4*(constant 22875*vol (2^v.height)+1))+1+7)*
        Moving.budget (full H m R w).size v.height :=
  v.priced (all_ok H m R w) (v.laws h).1 (v.laws h).2 s B d hd room
#print axioms economy
end Graph.Signed.Stationary.Grid.Wire.Deck
end


section
namespace Graph.Signed.Stationary.Grid.Wire.Deck
open Lean.Grind PaperCompact.Cross PaperVolume Cell
variable {K Y : Type} [CommRing K] {m H R w k : Nat}
  (v : Deck K Y H m R w k)

def initial : Deck K Y H m R w k :=
  {v with
    grade := fun _ _ b _ => if b then 1 else -1
    unit := by intros;split <;> exact Nat.le_refl 1}

theorem first (q : Path) (hq : q.length=v.initial.height) : v.initial.Interval q 1 := by
  apply Interval.initial
  intro x
  rw [score,ite_eq_left hq];rfl

def own (q : Path) : Cell H m R w → Prop
  | .mark i _ => i.val = v.ids q
  | .reg i _ => v.owner i.val = some q

def localControl (q : Path) (x : Control) : Control :=
  (fun _ => x.1 (v.ids q),fun _ => x.2.1 (v.ids q),v.visible q x.2.2)

theorem localWeight (q : Path) (ks : Weights H m R w)
    (h : ∀ t ∈ ks, v.own q t.1) (x : Control) :
    Cell.weight ks (v.localControl q x) = Cell.weight ks x := by
  induction ks with
  | nil => rfl
  | cons a ks ih =>
    have u := ih (fun t ht => h t (List.mem_cons_of_mem a ht))
    have p := h a (by simp)
    have e : peek (v.localControl q x) a.1 = peek x a.1 := by
      cases g : a.1 with
      | mark i j =>
        rw [g,own] at p
        simp [peek,localControl,p]
      | reg i j =>
        rw [g,own] at p
        simp [peek,localControl,visible,p]
    simp only [Cell.weight,List.map_cons,PaperVolume.score,e] at u ⊢
    rw [u]

def difference (ks : Path → Weights H m R w) (S j : Nat) : Deck K Y H m R w k :=
  {v with
   grade := fun q a b r => threshold (ks q) (v.ids q) (8*2^j*S) (fun _ => a,fun _ => b,r)
   unit := by intros;unfold threshold;split <;> split <;> decide}

theorem formula (ks : Path → Weights H m R w) (S j : Nat) (q : Path)
    (hq : q.length = v.height) (h : ∀ t ∈ ks q, v.own q t.1) :
    (v.difference ks S j).score q = threshold (ks q) (v.ids q) (8*2^j*S) := by
  funext x
  rw [score,ite_eq_left (show q.length = (v.difference ks S j).height from hq)]
  change threshold (ks q) (v.ids q) (8*2^j*S) (v.localControl q x) = _
  unfold threshold
  rw [v.localWeight q _ h]
  rfl

theorem later (ks : Path → Weights H m R w) (M S j : Nat) (q : Path)
    (hq : q.length=v.height) (h : ∀ t ∈ ks q, v.own q t.1)
    (sep : ((ks q).map Prod.fst).Nodup) (cap : ∀ t ∈ ks q, t.2^2 ≤ M)
    (pos : 0 < S) (enough : 16*M ≤ squares (bits (ks q)))
    (fit : 8*squares (bits (ks q)) ≤ 9*S^2) :
    (v.difference ks S j).Interval q (96^2*(2^j)^6) :=
  .difference (ks q) M S j sep cap pos enough fit (v.formula ks S j q hq h)

#print axioms later
end Graph.Signed.Stationary.Grid.Wire.Deck

namespace Merge
open Lean.Grind Lean.Grind.Semiring
variable {A : Type} [Ring A]

structure Parts (A : Type) where
  lo : A
  hi : A

def positive (a : Parts A) := a.lo + a.hi
def step (a b : Parts A) : Parts A :=
  ⟨a.lo + b.lo, a.hi + b.hi + positive a * positive b⟩

def fold : List (Parts A) → Parts A
  | [] => ⟨0,0⟩
  | p::ps => step p (fold ps)

def tensor : List (Parts A) → A
  | [] => 1
  | p::ps => (1+positive p) * tensor ps

theorem step_eq (a b : Parts A) :
    1 + positive (step a b) = (1+positive a) * (1+positive b) := by
  unfold step positive
  simp only
  grind

theorem tensor_eq (ps : List (Parts A)) : 1 + positive (fold ps) = tensor ps := by
  induction ps with
  | nil => simp [positive,fold,tensor,add_zero]
  | cons p ps ih => rw [fold,step_eq,ih,tensor]


structure Grade (A : Type) [Ring A] where
  valid : A → Prop
  first : A → Prop
  high : A → Prop
  zeroLow : first 0
  zeroHigh : high 0
  lowAdd : ∀ a b, first a → first b → first (a+b)
  highAdd : ∀ a b, high a → high b → high (a+b)
  combine : ∀ a b, first a → high b → valid (a+b)
  times : ∀ a b, valid a → valid b → high (a*b)

def Good (g : Grade A) (a : Parts A) := g.first a.lo ∧ g.high a.hi

theorem high_fold (g : Grade A) (ps : List (Parts A)) (h : ∀ p ∈ ps, Good g p) :
    Good g (fold ps) := by
  induction ps with
  | nil => exact ⟨g.zeroLow,g.zeroHigh⟩
  | cons p ps ih =>
    obtain ⟨a,b⟩ := h p (List.mem_cons_self ..)
    obtain ⟨c,d⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    exact ⟨g.lowAdd _ _ a c,g.highAdd _ _ (g.highAdd _ _ b d)
      (g.times _ _ (g.combine _ _ a b) (g.combine _ _ c d))⟩

theorem odd_fold (C : A) (ps : List (Parts A))
    (h : ∀ p ∈ ps, C*p.lo*C = -p.lo) :
    C*(fold ps).lo*C = -(fold ps).lo := by
  induction ps with
  | nil => simp only [fold,mul_zero,zero_mul];grind
  | cons p ps ih =>
    simp only [fold,step,left_distrib,right_distrib,h p (List.mem_cons_self ..),
      ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    grind

theorem inverse_parts (C U : A) (cc : C*C=1)
    (law : ((1+U)*C)*((1+U)*C) = 1) : U + C*U*C = -(U*(C*U*C)) := by
  have h : (1+U)*(1+C*U*C) = 1 := by
    have e : C*(1+U)*C = 1+C*U*C := by
      rw [left_distrib, mul_one,right_distrib,cc]
    rw [← e,← mul_assoc,← mul_assoc]
    rw [mul_assoc _ (1+U)]
    exact law
  rw [left_distrib,mul_one,right_distrib,one_mul] at h
  grind

theorem odd_low (C U : A) (cc : C*C=1) (law : ((1+U)*C)*((1+U)*C) = 1)
    (strip : A → A) (add : ∀ x y, strip (x+y) = strip x + strip y)
    (pres : strip (C*U*C) = C*strip U*C) (high : strip (U*(C*U*C)) = 0) :
    C*strip U*C = -strip U := by
  have e : U + C*U*C + U*(C*U*C) = 0 := by rw [inverse_parts C U cc law]; grind
  have h := congrArg strip e
  rw [add,add,pres,high] at h
  have z := add 0 0
  rw [add_zero] at z
  grind

theorem upper_cancel (X : A) (sq : X*X=0) :
    (1-X)*(1+X)=1 ∧ (1+X)*(1-X)=1 := by
  constructor <;> simp only [Ring.sub_eq_add_neg,left_distrib,right_distrib,one_mul,mul_one,Ring.neg_mul,Ring.mul_neg,sq] <;> grind

def positiveCenter (X Y T : A) := (1-X)*(T-X*Y)*(1-Y)
def live (X Y T : A) := 1+positiveCenter X Y T

theorem factor (X Y T : A) (sx : X*X=0) (sy : Y*Y=0) :
    live X Y T = (1-X)*(1+X+Y+T)*(1-Y) := by
  have e : 1+X+Y+T = (1+X)*(1+Y) + (T-X*Y) := by grind
  rw [e,left_distrib,right_distrib,← mul_assoc,(upper_cancel _ sx).1,one_mul,
    (upper_cancel _ sy).2]
  rfl

theorem recover (X Y T : A) (sx : X*X=0) (sy : Y*Y=0) :
    (1+X)*live X Y T*(1+Y) = 1+X+Y+T := by
  rw [factor X Y T sx sy,← mul_assoc,← mul_assoc,(upper_cancel _ sx).2,one_mul,
      mul_assoc,(upper_cancel _ sy).1,mul_one]

theorem reflected (X Y T S : A) (sx : X*X=0) (sy : Y*Y=0)
    (flip : Y*S = -(S*X)) :
    live X Y T*S = (1-X)*((1+X+Y+T)*S)*(1+X) := by
  have e : (1-Y)*S = S*(1+X) := by
    rw [Ring.sub_eq_add_neg,right_distrib,Ring.neg_mul,flip,left_distrib]; grind
  rw [factor X Y T sx sy,mul_assoc,e,← mul_assoc,mul_assoc (1-X) _ S]

theorem involution (X Y T S : A) (sx : X*X=0) (sy : Y*Y=0)
    (flip : Y*S = -(S*X))
    (inv : ((1+X+Y+T)*S)*((1+X+Y+T)*S) = 1) :
    (live X Y T*S)*(live X Y T*S)=1 := by
  rw [reflected _ _ _ _ sx sy flip]
  generalize (1+X+Y+T)*S = Z at *
  have e : (1+X)*((1-X)*Z*(1+X)) = Z*(1+X) := by
    rw [← mul_assoc,← mul_assoc,(upper_cancel _ sx).2,one_mul]
  rw [mul_assoc ((1-X)*Z),e,mul_assoc,← mul_assoc Z,inv,one_mul,(upper_cancel _ sx).1]

#print axioms tensor_eq
#print axioms high_fold
#print axioms odd_low
#print axioms recover
#print axioms involution
end Merge

namespace Merge.Block
open Lean.Grind Lean.Grind.Semiring Graph
variable {A : Type} [Ring A]

abbrev B (A : Type) [Ring A] := Op A Bool

def mat (a b c d : A) : B A where
  app x t := if t then c*x false+d*x true else a*x false+b*x true
  linear x y t := by cases t <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> grind

theorem mul (a b c d e f g h : A) :
    mat a b c d * mat e f g h =
      mat (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) := by
  apply Op.point
  intro x i
  cases i <;> simp only [Op.mul_apply,mat,Bool.false_eq_true,ite_false,ite_true] <;> grind

theorem add (a b c d e f g h : A) :
    mat a b c d + mat e f g h = mat (a+e) (b+f) (c+g) (d+h) := by
  apply Op.point; intro x i
  cases i <;> simp only [Op.add_apply,mat,Bool.false_eq_true,ite_false,ite_true] <;> grind

theorem neg (a b c d : A) : -mat a b c d = mat (-a) (-b) (-c) (-d) := by
  apply Op.point; intro x i
  cases i <;> simp only [Op.neg_apply,mat,Bool.false_eq_true,ite_false,ite_true] <;> grind

theorem zero : mat 0 0 0 0 = (0 : B A) := by
  apply Op.point; intro x i
  simp [mat,zero_mul,add_zero]

theorem one : mat 1 0 0 1 = (1 : B A) := by
  apply Op.point; intro x i
  cases i <;> simp [mat,zero_mul,one_mul,add_zero,AddCommMonoid.zero_add]

def both (a : A) := mat a 0 0 a
def lower (a : A) := mat 1 0 a 1
def upper (a : A) := mat 1 a 0 1
def X : B A := mat 0 1 1 0
def J : B A := mat 1 0 0 (-1)
def U : B A := mat 1 1 1 (-1)
def D (h : A) := mat h h h (-h)
def W (C : A) := mat 1 0 0 C
def S (C : A) := mat C 0 0 (-C)
def center (C t : A) := mat t 0 0 (C*t*C)

def PM (h a : A) := mat (a*h) (a*h) (-(a*h)) (-(a*h))
def QM (h a : A) := mat (a*h) (-(a*h)) (a*h) (-(a*h))

theorem central {h : A} (hh : h+h=1) (a : A) : h*a=a*h := by
  calc
    h*a = h*a*(h+h) := by rw [hh,mul_one]
    _ = (h+h)*a*h := by rw [left_distrib,right_distrib,right_distrib]
    _ = a*h := by rw [hh,one_mul]

theorem nil (h a : A) : PM h a * PM h a = 0 ∧ QM h a * QM h a = 0 := by
  constructor <;> simp only [PM,QM,mul,← zero] <;> congr 1 <;> grind

theorem switched (h M C : A) (hh : h+h=1) (cm : M*C = -(C*M)) :
    QM h M * S C = -(S C * PM h M) := by
  have swap : M*(C*h) = -(C*(M*h)) := by rw [← mul_assoc,cm,Ring.neg_mul,mul_assoc]
  rw [QM,PM,S,mul,mul,neg]
  congr 1 <;> simp only [zero_mul,mul_zero,add_zero,AddCommMonoid.zero_add,
    Ring.neg_mul,Ring.mul_neg,mul_assoc,central hh C,swap] <;> grind

theorem sum (h M C T : A) (hh : h+h=1) :
    1 + PM h M + QM h M + center C T = mat (1 + M + T) 0 0 (1-M+C*T*C) := by
  have a : M*h + M*h = M := by rw [← left_distrib,hh,mul_one]
  rw [← one,PM,QM,center,add,add,add]
  congr 1 <;> grind

theorem unit (C : A) (cc : C*C=1) : W C * W C = 1 := by
  rw [W,mul,← one]
  simp only [zero_mul,mul_zero,one_mul,cc,add_zero,AddCommMonoid.zero_add]

theorem asCenter (h M C T : A) (hh : h+h=1) (cc : C*C=1) (odd : C*M*C = -M) :
    1+PM h M+QM h M+center C T = W C * both (1+M+T) * W C := by
  rw [sum _ _ _ _ hh,W,both,mul,mul]
  simp only [zero_mul,mul_zero,one_mul,mul_one,add_zero,AddCommMonoid.zero_add,
    left_distrib,right_distrib,cc,odd,Ring.sub_eq_add_neg]

theorem diagonal_inv (C G : A) (cc : C*C=1) (law : G*C*(G*C)=1) :
    (W C * both G * W C * S C)*(W C * both G * W C * S C) = 1 := by
  have other : (C*G)*(C*G)=1 := by
    calc
      _ = C*(G*C*(G*C))*C := by simp only [mul_assoc,cc,mul_one]
      _ = 1 := by rw [law,mul_one,cc]
  rw [W,both,S,mul,mul,mul,mul,← one]
  have e : C*G*C*C = C*G := by rw [mul_assoc (C*G),cc,mul_one]
  simp only [zero_mul,mul_zero,one_mul,mul_one,add_zero,AddCommMonoid.zero_add,
    Ring.mul_neg,Ring.neg_mul,e,law,other]
  congr 1 <;> grind

theorem high (h M C T : A) (hh : h+h=1) (cc : C*C=1)
    (odd : C*M*C = -M) (law : (1+M+T)*C*((1+M+T)*C)=1) :
    let R := live (PM h M) (QM h M) (center C T)
    (R*S C)*(R*S C)=1 := by
  have e : M*C = -(C*M) := by
    have a := congrArg (fun x => C*x) odd
    simp only [← mul_assoc,cc,one_mul,Ring.mul_neg] at a
    exact a
  apply involution _ _ _ _ (nil h M).1 (nil h M).2 (switched h M C hh e)
  rw [asCenter _ _ _ _ hh cc odd]
  exact diagonal_inv _ _ cc law

theorem low (M : A) : lower M * J * (lower M * J) = 1 := by
  rw [lower,J,mul,mul,← one]
  congr 1 <;> grind

theorem change (h M : A) (hh : h+h=1) :
    U * lower M * D h = 1 + PM h M ∧ U * (X*lower M*X) * D h = 1 + QM h M := by
  constructor
  · rw [U,lower,D,mul,mul,← one,PM,add]
    congr 1 <;> simp only [one_mul,mul_one,mul_zero,
      AddCommMonoid.zero_add,right_distrib,Ring.mul_neg,Ring.neg_mul] <;> grind
  · have e : X*lower M*X = upper M := by
      rw [X,lower,upper,mul,mul];congr 1 <;> grind
    rw [e,U,upper,D,mul,mul,← one,QM,add]
    congr 1 <;> simp only [one_mul,mul_one,mul_zero,
      AddCommMonoid.zero_add,add_zero,right_distrib,Ring.mul_neg,Ring.neg_mul] <;> grind

theorem execute (h M C T : A) (hh : h+h=1) (cc : C*C=1)
    (odd : C*M*C = -M) :
    let R := live (PM h M) (QM h M) (center C T)
    W C * U * lower M * D h * R * U * X * lower M * X * D h * W C = both (1+M+T) := by
  dsimp only
  have e := change h M hh
  have p := recover (PM h M) (QM h M) (center C T) (nil _ _).1 (nil _ _).2
  rw [asCenter _ _ _ _ hh cc odd,← e.1,← e.2] at p
  apply Eq.trans (b:=W C * (W C * both (1+M+T) * W C) * W C)
  · rw [← p]
    simp only [mul_assoc]
  · rw [← mul_assoc,← mul_assoc,unit _ cc,one_mul,mul_assoc,unit _ cc,mul_one]

#print axioms execute
#print axioms low
#print axioms high
end Merge.Block

namespace Merge
open Lean.Grind Lean.Grind.Semiring Graph
variable {K X : Type} [Ring K] {r s : X → X → Prop} {a b : Op K X}


def On (r : X → X → Prop) (a : Op K X) :=
  ∀ f y, (∀ x, r x y → f x = 0) → a.app f y = 0

theorem On.zero : On r (0 : Op K X) := fun f y _ => Op.zero_apply f y
theorem On.add (h : On r a) (g : On r b) : On r (a+b) := by
  intro f y u; rw [Op.add_apply,h f y u,g f y u,add_zero]
theorem On.sub (h : On r a) (g : On r b) : On r (a-b) := by
  intro f y u; rw [Op.sub_apply,h f y u,g f y u,AddCommGroup.sub_self]
theorem On.weaken (h : On r a) (u : ∀ x y, r x y → s x y) : On s a :=
  fun f y g => h f y (fun x e => g x (u x y e))
theorem On.mul {q : X → X → Prop} (h : On r a) (g : On s b)
    (u : ∀ x y z, s x y → r y z → q x z) : On q (a*b) :=
  fun f z e => h _ z (fun y v => g f y (fun x w => e x (u x y z w v)))

def sign (p : X → Bool) : Op K X where
  app f x := if p x then -f x else f x
  linear _ _ _ := by split <;> grind

theorem sign_sq (p : X → Bool) : (sign p : Op K X) * sign p = 1 := by
  apply Op.point; intro f y
  simp only [Op.mul_apply,sign,Op.one_apply]; split <;> grind

theorem On.twist (h : On r a) (p : X → Bool) : On r (sign p*a*sign p) := by
  intro f y g
  have e := h ((sign p).app f) y (by
    intro x u; simp only [sign,g x u]; split <;> grind)
  change (if p y then -a.app ((sign p).app f) y else a.app ((sign p).app f) y) = 0
  rw [e]; split <;> grind


structure Read (X : Type) where
  w : X → Nat
  ones : X → Nat
  dist : X → X → Nat
  triangle : ∀ x y z, dist x z ≤ dist x y + dist y z
  self : ∀ x, dist x x = 0

namespace Read
variable (l : Read X) (t : Nat)
def step (x y : X) := l.ones x < l.ones y ∧ l.w x + t ≤ l.w y ∧ l.w x + l.dist x y ≤ l.w y

theorem compose {d e : Nat} {x y z : X} (u : l.step d x y) (v : l.step e y z) :
    l.step (d+e) x z := by
  have h := l.triangle x y z
  unfold step at *; omega

def low (x y : X) := l.step t x y ∧ l.w y < l.w x + 2*t

theorem weaken {u : Nat} (h : t ≤ u) {x y : X} (e : l.step u x y) : l.step t x y :=
  ⟨e.1,Nat.le_trans (Nat.add_le_add_left h _) e.2.1,e.2.2⟩

def grade : Grade (Op K X) where
  valid := On (l.step t)
  first := On (l.low t)
  high := On (l.step (2*t))
  zeroLow := On.zero
  zeroHigh := On.zero
  lowAdd _ _ := On.add
  highAdd _ _ := On.add
  combine _ _ h g := (h.weaken (fun _ _ i => i.1)).add
    (g.weaken (fun _ _ i => l.weaken t (by omega) i))
  times _ _ h g := h.mul g fun _ _ _ u v => l.weaken _ (by omega) (l.compose u v)

def strip (a : Op K X) : Op K X where
  app f y := a.app (fun x => if l.w y < l.w x + 2*t then f x else 0) y
  linear f g y := by
    rw [← a.linear]
    congr 2; funext x; split <;> simp [add_zero]

def parts (a : Op K X) : Parts (Op K X) := ⟨l.strip t a,a-l.strip t a⟩

theorem split_ok (h : On (l.step t) a) : Good (l.grade t) (l.parts t a) := by
  constructor
  · intro f y g
    apply h _ y
    intro x e; split
    · exact g _ ⟨e,by assumption⟩
    · rfl
  · intro f y g
    let z := fun x => if l.w y < l.w x+2*t then f x else 0
    let d := fun x => if l.w y < l.w x+2*t then 0 else f x
    have r : f = fun x => z x + d x := by
      funext x; dsimp [z,d]; split <;> grind
    have e := h d y (by
      intro x i; dsimp [d]; split
      · rfl
      · exact g x ⟨i.1,by omega,i.2.2⟩)
    change a.app f y - a.app z y = 0
    rw [r,a.linear,e,add_zero,AddCommGroup.sub_self]

theorem odd (p : X → Bool) (h : On (l.step t) a)
    (law : (1+a)*sign p*((1+a)*sign p)=1) :
    sign p * (l.parts t a).lo * sign p = -(l.parts t a).lo := by
  apply odd_low (sign p) a (sign_sq _) law (l.strip t)
  · intro c d; rfl
  · apply Op.point; intro f y
    simp only [strip,Op.mul_apply,sign]
    have e : (fun x => if l.w y < l.w x+2*t then (if p x then -f x else f x) else 0) =
        (fun x => if p x then -(if l.w y < l.w x+2*t then f x else 0) else
          (if l.w y < l.w x+2*t then f x else 0)) := by
      funext x; split <;> split <;> grind
    rw [e]
  · have k : On (l.step (2*t)) (a*(sign p*a*sign p)) :=
      (l.grade t).times _ _ h (h.twist p)
    apply Op.point; intro f y
    rw [Op.zero_apply]
    apply k _ y
    intro x e
    simp [Nat.not_lt.mpr e.2.1]

#print axioms odd
end Read
end Merge

namespace Merge.Bit
open Lean.Grind Lean.Grind.Semiring Graph Block
variable {K I : Type} [Ring K]

abbrev Row (K I : Type) [Ring K] := Op K (Bool × I)

def pair (a b c d : Op K I) : Row K I where
  app f y := if y.1 then c.app (fun x => f (false,x)) y.2 + d.app (fun x => f (true,x)) y.2
    else a.app (fun x => f (false,x)) y.2 + b.app (fun x => f (true,x)) y.2
  linear _ _ _ := by split <;> simp only [Op.linear] <;> grind


def Acts (u : B (Op K I)) (a : Row K I) :=
  ∀ f z i y, (u.app f i).app z y = a.app (fun p => (f p.1).app z p.2) (i,y)

variable {u v : B (Op K I)} {a b : Row K I}

theorem block (a b c d : Op K I) : Acts (mat a b c d) (pair a b c d) := by
  intro f z i y
  cases i <;> rfl

theorem Acts.one : Acts (1 : B (Op K I)) 1 := by
  intro f z i y; simp

theorem Acts.add (h : Acts u a) (g : Acts v b) : Acts (u+v) (a+b) := by
  intro f z i y; unfold Acts at h g; simp only [Op.add_apply,h,g]

theorem Acts.sub (h : Acts u a) (g : Acts v b) : Acts (u-v) (a-b) := by
  intro f z i y; unfold Acts at h g; simp only [Op.sub_apply,h,g]

theorem Acts.mul (h : Acts u a) (g : Acts v b) : Acts (u*v) (a*b) := by
  intro f z i y; unfold Acts at h g; simp only [Op.mul_apply,h,g]

theorem Acts.unique (h : Acts u a) (g : Acts u b) : a = b := by
  apply Op.point; intro f p
  let j : Bool → Op K I := fun i =>
    ⟨fun z y => f (i,y)*z y,fun _ _ _ => left_distrib ..⟩
  have r := (h j (fun _ => 1) p.1 p.2).symm.trans (g j (fun _ => 1) p.1 p.2)
  simpa [j,mul_one] using r

theorem Acts.reverses (h : Acts u a) (g : Acts v b) (e : u*v*(u*v)=1) : a*b*(a*b)=1 := by
  have t := (h.mul g).mul (h.mul g)
  rw [e] at t
  exact t.unique Acts.one

def plus (m t c : Op K I) (k : K) : Row K I :=
  let r := m * Op.scalar k
  positiveCenter (pair r r (-r) (-r)) (pair r (-r) r (-r)) (pair t 0 0 (c*t*c))

theorem high (m t c : Op K I) (k : K) :
    Acts (positiveCenter (PM (Op.scalar k) m) (QM (Op.scalar k) m) (center c t)) (plus m t c k) :=
  ((Acts.one.sub (block _ _ _ _)).mul ((block _ _ _ _).sub ((block _ _ _ _).mul (block _ _ _ _)))).mul
    (Acts.one.sub (block _ _ _ _))

def raise (p : I → Bool) (x : Bool × I) := x.1 ^^ p x.2

theorem parity (p : I → Bool) :
    Acts (S (sign p : Op K I)) (sign (raise p)) := by
  intro f z i y
  cases i <;> simp [S,mat,sign,raise,zero_mul,add_zero,
    AddCommMonoid.zero_add,Ring.neg_mul]
  all_goals split <;> grind

theorem bottom : Acts (J : B (Op K I)) (sign Prod.fst) := by
  intro f z i y
  cases i <;> simp [J,mat,sign,zero_mul,one_mul,add_zero,AddCommMonoid.zero_add,Ring.neg_mul]

def down (m : Op K I) := pair 0 0 m 0

theorem low (m : Op K I) : Acts (lower m) (1+down m) := by
  intro f z i y
  cases i <;> simp [lower,mat,down,pair,zero_mul,one_mul,add_zero,AddCommMonoid.zero_add,add_comm]

#print axioms high
#print axioms parity
end Merge.Bit

namespace Merge
open Lean.Grind Lean.Grind.Semiring Graph Bit
variable {K X : Type} [Ring K] {a b c d : Op K X}


def Cross (a : Op K X) := ∀ ⦃Y : Type⦄ (u : Op K Y) (f : X → Y → K) x y,
  a.app (fun i => u.app (f i) y) x = u.app (fun j => a.app (fun i => f i j) x) y

namespace Cross
theorem zero : Cross (0 : Op K X) := by
  intro Y u f x y; simp [Op.app_zero]
theorem one : Cross (1 : Op K X) := by
  intro Y u f x y; simp
theorem add (h : Cross a) (g : Cross b) : Cross (a+b) := by
  intro Y u f x y; simp only [Op.add_apply,h u f,g u f,Op.linear]
theorem mul (h : Cross a) (g : Cross b) : Cross (a*b) := by
  intro Y u f x y
  rw [Op.mul_apply,funext (fun i => g u f i y)]
  exact h u (fun i j => b.app (fun z => f z j) i) x y
theorem neg (h : Cross a) : Cross (-a) := by
  intro Y u f x y
  have r := u.linear (fun j => a.app (fun i => f i j) x)
    (fun j => -a.app (fun i => f i j) x) y
  simp only [Op.neg_apply,h u f]
  simp only [AddCommGroup.add_neg_cancel,Op.app_zero] at r
  grind
theorem sub (h : Cross a) (g : Cross b) : Cross (a-b) := by
  rw [Ring.sub_eq_add_neg]; exact h.add g.neg
theorem half {k : K} (e : k+k=1) : Cross (Op.scalar k : Op K X) := by
  intro Y u f x y
  exact congrArg (fun v => Op.app v (f x) y) (Block.central (Op.half e) u)
theorem pair (h : Cross a) (g : Cross b) (j : Cross c) (k : Cross d) :
    Cross (Bit.pair a b c d) := by
  intro Y u f x y
  cases x with
  | mk i x =>
    cases i <;> simp [Bit.pair,Op.linear,h u (fun i => f (false,i)),g u (fun i => f (true,i)),
      j u (fun i => f (false,i)),k u (fun i => f (true,i))]
theorem parity (p : X → Bool) : Cross (sign p : Op K X) := by
  intro Y u f x y
  by_cases s : p x
  · simpa [sign,s] using (one (K:=K) (X:=X)).neg u f x y
  · simp [sign,s]
theorem strip (h : Cross a) (l : Read X) (t : Nat) : Cross (l.strip t a) := by
  intro Y u f x y
  let g := fun i j => if l.w x < l.w i+2*t then f i j else 0
  have e : (fun i => if l.w x < l.w i+2*t then u.app (f i) y else 0) =
      fun i => u.app (g i) y := by
    funext i; by_cases r : l.w x < l.w i+2*t <;> simp [g,r,Op.app_zero]
  simpa only [Read.strip,e] using h u g x y
theorem plus (h : Cross a) (g : Cross b) (p : X → Bool) {k : K} (e : k+k=1) :
    Cross (Bit.plus a b (sign p) k) := by
  have z := h.mul (half e)
  have m := z.pair z z.neg z.neg
  have n := z.pair z.neg z z.neg
  have r := g.pair zero zero (((parity p).mul g).mul (parity p))
  exact ((one.sub m).mul (r.sub (m.mul n))).mul (one.sub n)
end Cross
end Merge

#print axioms Merge.Cross.plus

namespace Merge
structure Pack (X : Type) where
  bits : Nat
  put : X → Nat
  get : Nat → X
  bound : ∀ x, put x < 2^bits
  left : ∀ x, get (put x) = x
  right : ∀ i, i < 2^bits → put (get i) = i

def Pack.bit : Pack Bool where
  bits := 1
  put := Bool.toNat
  get i := decide (i=1)
  bound x := by cases x <;> decide
  left x := by cases x <;> rfl
  right i h := by
    have : i=0 ∨ i=1 := by omega
    rcases this with rfl|rfl <;> rfl

def Pack.pair {X Y : Type} (a : Pack X) (b : Pack Y) : Pack (X × Y) where
  bits := a.bits + b.bits
  put z := a.put z.1 * 2^b.bits + b.put z.2
  get i := (a.get (i / 2^b.bits),b.get (i % 2^b.bits))
  bound z := by rw [Nat.pow_add]; exact Port.below (a.bound _) (b.bound _)
  left z := by rw [Port.div_at _ (b.bound _),Port.mod_at _ (b.bound _),a.left,b.left]
  right i h := by
    have p : 0 < 2^b.bits := Nat.pow_pos (by decide)
    rw [Nat.pow_add] at h
    simp only [a.right _ ((Nat.div_lt_iff_lt_mul p).mpr h),b.right _ (Nat.mod_lt i p)]
    rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]


def Pack.double {X : Type} (a : Pack X) : Pack (X × X) where
  bits := a.bits+a.bits
  put x := (a.pair a).put x.swap
  get i := ((a.pair a).get i).swap
  bound x := (a.pair a).bound x.swap
  left x := by rw [(a.pair a).left]; rfl
  right i h := by simp only [Prod.swap_swap]; exact (a.pair a).right i h

#print axioms Pack.pair
#print axioms Pack.double
end Merge

namespace Merge.Pack
open Lean.Grind Lean.Grind.Semiring Graph
variable {K X : Type} [Ring K] (w : Pack X) (a : Op K X)

def entry (i : Nat) (y : X) := a.app (fun x => if w.put x = i then 1 else 0) y

def row (f : X → K) (y : X) : Nat → K
  | 0 => 0
  | n+1 => row f y n + w.entry a n y * f (w.get n)

theorem eval (h : Cross a) (f : X → K) (y : X) : w.row a f y (2^w.bits) = a.app f y := by
  have partial_sum (n : Nat) :
      w.row a f y n = a.app (fun x => if w.put x < n then f x else 0) y := by
    induction n with
    | zero => simp [row,Op.app_zero]
    | succ n ih =>
      let r : Op K Unit := ⟨fun g _ => g () * f (w.get n),fun _ _ _ => right_distrib ..⟩
      have e := h r (fun x _ => if w.put x = n then 1 else 0) y ()
      simp only [r] at e
      rw [row,ih,entry,← e,← a.linear]
      congr 2; funext x
      by_cases t : w.put x = n
      · subst n; simp [w.left,one_mul,AddCommMonoid.zero_add]
      · simp [t,zero_mul,add_zero,show w.put x < n+1 ↔ w.put x < n by omega]
  simpa [w.bound] using partial_sum (2^w.bits)

theorem nonzero {r : X → X → Prop} (h : On r a) {i : Nat} {y : X}
    (e : w.entry a i y ≠ 0) : r (w.get i) y := by
  apply Classical.byContradiction
  intro u
  apply e
  apply h _ y
  intro x v
  split
  · subst i; rw [w.left] at u; exact False.elim (u v)
  · rfl

#print axioms eval
#print axioms nonzero
end Merge.Pack

namespace Merge
open Lean.Grind Lean.Grind.Semiring Graph Bit
variable {K X : Type} [Ring K] {r : X → X → Prop} {a b c d : Op K X}

theorem On.neg (h : On r a) : On r (-a) := by
  intro f y e; rw [Op.neg_apply,h f y e]; grind

theorem On.scale (h : On r a) (k : K) : On r (a * Op.scalar k) := by
  intro f y e; apply h _ y
  intro x g; rw [Op.scalar_apply,e x g,mul_zero]

theorem On.pair (ha : On r a) (hb : On r b) (hc : On r c) (hd : On r d) :
    On (fun x y => r x.2 y.2) (Bit.pair a b c d) := by
  intro f y e
  have p := fun (i : Bool) x t => e (i,x) t
  simp [Bit.pair,ha _ _ (p false),hb _ _ (p true),hc _ _ (p false),hd _ _ (p true),add_zero]

namespace Read
variable (l : Read X) (t : Nat)

def retain : Read (Bool × X) :=
  ⟨fun x => l.w x.2,fun x => l.ones x.2,fun x y => l.dist x.2 y.2,
    fun x y z => l.triangle x.2 y.2 z.2,fun x => l.self x.2⟩

def reset : Read (Bool × X) :=
  { l.retain with w := fun x => if x.1 then 2*t else 0 }

theorem lower (h : On (l.low t) a) : On ((l.reset t).step (2*t)) (down a) := by
  intro f y e
  cases y with
  | mk i y =>
    cases i <;> simp [down,Bit.pair,add_zero]
    apply h _ y
    intro x u
    apply e (false,x)
    rcases u with ⟨⟨p,q,r⟩,s⟩
    simp only [step,reset,retain,Bool.false_eq_true,ite_false,ite_true]
    omega

theorem center (h : On (l.step t) a) (g : On (l.step t) b)
    (f : On (l.step (2*t)) c) : On (l.step (2*t)) (positiveCenter a b c) := by
  have e := f.sub (h.mul g (fun _ _ _ u v => l.weaken _ (by omega) (l.compose u v)))
  have left := e.sub (h.mul e (fun _ _ _ u v => l.weaken _ (by omega) (l.compose u v)))
  have both := left.sub (left.mul g (fun _ _ _ u v => l.weaken _ (by omega) (l.compose u v)))
  unfold positiveCenter
  rw [Ring.sub_eq_add_neg (1 : Op K X),right_distrib,one_mul,Ring.neg_mul,
    ← Ring.sub_eq_add_neg, Ring.sub_eq_add_neg (1 : Op K X),left_distrib,mul_one,
    Ring.mul_neg,← Ring.sub_eq_add_neg]
  exact both

theorem upper (h : On (l.low t) a) (g : On (l.step (2*t)) b) (k : K) (p : X → Bool) :
    On (l.retain.step (2*t)) (plus a b (sign p) k) := by
  have e := (h.weaken (s := l.step t) (fun _ _ i => i.1)).scale k
  exact l.retain.center t (e.pair e e.neg e.neg) (e.pair e.neg e e.neg)
    (g.pair On.zero On.zero (g.twist p))

def ok (p : X → Bool) (a : Op K X) :=
  On (l.step t) a ∧ Cross a ∧ (1+a)*sign p*((1+a)*sign p)=1


theorem merge {p : X → Bool} (u : l.ok t p a) {k : K} (half : k+k=1) :
    let z := l.parts t a
    (l.reset t).ok (2*t) Prod.fst (down z.lo) ∧
      l.retain.ok (2*t) (raise p) (plus z.lo z.hi (sign p) k) := by
  have e := l.split_ok t u.1
  have r := l.odd t p u.1 u.2.2
  have m := u.2.1.strip l t
  refine ⟨⟨l.lower t e.1,Cross.zero.pair Cross.zero m Cross.zero,(Bit.low _).reverses bottom (Block.low _)⟩,
    l.upper t e.1 e.2 k p,m.plus (u.2.1.sub m) p half,?_⟩
  apply (Acts.one.add (Bit.high _ _ _ k)).reverses (parity _)
  apply Block.high _ _ _ _ (Op.half half) (sign_sq _) r
  have eq : 1+(l.parts t a).lo+(l.parts t a).hi = 1+a := by unfold parts; simp only; grind
  rw [eq]; exact u.2.2

def leaf : Read Bool :=
  ⟨Bool.toNat,Bool.toNat,fun x y => if x=y then 0 else 1,by intros; grind,by simp⟩

theorem seed : leaf.ok 1 id (Block.lower 1 - 1 : Op K Bool) := by
  constructor
  · intro f y e
    have z : leaf.step 1 false true := by unfold step; decide
    cases y <;> simp [Block.lower,Block.mat,zero_mul,one_mul,add_zero,
      AddCommGroup.sub_self]
    rw [e false z]; grind
  · constructor
    · intro Y u f x y
      cases x <;> simp [Block.lower,Block.mat,zero_mul,one_mul,add_zero,
        AddCommGroup.sub_self,Op.app_zero,show ∀ a b : K, a+b-b=a by intros; grind]
    have r : 1+(Block.lower 1 - 1 : Op K Bool)=Block.lower 1 := by grind
    have j : (sign id : Op K Bool) = Block.J := by
      apply Op.point; intro f y
      cases y <;> simp [sign,Block.J,Block.mat,zero_mul,one_mul,add_zero,
        AddCommMonoid.zero_add,Ring.neg_mul]
    rw [r,j]; exact Block.low _

#print axioms merge
#print axioms seed
end Read
end Merge

namespace Merge
open Lean.Grind Lean.Grind.Semiring Graph
variable {K X Y : Type} [Ring K] {a c : Op K X} {b d : Op K Y}

def prod (a : Op K X) (b : Op K Y) : Op K (X × Y) where
  app f p := a.app (fun x => b.app (fun y => f (x,y)) p.2) p.1
  linear _ _ _ := by simp only [Op.linear]

theorem prod_mul (h : Cross b) : prod a b * prod c d = prod (a*c) (b*d) := by
  apply Op.point; intro f p
  simp only [Op.mul_apply,prod]
  congr 1; funext x
  exact h c (fun y i => d.app (fun j => f (i,j)) y) p.2 x

theorem Cross.prod (h : Cross a) (g : Cross b) : Cross (Merge.prod a b) := by
  intro Z u f x z
  simp only [Merge.prod]
  have e i := g u (fun j => f (i,j)) x.2 z
  rw [funext e]
  exact h u _ x.1 z

def parity (p : X → Bool) (q : Y → Bool) (z : X × Y) := p z.1 ^^ q z.2
theorem prod_sign (p : X → Bool) (q : Y → Bool) :
    prod (sign p : Op K X) (sign q) = sign (parity p q) := by
  apply Op.point; intro f z
  cases e : p z.1 <;> cases g : q z.2 <;> simp [prod,sign,parity,e,g] <;> grind

namespace Read
variable (l : Read X) (r : Read Y) (t : Nat)
def join : Read (X × Y) where
  w z := l.w z.1 + r.w z.2
  ones z := l.ones z.1 + r.ones z.2
  dist x y := l.dist x.1 y.1 + r.dist x.2 y.2
  triangle x y z := by
    have := l.triangle x.1 y.1 z.1
    have := r.triangle x.2 y.2 z.2
    omega
  self x := by rw [l.self,r.self]

theorem children {p : X → Bool} {q : Y → Bool} (u : l.ok t p a) (v : r.ok t q b) :
    (l.join r).ok t (parity p q) (prod (1+a) (1+b)-1) := by
  have g := Cross.one.add v.2.1
  refine ⟨?_,((Cross.one.add u.2.1).prod g).sub Cross.one,?_⟩
  · intro f y h
    have e (i : X) (j : Y) (m : l.step t i y.1) (n : r.step t j y.2) : f (i,j) = 0 := by
      apply h; simp only [join,step] at *; omega
    have s : b.app (fun j => f (y.1,j)) y.2 = 0 := by
      apply v.1
      intro j n
      apply h; simp only [join,step,l.self] at *; omega
    have k : a.app (fun i => f (i,y.2)+b.app (fun j => f (i,j)) y.2) y.1 = 0 := by
      apply u.1
      intro i m
      rw [v.1 _ _ (fun j => e i j m),add_zero]
      apply h; simp only [join,step,r.self] at *; omega
    simp only [Op.sub_apply,prod,Op.one_apply,Op.add_apply,k,s,add_zero,AddCommGroup.sub_self]
  · rw [show 1+(prod (1+a) (1+b)-1)=prod (1+a) (1+b) by grind,← prod_sign,prod_mul g,
      prod_mul (g.mul (Cross.parity q)),u.2.2,v.2.2]
    apply Op.point; intro f z; simp [prod]

#print axioms children
end Read
end Merge





namespace PhaseClock

variable {A : Type} [Zero A] [Add A] [Neg A]

structure Laws (A : Type) [Zero A] [Add A] [Neg A] : Prop where
  assoc : ∀ x y z : A, (x + y) + z = x + (y + z)
  comm : ∀ x y : A, x + y = y + x
  rightZero : ∀ x : A, x + 0 = x
  rightNeg : ∀ x : A, x + -x = 0
  negAdd : ∀ x y : A, -(x + y) = -x + -y
  negNeg : ∀ x : A, -(-x) = x
  negZero : -(0 : A) = 0

theorem Laws.leftZero (L : Laws A) (x : A) : 0 + x = x := by
  rw [L.comm, L.rightZero]

theorem Laws.exchange (L : Laws A) (a b c d : A) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [L.assoc, ← L.assoc b c d, L.comm b c, L.assoc c b d, L.assoc]

abbrev Votes (A : Type) := Nat → Bool → A → A

def signed (i : Int) (x : A) : A := if 0 < i then x else if i < 0 then -x else 0

def potential (b l : Int) (x : A) : A :=
  if b = 0 then -signed l x else signed b x


def finish (V : Votes A) (t : Nat) (b l : Int) (x : A) : A :=
  if b = 0 then (V t true x + -V t false x) + signed l x else 0


def clock (V : Votes A) : Nat → Nat → Int → Int → A → A
  | 0, _, _, _, _ => 0
  | n+1, t, b, l, x =>
    (clock V n (t+1) (b+1) 1 (V t true x) +
     clock V n (t+1) (b-1) (-1) (V t false x)) + finish V t b l x

theorem localStep (L : Laws A) (V : Votes A) (t : Nat) (b l : Int) (x : A)
    (splitV : V t true x + V t false x = x) :
    finish V t b l x + potential b l x =
      potential (b+1) 1 (V t true x) + potential (b-1) (-1) (V t false x) := by
  by_cases hz : b = 0
  · subst b
    simp [finish, potential, signed, L.assoc, L.rightNeg, L.rightZero]
  by_cases hp : 0 < b
  · by_cases h : b = 1
    · subst b
      simp [finish, potential, signed, L.leftZero, L.negNeg, splitV]
    · have a : potential (b+1) 1 (V t true x) = V t true x := by
        simp [potential, signed, show b+1 ≠ 0 by omega, show 0 < b+1 by omega]
      have c : potential (b-1) (-1) (V t false x) = V t false x := by
        simp [potential, signed, show b-1 ≠ 0 by omega, show 1 < b by omega]
      rw [a, c, splitV]
      simp [finish, potential, signed, hz, hp, L.leftZero]
  · have hn : b < 0 := by omega
    by_cases h : b = -1
    · subst b
      simp [finish, potential, signed, L.leftZero]
      rw [← L.negAdd, splitV]
    · have a : potential (b+1) 1 (V t true x) = -V t true x := by
        simp [potential, signed, show b+1 ≠ 0 by omega, show ¬0 < b+1 by omega,
          show b+1 < 0 by omega]
      have c : potential (b-1) (-1) (V t false x) = -V t false x := by
        simp [potential, signed, show b-1 ≠ 0 by omega, show ¬1 < b by omega,
          show b-1 < 0 by omega]
      rw [a, c, ← L.negAdd, splitV]
      simp [finish, potential, signed, hz, hp, hn, L.leftZero]

def orient (τ : Bool) (b : Int) : Int := if τ then b else -b

def act (τ : Bool) (x : A) : A := if τ then x else -x

def spent (τ σ : Bool) (k : Nat) : Nat := if τ = σ then k else k+1


structure Sector (V : Votes A) (τ : Bool) (H q : Nat) where
  Good : Nat → A → Prop
  step : ∀ {t k x}, t < q → Good k x → ∀ σ, Good (spent τ σ k) (V t σ x)
  kill : ∀ {k x}, H < k → Good k x → x = 0

def Split (V : Votes A) (q : Nat) := ∀ t, t < q → ∀ x, V t true x + V t false x = x

theorem actAdd (L : Laws A) (τ : Bool) (x y : A) :
    act τ (x+y) = act τ x + act τ y := by cases τ <;> simp [act, L.negAdd]

theorem account (L : Laws A) {V : Votes A} {τ : Bool} {H q : Nat}
    (S : Sector V τ H q) (splitV : Split V q) (n t : Nat) (b l : Int) (k : Nat) (x : A)
    (endAt : t+n ≤ q) (good : S.Good k x)
    (room : 2*(H:Int) < (n:Int) + orient τ b + 2*(k:Int)) :
    clock V n t b l x + potential b l x = act τ x := by
  induction n generalizing t b l k x with
  | zero =>
    rw [clock, L.leftZero]
    by_cases over : H < k
    · rw [S.kill over good]
      simp [potential, signed, act, L.negZero]
    · cases τ with
      | false =>
        simp [orient] at room
        have hn : b < 0 := by omega
        simp [potential, signed, act, hn, show b ≠ 0 by omega, show ¬0 < b by omega]
      | true =>
        simp [orient] at room
        have hp : 0 < b := by omega
        simp [potential, signed, act, hp, show b ≠ 0 by omega]
  | succ n ih =>
    have tick : t < q := by omega
    have ending : t+1+n ≤ q := by omega
    have pos := ih (t+1) (b+1) 1 _ _ ending (S.step tick good true)
      (by cases τ <;> simp [orient, spent] at room ⊢ <;> omega)
    have neg := ih (t+1) (b-1) (-1) _ _ ending (S.step tick good false)
      (by cases τ <;> simp [orient, spent] at room ⊢ <;> omega)
    rw [clock, L.assoc, localStep L V t b l x (splitV t tick x), L.exchange,
      pos, neg, ← actAdd L, splitV t tick x]

theorem oneRequest (L : Laws A) {V : Votes A} {τ : Bool} {H q : Nat}
    (S : Sector V τ H q) (splitV : Split V q) (n t : Nat) (x : A)
    (endAt : t+n ≤ q) (good : S.Good 0 x) (long : 2*H < n) :
    clock V n t 0 0 x = act τ x := by
  have h := account L S splitV n t 0 0 0 x endAt good
    (by cases τ <;> simp [orient] <;> omega)
  simpa [potential, signed, L.negZero, L.rightZero] using h

#print axioms localStep
#print axioms account
#print axioms oneRequest



def run (V : Votes A) (G : Nat → Nat → A → A) : Nat → Nat → Int → Int → A → A
  | 0, _, _, _, _ => 0
  | n+1, t, b, l, x =>
    (run V G n (t+1) (b+1) 1 (V t true x) +
     run V G n (t+1) (b-1) (-1) (V t false x)) + G (t+1) n (finish V t b l x)

def Additive (f : A → A) := ∀ a b, f (a+b) = f a + f b




def Tail {V : Votes A} {τ : Bool} {H q : Nat} (S : Sector V τ H q)
    (B : Nat) (G : Nat → Nat → A → A) (F : A → A) :=
  ∀ {t n k x}, t+(n+1) ≤ q → S.Good k x → k ≤ H → B + 2*(H-k) ≤ n →
    ∀ l, G (t+1) n (finish V t 0 l x) = F (finish V t 0 l x)

theorem pullTail (L : Laws A) {V : Votes A} {τ : Bool} {H q B : Nat}
    {G : Nat → Nat → A → A} {F : A → A}
    (S : Sector V τ H q) (tail : Tail S B G F)
    (G0 : ∀ t n, t+n ≤ q → G t n 0 = 0) (F0 : F 0 = 0) (Fa : Additive F)
    (n t : Nat) (b l : Int) (k : Nat) (x : A)
    (endAt : t+n ≤ q) (good : S.Good k x)
    (room : (B:Int) + 2*(H:Int) < (n:Int) + orient τ b + 2*(k:Int)) :
    run V G n t b l x = F (clock V n t b l x) := by
  induction n generalizing t b l k x with
  | zero => rw [run, clock, F0]
  | succ n ih =>
    have tick : t < q := by omega
    have ending : t+1+n ≤ q := by omega
    have pos := ih (t+1) (b+1) 1 _ _ ending (S.step tick good true)
      (by cases τ <;> simp [orient, spent] at room ⊢ <;> omega)
    have neg := ih (t+1) (b-1) (-1) _ _ ending (S.step tick good false)
      (by cases τ <;> simp [orient, spent] at room ⊢ <;> omega)
    rw [run, clock, pos, neg, Fa, Fa]
    by_cases bz : b = 0
    · subst b
      by_cases over : H < k
      · have v0 (σ : Bool) : V t σ x = 0 :=
          S.kill (by unfold spent; split <;> omega) (S.step tick good σ)
        have x0 := S.kill over good
        have dead : finish V t 0 l x = 0 := by
          rw [finish, v0, v0, x0]
          simp [signed, L.negZero, L.rightZero]
        rw [dead, G0 _ _ ending, F0]
      · have ok : B + 2*(H-k) ≤ n := by
          cases τ <;> simp [orient] at room <;> omega
        rw [tail endAt good (by omega) ok l]
    · simp only [finish, bz, ↓reduceIte, G0 _ _ ending, F0]

theorem deadline (L : Laws A) {V : Votes A} {τ : Bool} {H q B : Nat}
    {G : Nat → Nat → A → A} {F : A → A}
    (S : Sector V τ H q) (splitV : Split V q) (tail : Tail S B G F)
    (G0 : ∀ t n, t+n ≤ q → G t n 0 = 0) (F0 : F 0 = 0) (Fa : Additive F)
    (n t : Nat) (x : A) (endAt : t+n ≤ q) (good : S.Good 0 x)
    (long : B + 2*H < n) :
    run V G n t 0 0 x = F (act τ x) := by
  rw [pullTail L S tail G0 F0 Fa n t 0 0 0 x endAt good
      (by cases τ <;> simp [orient] <;> omega),
    oneRequest L S splitV n t x endAt good (by omega)]

#print axioms pullTail
#print axioms deadline


theorem signedAdd (L : Laws A) (l : Int) (x y : A) :
    signed l (x+y) = signed l x + signed l y := by
  unfold signed
  split
  · rfl
  · split
    · exact L.negAdd x y
    · exact (L.rightZero 0).symm

theorem finishAdd (L : Laws A) {V : Votes A} (t : Nat) (b l : Int)
    (Va : ∀ σ, Additive (V t σ)) (x y : A) :
    finish V t b l (x+y) = finish V t b l x + finish V t b l y := by
  by_cases bz : b = 0
  · simp only [finish, bz, ↓reduceIte, Va true x y, Va false x y, L.negAdd, signedAdd L]
    rw [L.exchange (V t true x) (V t true y), L.exchange (_ + -V t false x)]
  · simp [finish, bz, L.rightZero]

theorem runAdd (L : Laws A) {V : Votes A} {G : Nat → Nat → A → A} {q : Nat}
    (Va : ∀ t, t < q → ∀ σ, Additive (V t σ)) (Ga : ∀ t n, t+n ≤ q → Additive (G t n))
    (n t : Nat) (b l : Int) (endAt : t+n ≤ q) :
    Additive (run V G n t b l) := by
  induction n generalizing t b l with
  | zero => intro x y; simp [run, L.rightZero]
  | succ n ih =>
    intro x y
    have tick : t < q := by omega
    have ending : t+1+n ≤ q := by omega
    simp only [run, Va t tick true x y, Va t tick false x y,
      finishAdd L t b l (Va t tick) x y,
      ih (t+1) (b+1) 1 ending _ _, ih (t+1) (b-1) (-1) ending _ _, Ga (t+1) n ending _ _]
    rw [L.exchange (run _ _ _ _ _ 1 _) (run _ _ _ _ _ 1 _),
      L.exchange (_ + run _ _ _ _ _ (-1) _)]



theorem bothSectors (L : Laws A) {V : Votes A} {H q B : Nat}
    {G : Nat → Nat → A → A} {F : A → A}
    (P : Sector V true H q) (M : Sector V false H q)
    (splitV : Split V q) (tp : Tail P B G F) (tm : Tail M B G F)
    (Va : ∀ t, t < q → ∀ σ, Additive (V t σ)) (Ga : ∀ t n, t+n ≤ q → Additive (G t n))
    (G0 : ∀ t n, t+n ≤ q → G t n 0 = 0) (F0 : F 0 = 0) (Fa : Additive F)
    (n t : Nat) (xp xm : A) (endAt : t+n ≤ q)
    (gp : P.Good 0 xp) (gm : M.Good 0 xm) (long : B + 2*H < n) :
    run V G n t 0 0 (xp + xm) = F (xp + -xm) := by
  rw [runAdd L Va Ga n t 0 0 endAt xp xm,
    deadline L P splitV tp G0 F0 Fa n t xp endAt gp long,
    deadline L M splitV tm G0 F0 Fa n t xm endAt gm long, Fa]
  rfl

#print axioms runAdd
#print axioms bothSectors


theorem mapZero (L : Laws A) {f : A → A} (a : Additive f) : f 0 = 0 := by
  have h : f 0 = f 0 + f 0 := by simpa only [L.rightZero] using a 0 0
  calc
    f 0 = f 0 + (f 0 + -f 0) := by rw [L.rightNeg, L.rightZero]
    _ = (f 0 + f 0) + -f 0 := (L.assoc _ _ _).symm
    _ = 0 := by rw [← h, L.rightNeg]


structure Request (A : Type) [Zero A] [Add A] [Neg A] (C : Nat → A → Prop) (q : Nat) where
  vote : Votes A
  ideal : A → A
  linear : Additive ideal
  splitV : Split vote q
  addV : ∀ t, t < q → ∀ σ, Additive (vote t σ)
  sector : ∀ τ H, Sector vote τ H q
  decompose : ∀ {H x}, C H x → ∃ xp xm, x = xp + xm ∧ ideal x = xp + -xm ∧
    (sector true H).Good 0 xp ∧ (sector false H).Good 0 xm
  paid : ∀ {τ H k t x}, k ≤ H → t < q → (sector τ H).Good k x →
    ∀ l, C (H-k) (finish vote t 0 l x)

inductive Stage (A : Type) [Zero A] [Add A] [Neg A] (C : Nat → A → Prop) (q : Nat)
  | unitTick (f : A → A) (linear : Additive f) (keep : ∀ {H x}, C H x → C H (f x))
  | request (r : Request A C q)

variable {C : Nat → A → Prop} {q : Nat}

def ideal : List (Stage A C q) → A → A
  | [] => id
  | .unitTick f _ _ :: w => fun x => ideal w (f x)
  | .request r :: w => fun x => ideal w (r.ideal x)

def execute : List (Stage A C q) → Nat → Nat → A → A
  | [] => fun _ _ => id
  | .unitTick f _ _ :: w => fun t n x =>
    match n with
    | 0 => 0
    | m+1 => execute w (t+1) m (f x)
  | .request r :: w => fun t n x => run r.vote (execute w) n t 0 0 x

theorem idealAdd (w : List (Stage A C q)) : Additive (ideal w) := by
  induction w with
  | nil => intro x y; rfl
  | cons a w ih =>
    intro x y
    cases a with
    | unitTick f linear _ => simp only [ideal, linear x y, ih (f x) (f y)]
    | request r => simp only [ideal, r.linear x y, ih (r.ideal x) (r.ideal y)]

theorem executeAdd (L : Laws A) (w : List (Stage A C q)) (t n : Nat) (bound : t+n ≤ q) :
    Additive (execute w t n) := by
  induction w generalizing t n with
  | nil => intro x y; rfl
  | cons a w ih =>
    cases a with
    | unitTick f linear _ =>
      intro x y
      cases n with
      | zero => simp [execute, L.rightZero]
      | succ m =>
        simp only [execute, linear x y, ih (t+1) m (by omega) (f x) (f y)]
    | request r =>
      exact runAdd L r.addV (fun a b h => ih a b h) n t 0 0 bound

theorem program (L : Laws A) (w : List (Stage A C q)) (t n H : Nat) (x : A)
    (bound : t+n ≤ q) (start : C H x) (room : w.length + 2*H ≤ n) :
    execute w t n x = ideal w x := by
  induction w generalizing t n H x with
  | nil => rfl
  | cons a w ih =>
    simp only [List.length_cons] at room
    cases a with
    | unitTick f _ keep =>
      cases n with
      | zero => exact False.elim (by omega)
      | succ m => exact ih (t+1) m H (f x) (by omega) (keep start) (by omega)
    | request r =>
      have tail (τ : Bool) : Tail (r.sector τ H) w.length (execute w) (ideal w) := by
        intro u m k y ending good hk enough l
        exact ih (u+1) m (H-k) _ (by omega) (r.paid hk (by omega) good l) enough
      obtain ⟨xp, xm, hx, tx, gp, gm⟩ := r.decompose start
      change run r.vote (execute w) n t 0 0 x = ideal w (r.ideal x)
      rw [tx, hx]
      exact bothSectors L _ _ r.splitV (tail true) (tail false) r.addV
        (executeAdd L w) (fun u m h => mapZero L (executeAdd L w u m h))
        (mapZero L (idealAdd w)) (idealAdd w) n t xp xm bound gp gm (by omega)

#print axioms mapZero
#print axioms idealAdd
#print axioms executeAdd
#print axioms program



theorem phaseClock (L : Laws A) (D : Nat) (w : List (Stage A C (256*D))) (x : A)
    (start : C (118*D-1) x) (base : w.length ≤ 20*D) :
    execute w 0 (256*D) x = ideal w x :=
  program L w 0 (256*D) (118*D-1) x (by omega) start (by omega)

#print axioms phaseClock




def charge : List Nat → Nat → Nat
  | [], _ => 0
  | c :: cs, b => (if 29*b ≤ c then 64*b else 0) + charge cs b

theorem chargeBound (counts : List Nat) (b : Nat) (cap : ∀ c ∈ counts, c ≤ 64*b) :
    counts.sum ≤ counts.length*(29*b) + charge counts b := by
  induction counts with
  | nil => simp [charge]
  | cons c cs ih =>
    have head := cap c (by simp)
    have tail := ih (fun y hy => cap y (by exact List.mem_cons_of_mem c hy))
    rw [List.sum_cons, List.length_cons, Nat.succ_mul, charge]
    split <;> omega




theorem survivor (counts : List Nat) (b D : Nat)
    (cap : ∀ c ∈ counts, c ≤ 64*b) (size : 4096*b ≤ D)
    (storage : counts.length * (64*b) ≤ 256*D + 64*b) (high : charge counts b < D) :
    counts.sum < 118*D := by
  have h := chargeBound counts b cap
  rw [Nat.mul_left_comm] at storage h
  omega

#print axioms survivor

end PhaseClock
end
