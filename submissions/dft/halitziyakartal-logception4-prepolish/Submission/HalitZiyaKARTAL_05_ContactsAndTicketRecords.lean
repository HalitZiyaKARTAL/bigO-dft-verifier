import Submission.HalitZiyaKARTAL_04_ForestsAndPhaseClocks




section
namespace Chirp
open Lean.Grind Lean.Grind.Semiring Lean.Grind.Ring Window
variable {K : Type} [CommRing K]

def avg (c : K) (r : Nat) (f : Nat → K) := c * sum f (M r)
theorem left (c : K) (r : Nat) (d : K) (f : Nat → K) :
    d * avg c r f = avg c r (fun i => d*f i) := by
  rw [avg,avg,← mul_assoc,CommRing.mul_comm d c,mul_assoc,scale d]

theorem inter (c : K) (r : Nat) (f : Nat → Nat → K) :
    avg c r (fun t => avg c r (f t)) =
    avg c r (fun j => avg c r (fun t => f t j)) := by
  unfold avg
  rw [← scale,swap,← scale]

theorem change (c : K) (r t : Nat) (h : t < M r) (f : Nat → K) :
    avg c r f = avg c r (fun j => f (t ^^^ j)) := by
  simp only [avg,Nat.xor_comm t _,M,translate _ (2*r) t h]

abbrev Bank (K : Type) := Nat → Nat → K
def diag (r : Nat) (x : Bank K) : Bank K := fun u d => C r u * x u d
def D (e : Nat → Nat) (x : Bank K) : Bank K := fun u d => x u (d ^^^ e u)
def key (c : K) (r : Nat) (x : Bank K) : Bank K :=
  fun u d => avg c r fun m => C r m * x (u ^^^ m) d
def data (c : K) (r : Nat) (e : Nat → Nat) (x : Bank K) : Bank K :=
  fun u d => avg c r fun m => C r m * x u (d ^^^ e m)
def Q (c : K) (r : Nat) (x : Bank K) := diag r (key c r (diag r x))
def X (c : K) (r : Nat) (e : Nat → Nat) (x : Bank K) := Q c r (D e (Q c r x))
def A (c : K) (r : Nat) (e : Nat → Nat) (x : Bank K) := D e (key c r (D e (key c r x)))
def embedding (e : Nat → Nat) := ∀ u v, e (u ^^^ v) = (e u ^^^ e v)

theorem keyEq (a : K) (r : Nat) (x : Bank K) (u d : Nat) :
    key (a^r) r x u d = kernel a r (fun i => x i d) u := by
  rw [key,avg,words r (fun i => x (u ^^^ i) d)]
  rfl

theorem pull (c : K) (r : Nat) (e : Nat → Nat) (he : embedding e) (x : Bank K) (u d : Nat) :
    A c r e x u d =
    avg c r fun m => avg c r fun n => (C r m * C r n) * x (u ^^^ (m ^^^ n)) (d ^^^ e m) := by
  have drop (m : Nat) : (e u ^^^ e (u ^^^ m)) = e m := by
    rw [he,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  simp only [A,D,key,left,mul_assoc,Nat.xor_assoc,drop]

theorem core (c : K) (r : Nat) (e : Nat → Nat) (he : embedding e) (x : Bank K) (u d t : Nat)
    (ht : t < M r) :
    C r t * A c r e x u (d ^^^ e t) =
    avg c r fun m => avg c r fun n =>
      (polar r m n * C r (t ^^^ (m ^^^ n))) * x (u ^^^ (m ^^^ n)) (d ^^^ e m) := by
  rw [pull _ _ _ he,change _ _ t ht,left]
  refine congrArg (avg c r) (funext fun m => ?_)
  rw [change _ _ t ht,left]
  refine congrArg (avg c r) (funext fun n => ?_)
  have reset (v w : Nat) : (v ^^^ (v ^^^ w)) = w := by
    rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  have undo : ((t ^^^ m) ^^^ (t ^^^ n)) = (m ^^^ n) := by
    rw [Nat.xor_comm t m,Nat.xor_assoc,reset]
  rw [undo,he,Nat.xor_assoc d,reset,← mul_assoc,← mul_assoc,triple]

#print axioms core

def shared (c : K) (r : Nat) (e : Nat → Nat) (x : Bank K) (u d : Nat) :=
  avg c r fun m => avg c r fun n =>
    polar r m n * x (u ^^^ (m ^^^ n)) (d ^^^ e m)

theorem prepared (c : K) (r : Nat) (e : Nat → Nat) (he : embedding e) (x : Bank K)
    (u d : Nat) (hu : u < M r) : X c r e x u d = shared c r e x u d := by
  have cancelD (y : Bank K) : diag r (D e (diag r y)) = D e y := by
    funext i j
    simp only [diag,D,← mul_assoc,sq,one_mul]
  have h : X c r e x u d = C r u*A c r e (diag r x) u (d ^^^ e u) := by
    unfold X Q
    rw [cancelD]
    simp only [A,D,diag,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  rw [h,core _ _ _ he _ _ _ _ hu,shared]
  simp only [diag,mul_assoc,← mul_assoc (C r _) (C r _),sq,one_mul]

theorem average (a : K) (ha : a+a=1) (r h : Nat) (hh : h < M r) (s z : K) :
    avg (a^r) r (fun t => (s*C r (t ^^^ h))*z) = s*z := by
  have eq : (fun t => s*C r (t ^^^ h)*z) = (fun t => (s*z)*C r (t ^^^ h)) := by
    funext t
    rw [mul_assoc,CommRing.mul_comm (C r _),← mul_assoc]
  rw [eq,← left,avg,M,translate (C r) _ _ hh,← M,one _ ha,mul_one]

theorem work (a : K) (ha : a+a=1) (r : Nat) (e : Nat → Nat) (he : embedding e)
    (x : Bank K) (u d : Nat) :
    data (a^r) r e (A (a^r) r e x) u d = shared (a^r) r e x u d := by
  unfold data shared
  apply Eq.trans (b := avg (a^r) r (fun t => avg (a^r) r fun m => avg (a^r) r fun n =>
    (polar r m n * C r (t ^^^ (m ^^^ n))) * x (u ^^^ (m ^^^ n)) (d ^^^ e m)))
  · exact congrArg (a^r * ·) (sum_congr fun t ht => core _ _ _ he _ _ _ _ ht)
  rw [inter]
  apply congrArg (a^r * ·)
  apply sum_congr
  intro m hm
  rw [inter]
  exact congrArg (a^r * ·) (sum_congr fun n hn => average a ha r _ (Nat.xor_lt_two_pow hm hn) _ _)

theorem same (a : K) (ha : a+a=1) (r : Nat) (e : Nat → Nat) (he : embedding e)
    (x : Bank K) (u d : Nat) (hu : u < M r) :
    X (a^r) r e x u d = data (a^r) r e (A (a^r) r e x) u d := by
  rw [work _ ha _ _ he,prepared _ _ _ he _ _ _ hu]

#print axioms same
end Chirp

namespace Chirp
open Lean.Grind Lean.Grind.Semiring Lean.Grind.Ring Window
variable {K : Type} [CommRing K]

def place (g k r m : Nat) := Pair.code g k (m%2^r) (m/2^r)

theorem linear (g k r : Nat) (fit : r ≤ g) : embedding (place g k r) := by
  intro u v
  have h (z : Nat) : z%2^r < 2^g := Nat.lt_of_lt_of_le
    (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))) (Nat.pow_le_pow_right (by decide) fit)
  unfold place Pair.code
  rw [Nat.xor_mod_two_pow,divX,← Pair.lifted,Pair.pack _ _ (h u) (h v)]

theorem actual (a : K) (g k r : Nat) (x : Bank K) (u : Nat) :
    data (a^r) r (place g k r) x u = Pair.part a g k r (x u) := by
  funext d
  rw [data,avg,words r (fun m => x u (d ^^^ place g k r m)),Pair.part]
  exact congrArg (a^r * ·) (sum_congr fun i hi => sum_congr fun j _ => by
    rw [place,Port.mod_at j hi,Port.div_at j hi])

theorem orders (c : K) (r : Nat) (e : Nat → Nat) (he : embedding e) (x : Bank K) :
    A c r e x = key c r (D e (key c r (D e x))) := by
  funext u d
  rw [pull _ _ _ he,inter]
  have move (i j : Nat) : ((d ^^^ e (u ^^^ i)) ^^^ e ((u ^^^ i) ^^^ j)) = (d ^^^ e j) := by
    rw [he (u ^^^ i) j,Nat.xor_assoc,← Nat.xor_assoc (e (u ^^^ i)),Nat.xor_self,Nat.zero_xor]
  refine congrArg (avg c r) (funext fun n => ?_)
  simp only [D,key,left]
  refine congrArg (avg c r) (funext fun m => ?_)
  rw [move,Nat.xor_assoc,Nat.xor_comm n m,← mul_assoc,CommRing.mul_comm (C r n)]

omit [CommRing K] in
theorem drop (e : Nat → Nat) (x : Bank K) : D e (D e x) = x := by
  funext u d
  simp only [D,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

theorem prep (c : K) (r : Nat) (e : Nat → Nat) (x : Bank K) :
    X c r e x = diag r (key c r (D e (key c r (diag r x)))) := by
  have cancelD (y : Bank K) : diag r (D e (diag r y)) = D e y := by
    funext i j
    simp only [diag,D,← mul_assoc,sq,one_mul]
  unfold X Q
  rw [cancelD]

theorem commute (c : K) (r : Nat) (e : Nat → Nat) (he : embedding e) (x : Bank K) :
    D e (X c r e x) = X c r e (D e x) := by
  rw [prep,prep]
  exact congrArg (diag r) (orders c r e he (diag r x))

theorem endpoint (a : K) (ha : a+a=1) (g k r : Nat) (fit : r ≤ g) (x : Bank K)
    (u : Nat) (hu : u < M r) :
    let e := place g k r
    key (a^r) r (D e (key (a^r) r x)) u =
      Pair.part a g k r (X (a^r) r e (D e x) u) := by
  intro e
  have z := funext (fun d => same a ha r e (linear g k r fit) (D e x) u d hu)
  rw [z,actual,Pair.twice _ ha _ _ _ fit,orders _ _ e (linear g k r fit),drop]

#print axioms commute
#print axioms endpoint
end Chirp

namespace KeySpace
open Lean.Grind Lean.Grind.Semiring EntryClock Chirp Graph
abbrev Keys (w : Nat) := Nat → Fin (M w)
abbrev Place (w : Nat) := Keys w × Nat
abbrev A (K : Type) [CommRing K] (w : Nat) := Op K (Place w)

variable {K : Type} [CommRing K] {w : Nat}

def set (u : Keys w) (i m : Nat) : Keys w :=
  fun j => if j = i then ⟨m % M w, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ else u j

def bump (u : Keys w) (i m : Nat) := set u i ((u i).val ^^^ m)

theorem stay (u : Keys w) (i : Nat) : set u i (u i).val = u := by
  funext j;by_cases h : j=i
  · subst j;simp [set,Nat.mod_eq_of_lt (u i).isLt]
  · simp [set,h]

theorem write (u : Keys w) (i t : Nat) (ht : t < M w) (m : Nat) :
    bump (set u i t) i m = set u i (t ^^^ m) := by
  funext j;by_cases h : j=i <;> simp [bump,set,h,Nat.mod_eq_of_lt ht]

theorem apart (u : Keys w) {i j : Nat} (h : i ≠ j) (m n : Nat) :
    bump (bump u i m) j n = bump (bump u j n) i m := by
  funext k;by_cases a : k=i <;> by_cases b : k=j <;>
    simp [bump,set,h,Ne.symm h,a,b] <;> grind

def row (f : Keys w → Keys w) (d : Keys w → Nat) (c : Keys w → K) : A K w where
  app x z := c z.1 * x (f z.1,z.2 ^^^ d z.1)
  linear _ _ _ := left_distrib _ _ _

def Ck (w i : Nat) : A K w := row id (fun _ => 0) (fun u => C w (u i).val)
def Dk (w : Nat) (e : Nat → Nat) (i : Nat) : A K w :=
  row id (fun u => e (u i).val) (fun _ => 1)

def Kk (w : Nat) (a : K) (i : Nat) : A K w where
  app x z := avg (a^w) w fun m => C w m * x (bump z.1 i m,z.2)
  linear x y z := by simp only [avg,left_distrib,← Pair.add]

def Tk (w : Nat) (a : K) (g k : Nat) : A K w where
  app x z := Pair.part a g k w (fun d => x (z.1,d)) z.2
  linear x y z := by simp only [Pair.part,left_distrib,← Pair.add]

def Qk (w : Nat) (a : K) (i : Nat) := Ck w i * Kk w a i * Ck w i

def Xk (w : Nat) (a : K) (e : Nat → Nat) (i : Nat) :=
  Qk w a i * Dk w e i * Qk w a i
def Yk (w : Nat) (a : K) (e : Nat → Nat) (i : Nat) :=
  Kk w a i * Dk w e i * Kk w a i

theorem cc (w i : Nat) : Ck (K:=K) w i * Ck w i = 1 := by
  apply Op.point;intro x z
  simp only [Op.mul_apply,Op.one_apply,Ck,row,id_eq,Nat.xor_zero,← mul_assoc,sq,one_mul]

theorem dd (w : Nat) (e : Nat → Nat) (i : Nat) : Dk (K:=K) w e i * Dk w e i = 1 := by
  apply Op.point;intro x z
  simp only [Op.mul_apply,Op.one_apply,Dk,row,id_eq,one_mul,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

def slice (x : Place w → K) (u : Keys w) (i : Nat) : Bank K :=
  fun t d => x (set u i t,d)

theorem readK (x : Place w → K) (u : Keys w) (a : K) (i t : Nat) (ht : t < M w) :
    slice ((Kk w a i).app x) u i t = key (a^w) w (slice x u i) t := by
  funext d;simp only [slice,Kk,key,write u i t ht]

theorem kk (w : Nat) (a : K) (half : a+a=1) (i : Nat) : Kk w a i * Kk w a i = 1 := by
  apply Op.point; rintro x ⟨u,d⟩
  have h : ∀ t, t < M w → ∀ y : Place w → K,
      (Kk w a i).app y (set u i t,d) = Window.kernel a w (fun m => y (set u i m,d)) t :=
    fun t ht y => (congrFun (readK y u a i t ht) d).trans (keyEq a w _ t d)
  rw [Op.mul_apply,Op.one_apply]
  conv => lhs;rw [← stay u i]
  rw [h _ (u i).isLt]
  refine Eq.trans ?_ ((congrFun (Pair.restore a half w (fun m => x (set u i m,d))) (u i).val).trans
    (by simp only [stay]))
  unfold Window.kernel
  refine congrArg _ (Window.sum_congr fun j hj => Window.sum_congr fun k hk => ?_)
  have small := Port.below hk hj
  rw [← Nat.pow_add, ← Nat.two_mul] at small
  dsimp only
  rw [h _ (Nat.xor_lt_two_pow (u i).isLt small)]
  rfl

#print axioms kk
end KeySpace

namespace KeySpace
open Lean.Grind Lean.Grind.Semiring Graph Chirp
variable {K : Type} [CommRing K] {w : Nat} {u : Keys w} {i : Nat}

def View (u : Keys w) (i : Nat) (x : Place w → K) (f : Bank K) :=
  ∀ t, t < M w → slice x u i t = f t
namespace View
variable {x : Place w → K} {f : Bank K} (v : View u i x f)

omit [CommRing K] in
theorem own (x : Place w → K) (u : Keys w) (i : Nat) : View u i x (slice x u i) :=
  fun _ _ => rfl

include v
omit [CommRing K] in
theorem read (d : Nat) : x (u,d) = f (u i).val d := by
  have h := congrFun (v _ (u i).isLt) d
  simpa only [slice,stay] using h

theorem shift (e : Nat → Nat) : View u i ((Dk w e i).app x) (D e f) := by
  intro t ht;funext d
  rw [D,← v t ht]
  simp only [Dk,slice,row,set,id_eq,ite_true,Nat.mod_eq_of_lt ht,one_mul]

theorem chirp : View u i ((Ck w i).app x) (diag w f) := by
  intro t ht;funext d
  rw [diag,← v t ht]
  simp only [Ck,slice,row,set,id_eq,ite_true,Nat.mod_eq_of_lt ht,Nat.xor_zero]

theorem call (a : K) : View u i ((Kk w a i).app x) (key (a^w) w f) := by
  intro t ht;rw [readK _ _ _ _ _ ht];funext d
  unfold key avg
  refine congrArg _ (Window.sum_congr fun j hj => ?_)
  rw [v _ (Nat.xor_lt_two_pow ht hj)]

theorem q (a : K) : View u i ((Qk w a i).app x) (Q (a^w) w f) :=
  (v.chirp.call a).chirp

theorem Xview (a : K) (e : Nat → Nat) : View u i ((Xk w a e i).app x) (X (a^w) w e f) :=
  (((v.q a).shift e).q a)
end View

theorem endpoint (a : K) (ha : a+a=1) (g k w : Nat) (fit : w ≤ g) (i : Nat) :
    let e := place g k w
    Yk w a e i = Tk w a g k * Xk w a e i * Dk w e i := by
  intro e
  apply Op.point; rintro x ⟨u,d⟩
  have v := View.own x u i
  have s := ((v.call a).shift e).call a
  have t := (v.shift e).Xview a e
  rw [show (Yk w a e i).app x (u,d) = _ from s.read d]
  rw [Chirp.endpoint a ha g k w fit _ _ (u i).isLt]
  exact congrFun (congrArg (Pair.part a g k w) (funext t.read).symm) d

theorem dx (a : K) (g k w : Nat) (fit : w ≤ g) (i : Nat) :
    let e := place g k w
    Dk w e i * Xk w a e i = Xk w a e i * Dk w e i := by
  intro e
  apply Op.point;rintro x ⟨u,d⟩
  have v := View.own x u i
  exact (((v.Xview a e).shift e).read d).trans
    ((congrFun (congrFun (Chirp.commute (a^w) w e (linear g k w fit) _)
      (u i).val) d).trans (((v.shift e).Xview a e).read d).symm)

#print axioms endpoint
#print axioms dx
end KeySpace

namespace KeySpace
open Lean.Grind Lean.Grind.Semiring Graph EntryClock Chirp
variable {K : Type} [CommRing K] {w i j : Nat}
def atom (w i : Nat) (m : Nat) (d : Nat → Nat) (c : Nat → K) : A K w :=
  row (fun u => bump u i m) (fun u => d (u i).val) (fun u => c (u i).val)
inductive Built (i : Nat) : A K w → Prop
  | leaf (m d c) : Built i (atom w i m d c)
  | zero : Built i 0
  | add {x y} : Built i x → Built i y → Built i (x+y)
  | mul {x y} : Built i x → Built i y → Built i (x*y)
namespace Built
theorem cross {x y : A K w} (a : Built i x) (b : Built j y) (h : i ≠ j) : x*y = y*x := by
  induction a with
  | zero => rw [mul_zero,zero_mul]
  | add _ _ p q => rw [left_distrib,right_distrib,p,q]
  | mul _ _ p q => rw [mul_assoc,q,← mul_assoc,p,mul_assoc]
  | leaf m d c =>
    induction b with
    | zero => rw [mul_zero,zero_mul]
    | add _ _ p q => rw [left_distrib,right_distrib,p,q]
    | mul _ _ p q => rw [← mul_assoc,p,mul_assoc,q,mul_assoc]
    | leaf n e f =>
      apply Op.point;rintro z ⟨u,v⟩
      have a : bump u i m j = u j := by simp [bump,set,Ne.symm h]
      have b : bump u j n i = u i := by simp [bump,set,h]
      simp only [Op.mul_apply,atom,row,a,b,apart u h m n,← mul_assoc]
      rw [Pair.exchange,CommRing.mul_comm (c _)]
theorem C (w i : Nat) : Built i (Ck (K:=K) w i) := by
  have e : (fun u : Keys w => bump u i 0) = id := by funext u;simp [bump,stay]
  simpa only [atom,e,Ck] using leaf (K:=K) (w:=w) (i:=i) 0 (fun _ => 0) (Chirp.C w)
theorem D (w i : Nat) (e : Nat → Nat) : Built i (Dk (K:=K) w e i) := by
  have z : (fun u : Keys w => bump u i 0) = id := by funext u;simp [bump,stay]
  simpa only [atom,z,Dk] using leaf (K:=K) (w:=w) (i:=i) 0 e (fun _ => 1)
theorem sum (f : Nat → A K w) (n : Nat) (a : ∀ t, Built i (f t)) :
    Built i (Window.sum f n) := by
  induction n with
  | zero => exact .zero
  | succ n ih => exact .add ih (a n)
theorem sumAt (f : Nat → A K w) (n : Nat) (x : Place w → K) (z : Place w) :
    (Window.sum f n).app x z = Window.sum (fun t => (f t).app x z) n := by
  induction n with
  | zero => exact Op.zero_apply ..
  | succ n ih => rw [Window.sum,Op.add_apply,ih,Window.sum]
theorem key (w i : Nat) (a : K) : Built i (Kk w a i) := by
  let f : Nat → A K w := fun m => atom w i m (fun _ => 0) (fun _ => a^w * Chirp.C w m)
  have z : Kk w a i = Window.sum f (M w) := by
    apply Op.point;intro x z
    rw [sumAt]
    simp only [f,Kk,avg,Window.scale,atom,row,Nat.xor_zero,mul_assoc]
  rw [z]
  exact sum _ _ (fun _ => .leaf ..)
theorem X (w i : Nat) (a : K) (e : Nat → Nat) : Built i (Xk w a e i) := by
  have q := ((C w i).mul (key w i a)).mul (C w i)
  exact (q.mul (D w i e)).mul q
theorem T (w i : Nat) (a : K) (g k : Nat) : Built i (Tk w a g k) := by
  let f : Nat → A K w := fun m => atom w i 0 (fun _ => place g k w m)
    (fun _ => a^w * Chirp.C w m)
  have z : Tk w a g k = Window.sum f (M w) := by
    apply Op.point;rintro x ⟨u,d⟩
    rw [sumAt]
    have h := congrFun (actual a g k w (fun _ d => x (u,d)) 0) d
    simp only [Tk,← h,data,avg,Window.scale,f,atom,row,mul_assoc,bump,Nat.xor_zero,stay]
  rw [z]
  exact sum _ _ (fun _ => .leaf ..)
#print axioms cross
#print axioms T
end Built
end KeySpace

namespace KeySpace
open Lean.Grind Lean.Grind.Semiring Chirp Graph
variable {K : Type} [CommRing K] {w i j : Nat}

def shear (u : Keys w) (i j : Nat) := bump u j (u i).val
def Sk (w i j : Nat) : A K w := row (fun u => shear u i j) (fun _ => 0) (fun _ => 1)
def Wk (w : Nat) (a : K) (i j : Nat) := Qk w a i * Qk w a j

theorem fixed (u : Keys w) (i : Nat) {j l : Nat} (h : l ≠ j) : shear u i j l = u l := by
  simp [shear,bump,set,h]

theorem moved (u : Keys w) (i j : Nat) : (shear u i j j).val = ((u j).val ^^^ (u i).val) := by
  simp only [shear,bump,set,ite_true]; exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (u j).isLt (u i).isLt)

theorem undo (u : Keys w) (h : i ≠ j) : shear (shear u i j) i j = u := by
  funext l
  by_cases hl : l=j
  · subst l
    apply Fin.ext
    rw [moved,fixed _ _ h,moved,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  · rw [fixed _ _ hl,fixed _ _ hl]

theorem applyS (x : Place w → K) (u : Keys w) (i j d : Nat) :
    (Sk w i j).app x (u,d) = x (shear u i j,d) := by simp [Sk,row,one_mul]

theorem ss (w : Nat) (h : i ≠ j) : Sk (K:=K) w i j * Sk w i j = 1 := by
  apply Op.point; rintro x ⟨u,d⟩
  rw [Op.mul_apply,applyS,applyS,undo _ h,Op.one_apply]

theorem kernelQ (x : Place w → K) (a : K) (u : Keys w) (i d : Nat) :
    (Qk w a i).app x (u,d) =
      avg (a^w) w (fun m => polar w (u i).val m * x (set u i m,d)) := by
  simp only [Qk,Op.mul_apply,Kk,Ck,row,id_eq,Nat.xor_zero,left]
  rw [change _ _ _ (u i).isLt]
  unfold avg
  refine congrArg _ (Window.sum_congr fun m hm => ?_)
  have e : bump u i ((u i).val ^^^ m) = set u i m := by
    rw [bump,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  have f : (set u i m i).val = m := by simp [set,Nat.mod_eq_of_lt hm]
  rw [e,f,Chirp.prod]
  have k := sq (K:=K) w (u i).val
  have l := sq (K:=K) w m
  grind

theorem kernelW (x : Place w → K) (a : K) (u : Keys w) (h : i ≠ j) (d : Nat) :
    (Wk w a i j).app x (u,d) = avg (a^w) w (fun m => avg (a^w) w (fun n =>
      (polar w (u i).val m * polar w (u j).val n) * x (set (set u i m) j n,d))) := by
  have z (m : Nat) : set u i m j = u j := by simp [set,Ne.symm h]
  simp only [Wk,Op.mul_apply,kernelQ,z,left,mul_assoc]

theorem swapKeys (u : Keys w) (h : i ≠ j) {m n : Nat} (hm : m < M w) (hn : n < M w) :
    shear (set (set u i m) j (m ^^^ n)) i j = set (set (shear u j i) i m) j n := by
  funext l
  by_cases hj : l = j
  · subst l
    apply Fin.ext
    rw [moved]
    simp [set,h,Nat.mod_eq_of_lt (show n ^^^ m < M w from Nat.xor_lt_two_pow hn hm),Nat.mod_eq_of_lt hm,
      Nat.mod_eq_of_lt hn,Nat.xor_comm m n,Nat.xor_assoc]
  · rw [fixed _ _ hj]
    by_cases hi : l = i
    · subst l; simp [set,h]
    · simp [set,hj,hi,fixed _ _ hi]

theorem polarLeft (w x y z : Nat) :
    polar (K:=K) w (x ^^^ y) z = polar w x z * polar w y z := by
  unfold polar
  rw [Nat.xor_mod_two_pow,divX,Chirp.flip,flipR]
  grind

theorem intertwine (w : Nat) (a : K) (h : i ≠ j) :
    Wk w a i j * Sk w i j = Sk w j i * Wk w a i j := by
  apply Op.point; rintro x ⟨u,d⟩
  rw [Op.mul_apply,Op.mul_apply,applyS,kernelW _ _ _ h,kernelW _ _ _ h]
  unfold avg
  refine congrArg _ (Window.sum_congr fun m hm => ?_)
  have shift (f : Nat → K) :
      a^w * Window.sum f (M w) = a^w * Window.sum (fun n => f (m ^^^ n)) (M w) :=
    change (a^w) w m hm f
  rw [shift]
  refine congrArg _ (Window.sum_congr fun n hn => ?_)
  rw [applyS,swapKeys _ h hm hn,fixed _ _ (Ne.symm h),moved,polarLeft,polarX]
  simp only [mul_assoc]

#print axioms intertwine
end KeySpace

namespace KeySpace
open Lean.Grind Lean.Grind.Semiring Chirp Graph
variable {K : Type} [CommRing K] {w i j : Nat}

private theorem surround {B : Type} [Ring B] {q r d : B}
    (qr : q*r=r*q) (rd : r*d=d*r) (rr : r*r=1) :
    q*r*d*(q*r) = q*d*q := by
  rw [mul_assoc q r d,rd,← mul_assoc q d r,← mul_assoc, mul_assoc (q*d) r q,
    ← qr,← mul_assoc,mul_assoc _ r r,rr,mul_one]

private theorem cancel {B : Type} [Ring B] {q r : B} (qq : q*q=1) (rr : r*r=1) :
    q*r*q*(q*r*q) = 1 := by
  rw [← mul_assoc,← mul_assoc, mul_assoc (q*r) q q,qq,mul_one,mul_assoc q r r,rr,mul_one,qq]

theorem qq (w : Nat) (a : K) (ha : a+a=1) (i : Nat) :
    Qk w a i * Qk w a i = 1 := cancel (cc w i) (kk w a ha i)

theorem Built.Qkey (w i : Nat) (a : K) : Built i (Qk w a i) :=
  ((Built.C w i).mul (Built.key w i a)).mul (Built.C w i)

theorem reverseW (w : Nat) (a : K) (h : i ≠ j) :
    Wk w a i j = Wk w a j i :=
  (Built.Qkey w i a).cross (Built.Qkey w j a) h

theorem ww (w : Nat) (a : K) (ha : a+a=1) (h : i ≠ j) :
    Wk w a i j * Wk w a i j = 1 := by
  conv => lhs;rhs;rw [reverseW _ _ h]
  rw [Wk,Wk,← mul_assoc,mul_assoc (Qk w a i) (Qk w a j) (Qk w a j),qq w a ha,mul_one,qq w a ha]

theorem WX (w : Nat) (a : K) (ha : a+a=1) (h : i ≠ j) (e : Nat → Nat) :
    Wk w a i j * Dk w e i * Wk w a i j = Xk w a e i :=
  surround (reverseW w a h) ((Built.Qkey w j a).cross (Built.D w i e) (Ne.symm h)) (qq w a ha j)

theorem sd (w : Nat) {e : Nat → Nat} (he : embedding e) (h : i ≠ j) :
    Sk (K:=K) w j i * Dk w e i * Sk w j i = Dk w e i * Dk w e j := by
  apply Op.point;rintro x ⟨u,d⟩
  simp only [Op.mul_apply,applyS,Dk,row,id_eq,one_mul,moved,he _ _,Nat.xor_assoc,undo _ (Ne.symm h)]

theorem sFixD (w : Nat) (e : Nat → Nat) {l : Nat} (h : l ≠ j) (i : Nat) :
    Sk (K:=K) w i j * Dk w e l = Dk w e l * Sk w i j := by
  apply Op.point; rintro x ⟨u,d⟩
  simp only [Op.mul_apply,applyS,Dk,row,id_eq,one_mul,fixed _ _ h]

theorem sFixT (w : Nat) (a : K) (g k i j : Nat) :
    Sk w i j * Tk w a g k = Tk w a g k * Sk w i j := by
  apply Op.point; rintro x ⟨u,d⟩
  simp only [Op.mul_apply,applyS,Tk]

theorem shearX (w : Nat) (a : K) (ha : a+a=1) {e : Nat → Nat}
    (he : embedding e) (h : i ≠ j) :
    Sk w i j * Xk w a e i * Sk w i j = Xk w a e i * Xk w a e j := by
  have s : Sk w i j * Wk w a i j = Wk w a i j * Sk w j i := by
    rw [reverseW _ _ h,intertwine _ _ (Ne.symm h)]
  have t : Wk w a i j * Dk w e j * Wk w a i j = Xk w a e j := by
    rw [reverseW _ _ h,WX _ _ ha (Ne.symm h)]
  rw [← WX w a ha h e,← t]
  calc
    _ = (Sk w i j * Wk w a i j) * Dk w e i * (Wk w a i j * Sk w i j) := by
      simp only [mul_assoc]
    _ = Wk w a i j * (Sk w j i * Dk w e i * Sk w j i) * Wk w a i j := by
      rw [s,intertwine _ _ h]; simp only [mul_assoc]
    _ = _ := by
      rw [sd w he h,← mul_assoc,← mul_assoc,← mul_assoc,
        mul_assoc (Wk w a i j * Dk w e i) (Wk w a i j) (Wk w a i j),ww _ _ ha h,mul_one]

theorem shearY (g k w : Nat) (fit : w ≤ g) (a : K) (ha : a+a=1) (h : i ≠ j) :
    let e := place g k w
    Sk w i j * Yk w a e i * Sk w i j = Yk w a e i * Xk w a e j := by
  intro e
  have m := (Built.D (K:=K) w i e).cross (Built.X w j a e) h
  have y : Yk w a e i = Tk w a g k * Xk w a e i * Dk w e i :=
    endpoint a ha g k w fit i
  rw [y]
  calc
    _ = (Sk w i j * Tk w a g k) * Xk w a e i * (Dk w e i * Sk w i j) := by
      simp only [mul_assoc]
    _ = Tk w a g k * (Sk w i j * Xk w a e i * Sk w i j) * Dk w e i := by
      rw [sFixT,← sFixD w e h i]; simp only [mul_assoc]
    _ = _ := by
      rw [shearX _ _ ha (linear g k w fit) h]
      simp only [mul_assoc,m];rfl
#print axioms shearX
#print axioms shearY
end KeySpace

namespace KeySpace
open Lean.Grind Lean.Grind.Semiring Chirp Graph
variable {K : Type} [CommRing K] {w i j : Nat}

def spanD (K : Type) [CommRing K] (w : Nat) (e : Nat → Nat) (l : Nat) : Nat → A K w
  | 0 => 1
  | n+1 => spanD K w e l n * Dk w e (l+n)

def interior (K : Type) [CommRing K] (w : Nat) (e : Nat → Nat) (i j : Nat) :=
  spanD K w e (i+1) (j-i-1)

theorem through {x : A K w} (e : Nat → Nat) (i j : Nat)
    (h : ∀ l, i < l → l < j → x * Dk w e l = Dk w e l * x) :
    x * interior K w e i j = interior K w e i j * x := by
  suffices ∀ n, n ≤ j-i-1 → x * spanD K w e (i+1) n = spanD K w e (i+1) n * x from
    this _ (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro; rw [spanD,mul_one,one_mul]
  | succ n ih =>
    intro hn
    rw [spanD,← mul_assoc,ih (by omega),mul_assoc,h _ (by omega) (by omega),mul_assoc]

theorem behind {f : A K w} (e : Nat → Nat) (i j : Nat) (h : Built i f) :
    Sk w i j*f * (Dk w e i * interior K w e i j) * (f*Sk w i j) =
      Sk w i j*(f*Dk w e i*f)*Sk w i j * interior K w e i j := by
  have a := through e i j (x:=f) (fun l hl _ => h.cross (Built.D w l e) (by omega))
  have s := through e i j (x:=Sk (K:=K) w i j) (fun l _ hj => sFixD w e (by omega) i)
  have k : interior K w e i j * (f*Sk w i j) = f*(Sk w i j*interior K w e i j) := by
    rw [← mul_assoc,← a,mul_assoc,← s]
  simp only [mul_assoc,k]

theorem rawQ (w : Nat) (a : K) (ha : a+a=1) {e : Nat → Nat} (he : embedding e) (h : i < j) :
    Sk w i j*Qk w a i * (Dk w e i * interior K w e i j) * (Qk w a i*Sk w i j) =
      Xk w a e i * (interior K w e i j * Xk w a e j) := by
  have c := through e i j (x:=Xk w a e j)
    (fun l _ hj => (Built.X w j a e).cross (Built.D w l e) (by omega))
  rw [behind _ _ _ (Built.Qkey ..),← Xk,shearX w a ha he (Nat.ne_of_lt h),mul_assoc,c]

theorem rawK (g k w : Nat) (fit : w ≤ g) (a : K) (ha : a+a=1) (h : i < j) :
    let e := place g k w
    Sk w i j*Kk w a i * (Dk w e i * interior K w e i j) * (Kk w a i*Sk w i j) =
      Yk w a e i * (interior K w e i j * Xk w a e j) := by
  intro e
  have c := through e i j (x:=Xk w a e j)
    (fun l _ hj => (Built.X w j a e).cross (Built.D w l e) (by omega))
  rw [behind _ _ _ (Built.key ..),← Yk,shearY g k w fit a ha (Nat.ne_of_lt h),mul_assoc,c]
#print axioms rawQ
#print axioms rawK
end KeySpace

namespace KeySpace
open Lean.Grind Lean.Grind.Semiring Chirp Graph
variable {K : Type} [CommRing K] {w i j : Nat}
def Hk (w : Nat) (a : K) (e : Nat → Nat) (i : Nat) :=
  interior K w e 0 i * Xk w a e i

def Lplus (w : Nat) (a : K) (e : Nat → Nat) (i : Nat) := Xk w a e 0 * Hk w a e i
def Lminus (w : Nat) (a : K) (e : Nat → Nat) (i : Nat) := Yk w a e 0 * Hk w a e i

def Rk (w : Nat) (a : K) (g k j i : Nat) :=
  let e := place g k w;
  -(Hk w a e j * Tk w a g k * Hk w a e i)

namespace Contact
section
variable {B : Type} [Ring B] {x y z : B}
theorem slide (h : x*y=y*x) (k : x*z=z*x) : x*(y*z)=(y*z)*x := by
  rw [← mul_assoc,h,mul_assoc,k,mul_assoc]
theorem both (h : x*y=y*x) (xx : x*x=1) (yy : y*y=1) : x*y*(x*y)=1 := by
  rw [← mul_assoc,mul_assoc x y x,← h,← mul_assoc,xx,one_mul,yy]
end

theorem xx (w : Nat) (a : K) (ha : a+a=1) (e : Nat → Nat) (i : Nat) :
    Xk w a e i * Xk w a e i = 1 := by
  have r := qq w a ha i
  rw [Xk,← mul_assoc,← mul_assoc,mul_assoc (Qk w a i * Dk w e i) _ _,r,mul_one,
    mul_assoc (Qk ..) (Dk ..) (Dk ..),dd, mul_one,r]

theorem across {x : A K w} (e : Nat → Nat) (h : Built 0 x) (hi : 0 < i) (a : K) :
    x * Hk w a e i = Hk w a e i * x :=
  slide (through _ _ _ (fun l hl _ => h.cross (Built.D ..) (by omega)))
    (h.cross (Built.X ..) (by omega))

theorem tBuilt (w : Nat) (a : K) (g k : Nat) {x : A K w} (h : Built i x) :
    Tk w a g k * x = x * Tk w a g k :=
  (Built.T w (i+1) a g k).cross h (by omega)

theorem tH (w : Nat) (a : K) (g k : Nat) (e : Nat → Nat) (i : Nat) :
    Tk w a g k * Hk w a e i = Hk w a e i * Tk w a g k :=
  slide (through _ _ _ (fun _ _ _ => tBuilt _ _ _ _ (Built.D ..)))
    (tBuilt _ _ _ _ (Built.X ..))

theorem ydx (g k w : Nat) (fit : w ≤ g) (a : K) (ha : a+a=1) (i : Nat) :
    let e := place g k w
    Yk w a e i * Dk w e i * Xk w a e i = Tk w a g k := by
  dsimp only
  rw [endpoint a ha g k w fit,mul_assoc _ (Dk ..) (Dk ..),dd,mul_one,mul_assoc,xx w a ha,mul_one]

theorem marked (g k w : Nat) (fit : w ≤ g) (a : K) (ha : a+a=1) (hj : 0 < j) (i : Nat) :
    let e := place g k w
    Lminus w a e j * (-Dk w e 0) * Lplus w a e i = Rk w a g k j i := by
  intro e
  have y := ((Built.key w 0 a).mul (Built.D w 0 e)).mul (Built.key w 0 a)
  have eq : Yk w a e 0 * Dk w e 0 * Xk w a e 0 = Tk w a g k := ydx g k w fit a ha 0
  rw [Lminus,Lplus,Ring.mul_neg,Ring.neg_mul,across e (x:=Yk w a e 0) y hj a]
  change -(Hk w a e j * Yk w a e 0 * Dk w e 0 * (Xk w a e 0 * Hk w a e i)) =
    -(Hk w a e j * Tk w a g k * Hk w a e i)
  rw [← eq];simp only [mul_assoc]

theorem dComm (w : Nat) (e : Nat → Nat) (i j : Nat) :
    Dk (K:=K) w e i * Dk w e j = Dk w e j * Dk w e i := by
  by_cases h : i = j
  · rw [h]
  · exact (Built.D ..).cross (Built.D ..) h

theorem spanComm (w : Nat) (e : Nat → Nat) (i l n : Nat) :
    Dk (K:=K) w e i * spanD K w e l n = spanD K w e l n * Dk w e i := by
  induction n with
  | zero => rw [spanD,mul_one,one_mul]
  | succ n ih => exact slide ih (dComm ..)

theorem spanSq (w : Nat) (e : Nat → Nat) (l n : Nat) :
    spanD K w e l n * spanD K w e l n = 1 := by
  induction n with
  | zero => rw [spanD,one_mul]
  | succ n ih => exact both (spanComm ..).symm ih (dd ..)

theorem hh (w : Nat) (a : K) (ha : a+a=1) (e : Nat → Nat) (i : Nat) :
    Hk w a e i * Hk w a e i = 1 := by
  have c := through e 0 i (x:=Xk w a e i) (fun l _ hl =>
    (Built.X ..).cross (Built.D ..) (by omega))
  exact both c.symm (spanSq ..) (xx w a ha e i)

theorem diagonal (g k w : Nat) (a : K) (ha : a+a=1) (i : Nat) :
    Rk w a g k i i = -Tk w a g k := by
  rw [Rk,← tH,mul_assoc,hh w a ha,mul_one]

#print axioms marked
#print axioms diagonal
end Contact
end KeySpace

namespace KeySpace.Contact
open Lean.Grind Lean.Grind.Semiring Chirp Graph
variable {K : Type} [CommRing K] {i j : Nat}

theorem spanAppend (w : Nat) (e : Nat → Nat) (l n m : Nat) :
    spanD K w e l (n+m) = spanD K w e l n * spanD K w e (l+n) m := by
  induction m with
  | zero => rw [Nat.add_zero,spanD.eq_1,mul_one]
  | succ m ih =>
    rw [← Nat.add_assoc,spanD,ih,spanD.eq_2,Nat.add_assoc l,mul_assoc]

theorem common (w : Nat) (e : Nat → Nat) (hi : 0 < i) (h : i < j) :
    interior K w e 0 i * interior K w e 0 j =
      Dk w e i * interior K w e i j := by
  unfold interior
  rw [show j-0-1=(i-0-1+1)+(j-i-1) by omega,spanAppend,spanD.eq_2,
    show 0+1+(i-0-1) = i by omega,show 0+1+(i-0-1+1) = i+1 by omega,
    ← mul_assoc,← mul_assoc,spanSq,one_mul]

theorem xD (g k w : Nat) (fit : w ≤ g) (a : K) (i j : Nat) :
    let e := place g k w
    Xk w a e i * Dk w e j = Dk w e j * Xk w a e i := by
  by_cases h : i=j
  · subst j;exact (dx a g k w fit i).symm
  · exact (Built.X ..).cross (Built.D ..) h

theorem xX (w : Nat) (a : K) (e : Nat → Nat) (i j : Nat) :
    Xk w a e i * Xk w a e j = Xk w a e j * Xk w a e i := by
  by_cases h : i=j
  · subst j;rfl
  · exact (Built.X ..).cross (Built.X ..) h

theorem xH (g k w : Nat) (fit : w ≤ g) (a : K) (i j : Nat) :
    let e := place g k w
    Xk w a e i * Hk w a e j = Hk w a e j * Xk w a e i :=
  slide (through _ _ _ (fun l _ _ => xD g k w fit a i l)) (xX ..)

theorem dH (g k w : Nat) (fit : w ≤ g) (a : K) (i j : Nat) :
    let e := place g k w
    Dk w e i * Hk w a e j = Hk w a e j * Dk w e i :=
  slide (through _ _ _ (fun _ _ _ => dComm ..)) (xD g k w fit a j i).symm

theorem swapH (g k w : Nat) (fit : w ≤ g) (a : K) (i j : Nat) :
    let e := place g k w
    Hk w a e i * Hk w a e j = Hk w a e j * Hk w a e i :=
  slide (through _ _ _ (fun l _ _ => (dH g k w fit a l i).symm)) (xH g k w fit a j i).symm

theorem symmetric (g k w : Nat) (fit : w ≤ g) (a : K) (i j : Nat) :
    Rk w a g k i j = Rk w a g k j i := by
  simp only [Rk,← tH,mul_assoc]
  rw [swapH g k w fit a]

theorem off (g k w : Nat) (fit : w ≤ g) (a : K) (ha : a+a=1)
    (hi : 0 < i) (h : i < j) :
    let e := place g k w
    Rk w a g k j i = -(Yk w a e i * (interior K w e i j * Xk w a e j)) := by
  intro e
  have cm := through e 0 i (x:=Xk w a e i)
    (fun l _ _ => xD g k w fit a i l)
  have r : Hk w a e i * Hk w a e j =
      Xk w a e i * (Dk w e i * (interior K w e i j * Xk w a e j)) := by
    rw [Hk,Hk,← cm,mul_assoc,← mul_assoc (interior K w e 0 i),common _ _ hi h,mul_assoc (Dk ..)]
  have y : Yk w a e i = Tk w a g k * Xk w a e i * Dk w e i := endpoint a ha g k w fit i
  rw [symmetric g k w fit a j i]
  change -(Hk w a e i * Tk w a g k * Hk w a e j) = _
  rw [← tH,mul_assoc,r,y]
  simp only [mul_assoc]

theorem tR (g k w : Nat) (a : K) (g' k' i j : Nat) :
    Tk w a g' k' * Rk w a g k j i = Rk w a g k j i * Tk w a g' k' := by
  have c : Tk w a g' k' * Tk w a g k = Tk w a g k * Tk w a g' k' :=
    tBuilt _ _ _ _ (Built.T w 0 a g k)
  rw [Rk,Ring.mul_neg,Ring.neg_mul]
  exact congrArg Neg.neg (slide (slide (tH ..) c) (tH ..))
#print axioms off
#print axioms tR
end KeySpace.Contact

namespace KeySpace.Contact
open Lean.Grind Lean.Grind.Semiring PhaseClock EntryClock Chirp Graph
variable {K : Type} [CommRing K] {w i j : Nat} {p : Phases K}

def phase (w : Nat) (p : Phases K) (j : Nat) : A K w where
  app x z := p.T j (fun d => x (z.1,d)) z.2
  linear x y z := congrFun (p.add j (fun d => x (z.1,d)) (fun d => y (z.1,d))) z.2

theorem scale (p : Phases K) (j : Nat) (c : K) (f : Nat → K) :
    p.T j (fun d => c*f d) = fun d => c * p.T j f d := by
  have z : p.T j (fun _ => 0) = (fun _ => 0) := by
    funext d
    exact (phase 0 p j).app_zero (fun _ => ⟨0,Nat.pow_pos (by decide)⟩,d)
  simpa only [show ∀ x : K, 0+x=x by intro;grind,z] using p.mix j (fun _ => 0) f c

theorem natural (st : p.Stable) (j : Nat) {x : A K w} (h : Built i x) :
    phase w p j * x = x * phase w p j := by
  induction h with
  | zero => rw [mul_zero,zero_mul]
  | add _ _ a b => rw [left_distrib,right_distrib,a,b]
  | mul _ _ a b => exact slide a b
  | leaf m d c =>
    apply Op.point; rintro y ⟨u,v⟩
    simp only [Op.mul_apply,phase,atom,row,scale]
    exact congrArg (c (u i).val * ·)
      (congrFun (st j (d (u i).val) (fun z => y (bump u i m,z))) v)

theorem naturalH (st : p.Stable) (w j : Nat) (a : K) (e : Nat → Nat) (i : Nat) :
    phase w p j * Hk w a e i = Hk w a e i * phase w p j :=
  slide (through _ _ _ (fun _ _ _ => natural st j (Built.D ..))) (natural st j (Built.X ..))

theorem naturalR (st : p.Stable) (w j : Nat) (a : K) (g k r s : Nat) :
    phase w p j * Rk w a g k r s = Rk w a g k r s * phase w p j := by
  rw [Rk,Ring.mul_neg,Ring.neg_mul]
  exact congrArg Neg.neg (slide (slide (naturalH st ..) (natural st j (Built.T w 0 a g k)))
    (naturalH st ..))

abbrev Box (w : Nat) := Fin 16 × Keys w
abbrev Controls (w : Nat) := Nat → Box w

def put (x : Controls w) (t : Nat) (v : Box w) : Controls w :=
  fun s => if s = t then v else x s

def focus (x : Data (Controls w) K) (u : Controls w) (t : Nat) (s : Fin 16) : Place w → K :=
  fun z => x (put u t (s,z.1)) z.2

def atTick (t : Nat) (M : Fin 16 → Fin 16 → A K w) :
    List (Fin 16) → Data (Controls w) K → Data (Controls w) K
  | [],_ => fun _ _ => 0
  | s::ss,x => fun u d =>
      (M (u t).1 s).app (focus x u t s) ((u t).2,d) + atTick t M ss x u d

theorem tick_add (t : Nat) (M : Fin 16 → Fin 16 → A K w) (ss : List (Fin 16)) :
    PhaseClock.Additive (atTick t M ss) := by
  intro x y
  induction ss with
  | nil => funext u d; exact (add_zero _).symm
  | cons s ss ih =>
    funext u d
    simp only [atTick,ih]
    rw [show focus (x+y) u t s = (fun i => focus x u t s i + focus y u t s i) from rfl,
      Op.linear]
    change _ + (atTick t M ss x u d + atTick t M ss y u d) = _ + _
    grind

theorem tick_pass (t : Nat) (M : Fin 16 → Fin 16 → A K w) (ss : List (Fin 16))
    (p : Phases K) (j : Nat) (h : ∀ r s, phase w p j * M r s = M r s * phase w p j)
    (x : Data (Controls w) K) :
    p.act j (atTick t M ss x) = atTick t M ss (p.act j x) := by
  induction ss with
  | nil =>
    funext u d
    exact (phase w p j).app_zero ((u t).2,d)
  | cons s ss ih =>
    funext u d
    have a := congrFun (congrFun ih u) d
    have b := congrArg (fun f : A K w => f.app (focus x u t s) ((u t).2,d)) (h (u t).1 s)
    have e := congrFun (p.add j (fun z => (M (u t).1 s).app (focus x u t s) ((u t).2,z))
      (atTick t M ss x u)) d
    apply e.trans
    have plus {x y z r : K} (l : x = y) (h : z = r) : x+z = y+r := by rw [l,h]
    exact plus b a

def realDefect (w : Nat) (a : K) (g : Nat) (base : Nat → Nat) : Defect (Controls w) K where
  apply j t := atTick t (fun r s => Rk w a g (base j) (r.val+1) (s.val+1)) (List.finRange 16)
  add _ _ := tick_add _ _ _
  pass p st j t x := tick_pass t _ _ p j (fun _ _ => naturalR st ..) x

#print axioms realDefect
end KeySpace.Contact
end


section
namespace KeySpace.Contact
open Lean.Grind Lean.Grind.Semiring Graph PhaseClock EntryClock Chirp
variable {K : Type} [CommRing K] {w : Nat} {x y : A K w}

inductive Local : A K w → Prop where
 | single {i : Nat} {x : A K w} : Built i x → Local x
 | mul {x y : A K w} : Local x → Local y → Local (x*y)
 | neg {x : A K w} : Local x → Local (-x)

theorem spanLocal (e : Nat → Nat) (l n : Nat) : Local (spanD K w e l n) := by
  induction n with
  | zero =>
    rw [spanD,← dd w e 0]
    exact .single ((Built.D ..).mul (Built.D ..))
  | succ n ih => exact .mul ih (.single (Built.D ..))

theorem localH (w : Nat) (a : K) (e : Nat → Nat) (i : Nat) : Local (Hk w a e i) :=
  .mul (spanLocal ..) (.single (Built.X ..))
theorem localR (w : Nat) (a : K) (g k i j : Nat) : Local (Rk w a g k j i) :=
  .neg (.mul (.mul (localH ..) (.single (Built.T w 0 a g k))) (localH ..))

def first (x : A K w) : Op K (Keys w × Keys w × Nat) where
  app f u := x.app (fun p => f (p.1,u.2.1,p.2)) (u.1,u.2.2)
  linear f g u := x.linear (fun p => f (p.1,u.2.1,p.2)) (fun p => g (p.1,u.2.1,p.2)) _

def second (x : A K w) : Op K (Keys w × Keys w × Nat) where
  app f u := x.app (fun p => f (u.1,p)) u.2
  linear f g u := x.linear (fun p => f (u.1,p)) (fun p => g (u.1,p)) _

theorem acrossBanks {i j : Nat} (p : Built i x) (q : Built j y) :
    first x * second y = second y * first x := by
  induction p with
  | zero =>
    have e : first (0 : A K w) = 0 := Op.point (fun _ _ => rfl)
    rw [e,mul_zero,zero_mul]
  | @add x y _ _ a c =>
    have e : first (x+y) = first x + first y := Op.point (fun _ _ => rfl)
    rw [e,right_distrib,left_distrib,a,c]
  | @mul x y _ _ a c =>
    have e : first (x*y) = first x * first y := Op.point (fun _ _ => rfl)
    rw [e,mul_assoc,c,← mul_assoc,a,mul_assoc]
  | leaf m d f =>
    induction q with
    | zero =>
      have e : second (0 : A K w) = 0 := Op.point (fun _ _ => rfl)
      rw [e,mul_zero,zero_mul]
    | @add x y _ _ a c =>
      have e : second (x+y) = second x + second y := Op.point (fun _ _ => rfl)
      rw [e,right_distrib,left_distrib,a,c]
    | @mul x y _ _ a c =>
      have e : second (x*y) = second x * second y := Op.point (fun _ _ => rfl)
      rw [e];exact slide a c
    | leaf n e g =>
      apply Op.point;rintro z ⟨u,v,a⟩
      simp only [Op.mul_apply,first,second,atom,row,← mul_assoc]
      rw [Pair.exchange,CommRing.mul_comm (f _)]

theorem Local.independent (p : Local x) (q : Local y) :
    first x * second y = second y * first x := by
  induction p with
  | @mul x z _ _ a c =>
    have e : first (x*z) = first x * first z := Op.point (fun _ _ => rfl)
    rw [e,mul_assoc,c,← mul_assoc,a,mul_assoc]
  | @neg x _ a =>
    have e : first (-x) = -first x := Op.point (fun _ _ => rfl)
    rw [e,Ring.neg_mul,Ring.mul_neg,a]
  | single b =>
    induction q with
    | @mul x z _ _ a c =>
      have e : second (x*z) = second x * second z := Op.point (fun _ _ => rfl)
      rw [e];exact slide a c
    | @neg x _ a =>
      have e : second (-x) = -second x := Op.point (fun _ _ => rfl)
      rw [e,Ring.neg_mul,Ring.mul_neg,a]
    | single d => exact acrossBanks b d

#print axioms Local.independent
end KeySpace.Contact

namespace KeySpace.Contact
open Lean.Grind Lean.Grind.Semiring Graph PhaseClock EntryClock Chirp
variable {K : Type} [CommRing K] {w t u : Nat}
abbrev Matrix (K : Type) [CommRing K] (w : Nat) := Fin 16 → Fin 16 → A K w
def headAt (t : Nat) (M : Matrix K w) (s : Fin 16) (x : Data (Controls w) K) :
    Data (Controls w) K :=
  fun r d => (M (r t).1 s).app (focus x r t s) ((r t).2,d)
variable {M N : Matrix K w}

theorem head_add (t : Nat) (M : Matrix K w) (s : Fin 16) :
    Additive (headAt t M s) := by
  intro x y
  funext r d
  exact Op.linear _ (focus x r t s) (focus y r t s) _

theorem head_swap (ne : t ≠ u) (h : ∀ r s, Local (M r s)) (k : ∀ r s, Local (N r s))
    (s l : Fin 16) (x : Data (Controls w) K) :
    headAt t M s (headAt u N l x) = headAt u N l (headAt t M s x) := by
  funext r d
  let f := fun z : Keys w × Keys w × Nat =>
    x (put (put r t (s,z.1)) u (l,z.2.1)) z.2.2
  have e := congrArg (fun a : Op K (Keys w × Keys w × Nat) =>
    a.app f ((r t).2,(r u).2,d)) ((h (r t).1 s).independent (k (r u).1 l))
  have z (a b : Box w) : put (put r u b) t a = put (put r t a) u b := by
    funext i;unfold put;split <;> split <;> grind
  have lt (a : Box w) : put r u a t = r t := by simp [put,ne]
  have lu (a : Box w) : put r t a u = r u := by simp [put,Ne.symm ne]
  unfold headAt focus
  simp only [lt,lu,z]
  exact e

theorem head_tick (ne : t ≠ u) (h : ∀ r s, Local (M r s)) (k : ∀ r s, Local (N r s))
    (s : Fin 16) (ls : List (Fin 16)) (x : Data (Controls w) K) :
    headAt t M s (atTick u N ls x) = atTick u N ls (headAt t M s x) := by
  induction ls with
  | nil => funext r d; exact Op.app_zero (M (r t).1 s) ((r t).2,d)
  | cons l ls ih =>
    change headAt t M s (headAt u N l x + atTick u N ls x) =
      headAt u N l _ + atTick u N ls _
    rw [head_add,head_swap ne h k,ih]

theorem tick_swap (ne : t ≠ u) (h : ∀ r s, Local (M r s)) (k : ∀ r s, Local (N r s))
    (ss ls : List (Fin 16)) (x : Data (Controls w) K) :
    atTick t M ss (atTick u N ls x) = atTick u N ls (atTick t M ss x) := by
  induction ss with
  | nil =>
    have a := tick_add u N ls 0 0
    rw [show (0 + 0 : Data (Controls w) K) = 0 by funext r d;exact add_zero _] at a
    funext r d
    have b := congrFun (congrFun a r) d
    change atTick u N ls 0 r d = atTick u N ls 0 r d + atTick u N ls 0 r d at b
    change 0 = atTick u N ls 0 r d
    grind
  | cons s ss ih =>
    change headAt t M s _ + atTick t M ss _ =
      atTick u N ls (headAt t M s x + atTick t M ss x)
    rw [tick_add,head_tick ne h k,ih]

theorem defect_swap (ne : t ≠ u) (w : Nat) (a : K) (g : Nat) (base : Nat → Nat)
    (i j : Nat) (x : Data (Controls w) K) :
    let R := (realDefect w a g base).apply
    R i t (R j u x) = R j u (R i t x) :=
  tick_swap ne (fun _ _ => localR ..) (fun _ _ => localR ..) _ _ x

#print axioms defect_swap
end KeySpace.Contact

namespace KeySpace.Contact
open Lean.Grind Lean.Grind.Semiring Chirp Graph
variable {K : Type} [CommRing K] {i j : Nat}


def prepared (w : Nat) (e : Nat → Nat) (i j : Nat) (p : A K w) :=
  Sk w i j * p * (Dk w e i * interior K w e i j) * (p * Sk w i j)

def freeEntry (w : Nat) (a : K) (e : Nat → Nat) (j i : Nat) :=
  if i = j then 0 else
  if i < j then -prepared w e i j (Kk w a i) else -prepared w e j i (Kk w a j)

theorem physicalMarked (g k w : Nat) (fit : w ≤ g) (a : K) (ha : a+a=1)
    (hi : 0 < i) (hj : 0 < j) :
    let e := place g k w
    prepared w e 0 j (Kk w a 0) * (-Dk w e 0) * prepared w e 0 i (Qk w a 0) =
      Rk w a g k j i := by
  intro e
  rw [prepared,prepared,rawQ w a ha (linear g k w fit) hi,rawK g k w fit a ha hj]
  exact marked g k w fit a ha hj i

theorem physicalFree (g k w : Nat) (fit : w ≤ g) (a : K) (ha : a+a=1)
    (hi : 0 < i) (hj : 0 < j) :
    freeEntry w a (place g k w) j i =
      (if i = j then Tk w a g k else 0) + Rk w a g k j i := by
  rw [freeEntry]
  split
  · rename_i h
    subst i
    rw [diagonal _ _ _ a ha]
    grind
  · rename_i h
    rw [add_comm,add_zero]
    split
    · rename_i e
      rw [prepared,rawK g k w fit a ha e,off g k w fit a ha hi e]
    · have e : j < i := by omega
      rw [prepared,rawK g k w fit a ha e,symmetric g k w fit a j i,off g k w fit a ha hj e]

theorem physicalVote (g k w : Nat) (fit : w ≤ g) (a : K) (ha : a+a=1)
    (hi : 0 < i) (hj : 0 < j) (α β : K) :
    (if i = j then Op.scalar α else 0) + Op.scalar β * freeEntry w a (place g k w) j i =
      (if i = j then Op.scalar α + Op.scalar β * Tk w a g k else 0) +
      Op.scalar β * Rk w a g k j i := by
  rw [physicalFree g k w fit a ha hi hj,left_distrib]
  split
  · rw [add_assoc]
  · rw [mul_zero,← add_assoc,add_zero]

theorem freeLocal (w : Nat) (a : K) (g k : Nat) (fit : w ≤ g) (ha : a+a=1)
    (hi : 0 < i) (hj : 0 < j) :
    Local (freeEntry w a (place g k w) j i) := by
  by_cases h : i=j
  · simp only [freeEntry,h,ite_true]
    exact .single (i:=0) .zero
  · rw [physicalFree _ _ _ fit _ ha hi hj]
    simp only [h,ite_false,add_comm (0 : A K w),add_zero]
    exact localR ..

#print axioms physicalMarked
#print axioms physicalVote
#print axioms freeLocal
end KeySpace.Contact

namespace KeySpace.Contact
open Lean.Grind Lean.Grind.Semiring Graph Chirp
variable {K : Type} [CommRing K] {w t u : Nat}
abbrev AllKeys (w : Nat) := Nat → Keys w
abbrev All (K : Type) [CommRing K] (w : Nat) := Op K (AllKeys w × Nat)

def replace (r : AllKeys w) (t : Nat) (v : Keys w) : AllKeys w :=
  fun s => if s=t then v else r s

def bankAt (t : Nat) (x : A K w) : All K w where
  app f u := x.app (fun z => f (replace u.1 t z.1,z.2)) (u.1 t,u.2)
  linear f g u := x.linear (fun z => f (replace u.1 t z.1,z.2))
    (fun z => g (replace u.1 t z.1,z.2)) _

theorem bankMul (t : Nat) (x y : A K w) :
    bankAt t x * bankAt t y = bankAt t (x*y) := by
  apply Op.point;rintro f ⟨r,d⟩
  have a (v : Keys w) : replace r t v t = v := by simp [replace]
  have b (v z : Keys w) : replace (replace r t v) t z = replace r t z := by
    funext i;by_cases h : i=t <;> simp [replace,h]
  simp only [Op.mul_apply,bankAt,a,b]

theorem bankOne (t : Nat) : bankAt t (1 : A K w) = 1 := by
  apply Op.point;rintro f ⟨r,d⟩
  have a : replace r t (r t) = r := by funext i;unfold replace;split <;> grind
  simp only [bankAt,Op.one_apply,a]

theorem bankSwap {x y : A K w} (ne : t ≠ u) (h : Local x) (k : Local y) :
    bankAt t x * bankAt u y = bankAt u y * bankAt t x := by
  apply Op.point;rintro f ⟨r,d⟩
  let z := fun a : Keys w × Keys w × Nat => f (replace (replace r t a.1) u a.2.1,a.2.2)
  have e := congrArg (fun a : Op K (Keys w × Keys w × Nat) =>
    a.app z (r t,r u,d)) (h.independent k)
  have sw (a b : Keys w) : replace (replace r u b) t a = replace (replace r t a) u b := by
    funext i;unfold replace;split <;> split <;> grind
  have lt (a : Keys w) : replace r u a t = r t := by simp [replace,ne]
  have lu (a : Keys w) : replace r t a u = r u := by simp [replace,Ne.symm ne]
  simp only [Op.mul_apply,bankAt,lt,lu,sw]
  exact e

theorem scalarLocal (w : Nat) (a : K) : Local (Op.scalar a : A K w) := by
  have e : (Op.scalar a : A K w) = atom w 0 0 (fun _ => 0) (fun _ => a) := by
    apply Op.point;rintro f ⟨u,d⟩
    simp only [Op.scalar_apply,atom,row,Nat.xor_zero,bump,stay]
  rw [e];exact .single (.leaf ..)

theorem unitLocal (K : Type) [CommRing K] (w : Nat) : Local (1 : A K w) := by
  rw [← dd w id 0];exact .single ((Built.D ..).mul (Built.D ..))

theorem prepLocal (e : Nat → Nat) (i j : Nat) (a : K) (ha : a+a=1)
    (he : embedding e) (hi : i < j) : Local (prepared w e i j (Qk w a i)) := by
  rw [prepared,rawQ _ _ ha he hi]
  exact .mul (.single (Built.X ..)) (.mul (spanLocal ..) (.single (Built.X ..)))

theorem prepBack (g k w : Nat) (fit : w ≤ g) (i j : Nat) (a : K) (ha : a+a=1)
    (hi : i < j) : Local (prepared w (place g k w) i j (Kk w a i)) := by
  rw [prepared,rawK _ _ _ fit _ ha hi]
  exact .mul (.single (((Built.key ..).mul (Built.D ..)).mul (Built.key ..)))
    (.mul (spanLocal ..) (.single (Built.X ..)))
#print axioms bankSwap
end KeySpace.Contact

namespace KeySpace.Contact
open Lean.Grind Lean.Grind.Semiring Graph Chirp
variable {K V : Type} [CommRing K] {g w : Nat} {a : K}

structure Tick (K : Type) where
  time : Nat
  leaf : Nat
  src : Fin 16
  dst : Fin 16
  marked : Bool
  α : K
  β : K

namespace Tick
variable (x : Tick K)
def i := x.src.val+1
def j := x.dst.val+1
def f (g w : Nat) (a : K) : A K w :=
  let e := place g x.leaf w
  if x.marked then prepared w e 0 x.i (Qk w a 0) * Op.scalar x.β
  else if x.i = x.j then Op.scalar x.α
  else freeEntry w a e x.j x.i * Op.scalar x.β

def m (g w : Nat) : A K w :=
  if x.marked then -Dk w (place g x.leaf w) 0 else 1

def r (g w : Nat) (a : K) : A K w :=
  if x.marked then prepared w (place g x.leaf w) 0 x.j (Kk w a 0) else 1

def target (g w : Nat) (a : K) : A K w :=
  if x.marked then Rk w a g x.leaf x.j x.i * Op.scalar x.β
  else if x.i = x.j then Op.scalar x.α
  else Rk w a g x.leaf x.j x.i * Op.scalar x.β

theorem eq (fit : w ≤ g) (ha : a+a=1) :
    x.target g w a = x.r g w a * x.m g w * x.f g w a := by
  have hi : 0 < x.i := Nat.succ_pos _
  have hj : 0 < x.j := Nat.succ_pos _
  simp only [target,r,m,f]
  split
  · rw [← mul_assoc,physicalMarked g x.leaf w fit a ha hi hj]
  · rw [one_mul,one_mul]
    split
    · rfl
    · rename_i ne
      rw [physicalFree g x.leaf w fit a ha hi hj]
      simp only [ne,ite_false,add_comm (0 : A K w),add_zero]

theorem local_f (fit : w ≤ g) (ha : a+a=1) : Local (x.f g w a) := by
  unfold f;dsimp only
  split
  · exact .mul (prepLocal _ _ _ _ ha (linear _ _ _ fit) (Nat.succ_pos _)) (scalarLocal ..)
  · split
    · exact scalarLocal ..
    · exact .mul (freeLocal _ _ _ _ fit ha (Nat.succ_pos _) (Nat.succ_pos _)) (scalarLocal ..)
theorem local_m (g w : Nat) : Local (x.m g w) := by
  unfold m;split
  · exact .neg (.single (Built.D ..))
  · exact unitLocal ..
theorem local_r (fit : w ≤ g) (ha : a+a=1) : Local (x.r g w a) := by
  unfold r;split
  · exact prepBack _ _ _ fit _ _ _ ha (Nat.succ_pos _)
  · exact unitLocal ..
end Tick

#print axioms Tick.eq
end KeySpace.Contact

namespace Patch.Clock.Record

def wire : List Nat → List Nat → Nat
  | w::ws, v::vs => v + 2^w * wire ws vs
  | _, _ => 0

theorem fields (fs : List Field) :
    wire (fs.map Field.width) (fs.map Field.value) = pack fs ∧
    (fs.map Field.width).sum = bits fs := by
  induction fs with
  | nil => exact ⟨rfl,rfl⟩
  | cons f fs ih => simp only [List.map_cons,wire,ih.1,ih.2,pack,List.sum_cons,bits,and_self]

theorem recover {ws vs : List Nat} (h : Valid ws vs) :
    unpack ws (wire ws vs) = vs ∧ wire ws vs < 2^ws.sum := by
  obtain ⟨fs,rfl,rfl⟩ := h
  rw [(fields fs).1,(fields fs).2]
  exact ⟨recover_fields fs,pack_lt fs⟩

def low : Nat → Nat → List Bool
  | 0, _ => []
  | k+1, r => (r%2 == 1) :: low k (r/2)

theorem maskLow (bs : List Bool) : low bs.length (maskValue bs) = bs := by
  induction bs with
  | nil => rfl
  | cons a bs ih =>
    cases a <;> rw [List.length_cons,maskValue,low] <;>
      simp [Nat.add_mul_mod_self_left, Nat.add_mul_div_left,ih]

def fill (b : Nat) (bs : List Bool) :=
  244*b - (64*b + b + 4*b + (gaps bs).sum + 4*(64*b-marks bs))

def schema (b : Nat) (bs : List Bool) :=
  64*b :: b :: 4*b :: (gaps bs ++ fill b bs :: List.replicate (64*b-marks bs) 4)

def offset (b : Nat) := 2^(256*b)

def emit (b : Nat) (bs : List Bool) (d m : Nat) (ds ss : List Nat) :=
  offset b + wire (schema b bs) (maskValue bs :: d :: m :: (ds ++ 0 :: ss))

abbrev View := List Bool × Nat × List Nat × List Nat

def read (b r : Nat) : View :=
  let u := r - offset b
  let bs := low (64*b) (u % 2^(64*b))
  match unpack (schema b bs) u with
  | _ :: d :: m :: xs =>
    let k := (gaps bs).length
    (bs,d,m :: restore m (xs.take k),xs.drop (k+1))
  | _ => (bs,0,[],[])

variable {b d m : Nat} {bs : List Bool} {ds ss : List Nat}

theorem join {a x y z : List Nat} (h : Valid a x) (k : Valid y z) :
    Valid (a++y) (x++z) := by
  obtain ⟨f,rfl,rfl⟩ := h
  obtain ⟨g,rfl,rfl⟩ := k
  exact ⟨f++g,List.map_append,List.map_append⟩

theorem count {ws vs : List Nat} (h : Valid ws vs) : ws.length = vs.length := by
  obtain ⟨fs,rfl,rfl⟩ := h
  simp

theorem fours (n : Nat) : (List.replicate n 4).sum = 4*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.sum_cons,ih]; omega

theorem encode (len : bs.length = 64*b) (many : 29*b ≤ marks bs)
    (hd : d < 2^b) (hm : m < 2^(4*b)) (hg : Valid (gaps bs) ds)
    (hs : Valid (List.replicate (64*b-marks bs) 4) ss) :
    let r := emit b bs d m ds ss
    offset b ≤ r ∧ r < offset b + 2^(244*b) ∧
    read b r = (bs,d,m :: restore m ds,ss) := by
  have hl := maskBound bs
  rw [len] at hl
  have h : Valid (schema b bs) (maskValue bs :: d :: m :: (ds ++ 0 :: ss)) :=
    validCons hl (validCons hd (validCons hm (join hg
      (validCons (Nat.pow_pos (by decide)) hs))))
  obtain ⟨hu,hb⟩ := recover h
  have size : (schema b bs).sum = 244*b := by
    have w := mask_rank_width len many
    simp only [schema,List.sum_cons,List.sum_append,fours,fill]
    omega
  rw [size] at hb
  refine ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hb _,?_⟩
  have first : low (64*b) (wire (schema b bs)
      (maskValue bs :: d :: m :: (ds ++ 0 :: ss)) % 2^(64*b)) = bs := by
    rw [schema,wire,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl,← len,maskLow]
  simp only [read,emit,Nat.add_sub_cancel_left,first,hu,count hg,List.take_left,
    ← List.drop_drop,List.drop_left]
  rfl

def fragment (b r : Nat) : Option Nat :=
  if r < offset b then none else some (read b r).2.1

theorem actual {i c x n : Nat} {pre xs post : Ticks}
    (h : Walk x n (pre ++ (xs ++ post))) (len : xs.length ≤ 64*b)
    (enough : 29*b ≤ marks (mask xs)) (hm : m < 2^(4*b))
    (first : (xs.filterMap id).head? = some m)
    (hs : Valid (List.replicate (64*b-marks (mask xs)) 4) ss) :
    let bs := mask (xs ++ List.replicate (64*b-xs.length) none)
    let r := emit b bs (digit (2^b) i c) m (changes xs) ss
    offset b ≤ r ∧ r < offset b + 2^(244*b) ∧
      fragment b r = some (digit (2^b) i c) ∧
      read b r = (bs,digit (2^b) i c,xs.filterMap id,ss) := by
  intro bs r
  obtain ⟨h1,hl,he,hg,h2⟩ := receipt h len enough
  have restore_first : m :: restore m (changes xs) = xs.filterMap id := by
    clear h len enough hs hl he hg h1 h2 r bs
    induction xs with
    | nil => contradiction
    | cons a xs ih =>
      cases a with
      | none => exact ih first
      | some y =>
        change some y = some m at first
        obtain rfl := Option.some.inj first
        rw [changes,restore_later]; rfl
  have hd : digit (2^b) i c < 2^b := Nat.mod_lt _ (Nat.pow_pos (by decide))
  obtain ⟨a,e,j⟩ := encode hl (he.symm ▸ enough) hd hm hg (he.symm ▸ hs)
  change offset b ≤ r at a
  change read b r = (bs,_,_,_) at j
  rw [restore_first] at j
  exact ⟨a,e,by simp only [fragment,Nat.not_lt.mpr a,ite_false,j],j⟩
#print axioms actual
end Patch.Clock.Record

namespace Patch.Clock.Record

abbrev Keep := Sum Nat (List Bool × List Nat × List Nat)

def kept (b r : Nat) : Keep :=
  if r < offset b then .inl r else
    let v := read b r
    .inr (v.1,v.2.2)

def diffs (xs : List Nat) := changes (xs.map some)

theorem later_map (ts : Ticks) (m : Nat) :
    later m ((ts.filterMap id).map some) = later m ts := by
  induction ts generalizing m with
  | nil => rfl
  | cons a ts ih =>
    cases a with
    | none => exact ih m
    | some v => exact congrArg (List.cons (m ^^^ v)) (ih v)

theorem diffs_ok (ts : Ticks) : diffs (ts.filterMap id) = changes ts := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    cases a with
    | none => exact ih
    | some v => exact later_map ts v

def send (b i : Nat) : Nat → List Keep → List Nat
  | _, [] => []
  | c, .inl r :: xs => r :: send b i c xs
  | c, .inr (bs,leaves,ss) :: xs =>
    emit b bs (digit (2^b) i c) (leaves.headD 0) (diffs leaves) ss :: send b i (c+1) xs

inductive Legal (b : Nat) : Keep → Prop where
  | ordinary {r} : r < offset b → Legal b (.inl r)
  | marked {x n m : Nat} {pre xs post : Ticks} {ss : List Nat} :
    Walk x n (pre ++ (xs ++ post)) → xs.length ≤ 64*b → 29*b ≤ marks (mask xs) →
    m < 2^(4*b) → (xs.filterMap id).head? = some m →
    Valid (List.replicate (64*b-marks (mask xs)) 4) ss →
    Legal b (.inr (mask (xs ++ List.replicate (64*b-xs.length) none),xs.filterMap id,ss))

variable {b i j c q w D u : Nat} {xs ys : List Keep}

theorem replay (i c : Nat) (ok : ∀ a ∈ xs, Legal b a) :
    let rs := send b i c xs
    let fs := rs.map (fragment b)
    rs.map (kept b) = xs ∧ Pass (2^b) i c fs (c+flags fs) ∧
    ∀ r ∈ rs, r < offset b + 2^(244*b) := by
  induction xs generalizing c with
  | nil => exact ⟨rfl,.done _,by simp [send]⟩
  | cons a xs ih =>
    have tail := fun c => ih c (fun y hy => ok y (.tail _ hy))
    cases ok a (.head _) with
    | @ordinary r hr =>
      obtain ⟨a,p,h⟩ := tail c
      simp only [send,List.map_cons,show kept b r = .inl r by simp [kept,hr],
        show fragment b r = none by simp [fragment,hr],flags]
      refine ⟨congrArg (List.cons _) a,.ordinary p,?_⟩
      intro y hy
      exact (List.mem_cons.mp hy).elim (fun e => e.symm ▸ Nat.lt_of_lt_of_le hr (Nat.le_add_right _ _)) (h y)
    | @marked x n m pre ts post ss hw hl he hm hf hs =>
      obtain ⟨a,p,h⟩ := tail (c+1)
      have head : (ts.filterMap id).headD 0 = m := by
        cases e : ts.filterMap id with
        | nil => simp [e] at hf
        | cons v vs => simp [e] at hf; exact hf
      obtain ⟨l,r,z,v⟩ := actual (i:=i) (c:=c) hw hl he hm hf hs
      simp only [send,List.map_cons,head,diffs_ok,z,flags]
      refine ⟨?_,?_,?_⟩
      · simp only [a,kept,Nat.not_lt.mpr l,ite_false,v]
      · rw [← Nat.add_assoc,Nat.add_right_comm]
        exact .marked p
      · intro y hy
        exact (List.mem_cons.mp hy).elim (fun e => e.symm ▸ r) (h y)

theorem unique (ok : ∀ a ∈ xs, Legal b a) (other : ∀ a ∈ ys, Legal b a)
    (same : send b i c xs = send b j c ys) : xs = ys := by
  rw [← (replay i c ok).1,← (replay j c other).1,same]

theorem matching (ok : ∀ a ∈ xs, Legal b a)
    (back : Pass (2^b) j 0 ((send b i 0 xs).map (fragment b)) u)
    (hi : i < q) (hj : j < q) (hq : q ≤ 2^w) (hd : 64*w ≤ D)
    (hb : 0 < b) (accept : threshold D b ≤ flags ((send b i 0 xs).map (fragment b))) :
    let rs := send b i 0 xs
    i = j ∧ code (2^b) (rs.map (fragment b)) % q = i ∧
    send b j 0 (rs.map (kept b)) = rs := by
  obtain ⟨recov,p,_⟩ := replay i 0 ok
  obtain ⟨_,e,f⟩ := clock_matching p back hi hj hq hd hb (by rw [Nat.zero_add]; exact accept)
  exact ⟨e,f,by rw [recov,e]⟩

#print axioms replay
#print axioms unique
#print axioms matching
end Patch.Clock.Record

namespace Patch.Clock.Record
variable {b n x k : Nat}


abbrev Slot (b : Nat) := Option (Fin (2^(4*b))) × Fin 16
abbrev Tape (b : Nat) := List (Slot b)

def ticks (ys : Tape b) : Ticks := ys.map fun y => y.1.map Fin.val

def shorts (ys : Tape b) := ys.map fun y => y.2.val

def free : Tape b → List Nat
  | [] => []
  | (none,u)::ys => u.val :: free ys
  | (some _,_)::ys => free ys

def hits (ys : Tape b) := marks (mask (ticks ys))

theorem valid_shorts (ys : Tape b) :
    Valid (List.replicate ys.length 4) (shorts ys) := by
  induction ys with
  | nil => exact validNil
  | cons y ys ih =>
    rw [List.length_cons,List.replicate_succ]
    exact validCons y.2.isLt ih

theorem valid_free (ys : Tape b) :
    hits ys ≤ ys.length ∧ Valid (List.replicate (ys.length - hits ys) 4) (free ys) := by
  induction ys with
  | nil => exact ⟨Nat.le_refl _,validNil⟩
  | cons y ys ih =>
    obtain ⟨a,u⟩ := y
    obtain ⟨hl,hv⟩ := ih
    cases a with
    | none =>
      change hits ys ≤ ys.length+1 ∧
        Valid (List.replicate (ys.length+1-hits ys) 4) (u.val :: free ys)
      rw [show ys.length+1-hits ys = ys.length-hits ys+1 by omega,List.replicate_succ]
      exact ⟨by omega,validCons u.isLt hv⟩
    | some v =>
      change hits ys + 1 ≤ ys.length+1 ∧
        Valid (List.replicate (ys.length+1-(hits ys+1)) 4) (free ys)
      rw [Nat.add_sub_add_right]
      exact ⟨by omega,hv⟩

theorem first_hit (ys : Tape b) (h : hits ys ≠ 0) :
    ∃ m, m < 2^(4*b) ∧ ((ticks ys).filterMap id).head? = some m := by
  induction ys with
  | nil => exact False.elim (h rfl)
  | cons y ys ih =>
    obtain ⟨a,u⟩ := y
    cases a with
    | none => exact ih h
    | some v => exact ⟨v.val,v.isLt,rfl⟩

def retain (ys : Tape b) : Keep :=
  if hits ys = 0 then .inl (wire (List.replicate (64*b) 4) (shorts ys))
  else .inr (mask (ticks ys),(ticks ys).filterMap id,free ys)

def allowed (ys : Tape b) := hits ys == 0 || decide (29*b ≤ hits ys)

theorem block {ys : Tape b} (h : Walk x k (ticks ys)) (len : ys.length = 64*b)
    (ok : allowed ys = true) : Legal b (retain ys) := by
  unfold retain
  split
  · apply Legal.ordinary
    have hv := (recover (valid_shorts ys)).2
    rw [fours,len,show 4*(64*b) = 256*b by omega] at hv
    exact hv
  · rename_i ne
    obtain ⟨m,hm,hf⟩ := first_hit ys ne
    have enough : 29*b ≤ hits ys := by simpa [allowed,ne] using ok
    have hl : (ticks ys).length = 64*b := by simpa [ticks]
    have hv := (valid_free ys).2
    rw [len] at hv
    have a := Legal.marked (pre:=[]) (xs:=ticks ys) (post:=[]) (x:=x) (n:=k)
      (by simpa using h) (Nat.le_of_eq hl) enough hm hf hv
    simpa only [hl,Nat.sub_self,List.replicate_zero,List.append_nil] using a


def padded (ys : Tape b) (us : List (Fin 16)) : Tape b :=
  ys ++ us.map (fun u => (none,u))

theorem padding (ys : Tape b) (us : List (Fin 16)) :
    ticks (padded ys us) = ticks ys ++ List.replicate us.length none ∧
    free (padded ys us) = free ys ++ us.map Fin.val := by
  induction ys with
  | nil =>
    induction us with
    | nil => exact ⟨rfl,rfl⟩
    | cons u us ih => exact ⟨congrArg (List.cons none) ih.1,congrArg (List.cons u.val) ih.2⟩
  | cons y ys ih =>
    obtain ⟨a,u⟩ := y
    refine ⟨congrArg (List.cons (a.map Fin.val)) ih.1,?_⟩
    cases a with
    | none => exact congrArg (List.cons u.val) ih.2
    | some => exact ih.2

#print axioms block
#print axioms padding
end Patch.Clock.Record

namespace Patch.Clock.Record
variable {b n x k i c j q D w u : Nat} {ys : Tape b} {us : List (Fin 16)}

abbrev Visible := Option Nat × Option Nat

def view (y : Slot b) : Visible :=
  match y.1 with
  | some v => (some v.val,none)
  | none => (none,some y.2.val)

def weave : List Bool → List Nat → List Nat → List Visible
  | true::bs, v::vs, ss => (some v,none) :: weave bs vs ss
  | false::bs, vs, s::ss => (none,some s) :: weave bs vs ss
  | _, _, _ => []

def expose (b : Nat) : Keep → List Visible
  | .inl r => (unpack (List.replicate (64*b) 4) r).map fun s => (none,some s)
  | .inr (bs,vs,ss) => weave bs vs ss

theorem weave_view (ys : Tape b) :
    weave (mask (ticks ys)) ((ticks ys).filterMap id) (free ys) = ys.map view := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨a,s⟩ := y
    cases a with
    | none => exact congrArg (List.cons (none,some s.val)) ih
    | some v => exact congrArg (List.cons (some v.val,none)) ih

theorem plain_view (ys : Tape b) (h : hits ys = 0) :
    (shorts ys).map (fun s => (none,some s) : Nat → Visible) = ys.map view := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨a,s⟩ := y
    cases a with
    | none => exact congrArg (List.cons (none,some s.val)) (ih h)
    | some v => exact False.elim (Nat.succ_ne_zero (hits ys) h)

theorem expose_retain (len : ys.length = 64*b) : expose b (retain ys) = ys.map view := by
  unfold retain
  split
  · rename_i h
    have v := (recover (valid_shorts ys)).1
    rw [len] at v
    rw [expose,v,plain_view ys h]
  · exact weave_view ys

def blocks : Nat → Tape b → List (Tape b)
  | 0, _ => []
  | d+1, ts => ts.take (64*b) :: blocks d (ts.drop (64*b))

theorem partition (walk : Walk x k (ticks ys)) (len : ys.length = 64*b*n)
    (ok : (blocks n ys).all allowed = true) :
    let ks := (blocks n ys).map retain
    (∀ a ∈ ks, Legal b a) ∧ ks.flatMap (expose b) = ys.map view := by
  induction n generalizing x k ys with
  | zero =>
    have e : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ys
    exact ⟨by simp [blocks],rfl⟩
  | succ n ih =>
    rw [Nat.mul_succ] at len
    have a : (ys.take (64*b)).length = 64*b := by rw [List.length_take]; omega
    have d : (ys.drop (64*b)).length = 64*b*n := by rw [List.length_drop]; omega
    have h : Walk x k (ticks (ys.take (64*b)) ++ ticks (ys.drop (64*b))) := by
      unfold ticks
      rw [← List.map_append,List.take_append_drop]
      exact walk
    obtain ⟨h1,x',k',h2⟩ := h.cut
    rw [blocks,List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨l,r⟩ := ih h2 d ok.2
    simp only [blocks,List.map_cons,List.flatMap_cons,expose_retain a,r,
      ← List.map_append,List.take_append_drop]
    refine ⟨?_,True.intro⟩
    intro y hy
    rcases List.mem_cons.mp hy with e | e
    · subst y; exact block h1 a ok.1
    · exact l y e

def physical (b n i : Nat) (ys : Tape b) (us : List (Fin 16)) :=
  send b i 0 ((blocks n (padded ys us)).map retain)

theorem full (i : Nat) (walk : Walk x k (ticks ys)) (size : ys.length + us.length = 64*b*n)
    (ok : (blocks n (padded ys us)).all allowed = true) :
    let rs := physical b n i ys us
    let fs := rs.map (fragment b)
    Pass (2^b) i 0 fs (flags fs) ∧
    (∀ r ∈ rs, r < offset b + 2^(244*b)) ∧
    (rs.map (kept b)).flatMap (expose b) =
      ys.map view ++ us.map (fun s => (none,some s.val)) ∧
    send b i 0 (rs.map (kept b)) = rs := by
  have wp : Walk x k (ticks (padded ys us)) := (padding ys us).1.symm ▸ walk.pad us.length
  have len : (padded ys us).length = 64*b*n := by simpa [padded] using size
  obtain ⟨legal,eq⟩ := partition wp len ok
  obtain ⟨back,p,range⟩ := replay i 0 legal
  rw [Nat.zero_add] at p
  refine ⟨p,range,?_,?_⟩
  · unfold physical
    rw [back,eq,padded,List.map_append,List.map_map]
    rfl
  · unfold physical; rw [back]

theorem full_match (walk : Walk x k (ticks ys)) (size : ys.length + us.length = 64*b*n)
    (ok : (blocks n (padded ys us)).all allowed = true)
    (back : Pass (2^b) j 0 ((physical b n i ys us).map (fragment b)) u)
    (hi : i < q) (hj : j < q) (hq : q ≤ 2^w) (hd : 64*w ≤ D)
    (hb : 0 < b) (accept : threshold D b ≤ flags ((physical b n i ys us).map (fragment b))) :
    let rs := physical b n i ys us
    i = j ∧ code (2^b) (rs.map (fragment b)) % q = i ∧
    send b j 0 (rs.map (kept b)) = rs := by
  obtain ⟨pass,_,_,same⟩ := full i walk size ok
  obtain ⟨_,e,f⟩ := clock_matching pass back hi hj hq hd hb accept
  exact ⟨e,f,e ▸ same⟩

theorem retained_unique {zs : Tape b} {vs : List (Fin 16)} {y l : Nat}
    (walk : Walk x k (ticks ys)) (size : ys.length + us.length = 64*b*n)
    (ok : (blocks n (padded ys us)).all allowed = true)
    (walk' : Walk y l (ticks zs)) (size' : zs.length + vs.length = 64*b*n)
    (ok' : (blocks n (padded zs vs)).all allowed = true)
    (same : physical b n i ys us = physical b n j zs vs) (len : ys.length = zs.length) :
    ys.map view = zs.map view ∧ us = vs := by
  have a := (full i walk size ok).2.2.1
  have d := (full j walk' size' ok').2.2.1
  rw [same,d] at a
  have t := congrArg (List.take ys.length) a
  have h : ys.map view = zs.map view := by
    have cut (ts : Tape b) (tx : List Visible) (l : ts.length = ys.length) :
        (ts.map view ++ tx).take ys.length = ts.map view := by
      rw [show ys.length = (ts.map view).length by simp [l],List.take_left]
    exact (cut ys _ rfl).symm.trans (t.symm.trans (cut zs _ len.symm))
  rw [← h] at a
  have e := List.append_cancel_left a
  refine ⟨h,?_⟩
  have v := congrArg (List.map (fun a : Visible => Fin.ofNat 16 (a.2.getD 0))) e
  simpa [List.map_map,Function.comp_def,Fin.ofNat,Nat.mod_eq_of_lt] using v.symm

#print axioms partition
#print axioms full
#print axioms full_match
#print axioms retained_unique
end Patch.Clock.Record

namespace Patch.Clock.Record



abbrev Route := Option (Nat × Nat)

def atHome (b : Nat) (rs : List Nat) (j : Nat) :=
  let fs := rs.map (fragment b)
  decide (advertise (2^b) j 0 (erase fs) = fs)

def routes (b q D : Nat) (rs : List Nat) : List Route :=
  let fs := rs.map (fragment b)
  if flags fs = 0 then [none] else
  if threshold D b ≤ flags fs then
    ((List.range q).filter (atHome b rs)).map fun j => some (j,code (2^b) fs % q)
  else []

theorem passes (b j : Nat) (rs : List Nat) :
    atHome b rs j = true ↔
    Pass (2^b) j 0 (rs.map (fragment b)) (flags (rs.map (fragment b))) := by
  simp only [atHome,decide_eq_true_eq]
  refine ⟨fun h => ?_,Pass.canonical⟩
  have e := (Patch.replay (2^b) j 0 (erase (rs.map (fragment b)))).2
  rw [h,Nat.zero_add] at e
  exact e

theorem just_one {i q : Nat} (hi : i < q) (f : Nat → Bool)
    (ok : f i = true) (ex : ∀ j, j < q → f j = true → i = j) :
    (List.range q).filter f = [i] := by
  induction q with
  | zero => omega
  | succ q ih =>
    rw [List.range_succ,List.filter_append]
    by_cases h : i = q
    · subst i
      have z : (List.range q).filter f = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro j e
        obtain ⟨m,p⟩ := List.mem_filter.mp e
        have a := List.mem_range.mp m
        have b := ex j (by omega) p
        omega
      simp [z,ok]
    · have no : f q ≠ true := fun a => h (ex q (by omega) a)
      rw [ih (by omega) (fun j a => ex j (by omega))]
      simp [no]

structure Ticket (b q D : Nat) where
  n : Nat
  i : Nat
  ys : Tape b
  us : List (Fin 16)
  x : Nat
  k : Nat
  w : Nat
  walk : Walk x k (ticks ys)
  size : ys.length + us.length = 64*b*n
  allowed : (blocks n (padded ys us)).all Record.allowed = true
  hi : i < q
  hq : q ≤ 2^w
  hd : 64*w ≤ D
  hb : 0 < b

namespace Ticket
variable {b q D : Nat} (T : Ticket b q D)
def ranks := physical b T.n T.i T.ys T.us
def count := flags (T.ranks.map (fragment b))
def target : List Route :=
  if T.count = 0 then [none]
  else if threshold D b ≤ T.count then [some (T.i,T.i)] else []

theorem exact_routes : routes b q D T.ranks = T.target := by
  unfold routes target count
  dsimp only
  split
  · rfl
  split
  · rename_i h
    have base := (full T.i T.walk T.size T.allowed).1
    obtain ⟨_,decode,_⟩ := full_match T.walk T.size T.allowed base T.hi T.hi T.hq T.hd T.hb h
    have eq := just_one T.hi (atHome b T.ranks) ((passes ..).mpr base) (by
      intro j hj p
      exact (full_match T.walk T.size T.allowed ((passes ..).mp p)
        T.hi hj T.hq T.hd T.hb h).1)
    rw [eq]
    change code (2^b) (T.ranks.map (fragment b)) % q = T.i at decode
    simp only [List.map_cons,List.map_nil,decode]
  · rfl
end Ticket
#print axioms Ticket.exact_routes
end Patch.Clock.Record

namespace Patch.Clock.Record
open Threshold (Mask compatible matchAll enough)
variable {b n k x : Nat} {ys : Tape b} {m : Mask} {ms : List Mask}

def select : Tape b → Mask → Tape b
  | y::vs, a::as => (if a then y.1 else none,y.2) :: select vs as
  | _,_ => []

def permit (ys : Tape b) (m : Mask) := compatible (ticks ys) m

theorem selection (h : permit ys m) :
    (select ys m).length = ys.length ∧ mask (ticks (select ys m)) = m := by
  induction ys generalizing m with
  | nil => cases m with
    | nil => exact ⟨rfl,rfl⟩
    | cons => contradiction
  | cons y vs ih =>
    cases m with
    | nil => contradiction
    | cons a ms =>
      obtain ⟨u,j⟩ := y
      cases a <;> cases u <;> try contradiction
      all_goals
        obtain ⟨e,f⟩ := ih (m:=ms) h
        exact ⟨congrArg Nat.succ e,congrArg (List.cons _) f⟩

theorem select_walk (h : permit ys m) (a : Walk x k (ticks ys)) :
    Walk x k (ticks (select ys m)) := by
  induction ys generalizing x k m with
  | nil => cases m <;> exact .done _ _
  | cons y vs ih =>
    cases m with
    | nil => exact .done _ _
    | cons c ms =>
      obtain ⟨u,j⟩ := y
      cases u with
      | none =>
        cases c
        · change Walk _ _ (none :: ticks vs) at a
          cases a with
          | idle t => exact .idle (ih h t)
          | hidden e t => exact .hidden e (ih h t)
        · contradiction
      | some v =>
        change Walk _ _ (some v.val :: ticks vs) at a
        cases a with
        | marked e t =>
          cases c
          · exact .hidden e (ih h t)
          · exact .marked e (ih h t)

theorem permit_append {zs : Tape b} {r : Mask}
    (h : permit ys m) (k : permit zs r) :
    permit (ys ++ zs) (m ++ r) ∧
    select (ys ++ zs) (m ++ r) = select ys m ++ select zs r := by
  induction ys generalizing m with
  | nil => cases m with
    | nil => exact ⟨k,rfl⟩
    | cons => contradiction
  | cons y vs ih =>
    cases m with
    | nil => contradiction
    | cons c ms =>
      obtain ⟨u,j⟩ := y
      cases c <;> cases u <;> try contradiction
      all_goals
        obtain ⟨p,e⟩ := ih (m:=ms) h
        exact ⟨p,congrArg (List.cons _) e⟩

theorem marks_eq (m : Mask) : marks m = Threshold.marks m := by
  induction m with
  | nil => rfl
  | cons d m ih => cases d <;> simp only [marks,Threshold.marks,ih]

#print axioms select_walk
end Patch.Clock.Record
end


section
namespace Patch.Clock.Record
open Threshold (Mask matchAll enough)
variable {b n x k i : Nat} {ys : Tape b} {ms : List Mask}

def signals (n : Nat) (ys : Tape b) := (blocks n ys).map ticks

def markedCount : List Keep → Nat
  | [] => 0
  | .inl _ :: ks => markedCount ks
  | .inr _ :: ks => markedCount ks + 1

theorem count_read (b : Nat) (rs : List Nat) :
    flags (rs.map (fragment b)) = markedCount (rs.map (kept b)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : r < offset b
    · simp only [List.map_cons,fragment,kept,h,ite_true,flags,markedCount,ih]
    · simp only [List.map_cons,fragment,kept,h,ite_false,flags,markedCount,ih]

theorem legalEnough {t a : Nat} (h : Threshold.keep t a ms = true) : enough t ms = true := by
  simp only [Threshold.keep,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at h
  rcases h with h|h
  · induction ms with
    | nil => rfl
    | cons m ms ih =>
      rw [Threshold.flags] at h
      split at h
      · rename_i z; simp [enough,z,ih h]
      · omega
  · exact h.2

theorem selected_blocks (len : ys.length = 64*b*n)
    (ok : matchAll (signals n ys) ms) (pass : enough (29*b) ms = true) :
    permit ys ms.flatten ∧
    (blocks n (select ys ms.flatten)).all allowed = true ∧
    markedCount ((blocks n (select ys ms.flatten)).map retain) = Threshold.flags ms := by
  induction n generalizing ys ms with
  | zero =>
    have h : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ys
    cases ms with
    | nil => exact ⟨trivial,rfl,rfl⟩
    | cons => contradiction
  | succ n ih =>
    cases ms with
    | nil => contradiction
    | cons m ms =>
      rw [Nat.mul_succ] at len
      let t := ys.take (64*b)
      let r := ys.drop (64*b)
      have a : t.length = 64*b := by simp only [t,List.length_take];omega
      have d : r.length = 64*b*n := by simp only [r,List.length_drop];omega
      change permit t m ∧ matchAll (signals n r) ms at ok
      rw [enough,Bool.and_eq_true] at pass
      obtain ⟨p,z,v⟩ := ih d ok.2 pass.2
      obtain ⟨p',f⟩ := permit_append ok.1 p
      have e : t ++ r = ys := List.take_append_drop _ _
      rw [e] at p' f
      rw [List.flatten_cons,f]
      refine ⟨p',?_⟩
      obtain ⟨l,g⟩ := selection ok.1
      rw [a] at l
      have found : hits (select t m) = Threshold.marks m := by rw [hits,g,marks_eq]
      have h : allowed (select t m) = true := by
        simpa only [allowed,found,beq_iff_eq,decide_eq_true_eq,Bool.or_eq_true] using pass.1
      rw [blocks,← l,List.take_left,List.drop_left]
      rw [l] at *
      simp only [List.all_cons,h,Bool.true_and,z,List.map_cons,Threshold.flags]
      by_cases u : Threshold.marks m = 0
      · simp [retain,found,u,markedCount,v]
      · simp [retain,found,u,markedCount,v]
#print axioms selected_blocks
end Patch.Clock.Record

namespace Patch.Clock.Record
open Threshold (Mask keep tuples)
open PhaseClock (Plan)
variable {b n x k i q w : Nat} {ys : Tape b} {ms : List Mask}

theorem rank_count (i : Nat) (walk : Walk x k (ticks ys)) (len : ys.length = 64*b*n)
    (ok : (blocks n ys).all allowed = true) :
    flags ((physical b n i ys []).map (fragment b)) =
      markedCount ((blocks n ys).map retain) := by
  have h := (partition walk len ok).1
  rw [count_read,physical]
  simp only [padded,List.map_nil,List.append_nil,(replay i 0 h).1]

theorem cap_eq (p : Plan) : threshold p.D p.b = p.threshold := by
  have b := p.pos
  have d := p.size
  rw [threshold,Plan.threshold,show p.D+64*p.b-1 = (p.D-1)+64*p.b by omega]
  exact Nat.add_div_right _ (by omega)

def admitted (p : Plan) (ys : Tape p.b) :=
  (tuples (signals p.B ys)).filter (keep (29*p.b) p.threshold)

structure History (p : Plan) (q i : Nat) (ys : Tape p.b) : Prop where
  full : ys.length = 64*p.b*p.B
  walk : ∃ x k, Walk x k (ticks ys)
  fits : ∃ w, q ≤ 2^w ∧ 64*w ≤ p.D
  home : i < q

variable {p : Plan} {hs : Tape p.b}

theorem History.route (h : History p q i hs) (selected : ms ∈ admitted p hs) :
    let rs := physical p.b p.B i (select hs ms.flatten) []
    permit hs ms.flatten ∧
    (∀ r ∈ rs, r < offset p.b + 2^(244*p.b)) ∧
    flags (rs.map (fragment p.b)) = Threshold.flags ms ∧
    routes p.b q p.D rs = if Threshold.flags ms = 0 then [none] else [some (i,i)] := by
  obtain ⟨x,k,a⟩ := h.walk
  obtain ⟨w,u,v⟩ := h.fits
  obtain ⟨mem,e⟩ := List.mem_filter.mp selected
  obtain ⟨c,ok,cnt⟩ := selected_blocks h.full ((Threshold.tuples_exact ..).mp mem) (legalEnough e)
  have d := select_walk c a
  have l := (selection c).1.trans h.full
  have size : (select hs ms.flatten).length + ([] : List (Fin 16)).length =
      64*p.b*p.B := l
  have good : (blocks p.B (padded (select hs ms.flatten) [])).all allowed = true := by
    simpa [padded] using ok
  have r := (rank_count i d l ok).trans cnt
  let t : Ticket p.b q p.D := ⟨p.B,i,_,[],x,k,w,d,size,good,h.home,u,v,p.pos⟩
  have count : t.count = Threshold.flags ms := r
  refine ⟨c,(Record.full i d size good).2.1,r,?_⟩
  refine t.exact_routes.trans ?_
  rw [Ticket.target,count,cap_eq]
  rcases ((Threshold.retained_exact _ _ _ _).mp selected).2 with m|m
  · simp only [m,ite_true]
  · simp only [m.1,ite_true]; rfl

#print axioms History.route
end Patch.Clock.Record

namespace KeySpace.Contact
open Lean.Grind Lean.Grind.Semiring Graph Patch.Clock.Record
variable {K : Type} [CommRing K] {w g b : Nat} {a : K}

structure Piece (K : Type) [CommRing K] (w : Nat) where
  f : A K w
  m : A K w
  r : A K w
  lf : Local f
  lm : Local m
  lr : Local r

namespace Piece
def direct (v : A K w) (h : Local v) : Piece K w :=
  ⟨v,1,1,h,unitLocal ..,unitLocal ..⟩

def run (get : Piece K w → A K w) : Nat → List (Piece K w) → All K w
  | _, [] => 1
  | t, y::ys => run get (t+1) ys * bankAt t (get y)

def fused (y : Piece K w) := y.r * y.m * y.f

theorem outside (get : Piece K w → A K w) (ok : ∀ p, Local (get p))
    (ys : List (Piece K w)) {t u : Nat} (lt : t < u)
    (v : A K w) (h : Local v) :
    run get u ys * bankAt t v = bankAt t v * run get u ys := by
  induction ys generalizing u with
  | nil => rw [run,one_mul,mul_one]
  | cons p ps ih =>
    rw [run,mul_assoc,bankSwap (Nat.ne_of_gt lt) (ok p) h,← mul_assoc,
      ih (by omega),mul_assoc]

theorem combine (t : Nat) (ys : List (Piece K w)) :
    run r t ys * run m t ys * run f t ys = run fused t ys := by
  induction ys generalizing t with
  | nil => rw [run,run,run,run,one_mul,one_mul]
  | cons y ys ih =>
    have e₁ := outside m lm ys (Nat.lt_succ_self t) _ y.lr
    have e₂ := outside f lf ys (Nat.lt_succ_self t) _ y.lr
    have e₃ := outside f lf ys (Nat.lt_succ_self t) _ y.lm
    simp only [run,← ih]
    simp only [mul_assoc]
    rw [← mul_assoc (bankAt t y.r),← e₁,mul_assoc (run m _ _),
        ← mul_assoc (bankAt t y.m),← e₃,mul_assoc (run f _ _),
        ← mul_assoc (bankAt t y.r),← e₂,mul_assoc (run f _ _),
        ← mul_assoc (bankAt t y.r),bankMul,bankMul]
    rfl
end Piece

#print axioms Piece.combine
end KeySpace.Contact

namespace KeySpace.Contact
open Lean.Grind Lean.Grind.Semiring Graph Patch.Clock.Record
variable {K : Type} [CommRing K] {w g b : Nat} {a : K}




structure Line (K : Type) [CommRing K] (w g : Nat) (a : K) where
  fit : w ≤ g
  half : a + a = 1
  base : Nat → Nat
  src : Nat → Fin 16
  leaf : Nat → Nat
  α : Nat → K
  β : Nat → K
namespace Line
variable (L : Line K w g a)

def quiet (t : Nat) (j : Fin 16) : A K w :=
  if L.src t = j then Op.scalar (L.α t) + Tk w a g (L.base (L.leaf t)) * Op.scalar (L.β t)
  else 0

theorem scalarBuilt (c : K) : Built 0 (Op.scalar c : A K w) := by
  have e : (Op.scalar c : A K w) = atom w 0 0 (fun _ => 0) (fun _ => c) := by
    apply Op.point;rintro f ⟨u,d⟩
    simp only [Op.scalar_apply,atom,row,Nat.xor_zero,bump,stay]
  rw [e];exact .leaf ..

theorem quiet_local (t : Nat) (j : Fin 16) : Local (L.quiet t j) := by
  unfold quiet;split
  · exact .single ((scalarBuilt _).add ((Built.T ..).mul (scalarBuilt _)))
  · exact .single (i:=0) .zero

def hit (t l : Nat) (j : Fin 16) : Tick K :=
  ⟨t,L.base l,L.src t,j,true,L.α t,L.β t⟩

def stage (t : Nat) (s : Slot b) (pick : Bool) : Piece K w :=
  match s.1 with
  | none => .direct (L.quiet t s.2) (L.quiet_local ..)
  | some v =>
    let x := L.hit t v.val s.2
    if pick then
      ⟨x.f g w a,x.m g w,x.r g w a,x.local_f L.fit L.half,
        x.local_m ..,x.local_r L.fit L.half⟩
    else .direct (x.target g w a) (.mul (localR ..) (scalarLocal ..))

theorem stage_eq (t : Nat) (s : Slot b) (pick : Bool) :
    (L.stage t s pick).fused = (L.stage t s false).f := by
  unfold stage Piece.fused
  cases s.1 with
  | none => simp [Piece.direct,one_mul]
  | some v =>
    cases pick
    · simp [Piece.direct,one_mul]
    · exact ((L.hit t v.val s.2).eq L.fit L.half).symm
#print axioms stage_eq
end Line
end KeySpace.Contact

namespace KeySpace.Contact.Line
open Lean.Grind Lean.Grind.Semiring Graph Patch.Clock.Record
open Threshold (Mask)
variable {K : Type} [CommRing K] {w g b : Nat} {a : K}
  (L : Line K w g a) {ys : Tape b} {m : Mask} {ms : List Mask}

def chain : Nat → Tape b → Mask → List (Piece K w)
  | _, [], _ => []
  | t, s::ss, m => L.stage t s (m.headD false) :: chain (t+1) ss m.tail

def path (t : Nat) (ys : Tape b) := Piece.run Piece.f t (L.chain t ys [])

theorem fold (t : Nat) (ys : Tape b) (m : Mask) :
    let cs := L.chain t ys m
    Piece.run Piece.r t cs * Piece.run Piece.m t cs * Piece.run Piece.f t cs =
      L.path t ys := by
  dsimp only
  rw [Piece.combine,path]
  induction ys generalizing t m with
  | nil => rfl
  | cons y ys ih =>
    simp only [chain,Piece.run,ih,L.stage_eq,List.headD_nil,List.tail_nil]

theorem plain (t : Nat) (ys : Tape b) (m : Mask) (h : Threshold.marks m = 0) :
    L.chain t ys m = L.chain t ys [] := by
  induction ys generalizing t m with
  | nil => rfl
  | cons y ys ih =>
    cases m with
    | nil => rfl
    | cons v vs =>
      cases v with
      | false => exact congrArg (List.cons _) (ih (t+1) vs h)
      | true => contradiction

theorem noPick (h : Threshold.flags ms = 0) : Threshold.marks ms.flatten = 0 := by
  have law (as bs : Mask) : Threshold.marks (as ++ bs) =
      Threshold.marks as + Threshold.marks bs := by
    induction as with
    | nil => simp [Threshold.marks]
    | cons x as ih => cases x <;> simp only [List.cons_append,Threshold.marks,ih] <;> omega
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [Threshold.flags] at h
    split at h
    · rename_i e; rw [List.flatten_cons,law,e,ih h]
    · omega

#print axioms fold
end KeySpace.Contact.Line

namespace KeySpace.Contact.Line
open Lean.Grind Lean.Grind.Semiring Graph Patch.Clock.Record
open Threshold (Mask sum)
open PhaseClock (Plan)
variable {K : Type} [CommRing K] {w g : Nat} {a : K}
  (L : Nat → Line K w g a) {p : Plan} {q i : Nat} {ys : Tape p.b} {ms : List Mask}

def routeValue {b : Nat} (i : Nat) (xs : Tape b) (m : Mask) (r : Route) :=
  let cs (u : Nat) := (L u).chain 0 xs m
  let f := Piece.run Piece.f 0 (cs i)
  match r with
  | none => f
  | some (j,k) => Piece.run Piece.r 0 (cs j) * Piece.run Piece.m 0 (cs k) * f

def readMask (p : Plan) (q i : Nat) (ys : Tape p.b) (ms : List Mask) : All K w :=
  let rs := physical p.b p.B i (select ys ms.flatten) []
  let weight := Threshold.lambda (All K w) (29*p.b) p.threshold ms
  weight * sum (routes p.b q p.D rs) (routeValue L i ys ms.flatten)

theorem oneMask (h : History p q i ys) (m : ms ∈ admitted p ys) :
    readMask L p q i ys ms =
    Threshold.lambda (All K w) (29*p.b) p.threshold ms * (L i).path 0 ys := by
  have r := (h.route m).2.2.2
  dsimp only [readMask]
  rw [r]
  split
  · rename_i e
    rw [Threshold.single]
    simp only [routeValue,(L i).plain 0 ys _ (noPick e),path]
  · rw [Threshold.single]
    exact congrArg (_ * ·) ((L i).fold 0 ys ms.flatten)

theorem shape {b : Nat} (n : Nat) (ys : Tape b) :
    (signals n ys).length = n ∧ ∀ bs ∈ signals n ys, bs.length ≤ 64*b := by
  induction n generalizing ys with
  | zero => simp [signals,blocks]
  | succ n ih =>
    obtain ⟨len,cap⟩ := ih (ys.drop (64*b))
    change (ticks (ys.take (64*b)) :: signals n (ys.drop (64*b))).length = _ ∧ _
    refine ⟨congrArg Nat.succ len,?_⟩
    intro bs hb
    rcases List.mem_cons.mp hb with rfl|rest
    · simp [ticks]; omega
    · exact cap _ rest

theorem agreement (h : History p q i ys) :
    sum (admitted p ys) (readMask L p q i ys) =
    if p.accepts (p.ticks (signals p.B ys))
    then (L i).path 0 ys else 0 := by
  have e (ms : List (List Mask)) (ok : ∀ u ∈ ms, u ∈ admitted p ys) :
      sum ms (readMask L p q i ys) =
      sum ms (fun u => Threshold.lambda (All K w) (29*p.b) p.threshold u *
        (L i).path 0 ys) := by
    induction ms with
    | nil => rfl
    | cons u us ih =>
      rw [sum,sum,oneMask L h (ok u (.head _)),ih (fun v hv => ok v (.tail _ hv))]
  obtain ⟨len,cap⟩ := shape p.B ys
  rw [e _ (fun _ z => z),Threshold.right,admitted,p.agreement _ _ len cap]
  split <;> simp only [one_mul,zero_mul]

#print axioms agreement
end KeySpace.Contact.Line

namespace KeySpace.Contact.Line
open Lean.Grind Lean.Grind.Semiring Graph Patch.Clock.Record
open Threshold (sum)
open PhaseClock (Plan)
variable {K : Type} [CommRing K] {w g b : Nat} {a : K}

def tokens (t : Nat) (ys : Tape b) := Plan.positions t (ticks ys)

theorem aligned (p : Plan) (n : Nat) (ys : Tape p.b) (full : ys.length = 64*p.b*n) :
    p.ticks (signals n ys) = tokens 0 ys := by
  have cat (xs zs : Tape p.b) (t : Nat) :
      tokens t (xs ++ zs) = tokens t xs ++ tokens (t+xs.length) zs := by
    induction xs generalizing t with
    | nil => rfl
    | cons x xs ih =>
      have j := ih (t+1)
      rw [show t+1+xs.length = t+((x::xs).length) by simp;omega] at j
      cases e : x.1 <;> simp [tokens,ticks,e,Plan.positions] at * <;> exact j
  have shift (xs : Tape p.b) (t u : Nat) :
      (tokens t xs).map (· + u) = tokens (t+u) xs := by
    induction xs generalizing t with
    | nil => rfl
    | cons x xs ih =>
      have j := ih (t+1)
      rw [show t+1+u=t+u+1 by omega] at j
      cases e : x.1 <;> simp [tokens,ticks,e,Plan.positions] at * <;> exact j
  induction n generalizing ys with
  | zero =>
    have e : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ys;rfl
  | succ n ih =>
    rw [Nat.mul_succ] at full
    let U := 64*p.b
    change tokens 0 (ys.take U) ++ (p.ticks (signals n (ys.drop U))).map (· + U) = _
    rw [ih _ (by simp only [List.length_drop,U]; omega),shift]
    have e := cat (ys.take U) (ys.drop U) 0
    rw [List.take_append_drop,show (ys.take U).length = U by simp [U];omega] at e
    exact e.symm

variable (v : Line K w g a)
def mixed : Nat → Tape b → (List Nat → All K w) → List Nat → All K w
  | _, [], x => x
  | t, s::ss, x => mixed (t+1) ss (fun l =>
      bankAt t (v.stage t s false).f * x (if s.1.isSome then t::l else l))

theorem ordered (t : Nat) (ys : Tape b) (x : List Nat → All K w) (l : List Nat) :
    v.mixed t ys x l = v.path t ys * x (tokens t ys ++ l) := by
  induction ys generalizing t x with
  | nil => exact (one_mul _).symm
  | cons s ys ih =>
    rw [mixed,ih,path,path,chain,Piece.run,mul_assoc]
    cases e : s.1 <;> simp only [tokens,ticks,List.map_cons,e,Option.map,Plan.positions,
      List.cons_append,List.headD_nil,List.tail_nil] <;> rfl

theorem projected (L : Nat → Line K w g a) {p : Plan} {q i : Nat} {ys : Tape p.b}
    (h : History p q i ys) (x : All K w) :
    (L i).mixed 0 ys (p.seed x) p.start =
      sum (admitted p ys) (readMask L p q i ys) * x := by
  rw [ordered,agreement L h,aligned p _ _ h.full]
  simp only [Plan.seed,Plan.start,List.append_nil]
  split <;> simp only [zero_mul,mul_zero]

#print axioms aligned
#print axioms ordered
#print axioms projected
end KeySpace.Contact.Line

namespace PaperCompact.LocalProduct
open PaperCompact.Cross PaperSupport PaperCutoff Lean.Grind Lean.Grind.Semiring
variable {J A I K : Type} [Ring A] [Ring K] {m : Masks J A}
  {xs : List J} {R k d : Nat} {c : Bank m}

theorem volume (grades : c.Grades xs R k) (room : 16^3*R^2*2^k ≤ d^3)
    (hd : 0 < d) (hr : 0 < R) (base : 484*2^k ≤ R*d^2) :
    48*(c.bill xs d k).2 ≤ xs.length := by
  have e := Bank.priced grades room hd
  have u := Nat.mul_le_mul_left xs.length (Nat.pow_le_pow_left base 3)
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul d 2 3] at u
  have pos := Nat.mul_pos (Nat.pow_pos (n:=3) hr) (Nat.pow_pos (n:=6) hd)
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = 48*R^3*cost (localFee (c.sizes xs)) [] d k*d^6 := by simp only [Bank.bill];ac_rfl
    _ ≤ _ := e
    _ = xs.length*(484^3*(2^k)^3) := by ac_rfl
    _ ≤ _ := u

variable {a : Action A I K} {us : List A} {H : A} {ell : Nat}
    {s : Supplier a us H ell} (w : Window s) (q : Division A)

theorem compact (nest : Nested m) (sound : c.Sound k)
    (grades : c.Grades xs R k) (room : 16^3*R^2*2^k ≤ d^3)
    (hd : 0 < d) (hr : 0 < R) (base : 484*2^k ≤ R*d^2)
    (out : project m (c.load []) d = 1-w.M)
    (root : c.call [] = pageProduct us) (ok : Pages us) (x : A) :
    let v := c.bill xs d k
    w.run q x (v.1 * x) = pageProduct us * x ∧ 48*v.2 ≤ xs.length := by
  have t : 2*2^k ≤ d^3 := Nat.le_trans (Nat.mul_le_mul_right _
    (show 2 ≤ 16^3*R^2 by exact Nat.le_trans (show 2 ≤ 16^3*1 by decide) (Nat.mul_le_mul_left _ (Nat.pow_pos hr)))) room
  refine ⟨?_,volume grades room hd hr base⟩
  simp only [Bank.bill,Bank.correct (p:=[]) sound nest (Nat.zero_add k) hd t,freeze,out,root]
  exact w.full q ok x
#print axioms compact
end PaperCompact.LocalProduct

namespace PaperCompact.OneTail
open Lean.Grind Lean.Grind.Semiring PaperSupport PaperCutoff
variable {R I K : Type} [Ring R] [Ring K] {L A T X Y U V : R}



structure Rel (L A X U : R) : Prop where
  low : L*X*L = L*X
  high : A*(X*A) = X*A
  down : L*U = L*X
  up : U*A = X*A

theorem leaf (sl : L*T=L) (sa : T*A=A)
    (l : L*X*L=L*X) (a : A*(X*A)=X*A) : Rel L A X (T*X*T) := by
  refine ⟨l,a,?_,?_⟩
  · rw [← mul_assoc,← mul_assoc,sl,← l,mul_assoc (L*X),sl,l]
  · rw [mul_assoc,sa,mul_assoc,← a,← mul_assoc T,sa,a]

theorem Rel.add (e : Rel L A X U) (f : Rel L A Y V) :
    Rel L A (X+Y) (U+V) := by
  constructor <;> simp only [left_distrib,right_distrib,e.low,e.high,e.up,e.down,
    f.low,f.high,f.up,f.down]

theorem Rel.neg (e : Rel L A X U) : Rel L A (-X) (-U) := by
  constructor <;> simp only [Ring.mul_neg,Ring.neg_mul,e.low,e.high,e.up,e.down]

theorem Rel.mul (e : Rel L A X U) (f : Rel L A Y V) :
    Rel L A (X*Y) (U*V) := by
  constructor
  · rw [← mul_assoc L,← e.low,mul_assoc (L*X),mul_assoc,f.low,
        ← mul_assoc,e.low]
  · rw [mul_assoc X,← f.high,← mul_assoc X,← mul_assoc A (X*A),e.high]
  · rw [← mul_assoc L,e.down,← e.low,mul_assoc (L*X),f.down,← mul_assoc,e.low,mul_assoc]
  · rw [mul_assoc,f.up,← f.high,← mul_assoc U,e.up,mul_assoc X,f.high,mul_assoc]

#print axioms leaf
#print axioms Rel.mul
end PaperCompact.OneTail

namespace PaperCompact.OneTail
open Lean.Grind Lean.Grind.Semiring PaperSupport PaperCutoff Graph.Slices
variable {R I K : Type} [Ring R] [Ring K] {a : Action R I K} {us : List R}
  {H : R} {ell : Nat} {s : Supplier a us H ell} (w : Window s) (q : Division R)
  (T F : Nat → R)

structure Plan : Prop where
  down : ∀ k, w.L k*T k=w.L k
  up : ∀ k, T k*w.A k=w.A k
  links : ∀ k, Rel (w.L k) (w.A k) H (F k)

def down (x : R) (k : Nat) : Nat → R
  | 0 => T k*x
  | n+1 => T k*x + q.inv k * (F k * down x (k+1) n)

def save (z : R) : Nat → R × List R
  | 0 => (z,[])
  | k+1 =>
    let t := save z k
    (T (k+1)*(q.inv k*(F k*t.1)),t.1::t.2)

variable {T F} (r : Plan w T F)
include r

theorem desc (x : R) (k n : Nat) :
    w.M * exp q H k * down q T F x k n =
    w.M * total (shift (exp q H) k) n * x := by
  induction n generalizing k with
  | zero =>
    rw [down,← mul_assoc,← (w.masks q k).1,mul_assoc _ (w.L k),r.down,(w.masks q k).1,total]
    rfl
  | succ n ih =>
    have e : tail (shift (exp q H) k) = shift (exp q H) (k+1) := by
      funext i
      unfold tail shift
      rw [show k+(i+1)=k+1+i by omega]
    have a := (w.masks q k).1
    have b := congrArg (fun v => w.M*exp q H k*v) (r.links k).down
    rw [← mul_assoc,← mul_assoc _ _ H,a] at b
    have t : w.M*exp q H k*T k = w.M*exp q H k := by
      rw [← a,mul_assoc _ (w.L k),r.down,a]
    rw [down,left_distrib,← mul_assoc _ (T k),t,totalTail,e,left_distrib,
      right_distrib,← ih (k+1),show shift (exp q H) k 0 = exp q H k from rfl,exp.eq_2 q H k]
    rw [← mul_assoc _ (q.inv k),← q.central,mul_assoc (q.inv k),← mul_assoc _ (F k),b]
    rw [← commutes,← mul_assoc (w.M) (q.inv k),← q.central]
    simp only [mul_assoc]

theorem asc (x : R) (k : Nat) :
    save q T F (w.M*x) k = store q H w.A (w.M*x) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have b : F k*(exp q H k*w.M) = H*(exp q H k*w.M) := by
      rw [← (w.masks q k).2,← mul_assoc,(r.links _).up,mul_assoc,(w.masks q k).2]
    simp only [save,ih,store,(stored q H w.A (w.M*x) k).1,w.ascend]
    rw [← mul_assoc (F k),b,mul_assoc H,← mul_assoc H,← mul_assoc (q.inv k),
      ← mul_assoc H,← mul_assoc (q.inv k),← exp,← mul_assoc (T _)]
    rw [← (w.masks q (k+1)).2,← mul_assoc (T _),r.up,(w.masks q (k+1)).2]
    simp only [← mul_assoc _ _ x,(w.masks q (k+1)).2]

#print axioms desc
#print axioms asc
end PaperCompact.OneTail

namespace PaperCompact.OneTail
open Lean.Grind Lean.Grind.Semiring PaperSupport PaperCutoff Graph.Slices LocalProduct Cross
variable {A I K J : Type} [Ring A] [Ring K] {a : Action A I K} {us : List A}
  {H : A} {ell : Nat} {s : Supplier a us H ell} (w : Window s) (q : Division A)
  {T F : Nat → A}

def run (T F : Nat → A) (x exterior : A) :=
  let r := 2*(ell-1)
  let y := applyTriangle q (-H) (pageSum us) x r
  let z := save q T F (w.M*x) us.length
  w.M * down q T F y 0 us.length +
    (1-w.M) * applyTriangle q (pageSum us) (-H) (gatherList (z.1::z.2)) r + exterior

theorem agrees (r : Plan w T F) (x exterior : A) :
    run w q T F x exterior = w.run q x exterior := by
  have e (y : A) : w.M * down q T F y 0 us.length =
      w.M * descent q H w.L y 0 us.length := by
    have h := (desc w q r y 0 us.length).trans (w.descend q y 0 us.length).symm
    rw [exp.eq_1,mul_one] at h
    exact h
  unfold run Window.run gatherOnce
  dsimp only
  rw [asc w q r,e]

variable {m : Cross.Masks J A} {xs : List J} {R k d : Nat} {c : Bank m}
theorem paired (r : Plan w T F) (nest : Nested m) (sound : c.Sound k)
    (grades : c.Grades xs R k) (room : 16^3*R^2*2^k ≤ d^3)
    (hd : 0 < d) (hr : 0 < R) (base : 484*2^k ≤ R*d^2)
    (out : project m (c.load []) d = 1-w.M)
    (root : c.call [] = pageProduct us) (ok : Pages us) (x : A) :
    let v := c.bill xs d k
    run w q T F x (v.1 * x) = pageProduct us * x ∧ 48*v.2 ≤ xs.length := by
  dsimp only
  rw [agrees w q r]
  exact compact w q nest sound grades room hd hr base out root ok x
#print axioms paired
end PaperCompact.OneTail
end


section
namespace PaperCompact.OneTail
open Lean.Grind Lean.Grind.Semiring Graph Native PaperSupport
variable {I K : Type} [Ring K] {us : List (Op K I)} {H : Op K I} {ell : Nat}
  {s : Supplier (action K I) us H ell} (w : Window s) (B : Nat)

def keep (k : Nat) (i : I) : Bool :=
  decide (k < 2*B+(ell-1) ∨ w.grade i + k ≤ w.high + (ell-1) ∨
    w.low + k ≤ w.grade i + (ell-1))

theorem shrinks (k : Nat) (i : I) (e : keep w B (k+1) i) : keep w B k i := by
  simp only [keep,decide_eq_true_eq] at *
  omega

theorem absolute {mid k : Nat} (lo : w.low + B = mid) (hi : w.high = mid+B)
    (late : 2*B+(ell-1) ≤ k) (i : I) :
    keep w B k i = decide (k-B-(ell-1) ≤ (w.grade i - mid) + (mid - w.grade i)) := by
  simp only [keep,decide_eq_decide]
  omega

def tailBank (k : Nat) := Native.filter K (keep w B k)

theorem masks (k : Nat) :
    w.L k * tailBank w B k = w.L k ∧ tailBank w B k * w.A k = w.A k := by
  have l := w.down k
  have r := w.up k
  simp only [action] at l r
  constructor <;> apply Op.point <;> intro x i
  · simp only [Op.mul_apply,tailBank,Native.read,l,keep,decide_eq_true_eq]
    split
    · split <;> first | rfl | omega
    · rfl
  · simp only [Op.mul_apply,tailBank,Native.read,r,keep,decide_eq_true_eq]
    split <;> split <;> first | rfl | omega

theorem ready {F : Nat → Op K I} (h : ∀ k, Rel (w.L k) (w.A k) H (F k)) :
    Plan w (tailBank w B) F :=
  ⟨fun k => (masks w B k).1, fun k => (masks w B k).2,h⟩
#print axioms absolute
#print axioms ready
end PaperCompact.OneTail

namespace PaperCompact.OneTail
open Lean.Grind Lean.Grind.Semiring Graph Native PaperSupport
variable {I K : Type} [Ring K] {us : List (Op K I)} {H : Op K I} {ell : Nat}
  {s : Supplier (action K I) us H ell} (w : Window s) (B k : Nat)

theorem completed (X : Op K I) (h : Gap w.grade Op.app 0 X) :
    Rel (w.L k) (w.A k) X (tailBank w B k * X * tailBank w B k) := by
  have l := w.down k
  have a := w.up k
  simp only [action] at l a
  apply leaf (masks w B k).1 (masks w B k).2
  · apply Op.point
    intro x i
    simp only [Op.mul_apply,l]
    split
    · rename_i hi
      let z := ((w.L k-1).app x)
      have e : High w.grade (w.grade i+1) z := by
        intro j hj
        simp only [z,Op.sub_apply,Op.one_apply,l,ite_eq_left (show w.grade j+k ≤ w.high+(ell-1) by omega),
          AddCommGroup.sub_self]
      have y := h _ _ e i (by omega)
      change (X * (w.L k - 1)).app x i = 0 at y
      rw [Ring.sub_eq_add_neg,left_distrib,Ring.mul_neg,mul_one,Op.add_apply,Op.neg_apply,Op.mul_apply] at y
      grind
    · rfl
  · apply Op.point
    intro x i
    simp only [Op.mul_apply,a]
    split
    · rfl
    · rename_i hi
      have e : High w.grade (w.grade i+1) ((w.A k).app x) := by
        intro j hj
        rw [a,ite_eq_right (by omega)]
      exact (h _ _ e i (by omega)).symm

#print axioms completed
end PaperCompact.OneTail

namespace PaperCompact.OneTail
open Graph Native PaperSupport Lean.Grind
variable {I K : Type} [Ring K] {us : List (Op K I)} {H : Op K I} {ell : Nat}
  {s : Supplier (action K I) us H ell} (w : Window s) (B : Nat)

theorem outside {mid : Nat} (lo : w.low+B=mid) (hi : w.high=mid+B) :
    Native.filter K (fun i => decide (B+1 ≤ (w.grade i-mid)+(mid-w.grade i))) = 1-w.M := by
  have h := w.keep
  simp only [action] at h
  apply Op.point
  intro x i
  simp only [Native.read,Op.sub_apply,Op.one_apply,h,decide_eq_true_eq]
  split <;> split <;> first | omega | grind (ematch := 0)

#print axioms outside
end PaperCompact.OneTail

namespace EntryClock
open Lean.Grind PhaseClock KeySpace KeySpace.Contact Chirp

abbrev Active (w n : Nat) := Fin n → Fin 16 × (Fin 17 → Fin (M w))
abbrev Reserves (w n : Nat) := Fin n → Fin 17 → Fin (M w)
abbrev Aux (w n padding : Nat) := Active w n × Reserves w n × (Fin padding → Fin 16)

namespace Active
variable {w n : Nat}

def restrict (x : Controls w) : Active w n :=
  fun t => ((x t).1,fun j => (x t).2 j)

def expand (x : Active w n) : Controls w :=
  fun t => if h : t < n then
    ((x ⟨t,h⟩).1,fun j => if k : j < 17 then (x ⟨t,h⟩).2 ⟨j,k⟩
      else ⟨0,Nat.pow_pos (by decide)⟩)
  else (0,fun _ => ⟨0,Nat.pow_pos (by decide)⟩)

theorem recover (x : Active w n) : restrict (expand x) = x := by
  funext t
  refine Prod.ext ?_ ?_
  · simp [restrict,expand,t.isLt]
  · funext i
    simp [restrict,expand,t.isLt]

theorem update (x : Active w n) (t : Fin n) (z : Box w) :
    restrict (n:=n) (Contact.put (expand x) t z) =
    (fun l => if l=t then (z.1,fun j : Fin 17 => z.2 j) else x l) := by
  funext l
  by_cases h : l = t
  · subst l;simp [restrict,Contact.put]
  · have e : l.val ≠ t.val := fun a => h (Fin.ext a)
    simp only [h,ite_false]
    exact Eq.trans (by simp only [restrict,Contact.put,e,ite_false])
      (congrFun (recover x) l)

end Active

namespace Defect
variable {K I J B S : Type} [CommRing K]

def takeBank (get : I → B) (x : Data (J × B × S) K) (c : J) (s : S) : Data I K :=
  fun i => x (c,get i,s)


def indexed (R : Defect I K) (get : I → B) (set : B → I) (n : Nat) :
    Defect (J × B × S) K where
  apply j t x := fun y =>
    if t < n then R.apply j t (takeBank get x y.1 y.2.2) (set y.2.1) else 0
  add j t x y := by
    funext z
    by_cases ht : t < n
    · simp only [ht,ite_true]
      exact congrFun (R.add j t (takeBank get x z.1 z.2.2) (takeBank get y z.1 z.2.2))
        (set z.2.1)
    · simp only [ht,ite_false]
      funext d;exact (Semiring.add_zero _).symm
  pass p st j t x := by
    funext z
    unfold Phases.act
    split
    · exact congrFun (R.pass p st j t (takeBank get x z.1 z.2.2)) (set z.2.1)
    · funext d
      exact (phase 0 p j).app_zero (fun _ => ⟨0,Nat.pow_pos (by decide)⟩,d)

def concrete (J : Type) (w n padding : Nat) (a : K) (g : Nat) (base : Nat → Nat) :
    Defect (J × Aux w n padding) K :=
  (realDefect w a g base).indexed Active.restrict Active.expand n

theorem concreteAt (w n padding : Nat) (a : K) (g : Nat) (base : Nat → Nat)
    (j : Nat) (t : Fin n) (x : Data (J × Aux w n padding) K) (c : J) (v : Aux w n padding) :
    (concrete J w n padding a g base).apply j t x (c,v) =
      (realDefect w a g base).apply j t (fun u => x (c,Active.restrict u,v.2))
        (Active.expand v.1) := by
  simp only [concrete,indexed,t.isLt,ite_true]
  rfl

#print axioms concreteAt
#print axioms concrete
end Defect
end EntryClock

namespace EntryClock.AuxProof
open Lean.Grind Lean.Grind.Semiring KeySpace KeySpace.Contact Chirp Graph
variable {K : Type} [CommRing K] {w g k i j : Nat}

theorem placed {m : Nat} (fit : k+w ≤ g) (hm : m < M w) :
    place g k w m < 2^(2*g) := by
  have hi : m / 2^w < 2^w := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),← Nat.pow_add,← Nat.two_mul]
    exact hm
  have lo : m % 2^w < 2^g := Nat.lt_of_lt_of_le
    (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.pow_le_pow_right (by decide) (by omega))
  have a := Nat.mul_lt_mul_of_pos_right (Port.below hi lo) (Nat.pow_pos (n:=k) (by decide : 0 < 2))
  apply Nat.lt_of_lt_of_le a
  rw [← Nat.pow_add,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def Closed (g : Nat) (P : Nat → Prop) :=
  ∀ d, P d → ∀ m, m < 2^(2*g) → P (d ^^^ m)

theorem inside (g : Nat) : Closed g (fun d => d < 2^(2*g)) :=
  fun _ h _ e => Nat.xor_lt_two_pow h e

theorem outside (g : Nat) : Closed g (fun d => ¬ d < 2^(2*g)) := by
  intro d hd m hm h
  have e := Nat.xor_lt_two_pow h hm
  rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at e
  exact hd e

variable {P : Nat → Prop} {Q : Fin (M w) → Prop}

def Rel (P : Nat → Prop) (Q : Fin (M w) → Prop) (x y : Place w → K) :=
  ∀ u v : Keys w, (∀ l, l < 17 → u l = v l) → Q (u 0) → ∀ d, P d → x (u,d) = y (v,d)
def Safe (P : Nat → Prop) (Q : Fin (M w) → Prop) (z : KeySpace.A K w) :=
  ∀ x y, Rel P Q x y → Rel P Q (z.app x) (z.app y)

theorem Safe.prod {x y : KeySpace.A K w} (a : Safe P Q x) (b : Safe P Q y) :
    Safe P Q (x*y) := fun _ _ h => a _ _ (b _ _ h)

theorem dSafe (fit : k+w ≤ g) (closed : Closed g P) (hi : i < 17) :
    Safe P Q (Dk (K:=K) w (place g k w) i) := by
  intro x y h u v hv hq d hd
  simp only [Dk,row,id_eq,one_mul,← hv _ hi]
  exact h u v hv hq _ (closed d hd _ (placed fit (u i).isLt))

theorem qSafe (a : K) (lo : 0 < i) (hi : i < 17) :
    Safe P Q (Qk w a i) := by
  intro x y h u v hv hq d hd
  rw [kernelQ,kernelQ,hv _ hi]
  apply congrArg (avg (a^w) w)
  funext m
  apply congrArg (polar w (v i).val m * ·)
  exact h _ _ (by
    intro l hl
    by_cases e : l=i
    · simp [KeySpace.set,e]
    · simp [KeySpace.set,e,hv l hl]) (by simpa [KeySpace.set,Nat.ne_of_lt lo] using hq) d hd

theorem tSafe (a : K) (fit : k+w ≤ g) (closed : Closed g P) :
    Safe P Q (Tk w a g k) := by
  intro x y h u v hv hq d hd
  have e (f : Place w → K) (z : Keys w) :
      (Tk w a g k).app f (z,d) = data (a^w) w (place g k w) (fun _ t => f (z,t)) 0 d :=
    (congrFun (Chirp.actual a g k w (fun _ t => f (z,t)) 0) d).symm
  rw [e,e]
  unfold data avg
  refine congrArg _ (Window.sum_congr fun m hm => ?_)
  exact congrArg (_ * ·) (h _ _ hv hq _ (closed d hd _ (placed fit hm)))

theorem hSafe (a : K) (fit : k+w ≤ g) (closed : Closed g P) (lo : 0 < i) (hi : i < 17) :
    Safe P Q (Hk w a (place g k w) i) := by
  have sp (n : Nat) (hn : n < 17) : Safe P Q (spanD K w (place g k w) 1 n) := by
    induction n with
    | zero =>
      intro x y h u v hv hq d hd
      rw [spanD,Op.one_apply,Op.one_apply];exact h _ _ hv hq d hd
    | succ n ih => exact (ih (by omega)).prod (dSafe fit closed (by omega))
  have q := qSafe (P:=P) (Q:=Q) a lo hi
  exact (sp (i-1) (by omega)).prod ((q.prod (dSafe fit closed hi)).prod q)

theorem rSafe (a : K) (fit : k+w ≤ g) (closed : Closed g P) (r s : Fin 16) :
    Safe P Q (Rk w a g k (r.val+1) (s.val+1)) := by
  intro x y h u v hv hq d hd
  have he (i : Fin 16) := hSafe (Q:=Q) a fit closed (i:=i.val+1) (by omega) (by omega)
  simp only [Rk,Op.neg_apply]
  exact congrArg Neg.neg ((((he r).prod (tSafe a fit closed)).prod (he s)) x y h u v hv hq d hd)

#print axioms rSafe
end EntryClock.AuxProof

namespace EntryClock.Program
open PhaseClock PhaseClock.Plan Lean.Grind Graph.Paths
variable {V I W A : Type} [Add W] [Zero W] [Neg W] [Ring A]
    {P : Program V I W} (s : Tickets P)
    (q : Plan) (L : Halving W) (ρ : Rep A (q.Count → W))

namespace Tickets
variable {P' : Program V I W} (s' : Tickets P')
structure Same (s : Tickets P) (s' : Tickets P') : Prop where
  done : P.done = P'.done
  opts : P.opts = P'.opts
  trace : s.trace = s'.trace
namespace Same
variable {s s'} (e : Same s s')
include e
theorem dispatchEq : s.dispatch = s'.dispatch := by
  funext x
  obtain ⟨_|⟨v,_|⟨i,k⟩⟩,a,l⟩ := x
  · rfl
  · simp only [dispatch,decideAt,e.done,e.opts]
  · simp only [dispatch,decideAt,e.done,e.opts,e.trace]

theorem accepting : (P.compile q L).stop = (P'.compile q L).stop := by
  funext x
  obtain ⟨_|⟨v,_|⟨i,k⟩⟩,a,l⟩ := x
  · rfl
  · simp only [Menu.stop,compile,node,choose,Menu.accepts,e.done]
  · simp only [Menu.stop,compile,node,s.exact,s'.exact,e.trace,emit,← List.map_drop]
    cases (s'.trace i).drop k with
    | nil => simp only [List.map_nil,choose,Menu.accepts,e.done]
    | cons a as => cases a <;> rfl

variable [DecidableEq V] [DecidableEq I] (z : At V I)
theorem reached (t : Nat) (ht : t≤256*q.D) :
    layer [(z,1)] ((clock q L ρ P).edges z) t =
      layer [(z,1)] ((clock q L ρ P').edges z) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [layer,layer,← s.literal q L ρ z t ht,← s'.literal q L ρ z t ht,
      List.map_map,List.map_map,labels,labels,e.dispatchEq,ih (by omega)]
    rfl

theorem names : (clock q L ρ P).names z = (clock q L ρ P').names z := by
  unfold Machine.names markers
  simp only [List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left (fun t ht =>
    congrArg (List.map (fun v => (t,v))) (e.reached q L ρ z t
      (Nat.le_of_lt_succ (List.mem_range.mp ht)))))

theorem sameEvents (t : Nat) (ht : t≤256*q.D) :
    s.labels q L ρ z t = s'.labels q L ρ z t := by
  rw [labels,labels,e.dispatchEq,e.reached q L ρ z t ht]
theorem ends : ((clock q L ρ P).graph z (bankLaws L.toLaws)).vs =
    ((clock q L ρ P').graph z (bankLaws L.toLaws)).vs := by
  simp only [Machine.graph,e.reached q L ρ z _ (Nat.le_refl _)]
  have eq : (clock q L ρ P).exitAt = (clock q L ρ P').exitAt := by
    funext v
    simp only [Machine.exitAt,clock,Menu.machine,e.accepting q L];rfl
  rw [eq]

variable {K : Type} [CommRing K] {b : Nat}
theorem sameLinks (t : Nat) (ht : t<256*q.D) (half : K) (fetch : I → Packet K b) :
    HEq (s.links q L ρ z t half fetch) (s'.links q L ρ z t half fetch) := by
  unfold links
  rw [e.sameEvents q L ρ z t (Nat.le_of_lt ht)]

  rw [e.names q L ρ z]

#print axioms sameLinks
#print axioms ends
end Same
end Tickets
end EntryClock.Program

namespace EntryClock.Program.Tickets.Same
open Graph.Paths Graph.Signed PhaseClock Lean.Grind
variable {V I W A K : Type} [Add W] [Zero W] [Neg W] [Ring A] [CommRing K]
  [DecidableEq V] [DecidableEq I]
  {P P' : Program V I W} {s : Tickets P} {s' : Tickets P'} (e : Same s s')
  (q : Plan) (L : Halving W) (ρ : Rep A (q.Count → W)) (z : At V I)
include e
theorem entrantsEq (b : Nat) (mode : Mode) :
    HEq (entrants (K:=K) (P:=P) q L ρ z b mode) (entrants (K:=K) (P:=P') q L ρ z b mode) := by
  let put (l : List (Nat × At V I)) : List (Raw K b (l.length+2)) := [⟨register l 0 z,.start mode,by intros;contradiction,constantPacket b 1⟩]
  change HEq (put ((clock q L ρ P).names z)) (put ((clock q L ρ P').names z))
  rw [e.names q L ρ z]

theorem exitsEq (b : Nat) (mode : Mode) :
    HEq (exits (K:=K) (P:=P) q L ρ z b mode) (exits (K:=K) (P:=P') q L ρ z b mode) := by
  let put (l : List (Nat × At V I)) (xs : List (At V I × A)) : List (Raw K b (l.length+2)) := xs.map fun x => ⟨register l (256*q.D) x.1,.finish mode,by intros;contradiction,constantPacket b 1⟩
  change HEq (put ((clock q L ρ P).names z) ((clock q L ρ P).graph z (bankLaws L.toLaws)).vs) (put ((clock q L ρ P').names z) ((clock q L ρ P').graph z (bankLaws L.toLaws)).vs)
  rw [e.names q L ρ z,e.ends q L ρ z]
end EntryClock.Program.Tickets.Same

namespace EntryClock.Instance
open PhaseClock Lean.Grind Program
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat)
    (p : Phases K) (h : p.Stable) (R : Defect (Fin (2^v.bits)) K)
attribute [local instance] dec

def rebase := {v with ops := p, valid := h, defect := R}

theorem related : (v.tags q a).Same ((v.rebase p h R).tags q a) := by
  refine ⟨rfl,?_,rfl⟩
  have usd (i : v.cells.Ids) :
      (v.home.entry i).word.degree = ((v.rebase p h R).home.entry i).word.degree := by
    rcases i with i | ⟨⟨i,j⟩,z⟩ <;> rfl
  funext x
  have opts : v.home.choices x.1 = (v.rebase p h R).home.choices x.1 := by
    unfold Home.choices
    rfl
  simp only [program,Home.program,Program.budget,opts,usd];rfl

theorem identical (st : EntryClock.Stage)
    (live : ∀ t, st = .link t → t < 256*q.D) :
    HEq (v.labels q a st) ((v.rebase p h R).labels q a st) := by
  let e := v.related q a p h R
  cases st with
  | link t => exact e.sameLinks q v.L (v.ρ q) (v.z q) t (live _ rfl) v.half v.fetch
  | entry s => exact e.entrantsEq (K:=K) q v.L (v.ρ q) (v.z q) v.bits s
  | exit s => exact e.exitsEq (K:=K) q v.L (v.ρ q) (v.z q) v.bits s
#print axioms identical
end EntryClock.Instance

namespace EntryClock.Contact
open Lean.Grind Lean.Grind.Semiring Graph Chirp KeySpace KeySpace.Contact
variable {K : Type} [CommRing K] {w g k : Nat}

def band (u : Keys w) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => band u i n ^^^ (u (i+n)).val

theorem bound (u : Keys w) (i n : Nat) : band u i n < M w := by
  induction n with
  | zero => exact Nat.pow_pos (by decide)
  | succ n ih => exact Nat.xor_lt_two_pow ih (u _).isLt

theorem span (fit : w≤g) (k : Nat) (x : Place w → K) (u : Keys w) (d i n : Nat) :
    (spanD K w (place g k w) i n).app x (u,d) =
      x (u,d ^^^ place g k w (band u i n)) := by
  induction n generalizing x with
  | zero =>
    have eq : place g k w 0 = 0 := by
      have e := linear g k w fit 0 0
      simpa using e
    rw [spanD,Op.one_apply,band,eq,Nat.xor_zero]
  | succ n ih =>
    rw [spanD,Op.mul_apply,ih,band,linear g k w fit]
    simp only [Dk,row,id_eq,one_mul,Nat.xor_assoc]

def halfOpen (u : Keys w) (i j : Nat) :=
  (u i).val ^^^ band u (i+1) (j-i-1)
theorem size (u : Keys w) (i j : Nat) : halfOpen u i j < M w :=
  Nat.xor_lt_two_pow (u i).isLt (bound u _ _)

def compiled (g k w i j : Nat) : KeySpace.A K w :=
  row id (fun u => place g k w (halfOpen u i j)) (fun _ => 1)

theorem realize (fit : w≤g) (k i j : Nat) :
    (compiled g k w i j : KeySpace.A K w) =
      Dk w (place g k w) i * interior K w (place g k w) i j := by
  apply Op.point
  rintro x ⟨u,d⟩
  simp only [compiled,Dk,Op.mul_apply,row,id_eq,one_mul,interior,span fit,
    halfOpen,Nat.xor_assoc]
  rw [linear g k w fit]

#print axioms realize
end EntryClock.Contact

namespace EntryClock.Contact
open Lean.Grind Lean.Grind.Semiring Graph Chirp KeySpace KeySpace.Contact
variable {K : Type} [CommRing K] {w g k : Nat}

theorem pass {i : Nat} {p : KeySpace.A K w} (h : Built i p) (c : K) :
    p*Op.scalar c = Op.scalar c*p := by
  apply Built.cross h (j:=i+1) _ (by omega)
  have eq : (Op.scalar c : KeySpace.A K w) = atom w (i+1) 0 (fun _ => 0) (fun _ => c) := by
    apply Op.point;rintro f ⟨u,d⟩
    simp only [Op.scalar_apply,atom,row,Nat.xor_zero,bump,stay]
  rw [eq];exact .leaf ..

theorem through {i : Nat} {p : KeySpace.A K w} (h : Built i p) (j : Nat) (c : K) :
    p*Sk w i j * Op.scalar c = Op.scalar c*(p*Sk w i j) := by
  have eq : (Sk w i j : KeySpace.A K w) * Op.scalar c = Op.scalar c * Sk w i j := by
    apply Op.point;rintro x ⟨u,d⟩
    simp only [Op.mul_apply,applyS,Op.scalar_apply]
  rw [mul_assoc,eq,← mul_assoc,pass h,mul_assoc]

theorem builtQ (w i : Nat) (a : K) : Built i (Qk w a i) :=
  .mul (.mul (Built.C ..) (Built.key ..)) (Built.C ..)

def shifted (g k w i j : Nat) (c : K) : KeySpace.A K w :=
  row id (fun u => place g k w (halfOpen u i j)) (fun _ => c)

theorem shiftEq (fit : w≤g) (k i j : Nat) (c : K) :
    shifted g k w i j c = Dk w (place g k w) i * interior K w (place g k w) i j *
      Op.scalar c := by
  rw [← realize fit]
  apply Op.point;rintro x ⟨u,d⟩
  simp only [shifted,compiled,row,Op.mul_apply,Op.scalar_apply,one_mul]

def sandwich (p d : KeySpace.A K w) (i j : Nat) :=
  Sk w i j * p * d * (p * Sk w i j)

theorem preparedEq (fit : w≤g) (k i j : Nat) (p : KeySpace.A K w)
    (h : Built i p) (c : K) :
    sandwich p (shifted g k w i j c) i j =
      prepared w (place g k w) i j p * Op.scalar c := by
  rw [sandwich,shiftEq fit,KeySpace.Contact.prepared,mul_assoc _ (p * _),through h]
  simp only [mul_assoc]

#print axioms preparedEq
end EntryClock.Contact

namespace EntryClock.Contact
open Lean.Grind Lean.Grind.Semiring Graph Chirp KeySpace KeySpace.Contact
variable {K : Type} [CommRing K] {w g k : Nat}

inductive Slot where
  | idle
  | middle
  | ordinary (i j : Nat)
  | marked (j : Nat)

structure Job (K : Type) where
  slot : Slot
  scalar : K

namespace Job
def raw (g k w : Nat) (z : Job K) : KeySpace.A K w :=
  match z.slot with
  | .idle => Op.scalar z.scalar
  | .middle => shifted g k w 0 1 z.scalar
  | .ordinary i j => shifted g k w i j z.scalar
  | .marked j => shifted g k w 0 j z.scalar

def box (g k w : Nat) (a : K) (z : Job K) : KeySpace.A K w :=
  let y := z.raw g k w
  match z.slot with
  | .ordinary i j => sandwich (Kk w a i) y i j
  | .marked j => sandwich (Qk w a 0) y 0 j
  | _ => y

def first (x : Tick K) : Job K :=
  if x.marked then ⟨.marked x.i,x.β⟩
  else if x.i = x.j then ⟨.idle,x.α⟩
  else if x.i < x.j then ⟨.ordinary x.i x.j,-x.β⟩ else ⟨.ordinary x.j x.i,-x.β⟩

def mid (x : Tick K) : Job K :=
  if x.marked then ⟨.middle,-1⟩ else ⟨.idle,1⟩

def last (x : Tick K) : Job K :=
  if x.marked then ⟨.ordinary 0 x.j,1⟩ else ⟨.idle,1⟩

theorem forward (x : Tick K) (a : K) (fit : w≤g) :
    (first x).box g x.leaf w a = x.f g w a := by
  have neg : (Op.scalar (-x.β) : KeySpace.A K w) = -Op.scalar x.β := by
    apply Op.point;intros;simp only [Op.scalar_apply,Op.neg_apply,Ring.neg_mul]
  unfold first Tick.f
  split
  · exact preparedEq fit _ _ _ _ (builtQ ..) _
  split
  · rfl
  next h =>
    dsimp only
    rw [KeySpace.Contact.freeEntry,ite_eq_right h]
    split <;> simp only [box,raw,preparedEq fit _ _ _ _ (Built.key ..),
      neg,Ring.neg_mul,Ring.mul_neg]

theorem unit : (Op.scalar 1 : KeySpace.A K w) = 1 := by
  apply Op.point;intros;simp only [Op.scalar_apply,Op.one_apply,one_mul]

theorem middle (x : Tick K) (a : K) (fit : w≤g) :
    (mid x).box g x.leaf w a = x.m g w := by
  unfold mid Tick.m
  split
  · change shifted g _ w 0 1 (-1:K) = _
    have neg : (Op.scalar (-1) : KeySpace.A K w) = -1 := by
      apply Op.point;intros;simp only [Op.scalar_apply,Op.neg_apply,Ring.neg_mul,Op.one_apply,one_mul]
    rw [shiftEq fit,interior,show 1-0-1=0 from rfl,spanD,neg,Ring.mul_neg,mul_one,mul_one]
  · exact unit

theorem back (x : Tick K) (a : K) (fit : w≤g) :
    (last x).box g x.leaf w a = x.r g w a := by
  unfold last Tick.r
  split
  · simp only [box,raw,preparedEq fit _ _ _ _ (Built.key ..),unit,mul_one]
  · exact unit

theorem complete (x : Tick K) (a : K) (fit : w≤g) (ha : a+a=1) :
    (last x).box g x.leaf w a * (mid x).box g x.leaf w a * (first x).box g x.leaf w a =
      x.target g w a := by rw [forward x a fit,middle x a fit,back x a fit,x.eq fit ha]

#print axioms complete
end Job
end EntryClock.Contact

namespace EntryClock.Contact
open Lean.Grind Lean.Grind.Semiring Graph Chirp KeySpace KeySpace.Contact
variable {K : Type} [CommRing K] {w g k : Nat}

namespace Job
def mask (u : Keys w) : Slot → Nat
  | .idle => 0
  | .ordinary i j => halfOpen u i j
  | .marked j => halfOpen u 0 j
  | .middle => halfOpen u 0 1
theorem small (u : Keys w) (s : Slot) : mask u s < M w := by
  cases s
  · exact Nat.pow_pos (by decide)
  all_goals exact size ..

def displacement (g k : Nat) (u : Keys w) (s : Slot) := place g k w (mask u s)
theorem fits (hk : k+w≤g) (u : Keys w) (s : Slot) : displacement g k u s < 2^(2*g) :=
  AuxProof.placed hk (small u s)

theorem act (z : Job K) (g k : Nat) (x : Place w → K) (u : Keys w) (d : Nat) :
    (z.raw g k w).app x (u,d) = z.scalar*x (u,d ^^^ displacement g k u z.slot) := by
  have zero : place g k w 0 = 0 := by simp [place,Pair.code]
  unfold raw displacement
  cases z.slot <;> simp only [Op.scalar_apply,mask,zero,Nat.xor_zero,shifted,row,id_eq]

theorem relevant {u v : Keys w} (same : ∀ b, b<17 → u b=v b)
    {i j : Nat} (hi : i<17) (hj : j≤17) : halfOpen u i j = halfOpen v i j := by
  unfold halfOpen
  rw [same i hi]
  suffices ∀ n, n≤j-i-1 → band u (i+1) n = band v (i+1) n from
    congrArg (_ ^^^ ·) (this _ (Nat.le_refl _))
  intro n h
  induction n with
  | zero => rfl
  | succ n ih => rw [band,band,ih (by omega),same _ (by omega)]
#print axioms act
end Job
end EntryClock.Contact
end


section
namespace EntryClock.Contact
open Lean.Grind Lean.Grind.Semiring Graph Chirp KeySpace KeySpace.Contact
open Graph.Signed Graph.Signed.Stationary.Grid PaperCompact.Cross
variable {K : Type} [CommRing K] {w g k m : Nat}

structure Edge (K : Type) (m : Nat) where
  dst : Fin m
  src : Fin m
  diff : src ≠ dst
  job : Job K
  base : Nat → Nat

namespace Edge
def unpack (w : Nat) (x : Reg) : Keys w := fun i => Packet.low (2*w) (x i)
def keyWidth (w : Nat) := (w+1)/2

def shape (w g h : Nat) (hm : 2≤m) (xs : List (Edge K m)) :
    Wire.Pattern K (Edge K m) (2^h) m 17 (keyWidth w) (2*g) where
  height := h
  ids := Raw.number
  inject p q a c ne := by
    intro eq
    apply ne
    rw [← (Raw.named p).1,← (Raw.named q).1,a,c,eq]
  fits p a := a ▸ (Raw.named p).2
  two := hm
  owner _ := none
  labels := xs
  recv _ e := e.dst
  side _ e := .step e.src
  distinct _ e j eq := by cases eq;exact e.diff
  xorAt _ _ _ := ⟨0,Nat.pow_pos (by decide)⟩
  cost _ e _ _ := e.job.scalar
  offset p e x := Packet.low (2*g)
    (Job.displacement g (e.base (Raw.number p)) (unpack w x) e.job.slot)
  grade _ _ b _ := if b then 1 else -1
  unit _ _ _ _ := by split <;> exact Nat.le_refl 1

variable (w g h : Nat) (hm : 2≤m) (xs : List (Edge K m))

omit [CommRing K] in
theorem fixed (p : Path) (e : Edge K m) (x : Reg) :
    ((shape w g h hm xs).atom p e).src x = x := by
  funext i
  simp [Wire.Pattern.atom,Wire.shift,Wire.Pattern.wire,shape]

theorem correct (p : Path) (e : Edge K m) (x : Reg) (d : Nat)
    (fit : e.base (Raw.number p)+w ≤ g) (f : Place w → K) :
    let a := (shape w g h hm xs).atom p e
    a.c x * f (unpack w (a.src x),d ^^^ a.mask x) =
      (e.job.raw g (e.base (Raw.number p)) w).app f (unpack w x,d) := by
  have rel : (shape w g h hm xs).projection none x = x := by
    funext i;simp [Wire.Pattern.projection,shape]
  have eq : ((shape w g h hm xs).atom p e).mask x =
      Job.displacement g (e.base (Raw.number p)) (unpack w x) e.job.slot := by
    simp only [Wire.Pattern.atom,rel]
    simp only [shape,Packet.low,Nat.mod_eq_of_lt (Job.fits fit _ _)]
  dsimp only
  rw [fixed,eq,Job.act]
  rfl

def fast (s : OccupiedCube.Substitute.Scalars K) :=
  (shape w g h hm xs).deck.fast s

#print axioms correct
#print axioms fast
end Edge
end EntryClock.Contact

namespace EntryClock.Contact
open Lean.Grind Lean.Grind.Semiring Graph Chirp KeySpace KeySpace.Contact
variable {K : Type} [CommRing K] {w g k : Nat}

theorem marked (x : Tick K) (a : K) (fit : w≤g) (ha : a+a=1) (h : x.marked) :
    (Job.last x).box g x.leaf w a * (Job.mid x).box g x.leaf w a * (Job.first x).box g x.leaf w a =
      Rk w a g x.leaf x.j x.i * Op.scalar x.β := by
  rw [Job.complete x a fit ha,Tick.target,ite_eq_left h]

theorem plain (x : Tick K) (a : K) (fit : w≤g) (ha : a+a=1) (h : x.marked=false) :
    (Job.first x).box g x.leaf w a =
      (if x.i=x.j then Op.scalar x.α + Tk w a g x.leaf * Op.scalar x.β else 0) +
        Rk w a g x.leaf x.j x.i * Op.scalar x.β := by
  rw [Job.forward x a fit,Tick.f,ite_eq_right (by simp [h])]
  have i : 0 < x.i := Nat.succ_pos _
  have j : 0 < x.j := Nat.succ_pos _
  split
  · next eq =>
    rw [← eq,KeySpace.Contact.diagonal _ _ _ a ha]
    grind
  · next ne =>
    rw [physicalFree _ _ _ fit a ha i j,ite_eq_right ne,AddCommMonoid.zero_add,AddCommMonoid.zero_add]

def alpha (half : K) {I : Type} : Program.Event I → K
  | .vote _ _ => half
  | .complete _ last => PhaseClock.signed last 1
  | _ => 0

def beta (half : K) {I : Type} : Program.Event I → K
  | .vote _ b => if b then half else -half
  | .complete _ _ => 1
  | _ => 0

def contact {I : Type} (half : K) (t : Nat) (base : Nat → Nat) (src dst : Fin 16)
    (pick : Bool) (e : Program.Event I) : Option (Tick K) :=
  match e with
  | .vote j _ | .complete j _ => some ⟨t,base j,src,dst,pick,0,beta half e⟩
  | _ => none

#print axioms plain
end EntryClock.Contact




namespace Rows
open Port
variable {K : Type}

def tree (rs : List (Row K)) (j : Nat) (expense : Nat → Nat) :=
  bill (fun r => if r.width = 0 then 0 else (j*(r.size/r.block))*expense r.width) rs

theorem repeat_scan (rs : List (Row K)) (j : Nat) :
    bill (scans j) rs = j*bill (scans 1) rs := by
  induction rs with
  | nil => simp [bill]
  | cons r rs ih => rw [bill,bill,ih,Nat.mul_add];simp [scans]

theorem children {rs : List (Row K)} {g n D j c : Nat} {s : Shape}
    {expense rate : Nat → Nat} (ok : Good g D rs n s)
    (bound : ∀ w, w < g → (∃ i : Nat, w = 2^i) → expense w ≤ c*(2^(4*w)*rate w)) :
    tree rs j expense ≤ c*(j*bill (price 1 rate) rs) := by
  induction rs generalizing n s with
  | nil => simp [tree,bill]
  | cons r rs ih =>
    have rem := ih ok.2
    unfold tree at rem ⊢
    rw [bill,bill,Nat.mul_add,Nat.mul_add]
    apply Nat.add_le_add _ rem
    rw [exact_price,Nat.one_mul]
    by_cases h : r.width = 0
    · simp [h]
    rw [ite_eq_right h,ite_eq_right h]
    obtain ⟨lt,dy⟩ := ok.1.1.resolve_left h
    refine Nat.le_trans (Nat.mul_le_mul_left _ (bound _ lt dy)) ?_
    change _ * (c * (r.block * rate r.width)) ≤ _
    rw [Nat.mul_left_comm _ c, Nat.mul_assoc j, ← Nat.mul_assoc (r.size/r.block),
       Nat.div_mul_cancel (show r.block ∣ r.size from r.aligned)]
    exact Nat.le_refl _

abbrev dyadic (g : Nat) := ∃ i : Nat, g = 2^i

def lanes (p : Recipe K) (g n : Nat) := n / p.job g * 2^(2*g)

theorem partition {g n : Nat} [Lean.Grind.Ring K] {half : K} {p : Recipe K}
    (ok : Correct half g p) (big : 2^(4*g) ∣ n) : lanes p g n * p.B = n := by
  rw [lanes,Nat.mul_right_comm,Nat.mul_assoc]
  exact Nat.div_mul_cancel (tile ok big)

structure Budget (g c prep : Nat) (rate : Nat → Nat) (p : Recipe K) : Prop where
  positive : 1 ≤ rate g
  size : p.rows.length ≤ prep
  setup : prep ≤ c * 2^(2*g)
  localWork : bill (scans 1) p.rows ≤ c * (p.B * rate g)
  calls : 4 * bill (price 1 rate) p.rows ≤ 3 * (p.B * rate g)

def localFee (p : Recipe K) (g n prep : Nat) :=
  1 + 2*n + Table.cells g + prep + p.rows.length*p.rows.length +
  bill (scans (lanes p g n)) p.rows

def overhead (c : Nat) := 5+c+c*c+c

theorem ordinary [Lean.Grind.Ring K] {half : K} {p : Recipe K} {rate : Nat → Nat}
    {c g prep n : Nat} (ok : Correct half g p) (b : Budget g c prep rate p)
    (pos : 0 < n) (big : 2^(4*g) ∣ n) :
    localFee p g n prep ≤ overhead c * (n*rate g) := by
  have part := partition ok big
  have sq : 2^(2*g)*2^(2*g) ≤ n := by
    rw [← Nat.pow_add,show 2*g+2*g=4*g by omega]
    exact Nat.le_of_dvd pos big
  have little : 2^(2*g) ≤ n := Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) sq
  have nr : n ≤ n*rate g := Nat.le_mul_of_pos_right _ b.positive
  have ct := Table.cost g
  have load : 1 + 2*n + Table.cells g ≤ 5*(n*rate g) := by omega
  have setup := Nat.le_trans b.setup (Nat.mul_le_mul_left c (Nat.le_trans little nr))
  have u := Nat.le_trans b.size b.setup
  have copy := Nat.mul_le_mul u u
  rw [Nat.mul_mul_mul_comm] at copy
  have copy' := Nat.le_trans copy (Nat.mul_le_mul_left _ (Nat.le_trans sq nr))
  have run := Nat.mul_le_mul_left (lanes p g n) b.localWork
  rw [Nat.mul_left_comm _ c, ← Nat.mul_assoc _ p.B,part] at run
  rw [localFee,repeat_scan,overhead,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add load setup) copy') run

#print axioms children
#print axioms ordinary

def expense (make : Nat → Recipe K) (setup : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | f+1, g, n =>
    let p := make g
    localFee p g n (setup g) +
      tree p.rows (lanes p g n) (fun w => expense make setup f w (2^(4*w)))

theorem contract {O q t : Nat} (h : 4*q ≤ 3*t) : O*t + (4*O)*q ≤ (4*O)*t := by
  have a := Nat.mul_le_mul_left O h
  rw [Nat.mul_left_comm O 4, Nat.mul_left_comm O 3] at a
  rw [Nat.mul_assoc 4, Nat.mul_assoc 4]
  omega

theorem paid [Lean.Grind.Ring K] {half : K} {make : Nat → Recipe K} {setup rate : Nat → Nat}
    {c : Nat} (family : ∀ g, dyadic g → Correct half g (make g))
    (bud : ∀ g, dyadic g → Budget g c (setup g) rate (make g))
    (f g n : Nat) (dy : dyadic g) (pos : 0 < n) (big : 2^(4*g) ∣ n) :
    expense make setup f g n ≤ 4*overhead c*(n*rate g) := by
  induction f generalizing g n with
  | zero => exact Nat.zero_le _
  | succ f ih =>
    have ok := family g dy
    have b := bud g dy
    have part := partition ok big
    have sm := Nat.mul_le_mul_left (lanes (make g) g n) b.calls
    rw [Nat.mul_left_comm _ 4, Nat.mul_left_comm _ 3, ← Nat.mul_assoc _ (make g).B,part] at sm
    rw [expense]
    refine Nat.le_trans (Nat.add_le_add (ordinary ok b pos big) ?_) (contract sm)
    apply children ok.fit.valid
    intro w _ dw
    exact ih w (2^(4*w)) dw (Nat.pow_pos (by decide)) (Nat.dvd_refl _)

theorem together [Lean.Grind.Ring K] {half : K} {make : Nat → Recipe K} {setup rate : Nat → Nat}
    {c : Nat} (family : ∀ g, dyadic g → Correct half g (make g))
    (bud : ∀ g, dyadic g → Budget g c (setup g) rate (make g))
    (g : Nat) (dy : dyadic g) (x : Tape K) (pos : 0 < x.size) (big : 2^(4*g) ∣ x.size) :
    Answer half g x (descend make (g+1) g x) ∧
    expense make setup (g+1) g x.size ≤ 4*overhead c*(x.size*rate g) :=
  ⟨all_sizes family _ _ dy (Nat.lt_succ_self _) x big,paid family bud _ _ _ dy pos big⟩

#print axioms paid
#print axioms together
end Rows

namespace Rate

def lg (m : Nat) := if m ≤ 1 then 0 else (m-1).log2 + 1

theorem above (n k : Nat) : lg n ≤ k ↔ n ≤ 2^k := by
  have h := Nat.pow_pos (n := k) (by decide : 0 < 2)
  unfold lg
  split
  · omega
  · rw [show ((n-1).log2+1 ≤ k) = ((n-1).log2 < k) from rfl,Nat.log2_lt (by omega)]
    omega

theorem lg_pow (k : Nat) : lg (2^k) = k := by
  apply Nat.le_antisymm ((above _ _).mpr (Nat.le_refl _))
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((above _ _).mp (Nat.le_refl (lg (2^k))))

theorem lg_mono {a b : Nat} (h : a ≤ b) : lg a ≤ lg b :=
  (above _ _).mpr (Nat.le_trans h ((above _ _).mp (Nat.le_refl _)))

theorem smaller {n : Nat} (h : 1 < n) : lg n < n := by
  have a : n ≤ 2^(n-1) := by have := Nat.lt_two_pow_self (n := n-1); omega
  have b := (above _ _).mpr a
  omega

def star (n : Nat) : Nat := if h : n ≤ 1 then 0 else star (lg n) + 1
termination_by n
decreasing_by exact smaller (by omega)

theorem mono {a b : Nat} (h : a ≤ b) : star a ≤ star b := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    conv => lhs; rw [star]
    conv => rhs; rw [star]
    split
    · exact Nat.zero_le _
    split
    · omega
    · exact Nat.succ_le_succ (ih _ (smaller (by omega)) (lg_mono h))

theorem step {a : Nat} (h : 0 < a) : star (2^a) = star a + 1 := by
  have b := Nat.lt_two_pow_self (n := a)
  rw [star, dite_eq_right (by omega), lg_pow]

def level (T g : Nat) := star (2^(g.log2/(4*T)))
def factor (T e g : Nat) := 2^(e*level T g)
def rate (T e g : Nat) := g.sqrt * factor T e g

theorem dominated (T g : Nat) (p : 0 < g) : level T g ≤ star g :=
  mono (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self _ _))
    (Nat.log2_self_le (by omega)))

theorem lower (s b : Nat) (h : b = lg s) (bpos : 0 < b) : 2^(b-1) < s := by
  have neg : ¬ lg s ≤ b-1 := by omega
  rw [above] at neg
  omega

theorem smaller_stage {T s b : Nat} (pt : 0 < T) (h : b = lg s)
    (wide : lg (4*T) + b/4 < b) :
    2^(b/4) ≤ s/(4*T) := by
  rw [Nat.le_div_iff_mul_le (by omega),Nat.mul_comm]
  have le := (above (4*T) (lg (4*T))).mp (Nat.le_refl _)
  apply Nat.le_trans (Nat.mul_le_mul_right (2^(b/4)) le)
  rw [← Nat.pow_add]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show lg (4*T)+b/4 ≤ b-1 by omega))
    (Nat.le_of_lt (lower _ _ h (by omega)))

theorem star_drop {T s b : Nat} (pt : 0 < T) (h : b = lg s)
    (wide : lg (4*T) + b/4 < b) :
    level T (2^(b*T)) + 1 ≤ level T (2^s) := by
  have z := smaller_stage pt h wide
  unfold level
  rw [Nat.log2_two_pow,Nat.log2_two_pow,Nat.mul_div_mul_right _ _ pt,
    step (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) z)]
  exact Nat.succ_le_succ (mono z)

theorem discount {T s b : Nat} (pt : 0 < T) (h : b = lg s)
    (wide : lg (4*T) + b/4 < b) (e : Nat) :
    2^e * factor T e (2^(b*T)) ≤ factor T e (2^s) := by
  rw [factor,factor,← Nat.pow_add,Nat.add_comm,← Nat.mul_succ]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left e (star_drop pt h wide))

#print axioms dominated
#print axioms discount

theorem root_pos {g : Nat} (p : 0 < g) : 0 < g.sqrt := by
  have e := Nat.lt_succ_sqrt g
  apply Nat.pos_of_ne_zero;intro h
  rw [show g.sqrt = 0 by omega] at e
  omega

theorem linear {g f : Nat} (p : 0 < g) (fits : g ≤ f*f) :
    g ≤ 2*(g.sqrt*f) := by
  have le : g ≤ (g.sqrt+1)*f := by
    by_cases h : f ≤ g.sqrt+1
    · exact Nat.le_trans fits (Nat.mul_le_mul_right _ h)
    · exact Nat.le_trans (Nat.le_of_lt (Nat.lt_succ_sqrt g)) (Nat.mul_le_mul_left _ (by omega))
  have r := root_pos p
  rw [← Nat.mul_assoc]
  exact Nat.le_trans le (Nat.mul_le_mul_right f (by omega))

theorem pass {g T e : Nat} (size : g.log2 + 1 ≤ 2*(e*level T g)) :
    g ≤ factor T e g * factor T e g := by
  unfold factor
  rw [← Nat.pow_add]
  apply Nat.le_trans (Nat.le_of_lt (Nat.lt_log2_self (n := g)))
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem pass_dyadic (s T e : Nat) (small : s ≤ 2*(e*level T (2^s))) :
    2^s ≤ factor T e (2^s) * factor T e (2^s) := by
  unfold factor
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

open Rows
variable {K : Type} [Lean.Grind.CommRing K]

theorem budget (a : K) (g c : Nat) (r : Nat → Nat) (price : 1 ≤ r g)
    (allowed : 5*g ≤ c*r g) (base : 5 ≤ c) :
    Budget g c (5*g) r (Pair.plan a g) := by
  obtain ⟨_,_,L⟩ := Pair.valid a g 0 g (by omega)
  obtain ⟨s,z⟩ := Pair.invoice a g 0 g 1 r
  refine ⟨price,?_,?_,?_,?_⟩
  · rw [Pair.plan,L]
    omega
  · have l : g ≤ 2^(2*g) := Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := g)))
      (Nat.pow_le_pow_right (by decide) (by omega))
    exact Nat.mul_le_mul base l
  · simpa only [Pair.plan,s,Nat.one_mul] using allowed
  · simp [Pair.plan,z]

theorem fallback (a : K) {g T e : Nat} (p : 0 < g)
    (fits : g ≤ factor T e g * factor T e g) :
    Budget g 10 (5*g) (rate T e) (Pair.plan a g) := by
  have h := linear p fits
  apply budget
  · exact Nat.mul_pos (root_pos p) (Nat.pow_pos (by decide))
  · unfold rate;omega
  · decide

theorem base_all (a : K) (g : Nat) (dy : dyadic g) (x : Tape K)
    (pos : 0 < x.size) (big : 2^(4*g) ∣ x.size) :
    Answer a g x (descend (Pair.plan a) (g+1) g x) ∧
    expense (Pair.plan a) (fun w => 5*w) (g+1) g x.size ≤ 4*overhead 5*(x.size*g) := by
  apply together (rate := id) (fun w _ => Pair.correct a w) _ g dy x pos big
  intro w dw
  obtain ⟨s, rfl⟩ := dw
  exact budget a _ _ _ (Nat.pow_pos (by decide : 0 < 2)) (Nat.le_refl _) (by decide)

#print axioms fallback
#print axioms base_all
end Rate

namespace EntryClock.AuxProof
open Lean.Grind Lean.Grind.Semiring KeySpace KeySpace.Contact Chirp Graph
variable {K J : Type} [CommRing K] {w n pad g j : Nat} {a : K} {base : Nat → Nat}
    {P : Nat → Prop} {t : Fin n}

def Fixed (t : Fin n) (v z : Active w n) :=
  (∀ l, l ≠ t → z l = v l) ∧ (z t).2 0 = (v t).2 0

theorem compare (fit : base j+w ≤ g) (closed : Closed g P)
    (u v : Controls w) (same : Active.restrict (n:=n) u = Active.restrict v)
    (x y : Data (Active w n) K)
    (eq : ∀ z, Fixed t (Active.restrict u) z → ∀ d, P d → x z d = y z d) (d : Nat) (hd : P d) :
    (realDefect w a g base).apply j t (fun z => x (Active.restrict z)) u d =
    (realDefect w a g base).apply j t (fun z => y (Active.restrict z)) v d := by
  have sh : (u t).1 = (v t).1 := congrArg (fun z : Fin 16 × (Fin 17 → Fin (M w)) => z.1) (congrFun same t)
  have key (i : Nat) (hi : i < 17) : (u t).2 i = (v t).2 i :=
    congrArg (fun z : Fin 16 × (Fin 17 → Fin (M w)) => z.2 ⟨i,hi⟩) (congrFun same t)
  let G := fun r s : Fin 16 => Rk w a g (base j) (r.val+1) (s.val+1)
  suffices ∀ ss, atTick t G ss (fun z => x (Active.restrict z)) u d =
      atTick t G ss (fun z => y (Active.restrict z)) v d from this _
  intro ss
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [atTick,ih,sh]
    congr 1
    apply rSafe (Q:=fun b => b = (u t).2 0) a fit closed (v t).1 s _ _ _ _ _ key rfl d hd
    intro r l hr hq e he
    have h : Active.restrict (n:=n) (Contact.put u t (s,r)) =
        Active.restrict (Contact.put v t (s,l)) := by
      funext k
      by_cases b : k = t
      · subst k
        simp only [Active.restrict,Contact.put,ite_true]
        exact Prod.ext rfl (funext fun i => hr i i.isLt)
      · have ne : k.val ≠ t.val := fun a => b (Fin.ext a)
        simpa only [Active.restrict,Contact.put,ne,ite_false] using congrFun same k
    have hfix : Fixed t (Active.restrict u) (Active.restrict (Contact.put u t (s,r))) := by
      constructor
      · intro k nk
        have ne : k.val ≠ t.val := fun a => nk (Fin.ext a)
        simp [Active.restrict,Contact.put,ne]
      · simpa only [Active.restrict,Contact.put,ite_true,Fin.val_zero] using hq
    change x (Active.restrict (Contact.put u t (s,r))) e =
      y (Active.restrict (Contact.put v t (s,l))) e
    rw [← h];exact eq _ hfix e he

theorem extension (fit : base j+w ≤ g) (x : Data (J × Aux w n pad) K)
    (c : J) (s : Reserves w n × (Fin pad → Fin 16)) (u : Controls w) (t : Fin n) :
    (Defect.concrete J w n pad a g base).apply j t x (c,Active.restrict u,s) =
    (realDefect w a g base).apply j t (fun z => x (c,Active.restrict z,s)) u := by
  rw [Defect.concreteAt]
  funext d
  exact compare (w:=w) (base:=base) (j:=j) (a:=a) (t:=t) (P:=fun _ => True) fit (fun _ _ _ _ => trivial) _ _ (Active.recover _)
    (fun z => x (c,z,s)) (fun z => x (c,z,s)) (fun _ _ _ _ => rfl) d trivial

theorem localRead (fit : base j+w ≤ g) (closed : Closed g P)
    (x y : Data (J × Aux w n pad) K) (c : J) (v : Aux w n pad)
    (eq : ∀ z, Fixed t v.1 z → ∀ d, P d → x (c,z,v.2) d = y (c,z,v.2) d)
    (d : Nat) (hd : P d) :
    (Defect.concrete J w n pad a g base).apply j t x (c,v) d =
    (Defect.concrete J w n pad a g base).apply j t y (c,v) d := by
  rw [Defect.concreteAt,Defect.concreteAt]
  exact compare (w:=w) (base:=base) (j:=j) (a:=a) (t:=t) fit closed _ _ rfl (fun z => x (c,z,v.2)) (fun z => y (c,z,v.2))
    (by rw [Active.recover]; exact eq) d hd

#print axioms extension
#print axioms localRead
end EntryClock.AuxProof

namespace EntryClock.AuxProof
open Lean.Grind Lean.Grind.Semiring PhaseClock KeySpace KeySpace.Contact
variable {K J : Type} [CommRing K] {w n pad g i j : Nat} {a : K} {base : Nat → Nat}

theorem exchange (fi : base i+w ≤ g) (fj : base j+w ≤ g)
    {t u : Fin n} (ne : t ≠ u) (x : Data (J × Aux w n pad) K) :
    let D := (Defect.concrete J w n pad a g base).apply
    D i t (D j u x) = D j u (D i t x) := by
  intro D
  funext y
  obtain ⟨c,v,s⟩ := y
  let pull := fun f : Data (J × Aux w n pad) K => fun z : Controls w => f (c,Active.restrict z,s)
  let R := (realDefect w a g base).apply
  have l : pull (D i t x) = R i t (pull x) := funext (fun z => extension fi x c s z t)
  have r : pull (D j u x) = R j u (pull x) := funext (fun z => extension fj x c s z u)
  have op : D i t (D j u x) (c,v,s) = R i t (pull (D j u x)) (Active.expand v) :=
    Defect.concreteAt ..
  have po : D j u (D i t x) (c,v,s) = R j u (pull (D i t x)) (Active.expand v) :=
    Defect.concreteAt ..
  rw [op,po,l,r]
  exact congrFun (defect_swap (t:=t.val) (u:=u.val) (fun h => ne (Fin.ext h))
    w a g base i j (pull x)) _

theorem commutesPull {I : Type} (f : I → J) (x : Data (J × Aux w n pad) K)
    (j t : Nat) (c : I) (v : Aux w n pad) :
    (Defect.concrete I w n pad a g base).apply j t (fun z => x (f z.1,z.2)) (c,v) =
    (Defect.concrete J w n pad a g base).apply j t x (f c,v) := by
  simp only [Defect.concrete,Defect.indexed]
  split <;> rfl

#print axioms exchange
#print axioms commutesPull
end EntryClock.AuxProof

namespace EntryClock.Wiring
open PhaseClock Lean.Grind
variable {K J S : Type} [CommRing K] {m : Nat}
  {r : Forest K (2^m) (8*m+8) 8} (w : Wiring r J)

def withBank (S : Type) : Wiring r (J × S) where
  U := w.U
  G := w.G
  hit a t := w.hit a t.1
  src a t := (w.src a t.1,t.2)
  slot a b :=
    let s := w.slot a b
    ⟨s.i,fun t => s.hit t.1,fun t => s.dst t.1,fun t z => (s.src t.1 z,t.2)⟩

def sectionAt (s : S) (x : Data (J × S) K) : Data J K := fun j => x (j,s)

theorem bankScore (S : Type) {v : J → Nat} (h : w.Scores v) :
    (w.withBank S).Scores (fun t => v t.1) :=
  ⟨fun a t e => h.up a t.1 e,fun a b t e z => h.guard a b t.1 e z⟩

theorem bankProduct (p : Phases K) (s : S) (x : Data (J × S) K) :
    sectionAt s ((w.withBank S).product p x) = w.product p (sectionAt s x) := by
  unfold product
  symm
  apply transport
  intro y a
  have inner := transport (sectionAt (K:=K) (J:=J) s)
    (fun z b => (w.withBank S).factor p a b z) (fun z b => w.factor p a b z)
    ((w.withBank S).opening a y) (List.range' 0 w.G) (fun _ _ => rfl)
  exact congrArg (fun z => sectionAt s y + z) inner

theorem bankPage (p : Phases K) (h : p.Stable) (R : Defect (J × S) K)
    (l : 10 ≤ m) (b : Nat) (small : b < 2^(8*m+8))
    {A : Plan → Type} [∀ q, Ring (A q)] (L : Halving (Data (J × S) K))
    (ρ : ∀ q : Plan, Rep (A q) (q.Count → Data (J × S) K))
    (score : J → Nat) (ok : w.Scores score)
    (ps : List Plan) (cap : ∀ y, ∃ q ∈ ps, score y ≤ q.D)
    (x y : Data (J × S) K) :
    ((w.withBank S).home p h R l b small).page L ρ ps 0 (x,y) =
      (x,y+(fun t => w.product p (sectionAt t.2 x) t.1)) := by
  rw [page _ _ _ _ _ _ _ L ρ _ (w.bankScore S ok) ps (fun t => cap t.1)]
  exact congrArg (fun z => (x,y+z)) (funext fun t => congrFun (w.bankProduct p t.2 x) t.1)

variable (F : Forest K (2^m) (8*m+8) 8) (u g : Nat)

def halvesAt (x : Data (PageAddr F u g × S) K) :
    Data (Addr F u g × S) K × Data (Addr F u g × S) K :=
  (fun t => x (pageAddress F u g false t.1,t.2),fun t => x (pageAddress F u g true t.1,t.2))

def gatherAt (y : Data (Addr F u g × S) K × Data (Addr F u g × S) K) :
    Data (PageAddr F u g × S) K :=
  fun t => joinTape F u g (sectionAt t.2 y.1,sectionAt t.2 y.2) t.1

theorem packedBank (idx : Nat → Nat → Nat) (p : Phases K) (h : p.Stable)
    (R : Defect (Addr F u g × S) K) (l : 10 ≤ m) (b : Nat) (small : b < 2^(8*m+8))
    {A : Plan → Type} [∀ q, Ring (A q)] (L : Halving (Data (Addr F u g × S) K))
    (ρ : ∀ q : Plan, Rep (A q) (q.Count → Data (Addr F u g × S) K))
    (ps : List Plan) (B : Nat) (wt : ∀ y, F.w y ≤ B)
    (cap : ∃ q ∈ ps, u * 2^(16*m) + u * (g*B) ≤ q.D)
    (x : Data (PageAddr F u g × S) K) :
    let f := (physical F u g idx).withBank S
    let v := halvesAt F u g x
    gatherAt F u g ((f.home p h R l b small).page L ρ ps 0 v) =
      x + gatherAt F u g (0,fun t => pull F u g
        ((many F u g idx).product p (extend F u g (sectionAt t.2 v.1))) t.1) := by
  intro f v
  obtain ⟨q,e,c⟩ := cap
  have bound (t : Addr F u g) : ∃ q ∈ ps, mass F u g (get F u g t) ≤ q.D :=
    ⟨q,e,Nat.le_trans (bounded F u g B wt _) c⟩
  unfold f
  rw [show v = (v.1,v.2) from rfl,
    bankPage _ _ _ _ _ _ _ L ρ _ (physicalScore F u g idx) ps bound]
  funext t
  have a := scatter F u g (sectionAt t.2 x)
    (pull F u g ((many F u g idx).product p (extend F u g (sectionAt t.2 v.1))))
  rw [← pullProduct,retract] at a
  have e' (s : S) : pull F u g ((many F u g idx).product p (extend F u g (sectionAt s v.1))) =
      (physical F u g idx).product p (sectionAt s v.1) := by rw [← pullProduct,retract]
  simp only [e']
  exact congrFun a t.1
#print axioms packedBank
end EntryClock.Wiring

namespace EntryClock.Wiring
open PhaseClock Lean.Grind Merge
variable {K : Type} [CommRing K] {m : Nat}

def bitsFin (width : Nat) : Pack (Fin (2^width)) where
  bits := width
  put := Fin.val
  get i := ⟨i % 2^width,Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  bound := Fin.isLt
  left i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  right _ h := Nat.mod_eq_of_lt h

def bankCodec (w n pad : Nat) : Pack (Aux w n pad) :=
  let keyBlock := (bitsFin (2*w)).vector 17
  (((bitsFin 4).pair keyBlock).vector n).pair
    ((keyBlock.vector n).pair ((bitsFin 4).vector pad))

theorem bankWidth (w n pad : Nat) :
    (bankCodec w n pad).bits = n*(4+68*w)+4*pad := by
  simp only [bankCodec,Pack.pair,Pack.width,bitsFin]
  simp only [Nat.mul_add,Nat.mul_comm 4 pad]
  rw [← Nat.add_assoc, Nat.add_assoc (n*4),
    ← Nat.mul_add,show 17*(2*w)+17*(2*w) = 68*w by omega]

def homeCodec (r : Forest K (2^m) (8*m+8) 8) (u v w n pad : Nat) :
    Pack (PageAddr r u v × Aux w n pad) :=
  (bitsFin (tape r u v).bits).pair (bankCodec w n pad)

theorem homeWidth (r : Forest K (2^m) (8*m+8) 8) (u v w n pad : Nat) :
    (homeCodec r u v w n pad).bits =
      1+u*(1+v*(1+r.pack.bits)) + (n*(4+68*w)+4*pad) := by
  simp only [homeCodec,Pack.pair,bitsFin,tapeWidth,bankWidth]

variable {a : K} (e : a+a=1) (low : Nat → Bool)
variable (g w home b n pad : Nat)
local notation "F" => Forest.tree e low m
local notation "U" => 2^(2*b)
local notation "G" => 2^(56*m)
local notation "B" => Aux w n pad
local notation "CellsAddr" => Addr F U G

theorem packedTapeAux (fit : w ≤ g) (hp : 0 < b) (l : 10 ≤ m) (small : b < 2^(8*m+8))
    (x : Data (PageAddr F U G × B) K) :
    let base := fun i => w*(home*2^(2*b+64*m)+i)
    let p := Phases.paired a e g w fit base
    let h := Phases.stable a e g w fit base
    let R := Defect.concrete CellsAddr w n pad a g base
    let f := (physical F U G (ordinal m)).withBank B
    let L : Halving (Data (CellsAddr × B) K) := bank (bank (halves a e))
    let ρ := fun q : Plan => tapeRep (K:=K) (I:=CellsAddr × B) (J:=q.Count)
    let v := halvesAt F U G x
    gatherAt F U G ((f.home p h R l b small).page L ρ (Forest.plans m b low l hp) 0 v) =
      x + gatherAt F U G (0,fun t => pull F U G
        ((many F U G (ordinal m)).product p (extend F U G (sectionAt t.2 v.1))) t.1) :=
  packedBank F U G (ordinal m) _ _ _ l b small _ _ _ _
    (Forest.ceiling e low m) (Forest.paidCap m b low l hp) x

#print axioms packedTapeAux
#print axioms homeWidth
end EntryClock.Wiring

namespace EntryClock.Wiring
open PhaseClock Lean.Grind Merge
variable {K I : Type} [CommRing K]

abbrev Bounded (c : Pack I) (g : Nat) (K : Type) := Fin (2^c.bits) → Fin (2^(2*g)) → K

def loadFinite (c : Pack I) (g : Nat) (x : Bounded c g K) : Data I K :=
  fun i d => if h : d < 2^(2*g) then x ⟨c.put i,c.bound i⟩ ⟨d,h⟩ else 0

def storeFinite (c : Pack I) (g : Nat) (x : Data I K) : Bounded c g K :=
  fun i d => x (c.get i) d

theorem restoreFinite (c : Pack I) (g : Nat) (x : Bounded c g K) :
    storeFinite c g (loadFinite c g x) = x := by
  funext i d
  have e : (⟨c.put (c.get i),c.bound (c.get i)⟩ : Fin (2^c.bits)) = i :=
    Fin.ext (c.right i i.isLt)
  simp only [storeFinite,loadFinite,d.isLt,dite_true,e]

theorem storePlus (c : Pack I) (g : Nat) (x : Bounded c g K) (y : Data I K) :
    storeFinite c g (loadFinite c g x + y) = x + storeFinite c g y := by
  exact congrArg (· + storeFinite c g y) (restoreFinite c g x)

variable {a : K} {m : Nat} (e : a+a=1) (low : Nat → Bool)
variable (g w home b n pad : Nat)
local notation "F" => Forest.tree e low m
local notation "U" => 2^(2*b)
local notation "G" => 2^(56*m)
local notation "B" => Aux w n pad
local notation "CellsAddr" => Addr F U G
local notation "Codec" => homeCodec F U G w n pad

theorem finitePage (fit : w ≤ g) (hp : 0 < b) (l : 10 ≤ m) (small : b < 2^(8*m+8))
    (x : Bounded Codec g K) :
    let base := fun i => w*(home*2^(2*b+64*m)+i)
    let p := Phases.paired a e g w fit base
    let h := Phases.stable a e g w fit base
    let R := Defect.concrete CellsAddr w n pad a g base
    let f := (physical F U G (ordinal m)).withBank B
    let L : Halving (Data (CellsAddr × B) K) := bank (bank (halves a e))
    let ρ := fun q : Plan => tapeRep (K:=K) (I:=CellsAddr × B) (J:=q.Count)
    let v := halvesAt F U G (loadFinite Codec g x)
    storeFinite Codec g
      (gatherAt F U G ((f.home p h R l b small).page L ρ (Forest.plans m b low l hp) 0 v)) =
      x + storeFinite Codec g (gatherAt F U G (0,fun t => pull F U G
        ((many F U G (ordinal m)).product p (extend F U G (sectionAt t.2 v.1))) t.1)) :=
  (congrArg (storeFinite Codec g) (packedTapeAux e low g w home b n pad fit hp l small
    (loadFinite Codec g x))).trans (storePlus Codec g x _)

#print axioms restoreFinite
#print axioms finitePage
end EntryClock.Wiring

namespace EntryClock.Wiring
open PhaseClock Lean.Grind

def horizon (m b : Nat) (low : Nat → Bool) := 256 * Forest.ceilingD m b low

def extra (m b : Nat) (low : Nat → Bool) :=
  let n := horizon m b low
  ((n-1)/(64*b)+1)*(64*b)-n

theorem allWindows (b top : Nat) (hp : 0 < b) (ht : 4096*b ≤ top)
    (a : Nat) (ha : 4096*b ≤ a) (k : Nat) (p : Plan)
    (h : p ∈ Forest.windows b top hp ht a ha k) : p.b = b ∧ p.D ≤ top := by
  induction k generalizing a with
  | zero =>
    simp only [Forest.windows,List.mem_singleton] at h
    subst p;exact ⟨rfl,Nat.min_le_left ..⟩
  | succ k ih =>
    rw [Forest.windows] at h
    split at h
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨rfl,Nat.le_refl _⟩
    · rename_i lt
      rcases List.mem_cons.mp h with e|e
      · subst p;exact ⟨rfl,Nat.le_of_not_ge lt⟩
      · exact ih _ _ e

theorem fitsPlan {m b : Nat} {low : Nat → Bool} {l : 10 ≤ m} {hp : 0 < b}
    {p : Plan} (h : p ∈ Forest.plans m b low l hp) :
    256*p.D ≤ horizon m b low ∧
    p.B * (64*p.b) ≤ horizon m b low + extra m b low ∧ extra m b low < 64*b := by
  obtain ⟨a,e⟩ := allWindows _ _ _ _ _ _ _ _ h
  have z : 256*p.D ≤ horizon m b low := Nat.mul_le_mul_left _ e
  have u := p.size
  have pos := p.pos
  rw [Plan.B,a]
  let n := horizon m b low
  have v := Nat.div_le_div_right (c:=64*b) (show 256*p.D-1 ≤ n-1 by omega)
  have y := Nat.mul_le_mul_right (64*b) (Nat.succ_le_succ v)
  have m1 := Nat.div_mul_le_self (n-1) (64*b)
  have m2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < 64*b)).mp
    (Nat.lt_succ_self ((n-1)/(64*b)))
  unfold extra
  change _ ∧ _ ≤ n + (((n-1)/(64*b)+1)*(64*b)-n) ∧ _
  have r : ((n-1)/(64*b)+1)*(64*b) = ((n-1)/(64*b))*(64*b)+64*b := Nat.succ_mul _ _
  refine ⟨z,Nat.le_trans y ?_,?_⟩
  · rw [Nat.succ_eq_add_one];omega
  change ((n-1)/(64*b)+1)*(64*b)-n < 64*b
  rw [r];omega

theorem baseFits {w home b m g i : Nat} (cap : w*((home+1)*2^(2*b+64*m)) ≤ g)
    (valid : i < 2^(2*b+64*m)) :
    w*(home*2^(2*b+64*m)+i)+w ≤ g := by
  apply Nat.le_trans _ cap
  rw [← Nat.mul_succ,Nat.succ_mul home]
  exact Nat.mul_le_mul_left _ (by omega)

#print axioms fitsPlan
#print axioms baseFits
end EntryClock.Wiring

namespace EntryClock.Wiring
open PhaseClock Lean.Grind
variable {b m s T : Nat}

structure Large (s T b m : Nat) : Prop where
  round : b = Rate.lg s
  height : m = b.log2 / 8
  large : 2^80 ≤ b
  pos : 0 < T
  wide : Rate.lg (4*T) + b/4 < b

def homes (s T b m : Nat) := 2^(s-(2*b+64*m+b*T))

namespace Large
variable (h : Large s T b m)
include h

theorem bp : 0 < b := by have := h.large; omega
theorem mp : 10 ≤ m := by
  have e : ¬b.log2 < 80 := by rw [Nat.log2_lt (Nat.ne_of_gt h.bp)]; exact Nat.not_lt.mpr h.large
  rw [h.height];omega

theorem small : b < 2^(8*m+8) := by
  rw [← Nat.log2_lt (Nat.ne_of_gt h.bp),h.height];omega

theorem room : 2*b+64*m+b*T+18 ≤ s := by
  have l : 80 ≤ b := by have := h.large;omega
  have a := scaleGuard (b/4) (by omega)
  have p := Rate.smaller_stage h.pos h.round h.wide
  have v := (Nat.le_div_iff_mul_le (by have := h.pos; omega : 0 < 4*T)).mp
    (show b ≤ s/(4*T) by omega)
  rw [Nat.mul_left_comm b 4 T] at v
  have y := Rate.lower s b h.round h.bp
  have z := scaleGuard (b-1) (by omega)
  have x := Nat.log2_self_le (Nat.ne_of_gt h.bp)
  have r := Nat.lt_two_pow_self (n:=b.log2)
  rw [h.height];omega

theorem data : homes s T b m * (2^(2*b+64*m) * 2^(b*T)) = 2^s := by
  have := h.room
  rw [homes,← Nat.pow_add,← Nat.pow_add,Nat.sub_add_cancel (by omega)]

theorem manyHomes : 2^18 ≤ homes s T b m := by
  have := h.room
  exact Nat.pow_le_pow_right (by decide) (show 18 ≤ s-(2*b+64*m+b*T) by omega)

theorem narrow : 2^(b*T) < 2^s :=
  Nat.pow_lt_pow_right (by decide) (by have := h.room;omega)

theorem leafSize : 8 ≤ 2^(b*T) := by
  have e : b ≤ b*T := Nat.le_mul_of_pos_right _ h.pos
  have := h.large
  exact Nat.pow_le_pow_right (n:=2) (i:=3) (by decide) (by omega)

theorem allocated {home : Nat} (hh : home < homes s T b m) :
    2^(b*T)*((home+1)*2^(2*b+64*m)) ≤ 2^s := by
  calc
    _ = (home+1)*(2^(2*b+64*m)*2^(b*T)) := by rw [Nat.mul_comm,Nat.mul_assoc]
    _ ≤ homes s T b m * _ := Nat.mul_le_mul_right _ hh
    _ = _ := h.data

theorem four : 2*b+64*m ≤ 4*b := by
  have x : 2^(8*m) ≤ b := Nat.le_trans
    (Nat.pow_le_pow_right (by decide) (show 8*m ≤ b.log2 by rw [h.height];omega))
    (Nat.log2_self_le (Nat.ne_of_gt h.bp))
  have y := scaleGuard m h.mp
  have z : 2^m ≤ 2^(8*m) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

#print axioms data
#print axioms room
end Large
end EntryClock.Wiring
end


section
namespace EntryClock.Wiring
open Lean.Grind PhaseClock KeySpace Chirp
variable {K : Type} [CommRing K] {b m s T home : Nat}

theorem inChanges {xs ys : List Bool} {i z : Nat} (h : z ∈ changesAt i xs ys) :
    i ≤ z ∧ z < i + xs.length := by
  induction xs generalizing i ys with
  | nil => simp [changesAt] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [changesAt] at h
    | cons y ys =>
      rw [changesAt,List.mem_append] at h
      rw [List.length_cons]
      rcases h with e|e
      · split at e
        · contradiction
        · obtain rfl := List.mem_singleton.mp e;omega
      · have := ih e;omega

theorem requested (F : Forest K (2^m) (8*m+8) 8)
    (a : Fin (2^(2*b))) (c : Fin (2^(56*m))) (x y : F.X)
    {i : Nat} (hit : some i ∈ F.trace (ordinal m a c) x y) :
    ordinal m a c * 2^(8*m) ≤ i ∧ i < (ordinal m a c + 1) * 2^(8*m) ∧
    i < 2^(2*b+64*m) := by
  have h : i ∈ (F.trace (ordinal m a c) x y).filterMap id :=
    List.mem_filterMap.mpr ⟨_,hit,rfl⟩
  rw [F.issued] at h
  have z := inChanges h
  rw [F.width,show 8*m+8-8=8*m by omega,← Nat.succ_mul] at z
  have lt : ordinal m a c < 2^(2*b+56*m) := by
    rw [Nat.pow_add];exact Port.below a.isLt c.isLt
  have v := Nat.mul_le_mul_right (2^(8*m)) (show ordinal m a c + 1 ≤ 2^(2*b+56*m) from lt)
  rw [← Nat.pow_add,show 2*b+56*m+8*m=2*b+64*m by omega] at v
  exact ⟨z.1,z.2,Nat.lt_of_lt_of_le z.2 v⟩

def startBit (T b m home i : Nat) := 2^(b*T)*(home*2^(2*b+64*m)+i)

theorem actualPlacement (h : Large s T b m) (hh : home < homes s T b m)
    (F : Forest K (2^m) (8*m+8) 8)
    (a : Fin (2^(2*b))) (c : Fin (2^(56*m))) (x y : F.X)
    {i n pad : Nat} (hit : some i ∈ F.trace ((((physical F (2^(2*b)) (2^(56*m)) (ordinal m)).withBank (Aux (2^(b*T)) n pad)).slot
       a c).i) x y) :
    i < 2^(4*b) ∧ startBit T b m home i + 2^(b*T) ≤ 2^s ∧
    ∀ z, z < M (2^(b*T)) →
      place (2^s) (startBit T b m home i) (2^(b*T)) z < 2^(2*2^s) := by
  have e := (requested F a c x y (i:=i) hit).2.2
  have f := baseFits (h.allocated hh) e
  exact ⟨Nat.lt_of_lt_of_le e (Nat.pow_le_pow_right (by decide) h.four),f,
    fun _ hz => AuxProof.placed f hz⟩
#print axioms requested
#print axioms actualPlacement
end EntryClock.Wiring

namespace EntryClock.Wiring
open PhaseClock Lean.Grind Merge Graph
variable {K : Type} [CommRing K] {b m s T : Nat}

abbrev Lane (s T b m : Nat) :=
  (Fin (homes s T b m) × Fin (2^(2*b+64*m))) × Fin (2^(b*T))

def positions (s T b m : Nat) : Pack (Lane s T b m) :=
  ((bitsFin (s-(2*b+64*m+b*T))).pair (bitsFin (2*b+64*m))).pair (bitsFin (b*T))

theorem laneStart (x : Lane s T b m) :
    (positions s T b m).put x = startBit T b m x.1.1 x.1.2 + x.2.val := by
  simp only [positions,Pack.pair,bitsFin,startBit]
  rw [Nat.mul_comm _ (2^(b*T))]

theorem laneWidth (h : Large s T b m) : (positions s T b m).bits = s := by
  simp only [positions,Pack.pair,bitsFin]
  have := h.room;omega

theorem partitionData (h : Large s T b m) (d : Fin (2^s)) :
    let p := positions s T b m
    let x := p.get d
    startBit T b m x.1.1 x.1.2 + x.2.val = d.val ∧
    ∀ y : Lane s T b m, startBit T b m y.1.1 y.1.2 + y.2.val = d.val → y = x := by
  intro p x
  constructor
  · rw [← laneStart]
    exact p.right _ (by unfold p;rw [laneWidth h];exact d.isLt)
  · intro y hy
    rw [← laneStart] at hy
    exact (p.left y).symm.trans (congrArg p.get hy)


def sequence (a : K) (g w k : Nat) (x : Nat → K) : Nat → Nat → K
  | 0 => x
  | n+1 => Pair.part a g (k+n*w) w (sequence a g w k x n)

theorem contiguous (a : K) (g w k : Nat) (x : Nat → K) (n : Nat) (len : n*w ≤ g) :
    sequence a g w k x n = Pair.part a g k (n*w) x := by
  induction n with
  | zero => rw [sequence,Nat.zero_mul];exact (funext (Pair.unit a g k x)).symm
  | succ n ih =>
    rw [Nat.succ_mul] at len
    rw [sequence,ih (by omega),Nat.succ_mul,Pair.chain _ _ _ _ _ len]

def byHome (a : K) (s T b m : Nat) (x : Nat → K) : Nat → Nat → K
  | 0 => x
  | h+1 => sequence a (2^s) (2^(b*T)) (startBit T b m h 0)
      (byHome a s T b m x h) (2^(2*b+64*m))

theorem partitionKernel (h : Large s T b m) (a : K) (x : Nat → K) :
    byHome a s T b m x (homes s T b m) = Window.kernel a (2^s) x := by
  let z := 2^(2*b+64*m) * 2^(b*T)
  have good : z ≤ 2^s := by
    have y : 1 ≤ homes s T b m := Nat.pow_pos (by decide)
    exact Nat.le_trans (Nat.le_mul_of_pos_left z y) (Nat.le_of_eq h.data)
  have eq (i : Nat) : byHome a s T b m x i = sequence a (2^s) z 0 x i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [byHome,contiguous _ _ _ _ _ _ good,ih,sequence,Nat.zero_add,startBit,Nat.add_zero,
        Nat.mul_comm (2^(b*T)),Nat.mul_assoc]
  rw [eq,contiguous _ _ _ _ _ _ (Nat.le_of_eq h.data)]
  rw [h.data]
  exact funext (Pair.original a (2^s) x)

#print axioms partitionData
#print axioms partitionKernel
end EntryClock.Wiring

namespace EntryClock.Wiring
open PhaseClock Lean.Grind Merge
variable {K : Type} [CommRing K] {b m s T : Nat}

theorem horizonBound (m b : Nat) (low : Nat → Bool) :
    horizon m b low ≤ 512*2^(2*b+64*m) := by
  have h := Forest.peak low (2^(2*b)) m
  rw [← Nat.pow_add 2 (2*b) (64*m)] at h
  unfold horizon Forest.ceilingD;omega

theorem extraBound (h : Large s T b m) (low : Nat → Bool) :
    extra m b low < 64*b := by
  obtain ⟨_,u,_⟩ := Forest.paidCap m b low h.mp h.bp
  exact (fitsPlan u).2.2

theorem payBank {w n p q g : Nat} (leaf : 8 ≤ w) (many : 2^18 ≤ q)
    (nBound : n ≤ 512*2^(2*b+64*m)) (tail : p < 64*b)
    (size : q*(2^(2*b+64*m)*w) = g) :
    q*(3*2^(2*b+64*m)) + (n*(4+68*w)+4*p) ≤ g := by
  let z := 2^(2*b+64*m)
  have a : n*(4+68*w) ≤ 512*z*(72*w) :=
    Nat.mul_le_mul nBound (by omega)
  rw [Nat.mul_assoc,Nat.mul_left_comm z 72] at a
  have u : b ≤ z := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have v : z ≤ z*w := Nat.le_mul_of_pos_right _ (by omega)
  have d : 2^18*(z*w) ≤ g := Nat.le_trans (Nat.mul_le_mul_right _ many) (Nat.le_of_eq size)
  have r : q*z*8 ≤ g := by
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ leaf)) (Nat.le_of_eq size)
  rw [Nat.mul_left_comm q 3]
  unfold z at *
  omega

variable {a : K} (e : a+a=1) (low : Nat → Bool)
local notation "F" => Forest.tree e low m
local notation "U" => 2^(2*b)
local notation "G" => 2^(56*m)
local notation "W" => 2^(b*T)
local notation "Q" => homes s T b m

def sharedCodec (s T b m : Nat) :=
  ((bitsFin (tape (Forest.tree e low m) (2^(2*b)) (2^(56*m))).bits).vector (homes s T b m)).pair
    (bankCodec (2^(b*T)) (horizon m b low) (extra m b low))

theorem sharedFits (h : Large s T b m) : (sharedCodec e low s T b m).bits ≤ 2^s := by
  simp only [sharedCodec,Pack.pair,Pack.width,bitsFin,bankWidth]
  exact Nat.le_trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left Q (tapeBound F b (by have := h.mp;omega))) _)
    (payBank h.leafSize h.manyHomes (horizonBound m b low) (extraBound h low) h.data)

def fullCodec (s T b m : Nat) :=
  (sharedCodec e low s T b m).pair (bitsFin (2^s-(sharedCodec e low s T b m).bits))

theorem fullWidth (h : Large s T b m) : (fullCodec e low s T b m).bits = 2^s := by
  simp only [fullCodec,Pack.pair,bitsFin]
  exact Nat.add_sub_of_le (sharedFits e low h)

#print axioms fullWidth
end EntryClock.Wiring

namespace EntryClock.Wiring
open PhaseClock Lean.Grind Merge
variable {K : Type} [CommRing K] {s T b m k : Nat} {a : K}
variable (e : a+a=1) (low : Nat → Bool)
local notation "F" => Forest.tree e low m
local notation "U" => 2^(2*b)
local notation "G" => 2^(56*m)
local notation "W" => 2^(b*T)
local notation "Q" => homes s T b m
local notation "N" => horizon m b low
local notation "P" => extra m b low
local notation "B" => Aux W N P
local notation "Jc" => Addr F U G
local notation "Y" => PageAddr F U G
local notation "L" => homeCodec F U G W N P
local notation "A" => sharedCodec e low s T b m

def jobCodec (s T b m k : Nat) :=
  let C := sharedCodec e low s T b m
  ((bitsFin (k-2*2^s-C.bits)).pair C).pair (bitsFin (2*2^s))

theorem jobWidth (h : Large s T b m) (fit : 4*2^s ≤ k) :
    (jobCodec e low s T b m k).bits = k := by
  simp only [jobCodec,Pack.pair,bitsFin]
  have v := sharedFits e low h
  omega

def fixHome (home : Fin Q) (others : Fin Q → Y) (z : Y) : Fin Q → Y :=
  fun j => if j = home then z else others j

def inputAt (home : Fin Q) (others : Fin Q → Y) (high : Fin (2^(k-2*2^s-(A).bits)))
    (x : Rows.Tape K) : Bounded L (2^s) K :=
  fun i d =>
    let v := (L).get i
    Rows.get x ((jobCodec e low s T b m k).put
      ((high,(fixHome e low home others v.1,v.2)),d)) 0

theorem inputRead (home : Fin Q) (others : Fin Q → Y) (high : Fin (2^(k-2*2^s-(A).bits)))
    (x : Rows.Tape K) (z : Y) (v : B) (d : Fin (2^(2*2^s))) :
    loadFinite L (2^s) (inputAt e low home others high x) (z,v) d =
    Rows.get x ((high.val*2^(A).bits + (A).put (fixHome e low home others z,v))*2^(2*2^s)+d.val) 0 := by
  simp only [loadFinite,d.isLt,dite_true,inputAt,(L).left]
  rfl

theorem sourceBound (h : Large s T b m) (fit : 4*2^s ≤ k)
    (high : Fin (2^(k-2*2^s-(A).bits))) (z : Fin Q → Y) (v : B) (d : Fin (2^(2*2^s))) :
    (high.val*2^(A).bits + (A).put (z,v))*2^(2*2^s)+d.val < 2^k := by
  have hn := (jobCodec e low s T b m k).bound ((high,(z,v)),d)
  rw [jobWidth e low h fit] at hn
  exact hn

theorem actualPage (h : Large s T b m) (fit : 4*2^s ≤ k)
    (home : Fin Q) (high : Fin (2^(k-2*2^s-(A).bits))) (others : Fin Q → Y)
    (x : Rows.Tape K) (v : B) (d : Fin (2^(2*2^s))) :
    let y := inputAt e low home others high x
    let base := startBit T b m home
    let p := Phases.paired a e (2^s) W (Nat.le_of_lt h.narrow) base
    let st := Phases.stable a e (2^s) W (Nat.le_of_lt h.narrow) base
    let R := Defect.concrete Jc W N P a (2^s) base
    let f := (physical F U G (ordinal m)).withBank B
    let H : Halving (Data (Jc × B) K) := bank (bank (halves a e))
    let rep := fun q : Plan => tapeRep (K:=K) (I:=Jc × B) (J:=q.Count)
    let u := halvesAt F U G (loadFinite L (2^s) y)
    let z := (others home,v)
    let src := (high.val*2^(A).bits + (A).put (others,v))*2^(2*2^s)+d.val
    src < 2^k ∧
    gatherAt F U G ((f.home p st R h.mp b h.small).page H rep (Forest.plans m b low h.mp h.bp)
      0 u) z d =
      Rows.get x src 0 + joinTape F U G (0,pull F U G
        ((many F U G (ordinal m)).product p (extend F U G (sectionAt v u.1)))) (others home) d := by
  intro y base p st R f H rep u z src
  refine ⟨sourceBound e low h fit high others v d,?_⟩
  let i : Fin (2^(L).bits) := ⟨(L).put z,(L).bound z⟩
  have a := congrFun (congrFun (finitePage e low (2^s) W home b N P
    (Nat.le_of_lt h.narrow) h.bp h.mp h.small y) i) d
  have hz : (L).get i = z := (L).left _
  have v0 : y i d = Rows.get x src 0 := by
    have t : fixHome e low home others (others home) = others := by
      funext j;unfold fixHome;split <;> grind
    unfold y inputAt
    rw [hz]
    dsimp only [z]
    rw [t]
    rfl
  have plus {u v : Bounded L (2^s) K} : (u+v) i d = u i d + v i d := rfl
  rw [plus,v0] at a
  simp only [storeFinite,hz] at a
  exact a
#print axioms actualPage
end EntryClock.Wiring

namespace EntryClock.Wiring
open PhaseClock Lean.Grind Lean.Grind.Semiring
variable {K I J : Type} [CommRing K]


inductive Piece (p : Phases K) : (Data J K → Nat → K) → Prop
  | get (i : J) : Piece p (fun x => x i)
  | zero : Piece p (fun _ _ => 0)
  | plus {f g : Data J K → Nat → K} : Piece p f → Piece p g → Piece p (fun x => f x + g x)
  | scale {f : Data J K → Nat → K} (c : K) : Piece p f → Piece p (fun x d => c * f x d)
  | call {f : Data J K → Nat → K} (j : Nat) : Piece p f → Piece p (fun x => p.T j (f x))

namespace Piece
variable {p : Phases K} {f : Data J K → Nat → K} {g : Data I K → Nat → K}

theorem mix (h : Piece p f) (x y : Data J K) : f (x+y) = f x + f y := by
  induction h with
  | get => rfl
  | zero => funext d;exact (add_zero _).symm
  | @plus a b _ _ s t =>
    dsimp only;rw [s,t]
    funext d
    change (a x d + a y d) + (b x d + b y d) = (a x d + b x d) + (a y d + b y d)
    grind
  | @scale f c _ z => dsimp only;rw [z];funext d;exact left_distrib c (f x d) (f y d)
  | call j _ z => dsimp only;rw [z,p.add]

theorem none (h : Piece p f) : f 0 = 0 := by
  have e := h.mix 0 0
  rw [show (0+0 : Data J K) = 0 by funext i d;exact add_zero _] at e
  funext d
  have a := congrFun e d
  change f 0 d = f 0 d + f 0 d at a
  change f 0 d = 0
  grind

theorem distribute (h : Piece p f) (x : Data J K) (c : K) :
    f (fun i d => c * x i d) = fun d => c * f x d := by
  induction h with
  | get => rfl
  | zero => funext d;exact (mul_zero _).symm
  | @plus a b _ _ s t =>
    dsimp only;rw [s,t];funext d;exact (left_distrib c (a x d) (b x d)).symm
  | @scale f e _ z =>
    dsimp only;rw [z];funext d;rw [← mul_assoc,CommRing.mul_comm e c,mul_assoc]
  | call j _ z => dsimp only;rw [z,KeySpace.Contact.scale]

theorem commute (h : Piece p f) (x : Data J K) (j : Nat) :
    f (fun i => p.T j (x i)) = p.T j (f x) := by
  induction h with
  | get => rfl
  | zero => exact (p.zero j [true]).symm
  | plus _ _ s t => dsimp only;rw [s,t,p.add]
  | scale _ _ z => dsimp only;rw [z,KeySpace.Contact.scale]
  | call i _ z => dsimp only;rw [z,p.pass]

theorem interchange (h : Piece p f) (k : Piece p g) (x : J → I → Nat → K) :
    f (fun j => g (x j)) = g (fun i => f (fun j => x j i)) := by
  induction h with
  | get => rfl
  | zero => exact k.none.symm
  | plus _ _ a b => dsimp only;rw [a,b]; exact (k.mix _ _).symm
  | scale c _ a => dsimp only;rw [a];exact (k.distribute _ c).symm
  | call i _ a => dsimp only;rw [a];exact (k.commute _ i).symm

theorem run {q : Phases K} (sub : ∀ i, ∃ j, q.T i = p.T j)
    (h : Piece p f) (is : List Nat) : Piece p (fun x => q.run is (f x)) := by
  induction is generalizing f with
  | nil => exact h
  | cons i is ih =>
    obtain ⟨j,e⟩ := sub i
    simp only [Phases.run,e]
    exact ih (.call j h)

end Piece
#print axioms Piece.interchange
end EntryClock.Wiring

namespace EntryClock.Wiring
open PhaseClock Lean.Grind Lean.Grind.Semiring
variable {K I J : Type} [CommRing K] {m : Nat} {p q : Phases K}

def ByRows (p : Phases K) (v : Data J K → Data I K) :=
  ∀ i, Piece p (fun x => v x i)

theorem foldRows (f : Data I K → Nat → Data I K) (ns : List Nat)
    (h : ∀ v : Data J K → Data I K, ByRows p v → ∀ i, ByRows p (fun x => f (v x) i))
    (v : Data J K → Data I K) (a : ByRows p v) : ByRows p (fun x => ns.foldl f (v x)) := by
  induction ns generalizing v with
  | nil => exact a
  | cons i ns ih => exact ih _ (h _ a i)

variable {r : Forest K (2^m) (8*m+8) 8} (w : Wiring r I)

theorem liftedRows (sub : ∀ j, ∃ i, q.T j = p.T i) (u : Nat)
    (v : Data J K → Data r.X K) (a : ByRows p v) (y : r.X) :
    Piece p (fun x => q.lifted r u r.a (v x) y) := by
  simp only [← Phases.row]
  suffices ∀ n, Piece p (fun x => q.scan r u (v x) y n) from this _
  intro n
  induction n with
  | zero => exact .zero
  | succ n ih =>
    let z := r.pack.get n
    exact .plus ih (.scale (r.pack.entry r.a n y)
      (Piece.run sub (a z) ((r.trace u z y).filterMap id)))

theorem factorRows (sub : ∀ j, ∃ i, q.T j = p.T i) (u g : Nat)
    (v : Data J K → Data I K) (a : ByRows p v) :
    ByRows p (fun x => w.factor q u g (v x)) := by
  intro t
  simp only [factor]
  apply Piece.plus (a t)
  split
  · exact liftedRows sub _ _ (fun z => a ((w.slot u g).src t z)) _
  · exact .zero

theorem productRows (sub : ∀ j, ∃ i, q.T j = p.T i)
    (v : Data J K → Data I K) (a : ByRows p v) :
    ByRows p (fun x => w.product q (v x)) := by
  unfold product
  refine foldRows _ _ ?_ v a
  intro y h u t
  apply Piece.plus (h t)
  have o : ByRows p (fun x => w.opening u (y x)) := by
    intro b
    simp only [opening]
    split
    · exact h _
    · exact .zero
  exact foldRows _ (List.range' 0 w.G) (fun z e g => w.factorRows sub u g z e) _ o t

variable (F : Forest K (2^m) (8*m+8) 8) (u g : Nat)
def idealCell (p : Phases K) (x : Data (Addr F u g) K) :=
  pull F u g ((many F u g (ordinal m)).product p (extend F u g x))

theorem idealRows (sub : ∀ j, ∃ i, q.T j = p.T i) : ByRows p (idealCell F u g q) :=
  fun t => (many F u g (ordinal m)).productRows sub (extend F u g)
    (fun i => .get (put F u g i)) (get F u g t)

#print axioms productRows
#print axioms idealRows
end EntryClock.Wiring

namespace EntryClock.Wiring.Column
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph PaperCompact
variable {K H J S : Type} [CommRing K] [DecidableEq H] {p : Phases K}

abbrev Index (H J S : Type) := (H → Bool × J) × S × Nat
abbrev Cell (J K : Type) := Data J K → Data J K

def lower (u : H → Bool × J) (i : H) (z : J) := fun a => if a=i then (false,z) else u a

def read (x : Index H J S → K) (u : H → Bool × J) (s : S) (i : H) : Data J K :=
  fun a d => x (lower u i a,s,d)

def atom (S : Type) (i : H) (f : Cell J K) (h : ByRows p f) : Op K (Index H J S) where
  app x y := if (y.1 i).1 then f (read x y.1 y.2.1 i) (y.1 i).2 y.2.2 else 0
  linear x z y := by
    split
    · exact congrFun ((h _).mix (read x y.1 y.2.1 i) (read z y.1 y.2.1 i)) _
    · exact (add_zero _).symm

theorem zeroAt (S : Type) (i : H) (f g : Cell J K) (h : ByRows p f) (k : ByRows p g) :
    atom S i f h * atom S i g k = 0 := by
  apply Op.point
  rintro x ⟨u,s,d⟩
  have e : read ((atom S i g k).app x) u s i = 0 := by
    funext a d
    simp [atom,read,lower]
    rfl
  simp only [Op.mul_apply,Op.zero_apply,atom]
  split
  · exact congrFun ((congrArg (fun y => f y (u i).2) e).trans (h _).none) d
  · rfl

theorem move (S : Type) (i j : H) (f g : Cell J K) (h : ByRows p f) (k : ByRows p g) :
    atom S i f h * atom S j g k = atom S j g k * atom S i f h := by
  by_cases eq : i=j
  · subst j;rw [zeroAt,zeroAt]
  apply Op.point
  rintro x ⟨u,s,d⟩
  have a (z : J) : lower u i z j = u j := by simp [lower,Ne.symm eq]
  have b (z : J) : lower u j z i = u i := by simp [lower,eq]
  have sw (z t : J) : lower (lower u j t) i z = lower (lower u i z) j t := by
    funext l;unfold lower;split <;> split <;> grind
  simp only [Op.mul_apply,atom]; unfold read
  cases hi : (u i).1 <;> cases hj : (u j).1 <;>
    simp only [a,b,sw,hi,hj,Bool.false_eq_true,ite_false,ite_true]
  · exact (congrFun (k (u j).2).none d).symm
  · exact congrFun (h (u i).2).none d
  · exact congrFun ((h (u i).2).interchange (k (u j).2)
      (fun z t d => x (lower (lower u i z) j t,s,d))) d

theorem list (S : Type) (f : H → Cell J K) (h : ∀ i, ByRows p (f i)) (hs : List H) :
    Pages (hs.map fun i => atom S i (f i) (h i)) := by
  induction hs with
  | nil => exact True.intro
  | cons i hs ih =>
    refine ⟨zeroAt ..,?_,ih⟩
    clear ih
    induction hs with
    | nil => rw [List.map_nil,pageSum,mul_zero,zero_mul]
    | cons j hs ih =>
      rw [List.map_cons,pageSum,left_distrib,right_distrib,move S i j,ih]

#print axioms list
end EntryClock.Wiring.Column

namespace EntryClock.Wiring.Column
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph PaperCompact
variable {K : Type} [CommRing K] {a : K} (e : a+a=1) (low : Nat → Bool)
    {s T b m : Nat} (h : Large s T b m)
local notation "F" => Forest.tree e low m
local notation "U" => 2^(2*b)
local notation "G" => 2^(56*m)
local notation "W" => 2^(b*T)
local notation "H" => Fin (homes s T b m)
local notation "N" => horizon m b low
local notation "P" => extra m b low
local notation "B" => Aux W N P
local notation "Jc" => Addr F U G
local notation "V" => Index H Jc B

def phases (i : H) := Phases.paired a e (2^s) W (Nat.le_of_lt h.narrow) (startBit T b m i)
def library := Phases.paired a e (2^s) W (Nat.le_of_lt h.narrow) id
def cell (i : H) := idealCell F U G (phases e h i)

theorem shaped (i : H) : ByRows (library e h) (cell e low h i) :=
  idealRows _ _ _ (fun j => ⟨startBit T b m i j,rfl⟩)

def actual (i : H) := atom B i (cell e low h i) (shaped e low h i)

def offer (i : H) (x : V → K) (u : H → Bool × Jc) :
    Data (PageAddr F U G × B) K :=
  fun z d => x ((fun l => if l=i then (tape F U G).get z.1 else u l),z.2,d)

def run (i : H) (x : V → K) (z : V) :=
  let base := startBit T b m i
  let p := phases e h i
  let st := Phases.stable a e (2^s) W (Nat.le_of_lt h.narrow) base
  let R := Defect.concrete Jc W N P a (2^s) base
  let f := (physical F U G (ordinal m)).withBank B
  let L : Halving (Data (Jc × B) K) := bank (bank (halves a e))
  let ρ := fun q : Plan => tapeRep (K:=K) (I:=Jc × B) (J:=q.Count)
  let y := offer e low i x z.1
  let u := halvesAt F U G y
  let out := f.home p st R h.mp b h.small
  gatherAt F U G (out.page L ρ (Forest.plans m b low h.mp h.bp) 0 u)
    (pageAddress F U G (z.1 i).1 (z.1 i).2,z.2.1) z.2.2

theorem readLower (i : H) (x : V → K) (u : H → Bool × Jc) (v : B) :
    sectionAt v (halvesAt F U G (offer e low i x u)).1 = read x u v i := by
  funext t d
  simp only [sectionAt,halvesAt,offer,pageAddress,(tape F U G).left,read]
  rfl

theorem run_eq (i : H) (x : V → K) :
    run e low h i x = (1 + actual e low h i).app x := by
  funext z
  obtain ⟨u,v,d⟩ := z
  let y := offer e low i x u
  let r := (pageAddress F U G (u i).1 (u i).2,v)
  have eq := congrFun (congrFun (packedTapeAux e low (2^s) W i b N P
    (Nat.le_of_lt h.narrow) h.bp h.mp h.small y) r) d
  apply eq.trans
  have add (f g : Data (PageAddr F U G × B) K) : (f+g) r d = f r d + g r d := rfl
  have seen : y r d = x (u,v,d) := by
    simp only [y,r,offer,pageAddress,(tape F U G).left]
    have s : (fun l => if l=i then u i else u l) = u := by funext l;split <;> grind
    rw [s]
  rw [add,seen,Op.add_apply,Op.one_apply]
  apply congrArg (x (u,v,d) + ·)
  have entry (f : Data (Jc × B) K) :
      gatherAt F U G (0,f) r d = if (u i).1 then f ((u i).2,v) d else 0 := by
    simp only [gatherAt,r,joinTape,pageAddress,(tape F U G).left]
    split <;> rfl
  rw [entry,readLower]
  split <;> simp only [actual,atom] <;> split <;> first | rfl | contradiction

def batch (is : List H) := is.map (actual e low h)

theorem legal (is : List H) : Pages (batch e low h is) :=
  list B (cell e low h) (shaped e low h) is

theorem allRuns (is : List H) (x : V → K) :
    is.foldr (run e low h) x = (pageProduct (batch e low h is)).app x := by
  induction is with
  | nil => funext i;exact (Op.one_apply x i).symm
  | cons i is ih =>
    rw [List.foldr_cons,run_eq,ih];rfl

#print axioms legal
#print axioms allRuns
end EntryClock.Wiring.Column

namespace EntryClock.Wiring.Column
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph PaperCompact
variable {K : Type} [CommRing K] {a : K} (e : a+a=1) (low : Nat → Bool)
    {s T b m : Nat} (h : Large s T b m)
local notation "F" => Forest.tree e low m
local notation "U" => 2^(2*b)
local notation "G" => 2^(56*m)
local notation "W" => 2^(b*T)
local notation "H" => Fin (homes s T b m)
local notation "N" => horizon m b low
local notation "P" => extra m b low
local notation "B" => Aux W N P
local notation "Jc" => Addr F U G
local notation "V" => Index H Jc B
open PaperSupport PaperCutoff Graph.Slices PaperCompact.LocalProduct PaperCompact.Cross PaperCompact.OneTail
variable (is : List (Fin (homes s T b m))) (q : Division K)
local notation "A" => Op K V
local notation "us" => batch e low h is

theorem uncut (x : V → K) :
    (PaperCompact.total (PaperCompact.exp (Native.liftDivision (I:=V) q) (pageSum us)) is.length).app x =
    is.foldr (run e low h) x := by
  have z := (pages (Native.liftDivision (I:=V) q) _ (legal e low h is)).2
  rw [show (us).length = is.length by simp [batch]] at z
  rw [z,allRuns]

theorem joined {J : Type} {D : A} {ell : Nat}
    {z : Supplier (Native.action K _) (batch e low h is) D ell} (w : Window z)
    {tg fg : Nat → A} {μ : Cross.Masks J A} {xs : List J} {R k d : Nat} {c : Bank μ}

    (r : OneTail.Plan w tg fg) (nest : Nested μ) (sound : c.Sound k)
    (grades : c.Grades xs R k) (room : 16^3*R^2*2^k ≤ d^3)
    (hd : 0 < d) (hr : 0 < R) (base : 484*2^k ≤ R*d^2)
    (out : project μ (c.load []) d = 1-w.M)
    (root : c.call [] = pageProduct us) (x : V → K) :
    let v := c.bill xs d k
    (OneTail.run w (Native.liftDivision (I:=V) q) tg fg 1 v.1).app x = is.foldr (run e low h) x ∧
      48*v.2 ≤ xs.length := by
  have a := OneTail.paired w (Native.liftDivision (I:=V) q) r nest sound grades room hd hr base
    out root (legal e low h is) 1
  dsimp only at a ⊢
  rw [mul_one,mul_one] at a
  rw [a.1,allRuns]
  exact ⟨rfl,a.2⟩

#print axioms joined
end EntryClock.Wiring.Column

namespace EntryClock.Wiring.Column
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph PaperCompact
variable {K H J S : Type} [CommRing K] [DecidableEq H] {p : Phases K}

def marker (c : S → K) (w : S → S) : Op K (Index H J S) where
  app x y := c y.2.1 * x (y.1,w y.2.1,y.2.2)
  linear _ _ _ := left_distrib ..

theorem foreign (c : S → K) (w : S → S) (i : H) (f : Cell J K) (hf : ByRows p f) :
    marker c w * atom S i f hf = atom S i f hf * marker c w := by
  apply Op.point
  rintro x ⟨u,s,d⟩
  simp only [Op.mul_apply,marker,atom]
  split
  · exact (congrFun ((hf _).distribute (read x u (w s) i) (c s)) d).symm
  · exact mul_zero _

theorem crossed (c : S → K) (w : S → S) (i j : H) (f g : Cell J K)
    (hf : ByRows p f) (hg : ByRows p g) :
    marker c w * atom S i f hf * atom S j g hg =
    atom S j g hg * (marker c w * atom S i f hf) := by
  rw [mul_assoc,move S i j,← mul_assoc,foreign,mul_assoc]

def mask (K : Type) [CommRing K] (t : (H → Bool × J) → S → Bool) : Op K (Index H J S) where
  app x y := if t y.1 y.2.1 then x y else 0
  linear _ _ _ := by split <;> simp only [add_zero]

theorem cut (t : (H → Bool × J) → S → Bool) (i : H) (f : Cell J K) (hf : ByRows p f)
    (away : ∀ u s j, t (lower u i j) s = t u s) :
    mask K t * atom S i f hf = atom S i f hf * mask K t := by
  apply Op.point
  rintro x ⟨u,s,d⟩
  simp only [Op.mul_apply,mask,atom]
  unfold read
  simp only [away]
  cases t u s <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  split
  · exact (congrFun (hf _).none d).symm
  · rfl

#print axioms cut
#print axioms crossed
end EntryClock.Wiring.Column

namespace Port.Box.Tri
open Lean.Grind Lean.Grind.Semiring Lean.Grind.Ring OccupiedCube OccupiedCube.Parity
  OccupiedCube.Physical Graph
attribute [local instance] Lean.Grind.Ring.intCast
variable {K : Type} [Ring K] {k m : Nat} (t : Body K k m)
  (N : Nat) (read : Nat → Word) {rank : Word → Nat}
  (tags : Nat → Nat → List Nat) (wt : Nat → Nat → K) (r : Nat)
  {c : K} {h d : Nat}



theorem normalized (u : K) (hu : u*Int.cast factor = 1)
    (sets : Nat → List Nat) (weights : Nat → K)
    (ok : Aligned N read rank)
    (short : ∀ j, j<r → ∀ i ∈ sets j, i<N)
    (fixed : ∀ z j, j<r → tags (rank z) j = sets j ∧ wt (rank z) j = u*weights j)
    (width : ∀ j, j<r → (sets j).length = 35)
    (safe : ∀ z, rank z < m) (hc : c+c=1) (hd : d < 2^k)
    (bare : Acts c h d rank (C N) t.box) (x : Bank K) (z : Word) :
    (selector t N read tags wt r).eval c x h d (rank z) =
      Triangle.sum (fun j => weights j * x h d (rank (Geometry.change z (sets j)))) r := by
  refine Eq.trans (occupied t N read tags wt r sets (fun j => u*weights j)
    ok short fixed width safe hc hd bare x z) ?_
  simp only [mul_assoc]
  rw [Triangle.sum_left,← mul_assoc,intCast_mul_comm factor u,hu,one_mul]

theorem build_length (U : Box K k m) (hm : 0 < m) (D : Nat) (a : Triangle.Table)
    (v : Nat → K) (j : Nat) (hj : j ≤ D) :
    (build U hm D a v j hj).plan.rows.length = (D+j)*U.rows.length + (j+1) := by
  induction j with
  | zero =>
    simp only [build,Trace.append,Trace.start,List.length_append,List.length_singleton,
      up_length,index,Nat.add_zero]
  | succ j ih =>
    simp only [build,Trace.append,List.length_append,List.length_singleton,
      Trace.more,serial_length,ih (by omega),Nat.add_mul,Nat.succ_mul]
    omega

theorem selector_length :
    (selector t N read tags wt r).rows.length = 70*t.box.rows.length + 36 := by
  have b : (letter t N read).rows.length = t.box.rows.length := by
    simp only [letter,Body.flank,weigh,List.length_map,Body.post,Body.box,List.length_append,List.length_singleton]
  rw [selector,plan,build_length,b]

#print axioms normalized
#print axioms selector_length
end Port.Box.Tri
end


section
namespace HalitZiyaKARTAL
open Lean.Grind PaperSupport PaperCutoff

theorem line_cutoff {R I K : Type} [Ring R] [Ring K]
    (label : I → Nat) (act : R → (I → K) → I → K)
    (unit : ∀ x, act 1 x = x)
    (diff : ∀ A B x i, act (A-B) x i = act A x i - act B x i)
    (comp : ∀ A B x, act (A*B) x = act A (act B x))
    (point : ∀ A, (∀ x i, act A x i = 0) → A = 0)
    (ell : Nat) (bound : ∀ i, label i < ell)
    (D F : R) (d : Gap label act 0 D) (f : Gap label act 1 F)
    (h : delta D (delta D F) = 0) (k : Nat) (hk : 2*ell ≤ k+1) :
    run (stepU D (D+F)) k = 0 ∧ run (stepV D (D+F)) k = 0 := by
  obtain ⟨one,sub,gD,gF,dead⟩ := laws label act unit diff comp point ell bound D F d f
  exact filtered D F ell (Gap label act) one sub gD gF dead h k hk

#print axioms line_cutoff
end HalitZiyaKARTAL

namespace Rows.Raw
open Port Lean.Grind
variable {K : Type} [CommRing K] (a : K) (G T : Nat)
  (make : Nat → Recipe K) (gen : Nat → Nat)

def choose (g : Nat) := if g<G then Pair.plan a g else make g

def setup (g : Nat) :=
  if g<G then 5*g else gen g + bill (scans 1) (make g).rows

structure Large (g c : Nat) : Prop where
  correct : Correct a g (make g)
  generate : gen g ≤ 2^(2*g)
  tables : bill (scans 1) (make g).rows ≤ 2^(2*g)
  ordinary : bill (scans 1) (make g).rows ≤ c*((make g).B*Rate.rate T 56 g)
  calls : 4*bill (price 1 (Rate.rate T 56)) (make g).rows ≤ 3*((make g).B*Rate.rate T 56 g)

omit [CommRing K] in
theorem listSize (rs : List (Row K)) : rs.length ≤ bill (scans 1) rs := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    have := r.positive
    rw [List.length_cons,bill,scans,Nat.one_mul]
    omega

variable {c : Nat}
theorem family (big : ∀ g, dyadic g → G≤g → Large a T make gen g c) (g : Nat) (dy : dyadic g) :
    Correct a g (choose a G make g) ∧
    Budget g (c+5*(G+1)) (setup G make gen g) (Rate.rate T 56) (choose a G make g) := by
  have h : 0<g := by obtain ⟨j,rfl⟩ := dy;exact Nat.pow_pos (by decide)
  have e : 1≤Rate.rate T 56 g := Nat.mul_pos (Rate.root_pos h) (Nat.pow_pos (by decide))
  rw [choose,setup]
  split
  · exact ⟨Pair.correct _ _,Rate.budget a _ _ _ e
      (Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ e)) (by omega)⟩
  · have v := big g dy (by omega)
    exact ⟨v.correct,e,Nat.le_trans (listSize _) (Nat.le_add_left ..),
      Nat.le_trans (Nat.add_le_add v.generate v.tables) (by
        rw [← Nat.two_mul];exact Nat.mul_le_mul_right _ (by omega)),
      Nat.le_trans v.ordinary (Nat.mul_le_mul_right _ (by omega)),v.calls⟩

theorem paid (big : ∀ g, dyadic g → G≤g → Large a T make gen g c)
    (g f : Nat) (dy : dyadic g) (room : g<f) (x : Tape K)
    (pos : 0<x.size) (mul : 2^(4*g) ∣ x.size) :
    Answer a g x (descend (choose a G make) f g x) ∧
    expense (choose a G make) (setup G make gen) f g x.size ≤
      4*overhead (c+5*(G+1))*(x.size*(g.sqrt*2^(56*Rate.star g))) := by
  have v := family a G T make gen big
  have ok := fun n h => (v n h).1
  refine ⟨all_sizes ok f g dy room x mul,Nat.le_trans
    (Rows.paid ok (fun n h => (v n h).2) f g x.size dy pos mul) ?_⟩
  have h : 0<g := by obtain ⟨j,rfl⟩ := dy;exact Nat.pow_pos (by decide)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Rate.dominated T g h)))))
#print axioms paid
end Rows.Raw

namespace Port.Box
open Lean.Grind
variable {K : Type} [CommRing K] {g m : Nat}
def array (b : Box K (2*g) m) (H : Nat) (x : Rows.Tape K) :=
  Rows.applyPlan (fun _ _ => #[]) g H m b.rows.length (b.rows.map Rows.record) x

theorem raw_at (b : Box K (2*g) m) (c : K) (H : Nat) (x : Rows.Tape K)
    {h d j : Nat} (hh : h<H) (hd : d<2^(2*g)) (hj : j<m) :
    Rows.get (b.array H x) ((h*m+j)*2^(2*g)+d) 0 =
    b.eval c (Rows.initial m (2^(2*g)) x 0) h d j := by
  let f : Rows.Child K := fun w z => Rows.tab (2^(4*w))
    (Window.kernel c w (fun i => Rows.get z i 0))
  have ready : Rows.Ready g c f := fun _ _ _ _ _ _ hi => Rows.get_tab _ _ hi
  have e {n : Nat} {s : Shape} (rs : List (Row K)) (ok : Good 0 (2^(2*g)) rs n s) :
      Good g (2^(2*g)) rs n s ∧ ∀ y,
        Rows.run (fun _ _ => #[]) (Table.make g) (2^g) H (2^(2*g)) (rs.map Rows.record) y =
        Rows.run f (Table.make g) (2^g) H (2^(2*g)) (rs.map Rows.record) y := by
    induction rs generalizing s n with
    | nil => exact ⟨trivial,fun _ => rfl⟩
    | cons r rs ih =>
      have z : r.width=0 := ok.1.1.elim id (fun h => False.elim ((Nat.not_lt_zero _) h.1))
      have t := ih ok.2
      refine ⟨⟨⟨.inl z,ok.1.2⟩,t.1⟩,fun y => ?_⟩
      rw [List.map_cons,Rows.run,Rows.run,t.2]
      simp only [Rows.save,Rows.record,z,ite_true]
  obtain ⟨good,idle⟩ := e b.rows b.good
  have fit : Rows.Fits g m b.rows.length b.rows := ⟨good,Nat.le_refl _,b.square⟩
  simp only [array,Rows.applyPlan]
  rw [idle]
  exact Rows.result_at f ready b.rows fit x hh hj hd
#print axioms raw_at
end Port.Box

namespace Graph.Signed.Stationary.Grid.Wire.Deck
open Lean.Grind Route OccupiedCube.Substitute PaperCompact PaperCompact.Cross PaperCompact.LocalSum
variable {K Y : Type} [CommRing K] {m H R w g : Nat}
  (v : Deck K Y H m R w (2*g)) (s : Scalars K) (d : Nat)

theorem array_read (hd : 2≤d) {f : Vec K} (A : Nat) (x : Rows.Tape K)
    (input : Holds (Codec.all H m R w) (2*g) (v.homes.zone [] d)
      (Rows.initial (size (Codec.all H m R w) (v.homes.zone [] d)) (2^(2*g)) x 0) f)
    {y : Control} (hy : (Codec.all H m R w).ok y) (hz : v.homes.zone [] d y=true)
    {h l : Nat} (hh : h<A) (hl : l<2^(2*g)) :
    let B := size (Codec.all H m R w) (v.homes.zone [] d)
    let j := rank (Codec.all H m R w) (v.homes.zone [] d) y
    let z := Rows.applyPlan (fun _ _ => #[]) g A B (v.charge s d).length
      ((v.charge s d).map Rows.record) x
    Rows.get z ((h*B+j)*2^(2*g)+l) 0 =
      (run v.graph).app ((cut K (fun z : Index Data => index z)
        (v.homes.moving.tail [] d)).app (f h)) (bundle y l) :=
  ((v.fast s).compiled [] v.height d).raw_at s.c A x hh hl (below _ hy hz) |>.trans
    (v.result s d hd input y hy hz h l hl)
#print axioms array_read
end Graph.Signed.Stationary.Grid.Wire.Deck

namespace Graph.Signed.Stationary.Grid.Wire.Deck
open Lean.Grind Route Port Box OccupiedCube.Substitute PaperCompact.Cross
variable {K Y : Type} [CommRing K] {m H R w k : Nat}
  (v : Deck K Y H m R w k) (s : Scalars K) (src : Nat → Nat)

def block (d : Nat) := (v.fast s).compiled [] v.height d
def placeAll (d p : Nat) : Nat → List (Row K)
  | 0 => []
  | n+1 =>
    let rs := (v.block s d).place p (src d)
    rs ++ placeAll (d+1) (p+rs.length) n

theorem same_bill (d p n A : Nat) (r : Nat → Nat) :
    bill (scans A) (v.placeAll s src d p n) = bill (scans A) (v.accounting s d n) ∧
    bill (price A r) (v.placeAll s src d p n) = bill (price A r) (v.accounting s d n) := by
  induction n generalizing p d with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [placeAll,accounting]
    have e := copy_bill p (src d) 1 (Nat.lt_succ_self 0) A r (v.charge s d) 0
      (fun _ => size (full H m R w) (v.homes.zone [] d))
    simp only [Nat.one_mul] at e
    simp only [append_fee,(ih (d+1) _).1,(ih (d+1) _).2]
    exact ⟨congrArg (· + _) e.1,congrArg (· + _) e.2⟩

def resultAt (d p : Nat) : Nat → Nat
  | 0 => (v.block s d).dest p (src d)
  | j+1 => resultAt (d+1) (p+((v.block s d).place p (src d)).length) j


def spanSize (d : Nat) := size (full H m R w) (v.homes.zone [] d)

theorem staged (d p n : Nat) (t : Shape)
    (input : ∀ j, j<n → src (d+j)≤p ∧ t (src (d+j))=v.spanSize (d+j)) :
    let rs := v.placeAll s src d p n
    Good 0 (2^k) rs p t ∧ ∀ j, j<n →
    let h := v.resultAt s src d p j
    h ≤ p+rs.length ∧ finalSize rs p t h = v.spanSize (d+j) ∧
    ∀ (x : Store K) b l i, i<v.spanSize (d+j) →
      Port.run (Window.arithmetic s.c) rs p x h b l i =
        v.read s (d+j) (x (src (d+j))) b l i := by
  induction n generalizing d p t with
  | zero => exact ⟨trivial,fun j h => False.elim ((Nat.not_lt_zero _) h)⟩
  | succ n ih =>
    let a := v.block s d
    let rs := a.place p (src d)
    have z := input 0 (by omega)
    simp only [Nat.add_zero] at z
    have e := a.place_ok z.1 z.2
    have u := ih (d+1) (p+rs.length) (finalSize rs p t) (by
      intro j hj
      rw [show d+1+j=d+(j+1) by omega]
      have r := input (j+1) (by omega)
      exact ⟨Nat.le_trans r.1 (Nat.le_add_right ..),(earlier _ _ _ r.1).trans r.2⟩)
    rw [placeAll]
    refine ⟨append_good e.1 u.1,?_⟩
    intro j hj
    simp only [append_size,List.length_append,← Nat.add_assoc,run_append]
    cases j with
    | zero =>
      have bound := a.dest_le z.1
      rw [resultAt,earlier _ _ _ bound,e.2]
      exact ⟨Nat.le_trans bound (Nat.le_add_right ..),rfl,fun x b l i hi =>
        by rw [old _ _ _ _ _ bound];exact a.place_eval s.c z.1 x b l i hi⟩
    | succ j =>
      have eq : d+(j+1)=d+1+j := by omega
      rw [resultAt,eq]
      have w := u.2 j (by omega)
      refine ⟨w.1,w.2.1,?_⟩
      intro x b l i hi
      have oldIn := (input (j+1) hj).1
      rw [eq] at oldIn
      rw [w.2.2 _ b l i hi,old _ _ _ _ _ oldIn]
#print axioms staged
#print axioms same_bill
end Graph.Signed.Stationary.Grid.Wire.Deck

namespace EntryClock
open PhaseClock Lean.Grind Graph.Signed
variable {K : Type} [CommRing K] {m b : Nat}
def Packet.Climbs (y : Packet K b) (s : Fin (2^b) → Nat) :=
  ∀ i, y.weight i ≠ 0 → s (Packet.low b (i.val ^^^ y.mask)) ≤ s i

theorem constantClimbs (c : K) (s : Fin (2^b) → Nat) :
    (constantPacket b c).Climbs s := by
  intro i _
  simp [constantPacket,Packet.low_val]

namespace Wiring
variable (r : Forest K (2^m) (8*m+8) 8) (u g : Nat)
    (idx : Nat → Nat → Nat)
local notation "P" => physical r u g idx

theorem climbs (y : (P).Ids) :
    (packet r u g idx y).Climbs (value r u g) := by
  intro i nz
  have s := physicalScore r u g idx
  cases y with
  | inl a =>
    have h : (P).hit a i = true := by
      apply Classical.byContradiction;intro e;apply nz;simp [packet,e]
    have ha : a<u := by simp [physical,many] at h;exact h.1
    rw [packet]
    dsimp only
    rw [upMove r u g idx ⟨a,ha⟩ i h,Packet.low_val]
    exact Nat.le_trans (Nat.le_add_right _ _) (s.up _ _ h)
  | inr t =>
    obtain ⟨⟨a,j⟩,e⟩ := t
    let q := (P).slot a j
    have v : (q.hit i && decide (r.pack.put (q.dst i) = e.val.1)) = true := by
      apply Classical.byContradiction;intro bad;apply nz;unfold q at bad;simp only [packet,ite_eq_right bad]
    have v' := (Bool.and_eq_true _ _).mp v
    have good : a<u ∧ j<g := by
      have w := v'.1
      simp [q,physical,many] at w;exact w.1
    have em := guardMove r u g idx ⟨a,good.1⟩ ⟨j,good.2⟩ i (r.pack.get e.val.2) v'.1
    change i.val ^^^ (((2^r.pack.bits+r.pack.put (q.dst i)) ^^^ _)*_) = _ at em
    have e1 := _root_.of_decide_eq_true v'.2
    rw [e1] at em
    rw [packet]
    dsimp only
    rw [em,Packet.low_val]
    have hb := (_root_.of_decide_eq_true e.property).1
    have t' := s.guard a j i v'.1 (r.pack.get e.val.2)
    change 2^m ≤ r.w (r.pack.get e.val.1) - r.w (r.pack.get e.val.2) at hb
    rw [← e1,r.pack.left] at hb
    have pos : 0<2^m := Nat.pow_pos (by decide)
    change value r u g (q.src i (r.pack.get e.val.2)) + r.w (q.dst i) =
      value r u g i + _ at t'
    change value r u g (q.src i (r.pack.get e.val.2)) ≤ _
    omega
#print axioms climbs
end Wiring
end EntryClock

namespace EntryClock.Instance
open PhaseClock Lean.Grind Graph.Signed
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat) (st : EntryClock.Stage)
attribute [local instance] dec

theorem safePacket (y : Raw K v.bits (v.markers q a)) (hy : y ∈ v.labels q a st) :
    y.packet.Climbs (Wiring.value v.forest v.U v.G) := by
  cases st with
  | entry mode =>
    obtain rfl := List.mem_singleton.mp hy
    exact constantClimbs _ _
  | exit mode =>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact constantClimbs _ _
  | link t =>
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hy
    change (e.weight.inside v.half v.fetch).Climbs _
    cases e.weight with
    | first i => exact Wiring.climbs _ _ _ _ i
    | _ => exact constantClimbs _ _
#print axioms safePacket
end EntryClock.Instance

namespace Graph.Signed.Stationary.Grid.Wire
open Lean.Grind
variable {K : Type} [CommRing K] {m : Nat} (a : Wire m)

theorem forward_page (x : Control) (nz : (a.head : Line K).c x ≠ 0)
    (h : x.2.1 a.atHome.1 = false) : a.page x.2.1 a.atHome.1 = false := by
  simp only [page,ite_true,localPage,h]
  cases e : a.side with
  | start s => rfl
  | step j => rfl
  | finish s =>
    cases s with
    | decoder => rfl
    | forward =>
      exact False.elim (nz (by simp [head,e,after,B,h,Semiring.zero_mul]))
end Graph.Signed.Stationary.Grid.Wire
namespace EntryClock.Raw
open Lean.Grind Graph.Signed Graph.Signed.Stationary.Grid PaperCompact.Cross
variable {K : Type} [CommRing K] {m b : Nat}
  (h k : Nat) (hm : 2≤m) (ys : List (Raw K b m))

theorem up (p : Path) (hp : p.length=h) (e : Raw K b m) (x : Control)
    (s : Fin (2^b) → Nat) (rise : e.packet.Climbs s) :
    let f := (shape h k hm ys).deck.entry p e
    f.c x ≠ 0 →
      (x.2.1 (number p) = false → (f.src x).2.1 (number p) = false) ∧
      s (Packet.low b ((f.src x).2.2 (number p))) ≤ s (Packet.low b (x.2.2 (number p))) := by
  intro f nz
  let r := shape h k hm ys
  let w := r.wire p e
  let a := r.atom p e
  have eq : f = w.line a := rfl
  rw [eq,(w.line_src a x).2.1] at nz
  rw [eq,(w.line_src a x).1]
  have hc : a.c x.2.2 ≠ 0 := fun bad => nz (by rw [bad,Semiring.mul_zero])
  have hw : (w.head : Line K).c x ≠ 0 := fun bad => nz (by rw [bad,Semiring.zero_mul])
  refine ⟨w.forward_page x hw,?_⟩
  have ho : owner h (number p) = p := hp ▸ (named p).1
  have hx : number p < 2^h := hp ▸ (named p).2
  simp only [a,r,Wire.Pattern.atom,Wire.shift,Wire.Pattern.wire,Wire.Pattern.projection,
    shape,ho,dite_eq_left hx,ite_true,low_shift] at hc ⊢
  exact rise _ hc
#print axioms up
end EntryClock.Raw

namespace EntryClock.Instance
open PhaseClock Lean.Grind Graph.Signed Graph.Signed.Stationary.Grid.Wire
open PaperCompact.Cross
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan)
  (low : Nat → Bool) (h k : Nat) (st : EntryClock.Stage) (j : Nat)
local notation "a" => v.barrier low j

theorem climbs (p : Path) (hp : p.length=h) (r y : Control)
    (page : y.2.1 (Raw.number p) = false → r.2.1 (Raw.number p) = false)
    (weight : v.massAt (r.2.2 (Raw.number p)) ≤ v.massAt (y.2.2 (Raw.number p))) :
    v.points q low h k st j p r ≤ v.points q low h k st j p y := by
  cases j with
  | zero =>
    have val (x : Control) : v.points q low h k st 0 p x =
        if x.2.1 (Raw.number p) then 1 else -1 := by
      unfold points
      rw [Deck.score,ite_eq_left (show p.length = (v.schedule q low h k st 1 0 0).v.height from hp)]
      rfl
    rw [val,val]
    split <;> split <;> grind
  | succ i =>
    change (v.clipped q low h k st i).score p r ≤ (v.clipped q low h k st i).score p y
    rw [v.clipped_eq q low h k st i p hp,v.clipped_eq q low h k st i p hp]
    unfold Home.grade
    cases e : y.2.1 (Raw.number p) with
    | false => rw [page e];simp only [Bool.false_eq_true,ite_false];split <;> split <;> omega
    | true => cases r.2.1 (Raw.number p) <;>
        simp only [Bool.false_eq_true,ite_false,ite_true] <;> split <;> split <;> omega

theorem own_rise (p : Path) (hp : p.length=h)
    (e : Raw K v.bits (v.markers q (a))) (he : e ∈ v.labels q (a) st) (x : Control) :
    let f := (v.deck q (a) h k st).entry p e
    f.c x ≠ 0 → v.points q low h k st j p (f.src x) ≤ v.points q low h k st j p x := by
  intro f nz
  have u := Raw.up h k (show 2≤v.markers q (a) from Nat.le_add_left _ _)
    (v.labels q (a) st) p hp e x _ (v.safePacket q (a) st e he) nz
  exact v.climbs q low h k st j p hp _ _ u.1 u.2
#print axioms own_rise
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Graph.Signed Graph.Signed.Stationary.Grid.Wire
open PaperCompact.Cross
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan)
  (low : Nat → Bool) (h k : Nat) (st : EntryClock.Stage) (j : Nat)
local notation "a" => v.barrier low j

theorem outside (p t : Path) (hp : p.length=h) (ne : p≠t)
    (e : Raw K v.bits (v.markers q (a))) (he : e ∈ v.labels q (a) st) (x : Control) :
    let f := (v.deck q (a) h k st).entry p e
    f.c x ≠ 0 → v.points q low h k st j t (f.src x) = v.points q low h k st j t x := by
  intro f nz
  let d := (v.schedule q low h k st 1 0 j).v
  have mem : f ∈ d.homes.edits p := by
    rw [Deck.homes]
    dsimp only
    rw [ite_eq_left (show p.length=d.height by unfold d;cases j <;> exact hp)]
    unfold d f
    cases j <;> exact List.mem_map.mpr ⟨e,he,rfl⟩
  exact d.homes.other p t ne f mem x nz

theorem graph_up (f : Line K) (hf : f ∈ (v.deck q (a) h k st).graph)
    (x : Control) (nz : f.c x ≠ 0) :
    v.gauge q low h k st j (f.src x) ≤ v.gauge q low h k st j x := by
  obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp hf
  obtain ⟨e,hl,hf⟩ := List.mem_flatMap.mp he
  rw [singleton,List.mem_singleton] at hf
  have l : p.length=h := by exact (leaf_len hp).trans (Nat.zero_add h)
  subst f
  have u := v.own_rise q low h k st j p l e hl x nz
  unfold gauge
  generalize Stationary.leaves [] h = xs
  induction xs with
  | nil => exact Int.le_refl _
  | cons r xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    apply Int.add_le_add _ ih
    by_cases ne : p=r
    · subst r; exact u
    · exact Int.le_of_eq (v.outside q low h k st j p r l ne e hl x nz)

def rankGrade (x : Control) := (v.gauge q low h k st j x + (2:Int)^h).toNat

theorem supports :
    PaperSupport.Gap (fun i : Index Graph.Signed.Data => v.rankGrade q low h k st j (index i))
      Graph.Op.app 0 (run (v.deck q (a) h k st).graph) := by
  have u := v.graph_up q low h k st j
  generalize (v.deck q (a) h k st).graph = fs at *
  intro d x hx i hi
  induction fs with
  | nil => exact Graph.Op.zero_apply x i
  | cons f fs ih =>
    rw [Graph.Signed.cons,Graph.Op.add_apply,ih (fun t ht => u t (List.mem_cons_of_mem _ ht))]
    rw [AddCommMonoid.add_zero]
    change f.c (index i) * x (bundle _ _) = _
    by_cases nz : f.c (index i) = 0
    · rw [nz,Semiring.zero_mul]
    have e := u f (List.mem_cons_self ..) (index i) nz
    rw [hx,Semiring.mul_zero]
    unfold rankGrade at hi ⊢
    change (v.gauge q low h k st j (f.src (index i)) + (2:Int)^h).toNat < d
    change (v.gauge q low h k st j (index i) + (2:Int)^h).toNat < d+0 at hi
    omega
#print axioms supports
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Graph.Signed Graph.Signed.Stationary.Grid.Wire
open PaperCompact.Cross
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan)
  (low : Nat → Bool) (h k : Nat) (st : EntryClock.Stage) (j : Nat)

def scale (p : Path) (x : Control) :=
  let i := Raw.number p
  match j with
  | 0 => if x.2.1 i then (1:Int) else -1
  | n+1 => Home.grade v.massAt v.ceilingAt (v.lower low n) (x.2.1 i) (x.2.2 i)

def measure (x : Control) :=
  ((Stationary.leaves [] h).map (fun p => v.scale low j p x)).sum

def offset (x : Control) := (v.measure low h j x + ↑(2^h : Nat)).toNat

theorem unified : v.gauge q low h k st j = v.measure low h j := by
  funext x
  unfold gauge measure
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have len : p.length=h := (leaf_len hp).trans (Nat.zero_add h)
  cases j with
  | zero =>
    unfold points
    rw [Deck.score,ite_eq_left (show p.length = (v.schedule q low h k st 1 0 0).v.height from len)]
    rfl
  | succ n => exact v.clipped_eq q low h k st n p len x

theorem common : v.rankGrade q low h k st j = v.offset low h j := by
  funext x
  rw [rankGrade,offset,v.unified,Int.natCast_pow];rfl

theorem limit (x : Control) :
    (v.measure low h j x).natAbs ≤ 2^h := by
  let p : Plan := ⟨v.b+1,4096*(v.b+1),Nat.succ_pos _,Nat.le_refl _⟩
  rw [← v.unified p low h 0 (.entry .forward)]
  exact (v.schedule p low h 0 (.entry .forward) 1 0 j).v.homes.total [] h x

theorem absolute (x : Control) :
    v.offset low h j x - 2^h + (2^h - v.offset low h j x) = (v.measure low h j x).natAbs := by
  have a := v.limit low h j x
  unfold offset;omega

theorem constant_grade : PaperSupport.Gap
    (fun i : Index Graph.Signed.Data => v.offset low h j (index i)) Graph.Op.app 0
    (run (v.deck q (v.barrier low j) h k st).graph) := by
  rw [← v.common q low h k st j]
  exact v.supports q low h k st j
#print axioms constant_grade
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Graph.Signed Graph.Signed.Stationary.Grid.Wire
open Graph.Signed.Stationary Graph.Signed.Stationary.Route
open PaperCompact PaperCompact.Cross OccupiedCube.Substitute
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan)
  (low : Nat → Bool) (h k : Nat) (st : EntryClock.Stage) (A n j : Nat)

def retained (d : Nat) (x : Control) := decide (d ≤ (v.measure low h j x).natAbs)

theorem same_load (x : Control) :
    (v.schedule q low h k st A n j).v.homes.gradeAt [] x = (v.measure low h j x).natAbs := by
  rw [← v.unified q low h k st j]
  cases j <;> rfl

theorem same_tail (d : Nat) :
    (v.schedule q low h k st A n j).v.homes.moving.tail [] d = v.retained low h j d := by
  funext x
  change decide (d ≤ (v.schedule q low h k st A n j).v.homes.gradeAt [] x) = _
  rw [v.same_load];rfl

theorem same_zone (d : Nat) :
    (v.schedule q low h k st A n j).v.homes.zone [] d = v.retained low h j d :=
  v.same_tail q low h k st A n j d

theorem step (s : Scalars K) (d : Nat) (hd : 2≤d)
    (x : Port.Bank K) (f : Vec K) :
    let t := v.schedule q low h k st A n j
    let a := Codec.all t.H t.m t.R t.w
    Route.Holds a t.k (v.retained low h j d) x f →
    Route.Holds a t.k (v.retained low h j d) (t.v.read s d x)
      (fun lane => (run (v.deck q (v.barrier low j) h k st).graph).app
        ((Native.filter K (fun z : Index Graph.Signed.Data => v.retained low h j d (index z))).app (f lane))) := by
  intro t a r
  rw [← v.same_zone q low h k st A n j] at r
  have e := t.v.result s d hd r
  unfold t at e
  rw [v.same_graph,v.same_tail,v.same_zone] at e
  exact e
#print axioms step
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary.Grid.Wire
open PaperCompact PaperCompact.Cross OccupiedCube.Substitute Graph.Signed.Stationary
set_option synthInstance.maxSize 512
local notation "I" => Index Graph.Signed.Data
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan)
  (low : Nat → Bool) (h k : Nat) (st : EntryClock.Stage) (A n j : Nat)

def clippedOp (d : Nat) : Op K I :=
  let mask := Native.filter K (fun z : I => v.retained low h j d (index z))
  mask * run (v.deck q (v.barrier low j) h k st).graph * mask

theorem bank (s : Scalars K) (d : Nat) (hd : 2≤d)
    (x : Port.Bank K) (f : Route.Vec K) :
    let t := v.schedule q low h k st A n j
    let a := Codec.all t.H t.m t.R t.w
    Route.Holds a t.k (v.retained low h j d) x f →
    Route.Holds a t.k (v.retained low h j d) (t.v.read s d x)
      (fun lane => (v.clippedOp q low h k st j d).app (f lane)) := by
  intro t a r y hy live lane i hi
  rw [v.step q low h k st A n j s d hd x f r y hy live lane i hi]
  simp only [clippedOp,Op.mul_apply,Native.read,show index (bundle y i) = y from rfl,live,ite_true]

variable {us : List (Op K I)} {H : Op K I} {ell : Nat}
  {sup : Supplier (Native.action K I) us H ell} (w : PaperCompact.Window sup) (B t : Nat)

theorem bridges (same : w.grade = fun i => v.offset low h j (index i))
    (lo : w.low+B=2^h) (hi : w.high=2^h+B) (late : 2*B+(ell-1)≤t) :
    OneTail.Rel (w.L t) (w.A t) (run (v.deck q (v.barrier low j) h k st).graph)
      (v.clippedOp q low h k st j (t-B-(ell-1))) := by
  have e : OneTail.tailBank w B t =
      Native.filter K (fun z : I => v.retained low h j (t-B-(ell-1)) (index z)) := by
    apply congrArg (Native.filter K)
    funext i
    rw [OneTail.absolute w B lo hi late i,same]
    exact congrArg (fun r => decide (t-B-(ell-1)≤r)) (v.absolute low h j (index i))
  unfold clippedOp
  dsimp only
  rw [← e]
  exact OneTail.completed w B t _ (by rw [same];exact v.constant_grade q low h k st j)
#print axioms bank
#print axioms bridges
end EntryClock.Instance

namespace EntryClock.Wiring
open PhaseClock Lean.Grind Lean.Grind.Semiring Merge
variable {K : Type} [CommRing K] {m : Nat} (r : Forest K (2^m) (8*m+8) 8) (u g : Nat)
    (idx : Nat → Nat → Nat)
local notation "B" => Pack.bits (codec r u g)
local notation "P" => physical r u g idx

open Program
variable {S : Type} (p : Phases K) (h : p.Stable) (R : Defect (Addr r u g × S) K)
    (l : 10 ≤ m) (b : Nat) (small : b < 2^(8*m+8))
    (q : Plan) (cut : Nat → Bool)
local notation "Q" => withBank (P) S

def bankTags : Tickets (((Q).home p h R l b small).program q.D cut) where
  request := p.request h R
  trace := rawTrace r u g idx b
  exact i := by
    rcases i with a|⟨⟨a,j⟩,e⟩
    · simp only [rawTrace,Home.program,Program.budget,home,Action.upper,List.append_nil,
        emit,List.map_replicate]
    · simp only [rawTrace,Home.program,Program.budget,home,Slot.build,emit,
        List.map_append,List.map_replicate]
      rfl

variable (D : Defect (Addr r u g) K)
include D in
theorem auxRead (y : (P).Ids) (x : Data (Addr r u g × S) K) (s : S) :
    (packet r u g idx y).action (sectionAt s x) =
      sectionAt s ((((Q).home p h R l b small).entry y).first x) := by
  rw [action r u g idx p h D l b small]
  rcases y with a|⟨⟨a,j⟩,e⟩
  · funext i d
    simp only [home,Action.upper,opening,withBank,sectionAt]
  · funext i d
    simp only [home,Slot.build,Slot.payload,withBank,sectionAt]
#print axioms bankTags
#print axioms auxRead
end EntryClock.Wiring

namespace EntryClock.Program
open PhaseClock PhaseClock.Plan Lean.Grind Graph.Paths
variable {V I W A : Type} [Add W] [Zero W] [Neg W] [Ring A]
    {P : Program V I W} (s : Tickets P)
    (q : Plan) (L : Halving W) (ρ : Rep A (q.Count → W))

namespace Tickets
variable {W' A' : Type} [Add W'] [Zero W'] [Neg W'] [Ring A']
    [DecidableEq V] [DecidableEq I] {P' : Program V I W'} {s : Tickets P}
    {s' : Tickets P'} (L' : Halving W') (ρ' : Rep A' (q.Count → W')) (z : At V I)
    (e : s.dispatch = s'.dispatch)
include e
theorem compare (t : Nat) (ht : t≤256*q.D) :
    layer [(z,1)] ((clock q L ρ P).edges z) t =
      layer [(z,1)] ((clock q L' ρ' P').edges z) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [layer,layer,← s.literal q L ρ z t ht,← s'.literal q L' ρ' z t ht,
      List.map_map,List.map_map,labels,labels,e,ih (by omega)]
    rfl

theorem compareNames : (clock q L ρ P).names z = (clock q L' ρ' P').names z := by
  unfold Machine.names markers
  simp only [List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left (fun t ht =>
    congrArg (List.map (fun v => (t,v))) (compare q L ρ L' ρ' z e t
      (Nat.le_of_lt_succ (List.mem_range.mp ht)))))

theorem mapEdges (t : Nat) (ht : t<256*q.D) :
    (s.labels q L ρ z t).map (s'.translate q L' ρ' t ht) = (clock q L' ρ' P').edges z t := by
  rw [← s'.literal q L' ρ' z t ht,labels,labels,e,compare q L ρ L' ρ' z e t (by omega)]
#print axioms mapEdges
end Tickets
end EntryClock.Program

namespace EntryClock.Instance
open PhaseClock Lean.Grind Program
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat)
    {S : Type} (R : Defect (Fin (2^v.bits) × S) K)
attribute [local instance] dec

def enriched := (v.cells.withBank S).home v.ops v.valid R v.large v.b v.small
def extra := (v.enriched R).program q.D (fun d => decide (a≤d))
def full : Tickets (v.extra q a R) :=
  Wiring.bankTags v.forest v.U v.G (Wiring.ordinal v.m) v.ops v.valid R v.large v.b v.small
    q (fun d => decide (a≤d))

def auxHalf (S : Type) : Halving (Data (Fin (2^v.bits) × S) K) := EntryClock.bank (EntryClock.bank (halves v.half v.hh))
def auxOp (S : Type) := tapeRep (K:=K) (J:=q.Count) (I:=Fin (2^v.bits) × S)
def bankClock := Tickets.clock q (v.auxHalf S) (v.auxOp q S) (v.extra q a R)

theorem sameSteps : (v.tags q a).dispatch = (v.full q a R).dispatch := by
  have usd (i : v.cells.Ids) :
      (v.home.entry i).word.degree = ((v.enriched R).entry i).word.degree := by
    rcases i with i | ⟨⟨i,j⟩,z⟩ <;> rfl
  have line (u g k j : Nat) : (v.cells.slot u g).line k j = ((v.cells.withBank S).slot u g).line k j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Slot.line,Slot.line,ih];rfl
  have ed (u g : Nat) : v.home.endpoints u g = (v.enriched R).endpoints u g := by
    simp only [home,enriched,Wiring.home,Slot.edges,line];rfl
  have opts : (v.program q a).opts = (v.extra q a R).opts := by
    funext x
    have ch : v.home.choices x.1 = (v.enriched R).choices x.1 := by
      unfold Home.choices
      simp only [ed];rfl
    simp only [program,extra,Home.program,Program.budget,ch,usd];rfl
  have eq : (v.tags q a).trace = (v.full q a R).trace := rfl
  have done : (v.program q a).done = (v.extra q a R).done := rfl
  funext x
  obtain ⟨_|⟨u,_|⟨i,k⟩⟩,b,l⟩ := x
  · rfl
  · simp only [Tickets.dispatch,Tickets.decideAt,done,opts]; rfl
  · simp only [Tickets.dispatch,Tickets.decideAt,done,opts,eq]; rfl

local instance decB : DecidableEq (v.cells.withBank S).Ids := inferInstance
theorem numbering : (v.clock q a).names (v.z q) = (v.bankClock q a R).names (v.z q) :=
  Tickets.compareNames q v.L (v.ρ q) (v.auxHalf S) (v.auxOp q S) (v.z q) (v.sameSteps q a R)

theorem coverage (t : Nat) (ht : t<256*q.D) :
    ((v.tags q a).labels q v.L (v.ρ q) (v.z q) t).map
      ((v.full q a R).translate q (v.auxHalf S) (v.auxOp q S) t ht) =
      (v.bankClock q a R).edges (v.z q) t :=
  Tickets.mapEdges q v.L (v.ρ q) (v.auxHalf S) (v.auxOp q S) (v.z q) (v.sameSteps q a R) t ht
#print axioms coverage
end EntryClock.Instance
end
