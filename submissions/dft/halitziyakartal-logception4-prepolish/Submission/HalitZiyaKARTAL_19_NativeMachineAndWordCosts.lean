prelude
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.Nat.Sqrt.Lemmas
import Init.Grind.Ring.Field




section
namespace Native2Sqrt

theorem sqrt_le (n:Nat):n.sqrt*n.sqrt≤n := Nat.sqrt_le n
theorem lt_succ_sqrt (n:Nat):n<Nat.succ n.sqrt*Nat.succ n.sqrt := Nat.lt_succ_sqrt n
end Native2Sqrt

open Nat (add_le_add div_eq_of_lt le_add_left le_add_right le_max_left le_of_eq le_of_lt le_refl
  le_trans lt_of_le_of_lt lt_of_lt_of_le lt_succ_of_lt lt_succ_self max_le_of_le_of_le
  mod_add_div mod_eq_of_lt mul_le_mul mul_le_mul_left mul_le_mul_right pow_le_pow_right succ_mul
  succ_pos two_pow_pos xor_assoc xor_div_two_pow xor_mod_two_pow xor_zero zero_le)

namespace OAI


namespace PowerSaving

universe u v

variable {α : Type u} {β : Type v}

structure Tape (α : Type u) where
  len : Nat
  pos : Fin len → α

namespace Tape

def empty (α : Type u) : Tape α := ⟨0, Fin.elim0⟩

def tab (n : Nat) (f : Nat → α) : Tape α := ⟨n, fun i => f i.val⟩

def look (v : Tape α) (i : Nat) (z : α) : α :=
  if h : i < v.len then v.pos ⟨i,h⟩ else z

def set (v : Tape α) (i : Nat) (x : α) : Tape α :=
  ⟨v.len, fun j => if j.val = i then x else v.pos j⟩

def sow (len count : Nat) (z : α) (f : Nat → Nat × α) : Tape α :=
  iter count
where
  iter : Nat → Tape α
  | 0 => tab len (fun _ => z)
  | i+1 => (iter i).set (f i).1 (f i).2

end Tape

namespace RAM

inductive Paint
  | scalar
  | left
  | right
  | both

inductive Ty
  | w
  | c : Paint → Ty
  | p : Ty → Ty → Ty
  | a : Ty → Ty

open Ty

abbrev sc := c .scalar

structure Bill (α : Type u) where
  val : α
  work : Nat
  peak : Nat
  valid : Prop

namespace Bill

def pay (b : Bill α) (n : Nat) (m : Nat) : Bill α :=
  ⟨b.val, b.work+n, max b.peak m, b.valid⟩

def pass (b : Bill α) (f : α → Bill β) : Bill β :=
  let d := f b.val
  ⟨d.val, b.work+d.work, max b.peak d.peak, b.valid ∧ d.valid⟩

def one (x : α) : Bill α := ⟨x,1,0,True⟩
def word (x : Nat) : Bill Nat := ⟨x,1,x,True⟩

def steps (init : α) (f : Nat → α → Bill α) : Nat → Bill α
  | 0 => Bill.one init
  | i+1 => ((steps init f i).pass (f i)).pay 1 (i+1)

def sow (len count : Nat) (z : α) (f : Nat → Bill (Nat × α)) : Bill (Tape α) :=
  (steps (Tape.tab len (fun _ => z))
    (fun i v => (f i).pass (fun s => one (v.set s.1 s.2))) count).pay (1+len) len

def tab (len : Nat) (z : α) (f : Nat → Bill α) : Bill (Tape α) :=
  sow len len z (fun i => (f i).pass (fun y => one (i,y)))

end Bill

inductive NOp
  | add | sub | mul | div | mod | lt

inductive Atom (allow : Bool) : Ty → Ty → Type
  | lit {a} (n : Nat) : Atom allow a w
  | int (f : NOp) : Atom allow (p w w) w
  | cz (t) {a} : Atom allow a (c t)
  | cone {a} : Atom allow a sc
  | add (t) : Atom allow (p (c t) (c t)) (c t)
  | sub (t) : Atom allow (p (c t) (c t)) (c t)
  | scale (t) : Atom allow (p sc (c t)) (c t)
  | inv : Atom allow sc sc
  | cross (h : allow = true) :
      Atom allow (p (c .left) (c .right)) (c .both)
  | id {a} : Atom allow a a
  | fst {a b} : Atom allow (p a b) a
  | snd {a b} : Atom allow (p a b) b
  | len {s} : Atom allow (a s) w
  | look {s} : Atom allow (p (a s) w) s

noncomputable def NOp.run : NOp → (Nat × Nat) → Bill Nat
  | .add, (i,j) => Bill.word (i+j)
  | .sub, (i,j) => Bill.word (i-j)
  | .mul, (i,j) => Bill.word (i*j)
  | .div, (i,j) => Bill.word (i/j)
  | .mod, (i,j) => Bill.word (i%j)
  | .lt, (i,j) => Bill.word (if i<j then 1 else 0)

abbrev Port := Option (Ty × Ty)

inductive Code (allow : Bool) : Port → Ty → Ty → Type
  | atom {r s t} (op : Atom allow s t) : Code allow r s t
  | comp {r s t u} (f : Code allow r s t) (g : Code allow r t u) : Code allow r s u
  | fork {r s t u} (f : Code allow r s t) (g : Code allow r s u) : Code allow r s (p t u)
  | ifz {r s t} (q : Code allow r s w) (f g : Code allow r s t) : Code allow r s t
  | loop {r s t} (n : Code allow r s w) (init : Code allow r s t)
      (body : Code allow r (p s (p w t)) t) : Code allow r s t
  | tab {r s t} (n : Code allow r s w)
      (body : Code allow r (p s w) t) : Code allow r s (a t)
  | sow {r s t} (n count : Code allow r s w)
      (body : Code allow r (p s w) (p w t)) : Code allow r s (a t)
  | importClosed {r s t} (f : Code allow none s t) : Code allow r s t
  | call {s t} : Code allow (some (s,t)) s t
  | descend {r s t} (base : Code allow none s t)
      (body : Code allow (some (s,t)) s t) : Code allow r (p w s) t

def depthRun (base : α → Bill β)
    (step : (α → Bill β) → (α → Bill β)) : Nat → α → Bill β
  | 0, x => (base x).pay 1 0
  | n+1, x => (step (depthRun base step n) x).pay 1 (n+1)

abbrev Prog (allow : Bool) (s t : Ty) := Code allow none s t

end RAM
end PowerSaving

end OAI

namespace Pro8.WeightedAdjacency
def flip (x j : Nat) := x ^^^ (2^j)
theorem valid_flip {n x j : Nat} (hx : x < 2^n) (hj : j<n) : flip x j < 2^n :=
  Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hj)
end Pro8.WeightedAdjacency

namespace Pro8.CliffordCNOT
theorem flip_comm (x j k : Nat) : WeightedAdjacency.flip (WeightedAdjacency.flip x j) k = WeightedAdjacency.flip (WeightedAdjacency.flip x k) j := by
  rw [WeightedAdjacency.flip,WeightedAdjacency.flip,WeightedAdjacency.flip,WeightedAdjacency.flip,xor_assoc,xor_assoc,Nat.xor_comm (2^j)]
end Pro8.CliffordCNOT

namespace OAI.PowerSaving.DigitArith

theorem div_join {a b n : Nat} (hb : b < n) : (a * n + b) / n = a := by
  have hn : 0 < n := lt_of_le_of_lt (zero_le _) hb
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, div_eq_of_lt hb, Nat.zero_add]

theorem mod_join {a b n : Nat} (hb : b < n) : (a * n + b) % n = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, mod_eq_of_lt hb]

theorem lt_join {a b m n : Nat} (h : a < m) (g : b < n) : a * n + b < m * n :=
  lt_of_lt_of_le (Nat.add_lt_add_left g _) (by rw [← succ_mul]; exact mul_le_mul_right _ h)

end OAI.PowerSaving.DigitArith

namespace OAI.PowerSaving
variable {α : Type _} {β : Type _}
namespace Tape
theorem ext_look {a b : Tape α} (hlen : a.len = b.len) (z : α)
    (h : ∀ i, i < a.len → a.look i z = b.look i z) : a = b := by
  rcases a with ⟨n, p⟩
  rcases b with ⟨m, q⟩
  cases (show n = m from hlen)
  congr 1
  funext i
  simpa [look, i.isLt] using h i.val i.isLt

theorem look_tab (n : Nat) (f : Nat → α) (i z) :
    (tab n f).look i z = if i < n then f i else z := by
  by_cases hi : i < n <;> simp [look, tab, hi]

@[simp] theorem len_sow (n c : Nat) (z : α) (f : Nat → Nat × α) :
    (sow n c z f).len = n := by
  induction c <;> first | rfl | assumption

variable {n k i j : Nat} {z out : α} {f : Nat → Nat × α}

theorem sow_stable {r t : Nat}
    (hrt : r ≤ t) (skip : ∀ u, r ≤ u → u < t → (f u).1 ≠ i) :
    (sow n t z f).look i out = (sow n r z f).look i out := by
  induction hrt with
  | refl => rfl
  | @step t h ih =>
    rw [← ih (fun u hu hut => skip u hu (Nat.lt_succ_of_lt hut))]
    have away := skip t h (Nat.lt_succ_self _)
    simp [sow, sow.iter, set, look, Ne.symm away]
    rfl

theorem sow_look_written
    (hin : i < n) (hj : j < k) (hf : (f j).1 = i)
    (hlast : ∀ s, j < s → s < k → (f s).1 ≠ i) :
    (sow n k z f).look i out = (f j).2 := by
  rw [sow_stable hj hlast]
  change ((sow n j z f).set (f j).1 (f j).2).look i out = _
  simp [set, look, hf, hin]

theorem sow_tab (n : Nat) (z : α) (v : Nat → α) :
    sow n n z (fun i => (i, v i)) = tab n v := by
  refine ext_look ?_ z fun i hi => ?_
  · rw [len_sow]; rfl
  rw [len_sow] at hi
  rw [look_tab, ite_eq_left hi]
  exact sow_look_written hi hi rfl (fun _ h _ => Nat.ne_of_gt h)
end Tape

namespace RAM
namespace Bill
structure OK (b : Bill α) (x : α) (w p : Nat) : Prop where
  result : b.val = x
  time : b.work ≤ w
  bound : b.peak ≤ p
  valid : b.valid
variable {x : α} {y : β} {w w' p p' z t : Nat} {a b : Nat → Nat} {C P l k : Nat}
theorem OK.mono {b : Bill α} (h : b.OK (x:α) w p) (u : w ≤ w') (v : p ≤ p') : b.OK x w' p' :=
  ⟨h.1, le_trans h.2 u, le_trans h.3 v, h.4⟩
theorem OK.pay {b : Bill α} (h : b.OK (x:α) w p) (h' : z ≤ p) : (b.pay t z).OK x (w+t) p :=
  ⟨h.1, Nat.add_le_add_right h.2 t, max_le_of_le_of_le h.3 h', h.4⟩
theorem OK.pass {b : Bill α} (h : b.OK (x:α) w p) {f : α → Bill β} (g : (f x).OK y w' p) : (b.pass f).OK y (w+w') p := by
  obtain ⟨rfl, h1, h2, h3⟩ := h
  exact ⟨g.1, add_le_add h1 g.2, max_le_of_le_of_le h2 g.3, And.intro h3 g.4⟩
theorem one_ok (x : α) (p : Nat) : (one x).OK x 1 p := ⟨rfl, le_refl _, zero_le _, trivial⟩
theorem OK.tick {b : Bill α} (h : b.OK x w p) (u : w + 1 ≤ w') : (b.pay 1 0).OK x w' p := (h.pay (zero_le _)).mono u (le_refl _)
theorem steps_budget {v : Nat → α} {f : Nat → α → Bill α} {A W : Nat → Nat} {n p : Nat}
    (hn : n ≤ p) (initial : 1 ≤ W 0)
    (bill : ∀ j < n, W j + A j + 1 ≤ W (j+1))
    (h : ∀ j < n, (f j (v j)).OK (v (j+1)) (A j) p) :
    (steps (v 0) f n).OK (v n) (W n) p := by
  induction n with
  | zero => exact ⟨rfl, initial, zero_le _, trivial⟩
  | succ n ih =>
    have prior := ih (le_of_lt hn) (fun j hj => bill j (lt_succ_of_lt hj)) (fun j hj => h j (lt_succ_of_lt hj))
    exact ((prior.pass (h n (lt_succ_self n))).pay hn).mono (bill n (lt_succ_self n)) (le_refl _)

theorem sow_budget {g : Nat → Nat × α} {f : Nat → Bill (Nat × α)}
    {W A : Nat → Nat} {len k p : Nat} (z : α) (hl : len ≤ p) (hk : k ≤ p)
    (initial : 1 ≤ W 0) (bill : ∀ j < k, W j + A j + 2 ≤ W (j+1))
    (h : ∀ i < k, (f i).OK (g i) (A i) p) :
    (sow len k z f).OK (Tape.sow len k z g) (W k + (1+len)) p :=
  (steps_budget (v := fun j => Tape.sow len j z g) (f := fun i v => (f i).pass fun s => one (v.set s.1 s.2))
    (A := fun j => A j + 1) hk initial bill
    fun j hj => (h j hj).pass (one_ok _ _)).pay hl

theorem tab_budget {v : Nat → α} {f : Nat → Bill α} {W A : Nat → Nat} {len p : Nat}
    (z : α) (hl : len ≤ p) (initial : 1 ≤ W 0)
    (bill : ∀ j < len, W j + A j + 3 ≤ W (j+1))
    (h : ∀ i < len, (f i).OK (v i) (A i) p) :
    (tab len z f).OK (Tape.tab len v) (W len + (1+len)) p := by
  rw [← Tape.sow_tab len z v]
  exact sow_budget (A := fun j => A j + 1) z hl hl initial
    bill
    fun i hi => (h i hi).pass (f := fun y => one (i,y)) (one_ok _ _)
end Bill
end RAM
end OAI.PowerSaving

namespace Pro8.CliffordCNOT
open OAI.PowerSaving
def cat (n y t : Nat) := y*2^n+t

theorem cat_lt {n b y t : Nat} (hy : y<b) (ht : t<2^n) :
    cat n y t < b*2^n :=
  DigitArith.lt_join hy ht

theorem low {n t j : Nat} (ht : t<2^n) (hj : j<n) (y : Nat) :
    WeightedAdjacency.flip (cat n y t) j = cat n y (WeightedAdjacency.flip t j) := by
  have h := mod_add_div (cat n y t ^^^ 2^j) (2^n)
  have lt : 2^j<2^n := Nat.pow_lt_pow_right (by decide) hj
  rw [xor_mod_two_pow,xor_div_two_pow,cat,DigitArith.mod_join ht,DigitArith.div_join ht,
    mod_eq_of_lt lt,div_eq_of_lt lt,xor_zero,Nat.add_comm,Nat.mul_comm (2^n)] at h
  exact h.symm

theorem high {n t : Nat} (ht : t<2^n) (j y : Nat) :
    WeightedAdjacency.flip (cat n y t) (n+j) = cat n (WeightedAdjacency.flip y j) t := by
  have h := mod_add_div (cat n y t ^^^ 2^(n+j)) (2^n)
  rw [xor_mod_two_pow,xor_div_two_pow,cat,DigitArith.mod_join ht,DigitArith.div_join ht,
    Nat.pow_add,Nat.mul_mod_right,Nat.mul_div_cancel_left _ (two_pow_pos _),xor_zero,
    Nat.add_comm,Nat.mul_comm (2^n)] at h
  rw [WeightedAdjacency.flip,Nat.pow_add]
  exact h.symm
end Pro8.CliffordCNOT
namespace Pro8.Slab
open OAI.PowerSaving Pro8.CliffordCNOT
def rows (k n : Nat) := 2^(k-n)
def atCell (a n r t : Nat) := cat a (cat n (r/2^a) t) (r%2^a)
def row (a n j : Nat) := cat a (j/2^a/2^n) (j%2^a)
def col (a n j : Nat) := (j/2^a)%2^n

variable {a n k r t j : Nat}

def SpanFit (a n count full:Nat) : Prop :=
  ∃ u, count=u*2^a ∧ full=u*2^n*2^a

theorem SpanFit.vol {C V} (f:SpanFit a n C V) : C*2^n=V:=by
  obtain ⟨u,rfl,rfl⟩:=f
  rw [Nat.mul_right_comm]

theorem dyadic (fit:a+n≤k):SpanFit a n (rows k n) (2^k):=by
  refine ⟨2^(k-n-a),?_,?_⟩
  · rw [rows,←Nat.pow_add,Nat.sub_add_cancel (Nat.le_sub_of_add_le fit)]
  · rw [←Nat.pow_add,←Nat.pow_add,Nat.add_right_comm,
      Nat.sub_add_cancel (Nat.le_sub_of_add_le fit),Nat.sub_add_cancel (Nat.le_of_add_left_le fit)]

theorem cell_lt {C V} (fit:SpanFit a n C V) (hr:r<C) (ht:t<2^n) : atCell a n r t < V:=by
  obtain ⟨u,rfl,rfl⟩:=fit
  exact cat_lt (cat_lt (Nat.div_lt_iff_lt_mul (two_pow_pos a) |>.mpr hr) ht)
    (Nat.mod_lt _ (two_pow_pos _))

theorem row_lt {C V} (fit:SpanFit a n C V) (hj:j<V):row a n j<C:=by
  obtain ⟨u,rfl,rfl⟩:=fit
  have h:j/2^a/2^n<u:=by
    rw [Nat.div_lt_iff_lt_mul (two_pow_pos _),Nat.div_lt_iff_lt_mul (two_pow_pos _)]
    exact hj
  exact cat_lt h (Nat.mod_lt _ (two_pow_pos _))

theorem col_lt (a n j : Nat) : col a n j < 2^n := Nat.mod_lt _ (two_pow_pos _)

theorem rebuild (a j : Nat) : cat a (j/2^a) (j%2^a) = j := by
  rw [cat,Nat.add_comm,Nat.mul_comm,mod_add_div]

theorem cat_div (ht : t<2^a) (j : Nat) : cat a j t / 2^a = j := DigitArith.div_join ht
theorem cat_mod (ht : t<2^a) (j : Nat) : cat a j t % 2^a = t := DigitArith.mod_join ht

theorem cell_eq (a n j : Nat) : atCell a n (row a n j) (col a n j) = j := by
  have h := Nat.mod_lt j (two_pow_pos a)
  rw [atCell,row,col,cat_div h,cat_mod h,rebuild,rebuild]



theorem rows_le (k n : Nat) : rows k n ≤ 2^k :=
  pow_le_pow_right (by decide) (Nat.sub_le ..)
end Pro8.Slab
namespace Pro8.Shear
def field (n a x : Nat) := x/2^a%2^n
def update (a v x : Nat) := x ^^^ (v*2^a)

variable {a b v n m H x : Nat}
theorem field_lt (n a x : Nat) : field n a x < 2^n := Nat.mod_lt _ (two_pow_pos _)
theorem change_twice (a v x : Nat) : update a v (update a v x) = x := by
  simp [update,xor_assoc]
theorem change_commute (a b v w x : Nat) :
    update a v (update b w x) = update b w (update a v x) := by
  simp only [update,xor_assoc,Nat.xor_comm (w*2^b) (v*2^a)]

theorem field_cut (m b x:Nat):field m b x=x%2^(b+m)/2^b:=by
 rw [field,Nat.pow_add,Nat.mul_comm (2^b),Nat.mod_mul_left_div_self]
theorem change_here (hv : v<2^n) (a x : Nat) :
    field n a (update a v x) = field n a x ^^^ v := by
  rw [field,update,xor_div_two_pow,Nat.mul_div_cancel _ (two_pow_pos _),
    xor_mod_two_pow,mod_eq_of_lt hv,field]

theorem mask_below (hv : v<2^n) (ha : a+n≤b) : v*2^a < 2^b :=
  lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hv (two_pow_pos a))
    (by rw [←Nat.pow_add,Nat.add_comm]; exact pow_le_pow_right (by decide) ha)
theorem change_high (hv : v<2^n) (ha : a+n≤b) (x : Nat) :
    update a v x/2^b = x/2^b := by
  rw [update,xor_div_two_pow,div_eq_of_lt (mask_below hv ha),xor_zero]
theorem change_low (ha : b≤a) (v x : Nat) :
    update a v x%2^b = x%2^b := by
  rw [update,xor_mod_two_pow,
    Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 ha) _),xor_zero]

theorem change_other (hv : v<2^n) (sep : a+n≤b ∨ b+m≤a) (x : Nat) :
    field m b (update a v x) = field m b x := by
  rcases sep with h|h
  · rw [field,change_high hv h,field]
  · rw [field_cut,change_low h,←field_cut]

theorem change_lt (hx : x<2^H) (hv : v<2^n) (fit : a+n≤H) :
    update a v x < 2^H := Nat.xor_lt_two_pow hx (mask_below hv fit)

theorem change_formula (hv : v<2^n) (a x : Nat) :
    update a v x = x%2^a + 2^a*((field n a x ^^^ v) + 2^n*(x/2^a/2^n)) := by
  have h := (mod_add_div (update a v x) (2^a)).symm
  rw [change_low (le_refl a),update,xor_div_two_pow,
    Nat.mul_div_cancel _ (two_pow_pos _)] at h
  have h' := (mod_add_div ((x/2^a) ^^^ v) (2^n)).symm
  rw [xor_mod_two_pow,xor_div_two_pow,mod_eq_of_lt hv,div_eq_of_lt hv,
    xor_zero] at h'
  rw [update,h,h']
  rfl
end Pro8.Shear
namespace Pro8.Bare
open Pro8.Shear
theorem change_join (j u v t : Nat) :
    update j u (update j v t) = update j (u ^^^ v) t := by
  simp only [update,xor_assoc,←Nat.shiftLeft_eq]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_xor,Nat.testBit_shiftLeft]
  by_cases h : k≥j <;> simp [h,Bool.xor_comm]
end Pro8.Bare
namespace OAI.PowerSaving.AxisTensor
structure PowBlock where
  start : Nat
  seat : Nat
  height : Nat
  load : Nat
  row : Nat → Nat
end OAI.PowerSaving.AxisTensor

namespace OAI.PowerSaving.RAM
section
universe u v U
section
variable {ι : Type u} {κ : Type v} {B C W F G : ι → Nat}


def Small (B F : ι → Nat) : Prop := ∃ d : Nat, ∀ i, F i ≤ (B i + 2)^d

namespace Small

theorem const (B : ι → Nat) (n : Nat) : Small B (fun _ => n) :=
  ⟨n, fun i => Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_left (Nat.le_add_left 2 (B i)) n)⟩

theorem self (B : ι → Nat) : Small B B :=
  ⟨1, fun i => by simp⟩

theorem poly (B : ι → Nat) (d : Nat) : Small B (fun i => (B i+2)^d) :=
  ⟨d, fun _ => Nat.le_refl _⟩

theorem reindex (h : Small B F) (f : κ → ι) : Small (fun j => B (f j)) (fun j => F (f j)) :=
  h.elim fun d hd => ⟨d, fun j => hd (f j)⟩

theorem mono (h : Small B F) (hh : ∀ i, G i ≤ F i) : Small B G :=
  h.elim fun d hd => ⟨d, fun i => Nat.le_trans (hh i) (hd i)⟩

theorem mul (h : Small B F) (g : Small B G) : Small B (fun i => F i * G i) :=
  h.elim fun p a => g.elim fun q b =>
    ⟨p + q, fun i => by simpa [Nat.pow_add] using Nat.mul_le_mul (a i) (b i)⟩

theorem pow_mono_degree (b : Nat) {d e : Nat} (h : d ≤ e) : (b+2)^d ≤ (b+2)^e :=
  Nat.pow_le_pow_right (Nat.succ_pos _) h

theorem max (h : Small B F) (g : Small B G) : Small B (fun i => Max.max (F i) (G i)) :=
  h.elim fun p a => g.elim fun q b =>
    ⟨Max.max p q, fun i => Nat.max_le.mpr
      ⟨Nat.le_trans (a i) (pow_mono_degree _ (Nat.le_max_left p q)),
       Nat.le_trans (b i) (pow_mono_degree _ (Nat.le_max_right p q))⟩⟩

theorem add (h : Small B F) (g : Small B G) : Small B (fun i => F i + G i) :=
  ((h.max g).mul (const B 2)).mono (fun i => by omega)

theorem pow (h : Small B F) (n : Nat) : Small B (fun i => (F i)^n) :=
  h.elim fun d a =>
    ⟨d * n, fun i => by simpa [Nat.pow_mul] using Nat.pow_le_pow_left (a i) n⟩

theorem trans (h : Small B F) (g : Small C B) : Small C F :=
  h.elim fun d a => ((g.add (const C 2)).pow d).mono a

end Small


def Dom (W F : ι → Nat) : Prop := ∃ c : Nat, ∀ i, F i + 1 ≤ c * (W i + 1)

namespace Dom

theorem of_le (h : ∀ i, F i ≤ W i) : Dom W F :=
  ⟨1, fun i => by simpa using h i⟩

theorem self (W : ι → Nat) : Dom W W := of_le (fun _ => Nat.le_refl _)

theorem const (W : ι → Nat) (n : Nat) : Dom W (fun _ => n) :=
  ⟨n + 1, fun _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)⟩

theorem add (a : Dom W F) (b : Dom W G) : Dom W (fun i => F i + G i) :=
  a.elim fun p h => b.elim fun q g =>
    ⟨p + q, fun i => by
      simp only [Nat.add_mul]
      have := h i
      have := g i
      omega⟩

theorem trans (a : Dom W F) (b : Dom F G) : Dom W G :=
  a.elim fun p h => b.elim fun q g =>
    ⟨q * p, fun i => by
      rw [Nat.mul_assoc]
      exact Nat.le_trans (g i) (Nat.mul_le_mul_left q (h i))⟩

theorem two (W : ι → Nat) : Dom W (fun i => W i + W i) := (self W).add (self W)
end Dom
end
structure During {ι : Type U} (n : ι → Nat) where
  i : ι
  j : Nat
  hj : j < n i
end

open Ty
section
class Scalar where
  A : Type
  zero : A
  one : A
  add : A → A → A
  sub : A → A → A
  mul : A → A → A
  inv : A → A
attribute [reducible] Scalar.A Scalar.zero Scalar.one Scalar.add Scalar.sub Scalar.mul Scalar.inv
variable [d : Scalar]
@[reducible] def Ty.Cell : Ty → Type
  | w => Nat
  | c _ => d.A
  | p s b => s.Cell × b.Cell
  | a b => Tape b.Cell

noncomputable def Ty.pad : (t : Ty) → t.Cell
  | w => 0
  | c _ => d.zero
  | p s t => (s.pad, t.pad)
  | a b => Tape.empty b.Cell

noncomputable def Atom.eval {allow a b} : Atom allow a b → a.Cell → Bill b.Cell
  | .lit n, _ => Bill.word n
  | .int f, x => f.run x
  | .cz _, _ => Bill.one d.zero
  | .cone, _ => Bill.one d.one
  | .add _, (x,y) => Bill.one (d.add x y)
  | .sub _, (x,y) => Bill.one (d.sub x y)
  | .scale _, (x,y) => Bill.one (d.mul x y)
  | .inv, x => ⟨d.inv x,1,0,x ≠ d.zero⟩
  | .cross _, (x,y) => Bill.one (d.mul x y)
  | .id, x => Bill.one x
  | .fst, x => Bill.one x.1
  | .snd, x => Bill.one x.2
  | .len, x => Bill.word x.len
  | @Atom.look _ s, (x,i) => Bill.one (x.look i s.pad)

@[reducible] def HandlerV : Port → Type
  | none => Unit
  | some (s,t) => s.Cell → Bill t.Cell

noncomputable def Code.eval {allow r s t} : Code allow r s t → HandlerV r → s.Cell → Bill t.Cell
  | .atom op, _, x => op.eval x
  | .comp f g, h, x => ((f.eval h x).pass (g.eval h)).pay 1 0
  | .fork f g, h, x => (f.eval h x).pass (fun y => (g.eval h x).pass (fun z => Bill.one (y,z)))
  | .ifz q f g, h, x => ((q.eval h x).pass (fun y =>
      if (y : Nat) = 0 then f.eval h x else g.eval h x)).pay 1 0
  | .loop n init body, h, x =>
      ((n.eval h x).pass (fun l => (init.eval h x).pass (fun y =>
        Bill.steps y (fun i z => body.eval h (x,(i,z))) l))).pay 1 0
  | @Code.tab _ _ _ t n body, h, x =>
      ((n.eval h x).pass (fun l =>
        Bill.tab l t.pad (fun i => body.eval h (x,i)))).pay 1 0
  | @Code.sow _ _ _ t n count body, h, x =>
      ((n.eval h x).pass (fun l => (count.eval h x).pass (fun k =>
        Bill.sow l k t.pad (fun i => body.eval h (x,i))))).pay 1 0
  | .importClosed f, _, x => (f.eval () x).pay 1 0
  | .call, h, x => (h x).pay 1 0
  | .descend base step, _, (k,x) =>
      (depthRun (base.eval ()) (step.eval) k x).pay 1 k

noncomputable abbrev exec {allow s t} (f : Prog allow s t) (x : s.Cell) : Bill t.Cell :=
  f.eval () x

end

section
universe U V
namespace Ranges
variable {X:Type} {e:X} {m:X→X→X}
def fold (e:X) (m:X→X→X) (f:Nat→X):Nat→X:=Nat.rec e (fun i a=>m a (f i))
theorem first (f:Nat→X) : fold e m f 0=e:=rfl
theorem step (f:Nat→X) (n:Nat):fold e m f (n+1)=m (fold e m f n) (f n):=rfl
theorem congr {n:Nat} {f g:Nat→X} (h:∀i<n,f i=g i):fold e m f n=fold e m g n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [step,step,ih fun i hi=>h i (lt_succ_of_lt hi),h n (lt_succ_self _)]
theorem push {Y:Type} {z:Y} {p:Y→Y→Y} (u:X→Y) (h:u e=z)
    (s:∀x y,u (m x y)=p (u x) (u y)) (f:Nat→X) (n:Nat):
    u (fold e m f n)=fold z p (fun i=>u (f i)) n:=by
  induction n with
  | zero=>exact h
  | succ n ih=>rw [step,step,s,ih]
class Law (e:X) (m:X→X→X) : Prop where
  right:∀x,m x e=x
  assoc:∀x y z,m (m x y) z=m x (m y z)
  comm:∀x y,m x y=m y x
instance : Law (0:Nat) (·+·):=⟨Nat.add_zero,Nat.add_assoc,Nat.add_comm⟩
variable [a:Law e m]
theorem cat (f:Nat→X) (n k:Nat):
    fold e m f (n+k)=m (fold e m f n) (fold e m (fun j=>f (n+j)) k):=by
  induction k with
  | zero=>rw [Nat.add_zero,first,a.right]
  | succ k ih=>rw [←Nat.add_assoc,step,ih,step,a.assoc]
theorem blocks (f:Nat→X) (n k:Nat):
    fold e m f (n*k)=fold e m (fun i=>fold e m (fun j=>f (i*k+j)) k) n:=by
  induction n with
  | zero=>rw [Nat.zero_mul,first,first]
  | succ n ih=>rw [succ_mul,cat,ih,step]
theorem empty (n:Nat): fold e m (fun _=>e) n=e:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [step,ih,a.right]
theorem merge (f g:Nat→X) (n:Nat):
    fold e m (fun i=>m (f i) (g i)) n=m (fold e m f n) (fold e m g n):=by
  induction n with
  | zero=>rw [first,first,first,a.right]
  | succ n ih=>rw [step,ih,step,step,a.assoc,←a.assoc (fold e m g n),a.comm (fold e m g n) (f n),a.assoc (f n),a.assoc]
theorem flip (f:Nat→Nat→X) (n k:Nat):
    fold e m (fun i=>fold e m (f i) k) n=fold e m (fun j=>fold e m (fun i=>f i j) n) k:=by
  induction n with
  | zero=>simp only [first,empty]
  | succ n ih=>simp only [step,ih,merge]
theorem delta (f:Nat→X) (k n:Nat):
    fold e m (fun j=>if j=k then f j else e) n=if k<n then f k else e:=by
  induction n with
  | zero=>simp [first]
  | succ n ih=>
    rw [step,ih]
    by_cases h:n=k
    · subst n; simp;rw [a.comm,a.right]
    · simp only [Nat.lt_succ_iff,Nat.le_iff_lt_or_eq,Ne.symm h,h,or_false,↓reduceIte,a.right]
theorem pick {f:Nat→X} {k n:Nat} (h:k<n) (p:∀j<n,j≠k→f j=e):fold e m f n=f k:=by
  refine Eq.trans ?_ ((delta (e:=e) (m:=m) f k n).trans (ite_eq_left h))
  exact congr fun j hj=>by split <;> first|rfl|exact p j hj (by assumption)
theorem lens (f:Nat→X) (p q:Nat→Nat) (test:Nat→Prop) [DecidablePred test] {n b:Nat}
    (left:∀k<b,p k<n ∧ test (p k) ∧ q (p k)=k)
    (right:∀j<n,test j→q j<b ∧ p (q j)=j) :
    fold e m (fun j=>if test j then f j else e) n=fold e m (fun k=>f (p k)) b := by
  let u (j k:Nat):X:=if j=p k then f j else e
  refine Eq.trans ?_ ((flip (e:=e) (m:=m) u n b).trans ?_)
  · refine congr fun j hj=>?_
    by_cases h:test j
    · rw [ite_eq_left h]
      obtain ⟨a,b⟩:=right j hj h
      rw [pick (e:=e) (m:=m) (f:=u j) a]
      · exact (ite_eq_left b.symm).symm
      exact fun k hk z=>ite_eq_right fun t=>z (by rw [t,(left k hk).2.2])
    · rw [ite_eq_right h]
      refine (empty (e:=e) (m:=m) b).symm.trans (congr fun k hk=>?_)
      exact Eq.symm (ite_eq_right (show j≠p k by intro t;exact h (t.symm ▸ (left k hk).2.1)))
  · exact congr fun k hk=>(delta (e:=e) (m:=m) f (p k) n).trans (ite_eq_left (left k hk).1)
end Ranges
namespace Bill
def total : (Nat→Nat)→Nat→Nat:=Ranges.fold 0 (·+·)
theorem Prefix.start (f) : total f 0 = 0 := rfl
theorem Prefix.step (f j) : total f (j+1) = total f j + f j := rfl
theorem constant (n c : Nat) : total (fun _ => c) n = n*c := by
  induction n <;> simp [Prefix.start, Prefix.step, succ_mul, *]
@[simp] theorem empty (n : Nat) : total (fun _ => 0) n = 0 := by rw [constant,Nat.mul_zero]
def envelope (C k : Nat) (a b : Nat → Nat) (n : Nat) :=
  1+C*(n+total a n)+total b n+k*n
theorem envelope_step {C k j : Nat} {a b : Nat → Nat} :
    envelope C k a b j + (C*(a j+1)+b j) + k ≤ envelope C k a b (j+1) := by
  simp only [envelope,Prefix.step,Nat.mul_add,Nat.mul_one];omega
end Bill
variable [d0 : Scalar]

structure Bank (r : Port) (ι : Type U) where
  B : ι → Nat
  ext : ι → Nat
  use : ι → HandlerV r

section
variable {ι : Type U} {r : Port}

def Bank.closed (B : ι → Nat) : Bank none ι :=
  ⟨B, fun _ => 0, fun _ => ()⟩

def Bank.comap {κ : Type V} (b : Bank r ι) (f : κ → ι) : Bank r κ :=
  ⟨b.B ∘ f, b.ext ∘ f, b.use ∘ f⟩

def Bank.cap (b : Bank r ι) (d : Nat) (i : ι) : Nat :=
  max ((b.B i + 2) ^ d) (b.ext i)



inductive Able (m : Bool) (b : Bank r ι) (s t : Ty)
    (x : ι → Cell s) (y : ι → Cell t) (W Z : ι → Nat) : Prop where
  | certify (prog : Code m r s t) (C d : Nat)
      (ok : ∀ i, (prog.eval (b.use i) (x i)).OK (y i)
        (C * (W i + 1) + Z i) (b.cap d i))


def Can (m : Bool) (B : ι → Nat) (s t : Ty)
    (x : ι → Cell s) (y : ι → Cell t) (W : ι → Nat) (graded : Bool := false) : Prop :=
  let run := fun budget => Able m (Bank.closed B) s t x y budget (fun _ => 0)
  match graded with
  | false => run W
  | true => ∃ k : Nat, run (fun i => (W i + 2) ^ k)
theorem Bank.cm (b : Bank r ι) {d e} (h : d ≤ e) (i : ι) : b.cap d i ≤ b.cap e i :=
  max_le_of_le_of_le (le_trans (Small.pow_mono_degree _ h) (le_max_left _ _)) (Nat.le_max_right _ _)
theorem Bill.OK.up {γ} {c : Bill γ} {v : γ} {w d e} {b : Bank r ι} {i} (h : c.OK v w (b.cap d i))
    (hd : d ≤ e := by omega) : c.OK v w (b.cap e i) := h.mono (le_refl _) (b.cm hd i)
theorem Bank.le {b : Bank r ι} {i c d e} (h : c ≤ (b.B i+2)^d) (hd : d ≤ e := by omega) : c ≤ b.cap e i :=
  le_trans (le_trans h (Small.pow_mono_degree _ hd)) (le_max_left _ _)
end
namespace Able
variable {ι : Type U} {κ : Type V} {r : Port} {m : Bool} {b : Bank r ι} {s t u : Ty}
  {x : ι → Cell s} {y : ι → Cell t} {z : ι → Cell u} {W W' Z Z' : ι → Nat}
open Bill
omit d0 in
private theorem joinPrice {C E w v z t : Nat} :
    C*(w+1)+z+(E*(v+1)+t)+1 ≤ (C+E+1)*(w+v+1)+(z+t) := by
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  have c:C*(w+1)≤C*(w+v+1):=mul_le_mul_left C (Nat.succ_le_succ (le_add_right w v))
  have e:E*(v+1)≤E*(w+v+1):=mul_le_mul_left E (Nat.succ_le_succ (le_add_left v w))
  omega
omit d0 in
private theorem rowPrice {C E F w v z t j k n q r b d : Nat}
    (h:k*n+r+2≤d*(w+v+j+n+q+1)) :
    C*(w+1)+z+(E*(v+1)+t+(1+F*(n+q)+b+k*n+r))+1 ≤
      (C+E+F+d)*(w+v+j+n+q+1)+(z+t+b) := by
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
  have c:=mul_le_mul_left C (by omega : w+1≤w+v+j+n+q+1)
  have e:=mul_le_mul_left E (by omega : v+1≤w+v+j+n+q+1)
  have p:=mul_le_mul_left F (by omega : n+q≤w+v+j+n+q+1)
  omega
theorem atom (op : Atom m s t) {d} (h : ∀ i, (op.eval (x i)).OK (y i) 1 (b.cap d i)) : Able m b s t x y W Z :=
  ⟨.atom op, 1, d, fun i => (h i).mono (by rw [Nat.one_mul];exact lt_of_lt_of_le (succ_pos _) (le_add_right ..)) (le_refl _)⟩
theorem id : Able m b s s x x W Z := atom (d := 0) .id fun _ => one_ok _ _
section
variable (h : Able m b s t x y W Z)
include h
theorem reindex (f : κ → ι) : Able m (b.comap f) s t (fun i => x (f i)) (fun i => y (f i)) (fun i => W (f i)) (fun i => Z (f i)) :=
  let ⟨g, C, d, h⟩ := h; ⟨g, C, d, fun j => h (f j)⟩
theorem cong {x' y'} (hx : ∀ i, x i = x' i) (hy : ∀ i, y i = y' i) : Able m b s t x' y' W Z := by
  cases funext hx; cases funext hy; exact h
theorem weaken (hW : Dom W' W) (hZ : ∀ i, Z i ≤ Z' i) : Able m b s t x y W' Z' := by
  obtain ⟨f, C, d, h⟩ := h; obtain ⟨E, hE⟩ := hW
  exact ⟨f, C*E, d, fun i => (h i).mono (by
    rw [Nat.mul_assoc]; exact add_le_add (mul_le_mul (le_refl _) (hE i)) (hZ i)) (le_refl _)⟩
theorem mono (hW : ∀ i, W i ≤ W' i) (hZ : ∀ i, Z i ≤ Z' i) : Able m b s t x y W' Z' :=
  h.weaken (Dom.of_le hW) hZ
theorem comp (g : Able m b t u y z W' Z') : Able m b s u x z (fun i => W i + W' i) (fun i => Z i + Z' i) :=
  let ⟨f, C, d, h⟩ := h; let ⟨g, E, e, k⟩ := g
  ⟨.comp f g, C+E+1, d+e, fun i => .tick (.pass (h i).up (k i).up) joinPrice⟩
theorem fork (g : Able m b s u x z W' Z') : Able m b s (p t u) x (fun i => (y i,z i)) (fun i => W i+W' i) (fun i => Z i+Z' i) :=
  let ⟨f, C, d, h⟩ := h; let ⟨g, E, e, k⟩ := g
  ⟨.fork f g, C+E+1, d+e, fun i => .mono (.pass (h i).up (.pass (k i).up (one_ok _ _))) joinPrice (le_refl _)⟩
theorem save (g : Able m b (p s t) u (fun i => (x i,y i)) z W' Z') : Able m b s u x z (fun i => W i + W' i) (fun i => Z i + Z' i) :=
  ((fork (Able.id (W := fun _ => 0) (Z := fun _ => 0)) h).comp g).mono (fun _ => by simp) (fun _ => by simp)

theorem post (op : Atom m t u) (d : Nat := 0) (g : ∀ i, (op.eval (y i)).OK (z i) 1 (b.cap d i) := by exact fun _ => Bill.one_ok _ _) :
    Able m b s u x z W Z :=
  h.comp (atom (W := fun _ => 0) (Z := fun _ => 0) op g)
end
theorem of_can (h : Can m b.B s t x y W) : Able m b s t x y W (fun _ => 0) :=
  let ⟨f, C, d, h⟩ := h
  ⟨.importClosed f, C+1, d, fun i => ((h i).tick (by rw [succ_mul];exact Nat.add_le_add_left (succ_pos _) _)).mono (le_refl _) (max_le_of_le_of_le (le_max_left _ _) (zero_le _))⟩
theorem ifz {n : ι → Nat} (hx : Able m b s w x n W' Z') (hz : Able m (b.comap (fun i : {i // n i = 0} => i.val)) s t (fun i => x i.val) (fun i => y i.val) (fun i => W i.val) (fun i => Z i.val)) (hn : Able m (b.comap (fun i : {i // n i ≠ 0} => i.val)) s t (fun i => x i.val) (fun i => y i.val) (fun i => W i.val) (fun i => Z i.val)) : Able m b s t x y (fun i => W' i+W i) (fun i => Z' i+Z i) := by
  obtain ⟨q, C, d, hq⟩ := hx; obtain ⟨f, E, e, hf⟩ := hz; obtain ⟨g, F, k, hg⟩ := hn
  refine ⟨.ifz q f g, C+(E+F)+1, d+e+k, fun i => .tick (.pass (w' := (E+F)*(W i+1)+Z i) (hq i).up ?_) joinPrice⟩
  by_cases h0 : n i = 0
  · simp only [h0, ↓reduceIte]; exact (hf ⟨i, h0⟩).up.mono (Nat.add_le_add_right (mul_le_mul_right _ (le_add_right E F)) _) (le_refl _)
  · simp only [h0, ↓reduceIte]; exact (hg ⟨i, h0⟩).up.mono (Nat.add_le_add_right (mul_le_mul_right _ (le_add_left F E)) _) (le_refl _)
theorem loop {n : ι → Nat} {v : ι → Nat → Cell t} {Wb Zb : ι → Nat → Nat} (h : Able m b s w x n W Z) (hi : Able m b s t x (fun i => v i 0) W' Z') (hs : Able m (b.comap (During.i (n:=n))) (p s (p w t)) t (fun d => (x d.i,d.j,v d.i d.j)) (fun d => v d.i (d.j+1)) (fun d => Wb d.i d.j) (fun d => Zb d.i d.j)) (hc : Small b.B n) : Able m b s t x (fun i => v i (n i)) (fun i => W i + W' i + n i + Bill.total (Wb i) (n i)) (fun i => Z i + Z' i + Bill.total (Zb i) (n i)) :=
  let ⟨f, C, d, h⟩ := h; let ⟨g, E, e, hi⟩ := hi; let ⟨k, F, c₀, hs⟩ := hs; let ⟨q, hc⟩ := hc
  ⟨.loop f g k, C+E+F+3, d+e+c₀+q, fun i => .tick (.pass (h i).up (.pass (hi i).up
    (steps_budget (W:=envelope F 1 (Wb i) (Zb i)) (Bank.le (hc i)) (le_refl _) (fun _ _=>envelope_step) fun j hj => (hs ⟨i, j, hj⟩).up)))
    (rowPrice (j:=0) (k:=1) (r:=0) (by omega))⟩
theorem tab {n : ι → Nat} {v : ι → Nat → Cell t} {Wb Zb : ι → Nat → Nat} (h : Able m b s w x n W Z) (hs : Able m (b.comap (During.i (n:=n))) (p s w) t (fun d => (x d.i,d.j)) (fun d => v d.i d.j) (fun d => Wb d.i d.j) (fun d => Zb d.i d.j)) (hc : Small b.B n) : Able m b s (a t) x (fun i => Tape.tab (n i) (v i)) (fun i => W i + n i + Bill.total (Wb i) (n i)) (fun i => Z i + Bill.total (Zb i) (n i)) :=
  let ⟨f, C, d, h⟩ := h; let ⟨k, F, c₀, hs⟩ := hs; let ⟨q, hc⟩ := hc
  ⟨.tab f k, C+F+5, d+c₀+q, fun i => .tick (.pass (h i).up (tab_budget (W:=envelope F 3 (Wb i) (Zb i)) _
    (Bank.le (hc i)) (le_refl _) (fun _ _=>envelope_step) fun j hj => (hs ⟨i, j, hj⟩).up)) (by
      rw [←Nat.zero_add (envelope _ _ _ _ _ + _)]
      exact rowPrice (E:=0) (v:=0) (t:=0) (j:=0) (k:=3) (r:=1+n i) (by omega))⟩
theorem first {v : ι → Cell (p s t)} : Able m b (p s t) s v (fun i => (v i).1) W Z := atom (d := 0) .fst fun _ => one_ok _ _
theorem second {v : ι → Cell (p s t)} : Able m b (p s t) t v (fun i => (v i).2) W Z := atom (d := 0) .snd fun _ => one_ok _ _
theorem fst {v : ι → Cell (p t u)} (h : Able m b s (p t u) x v W Z) : Able m b s t x (fun i => (v i).1) W Z := h.post .fst
theorem snd {v : ι → Cell (p t u)} (h : Able m b s (p t u) x v W Z) : Able m b s u x (fun i => (v i).2) W Z := h.post .snd
theorem sow {n : ι → Nat} {v : ι → Nat → Nat × Cell t} {len : ι → Nat} {Wl Zl : ι → Nat} {Wb Zb : ι → Nat → Nat} (hx : Able m b s w x len Wl Zl) (h : Able m b s w x n W Z) (hs : Able m (b.comap (During.i (n:=n))) (p s w) (p w t) (fun d => (x d.i,d.j)) (fun d => v d.i d.j) (fun d => Wb d.i d.j) (fun d => Zb d.i d.j)) (hg : Small b.B len) (hc : Small b.B n) : Able m b s (a t) x (fun i => Tape.sow (len i) (n i) t.pad (v i)) (fun i => Wl i + W i + len i + n i + Bill.total (Wb i) (n i)) (fun i => Zl i + Z i + Bill.total (Zb i) (n i)) :=
  let ⟨g, E, e, hl⟩ := hx; let ⟨f, C, d, h⟩ := h; let ⟨k, F, c₀, hs⟩ := hs; let ⟨q, hc⟩ := hc; let ⟨q', hg⟩ := hg
  ⟨.sow g f k, E+C+F+5, d+e+c₀+q+q', fun i => .tick (.pass (hl i).up (.pass (h i).up
    (sow_budget (W:=envelope F 2 (Wb i) (Zb i)) _ (Bank.le (hg i)) (Bank.le (hc i))
    (le_refl _) (fun _ _=>envelope_step) fun j hj => (hs ⟨i, j, hj⟩).up)))
    (rowPrice (j:=len i) (k:=2) (r:=1+len i) (by omega))⟩
end Able
namespace Can
variable {ι : Type U} {κ : Type V} {m : Bool} {B B' : ι → Nat} {s t u : Ty}
  {x : ι → Cell s} {y : ι → Cell t} {z : ι → Cell u} {W W' : ι → Nat}
open Bill
section
variable (h : Can m B s t x y W)
include h
theorem unfold_bound : ∃ (f : Prog m s t) (C d : Nat), ∀ i, (exec f (x i)).OK (y i) (C*(W i+1)) ((B i+2)^d) :=
  let ⟨f, C, d, h⟩ := h
  ⟨f, C, d, fun i => (h i).mono (le_refl _) (max_le_of_le_of_le (le_refl _) (zero_le _))⟩
theorem weaken (h' : Dom W' W) : Can m B s t x y W' := Able.weaken h h' fun _ => (le_refl _)
theorem mono (h' : ∀ i, W i ≤ W' i) : Can m B s t x y W' := Able.mono h h' fun _ => (le_refl _)
theorem ambient (h' : Small B' B) : Can m B' s t x y W := by
  obtain ⟨f, C, d, h⟩ := h; obtain ⟨e, he⟩ := (Small.poly B d).trans h'
  exact ⟨f, C, e, fun i => (h i).mono (le_refl _) (max_le_of_le_of_le (le_trans (he i) (le_max_left _ _)) (zero_le _))⟩
theorem seq (g : Can m B t u y z W') : Can m B s u x z (fun i => W i+ W' i) := Able.comp h g
theorem then_do (g : Can m B t u y z W) : Can m B s u x z W := weaken (seq h g) (Dom.two W)
theorem fork (g : Can m B s u x z W') : Can m B s (p t u) x (fun i => (y i,z i)) (fun i => W i+W' i) := Able.fork h g
theorem save (g : Can m B (p s t) u (fun i => (x i,y i)) z W') : Can m B s u x z (fun i => W i+ W' i) := Able.save h g
theorem bind (g : Can m B (p s t) u (fun i => (x i,y i)) z W) : Can m B s u x z W := weaken (save h g) (Dom.two W)
end
variable {graded:Bool}
theorem free (h:∀{P},Can m B s t x y P):Can m B s t x y W graded:=by
 cases graded
 · exact h
 exact ⟨0,h⟩
theorem post (h:Can m B s t x y W graded)(op:Atom m t u)(d:Nat:=0)
 (g:∀i,(op.eval (y i)).OK (z i) 1 ((Bank.closed B).cap d i):=by exact fun _=>one_ok _ _):
 Can m B s u x z W graded:=by
 cases graded
 · exact Able.post h op d g
 obtain ⟨e,h⟩:=h
 exact ⟨e,Able.post h op d g⟩
theorem congr {y'} (h:Can m B s t x y W graded)(hy:∀i,y i=y' i):Can m B s t x y' W graded:=
 by cases funext hy;exact h
theorem pair (h:Can m B s t x y W graded)(g:Can m B s u x z W graded):
 Can m B s (p t u) x (fun i=>(y i,z i)) W graded:=by
 have join {P} (a:Can m B s t x y P)(b:Can m B s u x z P):Can m B s (p t u) x (fun i=>(y i,z i)) P:=
    weaken (fork a b) (Dom.two P)
 cases graded
 · exact join h g
 obtain ⟨d,h⟩:=h
 obtain ⟨e,g⟩:=g
 exact ⟨d+e,join (mono h fun _=>Small.pow_mono_degree _ (le_add_right d e))
   (mono g fun _=>Small.pow_mono_degree _ (le_add_left e d))⟩
theorem reindex (h:Can m B s t x y W graded)(f:κ→ι):
 Can m (fun i=>B (f i)) s t (fun i=>x (f i)) (fun i=>y (f i)) (fun i=>W (f i)) graded:=by
 cases graded
 · exact Able.reindex h f
 obtain ⟨d,h⟩:=h
 exact ⟨d,Able.reindex h f⟩
theorem cong {x' y'} (h:Can m B s t x y W graded)(hx:∀i,x i=x' i)(hy:∀i,y i=y' i):
 Can m B s t x' y' W graded:=by cases funext hx;cases funext hy;exact h
theorem id : Can m B s s x x W graded := free Able.id
theorem first {v : ι → Cell (p s t)} : Can m B (p s t) s v (fun i => (v i).1) W graded := free Able.first
theorem second {v : ι → Cell (p s t)} : Can m B (p s t) t v (fun i => (v i).2) W graded := free Able.second
theorem fst {v : ι → Cell (p t u)} (h : Can m B s (p t u) x v W graded) : Can m B s t x (fun i => (v i).1) W graded := post h .fst
theorem snd {v : ι → Cell (p t u)} (h : Can m B s (p t u) x v W graded) : Can m B s u x (fun i => (v i).2) W graded := post h .snd
theorem wc (n : Nat) : Can m B s w x (fun _ => n) W graded :=
  let ⟨d, h⟩ := Small.const B n; free <| Able.atom (d := d) (.lit n) fun i => ⟨rfl, (le_refl _), le_trans (h i) (le_max_left _ _), trivial⟩
theorem zero {cl} : Can m B s (c cl) x (fun _ => d0.zero) W graded := free <| Able.atom (d := 0) (.cz cl) fun _ => one_ok _ _
theorem one : Can m B s sc x (fun _ => d0.one) W graded := free <| Able.atom (d := 0) .cone fun _ => one_ok _ _
section
variable {cl : Paint} {f g : ι → d0.A}
theorem add (h : Can m B s (c cl) x f W graded) (k : Can m B s (c cl) x g W graded) : Can m B s (c cl) x (fun i => d0.add (f i) (g i)) W graded :=
  post (pair h k) (.add cl)
theorem sub (h : Can m B s (c cl) x f W graded) (k : Can m B s (c cl) x g W graded) : Can m B s (c cl) x (fun i => d0.sub (f i) (g i)) W graded :=
  post (pair h k) (.sub cl)
theorem mul (h : Can m B s sc x f W graded) (k : Can m B s (c cl) x g W graded) : Can m B s (c cl) x (fun i => d0.mul (f i) (g i)) W graded :=
  post (pair h k) (.scale cl)
theorem cross (h : Can true B s (c .left) x f W graded) (k : Can true B s (c .right) x g W graded) : Can true B s (c .both) x (fun i => d0.mul (f i) (g i)) W graded :=
  post (pair h k) (.cross rfl)
theorem inv (h : Can m B s sc x f W graded) (k : ∀ i, f i ≠ d0.zero) : Can m B s sc x (fun i => d0.inv (f i)) W graded :=
  post h .inv 0 fun i => ⟨rfl, (le_refl _), zero_le _, k i⟩
variable {n q : ι → Nat} {v : ι → Tape (Cell t)}
theorem look (h : Can m B s (a t) x v W graded) (k : Can m B s w x n W graded) : Can m B s t x (fun i => (v i).look (n i) t.pad) W graded :=
  post (pair h k) .look
theorem len (h : Can m B s (a t) x v W graded) (k : Small B fun i => (v i).len) : Can m B s w x (fun i => (v i).len) W graded :=
  let ⟨d, hd⟩ := k
  post h .len d fun i => ⟨rfl, (le_refl _), le_trans (hd i) (le_max_left _ _), trivial⟩
theorem word2 {F : ι → Nat} (h : Can m B s w x n W graded) (k : Can m B s w x q W graded) (o : NOp)
    (hb : Small B F) (ho : ∀ i, (@Atom.int m o).eval (n i, q i) = Bill.word (F i) := by exact fun _ => rfl) : Can m B s w x F W graded := by
  obtain ⟨d, hd⟩ := hb
  exact post (pair h k) (.int o) d fun i => by rw [ho i]; exact ⟨rfl, (le_refl _), le_trans (hd i) (le_max_left _ _), trivial⟩
section
variable (h : Can m B s w x n W graded) (k : Can m B s w x q W graded)
include h k
theorem wadd (hb : Small B (fun i => n i + q i)) : Can m B s w x (fun i => n i + q i) W graded := word2 h k .add hb
theorem wsub (hb : Small B (fun i => n i - q i)) : Can m B s w x (fun i => n i - q i) W graded := word2 h k .sub hb
theorem wmul (hb : Small B (fun i => n i * q i)) : Can m B s w x (fun i => n i * q i) W graded := word2 h k .mul hb
theorem wdiv (hb : Small B (fun i => n i / q i)) : Can m B s w x (fun i => n i / q i) W graded := word2 h k .div hb
theorem wmod (hb : Small B (fun i => n i % q i)) : Can m B s w x (fun i => n i % q i) W graded := word2 h k .mod hb
theorem wlt : Can m B s w x (fun i => if n i < q i then 1 else 0) W graded :=
  word2 h k .lt ((Small.const B 1).mono fun _ => by split <;> first|exact le_refl _|exact zero_le _)
end
theorem testz (h : Can m B s w x n W) (g : Can m (fun i : {i // n i = 0} => B i.val) s t (fun i => x i.val) (fun i => y i.val) (fun i => W i.val)) (j : Can m (fun i : {i // n i ≠ 0} => B i.val) s t (fun i => x i.val) (fun i => y i.val) (fun i => W i.val)) : Can m B s t x y W :=
  Able.weaken (Able.ifz (Z := fun _ => 0) h g j) (Dom.two W) fun _ => (le_refl _)
theorem branch {n : ι → Nat} {y₁ y₂ : ι → Cell t} (h : Can m B s w x n W) (g : Can m B s t x y₁ W) (j : Can m B s t x y₂ W) :
    Can m B s t x (fun i => if n i=0 then y₁ i else y₂ i) W :=
  testz h ((g.reindex Subtype.val).congr fun i => (ite_eq_left i.2).symm) ((j.reindex Subtype.val).congr fun i => (ite_eq_right i.2).symm)
theorem anyCost {V : ι → Nat} (h : Can m B s t x y (fun _ => 0)) : Can m B s t x y V := mono h fun _ => zero_le _
theorem pick {n k : ι → Nat} (v : ι → Nat → Cell t) (h : Can m B s (a t) x (fun i => Tape.tab (n i) (v i)) W graded) (g : Can m B s w x k W graded) (hh : ∀ i, k i<n i) : Can m B s t x (fun i => v i (k i)) W graded :=
  (look h g).congr fun i => by simp [Tape.look_tab, hh i]
variable {uB : ι → Nat → Nat}
theorem loop {v : ι → Nat → Cell t} (h : Can m B s w x n W) (hi : Can m B s t x (fun i => v i 0) W') (hs : Can m (fun d : During n => B d.i) (p s (p w t)) t (fun d => (x d.i,d.j,v d.i d.j)) (fun d => v d.i (d.j+1)) (fun d => uB d.i d.j)) (hc : Small B n) : Can m B s t x (fun i => v i (n i)) (fun i => W i + W' i + n i + Bill.total (uB i) (n i)) :=
  Able.mono (Able.loop (Wb := uB) (Zb := fun _ _ => 0) h hi hs hc) (fun _ => (le_refl _)) fun _ => by simp
theorem tab {v : ι → Nat → Cell t} (h : Can m B s w x n W) (hs : Can m (fun d : During n => B d.i) (p s w) t (fun d => (x d.i,d.j)) (fun d => v d.i d.j) (fun d => uB d.i d.j)) (hc : Small B n) : Can m B s (a t) x (fun i => Tape.tab (n i) (v i)) (fun i => W i + n i + Bill.total (uB i) (n i)) :=
  Able.mono (Able.tab (Wb := uB) (Zb := fun _ _ => 0) h hs hc) (fun _ => (le_refl _)) fun _ => by simp
theorem sow {v : ι → Nat → Nat × Cell t} (hl : Can m B s w x q W') (h : Can m B s w x n W) (hs : Can m (fun d : During n => B d.i) (p s w) (p w t) (fun d => (x d.i,d.j)) (fun d => v d.i d.j) (fun d => uB d.i d.j)) (hg : Small B q) (hc : Small B n) : Can m B s (a t) x (fun i => Tape.sow (q i) (n i) t.pad (v i)) (fun i => W' i + W i + q i + n i + Bill.total (uB i) (n i)) :=
  Able.mono (Able.sow (Wb := uB) (Zb := fun _ _ => 0) hl h hs hg hc) (fun _ => (le_refl _)) fun _ => by simp
end
end Can
abbrev PolyCan {ι : Type U} (m : Bool) (B S : ι → Nat) (s t) (x : ι → Cell s) (y : ι → Cell t) : Prop :=
  Can m B s t x y S true
namespace PolyCan
variable {ι : Type U} {κ : Type V} {m : Bool} {B B' S S' : ι → Nat} {s t u : Ty}
  {x : ι → Cell s} {y : ι → Cell t} {z : ι → Cell u} {W : ι → Nat}
theorem up {S : ι → Nat} {d e : Nat} (h : Can m B s t x y (fun i => (S i+2)^d)) (hde : d ≤ e) : Can m B s t x y (fun i => (S i+2)^e) :=
  Can.mono h fun i => Small.pow_mono_degree (S i) hde
theorem lift2 {s₁ t₁ s₂ t₂ x₁ y₁ x₂ y₂} (h : PolyCan m B S s t x y) (g : PolyCan m B S s₁ t₁ x₁ y₁)
    (F : ∀ {W}, Can m B s t x y W → Can m B s₁ t₁ x₁ y₁ W → Can m B s₂ t₂ x₂ y₂ W) : PolyCan m B S s₂ t₂ x₂ y₂ :=
  let ⟨d,h⟩:=h;let ⟨e,g⟩:=g
  ⟨d+e,F (up h (le_add_right ..)) (up g (le_add_left ..))⟩
theorem of_can (h : Can m B s t x y W) (g : Small S W) : PolyCan m B S s t x y := let ⟨d,e⟩:=g; ⟨d,Can.mono h e⟩
section
variable (h : PolyCan m B S s t x y)
include h
theorem weaken (a : Small B' B) (b : Small S' S) : PolyCan m B' S' s t x y :=
  let ⟨d, h⟩ := h; of_can (Can.ambient h a) ((Small.poly S d).trans b)
theorem _root_.OAI.PowerSaving.RAM.Can.pipe (g : PolyCan m B S t u y z) : PolyCan m B S s u x z := lift2 h g Can.then_do
end
section
variable {n q : ι → Nat}
theorem loop {v : ι → Nat → Cell t} (h : PolyCan m B S s w x n) (hi : PolyCan m B S s t x (fun i => v i 0)) (hs : PolyCan m (fun d : During n => B d.i) (fun d => S d.i) (p s (p w t)) t (fun d => (x d.i,d.j,v d.i d.j)) (fun d => v d.i (d.j+1))) (hc : Small B n) (hd : Small S n) : PolyCan m B S s t x (fun i => v i (n i)) :=
  let ⟨d, h⟩ := h; let ⟨e, hi⟩ := hi; let ⟨k, hs⟩ := hs
  of_can (Can.loop (uB := fun i _ => (S i+2)^k) h hi hs hc)
    ((((Small.poly S d).add (Small.poly S e)).add hd).add ((hd.mul (Small.poly S k)).mono fun _ => le_of_eq (Bill.constant _ _)))
theorem tab {v : ι → Nat → Cell t} (h : PolyCan m B S s w x n) (hs : PolyCan m (fun d : During n => B d.i) (fun d => S d.i) (p s w) t (fun d => (x d.i,d.j)) (fun d => v d.i d.j)) (hc : Small B n) (hd : Small S n) : PolyCan m B S s (a t) x (fun i => Tape.tab (n i) (v i)) :=
  let ⟨d, h⟩ := h; let ⟨k, hs⟩ := hs
  of_can (Can.tab (uB := fun i _ => (S i+2)^k) h hs hc) (((Small.poly S d).add hd).add ((hd.mul (Small.poly S k)).mono fun _ => le_of_eq (Bill.constant _ _)))
theorem testz (h : PolyCan m B S s w x n) (g : PolyCan m (fun i : {i // n i = 0} => B i.val) (fun i => S i.val) s t (fun i => x i.val) (fun i => y i.val)) (j : PolyCan m (fun i : {i // n i ≠ 0} => B i.val) (fun i => S i.val) s t (fun i => x i.val) (fun i => y i.val)) : PolyCan m B S s t x y :=
  let ⟨d,h⟩:=h;let ⟨e,g⟩:=g;let ⟨k,j⟩:=j
  ⟨d+e+k, Can.testz (up h (by omega)) (up g (by omega)) (up j (by omega))⟩
theorem branch {n : ι → Nat} {y₁ y₂ : ι → Cell t} (h : PolyCan m B S s w x n) (g : PolyCan m B S s t x y₁) (j : PolyCan m B S s t x y₂) :
    PolyCan m B S s t x (fun i => if n i = 0 then y₁ i else y₂ i) :=
  testz h ((g.reindex Subtype.val).congr fun i => (ite_eq_left i.2).symm)
    ((j.reindex Subtype.val).congr fun i => (ite_eq_right i.2).symm)
end
end PolyCan
theorem Can.toPoly {ι : Type U} {m B s t x y} (h : Can m B s t x y (fun _ => 0)) (S : ι → Nat) : PolyCan m B S s t x y := ⟨0, h.anyCost⟩
end
def Code.inert {m : Bool} {r : Port} : (s t : Ty) → Code m r s t
  | _, w => .atom (.lit 0)
  | _, c q => .atom (.cz q)
  | s, p t₁ t₂ => .fork (Code.inert s t₁) (Code.inert s t₂)
  | s, a t₁ => .tab (.atom (.lit 0)) (Code.inert (p s w) t₁)
universe U V Z
variable {ι : Type U} {m : Bool}
namespace Small
variable {B P Q : ι → Nat}

private theorem contract (op : Nat → Nat → Nat) (limit : ∀ x y, op x y ≤ x)
    (cert : Small B P) : Small B (fun i => op (P i) (Q i)) := by
  obtain ⟨degree, cover⟩ := cert
  exact ⟨degree, fun i => Nat.le_trans (limit _ _) (cover i)⟩

theorem sub (h : Small B P) : Small B (fun i => P i-Q i) :=
  contract Nat.sub Nat.sub_le h
theorem div (h : Small B P) : Small B (fun i => P i/Q i) :=
  contract Nat.div Nat.div_le_self h
theorem mod (h : Small B P) : Small B (fun i => P i%Q i) :=
  contract Nat.mod Nat.mod_le h
end Small
theorem Small.during {ι : Type U} {B n : ι → Nat} (h : Small B n) : Small (fun d : During n => B d.i) During.j :=
  let ⟨e, he⟩ := h; ⟨e, fun d => le_trans (le_of_lt d.hj) (he d.i)⟩
variable [d0 : Scalar]
namespace Can
variable {s t : Ty} {x : ι → Cell s} {B W A Q : ι → Nat}

theorem wTwo (h : Can m B s w x A W) (hh : Small B A) (hq : Small B fun i => 2^A i) (ha : Dom W A) : Can m B s w x (fun i => 2^A i) W :=
  weaken (loop (W' := W) (uB := fun _ _ => 0) (v := fun _ j => 2^j) h (wc 1)
    ((wmul (snd second) (wc 2) ((hq.reindex During.i).mono fun d => by
      rw [← Nat.pow_succ]; exact pow_le_pow_right (by decide : 0 < (2:Nat)) d.hj)).congr fun _ => (Nat.pow_succ _ _).symm) hh)
    ((((Dom.self W).add (Dom.self W)).add ha).trans (Dom.of_le fun i => by rw [Bill.empty]; exact le_refl _))
end Can
structure Bench (m : Bool) (ι : Type U) where
  size : ι→Nat
  tray : Ty
  env : ι → Cell tray
namespace Bench
section
variable {m : Bool} {ι : Type U} {κ : Type V} {μ : Type Z}
abbrev Moves (b : Bench m ι) (W : ι→Nat) (t : Ty) (f : ι→Cell t) : Prop :=
  Can m b.size b.tray t b.env f W
abbrev Now (b : Bench m ι) := b.Moves fun _=>0
abbrev PolyMoves (b : Bench m ι) (S : ι→Nat) (t : Ty) (f : ι→Cell t) : Prop :=
  PolyCan m b.size S b.tray t b.env f
abbrev Computes (b : Bench m ι) := b.PolyMoves b.size
structure WordIn (b : Bench m ι) (S f : ι→Nat) : Prop where
  dry : b.PolyMoves S w f
  small : Small b.size f
abbrev FreeWord (b : Bench m ι) := b.WordIn fun _ => 0
abbrev PolyWord (b : Bench m ι) := b.WordIn b.size
structure FreeReads (b : Bench m ι) (q : Bench m κ) (f : ι→κ) : Prop where
  prep : b.Now q.tray fun i => q.env (f i)
  covers : Small b.size fun i => q.size (f i)
structure PolyReads (b : Bench m ι) (q : Bench m κ) (f : ι→κ) : Prop where
  whtInputs : b.Computes q.tray (fun i => q.env (f i))
  size : Small b.size (fun i => q.size (f i))
def along (b : Bench m ι) (f : κ → ι) : Bench m κ :=
  { size := b.size ∘ f, tray := b.tray, env := b.env ∘ f }

def extend (b : Bench m ι) (t : Ty) (x : ι → Cell t) : Bench m ι :=
  { b with tray := p b.tray t, env := fun i => (b.env i, x i) }

def onlyWhere (b : Bench m ι) (P : ι → Prop) : Bench m {i // P i} :=
  b.along Subtype.val


private def attachDuring (b : Bench m ι) (n : ι → Nat) (t : Ty)
    (x : ι → Nat → Cell t) : Bench m (During n) :=
  (b.along (fun a : During n => a.i)).extend t (fun a => x a.i a.j)

def scan (b : Bench m ι) (n : ι → Nat) : Bench m (During n) :=
  b.attachDuring n w (fun _ j => j)

def climbs (b : Bench m ι) (n : ι → Nat) (t : Ty)
    (x : ι → Nat → Cell t) : Bench m (During n) :=
  b.attachDuring n (p w t) (fun i j => (j, x i j))
variable {b : Bench m ι} {q : Bench m κ} {z : Bench m μ} {s t : Ty} {S n : ι→Nat} {f : ι→κ}
theorem Moves.transfer {P : κ→Nat} {x : κ→Cell t} (h : q.Moves P t x) (g : b.FreeReads q f) : b.Moves (fun i => P (f i)) t fun i => x (f i) :=
  Can.mono (Can.seq g.prep (Can.ambient (Can.reindex h f) g.covers)) fun _ => le_of_eq (Nat.zero_add _)
theorem PolyMoves.transfer {S : κ→Nat} {x : κ→Cell t} (h : q.PolyMoves S t x) (g : b.FreeReads q f) : b.PolyMoves (fun i => S (f i)) t fun i => x (f i) :=
  let ⟨d, h⟩ := h; ⟨d, Moves.transfer h g⟩
theorem pull (h : b.PolyReads q f) {x : κ→Cell t} (g : q.Computes t x) : b.Computes t (fun i => x (f i)) :=
  Can.pipe h.whtInputs (PolyCan.weaken (Can.reindex g f) h.size h.size)
theorem draw (h : b.PolyReads q f) {x} (g : q.PolyWord x) : b.PolyWord (fun i => x (f i)) :=
  ⟨pull h g.dry, (g.small.reindex f).trans h.size⟩
namespace FreeReads
theorem next (h : b.FreeReads q f) {p : κ→μ} (g : q.FreeReads z p) : b.FreeReads z fun i => p (f i) :=
  ⟨Moves.transfer g.prep h, (g.covers.reindex f).trans h.covers⟩
theorem extend (b : Bench m ι) (x : ι→Cell t) : (b.extend t x).FreeReads b id := ⟨Can.first, Small.self _⟩
theorem along (b : Bench m ι) (f : κ→ι) : (b.along f).FreeReads b f := ⟨Can.id, Small.self _⟩
theorem scan (b : Bench m ι) (n : ι→Nat) : (b.scan n).FreeReads b During.i := ⟨Can.first, Small.self _⟩
theorem climbs (b : Bench m ι) (n : ι→Nat) (x : ι → Nat → Cell t) : (b.climbs n t x).FreeReads b During.i := ⟨Can.first, Small.self _⟩
theorem select {n : κ→Nat} {f : ι→During n} (h : b.FreeReads q (fun i => (f i).i)) (g : b.Now w (fun i => (f i).j)) : b.FreeReads (q.scan n) f :=
  ⟨Can.pair h.prep g, h.covers⟩
end FreeReads
namespace PolyReads
theorem along (b : Bench m ι) (f : κ→ι) : (b.along f).PolyReads b f := ⟨Can.id, Small.self _⟩
theorem next {g : κ→μ} (h : b.PolyReads q f) (j : q.PolyReads z g) : b.PolyReads z (fun i => g (f i)) :=
  ⟨pull h j.whtInputs, (j.size.reindex f).trans h.size⟩
theorem scan (b : Bench m ι) (n : ι→Nat) : (b.scan n).PolyReads b During.i := ⟨Can.first, Small.self _⟩
theorem climbs (b : Bench m ι) (n : ι→Nat) (x : ι → Nat → Cell t) : (b.climbs n t x).PolyReads b During.i := ⟨Can.first, Small.self _⟩
theorem select {n : κ→Nat} {f : ι → During n} (h : b.PolyReads q (fun i => (f i).i)) (g : b.Computes w (fun i => (f i).j)) : b.PolyReads (q.scan n) f :=
  ⟨Can.pair h.whtInputs g, h.size⟩
end PolyReads
namespace WordIn
variable {x y : ι→Nat}
theorem wc (n : Nat) : b.WordIn S fun _ => n := ⟨Can.wc n, Small.const _ n⟩
theorem congr (h : b.WordIn S x) (g : ∀ i,x i=y i) : b.WordIn S y := by cases funext g; exact h
theorem toMoves (h : b.FreeWord x) : b.Now w x := let ⟨_, h⟩ := h.dry; Can.weaken h (Dom.const _ _)
theorem grain (h : b.FreeWord x) (S : ι→Nat) : b.WordIn S x := ⟨h.toMoves.toPoly S, h.small⟩
theorem transfer {S x : κ→Nat} (h : q.WordIn S x) (g : b.FreeReads q f) : b.WordIn (fun i => S (f i)) fun i => x (f i) :=
  ⟨PolyMoves.transfer h.dry g, (h.small.reindex f).trans g.covers⟩
theorem lin {F : ι → Nat} (h : b.WordIn S x) (g : Small S x) (G : ∀ W, b.Moves W w x → Dom W x → b.Moves W w F)
    (hF : Small b.size F) : b.WordIn S F := by
  obtain ⟨d, hd⟩ := h.dry; obtain ⟨e, he⟩ := g
  exact ⟨⟨d+e, G _ (PolyCan.up hd (le_add_right _ _))
    (Dom.of_le fun i => le_trans (he i) (Small.pow_mono_degree _ (le_add_left _ _)))⟩, hF⟩
theorem twoPow (h : b.WordIn S n) (k : Small S n) (j : Small b.size fun i => 2^n i) : b.WordIn S fun i => 2^n i :=
  h.lin k (fun _ a => Can.wTwo a h.small j) j
section
variable (h : b.WordIn S x) (g : b.WordIn S y)
include h g
theorem add : b.WordIn S fun i => x i+y i := let hs := h.small.add g.small; ⟨Can.wadd h.dry g.dry hs, hs⟩
theorem sub : b.WordIn S fun i => x i-y i := ⟨Can.wsub h.dry g.dry h.small.sub, h.small.sub⟩
theorem mul : b.WordIn S fun i => x i*y i := let hs := h.small.mul g.small; ⟨Can.wmul h.dry g.dry hs, hs⟩
theorem div : b.WordIn S fun i => x i/y i := ⟨Can.wdiv h.dry g.dry h.small.div, h.small.div⟩
theorem residue : b.WordIn S fun i => x i%y i := ⟨Can.wmod h.dry g.dry h.small.mod, h.small.mod⟩
theorem cmp : b.WordIn S fun i => if x i<y i then 1 else 0 :=
  ⟨Can.wlt h.dry g.dry, (Small.const _ 1).mono fun _ => by split <;> first|exact le_refl _|exact zero_le _⟩
theorem minimum : b.WordIn S fun i => min (x i) (y i) := ((h.sub (h.sub g)).congr fun _ => Nat.sub_sub_eq_min _ _)
end
end WordIn
theorem scanIndex (h : b.WordIn S n) : (b.scan n).WordIn (fun i => S i.i) During.j := ⟨Can.second, h.small.during⟩
theorem climbIndex (h : b.WordIn S n) (x : ι → Nat → Cell t) : (b.climbs n t x).WordIn (fun i => S i.i) During.j := ⟨Can.fst Can.second, h.small.during⟩
theorem PolyMoves.token (b : Bench m ι) (n S : ι→Nat) (x : ι → Nat → Cell t) : (b.climbs n t x).PolyMoves (fun i => S i.i) t fun i => x i.i i.j :=
  Can.snd Can.second
theorem scanNow {x:ι→Nat→Cell t} (h:b.Now (a t) (fun i=>Tape.tab (n i) (x i))) :
    (b.scan n).Now t (fun d=>x d.i d.j) :=
  Can.pick (n:=fun d:During n=>n d.i) (fun d=>x d.i) (h.transfer (.scan b n)) Can.second During.hj
theorem newestMoves {W} (b : Bench m ι) (x : ι→Cell t) : (b.extend t x).Moves W t x := Can.second
theorem tokenNow (b : Bench m ι) (n : ι→Nat) (x : ι → Nat → Cell t) : (b.climbs n t x).Now t (fun i => x i.i i.j) :=
  Can.snd Can.second
section
variable (h : b.WordIn S n) (k : Small S n)
include h k
theorem loopPoly (x : ι → Nat → Cell t) (g : b.PolyMoves S t fun i => x i 0) (j : (b.climbs n t x).PolyMoves (fun i => S i.i) t fun i => x i.i (i.j+1)) : b.PolyMoves S t fun i => x i (n i) :=
  PolyCan.loop h.dry g j h.small k
theorem tabPoly (x : ι→Nat→Cell t) (g : (b.scan n).PolyMoves (fun i => S i.i) t fun i => x i.i i.j) : b.PolyMoves S (a t) fun i => Tape.tab (n i) (x i) :=
  PolyCan.tab h.dry g h.small k
end
theorem tab (h : b.PolyWord n) (x : ι→Nat→Cell t) (g : (b.scan n).Computes t fun i => x i.i i.j) : b.Computes (a t) fun i => Tape.tab (n i) (x i) := tabPoly h h.2 x g
theorem loop (h : b.PolyWord n) (x : ι → Nat → Cell t) (g : b.Computes t fun i => x i 0) (k : (b.climbs n t x).Computes t fun d => x d.i (d.j+1)) : b.Computes t fun i => x i (n i) := loopPoly h h.2 x g k
section
variable {u : ι → Nat → Nat} (h : b.FreeWord n)
include h
theorem sweep (f:ι→Nat→Cell t)
    (seed:b.Now t (fun i=>f i 0))
    (step:∀{C:Bench m (During n)}, C.FreeReads b During.i → C.FreeReads (b.scan n) id →
      C.FreeWord During.j → C.Now t (fun d=>f d.i d.j) →
      C.Now t (fun d=>f d.i (d.j+1))) :
    b.Moves n t fun i=>f i (n i) :=
  Can.mono (Can.loop (uB:=fun _ _=>0) (v:=f) h.toMoves seed
    (step (FreeReads.climbs b n f) ⟨Can.first.pair Can.second.fst,Small.self _⟩
      (climbIndex h f) (tokenNow b n f)) h.small) fun _=>by rw [Bill.empty];simp
theorem arrayM (f : ι→Nat→Cell t) (hs : (b.scan n).Moves (fun d => u d.i d.j) t (fun d => f d.i d.j)) : b.Moves (fun i => n i + Bill.total (u i) (n i)) (a t) (fun i => Tape.tab (n i) (f i)) :=
  Can.mono (Can.tab (uB := u) h.toMoves hs h.small) fun _ => by simp
theorem arrayNow (f : ι→Nat→Cell t) (hs : (b.scan n).Now t (fun d => f d.i d.j)) : b.Moves n (a t) (fun i => Tape.tab (n i) (f i)) :=
  Can.mono (Can.tab (uB := fun _ _ => 0) h.toMoves hs h.small) fun _ => by rw [Bill.empty]; simp
theorem repeatM (f : ι → Nat → Cell t) (hb : b.Now t fun i => f i 0) (hh : (b.climbs n t f).Moves (fun d => u d.i d.j) t fun d => f d.i (d.j+1)) : b.Moves (fun i => n i+Bill.total (u i) (n i)) t fun i => f i (n i) :=
  Can.mono (Can.loop (uB := u) h.toMoves hb hh h.small) fun _ => by simp
end
theorem restricted (b : Bench m ι) (p : ι→Prop) : (b.onlyWhere p).PolyReads b Subtype.val := PolyReads.along b Subtype.val
def Decides (b : Bench m ι) (P : ι→Prop) : Prop :=
  ∃ x : ι→Nat, b.PolyWord x ∧ ∀ i, P i ↔ x i ≠ 0
namespace Decides
variable {P Q : ι→Prop}
theorem of_iff (h : b.Decides P) (e : ∀ i, Q i ↔ P i) : b.Decides Q :=
  let ⟨z, hz, hz'⟩ := h; ⟨z, hz, fun i => (e i).trans (hz' i)⟩
theorem lt {x y} (h : b.PolyWord x) (g : b.PolyWord y) : b.Decides (fun i => x i < y i) :=
  ⟨_, h.cmp g, fun _ => by dsimp only; split <;> simp_all⟩
theorem neg (h : b.Decides P) : b.Decides (fun i => ¬ P i) :=
  let ⟨z, hz, hz'⟩ := h
  ⟨_, (WordIn.wc 1).sub hz, fun i => by dsimp only; rw [hz' i]; cases z i <;> simp⟩
theorem le {x y} (h : b.PolyWord x) (g : b.PolyWord y) : b.Decides (fun i => x i ≤ y i) :=
  (neg (lt g h)).of_iff fun _ => Nat.not_lt.symm
theorem both (h : b.Decides P) (g : b.Decides Q) : b.Decides (fun i => P i ∧ Q i) :=
  let ⟨x,hx,e⟩ := h; let ⟨y,hy,t⟩ := g
  ⟨_,⟨hx.dry.branch (.wc 0) hy.dry,hy.small.mono fun _ => by split;exact zero_le _;exact le_refl _⟩,
    fun i => by by_cases h : x i=0 <;> simp [e,t,h]⟩
theorem eq {x y} (h : b.PolyWord x) (g : b.PolyWord y) : b.Decides (fun i => x i=y i) :=
  (both (le h g) (le g h)).of_iff fun _ => ⟨fun h => h ▸ ⟨le_refl _,le_refl _⟩, fun h => Nat.le_antisymm h.1 h.2⟩
end Decides
theorem branchM {P : ι→Prop} [DecidablePred P] {x y : ι→Cell t} (h : b.Decides P) (a : (b.onlyWhere P).Computes t (fun i => x i.val)) (c : (b.onlyWhere (fun i => ¬ P i)).Computes t (fun i => y i.val)) : b.Computes t (fun i => if P i then x i else y i) := by
  obtain ⟨z, hz, hP⟩ := h
  refine PolyCan.testz hz.dry ?_ ?_
  · exact Can.cong (Can.reindex c fun i : {i // z i = 0} => ⟨i.1, fun h => (hP i.1).1 h i.2⟩)
      (fun _ => rfl) fun i => (ite_eq_right fun h => (hP i.1).1 h i.2).symm
  · exact Can.cong (Can.reindex a fun i : {i // z i ≠ 0} => ⟨i.1, (hP i.1).2 i.2⟩)
      (fun _ => rfl) fun i => (ite_eq_left ((hP i.1).2 i.2)).symm
theorem branchN {P : ι→Prop} [DecidablePred P] {x y : ι→Nat} (h : b.Decides P) (a : (b.onlyWhere P).PolyWord (fun i => x i.val)) (c : (b.onlyWhere (fun i => ¬ P i)).PolyWord (fun i => y i.val)) : b.PolyWord (fun i => if P i then x i else y i) := by
  obtain ⟨d, hd⟩ := a.small; obtain ⟨e, he⟩ := c.small
  refine ⟨branchM h a.dry c.dry, d+e, fun i => ?_⟩
  dsimp only; split <;> rename_i hp
  · exact le_trans (hd ⟨i,hp⟩) (Small.pow_mono_degree _ (le_add_right _ _))
  · exact le_trans (he ⟨i,hp⟩) (Small.pow_mono_degree _ (le_add_left _ _))
theorem iteN {P : ι→Prop} [DecidablePred P] {x y : ι→Nat} (h : b.Decides P) (a : b.PolyWord x) (c : b.PolyWord y) : b.PolyWord (fun i => if P i then x i else y i) :=
  branchN h (draw (restricted b P) a) (draw (restricted b _) c)
end
end Bench
end OAI.PowerSaving.RAM
end


section
open Nat (add_le_add le_of_eq le_of_lt le_of_lt_succ le_refl le_succ le_trans lt_of_le_of_lt
  lt_of_lt_of_le lt_succ_of_lt lt_succ_self mul_le_mul mul_le_mul_left mul_le_mul_right
  pow_le_pow_right succ_mul succ_pos zero_le)
namespace OAI.PowerSaving.AxisTensor
open RAM
abbrev Axes := Nat → Nat

def extent (r : Axes) : Nat → Nat
  | 0 => 1
  | j+1 => extent r j*r j

theorem extent_mono_axes {r s : Axes} (l : Nat) (h : ∀ i<l,r i≤s i) :
    extent r l≤extent s l := by
  induction l with
  | zero => exact le_refl _
  | succ l ih => exact mul_le_mul (ih fun j hj => h j (lt_succ_of_lt hj)) (h l (lt_succ_self _))

theorem extent_lower_pow (r : Axes) (B l : Nat) (h : ∀ i<l,B≤r i) : B^l≤extent r l := by
  induction l with
  | zero => exact le_refl _
  | succ l ih => rw [Nat.pow_succ,extent]; exact mul_le_mul (ih fun j hj => h j (lt_succ_of_lt hj)) (h l (lt_succ_self _))

def Splits (r : Axes) (l : Nat) := ∀ t<l, 2≤r t

namespace Splits
variable {r : Axes} {l : Nat}

theorem cut (h : Splits r l) {j : Nat} (g : j ≤ l) :
    Splits r j := fun t ht => h t (lt_of_lt_of_le ht g)

theorem axes_le (h : Splits r l) : l < extent r l :=
  lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 2)) (extent_lower_pow r 2 l h)

theorem extent_pos (h : Splits r l) : 0 < extent r l :=
  lt_of_le_of_lt (zero_le _) h.axes_le

theorem doubles (h : Splits r (l+1)) : 2*extent r l ≤ extent r (l+1) := by
  rw [Nat.mul_comm 2,extent]
  exact mul_le_mul_left _ (h _ (lt_succ_self _))

theorem extent_le {j : Nat} (h : Splits r l) (hj : j≤l) : extent r j ≤ extent r l := by
  induction l with
  | zero => rw [Nat.eq_zero_of_le_zero hj]; exact le_refl _
  | succ l ih =>
    rcases Nat.lt_or_eq_of_le hj with g|e
    · exact le_trans (ih (h.cut (le_succ l)) (le_of_lt_succ g))
        (le_trans (Nat.le_mul_of_pos_left _ (by decide:0<2)) h.doubles)
    · rw [e];exact le_refl _

private theorem translate (W n : Nat) (f : Nat → Nat) :
    Bill.total (fun i=>W+f i) n = n*W+Bill.total f n := by
  induction n with
  | zero => simp [Bill.Prefix.start]
  | succ j ih => rw [Bill.Prefix.step,Bill.Prefix.step,ih,succ_mul,Nat.add_add_add_comm]

theorem tariff (h : Splits r l) (W c : Nat) (U : Nat → Nat → Nat)
    (cost : ∀ j<l,Bill.total (U j) (extent r (j+1)) ≤ c*extent r (j+1)) :
    l + Bill.total (fun j=>extent r (j+1) +
      Bill.total (fun t=>W+U j t) (extent r (j+1))) l + 1 ≤
      (3+2*c)*extent r l + 2*(extent r l*W) := by
  induction l with
  | zero => rw [Bill.Prefix.start,extent];rw [Nat.mul_one];omega
  | succ j ih =>
    have p := h.cut (le_succ j)
    have t := ih p (fun k hk => cost k (lt_succ_of_lt hk))
    have g := mul_le_mul_right W h.doubles
    rw [Nat.mul_assoc] at g
    have := h.doubles; have := p.extent_pos; have := cost j (lt_succ_self _)
    rw [Bill.Prefix.step,translate]
    have hc:=mul_le_mul_left c h.doubles
    rw [Nat.mul_left_comm] at hc
    simp only [Nat.add_mul,Nat.mul_assoc] at t ⊢
    omega
theorem div_lt (h : Splits r (l+1)) {i} (hi : i<extent r (l+1)) :
    i / r l < extent r l := (Nat.div_lt_iff_lt_mul (lt_of_lt_of_le (by decide) (h l (lt_succ_self _)))).2 hi

theorem mod_lt (h : Splits r (l+1)) (i : Nat) :
    i%r l < r l := Nat.mod_lt _ (lt_of_lt_of_le (by decide) (h l (lt_succ_self _)))


end Splits
end OAI.PowerSaving.AxisTensor
namespace Pro8.Bare
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
universe u
variable [Scalar] {mode : Bool} {ι : Type u}
theorem scanStep {t : Ty} (b : Bench mode ι) (n : ι → Nat) (g : ι → Nat → Cell t) :
    (b.climbs n t g).FreeReads (b.scan n) id :=
  ⟨Can.first.pair Can.second.fst,Small.self _⟩

end Pro8.Bare
namespace OAI.PowerSaving.Tape
universe U
variable {α : Type U}
theorem sow_look_unwritten {n k i : Nat} {z out : α} {f : Nat → Nat × α}
    (hi : i<n) (h : ∀ j<k,(f j).1≠i) :
    (sow n k z f).look i out=z := by
  rw [sow_stable (Nat.zero_le k) (fun j _ => h j)]
  exact (look_tab n (fun _ => z) i out).trans (ite_eq_left hi)
end OAI.PowerSaving.Tape
namespace OAI.PowerSaving.RAM
open Ty AxisTensor
section
universe U V
variable [Scalar]
abbrev blockCellTy := p (p w w) (p w (a w))
def blockCell (s : PowBlock) : Cell blockCellTy := ((s.start,s.seat),s.height,Tape.tab s.load s.row)
namespace Bench
variable {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {q : Bench m κ}

private abbrev activeRadix {l : ι → Nat} (r : ι → Axes) (d : During l) : Nat :=
  r d.i d.j

structure AxisCtx (b : Bench m ι) (l : ι → Nat) (r : ι → Axes) : Prop where
  high : b.FreeWord l
  good : ∀ i, Splits (r i) (l i)
  span : Small b.size (fun i => extent (r i) (l i))
  part : (b.scan l).FreeWord (activeRadix r)

abbrev axisSteps (l : ι → Nat) (r : ι → Axes) (d : During l) : Nat :=
  extent (r d.i) d.j.succ

abbrev AxisStep (l : ι → Nat) (r : ι → Axes) := During (axisSteps l r)

namespace AxisStep
variable {l : ι → Nat} {r : ι → Axes}

def stepHigh (d : AxisStep l r) : Nat :=
  d.j / activeRadix r d.i

def stepLow (d : AxisStep l r) : Nat :=
  d.j % activeRadix r d.i

end AxisStep
namespace AxisCtx
open AxisStep
variable {l : ι→Nat} {r : ι→Axes} {s : Ty}
theorem scanInstant {l : κ→Nat} {f} (g : b.FreeReads q f) :
    (b.scan fun i => l (f i)).FreeReads (q.scan l) fun d => ⟨f d.i, d.j, d.hj⟩ := ((FreeReads.scan _ _).next g).select (Can.second)
theorem transfer {l : κ→Nat} {r : κ→Axes} (h : q.AxisCtx l r) {f} (g : b.FreeReads q f) :
    b.AxisCtx (fun i => l (f i)) (fun i => r (f i)) :=
  ⟨h.1.transfer g, fun i => h.2 (f i), (h.3.reindex f).trans g.2, h.4.transfer (scanInstant g)⟩
theorem extent_small (h : b.AxisCtx l r) :
    Small (fun d : During l => b.size d.i) fun d => extent (r d.i) d.j :=
  (h.3.reindex During.i).mono fun d => (h.2 d.i).extent_le (le_of_lt d.hj)
theorem smaller (h : b.AxisCtx l r) (d : AxisStep l r) : stepHigh d<extent (r d.i.i) d.i.j :=
  ((h.2 _).cut d.i.hj).div_lt d.hj
theorem lower (h : b.AxisCtx l r) (d : AxisStep l r) : stepLow d<r d.i.i d.i.j :=
  ((h.2 _).cut d.i.hj).mod_lt _
def stepBench (b : Bench m ι) (l : ι→Nat) (r : ι→Axes) (s : Ty) (S : ι → Nat → Nat → Cell s) :
    Bench m (AxisStep l r) :=
  (b.climbs l (a s) fun i k=>Tape.tab (extent (r i) k) (S i k)).scan (axisSteps l r)
theorem stepBench_reads (b : Bench m ι) (l : ι→Nat) (r : ι→Axes) (s : Ty) (S : ι → Nat → Nat → Cell s) :
    (stepBench b l r s S).FreeReads (b.scan l) During.i :=
  (FreeReads.scan ..).next (Pro8.Bare.scanStep ..)
theorem levelCount (h : b.AxisCtx l r) (S : ι → Nat → Nat → Cell s) :
    (b.climbs l (a s) fun i k=>Tape.tab (extent (r i) k) (S i k)).FreeWord (axisSteps l r) :=
  WordIn.mul ⟨((tokenNow ..).len h.extent_small).toPoly _, h.extent_small⟩ (h.part.transfer (Pro8.Bare.scanStep ..))
theorem stepBench_words (h : b.AxisCtx l r) (S : ι → Nat → Nat → Cell s) :
    let B := stepBench b l r s S
    B.FreeWord stepHigh ∧ B.FreeWord stepLow ∧ B.Now s (fun i => S i.i.i i.i.j (stepHigh i)) :=
  have j := scanIndex (h.levelCount S)
  have p := h.part.transfer (stepBench_reads b l r s S)
  ⟨j.div p,j.residue p,((tokenNow ..).transfer (FreeReads.scan ..)).pick _ (j.div p).toMoves h.smaller⟩
theorem climbPaid {W:ι→Nat} {U:ι→Nat→Nat→Nat} (c:Nat) (h : b.AxisCtx l r) (S : ι → Nat → Nat → Cell s)
    (hS : b.Now s fun i => S i 0 0)
    (cost:∀i k,k<l i→Bill.total (U i k) (extent (r i) (k+1))≤c*extent (r i) (k+1))
    (hs : (stepBench b l r s S).Moves (fun d=>W d.i.i+U d.i.i d.i.j d.j) s fun d => S d.i.i (d.i.j+1) d.j) :
    b.Moves (fun i => extent (r i) (l i)+extent (r i) (l i)*W i) (a s) fun i =>
      Tape.tab (extent (r i) (l i)) (S i (l i)) := by
  let f : ι → Nat → Cell (a s) := fun i k => Tape.tab (extent (r i) k) (S i k)
  refine ((repeatM (u := fun i k => extent (r i) (k+1)+Bill.total (fun j=>W i+U i k j) (extent (r i) (k+1))) h.1 f ((arrayNow (WordIn.wc 1) (fun i j => S i 0 j) ((hS.transfer (FreeReads.scan _ _)).congr fun d => by
    rw [Nat.eq_zero_of_le_zero (le_of_lt_succ d.hj)])).weaken (Dom.const _ 1)) (arrayM (u:=fun d j=>W d.i+U d.i d.j j) (h.levelCount S) (fun d j => S d.i (d.j+1) j) hs)).weaken ⟨3+2*c, fun i => ?_⟩)
  have := (h.2 i).tariff (W i) c (U i) (cost i)
  dsimp only
  rw [Nat.mul_add,Nat.mul_add,Nat.add_mul (3:Nat) _ (_ * W i)]
  omega
theorem climbPriced {W:ι→Nat} (h : b.AxisCtx l r) (S : ι → Nat → Nat → Cell s)
    (hS : b.Now s fun i => S i 0 0)
    (hs : (stepBench b l r s S).Moves (fun d=>W d.i.i) s fun d => S d.i.i (d.i.j+1) d.j) :
    b.Moves (fun i => extent (r i) (l i)+extent (r i) (l i)*W i) (a s) fun i =>
      Tape.tab (extent (r i) (l i)) (S i (l i)) :=
  h.climbPaid 0 (U:=fun _ _ _=>0) S hS (fun _ _ _=>by rw [Bill.empty,Nat.zero_mul]; exact le_refl _) hs
abbrev climbAxes := climbPriced (b:=b) (l:=l) (r:=r) (s:=s) (W:=fun _=>0)
end AxisCtx
variable {e : ι→Nat}

theorem WordIn.pow2 (h : b.PolyWord e) : Small b.size (fun i => 2^e i) → b.PolyWord (fun i => 2^e i) := h.twoPow h.2

end Bench
end

class Repeated [d : Scalar] where
  power : d.A → Nat → d.A
  base : ∀ z,power z 0=d.one
  unit : ∀ z,power z 1=z
  parts : ∀ z n m,power z (n+m)=d.mul (power z n) (power z m)
attribute [reducible] Repeated.power
open Repeated


theorem Repeated.square [d : Scalar] [Repeated] (z : d.A) (n : Nat) :
    (if n%2=0 then d.mul (power z (n/2)) (power z (n/2)) else
      d.mul z (d.mul (power z (n/2)) (power z (n/2)))) = power z n := by
  rw [←parts]
  split
  · rw [show n/2+n/2=n by omega]
  · exact ((congrArg (fun a=>d.mul a _) (unit z).symm).trans (parts z 1 _).symm).trans
      (congrArg (power z) (by omega))

namespace Bench
open Ty
universe U
variable [d : Scalar] {ι : Type U} {m : Bool} {b c : Bench m ι} {k : ι→Nat} {t : Ty}
theorem doublingTable {f : ι → Nat → Nat → Cell t} (h : b.FreeWord k)
    (g : Small b.size fun i => 2^k i) (h0 : b.Now t fun i => f i 0 0)
    (step : ∀ {κ : Type U} (q : Bench m κ) {v : κ → ι}, q.FreeReads b v → ∀ {j r},
      q.FreeWord j → q.FreeWord r → q.Now t (fun x=>f (v x) (j x) (r x/2)) →
      q.Now t fun x=>f (v x) (j x+1) (r x)) :
    b.Moves (fun i => 2^k i) (a t) fun i => Tape.tab (2^k i) (f i (k i)) := by
  let r (_:ι) (_:Nat):=2
  have ex (i:ι) (j:Nat) : AxisTensor.extent (r i) j=2^j := by
    induction j with
    | zero=>rfl
    | succ j ih=>rw [AxisTensor.extent,ih];rfl
  have ctx:b.AxisCtx k r:=⟨h,fun _ _ _=>le_refl _,g.mono fun i=>le_of_eq (ex i _),WordIn.wc 2⟩
  have E:=AxisCtx.stepBench_reads b k r t f
  have q:=ctx.climbAxes f h0 (step _ (E.next (FreeReads.scan b k)) ((scanIndex h).transfer E)
    (scanIndex (ctx.levelCount f)) (ctx.stepBench_words f).2.2)
  simpa only [ex,Nat.mul_zero,Nat.add_zero] using q
def tablePow [Repeated] (z : d.A) (k : Nat) : Cell (a sc) :=
  Tape.tab (2^k) fun i => power z i

theorem powTable_moves [Repeated] (h : b.FreeWord k)
    (g : Small b.size fun i => 2^k i) {z : ι→d.A} (hz : b.Now sc z) :
    b.Moves (fun i => 2^k i) (a sc) fun i => tablePow (z i) (k i) := by
  refine doublingTable (f:=fun i _ r=>power (z i) r) h g (Can.one.congr fun _=>(Repeated.base _).symm) ?_
  intro κ q v e j r _ u y
  have sq:=y.then_do (.mul .id .id)
  exact (Can.branch (u.residue (.wc 2)).toMoves sq ((hz.transfer e).mul sq)).congr fun i=>Repeated.square _ _
def LineComputes (c : Bench m ι) (F : ι→Nat→d.A) : Prop :=
  ∀ (μ : Type U) (c' : Bench m μ) (f : μ→ι) (j : μ→Nat), c'.PolyReads c f → c'.PolyWord j →
    c'.Computes sc fun k => F (f k) (j k)
namespace LineComputes
variable {F G : ι→Nat→d.A}
end LineComputes
end Bench
end OAI.PowerSaving.RAM
namespace ProResearch.PaidMetadata
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
universe U
variable [Scalar] {mode : Bool} {ι : Type U} {b : Bench mode ι}
omit [Scalar] in
theorem rootBeat {j l:Nat} (lo:j≤l) (hi:l≤j+2) :
    j.sqrt+1+(if (j.sqrt+1)*(j.sqrt+1)<l+1 then 1 else 0)=l.sqrt+1 := by
  have k {x y:Nat} (h:x*x<(y+1)*(y+1)) : x≤y :=
    le_of_lt_succ (Nat.mul_self_lt_mul_self_iff.mp h)
  have z {m:Nat} (a:m*m≤l) (b:l<(m+1)*(m+1)):m=l.sqrt :=
    Nat.le_antisymm (k (lt_of_le_of_lt a (Native2Sqrt.lt_succ_sqrt _))) (k (lt_of_le_of_lt (Native2Sqrt.sqrt_le _) b))
  split <;> rename_i h
  · refine congrArg Nat.succ (z (le_of_lt_succ h) (lt_of_le_of_lt hi ?_))
    rw [Nat.succ_mul_succ]
    have z:j<(j.sqrt+1)*(j.sqrt+1):=Native2Sqrt.lt_succ_sqrt j
    omega
  rw [Nat.add_zero]
  exact congrArg Nat.succ (z (le_trans (Native2Sqrt.sqrt_le _) lo) (Nat.lt_of_succ_le (Nat.le_of_not_gt h)))

theorem integer_sqrt_moves {x : ι → Nat} (hx : b.FreeWord x) :
    b.Moves x w (fun i => Nat.sqrt (x i)) := by
  refine sweep (t:=w) hx (fun _ j=>j.sqrt) (Can.wc 0) ?_
  intro C _ _ r token
  have old:C.FreeWord (fun d=>d.j.sqrt):=⟨token.toPoly _,r.small.mono fun _=>
    le_trans (Nat.le_mul_self _) (Native2Sqrt.sqrt_le _)⟩
  have q:=old.add (.wc 1)
  exact (old.add ((q.mul q).cmp (r.add (.wc 2)))).toMoves.congr fun d=>
    Nat.succ.inj ((Nat.add_right_comm _ _ 1).trans (rootBeat (le_succ d.j) (le_succ _)))

end ProResearch.PaidMetadata

namespace OAI.PowerSaving.RAM.Bill
theorem congr_total {a b : Nat → Nat} {n : Nat} (p : ∀ i<n, a i=b i) : total a n=total b n := Ranges.congr p
theorem add_total (a b : Nat→Nat) (n : Nat) :
    total (fun i=>a i+b i) n=total a n+total b n := Ranges.merge a b n
theorem delta (t n : Nat) : total (fun j=>if j=t then 1 else 0) n=if t<n then 1 else 0 := Ranges.delta (fun _=>1) t n
end OAI.PowerSaving.RAM.Bill
namespace OAI.PowerSaving.AxisTensor.PowBlock
structure PowBlockCover (n l:Nat) (f:Nat→PowBlock) : Prop where
  volume : 2^l≤n
  total : RAM.Bill.total (fun i=>(f i).load) n=n
  leader : ∀i<n,(f i).start<n
  place : ∀i<n,(f i).seat<(f (f i).start).load
  tall : ∀i<n,(f i).height≤l
  size : ∀i<n,(f i).load≠0 → (f i).load=2^(f i).height
  read : ∀i<n,∀k<(f i).load,(f i).row k<n

theorem PowBlockCover.width {n l:Nat} {f:Nat→PowBlock} (h:PowBlockCover n l f) {i:Nat} (hi:i<n) :
    (f i).load≤n := by
  by_cases e:(f i).load=0
  · exact e.symm ▸ zero_le _
  rw [h.size i hi e]
  exact le_trans (pow_le_pow_right (by decide) (h.tall i hi)) h.volume
end OAI.PowerSaving.AxisTensor.PowBlock
namespace OAI.PowerSaving.RAM
open Ty AxisTensor PowBlock
namespace Bench
open AxisCtx AxisStep
universe U
variable [Scalar] {m : Bool} {ι : Type U} {b : Bench m ι} {l : ι→Nat} {r : ι→Axes}
theorem AxisCtx.low {s t:Ty} (h : b.AxisCtx l r) (S : ι→Nat→Nat→Cell s) {F:ι→Nat→Nat→Cell t}
    (data : (b.scan l).Now (a t) fun d=>Tape.tab (r d.i d.j) (F d.i d.j)) :
    (stepBench b l r s S).Now t fun d=>F d.i.i d.i.j (stepLow d) :=
  (data.transfer (stepBench_reads ..)).pick _ (h.stepBench_words S).2.1.toMoves h.lower
end Bench
namespace Bill
theorem total_le {a b : Nat→Nat} {n : Nat} (h : ∀i<n,a i ≤ b i) : total a n≤ total b n := by
  induction n with
  | zero => rw [Prefix.start,Prefix.start];exact le_refl _
  | succ n ih => rw [Prefix.step,Prefix.step]; exact add_le_add (ih (fun i hi=>h i (lt_succ_of_lt hi))) (h _ (lt_succ_self _))
theorem total_mul (f : Nat→Nat) (n a : Nat) : total (fun i=>f i * a) n=total f n * a := (Ranges.push (·*a) (Nat.zero_mul _) (fun x y=>Nat.add_mul x y a) f n).symm
end Bill

section
def blockFee (rate : Nat→Nat) (n : Nat) (f : Nat→PowBlock) :=
  Bill.total (fun i=>(f i).load * rate (f i).height) n
theorem blockFee_ge {rate : Nat→Nat} (hpos : ∀ k,0<rate k) {n l : Nat} {f : Nat→PowBlock}
    (h : PowBlockCover n l f) : n≤blockFee rate n f :=
  le_trans (le_of_eq h.total.symm)
    (Bill.total_le fun _ _=>Nat.le_mul_of_pos_right _ (hpos _))
theorem blockFee_le {rate : Nat→Nat} (mono : ∀ ⦃j k⦄, j≤k → rate j≤rate k) {n l : Nat} {f : Nat→PowBlock}
    (h : PowBlockCover n l f) : blockFee rate n f≤n*rate l := by
  refine le_trans (Bill.total_le (b:=fun i=>(f i).load*rate l) ?_) ?_
  · exact fun j hj=>mul_le_mul_left _ (mono (h.tall _ hj))
  · rw [Bill.total_mul,h.total];exact le_refl _
end
def port {α β : Type} (K : Nat→(Nat→α)→Nat→β) (f:Nat→PowBlock) (x:Nat→α) (a:Nat) :=
  K (f a).height (fun k=>x ((f a).row k))
def headRun {α β : Type} (K : Nat→(Nat→α)→Nat→β) (f:Nat→PowBlock) (x:Nat→α) (z:Tape β) (a:Nat) :=
  if (f a).load=0 then z else Tape.tab (f a).load (port K f x a)

namespace Bench
universe U
variable [Scalar] {m : Bool} {ι : Type U} {b : Bench m ι}
theorem padNow (b : Bench m ι) (t:Ty) : b.Now t (fun _=>t.pad) := by
  induction t with
  | w => exact Can.wc 0
  | c => exact Can.zero
  | p s t i j => exact i.pair j
  | a s h =>
    exact (arrayNow (t:=s) (.wc 0) (fun _ _=>s.pad) (h.transfer (.scan b _))).congr
      fun _=>Tape.ext_look rfl s.pad fun _ u=>False.elim (Nat.not_lt_zero _ u)

theorem seat_read {s t:Ty} {n l:Nat} {f:Nat→PowBlock} (K:Nat→(Nat→Cell s)→Nat→Cell t)
    (x:Nat→Cell s) (hf:PowBlockCover n l f) {j:Nat} (hj:j<n) :
    ((Tape.tab n (headRun K f x (a t).pad)).look (f j).start (a t).pad).look (f j).seat t.pad =
      port K f x (f j).start (f j).seat := by
  have p:=hf.place j hj
  simp only [Tape.look_tab,ite_eq_left (hf.leader j hj),headRun,ite_eq_right (Nat.ne_of_gt (Nat.zero_lt_of_lt p)),ite_eq_left p]

theorem coverRows {s t:Ty} {rt:ι→Nat→Nat} {n l : ι→Nat} {f : ι→Nat→PowBlock}
    {x:ι→Nat→Cell s} (K:ι→Nat→(Nat→Cell s)→Nat→Cell t) (positive : ∀ i k,0<rt i k)
    (job : ∀ {κ : Type U} {q : Bench m κ} {u : κ→ι}, q.FreeReads b u →
      ∀ {k w:κ→Nat} {y : κ→Nat→Cell s}, (∀ i,w i=2^k i) → q.FreeWord w → q.FreeWord k →
      (q.scan w).Now s (fun d=>y d.i d.j) →
      q.Moves (fun i=>w i * rt (u i) (k i)) (a t) (fun i=>Tape.tab (w i) (K (u i) (k i) (y i))))
    (hn : b.FreeWord n) (hf : ∀ i, PowBlockCover (n i) (l i) (f i))
    (hc : (b.scan n).Now blockCellTy fun d=>blockCell (f d.i d.j))
    (read : (b.scan n).Now s fun d => x d.i d.j) :
    b.Moves (fun i=>blockFee (rt i) (n i) (f i)) (a (a t)) fun i=>
      Tape.tab (n i) (headRun (K i) (f i) (x i) (a t).pad) := by
  have S:=FreeReads.scan b n
  have cap:=(hn.transfer S).small
  let L (d:During n):=(f d.i d.j).load
  have len:(b.scan n).FreeWord L :=
    have sm:Small (b.scan n).size L:=cap.mono fun d=>(hf d.i).width d.hj
    ⟨(hc.snd.snd.len sm).toPoly _,sm⟩
  have dep:(b.scan n).FreeWord (fun d=>(f d.i d.j).height) :=
    ⟨hc.snd.fst.toPoly _,cap.mono fun d=>le_trans ((hf _).tall _ d.hj)
      (le_trans (le_of_lt Nat.lt_two_pow_self) (hf _).volume)⟩
  refine (arrayM hn _ (u:=fun i j=>(f i j).load * rt i (f i j).height)
    (Can.testz (n:=L) len.toMoves.anyCost ?_ ?_)).weaken ⟨3,fun i=>?_⟩
  · exact (padNow ((b.scan n).along (Subtype.val (p:=fun d:During n=>L d=0))) (a t)).anyCost.congr
      fun d=>(ite_eq_left d.2).symm
  · let Z:=(b.scan n).along (Subtype.val (p:=fun d:During n=>L d≠0))
    have A:Z.FreeReads (b.scan n) Subtype.val:=FreeReads.along _ _
    let wd (d:{d:During n // L d≠0}) := L d.1
    have R:=FreeReads.scan Z wd
    have p (e:During wd):=(hf _).read _ e.i.1.hj _ e.hj
    let I (e:During wd):During n:=⟨_,_,p e⟩
    have row:=Moves.transfer hc.snd.snd A
    have Q:(Z.scan wd).FreeReads (b.scan n) I:=
      ((R.next A).next S).select (f:=I) (scanNow (t:=w) (n:=wd) (x:=fun e=>(f e.1.i e.1.j).row) row)
    exact (job (A.next S) (k:=fun d=>(f d.1.i d.1.j).height)
      (y:=fun d j=>x d.1.i ((f d.1.i d.1.j).row j))
      (fun d=>(hf _).size _ d.1.hj d.2) (len.transfer A) (dep.transfer A) (read.transfer Q)).congr
        fun d=>(ite_eq_right d.2).symm
  · change n i + blockFee (rt i) (n i) (f i) + 1 ≤
      3 * (blockFee (rt i) (n i) (f i) + 1)
    have hb := blockFee_ge (positive i) (hf i)
    omega

end Bench

abbrev Ranges.sum [d:Scalar]  := Ranges.fold d.zero d.add
abbrev Ranges.prod [d:Scalar]  := Ranges.fold d.one d.mul
end OAI.PowerSaving.RAM
namespace Pro8.Bare
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
universe u
variable [d : Scalar] {mode : Bool} {ι : Type u} {b : Bench mode ι} {k n : ι → Nat}

theorem sumScalar {cl : Paint} (hn : b.WordIn k n) (small : Small k n) (f : ι → Nat → d.A)
    (cell : (b.scan n).PolyMoves (fun d => k d.i) (c cl) fun d => f d.i d.j) :
    b.PolyMoves k (c cl) (fun i => Ranges.sum (f i) (n i)) :=
  loopPoly (t:=c cl) hn small (fun i j => Ranges.sum (f i) j)
    Can.zero
    ((PolyMoves.token b n k _).add (PolyMoves.transfer (f:=id) cell (scanStep ..)))

theorem prodScalar (hn : b.WordIn k n) (small : Small k n) (f : ι → Nat → d.A)
    (cell : (b.scan n).PolyMoves (fun d => k d.i) sc fun d => f d.i d.j) :
    b.PolyMoves k sc (fun i => Ranges.prod (f i) (n i)) :=
  loopPoly (t:=sc) hn small (fun i j => Ranges.prod (f i) j)
    Can.one
    ((PolyMoves.token b n k _).mul (PolyMoves.transfer (f:=id) cell (scanStep ..)))

theorem sumWord (hn : b.WordIn k n) (small : Small k n) (f : ι → Nat → Nat)
    (cell : (b.scan n).WordIn (fun d => k d.i) fun d => f d.i d.j) :
    b.WordIn k (fun i => Bill.total (f i) (n i)) := by
  let g (i : ι) (p : Nat) := Bill.total (f i) p
  obtain ⟨a,ha⟩ := cell.small
  have e (i : ι) (p : Nat) (hp : p≤n i) : g i p ≤ n i * (b.size i+2)^a := by
    refine le_trans (Bill.total_le (b:=fun _=>(b.size i+2)^a) ?_) ?_
    · exact fun r hr=>ha ⟨i,r,lt_of_lt_of_le hr hp⟩
    · rw [Bill.constant];exact mul_le_mul_right _ hp
  have w := hn.small.mul (Small.poly b.size a)
  refine ⟨loopPoly (t := Ty.w) hn small g ((Can.wc 0).congr fun _ => (Bill.Prefix.start _).symm) ?_,
    w.mono fun i => e i _ (le_refl _)⟩
  have old : (b.climbs n Ty.w g).WordIn (fun d => k d.i) (fun d => g d.i d.j) :=
    ⟨PolyMoves.token (t := Ty.w) b n k g,
      (w.reindex During.i).mono fun d => e _ _ (le_of_lt d.hj)⟩
  exact (old.add (cell.transfer (scanStep ..))).dry.congr fun _ => (Bill.Prefix.step ..).symm

end Pro8.Bare

namespace Pro9.B10.Sparse
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
universe u v
def Wd (d : Nat) := 8 * 2^d

def lastIndex (P : Nat → Prop) [DecidablePred P] : Nat → Nat
  | 0 => 0
  | j+1 => if P (j+1) then j+1 else lastIndex P j

theorem lastIndex_le {P : Nat → Prop} [DecidablePred P] (n : Nat) : lastIndex P n ≤ n := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => rw [lastIndex];split; exact le_refl _; exact Nat.le.step ih

theorem lastIndex_hit {P : Nat → Prop} [DecidablePred P] (n : Nat) :
    0<lastIndex P n ↔ ∃j,j<n ∧ P (j+1) := by
  induction n with
  | zero => simp [lastIndex]
  | succ n ih =>
    rw [lastIndex]
    split
    · rename_i h; exact ⟨fun _=>⟨n,lt_succ_self _,h⟩,fun _=>succ_pos _⟩
    · rename_i h
      rw [ih]
      constructor
      · rintro ⟨j,hj,t⟩;exact ⟨j,lt_succ_of_lt hj,t⟩
      · rintro ⟨j,hj,t⟩
        have : j≠n := fun e=>h (e ▸ t)
        exact ⟨j,(Nat.lt_or_eq_of_le (le_of_lt_succ hj)).resolve_right this,t⟩

variable [Scalar] {mode : Bool} {ι : Type u} {κ : Type v} {b : Bench mode ι}
  {n : ι → Nat}
abbrev ix (d : During n) : Fin (n d.i) := ⟨d.j,d.hj⟩

theorem liftD {c : Bench mode κ} {f : ι → κ} {P : κ → Prop}
    (h : b.PolyReads c f) (t : c.Decides P) : b.Decides (fun i => P (f i)) := by
  obtain ⟨x,hx,hp⟩ := t
  exact ⟨_,draw h hx,fun i => hp (f i)⟩

theorem lastIndexP (hn : b.PolyWord n) (P : ι → Nat → Prop) [∀ i, DecidablePred (P i)]
    (test : (b.scan n).Decides (fun d => P d.i (d.j+1))) :
    b.PolyWord (fun i => lastIndex (P i) (n i)) := by
  let x (i : ι) (j : Nat) : Cell w := lastIndex (P i) j
  have saved : (b.climbs n w x).PolyWord (fun d => x d.i d.j) :=
    ⟨PolyMoves.token b n b.size x,hn.small.during.mono (fun _ => lastIndex_le _)⟩
  have yes := liftD (b:=b.climbs n w x) (f:=id) ⟨(Pro8.Bare.scanStep (t:=w) b n x).prep.toPoly _,Small.self _⟩ test
  have choose := iteN yes ((climbIndex hn x).add (.wc 1)) saved
  have step : (b.climbs n w x).PolyWord (fun d => x d.i (d.j+1)) :=
    choose.congr fun d => by simp only [id_eq,x,lastIndex]
  have zero : b.PolyWord (fun i => x i 0) := (WordIn.wc 0).congr fun _ => rfl
  exact ⟨loop hn x zero.dry step.dry,hn.small.mono fun _ => lastIndex_le _⟩

theorem anyP (hn : b.PolyWord n) (P : ∀ i, Fin (n i) → Prop)
    (test : (b.scan n).Decides (fun d => P d.i (ix d))) :
    b.Decides (fun i => ∃ j, P i j) := by
  classical
  let A i k := ∃ j:Fin (n i), k=j.val+1 ∧ P i j
  have q : (b.scan n).Decides (fun d => A d.i (d.j+1)) :=
    test.of_iff fun d => ⟨fun ⟨j,e,h⟩ =>
      have eq : j=ix d := Fin.eq_of_val_eq (Nat.succ.inj e.symm)
      eq ▸ h,fun h => ⟨ix d,rfl,h⟩⟩
  exact (Decides.lt (.wc 0) (lastIndexP hn A q)).of_iff fun _ =>
    Iff.trans ⟨fun ⟨j,h⟩=>⟨j.val,j.2,j,rfl,h⟩,fun ⟨_,_,j,_,h⟩=>⟨j,h⟩⟩ (lastIndex_hit _).symm

end Pro9.B10.Sparse
namespace OAI.PowerSaving.Modulus
def C : Nat → Nat → Nat
  | 0,_ => 1
  | _+1,0 => 1
  | a+1,b+1 => C (a+1) b + C a (b+1)

theorem stepBin (a b : Nat) :
    (a+1)*C (a+1) b=(a+b+1)*C a b ∧
    (b+1)*C a (b+1)=(a+b+1)*C a b := by
  constructor
  · cases b with
    | zero => cases a <;> simp [C]
    | succ b => rw [C,Nat.mul_add,(stepBin a b).1,←(stepBin a b).2,←Nat.add_mul,←Nat.add_assoc (b+1) a 1,Nat.add_comm (b+1) a]
  cases a with
  | zero => simp [C]
  | succ a => rw [C,Nat.mul_add,(stepBin a b).2,←(stepBin a b).1,←Nat.add_mul,Nat.add_comm (b+1) (a+1),←Nat.add_assoc (a+1) b 1]
termination_by a+b
end OAI.PowerSaving.Modulus
end


section
theorem Prod.rEq {A:Type _} {B:Type _} {x y:A×B} (h:x.1=y.1) (k:x.2=y.2) : x=y :=
  congr (congrArg (@Prod.mk A B) h) k

open Nat (le_add_right le_of_eq le_of_lt le_of_not_lt le_refl le_trans log2_zero lt_of_lt_of_le
  lt_succ_of_lt mod_lt mul_le_mul_left mul_pos sub_le zero_le zero_lt_of_lt)
section
namespace OAI.PowerSaving

namespace RAM.Bench
variable [Scalar] {ι : Type _} {m : Bool} {b : Bench m ι} {n : ι→Nat}
theorem WordIn.branch {x y : ι→Nat} (h : b.FreeWord n) (g : b.FreeWord x) (j : b.FreeWord y) :
    b.FreeWord fun i => if n i=0 then x i else y i :=
  ⟨PolyCan.branch h.dry g.dry j.dry, (g.small.add j.small).mono fun _ => by split <;> first | apply le_add_right | apply Nat.le_add_left⟩
end RAM.Bench

end OAI.PowerSaving


namespace OAI.PowerSaving.ReelKit
open RAM
variable [σ : Scalar]

abbrev Wire := Nat → σ.A
local instance : OfNat σ.A 1 := ⟨σ.one⟩
local instance : Mul σ.A := ⟨σ.mul⟩
local instance : Add σ.A := ⟨σ.add⟩

local instance : Sub σ.A := ⟨σ.sub⟩
class Butterfly : Prop where
  unit : ∀ x : σ.A, 1*x=x

variable [pulse : Butterfly]
attribute [local simp] Butterfly.unit

structure Stroke where
  ix : Nat → Nat
  partner : Nat → Nat

namespace Stroke
def applyC (u:Stroke) (x:Wire) : Wire := fun i =>
  if u.partner i = i then x i else if i<u.partner i then x i+x (u.partner i) else x (u.partner i)-x i
def send (u:Stroke) (d x:Wire) : Wire:=u.applyC fun i=>d i*x (u.ix i)
structure Sound (u:Stroke) (n:Nat):Prop where
  bdix : ∀ i<n, u.ix i<n
  bdp : ∀ i<n, u.partner i<n
  pair : ∀ i, u.partner (u.partner i)=i
end Stroke
abbrev Reel:=Nat→Stroke
namespace Reel
def reach (p:Reel) (d:Nat→Wire) (x:Wire):Nat→Wire
  |0=>x
  |s+1=>(p s).send (d s) (reach p d x s)
theorem fixed (k:Nat) (x:Wire):reach (fun _=>⟨id,id⟩) (fun _ _=>1) x k=x:=by
  induction k with
  | zero=>rfl
  | succ k ih=>funext i;simp [reach,ih,Stroke.send,Stroke.applyC]
end Reel
open Reel Stroke
def rail (m:Nat) (o:Bool) (x:Wire) : Wire := fun k=>x (if o then m+k else k)
def harness (m n:Nat) (r:Bool):Stroke:=
  ⟨id,if r then fun j=>if j<n then m+j else if m≤j ∧ j<m+n then j-m else j else id⟩
def dye (m n:Nat) (o:Bool) (f g:Wire):Wire:=fun j=>if j<n then (if o then g else f) j else
  if m≤j ∧ j<m+n then (if o then f else g) (j-m) else 1
def gate (m n:Nat) (o r:Bool) (f g:Wire):= (harness m n r).send (dye m n o f g)
variable {m n k:Nat}
omit σ pulse in
theorem harness_safe (h:n≤m) (e:2*m≤k) (r:Bool) : (harness m n r).Sound k := by
  refine ⟨fun _ h=>h,?_,?_⟩
  · intro j hj
    cases r <;> simp only [harness,Bool.false_eq_true,↓reduceIte,id_eq]
    · exact hj
    repeat' first | omega | split
  · intro j
    cases r
    · rfl
    simp only [harness,↓reduceIte]
    repeat' first | omega | split
def mix (o r:Bool) (a b:σ.A):=if r then if o then b-a else a+b else a
theorem gate_read (h:n≤m) (o r:Bool) (f g x:Wire) (hk:k<m) :
    let y:=(gate m n o r f g) x
    let a:=rail m o x k
    let b:=rail m (!o) x k
    (rail m o y k=if k<n then mix o r (f k*a) (g k*b) else a) ∧
    (rail m (!o) y k=if k<n then mix (!o) r (g k*b) (f k*a) else b) := by
  have y:¬m+k<n:=by omega
  have e:m≠0:=by omega
  have p:k<m+k:=by omega
  cases o <;> cases r <;> by_cases t:k<n <;>
    simp [rail,gate,mix,harness,dye,send,applyC,y,t,e,p,Nat.not_lt.mpr (le_of_lt p),Nat.not_le.mpr hk]
def negFiberIndex (n k : Nat) : Nat := if k=0 then 0 else n-k
omit σ pulse in
theorem negFiberIndex_lt {n k : Nat} (hk : k<n) : negFiberIndex n k<n := by
  unfold negFiberIndex
  have p:=zero_lt_of_lt hk
  split;exact p;rename_i h;exact Nat.sub_lt p (Nat.pos_of_ne_zero h)

namespace FourierReel

def route (p w i : Nat) :=
  let j := if i<p then i else i-p
  j/w*(w+w)+j%w+(if i<p then 0 else w)

def sweep (d s:Nat):Stroke:=
  let p:=2^(d-1)
  let w:=2^(d-(s+1))
  ⟨fun i=>if i<p+p then route p w i else i,(harness p p true).partner⟩

def gloss (d:Nat)(A B:Nat→Wire)(s:Nat):Wire:=
  let p:=2^(d-1)
  let w:=2^(d-(s+1))
  dye p p false (A w) (B w)

omit σ pulse in
theorem sound_sweep {d s n:Nat} (l:2^d≤n)(hs:s<d):(sweep d s).Sound n:=by
  let p := 2^(d-1)
  let w := 2^(d-(s+1))
  have e : p=2^s*w := by unfold p w; rw [←Nat.pow_add,Nat.add_comm s 1,Nat.sub_add_eq,Nat.add_sub_of_le (Nat.le_sub_of_add_le hs)]
  have m : 2^d=p+p := by unfold p; rw [←Nat.mul_two,←Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (zero_lt_of_lt hs)]
  have a : ∀i<p+p,route p w i<p+p := by
    intro i hi
    let j:=if i<p then i else i-p
    have l : j<2^s*w := by rw [←e]; unfold j;split;assumption;rename_i q;exact Nat.sub_lt_left_of_lt_add (le_of_not_lt q) hi
    have o : 0<w := Nat.two_pow_pos _
    have k := (Nat.div_lt_iff_lt_mul o).mpr l
    change j/w*(w+w)+j%w+(if i<p then 0 else w)<p+p
    rw [show p+p=2^s*(w+w) by rw [Nat.mul_add,e],Nat.add_assoc]
    exact DigitArith.lt_join k (show j%w+(if i<p then 0 else w)<w+w from by
      exact Nat.add_lt_add_of_lt_of_le (mod_lt j o) (by split;exact zero_le _;exact le_refl _))
  have b:=harness_safe (le_refl p) (by rwa [Nat.two_mul,←m]:2*p≤n) true
  refine ⟨fun i h=>?_,b.bdp,b.pair⟩
  unfold sweep;dsimp only
  split;rename_i j;exact Nat.lt_of_lt_of_le (a i j) (m ▸ l);exact h
theorem tail {n d:Nat}(h:2^d≤n)(A B:Nat→Wire)(x:Wire)(s:Nat)(l:s≤d):
    reach (sweep d) (gloss d A B) x s n=x n:=by
  induction s with
  | zero=>rfl
  | succ s ih=>
    have u:2^(d-1)+2^(d-1)≤n:=by rwa [←Nat.mul_two,←Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega:1≤d)]
    have a:¬n<2^(d-1):=by omega
    simp [reach,sweep,gloss,send,applyC,harness,dye,a,Nat.not_lt.mpr u,ih (Nat.le_of_succ_le l)]

end FourierReel
end OAI.PowerSaving.ReelKit


namespace OAI.PowerSaving.RAM.Bench
open Ty
variable [Scalar] {ι : Type _} {m : Bool} {b : Bench m ι} {t : Ty}
theorem pick_all {n k : ι→Nat} (x : ι→Nat→Cell t)
    (h : b.Now (a t) fun i => Tape.tab (n i) (x i)) (g : b.FreeWord k) :
    b.Now t fun i => if k i<n i then x i (k i) else t.pad :=
  (Can.look h g.toMoves).congr fun _ => by simp [Tape.look_tab]
end OAI.PowerSaving.RAM.Bench

namespace OAI
namespace PowerSaving.RAM
open Ty ReelKit ReelKit.Stroke
variable [σ : Scalar]

universe U V
namespace Bench
variable {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {q : Bench m κ}

variable {ν : Type U} {c : Bench m ι} {d : Bench m ν}
theorem PolyReads.res {P : ν → Prop} {f : ν → ι} (hf : d.PolyReads c f) : (d.onlyWhere P).PolyReads c fun k => f k.1 := (restricted d P).next hf
theorem Computes.ite {P : ι → Prop} [DecidablePred P] {t} {x y : ι → Cell t} (h : c.Decides P) (a : c.Computes t x) (b : c.Computes t y) :
    c.Computes t fun k => if P k then x k else y k := branchM h (pull (restricted _ _) a) (pull (restricted _ _) b)

end Bench
end PowerSaving.RAM
end OAI

namespace OAI.PowerSaving.AxisTensor
open RAM ReelKit PowBlock
namespace PowBlock
def less (i j:Nat):Nat:=if i<j then 1 else 0
def extra (i j:Nat):=less i j+less j i
def seats (i j:Nat):=1+less i j-less j i
theorem mass {u:Nat→Nat} {r:Nat} (bd:∀i<r,u i<r) (inv:∀i,u (u i)=i) :
    Bill.total (fun i=>seats i (u i)) r=r := by
  let f i:=seats i (u i)
  have e:Bill.total f r=Bill.total (fun i=>f (u i)) r:=by
    simpa only [ite_true,Bill.total] using (Ranges.lens (e:=(0:Nat)) (m:=fun x y:Nat=>x+y) (n:=r) (b:=r) f u u (fun _=>True)
      (fun i hi=>⟨bd i hi,trivial,inv i⟩) (fun i hi _=>⟨bd i hi,inv i⟩))
  have t:=Bill.add_total f (fun i=>f (u i)) r
  rw [←e,Bill.congr_total (b:=fun _=>2) (fun i _=>by
    unfold f seats less;rw [inv];split <;> split <;> omega),Bill.constant] at t
  change Bill.total f r=r
  omega

end PowBlock
end OAI.PowerSaving.AxisTensor

namespace OAI.PowerSaving.RAM.Bench
open Ty
noncomputable section
section
universe U
variable {scale:Nat→Nat}
structure Plan (scale:Nat→Nat) where
  volume : Nat → Nat
  order : Nat → Nat
  axisCost : Nat → Nat
  volume_bounds : ∀ n, 0 < n → 2*n ≤ volume n ∧ volume n < 4*n
namespace Plan
abbrev large (method : Plan scale) (n : Nat) := 2^method.order n ≤ n
def modulus (method : Plan scale) (n : Nat) :=
  if method.large n then (2*n)*method.volume n*2^method.order n else n
def budget (method : Plan scale) (n : Nat) := n + method.axisCost n
end Plan

variable {method : Plan scale}
theorem Plan.modulusBound (method : Plan scale) (n : Nat) (hn : 0<n) :
    0<method.modulus n ∧ method.modulus n<8*n^3 := by
  obtain ⟨l,u⟩:=method.volume_bounds n hn
  unfold modulus
  split
  · rename_i h
    have p:=mul_pos (show 0<2 by decide) hn
    refine ⟨mul_pos (mul_pos p (lt_of_lt_of_le p l)) (Nat.two_pow_pos _),?_⟩
    have a:=mul_le_mul_left (2*n*method.volume n) h
    have b:=Nat.mul_lt_mul_of_pos_left u (show 0<2*n*n from mul_pos p hn)
    rw [Nat.mul_right_comm (2*n) (method.volume n) n] at a
    apply Nat.lt_of_le_of_lt a
    rw [←Nat.mul_assoc _ 4 n,Nat.mul_right_comm _ n 4,Nat.mul_right_comm 2 n 4] at b
    simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,←Nat.mul_assoc] using b
  · exact ⟨hn,Nat.lt_of_le_of_lt (Nat.le_self_pow (by decide:3≠0) _)
      (by simpa using Nat.mul_lt_mul_of_pos_right (by decide:1<8) (Nat.pow_pos hn (n:=3)))⟩
variable [z:Scalar] {ι:Type U} {m:Bool} {b:Bench m ι} {s t:Ty} {n:ι→Nat}
abbrev MethodMoves (method : Plan scale) (b : Bench m ι) (n : ι→Nat) (t : Ty) (x : ι→Cell t) : Prop :=
  b.Moves (fun i=>method.budget (n i)) t x
namespace MethodMoves
variable {x y : ι→Cell t}
theorem of_moves {W} (h : b.Moves W t x) (g : Dom n W) : b.MethodMoves method n t x :=
  (h.weaken g).mono fun _=>le_add_right ..
end MethodMoves
abbrev Sizes := {n : Nat // 0<n}
abbrev entry : Sizes→Nat := Subtype.val
abbrev CostWitness:=Nat
def Plan.total (method : Plan scale) (a b : CostWitness) (N : Nat→Nat) (n : Nat) :=
  (a+1+b)*(method.budget (N n)+1)

def lengthOnly : Bench false Sizes := ⟨entry,w,entry⟩
theorem lengthOnly_word : lengthOnly.FreeWord entry := ⟨Can.id,Small.self _⟩
structure Plan.Preparation (method : Plan scale) : Prop where
  order : ∀ {N : Nat→Nat}, (lengthOnly.FreeWord fun i => N (entry i)) →
    (∀ i : Sizes, 0<N (entry i)) →
    lengthOnly.MethodMoves method (fun i => N (entry i)) w (fun i => method.modulus (N (entry i)))
  small : ∀ (N : Sizes→Nat), (∀ i, 0 < N i) → Small N fun i => method.budget (N i)
def convLen (n : Nat) := 2*n-1
end
variable [z:Scalar] {scale:Nat→Nat} {P:Plan scale}
abbrev Signal := Nat→z.A


abbrev Plan.Task (P:Plan scale) (m:Bool) (N L:Nat→Nat) {X:Type}
    (t:Ty) (cl:Paint) (x:Nat→X→t.Cell) (y:Nat→X→Signal) : Prop :=
  (Bench.mk (m:=m) (fun i:Sizes×X=>i.1.val) t (fun i=>x i.1.val i.2)).MethodMoves
    P (fun i=>N i.1.val) (a (c cl)) (fun i=>Tape.tab (L i.1.val) (y i.1.val i.2))
end
end OAI.PowerSaving.RAM.Bench

namespace OAI.PowerSaving.RAM.Bench
open AxisTensor Ty
noncomputable section
universe U
variable [z:Scalar] {ι:Type U} {m:Bool} {b:Bench m ι} {cl:Paint} {l:ι→Nat} {r:ι→Axes} {x:ι→Nat→z.A}
namespace AxisReels
theorem scatterView {t:Ty} {x:ι→Nat→Cell t} {N P : ι → Nat} {C : ι → Nat → Nat} (hn : b.FreeWord N) (hp : b.FreeWord P)
    (dst : (b.scan N).Now w fun e => C e.i e.j)
    (pick:(b.scan N).Now t fun e=>x e.i e.j) :
    b.Moves (fun i => P i + N i) (a t) fun i =>
      Tape.sow (P i) (N i) t.pad (fun j => (C i j, x i j)) := by
  exact (Can.sow (t := t) (v := fun i j => (C i j, x i j)) (uB := fun _ _ => 0)
    hp.toMoves hn.toMoves (dst.pair pick) hp.small hn.small).mono fun i => by rw [Bill.empty]; simp

end AxisReels
end
end OAI.PowerSaving.RAM.Bench
end
namespace OAI.PowerSaving.RAM
open Ty
universe U
theorem log_step (A j : Nat) : (A/2^j/2, A.log2 - (A/2^j).log2 + (if 1 < A/2^j then 1 else 0)) =
    (A/2^(j+1), A.log2 - (A/2^(j+1)).log2) := by
  have h : (A/2^j).log2≤A.log2 := by
    by_cases z : A/2^j=0
    · rw [z,log2_zero]; exact zero_le _
    exact (Nat.le_log2 (show A≠0 by intro t;rw [t,Nat.zero_div] at z;contradiction)).2
      (le_trans (Nat.log2_self_le z) (Nat.div_le_self _ _))
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  refine Prod.rEq rfl ?_
  dsimp only
  have d:=Nat.log2_def (A/2^j)
  change A.log2- _ + (if 2≤A/2^j then 1 else 0)=_
  split
  next p=>
    rw [ite_eq_left p] at d
    rw [d] at h ⊢
    rw [Nat.sub_add_eq,Nat.sub_add_cancel (Nat.le_sub_of_add_le (by rw [Nat.add_comm];exact h))]
  next p=>
    rw [ite_eq_right p] at d
    rw [d,Nat.div_eq_of_lt (Nat.lt_of_not_ge p),log2_zero];rfl

variable [Scalar] {ι : Type U} {m : Bool}
namespace Can
variable {s : Ty} {x : ι → Cell s} {B W A : ι → Nat}
theorem log2C (h : Can m B s w x A W) (hh : Small B A) (ha : Dom W A) : Can m B s w x (fun i => (A i).log2) W := by
  have hA := hh.reindex (During.i (n := A))
  exact weaken (congr (snd (loop (uB := fun _ _ => 0)
    (v := fun i j => (A i / 2^j, (A i).log2 - (A i / 2^j).log2)) h (congr (pair h (wc 0)) fun i => by simp)
    (congr (pair (wdiv (fst (snd second)) (wc 2) (hA.mono fun d => le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)))
      (wadd (snd (snd second)) (wlt (wc 1) (fst (snd second))) (hA.mono fun d =>
        le_trans (le_of_eq (congrArg Prod.snd (log_step (A d.i) d.j))) (le_trans (sub_le _ _) (Nat.log2_le_self _)))))
      fun d => log_step (A d.i) d.j) hh)) fun i => by
        simp [Nat.div_eq_of_lt (Nat.lt_pow_self (by decide : 1 < 2) : A i < 2 ^ A i),log2_zero])
    ((((Dom.self W).add (Dom.self W)).add ha).trans (Dom.of_le fun i => by rw [Bill.empty];exact le_refl _))
end Can
namespace Bench
variable {b:Bench m ι} {n S:ι→Nat}
theorem polySweep {t:Ty} (h:b.PolyWord n) (f:ι→Nat→Cell t)
    (g:b.Computes t fun i=>f i 0)
    (k:∀{C:Bench m (During n)}, C.PolyReads b During.i → C.PolyWord During.j →
      C.Now t (fun d=>f d.i d.j) → C.Computes t fun d=>f d.i (d.j+1)) :
    b.Computes t fun i=>f i (n i) :=
  loop h f g (k (PolyReads.climbs b n f) (climbIndex h f) (tokenNow b n f))
theorem WordIn.logarithm (h : b.WordIn S n) (g : Small S n) : b.WordIn S fun i => (n i).log2 :=
  h.lin g (fun _ a => Can.log2C a h.small) (h.small.mono fun _ => Nat.log2_le_self _)
theorem FreeWord.logarithmM (h : b.FreeWord n) : b.Moves n w fun i => (n i).log2 :=
  Can.log2C (h.toMoves.anyCost (V := n)) h.small (Dom.self n)
end Bench
end OAI.PowerSaving.RAM
namespace OAI.PowerSaving.RAM.Bill
theorem append_total (f:Nat→Nat) (a b:Nat) :
    total f (a+b)=total f a+total (fun j=>f (a+j)) b := Ranges.cat f a b
end OAI.PowerSaving.RAM.Bill
namespace OAI.PowerSaving.RAM.SumRing
export Lean.Grind.Semiring (add_assoc add_comm add_zero mul_assoc zero_mul mul_zero one_mul mul_one
  left_distrib right_distrib pow_zero pow_succ pow_add pow_one pow_two one_pow
  ofNat_eq_natCast natCast_zero natCast_one natCast_succ natCast_mul natCast_add natCast_pow)
export Lean.Grind.CommSemiring (mul_comm mul_left_comm mul_pow)
export Lean.Grind.Ring (sub_eq_add_neg neg_mul mul_neg neg_add_cancel)
export Lean.Grind.Field (inv_mul_cancel mul_inv_cancel div_eq_mul_inv zero_ne_one inv_mul inv_one inv_inv inv_zero inv_eq_zero_iff)
attribute [scoped instance] Lean.Grind.Semiring.natCast
section
variable {A:Type} [Lean.Grind.Ring A]
theorem plus_zero (x:A):0+x=x:=(add_comm ..).trans (add_zero _)
theorem rotate (a b c d:A):a+b+(c+d)=a+c+(b+d):=by
  rw [add_assoc,←add_assoc b,add_comm b c,add_assoc c,←add_assoc]
section
open Lean.Grind.AddCommGroup
theorem minus_plus (x y:A):x-y+y=x:=sub_add_cancel
theorem apart {x y z:A} (h:x+y=z):x=z-y:=(sub_eq_iff.mpr h.symm).symm
theorem subnull {x y:A} (h:x-y=0):x=y:=sub_eq_zero_iff.mp h
theorem diagonal (x:A): x-x=0:=sub_self _
theorem opp (x:A): - -x=x:=neg_neg _
theorem neg_plus (x y:A): -(x+y)= -x+ -y:=neg_add ..
theorem oppminus (x y:A): -(x-y)=y-x:=neg_sub ..
end
theorem spread (a b c d:A):(a+b)-(c+d)=a-c+(b-d):=by
  symm;apply apart;rw [rotate,minus_plus,minus_plus]
theorem reverse_eq {x y z:A} (h:x-y=z):x=y+z:=by rw [←h,add_comm y,minus_plus]
theorem minusminus (x y:A):x-(x-y)=y:=by
  rw [sub_eq_add_neg,oppminus,add_comm,minus_plus]
theorem mminus (a b c:A):a*(b-c)=a*b-a*c:=by
  rw [sub_eq_add_neg,left_distrib,mul_neg,sub_eq_add_neg]
theorem two_add : (2:A)=1+1:=Lean.Grind.Semiring.ofNat_succ 1
theorem twomul (x:A): 2*x=x+x:=by rw [two_add,right_distrib,one_mul]
theorem zero_sub (x:A) : 0-x= -x := by rw [sub_eq_add_neg,plus_zero]
theorem add_cut (x y z:A):(x+z)-(y+z)=x-y:=by
  symm;apply apart;rw [←add_assoc,minus_plus]
end
variable {A:Type} [Lean.Grind.Field A]
theorem cancel {x y z:A} (h:z≠0) (e:z*x=z*y):x=y:=by
  rw [←one_mul x,←inv_mul_cancel h,mul_assoc,e,←mul_assoc,inv_mul_cancel h,one_mul]
theorem nonz {x y:A} (h:x≠0) (k:y≠0):x*y≠0 := fun e=>k (cancel h (e.trans (mul_zero _).symm))
end OAI.PowerSaving.RAM.SumRing
namespace OAI.PowerSaving.RAM.SumRing
private theorem alc {A:Type} [Lean.Grind.Ring A] (a b c:A):a+(b+c)=b+(a+c):=by
  rw [←add_assoc,add_comm a b,add_assoc]
theorem xlc (a b c:Nat):a^^^(b^^^c)=b^^^(a^^^c):=by
  rw [←Nat.xor_assoc,Nat.xor_comm a b,Nat.xor_assoc]
theorem xcancel (a b:Nat):a^^^(a^^^b)=b:=by
  rw [←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
macro "ac0" : tactic =>
  `(tactic| simp only [add_assoc,add_comm,alc,plus_zero,add_zero,mul_assoc,mul_comm,mul_left_comm,mul_one,one_mul,
    Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero,
    Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_one,Nat.one_mul,
    Nat.xor_assoc,xlc,Nat.xor_comm,xcancel,Nat.xor_self,Nat.zero_xor,Nat.xor_zero])
end OAI.PowerSaving.RAM.SumRing
open OAI.PowerSaving.RAM.SumRing
namespace Pro9.B10.Sparse
variable {F : Type} [Lean.Grind.Field F]

def root (L i : Nat) : F := Nat.cast L - 1 - 2*Nat.cast i
def gain (L i : Nat) (s : F) := (s + (2*Nat.cast i+1-Nat.cast L)) / (Nat.cast i+1)
def term (L : Nat) (s : F) : Nat → F
  | 0 => 1
  | j+1 => gain L j s * term L s j

def residue (L : Nat) (s : F) := term L s L
private abbrev t (L i j : Nat) : F := term L (root L i) j
theorem gain_num (A i j:F):A-1-2*i+(2*j+1-A)=2*(j-i):=by
  calc
    _ = ((A-1)+(2*j+1))-(2*i+A) := (spread (A-1) (2*j+1) (2*i) A).symm
    _ = _ := by
      rw [add_comm (2*j) 1,←add_assoc,minus_plus,add_comm A (2*j),add_cut,mminus]
private theorem vanish {L i j : Nat} (h:i<j) : (t L i j:F) = 0 := by
  induction j with
  | zero =>exact False.elim (Nat.not_lt_zero _ h)
  | succ j ih =>
    rw [t,term,gain,root,gain_num]
    by_cases q:i=j
    · subst i;rw [diagonal,mul_zero,div_eq_mul_inv,zero_mul,zero_mul]
    · have z:=ih (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) q)
      unfold t root at z;rw [z,mul_zero]

variable (nz : ∀ j:Nat, (Nat.cast j:F)+1 ≠ 0)
include nz
omit nz in
theorem residue_at {L i : Nat} (h:i<L) : (residue L (root L i):F) = 0 := vanish h

theorem clean {L : Nat} {s : F} (h:∀i<L,s≠root L i) : residue L s≠0 := by
  have v (j:Nat) (p:j≤L) : term L s j≠0 := by
    induction j with
    | zero => rw [term]; exact Ne.symm zero_ne_one
    | succ j ih =>
      have h0:=h j p
      have g:=gain_num (Nat.cast L:F) (Nat.cast j) (Nat.cast j)
      rw [diagonal,mul_zero] at g
      have v:s+(2*Nat.cast j+1-Nat.cast L)≠0:=fun q=>h0 ((apart q).trans (apart g).symm)
      have w:(Nat.cast j+1:F)⁻¹≠0:=by
        intro q;have e:=inv_mul_cancel (nz j);rw [q,zero_mul] at e;exact zero_ne_one e
      rw [term,gain,div_eq_mul_inv]
      exact nonz (nonz v w) (ih (le_of_lt p))
  exact v L (le_refl _)
end Pro9.B10.Sparse

namespace OAI.PowerSaving.RAM
class Venue where
  K : Type
  law : Lean.Grind.Field K
attribute [reducible] Venue.K Venue.law
attribute [instance] Venue.law
variable [F:Venue]
@[reducible] instance (priority := low) fieldScalar : Scalar :=
  ⟨F.K,0,1,(·+·),(·-·),(·*·),Inv.inv⟩

namespace Venue
abbrev P (f:Nat→F.K) (n:Nat) : F.K := Ranges.prod f n
theorem unit (f:Nat→F.K) : P f 0=1 := rfl
theorem times (f:Nat→F.K) (n:Nat) : P f (n+1)=P f n * f n := rfl
end Venue

namespace Venue
class Char0 : Prop where
  inj : ∀ {a b:Nat}, (Nat.cast a:F.K)=Nat.cast b → a=b
variable [Char0]
theorem cast_inj {a b:Nat} : (Nat.cast a:F.K)=Nat.cast b ↔ a=b :=
  ⟨Char0.inj, congrArg _⟩
theorem cast_nz {n:Nat} : (Nat.cast n:F.K)≠0 ↔ n≠0 := by
  rw [←show (Nat.cast 0:F.K)=0 from natCast_zero]
  exact not_congr cast_inj
theorem den (j:Nat) : (Nat.cast j:F.K)+1≠0 := by
  rw [←show (Nat.cast (j+1):F.K)=Nat.cast j+1 from natCast_succ j]
  exact cast_nz.2 (Nat.succ_ne_zero j)
end Venue
theorem SumRing.two_ne_zero [Venue.Char0] : (2:F.K)≠0:=by
  rw [ofNat_eq_natCast 2];exact Venue.cast_nz.2 (by decide : 2≠0)

open Ty
variable {ι:Type _} {m:Bool} {B W:ι→Nat} {s:Ty} {x:ι→Cell s} {cl:Paint} {f:ι→F.K}
theorem PolyCan.neg (h:PolyCan m B W s (c cl) x f) :
    PolyCan m B W s (c cl) x (fun i=> -f i) :=
  (Can.sub .zero h).congr fun _=>zero_sub _
theorem Can.neg (h:Can m B s (c cl) x f W) : Can m B s (c cl) x (fun i=> -f i) W :=
  (Can.sub .zero h).congr fun _=>zero_sub _
theorem Can.natC (n:Nat) : Can m B s sc x (fun _=>(Nat.cast n:F.K)) W := by
  induction n with
  | zero => exact zero.congr fun _=>(natCast_zero (α:=F.K)).symm
  | succ n ih => exact (add ih one).congr fun _=>(natCast_succ n).symm
namespace Bench
theorem Computes.cast {c:Bench m ι} {N:ι→Nat} (h:c.PolyWord N) : c.Computes sc fun i=>(Nat.cast (N i):F.K) :=
  polySweep (t:=sc) h (fun _ j=>(Nat.cast j:F.K)) (Can.zero.congr fun _=>natCast_zero.symm)
    fun _ _ a=>((a.toPoly _).add Can.one).congr fun _=>(natCast_succ _).symm
theorem FreeWord.numeralM {b:Bench m ι} {n:ι→Nat} (h:b.FreeWord n) :
    b.Moves n sc fun i=>(Nat.cast (n i):F.K) := by
  refine sweep (t:=sc) h (fun _ j=>(Nat.cast j:F.K))
    (Can.zero.congr fun _=>(natCast_zero (α:=F.K)).symm) ?_
  intro _ _ _ _ v
  exact (v.add Can.one).congr fun d=>(natCast_succ d.j).symm
end Bench
end OAI.PowerSaving.RAM

namespace OAI.PowerSaving.RAM.Venue
section
variable {R:Type} [Lean.Grind.Ring R]
def S {X:Type} [OfNat X 0] [Add X] (f:Nat→X) (n:Nat) := Ranges.fold 0 (·+·) f n
instance : Ranges.Law (0:R) (·+·):=⟨add_zero,add_assoc,add_comm⟩
instance {X:Type} [Lean.Grind.CommRing X] : Ranges.Law (1:X) (·*·):=⟨mul_one,mul_assoc,mul_comm⟩
theorem start (f:Nat→R) : S f 0=0 := rfl
theorem next (f:Nat→R) (n:Nat) : S f (n+1)=S f n + f n := rfl
theorem cat (f:Nat→R) (n k:Nat) :
    S f (n+k)=S f n + S (fun j=>f (n+j)) k := Ranges.cat f n k
theorem blocks (f:Nat→R) (a b:Nat) :
    S f (a*b)=S (fun i=>S (fun j=>f (i*b+j)) b) a := Ranges.blocks f a b
theorem _root_.Pro8.Hinge.liftS [F:Venue] (f:Nat→Nat) (n:Nat):
    (Nat.cast (Bill.total f n):F.K)=S (fun i=>(Nat.cast (f i):F.K)) n :=
  Ranges.push (fun x:Nat=>(Nat.cast x:F.K)) natCast_zero natCast_add f n
theorem S_congr {n:Nat} {f g:Nat→R} (e:∀i<n,f i=g i) : S f n=S g n := Ranges.congr e
theorem S_zero (n:Nat) : S (fun _=>(0:R)) n=0 := Ranges.empty n
theorem S_add (f g:Nat→R) (n:Nat) : S (fun i=>f i+g i) n=S f n+S g n := Ranges.merge f g n
theorem S_mul (f:Nat→R) (n:Nat) (c:R) : S f n*c=S (fun i=>f i*c) n := Ranges.push (·*c) (zero_mul _) (fun _ _=>right_distrib ..) f n
theorem S_lmul (c:R) (f:Nat→R) (n:Nat) : c*S f n=S (fun i=>c*f i) n := Ranges.push (c*·) (mul_zero _) (fun _ _=>left_distrib ..) f n
theorem S_comm (f:Nat→Nat→R) (n m:Nat) :
    S (fun i=>S (f i) m) n=S (fun j=>S (fun i=>f i j) n) m := Ranges.flip f n m
theorem S_delta (f:Nat→R) (k n:Nat) :
    S (fun j=>if j=k then f j else 0) n=if k<n then f k else 0 := Ranges.delta f k n
theorem S_antidiag (f:Nat→R)(r j n:Nat):
    S (fun s=>if r+s=j then f s else 0) n=if r≤j ∧ j-r<n then f (j-r) else 0:=by
  by_cases h:r≤j
  · have e (s:Nat):r+s=j ↔ s=j-r:=by omega
    simp only [h,true_and,e,S_delta]
  have e (s:Nat):r+s≠j:=by omega
  simp [e,h,S_zero]
theorem S_pick {f:Nat→R} {k n:Nat} (h:k<n) (p:∀j<n,j≠k→f j=0) : S f n=f k := Ranges.pick h p
theorem S_sub (a b:Nat→R) (n:Nat) : S (fun j=>a j-b j) n = S a n-S b n := by
  induction n with
  | zero=>rw [start,start,start,diagonal]
  | succ n ih=>rw [next,next,next,ih,spread]
theorem S_null {n:Nat} {f:Nat→R} (h:∀i<n,f i=0):S f n=0:=(S_congr h).trans (S_zero _)
end
variable [F:Venue]
theorem P_congr {n:Nat} {f g:Nat→F.K} (e:∀i<n,f i=g i) : P f n=P g n := Ranges.congr e
theorem P_front (f:Nat→F.K) (n:Nat) : P f (n+1)=f 0*P (fun i=>f (i+1)) n := by
  induction n with
  | zero => rw [times,unit,unit,one_mul,mul_one]
  | succ n ih => rw [times,ih,times,mul_assoc]
theorem P_one (n:Nat) : P (fun _=>1) n = 1 := Ranges.empty n
theorem P_mul (f g:Nat→F.K) (n:Nat) : P (fun i=>f i*g i) n=P f n*P g n := Ranges.merge f g n
theorem P_nz {f:Nat→F.K} {n:Nat} (e:∀i<n,f i≠0) : P f n≠0 := by
  induction n with
  | zero => rw [unit];exact Ne.symm zero_ne_one
  | succ n ih =>
    rw [times]
    exact nonz (ih fun i h=>e i (lt_succ_of_lt h)) (e n (Nat.lt_succ_self _))
end OAI.PowerSaving.RAM.Venue
section
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Venue
variable [F:Venue]
namespace Pro8.Shear
def chi (f x y:Nat) : F.K := P (fun i=>if x.testBit i && y.testBit i then -1 else 1) f
theorem chi_swap (f x y:Nat) : chi f x y=chi f y x :=
  P_congr fun _ _=>by rw [Bool.and_comm]
end Pro8.Shear
namespace Pro8.Slab
open Shear
theorem chi_trunc (n x y:Nat) : chi n (x%2^n) y=chi n x y := by
  refine P_congr fun i hi=>?_
  simp [Nat.testBit_mod_two_pow,hi]
theorem chi_div (n r x y:Nat) :
    chi (n+r) x y=chi n x y*chi r (x/2^n) (y/2^n) := by
  induction r with
  | zero=>simp only [Nat.add_zero,chi,unit,mul_one]
  | succ r ih=>
    unfold chi at *
    rw [←Nat.add_assoc,times,ih,times,mul_assoc]
    simp only [Nat.testBit_div_two_pow,Nat.add_comm n]
end Pro8.Slab
end
namespace OAI.PowerSaving
open RAM RAM.Venue ReelKit
variable [F:Venue]
abbrev Line := Nat→F.K
def WHT.walshLine (k:Nat) (x:Line) : Line := fun j=>
  S (fun l=>P (fun t=>if j.testBit t && l.testBit t then (-1:F.K) else 1) k*x l) (2^k)
theorem Spectral.invPower (x:F.K) (n:Nat) : x⁻¹^n=(x^n)⁻¹ := by
  induction n with
  | zero => rw [pow_zero,pow_zero,inv_one]
  | succ n ih => rw [pow_succ,pow_succ,ih,inv_mul]
namespace AxisTensor
abbrev IdxMat := Nat→Nat→F.K
def idxApply (n:Nat) (A:IdxMat) (x:Line) : Line :=
  fun i=>S (fun j=>A i j*x j) n
abbrev blockRippleMat : Nat→IdxMat:=Pro8.Shear.chi
def blockRipple (k:Nat) (x:Line) : Line := idxApply (2^k) (blockRippleMat k) x
end AxisTensor

end OAI.PowerSaving

namespace OAI.PowerSaving.RAM.Venue
variable {R:Type} [Lean.Grind.Ring R]
theorem S_lens (f:Nat→R) (p q:Nat→Nat) (test:Nat→Prop) [DecidablePred test] {n m:Nat}
    (left:∀k<m,p k<n ∧ test (p k) ∧ q (p k)=k)
    (right:∀j<n,test j→q j<m ∧ p (q j)=j) :
    S (fun j=>if test j then f j else 0) n=S (fun k=>f (p k)) m := Ranges.lens f p q test left right
theorem S_prefix (f:Nat→R){m n:Nat}(h:m≤n):S (fun j=>if j<m then f j else 0) n=S f m:=
  S_lens f id id (·<m) (fun _ a=>⟨lt_of_lt_of_le a h,a,rfl⟩) (fun _ _ a=>⟨a,rfl⟩)
end OAI.PowerSaving.RAM.Venue
namespace OAI.PowerSaving
open RAM Venue ReelKit
variable [F:Venue]
namespace AxisTensor
open PowBlock
def idxOne : IdxMat := fun i j=>if j=i then 1 else 0
def axisKron (r : Axes) (X : Nat → IdxMat) : Nat → IdxMat
  | 0 => fun _ _ => 1
  | j+1 => fun i k => axisKron r X j (i/r j) (k/r j) * X j (i%r j) (k%r j)

end AxisTensor
end OAI.PowerSaving
namespace OAI.PowerSaving.AxisTensor
open RAM Venue ReelKit Stroke Reel PowBlock
variable [F:Venue]
attribute [local simp] one_mul zero_mul mul_zero mul_one add_zero
attribute [local simp] plus_zero

theorem idxApply_congr {n:Nat} (A:IdxMat) {x y:Line} (e:∀j<n,x j=y j) (i:Nat) :
    idxApply n A x i=idxApply n A y i := S_congr fun j hj=>by rw [e j hj]
theorem idxApply_idxOne {n i:Nat} (x:Line) (hi:i<n) : idxApply n idxOne x i=x i := by
  refine Eq.trans ?_ ((S_delta x i n).trans (ite_eq_left hi))
  exact S_congr fun j _=>by unfold idxOne;split <;> simp_all
theorem axisKron_idxOne {r : Axes} {l : Nat} (h : Splits r l) :
    ∀ i < extent r l, ∀ k < extent r l, axisKron r (fun _ => idxOne) l i k = idxOne i k := by
  induction l with
  | zero =>
    intro i hi k hk
    simp [extent] at hi hk;subst i;subst k;simp [axisKron,idxOne]
  | succ l ih =>
    intro i hi k hk
    simp only [axisKron]
    rw [ih (h.cut l.le_succ) _ (h.div_lt hi) _ (h.div_lt hk)]
    simp only [idxOne]
    have e : (k / r l = i / r l ∧ k % r l = i % r l) ↔ k=i :=
      ⟨fun ⟨a,b⟩ => by rw [← Nat.div_add_mod k (r l),← Nat.div_add_mod i (r l),a,b], by rintro rfl; simp⟩
    by_cases a:k / r l = i / r l <;> simp [←e,a]

theorem axisKron_apply_join (s : Axes) (X : Nat→IdxMat) (l : Nat)
    (x : Line) {a b : Nat} (hb : b<s l) :
    idxApply (extent s (l+1)) (axisKron s X (l+1)) x (a*s l+b) =
      idxApply (extent s l) (axisKron s X l)
        (fun k => idxApply (s l) (X l) (fun j => x (k*s l+j)) b) a := by
  simp only [idxApply,extent]
  rw [blocks]
  refine S_congr fun k hk => ?_
  rw [S_lmul]
  refine S_congr fun j hj => ?_
  have hj' := hj
  simp only [axisKron,DigitArith.div_join hb,DigitArith.mod_join hb,
    DigitArith.div_join hj',DigitArith.mod_join hj']
  exact mul_assoc ..
end OAI.PowerSaving.AxisTensor
namespace OAI.PowerSaving.AxisTensor
open RAM Venue
def shiftedAxes (s : Axes) (a : Nat) : Axes := fun j => s (a+j)
theorem extent_append (s : Axes) (a : Nat) :
    ∀ b, extent s (a+b)=extent s a*extent (shiftedAxes s a) b
  | 0 => by simp [extent]
  | b+1 => by
    rw [←Nat.add_assoc a b 1,extent,extent,extent_append s a b]
    simp only [shiftedAxes]
    exact Nat.mul_assoc ..
theorem axisKron_split [F:Venue] (s:Axes) (X:Nat→IdxMat) (a b i j:Nat) :
    let e:=extent (shiftedAxes s a) b
    axisKron s X (a+b) i j=axisKron s X a (i/e) (j/e) *
      axisKron (shiftedAxes s a) (fun k=>X (a+k)) b (i%e) (j%e) := by
  induction b generalizing i j with
  | zero => simp [extent,axisKron,mul_one]
  | succ b ih =>
    dsimp only
    rw [←Nat.add_assoc a b 1]
    simp only [axisKron]
    rw [ih]
    simp only [extent,shiftedAxes,Nat.div_div_eq_div_mul,mul_assoc]
    rw [Nat.mul_comm (extent (shiftedAxes s a) b) (s (a+b))]
    simp only [Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod]
end OAI.PowerSaving.AxisTensor

namespace Pro9.B10.Sparse
open OAI.PowerSaving.RAM Venue
variable [F:Venue]
def predict (L:Nat) (s:F.K) := S (term L s) L
end Pro9.B10.Sparse

namespace OAI.PowerSaving.RAM
variable [F:Venue]
scoped instance : Std.Associative (fun (x y:F.K)=>x*y) := ⟨mul_assoc⟩
scoped instance : Std.Commutative (fun (x y:F.K)=>x*y) := ⟨mul_comm⟩
scoped instance : Std.Associative (fun (x y:F.K)=>x+y) := ⟨add_assoc⟩
scoped instance : Std.Commutative (fun (x y:F.K)=>x+y) := ⟨add_comm⟩
end OAI.PowerSaving.RAM
namespace OAI.PowerSaving.AxisTensor
open RAM Venue ReelKit Stroke Reel PowBlock
variable [F:Venue]
def sample (s t:PowBlock) (x:Line) :=
  blockRipple t.height (fun k=>x (t.row k)) s.seat

end OAI.PowerSaving.AxisTensor

namespace OAI.PowerSaving.RAM.SumRing
export Venue (S S_mul S_lmul S_add S_congr S_sub S_null S_pick S_comm)
end OAI.PowerSaving.RAM.SumRing
end


section
open Nat (add_le_add_right le_log2 le_succ le_succ_of_le le_trans log2_self_le lt_of_le_of_lt
  mul_le_mul mul_le_mul_left mul_le_mul_right mul_pos pow_le_pow_left pow_le_pow_right pow_two
  succ_pos two_mul two_pow_pos)
namespace Nat
@[reducible] def R118Apart (k n : Nat) : Prop := gcd k n = 1
theorem r118Apart_one_right (n : Nat) : n.R118Apart 1 := gcd_one_right n
namespace R118Apart
variable {k m n : Nat}
theorem symm (h : k.R118Apart n) : n.R118Apart k := (gcd_comm n k).trans h
theorem pow_left (p : Nat) (h : k.R118Apart n) : (k^p).R118Apart n := gcd_pow_left_of_gcd_eq_one h
theorem mul_right (h : k.R118Apart m) (g : k.R118Apart n) : k.R118Apart (m*n) :=
  (gcd_mul_right_right_of_gcd_eq_one h).trans g
theorem coprime_dvd_right (h : k.R118Apart m) (q : n∣m) : k.R118Apart n := by
  apply eq_one_of_dvd_one
  simpa only [show gcd k m=1 from h] using gcd_dvd_gcd_of_dvd_right k q
theorem dvd_of_dvd_mul_right (h : k.R118Apart n) (q : k∣m*n) : k∣m := by
  simpa only [show gcd k n=1 from h,Nat.mul_one] using (dvd_mul_gcd_iff_dvd_mul.mpr q)
end R118Apart
end Nat
namespace OAI.PowerSaving.Modulus
def OddPrime (p:Nat) := 2<p ∧ ¬∃ j:Fin p,1<j.val ∧ p%j.val=0
instance (p:Nat) : Decidable (OddPrime p) := inferInstanceAs (Decidable (_∧_))
def LargePrime (B p : Nat) := B ≤ p ∧ OddPrime p

instance (B p : Nat) : Decidable (LargePrime B p) := inferInstanceAs (Decidable (_ ∧ _))

open Nat (succ_pos succ_add mul_pos pow_add le_trans mul_le_mul_left mul_le_mul_right mul_assoc
  mul_comm mul_le_mul le_refl le_of_dvd dvd_trans le_of_lt one_dvd pow_succ not_lt_of_ge
  dvd_mul_right dvd_mul_left)
def spanBin (a b:Nat):=(a+b+1)*C a b
theorem spanStep (a b:Nat) : (a+1)*spanBin (a+1) b=(a+b+2)*spanBin a b ∧
    (b+1)*spanBin a (b+1)=(a+b+2)*spanBin a b := by
  have := stepBin a b
  unfold spanBin
  rw [Nat.add_right_comm a 1 b,Nat.mul_left_comm (a+1),this.1,Nat.mul_left_comm (b+1),this.2]
  exact ⟨rfl,rfl⟩

theorem spanDiv {N L:Nat} (m:∀d:Nat,0<d→d≤N→d∣L) (a b:Nat) (hab:a+b+1≤N) :
    spanBin a b ∣ L := by
    induction b generalizing a with
    | zero =>
      cases a <;> simp [spanBin,C]
      exact m _ (succ_pos _) hab
    | succ b ih =>
      have h₁ := Nat.mul_dvd_mul_left (a+1) (ih (a+1) (by rw [succ_add]; exact hab))
      rw [(spanStep a b).1] at h₁
      apply (Nat.mul_dvd_mul_iff_left (succ_pos b)).mp
      rw [(spanStep a b).2, Nat.dvd_add_iff_right h₁, ←Nat.add_mul,succ_add]
      exact Nat.mul_dvd_mul_left _ (ih a (Nat.le_of_succ_le hab))
theorem multiple {n L:Nat} (h:0<L) (m:∀d:Nat,0<d→d≤2*n+1→d∣L) : 2^(2*n)≤L := by
  have lower (j:Nat) : 2^(2*j)≤spanBin j j := by
    induction j with
    | zero => simp [spanBin,C]
    | succ j ih =>
      have grow {a x y:Nat} (h:(j+1)*y=a*x) (e:j+j+2≤a) : x*2≤y := by
        apply Nat.le_of_mul_le_mul_left _ (succ_pos j)
        rw [h,mul_comm x,←mul_assoc,mul_comm _ 2,two_mul,succ_add]
        exact mul_le_mul_right _ e
      rw [Nat.mul_succ 2,pow_succ,pow_succ]
      exact le_trans (mul_le_mul_right _ (le_trans (mul_le_mul_right _ ih)
        (grow (spanStep j j).1 (le_refl _)))) (grow (spanStep (j+1) j).2 (by rw [succ_add];exact le_succ _))
  exact le_trans (lower n) (le_of_dvd h (spanDiv m n n (by rw [two_mul];exact le_refl _)))
namespace Supply
def Bare (p:Nat):=1<p ∧ ¬∃j:Fin p,1<j.val ∧ p%j.val=0
theorem cop {p x:Nat} (h:Bare p) (g:¬p∣x) : p.R118Apart x := by
  have hp:0<p:=le_of_lt h.1
  have u:=Nat.gcd_dvd_left p x
  have t:=Nat.lt_of_le_of_ne (le_of_dvd hp u) fun q=>g (q▸Nat.gcd_dvd_right p x)
  exact Nat.le_antisymm (Nat.le_of_not_gt fun e=>h.2 ⟨⟨_,t⟩,e,Nat.mod_eq_zero_of_dvd u⟩)
    (Nat.gcd_pos_of_pos_left _ hp)

theorem hill (a b:Nat) : 0<C a b ∧ C a b≤2^(a+b-1) := by
  induction a generalizing b with
  | zero => rw [C];exact ⟨by decide,two_pow_pos _⟩
  | succ a ih =>
    induction b with
    | zero => rw [C];exact ⟨by decide,two_pow_pos _⟩
    | succ b j =>
      rw [C,succ_add] at *
      have h:=ih (b+1)
      change 0<_ ∧ _≤2^(a+b+1)
      rw [pow_succ,Nat.mul_two]
      exact ⟨Nat.add_pos_left j.1 _,Nat.add_le_add j.2 h.2⟩

theorem window (a j u:Nat) :
    spanBin a j*C (a+j+1) u=C a (j+u+1)*spanBin j u := by
  induction u with
  | zero =>
    have t (n):C n 0=1:=by cases n <;> rw [C]
    simp only [spanBin,t,Nat.mul_one,Nat.add_zero]
    rw [mul_comm (C _ _),(stepBin ..).2]
  | succ u ih =>
    apply Nat.eq_of_mul_eq_mul_left (succ_pos u)
    rw [Nat.mul_left_comm,(stepBin ..).2,←mul_assoc,mul_comm (spanBin _ _),mul_assoc,ih,
      Nat.mul_left_comm (u+1),(spanStep ..).2,Nat.mul_left_comm (C _ _),←mul_assoc (j+u+2),
      ←Nat.add_assoc j u 1,(stepBin a (j+u+1)).2,mul_assoc (a+(j+u+1)+1)]
    rw [Nat.add_right_comm (a+j) 1 u,Nat.add_assoc a j u,Nat.add_assoc a (j+u) 1]

theorem census (k:Nat) : ∃A,0<A ∧ A≤2^(2*k) ∧ ∀p,0<p→p≤k→p∣A := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases t:k<2
    · exact ⟨1,by decide,two_pow_pos _,fun p e f=>by rw [show p=1 by omega];exact one_dvd _⟩
    let a:=(k+1)/2
    let b:=k-a
    have ⟨ha,hb,hc⟩ : a<k ∧ b≤a ∧ 2*a+(a+b-1)≤2*k:=by unfold b a; omega
    obtain ⟨x,h,u,w⟩:=ih a ha
    obtain ⟨l,r⟩:=hill a b
    refine ⟨x*C a b,mul_pos h l,le_trans (mul_le_mul u r) ?_,?_⟩
    · rw [←pow_add];exact pow_le_pow_right (by decide) hc
    intro p e hp
    by_cases v:p≤a
    · exact dvd_trans (w _ e v) (dvd_mul_right ..)
    let j:=p-a-1
    let u:=b-(j+1)
    have s:a+j+1=p:=by unfold j;omega
    have t:j+u+1=b:=by
      rw [Nat.add_right_comm]
      refine Nat.add_sub_of_le (Nat.le_sub_of_add_le' ?_)
      rwa [←Nat.add_assoc,s]
    apply dvd_trans _ (Nat.mul_dvd_mul_right (spanDiv w j u (t ▸ hb)) (C a b))
    rw [mul_comm,←t,←window,spanBin,s,mul_assoc]
    exact dvd_mul_right ..

theorem bare_of {x q:Nat} (v:1<x) (u:x<(q+1)*(q+1))
    (bound:∀p,1<p→p∣x→q<p) : Bare x := by
  refine ⟨v,?_⟩
  rintro ⟨⟨p,hp⟩,s,m⟩
  change p<x at hp
  obtain ⟨a,z⟩:=Nat.dvd_of_mod_eq_zero m
  change x=p*a at z
  have r:1<a:=Nat.lt_of_mul_lt_mul_left (by rw [Nat.mul_one,←z];exact hp)
  exact not_lt_of_ge (le_trans (mul_le_mul (bound p s ⟨a,z⟩)
    (bound a r ⟨p,by rw [mul_comm];exact z⟩)) (Nat.le_of_eq z.symm)) u

theorem dense {k B Z:Nat} (hk:100≤k) (hb:B≤k) (hZ:0<Z)
    (dZ:∀p<4*k+1,LargePrime B p→p∣Z) : 2^k<Z := by
  let q:=(4*k).sqrt
  have q1:q*q≤4*k:=Native2Sqrt.sqrt_le _
  have q2:4*k<(q+1)*(q+1):=Native2Sqrt.lt_succ_sqrt _
  have q3:20≤q:=Nat.le_of_not_gt fun h=>not_lt_of_ge
    (le_trans (mul_le_mul h h) (mul_le_mul_left 4 hk)) q2
  obtain ⟨A,hA,bA,dA⟩:=census k
  obtain ⟨G,hG,bG,dG⟩:=census q
  have lift {n L:Nat} (s:k≤n) (e:n≤2*k) (z:Z∣L) (cover:∀d,0<d→d≤n→d∣L) :
      ∀d,0<d→d≤2*n→d∣L*G := by
    intro d h u
    by_cases l:d≤n
    · exact dvd_trans (cover d h l) (dvd_mul_right ..)
    by_cases small:∃p,1<p ∧ p∣d ∧ p≤q
    · obtain ⟨p,t,⟨r,rfl⟩,y⟩:=small
      rw [mul_comm p]
      exact Nat.mul_dvd_mul (cover r (Nat.pos_of_mul_pos_left h)
        (Nat.le_of_mul_le_mul_left (le_trans (mul_le_mul_right r t) u) (by decide))) (dG p (by omega) y)
    have v:=bare_of (by omega:1<d) (lt_of_le_of_lt (by omega) q2)
      (fun p t x=>Nat.lt_of_not_ge fun y=>small ⟨p,t,x,y⟩)
    exact dvd_trans (dZ d (by omega) ⟨by omega,by omega,v.2⟩) (dvd_trans z (dvd_mul_right ..))
  have first:=lift (n:=k) (le_refl _) (by omega) (dvd_mul_left Z A)
    (fun d h u=>dvd_trans (dA d h u) (dvd_mul_right ..))
  have second:=lift (by omega) (le_refl (2*k)) (dvd_trans (dvd_mul_left Z A) (dvd_mul_right ..)) first
  have lo:=multiple (n:=2*k-1) (mul_pos (mul_pos (mul_pos hA hZ) hG) hG)
    (fun d h e=>second d h (by omega))
  apply Nat.lt_of_not_ge;intro h
  have a:=le_trans lo (mul_le_mul (mul_le_mul (mul_le_mul bA h) bG) bG)
  rw [←pow_add,←pow_add,←pow_add,Nat.pow_le_pow_iff_right (by decide:1<2)] at a
  have :=le_trans (mul_le_mul_right q q3) q1
  omega
end Supply
section
open OAI.PowerSaving.RAM
open Nat (mul_succ le_add_right)
theorem _root_.Pro8.SpinBlock.poly_bound (d k : Nat) : (k+2)^d ≤ (d+2)^d*2^k := by
  by_cases hd : d=0
  · subst d
    rw [Nat.pow_zero,Nat.pow_zero,Nat.one_mul]
    have := two_pow_pos k
    omega
  have f : k+2≤(d+2)*2^(k/d) := by
    have h := Nat.lt_mul_div_succ k (show 0<d by omega)
    have q : k/d+1≤2^(k/d) := Nat.lt_two_pow_self (n := k/d)
    have hp := two_pow_pos (k/d)
    have v := mul_le_mul_left d q
    rw [Nat.add_mul]
    omega
  exact le_trans (Nat.pow_le_pow_left f d) (by
    rw [Nat.mul_pow,←Nat.pow_mul]
    exact mul_le_mul_left _ (pow_le_pow_right (by decide) (Nat.div_mul_le_self ..)))
variable [Scalar] {mode : Bool} {ι : Type _} {k:ι→Nat}
theorem _root_.Pro8.Bare.poly_under {A:ι→Nat} {s t:Ty} {u:ι→s.Cell} {v:ι→t.Cell}
    (h:PolyCan mode A k s t u v) : Can mode A s t u v (fun i=>2^k i) := by
  obtain ⟨d,h⟩:=h
  refine Can.weaken h ⟨(d+2)^d+1,fun i=>?_⟩
  rw [mul_succ,Nat.succ_mul]
  exact Nat.add_le_add (le_trans (Pro8.SpinBlock.poly_bound _ _) (le_add_right ..)) (Nat.succ_pos _)
end
end OAI.PowerSaving.Modulus
namespace Pro8.ListCode64
def queries (a : Nat) := 2^a-1
end Pro8.ListCode64
namespace Pro8.SpinBlock
end Pro8.SpinBlock
namespace Pro9.B10.Q64
def Tail (P: Nat→Prop) : Prop := ∃ N, ∀ ⦃k⦄, N≤k → P k
def Grows (f:Nat→Nat) := ∀ n, Tail fun k=> n ≤ f k
theorem Tail.mono {P Q} (p:Tail P) (f:∀ k, P k → Q k) : Tail Q :=
  let ⟨n,h⟩:=p;⟨n,fun {_} k=>f _ (h k)⟩
theorem Tail.and {P Q} (p:Tail P) (q:Tail Q) : Tail fun k=>P k ∧ Q k :=
  let ⟨n,h⟩:=p;let ⟨m,g⟩:=q;⟨n+m,fun {_} k=>⟨h (by omega),g (by omega)⟩⟩
theorem far (n:Nat) : Tail fun k=>n≤k := ⟨n, fun {_} k=>k⟩
theorem Grows.lift {f P} (p:Grows f) (u:Tail P) : Tail fun k=>P (f k) :=
  let ⟨n,h⟩:=u;(p n).mono fun _ z=>h z
theorem Grows.next {f g} (p:Grows f) (u:Grows g) : Grows (fun x=>g (f x)) := fun n=>p.lift (u n)
theorem _root_.Nat.le.via {a b c : Nat} (h : a≤b) (j : b≤c) : a≤c := le_trans h j
theorem lmono {x y:Nat} (h:x≤y): x.log2 ≤ y.log2 := by
  by_cases e:x=0
  · simp [e]
  exact (le_log2 (by omega)).mpr ((log2_self_le e).via h)
theorem sqrt_hi {x y:Nat} (h:x<y^2): x.sqrt<y := by
  apply Nat.lt_of_not_ge
  intro n
  rw [pow_two] at h
  exact Nat.not_lt_of_ge ((mul_le_mul n n).via (Native2Sqrt.sqrt_le _)) h
theorem sqrt_mono {x y:Nat} (h:x≤y): x.sqrt ≤ y.sqrt := by
  apply Nat.le_of_lt_succ
  exact sqrt_hi (by rw [pow_two];exact lt_of_le_of_lt h (Native2Sqrt.lt_succ_sqrt _))
theorem sq_l (x:Nat) : x.sqrt^2≤x := by rw [pow_two];exact Native2Sqrt.sqrt_le _
theorem sq_h (x:Nat) : x<(x.sqrt+1)^2 := by rw [pow_two];exact Native2Sqrt.lt_succ_sqrt _
theorem log_growth : Grows Nat.log2 :=
  fun c=>⟨2^c,fun {_} h => (le_log2 (by have:=two_pow_pos c;omega)).mpr h⟩
theorem _root_.OAI.PowerSaving.Modulus.power_volume {C d k:Nat} (h:C*(d+3)^(d+1)≤k) : C*(k+1)^d≤2^k:=by
    apply Nat.le_of_mul_le_mul_right _ (succ_pos k)
    rw [Nat.mul_assoc,←Nat.pow_succ]
    apply (mul_le_mul_left C (pow_le_pow_left (Nat.le_succ _) (d+1))).via
    apply (mul_le_mul_left C (Pro8.SpinBlock.poly_bound (d+1) k)).via
    rw [←Nat.mul_assoc,Nat.mul_comm _ (2^k)]
    exact mul_le_mul_left _ (le_succ_of_le h)
theorem exponential (C d:Nat) : Tail fun k=>C*(k+1)^d≤2^k :=
  ⟨C*(d+3)^(d+1),fun {_} h=>OAI.PowerSaving.Modulus.power_volume h⟩
open Nat Pro8.SpinBlock Pro8.ListCode64
noncomputable section
set_option maxHeartbeats 1200000

abbrev logK (k : Nat) := Nat.log2 k

def Y (k : Nat) := logK k + 1

def steps (a : Nat) := 2^((a+1)/2)

theorem ypos (k : Nat) : 0<Y k := succ_pos _
theorem ymono : ∀ ⦃i j:Nat⦄, i≤j → Y i ≤ Y j := fun _ _ h => add_le_add_right (lmono h) _




theorem yg:Grows Y:=fun n=>(log_growth n).mono fun _ h=>le_succ_of_le h
theorem root_size (a : Nat) : steps a^2 ≤ 2*2^a := by
  rw [steps,←Nat.pow_mul,←Nat.pow_succ']
  exact pow_le_pow_right (by decide) (by omega)

end
end Pro9.B10.Q64
end


section
section
open Nat (le_add_right le_of_lt le_trans lt_irrefl mod_add_div not_lt_of_ge two_pow_pos
  xor_assoc)
open OAI.PowerSaving.RAM.SumRing
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Bench Ty
set_option maxHeartbeats 1500000
namespace Pro8.ListCode64
theorem zero_iff (x y : Nat) : x ^^^ y = 0 ↔ x=y := by
  constructor
  · intro h
    have := congrArg (fun z => z ^^^ y) h
    simpa [xor_assoc] using this
  · rintro rfl
    exact Nat.xor_self _
noncomputable section
variable [F:Venue]
universe U
variable {mode : Bool} {ι : Type U} {b : Bench mode ι} {A x : ι → Nat}
theorem scalarWord (hx : b.PolyWord x) : b.Computes sc fun i => (Nat.cast (x i):F.K) := Computes.cast hx
end
end Pro8.ListCode64
noncomputable section
variable [F:Venue]
namespace Pro8.WeightedAdjacency
abbrev Line := Nat→F.K
abbrev Edges := Nat→Nat→F.K
def unity : Line := fun _=>1
abbrev ary (cl : Paint) := a (c cl)
universe U
variable {ι:Type U}
def subset (n:Nat) (w:Line) (x:Nat) := S (fun i=>if x.testBit i then w i else 0) n
def adj (n:Nat) (edge:Edges) (f:Line) (x:Nat) := S (fun j=>edge x j*f (flip x j)) n
omit F in
theorem same_bit {i j:Nat} (x:Nat) (h:i≠j) : (flip x i).testBit j=x.testBit j := by
  simp [flip,Nat.testBit_xor,h]
theorem delta {n j : Nat} (hj : j<n) (w : Line) (x : Nat) :
    subset n w x - subset n w (flip x j) =
      if x.testBit j then w j else -w j := by
  rw [subset,subset,←S_sub,S_pick hj]
  · simp only [flip,Nat.testBit_xor,Nat.testBit_two_pow,decide_true,Bool.xor_true]
    cases x.testBit j <;>simp [sub_eq_add_neg,Lean.Grind.AddCommGroup.neg_zero,plus_zero,add_zero]
  exact fun i _ h=>by rw [same_bit x h.symm,diagonal]
def signed : Edges := fun x j=>(-1)^Bill.total (fun i=>if x.testBit i then 1 else 0) j
theorem signed_push (x j:Nat) : signed x (j+1)=signed x j * (if x.testBit j then -1 else 1) := by
  rw [signed,signed,Bill.Prefix.step,pow_add]
  split <;> simp only [pow_zero,pow_one]
end Pro8.WeightedAdjacency
end
namespace Pro8.CliffordCNOT
open Pro8.WeightedAdjacency
variable [F:Venue]
theorem signs (x i j : Nat) :
    signed (WeightedAdjacency.flip x i) j = if i<j then -signed x j else signed x j := by
  induction j with
  | zero=>simp [signed,Bill.Prefix.start]
  | succ j ih=>
    rw [signed_push,signed_push,ih]
    by_cases h:i=j
    · subst i
      simp only [WeightedAdjacency.flip,Nat.testBit_xor,Nat.testBit_two_pow,decide_true,Bool.xor_true]
      rw [ite_eq_right (lt_irrefl _), ite_eq_left (Nat.lt_succ_self _)]
      cases x.testBit j <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false,
        mul_neg,mul_one,opp]
    · rw [same_bit x h]
      simp only [Nat.lt_add_one_iff_lt_or_eq,h,or_false]
      split <;> simp only [neg_mul]
theorem sign_square (x j:Nat) : signed x j * signed x j = 1 := by
  unfold signed
  rw [←mul_pow,neg_mul,mul_neg,opp,one_mul,one_pow]
theorem clifford (x j k : Nat) :
    signed x j * signed (WeightedAdjacency.flip x j) k + signed x k * signed (WeightedAdjacency.flip x k) j =
      if j=k then 2 else 0 := by
  rw [signs,signs]
  by_cases h:j=k
  · subst k
    rw [ite_eq_right (lt_irrefl _),sign_square,ite_eq_left rfl,two_add]
  · rw [ite_eq_right h]
    have pair (u v:F.K):u*(-v)+v*u=0:=by
      rw [mul_neg,mul_comm u v,neg_add_cancel]
    rcases Nat.lt_or_gt_of_ne h with e|e
    · rw [ite_eq_left e,ite_eq_right (not_lt_of_ge (le_of_lt e)),pair]
    · rw [ite_eq_left e,ite_eq_right (not_lt_of_ge (le_of_lt e)),add_comm,pair]
end Pro8.CliffordCNOT
namespace Pro8.JordanWigner
open Pro8.WeightedAdjacency Pro8.CliffordCNOT
theorem shift (x a i : Nat) :
    WeightedAdjacency.flip x (a+i) / 2^a = WeightedAdjacency.flip (x/2^a) i := by
  rw [WeightedAdjacency.flip,Nat.xor_div_two_pow,Nat.pow_add,Nat.mul_div_cancel_left _ (two_pow_pos _)]
  rfl
variable [F:Venue]
def actGen (a j:Nat) (f:Line) (x:Nat) :=
  signed (x / 2^a) j * f (WeightedAdjacency.flip x (a+j))
theorem act_square (a j:Nat) (f:Line) (x:Nat) : actGen a j (actGen a j f) x=f x := by
  rw [actGen,actGen,shift,signs,ite_eq_right (lt_irrefl _),←mul_assoc,sign_square,one_mul]
  simp [WeightedAdjacency.flip,xor_assoc]
theorem act_skew (a i j:Nat) (h:i≠j) (f:Line) (x:Nat) :
    actGen a i (actGen a j f) x = -actGen a j (actGen a i f) x := by
  simp only [actGen,shift]
  rw [flip_comm]
  have hh:=clifford (x / 2^a) i j
  rw [ite_eq_right h] at hh
  rw [←mul_assoc,←mul_assoc,apart hh,zero_sub,neg_mul]
theorem act_separate {a b i:Nat} (j:Nat) (h:a+i<b) (f:Line) (x:Nat) :
    actGen a i (actGen b j f) x=actGen b j (actGen a i f) x := by
  have lo : WeightedAdjacency.flip x (a+i) / 2^b = x / 2^b := by
    rw [WeightedAdjacency.flip,Nat.xor_div_two_pow,Nat.div_eq_of_lt
      (Nat.pow_lt_pow_right (by decide) h),Nat.xor_zero]
  have hi : signed (WeightedAdjacency.flip x (b+j) / 2^a) i = signed (x/2^a) i := by
    have e:=le_trans (le_of_lt h) (le_add_right b j)
    have l:=le_trans (le_add_right ..) e
    rw [←Nat.add_sub_of_le l,shift,signs,ite_eq_right (not_lt_of_ge
      (Nat.le_sub_of_add_le (by rw [Nat.add_comm];exact e)))]
  simp only [actGen,lo,hi]
  rw [flip_comm,mul_left_comm]
theorem act_sum (m:Nat) (f:Line) (x:Nat) :
    S (fun j=>actGen 0 j f x) m=adj m signed f x := by simp [actGen,adj]
end Pro8.JordanWigner
namespace Pro8.CodedWalsh
theorem xor_bit (x y : Nat) : x ^^^ y = (x%2+y%2)%2 + 2*((x/2) ^^^ (y/2)) := by
  have e := mod_add_div (x ^^^ y) (2^1)
  rw [Nat.xor_mod_two_pow,Nat.xor_div_two_pow,Nat.pow_one] at e
  rw [←e]
  rcases Nat.mod_two_eq_zero_or_one x with h|h <;>
    rcases Nat.mod_two_eq_zero_or_one y with g|g <;> rw [h,g] <;> rfl
end Pro8.CodedWalsh
end
open Nat (le_add_right le_of_lt le_refl le_trans lt_of_lt_of_le lt_succ_of_lt lt_succ_self ne_of_gt
  ne_of_lt not_le_of_lt two_mul)
open OAI.PowerSaving.RAM.SumRing
section
open OAI.PowerSaving.RAM
variable [F:Venue]
namespace Pro8.JointSelector
open OAI.PowerSaving Ty
namespace Pi
variable {ι:Type _}
instance (priority := low) : OfNat (ι→F.K) 0 := ⟨fun _=>0⟩
instance (priority := low) : Add (ι→F.K) := ⟨fun f g i=>f i+g i⟩
instance (priority := low) : Sub (ι→F.K) := ⟨fun f g i=>f i-g i⟩
instance (priority := low) : Neg (ι→F.K) := ⟨fun f i=> -f i⟩
instance (priority := low) : Mul (ι→F.K) := ⟨fun f g i=>f i*g i⟩
instance (priority := low) : SMul F.K (ι→F.K) := ⟨fun c f i=>c*f i⟩
variable (f g:ι→F.K) (i:ι)
@[simp] theorem zero_apply : (0:ι→F.K) i=0 := rfl
@[simp] theorem add_apply : (f+g) i=f i+g i := rfl
@[simp] theorem mul_apply : (f*g) i=f i*g i := rfl
@[simp] theorem sub_apply : (f-g) i=f i-g i := rfl
@[simp] theorem neg_apply : (-f) i= -f i := rfl
@[simp] theorem smul_apply (c:F.K) : (c • f) i=c*f i := rfl
end Pi
abbrev Line:=Nat→F.K
abbrev ary (cl : Paint) := a (c cl)
abbrev antimix {r : Port} {ι : Type _} (mode : Bool) (bank : Bank r ι) {s : Ty} (u : ι → s.Cell) :
    Bench mode ι := ⟨bank.B,s,u⟩
structure Op where
  toFun : Line→Line
  map_add : ∀ f g, toFun (f+g)=toFun f+toFun g
  map_smul : ∀ (c:F.K) f, toFun (c • f)=c • toFun f
instance : CoeFun Op fun _=>Line→Line := ⟨Op.toFun⟩
namespace Op
theorem ext {A B:Op} (h:∀f,A f=B f) : A=B := by
  cases A;cases B;congr;exact funext h
theorem point {A B:Op} (h:∀f i,A f i=B f i) : A=B := ext fun f=>funext (h f)
instance : OfNat Op 0 := ⟨⟨fun _=>0,fun _ _=>by funext;simp [add_zero],fun _ _=>by funext;simp [mul_zero]⟩⟩
instance : OfNat Op 1 := ⟨⟨id,fun _ _=>rfl,fun _ _=>rfl⟩⟩
instance : Mul Op := ⟨fun A B=>⟨fun f=>A (B f),
  fun f g=>by rw [B.map_add,A.map_add],fun c f=>by rw [B.map_smul,A.map_smul]⟩⟩
instance : Add Op := ⟨fun A B=>⟨fun f=>A f+B f,
  fun f g=>by rw [B.map_add,A.map_add];funext;simp;exact rotate ..,
  fun c f=>by rw [A.map_smul,B.map_smul];funext;simp;exact (left_distrib ..).symm⟩⟩
instance : Sub Op := ⟨fun A B=>⟨fun f=>A f-B f,
  fun f g=>by rw [B.map_add,A.map_add];funext;simp;exact spread ..,
  fun c f=>by rw [A.map_smul,B.map_smul];funext;simp;exact (mminus ..).symm⟩⟩
instance : Neg Op := ⟨fun A=>⟨fun f=> -A f,
  fun f g=>by rw [A.map_add];funext;simp;exact neg_plus ..,
  fun c f=>by rw [A.map_smul];funext;simp;exact (mul_neg ..).symm⟩⟩
instance : SMul F.K Op := ⟨fun r A=>⟨fun f=> r • A f,
  fun f g=>by rw [A.map_add];funext;simp;exact left_distrib ..,
  fun c f=>by rw [A.map_smul];funext;simp;exact mul_left_comm ..⟩⟩
variable (A B:Op) (f g:Line) (c:F.K)
@[simp] theorem mul_apply : (A*B) f=A (B f) := rfl
@[simp] theorem one_apply : (1:Op) f=f := rfl
@[simp] theorem zero_apply : (0:Op) f=0 := rfl
@[simp] theorem add_apply : (A+B) f=A f+B f := rfl
@[simp] theorem sub_apply : (A-B) f=A f-B f := rfl
@[simp] theorem neg_apply : (-A) f= -A f := rfl
@[simp] theorem smul_apply : (c • A) f=c • A f := rfl
attribute [simp] map_add map_smul
@[simp] theorem map_zero : A 0=0 := by
  have h:=A.map_smul 0 0
  have z (f:Line):(0:F.K) • f=0:=by funext;simp [zero_mul]
  rw [z,z] at h;exact h
instance : HPow Op Nat Op := ⟨fun a=>Nat.rec 1 (fun _ t=>t*a)⟩
instance : NatCast Op := ⟨fun n=>match n with
  | 0=>0
  | k+1=>Nat.rec 1 (fun _ a=>a+1) k⟩
instance : IntCast Op := ⟨fun i=>match i with
  | .ofNat n=>Nat.cast n
  | .negSucc n=> -Nat.cast (n+1)⟩
instance : SMul Nat Op := ⟨fun n a=>(Nat.cast n:Op)*a⟩
instance : SMul Int Op := ⟨fun n a=>(Int.cast n:Op)*a⟩
private theorem int_neg (i:Int) : (Int.cast (-i):Op)= -Int.cast i:=by
  match i with
  | .ofNat 0=>exact point fun _ _=>(diagonal (0:F.K)).symm.trans (zero_sub _)
  | .ofNat (_+1)=>rfl
  | .negSucc _=>exact point fun _ _=>(opp _).symm
instance : Lean.Grind.Ring Op where
  ofNat := fun n=>⟨Nat.cast n⟩
  add_zero a:=point fun f i=>add_zero _
  add_comm a b:=point fun _ _=>add_comm _ _
  add_assoc a b c:=point fun _ _=>add_assoc _ _ _
  mul_assoc _ _ _:=rfl
  mul_one _:=rfl
  one_mul _:=rfl
  left_distrib a b c:=ext fun f=>a.map_add _ _
  right_distrib _ _ _:=rfl
  zero_mul _:=rfl
  mul_zero a:=ext fun _=>a.map_zero
  pow_zero _:=rfl
  pow_succ _ _:=rfl
  ofNat_succ n:=by cases n with
    | zero=>exact point fun _ _=>(plus_zero _).symm
    | succ _=>rfl
  neg_add_cancel a:=point fun f i=>neg_add_cancel _
  sub_eq_add_neg a b:=point fun _ _=>sub_eq_add_neg _ _
  neg_zsmul i a:=congrArg (·*a) (int_neg i)
  intCast_neg:=int_neg
@[simp] theorem map_sub (a:Op) (f g:Line) : a (f-g)=a f-a g := by
  have e:=a.map_add (f-g) g
  rw [show f-g+g=f from funext fun _=>minus_plus _ _] at e
  exact funext fun i=>apart (congrFun e.symm i)
theorem smul_mul (z:F.K) (a b:Op) : (z • a)*b=z • (a*b) := rfl
theorem mul_smul (z:F.K) (a b:Op) : a*(z • b)=z • (a*b) := ext fun _=>a.map_smul _ _
open Venue
@[simp] theorem sum_apply (a:Nat→Op) (n:Nat) (x:Line) (t:Nat) :
    S a n x t=S (fun i=>a i x t) n := Ranges.push (fun B:Op=>B x t) rfl (fun _ _=>rfl) a n
end Op
def Commute (A B:Op) := A*B=B*A
theorem Commute.eq {A B:Op} (h:Commute A B) : A*B=B*A := h
theorem Commute.symm {A B:Op} (h:Commute A B) : Commute B A := h.eq.symm
theorem exchange {x z:Op} (g h:Op) (hz:Commute x h) :
    g*x*(h*z)=g*h*(x*z) := Op.ext fun f=>congrArg g.toFun (congrArg (fun A:Op=>A (z f)) hz.eq)
end Pro8.JointSelector
namespace Pro8.ChargedChart
open Pro8.JointSelector
def _root_.Pro8.Bare.pull (g : Nat → Nat) : Op where
  toFun x t := x (g t)
  map_add _ _ := rfl
  map_smul _ _ := rfl

def diag (z:Line) : Op where
  toFun f t:=z t*f t
  map_add f g:=by funext t;exact left_distrib _ _ _
  map_smul r f:=by funext t;exact mul_left_comm _ r _
theorem diag_apply (u f:Line) (t:Nat) : diag u f t=u t*f t := rfl
theorem diag_one : diag (fun _=>1)=1 := Op.point fun _ _=>one_mul _
end Pro8.ChargedChart
namespace Pro8.JordanWigner
open Pro8.WeightedAdjacency
open JointSelector (Commute)
abbrev Op:=JointSelector.Op
def generator (a j:Nat) : Op := ChargedChart.diag (fun x=>signed (x/2^a) j) * Bare.pull (fun x=>WeightedAdjacency.flip x (a+j))
def gamma:=generator 0
theorem apply (a j:Nat) (f:Line) (x:Nat) :
    generator a j f x=signed (x/2^a) j*f (WeightedAdjacency.flip x (a+j)) := rfl
theorem square (a j:Nat) : generator a j * generator a j=1 :=
  JointSelector.Op.point (act_square a j)
theorem skew (a i j:Nat) (h:i≠j) :
    generator a i * generator a j = -(generator a j * generator a i) :=
  JointSelector.Op.point (act_skew a i j h)
theorem separate {a b i:Nat} (j:Nat) (h:a+i<b) : Commute (generator a i) (generator b j) :=
  JointSelector.Op.point (act_separate j h)
theorem sum_eq (m:Nat) (f:Line) :
    S gamma m f=adj m signed f := by
  funext i;rw [JointSelector.Op.sum_apply];exact act_sum m f i
end Pro8.JordanWigner
end
section
namespace OAI.PowerSaving.Modulus
def triangle (n j:Nat) := if j≤n then C j (n-j) else 0
@[simp] theorem triangle_zero (n:Nat) : triangle n 0=1 := by simp [triangle,C]
theorem triangle_above {n j:Nat} (h:n<j) : triangle n j=0 := ite_eq_right (not_le_of_lt h)
theorem pascal (n j:Nat) :
    triangle (n+1) (j+1)=triangle n (j+1)+triangle n j ∧
    triangle n (j+1)*(j+1)=triangle n j*(n-j) := by
  by_cases h:j<n
  · have e:n-j=n-(j+1)+1:=by
      rw [←Nat.sub_sub,Nat.sub_add_cancel (Nat.sub_pos_of_lt h)]
    have d:=stepBin j (n-(j+1))
    simp [triangle,show j+1≤n from h,le_of_lt h,Nat.succ_sub_succ,e,C,Nat.mul_comm (C _ _),d.1,d.2]
  have g:=Nat.le_of_not_gt h
  simp [Nat.succ_sub_succ,Nat.sub_eq_zero_of_le g,triangle,not_le_of_lt (Nat.lt_succ_of_le g)]
  cases j<;>simp [C]
end OAI.PowerSaving.Modulus
namespace Pro8.Path
open OAI.PowerSaving.Modulus OAI.PowerSaving.RAM Venue Pro8.JointSelector
variable [F:Venue]
def coeff (n j:Nat) : F.K := (-1)^j * Nat.cast (triangle n j)
theorem coeff_zero (n:Nat) : coeff n 0=1 := by rw [coeff,triangle_zero,natCast_one,pow_zero,one_mul]
theorem coeff_over (n:Nat) : coeff n (n+1)=0 := by rw [coeff,triangle_above (lt_succ_self _),natCast_zero,mul_zero]
theorem coeff_next (n j:Nat) : coeff (n+1) (j+1)=coeff n (j+1)-coeff n j := by
  unfold coeff;rw [(pascal n j).1,natCast_add,left_distrib,pow_succ,mul_neg,mul_one,sub_eq_add_neg,neg_mul,neg_mul]
theorem coeff_step [Char0] (n j:Nat) :
    coeff n (j+1)= -coeff n j*(Nat.cast n-Nat.cast j)*(Nat.cast j+1)⁻¹ := by
  by_cases h:j≤n
  · have q:(Nat.cast n:F.K)-Nat.cast j=Nat.cast (n-j):=by
      have e:=congrArg (fun v:Nat=>(Nat.cast v:F.K)) (Nat.sub_add_cancel h)
      rw [natCast_add] at e;exact (apart e).symm
    have z:(Nat.cast (triangle n (j+1)):F.K)=Nat.cast (triangle n j)*(Nat.cast n-Nat.cast j)*(Nat.cast j+1)⁻¹:=by
      rw [q,←natCast_mul,←(pascal n j).2,natCast_mul,natCast_succ,mul_assoc,
        mul_comm (Nat.cast j+1) _,inv_mul_cancel (den j),mul_one]
    unfold coeff;rw [pow_succ,z,mul_neg,mul_one,←mul_assoc,←mul_assoc,neg_mul]
  have t:=Nat.lt_of_not_ge h
  unfold coeff;rw [triangle_above (lt_succ_of_lt t),triangle_above t,natCast_zero,mul_zero,mul_zero,
    show -(0:F.K)=0 by simpa only [add_zero] using neg_add_cancel (0:F.K),zero_mul,zero_mul]
end Pro8.Path
end
section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue
namespace Pro9.B10.Sparse
section
open Pro8.Path OAI.PowerSaving.Modulus
variable [F:Venue]
private def mass (i j:Nat):F.K:=2^j*coeff i j
private theorem high {i j:Nat}(h:i<j):mass i j=0:=by
  rw [mass,coeff,triangle_above h,natCast_zero,mul_zero,mul_zero]
private theorem fold_mass (i n:Nat):
    S (mass (i+1)) (n+1)=S (mass i) (n+1)-2*S (mass i) n:=by
  induction n with
  | zero =>
    rw [next,next,start,start,mass,mass,coeff_zero,coeff_zero,mul_zero]
    exact apart (add_zero _)
  | succ n ih =>
    rw [next _ (n+1),next _ (n+1),ih,next _ n,left_distrib,spread]
    congr 1
    rw [mass,mass,mass,coeff_next,mminus,pow_succ,mul_comm (2^n) 2,mul_assoc,mul_assoc]
theorem predict_at [Char0] {L i:Nat} (h:i<L) : predict L (root L i)=(-1:F.K)^i:=by
  have e (j:Nat):term L (root L i) j=mass i j:=by
    induction j with
    | zero=>rw [term,mass,pow_zero,coeff_zero,mul_one]
    | succ j ih=>
      rw [term,ih,gain,root,gain_num,div_eq_mul_inv,←oppminus (Nat.cast i) (Nat.cast j)]
      unfold mass
      rw [coeff_step,pow_succ]
      simp only [mul_neg,neg_mul]
      congr 1;ac0
  refine (S_congr (fun j _=>e j)).trans ?_
  clear e
  induction i generalizing L with
  | zero=>rw [S_pick h (fun j _ ne=>high (Nat.pos_of_ne_zero ne)),mass,coeff_zero,pow_zero,mul_one,pow_zero]
  | succ i ih=>
    cases L with
    | zero=>exact False.elim (Nat.not_lt_zero _ h)
    | succ k=>
      have p:i<k:=Nat.lt_of_succ_lt_succ h
      rw [fold_mass,next,high p,ih p,pow_succ,add_zero,mul_neg,mul_one,twomul]
      symm;apply apart;rw [←add_assoc,neg_add_cancel,add_comm 0,add_zero]
end
section
open OAI.PowerSaving.RAM.Bench Ty
universe u
variable {mode : Bool} {ι : Type u}
export OAI.PowerSaving.RAM.Bench (Now)
abbrev vec (cl:Paint):=a (c cl)
variable [v:Venue] {b:Bench mode ι} {t:Ty} {W:ι→Nat}
theorem holdSum {s:Ty} {x:ι→Cell t} {y:ι→Cell s} {W':ι→Nat} (h:b.Moves W t x)
    (go:∀{q:Bench mode ι},q.FreeReads b id→q.Now t x→q.Moves W' s y):
    b.Moves (fun i=>W i+W' i) s y:=Can.save h (go (FreeReads.extend (t:=t) b x) Can.second)
theorem hold {s : Ty} {x : ι → Cell t} {y : ι → Cell s} (h : b.Moves W t x)
    (go : ∀ {q : Bench mode ι}, q.FreeReads b id → Now q t x → q.Moves W s y) :
    b.Moves W s y := (holdSum h go).weaken (Dom.two W)
end
open Pro8.JointSelector Ty
variable [σ:Venue] {ι:Type _} {r:Port}
def Feed (mode:Bool) (cl:Paint) (bank:Bank r ι) {hdr:Ty} (head:ι→Cell hdr)
    (n:ι→Nat) (x:ι→Line) (W F:ι→Nat) : Prop :=
  let b:=antimix mode bank head
  b.FreeWord n ∧ ∃ s y, Able mode bank hdr s head y W F ∧
    Now ((b.extend s y).scan n) (c cl) (fun d=>x d.i d.j)
end Pro9.B10.Sparse
open Bench Ty Pro8.JointSelector
section
namespace Pro8.MixedLifts
noncomputable section
set_option maxHeartbeats 1800000
universe u v w
variable [σ:Venue]
def Carries {ι : Type u} {r : Port} (mode : Bool) (cl : Paint) (bank : Bank r ι)
    (N : ι → Nat) {hdr : Ty} (head : ι → hdr.Cell) (a : ι → Line → Line) (work fee : ι → Nat) :=
  Able mode (bank.comap (Prod.fst : ι × Line → ι)) (p hdr (ary cl)) (ary cl)
    (fun t => (head t.1,Tape.tab (N t.1) t.2)) (fun t => Tape.tab (N t.1) (a t.1 t.2))
    (fun t => work t.1) (fun t => fee t.1)
abbrev Executes {ι : Type u} {r : Port} (mode : Bool) (cl : Paint) (bank : Bank r ι)
    (N : ι → Nat) {hdr : Ty} (head : ι → hdr.Cell) (a : ι → Op) (work fee : ι → Nat) :=
  Carries mode cl bank N head (fun i x => a i x) work fee
end
end Pro8.MixedLifts
end
section
namespace Pro8.PathPaid
open Pro8.MixedLifts
noncomputable section
set_option maxHeartbeats 2400000
universe u v
variable [σ:Venue]
theorem lane {κ:Type v} {m:Bool} {cl:Paint} {b:Bench m κ} {N:κ→Nat} {x:κ→Line}
    (_h:b.FreeWord N)
    (r:b.Now (ary cl) (fun i=>Tape.tab (N i) (x i))) :
    (b.scan N).Now (Ty.c cl) (fun d=>x d.i d.j) :=
  scanNow r
section
variable {m:Bool} {ι:Type u} {b:Bench m ι} {N:ι→Nat} {cl:Paint}
def Turn (b:Bench m ι) (N:ι→Nat) (cl:Paint) (q:ι→Line→Line) :=
  ∀ ⦃κ:Type u⦄ ⦃a:Bench m κ⦄ ⦃f:κ→ι⦄ ⦃x:κ→Line⦄, a.FreeReads b f →
   (a.scan (fun i=>N (f i))).Now (Ty.c cl) (fun d=>x d.i d.j) →
   (a.scan (fun i=>N (f i))).Now (Ty.c cl) (fun d=>q (f d.i) (x d.i) d.j)
theorem Turn.skip : Turn b N cl (fun _ x=>x) := fun _ _ _ _ _ h=>h
theorem Turn.route {pos:ι→Nat→Nat} {gain:ι→Line}
    (pick : (b.scan N).Now (p w sc) (fun d=>(pos d.i d.j,gain d.i d.j)))
    (inside : ∀ i t,t<N i → pos i t<N i) : Turn b N cl (fun i x t=>gain i t*x (pos i t)) := by
  intro κ a f x e r
  let n (i:κ):=N (f i)
  have g:=pick.transfer (FreeReads.select (f:=fun d:During n=>⟨f d.i,d.j,d.hj⟩)
    ((FreeReads.scan a n).next e) Can.second)
  exact g.bind (Can.second.snd.mul ((Can.first.fst.pair Can.second.fst).then_do
    (Can.reindex r fun d:During n=>⟨d.i,pos (f d.i) d.j,inside _ _ d.hj⟩)))
end
theorem scaledAdd {κ : Type v} {m : Bool} {cl : Paint} {b : Bench m κ}
    {N : κ → Nat} {c : κ → σ.K} {x y : κ → Line}
    (len : Small b.size N)
    (hc : b.Now sc c)
    (hx : b.Now (ary cl) (fun i => Tape.tab (N i) (x i)))
    (hy : b.Now (ary cl) (fun i => Tape.tab (N i) (y i))) (post:Bool:=false) :
    b.Moves N (ary cl) (fun i => Tape.tab (N i) (if post then c i • (x i+y i) else x i+c i • y i)) := by
  have h:b.FreeWord N:=⟨(Can.len hx len).toPoly _,len⟩
  have k:=hc.transfer (.scan b N)
  cases post
  · exact arrayNow h _ ((lane h hx).add (k.mul (lane h hy)))
  · exact arrayNow h _ (k.mul ((lane h hx).add (lane h hy)))
end
end Pro8.PathPaid
end
end
section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Bench Ty Pro8.JointSelector
universe u
namespace Pro9.B10.Sparse
variable [σ:Venue]
open Pro8.MixedLifts
set_option maxHeartbeats 1300000
def column (V:Nat)(x:Line)(j i:Nat):=x (j+V*i)
def weave (V:Nat)(f:Nat→Line→Line)(x:Line)(t:Nat):=
 f (t%V) (column V x (t%V)) (t/V)
theorem unweave {V p:Nat} (hp:p<V) (f:Nat→Line→Line) (x:Line):
 column V (weave V f x) p=f p (column V x p):=by
 funext i
 rw [column,weave,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hp,
   Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hp),Nat.div_eq_of_lt hp,Nat.zero_add]
end Pro9.B10.Sparse
section
variable [σ:Venue]
namespace Pro8
open Pro8.MixedLifts (Executes)
noncomputable section
set_option maxHeartbeats 2300000
variable {mode : Bool} {cl : Paint} {ι : Type u} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.Cell} {W P : ι → Nat}
theorem MixedLifts.Executes.header {hdr' : Ty} {head' : ι → hdr'.Cell}
    {N U : ι → Nat} {a : ι → Op}
    (run : Executes mode cl bank N (hdr := hdr') head' a W P)
    (make : (antimix mode bank head).Moves U hdr' head') :
    Executes mode cl bank N (hdr := hdr) head a (fun i => U i + W i) P := by
  refine Able.mono (Able.comp (W:=fun i:ι×Line=>U i.1) (Z:=fun _=>0) ?_ run)
    (fun _=>le_refl _) (fun _=>by simp)
  exact Able.of_can ((Can.first.then_do (Can.reindex make Prod.fst)).pair Can.second)
open MixedLifts (Carries)
theorem MixedLifts.Carries.test {D N : ι → Nat} {a : ι → JointSelector.Line → JointSelector.Line}
    (get : Can mode bank.B hdr w head D W)
    (z : Carries mode cl (bank.comap (fun i : {i // D i = 0} => i.val))
      (N ∘ Subtype.val) (head ∘ Subtype.val) (a ∘ Subtype.val) (W ∘ Subtype.val) (P ∘ Subtype.val))
    (nz : Carries mode cl (bank.comap (fun i : {i // D i ≠ 0} => i.val))
      (N ∘ Subtype.val) (head ∘ Subtype.val) (a ∘ Subtype.val) (W ∘ Subtype.val) (P ∘ Subtype.val)) :
    Carries mode cl bank N head a W P := by
  refine Able.weaken (Able.ifz (n:=fun i:ι×JointSelector.Line => D i.1)
    (W':=fun i=>W i.1) (Z':=fun _=>0) (W:=fun i=>W i.1) (Z:=fun i=>P i.1)
    ?_ ?_ ?_) (Dom.two _) (fun _=>by simp)
  · exact Able.of_can (Can.first.then_do (get.reindex Prod.fst))
  · exact Able.reindex z (fun i:{i:ι×JointSelector.Line // D i.1=0}=> (⟨i.val.1,i.property⟩,i.val.2))
  · exact Able.reindex nz (fun i:{i:ι×JointSelector.Line // D i.1≠0}=> (⟨i.val.1,i.property⟩,i.val.2))
namespace CodedOrbit
variable {N : ι → Nat} {f g : ι → Op} {U V F G : ι → Nat}
theorem follow {a z : ι → JointSelector.Line → JointSelector.Line}
    (left : Carries mode cl bank N head a U F) (right : Carries mode cl bank N head z V G) :
    Carries mode cl bank N head (fun i x => a i (z i x)) (fun i => V i+U i) (fun i => G i+F i) := by
  exact (((Able.first (W:=fun _=>0) (Z:=fun _=>0)).fork right).comp
    (Able.reindex left (fun t:ι×JointSelector.Line=>(t.1,z t.1 t.2)))).mono
      (by simp) (by simp)
theorem compose (left : Executes mode cl bank N head f U F) (right : Executes mode cl bank N head g V G) :
    Executes mode cl bank N head (fun i => f i * g i) (fun i => V i+U i) (fun i => G i+F i) :=
  follow (a:=fun i x => f i x) (z:=fun i x => g i x) left right
end CodedOrbit
end
end Pro8
namespace Pro8.JointSelector
variable {a b c:Op}
theorem Commute.one_right (a:Op) : Commute a 1:=rfl
theorem Commute.mul_right (h:Commute a b) (k:Commute a c) : Commute a (b*c):=by rw [Commute,←mul_assoc,h.eq,mul_assoc,k.eq,mul_assoc]
theorem Commute.mul_left (h:Commute a c) (k:Commute b c) : Commute (a*b) c:=(h.symm.mul_right k.symm).symm
theorem Commute.neg_left (h:Commute a b) : Commute (-a) b:=by rw [Commute,neg_mul,mul_neg,h.eq]
theorem Op.mul_sub (a b c:Op) : a*(b-c)=a*b-a*c:=mminus ..
theorem Op.sub_mul (a b c:Op) : (a-b)*c=a*c-b*c:=rfl
theorem Commute.sub_right (h:Commute a b) (k:Commute a c) : Commute a (b-c):=by rw [Commute,Op.mul_sub,Op.sub_mul,h.eq,k.eq]

theorem Op.dbl (a:Op) : (2:σ.K) • a=a+a:=point fun _ _=>twomul _

theorem Op.smul_mul_smul (x y:σ.K) (a:Op) : (x*y) • a=x • (y • a):=point fun _ _=>mul_assoc ..
theorem Op.smul_one (a:Op) : (1:σ.K) • a=a:=point fun _ _=>one_mul _
namespace Op
theorem sum_smul (f:Nat→Op) (n:Nat) (c:σ.K) : S (fun i=>c • f i) n=c • S f n:=by
  apply point;intro x t;simp only [sum_apply,smul_apply,Pi.smul_apply,S_lmul]
end Op
theorem Commute.sum_left (f:Nat→Op) (n:Nat) (x:Op) (h:∀i<n,Commute (f i) x):Commute (S f n) x:=by
  rw [Commute,S_mul,S_lmul];exact S_congr h
theorem Commute.sum_right (f:Nat→Op) (n:Nat) (x:Op) (h:∀i<n,Commute x (f i)):Commute x (S f n):=
  (Commute.sum_left _ _ _ fun i e=>(h i e).symm).symm
end Pro8.JointSelector
namespace Pro8.Path
set_option maxHeartbeats 920000
def ad (x y:Op):Op:=x*y-y*x
def jaw (u v z:Op):Op:=u*z-z*v
def iter (a:Op):Nat→Op→Op
  | 0,z=>z
  | n+1,z=>ad a (iter a n z)
theorem jaw_mute {u v x z:Op} (g:Commute u x) (h:Commute v x) (r:jaw u v z=0) :
    jaw u v (ad x z)=0 := by
  have t:u*z=z*v:=subnull r
  unfold jaw ad
  rw [Op.mul_sub,Op.sub_mul,←mul_assoc,g.eq,mul_assoc,t,←mul_assoc u z,t,mul_assoc z v,h.eq,←mul_assoc x z,mul_assoc z x]
  exact diagonal _
theorem turn {x u v:Op}(a:x*x=1)(h:u*x=x*v):v*x=x*u:=by
  rw [←one_mul v,←a,mul_assoc x x v,←h,mul_assoc,mul_assoc,a,mul_one]
theorem skewed (x y:Op):jaw x (-x) y=x*y+y*x:=by rw [jaw,mul_neg,sub_eq_add_neg,opp]
theorem jaw_smul (u v:Op) (a:σ.K) (x:Op) : jaw u v (a • x)=a • jaw u v x:=
  Op.point fun f i=>by simp [jaw,mminus]
theorem jaw_zero (u v:Op) : jaw u v 0=0:=by rw [jaw,mul_zero,zero_mul,diagonal]
theorem jaw_sum (u v:Op) (a:Nat→Op) (n:Nat) :
    jaw u v (S a n)=S (fun i=>jaw u v (a i)) n:=by
  rw [jaw,S_lmul,S_mul,←S_sub];rfl
variable (A Z:Op)
def sweep (n : Nat) (x : Line) : Nat → Line
  | 0 => Z x
  | k+1 => A (sweep n x k) + coeff n (k+1) • Z ((A^(k+1)) x)
private theorem shift (n k : Nat) (x : Line) :
    sweep A Z (n+1) x (k+1) = sweep A Z n x (k+1) - sweep A Z n (A x) k := by
  induction k with
  | zero =>
    funext i
    simp only [sweep,coeff_next n 0,coeff_zero,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,pow_succ,pow_zero,one_mul]
    rw [sub_eq_add_neg,right_distrib,neg_mul,one_mul,←add_assoc,sub_eq_add_neg]
  | succ k ih =>
    conv => rhs;lhs;rw [sweep]
    conv => rhs;rhs;rw [sweep]
    rw [sweep,ih,coeff_next,
      Op.map_sub,pow_succ A (k+1),Op.mul_apply]
    funext i;simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply]
    rw [spread,sub_eq_add_neg (coeff n (k+1+1)),right_distrib,neg_mul,sub_eq_add_neg (coeff n (k+1+1)*_)]
theorem sweep_end (x:Line) (n:Nat):sweep A Z n x n=iter A n Z x:=by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>
    rw [shift,sweep,coeff_over,ih,ih,iter]
    funext i;simp [ad,zero_mul,add_zero]
end Pro8.Path
namespace Pro8.PathPaid
open Pro8.MixedLifts
section
set_option maxHeartbeats 2400000
universe v
theorem runAt {ι : Type u} {κ : Type v} {m : Bool} {cl : Paint} {r : Port}
    {bank : Bank r ι} {N W F : ι → Nat} {hdr s : Ty}
    {head : ι → hdr.Cell} {A : ι → Line → Line}
    (h : Carries m cl bank N head A W F) (f : κ → ι)
    {input : κ → s.Cell} {x : κ → Line}
    (hh : (antimix m (bank.comap f) input).Now hdr (fun i => head (f i)))
    (hx : (antimix m (bank.comap f) input).Now (ary cl)
      (fun i => Tape.tab (N (f i)) (x i))) :
    Able m (bank.comap f) s (ary cl) input
      (fun i => Tape.tab (N (f i)) (A (f i) (x i)))
      (fun i => W (f i)) (fun i => F (f i)) :=
  ((Able.of_can (b:=bank.comap f) (hh.pair hx)).comp (Able.reindex h (fun i => (f i,x i)))).mono
    (fun _=>by simp) (fun _=>by simp)
variable {ι : Type u} {m : Bool} {cl : Paint} {r : Port}
    {bank : Bank r ι} {N n WA WZ FA FZ : ι → Nat} {hdr : Ty}
    {head : ι → hdr.Cell} {A Z : ι → Op}
abbrev Clock (t:Ty) := p t (p sc sc)
def mark {t:Ty} (n:ι→Nat) (y:ι→Nat→t.Cell) (i:ι) (j:Nat) : (Clock t).Cell :=
  (y i j,Nat.cast (n i)-Nat.cast j,Nat.cast j+1)
theorem timed {t:Ty} {W F U G:ι→Nat}
    (h:(antimix m bank head).FreeWord n) (y:ι→Nat→t.Cell)
    (z:Able m bank hdr t head (fun i=>y i 0) W F)
    (step:Able m (bank.comap (During.i (n:=n))) (p hdr (p w (Clock t))) t
      (fun d=>(head d.i,d.j,mark n y d.i d.j)) (fun d=>y d.i (d.j+1))
      (fun d=>U d.i) (fun d=>G d.i)) :
    Able m bank hdr t head (fun i=>y i (n i)) (fun i=>W i+n i*(U i+2)) (fun i=>F i+n i*G i) := by
  let b:=(antimix m bank head).climbs n (Clock t) (mark n y)
  have base:(antimix m bank head).Moves n (p sc sc) (fun i=>(mark n y i 0).2) :=
    (h.numeralM.pair Can.one).congr fun i=>by
      simp only [mark,natCast_zero,plus_zero,show ∀x:σ.K,x-0=x from fun x=>(apart (add_zero x)).symm]
  have a:b.Now (p sc sc) (fun d=>(mark n y d.i d.j).2) := Can.second.snd.snd
  have q:b.Now (p sc sc) (fun d=>(mark n y d.i (d.j+1)).2) :=
    ((a.fst.sub Can.one).pair (a.snd.add Can.one)).congr fun d=>by
      simp only [mark,natCast_succ];congr 1
      apply apart;rw [add_comm (Nat.cast d.j),←add_assoc,minus_plus,minus_plus]
  have run:=Able.loop (v:=mark n y) (Wb:=fun i _=>U i+0) (Zb:=fun i _=>G i+0)
    (Able.of_can (b:=bank) h.toMoves) (z.fork (Able.of_can base)) (step.fork (Able.of_can q)) h.small
  exact run.fst.mono (fun _=>by simp [Bill.constant,Nat.mul_add];omega) (fun _=>by simp [Bill.constant])
variable [Venue.Char0]
open Pro9.B10.Sparse (Now)
abbrev held {ι:Type u} {m:Bool} {r} {k:Bank r ι} {s t} {x y w z}
    (_:Able m k s t x y w z) := (antimix m k x).extend t y
variable
    (len : Small bank.B N)
    (degree : (Bench.mk bank.B hdr head : Bench m ι).FreeWord n)
    (ha : Executes m cl bank N head A WA FA)
    (hz : Executes m cl bank N head Z WZ FZ)
include len degree ha hz
theorem executePair :
    Able m (bank.comap (Prod.fst : ι × Line → ι)) (p hdr (ary cl)) (p (ary cl) (ary cl))
      (fun i=>(head i.1,Tape.tab (N i.1) i.2))
      (fun i=>(Tape.tab (N i.1) (Z i.1 i.2),Tape.tab (N i.1) (Path.iter (A i.1) (n i.1) (Z i.1) i.2)))
      (fun i => 2*n i.1*WA i.1+(n i.1+1)*WZ i.1+n i.1*(N i.1+2))
      (fun i => 2*n i.1*FA i.1+(n i.1+1)*FZ i.1) := by
  let K := bank.comap (Prod.fst : ι × Line → ι)
  let src (i:ι×Line) := (head i.1,Tape.tab (N i.1) i.2)
  let b := antimix (s:=p hdr (ary cl)) m K src
  have hn : b.FreeWord (fun i=>n i.1) :=
    degree.transfer (f:=Prod.fst) ⟨Can.first,Small.self _⟩
  let S := p (p (ary cl) (ary cl)) (p (ary cl) sc)
  let u (i:ι×Line) (j:Nat) := (A i.1^j) i.2
  let v (i:ι×Line) := Path.sweep (A i.1) (Z i.1) (n i.1) i.2
  let state (i:ι×Line) (j:Nat) : S.Cell :=
    ((Tape.tab (N i.1) (Z i.1 i.2),Tape.tab (N i.1) (v i j)),
      Tape.tab (N i.1) (u i j),Path.coeff (n i.1) j)
  have init : Able m K (p hdr (ary cl)) S src (fun i=>state i 0)
      (fun i=>WZ i.1+0) (fun i=>FZ i.1+0) := by
    refine Able.save hz (Able.of_can ?_)
    refine ((Can.second.pair Can.second).pair (Can.first.snd.pair Can.one)).congr ?_
    intro i
    simp only [state,Path.coeff_zero,u,v,Path.sweep,pow_zero,Op.one_apply];rfl
  let D := During (fun i:ι×Line=>n i.1)
  let f (d:D) := d.i.1
  let a := b.climbs (fun i=>n i.1) (Clock S) (mark (fun i=>n i.1) state)
  have tile : Now a _ _ := Can.second.snd
  have h : Now a _ _ := Can.first.fst
  have ch:=((tile.fst.snd.snd.neg.mul tile.snd.fst).mul (tile.snd.snd.inv fun d=>den d.j)).congr
    fun d=>(Path.coeff_step _ _).symm
  have ax:=(runAt ha f h tile.fst.snd.fst).cong (fun _=>rfl)
    (y':=fun d=>Tape.tab (N (f d)) (u d.i (d.j+1))) (fun d=>by
      dsimp only [u,f]
      rw [Nat.add_comm d.j,pow_add,pow_one]
      rfl)
  have load := ax.fork ((runAt ha f h tile.fst.fst.snd).fork (Able.of_can ch))
  let q:=held load
  have z:=runAt (s:=q.tray) (input:=q.env) hz f Can.first.fst.fst Can.second.fst
  let a':=held z
  have add := scaledAdd (cl:=cl) (b:=a') (len.reindex f)
    Can.first.snd.snd.snd Can.first.snd.snd.fst Can.second
  have fin : a'.Moves (fun d=>N (f d)) S (fun d=>state d.i (d.j+1)) :=
    (Can.first.fst.snd.snd.fst.fst.fst.pair add).pair (Can.first.snd.fst.pair Can.first.snd.snd.snd)
  have step:=load.save (z.save (Able.of_can fin))
  have run := timed (bank:=K) (hdr:=p hdr (ary cl)) hn state init
    (U:=fun i=>WA i.1+WA i.1+(WZ i.1+N i.1)) (G:=fun i=>FA i.1+FA i.1+FZ i.1) step
  have done := run.fst
  simp only [state,v,Path.sweep_end] at done
  exact done.mono (fun _=>by simp [Nat.mul_add,Nat.add_mul,Nat.mul_assoc];omega)
    (fun _=>by simp [Nat.mul_add,Nat.add_mul,Nat.mul_assoc];omega)
theorem execute :
    Executes m cl bank N head (fun i => Path.iter (A i) (n i) (Z i))
      (fun i => 2*n i*WA i+(n i+1)*WZ i+n i*(N i+2))
      (fun i => 2*n i*FA i+(n i+1)*FZ i) := (executePair len degree ha hz).snd
end
variable {mode : Bool} {cl : Paint} {ι : Type u} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.Cell} {N n U V W F G J : ι → Nat} {A B Z : ι → Op}
theorem _root_.Pro8.Label.zero_paid (hw : Small bank.B N) :
    Executes mode cl bank N head (fun _ => 0) N (fun _ => 0) := by
  refine Able.of_can (arrayNow (t:=c cl) (b:=⟨fun t:ι×JointSelector.Line=>bank.B t.1,_,_⟩)
    (n:=fun t=>N t.1) ?_ (fun _ _=>0) Can.zero)
  exact ⟨(Can.len Can.second (hw.reindex Prod.fst)).toPoly _,hw.reindex Prod.fst⟩

theorem collapse {κ:Type u} {B N:κ→Nat} {x y:κ→Line}
    (len:Small B N) :
    Can mode B (p (ary cl) (ary cl)) (ary cl)
      (fun i=>(Tape.tab (N i) (x i),Tape.tab (N i) (y i)))
      (fun i=>Tape.tab (N i) (x i+(1:σ.K) • y i)) N :=
  scaledAdd (cl:=cl) (b:=⟨B,_,_⟩) (x:=x) (y:=y) len Can.one Can.first Can.second
theorem plus (len : Small bank.B N) (a : Executes mode cl bank N head A U F) (b : Executes mode cl bank N head B V G) :
    Executes mode cl bank N head (fun i => A i + B i) (fun i => U i+V i+N i) (fun i => F i+G i) := by
  have go := (Able.fork a b).comp (Able.of_can (collapse (len.reindex Prod.fst)))
  refine go.cong (fun _ => rfl) (fun t => ?_)
  apply congrArg (Tape.tab _);funext i;simp [one_mul]
end Pro8.PathPaid
namespace Pro9.B10.Sparse
set_option maxHeartbeats 1500000
def foldRow (L : Nat) (T : Op) (b z : Line) : Nat → Line
  | 0 => z
  | j+1 =>
    let y := foldRow L T b z j
    b + ((Nat.cast L:σ.K)-Nat.cast j)⁻¹ • (T y + ((Nat.cast L:σ.K)-Nat.cast j-(Nat.cast j+1)) • y)
def residueOp (L : Nat) (T : Op) (x : Line) := foldRow L T 0 x L
def correctedOp (L : Nat) (T : Op) (R : Line → Line) (c : σ.K) (x : Line) :=
  foldRow L T x (x + c • R (residueOp L T x)) L
private theorem fold_dot (a b d e f g h:σ.K):a*b+d*(b+e*(f*h+g*h))=(a+d)*b+((f+g)*e*d)*h:=by
  rw [right_distrib a,←right_distrib f,left_distrib d,add_assoc]
  ac0
theorem fold_read (L : Nat) (T H : Op) (s : σ.K) (t : Nat)
    (eig : ∀ x,H (T x) t = s * H x t) (b z : Line) :
    H (foldRow L T b z L) t = predict L s * H b t + residue L s * H z t := by
  have cut (k j : Nat) (hj : k+j=L) :
      (S (term L s) j) * H b t + term L s j * H (foldRow L T b z k) t =
      predict L s * H b t + residue L s * H z t := by
    induction k generalizing j with
    | zero => simp [←hj,foldRow,predict,residue]
    | succ k ih =>
      have h:(Nat.cast L:σ.K)-Nat.cast k=Nat.cast j+1:=by
        symm;apply apart;rw [←hj,natCast_add,natCast_succ,add_comm,←add_assoc,add_comm _ (1:σ.K),←add_assoc,add_comm (1:σ.K)]
      rw [←ih (j+1) (by rw [←hj,Nat.succ_add,Nat.add_succ]),Venue.next,foldRow,term,gain,div_eq_mul_inv]
      simp only [Op.map_add,Op.map_smul,Pi.smul_apply,Pi.add_apply,eig,h]
      rw [show (2*Nat.cast j+1-Nat.cast L:σ.K)=Nat.cast j+1-(Nat.cast k+1) by
        rw [←hj,natCast_add,natCast_succ,twomul,add_assoc];symm;apply apart
        rw [←add_assoc,minus_plus,add_comm]]
      exact fold_dot ..
  simpa only [start,term,zero_mul,one_mul,plus_zero] using cut L 0 (Nat.add_zero _)
namespace Paid
open Pro8.MixedLifts Pro8.PathPaid
variable [Venue.Char0]
set_option maxHeartbeats 2100000
variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port}
    {bank : Bank r ι} {N L U F : ι → Nat} {hdr : Ty}
    {head : ι → hdr.Cell} {T : ι → Op}
theorem fold_paid {V G : ι → Nat} {Z : ι → Line → Line} (inject : Bool)
    {D:ι→Line→Line} (out:Turn (antimix mode bank head) N cl D) (pos:∀i,0<L i)
    (len : Small bank.B N)
    (degree : (antimix mode bank head).FreeWord L)
    (ht : Executes mode cl bank N head T U F) (seed : Carries mode cl bank N head Z V G) :
    Carries mode cl bank N head (fun i x => D i (foldRow (L i) (T i) (if inject then x else 0) (Z i x) (L i)))
      (fun i=>V i+L i*(U i+N i+2)) (fun i=>G i+L i*F i) := by
  let K := bank.comap (Prod.fst : ι × Line → ι)
  let src (i : ι × Line) := (head i.1,Tape.tab (N i.1) i.2)
  let b : Bench mode (ι × Line) := ⟨K.B,p hdr (ary cl),src⟩
  have l : b.FreeWord (fun i=>L i.1) := degree.transfer (b:=b) (f:=Prod.fst) ⟨Can.first,Small.self _⟩
  let S := p (ary cl) (p sc sc)
  let y (i:ι×Line) := foldRow (L i.1) (T i.1) (if inject then i.2 else 0) (Z i.1 i.2)
  let state (i:ι×Line) (j:Nat) : (ary cl).Cell :=
    if L i.1-j=0 then Tape.tab (N i.1) (D i.1 (y i j)) else Tape.tab (N i.1) (y i j)
  let Step := During (fun i:ι×Line=>L i.1)
  let f (d:Step) := d.i.1
  let a := b.climbs (fun i=>L i.1) S (mark (fun i=>L i.1) state)
  have tile : Now a _ _ := Can.second.snd
  have live : a.Now (ary cl) (fun d=>Tape.tab (N (f d)) (y d.i d.j)) :=
    tile.fst.congr fun d=>by change state d.i d.j=_;exact ite_eq_right (ne_of_gt (Nat.sub_pos_of_lt d.hj))
  have den:=tile.snd.fst.inv fun d e=>ne_of_gt d.hj (cast_inj.mp (subnull e))
  have pre:=(runAt ht f Can.first.fst live).fork
    (Able.of_can (den.pair (tile.snd.fst.sub tile.snd.snd)))
  let r:=held pre
  have ax:Now r _ _:=Can.second.fst
  have w : r.FreeWord (fun d=>N (f d)) := ⟨(Can.len ax (len.reindex f)).toPoly _,len.reindex f⟩
  have E : r.FreeReads a id := ⟨Can.first,Small.self _⟩
  have bias : Now (r.scan (fun d=>N (f d))) (c cl)
      (fun t=>(if inject then t.i.i.2 else (0:Line)) t.j) := by
    cases inject
    · exact Can.zero
    · exact lane (x:=fun d=>d.i.2) w Can.first.fst.snd
  let X (d:Step):=y d.i (d.j+1)
  have read:(r.scan (fun d=>N (f d))).Now (c cl) (fun t=>X t.i t.j) :=
    bias.add (Can.first.snd.snd.fst.mul
      ((lane w ax).add (Can.first.snd.snd.snd.mul (lane w (live.transfer E)))))
  have j:a.FreeWord During.j:=⟨Can.second.fst,l.small.during⟩
  have rem:=(l.transfer (FreeReads.climbs b _ (mark (fun i=>L i.1) state))).sub (j.add (.wc 1))
  have finish:=out (x:=X) (f:=f) ⟨Can.first.fst.fst,Small.self _⟩ read
  have step:r.Moves (fun d=>N (f d)) (ary cl) (fun d=>state d.i (d.j+1)) :=
    ((rem.transfer E).toMoves.anyCost.branch
      (arrayNow (t:=c cl) w (fun d=>D (f d) (X d)) finish)
      (arrayNow (t:=c cl) w X read))
  have run:=timed (bank:=K) (hdr:=p hdr (ary cl)) (t:=ary cl)
    (U:=fun i=>U i.1+N i.1) (G:=fun i=>F i.1) l state (seed.cong (fun _=>rfl)
    (fun i=>by unfold state;rw [Nat.sub_zero,ite_eq_right (ne_of_gt (pos _))];rfl)) (pre.save (Able.of_can step))
  exact run.cong (fun _=>rfl) (fun i=>by unfold state;rw [Nat.sub_self,ite_eq_left rfl])
def work (L N U : Nat) := 2*(L*U+2*L)+(2*L+1)*N
def Release (mode : Bool) (cl : Paint) (bank : Bank r ι)
    (N : ι → Nat) {hdr:Ty} (head:ι→hdr.Cell) (a:ι→Line→Line) (W Z:ι→Nat) :=
  ∀ ⦃x C J⦄, Carries mode cl bank N head x C J →
    Feed mode cl (bank.comap Prod.fst) (hdr:=p hdr (ary cl))
      (fun t:ι×Line=>(head t.1,Tape.tab (N t.1) t.2)) (fun t=>N t.1)
      (fun t=>a t.1 (x t.1 t.2)) (fun t=>C t.1+W t.1) (fun t=>J t.1+Z t.1)
theorem corrected {V G : ι → Nat} {R : ι → Line → Line} {scale : ι → σ.K}
    {D : ι → Line → Line}
    (len : Small bank.B N)
    (degree : (antimix mode bank head).FreeWord L)
    (factor : (antimix mode bank head).Now sc scale)
    (ht : Executes mode cl bank N head T U F)
    (repair : Release mode cl bank N head R V G)
    (pos:∀i,0<L i) (out : Turn (antimix mode bank head) N cl D) :
    Carries mode cl bank N head (fun i x => D i (correctedOp (L i) (T i) (R i) (scale i) x))
      (fun i=>work (L i) (N i) (U i)+V i)
      (fun i=>2*L i*F i+G i) := by
  let K := bank.comap (Prod.fst : ι × Line → ι)
  let b := antimix (s:=p hdr (ary cl)) mode K (fun i=>(head i.1,Tape.tab (N i.1) i.2))
  have E : b.FreeReads (antimix mode bank head) Prod.fst := ⟨Can.first,Small.self _⟩
  let q i := residueOp (L i) (T i)
  have Q := fold_paid (V:=fun _=>0) (G:=fun _=>0) (Z:=fun _ x=>x) false .skip pos len degree ht (Able.of_can Can.second)
  obtain ⟨n,s,y,v,get⟩:=repair Q
  let t:=b.extend s y
  have e:=FreeReads.extend (t:=s) b y
  let z i x := x + scale i • R i (q i x)
  have seed : Carries mode cl bank N head z (fun i=>0+L i*(U i+N i+2)+V i+N i) (fun i=>0+L i*F i+G i+0) :=
    v.save (Able.of_can (arrayNow (t:=Ty.c cl) (n.transfer e) (fun i=>z i.1 i.2)
      ((lane (x:=Prod.snd) (n.transfer e) Can.first.snd).add
        ((factor.transfer ((FreeReads.scan t _).next (e.next E))).mul get))))
  refine (fold_paid true out pos len degree ht seed).mono (fun i=>?_) (fun i=>?_)
  · simp only [work,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_assoc];omega
  · simp only [Nat.mul_assoc];omega
end Paid
end Pro9.B10.Sparse
namespace Pro8.JordanPath
theorem wedge {x z:Op} (y:Op) (h:x*z= -(z*x)) :
    x*y*z-z*(x*y)=x*(y*z+z*y) := by
  rw [left_distrib,←mul_assoc,←mul_assoc,←mul_assoc,h,neg_mul,sub_eq_add_neg]
end Pro8.JordanPath
namespace Pro8.JordanProduct
theorem restore [Venue.Char0] (k : Nat) (v : Line) :
    ((2:σ.K)⁻¹)^k • ((2:σ.K)^k • v) = v := by
  funext i
  rw [Pi.smul_apply,Pi.smul_apply,←mul_assoc,←mul_pow,
    inv_mul_cancel two_ne_zero,one_pow,one_mul]
end Pro8.JordanProduct
namespace Pro8.JordanTape
abbrev TapeTy (cl : Paint) := a (c cl)
end Pro8.JordanTape
end
section
namespace Pro8.Tree
open Pro8.JordanWigner (gamma skew square)
open Pro8.JordanPath
set_option maxHeartbeats 1000000
variable [σ:Venue] {k r i j:Nat}
def twist (i:Nat) (x:Op):=if i%2=1 then -x else x
def edge (k:Nat) (B:Nat→Op) (i j:Nat) :=
 if 0<j ∧ j<k then twist i (B j*B i) else 0
def bank (k:Nat) (B:Nat→Op) :=
 S (fun i=>edge k B (i/2) (2*i)+edge k B (i/2) (2*i+1)) (((k+3)/4)*2)
structure Laws (k:Nat) (B:Nat→Op) : Prop where
 sq : ∀ i<k,B i*B i=twist i 1
 skew : ∀ i<k,∀ j<k,i≠j→B i*B j= -(B j*B i)
variable {B:Nat→Op} (q:Laws k B)
include q
theorem walk (hr:r≤k) (even:r%2=0) : Path.ad (bank k B) (S B r)=(2:σ.K) • S B (min (4*r) k):=by
 let X:=S B r
 let f j:=if j<min (4*r) k then B j else 0
 have e {i}(hi:i<k):B i*X+X*B i=if i<r then twist i (1+1) else 0:=by
  unfold X
  rw [S_lmul,S_mul,←S_add,←S_delta (fun i=>twist i (1+1))]
  refine S_congr fun j hj=>?_
  split
  · subst j; rw [q.sq i hi]; unfold twist;split;rw [neg_plus];rfl
  · rw [q.skew i hi j (lt_of_lt_of_le hj hr) (by omega),neg_add_cancel]
 have a {i j}(hi:i<k)(l:4*i≤j)(u:j≤4*i+3):
     edge k B i j*X-X*edge k B i j=
       (f j+f j)-(if j<r then twist i (twist j (B i+B i)) else 0):=by
  unfold edge f
  by_cases z:j=0
  · subst j;have :i=0:=by omega
    subst i;by_cases h:0<r <;> simp [h,twist,zero_mul,mul_zero,diagonal,add_zero,show (0<min (4*r) k)↔(0<r) by omega]
  by_cases h:j<k
  · rw [ite_eq_left ⟨by omega,h⟩]; simp only [show (j<min (4*r) k)↔(i<r) by omega]
    have v:B j*B i*X-X*(B j*B i)=B j*(B i*X+X*B i)-(B j*X+X*B j)*B i:=by
     rw [left_distrib,right_distrib,←mul_assoc,←mul_assoc,←mul_assoc (B j),add_comm (B j*X*B i),add_cut]
    rw [e (i:=i) (by omega),e h] at v
    rw [show twist i (B j*B i)*X-X*twist i (B j*B i)=twist i (B j*B i*X-X*(B j*B i)) by unfold twist;split;rw [neg_mul,mul_neg,sub_eq_add_neg,sub_eq_add_neg,neg_plus];rfl,v]
    by_cases g:i%2=1 <;> by_cases m:j<r <;> by_cases b:i<r <;> by_cases c:j%2=1 <;>
      simp only [twist,g,m,b,c,ite_false,ite_true,zero_mul,mul_zero,mul_neg,neg_mul,
        left_distrib,right_distrib,mul_one,one_mul,sub_eq_add_neg,neg_plus,opp,plus_zero,show -(0:Op)=0 by rw [←zero_sub,diagonal]]
  · simp [h,mul_zero,zero_mul,add_zero,show ¬j<r by omega,show ¬j<min (4*r) k by omega,diagonal]
 have lens:S f ((((k+3)/4)*2)*2)=S B (min (4*r) k):=
  S_prefix B (by omega)
 rw [Path.ad,bank,S_mul,S_lmul,←S_sub,Op.dbl,←lens,blocks f,←S_add]
 refine S_congr fun i hi=>?_
 rw [right_distrib,left_distrib,spread,a (i:=i/2) (by omega) (by omega) (by omega),a (i:=i/2) (by omega) (by omega) (by omega),
  ←spread]
 simp only [show (2*i+1<r)↔(2*i<r) by omega]
 have t (v:Op):twist (i/2) (twist (2*i) v)+twist (i/2) (twist (2*i+1) v)=0:=by
  simp only [twist,show (2*i)%2=0 by omega,show (2*i+1)%2=1 by omega]
  split <;> simp [opp,add_comm] <;> exact (add_comm ..).trans (neg_add_cancel _)
 rw [show (if 2*i<r then twist (i/2) (twist (2*i) (B (i/2)+B (i/2))) else 0)+
          (if 2*i<r then twist (i/2) (twist (2*i+1) (B (i/2)+B (i/2))) else 0)=0 from by split;exact t _;exact add_zero _]
 rw [rotate,sub_eq_add_neg,show -(0:Op)=0 by rw [←zero_sub,diagonal],add_zero,Nat.mul_comm i]
 simp only [Venue.next,start,Nat.add_zero,plus_zero]
theorem tree {h:Nat} (even:r%2=0)(lower:4^(h-1)*r≤k)(top:k≤4^h*r):
    Path.iter (bank k B) h (S B r)=(2:σ.K)^h • S B k:=by
 have u (j:Nat)(l:j≤h):Path.iter (bank k B) j (S B r)=(2:σ.K)^j • S B (min (4^j*r) k):=by
  induction j with
  | zero=>rw [Path.iter,pow_zero,Nat.pow_zero,Nat.one_mul,Nat.min_eq_left
     ((Nat.le_mul_of_pos_left _ (Nat.pow_pos (n:=h-1) (by decide))).via lower),Op.smul_one]
  | succ j ih=>
    have s:4^j*r≤k:=(Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (show j≤h-1 by omega))).via lower
    rw [Path.iter,ih (by omega),Nat.min_eq_left s,←show ∀ a b, Path.jaw a a b=Path.ad a b from fun _ _=>rfl,
     Path.jaw_smul,show Path.jaw (bank k B) (bank k B) (S B (4^j*r))=_ from walk q s (by rw [Nat.mul_mod,even];simp),
     pow_succ,Op.smul_mul_smul,Nat.pow_succ,show 4^j*4*r=4*(4^j*r) by ac0]
 rw [u h (le_refl _),Nat.min_eq_right top]
end Pro8.Tree
namespace Pro8.Path
variable [σ:Venue]
theorem pencil [Venue.Char0] (m:Nat) (T:Nat→Op) (n:Nat) (D:Nat→Op) (g:Nat→Nat)
    (inside:∀j<n,g j<m) (unit:∀i<m,T i*T i=1)
    (apart:∀i<m,∀j<m,i≠j→Commute (T i) (T j))
    (away:∀i<m,∀j<n,i≠g j→Commute (T i) (D j)):
    S D n - (2:σ.K)⁻¹ • iter (S T m) 2 (S D n)=
      S (fun j=>T (g j)*D j*T (g j)) n:=by
  let A:=S T m
  have spread (X:Nat→Op):ad A (S X n)=S (fun j=>ad A (X j)) n:=jaw_sum A A X n
  change S D n-(2:σ.K)⁻¹ • ad A (ad A (S D n))=_
  rw [spread,spread,←Op.sum_smul,←S_sub]
  refine S_congr fun j h=>?_
  have u:=inside j h
  have e (B:Op) (p:∀i<m,i≠g j→Commute (T i) B):ad A B=ad (T (g j)) B:=by
    rw [ad,show A=S T m from rfl,S_mul,S_lmul,←S_sub]
    refine S_pick u ?_
    intro i hi ne;rw [(p i hi ne).eq,diagonal]
  rw [e _ (fun i hi=>away i hi j h),e _ (fun i hi ne=>by
    have c:=apart i hi _ u ne
    have d:=away i hi j h ne
    exact (c.mul_right d).sub_right (d.mul_right c))]
  have sq:=unit _ u
  rw [show ad (T (g j)) (ad (T (g j)) (D j))=(2:σ.K) • (D j - T (g j)*D j*T (g j)) by
        rw [ad,ad,Op.mul_sub,Op.sub_mul,←mul_assoc,sq,one_mul,mul_assoc (D j),sq,
          mul_one,←mul_assoc,Op.dbl,sub_eq_add_neg _ (_-_),oppminus],
      ←Op.smul_mul_smul,inv_mul_cancel two_ne_zero,Op.smul_one,minusminus]
end Pro8.Path
namespace Pro8.Match
variable [σ:Venue]
open Pro8.WeightedAdjacency (signed)
def sign (p q x : Nat) := signed x p * signed x q
def countBits (x n : Nat) := Bill.total (fun i=>if x.testBit i then 1 else 0) n
theorem parity (n : Nat) : (-1:σ.K)^(n%2) = (-1:σ.K)^n := by
  have h (m:Nat):(-1:σ.K)^(2*m)=1:=by
    rw [Nat.two_mul,pow_add,←mul_pow,neg_mul,mul_neg,opp,one_mul,one_pow]
  conv => rhs; rw [←Nat.mod_add_div n 2, pow_add,h,mul_one]
def phase (n : Nat) : σ.K := (-1)^(n/2)
private theorem phase_unit (n : Nat) : phase n * phase n = 1 := by
  rw [phase,←pow_add,←two_mul,←parity,Nat.mul_mod_right,pow_zero]
theorem phase_flip [Venue.Char0] {n i : Nat} (hi : i<n) (x : Nat) :
    phase (countBits x n+1) * phase (countBits (WeightedAdjacency.flip x i) n)=
      if x.testBit i then -1 else 1 := by
  have c (s n:Nat):(Nat.cast (countBits s n):σ.K)=WeightedAdjacency.subset n WeightedAdjacency.unity s:=by
    rw [countBits,Pro8.Hinge.liftS,WeightedAdjacency.subset]
    exact S_congr fun j _=>by cases s.testBit j <;> simp [WeightedAdjacency.unity,natCast_one,natCast_zero]
  have e:=WeightedAdjacency.delta hi WeightedAdjacency.unity x
  rw [←c,←c] at e
  cases q:x.testBit i <;>simp [q,WeightedAdjacency.unity] at e
  · have a:=congrArg Neg.neg e
    rw [oppminus,opp] at a
    have h:countBits (WeightedAdjacency.flip x i) n=countBits x n+1:=cast_inj.mp ((reverse_eq a).trans (natCast_succ _).symm)
    rw [h,phase_unit];rfl
  · have h:countBits x n=countBits (WeightedAdjacency.flip x i) n+1:=cast_inj.mp ((reverse_eq e).trans (natCast_succ _).symm)
    rw [h,phase,Nat.add_div_right _ (by decide : 0<2),pow_succ,mul_neg,mul_one,neg_mul]
    exact congrArg Neg.neg (phase_unit _)

theorem edge_phase [Venue.Char0] {n i : Nat} (hi : i<n) (w : WeightedAdjacency.Line) (x : Nat) :
    phase (countBits x n+1) * phase (countBits (WeightedAdjacency.flip x i) n) *
      (WeightedAdjacency.subset n w (WeightedAdjacency.flip x i)-WeightedAdjacency.subset n w x) = w i := by
  rw [phase_flip hi,←oppminus,WeightedAdjacency.delta hi]
  cases x.testBit i <;>simp [neg_mul,opp,one_mul]
end Pro8.Match
end
section
namespace Pro8.JordanProduct
open Pro8.JordanWigner (generator square skew)
open Pro8.JordanPath
set_option maxHeartbeats 1350000
variable {m a n i j : Nat}
def bit (m d i:Nat):=m*d+i
theorem different (j:Nat) {d e:Nat} (hi:i<m) (h:d<e) : bit m d i<bit m e j:=by
  have l:=Nat.add_lt_add_left hi (m*d)
  rw [←Nat.mul_succ] at l
  exact lt_of_lt_of_le l (le_trans (Nat.mul_le_mul_left m h) (le_add_right ..))
variable [σ:Venue]
def sign (m a d i:Nat):=generator a (bit m d i)
structure Chart (m a n:Nat) where
 factor : Nat→Nat→Nat→Op
 weight : Nat→Op
 ff : ∀ d e i j k l,d<e→e<n→i<m→j<m→k<m→l<m→Commute (factor d i j) (factor e k l)
 fw : ∀ d i j k,d<n→i<m→j<m→k<m→Commute (factor d i j) (weight k)
 tf : ∀ d e i j k,d≤n→e<n→i<m→j<m→k<m→Commute (sign m a d i) (factor e j k)
 tw : ∀ d i j,d≤n→i<m→j<m→Commute (sign m a d i) (weight j)
variable (c:Chart m a n)
def word:Nat→Nat→Op
 |0,_=>1
 |d+1,i=>S (fun j=>c.factor d i j*word d j) m
theorem word_comm {x:Op} (d:Nat) (i:Nat)(hi:i<m) (f:∀r<d,∀j<m,∀k<m,Commute x (c.factor r j k)):
 Commute x (word c d i):=by
 induction d generalizing i with
 |zero=>exact Commute.one_right _
 |succ d ih=>exact Commute.sum_right _ _ _ fun k hk=>(f d (lt_succ_self _) i hi k hk).mul_right (ih k hk fun r p=>f r (lt_succ_of_lt p))
def link (d i k:Nat):=sign m a (d+1) i*sign m a d k*c.factor d i k
def stage (d:Nat):=S (fun i=>S (link c d i) m) m
def layer (d:Nat):=S (fun i=>sign m a d i * word c d i) m
def finish:=S (fun i=>c.weight i*sign m a n i) m
def Chart.earlier:=S (stage c) n
def Chart.marker:=layer c 0
def Chart.output:=S (fun i=>word c n i*c.weight i) m
open Path
private theorem sandwich {d e j k:Nat} (h:d≤e)(r:k<m)(X Y:Op):
 X*(sign m a e j*sign m a d k+sign m a d k*sign m a e j)*Y=
 if d=e ∧ j=k then (2:σ.K) • (X*Y) else 0:=by
 unfold sign
 split
 · next u=>obtain ⟨rfl,rfl⟩:=u;rw [square,left_distrib,mul_one,right_distrib,Op.dbl]
 next u=>
 have z:bit m e j≠bit m d k:=by
   rcases Nat.lt_or_eq_of_le h with h|rfl
   · exact ne_of_gt (different j r h)
   exact fun v=>u ⟨rfl,Nat.add_left_cancel v⟩
 rw [skew a _ _ z,neg_add_cancel,mul_zero,zero_mul]
theorem hit {d e i j k:Nat}(hd:d≤e)(h:e<n)(p:i<m)(q:j<m)(r:k<m):
 jaw (link c e i j) (link c e i j) (sign m a d k)=if d=e ∧ j=k
 then (2:σ.K) • (sign m a (e+1) i*c.factor e i j) else 0:=by
 have t:=c.tf d e k i j (Nat.le_trans hd (le_of_lt h)) h r p q
 rw [link,jaw,mul_assoc _ (c.factor ..),←t.eq,←mul_assoc,←mul_assoc (sign m a d k),
   ←Op.sub_mul]
 unfold sign
 rw [wedge _ (skew a (bit m (e+1) i) (bit m d k) (ne_of_gt (different i r (show d<e+1 by omega))))]
 exact sandwich hd r _ _
theorem pulse {d:Nat}(h:d≤n){u v:Op}
 (l:∀e<d,∀i<m,u*sign m a e i=sign m a e i*v)
 (f:∀e<d,∀i<m,∀j<m,Commute u (c.factor e i j)∧Commute v (c.factor e i j)):
 jaw u v (iter c.earlier d c.marker)=(2:σ.K)^d •
   S (fun i=>jaw u v (sign m a d i)*word c d i) m:=by
 induction d generalizing u v with
 |zero=>simp only [iter,Chart.marker,layer,word,mul_one,jaw_sum,pow_zero,Op.smul_one]
 |succ d ih=>
  let Y:=iter c.earlier d c.marker
  have b:=le_of_lt (show d<n from h)
  have z:jaw u v Y=0:=by
    rw [show Y=iter _ _ _ from rfl,ih b (fun _ a=>l _ (lt_succ_of_lt a)) (fun _ a=>f _ (lt_succ_of_lt a)),S_null (fun i hi=>by rw [jaw,l d (lt_succ_self _) i hi,diagonal,zero_mul])]
    exact Op.point fun _ _=>mul_zero _
  have g (e:Nat)(t:e<n)(i:Nat)(p:i<m)(j:Nat)(q:j<m):
      jaw u v (ad (link c e i j) Y)=if e=d then
       (2:σ.K)^(d+1) • (jaw u v (sign m a (d+1) i)*(c.factor d i j*word c d j)) else 0:=by
    by_cases w:e<d
    · have m:=l _ (Nat.succ_lt_succ w) i p
      have a:=l _ (lt_succ_of_lt w) j q
      have r:=f _ (lt_succ_of_lt w) i p j q
      rw [ite_eq_right (ne_of_lt w)]
      exact jaw_mute (Commute.mul_right (by rw [Commute,←mul_assoc,m,mul_assoc,turn (by exact square ..) a,mul_assoc]) r.1)
        (Commute.mul_right (by rw [Commute,←mul_assoc,turn (by exact square ..) m,mul_assoc,a,mul_assoc]) r.2) z
    have G (s:Nat)(a:s<d)(x:Nat)(r:x<m)(y:Nat)(v:y<m):Commute (link c e i j) (c.factor s x y):=
      ((c.tf _ _ _ _ _ t (lt_of_lt_of_le a b) p r v).mul_left
       (c.tf _ _ _ _ _ (le_of_lt t) (lt_of_lt_of_le a b) q r v)).mul_left
       (c.ff _ _ _ _ _ _ (by omega) t r v p q).symm
    have H:=ih b (u:=link c e i j) (v:=link c e i j)
     (fun s a x r=>subnull ((hit c (by omega) t p q r).trans (ite_eq_right (by omega))))
     (fun s a x r y v=>⟨G s a x r y v,G s a x r y v⟩)
    change jaw u v (jaw _ _ _)=_
    rw [H,S_pick q (fun k r h=>by rw [hit c (by omega) t p q r,ite_eq_right (by omega),zero_mul]),hit c (by omega) t p q q]
    split
    · next a =>
      obtain ⟨rfl,_⟩:=a
      have m:Commute v (c.factor d i j*word c d j):=(f d (lt_succ_self _) i p j q).2.mul_right
        (word_comm c d j q fun s a x r y b=>(f s (lt_succ_of_lt a) x r y b).2)
      rw [ite_eq_left rfl,Op.smul_mul,←Op.smul_mul_smul,←pow_succ,jaw_smul,mul_assoc,jaw,
        mul_assoc _ _ v,←m.eq,←mul_assoc u,←mul_assoc _ v,←Op.sub_mul];rfl
    rw [ite_eq_right (by omega),zero_mul,jaw_smul,jaw_zero]
    exact Op.point fun _ _=>mul_zero _
  change jaw u v (ad (S (stage c) n) Y)=_
  simp only [stage,ad,S_lmul,S_mul,←S_sub,jaw_sum] at g ⊢
  rw [S_pick h (fun e t w=>S_null fun i p=>S_null fun j q=>(g e t i p j q).trans (ite_eq_right w)),←Op.sum_smul]
  refine S_congr fun i p=>?_
  rw [word,S_lmul,←Op.sum_smul]
  exact S_congr fun j q=>(g d h i p j q).trans (ite_eq_left rfl)
theorem charge :
    let W:=finish c
    let B:=Path.iter c.earlier n c.marker
    W*B+B*W=(2:σ.K)^(n+1) • c.output:=by
  intro W B
  unfold W finish
  rw [S_lmul,S_mul,←S_add,Chart.output,←Op.sum_smul]
  refine S_congr fun i p=>?_
  have r (d:Nat)(t:d≤n)(j:Nat)(q:j<m):
      jaw (c.weight i*sign m a n i) (-(c.weight i*sign m a n i)) (sign m a d j)=
      if d=n ∧ j=i then (2:σ.K) • c.weight i else 0:=by
    rw [skewed,←mul_assoc (sign m a d j),(c.tw d j i t q p).eq,mul_assoc,mul_assoc,←left_distrib]
    simpa only [mul_one,@eq_comm Nat i j] using sandwich (a:=a) (j:=i) t q (c.weight i) 1
  have f d t j q k v:=((c.fw d j k i t q v p).symm.mul_left (c.tf n d i j k (le_refl _) t p q v))
  rw [←skewed,pulse c (le_refl _)
    (fun d t j q=>subnull ((r d (le_of_lt t) j q).trans (ite_eq_right (by omega))))
    (fun d t j q k v=>⟨f d t j q k v,(f d t j q k v).neg_left⟩),
    S_pick p (fun j q h=>by rw [r n (le_refl _) j q,ite_eq_right (by omega),zero_mul]),
    r n (le_refl _) i p,ite_eq_left ⟨rfl,rfl⟩,Op.smul_mul,←Op.smul_mul_smul,←pow_succ,
    (word_comm c n i p fun d t j q k v=>(c.fw d j k i t q v p).symm).eq]

end Pro8.JordanProduct
end
end
end


section
open Nat (add_mod div_eq_of_lt le_add_right le_of_lt le_refl le_trans lt_of_lt_of_le min_eq_right
  mod_eq_of_lt mod_lt mul_le_mul_left mul_succ pow_le_pow_right two_pow_pos xor_assoc xor_comm
  xor_lt_two_pow xor_self zero_xor)
open OAI.PowerSaving.RAM.SumRing
section
open OAI.PowerSaving.RAM Venue
variable [F:Venue]
namespace OAI.PowerSaving.RAM.Venue
theorem P_delta (f:Nat→F.K) (k n:Nat) :
    P (fun j=>if j=k then f j else 1) n=if k<n then f k else 1 := Ranges.delta f k n
theorem S_power (n:Nat) : S (fun _=>1) (2^n)=(2:F.K)^n := by
  induction n with
  | zero => rw [Nat.pow_zero,pow_zero,next,start,add_comm,add_zero]
  | succ n ih=>rw [Nat.pow_succ,Nat.mul_two,cat,ih,pow_succ,two_add,left_distrib,mul_one]
end OAI.PowerSaving.RAM.Venue
namespace Pro8
namespace Shear
section
omit F
theorem field_trunc {f j a : Nat} (fit : j+f≤a) (x : Nat) :
    field f j (x%2^a) = field f j x := by
  rw [field_cut,field_cut f j x,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 fit)]
theorem nest {a b p h:Nat} (e:p+h≤a) (x:Nat):
    field h p (field a b x)=field h (b+p) x:=by
  change field h p (x/2^b%2^a)=_
  rw [field_trunc e,field,field,Nat.div_div_eq_div_mul,Nat.pow_add]
end
theorem chi_xor (f x y z:Nat) : chi f x (y ^^^ z)=chi f x y*chi f x z := by
  rw [chi,chi,chi,←P_mul]
  refine P_congr fun i _=>?_
  rw [Nat.testBit_xor]
  have e:(-1:F.K)* -1=1:=by
    rw [neg_mul,one_mul,opp]
  cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> simp [e,mul_one,one_mul]
@[simp] theorem chi_zero (f x:Nat) : chi f x 0=1 := by simp [chi,P_one]
theorem chi_unit (f x y:Nat) : chi f x y*chi f x y=1 := by rw [←chi_xor,xor_self,chi_zero]
end Shear
namespace Bare
open JointSelector Shear
variable {f j u v : Nat}
theorem xor_sum (hu:u<2^f) (g:Nat→F.K) :
    S (fun x=>g (x ^^^ u)) (2^f)=S g (2^f) := by
  have r (x:Nat) (h:x<2^f) : x ^^^ u<2^f ∧ (x ^^^ u) ^^^ u=x :=
    ⟨xor_lt_two_pow h hu,by simp [xor_assoc]⟩
  simpa using (S_lens g (· ^^^ u) (· ^^^ u) (fun _=>True)
    (fun i hi=>⟨(r i hi).1,trivial,(r i hi).2⟩) (fun i hi _=>r i hi)).symm
theorem sum_chi [Venue.Char0] (hu:u<2^f) :
    S (chi f u) (2^f)=if u=0 then (2:F.K)^f else 0 := by
  by_cases h:u=0
  · rw [ite_eq_left h,h,←S_power];exact S_congr fun i _=>by rw [chi_swap,chi_zero]
  have p : ∃ i, i<f ∧ u.testBit i=true := by
    apply Classical.byContradiction;intro z;apply h;apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi:i<f
    · simp;exact Bool.eq_false_iff.mpr fun t=>z ⟨i,hi,t⟩
    · simp [Nat.testBit_lt_two_pow (lt_of_lt_of_le hu
        (pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)))]
  obtain ⟨i,hi,hit⟩:=p
  have b:chi f u (2^i)= -1:=by
    refine Eq.trans ?_ ((P_delta (fun _=> -1) i f).trans (ite_eq_left hi))
    refine P_congr fun j _=>?_
    by_cases t:j=i
    · subst j;simp [hit]
    · simp [t,Ne.symm t]
  have e:=xor_sum (Nat.pow_lt_pow_right (by decide:1<2) hi) (chi f u)
  simp only [chi_xor,b,←S_mul] at e
  rw [ite_eq_right h]
  rw [mul_neg,mul_one] at e
  generalize S (chi f u) (2^f)=z at *
  have g : z+z=0:=by simpa only [e] using neg_add_cancel z
  apply cancel two_ne_zero
  rw [twomul,g,mul_zero]
theorem orthogonal [Venue.Char0] (hu:u<2^f) (hv:v<2^f) :
    S (fun x=>chi f u x*chi f v x) (2^f)=if u=v then (2:F.K)^f else 0 := by
  have a:=sum_chi (xor_lt_two_pow hu hv)
  simp only [ListCode64.zero_iff] at a
  rw [←a]
  exact S_congr fun _ _=>by rw [chi_swap f u,chi_swap f v,←chi_xor,chi_swap]
def shift (j u:Nat) : Op := Bare.pull (update j u)
def K (f j:Nat) : Op :=
  ((2:F.K)^f)⁻¹ • S (fun u=>S (fun v=>
    chi f u v • (shift j u * shift (j+f) v)) (2^f)) (2^f)
def T (m f:Nat) := S (fun i=>K f (2*f*i)) m
theorem K_apply (f j:Nat) (x:Line) (t:Nat) :
    K f j x t=((2:F.K)^f)⁻¹ * S (fun u=>S (fun v=>
      chi f u v*x (update (j+f) v (update j u t))) (2^f)) (2^f) := by
  simp only [K,Op.smul_apply,Pi.smul_apply,Op.sum_apply];rfl
def weighted (m f:Nat) (lam:Nat→Nat→F.K) : Op :=
  S (fun i=>ChargedChart.diag (lam i)*K f (2*f*i)) m
end Bare
end Pro8
namespace Pro8.Slab
open Pro8.JointSelector Pro8.Shear
def H (f j:Nat) : Op := S (fun v=>ChargedChart.diag
  (fun t=>chi f (field f j t) (field f j t ^^^ v))*Bare.shift j v) (2^f)
theorem H_delta (f j:Nat) (x:Line) (t:Nat) :
    H f j x t=S (fun v=>chi f (field f j t) (field f j t ^^^ v)*x (update j v t)) (2^f) := by rw [H,Op.sum_apply];rfl
theorem H_apply (f j:Nat) (x:Line) (t:Nat) :
    H f j x t=S (fun v=>chi f (field f j t) v*x (update j (field f j t ^^^ v) t)) (2^f) := by
  rw [H_delta,←Bare.xor_sum (field_lt f j t)
    (fun v => chi f (field f j t) (field f j t ^^^ v) * x (update j v t))]
  refine S_congr fun v _ => ?_
  rw [xor_comm v (field f j t),←xor_assoc,xor_self,zero_xor]
omit F in
theorem field_change {f j t v : Nat} (hv : v<2^f) :
    field f j (update j (field f j t ^^^ v) t) = v := by
  rw [change_here (xor_lt_two_pow (field_lt f j t) hv),
    ←xor_assoc,xor_self,zero_xor]
theorem duplex (f j:Nat) (p:Nat→Nat) (A:Nat→Nat) (x:Line) (t:Nat)
    (leg : ∀ u < 2^f, p (update j (field f j t ^^^ u) t) =
      update j (field f j t ^^^ u) (A u))
    (hold : ∀ u < 2^f, field f j (A u) = field f j t) :
    H f j (fun y=>H f j x (p y)) t =
      S (fun u=>S (fun v=>chi f u v*x (update j v (A u))) (2^f)) (2^f) := by
  rw [H_apply]
  refine S_congr fun u hu => ?_
  rw [leg u (hu),H_apply,change_here
    (xor_lt_two_pow (field_lt ..) (hu)),hold u (hu),
    ←xor_assoc,xor_self,zero_xor,S_lmul,
    ←Bare.xor_sum (field_lt f j t) (fun v => chi f u v * x (update j v (A u)))]
  refine S_congr fun v _ => ?_
  rw [Bare.change_join,xor_comm u v,xor_assoc v u,xor_comm (field f j t) u,
    ←xor_assoc u,
    xor_self,zero_xor,chi_xor,chi_swap f (field f j t),←mul_assoc,
    mul_comm (chi f u (field f j t))]
theorem H_square [Venue.Char0] (f j:Nat) : H f j*H f j=((2:F.K)^f) • (1:Op) := by
  refine Op.point fun x t=>?_
  change H f j (fun y=>H f j x (id y)) t=(2:F.K)^f*x t
  rw [duplex f j id (fun _=>t) x t (fun _ _=>rfl) (fun _ _=>rfl),S_comm]
  have p (v:Nat) (h:v<2^f) :
      S (fun u=>chi f u v*x (update j v t)) (2^f)=(if v=0 then (2:F.K)^f else 0)*x (update j v t) := by
    rw [←S_mul,←Bare.sum_chi h]
    exact congrArg (· * x (update j v t)) (S_congr fun _ _=>chi_swap ..)
  rw [S_congr p,S_pick (k:=0) (two_pow_pos _)]
  · simp [update]
  · intro v _ e;rw [ite_eq_right e,zero_mul]
theorem chi_cut (n r x v : Nat) {u : Nat} (hu : u<2^n) :
    chi (n+r) x (u+2^n*v) = chi n x u * chi r (x/2^n) v := by
  rw [chi_div,Nat.add_mul_div_left _ _ (two_pow_pos _),div_eq_of_lt hu,
    Nat.zero_add,chi_swap n,←chi_trunc,Nat.add_mul_mod_self_left,chi_trunc,chi_swap n]
theorem H_window (n a:Nat) (x:Line) (t:Nat) :
    H n a x t=S (fun i=>chi n (t/2^a) i*
      x (t%2^a+2^a*(i+2^n*(t/2^a/2^n)))) (2^n) := by
  rw [H_apply]
  refine S_congr fun i hi => ?_
  rw [change_formula (xor_lt_two_pow (field_lt ..) hi),
    ←xor_assoc,xor_self,zero_xor,field,chi_trunc]
theorem H_floor (n:Nat) (x:Line) (t:Nat) :
    H n 0 x t=S (fun i=>chi n t i*x (i+2^n*(t/2^n))) (2^n) := by
  simp [H_window,Nat.mod_one]
theorem unroll (n r:Nat) (g:Nat→F.K) :
    S g (2^(n+r))=S (fun v=>S (fun u=>g (u+2^n*v)) (2^n)) (2^r) := by
  rw [Nat.pow_add,Nat.mul_comm,blocks]
  exact S_congr fun _ _=>S_congr fun _ _=>by rw [Nat.mul_comm,Nat.add_comm]
theorem H_below (n r:Nat) : H n 0*H r n=H (n+r) 0 := by
  refine Op.point fun x t=>?_
  rw [Op.mul_apply,H_floor,H_floor,unroll,S_comm (n:=2^r)]
  refine S_congr fun u hu=>?_
  rw [H_window,S_lmul]
  refine S_congr fun v _=>?_
  rw [chi_cut _ _ _ _ hu,Nat.add_mul_div_left _ _ (two_pow_pos _),
    div_eq_of_lt hu,Nat.zero_add,Nat.add_mul_mod_self_left,
    mod_eq_of_lt hu,Nat.div_div_eq_div_mul,Nat.pow_add,mul_assoc]
  rw [Nat.mul_add,←Nat.mul_assoc,←Nat.add_assoc]
end Pro8.Slab
namespace Pro8.JointSelector.Op
theorem sum_map (A:Op) (a:Nat→Op) (n:Nat) (x:Line) (t:Nat) :
    A (S a n x) t=S (fun i=>A (a i x) t) n := (congrArg (fun U:Op=>U x t) (S_lmul A a n)).trans (sum_apply _ _ x t)
end Pro8.JointSelector.Op
namespace Pro9.B10.Sparse
open Pro8 Pro8.Shear Pro8.Slab Pro8.JointSelector
variable {n f j u:Nat}
theorem project (hu : u<2^f) (fit : j+f ≤ n) (t : Nat) :
    chi n (field n 0 t) (u*2^j) = chi f (field f j t) u := by
  rw [field,Nat.pow_zero,Nat.div_one,chi_trunc,field,chi_trunc,
    show n=j+(f+(n-(j+f))) by omega,chi_div,chi_div,
    Nat.mul_div_cancel _ (two_pow_pos _),div_eq_of_lt hu,
    chi_swap j,←chi_trunc j,Nat.mul_mod_left]
  simp [chi,P_one,one_mul,mul_one]

theorem shift_read (hu : u<2^f) (fit : j+f ≤ n) (x : Line) (t : Nat) :
    H n 0 (Bare.shift j u x) t = chi f (field f j t) u * H n 0 x t := by
  have hu' := mask_below hu fit
  rw [H_delta,H_delta,←Bare.xor_sum hu' (fun v => chi n (field n 0 t)
    (field n 0 t ^^^ v) * Bare.shift j u x (update 0 v t)),S_lmul]
  refine S_congr fun v _ => ?_
  have undo : Bare.shift j u x (update 0 (v ^^^ (u*2^j)) t) = x (update 0 v t) := by
    change x (update j u (update 0 (v ^^^ (u*2^j)) t)) = _
    simp [update,xor_assoc]
  rw [undo,←xor_assoc,chi_xor,project hu fit]
  rw [mul_assoc,mul_left_comm]

def frequency (f j t : Nat) := chi f (field f j t) (field f (j+f) t)

variable [Venue.Char0]
theorem square_nz (f:Nat) : (2:F.K)^f≠0 := by
  induction f with
  | zero=>rw [pow_zero];exact Ne.symm zero_ne_one
  | succ f ih=>rw [pow_succ];exact nonz ih two_ne_zero

theorem K_read (fit:j+2*f≤n) (x:Line) (t:Nat) :
    H n 0 (Bare.K f j x) t=frequency f j t*H n 0 x t := by
  simp only [Bare.K,Op.smul_apply,Op.map_smul,Pi.smul_apply,Op.sum_map,Op.mul_apply]
  have aux (u:Nat) (hu:u<2^f) :
      S (fun v=>chi f u v * H n 0 (Bare.shift j u (Bare.shift (j+f) v x)) t) (2^f) =
      (if u=field f (j+f) t then (2:F.K)^f else 0) * (chi f (field f j t) u * H n 0 x t) := by
    rw [←Bare.orthogonal hu (field_lt ..),S_mul]
    refine S_congr fun v hv=>?_
    rw [shift_read hu (by omega),shift_read hv (by omega)]
    rw [mul_assoc,mul_left_comm (chi f (field f j t) u)]
  rw [S_congr aux,S_pick (field_lt f (j+f) t)]
  · rw [ite_eq_left rfl,←mul_assoc,inv_mul_cancel (square_nz f),one_mul];rfl
  · intro u _ h;rw [ite_eq_right h,zero_mul]
def eigen (m f:Nat) (lam:Nat→Nat→F.K) (t:Nat) :=
  S (fun i=>lam i t*frequency f (2*f*i) t) m
theorem weighted_read {m : Nat} (fit : 2*f*m≤n) (lam : Nat → Nat → F.K)
    (outside : ∀ i<m,∀ t v,v<2^n → lam i (update 0 v t)=lam i t)
    (x : Line) (t : Nat) :
    H n 0 (Bare.weighted m f lam x) t = eigen m f lam t * H n 0 x t := by
  simp only [Bare.weighted,Op.sum_map,Op.mul_apply,eigen,S_mul]
  refine S_congr fun i hi=>?_
  have sub : 2*f*i+2*f ≤ n := by rw [←mul_succ];exact le_trans (mul_le_mul_left _ hi) fit
  rw [mul_assoc (lam i t),←K_read sub x t,H_delta,H_delta,S_lmul]
  refine S_congr fun v hv=>?_
  rw [ChargedChart.diag_apply,outside i hi t v hv]
  exact mul_left_comm ..
end Pro9.B10.Sparse
namespace Pro8.Bare
open Pro8.Slab Pro8.Shear Pro8.JointSelector Pro9.B10.Sparse
variable [Venue.Char0]
private theorem H_cancel {n j:Nat}{x y:Line}(h:H n j x=H n j y):x=y:=by
  funext t
  have e:(H n j*H n j) x t=(H n j*H n j) y t:=congrFun (congrArg (H n j) h) t
  simp only [H_square,Op.smul_apply,Op.one_apply,Pi.smul_apply] at e
  exact cancel (square_nz n) e
theorem H_compare {A B:Op} (n:Nat) (h:∀x,H n 0 (A x)=H n 0 (B x)) : A=B := Op.ext fun x=>H_cancel (h x)
theorem K_square (f j : Nat) : K f j * K f j = 1 := by
  refine H_compare (j+2*f) fun x => funext fun t => ?_
  rw [Op.mul_apply,K_read (le_refl _),K_read (le_refl _),←mul_assoc,
    frequency,chi_unit,one_mul,Op.one_apply]

theorem K_commute (f j k : Nat) : Commute (K f j) (K f k) := by
  let n := j+k+2*f
  have a : j+2*f≤n := by omega
  have b : k+2*f≤n := by omega
  refine H_compare n fun x => funext fun t => ?_
  rw [Op.mul_apply,Op.mul_apply,K_read a,K_read b,K_read b,K_read a,mul_left_comm]

end Pro8.Bare
end
section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Ty
open Venue hiding cat
section
variable [E:Venue]
namespace Pro8.CliffordCNOT
open OAI.PowerSaving Bench
open Pro8.WeightedAdjacency
set_option maxHeartbeats 1800000
universe U

variable {ι : Type U} {r : Port}
abbrev matrix (cl : Paint) := a (ary cl)

abbrev Row := WeightedAdjacency.Line

def _root_.Pro8.Slab.Performs (mode : Bool) (cl : Paint) (bank : Bank r ι) (n : ι → Nat)
    (task : ι → Row → Row) (fee : ι → Tape E.K → Nat) :=
  Able mode (bank.comap (Prod.fst : ι × Row → ι)) (p w (ary cl)) (ary cl)
    (fun i=>(n i.1,Tape.tab (2^n i.1) i.2)) (fun i=>Tape.tab (2^n i.1) (task i.1 i.2))
    (fun _=>0) (fun i=>fee i.1 (Tape.tab (2^n i.1) i.2))
def Signed (mode : Bool) (cl : Paint) (bank : Bank r ι) (n : ι → Nat) :=
  Slab.Performs mode cl bank n (fun i => adj (n i) signed)

end Pro8.CliffordCNOT
namespace Pro8.Slab
open OAI.PowerSaving Pro8.WeightedAdjacency Pro8.CliffordCNOT
set_option maxHeartbeats 1500000
universe u

def slice (a n : Nat) (f : Row) (r t : Nat) := f (atCell a n r t)
def answer (a n : Nat) (f : Row) (r : Nat) := adj n signed (slice a n f r)

variable {a n k r t j : Nat}

theorem trunc (j n x : Nat) (hj : j<n) : signed (x%2^n) j = signed x j := by
  unfold signed
  congr 1
  refine Bill.congr_total fun i hi=>?_
  simp [Nat.testBit_mod_two_pow,Nat.lt_trans hi hj]
theorem move (a n r t : Nat) (ht : t<2^n) (j : Nat) (hj : j<n) :
    WeightedAdjacency.flip (atCell a n r t) (a+j) =
      atCell a n r (WeightedAdjacency.flip t j) ∧
      signed (atCell a n r t/2^a) j = signed t j := by
  constructor
  · rw [atCell,high (mod_lt _ (two_pow_pos _)),low ht hj]; rfl
  · rw [atCell,cat_div (mod_lt _ (two_pow_pos _)),←trunc j n _ hj,
      cat,DigitArith.mod_join ht]

def slab (a n : Nat) := S (JordanWigner.generator a) n
theorem on_cell (a r n : Nat) (f : Row) (ht : t<2^n) :
    slab a n f (atCell a n r t) = answer a n f r t := by
  rw [slab,JointSelector.Op.sum_apply,answer,adj]
  refine S_congr fun j hj=>?_
  have h := move a n r t ht j hj
  rw [JordanWigner.apply,h.1,h.2]; rfl
theorem restore (a n : Nat) (f : Row) (j : Nat) :
    answer a n f (row a n j) (col a n j) = slab a n f j := by
  rw [←on_cell a _ n f (col_lt ..),cell_eq]
end Pro8.Slab
namespace Pro8.Orbit
open Pro8.WeightedAdjacency
theorem prefix_mul (x a j : Nat) : signed x a * signed (x/2^a) j = signed x (a+j) := by
  simp only [signed,Bill.append_total,pow_add,Nat.testBit_div_two_pow,Nat.add_comm]
end Pro8.Orbit
namespace Pro8.Slab
open Pro8.CliffordCNOT Shear WeightedAdjacency
omit E in
theorem same_index {f j t v : Nat} (hv : v<2^f) :
    atCell j f (row j f t) v = update j (field f j t ^^^ v) t := by
  have w := mod_lt t (two_pow_pos j)
  rw [change_formula (xor_lt_two_pow (field_lt f j t) hv),←xor_assoc,
    xor_self,zero_xor,atCell,row,cat_div w,cat_mod w,cat,cat]
  ac0
theorem H_row (f j : Nat) (x : Row) (t : Nat) :
    WHT.walshLine f (slice j f x (row j f t)) (col j f t) = H f j x t := by
  rw [WHT.walshLine,H_apply]
  refine S_congr fun v hv => ?_
  rw [slice,same_index hv]
  rfl
variable {ι:Type _} {r:Port}

def Walsh (mode : Bool) (cl : Paint) (bank : Bank r ι) (n fee : ι → Nat) :=
  Performs mode cl bank n (fun i => WHT.walshLine (n i)) (fun i _ => fee i)
end Pro8.Slab
namespace Pro8.PathPaid
open JointSelector Bench
open Pro9.B10.Sparse (Feed Now)
set_option maxHeartbeats 1600000
universe u
variable {ι:Type u} {mode:Bool} {cl:Paint} {r:Port} {bank:Bank r ι}
  {hdr:Ty} {head:ι→hdr.Cell} {N W Z U V:ι→Nat} {A B:ι→Line→Line}

instance (priority := low) : OfNat (ι→Nat) 0 := ⟨fun _=>0⟩
omit E in
@[simp] theorem nil_nat (i:ι) : (0:ι→Nat) i = 0 := rfl

def Stream (mode:Bool) (cl:Paint) (bank:Bank r ι) {hdr:Ty} (head:ι→hdr.Cell)
    (N:ι→Nat) (A:ι→Line→Line) (W Z:ι→Nat) :=
  ∀ ⦃s:Ty⦄ ⦃v:ι×Line→s.Cell⦄ ⦃x:ι×Line→Line⦄ ⦃w z:ι×Line→Nat⦄,
    (antimix mode (bank.comap Prod.fst) (s:=s) v).FreeReads (antimix mode bank head) Prod.fst →
    Feed mode cl (bank.comap Prod.fst) (hdr:=s) v (N ∘ Prod.fst) x w z →
    Feed mode cl (bank.comap Prod.fst) (hdr:=s) v (N ∘ Prod.fst) (fun i=>A i.1 (x i))
      (fun i=>w i+W i.1) (fun i=>z i+Z i.1)
theorem Stream.wire (q:Turn (antimix mode bank head) N cl A) : Stream mode cl bank head N A 0 0 := by
  intro s v x _ _ e f
  obtain ⟨n,k,u,pay,rd⟩:=f
  exact ⟨n,k,u,pay,q (x:=x) ((FreeReads.extend (t:=k) _ u).next e) rd⟩
end Pro8.PathPaid

namespace Pro8.Slab
open Bench
open Pro8.WeightedAdjacency Pro8.CliffordCNOT
set_option maxHeartbeats 1800000
universe u v

variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {k n a : ι → Nat} {fee : ι → Nat}
  {hdr : Ty} {head : ι → hdr.Cell}

open Pro9.B10.Sparse (Feed)
open Pro8.PathPaid (Turn)
open JointSelector (antimix)



theorem rollingCharged {work G V:ι→Nat} (task : ι → Row → Row) (dest : ι → Row → Row)
    (eq : ∀ i (x : Row) t, task i (slice (a i) (n i) x (row (a i) (n i) t)) (col (a i) (n i) t) = dest i x t)
    (fit:∀i, SpanFit (a i) (n i) (G i) (V i))
    (ha : (antimix mode bank head).FreeWord fun i=>2^a i)
    (hn : (antimix mode bank head).FreeWord n)
    (hd : (antimix mode bank head).FreeWord fun i=>2^n i)
    (h : MixedLifts.Carries mode cl bank (fun i=>2^n i) (hdr:=Ty.w) n task work fee)
    : PathPaid.Stream mode cl bank head (fun i=>V i) dest
      (fun i=>V i+G i+G i*work i) (fun i=>G i*fee i) := by
  intro s t v _ _ e input
  obtain ⟨l0,r,y,pay,get⟩:=input
  let a0:=antimix mode (bank.comap Prod.fst) (s:=s) t
  let g0:=FreeReads.extend (t:=r) a0 y
  let b:=a0.extend r y
  let E:=g0.next e
  let len:=l0.transfer g0
  let I := ι × Row
  let F := bank.comap (Prod.fst : I → ι)
  let R (t : I) := G t.1
  let S := FreeReads.scan b R
  let L := ha.transfer E
  let D := hd.transfer E
  have size : b.FreeWord R := (len.div D).congr fun t => by
    rw [Function.comp_apply,id_eq,←(fit t.1).vol,Nat.mul_div_cancel _ (two_pow_pos _)]
  let B := F.comap (During.i (n := R))
  let x (t:I) := slice (a t.1) (n t.1) (v t)
  let y (t:I) j := task t.1 (x t j)
  let out (t:I) j := Tape.tab (2^n t.1) (y t j)
  let panel (t:I) := Tape.tab (R t) (out t)
  let H := FreeReads.scan (b.scan R) (fun e => 2^n e.i.1)
  let rs := size
  let r := scanIndex rs
  let l := L.transfer S
  let d := D.transfer S
  let index := (((r.div l).mul d).transfer H).add (scanIndex d)
  let g := (index.mul (l.transfer H)).add ((r.residue l).transfer H)
  have tab := arrayNow (t := c cl) d (fun e => x e.i e.j)
    (get.transfer (FreeReads.select (f:=fun t:During (fun e : During R => 2^n e.i.1)=>
      ⟨t.i.i,_,cell_lt (fit t.i.i.1) t.i.hj t.hj⟩) (H.next S) g.toMoves))
  have run:=Able.reindex h (fun e : During R=>(e.i.1,x e.i e.j))
  have req := Able.of_can (b := B) (((hn.transfer E).toMoves.transfer S).anyCost.pair tab)
  have done := Able.tab (t := ary cl) (v := out)
    (Wb := fun t _ => 2^n t.1+work t.1) (Zb := fun t _ => 0 + fee t.1)
    (Able.of_can (b := F) rs.toMoves) (req.comp run) rs.small
  let J := FreeReads.extend (t := matrix cl) a0 panel
  let Q := FreeReads.scan (a0.extend (matrix cl) panel) (fun t => V t.1)
  let j := scanIndex (l0.transfer J)
  let lo := ha.transfer (Q.next (J.next e))
  let mid := hd.transfer (Q.next (J.next e))
  let z := j.div lo
  have rd := Can.pick (t := ary cl) (n := fun t : During (fun i : I => V i.1) => R t.i)
    (fun t => out t.i) Can.first.snd
    (((z.div mid).mul lo).add (j.residue lo)).toMoves fun t => row_lt (fit t.i.1) t.hj
  have v := Can.pick (t := c cl) (n := fun t : During (fun i : I => V i.1) => 2^n t.i.1)
    (fun t => y t.i (row (a t.i.1) (n t.i.1) t.j)) rd (z.residue mid).toMoves
    fun t => col_lt (a t.i.1) (n t.i.1) t.j
  refine ⟨l0,matrix cl,panel,pay.save (done.mono (fun t=>?_) (fun _=>by simp [R,Bill.constant])),
    Can.congr v (fun t=>eq _ _ _)⟩
  simp only [Nat.zero_add,Nat.mul_add,Bill.constant,R,
    (fit t.1).vol]
  omega

theorem rolling {G V:ι→Nat} (task : ι → Row → Row) (dest : ι → Row → Row)
    (eq : ∀ i (x : Row) t, task i (slice (a i) (n i) x (row (a i) (n i) t)) (col (a i) (n i) t) = dest i x t)
    (fit:∀i, SpanFit (a i) (n i) (G i) (V i))
    (ha : (antimix mode bank head).FreeWord fun i=>2^a i)
    (hn : (antimix mode bank head).FreeWord n)
    (hd : (antimix mode bank head).FreeWord fun i=>2^n i)
    (h : Performs mode cl bank n task (fun i _ => fee i))
    : PathPaid.Stream mode cl bank head (fun i=>V i) dest
      (fun i=>V i+G i) (fun i=>G i*fee i) := by
  simpa only [Nat.mul_zero,Nat.add_zero] using
    rollingCharged (work:=fun _=>0) (fee:=fee) task dest eq fit ha hn hd h

theorem emit {N W Z:ι→Nat} {A:ι→Row→Row} (hw : Small bank.B N)
    (f : PathPaid.Stream mode cl bank head N A W Z)
    (exit entry : ι→Row→Row:=fun _ x=>x)
    (h:Turn (antimix mode bank head) N cl exit:=by exact .skip)
    (q:Turn (antimix mode bank head) N cl entry:=by exact .skip) :
    MixedLifts.Carries mode cl bank N (hdr:=hdr) head (fun i x=>exit i (A i (entry i x)))
      (fun i=>W i+N i) Z := by
  let F:=bank.comap (Prod.fst : ι×Row→ι)
  let x (i:ι×Row):=Tape.tab (N i.1) i.2
  let v i:=(head i.1,x i)
  let b:=antimix mode F (s:=p hdr (ary cl)) v
  have n:b.FreeWord (N ∘ Prod.fst):=⟨(Can.len Can.second (hw.reindex Prod.fst)).toPoly _,hw.reindex Prod.fst⟩
  have e:b.FreeReads (antimix mode bank head) Prod.fst:=⟨Can.first,Small.self _⟩
  have u:=FreeReads.extend (t:=ary cl) b x
  obtain ⟨_,s,t,pay,rd⟩:=f (s:=p hdr (ary cl)) (v:=v) (w:=0) (z:=0)
    (x:=fun i=>entry i.1 i.2) e ⟨n,ary cl,x,Able.of_can Can.second,q (x:=Prod.snd) (u.next e)
      (PathPaid.lane (x:=Prod.snd) (n.transfer u) Can.second)⟩
  have j:=FreeReads.extend (t:=s) b t
  have g:=h (f:=Prod.fst) (x:=fun i=>A i.1 (entry i.1 i.2)) (j.next e) rd
  exact (pay.save (Able.of_can
    (arrayNow (t:=Ty.c cl) (n.transfer j) (fun i=>exit i.1 (A i.1 (entry i.1 i.2))) g))).mono
      (fun _=>by simp) (fun _=>by simp)

theorem signing (fit : ∀ i, a i+n i≤k i)
    (power : ∀ {j}, (antimix mode bank head).FreeWord j → (∀ i,j i≤k i) →
      (antimix mode bank head).FreeWord fun i=>2^j i)
    (ha : (antimix mode bank head).FreeWord a)
    (hn : (antimix mode bank head).FreeWord n)
    (h : Signed mode cl bank n (fun i _ => fee i))
    : PathPaid.Stream mode cl bank head (fun i=>2^k i)
      (fun i x=>slab (a i) (n i) x) (fun i=>2^k i+rows (k i) (n i)) (fun i=>rows (k i) (n i)*fee i) :=
  rolling (hdr:=hdr) (fun i => adj (n i) WeightedAdjacency.signed) (fun i x => slab (a i) (n i) x)
    (fun i => restore (a i) (n i)) (fun i=>dyadic (fit i)) (power ha fun i=>le_trans (le_add_right ..) (fit i))
    hn (power hn fun i=>le_trans (Nat.le_add_left ..) (fit i)) h

theorem signed (fit : ∀ i, a i+n i≤k i)
    (hw : Small bank.B fun i => 2^k i)
    (power : ∀ {j}, (antimix mode bank head).FreeWord j → (∀ i,j i≤k i) →
      (antimix mode bank head).FreeWord fun i=>2^j i)
    (ha : (antimix mode bank head).FreeWord a)
    (hn : (antimix mode bank head).FreeWord n)
    (h : Signed mode cl bank n (fun i _ => fee i))
    (tail:ι→JointSelector.Op:=fun _=>1)
    (wire:Turn (antimix mode bank head) (fun i=>2^k i) cl (fun i x=>tail i x):=by exact .skip) :
    MixedLifts.Executes mode cl bank (fun i => 2^k i) (hdr := hdr) head
      (fun i => tail i * slab (a i) (n i)) (fun i => 3*2^k i) (fun i => rows (k i) (n i)*fee i) :=
  (emit hw (signing fit power ha hn h) (fun i x=>tail i x) (h:=wire) (q:=.skip)).mono
    (fun i=>by have:=rows_le (k i.1) (n i.1);dsimp;omega) (fun _=>(le_refl _))

end Pro8.Slab

namespace Pro8.PathPaid
open JointSelector Bench
set_option maxHeartbeats 1600000
universe u
variable {ι:Type u} {mode:Bool} {cl:Paint} {r:Port} {bank:Bank r ι}
  {hdr:Ty} {head:ι→hdr.Cell} {N C U W Z:ι→Nat} {A B:ι→Op}

open MixedLifts
variable {V:ι→Nat}
def Page (mode:Bool)(cl:Paint)(bank:Bank r ι){hdr:Ty}(head:ι→hdr.Cell)
    (N:ι→Nat)(A:ι→Op)(C W Z:ι→Nat):Prop:=
  ∃t y,(antimix mode bank head).Moves C t y ∧
    Executes mode cl bank (hdr:=p hdr t) N (fun i=>(head i,y i)) A W Z

theorem Page.emit (x:Page mode cl bank head N A C W Z):
 Executes mode cl bank N head A (fun i=>C i+W i) Z:=
 let ⟨_,_,prep,run⟩:=x
 run.header (Can.id.pair prep)

theorem Turn.toE (len:Small bank.B N) (q:Turn (antimix mode bank head) N cl (fun i x=>A i x)):
 Executes mode cl bank N head A N 0:=
 (Slab.emit len (Stream.wire (bank:=bank) (head:=head) q) (h:=.skip) (q:=.skip)).mono
   (fun _=>by simp) (fun _=>le_refl _)

theorem diff (l:Small bank.B N)(x:Executes mode cl bank N head A U V)
 (y:Executes mode cl bank N head B W Z):
 Executes mode cl bank N head (fun i=>A i-B i) (fun i=>U i+W i+N i) (fun i=>V i+Z i):=by
 have t:=(x.fork y).comp (Able.of_can (scaledAdd (cl:=cl) (b:=⟨_,_,_⟩) (l.reindex Prod.fst)
   Can.one.neg Can.first Can.second))
 refine (t.cong (fun _=>rfl) (fun i=>?_)).mono (fun _=>le_refl _) (fun _=>by simp)
 apply congrArg (Tape.tab _)
 funext j
 change _ + -(1:E.K)*_= _ - _
 rw [sub_eq_add_neg,neg_mul,one_mul]

theorem scale {q:ι→E.K} (l:Small bank.B N) (x:Executes mode cl bank N head A U V)
 (h:(antimix mode bank head).Moves W sc q):
 Executes mode cl bank N head (fun i=>q i • A i) (fun i=>U i+W i+N i) V:=by
 let f:=Prod.fst (α:=ι) (β:=Line)
 let R (i:ι×Line):=(Tape.tab (N i.1) (A i.1 i.2),q i.1)
 let b:=antimix mode (bank.comap f) (s:=p (ary cl) sc) R
 have m:b.FreeWord (N ∘ f):=⟨(Can.len Can.first (l.reindex f)).toPoly _,l.reindex f⟩
 have a:=x.fork (Able.of_can (Can.first.then_do (h.reindex f)))
 have g:=arrayNow (t:=c cl) m (fun i=>q i.1 • A i.1 i.2)
   (Can.first.snd.mul (lane (cl:=cl) (x:=fun i:ι×Line=>A i.1 i.2) m Can.first))
 exact (a.comp (Able.of_can g)).mono (fun _=>le_refl _) (fun _=>by simp)

theorem steerMTurn [Venue.Char0] {Q:ι→Op} (l:Small bank.B N)
 (x:Executes mode cl bank N head A U V) (y:Executes mode cl bank N head B W Z)
 (q:Turn (antimix mode bank head) N cl (fun i x=>Q i x)):
 Executes mode cl bank N head (fun i=>Q i*(B i-(2:E.K)⁻¹ • Path.iter (A i) 2 (B i)))
 (fun i=>4*U i+3*W i+3*N i+4) (fun i=>4*V i+3*Z i):=by
 let F:=bank.comap (Prod.fst : ι×Line→ι)
 let m (i:ι×Line):=N i.1
 let L (i:ι×Line):=B i.1 i.2
 let R (i:ι×Line):=Path.iter (A i.1) 2 (B i.1) i.2
 let s (i:ι×Line):=((head i.1,Tape.tab (m i) i.2),(Tape.tab (m i) (L i),Tape.tab (m i) (R i)))
 let b:=antimix mode F (s:=p (p hdr (ary cl)) (p (ary cl) (ary cl))) s
 have len:b.FreeWord m:=⟨(Can.len Can.second.fst (l.reindex Prod.fst)).toPoly _,l.reindex Prod.fst⟩
 have e:b.FreeReads (antimix mode bank head) Prod.fst:=⟨Can.first.fst,Small.self _⟩
 have t:(b.scan m).Now sc (fun _=> -(2:E.K)⁻¹):=by
   rw [ofNat_eq_natCast 2];exact ((Can.natC 2).inv fun _=>cast_nz.2 (by decide:2≠0)).neg
 let M (i:ι×Line):=(B i.1-(2:E.K)⁻¹ • Path.iter (A i.1) 2 (B i.1)) i.2
 have laneM:(b.scan m).Now (c cl) (fun d=>M d.i d.j):=
   ((lane (x:=L) len Can.second.fst).add (t.mul (lane (x:=R) len Can.second.snd))).congr fun d=>by
     change L d.i d.j + -(2:E.K)⁻¹ * R d.i d.j = L d.i d.j - (2:E.K)⁻¹ * R d.i d.j
     rw [neg_mul,←sub_eq_add_neg]
 have out:=arrayNow (t:=c cl) len (fun i j=>Q i.1 (M i) j) (q (x:=M) e laneM)
 have ev:Executes mode cl bank N head (fun i=>Q i*(B i-(2:E.K)⁻¹ • Path.iter (A i) 2 (B i)))
   (fun i=>2*2*U i+(2+1)*W i+2*(N i+2)+N i) (fun i=>2*2*V i+(2+1)*Z i):=
   (executePair l (WordIn.wc 2) x y).save (Able.of_can out)
 exact ev.mono (fun _=>by dsimp;omega) (fun _=>by dsimp;omega)

theorem steerM [Venue.Char0] (l:Small bank.B N)(x:Executes mode cl bank N head A U V)
 (y:Executes mode cl bank N head B W Z):
 Executes mode cl bank N head (fun i=>B i-(2:E.K)⁻¹ • Path.iter (A i) 2 (B i))
 (fun i=>4*U i+3*W i+3*N i+4) (fun i=>4*V i+3*Z i):=by
 simpa only [one_mul] using
   (steerMTurn (Q:=fun _=>1) l x y (by exact .skip))
end Pro8.PathPaid
end
open OAI.PowerSaving.RAM.Bench
universe u v
section
open Venue
variable [σ:Venue]
namespace Pro8.Bare
open Pro8.JointSelector Pro8.Shear
open Pro8.Slab (H H_apply H_square field_change)
open Pro9.B10.Sparse (square_nz)
noncomputable section

def box (f j : Nat) (A : Op) : Op :=
  ((2:σ.K)^f)⁻¹ • (H f j * A * H f j)

theorem box_read [Venue.Char0] (f j:Nat)(A:Op)(x:Line):
    H f j (box f j A x)=A (H f j x):=by
  funext t
  have u (y:Line):H f j (H f j y) t=(2:σ.K)^f*y t:=by rw [←Op.mul_apply,H_square];rfl
  rw [box,Op.smul_apply,Op.map_smul,Pi.smul_apply,Op.mul_apply,Op.mul_apply,u,←mul_assoc,
      inv_mul_cancel (square_nz f),one_mul]



theorem box_entry (f j : Nat) (p : Nat → Nat) (A : Nat → Nat) (x : Line) (t : Nat)
    (leg : ∀ u < 2^f, p (update j (field f j t ^^^ u) t) =
      update j (field f j t ^^^ u) (A u))
    (hold : ∀ u < 2^f, field f j (A u) = field f j t) :
    box f j (pull p) x t =
      ((2:σ.K)^f)⁻¹ * S (fun u=>S (fun v=>
        chi f u v * x (update j v (A u))) (2^f)) (2^f) := by
  exact congrArg (((2:σ.K)^f)⁻¹ * ·) (Slab.duplex f j p A x t leg hold)

def cnot (f a b t : Nat) := update a (field f b t) t

theorem K_box (f j : Nat) : K f j = box f (j+f) (pull (cnot f j (j+f))) := by
  refine Op.point fun x t=>?_
  rw [K_apply]
  symm
  refine box_entry f (j+f) _ (fun u => update j u t) x t ?_ ?_
  · intro u hu
    rw [cnot,field_change hu,change_commute]
  · intro u hu
    exact change_other hu (Or.inl (le_refl _)) t

end
end Pro8.Bare
end
namespace Pro8.Bare
noncomputable section

variable [σ:Venue] {mode : Bool} {ι : Type u} {b : Bench mode ι} {k n x y j : ι → Nat}
  {t : Ty}

omit σ in
theorem roomCost (d : Nat) (fit : ∀ i, n i ≤ 2^(k i-k i/4)) :
    Dom (fun i => 2^k i) (fun i => (n i+1)*(k i+2)^d) := by
  let C:=4^d*(d+2)^d
  refine ⟨2*C+1,fun i => ?_⟩
  have h : (k i+2)^d ≤ C*2^(k i/4) := by
    have u:=Nat.pow_le_pow_left (show k i+2 ≤ 4*(k i/4+2) by omega) d
    rw [Nat.mul_pow] at u
    exact le_trans u (by unfold C;rw [Nat.mul_assoc];exact mul_le_mul_left _ (SpinBlock.poly_bound ..))
  have w:=two_pow_pos (k i-k i/4)
  rw [mul_succ,Nat.succ_mul]
  refine Nat.add_le_add (le_trans ?_ (le_add_right ..)) (Nat.succ_pos _)
  calc
    _ ≤ (2*2^(k i-k i/4)) * (C*2^(k i/4)) := Nat.mul_le_mul (by have:=fit i;omega) h
    _ = 2*C*2^(k i-k i/4+k i/4) := by rw [Nat.pow_add];ac0
    _ ≤ 2*C*2^k i := mul_le_mul_left _ (pow_le_pow_right (by decide) (by omega))

theorem pedestal (hn : b.WordIn k n) (f : ι → Nat → t.Cell)
    (cell : (b.scan n).PolyMoves (fun d => k d.i) t fun d => f d.i d.j) :
    ∃ e,b.Moves (fun i=>(n i+1)*(k i+2)^e) (a t) (fun i=>Tape.tab (n i) (f i)) := by
  obtain ⟨d,g⟩ := hn.dry
  obtain ⟨e,q⟩ := cell
  have mk := Can.tab (t := t) (v := f) (uB := fun i _ => (k i+2)^(d+e))
    (PolyCan.up g (le_add_right _ e)) (PolyCan.up q (Nat.le_add_left _ d)) hn.small
  refine ⟨d+e,mk.weaken ⟨2,fun i=>?_⟩⟩
  dsimp only
  rw [Bill.constant,Nat.add_mul,Nat.one_mul]
  have w : 1 ≤ (k i+2)^(d+e) := Nat.pow_pos (by omega)
  have l := mul_le_mul_left (n i) w
  rw [Nat.mul_one] at l
  omega

theorem table (hn : b.WordIn k n) (fit : ∀ i, n i ≤ 2^(k i-k i/4))
    (f : ι → Nat → t.Cell)
    (cell : (b.scan n).PolyMoves (fun d => k d.i) t fun d => f d.i d.j) :
    b.Moves (fun i => 2^k i) (a t) (fun i => Tape.tab (n i) (f i)) := by
  obtain ⟨e,pay⟩ := pedestal (t:=t) hn f cell
  exact pay.weaken (roomCost e fit)

theorem compact (hk : Small b.size (fun i => 2^k i)) (hn : b.WordIn k n)
    (fit : ∀ i, n i≤k i) : b.WordIn k (fun i => 2^n i) :=
  hn.twoPow ((Small.self k).mono fit)
    (hk.mono fun i => pow_le_pow_right (by decide) (fit i))

theorem bitValue (u:b.WordIn k fun i=>x i/2^j i) :
    b.WordIn k (fun i=>if (x i).testBit (j i) then 1 else 0) := by
  exact (u.residue (.wc 2)).congr fun i => by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_true_eq]
    split <;> omega

end
end Pro8.Bare

namespace Pro9.B10.Sparse
open Pro8.Shear
def common (a x y : Nat) := Bill.total (fun j=> if x.testBit j && y.testBit j then 1 else 0) a
theorem chi_common [σ:Venue] (a x y : Nat) : chi a x y = (-1:σ.K)^common a x y := by
  unfold chi common
  induction a with
  | zero=> rw [unit,Bill.Prefix.start,pow_zero]
  | succ a ih=>
    rw [times,ih,Bill.Prefix.step,pow_add]
    split <;> simp [pow_zero,pow_one]
theorem bitBound (p:Nat→Bool) (n:Nat) : Bill.total (fun j=>if p j then 1 else 0) n≤n := by
  induction n with
  | zero=>rw [Bill.Prefix.start]; exact le_refl _
  | succ n ih=>rw [Bill.Prefix.step];split <;> omega

variable [σ:Venue] {mode : Bool} {ι : Type _} {b : Bench mode ι} {a x y : ι → Nat}

theorem commonM {S : ι → Nat} (ha : b.WordIn S a) (hx : b.WordIn S x) (hy : b.WordIn S y)
    (small : Small S a) :
    b.WordIn S (fun i => (common (a i) (x i) (y i))) := by
  let t i j := (x i/2^j,y i/2^j,(common j (x i) (y i)))
  have u (i j) : (t i j).2.2≤j := bitBound _ _
  let T:=p w (p w w)
  refine ⟨(loopPoly (t:=T) ha small t
    ((hx.dry.pair (hy.dry.pair (Can.wc 0))).congr fun _=>by simp [t,common,Bill.Prefix.start]) ?_).snd.snd,
    ha.small.mono fun i=>u i _⟩
  have z:=PolyMoves.token (t:=T) b a S t
  let L:=(b.climbs a T t).WordIn (fun i=>S i.i)
  have l:L (fun i=>x i.i/2^i.j):=⟨z.fst,(hx.small.reindex During.i).div⟩
  have r:L (fun i=>y i.i/2^i.j):=⟨z.snd.fst,(hy.small.reindex During.i).div⟩
  have c:L (fun i=>(t i.i i.j).2.2):=⟨z.snd.snd,(ha.small.reindex During.i).mono fun i=>le_trans (u _ _) (le_of_lt i.hj)⟩
  have v:=(Pro8.Bare.bitValue l).mul (Pro8.Bare.bitValue r)
  exact ((l.div (.wc 2)).dry.pair ((r.div (.wc 2)).dry.pair (c.add v).dry)).congr fun i=>by
    simp only [t,Nat.pow_succ,Nat.div_div_eq_div_mul,common,Bill.Prefix.step]
    cases (x i.i).testBit i.j <;> cases (y i.i).testBit i.j <;> rfl
end Pro9.B10.Sparse

namespace Pro8
open Pro8.WeightedAdjacency Pro8.Match Pro8.Bare
noncomputable section

variable [σ:Venue] {mode : Bool} {ι : Type u} {b : Bench mode ι} {H F k n x y j : ι → Nat}

namespace Tree

theorem sign_at (hn : b.WordIn k n) : b.PolyMoves k sc (fun i => (-1)^(n i)) := by
  refine (PolyCan.branch (hn.residue (.wc 2)).dry Can.one (PolyCan.neg Can.one)).congr fun i=>?_
  rw [←Match.parity]
  rcases Nat.mod_two_eq_zero_or_one (n i) with e|e <;> simp [e,pow_one,pow_zero]
omit σ in
theorem count_div (x p d:Nat) : countBits x p + countBits (x/2^p) d = countBits x (p+d) := by
  simp only [countBits,Bill.append_total,Nat.testBit_div_two_pow,Nat.add_comm]
omit σ in
theorem count_mod (x p a:Nat) : countBits (x%2^a) p = countBits x (min p a) := by
  unfold countBits
  induction p with
  | zero=>rw [Nat.zero_min,Bill.Prefix.start,Bill.Prefix.start]
  | succ p ih=>
    rw [Bill.Prefix.step,ih,Nat.testBit_mod_two_pow]
    by_cases h:p<a
    · rw [Nat.min_eq_left (le_of_lt h),Nat.min_eq_left h,Bill.Prefix.step];simp [h]
    · have y:=Nat.le_of_not_lt h
      rw [min_eq_right y,min_eq_right (by omega)];simp [h]
theorem phase_at (hn : b.WordIn k n) : b.PolyMoves k sc (fun i => phase (n i)) :=
  sign_at (hn.div (.wc 2))
end Tree
theorem Bare.doubling {f:ι→Nat} (hf:b.FreeWord f) :
    b.Moves f sc (fun i=>(2:σ.K)^f i) := by
  refine sweep (t:=sc) hf (fun _ j=>(2:σ.K)^j) (Can.one.congr fun _=>(pow_zero _).symm) ?_
  intro _ _ _ _ v
  exact (v.add v).congr fun _=>by rw [pow_succ,mul_comm,twomul]

theorem Bare.ratio [Venue.Char0] {f:ι→Nat} (hf:b.FreeWord f) :
    b.Moves f sc (fun i=>((2:σ.K)^f i)⁻¹) :=
  (doubling hf).inv fun _=>Pro9.B10.Sparse.square_nz _

namespace SpinBlock
open Pro8.Tree
def part (k : Nat) := (k+3)/4
def window (k : Nat) := part k + part k
omit σ in
theorem cover (k:Nat):part k≤k ∧ k≤window k+window k ∧ window k≤k+1:=by
  unfold window part;omega
abbrev toolsTy := p w (p (a w) (a (p w w)))
def item (d n z:Nat) := (countBits z n,(z/d ^^^ z)%d)
def tools (k : Nat) : toolsTy.Cell :=
  (2^part k,Tape.tab (k+1) (2^·),Tape.tab (2^window k) (item (2^part k) (window k)))

theorem prepare (hk : b.FreeWord k) (hw : Small b.size (fun i => 2^k i)) :
    b.Moves (fun i => 2^k i) toolsTy (fun i => tools (k i)) := by
  let K i:=k i+1
  have a1:b.WordIn k K:=(hk.add (.wc 1)).grain _
  have s:Small b.size (fun i=>2^K i):=by simp only [K,Nat.pow_succ];exact hw.mul (Small.const _ 2)
  have pay:=poly_under (tabPoly (t:=w) a1 ((Small.self _).add (.const _ 1)) (fun _ j=>2^j)
    (compact (hw.reindex During.i) (scanIndex a1) fun i=>Nat.le_of_lt_succ i.hj).dry)
  have m:b.FreeWord (fun i=>part (k i)):=(hk.add (.wc 3)).div (.wc 4)
  have l i:=(cover (k i)).1
  let W i:=2^part (k i)
  let V (i:ι):=Tape.tab (K i) (2^·)
  let c:=b.extend (a w) V
  have E:=FreeReads.extend (t:=a w) b V
  have v:c.FreeWord W:=⟨Can.pick (t:=w) (n:=K) (fun _ j=>2^j) Can.second (m.transfer E).dry
    (fun i=>Nat.lt_succ_of_le (l i)),hw.mono fun i=>pow_le_pow_right (by decide) (l i)⟩
  have e:=(FreeReads.extend (t:=w) c W).next E
  have u:(c.extend w W).FreeWord W:=⟨Can.second.toPoly _,v.small⟩
  refine pay.bind (v.toMoves.anyCost.bind (Can.second.pair (Can.first.snd.pair ?_)))
  have z:=(m.add m).transfer e
  have fit i:=(cover (k i)).2.2
  have cost : Dom (fun i=>2^k i) (fun i=>2^K i):=⟨2,fun i=>by dsimp [K]; rw [Nat.pow_succ];omega⟩

  refine (doublingTable (t:=p w w) (f:=fun i=>item (W i)) z
    (s.mono fun i=>pow_le_pow_right (by decide) (fit i))
    ((Can.wc 0).pair (Can.wc 0) |>.congr fun _=>by simp [item,countBits,Bill.Prefix.start]) ?_).weaken
      (Dom.trans cost (Dom.of_le fun i=>pow_le_pow_right (by decide) (fit i)))
  intro κ q v g j r t x y
  have D:=u.transfer g
  have C:q.FreeWord (fun i=>countBits (r i/2) (j i)):=
    ⟨y.fst.toPoly _,t.small.mono fun i=>Pro9.B10.Sparse.bitBound _ _⟩
  have X:q.FreeWord (fun i=>((r i/2/W (v i)) ^^^ (r i/2))%W (v i)):=
    ⟨y.snd.toPoly _,D.small.mono fun _=>le_of_lt (mod_lt _ (two_pow_pos _))⟩
  have Y:=(((x.div D).add x).residue (.wc 2)).add ((WordIn.wc 2).mul X)
  refine ((C.add (x.residue (.wc 2))).toMoves.pair (Y.residue D).toMoves).congr fun i=>?_
  apply Prod.rEq
  · change countBits (r i/2) (j i)+r i%2=countBits (r i) (j i+1)
    rw [Nat.add_comm (j i) 1,←count_div,Nat.add_comm]
    congr 1
    simp [countBits,Bill.Prefix.start,Bill.Prefix.step,Nat.testBit_eq_decide_div_mod_eq]
    split <;> omega
  change _ = (r i/W (v i) ^^^ r i)%W (v i)
  rw [CodedWalsh.xor_bit (r i/W (v i)) (r i),←add_mod, Nat.div_div_eq_div_mul,
    Nat.div_div_eq_div_mul, Nat.mul_comm 2 (W (v i))]
  rw [add_mod, Nat.mul_mod, Nat.mod_mod,←Nat.mul_mod,←add_mod]

variable {κ : Type v} {d : Bench mode κ} {φ : κ → ι}
structure Ready (b : Bench mode ι) (k : ι → Nat) : Prop where
  hw : Small b.size (fun i => 2^k i)
  data : b.Now toolsTy (fun i => tools (k i))

namespace Ready
variable (q : Ready b k)
include q

theorem transfer (read : d.FreeReads b φ) : Ready d (fun t => k (φ t)) :=
  ⟨(q.hw.reindex φ).trans read.covers,q.data.transfer read⟩

theorem pair {S} (hx : b.WordIn S x) (h : ∀ i, x i<2^window (k i)) :
    b.PolyMoves S (p w w) (fun i=>item (2^part (k i)) (window (k i)) (x i)) :=
  Can.pick (t:=p w w) (n:=fun i=>2^window (k i)) (fun i=>item (2^part (k i)) (window (k i))) (q.data.snd.snd.toPoly S) hx.dry h

theorem power {S} (hj : b.WordIn S j) (lt : ∀ i, j i≤k i) : b.WordIn S (fun i => 2^j i) :=
  ⟨((q.data.snd.fst.toPoly S).look hj.dry).congr fun i=>by
    simp [tools,Tape.look_tab,Nat.lt_succ_of_le (lt i)],q.hw.mono fun i=>pow_le_pow_right (by decide) (lt i)⟩

theorem clip {S} (hx : b.WordIn S x) (h : ∀ i,x i<2^window (k i)) :
    b.WordIn S (fun i=>countBits (x i) (window (k i))) :=
  ⟨(q.pair hx h).fst,q.hw.mono fun i=>by
    exact le_trans (Pro9.B10.Sparse.bitBound _ _) (le_trans
      (cover _).2.2 Nat.lt_two_pow_self)⟩


theorem stripe : b.FreeWord (fun i=>2^part (k i)) :=
  ⟨q.data.fst.toPoly _,q.hw.mono fun _=>pow_le_pow_right (by decide) (cover _).1⟩

theorem population (hx : b.FreeWord x) (hj : b.FreeWord j) (lt : ∀ i, j i≤k i) :
    b.FreeWord (fun i => countBits (x i) (j i)) := by
  let d i := window (k i)
  have u : b.FreeWord (fun i=>2^d i) :=
    (q.stripe.mul q.stripe).congr fun i=>(Nat.pow_add ..).symm
  have r := hx.residue (q.power hj lt)
  have lim i:=le_trans (lt i) (cover (k i)).2.1
  have a := q.clip (r.residue u) fun _ => mod_lt _ (two_pow_pos _)
  have c := q.clip (r.div u) fun i => by
    rw [Nat.div_lt_iff_lt_mul (two_pow_pos _),←Nat.pow_add]
    exact lt_of_lt_of_le (mod_lt _ (two_pow_pos _))
      (pow_le_pow_right (by decide) (lim i))
  exact (a.add c).congr fun i=>by
    rw [count_mod,Nat.min_self,count_div,count_mod,min_eq_right (lim i)]

theorem phase (hx : b.FreeWord x) (hj : b.FreeWord j) (lt : ∀ i, j i≤k i) :
    b.Now sc (fun i => signed (x i) (j i)) := by
  obtain ⟨_,h⟩ := sign_at (q.population hx hj lt)
  exact Can.weaken h (Dom.const _ _)
end Ready
end SpinBlock
end
end Pro8
namespace Pro8.Hinge
section
variable {h n:Nat}{X:Nat→Nat}
def comb (a:Nat) (X:Nat→Nat):Nat→Nat
 |0=>0
 |n+1=>comb a X n ^^^ (if a.testBit n then X n else 0)
theorem combL (u:∀i<n,X i<2^h) (x:Nat):comb x X n<2^h:=by
 induction n with
 |zero=>exact two_pow_pos _
 |succ n ih=>
   rw [comb]
   exact Nat.xor_lt_two_pow (ih fun i l=>u i (by omega)) (by split;exact u n (by omega);exact two_pow_pos _)
end
end Pro8.Hinge
namespace Pro8.Label.Motion
open Nat (lt_succ_of_lt ne_of_gt testBit_xor)
open WeightedAdjacency renaming flip → tog
abbrev pulse (v:Nat→Nat) (s:Nat):=Hinge.comb s v

section
theorem toggle (v : Nat → Nat) (s j n : Nat) :
    pulse v (tog s j) n = pulse v s n ^^^ if j<n then v j else 0 := by
  induction n with
  | zero => simp [pulse,Hinge.comb]
  | succ d ih =>
    unfold pulse at *
    rw [Hinge.comb,Hinge.comb,ih]
    rcases Nat.lt_trichotomy j d with a|rfl|a
    · simp only [WeightedAdjacency.flip,testBit_xor,Nat.testBit_two_pow,
        Nat.ne_of_lt a,decide_false,Bool.xor_false,ite_eq_left a,ite_eq_left (lt_succ_of_lt a)]
      ac0
    · cases hs : s.testBit j <;> simp [WeightedAdjacency.flip,testBit_xor,hs,Nat.xor_assoc]
    · simp [WeightedAdjacency.flip,testBit_xor,ne_of_gt a,Nat.not_lt.mpr (le_of_lt a),
        Nat.not_lt.mpr a]
end
end Pro8.Label.Motion
namespace Pro8.Shear
noncomputable section

variable [σ:Venue] {mode : Bool} {ι : Type u} {κ : Type v} {b : Bench mode ι} {d : Bench mode κ}
  {H F x y : ι → Nat} {φ : κ → ι}

omit σ in
private theorem carry (x y : Nat) : x+y = (x ^^^ y) + 2*(x &&& y) := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    by_cases a : x=0
    · simp [a]
    have r := ih (x/2) (by omega) (y/2)
    have e := Nat.mod_add_div (x &&& y) (2^1)
    rw [Nat.and_mod_two_pow,Nat.and_div_two_pow,Nat.pow_one] at e
    rw [CodedWalsh.xor_bit]
    have z : (x%2+y%2)%2+2*(x%2 &&& y%2)=x%2+y%2:=by
      rcases Nat.mod_two_eq_zero_or_one x with u|u <;>
        rcases Nat.mod_two_eq_zero_or_one y with v|v <;> rw [u,v] <;> decide
    omega

private def Grid (b : Bench mode ι) (d : ι → Nat) := ∀ {x y : ι → Nat},
  b.FreeWord x → b.FreeWord y → (∀ i, x i<2^d i) → (∀ i, y i<2^d i) →
  b.FreeWord (fun i => x i ^^^ y i)

private theorem doubleGrid (d : b.FreeWord (fun i => 2^F i)) (s : Grid b F) :
    Grid b (fun i => F i+F i) := by
  intro x y a c hx hy
  have high {z : ι → Nat} (h : ∀ i, z i < 2^(F i+F i)) (i : ι) :
      z i/2^F i<2^F i := Nat.div_lt_of_lt_mul (by rw [←Nat.pow_add];exact h i)
  have u := s (a.residue d) (c.residue d) (fun _ => mod_lt _ (two_pow_pos _))
    (fun _ => mod_lt _ (two_pow_pos _))
  have v := s (a.div d) (c.div d) (high hx) (high hy)
  exact (u.add (d.mul v)).congr fun i => by
    rw [←Nat.xor_mod_two_pow,←Nat.xor_div_two_pow,Nat.mod_add_div]

structure Ready (b : Bench mode ι) (H F : ι → Nat) : Prop extends tools : SpinBlock.Ready b H where
  fit : ∀ i, 4*F i ≤ H i
  f : b.FreeWord F

theorem dock {S z : ι→Nat} (r:SpinBlock.Ready b H) (a:b.WordIn S x) (c:b.WordIn S y)
    (step:∀ {B:Bench mode ι}, B.FreeWord (fun i=>2^SpinBlock.part (H i)) →
      Grid B (fun i=>SpinBlock.window (H i)) → B.FreeWord x → B.FreeWord y → B.FreeWord z) :
    b.WordIn S z := by
  let d i := SpinBlock.part (H i)
  let u i:=(x i,y i)
  let B:=b.extend (p w w) u
  have z:SpinBlock.Ready B H:=r.transfer (FreeReads.extend (t:=p w w) b u)
  have size:=z.stripe
  have one : Grid B d := by
    intro X Y u v p r
    have ix := (u.mul size).add v
    have z := z.pair ix fun i=>by
      rw [SpinBlock.window,Nat.pow_add]
      exact DigitArith.lt_join (p i) (r i)
    exact ⟨(z.snd.congr fun i=>by
      dsimp only [SpinBlock.item]; rw [Nat.xor_mod_two_pow, DigitArith.div_join (r i),DigitArith.mod_join (r i),mod_eq_of_lt (p i)]),
      size.small.mono fun i => le_of_lt (xor_lt_two_pow (p i) (r i))⟩
  have g:=step size (doubleGrid size one) ⟨Can.second.fst,a.small⟩ ⟨Can.second.snd,c.small⟩
  exact ⟨(Can.id.pair (a.dry.pair c.dry)).pipe (g.grain S).dry,g.small⟩

variable (q : Ready b H F)
include q

theorem Ready.link (E : d.FreeReads b φ) :
    Ready d (fun i => H (φ i)) (fun i => F (φ i)) :=
  ⟨q.tools.transfer E,fun i => q.fit (φ i),q.f.transfer E⟩

theorem Ready.power : b.FreeWord (fun i => 2^F i) :=
  q.tools.power q.f fun i => by have := q.fit i; omega

theorem Ready.xor {S:ι→Nat} (a : b.WordIn S x) (c : b.WordIn S y)
    (hx : ∀ i, x i < 2^H i) (hy : ∀ i, y i < 2^H i) :
    b.WordIn S (fun i => x i ^^^ y i) := by
  let d i := SpinBlock.part (H i)
  refine dock q.tools a c fun size h u v=>?_
  have D := (size.mul size).congr fun i => (Nat.pow_add 2 (d i) (d i)).symm
  have fit (i : ι) := pow_le_pow_right (by decide : 0<2)
    (SpinBlock.cover (H i)).2.1
  exact doubleGrid D h u v (fun i => lt_of_lt_of_le (hx i) (fit i))
    (fun i => lt_of_lt_of_le (hy i) (fit i))

theorem Ready.read {N J:ι→Nat} (n:b.FreeWord N) (j:b.FreeWord J)
    (h:∀i,N i≤H i) (p:∀i,J i≤H i) (a:b.FreeWord x) :
    b.FreeWord (fun i=>field (N i) (J i) (x i)) :=
  (a.div (q.tools.power j p)).residue (q.tools.power n h)
theorem Ready.bit {J:ι→Nat} (a:b.FreeWord x) (j:b.FreeWord J)
    (h:∀i,J i≤H i) : b.FreeWord (fun i=>if (x i).testBit (J i) then 0 else 1) :=
  ((WordIn.wc 1).sub (Bare.bitValue (a.div (q.tools.power j h)))).congr fun _=>by split <;> rfl
theorem Ready.chiNow {J:ι→Nat} (a:b.FreeWord x) (c:b.FreeWord y) (j:b.FreeWord J)
    (p:∀i,x i<2^J i) (r:∀i,y i<2^J i) (fit:∀i,J i≤H i) :
    b.Now sc (fun i=>chi (J i) (x i) (y i)) := by
  have h i:=pow_le_pow_right (by decide:0<2) (fit i)
  have t:=q.xor a c (fun i=>lt_of_lt_of_le (p i) (h i)) (fun i=>lt_of_lt_of_le (r i) (h i))
  refine (q.tools.phase (((a.add c).sub t).div (.wc 2)) j fit).congr fun i=>?_
  rw [carry,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide),WeightedAdjacency.signed,
    Pro9.B10.Sparse.chi_common,Pro9.B10.Sparse.common]
  simp only [Nat.testBit_and]
theorem Ready.comb {N:ι→Nat} {W:ι→Nat→Nat} (n:b.FreeWord N) (s:b.FreeWord x)
    (u:∀i,N i≤H i) (bound:∀i j,j<N i→W i j<2^H i)
    (mask:(b.scan N).PolyMoves (fun i=>H i.i) w fun i=>W i.i i.j):
    b.PolyMoves H w (fun i=>Hinge.comb (x i) (W i) (N i)):=by
  let X i:=Hinge.comb (x i) (W i)
  refine loopPoly (t:=w) (n.grain _) ((Small.self _).mono u) X ((Can.wc 0).toPoly _) ?_
  let E:=FreeReads.climbs (t:=w) b N X
  have z:=q.link E
  have j:=climbIndex (t:=w) n X
  have l (t:During N):X t.i t.j<2^H t.i:=
    Hinge.combL (fun i h=>bound _ i (Nat.lt_trans h t.hj)) _
  have y (t:During N):W t.i t.j<2^H t.i:=bound _ _ t.hj
  have sum:=(tokenNow (t:=w) b N X).toPoly (fun i=>H i.i)
  have hit:=(z.bit (s.transfer E) j (fun t=>le_trans (le_of_lt t.hj) (u _))).grain (fun t=>H t.i)
  have step:=z.xor (S:=fun t=>H t.i) (x:=fun t=>X t.i t.j) (y:=fun t=>W t.i t.j)
    ⟨sum,z.hw.mono fun t=>le_of_lt (l t)⟩
    ⟨mask.transfer (E.select (f:=id) j.toMoves),z.hw.mono fun t=>le_of_lt (y t)⟩ l y
  exact (hit.dry.branch step.dry sum).congr fun t=>by
    unfold X;conv=>rhs;rw [Hinge.comb]
    cases (x t.i).testBit t.j <;> simp
end
end Pro8.Shear

namespace Pro8.Bare
open Pro8.JointSelector Pro8.Shear
open Pro8.MixedLifts (Executes)
noncomputable section

variable [σ:Venue] {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.Cell} {N : ι → Nat} {A B : ι → Op}
  {f g : ι → Nat} {pos : ι → Nat → Nat} {gain : ι → JointSelector.Line}
  {b : Bench mode ι} {j x y : ι → Nat}

theorem rebase {v : ι → Nat × σ.K} (l : b.FreeWord y) (j : b.FreeWord x)
    (pick : b.Now (p w sc) v) (low : ∀ i,(v i).1<y i) :
    b.Now (p w sc) (fun i=>((v i).1+y i*(x i/y i),(v i).2)) :=
  let h := l.mul (j.div l)
  (pick.pair h.toMoves).then_do ((Can.first.fst.wadd Can.second
    ((l.small.mono fun i=>le_of_lt (low i)).add h.small)).pair Can.first.snd)

abbrev chain := @CodedOrbit.compose

theorem cnot_read {a b' : ι → Nat} (q : Ready b g f)
    (ha : b.FreeWord a) (hb : b.FreeWord b') (ax : ∀ i, a i+f i≤g i) (bx : ∀ i, b' i≤g i)
    (hx : b.FreeWord x) (lt : ∀ i,x i<2^g i) : b.FreeWord (fun i => cnot (f i) (a i) (b' i) (x i)) :=
  q.xor hx ((q.read q.f hb (fun i=>by have:=q.fit i;omega) bx hx).mul (q.tools.power ha fun i=>Nat.le_of_add_right_le (ax i)))
    lt fun i=>mask_below (field_lt ..) (ax i)

end
end Pro8.Bare
namespace Pro8.Orbit
noncomputable section
def standard [σ:Venue] (n:Nat) := S JordanWigner.gamma n
end
end Pro8.Orbit
section
variable [σ:Venue]
open Pro8.JointSelector Pro8.Bare Pro8.Shear Pro8.ChargedChart
namespace Pro8.Hinge
open Nat Slab
section
omit σ
def chunk (h x i:Nat):=field h (h*i) x
def pack (h n:Nat) (X:Nat→Nat):=Bill.total (fun i=>2^(h*i)*X i) n
variable {h n j:Nat} {X:Nat→Nat}
theorem bound (u:∀i,X i<2^h) (n:Nat):pack h n X<2^(h*n):=by
 induction n with
 |zero=>simp [pack,Bill.Prefix.start]
 |succ n ih=>
  rw [pack,Bill.Prefix.step,←pack,mul_succ,Nat.add_comm (h*n),Nat.pow_add,←div_lt_iff_lt_mul (two_pow_pos _),
   add_mul_div_left _ _ (two_pow_pos _),div_eq_of_lt ih,Nat.zero_add]
  exact u _
theorem take (u:∀i,X i<2^h) (e:j<n):chunk h (pack h n X) j=X j:=by
 induction n with
 |zero=>omega
 |succ n ih=>
  rw [pack,Bill.Prefix.step,←pack]
  by_cases v:j=n
  · subst j
    rw [chunk,field,add_mul_div_left _ _ (two_pow_pos _),div_eq_of_lt (bound u n),Nat.zero_add,mod_eq_of_lt (u n)]
  have p:j<n:=by omega
  have t:=mul_le_mul_left h p
  rw [mul_succ] at t
  rw [chunk,←field_trunc t,add_mul_mod_self_left,mod_eq_of_lt (bound u n)]
  exact ih p
end
theorem splitChi (a w x y:Nat):chi (a*w) x y=P (fun i=>chi a (chunk a x i) (chunk a y i)) w:=by
 induction w with
 |zero=>rw [Nat.mul_zero];rfl
 |succ w ih=>rw [mul_succ,chi_div,times,ih,chunk,chunk,field,field,chi_trunc,chi_swap a _ (_%_),chi_trunc,chi_swap a]
section
omit σ
variable {i j h x L:Nat}
theorem _root_.Pro8.Walk.low (p:x<2^(L*h)) (i:Nat) (l:j<h) :
 chunk L (i*2^(L*h)+x) j=chunk L x j:=by
 have u:=mul_le_mul_left L l
 rw [mul_succ] at u
 rw [chunk,←field_trunc u,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt p];rfl

theorem _root_.Pro8.Walk.high (p:x<2^(L*h)) (hi:i<2^L) :
 chunk L (i*2^(L*h)+x) h=i:=by
 rw [chunk,field,DigitArith.div_join p,Nat.mod_eq_of_lt hi]
end
theorem tensor (h n:Nat)(f:Nat→Nat→σ.K):
 S (fun x=>P (fun j=>f j (chunk h x j)) n) (2^(h*n))=P (fun j=>S (f j) (2^h)) n:=by
 induction n with
 |zero=>simp [Nat.mul_zero,unit,next,start,plus_zero]
 |succ n ih=>
  rw [mul_succ,Nat.add_comm (h*n),Nat.pow_add,blocks,times,←ih,S_lmul]
  refine S_congr fun x hx=>?_
  rw [S_mul]
  refine S_congr fun y hy=>?_
  rw [times,Pro8.Walk.high hy hx]
  apply congrArg (·*_)
  exact P_congr fun j hj=>congrArg _ (Pro8.Walk.low hy x hj)
end Pro8.Hinge
set_option maxRecDepth 4096
namespace Pro9.B10.Sparse.Rails

def cross (f x j:Nat):=field f (2*f*j+f) x + 2^f*field f (2*f*j) x
def swap (f m x:Nat):=Pro8.Hinge.pack (2*f) m (cross f x)
def wave (f m x:Nat):=P (fun j=>frequency f (2*f*j) x) m
end Pro9.B10.Sparse.Rails
namespace Pro8.Label
open Pro9.B10.Sparse.Rails
theorem foldedK (g a : Nat) (x : Line) (t : Nat) :
    K g a x t = ((2:σ.K)^g)⁻¹ * S (fun v=>wave g 1 v * x (update a v t)) (2^(2*g)) := by
  rw [K_apply,Nat.two_mul,Slab.unroll,S_comm]
  refine congrArg _ (S_congr fun v hv => S_congr fun u hu => ?_)
  have join : update a (u+2^g*v) t = update (a+g) v (update a u t) := by
    have e : u+2^g*v=v*2^g ^^^ u := by
      simpa [update,field,Nat.mod_one,Nat.mul_div_cancel v (two_pow_pos g)] using
        (change_formula hu 0 (v*2^g)).symm
    rw [e,←change_join]
    simp only [update,Nat.pow_add,Nat.mul_comm (2^a) (2^g),Nat.mul_assoc]
  simp [join,wave,times,unit,Pro9.B10.Sparse.frequency,field,one_mul,
    Nat.add_mul_mod_self_left,mod_eq_of_lt hu,
    mod_eq_of_lt hv,Nat.add_mul_div_left _ _ (two_pow_pos _),
    div_eq_of_lt hu]

end Pro8.Label
section
open Nat (add_mul_div_left add_mul_mod_self_left div_one)
set_option maxRecDepth 4096
namespace Pro8.Match
def sheet (m f x : Nat) := P (fun i=>Pro9.B10.Sparse.frequency f (2*f*i) x) m

variable {f j k p q m i u v : Nat}

omit σ in
theorem bit_eq (j p x : Nat) : WeightedAdjacency.flip x (j+p) = update j (2^p) x := by
  rw [WeightedAdjacency.flip, Nat.add_comm j, Nat.pow_add, update]

omit σ in
theorem block_gap {i b : Nat} (h : i ≠ b) (f : Nat) :
    2*f*i + 2*f ≤ 2*f*b ∨ 2*f*b + 2*f ≤ 2*f*i := by
  rw [←mul_succ, ←mul_succ]
  exact (show i<b ∨ b<i by omega).imp (mul_le_mul_left _) (mul_le_mul_left _)

theorem sheet_unit (m f x : Nat) : sheet m f x * sheet m f x = 1 := by
  rw [sheet,←P_mul]
  exact Eq.trans (P_congr fun _ _=>chi_unit ..) (P_one m)

end Pro8.Match
namespace Pro8.Tree
omit σ in
theorem block_fit {m f i : Nat} (hi : i<m) : 2*f*i+2*f ≤ 2*f*m := by
  rw [←mul_succ]
  exact mul_le_mul_left _ hi

end Pro8.Tree
namespace Pro9.B10.Sparse
theorem frequency_low {n j f : Nat} (fit : j+2*f≤n) (t : Nat) :
    frequency f j (t%2^n) = frequency f j t := by
  rw [frequency,frequency,Pro8.Shear.field_trunc (by omega),Pro8.Shear.field_trunc (by omega)]

end Pro9.B10.Sparse

namespace Pro9.B10.Sparse.Rails
open Pro8.Hinge Pro8.Slab
omit σ in
theorem cross_lt (f x j:Nat):cross f x j<2^(2*f):=by
  rw [cross,Nat.two_mul f,Nat.pow_add,Nat.add_comm,Nat.mul_comm (2^f)]
  exact DigitArith.lt_join (field_lt ..) (field_lt ..)
omit σ in
theorem swap_lt (f m t:Nat):swap f m t<2^(2*f*m):=bound (cross_lt f t) _
theorem centered (f m x y:Nat):
    wave f m (swap f m x ^^^ y)=wave f m x*wave f m y*chi (2*f*m) x y:=by
  rw [wave,wave,wave,splitChi,←P_mul,←P_mul]
  refine P_congr fun j hj=>?_
  let k:=2*f*j
  have e:=take (cross_lt f x) hj
  change field (2*f) k (swap f m x)=_ at e
  have l:=congrArg (field f 0) e
  have h:=congrArg (field f f) e
  have d:=field_lt f (2*f*j+f) x
  rw [nest (by omega),Nat.add_zero,cross] at l
  rw [nest (by omega),cross] at h
  conv at l => rhs; rw [field,Nat.pow_zero,div_one,add_mul_mod_self_left,mod_eq_of_lt d]
  conv at h => rhs; rw [field,add_mul_div_left _ _ (two_pow_pos _),div_eq_of_lt d,Nat.zero_add,mod_eq_of_lt (field_lt ..)]
  have g (a b:Nat):chi a (x/2^b%2^a) (y/2^b%2^a)=chi a (x/2^b) (y/2^b):=by
    rw [chi_trunc,chi_swap,chi_trunc,chi_swap]
  have c:chi (2*f) (chunk (2*f) x j) (chunk (2*f) y j)=
      chi f (field f k x) (field f k y)*chi f (field f (k+f) x) (field f (k+f) y):=by
    unfold chunk field k
    rw [g,g,g,Nat.pow_add,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,Nat.two_mul,chi_div]
  have X (a b j:Nat):field f j (a^^^b)=field f j a^^^field f j b:=by
    rw [field,Nat.xor_div_two_pow,Nat.xor_mod_two_pow];rfl
  rw [c,frequency,frequency,frequency,X,X,l,h,chi_xor,chi_swap _ (_^^^_),chi_swap _ (_^^^_),chi_xor,chi_xor,
    chi_swap f (field f (k+f) y) (field f k y),chi_swap f (field f (k+f) y) (field f (k+f) x)]
  unfold k
  ac0
theorem wave_sq (f m t : Nat) : wave f m t * wave f m t=1 := by
  exact Pro8.Match.sheet_unit ..

end Pro9.B10.Sparse.Rails
namespace Pro8.Label
open Pro9.B10.Sparse (frequency frequency_low)
open Pro9.B10.Sparse.Rails

theorem P_pick {f:Nat→σ.K} {k n:Nat} (h:k<n) (p:∀j<n,j≠k→f j=1) : P f n=f k := by
  refine Eq.trans ?_ ((P_delta f k n).trans (ite_eq_left h))
  exact P_congr fun j hj=>by split <;> first|rfl|exact p j hj (by assumption)

end Pro8.Label
end
end
namespace Pro8.Tree
end Pro8.Tree
namespace Pro8.SpinBlock
noncomputable section

variable [σ:Venue] {mode : Bool} {ι : Type u} {b : Bench mode ι} {x k : ι → Nat}

theorem linear {s t : Ty} {u : ι → s.Cell} {v : ι → t.Cell}
    (h : PolyCan mode k k s t u v) :
    Can mode (fun i => 2^k i) s t u v (fun i => 2^k i) := by
  exact (Bare.poly_under h).ambient ((Small.self _).mono fun _=>le_of_lt Nat.lt_two_pow_self)

theorem sqrt (hx : b.PolyWord x) : b.PolyWord fun i => Nat.sqrt (x i) := by
  let C : Bench mode ι := ⟨b.size,w,x⟩
  have v : C.FreeWord x := ⟨Can.id,hx.small⟩
  have run := ProResearch.PaidMetadata.integer_sqrt_moves v
  exact ⟨hx.dry.pipe (PolyCan.of_can run hx.small),hx.small.mono fun _ => le_trans (Nat.le_mul_self _) (Native2Sqrt.sqrt_le _)⟩

end
end Pro8.SpinBlock
end
namespace Pro8.Label
open Pro8.ListCode64 Pro8.ChargedChart
def foot (a f : Nat) := 2*f*queries a
end Pro8.Label

namespace Pro8.Halo
noncomputable def tune [F:OAI.PowerSaving.RAM.Venue] (m b i t:Nat):F.K:=Shear.chi m (Shear.field m b t) (2^i)
end Pro8.Halo
end


section
section
open Nat (le_of_lt mul_le_mul_left pow_le_pow_right)
namespace Pro8.Hinge
open Nat OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing Venue Shear Slab
section
variable [F:Venue] {n j:Nat}
theorem P0 {f:Nat→F.K}(l:j<n)(e:f j=0):P f n=0:=by
 induction n with
 |zero=>omega
 |succ n ih=>rw [times];by_cases h:j=n;subst j;rw [e,mul_zero];rw [ih (by omega),zero_mul]
end
section
open Bench Ty Pro9.B10.Sparse
variable [Venue] {m:Bool} {ι:Type _} {b:Bench m ι} {k n x i a u d h r j q y:ι→Nat}
theorem ck (N:b.PolyWord n)(I:b.PolyWord i)(X:b.PolyWord x)
 (s:Small b.size fun t=>2^(n t*k t)) (l:∀t,i t<k t):
 b.PolyWord fun t=>chunk (n t) (x t) (i t):=
 (X.div ((N.mul I).pow2 (s.mono fun t=>pow_le_pow_right (by decide)
  (mul_le_mul_left _ (le_of_lt (l t)))))).residue (N.pow2 (s.mono fun t=>
   pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt (l t)))))
end
end Pro8.Hinge
end

section
open Nat (le_add_right le_mul_of_pos_right le_of_eq le_of_lt le_refl lt_of_lt_of_le mod_lt
  mul_le_mul_left mul_succ ne_of_gt pow_le_pow_right two_pow_pos)
section
open OAI.PowerSaving.RAM.SumRing
noncomputable section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty
open Venue hiding cat start
universe u
namespace Pro8

section
open Shear

namespace Walk
open Hinge (chunk pack liftS)
variable {i j k h x L q t:Nat} {n r:Nat→Nat}
theorem inWord (L g j:Nat):chunk L g j<2^L:=mod_lt _ (two_pow_pos _)

variable [σ:Venue]
omit σ in
theorem part (c:Nat→Nat) (hi:i<q):c i≤Bill.total c q:=by
 induction q with
 | zero=>omega
 | succ q ih=>
   rw [Bill.Prefix.step]
   by_cases e:i=q
   · subst i;exact Nat.le_add_left ..
   · exact (ih (by omega)).via (le_add_right ..)
def Honest (L d t:Nat):Prop:=2^L=d+1 ∧ t=3*d
def active (L b h:Nat):=Bill.total (fun j=>if chunk L b j=0 then 0 else 1) h

variable {d a y c b:Nat}

def gate (i j:Nat)(w:σ.K):σ.K:=if i≤j ∧ j≤i+1 then w else 0
def blend (s:Bool) (r i:Nat) (u v:σ.K) : σ.K:=
 if i=0 then (if s then u else 2⁻¹*(u+v)) else if i=r then 2⁻¹*(u-v) else 0
def tree (L t x:Nat) (s:Bool) : Nat→Nat→Nat→σ.K
 |0,r,_=>if r=0 then 1 else 0
 |h+1,r,y=>
   let c:=t-(h+1)
   let z:=tree L t x s h
   let i:=chunk L x h
   if r=0 then (if i=0 then z r (y+2) else 0) else
     blend s r i (z r (y+2)+gate y c (z (r-1) (c+1))) (z r y-gate c y (z (r-1) (c+1)))

def score (L d t x:Nat):σ.K:=tree L t x false t d 0
def share (L d t x:Nat):σ.K:=tree L t x true t d 0
def still (r a y c:Nat):σ.K:=if a=0 then
 (if r=0 then 1 else if y<c then 2 else if y=c then 1 else 0) else 0

theorem drift (a c y:Nat) {r:Nat} (p:r≠0) :
 still r a (y+2) (c+1)+gate y c (still (r-1) a (c+1) (c+1))=still r a y c ∧
 still r a y (c+1)-gate c y (still (r-1) a (c+1) (c+1))=still r a y c:=by
 refine ⟨?_,Eq.symm (apart ?_)⟩
 all_goals
   by_cases e:a=0 <;> simp [still,gate,p,e]
   repeat' first | rfl | rw [add_zero] | rw [plus_zero] | rw [←two_add] | omega | split

theorem slack (m:h≤t) {r:Nat} (l:r+2*active L x h+(t-h)≤h+y) :
 tree L t x true h r y=still r (active L x h) y (t-h):=by
 induction h generalizing r y with
 |zero=>
   rw [tree,active,Bill.Prefix.start,still]
   by_cases z:r=0
   · simp [z]
   rw [ite_eq_right z,ite_eq_left rfl,ite_eq_right z,ite_eq_right (by omega),ite_eq_right (by omega)]
 |succ h ih=>
   let c:=t-(h+1)
   have k:t-h=c+1:=by unfold c;omega
   let i:=chunk L x h
   let a:=active L x h
   have e:active L x (h+1)=a+(if i=0 then 0 else 1):=Bill.Prefix.step ..
   have u (r y:Nat) (p:r+2*a+c+1≤h+y):
      tree L t x true h r y=still r a y (c+1):=by
     rw [←k];exact ih (by omega) (by rw [k];omega)
   rw [e] at l
   rw [e,tree]
   by_cases z:r=0
   · rw [ite_eq_left z]
     by_cases g:i=0
     · rw [ite_eq_left g,ite_eq_left g,Nat.add_zero,u _ _ (by omega)]
       simp [still,z]
     rw [ite_eq_right g,ite_eq_right g];simp [still]
   have p:tree L t x true h r (y+2)+gate y c (tree L t x true h (r-1) (c+1))=still r a y c:=by
     rw [u _ _ (by omega),←(drift a c y z).1]
     by_cases w:y≤c∧c≤y+1
     · rw [u (r-1) _ (by omega)]
     simp [gate,w]
   rw [ite_eq_right z,p,blend]
   by_cases v:i=0
   · rw [ite_eq_left v,ite_eq_left v,Nat.add_zero];rfl
   rw [ite_eq_right v,ite_eq_right v]
   rw [ite_eq_right v] at l
   have q:tree L t x true h r y-gate c y (tree L t x true h (r-1) (c+1))=still r a y c:=by
     rw [u _ _ (by omega),←(drift a c y z).2]
     by_cases w:c≤y∧y≤c+1
     · rw [u (r-1) _ (by omega)]
     simp [gate,w]
   rw [q,diagonal,mul_zero]
   simp [still]

theorem seed (a:Honest L d t) (l:active L b t≤d):
 share L d t b=(if active L b t=0 then 1 else 0):=by
 rw [share,slack (le_refl _) (by have:=a.2;omega)]
 unfold still;simp

theorem initial (a:Honest L d t) (z:active L b t=0) : share L d t b=1:=
 (seed a (by omega)).trans (ite_eq_left z)
theorem swept (a:Honest L d t) (z:0<active L b t) (l:active L b t≤d):share L d t b=0:=
 (seed a l).trans (ite_eq_right (ne_of_gt z))
theorem earlier (p:x<2^(L*h))(i t:Nat)(s:Bool):
 tree L t (i*2^(L*h)+x) s h=tree L t x s h:=by
 suffices ∀j,j≤h→tree L t (i*2^(L*h)+x) s j=tree L t x s j from this h (le_refl _)
 intro j
 induction j with
 |zero=>intro;rfl
 |succ j ih=>intro l;funext n y;rw [tree,tree,low p i l,ih (by omega)]

theorem scaled (a:σ.K) (r i:Nat) (u v:σ.K):
 a*blend false r i u v=blend false r i (a*u) (a*v):=by
 unfold blend
 split
 · simp only [Bool.false_eq_true,↓reduceIte];rw [mul_left_comm,left_distrib]
 split;rw [mul_left_comm,mminus];rw [mul_zero]

theorem guarded (a:σ.K) (i j:Nat) (v:σ.K):a*gate i j v=gate i j (a*v):=by
 unfold gate;split;rfl;rw [mul_zero]

theorem reflect (g:Nat→σ.K) (e:g 0=1) (f:∀i,g i=1 ∨ g i= -1 ∧ i≠0)
 (l:h≤t) {r y z:Nat} (v:g r=1 ∧ z=y ∨ g r= -1 ∧ r≠0 ∧ y+z=2*(t-h)) :
 P (fun j=>g (chunk L x j)) h * tree L t x false h r z=
 P (fun i=>g (i+1)) r * tree L t x false h r y:=by
 induction h generalizing r y z with
 |zero=>rw [tree,tree,unit];split;subst r;rw [unit];rw [mul_zero,mul_zero]
 |succ h ih=>
   let c:=t-(h+1)
   let A:=P (fun i=>g (chunk L x i)) h
   let B i:=P (fun j=>g (j+1)) i
   let T:=tree L t x false h
   have u (r):A*T r (c+1)=B r*T r (c+1):=ih (by omega)
    ((f r).imp (fun a=>⟨a,rfl⟩) (fun a=>⟨a.1,a.2,by unfold c;omega⟩))
   rw [tree,tree,times]
   by_cases k:r=0
   · subst r
     have zy:z=y:=v.elim And.right fun h=>False.elim (h.2.1 rfl)
     subst z
     simp only [↓reduceIte]
     split
     · rw [show g (chunk L x h)=1 by rw [show chunk L x h=0 by assumption,e],mul_one]
       exact ih (by omega) (.inl ⟨e,rfl⟩)
     rw [mul_zero,mul_zero]
   rw [ite_eq_right k,ite_eq_right k]
   have W:A*T (r-1) (c+1)=B r*(g r*T (r-1) (c+1)):=by
     rw [u,←mul_assoc];congr 1
     have q:B r=B (r-1)*g r:=by rw [show r=(r-1)+1 by omega];unfold B;rw [times];simp
     rw [q,mul_assoc]
     rcases f r with h|⟨h,_⟩
     · rw [h,one_mul,mul_one]
     rw [h,neg_mul,one_mul,mul_neg,mul_neg,opp,mul_one]
   rw [mul_comm A,mul_assoc,scaled A,scaled (B r),left_distrib,guarded,mminus,guarded,left_distrib (B r),guarded,
     mminus (B r),guarded,W]
   rcases v with ⟨v,rfl⟩|⟨v,_,w⟩
   · rw [v,one_mul]
     have w (j):A*T r j=B r*T r j:=ih (by omega) (.inl ⟨v,rfl⟩)
     rw [w,w z]
     unfold blend
     split
     · rename_i t;rw [t,e,one_mul]
     split
     · rename_i t;rw [t,v,one_mul]
     exact mul_zero _
   have a:A*T r (z+2)=B r * T r y:=ih (by omega) (.inr ⟨v,k,by omega⟩)
   have b:A*T r z=B r * T r (y+2):=ih (by omega) (.inr ⟨v,k,by omega⟩)
   have j (r s u v:Nat)(x:σ.K)(h:(r≤s∧s≤r+1)↔(u≤v∧v≤u+1)):
      gate r s (-x)= -gate u v x:=by
     unfold gate;simp only [h];split;rfl;rw [←zero_sub,diagonal]
   rw [a,b,v,neg_mul,one_mul,mul_neg,j z c c y _ (by unfold c;omega),j c z y c _ (by unfold c;omega),
       ←sub_eq_add_neg,sub_eq_add_neg (B r * T r (y+2)),opp]
   unfold blend
   split
   · rename_i m;rw [m,e,one_mul];simp only [Bool.false_eq_true,↓reduceIte];rw [add_comm]
   split
   · rename_i m;rw [m,v,neg_mul,one_mul,←mul_neg,oppminus]
   exact mul_zero _

theorem parity (g:Nat→σ.K) (e:g 0=1) (f:∀i,g i*g i=1) (p:score L d t x≠0) :
 P (fun j=>g (chunk L x j)) t=P (fun i=>g (i+1)) d:=by
 have v (i):g i=1 ∨ g i= -1 ∧ i≠0:=by
   by_cases l:g i=1
   · exact .inl l
   refine .inr ⟨cancel (show g i-1≠0 from fun h=>l (subnull h)) ?_,fun q=>l (q ▸ e)⟩
   rw [mul_comm _ (g i),mminus,f,mul_one,mul_neg,mul_one,oppminus]
 refine cancel p ?_
 rw [mul_comm (score ..),mul_comm (score ..)]
 exact reflect g e v (le_refl t) ((v d).imp (fun a=>⟨a,rfl⟩) (fun a=>⟨a.1,a.2,by omega⟩))

variable [Char0]
section
open Bare
variable {m:Bool} {ι:Type _} {b:Bench m ι} {x y i z L q h d t:ι→Nat}
structure Data (b:Bench m ι) (L d t:ι→Nat):Prop where
 bits:b.PolyWord L
 n:b.PolyWord d
 total:b.PolyWord t
 honest:∀s,Honest (L s) (d s) (t s)
 room:Small b.size fun s=>2^(L s*t s)

namespace Data
variable (p:Data b L d t)
include p
section
omit [Char0]
theorem pull {κ:Type _}{a:Bench m κ}{f:κ→ι} (e:a.PolyReads b f):
 Data a (fun j=>L (f j)) (fun j=>d (f j)) (fun j=>t (f j)):=
 ⟨draw e p.bits,draw e p.n,draw e p.total,fun _=>p.honest _,(p.room.reindex f).trans e.size⟩
theorem letters:b.PolyWord fun i=>2^L i:=
 p.bits.pow2 ((p.n.add (.wc 1)).small.mono fun i=>le_of_eq (p.honest i).1)
theorem word (X:b.PolyWord x) (I:b.PolyWord i) (l:∀s,i s<t s):
 b.PolyWord fun s=>chunk (L s) (x s) (i s):=Hinge.ck p.bits I X p.room l
end

end Data
end

end Walk
end

section
open Shear Walk

namespace Label
open Hinge (chunk pack take bound)
theorem walk_prefix (L x j:Nat):
 x%2^(L*(j+1))=x%2^(L*j)+2^(L*j)*chunk L x j:=by
 conv=>lhs;rw [mul_succ,Nat.pow_add,←Nat.mod_add_div (x%(2^(L*j)*2^L)) (2^(L*j)),
   Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self]
 rfl

theorem stitch (L x n:Nat):pack L n (chunk L x)=x%2^(L*n):=by
 induction n with
 | zero=>simp [pack,Bill.Prefix.start,Nat.mod_one]
 | succ n ih=>rw [pack,Bill.Prefix.step,←pack,ih,walk_prefix]

theorem unpack {L x y t:Nat}(p:x<2^(L*t))(q:y<2^(L*t)) :
 (∀j<t,chunk L x j=chunk L y j)↔x=y:=by
 constructor
 · intro e
   rw [←Nat.mod_eq_of_lt p,←Nat.mod_eq_of_lt q,←stitch,←stitch]
   exact Bill.congr_total fun j hj=>by rw [e _ hj]
 · rintro rfl;exact fun _ _=>rfl

structure Panel where
 a:Nat
 H:Nat
 L:Nat
 b:Nat
namespace Panel
variable (c:Panel)
def d:=2^c.L-1
def t:=3*c.d
def J:=c.H+3
def r:=1+(c.L+c.J)
def P:=2^c.r
def m:=ListCode64.queries c.a
def f:=c.d*c.b
def volume:=2^(c.r*c.t)
def count:=2^(c.L*c.t)
def s (x j:Nat):=active c.L x j
def pick (x j:Nat):=chunk c.L x j
def atV (w j:Nat):=chunk c.r w j
def quiet (x w v:Nat):Prop:=∀j<c.t,c.pick x j=0→c.atV w j=c.atV v j

theorem honest:Honest c.L c.d c.t:=⟨by unfold d;have:=two_pow_pos c.L;omega,rfl⟩
variable {c} {w v y x b i u j:Nat}

variable (c)

variable {c}

section
variable [σ:Venue]
open Bare
variable {m:Bool} {ι:Type _} {b:Bench m ι} {x i z h j u v w:ι→Nat} {c:ι→Panel}

structure Gear (b:Bench m ι) (c:ι→Panel):Prop where
 a:b.PolyWord fun t=>(c t).a
 H:b.PolyWord fun t=>(c t).H
 data:Walk.Data b (fun t=>(c t).L) (fun t=>(c t).d) (fun t=>(c t).t)
 width:Small b.size fun t=>(c t).volume
 carry:Small b.size fun t=>2^(c t).t
 key:Small b.size fun t=>2^(c t).a

namespace Gear
variable (g:Gear b c)
include g
theorem moved {κ:Type _}{a:Bench m κ}{f:κ→ι} (e:a.PolyReads b f):
 Gear a (fun j=>c (f j)):=
 ⟨draw e g.a,draw e g.H,g.data.pull e,(g.width.reindex f).trans e.size,
   (g.carry.reindex f).trans e.size,(g.key.reindex f).trans e.size⟩
theorem J:b.PolyWord fun i=>(c i).J:=g.H.add (.wc 3)
theorem r:b.PolyWord fun i=>(c i).r:=(WordIn.wc 1).add (g.data.bits.add g.J)
theorem mword:b.PolyWord fun i=>(c i).m:=(g.a.pow2 g.key).sub (.wc 1)
theorem Pword (h:∀i,0<(c i).t):b.PolyWord fun i=>(c i).P:=
 g.r.pow2 (g.width.mono fun i=>pow_le_pow_right (by decide)
   (le_mul_of_pos_right _ (h i)))
theorem atWord (Y:b.PolyWord x)(I:b.PolyWord i)(l:∀t,i t<(c t).t):
 b.PolyWord fun t=>(c t).atV (x t) (i t):=Hinge.ck g.r I Y g.width l
theorem rank (B:b.PolyWord x)(J:b.PolyWord j)(l:∀i,j i≤(c i).t):
 b.PolyWord fun i=>(c i).s (x i) (j i):=by
 let e:=PolyReads.scan b j
 have D:=(g.moved e).data.word (draw e B) (scanIndex J) fun y=>lt_of_lt_of_le y.hj (l _)
 exact sumWord J J.small _ (iteN (Decides.eq D (.wc 0)) (.wc 0) (.wc 1))

omit σ g in
theorem sBound (c:Panel)(x j:Nat):c.s x j≤j:=
 (Bill.total_le (b:=fun _=>1) (fun _ _=>by split <;> omega)).via
 (le_of_eq ((Bill.constant ..).trans (Nat.mul_one _)))

end Gear
end
end Panel
end Label
end

end Pro8
end
end
end
open Nat (le_add_right le_of_lt le_refl lt_of_lt_of_le lt_succ_of_lt mod_lt pow_le_pow_right
  two_pow_pos xor_assoc xor_comm xor_self xor_zero)
open OAI.PowerSaving.RAM.SumRing
section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Ty
open Venue hiding cat

namespace Pro8.Tree
open JointSelector ChargedChart Shear
open JordanWigner (gamma)
noncomputable section
variable [σ:Venue] {i j k:Nat}
def oddWord (k:Nat):=2*2^(2*(k/2))/3
def pin (k:Nat):=diag (chi k (oddWord k))
def bar (k i:Nat):=if i%2=1 then pin k*gamma i else gamma i
theorem unitSeal (k:Nat):pin k*pin k=1:=by
 refine Op.point fun f x=>?_
 rw [pin,Op.mul_apply,diag_apply,diag_apply,←mul_assoc,chi_unit,one_mul];rfl
theorem commute (hi:i<k):gamma i*pin k=twist i (pin k*gamma i):=by
 have step (a:Nat):2^(a+1)%6=2+2*(a%2):=by
  induction a with
  | zero=>rfl
  | succ a ih=>rw [Nat.pow_succ,Nat.mul_mod,ih,show 2%6=2 from rfl];rcases Nat.mod_two_eq_zero_or_one a with h|h <;>rw [h,show (a+1)%2=1-a%2 by omega,h] <;>rfl
 have a:(oddWord k).testBit i=decide (i%2=1):=by
  rw [oddWord,Nat.testBit_eq_decide_div_mod_eq,Nat.div_div_eq_div_mul,Nat.mul_comm 3,
   ←Nat.div_div_eq_div_mul,←Nat.pow_succ',show (2*(k/2)).succ=i+(2*(k/2)-i+1) by omega,
   Nat.pow_add,Nat.mul_div_cancel_left _ (two_pow_pos _)]
  have:=step (2*(k/2)-i)
  congr 1;exact propext (by omega)
 have h:chi k (oddWord k) (2^i)=if i%2=1 then -1 else 1:=by
  rw [chi,Label.P_pick hi (by intro j _ ne;simp [Ne.symm ne])]
  simp [a]
 refine Op.point fun f x=>?_
 unfold twist
 split<;>simp only [gamma,Op.mul_apply,pin,diag_apply,JordanWigner.apply,Nat.zero_add,
  WeightedAdjacency.flip,chi_xor,h,Op.neg_apply,Pi.neg_apply] <;>
   simp_all only [ite_true,ite_false,mul_neg,neg_mul,mul_one] <;> rw [mul_left_comm]
theorem legal (k:Nat):Laws k (bar k):=by
 have odd {i}(hi:i<k)(e:i%2=1):pin k*gamma i*pin k= -gamma i:=by
  rw [mul_assoc,commute hi,twist,ite_eq_left e,mul_neg,←mul_assoc,unitSeal,one_mul]
 have even {i}(hi:i<k)(e:¬i%2=1):gamma i*pin k=pin k*gamma i:=(commute hi).trans (ite_eq_right e)
 constructor
 · intro i hi
   unfold bar twist
   split
   · next a=>rw [←mul_assoc,odd hi a,neg_mul,gamma,JordanWigner.square]
   exact JordanWigner.square ..
 intro i hi j hj ne
 have h:gamma i*gamma j= -(gamma j*gamma i):=JordanWigner.skew 0 _ _ ne
 unfold bar
 split <;>rename_i a <;> split <;>rename_i b
 · rw [←mul_assoc,odd hi a,←mul_assoc,odd hj b,neg_mul,neg_mul,h]
 · rw [mul_assoc,←mul_assoc (gamma j),even hj b,mul_assoc,h,mul_neg]
 · rw [←mul_assoc,even hi a,mul_assoc,mul_assoc,h,mul_neg]
 · exact h
def reflect (k:Nat) (X:Op):=(2:σ.K)⁻¹ • ((1+pin k)*X+(pin k-1)*X*pin k)
theorem exchange [Venue.Char0] {r:Nat} (hr:r≤k):
   reflect k (Orbit.standard r)=S (bar k) r ∧ reflect k (S (bar k) r)=Orbit.standard r:=by
 have e (B:Nat→Op)(h:∀i<r,B i*pin k=twist i (pin k*B i)):
     reflect k (S B r)=S (fun i=>if i%2=1 then pin k*B i else B i) r:=by
  rw [reflect,S_lmul,S_lmul,S_mul,←S_add,←Op.sum_smul]
  refine S_congr fun i hi=>?_
  rw [right_distrib,one_mul,mul_assoc _ (B i),h i hi,twist]
  have t: (pin k-1)*(pin k*B i)=B i-pin k*B i:=by rw [Op.sub_mul,←mul_assoc,unitSeal,one_mul,one_mul]
  split
  · rw [mul_neg,t,oppminus,sub_eq_add_neg,show ∀ b c:Op,b+c+(c+ -b)=c+c by intro b c;rw [add_comm c (-b),rotate,add_comm b,neg_add_cancel,plus_zero],←Op.dbl,←Op.smul_mul_smul,inv_mul_cancel two_ne_zero,Op.smul_one]
  rw [t,sub_eq_add_neg,rotate,add_comm (pin k*B i),neg_add_cancel,add_zero,←Op.dbl,←Op.smul_mul_smul,inv_mul_cancel two_ne_zero,Op.smul_one]
 refine ⟨e _ (fun i hi=>commute (lt_of_lt_of_le hi hr)),?_⟩
 have u (i:Nat)(hi:i<r):bar k i*pin k=twist i (pin k*bar k i):=by
  unfold bar
  split
  · rw [mul_assoc,commute (lt_of_lt_of_le hi hr)];unfold twist;split <;> simp only [mul_neg]
  · exact commute (lt_of_lt_of_le hi hr)
 rw [e _ u]
 refine S_congr fun i _=>?_
 unfold bar;split;rw [←mul_assoc,unitSeal,one_mul];rfl
end
end Pro8.Tree
namespace Pro8.Match
noncomputable section
set_option maxHeartbeats 700000
structure Arc where
  k : Nat
  z : Nat
  side : Nat
  large : 4≤k
namespace Arc
open WeightedAdjacency (signed same_bit flip)
open CliffordCNOT (signs sign_square)
variable (q:Arc) {i j r:Nat}
def R:=(q.k+3)/4
def base (i:Nat):=4*i+2*(q.side%2)
def v (i:Nat):=q.base i+(if q.z<2 then q.z else i%2)
def color (i p:Nat):=if i%2=p%2 then 2+(p.log2/2)%2 else p%2
def A (i:Nat):=if 0<q.v i ∧ q.v i<q.k ∧ color i (q.v i)=q.z then 0 else 1
def p (i:Nat):=min (q.k-1) (max 1 (q.v i))
theorem bounds (hi:i<q.R):i<q.p i ∧ q.p i<q.k ∧ q.p i≤4*i+3:=by
  have:=q.large
  unfold R at hi
  unfold p
  have u:4*i≤q.v i ∧ q.v i≤4*i+3:=by unfold v base;split <;>omega
  omega
theorem slot {i}(a:q.A i=0):q.p i=q.v i:=by
 unfold p;unfold A at a;split at a <;>omega
theorem active {i}(a:q.A i=0):4*i≤q.p i ∧ color i (q.p i)=q.z:=by
 rw [q.slot a]
 unfold A at a;split at a
 · exact ⟨by unfold v base;omega,by rename_i t;exact t.2.2⟩
 contradiction
theorem sep (hi:i<q.R)(hj:j<q.R)(a:q.A i=0)(b:q.A j=0):
    q.p i≠j ∧ (q.p i=q.p j → i=j) ∧ (i<j ↔ q.p i<q.p j):=by
  have c:=q.bounds hi;have x:=q.active a
  have d:=q.bounds hj;have y:=q.active b
  refine ⟨?_,by omega,by by_cases i=j;subst j;omega;omega⟩
  rintro rfl
  have h:=x.2.trans y.2.symm
  have g:=Nat.log2_def (q.p (q.p i))
  have w:=Nat.log2_def (q.p (q.p i)/2)
  rw [ite_eq_left (show 2≤q.p (q.p i) by omega),w,ite_eq_left (show 2≤q.p (q.p i)/2 by omega),show q.p (q.p i)/2/2=q.p i by omega] at g
  unfold color at h
  split at h <;> split at h <;>omega
def on (x i:Nat):=q.A i=0 ∧ x.testBit i
instance (x i:Nat):Decidable (q.on x i):=by unfold on;infer_instance
def cut (v:Nat→Nat)(r:Nat):=if q.A r=0 then v r else 0
def mark (x:Nat):=Hinge.comb x (q.cut fun i=>2^q.p i)
theorem step (x:Nat) (v:Nat→Nat) (r:Nat):
 Hinge.comb x (q.cut v) (r+1)=Hinge.comb x (q.cut v) r ^^^ (if q.on x r then v r else 0):=by
  rw [Hinge.comb];by_cases a:q.A r=0 <;>simp [cut,on,a]
def C (x:Nat):=x ^^^ q.mark x q.R
theorem fresh (x:Nat) (h:∀i<r,q.A i=0→q.p i≠j):
    (q.mark x r).testBit j=false:=by
  induction r with
  | zero=>simp [mark,Hinge.comb]
  | succ r ih=>
    unfold mark at *;rw [q.step,Nat.testBit_xor,ih (fun i a=>h i (lt_succ_of_lt a))]
    split
    · next p=>simp [h r (Nat.lt_succ_self r) p.1]
    simp
theorem secure (x:Nat):q.mark x q.R<2^q.k:=by
  apply Nat.lt_pow_two_of_testBit
  intro j h
  exact q.fresh x fun i a _=>Nat.ne_of_lt (lt_of_lt_of_le (q.bounds a).2.1 h)
theorem stable (x:Nat)(hi:i<q.R)(a:q.A i=0):(q.C x).testBit i=x.testBit i:=by
  simp [C,q.fresh (r:=q.R) (j:=i) x fun _ u e=>(q.sep u hi e a).1]
theorem agree {x y:Nat}(v:Nat→Nat)(h:∀i<q.R,q.A i=0→x.testBit i=y.testBit i):
     Hinge.comb x (q.cut v) q.R=Hinge.comb y (q.cut v) q.R:=by
  suffices ∀ r:Nat,r≤q.R→Hinge.comb x (q.cut v) r=Hinge.comb y (q.cut v) r from this _ (le_refl _)
  intro r l
  induction r with
  |zero=>rfl
  |succ r ih=>rw [q.step,q.step,ih (le_of_lt l)];by_cases a:q.A r=0 <;>simp [on,a,h r l]
theorem twice (x:Nat):q.C (q.C x)=x:=by
  have v:=q.agree (x:=q.C x) (y:=x) (fun i=>2^q.p i) (fun _=>q.stable x)
  unfold C mark at *
  rw [v,xor_assoc,xor_self,xor_zero]
theorem moved (hi:i<q.R)(a:q.A i=0)(x:Nat):q.C (flip x i)=flip (flip (q.C x) i) (q.p i):=by
  rw [C,C,mark,mark,show Hinge.comb (flip x i) (q.cut fun i=>2^q.p i) q.R=_ from Label.Motion.toggle _ _ _ _,ite_eq_left hi,Label.Motion.pulse,cut,ite_eq_left a]
  unfold WeightedAdjacency.flip
  rw [←xor_assoc,xor_assoc x,xor_comm (2^i),←xor_assoc]

variable [σ:Venue]
def I (i x:Nat):=sign (i+1) (q.p i) x
def J (x r:Nat):=P (fun i=>if q.on x i then q.I i x else 1) r
theorem sq (i x:Nat):q.I i x*q.I i x=1:=by
  unfold I sign
  rw [show ∀ a b:σ.K,a*b*(a*b)=a*a*(b*b) by intros;ac0,sign_square,sign_square,one_mul]
theorem cross (hi:i<q.R)(x t:Nat):q.I i (flip x t)=if i<t ∧ t<q.p i then -q.I i x else q.I i x:=by
  have:=(q.bounds hi).1
  unfold I sign;rw [signs,signs]
  split <;>split <;>split <;>first|omega|simp only [neg_mul,mul_neg,opp]|rfl
theorem gauge (hi:i<q.R)(a:q.A i=0)(x:Nat):
    q.J x q.R*q.J (flip x i) q.R=q.I i (q.C x):=by
  have g (r:Nat)(hr:r≤q.R):
      q.J x r*q.J (flip x i) r=q.I i (x ^^^ q.mark x r)*(if i<r then 1 else q.I i x):=by
    induction r with
    | zero=>simp [J,unit,mark,Hinge.comb,q.sq,one_mul]
    | succ r ih=>
      rw [J,J,times,times,show ∀ a b c d:σ.K,a*b*(c*d)=a*c*(b*d) by intros;ac0]
      change q.J x r*q.J (flip x i) r*_ = _
      rw [ih (le_of_lt hr),show q.mark x (r+1)=q.mark x r ^^^ _ from q.step ..]
      by_cases h:i=r
      · subst r
        have m (t:Nat):q.I i (t ^^^ 2^q.p i)=q.I i t:=
          (q.cross hi t (q.p i)).trans (ite_eq_right (fun u=>Nat.lt_irrefl _ u.2))
        rw [q.cross hi]
        cases e:x.testBit i <;>simp [on,a,e,WeightedAdjacency.flip,←xor_assoc,m,mul_assoc,q.sq,mul_one,one_mul]
      have d:q.on (flip x i) r=q.on x r:=by simp [on,same_bit x h]
      simp only [d,show (i<r+1)=(i<r) from propext (by omega)]
      by_cases t:q.on x r
      · have z:=(q.sep hr hi t.1 a).2.2
        have k:(r<i ∧ i<q.p r)=(i<q.p r ∧ q.p r<q.p i):=propext (by omega)
        simp only [ite_eq_left t,←xor_assoc,q.cross hr,k]
        rw [show q.I i (x ^^^ q.mark x r ^^^ 2^q.p r)=_ from q.cross hi _ (q.p r)]
        by_cases e:i<q.p r ∧ q.p r<q.p i <;>simp [e,mul_neg,q.sq,mul_one,neg_mul]
      simp [t,mul_one]
  simpa only [ite_eq_left hi,mul_one,C] using g q.R (le_refl _)
end Arc
end
end Pro8.Match
section
variable [σ:Venue]
open Pro8.JointSelector Pro8.Bare Pro8.Shear Pro8.ChargedChart
namespace Pro8.Match
section
variable {f j k p q m i u v : Nat}

open Pro8.Label
open Pro9.B10.Sparse.Rails

def flip (j : Nat) : Op := pull (fun x=>WeightedAdjacency.flip x j)

end
noncomputable section

variable (m f : Nat)

namespace Arc
open JordanWigner (gamma)
variable (q:Arc) {i:Nat}
def run:=S (fun i=>if q.A i=0 then gamma i*gamma (q.p i) else 0) q.R

end Arc
end
end Pro8.Match
end
namespace Pro8.Tree
open OAI.PowerSaving.RAM.Bench Pro8.Bare Pro8.Match
noncomputable section
universe u
section
variable [σ:Venue] {mode : Bool} {ι : Type u} {b : Bench mode ι} {k n x j f i : ι → Nat}

variable {m : ι → Nat}

end
section
variable [σ:Venue]
open Pro8.JointSelector Pro8.ChargedChart
open JordanWigner (gamma)
def spoke (q:Arc):=pin q.k*(Arc.run {q with z:=0}-Arc.run {q with z:=1})-
  (Arc.run {q with z:=2}+Arc.run {q with z:=3})
def term (k z i j:Nat):=if 0<j ∧ j<k ∧ Arc.color i j=z then gamma i*gamma j else 0
theorem run_eq (q:Arc):q.run=S (fun i=>term q.k q.z i (q.base i)+term q.k q.z i (q.base i+1)) q.R:=by
 refine S_congr fun i _=>?_
 have t (j:Nat)(a:q.base i≤j)(b:j≤q.base i+1)(h:q.v i≠j):term q.k q.z i j=0:=by
  unfold term Arc.color;unfold Arc.v Arc.base at h;unfold Arc.base at a b;split at h <;> split <;> split <;> first|rfl|omega
 have v:(if q.A i=0 then gamma i*gamma (q.p i) else 0)=term q.k q.z i (q.v i):=by
  split
  · next a=>rw [q.slot a]; unfold term;unfold Arc.A at a;split at a <;>first|contradiction|rw [ite_eq_left (by assumption)]
  · unfold term;split <;>first|rfl|simp_all [Arc.A]
 rw [v]
 have w:q.v i=q.base i ∨ q.v i=q.base i+1:=by unfold Arc.v;split <;> omega
 rcases w with e|e
 · rw [e,t _ (by omega) (le_refl _) (by omega),add_zero]
 rw [e,t _ (le_refl _) (by omega) (by omega),plus_zero]
def aggregate (q:Arc):=spoke {q with side:=0}+spoke {q with side:=1}
theorem spoke_eq (q:Arc):spoke q=S (fun i=>edge q.k (bar q.k) i (q.base i)+edge q.k (bar q.k) i (q.base i+1)) q.R:=by
 have t (i j:Nat)(a:2*i≤j):edge q.k (bar q.k) i j=
     pin q.k*(term q.k 0 i j-term q.k 1 i j)-(term q.k 2 i j+term q.k 3 i j):=by
  unfold edge term Arc.color
  by_cases h:0<j ∧ j<q.k
  · have u:gamma j*gamma i= -(gamma i*gamma j):=JordanWigner.skew 0 j i (by omega)
    have w:=commute h.2
    have g:pin q.k*gamma j*pin q.k=twist j (gamma j):=by
     rw [mul_assoc,w];unfold twist;split <;>simp only [mul_neg,←mul_assoc,unitSeal,one_mul]
    simp only [h,ite_true,true_and]
    have b:((j.log2/2)%2=0 ∨ (j.log2/2)%2=1):=Nat.mod_two_eq_zero_or_one _
    rcases Nat.mod_two_eq_zero_or_one i with x|x <;>
     rcases Nat.mod_two_eq_zero_or_one j with y|y <;>
     rcases b with b|b <;> simp [x,y,b,bar,twist] at g w ⊢ <;>
       simp only [sub_eq_add_neg,add_zero,plus_zero,mul_zero,show -(0:Op)=0 by rw [←zero_sub,diagonal],
        mul_neg,neg_mul,opp,←mul_assoc,w,g] <;>
       first |(rw [mul_assoc,u,mul_neg,opp];rfl) |(rw [mul_assoc,u,mul_neg];rfl) |rw [u] |skip
  simp only [←and_assoc,h,false_and,ite_false,add_zero,diagonal,mul_zero]
 rw [spoke,run_eq,run_eq,run_eq,run_eq]
 simp only [Arc.base,Arc.R,←S_add,←S_sub,S_lmul]
 refine S_congr fun i _=>?_
 rw [t _ _ (by omega),t _ _ (by omega),spread,left_distrib,rotate (term q.k 2 i _),spread]
theorem aggregate_eq (q:Arc):aggregate q=bank q.k (bar q.k):=by
 rw [aggregate,spoke_eq,spoke_eq,bank,blocks]
 change S _ q.R + S _ q.R=_
 rw [←S_add]
 refine S_congr fun i _=>?_
 simp only [Arc.base,Venue.next,start,Nat.add_zero,plus_zero]
 rw [show 4*i+2*(0%2)=2*(i*2) by omega,show 4*i+2*(1%2)=2*(i*2+1) by omega,show i*2/2=i by omega,show (i*2+1)/2=i by omega]
end
end
end Pro8.Tree

namespace Pro8.Match
open OAI.PowerSaving.RAM.Bench
noncomputable section
namespace Arc
open Tree
variable (q:Arc)
def interval (i:Nat):=(2^(i+1)-1) ^^^ (2^(q.p i)-1)
def veil (x:Nat):=Hinge.comb x (q.cut q.interval) q.R
theorem fill {k n:Nat}(h:n≤k):2^n-1<2^k:=by have:=Nat.two_pow_pos n;have:=pow_le_pow_right (by decide:0<2) h;omega
theorem cap {i:Nat}(h:i<q.R):q.interval i<2^q.k:=
 Nat.xor_lt_two_pow (fill ((q.bounds h).1.via (le_of_lt (q.bounds h).2.1))) (fill (le_of_lt (q.bounds h).2.1))
theorem veilL (x:Nat):q.veil x<2^q.k:=Hinge.combL (fun i h=>by unfold cut;split;exact q.cap h;exact two_pow_pos _) x
open Shear
variable [σ:Venue]
theorem mask {h k:Nat}(l:h≤k)(x:Nat):chi k x (2^h-1)=WeightedAdjacency.signed x h:=by
  conv => lhs; rw [←Nat.add_sub_of_le l,Slab.chi_div,Nat.div_eq_of_lt (fill (le_refl h)),
    chi_zero,mul_one,Pro9.B10.Sparse.chi_common]
  unfold WeightedAdjacency.signed
  congr 1
  exact Bill.congr_total fun i hi=>by simp [Nat.testBit_two_pow_sub_one,hi]
theorem lit (x:Nat):chi q.k x (q.veil x)=q.J x q.R:=by
 suffices ∀r:Nat,r≤q.R→chi q.k x (Hinge.comb x (q.cut q.interval) r)=q.J x r from this _ (le_refl _)
 intro r h;induction r with
 |zero=>rw [Hinge.comb,chi_zero];rfl
 |succ r ih=>
  have g:=q.bounds h
  rw [q.step,chi_xor,ih (le_of_lt h),J,J,times]
  split
  · rw [interval,chi_xor,mask (g.1.via (le_of_lt g.2.1)),mask (le_of_lt g.2.1)];rfl
  rw [chi_zero]
end Arc
end
end Pro8.Match
namespace Pro8.Tree
open OAI.PowerSaving.RAM.Bench Pro8.Bare Pro8.Match
noncomputable section
universe u
variable [σ:Venue]
section
end
section
open Pro8.JointSelector Pro8.MixedLifts Pro8.ChargedChart
variable [Venue.Char0] {mode : Bool} {cl : Paint} {ι : Type u} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.Cell} {N U F : ι → Nat}

variable {k : ι → Nat}

end
open Pro8.Orbit Pro8.JointSelector Pro8.MixedLifts Pro8.ChargedChart
variable {mode : Bool} {ι : Type u} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.Cell} {k m n u f U V F G : ι → Nat}

theorem mirrored [Venue.Char0] (q:SpinBlock.Ready (antimix mode bank head) k)
 (hk:(antimix mode bank head).FreeWord k):
 Executes mode cl bank (fun i=>2^k i) head (fun i=>pin (k i)) (fun i=>2^k i) 0 ∧
 ∀{A:ι→Op} {C D:ι→Nat}, Executes mode cl bank (fun i=>2^k i) head A C D →
    Executes mode cl bank (fun i=>2^k i) head (fun i=>reflect (k i) (A i)) (fun i=>2*C i+5*2^k i) (fun i=>2*D i):= by
 let b:=antimix mode bank head
 let E:=FreeReads.scan b (fun i=>2^k i)
 have j:(b.scan (fun i=>2^k i)).FreeWord During.j:=⟨Can.second,q.hw.during⟩
 have P:Shear.Ready b k (fun _=>0):=⟨q,fun _=>Nat.zero_le _,.wc 0⟩
 have M:b.FreeWord (fun i=>oddWord (k i)):=((WordIn.wc 2).mul (q.power ((WordIn.wc 2).mul (hk.div (.wc 2))) (fun _=>by omega))).div (.wc 3)
 have h i:oddWord (k i)<2^k i:=by
  unfold oddWord
  have:=pow_le_pow_right (by decide:0<2) (show 2*(k i/2)≤k i by omega)
  have:=two_pow_pos (k i)
  omega
 have c:=(P.link E).chiNow (M.transfer E) j (hk.transfer E) (fun t=>h t.i) (fun t=>t.hj) (fun _=>le_refl _)
 have pinP:=PathPaid.Turn.toE (A:=fun i=>pin (k i)) (head:=head) (cl:=cl) (mode:=mode) q.hw
    (.route (pos:=fun _=>id) (gain:=fun i=>Shear.chi (k i) (oddWord (k i))) (Can.second.pair c) (fun _ _ h=>h))
 refine ⟨pinP,?_⟩
 intro A C D X
 have w:=PathPaid.Turn.toE (A:=fun _=>1) (head:=head) (cl:=cl) (mode:=mode) q.hw .skip
 have u:=PathPaid.plus q.hw w pinP
 have v:=PathPaid.diff q.hw pinP w
 have a:=PathPaid.plus q.hw (Bare.chain u X) (Bare.chain (Bare.chain v X) pinP)
 exact (PathPaid.scale (W:=0) (q:=fun _=>(2:σ.K)⁻¹) q.hw a
   (by rw [ofNat_eq_natCast 2];exact (Can.natC 2).inv fun _=>cast_nz.2 (by decide:2≠0))).weaken
   ⟨2,fun _=>by dsimp;omega⟩ (fun _=>by dsimp;omega)

end
end Pro8.Tree
end
end


section
open Nat (add_mul_div_left add_mul_mod_self_left add_sub_of_le div_eq_of_lt div_one le_add_left
  le_add_right le_mul_of_pos_left le_of_eq le_of_lt le_refl le_trans lt_two_pow_self mod_eq_of_lt
  mod_lt mul_le_mul_left mul_pos mul_succ pow_le_pow_right sub_le succ_pos two_mul two_pow_pos
  xor_assoc xor_comm xor_self xor_zero)
open OAI.PowerSaving.RAM.SumRing
section
open Nat (mod_lt two_pow_pos xor_assoc xor_comm xor_self xor_zero le_refl testBit_xor)
open OAI.PowerSaving.RAM
open OAI.PowerSaving.RAM.SumRing Venue
noncomputable section
namespace Pro8.Halo
open Shear Bare JointSelector Slab
open Match (countBits)
open Pro9.B10.Sparse (chi_common common bitBound)
variable [F:Venue] {m d h i j u x y:Nat}
abbrev wt (m x:Nat):=countBits x m
def axis (m w:Nat):F.K:=Nat.cast m-2*Nat.cast w
def tx (m:Nat)(f:Line):Line:=fun x=>S (fun y=>chi m x y*f y) (2^m)
def pick (d p j:Nat):=d+1+(d+1+p)%2+2*j
def dye (m d h p w:Nat):F.K:=P (fun j=>axis m w-axis m (pick d p j)) h
def col (m d h p u:Nat):Line:=fun y=>dye m d h p (wt m y)*chi m u y
def mirror (m u:Nat):=u ^^^ (2^m-1)
omit F in
omit F in
theorem mate (m u:Nat):wt m (mirror m u)+wt m u=m:=by
 have e:=Bill.add_total (fun j=>if (mirror m u).testBit j then 1 else 0) (fun j=>if u.testBit j then 1 else 0) m
 unfold wt countBits
 rw [←e,Bill.congr_total (b:=fun _=>1) (fun i hi=>by
  simp only [mirror,testBit_xor,Nat.testBit_two_pow_sub_one,hi]
  cases u.testBit i <;>rfl),Bill.constant];simp
omit F in
theorem budge (x:Nat)(hi:i<m):wt m x≤wt m (x ^^^ 2^i)+1:=by
 rw [←ite_eq_left (t:=1) (e:=0) hi,←Bill.delta,wt,wt,countBits,countBits,←Bill.add_total]
 refine Bill.total_le fun j _=>?_
 by_cases e:j=i
 · rw [ite_eq_left e];split <;>omega
 simp [e,Ne.symm e]
theorem toggle (hi:i<m) (x:Nat):chi m x (2^i)=if x.testBit i then -1 else 1:=by
 refine Eq.trans ?_ ((P_delta (fun j=>if x.testBit j then -1 else 1) i m).trans (ite_eq_left hi))
 exact P_congr fun j _=>by by_cases e:j=i <;>simp [e,Ne.symm]
theorem sumAxis (m x:Nat): S (fun i=>chi m x (2^i)) m=axis m (wt m x):=by
 have one : (Nat.cast m:F.K)=S (fun _=>1) m := by
   simpa only [Bill.constant,Nat.mul_one,natCast_one] using Hinge.liftS (fun _=>1) m
 rw [axis,wt,countBits,one,Hinge.liftS,S_lmul,←S_sub]
 refine S_congr fun i hi=>?_
 rw [toggle hi]
 apply apart
 by_cases h:x.testBit i <;>
   simp [h,natCast_one,natCast_zero,mul_one,mul_zero,add_zero,two_add,←add_assoc,neg_add_cancel,plus_zero]
variable [Char0]
theorem quiet (d h p:Nat)(hu:u<2^m)(hx:x<2^m)(a:wt m u+h<wt m x ∨ wt m x+h<wt m u):
  tx m (col m d h p u) x=0:=by
 induction h generalizing x with
 |zero=>
   have e:x≠u:=by intro r;subst x;omega
   simp only [tx,col,dye,unit,one_mul,orthogonal hx hu,ite_eq_right e]
 |succ h ih=>
  let c:=axis m (pick d p h)
  let f:=col m d h p u
  have e:col m d (h+1) p u=fun y=>axis m (wt m y)*f y-c*f y:=by
   funext y;unfold f col dye c;rw [times,mul_comm (P ..),mul_assoc,mul_comm (_-_),mminus];ac0
  rw [e,tx]
  simp only [mminus,mul_left_comm (chi _ _ _) c,←sumAxis,S_mul,S_lmul,S_sub]
  rw [←S_lmul,show S (fun y=>chi m x y*f y) (2^m)=0 from ih hx (by omega),mul_zero,S_comm]
  have u0:=S_null (n:=m) (f:=fun i=>S (fun y=>chi m x y*(chi m y (2^i)*f y)) (2^m)) (by
   intro i hi
   have b:=budge x hi
   have t:=budge (x ^^^ 2^i) hi
   rw [xor_assoc,xor_self,xor_zero] at t
   refine Eq.trans ?_ (ih (Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide:1<2) hi)) (by omega))
   exact S_congr fun y _=>by rw [chi_swap _ (_ ^^^ _),chi_xor,chi_swap _ y x,mul_assoc])
  rw [u0,diagonal]
omit [Char0] in
theorem hit {f:Nat→F.K} (x:P f m≠0) (h:j<m):f j≠0:=fun e=>x (Pro8.Hinge.P0 h e)
def edge (m x:Nat):F.K:=if 2*wt m x<m then 1 else -1
def red (m d h:Nat):Line:=fun y=>dye m d h (wt m y%2) (wt m y)
def blue (m d h:Nat):Line:=fun y=>dye m d h (1-wt m y%2) (wt m y)
def tail (m d x:Nat):Prop:=wt m x≤d ∨ m≤d+wt m x
omit [Char0] in
theorem other (m u y:Nat):chi m (mirror m u) y=(-1:F.K)^(wt m y%2)*chi m u y:=by
 rw [mirror,chi_swap,chi_xor,chi_swap _ y u,mul_comm,Match.parity,
   Match.Arc.mask (le_refl m)];rfl
omit [Char0] in
theorem together (m d h u y:Nat):
  let a p:=col m d h p u y
  let b p:=col m d h p (mirror m u) y
  (2:F.K)*(red m d h y*chi m u y)=(a 0+a 1)+(b 0-b 1) ∧
  (2:F.K)*(blue m d h y*chi m u y)=(a 0+a 1)-(b 0-b 1):=by
 have e (a b:F.K):2*a=a+b+(a-b) ∧ 2*b=a+b-(a-b):=by
    constructor
    · rw [twomul,sub_eq_add_neg];rw [←add_zero (a+a),←neg_add_cancel b];ac0
    rw [twomul,sub_eq_add_neg,oppminus,sub_eq_add_neg,←add_zero (b+b),←neg_add_cancel a];ac0
 simp only [col,red,blue,other]
 rcases (show wt m y%2=0 ∨ wt m y%2=1 by omega) with h|h <;>
  rw [h] <;>simp only [pow_zero,pow_one,Nat.sub_zero,Nat.sub_self,mul_neg,one_mul,neg_mul]
 · exact e ..
 rw [show ∀a b:F.K,-a- -b=b-a by intros;rw [sub_eq_add_neg,opp,add_comm,sub_eq_add_neg],add_comm (_*chi m u y) (_*chi m u y)]
 exact e ..
theorem half (p:Nat)(eq:m=2*(d+h)+1)(hu:u<2^m)(hz:tail m d u)(hx:x<2^m):
 edge m x*tx m (col m d h p u) x=edge m u*tx m (col m d h p u) x:=by
 unfold edge;unfold tail at hz
 split <;>split <;>first |rfl |rw [quiet d h p hu hx (by omega),mul_zero,mul_zero]
theorem reflected (eq:m=2*(d+h)+1)(hu:u<2^m)(hz:tail m d u)(hx:x<2^m):
 edge m x*tx m (red m d h * chi m u) x=edge m u*tx m (blue m d h * chi m u) x:=by
 have e:=mate m u
 have b:=Nat.xor_lt_two_pow hu (show 2^m-1<2^m by have:=two_pow_pos m;omega)
 have g:edge m (mirror m u)= -edge m u:=by unfold edge;split <;>split <;>first|omega|rfl|exact (opp _).symm
 have c p:=half p eq hu hz hx
 have v p:=half p eq (u:=mirror m u) b (by unfold tail at hz ⊢;omega) hx
 simp only [g] at v
 have l:=together m d h u
 simp only [tx] at c v ⊢
 apply cancel two_ne_zero
 rw [mul_left_comm,mul_left_comm (2:F.K) (edge _ u),S_lmul (2:F.K),S_lmul (2:F.K)]
 simp only [Pi.mul_apply,mul_left_comm (2:F.K) (chi m x _),(fun y=>(l y).1),(fun y=>(l y).2),
   left_distrib,mminus,S_add,S_sub,c,v]
 simp only [neg_mul,sub_eq_add_neg,neg_plus,opp]
theorem apartAxis (m i j:Nat)(h:i≠j):axis m i-axis m j≠(0:F.K):=by
 intro t
 have e:=congrArg (·+axis m j) t
 rw [minus_plus,plus_zero] at e
 apply h;apply cast_inj.mp;apply cancel two_ne_zero
 unfold axis at e
 rw [←minusminus (Nat.cast m) (2*Nat.cast i),e,minusminus]
theorem blueNZ (m d h x:Nat):blue m d h x≠(0:F.K):=by
 apply P_nz
 exact fun i _=>apartAxis _ _ _ (by unfold pick;omega)
omit [Char0] in
theorem redZ (eq:m=2*(d+h)+1)(b:¬tail m d x):red m d h x=(0:F.K):=by
 let i:=(wt m x-(d+1))/2
 unfold tail at b
 let w:=wt m x
 have e:pick d (w%2) i=w:=by unfold w pick i;omega
 unfold red dye
 apply Classical.byContradiction;intro t
 have n:=hit t (show i<h by unfold i;omega)
 apply n
 change axis m w-axis m (pick d (w%2) i)=0
 rw [e,diagonal]
def dot (m:Nat)(f g:Line):F.K:=S (fun y=>f y*g y) (2^m)
omit [Char0] in
theorem cross (m:Nat)(f g:Line):dot m f (tx m g)=dot m (tx m f) g:=by
 simp only [tx,dot,S_lmul,S_mul];rw [S_comm]
 exact S_congr fun y _=>S_congr fun x _=>by rw [chi_swap];ac0
omit [Char0] in
theorem dock (m:Nat)(f g w:Line):dot m f (w*g)=dot m (w*f) g:=
 S_congr fun _ _=>by simp only [Pi.mul_apply];ac0
theorem sq (f:Line)(hx:x<2^m):tx m (tx m f) x=(2:F.K)^m*f x:=by
 change dot m (chi m x) (tx m f)=_
 rw [cross,dot]
 simp only [tx]
 rw [S_congr (fun j hj=>congrArg (·*f j) (orthogonal hj hx)),S_pick hx]
 · rw [ite_eq_left rfl]
 exact fun j _ h=>by rw [ite_eq_right h,zero_mul]
def inv (m d h:Nat):Line:=fun y=>(blue m d h y)⁻¹
def sweep (m d h:Nat)(f:Line):Line:=tx m (inv m d h * tx m (edge m * tx m (red m d h * f)))
def back (m d h:Nat)(f:Line):Line:=red m d h * tx m (edge m * tx m (inv m d h * tx m f))
omit [Char0] in
theorem rotate (m d h:Nat)(f g:Line):dot m f (back m d h g)=dot m (sweep m d h f) g:=by
 rw [back,dock,cross,dock,cross,dock,cross];rfl
theorem flash (eq:m=2*(d+h)+1)(hu:u<2^m)(hz:tail m d u)(hx:x<2^m):
 sweep m d h (chi m u) x=((2:F.K)^m*2^m*edge m u)*(if x=u then 1 else 0):=by
 let A:=red m d h*chi m u
 let B:=blue m d h*chi m u
 have e y (hy:y<2^m):inv m d h y*tx m (edge m*tx m A) y=(2:F.K)^m*edge m u*chi m u y:=by
    change inv m d h y*dot m (chi m y) (edge m*tx m A)=_
    have v:dot m (chi m y) (edge m*tx m A)=edge m u*tx m (tx m B) y:=by
      unfold dot
      change _=edge m u*S (fun j=>chi m y j*tx m B j) (2^m)
      rw [S_lmul];exact S_congr fun j hj=>by rw [Pi.mul_apply,show edge m j * tx m A j=edge m u * tx m B j from reflected eq hu hz hj,mul_left_comm]
    rw [v,sq _ hy]
    dsimp only [inv,B,Pi.mul_apply]
    rw [←one_mul ((2:F.K)^m*edge m u*chi m u y),←inv_mul_cancel (blueNZ m d h y)];ac0
 change S (fun y=>chi m x y*(inv m d h y*tx m (edge m*tx m A) y)) (2^m)=_
 rw [S_congr (fun y hy=>congrArg (chi m x y*·) (e y hy))]
 simp only [mul_left_comm (chi m x _) ((2:F.K)^m*edge m u),←S_lmul,orthogonal hx hu]
 split <;> simp only [mul_one,mul_zero] <;>ac0
def curb (m u:Nat):F.K:=(2:F.K)^m*2^m*edge m u
variable {r:Nat}
theorem outer (eq:m=2*(d+h)+1)(hr:r<2^m)(hu:u<2^m)(hz:tail m d (u ^^^ r))(f:Line):
 tx m (chi m r*back m d h f) u=curb m (u ^^^ r)*f (u ^^^ r):=by
 have v:=Nat.xor_lt_two_pow hu hr
 have a:chi m r*chi m u=chi m (u ^^^ r):=by
  funext i;rw [Pi.mul_apply,chi_swap _ (_ ^^^ _),chi_xor,chi_swap _ i u,chi_swap _ i r,mul_comm]
 change dot m (chi m u) _=_
 rw [dock,a,rotate,dot,S_congr (fun j hj=>congrArg (·*f j) (flash eq v hz hj)),S_pick v]
 · rw [ite_eq_left rfl,mul_one];rfl
 exact fun j _ t=>by rw [ite_eq_right t,mul_zero,zero_mul]
theorem inner (eq:m=2*(d+h)+1)(hr:r<2^m)(hu:u<2^m)(f:Line)
 (h0:∀i<2^m,¬tail m d (i ^^^ r)→f i=0):
 sweep m d h (chi m r*tx m f) (u ^^^ r)=curb m (u ^^^ r)*f u:=by
 let δ:Line:=fun j=>if j=u ^^^ r then 1 else 0
 have v:=Nat.xor_lt_two_pow hu hr
 let g:=chi m r*tx m f
 have t:dot m (sweep m d h g) δ=sweep m d h g (u ^^^ r):=by
  rw [dot,S_pick v]
  · simp [δ,mul_one]
  exact fun i _ z=>by rw [show δ i=0 from ite_eq_right z,mul_zero]
 rw [←t,←rotate,show g=chi m r*tx m f from rfl,
   show dot m (chi m r*tx m f) (back m d h δ)=dot m (tx m f) (chi m r*back m d h δ) from (dock ..).symm,
   ←cross,dot,S_pick hu]
 · by_cases a:tail m d (u ^^^ r)
   · rw [outer eq hr hu a,show δ (u ^^^ r)=1 from ite_eq_left rfl,mul_one,mul_comm]
   rw [h0 u hu a,mul_zero,zero_mul]
 intro i hi e
 by_cases a:tail m d (i ^^^ r)
 · rw [outer eq hr hi a,show δ (i ^^^ r)=0 from ite_eq_right (by exact fun t=>e (by have :=congrArg (· ^^^ r) t;simpa [xor_assoc] using this)),mul_zero,mul_zero]
 rw [h0 i hi a,zero_mul]
open Pro9.B10.Sparse (root residue predict clean residue_at predict_at)
def sig (m i:Nat):F.K:=(-1)^wt m i
def pv (m h i:Nat):F.K:=predict (2*h) (axis m (wt m i))
def qv (m h i:Nat):F.K:=residue (2*h) (axis m (wt m i))
instance (m d i:Nat):Decidable (tail m d i):=by unfold tail;infer_instance
def lag (m d h i:Nat):F.K:=if tail m d i then
 (sig m i-(pv m h i+qv m h i))*((qv m h i*qv m h i)*((2:F.K)^m*2^m)*((2:F.K)^m*2^m))⁻¹ else 0
structure Law (m d h:Nat):Prop where
 eq:m=2*(d+h)+1
 even:(d+1)%2=0
omit [Char0] in
theorem rootAt (p:Law m d h)(j:Nat):
 axis m (d+1+j)=(root (2*h) j:F.K):=by
 rw [axis,root,p.eq]
 simp only [natCast_add,natCast_one,natCast_mul,←ofNat_eq_natCast 2]
 rw [show ∀a b c:F.K,(2*(a+b)+1)-2*(a+1+c)=2*b-1-2*c by
     intro a b c
     rw [show 2*(a+b)+1=2*b+(2*a+1) by rw [left_distrib];ac0,
      show 2*(a+1+c)=1+2*c+(2*a+1) by rw [left_distrib,left_distrib,mul_one,two_add];ac0,add_cut]
     simp only [sub_eq_add_neg,neg_plus,add_assoc]]
theorem free (p:Law m d h)(z:tail m d i):qv m h i≠(0:F.K):=by
 refine clean den (fun j hj=>?_)
 rw [←rootAt p]
 exact fun e=>apartAxis m (wt m i) (d+1+j) (by have:=p.eq;unfold tail at z;omega) (by rw [e,diagonal])
theorem gone (p:Law m d h)(z:¬tail m d i):pv m h i=sig m i ∧ qv m h i=(0:F.K):=by
 have:=p.eq
 unfold tail at z
 obtain ⟨j,a,b⟩:∃j,j<2*h ∧ wt m i=d+1+j:=⟨wt m i-(d+1),by omega,by omega⟩
 rw [pv,sig,qv,b,rootAt p,predict_at a,residue_at a,pow_add,←Match.parity (d+1),p.even,pow_zero,one_mul]
 exact ⟨rfl,rfl⟩
def scar (m d h r:Nat)(f:Line):Line:=tx m (chi m r*back m d h (lag m d h*sweep m d h (chi m r*tx m f)))
theorem finish (w:Law m d h)(hr:r<2^m)(hu:u<2^m)(f:Line):
 let i:=u ^^^ r
 pv m h i*f u+qv m h i*(f u+scar m d h r (fun j=>qv m h (j ^^^ r)*f j) u)=sig m i*f u:=by
 dsimp only
 by_cases a:tail m d (u ^^^ r)
 · rw [scar,outer w.eq hr hu a,Pi.mul_apply,inner w.eq hr hu _ ?_]
   · let i:=u ^^^ r
     have g:(qv m h i*qv m h i)*((2:F.K)^m*2^m)*((2:F.K)^m*2^m)≠0:=by
       have n:=(cast_nz (F:=F)).mpr (Nat.ne_of_gt (two_pow_pos m))
       rw [natCast_pow,←ofNat_eq_natCast 2] at n
       have t:=free w a
       exact nonz (nonz (nonz t t) (nonz n n)) (nonz n n)
     rw [lag,ite_eq_left a,curb]
     have e:edge m i*edge m i=(1:F.K):=by unfold edge;split <;>simp only [neg_mul,mul_neg,one_mul,opp]
     rw [left_distrib,←add_assoc,←right_distrib]
     have cut (p s x:F.K):p*x+(s-p)*x=s*x:=by rw [←right_distrib,add_comm,minus_plus]
     refine Eq.trans ?_ (cut (pv m h i+qv m h i) _ _)
     congr 1
     have close (q b e v z x:F.K):q*(b*e*(v*z*(b*e*(q*x))))=v*x*(z*(q*q*b*b))*(e*e):=by ac0
     rw [close,inv_mul_cancel g,e,mul_one,mul_one]
   exact fun j _ e=>by rw [(gone w e).2,zero_mul]
 rw [(gone w a).1,(gone w a).2,zero_mul,add_zero]
def gap (m c:Nat):=(m-2*c)+(2*c-m)
def err (m x:Nat):=(gap m (countBits x m))^2
def missed (m d x:Nat):Nat:=if tail m d x then 1 else 0
omit F [Venue.Char0] in
private theorem castGapSquare (m x:Nat) :
    ((↑(gap m x) : Int))^2=((m:Int)-2*(x:Int))^2 := by
  have ij : ((m:Int)-2*(x:Int)).natAbs=gap m x := by
    rw [Int.natAbs_eq_iff]
    unfold gap
    omega
  rw [←ij,Int.natAbs_pow_two]

omit F [Venue.Char0] in
private theorem gapMomentStep (m x:Nat) :
    gap (m+1) x^2+gap (m+1) (x+1)^2=(gap m x)^2*2+2 := by
  have h (y:Int) : (y+1)^2+(y-1)^2=y^2*2+2 := by
    simp only [Int.pow_succ,Int.pow_zero,Int.one_mul,Int.add_mul,Int.mul_add,Int.sub_mul,
      Int.mul_sub,Int.mul_one,Int.mul_comm _ 2]
    omega
  apply Int.natCast_inj.mp
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,castGapSquare]
  have a : (↑(m+1):Int)-2*x=((m:Int)-2*x)+1 := by simp; omega
  have b : (↑(m+1):Int)-2*(↑(x+1):Int)=((m:Int)-2*x)-1 := by simp; omega
  simp only [Int.natCast_add, Int.natCast_one] at a b
  simp only [Int.natCast_one]
  rw [a,b]
  exact h _

omit F [Venue.Char0] in
theorem moment (m:Nat):Bill.total (err m) (2^m)=m*2^m:=by
 induction m with
 |zero=>rfl
 |succ m h=>
   have e:Bill.total (err (m+1)) (2^m+2^m)=Bill.total (err (m+1)) (2^m)+
      Bill.total (fun t=>err (m+1) (2^m+t)) (2^m):=Ranges.cat _ _ _
   have a:∀t<2^m,err (m+1) t +err (m+1) (2^m+t)=err m t*2+2:=by
    intro t l
    have v:countBits t m=countBits (2^m+t) m:=by
      have z:=Tree.count_mod (2^m+t) m m
      rw [Nat.add_mod_left,Nat.mod_eq_of_lt l,Nat.min_self] at z;exact z
    have c x:countBits x (m+1)=countBits x m+(if x.testBit m then 1 else 0):=rfl
    simp only [err,c,←v,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow l,Bool.not_false,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
    exact gapMomentStep m (countBits t m)
   rw [Nat.pow_succ,Nat.mul_two,e,←Bill.add_total,Bill.congr_total a,Bill.add_total,Bill.total_mul,h,Bill.constant,Nat.succ_mul,Nat.mul_add];omega
omit F [Venue.Char0] in
theorem countRare {h l:Nat}(p:m=2*d+l+1)(w:m≤h*h)(z:l=3*h):
 Bill.total (missed m d) (2^m) *9≤2^m:=by
 have g:Bill.total (fun i=>missed m d i*(9*m)) (2^m)≤Bill.total (err m) (2^m):=by
  refine Bill.total_le fun i _=>?_
  unfold missed;split
  case isFalse=>rw [Nat.zero_mul];omega
  next j=>
   unfold tail wt at j
   unfold err gap
   rw [Nat.one_mul,Nat.pow_two]
   have e:9*m≤(3*h)*(3*h):=by rw [Nat.mul_mul_mul_comm];exact Nat.mul_le_mul_left _ w
   exact Nat.le_trans e (Nat.mul_le_mul (by omega) (by omega))
 rw [Bill.total_mul,moment,Nat.mul_comm m,←Nat.mul_assoc] at g
 exact Nat.le_of_mul_le_mul_right g (by omega)
open Pro9.B10.Sparse
def mark (m f t:Nat):=Hinge.pack 1 m (fun j=>common f (field f (2*f*j) t) (field f (2*f*j+f) t)%2)
omit F [Char0] in
theorem markL (m f t:Nat):mark m f t<2^m:=by
 simpa only [Nat.one_mul,mark] using Hinge.bound (X:=fun j=>common f (field f (2*f*j) t) (field f (2*f*j+f) t)%2)
   (h:=1) (fun _=>Nat.mod_lt _ (by decide)) m
omit [Char0] in
theorem unitMark (f t:Nat)(hj:j<m): chi m (mark m f t) (2^j)=frequency f (2*f*j) t:=by
 let g l:= common f (field f (2*f*l) t) (field f (2*f*l+f) t)%2
 have a:=Hinge.take (h:=1) (X:=g) (fun _=>Nat.mod_lt _ (by decide)) hj
 simp only [Hinge.chunk,field,Nat.one_mul,Nat.pow_one] at a
 rw [toggle hj, Nat.testBit_eq_decide_div_mod_eq,mark,a,frequency,chi_common,←Match.parity]
 change (if decide (g j=1) then (-1:F.K) else 1)=(-1:F.K)^g j
 rcases (show g j=1 ∨ g j=0 by unfold g;omega) with e|e <;>simp [e,pow_one,pow_zero]
omit [Char0] in
theorem flipSig (m f t y:Nat):sig m (y ^^^ mark m f t)=sig m y*Rails.wave f m t:=by
 have e (z:Nat):sig m z=P (fun j=>chi m z (2^j)) m:=by
   change WeightedAdjacency.signed z m=_
   conv => lhs; rw [←Match.Arc.mask (le_refl m) z,chi]
   exact P_congr fun j hj=>by simp [toggle hj,Nat.testBit_two_pow_sub_one,hj]
 rw [e,e,Rails.wave,←P_mul]
 exact P_congr fun i hi=>by rw [chi_swap _ (_ ^^^ _),chi_xor,chi_swap _ _ y,chi_swap _ _ (mark ..),unitMark _ _ hi]
variable {b f:Nat}
theorem listen (v:2*f*m≤b)(x:Line)(t:Nat):
 H (2*f*m) 0 (weighted m f (tune m b) x) t=
 axis m (wt m (t/2^b ^^^ mark m f (t%2^(2*f*m)))) * H (2*f*m) 0 x t:=by
 rw [weighted_read (le_refl _) _ (fun j _ t u hv=>by rw [tune,tune,change_other hv (Or.inl (by omega))]),←sumAxis]
 congr 1
 refine S_congr fun j hj=>?_
 have l:2*f*j+2*f≤2*f*m:=by rw [←Nat.mul_succ];exact Nat.mul_le_mul_left _ hj
 rw [chi_swap _ (_ ^^^ _),chi_xor,chi_swap _ _ (t/2^b),chi_swap _ _ (mark ..),unitMark _ _ hj,frequency_low l,tune,field,chi_trunc]
open Nat (add_mul_div_left add_mul_mod_self_left)
omit [Char0] in
theorem H_at (R n p i:Nat) (x:Line) :
    column (R*2^n) (H n 0 x) p i =
      S (fun v=>chi n p v * column (R*2^n) x (v+2^n*(p/2^n)) i) (2^n):=by
  unfold column
  rw [H_floor,Nat.mul_assoc R,Nat.mul_left_comm R,add_mul_div_left _ _ (two_pow_pos _)]
  refine S_congr fun v _=>?_
  rw [←chi_trunc n (_+_),add_mul_mod_self_left,chi_trunc,Nat.mul_add,Nat.add_assoc]
variable {R p:Nat}
def sky (m V:Nat):=weave V (fun _=>tx m)
omit [Char0] in
theorem rises (m n:Nat)(o:0<R)(x:Line):
 H n 0 (sky m (R*2^n) x)=sky m (R*2^n) (H n 0 x):=by
 funext t
 obtain ⟨p,i,k,rfl⟩:∃p i,p<R*2^n ∧ t=p+R*2^n*i:=⟨_,_,mod_lt _ (Nat.mul_pos o (two_pow_pos _)),(Nat.mod_add_div ..).symm⟩
 unfold sky
 change column _ (H n 0 _) p i=column _ (weave _ _ _) p i
 rw [H_at,unweave k]
 simp only [tx,H_at,S_lmul]
 rw [S_comm (n:=2^m)]
 refine S_congr fun v hv=>?_
 have e:v+2^n*(p/2^n)<R*2^n:=by
   rw [Nat.add_comm,Nat.mul_comm (2^n)]
   exact OAI.PowerSaving.DigitArith.lt_join ((Nat.div_lt_iff_lt_mul (two_pow_pos _)).2 k) hv
 rw [unweave e,tx,S_lmul]
 exact S_congr fun _ _=>mul_left_comm ..
def middle (m d h r:Nat)(x:Line):Line:=chi m r*back m d h (lag m d h*sweep m d h (chi m r*x))
def portal (m d h f R n:Nat) (x:Line):Line:=
 let V:=R*2^n
 sky m V (H n 0 (weave V (fun p=>middle m d h (mark m f (p%2^n))) (H n 0 (sky m V x))))
theorem risePortal (o:0<R)(n m d h f:Nat)(k:p<R*2^n)(x:Line):
 column (R*2^n) (H n 0 (portal m d h f R n x)) p=
 ((2:F.K)^n) • scar m d h (mark m f (p%2^n)) (column (R*2^n) (H n 0 x) p):=by
 rw [portal,rises m n o,←Op.mul_apply,H_square,Op.smul_apply,Op.one_apply,rises m n o]
 unfold sky
 rw [unweave k]
 have a (V:Nat)(f:Line)(p:Nat):column V (((2:F.K)^n) • f) p=((2:F.K)^n) • column V f p:=rfl
 rw [a,unweave k,unweave k]
 funext i
 rw [scar,Pi.smul_apply,tx,tx,S_lmul]
 exact S_congr fun _ _=>mul_left_comm ..
def joint (m d h f b R:Nat) :=correctedOp (2*h) (weighted m f (tune m b)) (portal m d h f R (2*f*m)) (((2:F.K)^(2*f*m))⁻¹)
theorem jointRead (law:Law m d h)(v:2*f*m≤b)(len:R*2^(2*f*m)=2^b)(o:0<R)(hp:p<R*2^(2*f*m))
 (x:Line)(hi:i<2^m):
 column (R*2^(2*f*m)) (H (2*f*m) 0 (joint m d h f b R x)) p i=
 sig m i*Rails.wave f m (p%2^(2*f*m))*column (R*2^(2*f*m)) (H (2*f*m) 0 x) p i:=by
 let n:=2*f*m
 let l:=mark m f (p%2^n)
 let T:=weighted m f (tune m b)
 let Q:=residueOp (2*h) T
 let C:=portal m d h f R n
 let V y:=column (R*2^n) (H n 0 y) p
 let P i:=pv m h (i ^^^ l)
 let q i:=qv m h (i ^^^ l)
 have fold (y z):V (foldRow (2*h) T y z (2*h))=P*V y+q*V z:=by
  funext j
  refine fold_read _ T (H n 0) (axis m (wt m (j ^^^ l))) (p+R*2^n*j) ?_ y z
  intro t
  have g:(p+R*2^n*j)%2^n=p%2^n:=by rw [Nat.mul_assoc,Nat.mul_left_comm,add_mul_mod_self_left]
  rw [show T=weighted m f (tune m b) from rfl,show n=2*f*m from rfl,listen v,g,len,add_mul_div_left _ _ (two_pow_pos _),Nat.div_eq_of_lt (len ▸ hp),Nat.zero_add]
 have res:V (Q x)=q*V x:=by
  unfold Q residueOp
  rw [fold]
  funext j;simp [V,column,mul_zero,plus_zero]
 have lift:V (C (Q x))=((2:F.K)^n) • scar m d h l (V (Q x)):=risePortal o _ _ _ _ _ hp _
 have a:V (x + ((2:F.K)^n)⁻¹ • C (Q x))=V x+((2:F.K)^n)⁻¹ • V (C (Q x)):=by
  funext j;simp only [V,column,Op.map_add,Op.map_smul,Pi.add_apply,Pi.smul_apply]
 change V (foldRow (2*h) T x (x+((2:F.K)^n)⁻¹ • C (Q x)) (2*h)) i=_
 rw [fold,a,lift,res]
 simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply]
 rw [←mul_assoc _ ((2:F.K)^n),inv_mul_cancel (square_nz n),one_mul,←flipSig]
 exact finish law (markL ..) hi (V x)
def bright (m b:Nat)(x:Line):Line:=fun t=>sig m (field m b t)*x t
theorem sun (law:Law m d h)(v:2*f*m≤b)(len:R*2^(2*f*m)=2^b)(o:0<R)(x:Line){t:Nat}(ht:t<2^m*2^b):
 H (2*f*m) 0 (bright m b (joint m d h f b R x)) t=
   Rails.wave f m (t%2^(2*f*m))*H (2*f*m) 0 x t:=by
 have a(y:Line):H (2*f*m) 0 (bright m b y) t=sig m (field m b t)*H (2*f*m) 0 y t:=by
   rw [H_delta,H_delta,S_lmul]
   exact S_congr fun _ u=>by rw [bright,change_other u (Or.inl (by omega)),mul_left_comm]
 have l:=(Nat.div_lt_iff_lt_mul (two_pow_pos _)).2 ht
 have e:=jointRead law v len o (p:=t%2^b) (by rw [len];exact mod_lt _ (two_pow_pos _)) x l
 simp only [column,len,Nat.mod_add_div,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 v)] at e
 rw [a,e,field,Nat.mod_eq_of_lt l,←mul_assoc,←mul_assoc]
 have u (j:Nat):sig m j*sig m j=(1:F.K):=CliffordCNOT.sign_square j m
 rw [u,one_mul]
end Pro8.Halo
end
open Nat (add_mul_div_left add_mul_mod_self_left add_sub_of_le div_eq_of_lt div_one le_add_left
  le_add_right le_mul_of_pos_left le_of_eq le_of_lt le_refl le_trans lt_two_pow_self mod_eq_of_lt
  mod_lt mul_le_mul_left mul_pos mul_succ pow_le_pow_right sub_le succ_pos two_mul two_pow_pos
  xor_assoc xor_comm xor_self)
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM
open OAI.PowerSaving.RAM.SumRing Venue
noncomputable section
namespace Pro8.Halo
open Shear Bare JointSelector Slab Pro9.B10.Sparse
variable {m d h j i t:Nat}
def total (m d:Nat):=Bill.total (missed m d)
def card (m d:Nat):=total m d (2^m)
def index (m d y:Nat):=total m d y%card m d
def lift (m d j:Nat):=lastIndex (fun u=>total m d u≤j) (2^m-1)
theorem live (hy:tail m d i)(l:i<t):total m d i<total m d t:=by
 induction t with
 |zero=>omega
 |succ t ih=>
  unfold total
  rw [Bill.Prefix.step]
  by_cases r:i=t
  · subst t;rw [missed,ite_eq_left hy];omega
  exact Nat.lt_of_lt_of_le (ih (by omega)) (Nat.le_add_right ..)
theorem positive (m d:Nat):0<card m d:=Nat.lt_of_le_of_lt (Nat.zero_le _) (live (i:=0) (by
 left;rw [wt,Match.countBits,Bill.congr_total (b:=fun _=>0) (fun _ _=>by simp),Bill.constant,Nat.mul_zero];omega) (two_pow_pos _))
theorem here (l:i<2^m)(hy:tail m d i):lift m d (index m d i)=i:=by
 rw [lift,index,Nat.mod_eq_of_lt (show total m d i<card m d from live hy l)]
 suffices ∀z,i≤z→lastIndex (fun u=>total m d u≤total m d i) z=i from this _ (by omega)
 intro z
 induction z with
 |zero=>intro e;rw [lastIndex];omega
 |succ z ih=>
  intro e
  rw [lastIndex];split
  next h=>exact Nat.le_antisymm (Nat.le_of_not_gt (fun w=>(Nat.not_le.mpr (live hy w)) h)) e
  next h=>exact ih (by have:i≠z+1:=fun r=>h (by rw [r];exact le_refl _);omega)
variable [F:Venue] {R V n b:Nat}
def move (V:Nat)(q:Nat→Nat)(t:Nat):=t%V+V*q (t/V)
def crop (m d V n:Nat)(x:Line):Line:=fun t=>if tail m d (t/V) then H n 0 x t else 0
theorem deliver (m d:Nat)(hp:0<R)(x:Line)(ht:t<2^m*(R*2^n)):
 let V:=R*2^n
 crop m d V n x t=if tail m d (t/V) then
   H n 0 (fun i=>x (move V (lift m d) i)) (move V (index m d) t) else 0:=by
 intro V
 unfold crop
 split
 next h=>
  let p:=t%V
  have k:p<V:=mod_lt _ (Nat.mul_pos hp (two_pow_pos _))
  conv=>lhs;arg 3;rw [←Nat.mod_add_div t V]
  change column _ (H n 0 x) p (t/V)=column _ (H n 0 _) p (index m d (t/V))
  rw [H_at,H_at]
  refine S_congr fun j hj=>?_
  have w:j+2^n*(p/2^n)<V:=by
   rw [Nat.add_comm,Nat.mul_comm (2^n)]
   exact DigitArith.lt_join ((Nat.div_lt_iff_lt_mul (two_pow_pos _)).2 k) hj
  rw [column,column,move,add_mul_mod_self_left,Nat.mod_eq_of_lt w,
    add_mul_div_left _ _ (Nat.mul_pos hp (two_pow_pos _)),Nat.div_eq_of_lt w,Nat.zero_add,
    here ((Nat.div_lt_iff_lt_mul (Nat.mul_pos hp (two_pow_pos _))).2 ht) h]
 rfl
theorem skyH (l:t<2^m*2^b)(x:Line):sky m (2^b) x t=H m b x t:=by
 have e:t/2^b<2^m:=(Nat.div_lt_iff_lt_mul (two_pow_pos _)).2 l
 have g:=Nat.div_eq_of_lt e
 rw [sky,weave,tx,←H_row,Slab.col,Nat.mod_eq_of_lt e]
 refine S_congr fun v _=>?_
 rw [column,Slab.slice,atCell,Slab.row,g,cat_div (mod_lt _ (two_pow_pos _)),cat_mod (mod_lt _ (two_pow_pos _))]
 simp only [chi,CliffordCNOT.cat,Nat.zero_mul,Nat.add_zero,Nat.add_comm,Nat.mul_comm]
theorem shuttle (o:0<R)(eq:m=2*(d+h)+1)(f:Nat)(x:Line):
 let V:=R*2^n
 portal m d h f R n x=sky m V (crop m d V n
   (weave V (fun p=>middle m d h (mark m f (p%2^n))) (crop m d V n (sky m V x)))):=by
 intro V
 let B:=weave V (fun p=>middle m d h (mark m f (p%2^n)))
 have e q (i:Nat):column V (crop m d V n q) (i%V)=
     fun j=>if tail m d j then column V (H n 0 q) (i%V) j else 0:=by
   funext j
   rw [column,crop,add_mul_div_left _ _ (Nat.mul_pos o (two_pow_pos _)),
     Nat.div_eq_of_lt (mod_lt _ (Nat.mul_pos o (two_pow_pos _))),Nat.zero_add,column]
 have g q:B (crop m d V n q)=B (H n 0 q):=by
   funext i;unfold B weave middle sweep
   rw [e]
   have a y:red m d h*(chi m y* (fun j=>if tail m d j then column V (H n 0 q) (i%V) j else 0))=
        red m d h*(chi m y*column V (H n 0 q) (i%V)):=by
     funext j;simp only [Pi.mul_apply];split
     · rfl
     next l=>rw [redZ eq l,zero_mul,zero_mul]
   dsimp only;rw [a]
 have w q:crop m d V n (B q)=H n 0 (B q):=by
   funext i
   have k:0<V:=Nat.mul_pos o (two_pow_pos _)
   unfold crop;split
   · rfl
   next l=>
    conv=>rhs;arg 3;rw [←Nat.mod_add_div i V]
    change 0=column V (H n 0 _) (i%V) (i/V)
    rw [H_at]
    symm
    refine S_null fun j hj=>?_
    have a:j+2^n*(i%V/2^n)<V:=by
     rw [Nat.add_comm,Nat.mul_comm (2^n)]
     exact DigitArith.lt_join ((Nat.div_lt_iff_lt_mul (two_pow_pos _)).2 (mod_lt i k)) hj
    unfold B
    rw [unweave a,middle,Pi.mul_apply,back,Pi.mul_apply,redZ eq l,zero_mul,mul_zero,mul_zero]
 rw [w,g];rfl
end Pro8.Halo
namespace Pro8.Halo
open Slab PathPaid JointSelector Pro9.B10.Sparse Bench Ty
universe u
variable [F:Venue] {mode:Bool} {ι:Type u} {cl:Paint} {r:Port} {bank:Bank r ι}
 {hdr:Ty} {head:ι→Cell hdr} {N K W Z:ι→Nat} {x y:ι→Line}
theorem ferry (src:Feed mode cl bank head N x W Z)
 (len:(antimix mode bank head).FreeWord K)
 (pos:ι→Nat→Nat)(addr:((antimix mode bank head).scan K).Now w (fun j=>pos j.i j.j))
 (ok:∀j:During K,pos j.i j.j<N j.i)
 (scalar:ι→Line)(val:((antimix mode bank head).scan K).Now sc (fun j=>scalar j.i j.j))
 (law:∀j:During K,scalar j.i j.j*x j.i (pos j.i j.j)=y j.i j.j):
 Feed mode cl bank head K y W Z:=by
 obtain ⟨_,s,v,pay,get⟩:=src
 let b:=antimix mode bank head
 let e:=(FreeReads.scan (b.extend s v) K)
 have a:=e.next (FreeReads.extend (t:=s) b v)
 have q:=a.select (f:=fun j:During K=>j) Can.second
 exact ⟨len,s,v,pay,((val.transfer q).mul (get.transfer
    (e.select (f:=fun j:During K=>⟨j.i,_,ok j⟩) (addr.transfer q)))).congr law⟩
variable {B T U:ι→Nat} {A:ι→Nat→Line→Line}
theorem continueOn {X Y:ι→Nat}
 (H:Stream mode cl bank head N (fun i=>sky (T i) (B i)) X Y)
 (a:Stream mode cl bank head N (fun i=>weave (B i) (A i)) W Z)
 (h:∀i,0<B i):
 Stream mode cl bank head N (fun i=>weave (B i) (fun j f=>tx (T i) (A i j f)))
    (fun i=>W i+X i) (fun i=>Z i+Y i):=by
 intro s v f q d e input
 obtain ⟨t,l,o,pay,get⟩:=H e (a e input)
 refine ⟨t,l,o,pay.mono (fun i=>Nat.le_of_eq (Nat.add_assoc ..)) (fun i=>Nat.le_of_eq (Nat.add_assoc ..)),get.congr ?_⟩
 intro j
 dsimp only [sky,weave]
 rw [unweave (mod_lt _ (h _))]
theorem paintOn
 (a:Stream mode cl bank head N (fun i=>weave (B i) (A i)) W Z)
 (g:ι→Nat→Line)
 (l:((antimix mode bank head).scan N).Now sc (fun t=>g t.i (t.j%B t.i) (t.j/B t.i))):
 Stream mode cl bank head N (fun i=>weave (B i) (fun j f=>g i j*A i j f)) W Z:=by
 intro s v x _ _ e input
 obtain ⟨t,k,o,pay,get⟩:=a e input
 let z:=antimix (s:=s) mode (bank.comap Prod.fst) v
 let q:=(FreeReads.scan (z.extend k o) (N ∘ Prod.fst)).next ((FreeReads.extend (t:=k) z o).next e)
 exact ⟨t,k,o,pay,(l.transfer (q.select (f:=fun j:During (N ∘ (Prod.fst:ι×Line→ι))=>⟨j.i.1,j.j,j.hj⟩) Can.second)).mul get⟩
variable {M D L G:ι→Nat}
theorem startOn :
 Stream mode cl bank head N (fun i=>weave (B i) (fun _ x=>x)) 0 0:=by
 apply Stream.wire
 intro κ a f x _ g
 exact g.congr fun j=>by simp only [weave,column,Nat.mod_add_div]
theorem moving (o:∀i,0<B i) (v:(antimix mode bank head).FreeWord B)
    (g:(antimix mode bank head).FreeWord M) (small:Small bank.B L)
    {u:ι→Nat→Nat} (z:(antimix mode bank head).Now (a w) (fun i=>Tape.tab (M i) (u i)))
    (b:∀i j,j<M i→u i j<L i) :
    let n i:=M i*B i
    ((antimix mode bank head).scan n).Now w (fun t=>move (B t.i) (u t.i) t.j) ∧
      ∀t:During n,move (B t.i) (u t.i) t.j<L t.i*B t.i:=by
 intro n
 let e:=FreeReads.scan (antimix mode bank head) n
 have j:=scanIndex (g.mul v)
 have r (t:During n):t.j/B t.i<M t.i:=(Nat.div_lt_iff_lt_mul (o _)).2 t.hj
 have p:=(Can.pick (t:=w) (n:=fun t:During n=>M t.i) (fun t=>u t.i) (z.transfer e) (j.div (v.transfer e)).toMoves r)
 have sm:Small ((antimix mode bank head).scan n).size (fun t=>u t.i (t.j/B t.i)):=(small.reindex During.i).mono fun t=>Nat.le_of_lt (b _ _ (r t))
 constructor
 · exact ((j.residue (v.transfer e)).add ((v.transfer e).mul ⟨p.toPoly _,sm⟩)).toMoves
 intro t
 rw [move,Nat.add_comm,Nat.mul_comm (B _)]
 exact DigitArith.lt_join (b _ _ (r _)) (mod_lt _ (o _))
abbrev warp (m d:Nat):Line:=fun i=>if tail m d i then 1 else 0
theorem spread (p:∀i,0<B i)(eq:∀i,B i=L i*2^T i)(l:∀i,0<L i)
  (hn:(antimix mode bank head).FreeWord T) (v:(antimix mode bank head).FreeWord B)
  (u:(antimix mode bank head).FreeWord fun i=>2^T i)
  (g:(antimix mode bank head).FreeWord fun i=>2^M i)
  (c:(antimix mode bank head).FreeWord fun i=>card (M i) (D i))
  (addr:(antimix mode bank head).Now (Ty.a w) (fun i=>Tape.tab (card (M i) (D i)) (lift (M i) (D i))))
  (ranks:(antimix mode bank head).Now (Ty.a w) (fun i=>Tape.tab (2^M i) (index (M i) (D i))))
  (live:((antimix mode bank head).scan (fun i=>2^M i*B i)).Now sc (fun j=>warp (M j.i) (D j.i) (j.j/B j.i)))
  (h:Walsh mode cl bank T G):
  let z i:=card (M i) (D i)
  Stream mode cl bank head (fun i=>2^M i*B i) (fun i=>crop (M i) (D i) (B i) (T i))
    (fun i=>z i*B i+z i*L i) (fun i=>z i*L i*G i):=by
 intro z
 have f:=moving p v c g.small addr (fun i j _=>Nat.lt_of_le_of_lt (lastIndex_le _) (by have:=two_pow_pos (M i);omega))
 have b:=moving p v g c.small ranks (fun _ _ _=>mod_lt _ (positive ..))
 have fit i:SpanFit 0 (T i) (z i*L i) (z i*B i):=⟨z i*L i,by simp,by simp [eq i,Nat.mul_assoc]⟩
 have pass:=rolling (hdr:=hdr) (head:=head) (a:=fun _=>0) (n:=T) (fun i=>WHT.walshLine (T i))
    (fun i x=>H (T i) 0 x) (fun _ _ _=>H_row ..) fit (.wc 1) hn u h
 intro s env x W₀ Z₀ e input
 let pull {n:ι→Nat} (j:During (n ∘ (Prod.fst:ι×Line→ι))):During n:=⟨j.i.1,j.j,j.hj⟩
 have d n:=((FreeReads.scan _ (n ∘ Prod.fst)).next e).select (f:=pull (n:=n)) Can.second
 let q i:=move (B i) (lift (M i) (D i))
 have init:=ferry (y:=fun i j=>x i (q i.1 j)) input ((c.mul v).transfer e)
   (fun i=>q i.1) (Moves.transfer f.1 (d _)) (fun j=>f.2 (pull j)) (fun _ _=>1) Can.one (fun _=>one_mul _)
 refine ferry (pass e init) ((g.mul v).transfer e) (fun i=>move (B i.1) (index (M i.1) (D i.1)))
    (Moves.transfer b.1 (d _)) (fun j=>b.2 (pull j)) (fun i j=>warp (M i.1) (D i.1) (j/B i.1))
    (live.transfer (f:=pull) (d _)) ?_
 intro j
 let i:=j.i.1
 have a:=j.hj
 change j.j<2^M i*B i at a
 change warp (M i) (D i) (j.j/B i)*H (T i) 0 (fun t=>x j.i (q i t)) (move (B i) (index (M i) (D i)) j.j)=crop (M i) (D i) (B i) (T i) (x j.i) j.j
 unfold q
 rw [eq i] at a ⊢
 rw [deliver _ _ (l i) _ a,warp];split <;>simp only [one_mul,zero_mul]
end Pro8.Halo
end
noncomputable section
namespace Pro8.Halo
open Slab PathPaid JointSelector Pro9.B10.Sparse Bench Ty
universe u
set_option maxHeartbeats 2600000
variable [F:Venue] {mode:Bool} {ι:Type u} {cl:Paint} {r:Port} {bank:Bank r ι}
 {hdr:Ty} {head:ι→Cell hdr} {m n f d h b K H G:ι→Nat}
abbrev colors:=p (p sc sc) (p (p sc sc) (p sc sc))
def colorsAt (m d h i:Nat):Cell colors:=((warp m d i,sig m i),(red m d h i,inv m d h i),edge m i,lag m d h i)
def stage (m d b n:Nat):=card m d*(2^(b-n))
def price (m d b n H G:Nat):=8*(2^b*G)+2*(stage m d b n*H)
theorem waves (hw:Walsh mode cl bank m G)
 (g:(antimix mode bank head).FreeWord m)
 (v:(antimix mode bank head).FreeWord fun i=>2^b i)
 (z:(antimix mode bank head).FreeWord fun i=>2^m i):
 Stream mode cl bank head (fun i=>2^m i*2^b i) (fun i=>sky (m i) (2^b i))
  (fun i=>2^m i*2^b i+2^b i) (fun i=>2^b i*G i):=by
 have fit i:SpanFit (b i) (m i) (2^b i) (2^m i*2^b i):=⟨1,by simp,by simp⟩
 have p:=rolling (hdr:=hdr) (head:=head) (a:=b) (n:=m) (fun i=>WHT.walshLine (m i))
    (fun i x=>Slab.H (m i) (b i) x) (fun _ _ _=>H_row ..) fit v g z hw
 intro s env x U₀ V₀ a input
 obtain ⟨j,k,t,pay,get⟩:=p a input
 exact ⟨j,k,t,pay,get.congr fun l=>(skyH l.hj _).symm⟩
theorem chain (laws:∀i,Law (m i) (d i) (h i)) (ok:∀i,n i≤b i)
 (g:(antimix mode bank head).FreeWord m)
 (j:(antimix mode bank head).FreeWord n)
 (v:(antimix mode bank head).FreeWord fun i=>2^b i)
 (u:(antimix mode bank head).FreeWord fun i=>2^n i)
 (z:(antimix mode bank head).FreeWord fun i=>2^m i)
 (c:(antimix mode bank head).FreeWord fun i=>card (m i) (d i))
 (addr:(antimix mode bank head).Now (a w) (fun i=>Tape.tab (card (m i) (d i)) (lift (m i) (d i))))
 (ranks:(antimix mode bank head).Now (a w) (fun i=>Tape.tab (2^m i) (index (m i) (d i))))
 (tbl:((antimix mode bank head).scan (fun i=>2^m i*2^b i)).Now colors
    (fun t=>colorsAt (m t.i) (d t.i) (h t.i) (t.j/2^b t.i)))
 (masks:((antimix mode bank head).scan (fun i=>2^m i*2^b i)).Now sc
    (fun t=>Shear.chi (m t.i) (mark (m t.i) (f t.i) (t.j%2^b t.i%2^n t.i)) (t.j/2^b t.i)))
 (wl:Walsh mode cl bank n H)(wh:Walsh mode cl bank m G):
 Paid.Release mode cl bank (fun i=>2^m i*2^b i) head
  (fun i=>portal (m i) (d i) (h i) (f i) (2^(b i-n i)) (n i))
  (fun i=>20*(2^m i*2^b i))
  (fun i=>price (m i) (d i) (b i) (n i) (H i) (G i)):=by
 let V i:=2^b i
 let N i:=2^m i*V i
 let R i:=2^(b i-n i)
 have o i:0<V i:=two_pow_pos _
 have eq i:V i=R i*2^n i:=by rw [←Nat.pow_add,Nat.sub_add_cancel (ok i)]
 have small:=spread o eq (fun _=>two_pow_pos _) j v u z c addr ranks tbl.fst.fst wl
 have big:=waves wh g v z
 let y i p:=Shear.chi (m i) (mark (m i) (f i) (p%2^n i))
 have b₀:=paintOn (startOn (cl:=cl) (bank:=bank) (head:=head) (B:=V) (N:=N)) y masks
 have b₁:=continueOn big (paintOn b₀ (fun i _=>red (m i) (d i) (h i)) tbl.snd.fst.fst) o
 have b₂:=continueOn big (paintOn b₁ (fun i _=>edge (m i)) tbl.snd.snd.fst) o
 have b₃:=continueOn big (paintOn b₂ (fun i _=>inv (m i) (d i) (h i)) tbl.snd.fst.snd) o
 have b₄:=continueOn big (paintOn b₃ (fun i _=>lag (m i) (d i) (h i)) tbl.snd.snd.snd) o
 have b₅:=continueOn big (paintOn b₄ (fun i _=>inv (m i) (d i) (h i)) tbl.snd.fst.snd) o
 have b₆:=continueOn big (paintOn b₅ (fun i _=>edge (m i)) tbl.snd.snd.fst) o
 have t:=paintOn (paintOn b₆ (fun i _=>red (m i) (d i) (h i)) tbl.snd.fst.fst) y masks
 intro x C J prior
 let I:=ι×Line
 let env (i:I):Cell (p hdr (ary cl)):=(head i.1,Tape.tab (N i.1) i.2)
 let L:=bank.comap (Prod.fst:I→ι)
 let A:=antimix (s:=p hdr (ary cl)) mode L env
 have q:A.FreeReads (antimix mode bank head) Prod.fst:=⟨Can.first,Small.self _⟩
 have size:=(z.mul v).transfer q
 have read:Feed mode cl L (hdr:=p hdr (ary cl)) env (N ∘ Prod.fst)
   (fun i=>x i.1 i.2) (C ∘ Prod.fst) (J ∘ Prod.fst):=
   ⟨size,ary cl,_,prior,scanNow (t:=Ty.c cl) (n:=N ∘ Prod.fst) (x:=fun i:I=>x i.1 i.2) Can.second⟩
 obtain ⟨ℓ,s,a,pay,get⟩:=big q (small q (t q (small q (big q read))))
 refine ⟨ℓ,s,a,pay.mono ?_ ?_,get.congr ?_⟩
 · intro i
   change _≤C i.1+20*N i.1
   have p:V i.1≤N i.1:=Nat.le_mul_of_pos_left _ (two_pow_pos _)
   have a:R i.1≤V i.1:=by rw [eq];exact Nat.le_mul_of_pos_right _ (two_pow_pos _)
   have e:card (m i.1) (d i.1)≤2^m i.1:=by
    rw [card,total]
    apply le_trans (Bill.total_le (b:=fun _=>1) (fun _ _=>by unfold missed;split <;>omega))
    rw [Bill.constant,Nat.mul_one];exact le_refl _
   have g:=Nat.mul_le_mul e a
   have l:=Nat.mul_le_mul_right (V i.1) e
   simp only [Function.comp_apply,N,V,nil_nat] at p g l ⊢
   omega
 · intro i;simp only [price,stage,Function.comp_apply,R,nil_nat];omega
 intro l
 dsimp only
 rw [shuttle (two_pow_pos _) (laws _).eq]
 rw [←show 2^_ = 2^_ * 2^_ from eq l.i.1]
 rfl
end Pro8.Halo
end
noncomputable section
namespace Pro8.Halo
open Slab Bare PathPaid JointSelector Pro9.B10.Sparse Bench Ty
universe u
set_option maxHeartbeats 1300000
variable [σ:Venue] {mode:Bool} {ι:Type u} {b:Bench mode ι} {m d h y:ι→Nat}
theorem wtM (g:b.PolyWord m)(v:b.PolyWord y):b.PolyWord fun i=>wt (m i) (y i):=
 (commonM g v v g.small).congr fun _=>by simp [wt,Match.countBits,common]
theorem tailM (g:b.PolyWord m)(r:b.PolyWord d)(v:b.PolyWord y):
 b.Decides (fun i=>tail (m i) (d i) (y i)):=by
 have j:=wtM g v
 exact ((Decides.lt r j).both (Decides.lt (r.add j) g)).neg.of_iff fun i=>by dsimp only [tail];omega
theorem totalM (g:b.PolyWord m)(r:b.PolyWord d)(v:b.PolyWord y):
 b.PolyWord fun i=>total (m i) (d i) (y i):=by
 let e:=FreeReads.scan b y
 exact sumWord v v.small (fun i=>missed (m i) (d i))
   (iteN (tailM (g.transfer e) (r.transfer e) (scanIndex v)) (.wc 1) (.wc 0))
open ListCode64 (scalarWord)
theorem axisM (g:b.PolyWord m)(v:b.PolyWord y):
 b.Computes sc fun i=>axis (m i) (y i):=
 ((scalarWord g).sub (scalarWord ((WordIn.wc 2).mul v))).congr fun _=>by rw [axis,natCast_mul,←ofNat_eq_natCast 2]
theorem dyeM (g:b.PolyWord m)(r:b.PolyWord d)(a:b.PolyWord h)
 (o:b.PolyWord y) {k:ι→Nat}(e:b.PolyWord k):
 b.Computes sc fun i=>dye (m i) (d i) (h i) (y i) (k i):=by
 let v:=FreeReads.scan b h
 have t:=(r.add (.wc 1)).transfer v
 have p:=t.add (((t.add (o.transfer v)).residue (.wc 2)).add ((WordIn.wc 2).mul (scanIndex a)))
 refine prodScalar a a.small (fun i j=>axis (m i) (k i)-axis (m i) (pick (d i) (y i) j)) ?_
 exact (axisM (b:=b.scan h) (g.transfer v) (e.transfer v)).sub (axisM (b:=b.scan h) (g.transfer v) (p.congr fun _=>Nat.add_assoc _ _ _ |>.symm))
variable [Char0]
variable {L:ι→Nat} {s:ι→σ.K}
open Pro8.ListCode64 (scalarWord)
theorem pairM (hl : b.PolyWord L) (hs : b.Computes sc s) :
    b.Computes (p sc sc) (fun i => (residue (L i) (s i),predict (L i) (s i))) := by
  let x (i : ι) (j : Nat) := ((term (L i) (s i) j,S (term (L i) (s i)) j),
    (s i+(2*(Nat.cast j:σ.K)+1-Nat.cast (L i)),(Nat.cast j:σ.K)+1))
  let t := p (p sc sc) (p sc sc)
  have a := PolyMoves.token (t:=t) b L b.size x
  have z := a.snd.snd.inv fun i => by exact den i.j
  refine (loop (t:=t) hl x ?_ ?_).fst
  · exact ((Can.one.pair Can.zero).pair
      ((hs.add (Can.one.sub (scalarWord hl))).pair Can.one)).congr fun _ => by simp only [x,term,start,natCast_zero,mul_zero,plus_zero]
  · refine ((((a.snd.fst.mul z).mul a.fst.fst).pair (a.fst.snd.add a.fst.fst)).pair
      (((a.snd.fst.add Can.one).add Can.one).pair (a.snd.snd.add Can.one))).congr ?_
    intro i
    simp only [x,term,gain,div_eq_mul_inv,Venue.next]
    exact Prod.rEq rfl (Prod.rEq (by
      change s i.i+(2*Nat.cast i.j+1-Nat.cast (L i.i))+1+1 = s i.i+(2*Nat.cast (i.j+1)+1-Nat.cast (L i.i))
      rw [natCast_succ,left_distrib,mul_one,two_add,sub_eq_add_neg,sub_eq_add_neg]
      ac0) (by rw [natCast_succ]))


theorem colorM (g:b.PolyWord m)(r:b.PolyWord d)(a:b.PolyWord h)
 (v:b.PolyWord y)(z:b.PolyWord (fun i=>2^m i))(w:∀i,Law (m i) (d i) (h i)):
 b.Computes colors fun i=>colorsAt (m i) (d i) (h i) (y i):=by
 have k:=wtM g v
 have t:=tailM g r v
 have s:=Tree.sign_at k
 have R:=k.residue (.wc 2)
 have l:=(WordIn.wc 1).sub R
 have u:b.Computes sc (fun i=>(2:σ.K)^m i):=(scalarWord z).congr fun _=>by rw [natCast_pow,←ofNat_eq_natCast 2]
 have p:=pairM ((WordIn.wc 2).mul a) (axisM g k)
 refine ((Computes.ite t Can.one Can.zero).pair s).pair
   (((dyeM g r a R k).pair ((dyeM g r a l k).inv fun _=>blueNZ _ _ _ _)).pair
     ((Computes.ite (Decides.lt ((WordIn.wc 2).mul k) g) Can.one (PolyCan.neg Can.one)).pair ?_))
 unfold lag
 refine branchM t ?_ Can.zero
 let T:=fun i=>tail (m i) (d i) (y i)
 have A:=Bench.pull (restricted b T) (s.pair (p.pair u))
 exact A.pipe ((Can.first.sub (Can.second.fst.snd.add Can.second.fst.fst)).mul
   ((((Can.second.fst.fst.mul Can.second.fst.fst).mul (Can.second.snd.mul Can.second.snd)).mul
     (Can.second.snd.mul Can.second.snd)).inv fun i=>by
     have t:=free (w i.val) i.property
     have x:=nonz (square_nz (m i.val)) (square_nz (m i.val))
     exact nonz (nonz (nonz t t) x) x))
abbrev frame:=p (p w (a w)) (p (a w) (a colors))
def frameAt (m d h:Nat):Cell frame:=((card m d,Tape.tab (card m d) (lift m d)),Tape.tab (2^m) (index m d),Tape.tab (2^m) (colorsAt m d h))
theorem frameM (g:b.PolyWord m)(r:b.PolyWord d)(a:b.PolyWord h)
 (z:b.PolyWord (fun i=>2^m i))(law:∀i,Law (m i) (d i) (h i)):
 b.Computes frame fun i=>frameAt (m i) (d i) (h i):=by
 have p:=totalM g r z
 let e:=FreeReads.scan b (fun i=>2^m i)
 let q:=FreeReads.scan b (fun i=>card (m i) (d i))
 refine (p.dry.pair (tab (t:=w) p (fun i=>lift (m i) (d i)) ?_)).pair
  ((tab (t:=w) z (fun i=>index (m i) (d i)) ((totalM (b:=b.scan fun i=>2^m i) (g.transfer e) (r.transfer e) (scanIndex z)).residue (p.transfer e)).dry).pair
   (tab (t:=colors) z (fun i=>colorsAt (m i) (d i) (h i)) (colorM (b:=b.scan fun i=>2^m i) (g.transfer e) (r.transfer e) (a.transfer e) (scanIndex z) (z.transfer e) (fun _=>law _))))
 have l:=(z.transfer q).sub (.wc 1)
 refine (lastIndexP l (fun j i=>total (m j.i) (d j.i) i≤j.j) ?_).dry
 exact Decides.le (totalM ((g.transfer q).transfer (.scan ..)) ((r.transfer q).transfer (.scan ..))
    ((scanIndex l).add (.wc 1))) ((scanIndex p).transfer (.scan ..))
end Pro8.Halo
end
section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Ty
open OAI.PowerSaving.RAM.Venue hiding cat

noncomputable section
universe u
namespace Pro9.B10.Sparse
open Pro8.Shear Pro8.Slab Pro8.JointSelector
variable [σ:Venue]
namespace Rails
def mass (f m : Nat) := S (wave f m) (2^(2*f*m))

open Pro8
def gust (f m j:Nat):Op:=S (fun u=>wave f m u • Bare.shift j u) (2^(2*f*m))
theorem gust_read {f m j n:Nat} (fit:j+2*f*m≤n) (x:Line) (t:Nat):
    H n 0 (gust f m j x) t=mass f m * (wave f m (field (2*f*m) j t)*H n 0 x t):=by
  simp only [gust,Op.sum_map,Op.smul_apply,Op.map_smul,Pi.smul_apply]
  rw [mass,←Bare.xor_sum (swap_lt f m (field (2*f*m) j t)) (wave f m),S_mul]
  refine S_congr fun u hu=>?_
  rw [shift_read hu fit,xor_comm u,centered]
  conv => lhs; rw [←one_mul (wave f m u),←wave_sq f m (field (2*f*m) j t)]
  ac0
theorem gust_apply (f m :Nat) (x:Line) (t:Nat):
    let n:=2*f*m
    let U:=2^n
    let a:=t%U
    wave f m a * gust f m 0 (fun s=>wave f m (s%U)*x s)
      (swap f m a+U*(t/U))=H n 0 x t:=by
  intro n U a
  let s:=swap f m a
  let v:=s+U*(t/U)
  let y:Line:=fun j=>wave f m (j%U)*x j
  rw [H_floor,gust,Op.sum_apply,←Bare.xor_sum (swap_lt f m a)
    (fun i=>(wave f m i • Bare.shift 0 i) y v),S_lmul]
  refine S_congr fun i hi=>?_
  have hs:s<U:=swap_lt ..
  have e:update 0 (s^^^i) v=i+U*(t/U):=by
    rw [change_formula (Nat.xor_lt_two_pow hs hi),field,Nat.pow_zero,div_one,
      Nat.mod_one,Nat.one_mul,Nat.zero_add]
    change (v%U^^^(s^^^i))+U*(v/U)=_
    unfold v
    rw [add_mul_mod_self_left,mod_eq_of_lt hs,←xor_assoc,xor_self,
      Nat.zero_xor,add_mul_div_left _ _ (two_pow_pos _),div_eq_of_lt hs,Nat.zero_add]
  rw [Op.smul_apply,Pi.smul_apply,xor_comm i]
  have eq:Bare.shift 0 (s^^^i) y v=y (i+U*(t/U)):=congrArg y e
  rw [eq,centered]
  unfold y
  rw [add_mul_mod_self_left,mod_eq_of_lt hi,←chi_trunc n t]
  conv => rhs;rw [←one_mul (chi ..),←wave_sq f m i,←one_mul (chi ..),←wave_sq f m a]
  unfold a U n
  ac0
theorem gust_close [Char0] {f m k:Nat} (fit:2*f*m≤k) (x z:Line)
    (e:∀i,i<2^k→H (2*f*m) 0 z i=wave f m (i%2^(2*f*m))*H (2*f*m) 0 x i)
    {s:Nat} (hs:s<2^k): mass f m*z s=gust f m 0 x s:=by
  let n:=2*f*m
  have hn:0+n≤k:=by rwa [Nat.zero_add]
  apply cancel (square_nz n)
  have t (y:Line): (2:σ.K)^n*y s=H n 0 (H n 0 y) s:=by rw [←Op.mul_apply,H_square];rfl
  rw [mul_left_comm,t,t,H_delta,H_delta,S_lmul]
  refine S_congr fun v hv=>?_
  have h:update 0 v s<2^k:=Nat.xor_lt_two_pow hs (mask_below hv hn)
  rw [e _ h,gust_read (show 0+2*f*m≤n by rw [Nat.zero_add];exact le_refl _),field,field,Nat.pow_zero,div_one,div_one,
    mul_left_comm (mass ..)]
end Rails
open Rails
variable [Char0]
theorem Rails.mass_pow (f m:Nat):mass f m=(2:σ.K)^(f*m):=by
  have t:S (frequency f 0) (2^(2*f))=(2:σ.K)^f:=by
    rw [two_mul,Nat.pow_add,blocks]
    refine Eq.trans (S_congr fun j hj=>Eq.trans (S_congr fun i hi=>?_) (Pro8.Bare.sum_chi hj)) ?_
    · simp [frequency,field,DigitArith.mod_join hi,DigitArith.div_join hi,mod_eq_of_lt hj,chi_swap]
    rw [S_pick (two_pow_pos f) (by intros; simp [*]),ite_eq_left rfl]
  refine Eq.trans (S_congr fun x _=>P_congr fun j _=>?_) ((Pro8.Hinge.tensor (2*f) m (fun _=>frequency f 0)).trans ?_)
  · unfold frequency Pro8.Hinge.chunk
    rw [nest (by omega),nest (by omega),Nat.add_zero,Nat.zero_add]
  simp only [t]
  induction m with
  | zero=>rw [unit,Nat.mul_zero,pow_zero]
  | succ n ih=>rw [times,ih,mul_succ,pow_add]
end Pro9.B10.Sparse
namespace Pro8.Halo
open Shear Bare PathPaid JointSelector Slab Bench Pro9.B10.Sparse Pro9.B10.Sparse.Rails
set_option maxHeartbeats 1400000
variable [σ:Venue]

section
variable {mode : Bool} {ι : Type u} {b : Bench mode ι} {k n x j f i m : ι → Nat}
abbrev slot:=p (p w sc) w
def cargo (m f x:Nat):Cell slot:=((mark m f x,wave f m x),swap f m x)
open Tree in
theorem palette (hw : Small b.size (fun i => 2^n i)) (hx : b.WordIn k x)
    (hm : b.WordIn k m) (hf : b.WordIn k f) (short : Small k m)
    (fit : ∀ i,2*f i*m i≤n i) (hn:Small k n) (mz:Small b.size fun i=>2^m i) :
    b.PolyMoves k slot (fun i=>cargo (m i) (f i) (x i)) := by
  let E := FreeReads.scan b m
  have v := hw.reindex (During.i (n:=m))
  have h := hn.reindex (During.i (n:=m))
  have F := hf.transfer E
  have J := ((WordIn.wc 2).mul F).mul (scanIndex hm)
  have G (j : During m) := le_trans (Tree.block_fit (f:=f j.i) j.hj) (fit j.i)
  have L (j : During m) : f j.i≤n j.i := by have := G j;omega
  have T (j : During m) := le_trans (le_add_right ..) (G j)
  have A := J.twoPow (h.mono T) (v.mono fun j=>pow_le_pow_right (by decide) (T j))
  have u := F.twoPow (h.mono L) (v.mono fun j=>pow_le_pow_right (by decide) (L j))
  let t := hx.transfer E
  have l := (t.div A).residue u
  have r := (t.div ((A.mul u).congr fun _=>(Nat.pow_add ..).symm)).residue u
  have y := commonM F l r (h.mono L)
  have pay := sumWord hm short (fun i j=>2^(2*f i*j)*Rails.cross (f i) (x i) j) (A.mul (r.add (u.mul l)))
  have P := (scanIndex hm).twoPow (short.during) ((mz.reindex During.i).mono fun j=>pow_le_pow_right (by decide) (Nat.le_of_lt j.hj))
  have t:=sumWord hm short (fun i j=>2^(1*j)*(common (f i) (field (f i) (2*f i*j) (x i)) (field (f i) (2*f i*j+f i) (x i))%2))
    ((P.mul (y.residue (.wc 2))).congr fun _=>by rw [Nat.one_mul];rfl)
  exact (t.dry.pair (prodScalar hm short (fun i j=>frequency (f i) (2*f i*j) (x i))
    ((sign_at y).congr fun _=>(chi_common ..).symm))).pair pay.dry
end
def radius (m h:Nat):=(m-2*h)/2
structure Booth where
  m:Nat
  f:Nat
  h:Nat
  law:Law m (radius m h) h
def rent (i:Booth):=max (2^i.m) i.f
def width (m f:Nat):=2^(2*f*m)
def widthU (i:Booth):=width i.m i.f
abbrev pars:=p (p w w) w
def vars (i:Booth):Cell pars:=((i.m,i.f),i.h)
def booth (mode:Bool):Bench mode Booth:=⟨fun i=>widthU i+rent i,pars,vars⟩
abbrev bundles:=p frame (a slot)
def parts (i:Booth):Cell frame:=frameAt i.m (radius i.m i.h) i.h
def rail (m f:Nat):=Tape.tab (width m f) (cargo m f)
abbrev fullTy:=p bundles (p sc sc)
def full (i:Booth):Cell fullTy:=((parts i,rail i.m i.f),(2:σ.K)^(i.f*i.m),((2:σ.K)^(2*i.f*i.m))⁻¹)
variable [Char0]
theorem rack (mode:Bool):
 (booth mode).PolyMoves rent frame parts ∧
 ∃ e,(booth mode).Moves (fun i=>(widthU i+1)*(rent i+2)^e) (a slot)
   (fun i=>rail i.m i.f):=by
 let b:=booth mode
 let c:Bench mode Booth:=⟨rent,pars,vars⟩
 have e:b.FreeReads c id:=⟨Can.id,(Small.self _).mono fun _=>le_add_left ..⟩
 have z:Small rent (fun i=>2^i.m):=(Small.self _).mono fun _=>Nat.le_max_left ..
 have m:c.PolyWord Booth.m:=⟨Can.first.fst,z.mono fun _=>le_of_lt lt_two_pow_self⟩
 have f:c.PolyWord Booth.f:=⟨Can.first.snd,(Small.self _).mono fun _=>Nat.le_max_right ..⟩
 have h:c.PolyWord Booth.h:=⟨Can.second,m.small.mono fun i=>by have:=i.law.eq;omega⟩
 have n:=((WordIn.wc 2).mul f).mul m
 have u:Small b.size widthU:=(Small.self _).mono fun _=>le_add_right ..
 have N:b.WordIn rent widthU:=(n.transfer e).twoPow n.small u
 have head:=frameM m ((m.sub ((WordIn.wc 2).mul h)).div (.wc 2)) h (m.twoPow m.small z) Booth.law
 refine ⟨PolyMoves.transfer head e,pedestal (t:=slot) N (fun i=>cargo i.m i.f) ?_⟩
 let E:=FreeReads.scan b widthU
 exact palette (u.reindex During.i) (scanIndex N) ((m.transfer e).transfer E)
   ((f.transfer e).transfer E) (m.small.reindex During.i) (fun _=>le_refl _) (n.small.reindex During.i)
   ((z.trans e.covers).reindex During.i)

structure Room (A m f h k:Nat):Prop where
 one:1≤A
 setup:A*(m+f+2)+2*f*m≤k
 law:Law m (radius m h) h
 rare:card m (radius m h)*9≤2^m
 pos:0<h
omit σ [Char0] in
theorem Room.fits {A m f h k:Nat} (r:Room A m f h k):2*f*m+m≤k:=by
 have:=le_mul_of_pos_left (m+f+2) r.one
 have:=r.setup
 omega
omit σ [Char0] in
theorem allowance {k A m f h:Nat} (r:Room A m f h k):
 (width m f+1)*(rent ⟨m,f,h,r.law⟩+2)^A≤2^k:=by
 have hr:rent ⟨m,f,h,r.law⟩+2≤2^(m+f+1):=by
   have:=pow_le_pow_right (by decide:0<2) (le_add_right m f)
   have:=lt_two_pow_self (n:=m+f)
   rw [Nat.pow_succ];simp only [rent]; have l:=r.law.eq;have:=Nat.pow_le_pow_right (by decide:0<2) (show 1≤m+f by omega);omega
 have hw:width m f+1≤2^(2*f*m+1):=by
   rw [width,Nat.pow_succ];have:=two_pow_pos (2*f*m);omega
 refine le_trans (Nat.mul_le_mul hw (Nat.pow_le_pow_left hr A)) ?_
 rw [←Nat.pow_mul,←Nat.pow_add,Nat.mul_comm _ A]
 apply pow_le_pow_right (by decide)
 have hh:=r.setup;have:=r.one;rw [Nat.mul_add _ _ 2] at hh;rw [Nat.mul_add _ _ 1];omega
theorem seedAll (mode:Bool):
 ∃ A:Nat,1≤A ∧ ∀ {ι : Type u} (b:Bench mode ι) (m f h k:ι→Nat),
   b.FreeWord m → b.FreeWord f → b.FreeWord h → Small b.size (fun i=>2^k i) →
   ∀r:∀i,Room A (m i) (f i) (h i) (k i),
    b.Moves (fun i=>2^k i) fullTy (fun i=>full ⟨m i,f i,h i,(r i).law⟩):=by
 obtain ⟨⟨v,header⟩,w,pages⟩:=rack mode
 let A:=max 1 (max v w)
 refine ⟨A,by omega,?_⟩
 intro ι b m f h k hm hf hh hs r
 let t (i:ι):Booth:=⟨m i,f i,h i,(r i).law⟩
 let cost i:=2^k i
 have u:Small b.size (fun i=>widthU (t i)):=hs.mono fun i=>
    pow_le_pow_right (by decide) (le_trans (le_add_right ..) (r i).fits)
 have lim (i:ι):=allowance (r i)
 have bound (j:Nat) (hj:j≤A) (i:ι):(rent (t i)+2)^j≤cost i:=
   le_trans (pow_le_pow_right (succ_pos _) hj)
    (le_trans (le_mul_of_pos_left _ (succ_pos _)) (lim i))
 have cover:b.FreeReads (booth mode) t:=
   ⟨(hm.toMoves.pair hf.toMoves).pair hh.toMoves,u.add (hs.mono fun i=>
     le_trans (le_add_right (rent (t i)) 2) (by simpa only [Nat.pow_one] using bound 1 (by omega) i))⟩
 have hdr:=Can.mono (Moves.transfer header cover) (bound v (by omega))
 have tab:b.Moves cost (a slot) (fun i=>rail (m i) (f i)):=
   (Moves.transfer pages cover).mono fun i=>
    le_trans (mul_le_mul_left _ (pow_le_pow_right (succ_pos _) (show w≤A by omega))) (lim i)
 have len (i:ι):2*f i*m i≤cost i:=le_trans (le_trans (le_add_right ..) (r i).fits) (le_of_lt lt_two_pow_self)
 have lo (i:ι):f i*m i≤cost i:=by have t:=len i;rw [Nat.mul_assoc] at t;omega
 exact (hdr.pair tab).pair (((doubling (hf.mul hm)).mono lo).pair
  ((ratio (((WordIn.wc 2).mul hf).mul hm)).mono len))

variable {A m f k h:Nat}
def source (m f t:Nat):=swap f m (t%width m f)+width m f*(t/width m f)
def pre (m f:Nat)(x:Line):Line:=fun t=>wave f m (t%width m f)*x t
theorem rail_sound (r:Room A m f h k){t:Nat}(ht:t<2^k):
 source m f t<2^k ∧ ∀x,
   ((2:σ.K)^(f*m)*wave f m (t%width m f)*sig m (t/2^(k-m))) *
    joint m (radius m h) h f (k-m) (2^(k-m-2*f*m))
     (pre m f (H (k-2*f*m) (2*f*m) x)) (source m f t)=H k 0 x t:=by
 have p:=r.fits
 have l:2*f*m≤k-m:=by omega
 have n:2*f*m≤k:=by omega
 have w:2^(k-2*f*m)*width m f=2^k:=by rw [width,←Nat.pow_add,Nat.sub_add_cancel n]
 have hs:source m f t<2^k:=by
   rw [←w] at ht ⊢
   rw [source,Nat.add_comm,Nat.mul_comm (width m f)]
   exact DigitArith.lt_join ((Nat.div_lt_iff_lt_mul (two_pow_pos _)).2 ht) (swap_lt ..)
 refine ⟨hs,fun x=>?_⟩
 have u:field m (k-m) (source m f t)=t/2^(k-m):=by
   have z:= (Nat.div_lt_iff_lt_mul (two_pow_pos (k-m))).2
      (show source m f t<2^m*2^(k-m) by rw [←Nat.pow_add,add_sub_of_le (by omega)];exact hs)
   rw [field,mod_eq_of_lt z,←Nat.sub_add_cancel l,Nat.pow_add,Nat.mul_comm (2^(_-_)),←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul]
   rw [source,width,add_mul_div_left _ _ (two_pow_pos _),div_eq_of_lt (swap_lt ..),Nat.zero_add]
 rw [←mass_pow,←u,mul_assoc _ (sig ..)]
 change (Pro9.B10.Sparse.Rails.mass f m*wave f m _)*bright m (k-m) (joint _ _ _ _ _ _ _) (source m f t)=_
 rw [mul_comm (Pro9.B10.Sparse.Rails.mass ..),mul_assoc,gust_close n
   (pre m f (H (k-2*f*m) (2*f*m) x)) _ _ hs]
 · exact (gust_apply f m _ t).trans (by rw [←Op.mul_apply,H_below,add_sub_of_le n])
 intro s a
 exact sun r.law l (by rw [←Nat.pow_add,Nat.sub_add_cancel l]) (two_pow_pos _) _ (by rw [←Nat.pow_add,add_sub_of_le (by omega)];exact a)
end Pro8.Halo
end
end
section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Ty
open OAI.PowerSaving.RAM.Venue hiding cat

noncomputable section
universe u
namespace Pro8.Halo
open Shear Bare PathPaid JointSelector Slab Bench Pro9.B10.Sparse Pro9.B10.Sparse.Rails
set_option maxHeartbeats 3600000
variable [σ:Venue]

open MixedLifts
variable [Char0]
def invoice (h k U:Nat):=Paid.work (2*h) (2^k) U+25*2^k
def tariff (m f h k T F G S:Nat):=
 2*(2*h)*T+price m (radius m h) (k-m) (2*f*m) F G+width m f*S
def Repair (mode:Bool)(cl:Paint)(A:Nat):Prop:=
 ∀ {ι:Type u} {r:Port} {bank:Bank r ι} {hdr:Ty} {head:ι→Cell hdr}
 {m f h k tw tf rf rg rs:ι→Nat},
 (antimix mode bank head).FreeWord m → (antimix mode bank head).FreeWord h →
 (antimix mode bank head).FreeWord k → Shear.Ready (antimix mode bank head) k f →
 (∀i,Room A (m i) (f i) (h i) (k i)) →
 Executes mode cl bank (fun i=>2^k i) head (fun i=>weighted (m i) (f i) (tune (m i) (k i-m i))) tw tf →
 Walsh mode cl bank (fun i=>2*f i*m i) rf → Walsh mode cl bank m rg →
 Walsh mode cl bank (fun i=>k i-2*f i*m i) rs →
 Executes mode cl bank (fun i=>2^k i) head (fun i=>H (k i) 0)
  (fun i=>invoice (h i) (k i) (tw i)) (fun i=>tariff (m i) (f i) (h i) (k i) (tf i) (rf i) (rg i) (rs i))
theorem repair (mode:Bool)(cl:Paint):∃ A,1≤A ∧ Repair.{u} mode cl A:=by
 obtain ⟨A,one,build⟩:=seedAll.{u} mode
 refine ⟨A,one,?_⟩
 intro ι r bank hdr head m f h k tw tf rf rg rs hm hh hk kit fit ht hr high spare
 let x i:=full ⟨m i,f i,h i,(fit i).law⟩
 let hdr' (i:ι):Cell (p hdr fullTy):=(head i,x i)
 let b:=antimix (s:=p hdr fullTy) mode bank hdr'
 let n i:=2*f i*m i
 let t i:=k i-m i
 let D i:=radius (m i) (h i)
 have M (i):= (fit i).fits
 have lt i:m i≤k i:=by have:=M i;omega
 have room i:n i≤k i:=by unfold n;have:=M i;omega
 have ok i:n i≤t i:=by unfold n t;have:=M i;omega
 have vol i:2^m i*2^t i=2^k i:=by rw [←Nat.pow_add,add_sub_of_le (lt i)]
 have e:b.FreeReads (antimix mode bank head) id:=⟨Can.first,Small.self _⟩
 let g:=kit.link e
 have hs:=kit.tools.hw
 have s:b.Now fullTy x:=Can.second
 have l:b.FreeWord m:=hm.transfer e
 have depth: b.FreeWord (fun i=>2*h i):=(WordIn.wc 2).mul (hh.transfer e)
 have pn:b.FreeWord n:=((WordIn.wc 2).mul g.f).mul l
 have u:=g.tools.power pn room
 have v:b.FreeWord (fun i=>2^t i):=g.tools.power ((hk.transfer e).sub l) (fun _=>sub_le ..)
 have z:=g.tools.power l lt
 have c:b.FreeWord (fun i=>card (m i) (D i)):=⟨s.fst.fst.fst.fst.toPoly _,z.small.mono fun i=>by
   have:= (fit i).rare;unfold D;omega⟩
 have ht':=ht.header (hdr:=p hdr fullTy) (head:=hdr') (U:=fun _=>0) Can.first
 simp only [Nat.zero_add] at ht'
 let N i:=2^k i
 let E:=FreeReads.scan b N
 have ix:(b.scan N).FreeWord During.j:=⟨Can.second,hs.during⟩
 let w:=ix.div (v.transfer E)
 have bounded (j:During N):j.j/2^t j.i<2^m j.i:=
   (Nat.div_lt_iff_lt_mul (two_pow_pos _)).2 (by rw [vol];exact j.hj)
 have gift:=s.transfer E
 have tbl:=Can.pick (t:=colors) (n:=fun j:During N=>2^m j.i) (fun j=>colorsAt (m j.i) (D j.i) (h j.i))
   gift.fst.fst.snd.snd w.toMoves bounded
 have low:=u.transfer E
 have row:=Can.pick (t:=slot) (n:=fun j:During N=>2^n j.i) (fun j=>cargo (m j.i) (f j.i))
    gift.fst.snd (ix.residue low).toMoves (fun _=>mod_lt _ (two_pow_pos _))
 have key:(b.scan N).FreeWord (fun j=>mark (m j.i) (f j.i) (j.j%2^n j.i)):=
   ⟨row.fst.fst.toPoly _,(z.small.reindex During.i).mono fun _=>le_of_lt (markL ..)⟩
 have masks:=(g.link E).chiNow key w (l.transfer E) (fun _=>markL ..) bounded (fun _=>lt _)
 have rep:Paid.Release mode cl bank N hdr'
   (fun i=>portal (m i) (D i) (h i) (f i) (2^(t i-n i)) (n i))
   (fun i=>20*N i) (fun i=>price (m i) (D i) (t i) (n i) (rf i) (rg i)):=by
   have uv: (fun i=>2^m i*2^t i)=N:=funext vol
   have colors':((antimix mode bank hdr').scan (fun i=>2^m i*2^t i)).Now colors
      (fun j=>colorsAt (m j.i) (D j.i) (h j.i) (j.j/2^t j.i)):=by rw [uv];exact tbl
   have tones:((antimix mode bank hdr').scan (fun i=>2^m i*2^t i)).Now sc
      (fun j=>chi (m j.i) (mark (m j.i) (f j.i) (j.j%2^t j.i%2^n j.i)) (j.j/2^t j.i)):=by
     rw [uv]
     exact masks.congr fun j=>by rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (ok j.i))]
   have a:=Halo.chain (fun i=>(fit i).law) ok l pn v u z c s.fst.fst.fst.snd s.fst.fst.snd.fst colors' tones hr high
   simp only [vol] at a
   exact a
 let wave i j:=Rails.wave (f i) (m i) (j%2^n i)
 have gain:=(gift.snd.fst.mul row.fst.snd).mul tbl.fst.snd
 have core:=Paid.corrected hs depth s.snd.snd ht' rep
   (fun i=>mul_pos (by decide) (fit i).pos)
   (.route (pos:=fun i=>source (m i) (f i)) (gain:=fun i j=>(2:σ.K)^(f i*m i)*wave i j*sig (m i) (j/2^t i))
   (Bare.rebase low ix (row.snd.pair gain) (fun _=>swap_lt ..)) (fun i _ a=>(rail_sound (fit i) a).1))
 let hi i:=k i-n i
 let W i:=H (hi i) (n i)
 have wh:=rolling (a:=n) (n:=hi) (hdr:=p hdr fullTy) (head:=hdr')
   (fun i=>WHT.walshLine (hi i)) (fun i y=>W i y) (fun _ _ _=>H_row ..)
   (fun i=>dyadic (le_of_eq (add_sub_of_le (room i)))) u ((hk.transfer e).sub pn)
   (g.tools.power ((hk.transfer e).sub pn) (fun _=>sub_le ..)) spare
 have upper:=emit hs wh (fun i y j=>wave i j*y j)
   (h:=.route (Can.second.pair row.fst.snd) (fun _ _ a=>a))
 have done:=CodedOrbit.follow core upper
 simp only [rows,hi,Nat.sub_sub_self (room _)] at done
 refine Able.mono ((Able.of_can
   (Can.first.then_do (Can.reindex (build _ m f h k hm kit.f hh hs fit) Prod.fst))).save
    ((runAt done Prod.fst (Can.first.fst.pair Can.second) Can.first.snd).cong
      (fun _=>rfl) ?_)) ?_ ?_
 · intro j;unfold Tape.tab;congr 1;exact funext fun u=>(rail_sound (fit j.1) u.isLt).2 _
 · intro j;dsimp only [invoice,N]
   have z:=pow_le_pow_right (n:=2) (by decide) (room j.1);omega
 · intro j;dsimp only [tariff,width,n,t,D];exact le_of_eq (by rw [Nat.zero_add];ac0)
end Pro8.Halo
end
end
end
end


section
section
open Nat (le_trans mod_lt two_pow_pos xor_assoc xor_self)
section
open OAI.PowerSaving.RAM.SumRing
noncomputable section
open OAI.PowerSaving hiding Line

open OAI.PowerSaving.RAM
open Venue hiding cat

namespace Pro8
open JointSelector
variable [σ:Venue]
section
open Shear
namespace Label
open ListCode64 Bare CodedWalsh
open ChargedChart (diag)
open JordanWigner (generator)

variable {a b c f j p q h k : Nat} {A B : Op}
section
def upper (c : Nat) (z : Line) (u : Nat → Nat) : Op :=
  diag (fun t=>z (t/2^c)) * pull (fun t=>update c (u (t/2^c)) t)

def Below (b : Nat) (A : Op) :=
  ∀ c, b ≤ c → ∀ z u, Commute A (upper c z u)

theorem below_move {g : Nat → Nat}
    (hold : ∀ c, b≤c → ∀ t, g t/2^c=t/2^c)
    (slide : ∀ c, b≤c → ∀ v t, g (update c v t) = update c v (g t)) :
    Below b (pull g) := by
  intro c hc z u
  unfold Commute
  refine Op.point fun x t=>?_
  change z (g t/2^c) * x (update c (u (g t/2^c)) (g t)) =
    z (t/2^c) * x (g (update c (u (t/2^c)) t))
  rw [hold c hc,slide c hc]

omit σ in
theorem low_field (m : Nat) (h : j+m≤c) (v t : Nat) :
    field m j (update c v t) = field m j t := by
  exact change_other (Nat.lt_two_pow_self (n := v)) (Or.inr h) t

theorem Below.tag (e : Below b A) (h : b ≤ c) (j : Nat) :
    Commute A (generator c j) := by
  have d : generator c j = upper c (fun t => WeightedAdjacency.signed t j) (fun _ => 2^j) := by
    apply Op.ext
    intro x
    funext t
    change _ * x (t ^^^ 2^(c+j)) = _ * x (t ^^^ (2^j*2^c))
    rw [Nat.add_comm c j,Nat.pow_add]
  rw [d]
  exact e _ h _ _

theorem Below.gain (e : Below b A) (h : b ≤ c) (z : Line) :
    Commute A (diag (fun t => z (t/2^c))) := by
  have d : diag (fun t => z (t/2^c)) = upper c z (fun _ => 0) := by
    apply Op.ext
    intro x
    funext t
    change z (t/2^c) * x t = z (t/2^c) * x (update c 0 t)
    simp [update]
  rw [d]
  exact e _ h _ _

theorem Below.mono (e : Below b A) (h : b ≤ c) : Below c A :=
  fun l hl => e l (le_trans h hl)

theorem Below.mul (x : Below b A) (y : Below b B) : Below b (A*B) :=
  fun c hc z u => (x c hc z u).mul_left (y c hc z u)

theorem Below.smul (x : Below b A) (r : σ.K) : Below b (r • A) := by
  intro c hc z u
  unfold Commute
  rw [Op.smul_mul,Op.mul_smul,(x c hc z u).eq]

theorem below_one (b : Nat) : Below b 1 := by
  intro c _ z u
  exact (Commute.one_right _).symm

end
open Slab
theorem below_shift {n u:Nat}(l:u<2^n)(p:j+n≤b):Below b (shift j u):=
 below_move (fun _ g=>change_high l (p.via g)) fun _ _ _ _=>change_commute ..
theorem below_K (fit:j+2*f≤b):Below b (K f j):=by
 unfold Bare.K
 apply Below.smul
 intro c g z v
 refine Commute.sum_left _ _ _ fun u l=>Commute.sum_left _ _ _ fun r w=>?_
 exact (((below_shift l (by omega:j+f≤b)).mul (below_shift w (by omega:j+f+f≤b))).smul _) _ g z v
theorem below_H (fit:j+f≤b):Below b (H f j):=by
 intro c g z v
 unfold Commute
 refine Op.point fun x t=>?_
 simp only [Op.mul_apply,H_delta,upper,ChargedChart.diag_apply]
 change S _ _=z _*H f j x (update c _ t)
 rw [H_delta,S_lmul]
 refine S_congr fun y l=>?_
 change _*(z _*x (update c _ _))=_
 rw [change_high l (fit.via g),low_field f (fit.via g),change_commute c,mul_left_comm]
theorem below_diag (v:Line)(p:∀c,b≤c→∀u t,v (update c u t)=v t):Below b (diag v):=by
 intro c g z u
 unfold Commute
 refine Op.point fun x t=>?_
 change v t*(z _*x (update c _ _))=z _*(v (update c _ _)*_)
 rw [p c g,mul_left_comm]
end Label
namespace Bare
def selectK (f : Nat) (p : Nat → Nat) : Op where
  toFun x t := K f (p t) x t
  map_add x y := by funext t; rw [Op.map_add]; rfl
  map_smul z x := by funext t; rw [Op.map_smul]; rfl

open CliffordCNOT Pro8.Slab

def pack (n : Nat) (p : Nat → Nat) (t : Nat) := cat n (row (p t) n t) (col (p t) n t)
def unpack (n : Nat) (p : Nat → Nat) (t : Nat) := atCell (p t) n (t/2^n) (t%2^n)

structure Choice (n a : Nat) (p : Nat → Nat) : Prop where
  fit : ∀ t, p t+n≤a
  freeze : ∀ t u, u<2^n → p (cat n (row (p t) n t) u) = p t

namespace Choice
variable {n a k f t v : Nat} {p : Nat → Nat}

section
omit σ
theorem above (fit : ∀ t,p t+n≤a) (high : ∀ t s,t/2^a=s/2^a → p t=p s) :
    Choice n a p := by
  refine ⟨fit,fun t u hu => high _ _ ?_⟩
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (fit t)
  have h : 2^a = 2^n*2^(p t)*2^d := by rw [e,Nat.add_comm (p t),Nat.pow_add,Nat.pow_add]
  rw [h,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,cat_div hu,row,
    cat_div (mod_lt _ (two_pow_pos _)),Nat.mul_comm (2^n),←Nat.div_div_eq_div_mul,
    ←Nat.div_div_eq_div_mul]

theorem ports {C V : Nat} (q : SpanFit (p t) n C V) (ht : t<V) :
    pack n p t < V ∧ unpack n p t < V :=
  ⟨Nat.lt_of_lt_of_eq (cat_lt (row_lt q ht) (col_lt ..)) q.vol,cell_lt q
    ((Nat.div_lt_iff_lt_mul (two_pow_pos _)).mpr (Nat.lt_of_lt_of_eq ht q.vol.symm)) (mod_lt _ (two_pow_pos _))⟩

theorem carry (h : Choice n a p) (hv : v<2^n) (t : Nat) :
    unpack n p (update 0 v (pack n p t)) = update (p t) v t := by
  have c := col_lt (p t) n t
  have w := Nat.xor_lt_two_pow c hv
  have e : update 0 v (pack n p t) = cat n (row (p t) n t) (col (p t) n t ^^^ v) := by
    rw [pack,change_formula hv,field,Nat.pow_zero,Nat.mod_one,Nat.div_one,cat_mod c,cat_div c,cat,
      Nat.zero_add,Nat.one_mul,Nat.add_comm,Nat.mul_comm (2^n)]
  rw [e,unpack,h.freeze t _ w,cat_div w,cat_mod w,same_index w]
  change update _ (col _ _ _ ^^^ (col _ _ _ ^^^ v)) _ = _
  rw [←xor_assoc,xor_self,Nat.zero_xor]

end
theorem chart (h : Choice (2*f) a p) :
    selectK f p = pull (pack (2*f) p) * K f 0 * pull (unpack (2*f) p) := by
  refine Op.point fun x t=>?_
  change K f (p t) x t = K f 0 (fun z=>x (unpack (2*f) p z)) (pack (2*f) p t)
  rw [Label.foldedK,Label.foldedK]
  refine congrArg _ (Venue.S_congr fun v hv => ?_)
  rw [h.carry hv]

end Choice

end Bare
end
universe u
open OAI.PowerSaving.RAM.Bench Ty
namespace PathPaid
variable {ι:Type u} {mode:Bool} {cl:Paint} {r:Port} {bank:Bank r ι}
  {hdr:Ty} {head:ι→hdr.Cell} {N:ι→Nat} {A:ι→Op}

theorem Turn.pull {b:Bench mode ι} {pos:ι→Nat→Nat}
    (p:(b.scan N).FreeWord (fun d=>pos d.i d.j)) (inside:∀i t,t<N i → pos i t<N i) :
    Turn b N cl (fun i x=>Bare.pull (pos i) x) := by
  have t:=Turn.route (cl:=cl) (pos:=pos) (gain:=fun _ _=>1) (p.toMoves.pair Can.one) inside
  simp only [one_mul] at t
  exact t

end PathPaid
theorem Shear.Ready.walk {ι:Type u} {mode:Bool} {b:Bench mode ι} {k f:ι→Nat}
    (g:Shear.Ready b k f) :
    (b.scan (fun i=>2^k i)).FreeReads b During.i ∧ (b.scan (fun i=>2^k i)).FreeWord During.j :=
  ⟨.scan ..,Can.second,g.hw.during⟩

namespace Bare
open Shear MixedLifts
variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.Cell} {f k j a' b' fee x : ι → Nat} {b : Bench mode ι}
  {P : ι → Nat → Nat}

theorem puncture {N : ι → Nat} {p : ι → Nat → Nat}
    (q : SpinBlock.Ready b k) (hn : b.FreeWord (fun i=>2^N i))
    (hp : b.FreeWord (fun i=>p i (x i))) (fit : ∀ i,p i (x i)≤k i) (hx : b.FreeWord x) :
    b.FreeWord (fun i=>pack (N i) (p i) (x i)) ∧
    b.FreeWord (fun i=>unpack (N i) (p i) (x i)) := by
  have l := q.power hp fit
  have shift {X Y:ι→Nat} (a:b.FreeWord X) (n:b.FreeWord Y) :=
    ((((hx.div a).div n).mul a).add (hx.residue a)).mul n |>.add ((hx.div a).residue n)
  exact ⟨shift l hn,shift hn l⟩

variable [Venue.Char0]
theorem chosen_ready {G : ι → JointSelector.Line} (q : Ready (antimix mode bank head) k f)
    (fit : ∀ i, a' i≤k i)
    (hp : ((antimix mode bank head).scan (fun i=>2^k i)).FreeWord (fun d => P d.i d.j))
    (dye : ((antimix mode bank head).scan (fun i=>2^k i)).Now sc (fun d=>G d.i d.j))
    (law : ∀ i, Choice (2*f i) (a' i) (P i))
    (supply : Slab.Walsh mode cl bank f fee) :
    Executes mode cl bank (hdr:=hdr) (fun i=>2^k i) head (fun i => ChargedChart.diag (G i)*selectK (f i) (P i))
      (fun i=>6*2^k i)
      (fun i => 2*(Slab.rows (k i) (f i)*fee i)) := by
  obtain ⟨E,ix⟩ := q.walk
  have twice i:=Nat.le_of_add_left_le (le_trans ((law i).fit 0) (fit i))
  have size i:f i+f i≤k i:=by rw [←Nat.two_mul]; exact twice i
  have sm i:0+f i≤k i:=by rw [Nat.zero_add];exact Nat.le_of_add_right_le (size i)
  have lim i t := Choice.ports (p:=P i) (t:=t) (Slab.dyadic (le_trans ((law i).fit t) (fit i)))
  have width := q.tools.power ((WordIn.wc 2).mul q.f) twice
  obtain ⟨hi,lo⟩ := puncture (p:=fun d=>P d.i) (q.link E).tools (width.transfer E) hp
    (fun t=>Nat.le_of_add_right_le (le_trans ((law t.i).fit t.j) (fit t.i))) ix
  have move := PathPaid.Turn.pull (cl:=cl) (pos:=fun i=>cnot (f i) 0 (f i))
    (cnot_read (q.link E) (.wc 0) (q.f.transfer E) (fun d=>sm d.i)
      (fun d=>Nat.le_of_add_right_le (size d.i)) ix During.hj)
    (fun i _ ht=>change_lt ht (field_lt ..) (sm i))
  let L i:=ChargedChart.diag (G i)*pull (pack (2*f i) (P i))
  let R i:=pull (unpack (2*f i) (P i))
  let M i:=pull (cnot (f i) 0 (f i))
  let H i:=Slab.H (f i) (f i)
  let u i:=((2:σ.K)^f i)⁻¹
  let h i:=(head i,u i)
  let b:=antimix mode bank (s:=p hdr sc) h
  let e:=FreeReads.extend (t:=sc) (antimix mode bank head) u
  have w:=Slab.rolling (hdr:=p hdr sc) (head:=h) (a:=f)
    (fun i=>WHT.walshLine (f i)) (fun i x=>H i x) (fun _ _ _=>Slab.H_row ..) (fun i=>Slab.dyadic (size i))
    (q.power.transfer e) (q.f.transfer e) (q.power.transfer e) supply
  have gate:=PathPaid.Stream.wire (mode:=mode) (cl:=cl) (bank:=bank) (hdr:=p hdr sc) (head:=h)
    (N:=fun i=>2^k i) (A:=fun i x=>M i x) (fun _ _ g x l rd=>move (f:=g) (x:=x) (l.next e) rd)
  have both:PathPaid.Stream mode cl bank (hdr:=p hdr sc) h (fun i=>2^k i) (fun i x=>H i (M i (H i x)))
    (fun i=>2*(2^k i+Slab.rows (k i) (f i))) (fun i=>2*(Slab.rows (k i) (f i)*fee i)):=by
    intro s v x _ _ d t
    simpa only [Nat.two_mul,Nat.add_assoc,PathPaid.nil_nat,Nat.add_zero] using w d (gate d (w d t))
  have exit:=PathPaid.Turn.route (cl:=cl) (pos:=fun i=>pack (2*f i) (P i)) (gain:=G)
    (hi.toMoves.pair dye) (fun i t h=>(lim i t h).1)
  have entry:=PathPaid.Turn.pull (cl:=cl) (pos:=fun i=>unpack (2*f i) (P i)) lo (fun i t h=>(lim i t h).2)
  have r:b.Now sc u:=Can.second
  have m:=Slab.emit q.hw both (fun i x j=>u i*L i x j) (fun i x=>R i x)
    (fun _ a g x l rd=>(r.transfer ((FreeReads.scan a (fun j=>2^k (g j))).next l)).mul (exit (f:=g) (x:=x) (l.next e) rd))
    (fun _ _ g x l rd=>entry (f:=g) (x:=x) (l.next e) rd)
  have m:=MixedLifts.Executes.header (a:=fun i=>u i • (L i*H i*(M i*H i*R i))) m (Can.id.pair (ratio q.f))
  simp only [fun i=>(law i).chart,K_box,Nat.zero_add,box,Op.mul_smul,Op.smul_mul,mul_assoc]
  simp only [H,L,R,M,u,mul_assoc] at m
  exact m.mono (fun i=>by
    have:=size i.1;have:=(Nat.lt_two_pow_self (n:=k i.1));have:=Slab.rows_le (k i.1) (f i.1)
    dsimp;omega) (fun _=>by dsimp;omega)

end Bare
end Pro8
end

end
section
open OAI.PowerSaving.RAM Venue SumRing
namespace Pro8.Label
open JointSelector Shear Slab
namespace Scheme
variable [F:Venue]
theorem HK {n b q:Nat}(h:n≤q)(x:Line):
 H n 0 (Bare.K b q x)=Bare.K b q (H n 0 x):=by
 funext t
 rw [H_delta,Bare.K_apply]
 simp only [Bare.K_apply,H_delta,S_lmul]
 rw [S_comm]
 refine S_congr fun i _=>?_
 rw [S_comm]
 refine S_congr fun j _=>S_congr fun k _=>?_
 rw [low_field _ (by omega:0+n≤q+b),low_field _ (by omega:0+n≤q),change_commute q 0,change_commute (q+b) 0]
 ac0
end Scheme
end Pro8.Label
end
section
open OAI.PowerSaving.RAM.SumRing
noncomputable section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue
variable [σ:Venue]

namespace Pro8.Label

open Pro8.JointSelector Pro8.ListCode64 Pro8.CodedWalsh
open Pro8.ChargedChart (diag)
open Pro8.JordanProduct (Chart word sign)
set_option maxHeartbeats 1300000

abbrev Gains := Nat → Line

def gain (c : Nat) (lam : Gains) (i : Nat) := diag (fun t => lam i (t/2^c))
variable {a f c n m j : Nat} {lam : Gains}

theorem tag_gain (fit : m+j<c) (z : Line) :
    Commute (JordanWigner.generator m j) (diag (fun t => z (t/2^c))) := by
  unfold Commute
  apply Op.ext
  intro x
  funext t
  have p : 2^(m+j)<2^c := Nat.pow_lt_pow_right (by decide) fit
  simp only [Op.mul_apply,JordanWigner.apply,ChargedChart.diag_apply,
    WeightedAdjacency.flip,Nat.xor_div_two_pow,Nat.div_eq_of_lt p,Nat.xor_zero]
  exact mul_left_comm ..

end Pro8.Label
end
noncomputable section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty
open Venue hiding cat start
variable [σ:Venue]

universe u
namespace Pro8
namespace JointSelector.Op
theorem zero_smul (A:Op) : (0:σ.K) • A=0:=point fun _ _=>zero_mul _
theorem add_smul (a b:σ.K) (A:Op) : (a+b) • A=a • A+b • A:=point fun _ _=>right_distrib ..
end JointSelector.Op

end Pro8
end
open OAI.PowerSaving.RAM Venue
open OAI.PowerSaving hiding Line
namespace Pro8.Label
open JointSelector ListCode64 CodedWalsh
inductive Route
  | coded (back : Bool)
  | free
end Pro8.Label
end
end

section
open Nat (div_le_self div_lt_iff_lt_mul le_add_right le_mul_of_pos_left le_of_add_left_le
  le_of_add_right_le le_of_lt le_refl le_trans lt_of_lt_of_le mod_lt mul_le_mul_left mul_succ
  pow_le_pow_right sub_le two_pow_pos)
section
open OAI.PowerSaving.RAM.SumRing
noncomputable section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty
open Venue hiding cat start
variable [σ:Venue]
universe u
namespace Pro8
open JointSelector Bare Shear
namespace Label
section
open ListCode64
def prefixGain (m : Nat) : Gains := fun i _ => if i<m then 1 else 0

end

open JordanWigner (generator)
open WeightedAdjacency (signed)
open ChargedChart (diag)

section

namespace Motion
open WeightedAdjacency renaming flip → tog
variable {m n j f l h c : Nat} {p : Nat → Nat}

section
omit σ
theorem as_update (x m j : Nat) : tog x (m+j) = update m (2^j) x := by
  exact Match.bit_eq m j x

theorem change (hj : j<n) (x m : Nat) : field n m (tog x (m+j)) = tog (field n m x) j := by
  rw [as_update,change_here (Nat.pow_lt_pow_right (by decide) hj)]
  rfl

end

end Motion
end

variable {m:Nat}

end Label
open MixedLifts (Executes)
open Orbit
namespace Label.Motion
open JordanWigner (generator)
open WeightedAdjacency (subset)
open ChargedChart (diag)

open WeightedAdjacency (signed)
variable {e b c : Nat}

section
theorem sign_split (x e b j : Nat) :
    signed (x/2^e) (b+j) = signed (x/2^(e+b)) j * signed (x/2^e) b := by
  rw [←Orbit.prefix_mul,Nat.div_div_eq_div_mul,←Nat.pow_add,mul_comm]

theorem sign_prefix (h : e+b≤c) (j t : Nat) :
    signed (WeightedAdjacency.flip t (c+j)/2^e) b = signed (t/2^e) b := by
  unfold signed
  congr 1
  refine Bill.congr_total fun i hi=>?_
  rw [Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,WeightedAdjacency.same_bit _ (by omega)]
end

def weighed (e b n c : Nat) (z : Gains) := S (fun i=>gain c z i * generator e (b+i)) n
def mark (m n c : Nat) (z : Gains) :=
  diag (fun t => subset n (fun i => z i (t/2^c)) (field n m t))

def cloak (m n a t : Nat) := Match.phase (Match.countBits (field n m t) n+a)

def pulseAd (e b n : Nat) (B : Op) :=
  Path.ad (diag (cloak (e+b) n 1) * Slab.slab (e+b) n) B *
    diag (fun t => cloak (e+b) n 0 t * signed (t/2^e) b)

variable [Venue.Char0]
theorem weighed_ad {n : Nat} (fit : e+b+n≤c) (z : Gains) :
    pulseAd e b n (mark (e+b) n c z) = weighed e b n c z := by
  rw [pulseAd,Path.ad,Slab.slab,S_lmul,S_mul,S_lmul,←S_sub,S_mul,weighed]
  refine S_congr fun i hi => Op.point fun x t=> ?_
  have j := hi
  have high : WeightedAdjacency.flip t (e+b+i) / 2^c = t / 2^c := by
    rw [WeightedAdjacency.flip,Nat.xor_div_two_pow,Nat.div_eq_of_lt
      (Nat.pow_lt_pow_right (by decide) (by omega : e+b+i<c)),Nat.xor_zero]
  simp only [cloak,mark,Op.sub_apply,Pi.sub_apply,Op.mul_apply,ChargedChart.diag_apply,
    JordanWigner.apply,change j,high,gain,Nat.add_zero,←Nat.add_assoc e b i,
    sign_split t e b i,sign_prefix (e:=e) (b:=b) (le_refl _)]
  rw [←Match.edge_phase j (fun i => z i (t/2^c)) (field n (e+b) t)]
  have fuse (u v a b s t x:σ.K) :
      a*(s*(u*(b*t*x)))-v*(a*(s*(b*t*x)))=a*b*(u-v)*(s*t*x) := by
    simp only [sub_eq_add_neg,left_distrib,mul_neg,
      mul_comm,mul_left_comm]
  exact fuse ..

def mesh (m b n:Nat)(z:Gains):=S (fun i=>S (fun j=>z i j •
  (generator m (b+i)*generator m (b+n+j))) n) n
def thread (n:Nat)(z:Gains)(i y:Nat):=subset n (z i) (y%2^n)
theorem loom (m b n : Nat) (z : Gains) :
    pulseAd m (b+n) n (weighed m b n (m+b+n) (thread n z)) = mesh m b n z := by
  let S := ChargedChart.diag (cloak (m+b+n) n 1) * Slab.slab (m+b+n) n
  rw [pulseAd,←Nat.add_assoc m b n,Path.ad,weighed,mesh,S_lmul,S_mul,←S_sub,S_mul]
  refine S_congr fun i hi => ?_
  have lt : m+(b+i)<m+b+n := by have := hi;omega
  have cs : Commute (generator m (b+i)) S :=
    (tag_gain lt (fun t => Match.phase (Match.countBits (t%2^n) n+1))).mul_right
      (Commute.sum_right _ _ _ fun j _ => JordanWigner.separate _ lt)
  have hg : Commute (generator m (b+i)) (gain (m+b+n) (thread n z) i) := tag_gain lt (thread n z i)
  rw [←hg.eq,←mul_assoc S,←cs.eq,mul_assoc (generator m (b+i)) S,
    mul_assoc (generator m (b+i)) _ S,←Op.mul_sub,mul_assoc]
  let w : Gains := fun j _ => z i j
  have single : gain (m+b+n) (thread n z) i = mark (m+b+n) n (m+b+n+n) w := by
    refine Op.point fun x t=> ?_

    rfl
  have e := weighed_ad (e:=m) (b:=b+n) (le_refl (m+(b+n)+n)) w (n:=n)
  rw [←Nat.add_assoc m b n] at e
  rw [←single] at e
  unfold pulseAd Path.ad at e
  rw [←Nat.add_assoc m b n] at e

  rw [e,weighed,S_lmul]
  refine S_congr fun j _=>?_
  have f : gain (m+b+n+n) w j = z i j • (1:Op):=Op.ext fun x=>rfl
  rw [f,Op.smul_mul,one_mul,Op.mul_smul]
end Label.Motion

variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.Cell} {K N F : ι → Nat}

namespace Label.Motion
open CliffordCNOT (cat cat_lt)
section
variable {D : ι → Nat}

def Stroke (b:Bench mode ι) (K:ι→Nat) (cl:Paint) (τ:Ty) (V:ι→Nat→τ.Cell) (A:ι→Op) :=
  (b.scan (fun i=>2^K i)).Now τ (fun t=>V t.i t.j) →
  PathPaid.Turn b (fun i=>2^K i) cl (fun i x=>A i x)

theorem keyed {τ : Ty} {M : ι → Nat} {y : ι → Nat → Nat} {b:Bench mode ι}
    (g:Shear.Ready b K F) (m:b.FreeWord M) (n:b.FreeWord N) (w:b.FreeWord D)
    (fit:∀i,M i≤K i) (space:∀i,D i+N i≤K i/2)
    (turn:ι→Nat→Nat→τ.Cell)
    (cell:∀{κ:Type u}{d:Bench mode κ}{φ:κ→ι}{S Y:κ→Nat},
      d.FreeReads b φ → d.FreeWord S → d.FreeWord Y →
      (∀ i, S i<2^N (φ i)) → (∀ i, Y i<2^D (φ i)) →
      d.PolyMoves (fun i=>K (φ i)) τ (fun i=>turn (φ i) (S i) (Y i)))
    (yx:(b.scan (fun i=>2^K i)).FreeWord (fun t=>y t.i t.j))
    (yb:∀i t,t<2^K i→y i t<2^D i):
    ∃v,b.Moves (fun i=>2^K i) (Ty.a τ) v ∧
      ((b.extend (Ty.a τ) v).scan (fun i=>2^K i)).Now τ
        (fun t=>turn t.i (field (N t.i) (M t.i) t.j) (y t.i t.j)):=by
  let P i:=2^(D i+N i)
  let T i t:=turn i (t%2^N i) (t/2^N i)
  have lim i:=le_trans (space i) (div_le_self ..)
  have a:=g.tools.power n fun i=>le_of_add_left_le (lim i)
  have len:=g.tools.power (w.add n) lim
  refine ⟨fun i=>Tape.tab (P i) (T i),table (t:=τ) (len.grain _)
    (fun i=>pow_le_pow_right (by decide) (by have:=space i;omega)) T ?_,?_⟩
  · let e:=FreeReads.scan b P
    have x:=scanIndex len
    exact cell e (x.residue (a.transfer e)) (x.div (a.transfer e))
      (fun _=>mod_lt _ (two_pow_pos _)) fun t=>
        (div_lt_iff_lt_mul (two_pow_pos _)).mpr (by rw [←Nat.pow_add];exact t.hj)
  obtain ⟨H,x⟩:=g.walk
  have sx:=(g.link H).read (n.transfer H) (m.transfer H) (fun t=>le_of_add_left_le (lim t.i)) (fun _=>fit _) x
  have key:=(yx.mul (a.transfer H)).add sx
  have e : ((b.extend (Ty.a τ) (fun i=>Tape.tab (P i) (T i))).scan (fun i=>2^K i)).FreeReads
      (b.scan (fun i=>2^K i)) id:=⟨Can.first.fst.pair Can.second,Small.self _⟩
  have r:=Can.pick (n:=fun t:During (fun i=>2^K i)=>P t.i) (t:=τ) (fun t=>T t.i)
    Can.first.snd (key.transfer e).toMoves
    (fun t=>by simpa only [P,Nat.pow_add,cat,id] using cat_lt (yb _ _ t.hj) (field_lt ..))
  exact r.congr fun t=>by
    change T t.i (cat (N t.i) (y t.i t.j) (field (N t.i) (M t.i) t.j))=_
    unfold T
    rw [Slab.cat_div (field_lt ..),Slab.cat_mod (field_lt ..)]

theorem triplePage (hw:Small bank.B fun i=>2^K i) {τ:Ty}{X:ι→Nat→τ.Cell}{A:ι→Op}
 (u:∃v,(antimix mode bank head).Moves (fun i=>2^K i) (Ty.a τ) v ∧
      ((antimix mode bank (s:=p hdr (Ty.a τ)) (fun i=>(head i,v i))).scan (fun i=>2^K i)).Now τ (fun t=>X t.i t.j))
 (r:∀{b:Bench mode ι},b.FreeReads (antimix mode bank head) id→Stroke b K cl τ X A):
 PathPaid.Page mode cl bank (hdr:=hdr) head (fun i=>2^K i) A (fun i=>2^K i) (fun i=>2^K i) 0:=by
 obtain ⟨v,pay,w⟩:=u
 exact ⟨_,_,pay,PathPaid.Turn.toE hw (r ⟨Can.first,Small.self _⟩ w)⟩
theorem glaze {A : ι→Nat→σ.K} {b:Bench mode ι}
    : Stroke b K cl sc A (fun i=>ChargedChart.diag (A i)) :=
  fun h=>.route (pos:=fun _=>id) (gain:=A) (Can.second.pair h) (fun _ _ l=>l)

theorem flip {b:Bench mode ι} {P : ι→Nat→Nat}
    (g : Shear.Ready b K F)
    (bound : ∀ i t, t<2^K i → P i t<2^K i)
    : Stroke b K cl w P (fun i=>pull (fun t=>t ^^^ P i t)) := by
  intro h
  obtain ⟨H,x⟩:=g.walk
  have q:=g.link H
  exact .pull (pos:=fun i t=>t ^^^ P i t)
    (q.xor x ⟨h.toPoly _,q.hw.mono fun t=>le_of_lt (bound t.i t.j t.hj)⟩
      (fun t=>t.hj) (fun t=>bound _ _ t.hj)) (fun i t z=>Nat.xor_lt_two_pow z (bound i t z))

end
variable {M A L H sf : ι → Nat} {Z : ι → Gains}

abbrev Signal (b : Bench mode ι) (n a k : ι → Nat) (z : ι → Gains) : Prop :=
  ∀ {κ : Type u} {c : Bench mode κ} {φ : κ → ι} {j t : κ → Nat},
    c.FreeReads b φ → c.FreeWord j → c.FreeWord t → (∀ i, j i<n (φ i)) →
    (∀ i, t i<2^a (φ i)) → c.PolyMoves (fun i => k (φ i)) sc (fun i => z (φ i) (j i) (t i))
variable (g : Shear.Ready (antimix mode bank head) K F) (hm : (antimix mode bank head).FreeWord M) (hn : (antimix mode bank head).FreeWord N)
include g hm hn

theorem dye_paid {y : ι → Nat → Nat}
    (ha : (antimix mode bank head).FreeWord A) (fit : ∀ i,M i≤K i) (space : ∀ i,A i+N i≤K i/2)
    (yx : ((antimix mode bank head).scan (fun i=>2^K i)).FreeWord (fun t => y t.i t.j))
    (yb : ∀ i t, t<2^K i → y i t<2^A i)
    (price : Signal (antimix mode bank head) N A K Z) :
    PathPaid.Page mode cl bank (hdr:=hdr) head (fun i=>2^K i) (fun i => ChargedChart.diag (fun t =>
      WeightedAdjacency.subset (N i) (fun j => Z i j (y i t)) (field (N i) (M i) t))) (fun i=>2^K i) (fun i=>2^K i) 0 := by
  have sz i:=le_of_add_left_le (le_trans (space i) (div_le_self ..))
  refine triplePage g.hw ?_ (fun _=>glaze)
  refine keyed (τ:=sc) (y:=y) g hm hn ha fit space
    (fun i s y=>WeightedAdjacency.subset (N i) (fun j=>Z i j y) s) ?_ yx yb
  intro κ d φ S Y E hs hy _ ey
  have n := hn.transfer E
  refine sumScalar (n.grain _) ((Small.self _).mono (fun i => sz (φ i)))
    (fun i j => if (S i).testBit j then Z (φ i) j (Y i) else 0) ?_
  let R := FreeReads.scan d (fun i => N (φ i))
  have bit := (g.link (R.next E)).bit (hs.transfer R) (scanIndex n) (fun t => le_trans (le_of_lt t.hj) (sz _))
  have v := price (R.next E) (scanIndex n) (hy.transfer R) (fun t=>t.hj) (fun t=>ey t.i)
  exact (PolyCan.branch (bit.toMoves.toPoly _) v (Can.zero.toPoly _)).congr fun t => by
    split <;> simp_all

theorem mark_paid (ha : (antimix mode bank head).FreeWord A) (hk : (antimix mode bank head).FreeWord K)
    (fit : ∀ i, M i+N i ≤ K i-A i) (space : ∀ i, A i+N i≤K i/2)
    (weights : Signal (antimix mode bank head) N A K Z) :
    PathPaid.Page mode cl bank (hdr:=hdr) head (fun i=>2^K i) (fun i => mark (M i) (N i) (K i-A i) (Z i)) (fun i=>2^K i) (fun i=>2^K i) 0 := by
  obtain ⟨H,ix⟩ := g.walk
  have mul (i : ι) := Nat.add_sub_of_le (le_of_add_right_le (le_trans (space i) (div_le_self ..)))
  have c := g.tools.power (hk.sub ha) fun i => sub_le (K i) (A i)
  refine dye_paid (Z:=Z) (y:=fun i t=>t/2^(K i-A i)) g hm hn ha
    (fun i=>le_of_add_right_le (le_trans (fit i) (sub_le ..))) space (ix.div (c.transfer H))
    (fun i t h => (div_lt_iff_lt_mul (two_pow_pos _)).mpr (by rw [←Nat.pow_add,mul];exact h)) weights

theorem pulse_paid {D : ι → Op} {L U V P : ι → Nat}
    (hp : (antimix mode bank head).FreeWord P) (fit : ∀ i, M i+P i+N i ≤ K i)
    (signed : CliffordCNOT.Signed mode cl bank N (fun i _ => sf i))
    (drv : PathPaid.Page mode cl bank (hdr:=hdr) head (fun i=>2^K i) D L U V) :
    PathPaid.Page mode cl bank (hdr:=hdr) head (fun i=>2^K i) (fun i=>pulseAd (M i) (P i) (N i) (D i)) L
      (fun i => 8*2^K i+2*U i) (fun i => 2*(Slab.rows (K i) (N i)*sf i+V i)) := by
  obtain ⟨t,l,prep,z⟩:=drv
  refine ⟨t,l,prep,?_⟩
  let e:=FreeReads.extend (t:=t) (antimix mode bank head) l
  have g:=g.link e
  have hm:=hm.transfer e
  have hp:=hp.transfer e
  have hn:=hn.transfer e
  let B1:=(antimix mode bank head).extend t l
  obtain ⟨H,ix⟩ := g.walk
  have lim i:=le_of_add_right_le (fit i)
  have c := (g.link H).read (hn.transfer H) ((hm.add hp).transfer H)
    (fun t=>le_of_add_left_le (fit t.i)) (fun t=>lim t.i) ix
  have mask (a:Nat) : (B1.scan (fun i=>2^K i)).Now sc
      (fun t=>cloak (M t.i+P t.i) (N t.i) a t.j) := by
    obtain ⟨_,h⟩ := Tree.phase_at (((g.link H).tools.population c (hn.transfer H)
      (fun t=>le_of_add_left_le (fit t.i))).add (.wc a))
    exact Can.weaken h (Dom.const _ _)
  have p := g.tools.power hm (fun i=>le_of_add_right_le (lim i))
  have q := (g.link H).tools.phase (ix.div (p.transfer H)) (hp.transfer H)
    (fun t=>le_of_add_left_le (lim t.i))
  have w := glaze (cl:=cl) (K:=K) (b:=B1) (A:=fun i=>cloak (M i+P i) (N i) 1) (mask 1)
  have y := glaze (cl:=cl) (K:=K) (b:=B1) (A:=fun i t=>
    cloak (M i+P i) (N i) 0 t * WeightedAdjacency.signed (t/2^M i) (P i)) ((mask 0).mul q)
  have x:=Slab.signed (hdr:=Ty.p hdr t) (head:=fun i=>(head i,l i)) (n:=N)
    fit g.hw g.tools.power (hm.add hp) hn signed (fun i=>ChargedChart.diag (cloak (M i+P i) (N i) 1)) w
  have a:=PathPaid.Turn.toE (head:=fun i=>(head i,l i)) (hdr:=Ty.p hdr t)
    (A:=fun i=>ChargedChart.diag (fun j=>cloak (M i+P i) (N i) 0 j * WeightedAdjacency.signed (j/2^M i) (P i))) g.hw y
  exact (Bare.chain (PathPaid.diff g.hw (Bare.chain x z) (Bare.chain z x)) a).mono
    (fun _=>by dsimp;omega) (fun _=>by dsimp;omega)

theorem paid [Venue.Char0] {B : ι → Nat} (hb : (antimix mode bank head).FreeWord B) {W : ι → Gains} (ha : (antimix mode bank head).FreeWord A) (hk : (antimix mode bank head).FreeWord K)
    (fit : ∀ i, M i+B i+N i ≤ K i-A i) (space : ∀ i, A i+N i≤K i/2)
    {R:ι→Nat} (hr:(antimix mode bank head).FreeWord R) (l:∀i,R i≤N i)
    (zero:∀i j y,R i≤j→W i j y=0)
    (weights : Signal (antimix mode bank head) R A K W)
    (signed : CliffordCNOT.Signed mode cl bank N (fun i _ => sf i)) :
    Executes mode cl bank (fun i=>2^K i) (hdr:=hdr) head (fun i => weighed (M i) (B i) (N i) (K i-A i) (W i))
      (fun i => 11*2^K i) (fun i => 2*(Slab.rows (K i) (N i)*sf i)) := by
  have z := mark_paid (cl:=cl) g (hm.add hb) hr ha hk
    (fun i=>by have:=l i;have:=fit i;omega) (fun i=>by have:=l i;have:=space i;omega) weights
  have eq i:mark (M i+B i) (N i) (K i-A i) (W i)=mark (M i+B i) (R i) (K i-A i) (W i):=by
    unfold mark
    congr 1
    funext t
    unfold WeightedAdjacency.subset
    conv=>lhs;arg 2;rw [←Nat.add_sub_of_le (l i)]
    rw [Venue.cat,S_null (f:=fun j=>if (field (N i) (M i+B i) t).testBit (R i+j) then W i (R i+j) (t/2^(K i-A i)) else 0)
       (by intro j _;rw [zero _ _ _ (le_add_right ..)];split <;> rfl),add_zero]
    exact S_congr fun j a=>by rw [field,field,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow];simp [a,lt_of_lt_of_le a (l i)]
  simp only [←eq] at z
  have run:=pulse_paid g hm hn hb (fun i=>le_trans (fit i) (sub_le ..)) signed z
  simp only [fun i => (weighed_ad (fit i) (W i)).symm]
  exact run.emit.mono (fun _=>by dsimp;omega) (fun _=>by dsimp;omega)

abbrev Cloth (b:Bench mode ι)(n k:ι→Nat)(z:ι→Gains):Prop:=
 ∀ {κ:Type u}{c:Bench mode κ}{φ:κ→ι}{j t:κ→Nat},
 c.FreeReads b φ→c.FreeWord j→c.FreeWord t→(∀ i,j i<n (φ i))→(∀ i,t i<n (φ i))→
 c.PolyMoves (fun i=>k (φ i)) sc (fun i=>z (φ i) (j i) (t i))
theorem strand {B:ι→Nat} (hb:(antimix mode bank head).FreeWord B) {W:ι→Gains}
    (fit:∀i,M i+B i+N i≤K i)(space:∀i,N i+N i≤K i/2)
    (weights:Cloth (antimix mode bank head) N K W):
    PathPaid.Page mode cl bank head (fun i=>2^K i)
      (fun i=>mark (M i+B i) (N i) (M i+B i+N i) (thread (N i) (W i)))
      (fun i=>2^K i) (fun i=>2^K i) 0:=by
  obtain ⟨H,ix⟩ := g.walk
  have sz i:=le_of_add_left_le (fit i)
  refine dye_paid (Z:=fun i j y=>WeightedAdjacency.subset (N i) (W i j) y)
    (y:=fun i=>field (N i) (M i+B i+N i)) g (hm.add hb) hn hn (fun i=>le_of_add_right_le (fit i)) space
    ((g.link H).read (hn.transfer H) (((hm.add hb).add hn).transfer H) (fun _=>sz _)
      (fun t=>fit _) ix) (fun _ _ _ => field_lt ..) ?_
  intro κ b φ j y E hj hy lt _
  have n:=hn.transfer E
  refine sumScalar (n.grain _) ((Small.self _).mono (fun i=>sz (φ i)))
    (fun i r=>if (y i).testBit r then W (φ i) (j i) r else 0) ?_
  let R:=FreeReads.scan b (fun i=>N (φ i))
  have bit:=(g.link (R.next E)).bit (hy.transfer R) (scanIndex n) (fun t=>le_trans (le_of_lt t.hj) (sz _))
  have w:=weights (R.next E) (hj.transfer R) (scanIndex n) (fun _=>lt _) (fun t=>t.hj)
  exact (PolyCan.branch (bit.toMoves.toPoly _) w (Can.zero.toPoly _)).congr fun i=>by cases (y i.i).testBit i.j<;>simp

end Label.Motion

end Pro8
end
section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue
variable [σ:Venue]
namespace Pro8.Label
open Bench Ty
open Pro8.JointSelector
open Pro8.MixedLifts (Executes)
noncomputable section
universe u
variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.Cell} {N W Z U V D : ι → Nat} {A B : ι → Op}
  {F : ι → Nat → Op}

theorem _root_.Pro8.Tree.unscalePair [Venue.Char0] {n F G:ι→Nat} {T:ι→Op}
    (len:Small bank.B N) (d:(antimix mode bank head).FreeWord n)
    (a:Executes mode cl bank N head A U F) (b:Executes mode cl bank N head B V G)
    (eq:∀i,A i+B i=(2:σ.K)^n i • T i) :
    Executes mode cl bank N head T (fun i=>U i+V i+n i+N i) (fun i=>F i+G i):=by
  let f:=Prod.fst (α:=ι) (β:=Line)
  have x:=a.fork b
  have p:=x.fork (Able.of_can (Can.first.then_do ((Bare.ratio d).reindex f)))
  have g:=p.comp (Able.of_can (PathPaid.scaledAdd (cl:=cl) (b:=⟨_,_,_⟩) (len.reindex f)
    Can.second Can.first.fst Can.first.snd true))
  refine (g.cong (fun _=>rfl) (fun i=>?_)).mono
    (fun _=>le_refl _) (fun _=>by simp)
  apply congrArg (Tape.tab _)
  change ((2:σ.K)^n i.1)⁻¹ • ((A i.1+B i.1) i.2) = _
  rw [eq,←Spectral.invPower]
  exact JordanProduct.restore _ _

theorem dynamic_sum (hw : Small bank.B N) (hd : (antimix mode bank head).FreeWord D)
    (h : Executes mode cl (bank.comap (During.i (n:=D)))
      (hdr:=p hdr w) (fun t=>N t.i) (fun t=>(head t.i,t.j)) (fun t => F t.i t.j)
      (fun t => W t.i) (fun t => Z t.i)) :
    Executes mode cl bank N head (fun i => S (F i) (D i))
      (fun i => N i+D i*(W i+N i+1)) (fun i => D i*Z i) := by
  let K := bank.comap (Prod.fst : ι × JointSelector.Line → ι)
  let src (t : ι × JointSelector.Line) := (head t.1,Tape.tab (N t.1) t.2)
  let b := antimix mode K (s := p hdr (ary cl)) src
  let n (t : ι × JointSelector.Line) := D t.1
  have E : b.FreeReads (antimix mode bank head) Prod.fst := ⟨Can.first,Small.self _⟩
  have hn : b.FreeWord n := hd.transfer E
  let v (t : ι × JointSelector.Line) (j : Nat) : (ary cl).Cell :=
    Tape.tab (N t.1) ((S (F t.1) j) t.2)
  have start : Able mode K (p hdr (ary cl)) (ary cl) src (fun t => v t 0)
      (fun t => N t.1) (fun _ => 0) := by
    simp only [v,Venue.start]
    exact zero_paid (mode := mode) (cl := cl) (head := head) (hdr := hdr) (bank := bank) hw
  let idx (d : During n) : During D := ⟨d.i.1,d.j,d.hj⟩
  let T := p (p hdr (ary cl)) (p w (ary cl))
  let y (d : During n) := (src d.i,d.j,v d.i d.j)
  have body : Able mode (K.comap (During.i (n := n))) T (ary cl) y
      (fun d => v d.i (d.j+1)) (fun d => W d.i.1+N d.i.1) (fun d => Z d.i.1) := by
    have a:=PathPaid.runAt (s:=T) (input:=y) (x:=fun d=>d.i.2) h idx
      (Can.first.fst.pair Can.second.fst) Can.first.snd
    have g:=((Able.of_can (W:=fun _=>0) Can.second.snd).fork a).comp
      (Able.of_can (PathPaid.collapse (hw.reindex (fun d:During n=>d.i.1))))
    refine (g.cong (fun _=>rfl) (fun d=>?_)).mono (fun _=>by simp [idx]) (fun _=>by simp [idx])
    simp only [v,idx,Venue.next,Op.add_apply]
    apply congrArg (Tape.tab _);funext i;simp [one_mul]
  have full := Able.loop (v := v) (Wb := fun i _ => W i.1+N i.1) (Zb := fun i _ => Z i.1)
    (Able.of_can hn.toMoves) start body hn.small
  refine full.mono (fun i => ?_) (fun i => ?_) <;>
    simp only [Bill.constant,n]
  · rw [mul_succ];omega
  omega

end
end Pro8.Label
end
section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty
open Venue hiding start
variable [σ:Venue]
namespace Pro8.Label
open JointSelector ListCode64 CodedWalsh
noncomputable section
universe u
variable {ι : Type u} {mode : Bool} {b : Bench mode ι}
  {K X Y B A R : ι → Nat}

theorem test_equal (hx : b.FreeWord X) (hy : b.FreeWord Y) :
    b.Now sc (fun i => if X i=Y i then 1 else 0) := by
  have t := (hx.sub hy).add (hy.sub hx)
  exact (t.toMoves.branch Can.one Can.zero).congr fun i => by
    by_cases h : X i=Y i
    · simp [h]
    · rw [ite_eq_right h,ite_eq_right (by omega)]

end
end Pro8.Label

end
open OAI.PowerSaving.RAM Venue
open OAI.PowerSaving hiding Line
namespace Pro8.Label.Scheme
open JointSelector ListCode64 CodedWalsh JordanProduct
set_option maxHeartbeats 1200000
variable [F:Venue]
def steer (A B:Op):=B-(2:F.K)⁻¹ • Path.iter A 2 B
theorem steerS (A:Op)(f:Nat→Op)(n:Nat):steer A (S f n)=S (fun j=>steer A (f j)) n:=by
 have P (g:Nat→Op):Path.ad A (S g n)=S (fun j=>Path.ad A (g j)) n:=Path.jaw_sum ..
 change S f n - (2:F.K)⁻¹ • Path.ad A (Path.ad A (S f n))=_
 rw [P,P,←Op.sum_smul,←S_sub];rfl
end Pro8.Label.Scheme
end

section
open Nat (div_lt_iff_lt_mul le_add_right le_mul_of_pos_left le_of_add_left_le le_of_add_right_le
  le_of_lt le_refl lt_of_lt_of_le mul_le_mul_left mul_succ pow_le_pow_right two_pow_pos)
section
open OAI.PowerSaving.RAM.SumRing
noncomputable section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty
open Venue hiding cat start
variable [σ:Venue]
universe u
namespace Pro8
open JointSelector Bare Shear

section
namespace Label.Motion
open JordanWigner (generator)
open WeightedAdjacency (signed)
open WeightedAdjacency renaming flip → tog
section
variable {m n j a l e r : Nat} {W:Nat→Nat→Nat}
def exchange (a l:Nat)(W:Nat→Nat→Nat)(j x:Nat):=
  x ^^^ W (field a l x) j

def castWire (m n a l:Nat)(W:Nat→Nat→Nat)(x:Nat):=
  x ^^^ pulse (W (field a l x)) (field n m x) n

end
variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.Cell} {K N F M D L : ι → Nat}

structure LiveWire (b:Bench mode ι)(K N D L:ι→Nat)(W:ι→Nat→Nat→Nat):Prop where
  fits:∀i y,y<2^D i→∀j,j<N i→W i y j<2^L i
  read:∀{κ:Type u}{q:Bench mode κ}{φ:κ→ι}{y j:κ→Nat},
    q.FreeReads b φ→q.FreeWord y→q.FreeWord j→(∀x,y x<2^D (φ x))→(∀x,j x<N (φ x))→
    q.FreeWord fun x=>W (φ x) (y x) (j x)

theorem cast_paid {W:ι→Nat→Nat→Nat} (g:Shear.Ready (antimix mode bank head) K F)
    (hm:(antimix mode bank head).FreeWord M)(hn:(antimix mode bank head).FreeWord N)
    (hd:(antimix mode bank head).FreeWord D)(hl:(antimix mode bank head).FreeWord L)
    (fit:∀i,M i+N i≤K i)(lo:∀i,L i+D i≤M i)
    (space:∀i,D i+N i≤K i/2)(live:LiveWire (antimix mode bank head) K N D L W):
    PathPaid.Page mode cl bank (hdr:=hdr) head (fun i=>2^K i)
      (fun i=>pull (castWire (M i) (N i) (D i) (L i) (W i))) (fun i=>2^K i) (fun i=>2^K i) 0:=by
  obtain ⟨R,ix⟩:=g.walk
  have sz (i:ι):N i≤K i:=by have:=fit i;omega
  have b (i:ι)(y:Nat)(l:y<2^D i)(j:Nat)(a:j<N i):W i y j<2^K i:=
    lt_of_lt_of_le (live.fits i y l j a) (pow_le_pow_right (by decide) (by have:=lo i;have:=fit i;omega))
  have data:=(g.link R).read (hd.transfer R) (hl.transfer R)
    (fun t=>by have:=lo t.i;have:=fit t.i;omega) (fun t=>by have:=lo t.i;have:=fit t.i;omega) ix
  refine triplePage g.hw ?_ fun e=>flip (g.link e) (fun i _ _=>Hinge.combL (b i _ (field_lt ..)) _)
  refine keyed (τ:=w) (y:=fun i=>field (D i) (L i)) g hm hn hd (fun i=>le_of_add_right_le (fit i))
    space (fun i s y=>pulse (W i y) s (N i)) ?_ data (fun _ _ _=>field_lt ..)
  intro κ d φ S Y E hs hy _ l
  let V i:=W (φ i) (Y i)
  let A:=FreeReads.scan d (fun i=>N (φ i))
  have ht:=hn.transfer E
  exact (g.link E).comb (W:=V) ht hs (fun i=>sz (φ i)) (fun i=>b _ _ (l i))
    ((live.read (A.next E) (hy.transfer A) (scanIndex ht) (fun t=>l t.i) (fun t=>t.hj)).toMoves.toPoly _)

end Label.Motion

namespace Label
open Motion Slab
open Pro9.B10.Sparse (shift_read)
structure Rack where
 n:Nat
 b:Nat
 m:Nat
structure Pin where
 x:Nat
 y:Nat
 p:Nat
 off:Nat
namespace Rack
variable (c:Rack)
def block:=2*c.b*c.m
def span:=c.block+c.b*c.m
def cap:=c.n+c.span
def atP (p:Nat):=c.n+2*c.b*p
def atF (p:Nat):=c.n+c.block+c.b*p
def safe (z:Pin):Prop:=z.x+c.b≤c.n ∧ z.y+c.b≤c.n ∧ z.p<c.m
def row (z:Pin)(u:Nat):=if z.off=0 then
   field c.b (2*c.b*z.p+c.b) u*2^z.y ^^^ field c.b (c.block+c.b*z.p) u*2^z.x
 else 0
def raw (z:Pin):=pull (fun t=>t ^^^ c.row z (field c.span c.n t))
def tile (p:Nat):=Bare.K c.b (c.atP p)
def base:=S c.tile c.m
def light (z:Pin)(u v t:Nat):=
   chi c.b (field c.b z.x t) (field c.b u t ^^^ field c.b v t)
def shift (z:Pin)(u v t:Nat):=
   update u (field c.b z.y t) (update v (field c.b z.y t) t)
def dir (z:Pin)(u v:Nat):=
   Bare.box c.n 0 (ChargedChart.diag (c.light z u v)*pull (c.shift z u v))
def placed (z:Pin):=c.tile z.p*c.raw z*c.tile z.p
variable {c} {z:Pin}{p q a v:Nat}
section
omit σ
theorem first (l:p<c.m):c.atP p+2*c.b≤c.n+c.block:=by
  unfold atP block;rw [Nat.add_assoc,←mul_succ];exact Nat.add_le_add_left (mul_le_mul_left _ l) _
theorem last (l:p<c.m):c.atF p+c.b≤c.cap:=by
  unfold atF cap span block;rw [Nat.add_assoc,←mul_succ,←Nat.add_assoc c.n];exact Nat.add_le_add_left (mul_le_mul_left _ l) _
theorem rowL (h:c.safe z)(u:Nat):c.row z u<2^c.n:=by
  unfold row;split
  · exact Nat.xor_lt_two_pow (mask_below (field_lt ..) h.2.1) (mask_below (field_lt ..) h.1)
  exact two_pow_pos _
theorem unfoldX (h:c.safe z)(e:z.off=0)(t:Nat):
 t ^^^ c.row z (field c.span c.n t)=
 update z.y (field c.b (c.atP z.p+c.b) t) (update z.x (field c.b (c.atF z.p) t) t):=by
  have u:=mul_le_mul_left (2*c.b) h.2.2
  rw [mul_succ] at u
  have d:=mul_le_mul_left c.b h.2.2;rw [mul_succ] at d
  rw [row,ite_eq_left e,Shear.nest (by unfold span block;omega),Shear.nest (by unfold span block;omega)]
  unfold atP atF update
  simp only [Nat.add_assoc]
  ac0
end
theorem readX (h:c.safe z)(e:z.off=0)(x:Line)(t:Nat):
 H c.n 0 (c.raw z x) t=chi c.b (field c.b z.x t) (field c.b (c.atF z.p) t)*
  (chi c.b (field c.b z.y t) (field c.b (c.atP z.p+c.b) t)*H c.n 0 x t):=by
  let v:=field c.b (c.atF z.p) t
  let u:=field c.b (c.atP z.p+c.b) t
  have a:H c.n 0 (c.raw z x) t=H c.n 0 (Bare.shift z.x v (Bare.shift z.y u x)) t:=by
    rw [H_delta,H_delta]
    refine S_congr fun y l=>?_
    change _ * x (_ ^^^ c.row z (field c.span c.n _))=_
    rw [unfoldX h e,change_other l (Or.inl (by unfold atP;omega)),change_other l (Or.inl (by unfold atF;omega))]
    rfl
  rw [a,shift_read (f:=c.b) (u:=v) (field_lt ..) h.1,shift_read (f:=c.b) (u:=u) (field_lt ..) h.2.1]
variable [Venue.Char0]
theorem readDir (c:Rack)(z:Pin)(u v:Nat)(x:Line)(t:Nat):
 H c.n 0 (c.dir z u v x) t=c.light z u v t*H c.n 0 x (c.shift z u v t):=by rw [dir,Bare.box_read];rfl

omit [Venue.Char0] in
theorem quiet (c:Rack)(h:z.off≠0):c.raw z=1:=by
  refine Op.point fun x t=>?_
  change x (t ^^^ c.row z _)=x t
  rw [row,ite_eq_right h,Nat.xor_zero]
theorem fired (h:c.safe z)(e:z.off=0)(x:Line)(t:Nat):
 H c.n 0 (c.placed z x) t=chi c.b (field c.b z.x t) (field c.b (c.atF z.p) t)*
  (chi c.b (field c.b z.y t) (field c.b (c.atP z.p+c.b) t)*
   H c.n 0 x (update (c.atP z.p) (field c.b z.y t) t)):=by
  let A:=Bare.K c.b (c.atP z.p)
  let y:=H c.n 0 (A x)
  have l:c.n≤c.atP z.p:=le_add_right ..
  have j:A y=H c.n 0 x:=by
    rw [show y=A (H c.n 0 x) from Scheme.HK l _,←Op.mul_apply,
      show A*A=1 from Bare.K_square ..];rfl
  have q:=first h.2.2
  have w:c.n+c.block≤c.atF z.p:=le_add_right ..
  have:=h.1;have:=h.2.1
  let d:=field c.b z.y t
  rw [placed,tile,Op.mul_apply,Op.mul_apply,Scheme.HK l,←j]
  unfold A
  rw [Bare.K_apply]
  conv => rhs;rw [Bare.K_apply,←xor_sum (show d<2^c.b from field_lt ..)]
  simp only [S_lmul]
  refine S_congr fun u a=>S_congr fun v b=>?_
  rw [readX h e,low_field _ (by omega:z.x+c.b≤c.atP z.p+c.b),low_field _ (h.1.via l),
      low_field _ (by omega:z.y+c.b≤c.atP z.p+c.b),low_field _ (h.2.1.via l),
      change_other b (by omega),change_other a (by omega),change_here b,change_other a (by omega),
      chi_xor,chi_swap _ (u^^^d),chi_xor,chi_swap _ v u,chi_swap _ v d,change_join]
  simp only [y,A,d,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  ac0
omit σ [Venue.Char0] in
theorem disjoint (e:q≠p)(b n:Nat):
 n+b*p+b≤n+b*q ∨ n+b*q+b≤n+b*p:=by
  simp only [Nat.add_assoc,←mul_succ]
  exact (Nat.lt_or_gt_of_ne (Ne.symm e)).imp (fun h=>Nat.add_le_add_left (mul_le_mul_left _ h) _)
    (fun h=>Nat.add_le_add_left (mul_le_mul_left _ h) _)
omit [Venue.Char0] in
theorem other (h:c.safe z)(l:p<c.m)(r:p≠z.p):Commute (c.tile p) (c.raw z):=by
  by_cases e:z.off=0
  · unfold Commute
    refine Op.point fun x t=>?_
    let A:=c.atP p
    have first0:=first l
    have b:=disjoint r (2*c.b) c.n
    have f:c.n+c.block≤c.atF z.p:=le_add_right ..
    change Bare.K c.b (c.atP p) (fun u=>x (u ^^^ c.row z (field c.span c.n u))) t=
      Bare.K c.b (c.atP p) x (t ^^^ c.row z _)
    rw [Bare.K_apply,Bare.K_apply]
    apply congrArg
    refine S_congr fun y hy=>S_congr fun u hu=>?_
    change c.atP z.p+2*c.b≤c.atP p ∨ c.atP p+2*c.b≤c.atP z.p at b
    rw [unfoldX h e,unfoldX h e,
      change_other hu (by omega),change_other hy (by omega),
      change_other hu (by omega),change_other hy (by omega)]
    simp only [update,Nat.xor_assoc];ac0
  unfold Commute;rw [quiet c e,mul_one,one_mul]
def whorl (c:Rack)(X:Op):=Scheme.steer c.base X
omit [Venue.Char0] in
theorem gather (c:Rack) (X:Nat→Op)(n:Nat):
 c.whorl (S X n)=S (fun j=>c.whorl (X j)) n:=by
  exact Scheme.steerS ..
end Rack

variable {ι κ:Type u}{mode:Bool}{K N:ι→Nat}{b:Bench mode ι}{C:ι→Rack}{Z:ι→Nat→Pin}
structure Rig (b:Bench mode ι)(K:ι→Nat)(C:ι→Rack):Prop where
  kit:Shear.Ready b K (fun i=>(C i).b)
  n:b.FreeWord fun i=>(C i).n
  m:b.FreeWord fun i=>(C i).m
  count:∀i,(C i).m≤K i
  room:∀i,(C i).cap≤K i
  half:∀i,(C i).block≤K i/2

def Pins (b:Bench mode ι)(N:ι→Nat)(Z:ι→Nat→Pin):Prop:=
  ∀{κ:Type u}{q:Bench mode κ}{φ:κ→ι}{j:κ→Nat},q.FreeReads b φ→q.FreeWord j→(∀i,j i<N (φ i))→
  q.FreeWord (fun i=>(Z (φ i) (j i)).x) ∧ q.FreeWord (fun i=>(Z (φ i) (j i)).y) ∧
  q.FreeWord (fun i=>(Z (φ i) (j i)).p) ∧ q.FreeWord (fun i=>(Z (φ i) (j i)).off)

namespace Rig
variable (g:Rig b K C)
include g
theorem lift {q:Bench mode κ}{φ:κ→ι}(e:q.FreeReads b φ):
 Rig q (fun i=>K (φ i)) (fun i=>C (φ i)):=
  ⟨g.kit.link e,g.n.transfer e,g.m.transfer e,fun _=>g.count _,fun _=>g.room _,fun _=>g.half _⟩
theorem block:b.FreeWord (fun i=>(C i).block):=((WordIn.wc 2).mul g.kit.f).mul g.m
theorem span:b.FreeWord (fun i=>(C i).span):=g.block.add (g.kit.f.mul g.m)
theorem cap:b.FreeWord (fun i=>(C i).cap):=g.n.add g.span
theorem wire (p:Pins b N Z)(h:∀i j,j<N i→(C i).safe (Z i j)):
 LiveWire b K N (fun i=>(C i).span) (fun i=>(C i).n) (fun i y j=>(C i).row (Z i j) y):=by
  refine ⟨fun i _ _ j l=>Rack.rowL (h i j l) _,?_⟩
  intro κ d φ y j E w t _ a
  obtain ⟨X,Y,i,u⟩:=p E t a
  let q:=g.lift E
  have l (v:κ):=(h (φ v) (j v) (a v))
  have r (v:κ):=(g.room (φ v))
  have L (v:κ):=Rack.first (l v).2.2
  have F (v:κ):(C (φ v)).b≤K (φ v):=by have:=q.kit.fit v;omega
  have A (v:κ):=(l v).1
  have B (v:κ):=(l v).2.1
  have m (v:κ):(C (φ v)).n≤K (φ v):=(le_add_right ..).via (r v)
  have P:=((WordIn.wc 2).mul q.kit.f).mul i
  have R:=q.kit.read q.kit.f (P.add q.kit.f) F (fun v=>by
    have:=L v;have:=g.half (φ v);unfold Rack.atP at *;omega) w
  have S:=q.kit.read q.kit.f (q.block.add (q.kit.f.mul i)) F (fun v=>by
    have:=Rack.last (l v).2.2;have:=r v;unfold Rack.atF at *;omega) w
  have R':=R.mul (q.kit.tools.power Y fun v=>le_of_add_right_le ((B v).via (m v)))
  have S':=S.mul (q.kit.tools.power X fun v=>le_of_add_right_le ((A v).via (m v)))
  exact u.branch (q.kit.xor R' S' (fun v=>mask_below (field_lt ..) ((B v).via (m v)))
    (fun v=>mask_below (field_lt ..) ((A v).via (m v)))) (.wc 0)

end Rig
end Label
end

section
namespace Label
open Path
theorem ad_r {x y:Op}(h:Commute x y)(z:Op):ad x (z*y)=ad x z*y:=by
  rw [ad,ad,Op.sub_mul,mul_assoc z y,←h.eq,mul_assoc x,mul_assoc z]
theorem ad_l {x y:Op}(h:Commute x y)(z:Op):ad x (y*z)=y*ad x z:=by
  rw [ad,ad,Op.mul_sub,←mul_assoc,h.eq,mul_assoc y,mul_assoc y]
structure Shuttle (m:Nat) where
  swap:Nat→Op
namespace Shuttle
def mix (p q:Nat):σ.K:=if q=p then 0 else ((Nat.cast q:σ.K)-Nat.cast p)⁻¹
variable {m:Nat}(s:Shuttle m)
def bank:=S s.swap m
def wave (p:Nat):=S (fun q=>mix p q • s.swap q) m
def bridge (p:Nat):=s.swap p*s.wave p
def weighted (p:Nat):=(Nat.cast p:σ.K) • s.bridge p
def couple (x y:Op):=x+(s.bank*ad x s.bank-(ad y (S s.bridge m)-ad x (S s.weighted m)))
theorem linear (x y:Nat→Op)(n:Nat):
 s.couple (S x n) (S y n)=S (fun i=>s.couple (x i) (y i)) n:=by
  unfold couple ad
  rw [S_mul x,S_lmul _ x,←S_sub,S_lmul,S_mul y,S_lmul _ y,←S_sub,S_mul x,S_lmul _ x,←S_sub,←S_sub,←S_sub,←S_add]
variable {X:Op}{t p:Nat}
theorem project (l:t<m)(out:∀q<m,t≠q→Commute X (s.swap q))(p:Nat):
 ad X (s.wave p)=mix p t • ad X (s.swap t):=by
  change jaw X X _=_
  rw [wave,jaw_sum,S_pick (k:=t) l,jaw_smul]
  · rfl
  intro j hj h
  rw [jaw_smul,jaw,(out j hj (Ne.symm h)).eq,diagonal]
  exact Op.point fun _ _=>mul_zero _
theorem singled (l:t<m)(out:∀q<m,t≠q→Commute X (s.swap q)):
 ad X s.bank=ad X (s.swap t):=by
  change jaw X X _=_
  rw [bank,jaw_sum,S_pick (k:=t) l]
  · rfl
  intro j hj h
  rw [jaw,(out j hj (Ne.symm h)).eq,diagonal]

theorem extract [Venue.Char0] (l:t<m)
    (e:s.swap t*s.swap t=1)(out:∀q<m,t≠q→Commute X (s.swap q)):
 s.couple X ((Nat.cast t:σ.K) • X)=s.swap t*X*s.swap t:=by
  have adj (u v:σ.K)(D:Op):ad (u • X) D-ad X (v • D)=(u-v) • ad X D:=by
    have k:ad (u • X) D=u • ad X D:=by
      rw [ad,Op.smul_mul,Op.mul_smul,ad];exact Op.point fun _ _=>(mminus ..).symm
    rw [k,show ad X (v • D)=v • ad X D from jaw_smul X X v D]
    refine Op.point fun f i=>?_
    change u*(ad X D f i)-v*(ad X D f i)=(u-v)*(ad X D f i)
    rw [sub_eq_add_neg u v,right_distrib,neg_mul,sub_eq_add_neg]
  have asSum (A:Op)(z:Nat→Op):ad A (S z m)=S (fun p=>ad A (z p)) m:=jaw_sum _ _ _ _
  rw [couple,s.singled l out,asSum,asSum,bank,S_mul,←S_sub,←S_sub,S_pick (k:=t) l]
  · rw [weighted,adj,diagonal,Op.zero_smul,sub_eq_add_neg _ 0,←zero_sub,diagonal,add_zero,
        ad,Op.mul_sub,←mul_assoc,←mul_assoc,e,one_mul,add_comm,minus_plus]
  intro p r h
  have nz:(Nat.cast t:σ.K)-Nat.cast p≠0:=fun g=>h (cast_inj.mp (subnull g)).symm
  rw [weighted,adj,bridge,ad_l (out p r h.symm),s.project l out,mix,ite_eq_right h.symm,
    Op.mul_smul,←Op.smul_mul_smul,mul_inv_cancel nz,Op.smul_one,diagonal]

open MixedLifts PathPaid
variable {ι:Type u}{mode:Bool}{cl:Paint}{r:Port}{bank:Bank r ι}{hdr:Ty}{head:ι→hdr.Cell}
 {N M P W F Y L:ι→Nat}{f g:ι→Op}{C:∀i,Shuttle (M i)}
theorem mix_paid [Venue.Char0] {b:Bench mode ι} (a:b.FreeWord P)(q:b.FreeWord M)
    (p:∀i,P i≤N i)(h:∀i,M i≤N i):b.Moves N sc fun i=>mix (P i) (M i):=by
  have r:=((q.sub a).add (a.sub q)).toMoves
  have d:=(q.numeralM.mono h).sub (a.numeralM.mono p)
  refine Can.testz (r.anyCost (V:=N)) (Can.zero.congr ?_) ?_
  · intro i
    have x:M i.val=P i.val:=by have:=i.2;omega
    exact (ite_eq_left x).symm
  have l (i:{i // M i-P i+(P i-M i)≠0}):M i.val≠P i.val:=by have:=i.2;omega
  exact ((d.reindex Subtype.val).inv fun i v=>l i (cast_inj.mp (subnull v))).congr fun i=>(ite_eq_right (l i)).symm

abbrev Series (mode:Bool)(cl:Paint)(bank:Bank r ι){hdr:Ty}(head:ι→hdr.Cell)
    (N M:ι→Nat)(U:ι→Nat→Op)(W:ι→Nat):Prop:=
  Executes mode cl (bank.comap (During.i (n:=M))) (fun t=>N t.i)
    (hdr:=Ty.p hdr Ty.w) (fun t=>(head t.i,t.j)) (fun t=>U t.i t.j) (fun t=>W t.i) 0

def meter (n m:Nat):=13*(m*(m*n))
abbrev Aux (mode:Bool)(cl:Paint)(bank:Bank r ι){hdr:Ty}(head:ι→hdr.Cell)
    (N M:ι→Nat)(f:ι→Op):Prop:=
  Executes mode cl bank N head f (fun i=>meter (N i) (M i)) 0

theorem compileWave [Venue.Char0] (size:Small bank.B N)
    (m:(antimix mode bank head).FreeWord M)(h:∀i,M i≤N i)(p:∀i,0<M i)
    (E:Series mode cl bank head N M (fun i=>(C i).swap) (fun i=>N i)):
    Series mode cl bank head N M (fun i=>(C i).wave) (fun i=>6*(M i*N i)):=by
  let b:=bank.comap (During.i (n:=M))
  let Y (i:During M):=M i.i
  let H (i:During M):=(head i.i,i.j)
  let U (i:During Y):During M:=⟨i.i.i,i.j,i.hj⟩
  have sz:Small b.B (fun i=>N i.i):=size.reindex During.i
  have g:(antimix mode b (s:=Ty.p hdr Ty.w) H).FreeWord Y:=m.transfer (FreeReads.scan (antimix mode bank head) M)
  let z:=b.comap (During.i (n:=Y))
  have V:Executes mode cl z (hdr:=Ty.p hdr Ty.w) (fun i=>N i.i.i) (fun i=>(head i.i.i,i.j))
      (fun i=>(C i.i.i).swap i.j) (fun i=>N i.i.i) 0:=
    Able.reindex E (fun i:During Y × JointSelector.Line=>(U i.1,i.2))
  have B:=V.header (hdr:=Ty.p (Ty.p hdr Ty.w) Ty.w) (head:=fun i=>(H i.i,i.j))
    (U:=fun _=>0) (Can.first.fst.pair Can.second)
  have x:=scanIndex m
  have w:=mix_paid (x.transfer (FreeReads.scan ((antimix mode bank head).scan M) Y)) (scanIndex g)
    (N:=fun i=>N i.i.i) (fun i=>(le_of_lt i.i.hj).via (h _)) (fun i=>(le_of_lt i.hj).via (h _))
  have a:=scale (sz.reindex During.i) B w
  have u:=dynamic_sum (F:=fun i j=>mix i.j j • (C i.i).swap j) (N:=fun i=>N i.i)
    (W:=fun i=>0+N i.i+N i.i+N i.i) (Z:=0) sz g a
  refine u.mono ?_ (fun _=>by simp)
  rintro ⟨i,_⟩
  have r:=le_mul_of_pos_left (N i.i) (p i.i)
  have q:=h i.i
  dsimp only [Y]
  rw [Nat.zero_add,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_one]
  omega

theorem compile [Venue.Char0] (size:Small bank.B N)
    (m:(antimix mode bank head).FreeWord M)(h:∀i,M i≤N i)(p:∀i,0<M i)
    (E:Series mode cl bank head N M (fun i=>(C i).swap) (fun i=>N i)):
   Aux mode cl bank head N M (fun i=>(C i).bank) ∧
   Aux mode cl bank head N M (fun i=>S (C i).bridge (M i)) ∧
   Aux mode cl bank head N M (fun i=>S (C i).weighted (M i)):=by
  have finish {D:ι→Nat→Op}
      (a:Series mode cl bank head N M D (fun i=>10*(M i*N i))):
      Aux mode cl bank head N M (fun i=>S (D i) (M i)):=by
    refine (dynamic_sum (F:=D) (W:=fun i=>10*(M i*N i)) (Z:=0) size m a).mono ?_ (fun _=>by simp)
    rintro ⟨i,_⟩
    have r:=le_mul_of_pos_left (N i) (p i)
    have s:=le_mul_of_pos_left (M i*N i) (p i)
    have q:=h i
    dsimp only [meter]
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm (M i) 10,Nat.mul_one]
    omega
  have sz:=size.reindex (During.i (n:=M))
  have V:=compileWave (C:=C) size m h p E
  have J:=Bare.chain E V
  have k:=(FreeWord.numeralM (scanIndex m)).mono (W':=fun i=>N i.i) (fun i=>(le_of_lt i.hj).via (h _))
  have D:=scale sz J k
  refine ⟨finish (D:=fun i=>(C i).swap) ?_,finish (D:=fun i=>(C i).bridge) ?_,
    finish (D:=fun i=>(C i).weighted) ?_⟩
  · exact E.mono (fun i=>by have:=le_mul_of_pos_left (N i.1.i) (p i.1.i);dsimp only;omega) (fun _=>le_refl _)
  · exact J.mono (fun i=>by have:=le_mul_of_pos_left (N i.1.i) (p i.1.i);dsimp only;omega) (fun _=>by simp)
  · exact D.mono (fun i=>by have:=le_mul_of_pos_left (N i.1.i) (p i.1.i);dsimp only;omega) (fun _=>by simp)

theorem group (x y:Op):
  s.bank*x*s.bank+x*(1+S s.weighted m)-(s.bank*s.bank+S s.weighted m)*x-ad y (S s.bridge m)
  =s.couple x y:=by
  have f (x u v z:Op):(z+(x+u))-v=x+(z-(v-u)):=by
    rw [sub_eq_add_neg z,oppminus,sub_eq_add_neg,←add_assoc z x u,add_comm z x,
      add_assoc x,add_assoc x,add_assoc z,sub_eq_add_neg u]
  rw [left_distrib x,mul_one,right_distrib _ _ x,spread,mul_assoc s.bank x,mul_assoc s.bank s.bank,
    ←Op.mul_sub,sub_eq_add_neg (x+_),add_assoc x,←sub_eq_add_neg,f]
  rfl
theorem couple_paid [Venue.Char0] (size:Small bank.B N)
    (m:(antimix mode bank head).FreeWord M)(h:∀i,M i≤N i)(p:∀i,0<M i)
    (E:Series mode cl bank head N M (fun i=>(C i).swap) (fun i=>N i))
    (x:Executes mode cl bank N head f W F)(y:Executes mode cl bank N head g W F):
   Executes mode cl bank N head (fun i=>(C i).couple (f i) (g i))
     (fun i=>5*W i+8*meter (N i) (M i)+8*N i) (fun i=>5*F i):=by
  obtain ⟨l,b,a⟩:=compile (C:=C) size m h p E
  have I:Executes mode cl bank N head (fun _=>1) 0 0:=Able.of_can Can.second
  have k:=plus size (Bare.chain (Bare.chain l x) l) (Bare.chain x (plus size I a))
  have w:=Bare.chain (plus size (Bare.chain l l) a) x
  have z:=PathPaid.diff size (Bare.chain y b) (Bare.chain b y)
  have val:=PathPaid.diff size (PathPaid.diff size k w) z
  have r i:=(C i).group (f i) (g i)
  rw [←funext r]
  exact val.mono (fun i=>by dsimp only;have z:(0:ι→Nat) i.1=0:=rfl;omega) (fun i=>by dsimp only;have z:(0:ι→Nat) i.1=0:=rfl;omega)
end Shuttle
end Label
end

section
namespace Label

open Slab
structure Dock (R:Rack) (w:Nat) where
  x:Nat→Nat
  y:Nat→Nat
  h:∀p,p<R.m→R.cap≤x p ∧ R.cap≤y p ∧ x p+R.b≤w ∧ y p+R.b≤w ∧
       (x p+R.b≤y p ∨ y p+R.b≤x p)
namespace Dock
open Nat (xor_lt_two_pow xor_assoc xor_comm)
variable {R:Rack}{w p q n:Nat}{z:Pin}(D:Dock R w)
def a (p t:Nat):=field R.b (R.atP p) t ^^^ field R.b (D.x p) t
def b (p t:Nat):=field R.b (R.atF p) t ^^^ (field R.b (D.x p) t ^^^ field R.b (D.y p) t)
def turn (p t:Nat):=update (R.atP p) (D.a p t)
 (update (R.atF p) (D.b p t) (update (D.x p) (D.a p t) (update (D.y p) (D.a p t^^^D.b p t) t)))
def μ (p t:Nat):=chi R.b (D.a p t) (field R.b (R.atP p+R.b) t)
def E (p:Nat):=ChargedChart.diag (D.μ p)*pull (D.turn p)
def showAt (p:Nat) (z:Pin):=if z.off=0 then R.dir z (D.x p) (D.y p) else 1

section
omit σ
theorem aL (p t:Nat):D.a p t<2^R.b:=xor_lt_two_pow (field_lt ..) (field_lt ..)
theorem bL (p t:Nat):D.b p t<2^R.b:=xor_lt_two_pow (field_lt ..) (xor_lt_two_pow (field_lt ..) (field_lt ..))
theorem geo (l:p<R.m):R.n≤R.atP p ∧ R.atP p+2*R.b≤R.atF p ∧ R.atF p+R.b≤R.cap ∧
 R.cap≤D.x p ∧ R.cap≤D.y p ∧ D.x p+R.b≤w ∧ D.y p+R.b≤w ∧
 (D.x p+R.b≤D.y p ∨ D.y p+R.b≤D.x p):=
 ⟨le_add_right ..,(Rack.first l).via (le_add_right ..),by have:=Rack.last l;omega,D.h p l⟩
theorem bits (l:p<R.m) (t:Nat):
 D.a p (D.turn p t)=D.a p t ∧ D.b p (D.turn p t)=D.b p t ∧
 field R.b (R.atP p+R.b) (D.turn p t)=field R.b (R.atP p+R.b) t ∧
 field R.b (R.atF p) (D.turn p t)=field R.b (D.x p) t^^^field R.b (D.y p) t:=by
 obtain ⟨_,g,u,v,s,_,_,q⟩:=D.geo l
 have i:=D.aL p t
 have j:=D.bL p t
 have k:=xor_lt_two_pow i j
 unfold a b
 simp (disch:=omega) only [turn,change_here i,change_here j,change_here k,change_other i,change_other j,change_other k]
 simp [a,b,xor_assoc,xor_comm,xlc,xcancel]
end
theorem square (l:p<R.m):D.E p*D.E p=1:=by
 refine Op.point fun x t=>?_
 obtain ⟨h,j,k,_⟩:=D.bits l t
 change D.μ p t*(D.μ p (D.turn p t)*x (D.turn p (D.turn p t)))=x t
 have q:D.μ p (D.turn p t)=D.μ p t:=by rw [μ,h,k];rfl
 rw [q,←mul_assoc,show D.μ p t*D.μ p t=1 from chi_unit ..,one_mul]
 apply congrArg
 rw [turn,h,j]
 simp [turn,update,xor_comm,xlc,xcancel]

theorem away {c d v:Nat}(l:p<R.m)
 (j:c+d≤R.atP p ∨ R.atP p+2*R.b≤c ∧ c+d≤R.atF p ∨ R.atF p+R.b≤c ∧ c+d≤R.cap ∨ w≤c)
 (h:v<2^d) (t:Nat):field d c (D.turn p t)=field d c t ∧
 D.turn p (update c v t)=update c v (D.turn p t) ∧ D.μ p (update c v t)=D.μ p t:=by
 obtain ⟨_,g,u,m,s,o,y,_⟩:=D.geo l
 have i:=D.aL p t;have k:=D.bL p t
 simp (disch:=omega) only [turn,change_other i,change_other k,change_other (xor_lt_two_pow i k)]
 simp (disch:=omega) only [μ,a,b,change_other h]
 simp only [update];ac0;decide
theorem below (l:p<R.m):Below w (D.E p):=by
 have T (n) (u:w≤n) (v t:Nat):=D.away l (Or.inr (Or.inr (Or.inr u))) (Nat.lt_two_pow_self (n:=v)) t
 refine (below_diag _ (fun n u v t=>(T n u v t).2.2)).mul
    (below_move (fun n u t=>?_) fun n u v t=>(T n u v t).2.1)
 obtain ⟨_,g,j,m,k,o,x,_⟩:=D.geo l
 have i:=D.aL p t;have h:=D.bL p t
 simp (disch:=omega) only [turn,change_high i,change_high h,change_high (xor_lt_two_pow i h)]
theorem thru (l:p<R.m) (x:Line) (t:Nat):
 H R.n 0 (D.E p x) t=D.μ p t*H R.n 0 x (D.turn p t):=by
 rw [H_delta,H_delta,S_lmul]
 refine S_congr fun v h=>?_
 obtain ⟨a,b,c⟩:=D.away l (Or.inl (by have:=(D.geo l).1;omega:0+R.n≤R.atP p)) h t
 rw [E,Op.mul_apply,ChargedChart.diag_apply,a,c]
 change _*(D.μ p t*x (D.turn p (update 0 v t)))=_
 rw [b];ac0

theorem push (l:p<R.m){v:Nat}(u:v<2^R.b) (t:Nat):
 let r:=update (D.x p) v (update (D.y p) v t)
 D.turn p r=update (R.atP p) v (D.turn p t) ∧
 D.μ p r=D.μ p t*chi R.b v (field R.b (R.atP p+R.b) t):=by
 obtain ⟨_,g,i,m,k,_,_,j⟩:=D.geo l
 intro r
 have x:D.a p r=D.a p t^^^v:=by
   simp (disch:=omega) only [r,a,change_here u,change_other u,xor_assoc]
 have y:D.b p r=D.b p t:=by
   simp (disch:=omega) [r,b,change_here u,change_other u,xor_assoc,xor_comm,xlc,xcancel]
 constructor
 · rw [turn,x,y,←change_join,←change_join,show D.a p t^^^v^^^D.b p t=(D.a p t^^^D.b p t)^^^v by ac0,←change_join]
   simp [turn,r,update,xor_assoc,xor_comm,xlc,xcancel]
 rw [μ,x,μ,chi_swap,chi_xor,chi_swap,chi_swap _ _ v]
 simp (disch:=omega) only [r,change_other u]

include σ in
theorem low (l:p<R.m){j:Nat}(a:j+R.b≤R.n) (t:Nat):
 field R.b j (D.turn p t)=field R.b j t:=
 (D.away l (Or.inl (a.via (D.geo l).1)) (two_pow_pos _) t).1
variable [Venue.Char0]
theorem send (l:p<R.m) (k:R.safe z) (r:z.p=p):D.E p*R.placed z=D.showAt p z*D.E p:=by
 subst p
 unfold showAt;split
 · rename_i h
   refine H_compare R.n fun x=>funext fun t=>?_
   obtain ⟨a,b⟩:=D.push l (field_lt R.b z.y t) t
   obtain ⟨_,_,d,y⟩:=D.bits l t
   rw [Op.mul_apply,D.thru l,Rack.fired k h,D.low l k.1,D.low l k.2.1,d,y,
     Op.mul_apply,R.readDir,D.thru l,Rack.light,Rack.shift,b,a]
   ac0
 rw [Rack.placed,Rack.quiet R (by assumption),mul_one,Rack.tile,K_square,mul_one,one_mul]

theorem other (l:p<R.m) (k:R.safe z) (r:p≠z.p):Commute (D.E p) (R.placed z):=by
 by_cases h:z.off=0
 · refine H_compare R.n fun x=>funext fun t=>?_
   have P {o v:Nat}(h:o≤R.b)(s:v<2^R.b):=D.away l (c:=R.atP z.p+o)
    (by have j:=Rack.first k.2.2;have:=Rack.disjoint r (2*R.b) R.n
        simp only [Rack.atP,Rack.atF] at j ⊢;omega) s t
   obtain ⟨_,x',y⟩:=P (Nat.zero_le _) (field_lt R.b z.y t)
   simp only [Nat.add_zero] at x' y
   have e:=(D.away l (c:=R.atF z.p) (d:=R.b) ((Rack.disjoint r R.b (R.n+R.block)).elim
    (fun g=>.inr (.inl ⟨(Rack.first l).via (le_add_right ..),g⟩))
    (fun g=>.inr (.inr (.inl ⟨g,Rack.last k.2.2⟩)))) (two_pow_pos _) t).1
   have f:=(P (le_refl _) (two_pow_pos _)).1
   rw [Op.mul_apply,D.thru l,Rack.fired k h,D.low l k.1,D.low l k.2.1,e,f,Op.mul_apply,
        Rack.fired k h,D.thru l,x',y]
   ac0
 rw [Rack.placed,Rack.quiet R h,mul_one,Rack.tile,K_square]
 exact Commute.one_right _
end Dock

open MixedLifts PathPaid
set_option maxHeartbeats 520000 in
theorem Dock.paid {ι:Type u}{mode:Bool}{cl:Paint}{r:Port}{bank:Bank r ι}{hdr:Ty}{head:ι→hdr.Cell}
  {K W:ι→Nat}{R:ι→Rack} {D:∀i,Dock (R i) (W i)}
  (g:Rig (antimix mode bank head) K R) (l:∀i,W i≤K i)
  (u:((antimix mode bank head).scan (fun i=>(R i).m)).FreeWord (fun d=>(D d.i).x d.j))
  (v:((antimix mode bank head).scan (fun i=>(R i).m)).FreeWord (fun d=>(D d.i).y d.j)):
  Shuttle.Series mode cl bank head (fun i=>2^K i) (fun i=>(R i).m)
    (fun i=>(D i).E) (fun i=>2^K i):=by
  let F:=FreeReads.scan (antimix mode bank head) (fun i=>(R i).m)
  let t:=bank.comap (During.i (n:=fun i=>(R i).m))
  have q:Rig (antimix mode t (s:=Ty.p hdr Ty.w) (fun i=>(head i.i,i.j))) (fun i=>K i.i)
      (fun i=>R i.i):=g.lift F
  let d:=((WordIn.wc 2).mul q.kit.f).mul (scanIndex g.m)
  obtain ⟨E,y⟩:=q.kit.walk
  let s:=q.kit.link E
  let I:=During (fun i=>(R i).m)
  let J:=During (fun i:I=>2^K i.i)
  let b:=(antimix mode t (s:=Ty.p hdr Ty.w) (fun i=>(head i.i,i.j))).scan (fun i=>2^K i.i)
  let H (j:J):=K j.i.i
  let n (j:J):=(R j.i.i).b
  have z (j:J):n j≤H j:=(le_mul_of_pos_left _ (by decide:0<4)).via (s.fit j)
  let G (w x:J→Nat):=b.FreeWord x ∧ ∀j,x j<2^w j
  have A {p:J→Nat}(a:b.FreeWord p) (h:∀j,p j+n j≤H j):G n (fun i=>field (n i) (p i) i.j):=
    ⟨s.read s.f a z (fun j=>le_of_add_right_le (h j)) y,fun _=>field_lt ..⟩
  have X {x y:J→Nat}(a:G n x) (c:G n y):G n (fun i=>x i^^^y i):=
    ⟨s.xor a.1 c.1 (fun i=>lt_of_lt_of_le (a.2 i) (pow_le_pow_right (by decide) (z i)))
      (fun i=>lt_of_lt_of_le (c.2 i) (pow_le_pow_right (by decide) (z i))),
     fun i=>Nat.xor_lt_two_pow (a.2 i) (c.2 i)⟩
  have U {p x v:J→Nat}(a:b.FreeWord p) (h:∀j,p j+n j≤H j) (d:G n v) (t:G H x):
    G H (fun i=>update (p i) (v i) (x i)):=
   ⟨s.xor t.1 (d.1.mul (s.tools.power a fun i=>le_of_add_right_le (h i))) t.2
      (fun i=>mask_below (d.2 i) (h i)),fun i=>change_lt (t.2 i) (d.2 i) (h i)⟩
  have f (j:J):=(D j.i.i).geo j.i.hj
  let a:=(q.n.add d).transfer E
  let c:=((q.n.add q.block).add (q.kit.f.mul (scanIndex g.m))).transfer E
  let x:=u.transfer E
  let k:=v.transfer E
  have Y:∀j:J,(D j.i.i).y j.i.j+n j≤H j:=fun j=>(f j).2.2.2.2.2.2.1.via (l _)
  have B:∀j:J,(R j.i.i).atF j.i.j+n j≤H j:=fun j=>(f j).2.2.1.via ((f j).2.2.2.2.1.via (le_of_add_right_le (Y j)))
  have P:∀j:J,(R j.i.i).atP j.i.j+n j≤H j:=fun j=>by have:=(f j).2.1;have:=B j;unfold n at *;omega
  have L:∀j:J,(D j.i.i).x j.i.j+n j≤H j:=fun j=>(f j).2.2.2.2.2.1.via (l _)
  have i:=X (A a P) (A x L)
  have j:=X (A c B) (X (A x L) (A k Y))
  have r:=A (p:=fun j=>(R j.i.i).atP j.i.j+n j) (a.add s.f) (fun j=>by have:=(f j).2.1;have:=B j;unfold n at *;omega)
  have m:=s.chiNow i.1 r.1 s.f i.2 r.2 z
  have h:=U a P i (U c B j (U x L i (U k Y (X i j) ⟨y,During.hj⟩)))
  refine (Turn.toE (bank:=t) (head:=fun i:I=>(head i.i,i.j)) (hdr:=Ty.p hdr Ty.w)
    (A:=fun i:I=>(D i.i).E i.j) (cl:=cl) q.kit.hw ?_)
  exact Turn.route (pos:=fun i:I=>(D i.i).turn i.j) (gain:=fun i:I=>(D i.i).μ i.j)
    (h.1.toMoves.pair m) fun i j u=>h.2 ⟨i,j,u⟩
end Label
end

section
namespace Label

namespace Resolver
open Motion Path
open ChargedChart (diag)
variable {e b c n r i j:Nat}{x y:Op}
structure Loom where
  R:Rack
  w:Nat
  e:Nat
  t:Nat
  q:Nat
  Z:Nat
  doc:Dock R w
  B:Nat→Op
  room:R.cap≤w
  top:w≤e
  qpos:0<q
  m:R.m=t*q
  cutoff:∀p,p<R.m→Below e (B p)
  free:∀p,p<R.m→∀X,Below w X→Commute X (B p)
namespace Loom
open DigitArith
variable (s:Loom)
def shuttle:Shuttle s.R.m:=⟨s.doc.E⟩
variable {s} {p a:Nat} {v:Pin}

variable [Venue.Char0]

variable (s) (Z:Nat→Nat→Pin) (L:Nat→Gains)
end Loom
theorem wrapSteer (K X:Op)(h:Commute K X)(g:Op):
 Scheme.steer K (g*X)=Scheme.steer K g*X:=by
  change g*X-(2:σ.K)⁻¹ • ad K (ad K (g*X))=_
  rw [ad_r h,ad_r h,Scheme.steer,Op.sub_mul,Op.smul_mul];rfl

namespace Loom
variable {s:Loom}{p:Nat}

theorem whirl (g:p<s.R.m)(x:Op):s.R.whorl (x*s.B p)=s.R.whorl x*s.B p:=by
  have a:Commute s.R.base (s.B p):=Commute.sum_left _ _ _ fun _ h=>s.free p g _
    (below_K ((Rack.first h).via ((show s.R.n+s.R.block≤s.R.cap from Nat.add_le_add_left (le_add_right ..) _).via s.room)))
  exact wrapSteer _ _ a x
variable (s:Loom)

variable {s}
end Loom

end Resolver
end Label
end

section
namespace Label

namespace Resolver
open Motion PathPaid MixedLifts
structure Digit where
 width:Nat
 atBit:Nat
 src:Nat
 dst:Nat
 low:src<2^width
 high:dst<2^width
namespace Digit
variable (d:Digit)
def gate:=upper d.atBit (fun t=>if t%2^d.width=d.dst then 1 else 0) (fun _=>d.src ^^^ d.dst)
theorem below {k:Nat}(l:d.atBit+d.width≤k):Below k d.gate:=by
  have p:=Nat.xor_lt_two_pow d.low d.high
  refine (below_diag _ ?_).mul (below_move (fun _ h _=>change_high p (l.via h) _) (fun _ _ _ _=>change_commute ..))
  intro m h v t
  change (if field d.width d.atBit (update m v t)=d.dst then (1:σ.K) else 0)=_
  rw [low_field _ (l.via h)];rfl
theorem free {k:Nat}(h:k≤d.atBit)(x:Op)(l:Below k x):Commute x d.gate:=l _ h _ _

variable {ι:Type u}{mode:Bool}{cl:Paint}{r:Port}{bank:Bank r ι}{hdr:Ty}{head:ι→hdr.Cell}
 {K M F:ι→Nat}{D:ι→Nat→Digit}
end Digit
end Resolver
end Label
end

end Pro8
end
end
end
end
end
