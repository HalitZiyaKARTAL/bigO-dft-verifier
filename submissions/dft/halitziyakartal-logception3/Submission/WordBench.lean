prelude
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.Nat.Sqrt.Lemmas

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

/-- A uniform degree for the entire input family. -/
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

/-- One rate pays the work and setup on every input. -/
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
/-- Resource assumptions and the actual handler for each input. -/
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

/-- A single program, work rate and degree must cover all inputs.
    The rate pays for setup and ordinary work. Extra work is charged once. -/
inductive Able (m : Bool) (b : Bank r ι) (s t : Ty)
    (x : ι → Cell s) (y : ι → Cell t) (W Z : ι → Nat) : Prop where
  | certify (prog : Code m r s t) (C d : Nat)
      (ok : ∀ i, (prog.eval (b.use i) (x i)).OK (y i)
        (C * (W i + 1) + Z i) (b.cap d i))

/-- In graded mode one exponent applies to the entire family of work budgets. -/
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
/-- Contracting binary operations inherit the degree of their left input. -/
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

/-- Reuse the outer environment at each iteration and append its local data. -/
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

