prelude
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.Nat.Sqrt.Basic

namespace Native2Sqrt

private theorem iter_bounds (n g:Nat) (hi:n<(g+1)*(g+1)) :
    Nat.sqrt.iter n g * Nat.sqrt.iter n g≤n ∧ n<(Nat.sqrt.iter n g+1)*(Nat.sqrt.iter n g+1) := by
  unfold Nat.sqrt.iter
  dsimp only
  split
  next h=>
    refine iter_bounds n _ ?_
    let k:=(g+n/g)/2+1
    change n<k*k
    let d:=g-k
    have e:g=k+d:=by dsimp [d,k];omega
    have q:n/g+1≤k-d:=by dsimp [d,k];omega
    refine Nat.lt_of_lt_of_le (Nat.lt_mul_div_succ n (Nat.zero_lt_of_lt h))
      (Nat.le_trans (Nat.mul_le_mul_left g q) ?_)
    rw [e,←Nat.mul_self_sub_mul_self_eq]
    exact Nat.sub_le _ _
  next h=>exact ⟨Nat.mul_le_of_le_div _ _ _ (by omega),hi⟩
termination_by g
decreasing_by assumption

private theorem bounds (n:Nat):n.sqrt*n.sqrt≤n ∧ n<(n.sqrt+1)*(n.sqrt+1):=by
  rw [Nat.sqrt]
  split
  · rcases (show n=0 ∨ n=1 by omega) with rfl|rfl <;> decide
  · apply iter_bounds
    simp only [Nat.shiftLeft_eq,Nat.one_mul]
    refine Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=n)) (Nat.le_trans ?_
      (Nat.mul_self_le_mul_self (Nat.le_succ _)))
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide : 0<2) (by omega)

theorem sqrt_le (n:Nat):n.sqrt*n.sqrt≤n := (bounds n).1
theorem lt_succ_sqrt (n:Nat):n<Nat.succ n.sqrt*Nat.succ n.sqrt := (bounds n).2
end Native2Sqrt

open Nat (add_le_add div_eq_of_lt le_add_left le_add_right le_max_left le_of_eq le_of_lt
  le_of_lt_succ le_refl le_succ le_trans lt_of_le_of_lt lt_of_lt_of_le lt_succ_of_lt lt_succ_self
  max_le_of_le_of_le mod_add_div mod_eq_of_lt mul_le_mul mul_le_mul_left mul_le_mul_right
  pow_le_pow_right succ_mul succ_pos two_pow_pos xor_assoc xor_div_two_pow xor_mod_two_pow
  xor_zero zero_le)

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
theorem xor_one (x : Nat) : x ^^^ 1 = 1-x%2 + 2*(x/2) := by
  have he := mod_add_div (x ^^^ 1) (2^1)
  rw [xor_mod_two_pow,xor_div_two_pow,Nat.pow_one,
    show 1%2=1 by decide,show 1/2=0 by decide,xor_zero] at he
  have hb : x%2=0 ∨ x%2=1 := Nat.mod_two_eq_zero_or_one _
  rcases hb with h|h <;> rw [h] at he ⊢ <;> exact he.symm

def changed (x p : Nat) := x%p + p*(1-x/p%2 + 2*(x/p/2))

theorem changed_eq (x j : Nat) : changed x (2^j) = flip x j := by
  have h := mod_add_div (x ^^^ 2^j) (2^j)
  rw [xor_mod_two_pow,xor_div_two_pow,Nat.mod_self,
    Nat.div_self (Nat.pow_pos (by decide)),xor_zero,xor_one] at h
  exact h
def directFee (n : Nat) := (n+1)*2^n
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
theorem ext_look {a b : Tape α} (hlen : a.len = b.len) (z : α) (h : ∀ i, i<a.len → a.look i z = b.look i z) : a=b := by
  obtain ⟨n, f⟩ := a; obtain ⟨n', g⟩ := b
  obtain rfl : n = n' := hlen
  apply congrArg (Tape.mk n); funext j; simpa only [Tape.look,dite_eq_left j.2] using h j j.2
theorem look_tab (n : Nat) (f : Nat → α) (i z) : (tab n f).look i z = if i<n then f i else z := by
  by_cases h : i < n <;> simp [look, tab, h]
@[simp] theorem len_sow (n c : Nat) (z : α) (f : Nat → Nat × α) : (sow n c z f).len = n := by
  induction c with
  | zero => rfl
  | succ c ih => exact ih
theorem sow_look_written {n k i j : Nat} {z out : α} {f : Nat → Nat × α}
    (hin : i<n) (hj : j<k) (hf : (f j).1 = i)
    (hlast : ∀ s, j<s → s<k → (f s).1 ≠ i) :
    (sow n k z f).look i out = (f j).2 := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero _ hj)
  | succ k ih =>
    show ((sow n k z f).set (f k).1 (f k).2).look i out = _
    rcases Nat.lt_or_eq_of_le (le_of_lt_succ hj) with hj | rfl
    · rw [← ih hj fun s h1 hs => hlast s h1 (lt_succ_of_lt hs)]; simp [look, set, (hlast k hj (lt_succ_self _)).symm]
    · simp [look, set, hf, hin]
theorem sow_tab (n : Nat) (z : α) (v : Nat → α) : sow n n z (fun i => (i, v i)) = tab n v :=
  ext_look (len_sow ..) z fun i hi => by
    rw [len_sow] at hi
    rw [look_tab, ite_eq_left hi, sow_look_written hi hi rfl fun s h1 _ => (Nat.ne_of_lt h1).symm]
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
def Small {ι : Type u} (B F : ι → Nat) : Prop := ∃ d : Nat, ∀ i, F i ≤ (B i+2)^d
namespace Small
variable {ι : Type u} {κ : Type v} {B C F G : ι → Nat}
theorem const (B : ι → Nat) (n : Nat) : Small B (fun _ => n) := ⟨n, fun i => le_of_lt (Nat.lt_pow_self (le_add_left 2 (B i)))⟩
theorem self (B : ι → Nat) : Small B B := ⟨1, fun i => by rw [Nat.pow_one]; exact le_add_right ..⟩
theorem poly (B : ι → Nat) (d : Nat) : Small B (fun i => (B i+2)^d) := ⟨d, fun _ => (le_refl _)⟩
theorem reindex (h : Small B F) (f : κ → ι) : Small (fun j => B (f j)) (fun j => F (f j)) :=
  let ⟨d, h⟩ := h; ⟨d, fun j => h (f j)⟩
theorem mono (h : Small B F) (hh : ∀ i, G i ≤ F i) : Small B G :=
  let ⟨d, h⟩ := h; ⟨d, fun i => le_trans (hh i) (h i)⟩
theorem mul (h : Small B F) (g : Small B G) : Small B (fun i => F i * G i) :=
  let ⟨d, h⟩ := h; let ⟨e, g⟩ := g; ⟨d+e, fun i => by rw [Nat.pow_add]; exact mul_le_mul (h i) (g i)⟩
theorem pow_mono_degree (b : Nat) {d e : Nat} (h : d ≤ e) : (b+2)^d ≤ (b+2)^e := pow_le_pow_right (succ_pos _) h
theorem max (h : Small B F) (g : Small B G) : Small B (fun i => Max.max (F i) (G i)) :=
  let ⟨d, h⟩ := h; let ⟨e, g⟩ := g
  ⟨d+e, fun i => max_le_of_le_of_le (le_trans (h i) (pow_mono_degree _ (le_add_right _ _)))
    (le_trans (g i) (pow_mono_degree _ (le_add_left _ _)))⟩
theorem add (h : Small B F) (g : Small B G) : Small B (fun i => F i + G i) :=
  ((h.max g).mul (const B 2)).mono fun i => by
    rw [Nat.mul_two];exact add_le_add (le_max_left ..) (Nat.le_max_right ..)
theorem pow (h : Small B F) (n : Nat) : Small B (fun i => (F i)^n) :=
  let ⟨d, h⟩ := h; ⟨d*n, fun i => by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (h i) n⟩
theorem trans (h : Small B F) (g : Small C B) : Small C F :=
  let ⟨d, h⟩ := h; ((g.add (const C 2)).pow d).mono h
end Small
def Dom {ι : Type u} (W F : ι → Nat) : Prop :=
  ∃ C : Nat, ∀ i, F i+1 ≤ C*(W i+1)
namespace Dom
variable {ι : Type u} {W F G : ι → Nat}
theorem of_le (h : ∀ i, F i ≤ W i) : Dom W F := ⟨1, fun i => by rw [Nat.one_mul];exact Nat.succ_le_succ (h i)⟩
theorem self (W : ι → Nat) : Dom W W := of_le fun _ => (le_refl _)
theorem const (W : ι → Nat) (n : Nat) : Dom W (fun _ => n) := ⟨n+1, fun i => by rw [Nat.mul_succ];exact le_add_left _ _⟩
theorem add (a : Dom W F) (b : Dom W G) : Dom W (fun i => F i + G i) := by
  obtain ⟨C, a⟩ := a; obtain ⟨D, b⟩ := b
  exact ⟨C+D, fun i => by rw [Nat.add_mul,Nat.add_assoc]; exact add_le_add (Nat.le_of_succ_le (a i)) (b i)⟩
theorem trans (a : Dom W F) (b : Dom F G) : Dom W G := by
  obtain ⟨C, a⟩ := a; obtain ⟨D, b⟩ := b
  exact ⟨D*C, fun i => le_trans (b i) (by rw [Nat.mul_assoc]; exact mul_le_mul (le_refl _) (a i))⟩
theorem two (W : ι → Nat) : Dom W (fun i => W i + W i) := (self W).add (self W)
end Dom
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
def Bank.cap (b : Bank r ι) (d : Nat) (i : ι) : Nat :=
  max ((b.B i+2)^d) (b.ext i)
def Bank.closed {ι : Type U} (B : ι → Nat) : Bank none ι := ⟨B, fun _ => 0, fun _ => ()⟩
def Bank.comap {ι : Type U} {κ : Type V} (b : Bank r ι) (f : κ → ι) : Bank r κ :=
  ⟨fun i => b.B (f i), fun i => b.ext (f i), fun i => b.use (f i)⟩
def Able {r} {ι : Type U} (m : Bool) (b : Bank r ι) (s t)
    (x : ι → Cell s) (y : ι → Cell t) (W Z : ι → Nat) : Prop :=
  ∃ (f : Code m r s t) (C d : Nat), ∀ i,
    (f.eval (b.use i) (x i)).OK (y i) (C*(W i+1)+Z i) (b.cap d i)
def Can {ι : Type U} (m : Bool) (B : ι → Nat) (s t)
    (x : ι → Cell s) (y : ι → Cell t) (W : ι → Nat) (graded:Bool:=false) : Prop :=
  match graded with
  | false => Able m (Bank.closed B) s t x y W (fun _=>0)
  | true => ∃d:Nat,Able m (Bank.closed B) s t x y (fun i=>(W i+2)^d) (fun _=>0)
theorem Bank.cm (b : Bank r ι) {d e} (h : d ≤ e) (i : ι) : b.cap d i ≤ b.cap e i :=
  max_le_of_le_of_le (le_trans (pow_le_pow_right (succ_pos _) h) (le_max_left _ _)) (Nat.le_max_right _ _)
theorem Bill.OK.up {γ} {c : Bill γ} {v : γ} {w d e} {b : Bank r ι} {i} (h : c.OK v w (b.cap d i))
    (hd : d ≤ e := by omega) : c.OK v w (b.cap e i) := h.mono (le_refl _) (b.cm hd i)
theorem Bank.le {b : Bank r ι} {i c d e} (h : c ≤ (b.B i+2)^d) (hd : d ≤ e := by omega) : c ≤ b.cap e i :=
  le_trans (le_trans h (pow_le_pow_right (succ_pos _) hd)) (le_max_left _ _)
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
theorem sub (h : Small B P) : Small B (fun i => P i-Q i) := h.mono fun _ => Nat.sub_le _ _
theorem div (h : Small B P) : Small B (fun i => P i/Q i) := h.mono fun _ => Nat.div_le_self _ _
theorem mod (h : Small B P) : Small B (fun i => P i%Q i) := h.mono fun _ => Nat.mod_le _ _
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
  ⟨fun i => b.size (f i), b.tray, fun i => b.env (f i)⟩
def extend (b : Bench m ι) (t : Ty) (x : ι→Cell t) : Bench m ι :=
  ⟨b.size,p b.tray t,fun i => (b.env i,x i)⟩
def onlyWhere (b : Bench m ι) (P : ι→Prop) : Bench m {i // P i} :=
  b.along Subtype.val
def scan (b : Bench m ι) (n : ι→Nat) : Bench m (During n) :=
  (b.along During.i).extend w During.j
def climbs (b : Bench m ι) (n : ι→Nat) (t : Ty) (x : ι → Nat → Cell t) :
    Bench m (During n) :=
  (b.along During.i).extend (p w t) fun d => (d.j,x d.i d.j)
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

theorem join_lt (_h : Splits r (l+1)) {a b} (ha : a < extent r l) (hb : b < r l) :
    a*r l+b < extent r (l+1) := DigitArith.lt_join ha hb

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
  induction k with
  | zero => exact (look_tab n (fun _ => z) i out).trans (ite_eq_left hi)
  | succ k ih =>
    have e := ih (fun j hj => h j (lt_succ_of_lt hj))
    show ((sow n k z f).set (f k).1 (f k).2).look i out = z
    apply Eq.trans _ e
    simp [look,set,Ne.symm (h k (lt_succ_self _))]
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
structure AxisCtx (b : Bench m ι) (l : ι→Nat) (r : ι→Axes) : Prop where
  high : b.FreeWord l
  good : ∀ i,Splits (r i) (l i)
  span : Small b.size fun i => extent (r i) (l i)
  part : (b.scan l).FreeWord fun d => r d.i d.j
abbrev axisSteps {ι : Type _} (l : ι→Nat) (r : ι→Axes) (d : During l) :=
  extent (r d.i) (d.j+1)
abbrev AxisStep (l : ι→Nat) (r : ι→Axes) := During (axisSteps l r)
namespace AxisStep
variable {l : ι→Nat} {r : ι→Axes}
def stepHigh (d : AxisStep l r) := d.j/r d.i.i d.i.j
def stepLow (d : AxisStep l r) := d.j%r d.i.i d.i.j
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

theorem Repeated.next [d : Scalar] [Repeated] (z : d.A) (n : Nat) :
    power z (n+1)=d.mul (power z n) z := by rw [parts,unit]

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
theorem at_ {j : ι→Nat} (h : c.LineComputes F) (hj : c.PolyWord j) : c.Computes sc fun k => F k (j k) := h _ c id j ⟨Can.id, Small.self _⟩ hj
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
theorem width_pow (d : Nat) : Wd d = 2^(d+3) := by
  rw [Wd,Nat.pow_add,Nat.mul_comm]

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
