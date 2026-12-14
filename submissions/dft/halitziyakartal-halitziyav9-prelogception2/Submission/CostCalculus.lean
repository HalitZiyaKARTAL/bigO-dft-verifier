import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.SuccPred
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Submission.RAM

section
set_option linter.all false

namespace OAI.PowerSaving.Tape
variable {α : Type*}
@[simp] theorem look_of_lt (v : Tape α) (z : α) {i} (h : i < v.len) :
    v.look i z = v.pos ⟨i,h⟩ := by simp [look, h]

end OAI.PowerSaving.Tape

section

namespace OAI.PowerSaving.DigitArith

theorem div_join {a b n : Nat} (hb : b < n) : (a * n + b) / n = a := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hb
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, Nat.zero_add]

theorem mod_join {a b n : Nat} (hb : b < n) : (a * n + b) % n = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem lt_join {a b m n : Nat} (h : a < m) (g : b < n) : a * n + b < m * n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left g _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h)




end OAI.PowerSaving.DigitArith

end

section
namespace OAI.PowerSaving
open Finset
structure Layout (α : Type*) where
  n : ℕ
  loc : α → ℕ
  bd : ∀ i, loc i < n
  inj : Function.Injective loc
  onto : ∀ j : Fin n, ∃ i, loc i = j.val
namespace Layout
variable {α β μ : Type*}
noncomputable def atFin (L : Layout α) (j : Fin L.n) : α := Classical.choose (L.onto j)
@[simp] lemma loc_atFin (L : Layout α) (j : Fin L.n) : L.loc (L.atFin j) = j.val := Classical.choose_spec (L.onto j)
def toIx (L : Layout α) (i : α) : Fin L.n := ⟨L.loc i,L.bd i⟩
noncomputable def index (L : Layout α) : α ≃ Fin L.n :=
  ⟨L.toIx,L.atFin,fun _ => L.inj (L.loc_atFin _),fun j => Fin.ext (L.loc_atFin j)⟩
noncomputable def tape (L : Layout α) (x : α → μ) : Tape μ :=
  ⟨L.n, fun j => x (L.atFin j)⟩
@[simp] lemma read (L : Layout α) (x : α → μ) (i : α) (z : μ) : (L.tape x).look (L.loc i) z = x i := by
  rw [Tape.look_of_lt (L.tape x) z (L.bd i)]; exact congrArg x (L.inj (L.loc_atFin _))
def std (n : ℕ) : Layout (Fin n) :=
  ⟨n,Fin.val, Fin.isLt, fun _ _ => Fin.ext, fun j => ⟨j, rfl⟩⟩
def ofEquiv {n : ℕ} (address : α → ℕ) (cert : ∃ e : α ≃ Fin n, ∀ i, address i = e i) : Layout α where
  n := n
  loc := address
  bd i := cert.elim fun e h => (h i).trans_lt (e i).2
  inj i j eq := cert.elim fun e h => e.injective (Fin.ext ((h i).symm.trans (eq.trans (h j))))
  onto j := cert.elim fun e h => ⟨e.symm j, (h _).trans (congrArg Fin.val (e.apply_symm_apply j))⟩
def comap (L : Layout α) (f : β ≃ α) : Layout β :=
  ofEquiv (L.loc ∘ f) ⟨f.trans L.index, fun _ => rfl⟩
def pair (X : Layout α) (Y : Layout β) : Layout (α × β) :=
  ofEquiv (fun i => X.loc i.1 * Y.n + Y.loc i.2) ⟨(X.index.prodCongr Y.index).trans finProdFinEquiv,
    fun i => by change _ = Y.loc i.2 + Y.n * X.loc i.1; ac_rfl⟩
@[simp] lemma pair_len (X : Layout α) (Y : Layout β) : (X.pair Y).n = X.n * Y.n := rfl
lemma pair_div (X : Layout α) (Y : Layout β) (i) : (X.pair Y).loc i / Y.n = X.loc i.1 := DigitArith.div_join (Y.bd _)
lemma pair_mod (X : Layout α) (Y : Layout β) (i) : (X.pair Y).loc i % Y.n = Y.loc i.2 := DigitArith.mod_join (Y.bd _)
def permFn (e : α ≃ β) (μ : Type*) : (α → μ) ≃ (β → μ) := e.arrowCongr (.refl μ)
lemma vec_code (X : Layout α) (k : ℕ) (x : Fin k → α) :
    ∑ i, X.loc (x i)*X.n^i.val = finFunctionFinEquiv (fun i => X.toIx (x i)) := by
  rw [finFunctionFinEquiv_apply]; try rfl
def vecFin (X : Layout α) (k : ℕ) : Layout (Fin k → α) :=
  ofEquiv (fun x => ∑ i, X.loc (x i) * X.n ^ i.val)
    ⟨((Equiv.refl (Fin k)).arrowCongr X.index).trans finFunctionFinEquiv, vec_code X k⟩
noncomputable def digits (J : Layout β) (X : Layout α) : Layout (β → α) :=
  (vecFin X J.n).comap (permFn J.index α)
lemma digits_entry (J : Layout β) (X : Layout α) (x : β→α) (j : β) : (digits J X).loc x / X.n^(J.loc j) % X.n=X.loc (x j) := by
  have h := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv fun i => X.toIx (x (J.index.symm i))) (J.index j)
  rw [Equiv.symm_apply_apply, ← vec_code] at h
  exact h.symm.trans (congrArg X.loc (congrArg x (J.index.symm_apply_apply j)))
end Layout
end OAI.PowerSaving
end


end

section
set_option linter.all false

section
namespace OAI
namespace PowerSaving
universe u v U V Z
variable {α β : Type*}
namespace Tape
lemma ext_look {a b : Tape α} (hlen : a.len = b.len) (z : α) (h : ∀ i, i<a.len → a.look i z = b.look i z) : a=b := by
  obtain ⟨n, f⟩ := a; obtain ⟨n', g⟩ := b
  obtain rfl : n = n' := hlen
  congr 1; funext j; simpa [Tape.look] using h j j.2
lemma look_tab (n : ℕ) (f : ℕ → α) (i z) : (tab n f).look i z = if i<n then f i else z := by
  by_cases h : i < n <;> simp [look, tab, h]
@[simp] lemma len_sow (n c : ℕ) (z : α) (f : ℕ → ℕ × α) : (sow n c z f).len = n := by
  induction c with
  | zero => rfl
  | succ c ih => exact ih
theorem sow_look_written {n k i j : ℕ} {z out : α} {f : ℕ → ℕ × α}
    (hin : i<n) (hj : j<k) (hf : (f j).1 = i)
    (hlast : ∀ s, j<s → s<k → (f s).1 ≠ i) :
    (sow n k z f).look i out = (f j).2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    show ((sow n k z f).set (f k).1 (f k).2).look i out = _
    rcases (by omega : j < k ∨ j = k) with hj | rfl
    · rw [← ih hj fun s h1 _ => hlast s h1 (by omega)]; simp [look, set, (hlast k hj (by omega)).symm]
    · simp [look, set, hf, hin]
lemma sow_tab (n : ℕ) (z : α) (v : ℕ → α) : sow n n z (fun i => (i, v i)) = tab n v :=
  ext_look (len_sow ..) z fun i hi => by
    rw [len_sow] at hi
    rw [look_tab, if_pos hi, sow_look_written hi hi rfl fun s h1 _ => (Nat.ne_of_lt h1).symm]
end Tape
end PowerSaving
end OAI
end

section
namespace OAI
namespace PowerSaving
open Finset
universe u v U V Z
variable {α β : Type*}
macro "ar" : tactic => `(tactic| (first | omega | ((try dsimp only); ring_nf; omega)))
namespace RAM
open Ty
namespace Bill
structure OK (b : Bill α) (x : α) (w p : ℕ) : Prop where
  result : b.val = x
  time : b.work ≤ w
  bound : b.peak ≤ p
  valid : b.valid
variable {x : α} {y : β} {w w' p p' z t : ℕ} {a b : ℕ → ℕ} {C P l k : ℕ}
lemma OK.mono {b : Bill α} (h : b.OK (x:α) w p) (u : w ≤ w') (v : p ≤ p') : b.OK x w' p' :=
  ⟨h.1, h.2.trans u, h.3.trans v, h.4⟩
lemma OK.pay {b : Bill α} (h : b.OK (x:α) w p) (h' : z ≤ p) : (b.pay t z).OK x (w+t) p :=
  ⟨h.1, Nat.add_le_add_right h.2 t, max_le h.3 h', h.4⟩
lemma OK.pass {b : Bill α} (h : b.OK (x:α) w p) {f : α → Bill β} (g : (f x).OK y w' p) : (b.pass f).OK y (w+w') p := by
  obtain ⟨rfl, h1, h2, h3⟩ := h
  exact ⟨g.1, Nat.add_le_add h1 g.2, max_le h2 g.3, And.intro h3 g.4⟩
lemma one_ok (x : α) (p : ℕ) : (one x).OK x 1 p := ⟨rfl, le_rfl, Nat.zero_le _, trivial⟩
lemma OK.tick {b : Bill α} (h : b.OK x w p) (u : w + 1 ≤ w') : (b.pay 1 0).OK x w' p := (h.pay (Nat.zero_le _)).mono u le_rfl
lemma sc (C k : ℕ) (a b : ℕ → ℕ) : ∀ n, ∑ j ∈ range n, (C*(a j+1)+b j+k) = C*(n+∑ j ∈ range n, a j)+∑ j ∈ range n, b j+k*n
  | 0 => by simp
  | n+1 => by simp only [sum_range_succ, sc C k a b n]; ring
lemma steps_ok {v : ℕ → α} {f : ℕ → α → Bill α} {A : ℕ → ℕ} {n p : ℕ} (hn : n ≤ p)
    (h : ∀ j < n, (f j (v j)).OK (v (j+1)) (A j) p) :
    (steps (v 0) f n).OK (v n) (1 + ∑ j ∈ range n, (A j + 1)) p := by
  induction n with
  | zero => exact ⟨rfl, by simp [steps, one], Nat.zero_le _, trivial⟩
  | succ n ih =>
    exact (((ih (by omega) fun j hj => h j (by omega)).pass (h n (by omega))).pay (t := 1) hn).mono
      (by rw [sum_range_succ]; omega) le_rfl
lemma sow_ok {g : ℕ → ℕ × α} {f : ℕ → Bill (ℕ × α)} (A : ℕ → ℕ) {len k p : ℕ} (z : α) (hl : len ≤ p)
    (hk : k ≤ p) (h : ∀ i < k, (f i).OK (g i) (A i) p) :
    (sow len k z f).OK (Tape.sow len k z g) (1 + ∑ i ∈ range k, (A i + 2) + (1+len)) p :=
  (steps_ok (v := fun j => Tape.sow len j z g) (f := fun i v => (f i).pass fun s => one (v.set s.1 s.2))
    (A := fun j => A j + 1) hk fun j hj => (h j hj).pass (one_ok _ _)).pay hl
lemma tab_ok {v : ℕ → α} {f : ℕ → Bill α} (W : ℕ → ℕ) (len p : ℕ) (z : α) (hl : len ≤ p) (h : ∀ i, i<len → (f i).OK (v i) (W i) p) : (tab len z f).OK (Tape.tab len v) ((1+∑ i ∈ range len, (W i+3))+(1+len)) p := by
  rw [← Tape.sow_tab len z v]
  exact sow_ok (fun i => W i + 1) z hl hl fun i hi => (h i hi).pass (f := fun y => one (i, y)) (one_ok _ _)
end Bill
lemma sum_const' (n c : ℕ) : ∑ _j ∈ range n, c = n*c := by simp
def Small {ι : Type u} (B F : ι → ℕ) : Prop := ∃ d : ℕ, ∀ i, F i ≤ (B i+2)^d
namespace Small
variable {ι : Type u} {κ : Type v} {B C F G : ι → ℕ}
lemma const (B : ι → ℕ) (n : ℕ) : Small B (fun _ => n) := ⟨n, fun i => (Nat.lt_pow_self (by omega : 1 < B i + 2) ..).le⟩
lemma self (B : ι → ℕ) : Small B B := ⟨1, fun i => by rw [pow_one]; omega⟩
lemma poly (B : ι → ℕ) (d : ℕ) : Small B (fun i => (B i+2)^d) := ⟨d, fun _ => le_rfl⟩
lemma reindex (h : Small B F) (f : κ → ι) : Small (fun j => B (f j)) (fun j => F (f j)) :=
  let ⟨d, h⟩ := h; ⟨d, fun j => h (f j)⟩
lemma mono (h : Small B F) (hh : ∀ i, G i ≤ F i) : Small B G :=
  let ⟨d, h⟩ := h; ⟨d, fun i => (hh i).trans (h i)⟩
lemma mul (h : Small B F) (g : Small B G) : Small B (fun i => F i * G i) :=
  let ⟨d, h⟩ := h; let ⟨e, g⟩ := g; ⟨d+e, fun i => by rw [pow_add]; exact Nat.mul_le_mul (h i) (g i)⟩
lemma pow_mono_degree (b : ℕ) {d e : ℕ} (h : d ≤ e) : (b+2)^d ≤ (b+2)^e := Nat.pow_le_pow_right (by omega) h
lemma max (h : Small B F) (g : Small B G) : Small B (fun i => Max.max (F i) (G i)) :=
  let ⟨d, h⟩ := h; let ⟨e, g⟩ := g
  ⟨d+e, fun i => max_le ((h i).trans (pow_mono_degree _ (Nat.le_add_right _ _)))
    ((g i).trans (pow_mono_degree _ (Nat.le_add_left _ _)))⟩
lemma add (h : Small B F) (g : Small B G) : Small B (fun i => F i + G i) :=
  ((h.max g).mul (const B 2)).mono fun i => by
    have := le_max_left (F i) (G i); have := le_max_right (F i) (G i); beta_reduce; omega
lemma pow (h : Small B F) (n : ℕ) : Small B (fun i => (F i)^n) :=
  let ⟨d, h⟩ := h; ⟨d*n, fun i => by rw [pow_mul]; exact Nat.pow_le_pow_left (h i) n⟩
lemma trans (h : Small B F) (g : Small C B) : Small C F :=
  let ⟨d, h⟩ := h; ((g.add (const C 2)).pow d).mono h
end Small
def Dom {ι : Type u} (W F : ι → ℕ) : Prop :=
  ∃ C : ℕ, ∀ i, F i+1 ≤ C*(W i+1)
namespace Dom
variable {ι : Type u} {W F G : ι → ℕ}
lemma of_le (h : ∀ i, F i ≤ W i) : Dom W F := ⟨1, fun i => by have := h i; omega⟩
lemma self (W : ι → ℕ) : Dom W W := of_le fun _ => le_rfl
lemma const (W : ι → ℕ) (n : ℕ) : Dom W (fun _ => n) := ⟨n+1, fun i => by ar⟩
lemma add (a : Dom W F) (b : Dom W G) : Dom W (fun i => F i + G i) := by
  obtain ⟨C, a⟩ := a; obtain ⟨D, b⟩ := b
  exact ⟨C+D, fun i => by have := a i; have := b i; rw [add_mul]; dsimp only; omega⟩
lemma trans (a : Dom W F) (b : Dom F G) : Dom W G := by
  obtain ⟨C, a⟩ := a; obtain ⟨D, b⟩ := b
  exact ⟨D*C, fun i => (b i).trans (by rw [mul_assoc]; exact Nat.mul_le_mul le_rfl (a i))⟩
lemma two (W : ι → ℕ) : Dom W (fun i => W i + W i) := (self W).add (self W)
end Dom
structure Bank (r : Port) (ι : Type U) where
  B : ι → ℕ
  ext : ι → ℕ
  use : ι → Handler r
section
variable {ι : Type U} {r : Port}
def Bank.cap (b : Bank r ι) (d : ℕ) (i : ι) : ℕ :=
  max ((b.B i+2)^d) (b.ext i)
def Bank.closed {ι : Type U} (B : ι → ℕ) : Bank none ι := ⟨B, fun _ => 0, fun _ => ()⟩
def Bank.comap {ι : Type U} {κ : Type V} (b : Bank r ι) (f : κ → ι) : Bank r κ :=
  ⟨fun i => b.B (f i), fun i => b.ext (f i), fun i => b.use (f i)⟩
def Able {r} {ι : Type U} (m : Bool) (b : Bank r ι) (s t)
    (x : ι → T s) (y : ι → T t) (W Z : ι → ℕ) : Prop :=
  ∃ (f : Code m r s t) (C d : ℕ), ∀ i,
    (f.run (b.use i) (x i)).OK (y i) (C*(W i+1)+Z i) (b.cap d i)
abbrev Can {ι : Type U} (m : Bool) (B : ι → ℕ) (s t)
    (x : ι → T s) (y : ι → T t) (W : ι → ℕ) : Prop :=
  Able m (Bank.closed B) s t x y W (fun _ => 0)
lemma Bank.cm (b : Bank r ι) {d e} (h : d ≤ e) (i : ι) : b.cap d i ≤ b.cap e i :=
  max_le ((Nat.pow_le_pow_right (by omega) h).trans (le_max_left _ _)) (le_max_right _ _)
lemma Bill.OK.up {γ} {c : Bill γ} {v : γ} {w d e} {b : Bank r ι} {i} (h : c.OK v w (b.cap d i))
    (hd : d ≤ e := by omega) : c.OK v w (b.cap e i) := h.mono le_rfl (b.cm hd i)
lemma Bank.le {b : Bank r ι} {i c d e} (h : c ≤ (b.B i+2)^d) (hd : d ≤ e := by omega) : c ≤ b.cap e i :=
  (h.trans (Nat.pow_le_pow_right (by omega) hd)).trans (le_max_left _ _)
end
structure During {ι : Type U} (n : ι → ℕ) where
  i : ι
  j : ℕ
  hj : j < n i
namespace Able
variable {ι : Type U} {κ : Type V} {r : Port} {m : Bool} {b : Bank r ι} {s t u : Ty}
  {x : ι → T s} {y : ι → T t} {z : ι → T u} {W W' Z Z' : ι → ℕ}
open Bill
lemma atom (op : Atom m s t) {d} (h : ∀ i, (op.run (x i)).OK (y i) 1 (b.cap d i)) : Able m b s t x y W Z :=
  ⟨.atom op, 1, d, fun i => (h i).mono (by ar) le_rfl⟩
lemma id : Able m b s s x x W Z := atom (d := 0) .id fun _ => one_ok _ _
section
variable (h : Able m b s t x y W Z)
include h
lemma reindex (f : κ → ι) : Able m (b.comap f) s t (fun i => x (f i)) (fun i => y (f i)) (fun i => W (f i)) (fun i => Z (f i)) :=
  let ⟨g, C, d, h⟩ := h; ⟨g, C, d, fun j => h (f j)⟩
lemma cong {x' y'} (hx : ∀ i, x i = x' i) (hy : ∀ i, y i = y' i) : Able m b s t x' y' W Z := by
  cases funext hx; cases funext hy; exact h
lemma weaken (hW : Dom W' W) (hZ : ∀ i, Z i ≤ Z' i) : Able m b s t x y W' Z' := by
  obtain ⟨f, C, d, h⟩ := h; obtain ⟨E, hE⟩ := hW
  exact ⟨f, C*E, d, fun i => (h i).mono (by
    rw [mul_assoc]; exact Nat.add_le_add (Nat.mul_le_mul le_rfl (hE i)) (hZ i)) le_rfl⟩
lemma mono (hW : ∀ i, W i ≤ W' i) (hZ : ∀ i, Z i ≤ Z' i) : Able m b s t x y W' Z' :=
  h.weaken (Dom.of_le hW) hZ
lemma comp (g : Able m b t u y z W' Z') : Able m b s u x z (fun i => W i + W' i) (fun i => Z i + Z' i) :=
  let ⟨f, C, d, h⟩ := h; let ⟨g, E, e, k⟩ := g
  ⟨.comp f g, C+E+1, d+e, fun i => .tick (.pass (h i).up (k i).up) (by simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega)⟩
lemma fork (g : Able m b s u x z W' Z') : Able m b s (p t u) x (fun i => (y i,z i)) (fun i => W i+W' i) (fun i => Z i+Z' i) :=
  let ⟨f, C, d, h⟩ := h; let ⟨g, E, e, k⟩ := g
  ⟨.fork f g, C+E+1, d+e, fun i => .mono (.pass (h i).up (.pass (k i).up (one_ok _ _))) (by simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega) le_rfl⟩
lemma save (g : Able m b (p s t) u (fun i => (x i,y i)) z W' Z') : Able m b s u x z (fun i => W i + W' i) (fun i => Z i + Z' i) :=
  ((fork (Able.id (W := fun _ => 0) (Z := fun _ => 0)) h).comp g).mono (fun _ => by simp) (fun _ => by simp)

lemma post (op : Atom m t u) (d : ℕ := 0) (g : ∀ i, (op.run (y i)).OK (z i) 1 (b.cap d i) := by exact fun _ => Bill.one_ok _ _) :
    Able m b s u x z W Z :=
  (h.comp (atom (W := fun _ => 0) (Z := fun _ => 0) op g)).mono (fun _ => by simp) fun _ => by simp
end
lemma of_can (h : Can m b.B s t x y W) : Able m b s t x y W (fun _ => 0) :=
  let ⟨f, C, d, h⟩ := h
  ⟨.importClosed f, C+1, d, fun i => ((h i).tick (by simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega)).mono le_rfl (max_le (le_max_left _ _) (Nat.zero_le _))⟩
lemma ifz {n : ι → ℕ} (hx : Able m b s w x n W' Z') (hz : Able m (b.comap (fun i : {i // n i = 0} => i.val)) s t (fun i => x i.val) (fun i => y i.val) (fun i => W i.val) (fun i => Z i.val)) (hn : Able m (b.comap (fun i : {i // n i ≠ 0} => i.val)) s t (fun i => x i.val) (fun i => y i.val) (fun i => W i.val) (fun i => Z i.val)) : Able m b s t x y (fun i => W' i+W i) (fun i => Z' i+Z i) := by
  obtain ⟨q, C, d, hq⟩ := hx; obtain ⟨f, E, e, hf⟩ := hz; obtain ⟨g, F, k, hg⟩ := hn
  refine ⟨.ifz q f g, C+E+F+1, d+e+k, fun i => .tick (.pass (w' := (E+F)*(W i+1)+Z i) (hq i).up ?_) (by simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega)⟩
  by_cases h0 : n i = 0
  · simp only [h0, ↓reduceIte]; exact (hf ⟨i, h0⟩).up.mono (by simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega) le_rfl
  · simp only [h0, ↓reduceIte]; exact (hg ⟨i, h0⟩).up.mono (by simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega) le_rfl
lemma loop {n : ι → ℕ} {v : ι → ℕ → T t} {Wb Zb : ι → ℕ → ℕ} (h : Able m b s w x n W Z) (hi : Able m b s t x (fun i => v i 0) W' Z') (hs : Able m (b.comap (During.i (n:=n))) (p s (p w t)) t (fun d => (x d.i,d.j,v d.i d.j)) (fun d => v d.i (d.j+1)) (fun d => Wb d.i d.j) (fun d => Zb d.i d.j)) (hc : Small b.B n) : Able m b s t x (fun i => v i (n i)) (fun i => W i + W' i + n i + ∑ j ∈ range (n i), Wb i j) (fun i => Z i + Z' i + ∑ j ∈ range (n i), Zb i j) :=
  let ⟨f, C, d, h⟩ := h; let ⟨g, E, e, hi⟩ := hi; let ⟨k, F, c₀, hs⟩ := hs; let ⟨q, hc⟩ := hc
  ⟨.loop f g k, C+E+F+3, d+e+c₀+q, fun i => .tick (.pass (h i).up (.pass (hi i).up
    (steps_ok (A := fun j => F*(Wb i j+1)+Zb i j) (Bank.le (hc i)) fun j hj => (hs ⟨i, j, hj⟩).up)))
    (by simp only [Bill.sc]; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega)⟩
lemma tab {n : ι → ℕ} {v : ι → ℕ → T t} {Wb Zb : ι → ℕ → ℕ} (h : Able m b s w x n W Z) (hs : Able m (b.comap (During.i (n:=n))) (p s w) t (fun d => (x d.i,d.j)) (fun d => v d.i d.j) (fun d => Wb d.i d.j) (fun d => Zb d.i d.j)) (hc : Small b.B n) : Able m b s (a t) x (fun i => Tape.tab (n i) (v i)) (fun i => W i + n i + ∑ j ∈ range (n i), Wb i j) (fun i => Z i + ∑ j ∈ range (n i), Zb i j) :=
  let ⟨f, C, d, h⟩ := h; let ⟨k, F, c₀, hs⟩ := hs; let ⟨q, hc⟩ := hc
  ⟨.tab f k, C+F+5, d+c₀+q, fun i => .tick (.pass (h i).up (tab_ok (fun j => F*(Wb i j+1)+Zb i j) _ _ _
    (Bank.le (hc i)) fun j hj => (hs ⟨i, j, hj⟩).up)) (by simp only [Bill.sc]; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega)⟩
lemma first {v : ι → T (p s t)} : Able m b (p s t) s v (fun i => (v i).1) W Z := atom (d := 0) .fst fun _ => one_ok _ _
lemma second {v : ι → T (p s t)} : Able m b (p s t) t v (fun i => (v i).2) W Z := atom (d := 0) .snd fun _ => one_ok _ _
lemma fst {v : ι → T (p t u)} (h : Able m b s (p t u) x v W Z) : Able m b s t x (fun i => (v i).1) W Z := h.post .fst
lemma snd {v : ι → T (p t u)} (h : Able m b s (p t u) x v W Z) : Able m b s u x (fun i => (v i).2) W Z := h.post .snd
lemma sow {n : ι → ℕ} {v : ι → ℕ → ℕ × T t} {len : ι → ℕ} {Wl Zl : ι → ℕ} {Wb Zb : ι → ℕ → ℕ} (hx : Able m b s w x len Wl Zl) (h : Able m b s w x n W Z) (hs : Able m (b.comap (During.i (n:=n))) (p s w) (p w t) (fun d => (x d.i,d.j)) (fun d => v d.i d.j) (fun d => Wb d.i d.j) (fun d => Zb d.i d.j)) (hg : Small b.B len) (hc : Small b.B n) : Able m b s (a t) x (fun i => Tape.sow (len i) (n i) t.blank (v i)) (fun i => Wl i + W i + len i + n i + ∑ j ∈ range (n i), Wb i j) (fun i => Zl i + Z i + ∑ j ∈ range (n i), Zb i j) :=
  let ⟨g, E, e, hl⟩ := hx; let ⟨f, C, d, h⟩ := h; let ⟨k, F, c₀, hs⟩ := hs; let ⟨q, hc⟩ := hc; let ⟨q', hg⟩ := hg
  ⟨.sow g f k, C+E+F+5, d+e+c₀+q+q', fun i => .tick (.pass (hl i).up (.pass (h i).up
    (sow_ok (fun j => F*(Wb i j+1)+Zb i j) _ (Bank.le (hg i)) (Bank.le (hc i)) fun j hj => (hs ⟨i, j, hj⟩).up)))
    (by simp only [Bill.sc]; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega)⟩
end Able
namespace Can
variable {ι : Type U} {κ : Type V} {m : Bool} {B B' : ι → ℕ} {s t u : Ty}
  {x : ι → T s} {y : ι → T t} {z : ι → T u} {W W' : ι → ℕ}
open Bill
section
variable (h : Can m B s t x y W)
include h
lemma unfold_bound : ∃ (f : Prog m s t) (C d : ℕ), ∀ i, (run f (x i)).OK (y i) (C*(W i+1)) ((B i+2)^d) :=
  let ⟨f, C, d, h⟩ := h
  ⟨f, C, d, fun i => (h i).mono (Nat.add_zero _).le (max_le le_rfl (Nat.zero_le _))⟩
lemma reindex (f : κ → ι) : Can m (fun j => B (f j)) s t (fun j => x (f j)) (fun j => y (f j)) (fun j => W (f j)) :=
  Able.reindex h f
lemma cong {x' y'} (hx : ∀ i, x i = x' i) (hy : ∀ i, y i = y' i) : Can m B s t x' y' W := Able.cong h hx hy
lemma weaken (h' : Dom W' W) : Can m B s t x y W' := Able.weaken h h' fun _ => le_rfl
lemma mono (h' : ∀ i, W i ≤ W' i) : Can m B s t x y W' := Able.mono h h' fun _ => le_rfl
lemma congr {y'} (hy : ∀ i, y i = y' i) : Can m B s t x y' W := Able.cong h (fun _ => rfl) hy
lemma ambient (h' : Small B' B) : Can m B' s t x y W := by
  obtain ⟨f, C, d, h⟩ := h; obtain ⟨e, he⟩ := (Small.poly B d).trans h'
  exact ⟨f, C, e, fun i => (h i).mono le_rfl (max_le ((he i).trans (le_max_left _ _)) (Nat.zero_le _))⟩
lemma pipe (g : Can m B t u y z W') : Can m B s u x z (fun i => W i+ W' i) := Able.comp h g
lemma then_do (g : Can m B t u y z W) : Can m B s u x z W := weaken (pipe h g) (Dom.two W)
lemma fork (g : Can m B s u x z W') : Can m B s (p t u) x (fun i => (y i,z i)) (fun i => W i+W' i) := Able.fork h g
lemma pair (g : Can m B s u x z W) : Can m B s (p t u) x (fun i => (y i,z i)) W := weaken (fork h g) (Dom.two W)
lemma save (g : Can m B (p s t) u (fun i => (x i,y i)) z W') : Can m B s u x z (fun i => W i+ W' i) := Able.save h g
lemma bind (g : Can m B (p s t) u (fun i => (x i,y i)) z W) : Can m B s u x z W := weaken (save h g) (Dom.two W)
end
lemma id : Can m B s s x x W := Able.id
lemma first {v : ι → T (p s t)} : Can m B (p s t) s v (fun i => (v i).1) W := Able.first
lemma second {v : ι → T (p s t)} : Can m B (p s t) t v (fun i => (v i).2) W := Able.second
lemma fst {v : ι → T (p t u)} (h : Can m B s (p t u) x v W) : Can m B s t x (fun i => (v i).1) W := Able.fst h
lemma snd {v : ι → T (p t u)} (h : Can m B s (p t u) x v W) : Can m B s u x (fun i => (v i).2) W := Able.snd h
lemma wc (n : ℕ) : Can m B s w x (fun _ => n) W :=
  let ⟨d, h⟩ := Small.const B n; Able.atom (d := d) (.lit n) fun i => ⟨rfl, le_rfl, (h i).trans (le_max_left _ _), trivial⟩
lemma zero {cl} : Can m B s (c cl) x (fun _ => 0) W := Able.atom (d := 0) (.cz cl) fun _ => one_ok _ _
lemma one : Can m B s sc x (fun _ => 1) W := Able.atom (d := 0) .cone fun _ => one_ok _ _
section
variable {cl : Paint} {f g : ι → ℂ}
lemma add (h : Can m B s (c cl) x f W) (k : Can m B s (c cl) x g W) : Can m B s (c cl) x (fun i => f i + g i) W :=
  Able.post (pair h k) (.add cl)
lemma sub (h : Can m B s (c cl) x f W) (k : Can m B s (c cl) x g W) : Can m B s (c cl) x (fun i => f i - g i) W :=
  Able.post (pair h k) (.sub cl)
lemma mul (h : Can m B s sc x f W) (k : Can m B s (c cl) x g W) : Can m B s (c cl) x (fun i => f i * g i) W :=
  Able.post (pair h k) (.scale cl)
lemma cross (h : Can true B s (c .left) x f W) (k : Can true B s (c .right) x g W) : Can true B s (c .both) x (fun i => f i * g i) W :=
  Able.post (pair h k) (.cross rfl)
lemma inv (h : Can m B s sc x f W) (k : ∀ i, f i ≠ 0) : Can m B s sc x (fun i => (f i)⁻¹) W :=
  Able.post h .inv 0 fun i => ⟨rfl, le_rfl, Nat.zero_le _, k i⟩
variable {n q : ι → ℕ} {v : ι → Tape (T t)}
lemma look (h : Can m B s (a t) x v W) (k : Can m B s w x n W) : Can m B s t x (fun i => (v i).look (n i) t.blank) W :=
  Able.post (pair h k) .look
lemma len (h : Can m B s (a t) x v W) (k : Small B fun i => (v i).len) : Can m B s w x (fun i => (v i).len) W :=
  let ⟨d, hd⟩ := k
  Able.post h .len d fun i => ⟨rfl, le_rfl, (hd i).trans (le_max_left _ _), trivial⟩
lemma word2 {F : ι → ℕ} (h : Can m B s w x n W) (k : Can m B s w x q W) (o : NOp)
    (hb : Small B F) (ho : ∀ i, (@Atom.int m o).run (n i, q i) = Bill.word (F i) := by exact fun _ => rfl) : Can m B s w x F W := by
  obtain ⟨d, hd⟩ := hb
  exact Able.post (pair h k) (.int o) d fun i => by rw [ho i]; exact ⟨rfl, le_rfl, (hd i).trans (le_max_left _ _), trivial⟩
section
variable (h : Can m B s w x n W) (k : Can m B s w x q W)
include h k
lemma wadd (hb : Small B (fun i => n i + q i)) : Can m B s w x (fun i => n i + q i) W := word2 h k .add hb
lemma wsub (hb : Small B (fun i => n i - q i)) : Can m B s w x (fun i => n i - q i) W := word2 h k .sub hb
lemma wmul (hb : Small B (fun i => n i * q i)) : Can m B s w x (fun i => n i * q i) W := word2 h k .mul hb
lemma wdiv (hb : Small B (fun i => n i / q i)) : Can m B s w x (fun i => n i / q i) W := word2 h k .div hb
lemma wmod (hb : Small B (fun i => n i % q i)) : Can m B s w x (fun i => n i % q i) W := word2 h k .mod hb
lemma wlt : Can m B s w x (fun i => if n i < q i then 1 else 0) W :=
  word2 h k .lt ((Small.const B 1).mono fun _ => by split <;> omega)
end
lemma testz (h : Can m B s w x n W) (g : Can m (fun i : {i // n i = 0} => B i.val) s t (fun i => x i.val) (fun i => y i.val) (fun i => W i.val)) (j : Can m (fun i : {i // n i ≠ 0} => B i.val) s t (fun i => x i.val) (fun i => y i.val) (fun i => W i.val)) : Can m B s t x y W :=
  Able.weaken (Able.ifz (Z := fun _ => 0) h g j) (Dom.two W) fun _ => le_rfl
lemma branch {n : ι → ℕ} {y₁ y₂ : ι → T t} (h : Can m B s w x n W) (g : Can m B s t x y₁ W) (j : Can m B s t x y₂ W) :
    Can m B s t x (fun i => if n i=0 then y₁ i else y₂ i) W :=
  testz h ((g.reindex Subtype.val).congr fun i => (if_pos i.2).symm) ((j.reindex Subtype.val).congr fun i => (if_neg i.2).symm)
lemma anyCost {V : ι → ℕ} (h : Can m B s t x y (fun _ => 0)) : Can m B s t x y V := mono h fun _ => Nat.zero_le _
lemma pick {n k : ι → ℕ} (v : ι → ℕ → T t) (h : Can m B s (a t) x (fun i => Tape.tab (n i) (v i)) W) (g : Can m B s w x k W) (hh : ∀ i, k i<n i) : Can m B s t x (fun i => v i (k i)) W :=
  (look h g).congr fun i => by simp [Tape.look_tab, hh i]
variable {uB : ι → ℕ → ℕ}
lemma loop {v : ι → ℕ → T t} (h : Can m B s w x n W) (hi : Can m B s t x (fun i => v i 0) W') (hs : Can m (fun d : During n => B d.i) (p s (p w t)) t (fun d => (x d.i,d.j,v d.i d.j)) (fun d => v d.i (d.j+1)) (fun d => uB d.i d.j)) (hc : Small B n) : Can m B s t x (fun i => v i (n i)) (fun i => W i + W' i + n i + ∑ j ∈ range (n i), uB i j) :=
  Able.mono (Able.loop (Wb := uB) (Zb := fun _ _ => 0) h hi hs hc) (fun _ => le_rfl) fun _ => by simp
lemma tab {v : ι → ℕ → T t} (h : Can m B s w x n W) (hs : Can m (fun d : During n => B d.i) (p s w) t (fun d => (x d.i,d.j)) (fun d => v d.i d.j) (fun d => uB d.i d.j)) (hc : Small B n) : Can m B s (a t) x (fun i => Tape.tab (n i) (v i)) (fun i => W i + n i + ∑ j ∈ range (n i), uB i j) :=
  Able.mono (Able.tab (Wb := uB) (Zb := fun _ _ => 0) h hs hc) (fun _ => le_rfl) fun _ => by simp
lemma sow {v : ι → ℕ → ℕ × T t} (hl : Can m B s w x q W') (h : Can m B s w x n W) (hs : Can m (fun d : During n => B d.i) (p s w) (p w t) (fun d => (x d.i,d.j)) (fun d => v d.i d.j) (fun d => uB d.i d.j)) (hg : Small B q) (hc : Small B n) : Can m B s (a t) x (fun i => Tape.sow (q i) (n i) t.blank (v i)) (fun i => W' i + W i + q i + n i + ∑ j ∈ range (n i), uB i j) :=
  Able.mono (Able.sow (Wb := uB) (Zb := fun _ _ => 0) hl h hs hg hc) (fun _ => le_rfl) fun _ => by simp
end
end Can
def Can.Within {ι : Type U} (m : Bool) (B : ι → ℕ) (F : ℕ → ι → ℕ) (s t) (x : ι → T s) (y : ι → T t) : Prop :=
  ∃ d : ℕ, Can m B s t x y (F d)
namespace Can.Within
variable {ι : Type U} {m : Bool} {B : ι → ℕ} {F : ℕ → ι → ℕ} {s t : Ty} {x : ι → T s} {y : ι → T t}
lemma of_can {W : ι → ℕ} (h : Can m B s t x y W) (g : ∃ d, ∀ i, W i ≤ F d i) : Within m B F s t x y :=
  let ⟨d, g⟩ := g; ⟨d, Can.mono h g⟩
variable (hF : ∀ {d e : ℕ}, d ≤ e → ∀ i, F d i ≤ F e i)
include hF
lemma lift2 {s₁ t₁ s₂ t₂ x₁ y₁ x₂ y₂} (h : Within m B F s t x y) (g : Within m B F s₁ t₁ x₁ y₁)
    (R : ∀ {W}, Can m B s t x y W → Can m B s₁ t₁ x₁ y₁ W → Can m B s₂ t₂ x₂ y₂ W) : Within m B F s₂ t₂ x₂ y₂ :=
  let ⟨d, h⟩ := h; let ⟨e, g⟩ := g
  ⟨d+e, R (Can.mono h (hF (Nat.le_add_right _ _))) (Can.mono g (hF (Nat.le_add_left _ _)))⟩
lemma testz {n : ι → ℕ} (h : Within m B F s w x n)
    (g : Within m (fun i : {i // n i = 0} => B i.val) (fun d i => F d i.val) s t (fun i => x i.val) (fun i => y i.val))
    (j : Within m (fun i : {i // n i ≠ 0} => B i.val) (fun d i => F d i.val) s t (fun i => x i.val) (fun i => y i.val)) :
    Within m B F s t x y :=
  let ⟨d, h⟩ := h; let ⟨e, g⟩ := g; let ⟨k, j⟩ := j
  ⟨d+e+k, Can.testz (Can.mono h (hF (by omega))) (Can.mono g fun i => hF (by omega) i.val)
    (Can.mono j fun i => hF (by omega) i.val)⟩
end Can.Within
def PolyCan {ι : Type U} (m : Bool) (B S : ι → ℕ) (s t) (x : ι → T s) (y : ι → T t) : Prop :=
  Can.Within m B (fun d i => (S i+2)^d) s t x y
namespace PolyCan
variable {ι : Type U} {κ : Type V} {m : Bool} {B B' S S' : ι → ℕ} {s t u : Ty}
  {x : ι → T s} {y : ι → T t} {z : ι → T u} {W : ι → ℕ}
lemma up {S : ι → ℕ} {d e : ℕ} (h : Can m B s t x y (fun i => (S i+2)^d)) (hde : d ≤ e) : Can m B s t x y (fun i => (S i+2)^e) :=
  Can.mono h fun i => Small.pow_mono_degree (S i) hde
lemma lift2 {s₁ t₁ s₂ t₂ x₁ y₁ x₂ y₂} (h : PolyCan m B S s t x y) (g : PolyCan m B S s₁ t₁ x₁ y₁)
    (F : ∀ {W}, Can m B s t x y W → Can m B s₁ t₁ x₁ y₁ W → Can m B s₂ t₂ x₂ y₂ W) : PolyCan m B S s₂ t₂ x₂ y₂ :=
  Can.Within.lift2 (fun h i => Small.pow_mono_degree (S i) h) h g F
lemma of_can (h : Can m B s t x y W) (g : Small S W) : PolyCan m B S s t x y := Can.Within.of_can h g
section
variable (h : PolyCan m B S s t x y)
include h
lemma cong {x' y'} (hx : ∀ i, x i = x' i) (hy : ∀ i, y i = y' i) : PolyCan m B S s t x' y' :=
  let ⟨d, h⟩ := h; ⟨d, Can.cong h hx hy⟩
lemma reindex (f : κ → ι) : PolyCan m (fun j => B (f j)) (fun j => S (f j)) s t (fun j => x (f j)) (fun j => y (f j)) :=
  let ⟨d, h⟩ := h; ⟨d, Can.reindex h f⟩
lemma weaken (a : Small B' B) (b : Small S' S) : PolyCan m B' S' s t x y :=
  let ⟨d, h⟩ := h; of_can (Can.ambient h a) ((Small.poly S d).trans b)
lemma pipe (g : PolyCan m B S t u y z) : PolyCan m B S s u x z := lift2 h g Can.then_do
lemma pair (g : PolyCan m B S s u x z) : PolyCan m B S s (p t u) x (fun i => (y i,z i)) := lift2 h g Can.pair
end
lemma fst {v : ι → T (p t u)} (h : PolyCan m B S s (p t u) x v) : PolyCan m B S s t x (fun i => (v i).1) := let ⟨d, h⟩ := h; ⟨d, Can.fst h⟩
lemma snd {v : ι → T (p t u)} (h : PolyCan m B S s (p t u) x v) : PolyCan m B S s u x (fun i => (v i).2) := let ⟨d, h⟩ := h; ⟨d, Can.snd h⟩
lemma second {x : ι → T (p t u)} : PolyCan m B S (p t u) u x (fun i => (x i).2) := ⟨0, Can.second⟩
lemma id : PolyCan m B S s s x x := ⟨0, Can.id⟩
lemma first {x : ι → T (p t u)} : PolyCan m B S (p t u) t x (fun i => (x i).1) := ⟨0, Can.first⟩
lemma wc (n : ℕ) : PolyCan m B S s w x (fun _ => n) := ⟨0, Can.wc n⟩
lemma zero {cl} : PolyCan m B S s (c cl) x (fun _ => 0) := ⟨0, Can.zero⟩
lemma one : PolyCan m B S s sc x (fun _ => 1) := ⟨0, Can.one⟩
section
variable {cl : Paint} {f g : ι → ℂ}
lemma mul (h : PolyCan m B S s sc x f) (k : PolyCan m B S s (c cl) x g) : PolyCan m B S s (c cl) x (fun i => f i * g i) := lift2 h k Can.mul
lemma sub (h : PolyCan m B S s (c cl) x f) (k : PolyCan m B S s (c cl) x g) : PolyCan m B S s (c cl) x (fun i => f i - g i) := lift2 h k Can.sub
lemma add (h : PolyCan m B S s (c cl) x f) (k : PolyCan m B S s (c cl) x g) : PolyCan m B S s (c cl) x (fun i => f i + g i) := lift2 h k Can.add
lemma inv (h : PolyCan m B S s sc x f) (hk : ∀ i, f i ≠ 0) : PolyCan m B S s sc x (fun i => (f i)⁻¹) := let ⟨d, h⟩ := h; ⟨d, Can.inv h hk⟩
variable {n q : ι → ℕ} {v : ι → Tape (T t)}
lemma wsub (h : PolyCan m B S s w x n) (k : PolyCan m B S s w x q) (hb : Small B (fun i => n i - q i)) : PolyCan m B S s w x (fun i => n i - q i) := lift2 h k (Can.wsub · · hb)
lemma look (h : PolyCan m B S s (a t) x v) (k : PolyCan m B S s w x n) : PolyCan m B S s t x (fun i => (v i).look (n i) t.blank) := lift2 h k Can.look
section
variable (h : PolyCan m B S s w x n) (k : PolyCan m B S s w x q)
include h k
lemma wadd (hb : Small B (fun i => n i + q i)) : PolyCan m B S s w x (fun i => n i + q i) := lift2 h k (Can.wadd · · hb)
lemma wmul (hb : Small B (fun i => n i * q i)) : PolyCan m B S s w x (fun i => n i * q i) := lift2 h k (Can.wmul · · hb)
lemma wdiv (hb : Small B (fun i => n i / q i)) : PolyCan m B S s w x (fun i => n i / q i) := lift2 h k (Can.wdiv · · hb)
lemma wmod (hb : Small B (fun i => n i % q i)) : PolyCan m B S s w x (fun i => n i % q i) := lift2 h k (Can.wmod · · hb)
lemma wlt : PolyCan m B S s w x (fun i => if n i < q i then 1 else 0) := lift2 h k Can.wlt
end
lemma loop {v : ι → ℕ → T t} (h : PolyCan m B S s w x n) (hi : PolyCan m B S s t x (fun i => v i 0)) (hs : PolyCan m (fun d : During n => B d.i) (fun d => S d.i) (p s (p w t)) t (fun d => (x d.i,d.j,v d.i d.j)) (fun d => v d.i (d.j+1))) (hc : Small B n) (hd : Small S n) : PolyCan m B S s t x (fun i => v i (n i)) :=
  let ⟨d, h⟩ := h; let ⟨e, hi⟩ := hi; let ⟨k, hs⟩ := hs
  of_can (Can.loop (uB := fun i _ => (S i+2)^k) h hi hs hc)
    ((((Small.poly S d).add (Small.poly S e)).add hd).add ((hd.mul (Small.poly S k)).mono fun _ => (sum_const' _ _).le))
lemma tab {v : ι → ℕ → T t} (h : PolyCan m B S s w x n) (hs : PolyCan m (fun d : During n => B d.i) (fun d => S d.i) (p s w) t (fun d => (x d.i,d.j)) (fun d => v d.i d.j)) (hc : Small B n) (hd : Small S n) : PolyCan m B S s (a t) x (fun i => Tape.tab (n i) (v i)) :=
  let ⟨d, h⟩ := h; let ⟨k, hs⟩ := hs
  of_can (Can.tab (uB := fun i _ => (S i+2)^k) h hs hc) (((Small.poly S d).add hd).add ((hd.mul (Small.poly S k)).mono fun _ => (sum_const' _ _).le))
lemma testz (h : PolyCan m B S s w x n) (g : PolyCan m (fun i : {i // n i = 0} => B i.val) (fun i => S i.val) s t (fun i => x i.val) (fun i => y i.val)) (j : PolyCan m (fun i : {i // n i ≠ 0} => B i.val) (fun i => S i.val) s t (fun i => x i.val) (fun i => y i.val)) : PolyCan m B S s t x y :=
  Can.Within.testz (fun h i => Small.pow_mono_degree (S i) h) h g j
lemma congr {y'} (h : PolyCan m B S s t x y) (H : ∀ i, y i = y' i) : PolyCan m B S s t x y' := h.cong (fun _ => rfl) H
lemma neg {cl} {f : ι → ℂ} (h : PolyCan m B S s (c cl) x f) : PolyCan m B S s (c cl) x (fun i => -f i) :=
  (sub zero h).congr fun _ => zero_sub _
lemma branch {n : ι → ℕ} {y₁ y₂ : ι → T t} (h : PolyCan m B S s w x n) (g : PolyCan m B S s t x y₁) (j : PolyCan m B S s t x y₂) :
    PolyCan m B S s t x (fun i => if n i = 0 then y₁ i else y₂ i) :=
  lift2 h (pair g j) fun u v => Can.branch u (Can.fst v) (Can.snd v)
lemma pick {n k : ι→ℕ} (v : ι→ℕ→T t) (h : PolyCan m B S s (a t) x fun i => Tape.tab (n i) (v i)) (g : PolyCan m B S s w x k) (hk : ∀ i,k i<n i) : PolyCan m B S s t x fun i => v i (k i) :=
  lift2 h g (Can.pick v · · hk)
end
end PolyCan
lemma Can.toPoly {ι : Type U} {m B s t x y} (h : @Can ι m B s t x y fun _ => 0) (S : ι → ℕ) : PolyCan m B S s t x y := ⟨0, h.anyCost⟩
end RAM
end PowerSaving
end OAI
namespace OAI.PowerSaving.RAM
open Ty
def Code.inert {m : Bool} {r : Port} : (s t : Ty) → Code m r s t
  | _, w => .atom (.lit 0)
  | _, c q => .atom (.cz q)
  | s, p t₁ t₂ => .fork (Code.inert s t₁) (Code.inert s t₂)
  | s, a t₁ => .tab (.atom (.lit 0)) (Code.inert (p s w) t₁)
end OAI.PowerSaving.RAM

end


section
namespace OAI.PowerSaving
open Finset
namespace RAM
open Ty
noncomputable section
universe U V Z
section
variable {ι : Type U} {α : ι → Type V}
namespace Able
variable {m : Bool} {r : Port} {b : Bank r ι} {s t : Ty}
  {x : ι → T s} {W Z P H : ι → ℕ}
end Able
namespace Small
end Small
namespace Can
variable {m : Bool} {s t : Ty} {x : ι → T s}
  {B W P : ι → ℕ} {L : ∀ i, Layout (α i)} {v : ∀ i, α i → T t}
variable {μ : Type V}
end Can
end
lemma log_step (A j : ℕ) : (A/2^j/2, Nat.log 2 A - Nat.log 2 (A/2^j) + (if 1 < A/2^j then 1 else 0)) =
    (A/2^(j+1), Nat.log 2 A - Nat.log 2 (A/2^(j+1))) := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.log_div_base]
  have : Nat.log 2 (A/2^j) ≤ Nat.log 2 A := Nat.log_mono_right (Nat.div_le_self _ _)
  split_ifs with h
  · have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (show 2^1 ≤ A/2^j by rw [pow_one]; omega)
    exact Prod.ext rfl (by omega)
  · rw [Nat.log_of_lt (show A/2^j < 2 by omega)]; exact Prod.ext rfl (by omega)
section
variable {ι : Type U} {m : Bool}
namespace Small
variable {B P Q : ι → ℕ}
lemma sub (h : Small B P) : Small B (fun i => P i-Q i) := h.mono fun _ => Nat.sub_le _ _
lemma div (h : Small B P) : Small B (fun i => P i/Q i) := h.mono fun _ => Nat.div_le_self _ _
lemma mod (h : Small B P) : Small B (fun i => P i%Q i) := h.mono fun _ => Nat.mod_le _ _
end Small
namespace Can
variable {s t : Ty} {x : ι → T s} {B W A Q : ι → ℕ}
lemma neg {cl} {z : ι→ℂ} (h : Can m B s (c cl) x z W) : Can m B s (c cl) x (fun i => -(z i)) W :=
  (sub zero h).congr fun _ => zero_sub _
section
variable (h : Can m B s w x A W) (k : Can m B s w x Q W) (hh : Small B A)
include h k hh
end

lemma wTwo (h : Can m B s w x A W) (hh : Small B A) (hq : Small B fun i => 2^A i) (ha : Dom W A) : Can m B s w x (fun i => 2^A i) W :=
  weaken (loop (W' := W) (uB := fun _ _ => 0) (v := fun _ j => 2^j) h (wc 1)
    ((wmul (snd second) (wc 2) ((hq.reindex During.i).mono fun d => by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) d.hj)).congr fun _ => (pow_succ _ _).symm) hh)
    ((((Dom.self W).add (Dom.self W)).add ha).trans (Dom.of_le fun i => by simp))
lemma logC (h : Can m B s w x A W) (hh : Small B A) (ha : Dom W A) : Can m B s w x (fun i => Nat.log 2 (A i)) W := by
  have hA := hh.reindex (During.i (n := A))
  exact weaken (congr (snd (loop (uB := fun _ _ => 0)
    (v := fun i j => (A i / 2^j, Nat.log 2 (A i) - Nat.log 2 (A i / 2^j))) h (congr (pair h (wc 0)) fun i => by simp)
    (congr (pair (wdiv (fst (snd second)) (wc 2) (hA.mono fun d => (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)))
      (wadd (snd (snd second)) (wlt (wc 1) (fst (snd second))) (hA.mono fun d =>
        (congrArg Prod.snd (log_step (A d.i) d.j)).le.trans ((Nat.sub_le _ _).trans (Nat.log_le_self _ _)))))
      fun d => log_step (A d.i) d.j) hh)) fun i => by
        simp [Nat.div_eq_of_lt (Nat.lt_pow_self (by norm_num : 1 < 2) .. : A i < 2 ^ A i)])
    ((((Dom.self W).add (Dom.self W)).add ha).trans (Dom.of_le fun i => by simp))
lemma natC (n : ℕ) : Can m B s sc x (fun _ => (n:ℂ)) W := by
  induction n with
  | zero => exact zero.congr fun _ => Nat.cast_zero.symm
  | succ n ih => exact (add ih one).congr fun _ => (Nat.cast_succ n).symm
lemma rat (z : ℚ) : Can m B s sc x (fun _ => (z:ℂ)) W := by
  have hn : Can m B s sc x (fun _ => ((z.num : ℤ) : ℂ)) W := by
    cases z.num with
    | ofNat n => exact (natC n).congr fun _ => (Int.cast_natCast n).symm
    | negSucc n => exact (neg (natC (n+1))).congr fun _ => (Int.cast_negSucc n).symm
  exact (mul hn (inv (natC z.den) fun _ => by simp)).congr
    fun _ => by rw [Rat.cast_def, div_eq_mul_inv]
section
variable {α β : ι → Type*} {L : ∀ i, Layout (α i)} {R : ∀ i, Layout (β i)}
  {u : ∀ i, α i × β i}
variable (h : Can m B s w x (fun i => ((L i).pair (R i)).loc (u i)) W) (k : Can m B s w x (fun i => (R i).n) W) (hs : Small B fun i => (L i).n*(R i).n)
include h k hs
end
end Can
end
lemma Small.during {ι : Type U} {B n : ι → ℕ} (h : Small B n) : Small (fun d : During n => B d.i) During.j :=
  let ⟨e, he⟩ := h; ⟨e, fun d => d.hj.le.trans (he d.i)⟩
end
end RAM
end OAI.PowerSaving
end

section
namespace OAI.PowerSaving
open Finset
namespace RAM
open Ty
noncomputable section
universe U V Z
structure Bench (m : Bool) (ι : Type U) where
  size : ι→ℕ
  tray : Ty
  env : ι → T tray
namespace Bench
section
variable {m : Bool} {ι : Type U} {κ : Type V} {μ : Type Z}
abbrev Moves (b : Bench m ι) (W : ι→ℕ) (t : Ty) (f : ι→T t) : Prop :=
  Can m b.size b.tray t b.env f W
abbrev PolyMoves (b : Bench m ι) (S : ι→ℕ) (t : Ty) (f : ι→T t) : Prop :=
  PolyCan m b.size S b.tray t b.env f
abbrev Computes (b : Bench m ι) := b.PolyMoves b.size
structure WordIn (b : Bench m ι) (S f : ι→ℕ) : Prop where
  dry : b.PolyMoves S w f
  small : Small b.size f
abbrev FreeWord (b : Bench m ι) := b.WordIn fun _ => 0
abbrev PolyWord (b : Bench m ι) := b.WordIn b.size
structure FreeReads (b : Bench m ι) (q : Bench m κ) (f : ι→κ) : Prop where
  prep : b.Moves (fun _ => 0) q.tray fun i => q.env (f i)
  covers : Small b.size fun i => q.size (f i)
structure PolyReads (b : Bench m ι) (q : Bench m κ) (f : ι→κ) : Prop where
  whtInputs : b.Computes q.tray (fun i => q.env (f i))
  size : Small b.size (fun i => q.size (f i))
def along (b : Bench m ι) (f : κ → ι) : Bench m κ :=
  ⟨fun i => b.size (f i), b.tray, fun i => b.env (f i)⟩
def extend (b : Bench m ι) (t : Ty) (x : ι→T t) : Bench m ι :=
  ⟨b.size,p b.tray t,fun i => (b.env i,x i)⟩
def onlyWhere (b : Bench m ι) (P : ι→Prop) : Bench m {i // P i} :=
  b.along Subtype.val
def scan (b : Bench m ι) (n : ι→ℕ) : Bench m (During n) :=
  (b.along During.i).extend w During.j
def climbs (b : Bench m ι) (n : ι→ℕ) (t : Ty) (x : ι → ℕ → T t) :
    Bench m (During n) :=
  (b.along During.i).extend (p w t) fun d => (d.j,x d.i d.j)
variable {b : Bench m ι} {q : Bench m κ} {z : Bench m μ} {s t : Ty} {S n : ι→ℕ} {f : ι→κ}
lemma Moves.transfer {P : κ→ℕ} {x : κ→T t} (h : q.Moves P t x) (g : b.FreeReads q f) : b.Moves (fun i => P (f i)) t fun i => x (f i) :=
  Can.mono (Can.pipe g.prep (Can.ambient (Can.reindex h f) g.covers)) fun _ => (Nat.zero_add _).le
lemma PolyMoves.transfer {S : κ→ℕ} {x : κ→T t} (h : q.PolyMoves S t x) (g : b.FreeReads q f) : b.PolyMoves (fun i => S (f i)) t fun i => x (f i) :=
  let ⟨d, h⟩ := h; ⟨d, Moves.transfer h g⟩
lemma pull (h : b.PolyReads q f) {x : κ→T t} (g : q.Computes t x) : b.Computes t (fun i => x (f i)) :=
  PolyCan.pipe h.whtInputs (PolyCan.weaken (PolyCan.reindex g f) h.size h.size)
lemma draw (h : b.PolyReads q f) {x} (g : q.PolyWord x) : b.PolyWord (fun i => x (f i)) :=
  ⟨pull h g.dry, (g.small.reindex f).trans h.size⟩
namespace FreeReads
lemma next (h : b.FreeReads q f) {p : κ→μ} (g : q.FreeReads z p) : b.FreeReads z fun i => p (f i) :=
  ⟨Moves.transfer g.prep h, (g.covers.reindex f).trans h.covers⟩
lemma extend (b : Bench m ι) (x : ι→T t) : (b.extend t x).FreeReads b id := ⟨Can.first, Small.self _⟩
lemma along (b : Bench m ι) (f : κ→ι) : (b.along f).FreeReads b f := ⟨Can.id, Small.self _⟩
lemma scan (b : Bench m ι) (n : ι→ℕ) : (b.scan n).FreeReads b During.i := ⟨Can.first, Small.self _⟩
lemma climbs (b : Bench m ι) (n : ι→ℕ) (x : ι → ℕ → T t) : (b.climbs n t x).FreeReads b During.i := ⟨Can.first, Small.self _⟩
lemma supply (h : b.FreeReads q f) (x : κ→T t) (hx : b.Moves (fun _ => 0) t (fun i => x (f i))) : b.FreeReads (q.extend t x) f :=
  ⟨Can.pair h.prep hx, h.covers⟩
lemma select {n : κ→ℕ} {f : ι→During n} (h : b.FreeReads q (fun i => (f i).i)) (g : b.Moves (fun _ => 0) w (fun i => (f i).j)) : b.FreeReads (q.scan n) f :=
  ⟨Can.pair h.prep g, h.covers⟩
end FreeReads
namespace PolyReads
lemma along (b : Bench m ι) (f : κ→ι) : (b.along f).PolyReads b f := ⟨PolyCan.id, Small.self _⟩
lemma next {g : κ→μ} (h : b.PolyReads q f) (j : q.PolyReads z g) : b.PolyReads z (fun i => g (f i)) :=
  ⟨pull h j.whtInputs, (j.size.reindex f).trans h.size⟩
lemma scan (b : Bench m ι) (n : ι→ℕ) : (b.scan n).PolyReads b During.i := ⟨PolyCan.first, Small.self _⟩
lemma climbs (b : Bench m ι) (n : ι→ℕ) (x : ι → ℕ → T t) : (b.climbs n t x).PolyReads b During.i := ⟨PolyCan.first, Small.self _⟩
lemma select {n : κ→ℕ} {f : ι → During n} (h : b.PolyReads q (fun i => (f i).i)) (g : b.Computes w (fun i => (f i).j)) : b.PolyReads (q.scan n) f :=
  ⟨PolyCan.pair h.whtInputs g, h.size⟩
end PolyReads
namespace WordIn
variable {x y : ι→ℕ}
lemma wc (n : ℕ) : b.WordIn S fun _ => n := ⟨PolyCan.wc n, Small.const _ n⟩
lemma congr (h : b.WordIn S x) (g : ∀ i,x i=y i) : b.WordIn S y := by cases funext g; exact h
lemma toMoves (h : b.FreeWord x) : b.Moves (fun _ => 0) w x := let ⟨_, h⟩ := h.dry; h.weaken (Dom.const _ _)
lemma grain (h : b.FreeWord x) (S : ι→ℕ) : b.WordIn S x := ⟨h.toMoves.toPoly S, h.small⟩
lemma transfer {S x : κ→ℕ} (h : q.WordIn S x) (g : b.FreeReads q f) : b.WordIn (fun i => S (f i)) fun i => x (f i) :=
  ⟨PolyMoves.transfer h.dry g, (h.small.reindex f).trans g.covers⟩
lemma lin {F : ι → ℕ} (h : b.WordIn S x) (g : Small S x) (G : ∀ W, b.Moves W w x → Dom W x → b.Moves W w F)
    (hF : Small b.size F) : b.WordIn S F := by
  obtain ⟨d, hd⟩ := h.dry; obtain ⟨e, he⟩ := g
  exact ⟨⟨d+e, G _ (PolyCan.up hd (Nat.le_add_right _ _))
    (Dom.of_le fun i => (he i).trans (Small.pow_mono_degree _ (Nat.le_add_left _ _)))⟩, hF⟩
lemma logtwo (h : b.WordIn S x) (g : Small S x) : b.WordIn S fun i => Nat.log 2 (x i) :=
  h.lin g (fun _ a => Can.logC a h.small) (h.small.mono fun _ => Nat.log_le_self _ _)
lemma twoPow (h : b.WordIn S n) (k : Small S n) (j : Small b.size fun i => 2^n i) : b.WordIn S fun i => 2^n i :=
  h.lin k (fun _ a => Can.wTwo a h.small j) j
section
variable (h : b.WordIn S x) (g : b.WordIn S y)
include h g
lemma add : b.WordIn S fun i => x i+y i := let hs := h.small.add g.small; ⟨PolyCan.wadd h.dry g.dry hs, hs⟩
lemma sub : b.WordIn S fun i => x i-y i := ⟨PolyCan.wsub h.dry g.dry h.small.sub, h.small.sub⟩
lemma mul : b.WordIn S fun i => x i*y i := let hs := h.small.mul g.small; ⟨PolyCan.wmul h.dry g.dry hs, hs⟩
lemma div : b.WordIn S fun i => x i/y i := ⟨PolyCan.wdiv h.dry g.dry h.small.div, h.small.div⟩
lemma residue : b.WordIn S fun i => x i%y i := ⟨PolyCan.wmod h.dry g.dry h.small.mod, h.small.mod⟩
lemma cmp : b.WordIn S fun i => if x i<y i then 1 else 0 :=
  ⟨PolyCan.wlt h.dry g.dry, (Small.const _ 1).mono fun _ => by split <;> omega⟩
lemma minimum : b.WordIn S fun i => min (x i) (y i) := ((h.sub (h.sub g)).congr fun _ => Nat.sub_sub_eq_min _ _)
end
end WordIn
lemma scanIndex (h : b.WordIn S n) : (b.scan n).WordIn (fun i => S i.i) During.j := ⟨PolyCan.second, h.small.during⟩
lemma climbIndex (h : b.WordIn S n) (x : ι → ℕ → T t) : (b.climbs n t x).WordIn (fun i => S i.i) During.j := ⟨PolyCan.fst PolyCan.second, h.small.during⟩
lemma PolyMoves.token (b : Bench m ι) (n S : ι→ℕ) (x : ι → ℕ → T t) : (b.climbs n t x).PolyMoves (fun i => S i.i) t fun i => x i.i i.j :=
  PolyCan.snd PolyCan.second
lemma newestMoves {W} (b : Bench m ι) (x : ι→T t) : (b.extend t x).Moves W t x := Can.second
lemma tokenNow (b : Bench m ι) (n : ι→ℕ) (x : ι → ℕ → T t) : (b.climbs n t x).Moves (fun _ => 0) t (fun i => x i.i i.j) :=
  Can.snd Can.second
section
variable (h : b.WordIn S n) (k : Small S n)
include h k
lemma loopPoly (x : ι → ℕ → T t) (g : b.PolyMoves S t fun i => x i 0) (j : (b.climbs n t x).PolyMoves (fun i => S i.i) t fun i => x i.i (i.j+1)) : b.PolyMoves S t fun i => x i (n i) :=
  PolyCan.loop h.dry g j h.small k
lemma tabPoly (x : ι→ℕ→T t) (g : (b.scan n).PolyMoves (fun i => S i.i) t fun i => x i.i i.j) : b.PolyMoves S (a t) fun i => Tape.tab (n i) (x i) :=
  PolyCan.tab h.dry g h.small k
end
lemma tab (h : b.PolyWord n) (x : ι→ℕ→T t) (g : (b.scan n).Computes t fun i => x i.i i.j) : b.Computes (a t) fun i => Tape.tab (n i) (x i) := tabPoly h h.2 x g
lemma loop (h : b.PolyWord n) (x : ι → ℕ → T t) (g : b.Computes t fun i => x i 0) (k : (b.climbs n t x).Computes t fun d => x d.i (d.j+1)) : b.Computes t fun i => x i (n i) := loopPoly h h.2 x g k
section
variable {u : ι → ℕ → ℕ} (h : b.FreeWord n)
include h
lemma arrayM (f : ι→ℕ→T t) (hs : (b.scan n).Moves (fun d => u d.i d.j) t (fun d => f d.i d.j)) : b.Moves (fun i => n i + ∑ j ∈ range (n i), u i j) (a t) (fun i => Tape.tab (n i) (f i)) :=
  Can.mono (Can.tab (uB := u) h.toMoves hs h.small) fun _ => by simp
lemma arrayNow (f : ι→ℕ→T t) (hs : (b.scan n).Moves (fun _ => 0) t (fun d => f d.i d.j)) : b.Moves n (a t) (fun i => Tape.tab (n i) (f i)) :=
  Can.mono (Can.tab (uB := fun _ _ => 0) h.toMoves hs h.small) fun _ => by simp
lemma scatterNow (f : ι → ℕ → ℕ × T t) (hs : (b.scan n).Moves (fun _ => 0) (p w t) (fun d => f d.i d.j)) : b.Moves n (a t) (fun i => Tape.sow (n i) (n i) t.blank (f i)) :=
  Can.weaken (Can.sow (uB := fun _ _ => 0) h.toMoves h.toMoves hs h.small h.small) ⟨3, fun i => by simp; omega⟩
lemma repeatM (f : ι → ℕ → T t) (hb : b.Moves (fun _ => 0) t fun i => f i 0) (hh : (b.climbs n t f).Moves (fun d => u d.i d.j) t fun d => f d.i (d.j+1)) : b.Moves (fun i => n i+∑ j ∈ range (n i), u i j) t fun i => f i (n i) :=
  Can.mono (Can.loop (uB := u) h.toMoves hb hh h.small) fun _ => by simp
lemma FreeWord.logM : b.Moves n w fun i => Nat.log 2 (n i) := Can.logC (h.toMoves.anyCost (V := n)) h.small (Dom.self n)
lemma FreeWord.numeralM : b.Moves n sc fun i => (n i:ℂ) :=
  Can.mono (repeatM (u := fun _ _ => 0) h (fun _ j => (j : T sc)) (Can.zero.congr fun _ => Nat.cast_zero.symm)
    ((Can.add (tokenNow (t := sc) b n fun _ j => (j : ℂ)) Can.one).congr fun _ => (Nat.cast_succ _).symm)) fun _ => by simp
end
lemma restricted (b : Bench m ι) (p : ι→Prop) : (b.onlyWhere p).PolyReads b Subtype.val := PolyReads.along b Subtype.val
def Decides (b : Bench m ι) (P : ι→Prop) : Prop :=
  ∃ x : ι→ℕ, b.PolyWord x ∧ ∀ i, P i ↔ x i ≠ 0
namespace Decides
variable {P Q : ι→Prop}
lemma of_iff (h : b.Decides P) (e : ∀ i, Q i ↔ P i) : b.Decides Q :=
  let ⟨z, hz, hz'⟩ := h; ⟨z, hz, fun i => (e i).trans (hz' i)⟩
lemma lt {x y} (h : b.PolyWord x) (g : b.PolyWord y) : b.Decides (fun i => x i < y i) :=
  ⟨_, h.cmp g, fun _ => by beta_reduce; split_ifs with hl <;> simp [hl]⟩
lemma neg (h : b.Decides P) : b.Decides (fun i => ¬ P i) :=
  let ⟨z, hz, hz'⟩ := h
  ⟨_, (WordIn.wc 1).sub hz, fun i => by beta_reduce; rw [hz' i]; constructor <;> intro <;> omega⟩
lemma le {x y} (h : b.PolyWord x) (g : b.PolyWord y) : b.Decides (fun i => x i ≤ y i) :=
  (neg (lt g h)).of_iff fun _ => Nat.not_lt.symm
lemma both (h : b.Decides P) (g : b.Decides Q) : b.Decides (fun i => P i ∧ Q i) :=
  let ⟨z, hz, hz'⟩ := h; let ⟨z', gz, gz'⟩ := g
  ⟨_, hz.mul gz, fun i => (and_congr (hz' i) (gz' i)).trans mul_ne_zero_iff.symm⟩
lemma eq {x y} (h : b.PolyWord x) (g : b.PolyWord y) : b.Decides (fun i => x i=y i) :=
  (both (le h g) (le g h)).of_iff fun _ => le_antisymm_iff
end Decides
lemma branchM {P : ι→Prop} [DecidablePred P] {x y : ι→T t} (h : b.Decides P) (a : (b.onlyWhere P).Computes t (fun i => x i.val)) (c : (b.onlyWhere (fun i => ¬ P i)).Computes t (fun i => y i.val)) : b.Computes t (fun i => if P i then x i else y i) := by
  obtain ⟨z, hz, hP⟩ := h
  refine PolyCan.testz hz.dry ?_ ?_
  · exact PolyCan.cong (PolyCan.reindex c fun i : {i // z i = 0} => ⟨i.1, fun h => (hP i.1).1 h i.2⟩)
      (fun _ => rfl) fun i => (if_neg fun h => (hP i.1).1 h i.2).symm
  · exact PolyCan.cong (PolyCan.reindex a fun i : {i // z i ≠ 0} => ⟨i.1, (hP i.1).2 i.2⟩)
      (fun _ => rfl) fun i => (if_pos ((hP i.1).2 i.2)).symm
lemma branchN {P : ι→Prop} [DecidablePred P] {x y : ι→ℕ} (h : b.Decides P) (a : (b.onlyWhere P).PolyWord (fun i => x i.val)) (c : (b.onlyWhere (fun i => ¬ P i)).PolyWord (fun i => y i.val)) : b.PolyWord (fun i => if P i then x i else y i) := by
  obtain ⟨d, hd⟩ := a.small; obtain ⟨e, he⟩ := c.small
  refine ⟨branchM h a.dry c.dry, d+e, fun i => ?_⟩
  beta_reduce; split_ifs with hp
  · exact (hd ⟨i, hp⟩).trans (Small.pow_mono_degree _ (Nat.le_add_right _ _))
  · exact (he ⟨i, hp⟩).trans (Small.pow_mono_degree _ (Nat.le_add_left _ _))
lemma iteN {P : ι→Prop} [DecidablePred P] {x y : ι→ℕ} (h : b.Decides P) (a : b.PolyWord x) (c : b.PolyWord y) : b.PolyWord (fun i => if P i then x i else y i) :=
  branchN h (draw (restricted b P) a) (draw (restricted b _) c)
end
end Bench
end
end RAM
end OAI.PowerSaving
end

namespace OAI.PowerSaving.RAM.Bench
open Finset Ty
noncomputable section
universe U
theorem geometricLoop {m : Bool} {ι : Type U} {b : Bench m ι} {k : ι → ℕ}
    {t : Ty} (radix : ℕ) (hradix : 2 ≤ radix) (v : ι → ℕ → T t)
    (hk : b.FreeWord k) (initial : b.Moves (fun _ => 0) t fun i => v i 0)
    (step : (b.climbs k t v).Moves (fun d => radix^(d.j+1)) t
      fun d => v d.i (d.j+1)) :
    b.Moves (fun i => radix^k i) t fun i => v i (k i) := by
  have geom : ∀ n, (∑ j ∈ range n, radix^(j+1)) ≤ 2*radix^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      have hl : 2*radix^n ≤ radix^n*radix := by
        simpa [Nat.mul_comm] using Nat.mul_le_mul_left (radix^n) hradix
      omega
  refine (repeatM (u := fun _ j => radix^(j+1)) hk v initial step).weaken ⟨3, fun i => ?_⟩
  have hg := geom (k i)
  have hn : k i < radix^k i := Nat.lt_pow_self (n := k i) (by omega)
  change k i + (∑ j ∈ range (k i), radix^(j+1)) + 1 ≤ 3*(radix^k i+1)
  omega
end
end OAI.PowerSaving.RAM.Bench

namespace OAI.PowerSaving
open RAM RAM.Ty
noncomputable section
universe U V
namespace RAM.Bench
variable {m : Bool} {ι : Type U} {α : ι → Type V} {b : Bench m ι}



section
variable {t : Ty} {N K Q : ι → ℕ}



end

end RAM.Bench
end
end OAI.PowerSaving

end

section

section
namespace OAI.PowerSaving.RAM.Bench
open Ty Finset
noncomputable section
universe U
variable {ι : Type U} {m : Bool} {b : Bench m ι} {k : ι→ℕ} {t : Ty}

lemma tape_congr_sized {n : ℕ} {α : Type*} {f g : ℕ→α} (h : ∀ j<n,f j=g j) :
    Tape.tab n f=Tape.tab n g :=
  congrArg (Tape.mk n) (funext fun j => h j j.2)
def tablePow (z : ℂ) (k : ℕ) : T (a sc) :=
  Tape.tab (2^k) fun i => z^i

lemma doublingTable {f : ι → ℕ → ℕ → T t} {E O : ι → T t → T t} (h : b.FreeWord k)
    (g : Small b.size fun i => 2^k i) (h0 : b.Moves (fun _ => 0) t fun i => f i 0 0)
    (hE : ∀ {κ : Type U} (q : Bench m κ) (p : κ → ι), q.FreeReads b p → ∀ y : κ → T t,
      q.Moves (fun _ => 0) t y → q.Moves (fun _ => 0) t fun x => E (p x) (y x))
    (hO : ∀ {κ : Type U} (q : Bench m κ) (p : κ → ι), q.FreeReads b p → ∀ y : κ → T t,
      q.Moves (fun _ => 0) t y → q.Moves (fun _ => 0) t fun x => O (p x) (y x))
    (hstep : ∀ i j r, f i (j+1) r = if r%2=0 then E i (f i j (r/2)) else O i (f i j (r/2))) :
    b.Moves (fun i => 2^k i) (a t) fun i => Tape.tab (2^k i) (f i (k i)) := by
  let Tb : ι → ℕ → Tape (T t) := fun i j => Tape.tab (2^j) (f i j)
  let c := b.climbs k (a t) Tb
  have tk := tokenNow (t := a t) b k Tb
  have init : b.Moves (fun _ => 0) (a t) fun i => Tb i 0 :=
    Can.weaken (arrayNow (WordIn.wc 1) (fun i _ => f i 0 0) (Moves.transfer h0 (FreeReads.scan b _)))
      (Dom.const _ 1) |>.congr fun i => tape_congr_sized fun j hj => by
        rw [Nat.lt_one_iff.1 hj]
  have gs : Small c.size fun d => 2^d.j := (g.reindex During.i).mono fun d => Nat.pow_le_pow_right (by norm_num) d.hj.le
  have hn : c.FreeWord fun d => 2^(d.j+1) :=
    (WordIn.mul ⟨(Can.len tk gs).toPoly _, gs⟩ (WordIn.wc 2)).congr fun d => (pow_succ _ _).symm
  have inst := (FreeReads.scan c fun d => 2^(d.j+1)).next (FreeReads.climbs (t := a t) b k Tb)
  have rj := scanIndex hn
  have y := (Moves.transfer tk (FreeReads.scan c _)).pick (fun e r => f e.i.i e.i.j r)
    (rj.div (WordIn.wc 2)).toMoves fun e => by
      have : e.j < 2^(e.i.j+1) := e.hj; show e.j / 2 < 2^e.i.j; rw [pow_succ'] at this
      exact Nat.div_lt_of_lt_mul this
  have body : c.Moves (fun d => 2^(d.j+1)) (a t) fun d => Tb d.i (d.j+1) :=
    (arrayNow hn (fun d r => if r%2=0 then E d.i (f d.i d.j (r/2)) else O d.i (f d.i d.j (r/2))) (Can.branch (rj.residue (WordIn.wc 2)).toMoves (hE _ _ inst _ y) (hO _ _ inst _ y))).congr
      fun d => congrArg _ (funext fun r => (hstep d.i d.j r).symm)
  exact geometricLoop (t := a t) 2 (by decide) Tb h init body
lemma powTable_moves (h : b.FreeWord k)
    (g : Small b.size fun i => 2^k i) {z : ι→ℂ} (hz : b.Moves (fun _ => 0) sc z) :
    b.Moves (fun i => 2^k i) (a sc) fun i => tablePow (z i) (k i) := by
  unfold tablePow; exact doublingTable (f := fun i _ r => z i ^ r) (E := fun _ y => y*y) (O := fun i y => z i * (y*y)) h g
    (Can.one.congr fun _ => (pow_zero _).symm)
    (fun _ _ _ _ hy => Can.mul hy hy) (fun _ _ hp _ hy => Can.mul (Moves.transfer hz hp) (Can.mul hy hy))
    fun i _ r => by
      obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' r
      · rw [ite_eq_left (Nat.mul_mod_right 2 q), Nat.mul_div_cancel_left q two_pos]; ring
      · rw [ite_eq_right (by rw [Nat.mul_add_mod]; exact one_ne_zero),
          show (2*q+1)/2 = q from (Nat.mul_add_div two_pos q 1).trans (Nat.add_zero q)]; ring

end
end OAI.PowerSaving.RAM.Bench
end

section
namespace ProResearch.PaidMetadata
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty Finset
noncomputable section
universe U

theorem sqrt_counter_step (x j : ℕ) :
    (if (min j (Nat.sqrt x)+1)*(min j (Nat.sqrt x)+1)<x+1
      then min j (Nat.sqrt x)+1 else min j (Nat.sqrt x))=
        min (j+1) (Nat.sqrt x) := by
  by_cases hj : j<Nat.sqrt x
  · have next : j+1≤Nat.sqrt x := by omega
    have check : (j+1)*(j+1)<x+1 := by
      exact Nat.lt_succ_iff.mpr (Nat.le_sqrt.mp next)
    rw [min_eq_left hj.le,ite_eq_left check,min_eq_left next]
  · have old : Nat.sqrt x≤j := by omega
    have check : ¬(Nat.sqrt x+1)*(Nat.sqrt x+1)<x+1 := by
      intro h
      have impossible := Nat.le_sqrt.mpr (Nat.lt_succ_iff.mp h)
      omega
    rw [min_eq_right old,ite_eq_right check,min_eq_right (by omega)]

variable {mode : Bool} {ι : Type U} {b : Bench mode ι}

theorem integer_sqrt_moves {x : ι → ℕ} (hx : b.FreeWord x) :
    b.Moves x w (fun i => Nat.sqrt (x i)) := by
  let state (i : ι) (j : ℕ) : T w := min j (Nat.sqrt (x i))
  let B := b.climbs x w state
  have original : B.FreeReads b During.i := FreeReads.climbs b x state
  have saved := tokenNow (t:=w) b x state
  have old : B.FreeWord (fun e => state e.i e.j) :=
    ⟨saved.toPoly _,(hx.small.reindex During.i).mono fun e =>
      (Nat.min_le_right _ _).trans (Nat.sqrt_le_self _)⟩
  have candidate := old.add (.wc 1)
  have limit := (hx.transfer original).add (.wc 1)
  have initial : b.Moves (fun _ => 0) w (fun i => state i 0) :=
    (Can.wc 0).congr fun i => by simp [state]
  have step : B.Moves (fun _ => 0) w (fun e => state e.i (e.j+1)) := by
    refine (Can.branch ((candidate.mul candidate).cmp limit).toMoves
      old.toMoves candidate.toMoves).congr fun e => ?_
    change (if (if (state e.i e.j+1)*(state e.i e.j+1)<x e.i+1 then 1 else 0)=0
      then state e.i e.j else state e.i e.j+1)=state e.i (e.j+1)
    have native := sqrt_counter_step (x e.i) e.j
    dsimp only [state]
    by_cases h : (min e.j (Nat.sqrt (x e.i))+1)*(min e.j (Nat.sqrt (x e.i))+1)<x e.i+1
    · simpa only [h,ite_true,one_ne_zero,ite_false] using native
    · simpa only [h,ite_false,ite_true] using native
  have run := repeatM (t:=w) (u:=fun _ _ => 0) hx state initial step
  simpa only [sum_const_zero,add_zero] using run.congr
    (fun i => by dsimp only [state];exact min_eq_right (Nat.sqrt_le_self _))

end
end ProResearch.PaidMetadata
end

end

section

namespace Pro9.B10.Sparse
open Finset
set_option maxHeartbeats 650000
noncomputable section

abbrev Wire (W B : ℕ) := Fin W → Fin 8 → Fin B
variable {W B : ℕ}

def contacts (g : Wire W B) (S : Finset (Fin W)) :=
  (S ×ˢ (univ : Finset (Fin 8))).image (fun p => g p.1 p.2)

def Expands (g : Wire W B) : Prop :=
  ∀ S : Finset (Fin W), 0<S.card → 65536*S.card≤W → 5*S.card < (contacts g S).card

private theorem choose_bound (n j : ℕ) : n.choose j * j^j ≤ (4*n)^j := by
  have l : j^j ≤ 4^j * j.factorial := by
    have a := Nat.choose_le_two_pow (j+j) j
    rw [pow_add,←mul_pow] at a
    calc
      _ ≤ (j+j).descFactorial j := by
        have aux (t : ℕ) (ht : t ≤ j) : j^t ≤ (j+j).descFactorial t := by
          induction t with
          | zero => simp
          | succ t ih =>
            rw [Nat.descFactorial_succ,pow_succ']
            exact Nat.mul_le_mul (by omega) (ih (by omega))
        exact aux j le_rfl
      _ = (j+j).choose j * j.factorial := by rw [Nat.descFactorial_eq_factorial_mul_choose,mul_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ a
  calc
    _ ≤ n.choose j * (4^j * j.factorial) := Nat.mul_le_mul_left _ l
    _ = 4^j * n.descFactorial j := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ _ := by rw [mul_pow];exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow ..)

private theorem factor_bound {j : ℕ} (size : W=8*B) (small : 65536*j≤W) :
    2*(4*W)*(4*B)^5*(5*j)^3 ≤ j*B^8 := by
  have h : 8192*j ≤ B := by omega
  have t := Nat.pow_le_pow_left h 2
  rw [size]
  calc
    _ = 8192000*j^2 * (j*B^6) := by ring
    _ ≤ B^2 * (j*B^6) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by ring

private theorem layer_bound {j : ℕ} (hj : 0<j) (size : W=8*B) (small : 65536*j≤W) :
    2^j * (W.choose j * (B.choose (5*j) * ((5*j)^(8*j)*B^(8*(W-j))))) ≤ B^(8*W) := by
  have h : j≤W := by omega
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<j^j)
  calc
    _ = 2^j * (W.choose j * j^j) * (B.choose (5*j)*(5*j)^(5*j)) *
        (5*j)^(3*j) * B^(8*(W-j)) := by
      rw [show 8*j=5*j+3*j by omega, pow_add];ring
    _ ≤ 2^j * (4*W)^j * (4*B)^(5*j) * (5*j)^(3*j) * B^(8*(W-j)) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (choose_bound W j)) (choose_bound B _)))
    _ = (2*(4*W)*(4*B)^5*(5*j)^3)^j * B^(8*(W-j)) := by
      simp only [mul_pow,pow_mul]
    _ ≤ (j*B^8)^j * B^(8*(W-j)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (factor_bound size small) j)
    _ = _ := by
      rw [mul_pow,←pow_mul,mul_assoc,←pow_add,show 8*j+8*(W-j)=8*W by omega,mul_comm]

private def confined (S : Finset (Fin W)) (Q : Finset (Fin B)) :=
  univ.filter fun g : Wire W B => contacts g S ⊆ Q

private theorem confined_bound (S : Finset (Fin W)) (Q : Finset (Fin B)) :
    (confined S Q).card ≤ Q.card^(8*S.card) * B^(8*(W-S.card)) := by
  classical
  let f : ↥(confined S Q) → (↥S → Fin 8 → ↥Q) × (↥(Sᶜ) → Fin 8 → Fin B) :=
    fun g => (fun i j => ⟨g.val i.val j,(mem_filter.mp g.property).2
      (mem_image.mpr ⟨(i.val,j),mem_product.mpr ⟨i.property,mem_univ _⟩,rfl⟩)⟩,
      fun i => g.val i.val)
  have inj : Function.Injective f := by
    intro g h e
    apply Subtype.ext
    funext i j
    by_cases a : i∈S
    · exact congrArg (fun x => (x.1 ⟨i,a⟩ j).val) e
    · exact congrArg (fun x => x.2 ⟨i,mem_compl.mpr a⟩ j) e
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    card_compl,←pow_mul] using Fintype.card_le_of_injective f inj

private def layer (W B j : ℕ) : Finset (Wire W B) :=
  (univ.powersetCard j).biUnion fun S =>
    (univ.powersetCard (5*j)).biUnion fun Q => confined S Q

private theorem layer_card {j : ℕ} (hj : 0<j) (size : W=8*B) (small : 65536*j≤W) :
    2^j*(layer W B j).card ≤ B^(8*W) := by
  apply le_trans _ (layer_bound hj size small)
  apply Nat.mul_le_mul_left
  let ss := (univ : Finset (Fin W)).powersetCard j
  let qq := (univ : Finset (Fin B)).powersetCard (5*j)
  have sc : ss.card=W.choose j := by simp [ss]
  have qc : qq.card=B.choose (5*j) := by simp [qq]
  unfold layer
  apply card_biUnion_le.trans
  rw [←sc,←qc]
  apply sum_le_card_nsmul
  intro S hS
  apply card_biUnion_le.trans
  apply sum_le_card_nsmul
  intro Q hQ
  have h := confined_bound S Q
  rw [(mem_powersetCard.mp hS).2,(mem_powersetCard.mp hQ).2] at h
  exact h

private theorem strict_sum {f : ℕ → ℕ} {N : ℕ} (hN : 0<N)
    (n : ℕ) (h : ∀ i<n, 2^(i+1)*f i ≤ N) : ∑ i ∈ range n, f i < N := by
  have a (m : ℕ) (hm : m≤n) : 2^m * (∑ i ∈ range m, f i) + N ≤ 2^m*N := by
    induction m with
    | zero => simp
    | succ m ih =>
      have b := h m hm
      have c := ih (by omega)
      rw [sum_range_succ,pow_succ]
      rw [pow_succ] at b
      nlinarith
  exact lt_of_mul_lt_mul_left (a:=2^n)
    ((Nat.lt_add_of_pos_right hN).trans_le (a n le_rfl)) (Nat.zero_le _)

theorem exists_wire (size : W=8*B) (positive : 0<B) : ∃ g : Wire W B, Expands g := by
  let n := W/65536
  let bad := (range n).biUnion fun i => layer W B (i+1)
  have cap : bad.card < (univ : Finset (Wire W B)).card := by
    have total : (univ : Finset (Wire W B)).card = B^(8*W) := by
      simp only [card_univ,Wire,Fintype.card_fun,Fintype.card_fin,←pow_mul]
    rw [total]
    exact card_biUnion_le.trans_lt (strict_sum (by positivity) n (fun i hi =>
      layer_card (Nat.succ_pos i) size (by unfold n at hi;omega)))
  obtain ⟨g,_,hg⟩ := exists_mem_notMem_of_card_lt_card cap
  refine ⟨g,fun S hs small => ?_⟩
  by_contra! few
  have fit : 5*S.card ≤ (univ : Finset (Fin B)).card := by
    rw [card_univ,Fintype.card_fin]
    omega
  obtain ⟨Q,hQ,uQ,sQ⟩ := exists_subsuperset_card_eq (subset_univ (contacts g S)) few fit
  apply hg
  refine mem_biUnion.mpr ⟨S.card-1,mem_range.mpr (by unfold n;omega),?_⟩
  rw [Nat.sub_add_cancel hs]
  exact mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
    mem_biUnion.mpr ⟨Q,mem_powersetCard.mpr ⟨uQ,sQ⟩,mem_filter.mpr ⟨mem_univ _,hQ⟩⟩⟩

end
end Pro9.B10.Sparse

end

section

namespace Pro9.B10.Sparse
open Finset
noncomputable section
set_option maxHeartbeats 460000

variable {W B : ℕ} (g : Wire W B)
abbrev Edge (W : ℕ) := Fin W × Fin 8
abbrev rows (S : Finset (Fin W)) := S ×ˢ (univ : Finset (Fin 8))
abbrev dest (e : Edge W) := g e.1 e.2
def fiber (S : Finset (Fin W)) (b : Fin B) :=
  (rows S).filter fun e => dest g e = b

def picks (S : Finset (Fin W)) (i : Fin W) :=
  univ.filter fun j : Fin 8 => (fiber g S (g i j)).card = 1

def peel (S : Finset (Fin W)) := S.filter fun i => picks g S i = ∅

theorem peel_subset (S : Finset (Fin W)) : peel g S ⊆ S := filter_subset _ S

theorem sum_degree {S T : Finset (Fin W)} (ht : T⊆S) :
    ∑ b ∈ contacts g S, (fiber g T b).card = T.card * 8 := by
  have f : Set.MapsTo (dest g) ↑(rows T) ↑(contacts g S) := by
    intro a ha
    exact mem_image.mpr ⟨a,mem_product.mpr
      ⟨ht (mem_product.mp ha).1,mem_univ _⟩,rfl⟩
  exact (card_eq_sum_card_fiberwise f).symm.trans (by simp [rows])

theorem peel_shrink (hex : Expands g) (S : Finset (Fin W)) (hs : 65536*S.card≤W) :
    4*(peel g S).card ≤ 3*S.card := by
  have hp := peel_subset g S
  by_cases empty : S.card = 0
  · have := card_le_card hp;omega
  have wide := hex S (by omega) hs
  have bound : ∑ b ∈ contacts g S, (2+(fiber g (peel g S) b).card) ≤
      ∑ b ∈ contacts g S, 2*(fiber g S b).card := by
    apply sum_le_sum
    intro b hb
    have one : 0 < (fiber g S b).card := by
      obtain ⟨e,he,eq⟩ := mem_image.mp hb
      exact card_pos.mpr ⟨e,mem_filter.mpr ⟨he,eq⟩⟩
    have le : (fiber g (peel g S) b).card ≤ (fiber g S b).card := by
      apply card_le_card
      intro e he
      obtain ⟨a,c⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hp (mem_product.mp a).1,mem_univ _⟩,c⟩
    by_cases eq : (fiber g S b).card=1
    · have z : (fiber g (peel g S) b).card = 0 := by
        by_contra! nz
        obtain ⟨⟨i,j⟩,he⟩ := card_pos.mp (Nat.pos_of_ne_zero nz)
        obtain ⟨a,c⟩ := mem_filter.mp he
        have no := (mem_filter.mp (mem_product.mp a).1).2
        have yes : j ∈ picks g S i := mem_filter.mpr
          ⟨mem_univ _, by change g i j=b at c; rw [c,eq]⟩
        simp [no] at yes
      omega
    · omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_degree g hp,←mul_sum,
    sum_degree g (Subset.refl _)] at bound
  omega

def pending (S : Finset (Fin W)) : ℕ → Finset (Fin W)
  | 0 => S
  | t+1 => peel g (pending S t)

theorem pending_subset (S : Finset (Fin W)) (t : ℕ) : pending g S t ⊆ S := by
  induction t with
  | zero => exact Subset.refl _
  | succ t ih => exact (peel_subset g _).trans ih

theorem terminal (hex : Expands g) {a : ℕ} (size : W=2^a) (S : Finset (Fin W))
    (hs : 65536*S.card≤W) : pending g S (3*(a+1))=∅ := by
  have step t : 4*(pending g S (t+1)).card ≤ 3*(pending g S t).card :=
    peel_shrink g hex _ ((Nat.mul_le_mul_left _ (card_le_card
      (pending_subset g S t))).trans hs)
  have shrink t : 2*(pending g S (t+1+1+1)).card ≤ (pending g S t).card := by
    have := step t
    have := step (t+1)
    have := step (t+1+1)
    omega
  have geometric (n : ℕ) : 2^n * (pending g S (3*n)).card ≤ S.card := by
    induction n with
    | zero => simp [pending]
    | succ n ih =>
      rw [pow_succ,mul_assoc,Nat.mul_succ]
      exact (Nat.mul_le_mul_left _ (shrink (3*n))).trans ih
  have bound := geometric (a+1)
  rw [pow_succ,←size] at bound
  apply card_eq_zero.mp
  by_contra! pos
  have := Nat.le_mul_of_pos_right (W*2) (Nat.pos_of_ne_zero pos)
  have w : 0<W := by rw [size];positivity
  omega

def pivot (S : Finset (Fin W)) (i : Fin W) (j : Fin 8) : Prop :=
  i∈S ∧ j∈picks g S i ∧ ∀ k∈picks g S i,j≤k

instance (S : Finset (Fin W)) (i : Fin W) (j : Fin 8) : Decidable (pivot g S i j) := by
  unfold pivot
  infer_instance

theorem pivot_exists {S : Finset (Fin W)} {i : Fin W} (hi : i∈S) (done : i∉peel g S) :
    ∃ j : Fin 8, pivot g S i j := by
  have ex : (picks g S i).Nonempty := nonempty_iff_ne_empty.mpr
    (fun h => done (mem_filter.mpr ⟨hi,h⟩))
  obtain ⟨j,hj,low⟩ := exists_min_image (picks g S i) id ex
  exact ⟨j,hi,hj,low⟩

theorem pivot_unique {S : Finset (Fin W)} {i : Fin W} {j k : Fin 8}
    (hj : pivot g S i j) (hk : pivot g S i k) : j=k :=
  le_antisymm (hj.2.2 _ hk.2.1) (hk.2.2 _ hj.2.1)

theorem pivot_only {S : Finset (Fin W)} {i : Fin W} {j : Fin 8} (h : pivot g S i j)
    {e : Edge W} (he : e∈rows S) (hd : dest g e=g i j) : e=(i,j) :=
  card_le_one.mp (mem_filter.mp h.2.1).2.le e (mem_filter.mpr ⟨he,hd⟩)
    (i,j) (mem_filter.mpr ⟨mem_product.mpr ⟨h.1,mem_univ _⟩,rfl⟩)

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open Finset
noncomputable section
set_option maxHeartbeats 350000

def digit (d z j : ℕ) : Fin (2^d) :=
  ⟨z / 2^(d*j) % 2^d, Nat.mod_lt _ (by positivity)⟩

theorem exists_digits (d : ℕ) {n : ℕ} (x : Fin n → Fin (2^d)) :
    ∃ z < 2^(d*n), ∀ j : Fin n, digit d z j.val = x j := by
  induction n with
  | zero => exact ⟨0,by simp,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨t,ht,good⟩ := ih (fun j => x j.succ)
    let u := (x 0).val
    have hu : u < 2^d := (x 0).isLt
    refine ⟨u + 2^d*t,?_,?_⟩
    · rw [Nat.mul_succ,Nat.add_comm (d*n),pow_add]
      exact (Nat.add_lt_add_right hu _).trans_le (by
        rw [Nat.add_comm,←Nat.mul_succ]; exact Nat.mul_le_mul_left _ ht)
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · apply Fin.ext
        simp [digit,Nat.mod_eq_of_lt hu,u]
      · rw [←good i]
        apply Fin.ext
        simp only [digit,Fin.val_succ,Nat.mul_succ,Nat.add_comm (d*i.val),pow_add,
          ←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity : 0<2^d),
          Nat.div_eq_of_lt hu,zero_add]

def unpack (W d z : ℕ) : Wire W (2^d) := fun i j =>
  digit d z (finProdFinEquiv (i,j)).val

theorem exists_unpack {W d : ℕ} (g : Wire W (2^d)) :
    ∃ z < 2^(d*(W*8)), unpack W d z = g := by
  obtain ⟨z,hz,h⟩ := exists_digits d (fun k : Fin (W*8) =>
    dest g (finProdFinEquiv.symm k))
  refine ⟨z,hz,?_⟩
  funext i j
  rw [unpack,h (finProdFinEquiv (i,j)),Equiv.symm_apply_apply]

def mask (W z : ℕ) := univ.filter fun j : Fin W => (digit 1 z j.val).val = 1

theorem exists_mask {W : ℕ} (S : Finset (Fin W)) : ∃ z < 2^W, mask W z = S := by
  obtain ⟨z,hz,h⟩ := exists_digits 1 (fun k : Fin W =>
    ⟨if k ∈ S then 1 else 0,by split <;> decide⟩)
  refine ⟨z,by simpa using hz,?_⟩
  ext i
  by_cases hi : i∈S <;> simp [mask,h,hi]

def failure {W B : ℕ} (g : Wire W B) (S : Finset (Fin W)) : Prop :=
  0 < S.card ∧ 65536*S.card ≤ W ∧ (contacts g S).card ≤ 5*S.card

theorem expands_iff {W B : ℕ} (g : Wire W B) :
    Expands g ↔ ¬ ∃ z : Fin (2^W), failure g (mask W z.val) := by
  constructor
  · rintro h ⟨z,ha,hb,hc⟩
    exact (h _ ha hb).not_ge hc
  · intro h S ha hb
    obtain ⟨z,hz,rfl⟩ := exists_mask S
    exact lt_of_not_ge fun hc => h ⟨⟨z,hz⟩,ha,hb,hc⟩

open scoped Classical in
def chosen (W d : ℕ) : ℕ :=
  Nat.findGreatest (fun z => Expands (unpack W d z)) (2^(d*(W*8))-1)

theorem chosen_expands {W d : ℕ} (hW : W=8*2^d) :
    Expands (unpack W d (chosen W d)) := by
  obtain ⟨g,hg⟩ := exists_wire hW (by positivity)
  obtain ⟨z,hz,rfl⟩ := exists_unpack g
  classical
  unfold chosen
  exact Nat.findGreatest_spec (P:=fun t => Expands (unpack W d t)) (Nat.le_sub_one_of_lt hz) hg

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 520000
universe u v
variable {mode : Bool} {ι : Type u} {κ : Type v} {b : Bench mode ι}
  {n : ι → ℕ}

abbrev ix (d : During n) : Fin (n d.i) := ⟨d.j,d.hj⟩

theorem liftD {c : Bench mode κ} {f : ι → κ} {P : κ → Prop}
    (h : b.PolyReads c f) (t : c.Decides P) : b.Decides (fun i => P (f i)) := by
  obtain ⟨x,hx,hp⟩ := t
  exact ⟨_,draw h hx,fun i => hp (f i)⟩

theorem readScan (b : Bench mode ι) (n : ι → ℕ) (x : ι → ℕ → T w) :
    (b.climbs n w x).PolyReads (b.scan n) id :=
  ⟨PolyCan.pair PolyCan.first PolyCan.second.fst,Small.self _⟩

theorem countP (hn : b.PolyWord n) (S : ∀ i, Finset (Fin (n i)))
    (test : (b.scan n).Decides (fun d => ix d ∈ S d.i)) :
    b.PolyWord (fun i => (S i).card) := by
  let f (i : ι) (k : ℕ) := if h : k<n i then
    (if (⟨k,h⟩ : Fin (n i)) ∈ S i then 1 else 0) else 0
  let x (i : ι) (k : ℕ) : T w := ∑ j ∈ range k, f i j
  have lim (i : ι) (k : ℕ) : x i k ≤ k := by
    simpa only [card_range,smul_eq_mul,mul_one] using
      sum_le_card_nsmul (range k) (f i) 1 (fun j _ => by unfold f;split_ifs <;> decide)
  have last (i : ι) : x i (n i) = (S i).card := by
    calc
      _ = ∑ j : Fin (n i), if j ∈ S i then 1 else 0 :=
        (sum_fin_eq_sum_range (fun j => if j ∈ S i then 1 else 0)).symm
      _ = _ := by rw [←card_filter,filter_mem_eq_inter,univ_inter]
  have saved : (b.climbs n w x).PolyWord (fun d => x d.i d.j) :=
    ⟨PolyMoves.token b n b.size x,hn.small.during.mono (fun d => lim d.i d.j)⟩
  have yes := liftD (readScan b n x) test
  have add := saved.add (iteN yes (.wc 1) (.wc 0))
  have step : (b.climbs n w x).PolyWord (fun d => x d.i (d.j+1)) :=
    add.congr fun d => by simp only [id_eq,x,sum_range_succ,f,dite_eq_left d.hj,ix]
  have zero : b.PolyWord (fun i => x i 0) :=
    (WordIn.wc 0).congr fun _ => by simp [x]
  have all : b.PolyWord (fun i => x i (n i)) :=
    ⟨loop hn x zero.dry step.dry,hn.small.mono fun i => lim i _⟩
  exact all.congr last

theorem anyP (hn : b.PolyWord n) (P : ∀ i, Fin (n i) → Prop)
    (test : (b.scan n).Decides (fun d => P d.i (ix d))) :
    b.Decides (fun i => ∃ j, P i j) := by
  classical
  let S (i : ι) := univ.filter (P i)
  have cnt := countP hn S (test.of_iff fun d => by simp [S])
  exact (Decides.lt (.wc 0) cnt).of_iff fun i => by
    simp [S,card_pos,Finset.Nonempty]

theorem lastP (hn : b.PolyWord n) (P : ι → ℕ → Prop) [∀ i, DecidablePred (P i)]
    (test : (b.scan n).Decides (fun d => P d.i (d.j+1))) :
    b.PolyWord (fun i => Nat.findGreatest (P i) (n i)) := by
  let x (i : ι) (j : ℕ) : T w := Nat.findGreatest (P i) j
  have saved : (b.climbs n w x).PolyWord (fun d => x d.i d.j) :=
    ⟨PolyMoves.token b n b.size x,hn.small.during.mono (fun _ => Nat.findGreatest_le _)⟩
  have yes := liftD (readScan b n x) test
  have choose := iteN yes ((climbIndex hn x).add (.wc 1)) saved
  have step : (b.climbs n w x).PolyWord (fun d => x d.i (d.j+1)) :=
    choose.congr fun d => by simp only [id_eq,x,Nat.findGreatest_succ]
  have zero : b.PolyWord (fun i => x i 0) := (WordIn.wc 0).congr fun _ => rfl
  exact ⟨loop hn x zero.dry step.dry,hn.small.mono fun _ => Nat.findGreatest_le _⟩

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 500000
universe u
variable {mode : Bool} {ι κ : Type u} {b : Bench mode ι}
  {c : Bench mode κ} {f : κ → ι} {W B d z : ι → ℕ}

structure ReadSet (b : Bench mode ι) {W : ι → ℕ} (S : ∀ i, Finset (Fin (W i))) : Prop where
  mem : ∀ {κ : Type u} {c : Bench mode κ} {f : κ → ι},
    c.PolyReads b f → ∀ j : ∀ k, Fin (W (f k)),
      c.PolyWord (fun k => (j k).val) → c.Decides (fun k => j k ∈ S (f k))

structure ReadWire (b : Bench mode ι) {W B : ι → ℕ} (g : ∀ i, Wire (W i) (B i)) : Prop where
  width : b.PolyWord W
  buckets : b.PolyWord B
  val : ∀ {κ : Type u} {c : Bench mode κ} {f : κ → ι},
    c.PolyReads b f → ∀ (j : ∀ k, Fin (W (f k))) (l : κ → Fin 8),
      c.PolyWord (fun k => (j k).val) → c.PolyWord (fun k => (l k).val) →
      c.PolyWord (fun k => (g (f k) (j k) (l k)).val)

variable {g : ∀ i, Wire (W i) (B i)} {S : ∀ i, Finset (Fin (W i))}

theorem ReadWire.transfer (hg : ReadWire b g) (e : c.PolyReads b f) :
    ReadWire c (fun k => g (f k)) :=
  ⟨draw e hg.width,draw e hg.buckets,fun h => hg.val (h.next e)⟩

theorem ReadSet.transfer (hs : ReadSet b S) (e : c.PolyReads b f) :
    ReadSet c (fun k => S (f k)) := ⟨fun h => hs.mem (h.next e)⟩

theorem ReadSet.count (hs : ReadSet b S) (hw : b.PolyWord W) :
    b.PolyWord (fun i => (S i).card) :=
  countP hw S (hs.mem (.scan b W) ix (scanIndex hw))

theorem ReadWire.touches (hg : ReadWire b g) (hs : ReadSet b S) :
    ReadSet b (fun i => contacts (g i) (S i)) := by
  constructor
  intro κ c f e r hr
  let P (k : κ) (j : Fin (W (f k))) := ∃ l : Fin 8,
    j ∈ S (f k) ∧ g (f k) j l = r k
  have w := draw e hg.width
  let u := c.scan (fun k => W (f k))
  have row := scanIndex w
  have parent := PolyReads.scan c (fun k => W (f k))
  have through := parent.next e
  have keep := hs.mem through ix row
  have eight : u.PolyWord (fun _ => 8) := .wc 8
  have parent' := PolyReads.scan u (fun _ => 8)
  have target := hg.val (parent'.next through) (fun d => ix d.i) ix
    (draw parent' row) (scanIndex eight)
  have eq := Decides.eq target (draw (parent'.next parent) hr)
  have check : u.Decides (fun d => P d.i (ix d)) := by
    refine anyP eight (fun d l => ix d ∈ S (f d.i) ∧ g (f d.i) (ix d) l = r d.i) ?_
    exact ((liftD parent' keep).both eq).of_iff fun _ => by simp [Fin.ext_iff]
  refine (anyP w P check).of_iff ?_
  intro k
  simp [P,contacts,mem_image]

theorem ReadWire.valid (hg : ReadWire b g) (hs : ReadSet b S) :
    b.Decides (fun i => failure (g i) (S i)) := by
  have n := hs.count hg.width
  have size := (hg.touches hs).count hg.buckets
  exact (Decides.lt (.wc 0) n).both
    ((Decides.le ((WordIn.wc 65536).mul n) hg.width).both
      (Decides.le size ((WordIn.wc 5).mul n)))

theorem readMask (hz : b.PolyWord z) (hW : Small b.size (fun i => 2^W i)) :
    ReadSet b (fun i => mask (W i) (z i)) := by
  constructor
  intro κ c f e j hj
  have lim : Small c.size (fun k => 2^(j k).val) :=
    ((hW.reindex f).trans e.size).mono fun k =>
      Nat.pow_le_pow_right (by decide) (j k).isLt.le
  have p := hj.twoPow hj.small lim
  refine (Decides.eq (((draw e hz).div p).residue (.wc 2)) (.wc 1)).of_iff ?_
  intro k
  simp [mask,digit]

theorem readUnpack (hw : b.PolyWord W) (hd : b.PolyWord d)
    (hb : b.PolyWord (fun i => 2^d i)) (hz : b.PolyWord z)
    (lim : Small b.size (fun i => 2^(d i*(W i*8)))) :
    ReadWire b (fun i => unpack (W i) (d i) (z i)) := by
  refine ⟨hw,hb,?_⟩
  intro κ c f e j l hj hl
  have offset := (draw e hd).mul (hl.add ((WordIn.wc 8).mul hj))
  have small : Small c.size (fun k => 2^(d (f k)*((l k).val + 8*(j k).val))) :=
    ((lim.reindex f).trans e.size).mono fun k =>
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
        (finProdFinEquiv (j k,l k)).isLt.le)
  exact ((draw e hz).div (offset.twoPow offset.small small)).residue (draw e hb)

theorem readExpands (hg : ReadWire b g) (hW : Small b.size (fun i => 2^W i)) :
    b.Decides (fun i => Expands (g i)) := by
  have length := hg.width.twoPow hg.width.small hW
  let e := PolyReads.scan b (fun i => 2^W i)
  have hm := readMask (W:=fun j => W j.i) (scanIndex length)
    ((hW.reindex During.i).trans e.size)
  have witness := anyP length (fun i (j : Fin (2^W i)) => failure (g i) (mask (W i) j.val))
    ((hg.transfer e).valid hm)
  exact witness.neg.of_iff fun _ => expands_iff _

theorem searchRAM (hw : b.PolyWord W) (hd : b.PolyWord d)
    (hb : b.PolyWord (fun i => 2^d i))
    (lim : Small b.size (fun i => 2^(d i*(W i*8))))
    (hW : Small b.size (fun i => 2^W i)) :
    b.PolyWord (fun i => chosen (W i) (d i)) := by
  classical
  have bits := hd.mul (hw.mul (.wc 8))
  have length := (bits.twoPow bits.small lim).sub (.wc 1)
  let e := PolyReads.scan b (fun i => 2^(d i*(W i*8))-1)
  refine lastP length (fun i z => Expands (unpack (W i) (d i) z)) ?_
  have hz := (scanIndex length).add (.wc 1)
  exact readExpands
    (readUnpack (draw e hw) (draw e hd) (draw e hb) hz ((lim.reindex During.i).trans e.size))
    ((hW.reindex During.i).trans e.size)

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 400000

def Wd (d : ℕ) := 8 * 2^d
def bits (d : ℕ) := (d+1)*(Wd d*8)
def cap (d : ℕ) := 2^bits d
def graph (d : ℕ) : Wire (Wd d) (2^d) :=
  unpack (Wd d) d (chosen (Wd d) d)
def boot (mode : Bool) : Bench mode ℕ := ⟨cap,w,id⟩

theorem width_pow (d : ℕ) : Wd d = 2^(d+3) := by
  rw [Wd,pow_add,Nat.mul_comm]
  rfl

theorem graph_valid (d : ℕ) : Expands (graph d) := chosen_expands rfl

theorem width_small (d : ℕ) : Wd d ≤ bits d := by
  have h := Nat.le_mul_of_pos_left (Wd d*8) (Nat.succ_pos d)
  exact (by omega : Wd d ≤ Wd d*8).trans h

theorem cap_table : Small cap (fun d => 2^(d*(Wd d*8))) :=
  (Small.self cap).mono fun d => Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (Nat.le_succ d))

theorem cap_mask : Small cap (fun d => 2^Wd d) :=
  (Small.self cap).mono fun d => Nat.pow_le_pow_right (by decide) (width_small d)

theorem boot_size (mode : Bool) : (boot mode).PolyWord id ∧
    (boot mode).PolyWord (fun d => 2^d) ∧ (boot mode).PolyWord Wd := by
  have bound : Small cap (fun d => 2^d) :=
    cap_mask.mono fun d => Nat.pow_le_pow_right (by decide)
      (Nat.lt_two_pow_self.le.trans (by unfold Wd;omega))
  have input : (boot mode).PolyWord id :=
    ⟨PolyCan.id,bound.mono fun _ => Nat.lt_two_pow_self.le⟩
  have base := input.twoPow input.small bound
  exact ⟨input,base,(WordIn.wc 8).mul base⟩

theorem boot_search (mode : Bool) : (boot mode).PolyWord (fun d => chosen (Wd d) d) :=
  searchRAM (boot_size mode).2.2 (boot_size mode).1 (boot_size mode).2.1 cap_table cap_mask

theorem boot_graph (mode : Bool) : ReadWire (boot mode) graph :=
  readUnpack (boot_size mode).2.2 (boot_size mode).1 (boot_size mode).2.1
    (boot_search mode) cap_table




end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open Finset
noncomputable section
set_option maxHeartbeats 550000

def span (d : ℕ) := 256 * 2^((d+3+1)/2)
def queries (d : ℕ) := Wd d - 1
def root (L i : ℕ) : ℂ := (L:ℂ) - 1 - 2*i
def gain (L i : ℕ) (s : ℂ) := (s + (2*(i:ℂ)+1-L)) / ((i:ℂ)+1)
def term (L : ℕ) (s : ℂ) : ℕ → ℂ
  | 0 => 1
  | j+1 => gain L j s * term L s j

def predict (L : ℕ) (s : ℂ) := ∑ j∈range L, term L s j
def residue (L : ℕ) (s : ℂ) := term L s L

theorem span_margin (d : ℕ) : 65536*Wd d ≤ span d ^ 2 := by
  rw [span,mul_pow,←pow_mul,width_pow]
  exact Nat.mul_le_mul_left 65536 (Nat.pow_le_pow_right (by decide) (by omega))


theorem term_at (L i j : ℕ) :
    term L (root L i) j = (-2:ℂ)^j * i.choose j := by
  induction j with
  | zero => simp [term]
  | succ j ih =>
    rw [term,ih,gain,root,pow_succ]
    have denom : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    by_cases h : j≤i
    · have id : (i.choose (j+1):ℂ) * ((j:ℂ)+1) = (i.choose j:ℂ)*(i-j:ℂ) := by
        have e := congrArg (fun m : ℕ => (m:ℂ)) (Nat.choose_succ_right_eq i j)
        simpa [Nat.cast_sub h] using e
      rw [div_mul_eq_mul_div,div_eq_iff denom]
      calc
        _ = (-2:ℂ)^j * (-2) * ((i.choose j:ℂ)*(i-j:ℂ)) := by ring
        _ = _ := by rw [←id];ring
    · simp [Nat.choose_eq_zero_of_lt (show i<j by omega),
        Nat.choose_eq_zero_of_lt (show i<j+1 by omega)]

theorem predict_at {L i : ℕ} (h : i<L) : predict L (root L i) = (-1:ℂ)^i := by
  simp only [predict,term_at]
  rw [←sum_subset (range_mono (show i+1≤L from h)) (fun j _ h' => by
    simp [Nat.choose_eq_zero_of_lt (show i<j by simp at h';omega)])]
  simpa using (add_pow (-2:ℂ) 1 i).symm.trans
    (congrArg (fun z : ℂ => z^i) (by norm_num : (-2:ℂ)+1 = -1))

theorem residue_at {L i : ℕ} (h : i<L) : residue L (root L i) = 0 := by
  simp [residue,term_at,Nat.choose_eq_zero_of_lt h]

theorem residue_away {L : ℕ} {s : ℂ} (h : ∀ i<L,s≠root L i) : residue L s ≠ 0 := by
  have step (j : ℕ) (hj : j≤L) : term L s j ≠ 0 := by
    induction j with
    | zero => simp [term]
    | succ j ih =>
      rw [term]
      refine mul_ne_zero (div_ne_zero ?_ ?_) (ih (by omega))
      · rw [show s + (2*(j:ℂ)+1-L) = s-root L j by unfold root;ring]
        exact sub_ne_zero.mpr (h j hj)
      · exact_mod_cast Nat.succ_ne_zero j
  exact step L le_rfl

end
end Pro9.B10.Sparse

end
