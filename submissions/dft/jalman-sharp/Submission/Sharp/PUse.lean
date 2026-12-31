import Submission.Sharp.PDeckWork
import Submission.Sharp.CClosurePeel
import Submission.Sharp.PBank
import Submission.Sharp.UniformRich

set_option autoImplicit false

set_option maxRecDepth 8000

/-! # Choosing a common constant for the profile, the tile and the shared calls -/
namespace Sharp.Uniform.Zed.Panel

open Pro9.B10.Q64 (Y)
noncomputable section
set_option maxHeartbeats 440000
variable {K D c C m q r : ℕ}

def coeff (K c : ℕ) := 36*K*K*(64*3)*c

structure Constants (K D c C : ℕ) : Prop where
  tile : 1 ≤ K
  shared : 1 ≤ c
  bank : c ≤ C
  search : D ≤ C
  size : 4*K + 2 ≤ C
  queue : 8*K*K ≤ C
  high : 1024 ≤ C
  work : 4*coeff K c + 8 ≤ C

theorem constants (K D c : ℕ) (hk : 1 ≤ K) (hc : 1 ≤ c) :
    ∃ C, Constants K D c C := by
  refine ⟨c+D+(4*K+2)+8*K*K+1024+(4*coeff K c+8),hk,hc,?_,?_,?_,?_,?_,?_⟩ <;> omega

structure Shape (C m q r : ℕ) : Prop where
  low : 2 ≤ r
  room : C*(Y m + r*r) ≤ q
  length : (2^(C*(Y r)^2))^2*r^4 ≤ m.sqrt

namespace Shape
variable (z : Shape C m q r) (u : Constants K D c C)

include z in
theorem seed : C ≤ q := by
  have h : 0 < Y m + r*r := Nat.add_pos_left (Nat.succ_pos _) _
  exact (Nat.le_mul_of_pos_right _ h).trans z.room
include z in
theorem live : 0 < m := by
  have a := z.low
  have h : 0 < (2^(C*(Y r)^2))^2*r^4 := by positivity
  exact h.trans_le (z.length.trans (Nat.sqrt_le_self _))
include z u in
theorem large : 1024 ≤ q := u.high.trans z.seed
include z in
theorem fit (v : 1 ≤ C) : m ≤ 2^q := by
  apply Nat.lt_log2_self.le.trans
  exact Nat.pow_le_pow_right (by decide)
    ((Nat.le_add_right (Y m) _).trans ((Nat.le_mul_of_pos_left _ v).trans z.room))
include z u in
theorem enough :
    stages K r * stages K r * (r*r) ≤ m.sqrt := by
  have k : K ≤ C := by have := u.size;omega
  have p : stages K r ≤ 2^(C*(Y r)^2) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ k)
  have h := z.low
  refine (Nat.mul_le_mul (Nat.mul_le_mul p p) (show r*r ≤ r^4 from ?_)).trans ?_
  · exact (pow_two r).ge.trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4))
  · rw [←pow_two]
    exact z.length
include z u in
theorem short : pool K r m ≤ q/2 := by
  rw [Nat.le_div_iff_mul_le (by decide)]
  have e : 2 ≤ C := by have := u.high; omega
  apply le_trans _ z.room
  rw [Nat.mul_add]
  have t : pool K r m * 2 = 2*Y m + (8*K*K)*(r*r) := by
    change (Y m + 4*(K*r)*(K*r))*2 = _
    ring
  rw [t]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ e) (Nat.mul_le_mul_right _ u.queue)
include z in
theorem search_le (v : D ≤ C) : D*r*r ≤ q := by
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul v (Nat.le_add_left _ _)).trans z.room
include z u in
theorem path : r*m ≤ 2^(C*q) := by
  have l := z.low
  have r' : r ≤ q :=
    (Nat.le_mul_of_pos_left r (by omega : 0 < r)).trans (by
      simpa using z.search_le (show 1 ≤ C by have := u.high; omega))
  apply (Nat.mul_le_mul (r'.trans Nat.lt_two_pow_self.le) (z.fit (u.shared.trans u.bank))).trans
  rw [←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [←two_mul]
  exact Nat.mul_le_mul_right _ (by have := u.high;omega)
end Shape
end
end Sharp.Uniform.Zed.Panel

/-! # Final integer rounding in the two-round reduction -/
namespace Sharp.Uniform.Zed.Panel

noncomputable section
set_option maxHeartbeats 440000
variable {K D c C m q r B A : ℕ}

local notation "vol" => Sharp.Abel.Shared.width

def units (m q r B : ℕ) := (m.sqrt+1)*((vol q B 0).sqrt+1)/(r*r)+1
def bill (K c A m q r B : ℕ) := coeff K c * A * units m q r B

theorem invoice (p : 2 ≤ r) :
    36*K*K*m.sqrt*unitRate 1 (c*A*((vol q B 0).sqrt+1)) ≤ bill K c A m q r B * (r*r) := by
  have t : 0 < r*r := by positivity
  have e : m.sqrt*((vol q B 0).sqrt+1) ≤ units m q r B * (r*r) := by
    refine (Nat.mul_le_mul_right _ (Nat.le_succ m.sqrt)).trans ?_
    exact ((Nat.div_lt_iff_lt_mul t).mp (Nat.lt_succ_self _)).le
  rw [bill,Nat.mul_assoc (coeff K c*A)]
  apply le_trans _ (Nat.mul_le_mul_left _ e)
  unfold coeff unitRate
  exact Nat.le_of_eq (by ring)

theorem compare (u : Constants K D c C) (a : 1 ≤ A) :
    2*(2*bill K c A m q r B + 4) ≤ panelRate C A m q r B := by
  have h : 1 ≤ units m q r B := Nat.succ_pos _
  have f := Nat.mul_le_mul_right (units m q r B) (Nat.mul_le_mul_right A u.work)
  have g := Nat.mul_pos a h
  change _ ≤ C*A*units m q r B
  unfold bill
  linarith only [f,g]
end
end Sharp.Uniform.Zed.Panel

/-! # Fitting the private workspace and the support expansion -/
namespace Sharp.Uniform.Zed.Panel
open Sharp.Abel.Shared (digit count reserve)

noncomputable section
set_option maxHeartbeats 440000
variable {K D c C m q r B : ℕ}

def paperBits (K m q B : ℕ) :=
  extra K m + (1 + (B*count q 0 + B*count q 0))*m

theorem log_cap {n : ℕ} (h : 10 ≤ n) : 32*(n+1) ≤ 2^n := by
  induction n,h using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ]; omega

theorem count_cap (h : 1024 ≤ q) : count q 0 ≤ 2^q := by
  have nonzero : q ≠ 0 := by omega
  have high : 10 ≤ q.log2 := (Nat.le_log2 nonzero).mpr h
  have low : 2^q.log2 ≤ q := (Nat.le_log2 nonzero).mp le_rfl
  rw [Abel.Product.Plan.count_eq,digit,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) ((log_cap high).trans low)

theorem paper_fit {d : ℕ} (hd : d ≤ 2^B) :
    2^extra K m * (2 * (d^count q 0 * d^count q 0))^m ≤ 2^paperBits K m q B := by
  rw [paperBits,pow_add,pow_mul]
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
  rw [pow_add,pow_one,pow_add,pow_mul]
  have h := Nat.pow_le_pow_left hd (count q 0)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h h)

theorem paper_cap (u : Constants K D c C) (z : Shape C m q r) (small : B ≤ 2^q) :
    paperBits K m q B ≤ 2^(8*q) := by
  have c1 := u.shared.trans u.bank
  have big := z.large u
  have t : 4*K+2 ≤ 2^q :=
    (u.size.trans z.seed).trans Nat.lt_two_pow_self.le
  have y := Nat.mul_le_mul small (count_cap big)
  have e : 2^q ≤ 2^q * 2^q := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have l : 4*K+2 + (B*count q 0 + B*count q 0) ≤ 4 * (2^q * 2^q) := by omega
  calc
    _ = (4*K+2 + (B*count q 0 + B*count q 0))*m := by unfold paperBits extra;ring
    _ ≤ 4*(2^q*2^q) * 2^q := Nat.mul_le_mul l (z.fit c1)
    _ = 2^(2+(q+q)+q) := by rw [pow_add,pow_add,pow_add]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem full_room {x : ℕ} (u : Constants K D c C) :
    x * reserve c q B * 2^extra K m * 2^m ≤ x * 2^panelBits C m q B := by
  simp only [Nat.mul_assoc x,reserve,←pow_add]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  have e := Nat.mul_le_mul_right m u.size
  have f := Nat.mul_le_mul_right (Abel.Shared.width q B 0) u.bank
  have g := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right q u.bank)
  unfold extra panelBits
  linarith only [e,f,g]

theorem code_space (u : Constants K D c C) (z : Shape C m q r) :
    2^(D*r*r) ≤ panelBits C m q B := by
  have h := z.search_le u.search
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    (h.trans (Nat.le_mul_of_pos_left _ (u.shared.trans u.bank)))).trans (Nat.le_add_left _ _)

theorem wide_enough (u : Constants K D c C) (z : Shape C m q r) :
    r*m ≤ panelBits C m q B :=
  (z.path u).trans (Nat.le_add_left _ _)
end
end Sharp.Uniform.Zed.Panel

/-! # Setting up the data register and reserving the two padding factors -/
namespace Sharp.Uniform.Zed.Panel
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 2600
open Sharp.Abel.Shared (count reserve)
local notation "vol" => Sharp.Abel.Shared.width
variable {ι κ : Type} {b : Bench false ι} {a : Bench false κ} {f : κ → ι} {D T U : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Fintype (T i)]
    [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)] [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    {s : Space b D} {t : Space b T} {y : Space b U} {q B m : ι → ℕ} {c : ℕ}

variable {K L C : ℕ} {l n : ι → ℕ}

theorem divide (v : b.PolyWord n) (w : b.PolyWord m)
    (pos : ∀ i, 0 < l i) (space : ∀ i, l i * 2^m i ≤ n i) :
    ∃ r : ι → ℕ, b.PolyWord r ∧ (∀ i, l i ≤ r i) ∧ (∀ i, r i * 2^m i ≤ n i) := by
  have p := powerPoly (WordIn.wc 2) w (v.small.mono fun i =>
    (Nat.le_mul_of_pos_left _ (pos i)).trans (space i))
  exact ⟨_,v.div p,fun i => (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (space _),
    fun _ => Nat.div_mul_le_self ..⟩

theorem count_word (w : b.PolyWord q) (high : ∀ i, 1024 ≤ q i)
    (cap : Small b.size fun i => 2^q i) :
    b.PolyWord fun i => count (q i) 0 := by
  have k := (w.logarithm w.small).add (.wc 1)
  refine (powerPoly (WordIn.wc Abel.Shared.digit) k (cap.mono fun i => ?_)).congr ?_
  · exact (Abel.Product.Plan.count_eq _).ge.trans (count_cap (high i))
  · exact fun _ => (Abel.Product.Plan.count_eq _).symm
omit [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] in
theorem wire_cap (big : Small b.size fun i => 2^m i)
    (data : Small b.size fun i => s.n i ^ (2*m i*n i)) :
    Small b.size fun i => (2 * (s.n i^n i * s.n i^n i))^m i := by
  refine (big.mul data).mono fun i => le_of_eq ?_
  rw [mul_pow 2,←pow_add,←pow_mul]
  rw [show (n i+n i)*m i = 2*m i*n i by ring]
omit [∀ i, DecidableEq (D i)] in
theorem block_cap (hm : ∀ i, 0 < m i)
    (data : Small b.size fun i => s.n i ^ (2*m i*n i)) :
    Small b.size fun i => s.n i ^ n i :=
  data.mono fun i => Nat.pow_le_pow_right (s.positive i)
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (hm i)))
omit [∀ i, DecidableEq (T i)] [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] in
theorem divide_twice (u : Constants K L c C) (hm : b.PolyWord m)
    (room : ∀ i, t.n i * 2^panelBits C (m i) (q i) (B i) ≤ y.n i) :
    ∃ r v : ι → ℕ, b.PolyWord r ∧ b.PolyWord v ∧
      (∀ i, t.n i * reserve c (q i) (B i) ≤ r i) ∧
      (∀ i, 2^extra K (m i) * r i ≤ v i) ∧
      (∀ i, v i * 2^m i ≤ y.n i) := by
  let a i := t.n i * reserve c (q i) (B i)
  have pos (i) : 0 < a i := Nat.mul_pos (t.positive i) (Nat.two_pow_pos _)
  have e := (WordIn.wc (4*K+1)).mul hm
  obtain ⟨v,p,h,g⟩ := divide (l:=fun i => a i * 2^extra K (m i)) y.size hm
    (fun i => Nat.mul_pos (pos i) (Nat.two_pow_pos _)) (fun i => (full_room u).trans (room i))
  obtain ⟨r,w,b,f⟩ := divide (l:=a) p e pos h
  exact ⟨r,v,w,p,b,fun i => (Nat.mul_comm ..).le.trans (f i),g⟩
end
end Sharp.Uniform.Zed.Panel
