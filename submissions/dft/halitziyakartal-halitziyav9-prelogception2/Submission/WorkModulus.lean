import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Nth
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.RootsOfUnity.Complex
import Submission.BinaryLayout
import Submission.CostCalculus
import Submission.EngineCost
import Submission.Goal

section
set_option linter.all false

section

namespace OAI
namespace PowerSaving
open Complex Matrix Finset
noncomputable section

abbrev Spectral.PrimRoot (ζ : ℂ) (k : ℕ) : Prop := IsPrimitiveRoot ζ k

abbrev Line := ℕ → ℂ

namespace Spectral

def freq (n : ℕ) (u : ℂ) (x : Line) : Line :=
  fun i => ∑ j ∈ range n, u ^ (i*j) * x j


def front (n : ℕ) (x : Line) : Vec n := fun i => x i.val

lemma root_eq (n : ℕ) : root n = Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) := rfl

lemma root_primitive (n : ℕ) (hn : 0<n) : PrimRoot (root n) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'

lemma root_four : root 4 = I := by
  have e : 2 * (Real.pi : ℂ) * I / ((4 : ℕ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * I := by push_cast; ring
  rw [root_eq, e, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

lemma root_factor {n m : ℕ} (hn : 0<n) (hm : m ∣ n) :
    (root n)^(n/m)=root m := by
  obtain ⟨q, rfl⟩ := hm
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at hn
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun e => by simp [e] at hn
  rw [Nat.mul_div_cancel_left _ hm0, root_eq, root_eq, ← Complex.exp_nat_mul, Nat.cast_mul,
    mul_div_assoc', mul_comm (q : ℂ), mul_div_mul_right _ _ hq0]

lemma power_mod {M : Type*} [Monoid M] {u : M} {n : ℕ} (hu : u^n=1) (i : ℕ) :
    u^(i%n)=u^i := by
  calc u ^ (i % n) = (u ^ n) ^ (i / n) * u ^ (i % n) := by rw [hu, one_pow, one_mul]
    _ = u ^ i := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]

lemma conj_of_root {n : ℕ} {u : ℂ} (hn : 0<n) (hu : u^n=1) :
    (starRingEnd ℂ) u = u⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one hu hn.ne']
  simp

lemma freq_congr {n : ℕ} {x y : Line} (h : ∀ i < n, x i=y i) (u : ℂ) :
    freq n u x = freq n u y :=
  funext fun i => sum_congr rfl fun j hj => congrArg (u ^ (i*j) * ·) (h j (mem_range.1 hj))

lemma char_orth {n : ℕ} {u : ℂ} (hu : PrimRoot u n) {i k : ℕ} (hi : i < n) (hk : k < n) :
    ∑ j ∈ range n, (u⁻¹ ^ i * u ^ k) ^ j = if k = i then (n : ℂ) else 0 := by
  have hu0 : u ≠ 0 := hu.ne_zero (Nat.ne_zero_of_lt hi)
  split_ifs with e
  · subst e
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hu0)]
    simp
  · have hne : u⁻¹ ^ i * u ^ k ≠ 1 := fun h => e (hu.pow_inj hk hi
      ((inv_mul_eq_one₀ (pow_ne_zero _ hu0)).1 (by rwa [inv_pow] at h)).symm)
    have hpow : (u⁻¹ ^ i * u ^ k) ^ n = 1 := by
      rw [show (u⁻¹ ^ i * u ^ k) ^ n = (u⁻¹ ^ n) ^ i * (u ^ n) ^ k by ring, hu.inv.pow_eq_one,
        hu.pow_eq_one, one_pow, one_pow, one_mul]
    rw [geom_sum_eq hne, hpow, sub_self, zero_div]

lemma freq_inv {n : ℕ} {u : ℂ} (hu : PrimRoot u n) (x : Line)
    (i : ℕ) (hi : i<n) :
    (n:ℂ)⁻¹ * freq n u⁻¹ (freq n u x) i = x i := by
  have hn : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hi)
  have swap : freq n u⁻¹ (freq n u x) i =
      ∑ k ∈ range n, x k * ∑ j ∈ range n, (u⁻¹ ^ i * u ^ k) ^ j := by
    simp only [freq, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [swap, sum_congr rfl fun k hk => by rw [char_orth hu hi (mem_range.1 hk)]]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_range, hi, if_true]
  rw [mul_comm]; exact mul_inv_cancel_right₀ hn (x i)

def predAt (n i j : ℕ) := if j ≤ i then i-j else i+n-j

def cyclic (n : ℕ) (h x : Line) : Line :=
  fun i => ∑ j ∈ range n, h (predAt n i j) * x j

lemma cyc_reindex (n j : ℕ) (hj : j < n) (f : ℕ → ℂ) :
    ∑ i ∈ range n, f (predAt n i j) = ∑ m ∈ range n, f m := by
  refine sum_nbij' (predAt n · j) (fun m => if n ≤ m + j then m + j - n else m + j) ?_ ?_ ?_ ?_
    (fun _ _ => rfl)
  all_goals intro a ha
  all_goals rw [mem_range] at ha
  · rw [mem_range]
    unfold predAt
    by_cases h : j ≤ a
    · rw [if_pos h]; exact (Nat.sub_le a j).trans_lt ha
    · rw [if_neg h]
      exact Nat.sub_lt_left_of_lt_add (hj.le.trans (Nat.le_add_left n a))
        (Nat.add_lt_add_right (Nat.lt_of_not_le h) n)
  · rw [mem_range]
    by_cases h : n ≤ a + j
    · rw [if_pos h]; exact Nat.sub_lt_left_of_lt_add h (Nat.add_lt_add ha hj)
    · rw [if_neg h]; exact Nat.lt_of_not_le h
  · show (if n ≤ predAt n a j + j then predAt n a j + j - n else predAt n a j + j) = a
    unfold predAt
    by_cases h : j ≤ a
    · rw [if_pos h, Nat.sub_add_cancel h, if_neg (Nat.not_le.2 ha)]
    · rw [if_neg h, Nat.sub_add_cancel (hj.le.trans (Nat.le_add_left n a)),
        if_pos (Nat.le_add_left n a), Nat.add_sub_cancel]
  · show predAt n (if n ≤ a + j then a + j - n else a + j) j = a
    unfold predAt
    by_cases h : n ≤ a + j
    · rw [if_pos h, if_neg (Nat.not_le.2 (Nat.sub_lt_left_of_lt_add h (Nat.add_lt_add_right ha j))),
        Nat.sub_add_cancel h, Nat.add_sub_cancel]
    · rw [if_neg h, if_pos (Nat.le_add_left j a), Nat.add_sub_cancel]

lemma pow_predAt {n : ℕ} {u : ℂ} (hu : u^n=1) (k i j : ℕ) (hj : j < n) :
    u^(k*i) = u^(k*predAt n i j) * u^(k*j) := by
  rw [← pow_add, ← mul_add]
  unfold predAt
  split_ifs with h
  · rw [Nat.sub_add_cancel h]
  · have e : u^(k*n) = 1 := by rw [pow_mul', hu, one_pow]
    rw [Nat.sub_add_cancel (hj.le.trans (Nat.le_add_left n i)), mul_add, pow_add, e, mul_one]

lemma freq_cyclic {n : ℕ} {u : ℂ} (hu : u^n=1) (h x : Line) (k : ℕ) :
    freq n u (cyclic n h x) k = freq n u h k * freq n u x k := by
  simp only [freq, cyclic, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_mul, ← cyc_reindex n j (mem_range.1 hj) (fun m => u^(k*m) * h m * (u^(k*j) * x j))]
  exact sum_congr rfl fun i _ => by rw [pow_predAt hu k i j (mem_range.1 hj)]; ring

lemma sum_range_pairs (f : ℕ → ℂ) : ∀ n : ℕ,
    ∑ j ∈ range (n+n), f j = ∑ j ∈ range n, (f (2*j) + f (2*j+1))
  | 0 => rfl
  | n+1 => by
    rw [show n+1+(n+1) = n+n+1+1 from congrArg (· + 1) (Nat.add_right_comm n 1 n), sum_range_succ f (n+n+1), sum_range_succ f (n+n),
      sum_range_pairs f n, sum_range_succ (fun j => f (2*j) + f (2*j+1)) n, two_mul, add_assoc]

lemma freq_eo (n : ℕ) (u : ℂ) (i : ℕ) (x : Line) :
    freq (n+n) u x i =
    freq n (u^2) (fun j => x (2*j)) i +
    u^i * freq n (u^2) (fun j => x (2*j+1)) i := by
  unfold freq
  rw [sum_range_pairs, sum_add_distrib, mul_sum]
  exact congrArg₂ (· + ·) (sum_congr rfl fun j _ => by ring) (sum_congr rfl fun j _ => by ring)

lemma even_prim {n : ℕ} {u : ℂ} (hu : PrimRoot u (n+n)) :
    PrimRoot (u^2) n := by
  simpa [show (n+n)/2 = n by rw [← two_mul, Nat.mul_div_cancel_left n two_pos]] using
    hu.pow_of_dvd two_ne_zero ⟨n, (two_mul n).symm⟩

lemma freq_period {n : ℕ} {v : ℂ} (hv : v^n = 1) (y : Line) (i : ℕ) :
    freq n v y (n+i) = freq n v y i :=
  sum_congr rfl fun j _ => by rw [add_mul, pow_add, pow_mul, hv, one_pow, one_mul]

lemma freq_eo' {n : ℕ} {u : ℂ} (hn : 0<n) (hu : PrimRoot u (n+n))
    (i : ℕ) (x : Line) :
    freq (n+n) u x (n+i) =
    freq n (u^2) (fun j => x (2*j)) i -
    u^i * freq n (u^2) (fun j => x (2*j+1)) i := by
  have half : u^n = -1 := by
    have := hu.pow_of_dvd hn.ne' ⟨2, (mul_two n).symm⟩
    rw [show (n+n)/n = 2 from Nat.div_eq_of_eq_mul_left hn (by ring)] at this
    exact this.eq_neg_one_of_two_right
  have h2 := (even_prim hu).pow_eq_one
  rw [freq_eo, freq_period h2, freq_period h2, pow_add, half]
  ring

end Spectral
end
end PowerSaving
end OAI

namespace OAI
namespace PowerSaving
open Finset Complex Matrix
noncomputable section
namespace Spectral

def signedRoot (r : Bool) (n : ℕ) : ℂ := bif r then (root n)⁻¹ else root n

lemma primitive_pr (n : ℕ) (hn : 0<n) (r : Bool) :
    PrimRoot (signedRoot r n) n := by
  cases r
  · exact root_primitive n hn
  · exact (root_primitive n hn).inv

lemma cyc_formula {u : ℂ} {n : ℕ} (hu : PrimRoot u n) (x h : Line) {i} (hi : i<n) :
    (n:ℂ)⁻¹ * freq n u⁻¹ (fun j => freq n u h j * freq n u x j) i =
    cyclic n h x i := by
  have e : (fun j => freq n u h j * freq n u x j) = freq n u (cyclic n h x) :=
    funext fun j => (freq_cyclic hu.pow_eq_one h x j).symm
  rw [e, freq_inv hu _ i hi]

lemma range_pad (n N : ℕ) (h : n ≤ N) (x : Line) :
    ∑ i ∈ range N, (if i < n then x i else 0) = ∑ i ∈ range n,x i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sum_range_add, sum_congr rfl fun i hi => if_pos (mem_range.1 hi),
    sum_eq_zero fun i _ => if_neg (by omega), add_zero]

def chirp (z : ℂ) : Line := fun i => z ^ (i*i)

def chirpSeed (n : ℕ) (z : ℂ) (x : Line) : Line :=
  fun i => if i<n then chirp z i * x i else 0

def chirpDist (n N : ℕ) (i : ℕ) := if i < n then i else N-i

def chirpFilter (n N : ℕ) (z : ℂ) : Line :=
  fun i => (chirp z (chirpDist n N i))⁻¹

lemma chirp_pair {z : ℂ} (hz : z ≠ 0) {n N i j : ℕ} (hN : 2*n ≤ N) (hi : i < n) (hj : j < n) :
    chirp z i * chirpFilter n N z (predAt N i j) * chirp z j = (z^2)^(i*j) := by
  obtain ⟨d, hd, hsq⟩ : ∃ d, chirpDist n N (predAt N i j) = d ∧ i*i + j*j = d*d + 2*(i*j) := by
    unfold chirpDist predAt
    by_cases hji : j ≤ i
    · refine ⟨i - j, by rw [if_pos hji, if_pos ((Nat.sub_le i j).trans_lt hi)], ?_⟩
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hji
      rw [Nat.add_sub_cancel_left]; ring
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_of_not_le hji).le
      have he : e < n := (Nat.le_add_left e i).trans_lt hj
      have hnN : n + e ≤ N := (Nat.add_le_add_left he.le n).trans ((two_mul n).symm.le.trans hN)
      refine ⟨e, ?_, by ring⟩
      rw [if_neg hji, Nat.add_sub_add_left, if_neg (Nat.not_lt.2 (Nat.le_sub_of_add_le hnN)),
        Nat.sub_sub_self ((Nat.le_add_left e n).trans hnN)]
  simp only [chirp, chirpFilter, hd]
  rw [mul_right_comm, ← pow_add, hsq, pow_add, mul_comm (z^(d*d)),
    mul_inv_cancel_right₀ (pow_ne_zero _ hz), pow_mul]

lemma chirp_cyclic (z : ℂ) (h : z≠0) (x : Line) {n N : ℕ} (hn : 2*n≤N) (i : ℕ) (hi : i<n) :
    chirp z i * (cyclic N (chirpFilter n N z) (chirpSeed n z x) i) =
    freq n (z^2) x i := by
  unfold cyclic freq
  rw [mul_sum, ← range_pad n N ((Nat.le_mul_of_pos_left n two_pos).trans hn) (fun j => (z^2)^(i*j) * x j)]
  refine sum_congr rfl fun j _ => ?_
  unfold chirpSeed
  split_ifs with hj
  · rw [← chirp_pair h hn hi hj]; ring
  · ring

def pointC (n : ℕ) (u : ℂ) (h x : Line) : Line :=
  fun i => freq n u h i * freq n u x i

def fetchC (n : ℕ) (u : ℂ) (h x : Line) : Line :=
  freq n u⁻¹ (pointC n u h x)

lemma signedRoot_sq (n : ℕ) (hn : 0 < n) (r : Bool) :
    signedRoot r (2*n) ^ 2 = signedRoot r n := by
  have e : root (2*n) ^ 2 = root n := by
    simpa [Nat.mul_div_cancel _ hn] using root_factor (n := 2*n) (m := n) (by omega) (dvd_mul_left n 2)
  cases r
  · exact e
  · exact (inv_pow _ _).trans (congrArg _ e)

lemma bluestein_freq (n N : ℕ) (hn : 0<n) (hh : 2*n ≤ N) (ret : Bool) (x : Line)
    (i : ℕ) (hi : i<n) :
    let z := signedRoot ret (2*n)
    chirp z i * ((N:ℂ)⁻¹ * fetchC N (signedRoot false N) (chirpFilter n N z) (chirpSeed n z x) i)
      = freq n (signedRoot ret n) x i := by
  dsimp only
  have h2n : 0 < 2*n := Nat.mul_pos two_pos hn
  have hz : signedRoot ret (2*n) ≠ 0 := (primitive_pr (2*n) h2n ret).ne_zero h2n.ne'
  have conv := cyc_formula (primitive_pr N (h2n.trans_le hh) false) (chirpSeed n (signedRoot ret (2*n)) x)
    (chirpFilter n N (signedRoot ret (2*n))) (i := i) (hi.trans_le ((Nat.le_mul_of_pos_left n two_pos).trans hh))
  rw [← signedRoot_sq n hn ret, ← chirp_cyclic _ hz x hh i hi, ← conv]
  rfl

lemma dft_front (n : ℕ) (x : Line) :
    dft n (front n x) = front n (freq n (signedRoot false n) x) :=
  funext fun j => Fin.sum_univ_eq_sum_range (fun k => root n ^ (j.val * k) * x k) n

def extendLine {n : ℕ} (x : Vec n) : Line := fun i => if h : i<n then x ⟨i,h⟩ else 0

lemma front_exact {n : ℕ} (x : Vec n) : front n (extendLine x) = x :=
  funext fun i => dif_pos i.isLt

end Spectral
end
end PowerSaving
end OAI

namespace OAI
namespace PowerSaving.Spectral
open Matrix Finset Complex
noncomputable section



abbrev RootMat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ


end
end PowerSaving.Spectral
end OAI
end

end

section
set_option linter.all false


section


namespace OAI
namespace PowerSaving.Binary
open Matrix Finset

section Words
variable (α ρ : Type*) (f : ℕ)
abbrev Sky := Fin f → Space α
end Words

section
variable {α ρ : Type*} [Fintype α] [DecidableEq α]

def letterwise (f : ℕ) : CMat α →* Module.End ℂ (Sky α f → ℂ) where
  toFun M := Matrix.toLin' (digitProd fun _ : Fin f => M)
  map_one' := by rw [digitProd_one, Matrix.toLin'_one, Module.End.one_eq_id]
  map_mul' M N := by rw [← digitProd_mul, Matrix.toLin'_mul, Module.End.mul_eq_comp]







end

section Address
variable {α : Type*}














noncomputable def ripple (k : ℕ) (x : Bits k → ℂ) := rippleMat (Fin k) *ᵥ x
end Address

section
variable {α : Type*} [Fintype α] [DecidableEq α]


end







end PowerSaving.Binary

namespace PowerSaving.RAM
open Binary Matrix Ty Finset
noncomputable section
universe U V

section
variable {ι : Type U}
abbrev Has (m : Bool) (B : ι → ℕ) (s t : Ty) (x : ι → T s) (y : ι → T t) : Prop :=
  Can m B s t x y (fun _ => 0)
abbrev Knows (m : Bool) (B : ι → ℕ) (s : Ty) (x : ι → T s) (y : ι → ℕ) : Prop :=
  Has m B s w x y
end


def xorTab (k : ℕ) : Tape ℕ := ((bits k).pair (bits k)).tape fun q => (bits k).loc (q.1 + q.2)

def xorGrid (k : ℕ) : Tape ℕ :=
  Tape.tab ((2^k)^2) fun r => (r / 2^k) ^^^ (r % 2^k)

theorem xorGrid_eq (k : ℕ) : xorGrid k = xorTab k := by
  apply Tape.ext_look (by simp [xorGrid,xorTab,Layout.tape,Tape.tab,bits_len,pow_two]) 0
  intro r hr
  let L := (bits k).pair (bits k)
  have bound : r < L.n := by simpa [L,xorGrid,Tape.tab,pow_two] using hr
  let q := L.atFin ⟨r,bound⟩
  have hq : L.loc q = r := L.loc_atFin _
  rw [← hq]
  change (xorGrid k).look (L.loc q) 0 = (L.tape _).look (L.loc q) 0
  rw [Layout.read, xorGrid, Tape.look_tab, if_pos (by simpa [L,pow_two] using L.bd q)]
  rw [show L.loc q / 2^k = (bits k).loc q.1 from Layout.pair_div _ _ q,
      show L.loc q % 2^k = (bits k).loc q.2 from Layout.pair_mod _ _ q,
      ← bits_loc_xor]

theorem xor_high_step (k a b : ℕ) (ha : a < 2^(k+1)) (hb : b < 2^(k+1)) :
    a ^^^ b = (a%2^k ^^^ b%2^k) + 2^k*((a/2^k+b/2^k)%2) := by
  have ha' : a/2^k < 2 := Nat.div_lt_of_lt_mul (by simpa [pow_succ,mul_comm] using ha)
  have hb' : b/2^k < 2 := Nat.div_lt_of_lt_mul (by simpa [pow_succ,mul_comm] using hb)
  have hbit : (a/2^k ^^^ b/2^k) = (a/2^k+b/2^k)%2 := by
    interval_cases a/2^k <;> interval_cases b/2^k <;> decide
  have h := Nat.mod_add_div (a ^^^ b) (2^k)
  rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, hbit] at h
  exact h.symm

theorem xorGrid_lookup (k a b : ℕ) (ha : a < 2^k) (hb : b < 2^k) :
    (xorGrid k).look (a*2^k+b) 0 = a ^^^ b := by
  rw [xorGrid,Tape.look_tab,if_pos (by nlinarith [Nat.two_pow_pos k])]
  rw [DigitArith.div_join hb,DigitArith.mod_join hb]

theorem Can.xor_prepare_quadratic {ι : Type U} {m : Bool} {s : Ty}
    {x : ι → T s} {B f : ι → ℕ} (hf : Knows m B s x f)
    (hd : Small B fun i => 2^f i) :
    Can m B s (a w) x (fun i => xorTab (f i)) (fun i => (2^f i)^2) := by
  let b : Bench m ι := ⟨B,s,x⟩
  let v : ι → ℕ → T (p w (a w)) := fun _ j => (2^j,xorGrid j)
  let c := b.climbs f (p w (a w)) v
  have hk : b.FreeWord f := ⟨hf.toPoly _,hd.mono fun _ => Nat.lt_two_pow_self.le⟩
  have current := Bench.tokenNow b f v
  have smallPower : Small c.size fun d => 2^d.j :=
    (hd.reindex During.i).mono fun d => Nat.pow_le_pow_right two_pos d.hj.le
  have power : c.FreeWord fun d => 2^d.j := ⟨(Can.fst current).toPoly _,smallPower⟩
  have previous : c.Moves (fun _ => 0) (a w) fun d => xorGrid d.j := Can.snd current
  have nextPower : c.FreeWord fun d => 2^(d.j+1) :=
    (power.mul (Bench.WordIn.wc 2)).congr fun _ => (pow_succ _ _).symm
  have count : c.FreeWord fun d => (2^(d.j+1))^2 :=
    (nextPower.mul nextPower).congr fun _ => (pow_two _).symm
  have grow : c.Moves (fun d => (2^(d.j+1))^2) (a w) fun d => xorGrid (d.j+1) := by
    apply Bench.arrayNow count
    let reads := Bench.FreeReads.scan c (fun d => (2^(d.j+1))^2)
    have p := power.transfer reads
    have q := nextPower.transfer reads
    have r := Bench.scanIndex count
    have a := r.div q
    have z := r.residue q
    have lowa := a.residue p
    have lowb := z.residue p
    have address := (lowa.mul p).add lowb
    have lookup := Can.look (previous.transfer reads) address.toMoves
    have result : (c.scan (fun d => (2^(d.j+1))^2)).FreeWord
        (fun d => (d.j/2^(d.i.j+1)%2^d.i.j) ^^^ (d.j%2^(d.i.j+1)%2^d.i.j)) :=
      ⟨(lookup.congr fun d => xorGrid_lookup _ _ _
          (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.mod_lt _ (Nat.two_pow_pos _))).toPoly _,
        (smallPower.reindex During.i).mono fun d =>
          (Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _))
            (Nat.mod_lt _ (Nat.two_pow_pos _))).le⟩
    exact ((result.add (p.mul ((a.div p).add (z.div p) |>.residue (Bench.WordIn.wc 2)))).toMoves).congr
      fun d => (xor_high_step _ _ _
        (Nat.div_lt_of_lt_mul (by simpa [pow_two,mul_comm] using d.hj))
        (Nat.mod_lt _ (Nat.two_pow_pos _))).symm
  have initial : b.Moves (fun _ => 0) (p w (a w)) fun i => v i 0 := by
    have table : b.Moves (fun _ => 0) (a w) fun _ => xorGrid 0 :=
      (Bench.arrayNow (b := b) (t := w) (Bench.WordIn.wc 1) (fun _ _ => 0) (Can.wc 0)).weaken
        (Dom.const _ 1) |>.congr fun _ => by
          apply Tape.ext_look (a := Tape.tab 1 (fun _ => (0 : ℕ))) (b := xorGrid 0) rfl 0
          intro r hr
          have : r = 0 := by change r < 1 at hr; omega
          subst r
          rfl
    exact (Can.wc 1).pair table
  have squarePower (j : ℕ) : 4^j = (2^j)^2 := by rw [pow_two,←mul_pow]; rfl
  have step : c.Moves (fun d => 4^(d.j+1)) (p w (a w)) fun d => v d.i (d.j+1) :=
    ((nextPower.toMoves.fork grow).mono fun d => by
      rw [zero_add,squarePower])
  exact ((Bench.geometricLoop 4 (by decide) v hk initial step).snd.congr fun i => xorGrid_eq _).mono
    fun i => by rw [squarePower]



variable {ι : Type U}



abbrev bundle := fun cl => a (c cl)
abbrev simIn := fun cl => p w (p sc (bundle cl))

section Direct
open Complex
variable {ι : Type U}


end Direct

def givenBits (cl : Paint) (k : ℕ) (v : Bits k→ℂ) : T (simIn cl) := (k,Complex.I,(bits k).tape v)
end
end PowerSaving.RAM
end OAI

end


section

namespace OAI.PowerSaving
noncomputable def envelope (z : ℝ) (k : ℕ) : ℕ := ⌈((k : ℝ) + 1) ^ z⌉₊
lemma envelope_positive (z : ℝ) (k : ℕ) : 0 < envelope z k :=
  Nat.ceil_pos.2 (Real.rpow_pos_of_pos (by positivity) z)
lemma envelope_monotone {z : ℝ} (hz : 0 ≤ z) : Monotone (envelope z) := fun a b hab =>
  Nat.ceil_mono (Real.rpow_le_rpow (by positivity)
    (by have := (Nat.cast_le (α := ℝ)).2 hab; linarith) hz)
lemma envelope_le_of {z : ℝ} (hz : z ≤ 1) {k N : ℕ} (hN : k + 1 ≤ N) : envelope z k ≤ N := by
  have hb : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  refine Nat.ceil_le.2 ((Real.rpow_le_rpow_of_exponent_le hb hz).trans ?_)
  rw [Real.rpow_one]; exact_mod_cast hN
lemma natCeil_le_double {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  have h := Nat.ceil_lt_add_one (zero_le_one.trans hx)
  linarith
end OAI.PowerSaving

namespace OAI
namespace PowerSaving.Binary
open Matrix Finset
open scoped Kronecker
variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]
noncomputable section
abbrev Cleave (α β γ : Type*) := Space α ≃+ (Space β × Space γ)
namespace Cleave
variable (S : Cleave α β γ)


end Cleave



end
end PowerSaving.Binary

namespace PowerSaving.Binary
open Matrix Finset
noncomputable section
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

section Exists




end Exists
variable {γ : Type*} [Fintype γ] [DecidableEq γ] {r : ℕ}



end
end PowerSaving.Binary

namespace PowerSaving.RAM
open Binary
noncomputable section
variable {α ρ : Type*} [Fintype α] [DecidableEq α]
end
end PowerSaving.RAM
end OAI


namespace OAI.PowerSaving
open Binary RAM RAM.Ty Finset
noncomputable section
namespace Pro2Summary




end Pro2Summary
namespace GenMove
variable {α ρ : Type*} [Fintype α] [DecidableEq ρ]


end GenMove

end
end OAI.PowerSaving

namespace OAI
namespace PowerSaving.GenMove
open Binary Matrix Finset
noncomputable section
variable {α ρ : Type*}
namespace Move


end Move
namespace Script
end Script
variable [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]
end
end PowerSaving.GenMove
namespace PowerSaving.RoleKernel
open Binary GenMove Matrix Finset
noncomputable section
variable {α ρ σ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]
end
end PowerSaving.RoleKernel
end OAI
end

end

section


namespace OAI.PowerSaving.Layout

theorem tab_eq_tape {α μ : Type*} (L : Layout α) (g : ℕ → μ) :
    Tape.tab L.n g = L.tape (fun x => g (L.loc x)) := by
  apply congrArg (Tape.mk L.n)
  funext j
  simp only [Layout.loc_atFin]

end OAI.PowerSaving.Layout

namespace OAI.PowerSaving.AxisTensor

open Binary Finset Matrix
noncomputable section

abbrev IdxMat := ℕ → ℕ → ℂ

def idxApply (n : ℕ) (A : IdxMat) (x : Line) : Line :=
  fun i => ∑ j ∈ range n, A i j * x j

def rippleEntry (i j : ℕ) : ℂ := if i=j then ca else cb

def blockRippleMat : ℕ → IdxMat
  | 0 => fun _ _ => 1
  | k+1 => fun i j => blockRippleMat k (i/2) (j/2) * rippleEntry (i%2) (j%2)

def blockRipple (k : ℕ) (x : Line) : Line := idxApply (2^k) (blockRippleMat k) x

theorem blockRippleMat_prod (k a b : ℕ) :
    blockRippleMat k a b = ∏ t ∈ range k, rippleEntry (a / 2^t % 2) (b / 2^t % 2) := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih => simp only [blockRippleMat, ih, Nat.div_div_eq_div_mul, mul_comm,
      prod_range_succ', pow_succ', pow_zero, Nat.div_one]

theorem blockRippleMat_mul (a b x x' y y' : ℕ) (hy : y < 2^b) (hy' : y' < 2^b) :
    blockRippleMat (a+b) (x*2^b+y) (x'*2^b+y') = blockRippleMat a x x' * blockRippleMat b y y' := by
  induction b generalizing y y' with
  | zero => simp_all [blockRippleMat]
  | succ b ih =>
    have p : 2^(b+1) = 2^b*2 := pow_succ ..
    have e : ∀ z w, (z*2^(b+1)+w)/2 = z*2^b+w/2 ∧ (z*2^(b+1)+w)%2 = w%2 := fun z w => by
      rw [p, ← mul_assoc, show z*2^b*2+w = w+2*(z*2^b) by ring,
        Nat.add_mul_div_left _ _ two_pos, Nat.add_mul_mod_self_left]
      exact ⟨Nat.add_comm _ _, rfl⟩
    show blockRippleMat (a+b) _ _ * _ = _
    rw [(e _ _).1, (e _ _).1, (e _ _).2, (e _ _).2,
      ih _ _ (Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact hy))
        (Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact hy')), mul_assoc]
    rfl

theorem blockRipple_loc (k : ℕ) (v : Line) (x : Bits k) :
    blockRipple k v ((bits k).loc x) = ripple k (fun j => v ((bits k).loc j)) x := by
  have e : ∀ g : ℕ → ℂ, ∑ m ∈ range (2^k), g m = ∑ y, g ((bits k).loc y) := fun g => by
    rw [← Fin.sum_univ_eq_sum_range, ← (bits k).index.symm.sum_comp]
    exact sum_congr rfl fun i _ => congrArg g (Layout.loc_atFin (bits k) i).symm
  simp only [blockRipple, idxApply, ripple, mulVec, dotProduct, rippleMat, e,
    digitProd_apply, blockRippleMat_prod]
  refine sum_congr rfl fun y _ => congrArg (· * _) ?_
  rw [← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl fun t _ => ?_
  simp only [bits_div k _ t, littleC, rippleEntry, (ZMod.val_injective 2).eq_iff]

end
end OAI.PowerSaving.AxisTensor

namespace OAI.PowerSaving
noncomputable section

abbrev RippleEngine.{U} (z : ℝ) : Prop :=
  0 ≤ z ∧ ∀ (pt : RAM.Paint) (mode : Bool) {Idx : Type U}
    (dim : Idx → ℕ) (vals : ∀ i, Binary.Bits (dim i) → ℂ),
    RAM.Can mode (fun i => 2 ^ dim i) (RAM.simIn pt) (RAM.bundle pt)
      (fun i => RAM.givenBits pt (dim i) (vals i))
      (fun i => (Binary.bits (dim i)).tape (Binary.ripple (dim i) (vals i)))
      (fun i => 2 ^ dim i * envelope z (dim i))

namespace RAM.Bench
open Ty Finset AxisTensor Binary
universe U V
variable {cl : Paint} {z : ℝ} {m : Bool} {ι : Type U} {b : Bench m ι}

abbrev Tables (b : Bench m ι) (W : ι → ℕ) (cl : Paint) (N : ι → ℕ) (v : ι → Line) : Prop :=
  b.Moves W (a (c cl)) (fun i => Tape.tab (N i) (v i))

abbrev HasI (b : Bench m ι) : Prop := b.Moves (fun _ => 0) sc (fun _ => Complex.I)

theorem engine_tab (hE : RippleEngine.{U} z) {k l n : ι → ℕ} {y : ι → Line}
    (hw : ∀ i, n i = 2^k i) (hkl : ∀ i, k i ≤ l i) (hn : b.FreeWord n) (hk : b.FreeWord k)
    (hI : b.HasI) (hy : b.Tables n cl n y) :
    b.Tables (fun i => n i * envelope z (l i)) cl n (fun i => blockRipple (k i) (y i)) := by
  have tb : ∀ i (g : Line), Tape.tab (n i) g = (bits (k i)).tape (fun e => g ((bits (k i)).loc e)) :=
    fun i g => by rw [hw i, ← bits_len, Layout.tab_eq_tape]
  have call := ((hE.2 cl m k (fun i e => y i ((bits (k i)).loc e))).ambient
    (hn.small.mono fun i => (hw i).ge)).mono (fun i =>
      Nat.mul_le_mul (hw i).ge (envelope_monotone hE.1 (hkl i)))
  refine Can.congr (Can.then_do (hk.toMoves.anyCost.pair (hI.anyCost.pair
    ((hy.weaken (Dom.of_le fun i => Nat.le_mul_of_pos_right _
      (envelope_positive z _))).congr fun i => tb i _))) call) fun i => ?_
  rw [tb i]
  congr 1
  funext e
  exact (blockRipple_loc _ _ e).symm

def RateTableEngine (b : Bench m ι) (rate : ι → ℕ → ℕ) : Prop :=
  (∀ i k, 0 < rate i k) ∧ ∀ {κ : Type U} {q : Bench m κ} {f : κ → ι}, q.FreeReads b f →
    ∀ {cl : Paint} {k l n : κ → ℕ} {y : κ → Line},
      (∀ i, n i = 2^k i) → (∀ i, k i ≤ l i) → q.FreeWord n → q.FreeWord k →
      q.HasI → q.Tables n cl n y →
      q.Tables (fun i => n i * rate (f i) (l i)) cl n
        (fun i => blockRipple (k i) (y i))

abbrev TableEngine (b : Bench m ι) (z : ℝ) : Prop := b.RateTableEngine fun _ => envelope z

theorem RateTableEngine.transfer {rate : ι → ℕ → ℕ} {κ : Type U} {q : Bench m κ} {f : κ → ι}
    (engine : b.RateTableEngine rate) (read : q.FreeReads b f) :
    q.RateTableEngine (fun i => rate (f i)) :=
  ⟨fun i => engine.1 (f i), fun access => engine.2 (access.next read)⟩

theorem TableEngine.of_ripple (engine : RippleEngine.{U} z) : b.TableEngine z :=
  ⟨fun _ => envelope_positive z, fun _ => engine_tab engine⟩

theorem RateTableEngine.run {rate : ι → ℕ → ℕ} (engine : b.RateTableEngine rate) {cl : Paint}
    {k l n : ι → ℕ} {y : ι → Line}
    (hw : ∀ i, n i = 2^k i) (hkl : ∀ i, k i ≤ l i)
    (hn : b.FreeWord n) (hk : b.FreeWord k) (hi : b.HasI) (hy : b.Tables n cl n y) :
    b.Tables (fun i => n i * rate i (l i)) cl n
      (fun i => blockRipple (k i) (y i)) :=
  engine.2 (f := id) ⟨Can.id, Small.self _⟩ hw hkl hn hk hi hy

end RAM.Bench
end
end OAI.PowerSaving

end

section

namespace OAI.PowerSaving.ReelKit

open Binary
noncomputable section

structure Stroke where
  ix : ℕ → ℕ
  dye : Line
  partner : ℕ → ℕ

namespace Stroke

def applyM (u : Stroke) (x : Line) : Line := fun i => u.dye i * x (u.ix i)

def applyC (u : Stroke) (x : Line) : Line := fun i =>
  if u.partner i = i then x i else ca * x i + cb * x (u.partner i)

def send (u : Stroke) (x : Line) : Line := u.applyC (u.applyM x)

structure Sound (u : Stroke) (n : ℕ) : Prop where
  bdix : ∀ i < n, u.ix i < n
  bdp : ∀ i < n, u.partner i < n
  pair : ∀ i, u.partner (u.partner i)=i
  awayix : ∀ i, n ≤ i → u.ix i=i
  awayp : ∀ i, n ≤ i → u.partner i=i
  awayd : ∀ i, n ≤ i → u.dye i=1

end Stroke

structure Reel where
  beats : ℕ
  atBeat : ℕ → Stroke

namespace Reel

def reach (p : Reel) (x : Line) : ℕ → Line
  | 0 => x
  | t+1 => (p.atBeat t).send (reach p x t)

def go (p : Reel) (x : Line) : Line := p.reach x p.beats

def Sound (p : Reel) (n : ℕ) : Prop := ∀ t < p.beats, (p.atBeat t).Sound n

end Reel
end
end OAI.PowerSaving.ReelKit

end

section

set_option linter.all false


namespace OAI

namespace PowerSaving.RAM
open Ty Finset Spectral
noncomputable section

namespace Bench
universe U V
variable {ι : Type U} {κ : Type V} {m : Bool} {b : Bench m ι}
  {n k S : ι→ℕ} {t : Ty}

lemma WordIn.branch {x y : ι→ℕ} (h : b.FreeWord n) (g : b.FreeWord x) (j : b.FreeWord y) :
    b.FreeWord fun i => if n i=0 then x i else y i :=
  ⟨PolyCan.branch h.dry g.dry j.dry, (g.small.add j.small).mono fun _ => by split <;> omega⟩
lemma pick_all {n k : ι→ℕ} (x : ι→ℕ→T t)
    (h : b.Moves (fun _ => 0) (a t) fun i => Tape.tab (n i) (x i)) (g : b.FreeWord k) :
    b.Moves (fun _ => 0) t fun i => if k i<n i then x i (k i) else t.blank :=
  (Can.look h g.toMoves).congr fun _ => by simp [Tape.look_tab]
lemma square_pow {z : ι→ℂ} {u : ι→ℕ}
    (g : b.Moves (fun _ => 0) (a sc) fun i => tablePow (z i) (k i)) (hk : b.FreeWord n)
    (hn : ∀ i,0<n i ∧ n i≤2^k i) (hz : ∀ i, z i^n i=1) (hu : b.FreeWord u) :
    b.Moves (fun _ => 0) sc fun i => chirp (z i) (u i) :=
  (Can.pick (fun i r => z i ^ r) g ((hu.mul hu).residue hk).toMoves fun i =>
    (Nat.mod_lt _ (hn i).1).trans_le (hn i).2).congr fun i => power_mod (hz i) _

end Bench
end
end PowerSaving.RAM

end OAI

namespace OAI
namespace PowerSaving
open Binary RAM RAM.Ty Finset
noncomputable section
namespace Pro2Summary

end Pro2Summary
end

namespace WeightTable
noncomputable section
open RAM RAM.Ty Binary Finset
universe U

def digitWeight (e o : ℂ) (j r : ℕ) : ℂ :=
  ∏ l ∈ range j, if r / 2 ^ l % 2 = 0 then e else o

lemma digitWeight_bit (e o : ℂ) (j q : ℕ) (b : Bool) :
    digitWeight e o (j + 1) (Nat.bit b q) = cond b o e * digitWeight e o j q := by
  unfold digitWeight
  rw [Finset.prod_range_succ', pow_zero, Nat.div_one, Nat.bit_mod_two, mul_comm]
  congr 1
  · cases b <;> simp
  · refine Finset.prod_congr rfl fun l _ => ?_
    rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.bit_div_two]

section Programs

theorem weightTable {m : Bool} {ι : Type U} {b : Bench m ι} {k : ι → ℕ} {E O : ι → ℂ}
    (g : ι → ℕ → ℕ → ℂ) (g0 : ∀ i, g i 0 0 = 1)
    (gs : ∀ i j q (b : Bool), g i (j + 1) (Nat.bit b q) = cond b (O i) (E i) * g i j q)
    (hE : b.Moves (fun _ => 0) sc E) (hO : b.Moves (fun _ => 0) sc O) (hk : b.FreeWord k)
    (hs : Small b.size fun i => 2 ^ k i) :
    b.Moves (fun i => 2 ^ k i) (a sc) fun i => Tape.tab (2 ^ k i) (g i (k i)) :=
  Bench.doublingTable (f := g) (E := fun i y => E i * y) (O := fun i y => O i * y) hk hs
    (Can.one.congr fun i => (g0 i).symm)
    (fun _ _ hp _ hy => (hE.transfer hp).mul hy) (fun _ _ hp _ hy => (hO.transfer hp).mul hy)
    fun i j r => by
      have h := gs i j r.div2 r.bodd
      rw [Nat.bit_bodd_div2, Nat.div2_val] at h
      rw [h, Nat.mod_two_of_bodd]
      cases r.bodd <;> simp


end Programs
end
end WeightTable
end PowerSaving
end OAI

namespace OAI
namespace PowerSaving.RAM
open Ty Binary
universe U V

section
variable {ι : Type U} {κ : Type V} {m : Bool} {B : ι → ℕ} {s t q : Ty} {x : ι → T s}



end

end PowerSaving.RAM
end OAI


namespace OAI.PowerSaving.Binary
open Matrix Finset
noncomputable section



end
end OAI.PowerSaving.Binary

namespace OAI.PowerSaving.RAM
open Binary Matrix Ty Finset
noncomputable section
universe U



section
universe V
variable {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ] {ι : Type U} {m : Bool} {B : ι → ℕ} {s t : Ty} {x : ι → T s} {cl : Paint} {n N : ι → ℕ}


end
end
end OAI.PowerSaving.RAM

end

section
set_option linter.all false

section

namespace OAI
namespace PowerSaving.ReelKit
open Binary Spectral Matrix Finset
noncomputable section


namespace Stroke


namespace Sound
variable {u : Stroke} {n n' : ℕ}

lemma wider (h : u.Sound n) (hn : n ≤ n') : u.Sound n' :=
  ⟨fun i hi => if g : i < n then (h.bdix i g).trans_le hn else by rw [h.awayix i (by omega)]; exact hi,
   fun i hi => if g : i < n then (h.bdp i g).trans_le hn else by rw [h.awayp i (by omega)]; exact hi,
   h.pair, fun i _ => h.awayix i (by omega), fun i _ => h.awayp i (by omega),
   fun i _ => h.awayd i (by omega)⟩

lemma send_away (h : u.Sound n) (x : Line) {i : ℕ} (hi : n ≤ i) : u.send x i = x i := by
  simp [send, applyC, applyM, h.awayp i hi, h.awayix i hi, h.awayd i hi]

lemma send_congr (h : u.Sound n) {x y : Line} (e : ∀ k < n, x k = y k) {i : ℕ} (hi : i < n) :
    u.send x i = u.send y i := by
  simp only [send, applyC, applyM, e _ (h.bdix i hi), e _ (h.bdix _ (h.bdp i hi))]

end Sound

def idStroke : Stroke := ⟨id,fun _ => 1,id⟩

lemma sound_idStroke (n : ℕ) : idStroke.Sound n :=
  ⟨fun _ hi => hi, fun _ hi => hi, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def plain (n : ℕ) (l : ℕ→ℕ) (d : Line) : Stroke :=
  ⟨fun i => if i < n then l i else i, fun i => if i < n then d i else 1, id⟩

lemma plain_sound {n : ℕ} {l : ℕ → ℕ} (d : Line) (h : ∀ i < n, l i < n) : (plain n l d).Sound n :=
  ⟨fun i hi => by simp [plain, hi, h i hi], fun _ hi => hi, fun _ => rfl,
   fun i hi => by simp [plain, show ¬ i < n by omega], fun _ _ => rfl,
   fun i hi => by simp [plain, show ¬ i < n by omega]⟩

lemma plain_send (n : ℕ) (l : ℕ → ℕ) (d x : Line) (i : ℕ) :
    (plain n l d).send x i = if i < n then d i * x (l i) else x i := by
  by_cases h : i < n <;> simp [send, applyC, applyM, plain, h]

def sideBySide (p : ℕ) (u v : Stroke) : Stroke where
  ix i := if i<p then u.ix i else p+v.ix (i-p)
  dye i := if i<p then u.dye i else v.dye (i-p)
  partner i := if i<p then u.partner i else p+v.partner (i-p)

lemma Sound.sideBySide {p q : ℕ} {a b : Stroke} (h : a.Sound p) (g : b.Sound q) :
    (sideBySide p a b).Sound (p+q) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i => ?_, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_⟩ <;> simp only [Stroke.sideBySide]
  · by_cases c : i < p
    · rw [if_pos c]; exact lt_of_lt_of_le (h.bdix i c) (Nat.le_add_right _ _)
    · rw [if_neg c]
      exact Nat.add_lt_add_left (g.bdix (i-p) (Nat.sub_lt_left_of_lt_add (not_lt.mp c) hi)) p
  · by_cases c : i < p
    · rw [if_pos c]; exact lt_of_lt_of_le (h.bdp i c) (Nat.le_add_right _ _)
    · rw [if_neg c]
      exact Nat.add_lt_add_left (g.bdp (i-p) (Nat.sub_lt_left_of_lt_add (not_lt.mp c) hi)) p
  · by_cases c : i < p
    · rw [if_pos c, if_pos (h.bdp i c), h.pair]
    · rw [if_neg c, if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _)),
        Nat.add_sub_cancel_left, g.pair]; exact Nat.add_sub_cancel' (not_lt.mp c)
  · have hp : p ≤ i := le_trans (Nat.le_add_right p q) hi
    rw [if_neg (not_lt.mpr hp), g.awayix (i-p) (Nat.le_sub_of_add_le' hi)]
    exact Nat.add_sub_cancel' hp
  · have hp : p ≤ i := le_trans (Nat.le_add_right p q) hi
    rw [if_neg (not_lt.mpr hp), g.awayp (i-p) (Nat.le_sub_of_add_le' hi)]
    exact Nat.add_sub_cancel' hp
  · have hp : p ≤ i := le_trans (Nat.le_add_right p q) hi
    rw [if_neg (not_lt.mpr hp), g.awayd (i-p) (Nat.le_sub_of_add_le' hi)]

lemma send_sideBySide {p : ℕ} {a : Stroke} (b : Stroke) (h : a.Sound p) (x : Line) (i : ℕ) :
    (sideBySide p a b).send x i = if i < p then a.send x i else b.send (fun k => x (p+k)) (i-p) := by
  by_cases hi : i < p
  · simp [send, applyC, applyM, sideBySide, hi, h.bdp i hi]
  · have e : (p + b.partner (i-p) = i) ↔ (b.partner (i-p) = i-p) := by omega
    simp [send, applyC, applyM, sideBySide, hi, e]

end Stroke
open Stroke


namespace Reel


namespace Sound
variable {u : Reel} {n n' : ℕ}
lemma wider (h : u.Sound n) (hn : n ≤ n') : u.Sound n' := fun t ht => (h t ht).wider hn
end Sound

def wait (d : ℕ) : Reel := ⟨d,fun _ => idStroke⟩

lemma sound_wait (d n : ℕ) : (wait d).Sound n := fun _ _ => sound_idStroke n

def tick (s : Stroke) : Reel := ⟨1,fun _ => s⟩

lemma sound_tick {s : Stroke} {n : ℕ} (h : s.Sound n) : (tick s).Sound n := fun _ _ => h

def stack (a b : Reel) : Reel :=
  ⟨a.beats+b.beats,fun i => if i<a.beats then a.atBeat i else b.atBeat (i-a.beats)⟩

lemma Sound.stack {n : ℕ} {a b : Reel} (h : a.Sound n) (g : b.Sound n) :
    (a.stack b).Sound n := fun t ht => by
  simp only [Reel.stack] at ht ⊢
  split_ifs with c
  · exact h t c
  · exact g _ (by omega)

def parallel (p : ℕ) (a b : Reel) : Reel :=
  ⟨a.beats, fun i => sideBySide p (a.atBeat i) (b.atBeat i)⟩

theorem Sound.parallel {p q : ℕ} {a b : Reel} (h : a.Sound p) (g : b.Sound q)
    (hl : a.beats=b.beats) :
    (Reel.parallel p a b).Sound (p+q) :=
  fun t ht => (h t ht).sideBySide (g t (hl ▸ ht))

def atOffset (p : ℕ) (a : Reel) : Reel := parallel p (wait a.beats) a

def scaleReel (n : ℕ) (d : Line) : Reel :=
  tick (Stroke.plain n id d)

def permReel (n : ℕ) (q : ℕ→ℕ) : Reel :=
  tick (Stroke.plain n q (fun _ => 1))

variable {p a b : Reel} {n : ℕ}

@[simp] lemma go_tick (s : Stroke) (x : Line) : (tick s).go x = s.send x := rfl

lemma go_stack (a b : Reel) (x : Line) : (a.stack b).go x = b.go (a.go x) := by
  have h1 : ∀ t ≤ a.beats, (a.stack b).reach x t = a.reach x t := fun t ht => by
    induction t with
    | zero => rfl
    | succ t ih => simp only [reach]; rw [ih (Nat.le_of_succ_le ht)]; simp [stack, show t < a.beats from ht]
  have h2 : ∀ s, (a.stack b).reach x (a.beats + s) = b.reach (a.go x) s := fun s => by
    induction s with
    | zero => exact h1 _ le_rfl
    | succ s ih => rw [← add_assoc]; simp only [reach]; rw [ih]; simp [stack]
  exact h2 b.beats

@[simp] lemma go_wait (d : ℕ) (x : Line) : (wait d).go x = x := by
  have : ∀ t, (wait d).reach x t = x := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => show idStroke.send _ = _; rw [ih]; funext i; simp [send, applyC, applyM, idStroke]
  exact this d

lemma go_away (h : p.Sound n) (x : Line) {i : ℕ} (hi : n ≤ i) : p.go x i = x i := by
  have : ∀ t ≤ p.beats, p.reach x t i = x i := fun t ht => by
    induction t with
    | zero => rfl
    | succ t ih => simp only [reach]; rw [(h t (by omega)).send_away _ hi, ih (by omega)]
  exact this _ le_rfl

lemma go_parallel {q : ℕ} (h : a.Sound q) (hl : a.beats = b.beats) (x : Line) (i : ℕ) :
    (parallel q a b).go x i = if i < q then a.go x i else b.go (fun k => x (q+k)) (i-q) := by
  have H : ∀ t ≤ a.beats, (parallel q a b).reach x t =
      fun i => if i < q then a.reach x t i else b.reach (fun k => x (q+k)) t (i-q) := fun t ht => by
    induction t with
    | zero => funext i; split_ifs <;> simp only [reach]; congr 1; omega
    | succ t ih =>
      funext i
      show (sideBySide q (a.atBeat t) (b.atBeat t)).send _ i = _
      rw [send_sideBySide _ (h t ht), ih (Nat.le_of_succ_le ht)]
      split_ifs with c
      · exact (h t ht).send_congr (fun k hk => if_pos hk) c
      · congr 1; funext k; simp
  show _ = if i < q then a.reach x a.beats i else b.reach _ b.beats (i - q)
  rw [← hl]; exact congrFun (H _ le_rfl) i

lemma go_atOffset (o : ℕ) (r : Reel) (x : Line) (i : ℕ) :
    (atOffset o r).go x i = if i < o then x i else r.go (fun k => x (o+k)) (i-o) := by
  rw [atOffset, go_parallel (b := r) (sound_wait r.beats o) rfl, go_wait]

lemma scaleReel_go (n : ℕ) (d x : Line) (i : ℕ) :
    (scaleReel n d).go x i = if i < n then d i * x i else x i := plain_send n id d x i

lemma permReel_go (n : ℕ) (q : ℕ → ℕ) (x : Line) (i : ℕ) :
    (permReel n q).go x i = if i < n then x (q i) else x i := by simp [permReel, plain_send]





end Reel
end
end PowerSaving.ReelKit
end OAI

namespace OAI
namespace PowerSaving.ReelKit
open Reel Stroke Spectral
noncomputable section

structure Zone where
  lo : ℕ
  wide : ℕ

namespace Zone

def has (u : Zone) (i : ℕ) : Prop := u.lo ≤ i ∧ i < u.lo+u.wide

instance instDecidableHas (u : Zone) (i : ℕ) : Decidable (u.has i) :=
  inferInstanceAs (Decidable (_ ∧ _))

def Fits (u : Zone) (n : ℕ) : Prop := ∀ i, u.has i → i < n

def Sep (u v : Zone) : Prop := ∀ i, u.has i → ¬ v.has i

lemma Sep.symm {u v : Zone} (h : u.Sep v) : v.Sep u := fun i h1 h2 => h i h2 h1

def peek (u : Zone) (x : Line) : Line := fun k => x (u.lo + k)

def enter (u : Zone) (T : Line → Line) (x : Line) : Line :=
  fun j => if u.has j then T (u.peek x) (j - u.lo) else x j

def slim (u : Zone) (n : ℕ) : Zone := ⟨u.lo,n⟩

lemma slim_has {u : Zone} {n i : ℕ} (hn : n ≤ u.wide) (h : (u.slim n).has i) : u.has i :=
  ⟨h.1, lt_of_lt_of_le h.2 (Nat.add_le_add_left hn _)⟩

lemma Fits.slim {u : Zone} {v n : ℕ} (h : u.Fits v) (hn : n ≤ u.wide) :
    (u.slim n).Fits v := fun i hi => h i (slim_has hn hi)

lemma has_add {u : Zone} {k : ℕ} (hk : k < u.wide) : u.has (u.lo + k) := ⟨by omega, by omega⟩

lemma not_has {u v : Zone} (h : u.Sep v) {k : ℕ} (hk : k < v.wide) : ¬ u.has (v.lo + k) :=
  fun hh => h _ hh (has_add hk)

lemma has_cases {u : Zone} {j : ℕ} (h : u.has j) : ∃ k < u.wide, j = u.lo + k :=
  ⟨j - u.lo, by have := h.1; have := h.2; omega, by have := h.1; omega⟩

end Zone
open Zone

def conjugateReel (a b c d : Reel) : Reel := ((a.stack b).stack c).stack d

def lift (D : Zone) (T : Line → Line) (x : Line) : Line :=
  fun j => if D.has j then T x (j - D.lo) else 0

lemma lift_app (Z : Zone) (T : Line → Line) (y : Line) (j : ℕ) :
    lift Z T y j = if Z.has j then T y (j - Z.lo) else 0 := rfl

def Adds (r : Reel) (D : Zone) (T : Line → Line) : Prop :=
  ∀ x j, r.go x j = if D.has j then x j + T x (j - D.lo) else x j

theorem Adds.go {r : Reel} {D : Zone} {T : Line → Line} (h : Adds r D T) (x : Line) :
    r.go x = x + lift D T x := by
  funext j; rw [h x j]; simp only [Pi.add_apply, lift]; split_ifs <;> simp

structure Acts (r : Reel) (rd wr : ℕ → Prop) (D : Line → Line) : Prop where
  go : ∀ x, r.go x = x + D x
  add : ∀ x y, D (x + y) = D x + D y
  reads : ∀ x y, (∀ j, rd j → x j = y j) → D x = D y
  writes : ∀ x j, ¬ wr j → D x j = 0


lemma lift_neg {Z : Zone} {T T' : Line → Line} (e : ∀ x k, T' x k = -T x k) (x : Line) :
    lift Z T' x = -lift Z T x := by
  funext j; simp only [lift_app, Pi.neg_apply, e]; split_ifs <;> simp

namespace Acts
variable {r a b c d : Reel} {rd wr r2 w2 : ℕ → Prop} {D D2 : Line → Line}

theorem congr {D' : Line → Line} (h : Acts r rd wr D) (e : ∀ x, D x = D' x) : Acts r rd wr D' := by
  obtain rfl : D = D' := funext e
  exact h

theorem of {S Z : Zone} (G : Line → Line)
    (hg : Adds r Z fun x => G (S.peek x))
    (ha : ∀ x y, G (x + y) = G x + G y)
    (hr : ∀ x y, (∀ k < S.wide, x k = y k) → ∀ k < Z.wide, G x k = G y k) :
    Acts r S.has Z.has (lift Z fun x => G (S.peek x)) where
  go := hg.go
  add x y := by
    funext j; simp only [lift, Pi.add_apply]; split_ifs
    · exact congrFun (ha (S.peek x) (S.peek y)) _
    · simp
  reads x y hxy := by
    funext j; simp only [lift]; split_ifs with hj
    · exact hr _ _ (fun k hk => hxy _ (has_add hk)) _ (by have := hj.1; have := hj.2; omega)
    · rfl
  writes x j hj := if_neg hj

lemma keep (h : Acts r rd wr D) {y E : Line} (hE : ∀ j, rd j → E j = 0) : D (y + E) = D y :=
  h.reads _ _ fun j hj => by rw [Pi.add_apply, hE j hj, add_zero]

theorem conjugateReel (ha : Acts a rd wr D) (hb : Acts b r2 w2 D2)
    (hc : Acts c rd wr fun x => -D x) (hd : Acts d r2 w2 fun x => -D2 x)
    (h1 : ∀ j, rd j → ¬ wr j) (h2 : ∀ j, rd j → ¬ w2 j) (h3 : ∀ j, r2 j → ¬ w2 j) :
    Acts (ReelKit.conjugateReel a b c d) rd w2 (fun x => D2 (D x)) where
  go x := by
    have k1 : D (x + D x) = D x := ha.keep fun j hj => ha.writes x j (h1 j hj)
    have k2 : ∀ y, D (y + D2 y) = D y := fun y => ha.keep fun j hj => hb.writes y j (h2 j hj)
    have k3 : ∀ y, D2 (x + D2 y) = D2 x := fun y => hb.keep fun j hj => hb.writes y j (h3 j hj)
    simp only [ReelKit.conjugateReel, go_stack, ha.go, hb.go, hc.go, hd.go]
    rw [k2, k1, show x + D x + D2 (x + D x) + -D x = x + D2 (x + D x) by abel, k3, hb.add]; abel
  add x y := by rw [ha.add, hb.add]
  reads x y h := by rw [ha.reads x y h]
  writes x j h := hb.writes _ j h

end Acts
end
end PowerSaving.ReelKit
end OAI

namespace OAI
namespace PowerSaving.ReelKit
open Zone Reel Stroke Spectral Binary Complex Finset
noncomputable section

lemma Sep.slim_left {u v : Zone} (h : u.Sep v) {n : ℕ} (hn : n ≤ u.wide) : (u.slim n).Sep v :=
  fun i hi => h i (slim_has hn hi)

lemma enter_on (Z : Zone) (T : Line → Line) (x : Line) {k : ℕ} (hk : k < Z.wide) :
    Z.enter T x (Z.lo + k) = T (Z.peek x) k := by
  rw [enter, if_pos (has_add hk), Nat.add_sub_cancel_left]

lemma enter_off {Z Y : Zone} (h : Z.Sep Y) (T : Line → Line) (x : Line) {k : ℕ}
    (hk : k < Y.wide) : Z.enter T x (Y.lo + k) = x (Y.lo + k) := if_neg (not_has h hk)

lemma enter_off' {Z : Zone} {T : Line → Line} {x : Line} {j : ℕ} (h : ¬ Z.has j) :
    Z.enter T x j = x j := if_neg h

lemma freq_add' (n : ℕ) (u : ℂ) (a b : Line) (i : ℕ) :
    freq n u (fun m => a m + b m) i = freq n u a i + freq n u b i := by
  simp only [freq, mul_add, sum_add_distrib]

def scaleZones (u v : Zone) (f g : Line) : Reel :=
  tick ⟨id, (fun i => if u.has i then f (i-u.lo) else if v.has i then g (i-v.lo)
          else 1),id⟩

def zoneSwap (u v : Zone) (i : ℕ) :=
  if u.has i then v.lo+(i-u.lo)
  else if v.has i then u.lo+(i-v.lo) else i

def mixZones (u v : Zone) : Reel := tick ⟨id,fun _ => 1,zoneSwap u v⟩

lemma zoneSwap_u {u v : Zone} {k : ℕ} (hk : k < u.wide) : zoneSwap u v (u.lo+k) = v.lo+k := by
  rw [zoneSwap, if_pos (has_add hk), Nat.add_sub_cancel_left]

lemma zoneSwap_v {u v : Zone} (h : u.Sep v) {k : ℕ} (hk : k < v.wide) :
    zoneSwap u v (v.lo+k) = u.lo+k := by
  rw [zoneSwap, if_neg (not_has h hk), if_pos (has_add hk), Nat.add_sub_cancel_left]

lemma zoneSwap_off {u v : Zone} {j : ℕ} (h1 : ¬ u.has j) (h2 : ¬ v.has j) : zoneSwap u v j = j := by
  rw [zoneSwap, if_neg h1, if_neg h2]

lemma sound_scaleZones {u v : Zone} {n : ℕ} {f g : Line} (hu : u.Fits n) (hv : v.Fits n) :
    (scaleZones u v f g).Sound n :=
  sound_tick ⟨fun _ hi => hi, fun _ hi => hi, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun i hi => by
      simp only; rw [if_neg fun c => by have := hu i c; omega, if_neg fun c => by have := hv i c; omega]⟩

lemma sound_mixZones {u v : Zone} {n : ℕ} (hu : u.Fits n) (hv : v.Fits n) (hw : u.Sep v)
    (he : u.wide = v.wide) : (mixZones u v).Sound n := by
  refine sound_tick ⟨fun _ hi => hi, fun i hi => ?_, fun i => ?_, fun _ _ => rfl,
    fun i hi => zoneSwap_off (fun c => by have := hu i c; omega) (fun c => by have := hv i c; omega),
    fun _ _ => rfl⟩
  · show zoneSwap u v i < n
    by_cases a : u.has i
    · obtain ⟨k, hk, rfl⟩ := has_cases a; rw [zoneSwap_u hk]; exact hv _ (has_add (by omega))
    · by_cases b : v.has i
      · obtain ⟨k, hk, rfl⟩ := has_cases b; rw [zoneSwap_v hw hk]; exact hu _ (has_add (by omega))
      · rwa [zoneSwap_off a b]
  · show zoneSwap u v (zoneSwap u v i) = i
    by_cases a : u.has i
    · obtain ⟨k, hk, rfl⟩ := has_cases a; rw [zoneSwap_u hk, zoneSwap_v hw (by omega)]
    · by_cases b : v.has i
      · obtain ⟨k, hk, rfl⟩ := has_cases b; rw [zoneSwap_v hw hk, zoneSwap_u (by omega)]
      · rw [zoneSwap_off a b, zoneSwap_off a b]


def butterflyReel (u v : Zone) : Reel :=
  ((scaleZones u v (fun _ => 1) (fun _ => I)).stack (mixZones u v)).stack
    (scaleZones u v (fun _ => 1-I) (fun _ => 1+I))


def shearT (z : ℂ) := 1 + z * starRingEnd ℂ z
def shearB (z : ℂ) := I * shearT z + z
def shearG (z : ℂ) := (-2) * (shearB z + I * shearT z)
def shearX (z : ℂ) := (-4) * shearB z * shearT z
def shearY (z : ℂ) := (-2) * (shearB z + shearT z) * (shearB z - shearT z)

theorem shear_factors_ne (z : ℂ) : shearX z ≠ 0 ∧ shearY z ≠ 0 ∧ shearG z ≠ 0 := by
  have t : (shearT z).re = 1+normSq z := by simp [shearT,mul_conj]
  have ti : (shearT z).im = 0 := by simp [shearT,mul_conj]
  have pos : 0 < 1 + normSq z + z.im := by
    rw [normSq_apply]
    nlinarith [sq_nonneg z.re, sq_nonneg (z.im+1/2)]
  have posT : 0 < 1 + normSq z := by linarith [normSq_nonneg z]
  have bi : (shearB z).im = 1+normSq z+z.im := by simp [shearB,t]
  have hn : ∀ a : ℂ, 0<a.im → a≠0 := fun a h e => by simp [e] at h
  have hB : shearB z ≠ 0 := hn _ (by simpa [bi] using pos)
  have hT : shearT z ≠ 0 := fun e => by rw [e] at t; simp at t; linarith
  have hp : shearB z + shearT z ≠ 0 := hn _ (by simpa [ti,bi] using pos)
  have hm : shearB z - shearT z ≠ 0 := hn _ (by simpa [ti,bi] using pos)
  have hg : shearB z + I*shearT z ≠ 0 := hn _ (by simp [bi,t]; linarith)
  exact ⟨mul_ne_zero (mul_ne_zero (by norm_num) hB) hT,
    mul_ne_zero (mul_ne_zero (by norm_num) hp) hm,mul_ne_zero (by norm_num) hg⟩

def threeMixReel (u v : Zone) (a b c d e f g h : Line) : Reel :=
  let mix := mixZones u v
  ((((((scaleZones u v a (fun i => I*b i)).stack mix).stack
    (scaleZones u v (fun i => (1-I)*c i) (fun i => (I-1)*d i))).stack mix).stack
    (scaleZones u v (fun i => (1-I)*e i) (fun i => (I-1)*f i))).stack mix).stack
    (scaleZones u v (fun i => (1-I)*g i) (fun i => (1+I)*h i))

def addScaledReel (u v : Zone) (f : Line) : Reel :=
  threeMixReel u v (fun i => shearG (f i)) (fun i => shearX (f i))
    (fun i => -(shearB (f i) + shearT (f i))) (fun i => shearB (f i) - shearT (f i))
    (fun i => shearB (f i)) (fun i => shearT (f i))
    (fun i => (shearX (f i) * shearG (f i))⁻¹)
    (fun i => (shearY (f i) * shearX (f i))⁻¹)

private def threeH (a b c d e f g h p q : ℂ) : ℂ × ℂ :=
  let x := a*p+b*q
  let y := a*p-b*q
  let z := c*x+d*y
  let w := c*x-d*y
  (g*(e*z+f*w),h*(e*z-f*w))

private theorem threeH_shear (z p q : ℂ) :
    threeH (shearG z) (shearX z) (-(shearB z+shearT z)) (shearB z-shearT z)
      (shearB z) (shearT z) ((shearX z*shearG z)⁻¹) ((shearY z*shearX z)⁻¹) p q = (p+z*q,q) := by
  obtain ⟨hx,hy,hg⟩ := shear_factors_ne z
  apply Prod.ext <;> dsimp [threeH] <;> field_simp [hx,hy,hg] <;>
    simp only [shearX,shearY,shearG,shearB] <;> ring_nf <;> norm_num [I_sq] <;> ring


def PairMap (r : Reel) (u v : Zone) (f : ℕ → ℂ → ℂ → ℂ × ℂ) : Prop :=
  ∀ x, (∀ k < u.wide, r.go x (u.lo+k) = (f k (x (u.lo+k)) (x (v.lo+k))).1 ∧
      r.go x (v.lo+k) = (f k (x (u.lo+k)) (x (v.lo+k))).2) ∧
    ∀ j, ¬ u.has j → ¬ v.has j → r.go x j = x j

section
variable {u v : Zone} (hv : u.wide=v.wide) (hw : u.Sep v)
include hv hw

theorem PairMap.stack {a b : Reel} {f g : ℕ → ℂ → ℂ → ℂ × ℂ} (ha : PairMap a u v f)
    (hb : PairMap b u v g) : PairMap (a.stack b) u v (fun i p q => g i (f i p q).1 (f i p q).2) :=
  fun x => ⟨fun k hk => by
    rw [go_stack, ((hb _).1 k hk).1, ((hb _).1 k hk).2, ((ha x).1 k hk).1, ((ha x).1 k hk).2]
    exact ⟨rfl, rfl⟩, fun j h1 h2 => by rw [go_stack, (hb _).2 j h1 h2, (ha x).2 j h1 h2]⟩

omit hv hw in
theorem PairMap.congr {r : Reel} {f g : ℕ → ℂ → ℂ → ℂ × ℂ} (h : PairMap r u v f)
    (e : ∀ i p q, f i p q = g i p q) : PairMap r u v g := by
  obtain rfl : f = g := funext fun i => funext fun p => funext fun q => e i p q
  exact h

lemma scaleZones_pair (f g : Line) :
    PairMap (scaleZones u v f g) u v (fun k p q => (f k * p, g k * q)) := fun x => by
  have e : ∀ j, (scaleZones u v f g).go x j =
      (if u.has j then f (j-u.lo) else if v.has j then g (j-v.lo) else 1) * x j := fun j => by
    simp [scaleZones, send, applyC, applyM]
  refine ⟨fun k hk => ⟨?_, ?_⟩, fun j h1 h2 => ?_⟩ <;> rw [e]
  · rw [if_pos (has_add hk), Nat.add_sub_cancel_left]
  · rw [if_neg (not_has hw (by omega)), if_pos (has_add (by omega)), Nat.add_sub_cancel_left]
  · rw [if_neg h1, if_neg h2, one_mul]

lemma mixZones_pair : PairMap (mixZones u v) u v (fun _ p q => (ca*p + cb*q, ca*q + cb*p)) := fun x => by
  have e : ∀ j, (mixZones u v).go x j =
      if zoneSwap u v j = j then x j else ca * x j + cb * x (zoneSwap u v j) := fun j => by
    simp [mixZones, send, applyC, applyM]
  have d : ∀ k < u.wide, v.lo + k ≠ u.lo + k := fun k hk c =>
    hw _ (has_add hk) (by rw [← c]; exact has_add (by omega))
  refine ⟨fun k hk => ⟨?_, ?_⟩, fun j h1 h2 => ?_⟩ <;> rw [e]
  · rw [zoneSwap_u hk, if_neg (d k hk)]
  · rw [zoneSwap_v hw (by omega), if_neg (d k hk).symm]
  · rw [zoneSwap_off h1 h2, if_pos rfl]

lemma butterflyReel_pair : PairMap (butterflyReel u v) u v (fun _ p q => (p+q, p-q)) :=
  (((scaleZones_pair hv hw _ _).stack hv hw (mixZones_pair hv hw)).stack hv hw (scaleZones_pair hv hw _ _)).congr
    fun i p q => by
      simp only [ca, cb, Prod.mk.injEq]
      exact ⟨by linear_combination (-p/2 + (I-2)*q/2) * I_sq,
        by linear_combination ((I+2)*q/2 - p/2) * I_sq⟩


theorem threeMix_pair (a b c d e f g h : Line) :
    PairMap (threeMixReel u v a b c d e f g h) u v
      (fun i p q => threeH (a i) (b i) (c i) (d i) (e i) (f i) (g i) (h i) p q) := by
  apply ((((((scaleZones_pair hv hw _ _).stack hv hw (mixZones_pair hv hw)).stack hv hw (scaleZones_pair hv hw _ _)).stack hv hw (mixZones_pair hv hw)).stack hv hw (scaleZones_pair hv hw _ _)).stack hv hw (mixZones_pair hv hw)).stack hv hw (scaleZones_pair hv hw _ _) |>.congr
  intro i p q
  apply Prod.ext <;> dsimp [threeH,ca,cb] <;> ring_nf <;> norm_num [I_sq] <;> ring

theorem addScaledReel_pair (f : Line) :
    PairMap (addScaledReel u v f) u v (fun i p q => (p+ f i*q,q)) :=
  (threeMix_pair hv hw _ _ _ _ _ _ _ _).congr fun i p q => threeH_shear (f i) p q

theorem addScaled_adds (f : Line) : Adds (addScaledReel u v f) u (fun x k => f k * v.peek x k) := by
  intro x j
  obtain ⟨h1,h2⟩ := addScaledReel_pair hv hw f x
  split_ifs with hj
  · obtain ⟨k, hk, rfl⟩ := has_cases hj
    rw [(h1 k hk).1, Nat.add_sub_cancel_left]; rfl
  · by_cases c : v.has j
    · obtain ⟨k, hk, rfl⟩ := has_cases c; exact (h1 k (by omega)).2
    · exact h2 j hj c

theorem addScaled_acts (f : Line) :
    Acts (addScaledReel u v f) v.has u.has (lift u fun x k => f k * v.peek x k) :=
  Acts.of (fun z k => f k * z k) (addScaled_adds hv hw f) (fun x y => funext fun k => mul_add _ _ _)
    fun x y e k hk => by show f k * x k = f k * y k; rw [e k (by omega)]

end


def lowHalf (n : ℕ) : Zone := ⟨0,n⟩
def highHalf (n : ℕ) : Zone := ⟨n,n⟩

lemma lowHalf_sep (n : ℕ) : (lowHalf n).Sep (highHalf n) :=
  fun i (h1 : 0 ≤ i ∧ i < 0 + n) (h2 : n ≤ i ∧ i < n + n) => by omega

def evenOddIndex (n i : ℕ) := if i<n then 2*i else 2*(i-n)+1

namespace Stroke

def precompose (plain next : Stroke) : Stroke where
  ix i := plain.ix (next.ix i)
  dye i := next.dye i * plain.dye (next.ix i)
  partner := next.partner

theorem precompose_send (plain next : Stroke)
    (quiet : ∀ i, plain.partner i=i) (x : Line) :
    (precompose plain next).send x = next.send (plain.send x) := by
  funext i
  by_cases h : next.partner i=i <;>
    simp only [send,applyC,applyM,Stroke.precompose,quiet,ite_true,h,ite_false] <;> ring

theorem Sound.precompose {plain next : Stroke} {n : ℕ}
    (ha : plain.Sound n) (hb : next.Sound n) : (precompose plain next).Sound n := by
  refine ⟨fun i hi => ha.bdix _ (hb.bdix i hi), hb.bdp, hb.pair, ?_, hb.awayp, ?_⟩
  · intro i hi
    change plain.ix (next.ix i)=i
    rw [hb.awayix i hi,ha.awayix i hi]
  · intro i hi
    change next.dye i * plain.dye (next.ix i)=1
    rw [hb.awayix i hi,hb.awayd i hi,ha.awayd i hi,mul_one]

end Stroke

namespace Reel

def absorbFirst (plain : Stroke) (p : Reel) : Reel :=
  ⟨p.beats, fun t => if t=0 then plain.precompose (p.atBeat t) else p.atBeat t⟩

theorem Sound.absorbFirst {plain : Stroke} {p : Reel} {n : ℕ}
    (ha : plain.Sound n) (hp : p.Sound n) : (absorbFirst plain p).Sound n := by
  intro t ht
  change (if t=0 then plain.precompose (p.atBeat t) else p.atBeat t).Sound n
  split
  · exact ha.precompose (hp t ht)
  · exact hp t ht

theorem absorbFirst_reach (plain : Stroke) (p : Reel)
    (quiet : ∀ i, plain.partner i=i) (x : Line) (t : ℕ) :
    (absorbFirst plain p).reach x (t+1) = p.reach (plain.send x) (t+1) := by
  induction t with
  | zero => exact plain.precompose_send (p.atBeat 0) quiet x
  | succ t ih =>
    change ((absorbFirst plain p).atBeat (t+1)).send ((absorbFirst plain p).reach x (t+1))=
      (p.atBeat (t+1)).send (p.reach (plain.send x) (t+1))
    rw [ih]
    simp only [absorbFirst,Nat.add_one_ne_zero,ite_false]

theorem absorbFirst_go (plain : Stroke) (p : Reel)
    (quiet : ∀ i, plain.partner i=i) (positive : 0<p.beats) (x : Line) :
    (absorbFirst plain p).go x = p.go (plain.send x) := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  simpa only [go, absorbFirst, ht] using absorbFirst_reach plain p quiet x t

theorem go_of_no_beats (p : Reel) (h : p.beats=0) (x : Line) : p.go x=x := by
  simp only [go,h,reach]

end Reel

structure PackedReel where
  body : Reel
  tail : Stroke
  quiet : ∀ i, tail.partner i=i

namespace PackedReel

def unfold (p : PackedReel) : Reel := p.body.stack (tick p.tail)

def pure (plain : Stroke) (quiet : ∀ i, plain.partner i=i) : PackedReel :=
  ⟨wait 0,plain,quiet⟩

def mix (s : Stroke) : PackedReel := ⟨tick s,idStroke,fun _ => rfl⟩

def stack (a b : PackedReel) : PackedReel :=
  if empty : b.body.beats=0 then
    ⟨a.body,a.tail.precompose b.tail,fun i => b.quiet i⟩
  else
    ⟨a.body.stack (absorbFirst a.tail b.body),b.tail,b.quiet⟩

def parallel (n : ℕ) (a b : PackedReel) : PackedReel :=
  ⟨Reel.parallel n a.body b.body,Stroke.sideBySide n a.tail b.tail,by
    intro i
    simp only [Stroke.sideBySide]
    split
    · exact a.quiet i
    · rw [b.quiet]; omega⟩

def Sound (p : PackedReel) (n : ℕ) : Prop := p.body.Sound n ∧ p.tail.Sound n

theorem Sound.unfold {p : PackedReel} {n : ℕ} (hp : p.Sound n) : p.unfold.Sound n :=
  hp.1.stack (sound_tick hp.2)

theorem Sound.pure {p : Stroke} {n : ℕ} (hp : p.Sound n) (quiet : ∀ i,p.partner i=i) :
    (pure p quiet).Sound n := ⟨sound_wait 0 n,hp⟩

theorem Sound.mix {p : Stroke} {n : ℕ} (hp : p.Sound n) : (mix p).Sound n :=
  ⟨sound_tick hp,sound_idStroke n⟩

theorem Sound.stack {a b : PackedReel} {n : ℕ} (ha : a.Sound n) (hb : b.Sound n) :
    (a.stack b).Sound n := by
  unfold PackedReel.stack
  split
  · exact ⟨ha.1,ha.2.precompose hb.2⟩
  · exact ⟨ha.1.stack (Reel.Sound.absorbFirst ha.2 hb.1),hb.2⟩

theorem Sound.parallel {a b : PackedReel} {n m : ℕ} (ha : a.Sound n) (hb : b.Sound m)
    (equal : a.body.beats=b.body.beats) : (parallel n a b).Sound (n+m) :=
  ⟨ha.1.parallel hb.1 equal,ha.2.sideBySide hb.2⟩

theorem go (p : PackedReel) (x : Line) : p.unfold.go x=p.tail.send (p.body.go x) := by
  rw [unfold,go_stack,go_tick]

theorem pure_go (plain : Stroke) (quiet : ∀ i,plain.partner i=i) (x : Line) :
    (pure plain quiet).unfold.go x=plain.send x := by
  rw [go]; exact congrArg plain.send (go_wait 0 x)

theorem mix_go (p : Stroke) (x : Line) : (mix p).unfold.go x=p.send x := by
  rw [go]
  change idStroke.send ((tick p).go x)=p.send x
  rw [go_tick]
  funext i
  simp [send,applyC,applyM,idStroke] <;> rfl

theorem stack_go (a b : PackedReel) (x : Line) :
    (a.stack b).unfold.go x=b.unfold.go (a.unfold.go x) := by
  rw [go,go,go]
  unfold PackedReel.stack
  split_ifs with empty
  · simp only
    rw [a.tail.precompose_send b.tail a.quiet,Reel.go_of_no_beats b.body empty]
  · simp only
    rw [go_stack,Reel.absorbFirst_go a.tail b.body a.quiet (Nat.pos_of_ne_zero empty)]

theorem body_beats_stack (a b : PackedReel) :
    (a.stack b).body.beats=a.body.beats+b.body.beats := by
  unfold PackedReel.stack
  split_ifs with empty
  · simp [empty]
  · rfl

theorem beats_unfold (p : PackedReel) : p.unfold.beats=p.body.beats+1 := rfl

theorem parallel_unfold (n : ℕ) (a b : PackedReel) (equal : a.body.beats=b.body.beats) :
    (parallel n a b).unfold=Reel.parallel n a.unfold b.unfold := by
  change Reel.mk (a.body.beats+1) _=Reel.mk (a.body.beats+1) _
  congr 1
  funext t
  by_cases ht : t<a.body.beats
  · simp [unfold,parallel,Reel.parallel,Reel.stack,ht,←equal]
  · simp [unfold,parallel,Reel.parallel,Reel.stack,ht,←equal,Reel.tick]

end PackedReel


namespace PackedReel

def scaling (n : ℕ) (f : Line) : PackedReel := pure (Stroke.plain n id f) (fun _=>rfl)

def permutation (n : ℕ) (q : ℕ→ℕ) : PackedReel := pure (Stroke.plain n q (fun _=>1)) (fun _=>rfl)

def scaleZones (u v : Zone) (f g : Line) : PackedReel :=
  pure ((ReelKit.scaleZones u v f g).atBeat 0) (fun _=>rfl)

def mixZones (u v : Zone) : PackedReel := mix ((ReelKit.mixZones u v).atBeat 0)

def butterfly (u v : Zone) : PackedReel :=
  ((scaleZones u v (fun _=>1) (fun _=>Complex.I)).stack (mixZones u v)).stack
    (scaleZones u v (fun _=>1-Complex.I) (fun _=>1+Complex.I))

def fftCombine (n : ℕ) (u : ℂ) : PackedReel :=
  (scaleZones (lowHalf n) (highHalf n) (fun _=>1) (fun i=>u^i)).stack
    (butterfly (lowHalf n) (highHalf n))

def fft : ℕ→ℂ→PackedReel
  | 0,_ => pure idStroke (fun _=>rfl)
  | d+1,u =>
    let child := fft d (u^2)
    ((permutation (2^d+2^d) (evenOddIndex (2^d))).stack
      (parallel (2^d) child child)).stack (fftCombine (2^d) u)

@[simp] theorem scaling_go (n : ℕ) (f x : Line) :
    (scaling n f).unfold.go x=(Reel.scaleReel n f).go x := by
  exact pure_go _ _ x

@[simp] theorem permutation_go (n : ℕ) (q : ℕ→ℕ) (x : Line) :
    (permutation n q).unfold.go x=(Reel.permReel n q).go x := by
  exact pure_go _ _ x

@[simp] theorem scaleZones_go (u v : Zone) (f g x : Line) :
    (scaleZones u v f g).unfold.go x=(ReelKit.scaleZones u v f g).go x := by
  exact pure_go _ _ x

@[simp] theorem mixZones_go (u v : Zone) (x : Line) :
    (mixZones u v).unfold.go x=(ReelKit.mixZones u v).go x := by
  exact mix_go _ x

theorem butterfly_go (u v : Zone) (x : Line) :
    (butterfly u v).unfold.go x=(butterflyReel u v).go x := by
  simp only [butterfly,stack_go,scaleZones_go,mixZones_go,butterflyReel,go_stack]

theorem sound_scaling (n : ℕ) (f : Line) : (scaling n f).Sound n :=
  .pure (plain_sound _ (fun _ hi=>hi)) _

theorem sound_permutation {n : ℕ} (q : ℕ→ℕ) (hq : ∀ i<n,q i<n) :
    (permutation n q).Sound n := .pure (plain_sound _ hq) _

theorem sound_scaleZones {u v : Zone} {n : ℕ} (hu : u.Fits n) (hv : v.Fits n)
    (f g : Line) : (scaleZones u v f g).Sound n :=
  .pure (ReelKit.sound_scaleZones hu hv 0 (by change 0<1; omega)) _

theorem sound_mixZones {u v : Zone} {n : ℕ} (hu : u.Fits n) (hv : v.Fits n)
    (sep : u.Sep v) (width : u.wide=v.wide) : (mixZones u v).Sound n :=
  .mix (ReelKit.sound_mixZones hu hv sep width 0 (by change 0<1; omega))

theorem sound_butterfly {u v : Zone} {n : ℕ} (hu : u.Fits n) (hv : v.Fits n)
    (sep : u.Sep v) (width : u.wide=v.wide) : (butterfly u v).Sound n :=
  ((sound_scaleZones hu hv _ _).stack (sound_mixZones hu hv sep width)).stack (sound_scaleZones hu hv _ _)

theorem sound_fft (d : ℕ) (u : ℂ) : (fft d u).Sound (2^d) := by
  induction d generalizing u with
  | zero => exact .pure (sound_idStroke 1) _
  | succ d ih =>
    rw [pow_succ,mul_two]
    have h1 : (lowHalf (2^d)).Fits (2^d+2^d) := fun i hi => by simp only [Zone.has,lowHalf] at hi; omega
    have h2 : (highHalf (2^d)).Fits (2^d+2^d) := fun i hi => by simp only [Zone.has,highHalf] at hi; omega
    exact ((sound_permutation _ (fun i hi => by unfold evenOddIndex; split <;> omega)).stack
      ((ih _).parallel (ih _) rfl)).stack
      ((sound_scaleZones h1 h2 _ _).stack (sound_butterfly h1 h2 (lowHalf_sep _) rfl))

theorem fft_correct {d : ℕ} {u : ℂ} (hu : PrimRoot u (2^d)) (x : Line) {i : ℕ} (hi : i < 2^d) :
    (fft d u).unfold.go x i = freq (2^d) u x i := by
  induction d generalizing u x i with
  | zero =>
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    simp [fft, pure_go, send, applyC, applyM, idStroke, freq]
  | succ d ih =>
    rw [pow_succ, mul_two] at hu hi ⊢
    simp only [fft, stack_go, fftCombine, scaleZones_go, butterfly_go,
      permutation_go, parallel_unfold _ _ _ rfl]
    have hs := (sound_fft d (u^2)).unfold
    have hpos : 0 < 2^d := Nat.two_pow_pos d
    have hu2 := even_prim hu
    generalize 2^d = n at *
    set Y := (Reel.parallel n (fft d (u^2)).unfold (fft d (u^2)).unfold).go ((permReel (n+n) (evenOddIndex n)).go x) with hY
    have E : ∀ k < n, Y k = freq n (u^2) (fun j => x (2*j)) k := fun k hk => by
      rw [hY, go_parallel hs rfl, if_pos hk, ih hu2 _ hk]
      exact congrFun (freq_congr (fun j hj => by rw [permReel_go, if_pos (by omega)]; simp [evenOddIndex, hj]) _) k
    have O : ∀ k < n, Y (n+k) = freq n (u^2) (fun j => x (2*j+1)) k := fun k hk => by
      rw [hY, go_parallel hs rfl, if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left, ih hu2 _ hk]
      exact congrFun (freq_congr (fun j hj => by rw [permReel_go, if_pos (by omega)]; simp [evenOddIndex]) _) k
    have T := (PairMap.stack (u := lowHalf n) (v := highHalf n) rfl (lowHalf_sep n)
      (scaleZones_pair (u := lowHalf n) (v := highHalf n) rfl (lowHalf_sep n) (fun _ => 1) (fun i => u^i))
      (butterflyReel_pair rfl (lowHalf_sep n)) Y).1
    simp only [go_stack] at T
    by_cases c : i < n
    · have := (T i c).1; simp only [lowHalf, highHalf, zero_add] at this
      refine this.trans ?_; rw [E i c, O i c, freq_eo]; ring
    · obtain ⟨k, rfl⟩ : ∃ k, i = n + k := ⟨i - n, (Nat.add_sub_cancel' (not_lt.mp c)).symm⟩
      have hk : k < n := Nat.lt_of_add_lt_add_left hi
      have := (T k hk).2; simp only [lowHalf, highHalf, zero_add] at this
      refine this.trans ?_; rw [E k hk, O k hk, freq_eo' hpos hu]; ring

@[simp] theorem body_beats_fft (d : ℕ) (u : ℂ) : (fft d u).body.beats=d := by
  induction d generalizing u with
  | zero => rfl
  | succ d ih =>
    simp only [fft,body_beats_stack,fftCombine,butterfly,permutation,scaleZones,mixZones,
      parallel,pure,mix,Reel.parallel,Reel.wait,Reel.tick,ih]
    omega

theorem fft_beats (d : ℕ) (u : ℂ) : (fft d u).unfold.beats=d+1 := by
  rw [beats_unfold,body_beats_fft]


end PackedReel

namespace PackedReel
def inverseFft (d : ℕ) (u : ℂ) : PackedReel :=
  (fft d u⁻¹).stack (scaling (2^d) (fun _=>(((2^d:ℕ):ℂ))⁻¹))

theorem inverseFft_correct {d : ℕ} {u : ℂ} (hu : PrimRoot u (2^d)) (x : Line)
    {i : ℕ} (hi : i < 2^d) :
    (inverseFft d u).unfold.go x i = ((2^d:ℕ):ℂ)⁻¹ * freq (2^d) u⁻¹ x i := by
  rw [inverseFft, stack_go, scaling_go, scaleReel_go, if_pos hi, fft_correct hu.inv x hi]

theorem sound_inverseFft (d : ℕ) (u : ℂ) : (inverseFft d u).Sound (2^d) :=
  (sound_fft d _).stack (sound_scaling _ _)

@[simp] theorem body_beats_inverseFft (d : ℕ) (u : ℂ) : (inverseFft d u).body.beats=d := by
  simp only [inverseFft,body_beats_stack,body_beats_fft,scaling,pure,Reel.wait,Nat.add_zero]

end PackedReel


lemma atOffset_enter {P : Reel} {Z : Zone} {T : Line → Line} (hP : P.Sound Z.wide)
    (hT : ∀ y i, i < Z.wide → P.go y i = T y i) (x : Line) :
    (atOffset Z.lo P).go x = Z.enter T x := by
  funext j; rw [go_atOffset, Zone.enter]
  by_cases a : j < Z.lo
  · rw [if_pos a, if_neg (show ¬ Z.has j from fun h => by have := h.1; omega)]
  · rw [if_neg a]
    by_cases c : j < Z.lo + Z.wide
    · rw [if_pos (show Z.has j from ⟨by omega, c⟩)]; exact hT _ _ (by omega)
    · rw [if_neg (show ¬ Z.has j from fun h => by have := h.2; omega), go_away hP _ (by omega)]
      show x (Z.lo + (j - Z.lo)) = x j; congr 1; omega

def dualAt (a b : ℕ) (p : Reel) : Reel :=
  if a<b then parallel b (atOffset a p) p else parallel a (atOffset b p) p


private theorem go_local {p : Reel} {n : ℕ} (hp : p.Sound n) {v w : Line}
    (same : ∀ i<n, v i=w i) : ∀ i<n,p.go v i = p.go w i := by
  have localEq : ∀ t≤p.beats, ∀ i<n,p.reach v t i = p.reach w t i := by
    intro t; induction t with
    | zero => exact fun _ => same
    | succ t ih =>
      intro ht i hi
      exact (hp t (by omega)).send_congr (ih (by omega)) hi
  exact localEq _ le_rfl

private theorem parallel_both_orders {p : ℕ} {a b : Reel} (ha : a.Sound p)
    (same : a.beats=b.beats) (x : Line) :
    (parallel p a b).go x = (atOffset p b).go (a.go x) ∧
    (parallel p a b).go x = a.go ((atOffset p b).go x) := by
  constructor <;> funext i <;> rw [go_parallel ha same]
  · rw [go_atOffset]
    by_cases h : i<p
    · simp [h]
    · have tail : (fun k => a.go x (p+k)) = fun k => x (p+k) :=
        funext fun k => go_away ha _ (by omega)
      simp [h,tail]
  · by_cases h : i<p
    · rw [if_pos h]
      exact go_local ha (fun j hj => by rw [go_atOffset,if_pos hj]) i h
    · rw [if_neg h,go_away ha _ (by omega),go_atOffset,if_neg h]

private theorem twin_gap {u v : Zone} {n : ℕ} (hw : u.wide=n) (hv : v.wide=n) (hn : 0<n)
    (sep : u.Sep v) (h : u.lo ≤ v.lo) : u.lo+n ≤ v.lo := by
  by_contra fail
  exact sep v.lo ⟨h,by omega⟩ ⟨le_rfl,by omega⟩

theorem dualAt_go {u v : Zone} {n : ℕ} {p : Reel} (hp : p.Sound n)
    (hu : u.wide=n) (hv : v.wide=n) (hn : 0<n) (sep : u.Sep v) (x : Line) :
    (dualAt u.lo v.lo p).go x = (atOffset v.lo p).go ((atOffset u.lo p).go x) := by
  unfold dualAt
  split_ifs with order
  · have low := (Sound.parallel (sound_wait _ u.lo) hp rfl).wider (twin_gap hu hv hn sep order.le)
    exact (parallel_both_orders (b:=p) (a:=atOffset u.lo p) low rfl x).1
  · have low := (Sound.parallel (sound_wait _ v.lo) hp rfl).wider (twin_gap hv hu hn sep.symm (by omega))
    exact (parallel_both_orders (b:=p) (a:=atOffset v.lo p) low rfl x).2

theorem dualAt_sound {u v : Zone} {n N : ℕ} {p : Reel} (hp : p.Sound n)
    (hu : u.wide=n) (hv : v.wide=n) (hn : 0<n) (sep : u.Sep v)
    (eu : u.lo+n ≤ N) (ev : v.lo+n ≤ N) : (dualAt u.lo v.lo p).Sound N := by
  unfold dualAt
  split_ifs with order
  · have low := (Sound.parallel (sound_wait _ u.lo) hp rfl).wider (twin_gap hu hv hn sep order.le)
    exact (Sound.parallel (a:=atOffset u.lo p) low hp rfl).wider ev
  · have low := (Sound.parallel (sound_wait _ v.lo) hp rfl).wider (twin_gap hv hu hn sep.symm (by omega))
    exact (Sound.parallel (a:=atOffset v.lo p) low hp rfl).wider eu

namespace PackedReel
open Complex

def idle (d : ℕ) : PackedReel := ⟨wait d,idStroke,fun _=>rfl⟩

def atOffset (p : ℕ) (a : PackedReel) : PackedReel :=
  parallel p (idle a.body.beats) a

def dualAt (a b : ℕ) (p : PackedReel) : PackedReel :=
  if a<b then parallel b (atOffset a p) p else parallel a (atOffset b p) p

def threeMix (u v : Zone) (a b c d e f g h : Line) : PackedReel :=
  let mix := mixZones u v
  ((((((scaleZones u v a (fun i=>I*b i)).stack mix).stack
    (scaleZones u v (fun i=>(1-I)*c i) (fun i=>(I-1)*d i))).stack mix).stack
    (scaleZones u v (fun i=>(1-I)*e i) (fun i=>(I-1)*f i))).stack mix).stack
    (scaleZones u v (fun i=>(1-I)*g i) (fun i=>(1+I)*h i))

def addScaled (u v : Zone) (f : Line) : PackedReel :=
  threeMix u v (fun i=>shearG (f i)) (fun i=>shearX (f i))
    (fun i=>-(shearB (f i)+shearT (f i))) (fun i=>shearB (f i)-shearT (f i))
    (fun i=>shearB (f i)) (fun i=>shearT (f i))
    (fun i=>(shearX (f i)*shearG (f i))⁻¹)
    (fun i=>(shearY (f i)*shearX (f i))⁻¹)

def cyclicConv (d : ℕ) (r : ℂ) (u v : Zone) (h : Line) : PackedReel :=
  ((dualAt u.lo v.lo (fft d r)).stack
    (addScaled v u (freq (2^d) r h))).stack (dualAt u.lo v.lo (inverseFft d r))

theorem idle_unfold (d : ℕ) : (idle d).unfold=wait (d+1) := by
  change Reel.mk (d+1) _=Reel.mk (d+1) _
  congr 1
  funext t
  change (if t<d then idStroke else idStroke)=idStroke
  split_ifs <;> rfl

theorem offset_unfold (p : ℕ) (a : PackedReel) :
    (atOffset p a).unfold=Reel.atOffset p a.unfold := by
  rw [atOffset,parallel_unfold p (idle a.body.beats) a rfl,idle_unfold]
  rfl

theorem dualAt_unfold (a b : ℕ) (p : PackedReel) :
    (dualAt a b p).unfold=ReelKit.dualAt a b p.unfold := by
  unfold dualAt ReelKit.dualAt
  split_ifs
  · rw [parallel_unfold b (atOffset a p) p rfl,offset_unfold]
  · rw [parallel_unfold a (atOffset b p) p rfl,offset_unfold]

theorem sound_of_unfold {p : PackedReel} {n : ℕ} (hp : p.unfold.Sound n) : p.Sound n := by
  constructor
  · intro t ht
    have h := hp t (show t<p.unfold.beats from Nat.lt_succ_of_lt ht)
    simpa only [unfold,Reel.stack,if_pos ht] using h
  · have h := hp p.body.beats (Nat.lt_succ_self _)
    simpa [unfold,Reel.stack,Reel.tick] using h

theorem sound_dualAt {p : PackedReel} {u v : Zone} {n N : ℕ} (hp : p.Sound n)
    (hu : u.wide=n) (hv : v.wide=n) (hn : 0<n) (sep : u.Sep v)
    (eu : u.lo+n≤N) (ev : v.lo+n≤N) : (dualAt u.lo v.lo p).Sound N := by
  apply sound_of_unfold
  rw [dualAt_unfold]
  exact ReelKit.dualAt_sound hp.unfold hu hv hn sep eu ev

theorem threeMix_go (u v : Zone) (a b c d e f g h x : Line) :
    (threeMix u v a b c d e f g h).unfold.go x=(threeMixReel u v a b c d e f g h).go x := by
  simp only [threeMix,threeMixReel,stack_go,scaleZones_go,mixZones_go,Reel.go_stack]

theorem addScaled_go (u v : Zone) (f x : Line) :
    (addScaled u v f).unfold.go x=(addScaledReel u v f).go x :=
  threeMix_go _ _ _ _ _ _ _ _ _ _ _

theorem sound_threeMix {u v : Zone} {n : ℕ} (hu : u.Fits n) (hv : v.Fits n)
    (sep : u.Sep v) (width : u.wide=v.wide) (a b c d e f g h : Line) :
    (threeMix u v a b c d e f g h).Sound n := by
  have mix := sound_mixZones hu hv sep width
  exact ((((((sound_scaleZones hu hv _ _).stack mix).stack
    (sound_scaleZones hu hv _ _)).stack mix).stack (sound_scaleZones hu hv _ _)).stack mix).stack
    (sound_scaleZones hu hv _ _)

theorem sound_addScaled {u v : Zone} {n : ℕ} (hu : u.Fits n) (hv : v.Fits n)
    (sep : u.Sep v) (width : u.wide=v.wide) (f : Line) : (addScaled u v f).Sound n :=
  sound_threeMix hu hv sep width _ _ _ _ _ _ _ _

@[simp] theorem body_beats_threeMix (u v : Zone) (a b c d e f g h : Line) :
    (threeMix u v a b c d e f g h).body.beats=3 := by
  simp only [threeMix,body_beats_stack,scaleZones,mixZones,pure,mix,Reel.wait,Reel.tick]

@[simp] theorem body_beats_addScaled (u v : Zone) (f : Line) :
    (addScaled u v f).body.beats=3 := body_beats_threeMix ..

@[simp] theorem body_beats_dualAt (a b : ℕ) (p : PackedReel) : (dualAt a b p).body.beats=p.body.beats := by
  unfold dualAt
  split_ifs <;> rfl


theorem cyclicConv_beats (d : ℕ) (r : ℂ) (u v : Zone) (h : Line) :
    (cyclicConv d r u v h).unfold.beats=2*d+4 := by
  simp only [beats_unfold,cyclicConv,body_beats_stack,body_beats_dualAt,body_beats_fft,
    body_beats_inverseFft,body_beats_addScaled]
  omega

theorem sound_cyclicConv {N d : ℕ} {r : ℂ} {u v : Zone} (hu : u.Fits N) (hv : v.Fits N)
    (huw : u.wide=2^d) (hvw : v.wide=2^d) (sep : u.Sep v) (h : Line) :
    (cyclicConv d r u v h).Sound N := by
  have fit : ∀ {Z : Zone}, Z.Fits N → Z.wide=2^d → Z.lo+2^d≤N := by
    intro Z hz hw
    have hpos := Nat.two_pow_pos d
    have e := hz (Z.lo+(2^d-1)) (by simp only [Zone.has,hw]; omega)
    omega
  exact ((sound_dualAt (sound_fft d r) huw hvw (Nat.two_pow_pos _) sep (fit hu huw) (fit hv hvw)).stack
    (sound_addScaled hv hu sep.symm (hvw.trans huw.symm) _)).stack
    (sound_dualAt (sound_inverseFft d r) huw hvw (Nat.two_pow_pos _) sep (fit hu huw) (fit hv hvw))


end PackedReel

def cyclicConvReel (d : ℕ) (r : ℂ) (u v : Zone) (h : Line) : Reel :=
  (PackedReel.cyclicConv d r u v h).unfold

lemma cyclic_neg (n : ℕ) (h x : Line) : cyclic n (fun i => -h i) x = -cyclic n h x := by
  funext i; simp [cyclic, sum_neg_distrib]

section
variable {d : ℕ} {r : ℂ} {u v : Zone} (hr : PrimRoot r (2^d)) (hu : u.wide = 2^d)
  (hv : v.wide = 2^d) (huv : u.Sep v)
include hr hu hv huv

lemma conv_acts (h : Line) :
    Acts (cyclicConvReel d r u v h) u.has v.has (lift v fun x => cyclic (2^d) h (u.peek x)) := by
  have hB : ∀ {Z : Zone}, Z.wide = 2^d → ∀ y, (atOffset Z.lo (PackedReel.fft d r).unfold).go y =
      Z.enter (freq (2^d) r) y ∧ (atOffset Z.lo (PackedReel.inverseFft d r).unfold).go y =
      Z.enter (fun z i => ((2^d:ℕ):ℂ)⁻¹ * freq (2^d) r⁻¹ z i) y := fun hZ y =>
    ⟨atOffset_enter (hZ ▸ (PackedReel.sound_fft d r).unfold) (fun y i hi => PackedReel.fft_correct hr y (hZ ▸ hi)) y,
     atOffset_enter (hZ ▸ (PackedReel.sound_inverseFft d r).unfold) (fun y i hi => PackedReel.inverseFft_correct hr y (hZ ▸ hi)) y⟩
  have hF := addScaled_adds (hv.trans hu.symm) huv.symm (freq (2^d) r h)
  refine Acts.of (fun z => cyclic (2^d) h z) (fun x j => ?_)
    (fun x y => by funext i; simp only [cyclic, Pi.add_apply, mul_add, sum_add_distrib])
    (fun x y e k _ => sum_congr rfl fun j hj => by
      rw [e j ((mem_range.mp hj).trans_eq hu.symm)])
  simp only [cyclicConvReel, PackedReel.cyclicConv, PackedReel.stack_go,
    PackedReel.addScaled_go, PackedReel.dualAt_unfold, dualAt_go ((PackedReel.sound_fft d r).unfold) hu hv (Nat.two_pow_pos _) huv,
    dualAt_go ((PackedReel.sound_inverseFft d r).unfold) hu hv (Nat.two_pow_pos _) huv, (hB hu _).1, (hB hv _).1, (hB hu _).2, (hB hv _).2]
  set IF := fun z i => ((2^d:ℕ):ℂ)⁻¹ * freq (2^d) r⁻¹ z i
  set s2 := v.enter (freq (2^d) r) (u.enter (freq (2^d) r) x) with hs2
  set s3 := (addScaledReel v u (freq (2^d) r h)).go s2 with hs3
  have f1 : ∀ m < 2^d, s2 (u.lo + m) = freq (2^d) r (u.peek x) m := fun m hm => by
    rw [hs2, enter_off huv.symm _ _ (hm.trans_eq hu.symm), enter_on _ _ _ (hm.trans_eq hu.symm)]
  have f2 : ∀ m < 2^d, s2 (v.lo + m) = freq (2^d) r (v.peek x) m := fun m hm => by
    rw [hs2, enter_on _ _ _ (hm.trans_eq hv.symm)]
    exact congrFun (freq_congr (fun i hi => enter_off huv _ _ (hi.trans_eq hv.symm)) _) m
  have f3 : ∀ m < 2^d, s3 (v.lo + m) = s2 (v.lo + m) + freq (2^d) r h m * s2 (u.lo + m) :=
    fun m hm => by rw [hs3, hF, if_pos (has_add (hm.trans_eq hv.symm)), Nat.add_sub_cancel_left] <;> rfl
  have f4 : ∀ m < 2^d, s3 (u.lo + m) = s2 (u.lo + m) := fun m hm => by
    rw [hs3, hF, if_neg (not_has huv.symm (hm.trans_eq hu.symm))]
  by_cases hvj : v.has j
  · obtain ⟨k, hk, rfl⟩ := has_cases hvj
    have e : ∀ m < 2^d, v.peek (u.enter IF s3) m =
        freq (2^d) r (v.peek x) m + freq (2^d) r h m * freq (2^d) r (u.peek x) m := fun m hm => by
      show u.enter IF s3 (v.lo + m) = _
      rw [enter_off huv _ _ (hm.trans_eq hv.symm), f3 m hm, f2 m hm, f1 m hm]
    rw [if_pos hvj, enter_on _ _ _ hk, Nat.add_sub_cancel_left]
    show _ * freq _ _ _ k = _
    rw [freq_congr e, freq_add', mul_add, freq_inv hr _ k (hk.trans_eq hv),
      Spectral.cyc_formula hr _ h (i := k) (hk.trans_eq hv)] <;> rfl
  · rw [if_neg hvj, enter_off' hvj]
    by_cases huj : u.has j
    · obtain ⟨k, hk, rfl⟩ := has_cases huj
      rw [enter_on _ _ _ hk]
      show _ * freq _ _ _ k = _
      rw [freq_congr (x := u.peek s3) (fun m hm => (f4 m hm).trans (f1 m hm)),
        freq_inv hr _ k (hk.trans_eq hu)] <;> rfl
    · rw [enter_off' huj, hs3, hF, if_neg hvj, hs2, enter_off' hvj, enter_off' huj]


lemma conv_neg (h : Line) : Acts (cyclicConvReel d r u v (fun i => -h i)) u.has v.has
    (fun x => -lift v (fun x => cyclic (2^d) h (u.peek x)) x) :=
  (conv_acts hr hu hv huv _).congr (lift_neg fun _ _ => by simp [cyclic_neg])

end
end
end PowerSaving.ReelKit
end OAI

namespace OAI
namespace PowerSaving.ReelKit
open Reel Stroke Zone Spectral Finset Matrix
noncomputable section

def copyInReel (u a : Zone) (t : ℂ) : Reel :=
  addScaledReel (a.slim u.wide) u (fun _ => t)

def copyOutReel (a v : Zone) (t : ℂ) : Reel :=
  addScaledReel v (a.slim v.wide) (fun _ => t)

def pad (w : ℕ) (z : Line) : Line := fun k => if k < w then z k else 0

def paddedConvReel (d : ℕ) (r : ℂ) (u a b : Zone) (h : Line) : Reel :=
  conjugateReel (copyInReel u a 1) (cyclicConvReel d r a b h) (copyInReel u a (-1))
    (cyclicConvReel d r a b (fun i => -h i))

def blockConvReel (d : ℕ) (r : ℂ) (u v a b : Zone) (h : Line) : Reel :=
  conjugateReel (paddedConvReel d r u a b h) (copyOutReel b v 1)
    (paddedConvReel d r u a b (fun i => -h i)) (copyOutReel b v (-1))



lemma copyInReel_acts {u a : Zone} (hu : u.wide ≤ a.wide) (hua : u.Sep a) (t : ℂ) :
    Acts (copyInReel u a t) u.has (a.slim u.wide).has (lift (a.slim u.wide) fun x k => t * u.peek x k) :=
  addScaled_acts (u := a.slim u.wide) (v := u) rfl (Sep.slim_left hua.symm hu) (fun _ => t)

lemma copyOutReel_acts {b v : Zone} (hv : v.wide ≤ b.wide) (hvb : v.Sep b) (t : ℂ) :
    Acts (copyOutReel b v t) (b.slim v.wide).has v.has (lift v fun x k => t * (b.slim v.wide).peek x k) :=
  addScaled_acts (u := v) (v := b.slim v.wide) rfl (Sep.slim_left hvb.symm hv).symm (fun _ => t)

section
variable {d : ℕ} {r : ℂ} {u v a b : Zone} (hr : PrimRoot r (2^d)) (ha : a.wide = 2^d)
  (hb : b.wide = 2^d) (hab : a.Sep b) (hu : u.wide ≤ a.wide) (hua : u.Sep a) (hub : u.Sep b)
include hr ha hb hab hu hua hub

lemma paddedConvReel_acts (h : Line) : Acts (paddedConvReel d r u a b h) u.has b.has
    (lift b fun x => cyclic (2^d) h (pad u.wide (u.peek x))) := by
  refine (Acts.conjugateReel (copyInReel_acts hu hua 1) (conv_acts hr ha hb hab h)
    ((copyInReel_acts hu hua (-1)).congr (lift_neg fun _ _ => by ring)) (conv_neg hr ha hb hab h)
    (Sep.slim_left hua.symm hu).symm hub hab).congr fun x => ?_
  beta_reduce
  have e : a.peek (lift (a.slim u.wide) (fun x k => 1 * u.peek x k) x) = pad u.wide (u.peek x) := by
    funext k; by_cases hk : k < u.wide <;> simp [Zone.peek, lift, Zone.slim, Zone.has, pad, hk]
  funext j; rw [lift_app, lift_app, e]

lemma paddedConvReel_neg (h : Line) : Acts (paddedConvReel d r u a b (fun i => -h i)) u.has b.has
    (fun x => -lift b (fun x => cyclic (2^d) h (pad u.wide (u.peek x))) x) :=
  (paddedConvReel_acts hr ha hb hab hu hua hub _).congr (lift_neg fun _ _ => by simp [cyclic_neg])

lemma blockConvReel_acts (hv : v.wide ≤ b.wide) (hvb : v.Sep b) (huv : u.Sep v) (h : Line) :
    Acts (blockConvReel d r u v a b h) u.has v.has
      (lift v fun x => cyclic (2^d) h (pad u.wide (u.peek x))) := by
  refine (Acts.conjugateReel (paddedConvReel_acts hr ha hb hab hu hua hub h) (copyOutReel_acts hv hvb 1)
    (paddedConvReel_neg hr ha hb hab hu hua hub h) ((copyOutReel_acts hv hvb (-1)).congr (lift_neg fun _ _ => by ring))
    hub huv (Sep.slim_left hvb.symm hv)).congr fun x => ?_
  beta_reduce
  funext j; rw [lift_app, lift_app]; split_ifs with hj
  · have hk : j - v.lo < b.wide := by have := hj.1; have := hj.2; omega
    show 1 * lift b _ x (b.lo + (j - v.lo)) = _
    rw [lift_app, if_pos (has_add hk), Nat.add_sub_cancel_left, one_mul]
  · rfl

end


lemma fits_of {u : Zone} {n : ℕ} (h : u.lo + u.wide ≤ n) : u.Fits n :=
  fun i hi => by have := hi.2; omega









def Creates (p : Reel) (n : ℕ) (M : RootMat n) : Prop :=
  ∀ x, front n (p.go x)=M *ᵥ front n x


end
end PowerSaving.ReelKit
end OAI

namespace OAI.PowerSaving.ReelKit
open Reel
noncomputable section


end
end OAI.PowerSaving.ReelKit

namespace OAI
namespace PowerSaving
noncomputable section
namespace AxisTensor
open ReelKit Stroke Reel Spectral Matrix Finset Binary

abbrev Axes := ℕ → ℕ

def extent (r : Axes) : ℕ → ℕ
  | 0 => 1
  | j+1 => extent r j*r j

theorem extent_pad_add_bound (r : Axes) (B c : ℕ) (hB : 0<B) :
    ∀ l, (∀ i<l,B≤r i) →
      (extent (fun i => r i+c) l:ℝ) ≤
        (extent r l:ℝ)*Real.exp ((l:ℝ)*c/B)
  | 0,_ => by simp [extent]
  | l+1,hr => by
    have hBR : 0<(B:ℝ) := by exact_mod_cast hB
    have hR : (B:ℝ)≤r l := by exact_mod_cast hr l (by omega)
    have h1 : (c:ℝ)≤(r l:ℝ)*((c:ℝ)/B) := by
      rw [←mul_div_assoc]
      apply (le_div_iff₀ hBR).2
      calc
        (c:ℝ)*B ≤ (c:ℝ)*(r l:ℝ) := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg c)
        _ = _ := mul_comm _ _
    have hs : (r l:ℝ)+c≤(r l:ℝ)*Real.exp ((c:ℝ)/B) := calc
      _ ≤ (r l:ℝ)*(1+(c:ℝ)/B) := by rw [mul_add,mul_one]; exact add_le_add_right h1 _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa only [add_comm (1:ℝ)] using Real.add_one_le_exp ((c:ℝ)/B)) (Nat.cast_nonneg _)
    simp only [extent,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ ((extent r l:ℝ)*Real.exp ((l:ℝ)*c/B))*
          ((r l:ℝ)*Real.exp ((c:ℝ)/B)) :=
        mul_le_mul (extent_pad_add_bound r B c hB l (fun i hi => hr i (by omega)))
          hs (by positivity) (by positivity)
      _ = _ := by
        rw [add_mul,one_mul,add_div,Real.exp_add]
        ring
theorem extent_mono_axes {r s : Axes} :
    ∀ l, (∀ i<l,r i≤s i) → extent r l≤extent s l
  | 0,_ => le_rfl
  | l+1,h => Nat.mul_le_mul (extent_mono_axes l (fun i hi => h i (by omega))) (h l (by omega))

theorem extent_lower_pow (r : Axes) (B : ℕ) :
    ∀ l, (∀ i<l,B≤r i) → B^l≤extent r l
  | 0,_ => le_rfl
  | l+1,h => by
    rw [pow_succ,extent]
    exact Nat.mul_le_mul (extent_lower_pow r B l (fun i hi => h i (by omega))) (h l (by omega))

def groupCount (l : ℕ) := l/2

def Splits (r : Axes) (l : ℕ) := ∀ t<l, 2≤r t

namespace Splits
variable {r : Axes} {l : ℕ}

lemma cut (h : Splits r l) {j : ℕ} (g : j ≤ l) :
    Splits r j := fun t ht => h t (by omega)

lemma extent_pos (h : Splits r l) :
    0<extent r l := by
  induction l with
  | zero => exact Nat.one_pos
  | succ l ih => exact Nat.mul_pos (ih (h.cut (by omega))) (by have := h l (by omega); omega)

lemma extent_le {j : ℕ} (h : Splits r l) (hj : j≤l) :
    extent r j ≤ extent r l := by
  induction l with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact le_rfl
  | succ l ih =>
    rcases Nat.lt_or_ge j (l+1) with hj' | hj'
    · exact (ih (h.cut (by omega)) (by omega)).trans
        (le_mul_of_one_le_right (Nat.zero_le _) (by have := h l (by omega); omega))
    · obtain rfl : j = l+1 := by omega
      exact le_rfl

lemma axes_le (h : Splits r l) :
    l < extent r l := by
  induction l with
  | zero => exact Nat.one_pos
  | succ l ih =>
    have := ih (h.cut (by omega)); have := Nat.mul_le_mul_left (extent r l) (h l (by omega))
    show l + 1 < extent r l * r l; omega

lemma tree_bound (h : Splits r l) :
    ∑ j ∈ range (l+1), extent r j < 2*extent r l := by
  induction l with
  | zero => simp [extent]
  | succ l ih =>
    rw [sum_range_succ]
    have := ih (h.cut (by omega)); have := Nat.mul_le_mul_left (extent r l) (h l (by omega))
    have : 2 * extent r l ≤ extent r (l+1) := by show _ ≤ extent r l * r l; omega
    omega

lemma div_lt (h : Splits r (l+1)) {i} (hi : i<extent r (l+1)) :
    i / r l < extent r l := (Nat.div_lt_iff_lt_mul (by have := h l (by omega); omega)).2 hi

lemma mod_lt (h : Splits r (l+1)) (i : ℕ) :
    i%r l < r l := Nat.mod_lt _ (by have := h l (by omega); omega)

lemma join_lt (_h : Splits r (l+1)) {a b} (ha : a < extent r l) (hb : b < r l) :
    a*r l+b < extent r (l+1) := DigitArith.lt_join ha hb

end Splits


def idxMul (n : ℕ) (A B : IdxMat) : IdxMat := fun i k => ∑ j ∈ range n, A i j * B j k


def idxOne : IdxMat := fun i j => if j=i then 1 else 0

def frame (n : ℕ) (X : IdxMat) : RootMat n := fun i j => X i.val j.val

def axisKron (r : Axes) (X : ℕ → IdxMat) : ℕ → IdxMat
  | 0 => fun _ _ => 1
  | j+1 => fun i k => axisKron r X j (i/r j) (k/r j) * X j (i%r j) (k%r j)

def leafM (u : Stroke) : IdxMat :=
  fun i j => if j=u.ix i then u.dye i else 0

def leafC (u : Stroke) : IdxMat :=
  fun i j =>
    if u.partner i=i then idxOne i j
    else (if j=i then ca else 0)+(if j=u.partner i then cb else 0)

def reelMat (q : Reel) (n : ℕ) : ℕ → IdxMat
  | 0 => idxOne
  | t+1 => idxMul n (leafC (q.atBeat t)) (idxMul n (leafM (q.atBeat t)) (reelMat q n t))

def axisRun (r : Axes) (l : ℕ) (p : ℕ → Reel) (x : Line) : ℕ → Line
  | 0 => x
  | t+1 =>
    let M := axisKron r (fun i => leafM ((p i).atBeat t)) l
    let C := axisKron r (fun i => leafC ((p i).atBeat t)) l
    idxApply (extent r l) C (idxApply (extent r l) M (axisRun r l p x t))

lemma idxApply_idxApply (n : ℕ) (A B : IdxMat) (x : Line) :
    idxApply n A (idxApply n B x) = idxApply n (idxMul n A B) x := by
  funext i
  simp only [idxApply, idxMul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact sum_comm

lemma idxApply_congr {n : ℕ} (A : IdxMat) {x y : Line} (e : ∀ j < n, x j = y j) (i : ℕ) :
    idxApply n A x i = idxApply n A y i :=
  sum_congr rfl fun j hj => by rw [e j (mem_range.mp hj)]

lemma idxApply_idxOne {n i : ℕ} (x : Line) (hi : i < n) : idxApply n idxOne x i = x i := by
  simp [idxApply, idxOne, hi]

lemma idxApply_ext {n : ℕ} {A B : IdxMat} (h : ∀ y, ∀ i < n, idxApply n A y i = idxApply n B y i)
    {i k : ℕ} (hi : i < n) (hk : k < n) : A i k = B i k := by
  simpa [idxApply, hk] using h (fun j => if j = k then 1 else 0) i hi

lemma send_idxApply {u : Stroke} {n : ℕ} (h : u.Sound n) (x : Line) {i : ℕ} (hi : i < n) :
    u.send x i = idxApply n (leafC u) (idxApply n (leafM u) x) i := by
  rw [idxApply_congr _ (x := idxApply n (leafM u) x) (y := applyM u x) (fun j hj => by
    simp [idxApply, leafM, applyM, h.bdix j hj])]
  show applyC u (applyM u x) i = _
  by_cases hp : u.partner i = i
  · simp [applyC, idxApply, leafC, idxOne, hp, hi]
  · simp [applyC, idxApply, leafC, hp, add_mul, sum_add_distrib, hi, h.bdp i hi]

lemma reach_idxApply {q : Reel} {n : ℕ} (h : q.Sound n) (x : Line) :
    ∀ t ≤ q.beats, ∀ i < n, q.reach x t i = idxApply n (reelMat q n t) x i := by
  intro t; induction t with
  | zero => intro _ i hi; exact (idxApply_idxOne x hi).symm
  | succ t ih =>
    intro ht i hi
    show (q.atBeat t).send (q.reach x t) i = _
    rw [send_idxApply (h t (by omega)) _ hi,
      idxApply_congr _ (fun k hk => idxApply_congr _ (fun j hj => ih (by omega) j hj) k),
      idxApply_idxApply n (leafM (q.atBeat t)) (reelMat q n t) x, idxApply_idxApply] <;> rfl

lemma axisKron_idxMul (r : Axes) (A B : ℕ → IdxMat) (l : ℕ) :
    idxMul (extent r l) (axisKron r A l) (axisKron r B l) = axisKron r (fun j => idxMul (r j) (A j) (B j)) l := by
  induction l with
  | zero => funext i k; simp [idxMul, axisKron, extent]
  | succ l ih =>
    funext i k
    simp only [axisKron]
    rw [← ih]
    simp only [idxMul, extent]
    rw [sum_blocks, Finset.sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun c hc => ?_
    rw [DigitArith.div_join (mem_range.mp hc), DigitArith.mod_join (mem_range.mp hc)]; ring

lemma axisKron_congr {r : Axes} {l : ℕ} (h : Splits r l) {A B : ℕ → IdxMat}
    (e : ∀ j < l, ∀ a < r j, ∀ c < r j, A j a c = B j a c) :
    ∀ i < extent r l, ∀ k < extent r l, axisKron r A l i k = axisKron r B l i k := by
  induction l with
  | zero => intro i _ k _; rfl
  | succ l ih =>
    intro i hi k hk
    simp only [axisKron]
    rw [ih (h.cut (by omega)) (fun j hj => e j (by omega)) _ (h.div_lt hi) _ (h.div_lt hk),
      e l (by omega) _ (h.mod_lt i) _ (h.mod_lt k)]

lemma axisKron_idxOne {r : Axes} {l : ℕ} (h : Splits r l) :
    ∀ i < extent r l, ∀ k < extent r l, axisKron r (fun _ => idxOne) l i k = idxOne i k := by
  induction l with
  | zero =>
    intro i hi k hk
    simp only [extent, Nat.lt_one_iff] at hi hk; subst hi; subst hk; simp [axisKron, idxOne]
  | succ l ih =>
    intro i hi k hk
    simp only [axisKron]
    rw [ih (h.cut (by omega)) _ (h.div_lt hi) _ (h.div_lt hk)]
    simp only [idxOne]
    by_cases e : k = i
    · subst e; simp
    · rw [if_neg e]
      have : ¬ (k / r l = i / r l ∧ k % r l = i % r l) := fun ⟨h1, h2⟩ =>
        e (by rw [← Nat.div_add_mod k (r l), ← Nat.div_add_mod i (r l), h1, h2])
      by_cases h1 : k / r l = i / r l
      · rw [if_neg (fun h2 => this ⟨h1, h2⟩), mul_zero]
      · rw [if_neg h1, zero_mul]

theorem axisRun_eq_kron (r : Axes) (l : ℕ) (p : ℕ → Reel) (h : Splits r l) (b : ℕ)
    (hs : ∀ j<l, (p j).Sound (r j)) (hb : ∀ j<l, (p j).beats=b)
    (X : ℕ → IdxMat) (hx : ∀ j<l, Creates (p j) (r j) (frame (r j) (X j)))
    (x : Line) (i : ℕ) (hi : i<extent r l) :
    axisRun r l p x b i = idxApply (extent r l) (axisKron r X l) x i := by
  have run : ∀ t ≤ b, ∀ i < extent r l, axisRun r l p x t i =
      idxApply (extent r l) (axisKron r (fun j => reelMat (p j) (r j) t) l) x i := by
    intro t; induction t with
    | zero =>
      intro _ i hi
      refine (idxApply_idxOne x hi).symm.trans (sum_congr rfl fun k hk => ?_)
      rw [show axisKron r (fun j => reelMat (p j) (r j) 0) l i k = idxOne i k from
        axisKron_idxOne h i hi k (mem_range.mp hk)]
    | succ t ih =>
      intro ht i hi
      show idxApply _ _ (idxApply _ _ (axisRun r l p x t)) i = _
      rw [idxApply_congr _ (fun k hk => idxApply_congr _ (fun j hj => ih (by omega) j hj) k),
        idxApply_idxApply (extent r l) (axisKron r (fun j => leafM ((p j).atBeat t)) l), idxApply_idxApply,
        axisKron_idxMul, axisKron_idxMul] <;> rfl
  rw [run b le_rfl i hi]
  refine sum_congr rfl fun k hk => congrArg (· * x k) (axisKron_congr h (fun j hj a ha c hc =>
    idxApply_ext (fun y i hi => ?_) ha hc) i hi k (mem_range.1 hk))
  have := congrFun (hx j hj y) ⟨i, hi⟩
  simp only [front, AxisTensor.frame, Matrix.mulVec, dotProduct] at this
  rw [← reach_idxApply (hs j hj) y b (hb j hj).ge i hi, show (p j).reach y b i = (p j).go y i by
    unfold Reel.go; rw [hb j hj], this]
  exact Fin.sum_univ_eq_sum_range (fun c => X j i c * y c) _

end AxisTensor
end
end PowerSaving
end OAI

namespace OAI
namespace PowerSaving.AxisTensor
open ReelKit Finset
noncomputable section

structure Reloc (n : ℕ) (q : ℕ → ℕ) : Prop where
  bd : ∀ j<n, q j<n
  inj : ∀ i<n, ∀ j<n, q i=q j → i=j

def seek (n : ℕ) (q : ℕ → ℕ) (i : ℕ) : ℕ := by
  classical
  exact if h : ∃ j : ℕ, j<n ∧ q j=i then Classical.choose h else 0

namespace Reloc
variable {n : ℕ} {q : ℕ→ℕ}

lemma image (h : Reloc n q) {i : ℕ} (hi : i < n) : ∃ j, j < n ∧ q j = i := by
  obtain ⟨j, hj, e⟩ := surj_on_of_inj_on_of_card_le (s := range n) (t := range n)
    (fun j _ => q j) (fun j hj => mem_range.2 (h.bd j (mem_range.1 hj)))
    (fun a b ha hb e => h.inj a (mem_range.1 ha) b (mem_range.1 hb) e) le_rfl i (mem_range.2 hi)
  exact ⟨j, mem_range.1 hj, e.symm⟩

lemma seeks (h : Reloc n q) {i : ℕ} (hi : i<n) :
    seek n q i < n ∧ q (seek n q i) = i := by
  have he := h.image hi
  unfold seek; rw [dif_pos he]; exact Classical.choose_spec he

lemma seeks_at (h : Reloc n q) {i : ℕ} (hi : i<n) :
    seek n q (q i) = i := by
  obtain ⟨h1, h2⟩ := h.seeks (h.bd i hi)
  exact h.inj _ h1 _ hi h2

lemma sum {A : Type*} [AddCommMonoid A] (h : Reloc n q) (f : ℕ → A) :
    ∑ i ∈ range n, f (q i) = ∑ i ∈ range n, f i :=
  sum_nbij q (fun a ha => mem_range.2 (h.bd a (mem_range.1 ha)))
    (fun a ha b hb e => h.inj a (mem_range.1 ha) b (mem_range.1 hb) e)
    (fun i hi => let ⟨j, hj, e⟩ := h.image (mem_range.1 hi); ⟨j, mem_range.2 hj, e⟩)
    (fun _ _ => rfl)

lemma sow {A : Type*} (h : Reloc n q) (f : ℕ → A) (z : A) :
    Tape.sow n n z (fun i => (q i,f i)) = Tape.tab n (fun i => f (seek n q i)) := by
  refine Tape.ext_look (by simp [Tape.tab]) z fun i hi => ?_
  simp only [Tape.len_sow] at hi
  obtain ⟨h1, h2⟩ := h.seeks hi
  rw [Tape.sow_look_written hi h1 h2 (fun s hs1 hs2 e => by
    have := h.inj s hs2 _ h1 (e.trans h2.symm); omega), Tape.look_tab, if_pos hi]

end Reloc

structure PowBlock where
  start : ℕ
  width : ℕ
  height : ℕ
  seat : ℕ
deriving DecidableEq

namespace PowBlock

def blockEnd (s : PowBlock) := s.start+s.width
def addr (s : PowBlock) := s.start+s.seat

structure Mark (s : PowBlock) (n l : ℕ) : Prop where
  endsBy : s.blockEnd ≤ n
  size : s.width=2^s.height
  tall : s.height ≤ l
  place : s.seat < s.width

namespace Mark
variable {s : PowBlock} {n l : ℕ}
lemma positive (h : Mark s n l) : 0<s.width := by rw [h.size]; positivity
lemma starts (h : Mark s n l) : s.start < s.blockEnd := by
  have := h.positive; unfold blockEnd; omega
end Mark

def same (s t : PowBlock) : Prop :=
  s.start=t.start ∧ s.width=t.width ∧ s.height=t.height

def fits (s t : PowBlock) : Prop :=
  same s t ∨ s.blockEnd ≤ t.start ∨ t.blockEnd ≤ s.start

structure PowBlockCover (n l : ℕ) (f : ℕ → PowBlock) : Prop where
  mark : ∀ i<n, (f i).Mark n l
  seam : ∀ i<n, ∀ j<n, (f i).fits (f j)
  fiber : ∀ i<n, ∀ j<n, (f i).addr=(f j).addr → i=j

def blockAt (n : ℕ) (f : ℕ → PowBlock) (j : ℕ) :=
  f (seek n (fun i => (f i).addr) j)

namespace PowBlockCover
variable {n l : ℕ} {f : ℕ → PowBlock}

lemma reloc (h : PowBlockCover n l f) : Reloc n fun i => (f i).addr :=
  ⟨fun j hj => by
    show (f j).addr < n
    have := (h.mark j hj).endsBy; have := (h.mark j hj).place; unfold addr; unfold blockEnd at *; omega,
   h.fiber⟩

lemma matches_of_eq (h : PowBlockCover n l f) {i j : ℕ} (hi : i<n) (hj : j<n)
    (H : (f i).start=(f j).start) :
    (f i).same (f j) := by
  have := (h.mark i hi).starts; have := (h.mark j hj).starts
  rcases h.seam i hi j hj with e | e | e
  · exact e
  · omega
  · omega

lemma blockAt_addr (h : PowBlockCover n l f) {i : ℕ} (hi : i<n) :
    (blockAt n f i).addr=i := (h.reloc.seeks hi).2

lemma blockAt_mark (h : PowBlockCover n l f) {i : ℕ} (hi : i<n) :
    (blockAt n f i).Mark n l := h.mark _ (h.reloc.seeks hi).1

lemma blockAt_align (h : PowBlockCover n l f) {i j : ℕ} (hi : i<n) (H : (f i).start ≤ j)
    (G : j < (f i).blockEnd) : (blockAt n f j).same (f i) ∧ (blockAt n f j).seat=j-(f i).start := by
  obtain ⟨h1, h2⟩ := h.reloc.seeks (lt_of_lt_of_le G (h.mark i hi).endsBy)
  set t := seek n (fun i => (f i).addr) j
  have hp := (h.mark _ h1).place
  have e : (f t).start + (f t).seat = j := h2
  have hs : (f t).same (f i) := by
    rcases h.seam _ h1 i hi with s | s | s
    · exact s
    all_goals unfold blockEnd at s G; omega
  exact ⟨hs, show (f t).seat = _ by rw [← hs.1]; omega⟩

end PowBlockCover

def blockMul (r : ℕ) (s t : PowBlock) : PowBlock :=
  ⟨s.start*r + s.width*t.start, s.width*t.width, s.height+t.height,
    s.seat*t.width + t.seat⟩

lemma Mark.blockMul {s t : PowBlock} {n i r j : ℕ} (h : Mark s n i) (g : Mark t r j) :
    Mark (blockMul r s t) (n*r) (i+j) where
  endsBy := by
    have a := Nat.mul_le_mul_left s.width (show t.start + t.width ≤ r from g.endsBy)
    have b := Nat.mul_le_mul_right r (show s.start + s.width ≤ n from h.endsBy)
    show s.start*r + s.width*t.start + s.width*t.width ≤ n*r
    rw [Nat.mul_add] at a; rw [Nat.add_mul] at b; omega
  size := by show s.width*t.width = 2^(s.height+t.height); rw [h.size, g.size, pow_add]
  tall := by show s.height+t.height ≤ i+j; have := h.tall; have := g.tall; omega
  place := by
    show s.seat*t.width + t.seat < s.width*t.width
    have := h.place; have := g.place
    have := Nat.mul_le_mul_right t.width (show s.seat + 1 ≤ s.width by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega

lemma blockMul_unique {s t s' t' : PowBlock} (r j : ℕ) (hg : Mark t r j) (hg' : Mark t' r j)
    {n i : ℕ} (_ha : Mark s n i) (_ha' : Mark s' n i) (hs : s.fits s') (ht : t.fits t')
    (H : (blockMul r s t).start < (blockMul r s' t').blockEnd)
    (G : (blockMul r s' t').start < (blockMul r s t).blockEnd) :
    s.same s' ∧ t.same t' := by
  simp only [blockMul, blockEnd] at H G
  have e1 : t.start + t.width ≤ r := hg.endsBy
  have e2 : t'.start + t'.width ≤ r := hg'.endsBy
  rcases hs with hs | hs | hs
  · refine ⟨hs, ?_⟩
    obtain ⟨a1, a2, -⟩ := hs
    rw [← a1, ← a2] at H G
    rcases ht with ht | ht | ht
    · exact ht
    · exfalso; have := Nat.mul_le_mul_left s.width (show t.start + t.width ≤ t'.start from ht)
      rw [Nat.mul_add] at this; omega
    · exfalso; have := Nat.mul_le_mul_left s.width (show t'.start + t'.width ≤ t.start from ht)
      rw [Nat.mul_add] at this; omega
  · exfalso
    have := Nat.mul_le_mul_left s.width e1
    have := Nat.mul_le_mul_right r (show s.start + s.width ≤ s'.start from hs)
    rw [Nat.mul_add] at *; rw [Nat.add_mul] at this; omega
  · exfalso
    have := Nat.mul_le_mul_left s'.width e2
    have := Nat.mul_le_mul_right r (show s'.start + s'.width ≤ s.start from hs)
    rw [Nat.mul_add] at *; rw [Nat.add_mul] at this; omega

def blockProduct (r : ℕ) (u v : ℕ → PowBlock) : ℕ → PowBlock := fun i =>
  blockMul r (u (i/r)) (v (i%r))

lemma blockProduct_cover {n r i j : ℕ} {f g : ℕ → PowBlock} (hr : 0 < r) (hf : PowBlockCover n i f)
    (hg : PowBlockCover r j g) : PowBlockCover (n*r) (i+j) (blockProduct r f g) := by
  have dv : ∀ k < n*r, k / r < n := fun k hk => (Nat.div_lt_iff_lt_mul hr).2 hk
  have md : ∀ k, k % r < r := fun k => Nat.mod_lt _ hr
  have mk : ∀ k < n*r, (blockProduct r f g k).Mark (n*r) (i+j) := fun k hk =>
    (hf.mark _ (dv k hk)).blockMul (hg.mark _ (md k))
  have ov : ∀ k < n*r, ∀ k' < n*r, (blockProduct r f g k).start < (blockProduct r f g k').blockEnd →
      (blockProduct r f g k').start < (blockProduct r f g k).blockEnd →
      (f (k/r)).same (f (k'/r)) ∧ (g (k%r)).same (g (k'%r)) := fun k hk k' hk' H G =>
    blockMul_unique r j (hg.mark _ (md k)) (hg.mark _ (md k')) (hf.mark _ (dv k hk))
      (hf.mark _ (dv k' hk')) (hf.seam _ (dv k hk) _ (dv k' hk')) (hg.seam _ (md k) _ (md k')) H G
  refine ⟨mk, fun k hk k' hk' => ?_, fun k hk k' hk' e => ?_⟩
  · by_cases H : (blockProduct r f g k).start < (blockProduct r f g k').blockEnd
    · by_cases G : (blockProduct r f g k').start < (blockProduct r f g k).blockEnd
      · obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := ov k hk k' hk' H G
        left
        refine ⟨?_, ?_, ?_⟩ <;> simp only [blockProduct, blockMul, a1, a2, a3, b1, b2, b3]
      · right; left; omega
    · right; right; omega
  · have pk := (mk k hk).place; have pk' := (mk k' hk').place
    have H : (blockProduct r f g k).start < (blockProduct r f g k').blockEnd := by
      unfold addr at e; unfold blockEnd; omega
    have G : (blockProduct r f g k').start < (blockProduct r f g k).blockEnd := by
      unfold addr at e; unfold blockEnd; omega
    obtain ⟨⟨a1, a2, -⟩, ⟨b1, b2, -⟩⟩ := ov k hk k' hk' H G
    have pt := (hg.mark _ (md k)).place; have pt' := (hg.mark _ (md k')).place
    simp only [blockProduct, blockMul, addr] at e
    rw [← a1, ← a2, ← b1, ← b2] at e
    rw [← b2] at pt'
    have e2 : (f (k/r)).seat * (g (k%r)).width + (g (k%r)).seat =
        (f (k'/r)).seat * (g (k%r)).width + (g (k'%r)).seat := by omega
    have s1 := DigitArith.div_join (a := (f (k/r)).seat) pt
    have s2 := DigitArith.mod_join (a := (f (k/r)).seat) pt
    rw [e2, DigitArith.div_join pt'] at s1
    rw [e2, DigitArith.mod_join pt'] at s2
    have q1 := hf.fiber _ (dv k hk) _ (dv k' hk') (by unfold addr; rw [a1, s1])
    have q2 := hg.fiber _ (md k) _ (md k') (by unfold addr; rw [b1, s2])
    rw [← Nat.div_add_mod k r, ← Nat.div_add_mod k' r, q1, q2]

end PowBlock

namespace PairBlocks
open ReelKit Stroke PowBlock
variable (u : Stroke)
def pairLead (i : ℕ) := min i (u.partner i)
def pairSize (i : ℕ) := if i=u.partner i then 1 else 2
def up (i : ℕ) := if i=u.partner i then 0 else 1
def leadSize (i : ℕ) := if i=pairLead u i then pairSize u i else 0
def pairSeat (i : ℕ) := if i=pairLead u i then 0 else 1
def leadOffset (i : ℕ) := ∑ a ∈ range i, leadSize u a
def block (i : ℕ) : PowBlock :=
  ⟨leadOffset u (pairLead u i), pairSize u i, up u i, pairSeat u i⟩
variable {u}

lemma pairLead_partner {n i : ℕ} (h : u.Sound n) : pairLead u (u.partner i)=pairLead u i := by
  unfold pairLead; rw [h.pair, min_comm]

lemma pairLead_class {n i j : ℕ} (h : u.Sound n) (g : pairLead u i=pairLead u j) :
    j=i ∨ j=u.partner i := by
  unfold pairLead at g
  rcases min_choice i (u.partner i) with a|a <;> rcases min_choice j (u.partner j) with b|b <;>
    rw [a, b] at g
  · exact .inl g.symm
  · right; rw [g, h.pair]
  · exact .inr g.symm
  · left; rw [← h.pair j, ← g, h.pair]

lemma pairLead_idem {n a : ℕ} (h : u.Sound n) : pairLead u (pairLead u a) = pairLead u a := by
  rcases min_choice a (u.partner a) with e|e <;> rw [show pairLead u a = _ from e]
  · exact e
  · rw [pairLead_partner h]; exact e

lemma pairSize_eq {n i j : ℕ} (h : u.Sound n) (g : pairLead u i=pairLead u j) :
    pairSize u j = pairSize u i ∧ up u j = up u i := by
  rcases pairLead_class h g with rfl|rfl
  · exact ⟨rfl, rfl⟩
  · unfold pairSize up; rw [h.pair]; constructor <;> split_ifs <;> first | rfl | omega

lemma leadSize_pairLead {n a : ℕ} (h : u.Sound n) : leadSize u (pairLead u a) = pairSize u a := by
  unfold leadSize; rw [if_pos (pairLead_idem h).symm]; exact (pairSize_eq h (pairLead_idem (a := a) h).symm).1

lemma leadOffset_total {n : ℕ} (h : u.Sound n) : leadOffset u n = n := by
  have key : ∀ a < n, leadSize u a = ((range n).filter fun b => pairLead u b = a).card := fun a ha => by
    unfold leadSize; split_ifs with c
    · have : (range n).filter (fun b => pairLead u b = a) = {a, u.partner a} := by
        ext b; simp only [mem_filter, mem_range, mem_insert, mem_singleton]
        constructor
        · rintro ⟨-, e⟩; exact pairLead_class h (c.symm.trans e.symm)
        · rintro (rfl|rfl)
          · exact ⟨ha, c.symm⟩
          · exact ⟨h.bdp _ ha, by rw [pairLead_partner h, ← c]⟩
      rw [this, pairSize]; split_ifs with d
      · rw [← d]; simp
      · exact (card_pair d).symm
    · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun b _ e => c ?_)).symm
      rw [← e, pairLead_idem h]
  unfold leadOffset
  rw [sum_congr rfl fun a ha => key a (mem_range.mp ha), ← card_eq_sum_card_fiberwise (f := pairLead u)
    fun b hb => mem_range.2 ((min_le_left _ _).trans_lt (mem_range.1 hb)), card_range]

theorem blockEnd_le_of_lead_lt {n a b : ℕ} (h : u.Sound n) (lt : pairLead u a < pairLead u b) :
    (block u a).blockEnd ≤ (block u b).start := by
  have m := sum_le_sum_of_subset (f := leadSize u) (range_mono (show pairLead u a + 1 ≤ pairLead u b by omega))
  rw [sum_range_succ, leadSize_pairLead h] at m; exact m

lemma marked {n i : ℕ} (h : u.Sound n) (hi : i<n) : (block u i).Mark n 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have m := sum_le_sum_of_subset (f := leadSize u) (range_mono (show pairLead u i + 1 ≤ n by
      have := min_le_left i (u.partner i); unfold pairLead; omega))
    rw [sum_range_succ, leadSize_pairLead h, show ∑ a ∈ range n, leadSize u a = n from leadOffset_total h] at m; exact m
  · show pairSize u i = 2^(up u i); unfold pairSize up; split_ifs <;> rfl
  · show up u i ≤ 1; unfold up; split_ifs <;> omega
  · show pairSeat u i < pairSize u i; unfold pairSeat pairSize pairLead; split_ifs <;> omega

lemma pairLead_of_start {n i j : ℕ} (h : u.Sound n) (hi : i<n) (hj : j<n)
    (g : (block u i).start=(block u j).start) :
    pairLead u i=pairLead u j := by
  have p1 := (marked h hi).starts; have p2 := (marked h hj).starts
  rcases lt_trichotomy (pairLead u i) (pairLead u j) with c|c|c
  · have := blockEnd_le_of_lead_lt h c; omega
  · exact c
  · have := blockEnd_le_of_lead_lt h c; omega

lemma pairSeat_partner_ne {n i : ℕ} (h : u.Sound n) (g : u.partner i ≠ i) :
    pairSeat u (u.partner i) ≠ pairSeat u i := by
  unfold pairSeat; rw [pairLead_partner h]; unfold pairLead; split_ifs <;> omega

lemma pairBlocks_cover {n : ℕ} (h : u.Sound n) : PowBlockCover n 1 (block u) := by
  refine ⟨fun i hi => marked h hi, fun i hi j hj => ?_, fun i hi j hj e => ?_⟩
  · rcases lt_trichotomy (pairLead u i) (pairLead u j) with c|c|c
    · exact .inr (.inl (blockEnd_le_of_lead_lt h c))
    · obtain ⟨a, b⟩ := pairSize_eq h c
      exact .inl ⟨by show leadOffset u _ = leadOffset u _; rw [c], a.symm, b.symm⟩
    · exact .inr (.inr (blockEnd_le_of_lead_lt h c))
  · have pi := (marked h hi).place; have pj := (marked h hj).place
    unfold addr at e
    rcases lt_trichotomy (pairLead u i) (pairLead u j) with c|c|c
    · have := blockEnd_le_of_lead_lt h c; unfold blockEnd at *; omega
    · rcases pairLead_class h c with d|d
      · exact d.symm
      · by_cases q : u.partner i = i
        · rw [d, q]
        · have := pairSeat_partner_ne h q; rw [← d] at this
          simp only [block] at e; rw [c] at e; omega
    · have := blockEnd_le_of_lead_lt h c; unfold blockEnd at *; omega

end PairBlocks
open PowBlock PairBlocks

def unitBlock : PowBlock := ⟨0,1,0,0⟩

def strokeBlocks (r : Axes) (u : ℕ → Stroke) : ℕ → ℕ → PowBlock
  | 0 => fun _ => unitBlock
  | l+1 => blockProduct (r l) (strokeBlocks r u l) (block (u l))

lemma strokeBlocks_cover (r : Axes) (l : ℕ) (u : ℕ→Stroke)
    (h : Splits r l) (g : ∀ i<l, (u i).Sound (r i)) :
    PowBlockCover (extent r l) l (strokeBlocks r u l) := by
  induction l with
  | zero =>
    refine ⟨fun i hi => ⟨?_, rfl, le_rfl, Nat.one_pos⟩, fun i _ j _ => Or.inl ⟨rfl, rfl, rfl⟩,
      fun i hi j hj _ => ?_⟩
    · show 0 + 1 ≤ 1; omega
    · simp only [extent] at hi hj; omega
  | succ l ih =>
    exact blockProduct_cover (by have := h l (by omega); omega) (ih (h.cut (by omega))
      (fun i hi => g i (by omega))) (pairBlocks_cover (g l (by omega)))

end
end PowerSaving.AxisTensor
end OAI

namespace OAI
namespace PowerSaving.AxisTensor
open Finset Spectral
noncomputable section

structure CoprimeAxes (r : Axes) (l : ℕ) : Prop where
  good : Splits r l
  apart : ∀ i<l, (r i).Coprime (extent r i)

lemma CoprimeAxes.cut {r : Axes} {l : ℕ} (h : CoprimeAxes r l) {i : ℕ} (hi : i ≤ l) :
    CoprimeAxes r i := ⟨h.good.cut hi, fun j hj => h.apart j (by omega)⟩

def crtJoin (p r a b : ℕ) := (a*r+b*p)%(p*r)

def crtIndex (r : Axes) : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | l+1 => fun i =>
    crtJoin (extent r l) (r l) (crtIndex r l (i/r l)) (i%r l)

def axisRoot (Z : ℂ) (N q : ℕ) := Z^((N/q)*(N/q))

def powMat (Z : ℂ) : IdxMat := fun i j => Z^(i*j)

lemma split_axis {r : Axes} {l : ℕ} (h : CoprimeAxes r l) :
    ∀ i < l, r i ∣ extent r l ∧ (r i).Coprime (extent r l / r i) := by
  induction l with
  | zero => intro i hi; omega
  | succ l ih =>
    intro i hi
    have hr : 0 < r l := by have := h.good l (by omega); omega
    rcases Nat.lt_or_ge i l with hil | hil
    · obtain ⟨d, c⟩ := ih (h.cut (by omega)) i hil
      refine ⟨Dvd.dvd.mul_right d _, ?_⟩
      show (r i).Coprime (extent r l * r l / r i)
      rw [← Nat.div_mul_right_comm d]
      exact c.mul_right (Nat.Coprime.coprime_dvd_right d (h.apart l (by omega))).symm
    · obtain rfl : i = l := by omega
      refine ⟨dvd_mul_left _ _, ?_⟩
      show (r i).Coprime (extent r i * r i / r i)
      rw [Nat.mul_div_cancel _ hr]; exact h.apart i (by omega)

lemma prim_pow_coprime {ζ : ℂ} {k m : ℕ} (h : PrimRoot ζ k) (hc : m.Coprime k) :
    PrimRoot (ζ^m) k :=
  ⟨by rw [← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow],
   fun l hl => hc.symm.dvd_mul_left.mp (h.dvd_of_pow_eq_one _ (by rw [pow_mul, hl]))⟩

lemma axisRoot_primitive {Z : ℂ} {r : Axes} {l : ℕ} (h : CoprimeAxes r l)
    (hh : Spectral.PrimRoot Z (extent r l)) :
    ∀ i<l, Spectral.PrimRoot (axisRoot Z (extent r l) (r i)) (r i) := fun i hi => by
  obtain ⟨d, c⟩ := split_axis h i hi
  have hE := h.good.extent_pos
  have hri : 0 < r i := by have := h.good i hi; omega
  have hp : 0 < extent r l / r i := Nat.div_pos (Nat.le_of_dvd hE d) hri
  have h1 := hh.pow_of_dvd (Nat.pos_iff_ne_zero.mp hp) (Nat.div_dvd_of_dvd d)
  rw [Nat.div_div_self d (by omega)] at h1
  unfold axisRoot; rw [pow_mul]
  exact prim_pow_coprime h1 c.symm

lemma crtJoin_inj {p r a b a' b' : ℕ} (hc : p.Coprime r) (ha : a < p) (ha' : a' < p) (hb : b < r)
    (hb' : b' < r) (e : crtJoin p r a b = crtJoin p r a' b') : a = a' ∧ b = b' := by
  unfold crtJoin at e
  have e1 : (a*r+b*p) % (p*r) % p = (a'*r+b'*p) % (p*r) % p := by rw [e]
  have e2 : (a*r+b*p) % (p*r) % r = (a'*r+b'*p) % (p*r) % r := by rw [e]
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right p r), Nat.mod_mod_of_dvd _ (dvd_mul_right p r),
    Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at e1
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_left r p), Nat.mod_mod_of_dvd _ (dvd_mul_left r p),
    add_comm (a*r), add_comm (a'*r), Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at e2
  have f1 := Nat.ModEq.cancel_right_of_coprime hc e1
  have f2 := Nat.ModEq.cancel_right_of_coprime hc.symm e2
  unfold Nat.ModEq at f1 f2
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at f1
  rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb'] at f2
  exact ⟨f1, f2⟩

theorem crtIndex_reloc {r : Axes} {l : ℕ} (h : CoprimeAxes r l) :
    Reloc (extent r l) (crtIndex r l) := by
  induction l with
  | zero => exact ⟨fun _ _ => Nat.one_pos, fun i hi j hj _ => by simp only [extent] at hi hj; omega⟩
  | succ l ih =>
    have R := ih (h.cut (by omega))
    have g := h.good
    have hr : 0 < r l := by have := g l (by omega); omega
    have hE := (g.cut (Nat.le_succ l)).extent_pos
    refine ⟨fun j _ => Nat.mod_lt _ (Nat.mul_pos hE hr), fun i hi j hj e => ?_⟩
    obtain ⟨e1, e2⟩ := crtJoin_inj (h.apart l (by omega)).symm (R.bd _ (g.div_lt hi))
      (R.bd _ (g.div_lt hj)) (g.mod_lt i) (g.mod_lt j) e
    have := R.inj _ (g.div_lt hi) _ (g.div_lt hj) e1
    rw [← Nat.div_add_mod i (r l), ← Nat.div_add_mod j (r l), this, e2]

lemma pow_eq_of_mod {z : ℂ} {N a b : ℕ} (hz : z^N = 1) (h : a % N = b % N) : z^a = z^b := by
  rw [← power_mod hz a, h, power_mod hz]

lemma axisKron_powMat {r : Axes} {E : ℕ} {z : ℂ} (hz : z^E = 1) : ∀ l Q, E = Q * extent r l →
    (∀ j < l, 0 < r j) → ∀ i k, axisKron r (fun j => powMat (axisRoot z E (r j))) l i k =
      z^(Q*Q*(crtIndex r l i * crtIndex r l k))
  | 0, _, _, _, _, _ => by simp [axisKron, crtIndex]
  | l+1, Q, hE, hp, i, k => by
    have hr := hp l (Nat.lt_succ_self l)
    simp only [extent] at hE
    have hd : E / r l = Q * extent r l := by rw [hE, ← mul_assoc, Nat.mul_div_cancel _ hr]
    show axisKron r _ l (i / r l) (k / r l) * powMat (axisRoot z E (r l)) (i % r l) (k % r l) =
      z^(Q*Q*(crtJoin (extent r l) (r l) (crtIndex r l (i / r l)) (i % r l) *
        crtJoin (extent r l) (r l) (crtIndex r l (k / r l)) (k % r l)))
    rw [axisKron_powMat hz l (Q * r l) (by rw [hE]; ring) fun j hj => hp j (Nat.lt_succ_of_lt hj)]
    simp only [powMat, axisRoot, crtJoin, hd]
    rw [← pow_mul, ← pow_add]
    refine pow_eq_of_mod hz ?_
    generalize crtIndex r l (i / r l) = a; generalize crtIndex r l (k / r l) = a'
    generalize i % r l = b; generalize k % r l = b'
    generalize extent r l = P at hE ⊢; generalize r l = R at hE ⊢
    subst hE
    have M := ((Nat.mod_modEq (a*R+b*P) (P*R)).mul (Nat.mod_modEq (a'*R+b'*P) (P*R))).mul_left'
      (Q*Q)
    rw [show Q*Q*(P*R) = Q*(Q*(P*R)) by ring] at M
    refine ((M.of_mul_left Q).trans ?_).symm
    rw [show Q*Q*((a*R+b*P)*(a'*R+b'*P)) = Q*R*(Q*R)*(a*a') + Q*P*(Q*P)*(b*b') +
      Q*(P*R)*(Q*(a*b'+a'*b)) by ring]
    exact Nat.add_mul_mod_self_left _ _ _

lemma crt_freq {r : Axes} {l : ℕ} {z : ℂ} (h : CoprimeAxes r l)
    (hh : Spectral.PrimRoot z (extent r l)) (x : Line) (i : ℕ) (hi : i<extent r l) :
    idxApply (extent r l) (axisKron r (fun i => powMat (axisRoot z (extent r l) (r i))) l)
      (fun j => x (crtIndex r l j)) i =
    freq (extent r l) z x (crtIndex r l i) := by
  simp only [idxApply, axisKron_powMat hh.pow_eq_one l 1 (one_mul _).symm fun j hj => by
    have := h.good j hj; omega, one_mul]
  exact (crtIndex_reloc h).sum (fun m => z^(crtIndex r l i * m) * x m)

end
end PowerSaving.AxisTensor
end OAI
end

section
namespace OAI.PowerSaving.ReelKit
open Zone Reel Stroke Spectral Complex Finset
noncomputable section
theorem pair_three_shears {V : Type*} [AddCommGroup V]
    (F G : V →+ V) (hGF : ∀ x, G (F x)=x) (hFG : ∀ x, F (G x)=x)
    (x y : V) :
    let a := -y+F x
    let b := x-G a
    (a+F b,b)=(F x,G y) := by
  dsimp only
  have hb : x-G (-y+F x)=G y := by
    rw [map_add,map_neg,hGF]
    abel
  rw [hb,hFG]
  exact Prod.ext (by abel) rfl
end
end OAI.PowerSaving.ReelKit
end
section
namespace OAI.PowerSaving.ReelKit
open Zone Reel Stroke Spectral Complex Finset
noncomputable section
def fiberRead (u : Zone) (n : ℕ) (x : Line) : Fin n → ℂ :=
  front n (u.peek x)
def fiberFourier (n : ℕ) (w c : ℂ) : (Fin n → ℂ) →+ (Fin n → ℂ) where
  toFun x i := c * ∑ j : Fin n, w^(i.val*j.val)*x j
  map_zero' := by funext i; simp
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
theorem fiberFourier_read (n : ℕ) (w c : ℂ) (x : Line) :
    fiberFourier n w c (front n x)=front n (fun i => c*freq n w x i) := by
  funext i
  change c*(∑ j : Fin n, w^(i.val*j.val)*x j.val)=c*freq n w x i.val
  rw [freq,Fin.sum_univ_eq_sum_range (fun j => w^(i.val*j)*x j) n]
theorem freq_const_mul (n : ℕ) (w c : ℂ) (x : Line) (i : ℕ) :
    freq n w (fun j => c*x j) i=c*freq n w x i := by
  simp only [freq,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem fiberFourier_inverse {n : ℕ} {w : ℂ} (hw : PrimRoot w n)
    (c b : ℂ) (hcb : b*c=(n:ℂ)⁻¹) (x : Fin n → ℂ) :
    fiberFourier n w⁻¹ b (fiberFourier n w c x)=x := by
  obtain ⟨y,rfl⟩ : ∃ y : Line, front n y=x := ⟨extendLine x,front_exact x⟩
  rw [fiberFourier_read,fiberFourier_read]
  funext i
  change b*freq n w⁻¹ (fun j => c*freq n w y j) i.val=y i.val
  rw [freq_const_mul,←mul_assoc,hcb,freq_inv hw y i.val i.isLt]
def FiberPair (p : Reel) (u v : Zone) (n : ℕ)
    (f : (Fin n → ℂ) → (Fin n → ℂ) → (Fin n → ℂ) × (Fin n → ℂ)) : Prop :=
  ∀ x, (fiberRead u n (p.go x),fiberRead v n (p.go x)) =
      f (fiberRead u n x) (fiberRead v n x) ∧
    ∀ j, ¬u.has j → ¬v.has j → p.go x j=x j
theorem FiberPair.stack {p q : Reel} {u v : Zone} {n : ℕ}
    {f g : (Fin n → ℂ) → (Fin n → ℂ) → (Fin n → ℂ) × (Fin n → ℂ)}
    (hp : FiberPair p u v n f) (hq : FiberPair q u v n g) :
    FiberPair (p.stack q) u v n (fun x y => g (f x y).1 (f x y).2) := by
  intro x
  obtain ⟨pair, outside⟩ := hp x
  refine ⟨?_,fun j hu hv => by rw [go_stack,(hq _).2 j hu hv,outside j hu hv]⟩
  rw [go_stack, (hq _).1]
  exact congrArg (fun t => g t.1 t.2) pair
theorem FiberPair.swap {p : Reel} {u v : Zone} {n : ℕ}
    {f : (Fin n → ℂ) → (Fin n → ℂ) → (Fin n → ℂ) × (Fin n → ℂ)}
    (hp : FiberPair p v u n f) :
    FiberPair p u v n (fun x y => ((f y x).2,(f y x).1)) := by
  intro x
  exact ⟨congrArg Prod.swap (hp x).1,fun j hu hv => (hp x).2 j hv hu⟩
theorem FiberPair.congr {p : Reel} {u v : Zone} {n : ℕ}
    {f g : (Fin n → ℂ) → (Fin n → ℂ) → (Fin n → ℂ) × (Fin n → ℂ)}
    (hp : FiberPair p u v n f) (he : ∀ x y, f x y=g x y) :
    FiberPair p u v n g := fun x => ⟨(hp x).1.trans (he _ _),(hp x).2⟩
theorem fiberPair_add {p : Reel} {u v : Zone} {n : ℕ} {w c : ℂ}
    (hu : u.wide=n) (hv : v.wide=n) (hs : u.Sep v)
    (h : Adds p v (fun x i => c*freq u.wide w (u.peek x) i)) :
    FiberPair p u v n (fun x y => (x,y+fiberFourier n w c x)) := by
  intro x
  refine ⟨Prod.ext ?_ ?_,fun j _ hj => by rw [h x j,if_neg hj]⟩
  · funext i
    change p.go x (u.lo+i.val)=x (u.lo+i.val)
    rw [h x _,if_neg (not_has hs.symm (by rw [hu]; exact i.isLt))]
  · have hF := fiberFourier_read n w c (u.peek x)
    change fiberRead v n (p.go x)=fiberRead v n x+fiberFourier n w c (front n (u.peek x))
    rw [hF]
    funext i
    change p.go x (v.lo+i.val)=x (v.lo+i.val)+c*freq n w (u.peek x) i.val
    rw [h x _,if_pos (has_add (u:=v) (by rw [hv]; exact i.isLt)),
      Nat.add_sub_cancel_left,hu]
def signedSwapReel (N : ℕ) (u v : Zone) : Reel :=
  tick (Stroke.plain N (zoneSwap u v) (fun i => if u.has i then -1 else 1))
theorem signedSwapReel_sound {N : ℕ} {u v : Zone}
    (hu : u.Fits N) (hv : v.Fits N) (he : u.wide=v.wide) (hs : u.Sep v) :
    (signedSwapReel N u v).Sound N := by
  exact sound_tick (plain_sound _ ((sound_mixZones hu hv hs he) 0 (Nat.zero_lt_succ 0)).bdp)
theorem signedSwapReel_pair {N n : ℕ} {u v : Zone}
    (hu : u.wide=n) (hv : v.wide=n)
    (hU : u.Fits N) (hV : v.Fits N) (hs : u.Sep v) :
    FiberPair (signedSwapReel N u v) u v n (fun x y => (-y,x)) := by
  intro x
  have go (j : ℕ) : (signedSwapReel N u v).go x j =
      if j<N then (if u.has j then -1 else 1)*x (zoneSwap u v j) else x j :=
    plain_send N (zoneSwap u v) (fun i => if u.has i then -1 else 1) x j
  refine ⟨Prod.ext ?_ ?_,?_⟩
  · funext i
    have hi : i.val<u.wide := by rw [hu]; exact i.isLt
    change (signedSwapReel N u v).go x (u.lo+i.val)= -x (v.lo+i.val)
    rw [go,if_pos (hU _ (has_add hi)),if_pos (has_add hi),zoneSwap_u hi,neg_one_mul]
  · funext i
    have hi : i.val<v.wide := by rw [hv]; exact i.isLt
    change (signedSwapReel N u v).go x (v.lo+i.val)=x (u.lo+i.val)
    rw [go,if_pos (hV _ (has_add hi)),if_neg (not_has hs hi),zoneSwap_v hs hi,one_mul]
  · intro j h1 h2
    rw [go,zoneSwap_off h1 h2,if_neg h1,one_mul,ite_self]
def negFiberIndex (n k : ℕ) : ℕ := if k=0 then 0 else n-k
theorem negFiberIndex_lt {n k : ℕ} (hk : k<n) : negFiberIndex n k<n := by
  unfold negFiberIndex
  split_ifs <;> omega
theorem freq_inverse_flip {n : ℕ} {w : ℂ} (hw : PrimRoot w n) (x : Line)
    (k : ℕ) (hk : k<n) : freq n w⁻¹ x (negFiberIndex n k)=freq n w x k := by
  unfold freq
  refine sum_congr rfl fun j _ => congrArg (· * x j) ?_
  by_cases h : k=0
  · simp [negFiberIndex,h]
  · rw [negFiberIndex, if_neg h, inv_pow]
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, ← Nat.add_mul, Nat.sub_add_cancel hk.le, pow_mul, hw.pow_eq_one, one_pow]
def inverseFlipReel (N : ℕ) (v : Zone) : Reel :=
  tick (Stroke.plain N
    (fun j => if v.has j then v.lo+negFiberIndex v.wide (j-v.lo) else j)
    (fun j => if v.has j then (v.wide:ℂ) else 1))
theorem inverseFlipReel_sound {N : ℕ} {v : Zone} (hv : v.Fits N) :
    (inverseFlipReel N v).Sound N := by
  apply sound_tick
  apply plain_sound
  intro j hj
  split_ifs with h
  · exact hv _ (has_add (negFiberIndex_lt (by have := h.1; have := h.2; omega)))
  · exact hj

end
end OAI.PowerSaving.ReelKit
end
section
namespace OAI.PowerSaving.ReelKit
open Zone Reel Stroke Spectral Complex Finset
noncomputable section
def batchFiber (s n j : ℕ) : Zone := ⟨j*s,n⟩
def batchScratch (s k : ℕ) : ℕ := if k<4 then 8*s else 0
def batchA (s d k : ℕ) : Zone := ⟨batchScratch s k,2^d⟩
def batchB (s d k : ℕ) : Zone := ⟨batchScratch s k+2^d,2^d⟩
theorem interval_sep {u v : Zone}
    (h : u.lo+u.wide≤v.lo ∨ v.lo+v.wide≤u.lo) : u.Sep v := by
  intro j hu hv
  unfold Zone.has at hu hv
  omega
theorem batchFiber_sep {s n i j : ℕ} (h : n≤s) (hne : i≠j) :
    (batchFiber s n i).Sep (batchFiber s n j) := by
  apply interval_sep
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · left
    have hm := Nat.mul_le_mul_right s (show i+1≤j by omega)
    simp only [batchFiber,Nat.add_mul,one_mul] at hm ⊢
    omega
  · right
    have hm := Nat.mul_le_mul_right s (show j+1≤ i by omega)
    simp only [batchFiber,Nat.add_mul,one_mul] at hm ⊢
    omega
theorem batchFiber_fits {s n j : ℕ} (h : n≤s) (hj : j<16) :
    (batchFiber s n j).Fits (16*s) := by
  apply fits_of
  have hm := Nat.mul_le_mul_right s (show j+1≤16 by omega)
  simp only [batchFiber,Nat.add_mul,one_mul] at hm ⊢
  omega
structure BatchZones (s n d k : ℕ) : Prop where
  aFits : (batchA s d k).Fits (16*s)
  bFits : (batchB s d k).Fits (16*s)
  ab : (batchA s d k).Sep (batchB s d k)
  ua : (batchFiber s n (2*k)).Sep (batchA s d k)
  ub : (batchFiber s n (2*k)).Sep (batchB s d k)
  va : (batchFiber s n (2*k+1)).Sep (batchA s d k)
  vb : (batchFiber s n (2*k+1)).Sep (batchB s d k)
theorem batchZones (s n d k : ℕ) (hs : n≤s)
    (hd : 2^d≤4*s) (hk : k<8) : BatchZones s n d k := by
  have hp : 0 < 2^d := by positivity
  by_cases h : k<4
  · have h3 : (2*k)*s≤6*s := Nat.mul_le_mul_right s (by omega)
    have h4 : (2*k+1)*s≤7*s := Nat.mul_le_mul_right s (by omega)
    refine ⟨fits_of ?_,fits_of ?_,interval_sep (.inl ?_),
      interval_sep (.inl ?_),interval_sep (.inl ?_),
      interval_sep (.inl ?_),interval_sep (.inl ?_)⟩ <;>
      simp only [batchA,batchB,batchScratch,if_pos h,batchFiber] <;> omega
  · have h3 : 8*s≤(2*k)*s := Nat.mul_le_mul_right s (by omega)
    have h4 : 8*s≤(2*k+1)*s := Nat.mul_le_mul_right s (by omega)
    refine ⟨fits_of ?_,fits_of ?_,interval_sep (.inl ?_),
      interval_sep (.inr ?_),interval_sep (.inr ?_),
      interval_sep (.inr ?_),interval_sep (.inr ?_)⟩ <;>
      simp only [batchA,batchB,batchScratch,if_neg h,batchFiber,zero_add] <;> omega



variable {s n d k : ℕ} {r z : ℂ}
    (hr : PrimRoot r (2^d)) (hz : z≠0) (hw : PrimRoot (z^2) n)
    (hs : n≤s) (hn : 2*n≤2^d) (hd : 2^d≤4*s)






end
end OAI.PowerSaving.ReelKit
end
section
namespace OAI.PowerSaving.ReelKit
open Reel Stroke
noncomputable section
def repeatStroke (p q : ℕ) (a : Stroke) : Stroke where
  ix i := if i<q*p then (i/p)*p+a.ix (i%p) else i
  dye i := if i<q*p then a.dye (i%p) else 1
  partner i := if i<q*p then (i/p)*p+a.partner (i%p) else i
def repeatReel (p q : ℕ) (a : Reel) : Reel :=
  ⟨a.beats,fun t => repeatStroke p q (a.atBeat t)⟩
theorem repeatStroke_sound {p q : ℕ} {a : Stroke} (ha : a.Sound p) :
    (repeatStroke p q a).Sound (q*p) := by
  have bd (i : ℕ) (hi : i<q*p) :
      i/p<q ∧ i%p<p := by
    have hp : 0<p := by
      by_contra h
      have h' : p=0 := by omega
      simp [h'] at hi
    exact ⟨Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using hi),Nat.mod_lt _ hp⟩
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun i => ?_,
    fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩
  · simp only [repeatStroke,if_pos hi]
    exact DigitArith.lt_join (bd i hi).1 (ha.bdix _ (bd i hi).2)
  · simp only [repeatStroke,if_pos hi]
    exact DigitArith.lt_join (bd i hi).1 (ha.bdp _ (bd i hi).2)
  · by_cases hi : i<q*p
    · have hp := ha.bdp _ (bd i hi).2
      have hj := DigitArith.lt_join (bd i hi).1 hp
      simp only [repeatStroke,if_pos hi,if_pos hj,DigitArith.div_join hp,
        DigitArith.mod_join hp,ha.pair]
      simpa only [Nat.mul_comm (i/p) p] using Nat.div_add_mod i p
    · simp only [repeatStroke,if_neg hi]
  · simp [repeatStroke,show ¬i<q*p by omega]
  · simp [repeatStroke,show ¬i<q*p by omega]
  · simp [repeatStroke,show ¬i<q*p by omega]
theorem repeatReel_sound {p q : ℕ} {a : Reel} (ha : a.Sound p) :
    (repeatReel p q a).Sound (q*p) :=
  fun t ht => repeatStroke_sound (ha t ht)
theorem repeatStroke_send {p q : ℕ} {a : Stroke}
    (ha : a.Sound p) (x : Line) {k i : ℕ} (hk : k<q) (hi : i<p) :
    (repeatStroke p q a).send x (k*p+i) =
      a.send (fun j => x (k*p+j)) i := by
  have hpi := ha.bdp i hi
  have hb := DigitArith.lt_join hk hi
  have hb' := DigitArith.lt_join hk hpi
  have he : k*p+a.partner i=k*p+i ↔ a.partner i=i := by omega
  simp only [Stroke.send,Stroke.applyC,Stroke.applyM,repeatStroke,if_pos hb,
    DigitArith.div_join hi,DigitArith.mod_join hi,he,if_pos hb',
    DigitArith.div_join hpi,DigitArith.mod_join hpi]
theorem repeatReel_reach {p q : ℕ} {a : Reel} (ha : a.Sound p) (x : Line) :
    ∀ t≤a.beats, ∀ k<q, ∀ i<p,
      (repeatReel p q a).reach x t (k*p+i)=
        a.reach (fun j => x (k*p+j)) t i := by
  intro t
  induction t with
  | zero => intro ht k hk i hi; rfl
  | succ t ih =>
    intro ht k hk i hi
    simp only [Reel.reach,repeatReel]
    rw [repeatStroke_send (ha t (by omega)) _ hk hi]
    exact (ha t (by omega)).send_congr (fun j hj => ih (by omega) k hk j hj) hi
theorem repeatReel_go {p q : ℕ} {a : Reel} (ha : a.Sound p) (x : Line)
    {k i : ℕ} (hk : k<q) (hi : i<p) :
    (repeatReel p q a).go x (k*p+i)=a.go (fun j => x (k*p+j)) i :=
  repeatReel_reach ha x a.beats le_rfl k hk i hi
end
end OAI.PowerSaving.ReelKit
end
section
namespace OAI.PowerSaving.ReelKit
open Zone Reel Stroke Spectral Complex Finset
noncomputable section





def packAxisIndex (s b k : ℕ) : ℕ :=
  ((k/b/s)*b+k%b)*s+(k/b)%s
def unpackAxisIndex (s b k : ℕ) : ℕ :=
  packAxisIndex b s k
theorem packAxisIndex_join {s b o i j : ℕ} (hi : i<s) (hj : j<b) :
    packAxisIndex s b ((o*s+i)*b+j)=(o*b+j)*s+i := by
  simp only [packAxisIndex,DigitArith.div_join hj,DigitArith.mod_join hj,
    DigitArith.div_join hi,DigitArith.mod_join hi]
theorem unpackAxisIndex_join {s b o i j : ℕ} (hi : i<s) (hj : j<b) :
    unpackAxisIndex s b ((o*b+j)*s+i)=(o*s+i)*b+j := by
  exact packAxisIndex_join hj hi
theorem packAxisIndex_lt {a s b k : ℕ} (hk : k<a*s*b) :
    packAxisIndex s b k<a*s*b := by
  have hb : 0<b := by
    by_contra H
    have h0 : b=0 := by omega
    rw [h0] at hk
    simp only [Nat.mul_zero,Nat.zero_mul] at hk
    omega
  have hs : 0<s := by
    by_contra H
    have h0 : s=0 := by omega
    rw [h0] at hk
    simp only [Nat.mul_zero,Nat.zero_mul] at hk
    omega
  have h1 : k/b<a*s := (Nat.div_lt_iff_lt_mul hb).2 hk
  have h2 : k/b/s<a := (Nat.div_lt_iff_lt_mul hs).2 h1
  have h3 := DigitArith.lt_join h2 (Nat.mod_lt k hb)
  have h4 := DigitArith.lt_join h3 (Nat.mod_lt (k/b) hs)
  have he : a*b*s=a*s*b := by ring
  simpa only [packAxisIndex,he] using h4
theorem unpackAxisIndex_lt {a s b k : ℕ} (hk : k<a*s*b) :
    unpackAxisIndex s b k<a*s*b := by
  have he : a*s*b=a*b*s := by ring
  rw [he] at hk
  have h := packAxisIndex_lt (a:=a) (s:=b) (b:=s) hk
  simpa only [packAxisIndex,unpackAxisIndex,←he] using h










end
end OAI.PowerSaving.ReelKit
end
section
namespace OAI.PowerSaving.AxisTensor
open ReelKit ReelKit.Zone ReelKit.Reel ReelKit.Stroke Spectral Matrix Finset Binary
noncomputable section
def paddedFourier (n : ℕ) (w : ℂ) : IdxMat :=
  fun i j => if i<n then if j<n then w^(i*j) else 0 else idxOne i j
theorem paddedFourier_apply {n s i : ℕ} (h : n≤s) (hi : i<s) (w : ℂ) (x : Line) :
    idxApply s (paddedFourier n w) x i =
      if i<n then freq n w x i else x i := by
  by_cases h' : i<n
  · simp only [idxApply,paddedFourier,if_pos h',ite_mul,zero_mul]
    exact range_pad n s h _
  · rw [if_neg h']
    unfold idxApply
    simp only [paddedFourier,if_neg h']
    exact idxApply_idxOne x hi
theorem creates_iff_apply {p : Reel} {N : ℕ} {M : IdxMat} :
    Creates p N (frame N M) ↔ ∀ x i, i<N → p.go x i=idxApply N M x i := by
  constructor
  · intro h x i hi
    have E := congrFun (h x) (⟨i,hi⟩ : Fin N)
    simp only [front,frame,Matrix.mulVec,dotProduct] at E
    rw [Fin.sum_univ_eq_sum_range (fun k => M i k*x k) N] at E
    exact E
  · intro h x
    funext i
    have E := h x i.val i.isLt
    simp only [idxApply] at E
    simp only [front,frame,Matrix.mulVec,dotProduct]
    rw [Fin.sum_univ_eq_sum_range (fun k => M i.val k * x k) N]
    exact E
theorem axisKron_apply_join (s : Axes) (X : ℕ→IdxMat) (l : ℕ)
    (x : Line) {a b : ℕ} (hb : b<s l) :
    idxApply (extent s (l+1)) (axisKron s X (l+1)) x (a*s l+b) =
      idxApply (extent s l) (axisKron s X l)
        (fun k => idxApply (s l) (X l) (fun j => x (k*s l+j)) b) a := by
  simp only [idxApply,extent]
  rw [sum_blocks]
  refine sum_congr rfl fun k hk => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  simp only [axisKron,DigitArith.div_join hb,DigitArith.mod_join hb,
    DigitArith.div_join hj',DigitArith.mod_join hj']
  ring
theorem axisKron_one_apply {s : Axes} {X : ℕ→IdxMat} {i : ℕ}
    (hi : i<s 0) (x : Line) :
    idxApply (extent s 1) (axisKron s X 1) x i=idxApply (s 0) (X 0) x i := by
  simp only [extent,one_mul,idxApply]
  refine sum_congr rfl fun j hj => ?_
  simp [axisKron,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (mem_range.mp hj)]





structure BatchAxisData (s n d : ℕ) (r z : ℂ) : Prop where
  size : n≤s
  lower : 2*n≤2^d
  upper : 2^d≤4*s
  div : 16∣s
  root : PrimRoot r (2^d)
  chirp_ne : z≠0
  chirp_root : PrimRoot (z^2) n



theorem creates_of_join {p : Reel} {s : Axes} {X : ℕ→IdxMat} {l : ℕ}
    (H : ∀ x a b, a<extent s l → b<s l → p.go x (a*s l+b) =
      idxApply (extent s l) (axisKron s X l) (fun k => idxApply (s l) (X l) (fun j => x (k*s l+j)) b) a) :
    Creates p (extent s (l+1)) (frame (extent s (l+1)) (axisKron s X (l+1))) := by
  refine creates_iff_apply.mpr fun x i hi => ?_
  have hS : 0 < s l := Nat.pos_of_ne_zero fun h0 => by simp [extent, h0] at hi
  have := H x (i / s l) (i % s l) ((Nat.div_lt_iff_lt_mul hS).2 hi) (Nat.mod_lt i hS)
  rwa [← axisKron_apply_join s X l x (Nat.mod_lt i hS), Nat.div_add_mod'] at this








end
end OAI.PowerSaving.AxisTensor
end

section
namespace OAI.PowerSaving.AxisTensor
open ReelKit Spectral Finset
noncomputable section
def padIndex (r s : Axes) : ℕ→ℕ→ℕ
  | 0,_ => 0
  | l+1,i => padIndex r s l (i/r l)*s l+i%r l
def unpadIndex (r s : Axes) := padIndex s r
def validPad (r s : Axes) : ℕ→ℕ→Prop
  | 0,i => i=0
  | l+1,i => validPad r s l (i/s l) ∧ i%s l<r l
private theorem digits_fit {r s : Axes} {l : ℕ} (h : Splits r l)
    (hle : ∀ i<l,r i≤s i) {i : ℕ} (hi : i<extent r l) : validPad s r l i := by
  induction l generalizing i with
  | zero => exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
  | succ l ih =>
    exact ⟨ih (h.cut (by omega)) (fun j hj => hle j (by omega)) (h.div_lt hi),
      (h.mod_lt i).trans_le (hle l (by omega))⟩
theorem unpadIndex_lt {r s : Axes} {l : ℕ} {i : ℕ}
    (h : validPad r s l i) : unpadIndex r s l i<extent r l := by
  induction l generalizing i with
  | zero => exact Nat.one_pos
  | succ l ih =>
    exact DigitArith.lt_join (ih h.1) h.2
private theorem restore_digits {r s : Axes} {l i : ℕ} (hi : validPad r s l i) :
    padIndex r s l (unpadIndex r s l i) = i := by
  induction l generalizing i with
  | zero => exact hi.symm
  | succ l ih =>
    obtain ⟨outer, digit⟩ := hi
    simp only [padIndex,unpadIndex,DigitArith.div_join digit,DigitArith.mod_join digit]
    have e : padIndex r s l (padIndex s r l (i/s l)) = i/s l := ih outer
    rw [e]
    simpa only [Nat.mul_comm (i/s l) (s l)] using Nat.div_add_mod i (s l)

theorem pad_unpadIndex {r s : Axes} {l : ℕ} (_hle : ∀ i<l,r i≤s i) :
    ∀ i, validPad r s l i → padIndex r s l (unpadIndex r s l i)=i := fun _ => restore_digits
theorem padIndex_lt {r s : Axes} {l : ℕ} (h : Splits r l) (hle : ∀ i<l,r i≤s i) :
    ∀ i<extent r l, padIndex r s l i<extent s l := fun _ hi => unpadIndex_lt (digits_fit h hle hi)
theorem unpad_padIndex {r s : Axes} {l : ℕ} (h : Splits r l) (hle : ∀ i<l,r i≤s i) :
    ∀ i<extent r l, unpadIndex r s l (padIndex r s l i)=i := fun _ hi => restore_digits (digits_fit h hle hi)
theorem padIndex_valid {r s : Axes} {l : ℕ} (h : Splits r l)
    (hle : ∀ i<l,r i≤s i) :
    ∀ i<extent r l,validPad r s l (padIndex r s l i) := by
  induction l with
  | zero => intro i hi; rfl
  | succ l ih =>
    intro i hi
    have hm := h.mod_lt i
    have hs := hm.trans_le (hle l (by omega))
    simp only [padIndex,validPad,DigitArith.div_join hs,DigitArith.mod_join hs]
    exact ⟨ih (h.cut (by omega)) (fun j hj => hle j (by omega)) _ (h.div_lt hi),hm⟩
theorem padIndex_inj {r s : Axes} {l : ℕ} (h : Splits r l)
    (hle : ∀ i<l,r i≤s i) {i j : ℕ} (hi : i<extent r l) (hj : j<extent r l)
    (he : padIndex r s l i=padIndex r s l j) : i=j := by
  rw [←unpad_padIndex h hle i hi,←unpad_padIndex h hle j hj,he]
def padLine (r s : Axes) (l : ℕ) (x : Line) : Line := by
  classical
  exact fun j => if validPad r s l j then x (unpadIndex r s l j) else 0
theorem padLine_at {r s : Axes} {l : ℕ} (h : Splits r l)
    (hle : ∀ i<l,r i≤s i) (x : Line) {i : ℕ} (hi : i<extent r l) :
    padLine r s l x (padIndex r s l i)=x i := by
  simp only [padLine,if_pos (padIndex_valid h hle i hi),unpad_padIndex h hle i hi]
theorem paddedMatrices_restrict {r s : Axes} {l : ℕ} (h : Splits r l)
    (hle : ∀ k<l, r k≤s k) (X Y : ℕ → IdxMat)
    (agree : ∀ k<l, ∀ a<r k, ∀ b<r k, Y k a b = X k a b)
    (x : Line) (i : ℕ) :
    idxApply (extent s l) (axisKron s Y l) (padLine r s l x) (padIndex r s l i) =
      idxApply (extent r l) (axisKron r X l) x i := by
  classical
  have entry (m : ℕ) (hm : m≤l) (a b : ℕ) :
      axisKron s Y m (padIndex r s m a) (padIndex r s m b) = axisKron r X m a b := by
    induction m generalizing a b with
    | zero => rfl
    | succ m ih =>
      have lt := Nat.lt_of_succ_le hm
      have digit (k : ℕ) := Nat.mod_lt k (show 0<r m by have := h m lt; omega)
      have width (k : ℕ) := (digit k).trans_le (hle m lt)
      simp only [axisKron, padIndex, DigitArith.div_join (width _), DigitArith.mod_join (width _),
        ih (by omega), agree m lt _ (digit a) _ (digit b)]
  let src := range (extent r l)
  let embed := padIndex r s l
  have sub : src.image embed ⊆ range (extent s l) :=
    image_subset_iff.mpr fun k hk => mem_range.mpr (padIndex_lt h hle k (mem_range.mp hk))
  unfold idxApply
  rw [← sum_subset sub, sum_image (fun a ha b hb => padIndex_inj h hle (mem_range.mp ha) (mem_range.mp hb))]
  · exact sum_congr rfl fun k hk => by
      rw [entry l le_rfl, padLine_at h hle x (mem_range.mp hk)]
  · intro k hk off
    have invalid : ¬ validPad r s l k := fun vk => off (mem_image.mpr
      ⟨_,mem_range.mpr (unpadIndex_lt vk),pad_unpadIndex hle k vk⟩)
    simp [padLine, invalid]
theorem paddedKron_restrict {r s : Axes} {l : ℕ} (h : Splits r l)
    (hle : ∀ i<l,r i≤s i) (w : Line) (x : Line) {i : ℕ} (hi : i<extent r l) :
    idxApply (extent s l) (axisKron s (fun k => paddedFourier (r k) (w k)) l)
      (padLine r s l x) (padIndex r s l i) =
    idxApply (extent r l) (axisKron r (fun k => powMat (w k)) l) x i :=
  paddedMatrices_restrict h hle _ _ (fun k _ a ha b hb => by simp [paddedFourier, ha, hb, powMat]) x i

end
end OAI.PowerSaving.AxisTensor
end
section
namespace OAI.PowerSaving.AxisTensor
open ReelKit Spectral Finset
noncomputable section
def shiftedAxes (s : Axes) (a : ℕ) : Axes := fun j => s (a+j)
theorem extent_append (s : Axes) (a : ℕ) :
    ∀ b, extent s (a+b)=extent s a*extent (shiftedAxes s a) b
  | 0 => by simp [extent]
  | b+1 => by
    rw [show a+(b+1)=a+b+1 by omega,extent,extent,extent_append s a b]
    simp only [shiftedAxes]
    ring
theorem axisKron_append_join (s : Axes) (X : ℕ→IdxMat) (a : ℕ) :
    ∀ b (i j u v : ℕ),
      u<extent (shiftedAxes s a) b → v<extent (shiftedAxes s a) b →
      axisKron s X (a+b) (i*extent (shiftedAxes s a) b+u) (j*extent (shiftedAxes s a) b+v) =
      axisKron s X a i j *
        axisKron (shiftedAxes s a) (fun k => X (a+k)) b u v := by
  intro b
  induction b with
  | zero =>
    intro i j u v hu hv
    simp only [extent] at hu hv
    have hu' : u=0 := by omega
    have hv' : v=0 := by omega
    simp [hu',hv',extent,axisKron]
  | succ b ih =>
    intro i j u v hu hv
    let p := s (a+b)
    let E := extent (shiftedAxes s a) b
    have hu' : u<E*p := hu
    have hv' : v<E*p := hv
    have hp : 0<p := by
      by_contra H
      have H0 : p=0 := by omega
      rw [H0,mul_zero] at hu'
      omega
    have huq : u/p<E := (Nat.div_lt_iff_lt_mul hp).2 hu'
    have hvq : v/p<E := (Nat.div_lt_iff_lt_mul hp).2 hv'
    have hum := Nat.mod_lt u hp
    have hvm := Nat.mod_lt v hp
    have huv (k w : ℕ) : k*(E*p)+w=(k*E+w/p)*p+w%p := by
      have H := Nat.div_add_mod w p
      calc
        _ = k*(E*p)+(p*(w/p)+w%p) := by rw [H]
        _ = _ := by ring
    rw [show a+(b+1)=a+b+1 by omega]
    simp only [extent,shiftedAxes]
    change axisKron s X (a+b+1) (i*(E*p)+u) (j*(E*p)+v) = _
    rw [huv i u,huv j v]
    simp only [axisKron]
    change axisKron s X (a+b) (((i*E+u/p)*p+u%p)/p)
      (((j*E+v/p)*p+v%p)/p) * X (a+b)
        (((i*E+u/p)*p+u%p)%p) (((j*E+v/p)*p+v%p)%p) = _
    rw [DigitArith.div_join hum,DigitArith.div_join hvm,
      DigitArith.mod_join hum,DigitArith.mod_join hvm,
      ih i j (u/p) (v/p) huq hvq]
    simp only [shiftedAxes,p]
    ring
def groupPrefix (l j : ℕ) := if j<groupCount l then 2*j else l
def groupWidth (l j : ℕ) := groupPrefix l (j+1)-2*j
theorem groupPrefix_zero {l : ℕ} (hl : 2≤l) : groupPrefix l 0=0 := by
  unfold groupPrefix groupCount
  split_ifs <;> omega
theorem groupPrefix_last (l : ℕ) : groupPrefix l (groupCount l)=l := by
  simp [groupPrefix]
theorem groupWidth_two_three {l j : ℕ} (hj : j<groupCount l) :
    groupWidth l j=2 ∨ groupWidth l j=3 := by
  unfold groupWidth groupPrefix groupCount at *
  split_ifs <;> omega
theorem groupPrefix_step {l j : ℕ} (hj : j<groupCount l) :
    groupPrefix l (j+1)=groupPrefix l j+groupWidth l j := by
  have h : 2*j≤groupPrefix l (j+1) := by
    unfold groupPrefix groupCount at *
    split_ifs <;> omega
  unfold groupWidth groupPrefix at *
  split_ifs at * <;> omega
theorem groupPrefix_le (l j : ℕ) : groupPrefix l j≤l := by
  unfold groupPrefix groupCount
  split_ifs <;> omega
def groupedAxes (s : Axes) (l : ℕ) : Axes :=
  fun j => extent (shiftedAxes s (2*j)) (groupWidth l j)
def groupedMatrices (s : Axes) (X : ℕ→IdxMat) (l : ℕ) : ℕ→IdxMat :=
  fun j => axisKron (shiftedAxes s (2*j)) (fun k => X (2*j+k)) (groupWidth l j)
theorem grouped_extent_prefix (s : Axes) {l : ℕ} (hl : 2≤l) :
    ∀ j≤groupCount l,extent (groupedAxes s l) j=extent s (groupPrefix l j) := by
  intro j
  induction j with
  | zero =>
    intro hj
    rw [groupPrefix_zero hl]
    rfl
  | succ j ih =>
    intro hj
    have hj' : j<groupCount l := by omega
    have hP : groupPrefix l j=2*j := if_pos hj'
    rw [extent,ih (by omega),groupPrefix_step hj',hP,extent_append]
    rfl
theorem grouped_extent (s : Axes) {l : ℕ} (hl : 2≤l) :
    extent (groupedAxes s l) (groupCount l)=extent s l := by
  rw [grouped_extent_prefix s hl _ le_rfl,groupPrefix_last]
theorem groupedKron_prefix {s : Axes} {l : ℕ} (hl : 2≤l) (hs : Splits s l) (X : ℕ→IdxMat) :
    ∀ j≤groupCount l,∀ i k : ℕ,
    axisKron (groupedAxes s l) (groupedMatrices s X l) j i k=
      axisKron s X (groupPrefix l j) i k := by
  intro j
  induction j with
  | zero =>
    intro hj i k
    rw [groupPrefix_zero hl]
    rfl
  | succ j ih =>
    intro hj i k
    have hj' : j<groupCount l := by omega
    have hP : groupPrefix l j=2*j := if_pos hj'
    let w := groupedAxes s l j
    have hG : Splits (shiftedAxes s (2*j)) (groupWidth l j) := by
      intro k hk
      have he := groupPrefix_step hj'
      have hL := groupPrefix_le l (j+1)
      rw [hP] at he
      exact hs (2*j+k) (by omega)
    have hwpos : 0<w := hG.extent_pos
    have hi : i%w<w := Nat.mod_lt _ hwpos
    have hk : k%w<w := Nat.mod_lt _ hwpos
    have hI : (i/w)*w+i%w=i := by simpa only [Nat.mul_comm (i/w) w] using Nat.div_add_mod i w
    have hK : (k/w)*w+k%w=k := by simpa only [Nat.mul_comm (k/w) w] using Nat.div_add_mod k w
    rw [axisKron]
    dsimp only
    rw [ih (by omega),hP,groupPrefix_step hj',hP]
    have H := axisKron_append_join s X (2*j) (groupWidth l j) (i/w) (k/w) (i%w) (k%w) hi hk
    rw [show extent (shiftedAxes s (2*j)) (groupWidth l j)=w from rfl,hI,hK] at H
    exact H.symm
theorem groupedKron {s : Axes} {l : ℕ} (hl : 2≤l) (hs : Splits s l) (X : ℕ→IdxMat) (i k : ℕ) :
    axisKron (groupedAxes s l) (groupedMatrices s X l) (groupCount l) i k =
      axisKron s X l i k := by
  rw [groupedKron_prefix hl hs X _ le_rfl,groupPrefix_last]
end
end OAI.PowerSaving.AxisTensor
end
section
namespace OAI.PowerSaving.AxisTensor
open ReelKit ReelKit.Reel Spectral
noncomputable section

def groupDepth (D : ℕ) : ℕ := 3*(8*(24*D+182)+4)

theorem groupIndex_lt {l j k : ℕ} (hj : j<groupCount l) (hk : k<groupWidth l j) :
    2*j+k<l := by
  have H := groupPrefix_step hj
  have H' := groupPrefix_le l (j+1)
  rw [show groupPrefix l j=2*j from if_pos hj] at H
  omega
theorem groupedAxes_splits {s : Axes} {l : ℕ}
    (hs : ∀ i<l,16≤s i) : Splits (groupedAxes s l) (groupCount l) := by
  intro j hj
  have h := extent_lower_pow (shiftedAxes s (2*j)) 16 (groupWidth l j)
    (fun k hk => hs _ (groupIndex_lt hj hk))
  rcases groupWidth_two_three hj with e|e
  · unfold groupedAxes
    rw [e] at h ⊢
    norm_num at h
    omega
  · unfold groupedAxes
    rw [e] at h ⊢
    norm_num at h
    omega



end
end OAI.PowerSaving.AxisTensor
end


end

section
set_option linter.all false

section

namespace OAI
namespace PowerSaving.Modulus
open Finset Real
noncomputable section

def axisBudget (n : ℕ) := Nat.log 2 (2*n)+1

lemma axisBudget_above (n : ℕ) :
    2*n < 2^axisBudget n := Nat.lt_pow_succ_log_self (by norm_num) _

lemma axisBudget_pow (n : ℕ) (hn : 0<n) :
    2^axisBudget n ≤ 4*n := by
  unfold axisBudget; rw [pow_succ]
  have := Nat.pow_log_le_self 2 (show 2*n ≠ 0 by omega); omega

lemma axisBudget_le (n : ℕ) (hn : 0<n) :
    axisBudget n ≤ 4*n := by
  have := axisBudget_pow n hn; have : axisBudget n < 2^axisBudget n := Nat.lt_two_pow_self; omega

def primeSearchBound (k : ℕ) := (16*(k+4))^2

def OddPrime (i : ℕ) := Nat.Prime i ∧ i>2

instance (i) : Decidable (OddPrime i) := inferInstanceAs (Decidable (_ ∧ _))

def selectedCount (select : ℕ → Prop) [DecidablePred select] (p : ℕ) := ((range p).filter select).card

abbrev oddPrimeCount := selectedCount OddPrime

lemma selectedCount_succ (select : ℕ → Prop) [DecidablePred select] (p : ℕ) :
    selectedCount select (p+1) = selectedCount select p + if select p then 1 else 0 := by
  unfold selectedCount; rw [card_filter, card_filter, sum_range_succ]


lemma oddPrime_count_ge (S : ℕ) : S ≤ oddPrimeCount (primeSearchBound S + 1) := by
  by_contra hS
  push Not at hS
  have hB : primeSearchBound S = 2 * (128*(S+4)^2) := by unfold primeSearchBound; ring
  generalize hm : 128*(S+4)^2 = m at hB
  have m4 : 4 ≤ m := by rw [← hm]; have : 1 ≤ (S+4)^2 := Nat.one_le_pow _ _ (by omega); omega
  have hcb : Nat.centralBinom m ≤ (2*m) ^ ((range (2*m+1)).filter Nat.Prime).card := by
    calc Nat.centralBinom m = ∏ p ∈ range (2*m+1), p ^ (Nat.centralBinom m).factorization p :=
          (Nat.prod_pow_factorization_centralBinom m).symm
      _ ≤ ∏ p ∈ range (2*m+1), (if p.Prime then 2*m else 1) :=
          prod_le_prod' fun p _ => by
            split_ifs with hp
            · rw [Nat.centralBinom_eq_two_mul_choose]
              exact Nat.pow_factorization_choose_le (by omega)
            · rw [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero]
      _ = _ := by rw [prod_ite, prod_const, prod_const_one, mul_one]
  have hπ : ((range (2*m+1)).filter Nat.Prime).card ≤ S := by
    have h1 : (range (2*m+1)).filter Nat.Prime ⊆ insert 2 ((range (2*m+1)).filter OddPrime) := by
      intro p hp
      rw [mem_filter] at hp
      rw [mem_insert, mem_filter]
      by_cases h2 : p = 2
      · exact Or.inl h2
      · exact Or.inr ⟨hp.1, hp.2, by have := hp.2.two_le; omega⟩
    have := (card_le_card h1).trans (card_insert_le _ _)
    unfold oddPrimeCount selectedCount at hS; rw [hB] at hS
    omega
  have h5 : (2*m)^(S+1) ≤ 4^m := by
    have hN : 2*m = (16*(S+4))*(16*(S+4)) := by rw [← hm]; ring
    have hNle : 16*(S+4) ≤ 2^(16*(S+4)) := Nat.lt_two_pow_self.le
    calc (2*m)^(S+1) = (16*(S+4))^(2*(S+1)) := by rw [hN, ← sq, ← pow_mul]
      _ ≤ (2^(16*(S+4)))^(2*(S+1)) := Nat.pow_le_pow_left hNle _
      _ = 2^(16*(S+4)*(2*(S+1))) := by rw [← pow_mul]
      _ ≤ 2^((16*(S+4))*(16*(S+4))) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))
      _ = 4^m := by rw [← hN, pow_mul]; norm_num
  have h3 := Nat.four_pow_lt_mul_centralBinom m m4
  have h4 : (2*m) ^ ((range (2*m+1)).filter Nat.Prime).card ≤ (2*m)^S :=
    Nat.pow_le_pow_right (by omega) hπ
  have h6 : m * (2*m)^S ≤ (2*m)^(S+1) := by
    rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have := Nat.mul_le_mul_left m (hcb.trans h4)
  omega

end
end PowerSaving.Modulus
end OAI

namespace OAI
namespace PowerSaving.Modulus
open AxisTensor
noncomputable section

structure PrimeList where
  l : ℕ
  q : Axes
  vol : ℕ

namespace PrimeList

def empty : PrimeList := ⟨0,fun _ => 0,1⟩

def pushQ (x : PrimeList) (p : ℕ) : PrimeList :=
  ⟨x.l+1,fun i => if i=x.l then p else x.q i, x.vol*p⟩

structure Square (x : PrimeList) : Prop where
  agrees : x.vol=extent x.q x.l
  isles : CoprimeAxes x.q x.l

variable {x : PrimeList}

lemma extent_congr {r r' : Axes} {l : ℕ} (h : ∀ i < l, r i = r' i) : extent r l = extent r' l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    show extent r l * r l = extent r' l * r' l
    rw [ih (fun i hi => h i (by omega)), h l (by omega)]

theorem Square.push (h : x.Square) {p : ℕ} (hp : 2 ≤ p) (hc : p.Coprime x.vol) :
    (x.pushQ p).Square := by
  have ec : ∀ j ≤ x.l, extent (x.pushQ p).q j = extent x.q j := fun j hj =>
    extent_congr fun i hi => if_neg (by omega)
  refine ⟨?_, ⟨fun t ht => ?_, fun i hi => ?_⟩⟩
  · show x.vol * p = extent (x.pushQ p).q x.l * (x.pushQ p).q x.l
    rw [ec _ le_rfl, ← h.agrees]; show _ = x.vol * (if x.l = x.l then p else _); rw [if_pos rfl]
  · show 2 ≤ if t = x.l then p else x.q t
    split_ifs with e
    · exact hp
    · exact h.isles.good t (by have : t < x.l + 1 := ht; omega)
  · have hi' : i < x.l + 1 := hi
    rw [ec i (by omega)]
    show (if i = x.l then p else x.q i).Coprime _
    split_ifs with e
    · subst e; rw [← h.agrees]; exact hc
    · exact h.isles.apart i (by omega)

end PrimeList
open PrimeList

def greedyPrimes (N j : ℕ) (select : ℕ → Prop := OddPrime) [DecidablePred select] : PrimeList :=
  match j with
  | 0 => PrimeList.empty
  | p+1 =>
    let x := greedyPrimes N p select
    if select p ∧ x.vol*p ≤ N then x.pushQ p else x

abbrev greedySelected (select : ℕ → Prop) [DecidablePred select] (N j : ℕ) :=
  greedyPrimes N j select

structure GreedyState (N p : ℕ) (x : PrimeList) (select : ℕ → Prop := OddPrime) [DecidablePred select] : Prop where
  square : x.Square
  odd : Odd x.vol
  top : x.vol ≤ N
  pw : 3^x.l ≤ x.vol
  vars : ∀ i<x.l, select (x.q i) ∧ x.q i<p
  more : ∀ q, p≤q → select q → q.Coprime x.vol
  hit : x.l=selectedCount select p ∨ ∃ q<p, select q ∧ N<x.vol*q

lemma greedySelected_state (select : ℕ → Prop) [DecidablePred select]
    (sound : ∀ p, select p → OddPrime p) {N : ℕ} (hN : 1 ≤ N) : ∀ p, GreedyState N p (greedyPrimes N p select) select := by
  intro p; induction p with
  | zero =>
    exact ⟨⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩,
      odd_one, hN, le_rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun q _ _ => q.coprime_one_right,
      .inl (by simp [selectedCount, greedyPrimes, PrimeList.empty])⟩
  | succ p ih =>
    show GreedyState N (p+1) (if select p ∧ (greedyPrimes N p select).vol*p ≤ N then _ else _) select
    generalize greedyPrimes N p select = x at ih
    have hb := selectedCount_succ select p
    split_ifs with hc
    · obtain ⟨hbar, hle⟩ := hc
      have hp3 : 3 ≤ p := (sound p hbar).2
      have hodd : Odd p := (sound p hbar).1.odd_of_ne_two (by omega)
      refine ⟨ih.square.push (by omega) (ih.more p le_rfl hbar), ih.odd.mul hodd, hle, ?_, ?_, ?_, ?_⟩
      · show 3^(x.l+1) ≤ x.vol * p
        rw [pow_succ]; exact Nat.mul_le_mul ih.pw hp3
      · intro i hi
        show select (if i = x.l then p else x.q i) ∧ (if i = x.l then p else x.q i) < p + 1
        split_ifs with e
        · exact ⟨hbar, by omega⟩
        · have := ih.vars i (by have : i < x.l + 1 := hi; omega); exact ⟨this.1, by omega⟩
      · intro q hq hbq
        exact (ih.more q (by omega) hbq).mul_right
          ((Nat.coprime_primes (sound q hbq).1 (sound p hbar).1).mpr (by omega))
      · rw [hb, if_pos hbar]
        rcases ih.hit with e | ⟨q, hq, hbq, hlt⟩
        · left; show x.l + 1 = _; omega
        · exact .inr ⟨q, by omega, hbq, show N < x.vol * p * q from
            lt_of_lt_of_le hlt (by rw [Nat.mul_right_comm]; exact Nat.le_mul_of_pos_right _ (by omega))⟩
    · refine ⟨ih.square, ih.odd, ih.top, ih.pw, fun i hi => ⟨(ih.vars i hi).1,
        by have := (ih.vars i hi).2; omega⟩, fun q hq hbq => ih.more q (by omega) hbq, ?_⟩
      rw [hb]
      rcases ih.hit with e | ⟨q, hq, hbq, hlt⟩
      · by_cases hbar : select p
        · right; exact ⟨p, by omega, hbar, by push Not at hc; exact hc hbar⟩
        · left; rw [if_neg hbar]; omega
      · right; exact ⟨q, by omega, hbq, hlt⟩


def primeSearchLimit (n : ℕ) := primeSearchBound (axisBudget n)


def twoPartFill (N p : ℕ) : ℕ→ℕ
  | 0 => 1
  | k+1 => let q := twoPartFill N p k
           if p*q<N then q*2 else q

lemma twoPartFill_spec {N v : ℕ} (hv : 0 < v) (hvN : v < N) : ∀ k, (∃ c, twoPartFill N v k = 2^c) ∧
    v * twoPartFill N v k < 2*N ∧ (N ≤ v * twoPartFill N v k ∨ twoPartFill N v k = 2^k) ∧
    (1 ≤ k → 2 ≤ twoPartFill N v k) := by
  intro k; induction k with
  | zero => exact ⟨⟨0, rfl⟩, by show v * 1 < 2*N; omega, Or.inr rfl, fun h => absurd h (by omega)⟩
  | succ k ih =>
    obtain ⟨⟨c, hc⟩, h2, h3, h4⟩ := ih
    rw [show twoPartFill N v (k+1) = if v * twoPartFill N v k < N then twoPartFill N v k * 2
      else twoPartFill N v k from rfl]
    have one : 1 ≤ twoPartFill N v k := by rw [hc]; exact Nat.one_le_two_pow
    split_ifs with e
    · refine ⟨⟨c+1, by rw [hc, pow_succ]⟩, by rw [← mul_assoc]; omega, ?_, fun _ => by omega⟩
      rcases h3 with h3 | h3
      · omega
      · right; rw [h3, pow_succ]
    · refine ⟨⟨c, hc⟩, h2, Or.inl (by omega), fun _ => ?_⟩
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp [twoPartFill] at e; omega
      · exact h4 hk


def axisLogBound (n : ℕ) := Nat.log 2 (2*primeSearchLimit n)+2


lemma log_bracket (L : ℕ) : 2*L < 2^(Nat.log 2 (2*L)+2) ∧ (1 ≤ L → 2^(Nat.log 2 (2*L)+2) ≤ 8*L) := by
  have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (2*L)
  rw [pow_add, pow_succ] at *
  exact ⟨by omega, fun hL => by have := Nat.pow_log_le_self 2 (show 2*L ≠ 0 by omega); omega⟩


structure ModulusSpec (n : ℕ) (x : PrimeList) (cap : ℕ := 2^axisLogBound n) : Prop where
  square : x.Square
  lower : 2*n ≤ x.vol
  upper : x.vol < 4*n
  count : x.l ≤ axisBudget n
  sizes : ∀ i<x.l,x.q i≤cap

abbrev AxesSpec (n cap : ℕ) (x : PrimeList) := ModulusSpec n x cap

structure SelectedAxesSpec (select : ℕ → Prop) (n limit cap : ℕ) (x : PrimeList) (fill : ℕ) : Prop where
  axes : AxesSpec n cap (x.pushQ fill)
  prefix_extent : x.vol = extent (x.pushQ fill).q x.l
  prefix_selected : ∀ i < x.l, select ((x.pushQ fill).q i)
  dyadic : ∃ c : ℕ, 0 < c ∧ fill = 2 ^ c
  fill_lt : fill < 2 * limit

theorem selectedAxes_spec (select : ℕ → Prop) [DecidablePred select]
    (sound : ∀ p, select p → OddPrime p) (n limit cap : ℕ) (hn : 0 < n)
    (enough : axisBudget n ≤ selectedCount select (limit + 1)) (bound : 2 * limit ≤ cap) :
    let x := greedySelected select (2*n) (limit+1)
    SelectedAxesSpec select n limit cap x (twoPartFill (2*n) x.vol (axisBudget n)) := by
  let x := greedySelected select (2*n) (limit+1)
  have B : GreedyState (2*n) (limit+1) x select := greedySelected_state select sound (by omega) _
  have hv : 0 < x.vol := B.odd.pos
  have hvN : x.vol < 2*n := B.top.lt_of_ne fun h => by
    obtain ⟨k, hk⟩ := B.odd; omega
  have h2S := axisBudget_above n
  obtain ⟨q, hq, hbq, hlt⟩ : ∃ q < limit + 1, select q ∧ 2*n < x.vol * q := by
    rcases B.hit with e | e
    · have c1 : axisBudget n ≤ x.l := by rw [e]; exact enough
      have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) c1
      have := Nat.pow_le_pow_left (show 2 ≤ 3 by norm_num) (axisBudget n)
      have := B.pw; have := B.top; omega
    · exact e
  obtain ⟨⟨c, hc⟩, f2, f3, f4⟩ := twoPartFill_spec hv hvN (axisBudget n)
  have hS1 : 1 ≤ axisBudget n := by unfold axisBudget; omega
  have ht := f4 hS1
  have rippleLow : 2*n ≤ x.vol * twoPartFill (2*n) x.vol (axisBudget n) := by
    rcases f3 with f3 | f3
    · exact f3
    · show 2*n ≤ x.vol * twoPartFill (2*n) x.vol (axisBudget n)
      rw [f3]; exact Nat.le_of_lt (Nat.lt_of_lt_of_le h2S (Nat.le_mul_of_pos_left _ hv))
  have hodd2 : (twoPartFill (2*n) x.vol (axisBudget n)).Coprime x.vol := by
    show (twoPartFill _ _ _).Coprime _
    rw [hc]; refine .pow_left c ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 fun ⟨j, hj⟩ => ?_)
    obtain ⟨k, hk⟩ := B.odd; omega
  have htq : twoPartFill (2*n) x.vol (axisBudget n) < 2 * q := by
    have : x.vol * twoPartFill (2*n) x.vol (axisBudget n) < x.vol * (2 * q) := by
      show x.vol * twoPartFill (2*n) x.vol (axisBudget n) < _; rw [Nat.mul_left_comm]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hfill := htq.trans_le (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ hq))
  refine ⟨?_, B.square.agrees.trans (extent_congr fun i hi => (if_neg (Nat.ne_of_lt hi)).symm),
    ?_, ⟨c, ?_, hc⟩, hfill⟩
  · refine ⟨B.square.push ht hodd2, rippleLow,
      by show x.vol * twoPartFill (2*n) x.vol (axisBudget n) < 4*n; omega, ?_, ?_⟩
    · show x.l + 1 ≤ axisBudget n
      have h3 : 2^x.l ≤ 3^x.l := Nat.pow_le_pow_left (by norm_num) _
      have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (show 2^x.l ≤ 2*n by have := B.pw; omega)
      unfold axisBudget; exact Nat.add_le_add_right this 1
    · intro i hi
      show (if i = x.l then twoPartFill (2*n) x.vol (axisBudget n) else x.q i) ≤ _
      split_ifs with e
      · exact hfill.le.trans bound
      · have := (B.vars i (by have : i < x.l + 1 := hi; omega)).2
        exact ((Nat.le_of_lt_succ this).trans (Nat.le_mul_of_pos_left _ (by norm_num))).trans bound
  · intro i hi
    simpa only [PrimeList.pushQ, if_neg (Nat.ne_of_lt hi)] using (B.vars i hi).1
  · by_contra! hz
    have : c = 0 := by omega
    simp [this] at hc
    omega

abbrev sieveCount := selectedCount

abbrev greedySieve (P : ℕ → Prop) [DecidablePred P] (N : ℕ) := fun j => greedySelected P N j


lemma greedySieve_l (select : ℕ → Prop) [DecidablePred select] (N : ℕ) : ∀ j, (greedySieve select N j).l ≤ j := by
  intro j; induction j with
  | zero => exact le_rfl
  | succ j ih =>
    simp only [greedySelected, greedyPrimes]; split_ifs
    · exact Nat.succ_le_succ ih
    · exact ih.trans (Nat.le_succ _)


def LargePrime (B p : ℕ) := B ≤ p ∧ OddPrime p

instance (B p : ℕ) : Decidable (LargePrime B p) := inferInstanceAs (Decidable (_ ∧ _))

open Finset

def largePrimeCount (B p : ℕ) := ((range p).filter (LargePrime B)).card

lemma oddPrimeCount_cutoff (B p : ℕ) :
    oddPrimeCount p≤largePrimeCount B p+B := by
  have hs : (range p).filter OddPrime ⊆ (range p).filter (LargePrime B) ∪ range B := by
    intro q hq
    rw [mem_filter] at hq
    rw [mem_union]
    by_cases h : B≤q
    · exact Or.inl (mem_filter.mpr ⟨hq.1,⟨h,hq.2⟩⟩)
    · exact Or.inr (mem_range.mpr (by omega))
  change ((range p).filter OddPrime).card ≤ ((range p).filter (LargePrime B)).card + B
  calc
    _ ≤ ((range p).filter (LargePrime B) ∪ range B).card := card_le_card hs
    _ ≤ _ := by simpa only [card_range] using card_union_le ((range p).filter (LargePrime B)) (range B)
lemma largePrime_count_ge (B S : ℕ) :
    S≤largePrimeCount B (primeSearchBound (B+S)+1) := by
  have h := oddPrime_count_ge (B+S)
  have h' := oddPrimeCount_cutoff B (primeSearchBound (B+S)+1)
  omega

def largePrimeSearchLimit (n : ℕ) := primeSearchBound (axisBudget n + axisBudget n)

abbrev largeGreedyPrimes (B N : ℕ) := greedySelected (LargePrime B) N


def largeOddPart (n : ℕ) := greedySelected (LargePrime (axisBudget n)) (2*n) (largePrimeSearchLimit n+1)


def largeModulusAxes (n : ℕ) := (largeOddPart n).pushQ (twoPartFill (2*n) (largeOddPart n).vol (axisBudget n))

theorem largeModulusAxes_spec (n : ℕ) (hn : 0 < n) :
    SelectedAxesSpec (LargePrime (axisBudget n)) n (largePrimeSearchLimit n) (2 * largePrimeSearchLimit n)
      (largeOddPart n) (twoPartFill (2*n) (largeOddPart n).vol (axisBudget n)) :=
  selectedAxes_spec (LargePrime (axisBudget n)) (fun _ hp => hp.2) n _ _ hn (largePrime_count_ge _ _) le_rfl

def paddedLargeAxes (n c : ℕ) (i : ℕ) :=
  if i < (largeOddPart n).l then (largeModulusAxes n).q i + c else (largeModulusAxes n).q i

theorem paddedLarge_volume_exp (n c : ℕ) (hn : 0 < n) :
    (extent (paddedLargeAxes n c) (largeModulusAxes n).l : ℝ) ≤
      Real.exp (((largeOddPart n).l : ℝ) * c / axisBudget n) * (largeModulusAxes n).vol := by
  let x := largeOddPart n
  let M := largeModulusAxes n
  have cert := largeModulusAxes_spec n hn
  have hB : 0 < axisBudget n := by unfold axisBudget; omega
  have hprefix := AxisTensor.extent_pad_add_bound M.q (axisBudget n) c hB x.l
    (fun i hi => (cert.prefix_selected i hi).1)
  have ep : extent (paddedLargeAxes n c) x.l = extent (fun i => M.q i + c) x.l :=
    extent_congr fun i hi => if_pos hi
  have last : paddedLargeAxes n c x.l = M.q x.l := if_neg (Nat.lt_irrefl _)
  change ((extent (paddedLargeAxes n c) x.l * paddedLargeAxes n c x.l : ℕ) : ℝ) ≤ _
  rw [ep, last, Nat.cast_mul]
  have ev : extent M.q x.l = x.vol := cert.prefix_extent.symm
  rw [ev] at hprefix
  have hv : M.vol = x.vol * M.q x.l := by simp [M, x, largeModulusAxes, PrimeList.pushQ]
  change _ ≤ _ * (M.vol : ℝ)
  rw [hv, Nat.cast_mul, ← mul_assoc, mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right hprefix (by positivity)

theorem chosenModulus_bound (vol ord n : ℕ) (hn : 0<n)
    (hl : 2*n≤vol) (hu : vol<4*n) :
    let k := if 2^ord≤n then 2*n*vol*2^ord else n
    0<k ∧ k<8*n^3 := by
  dsimp only
  split_ifs with h
  · constructor
    · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hn)
        (by omega)) (by positivity)
    · have h2 : 2*n*vol*2^ord ≤ 2*n*vol*n := Nat.mul_le_mul_left _ h
      have h3 := Nat.mul_lt_mul_of_pos_left hu
        (show 0<2*n*n from Nat.mul_pos (by omega) hn)
      refine lt_of_le_of_lt h2 (lt_of_eq_of_lt (Nat.mul_right_comm _ _ _) (h3.trans_eq (by ring)))
  · exact ⟨hn, by have := Nat.le_self_pow (show 3 ≠ 0 by norm_num) n; omega⟩


def largeAxisLogBound (n : ℕ) := Nat.log 2 (2*largePrimeSearchLimit n)+2
lemma largeLimit_pos (n : ℕ) : 1 ≤ largePrimeSearchLimit n := by
  unfold largePrimeSearchLimit primeSearchBound; show 0 < _; positivity
lemma largeAxisLogBound_pow (n : ℕ) : 2^largeAxisLogBound n ≤ 8*largePrimeSearchLimit n :=
  (log_bracket _).2 (largeLimit_pos n)
lemma largeLimit_lt (n : ℕ) : 2 * largePrimeSearchLimit n < 2^largeAxisLogBound n := (log_bracket _).1

def padSixteen (a : ℕ) := 16*((a+15)/16)
theorem padSixteen_spec (a : ℕ) :
    a≤padSixteen a ∧ padSixteen a≤a+15 ∧ 16∣padSixteen a := by
  have h := Nat.div_add_mod (a+15) 16
  have hr := Nat.mod_lt (a+15) (by decide : 0<16)
  exact ⟨by unfold padSixteen; omega,by unfold padSixteen; omega,⟨_,rfl⟩⟩
def paddedBatchAxes (n : ℕ) : Axes := fun i => padSixteen ((largeModulusAxes n).q i)
theorem paddedBatchAxis_spec (n : ℕ) (hn : 0<n) {i : ℕ}
    (hi : i<(largeModulusAxes n).l) :
    (largeModulusAxes n).q i≤paddedBatchAxes n i ∧
    16≤paddedBatchAxes n i ∧ 16∣paddedBatchAxes n i ∧
    paddedBatchAxes n i≤2^largeAxisLogBound n+15 := by
  have h := (largeModulusAxes_spec n hn).axes
  have hp := padSixteen_spec ((largeModulusAxes n).q i)
  have hg : 2 ≤ (largeModulusAxes n).q i := h.square.isles.good i hi
  unfold paddedBatchAxes
  refine ⟨hp.1,?_,hp.2.2,hp.2.1.trans (Nat.add_le_add_right ((h.sizes i hi).trans (largeLimit_lt n).le) _)⟩
  obtain ⟨k,hk⟩ := hp.2.2
  omega
theorem paddedBatch_volume_exp (n : ℕ) (hn : 0<n) :
    (extent (paddedBatchAxes n) (largeModulusAxes n).l : ℝ) ≤
      36*Real.exp (((largeOddPart n).l : ℝ) * 15 / axisBudget n)*n := by
  let l := (largeOddPart n).l
  let q := (largeModulusAxes n).q
  have prefixBound : extent (paddedBatchAxes n) l ≤ extent (paddedLargeAxes n 15) l :=
    extent_mono_axes l fun i hi => by
      change padSixteen (q i) ≤ (if i < l then q i + 15 else q i)
      rw [if_pos hi]
      exact (padSixteen_spec (q i)).2.1
  have good : 2 ≤ q l := (largeModulusAxes_spec n hn).axes.square.isles.good l (Nat.lt_succ_self _)
  have last : paddedBatchAxes n l ≤ 9 * paddedLargeAxes n 15 l := by
    change padSixteen (q l) ≤ 9 * (if l < l then q l + 15 else q l)
    rw [if_neg (Nat.lt_irrefl _)]
    have := (padSixteen_spec (q l)).2.1
    omega
  have scale : extent (paddedBatchAxes n) (l+1) ≤ 9 * extent (paddedLargeAxes n 15) (l+1) := by
    simpa only [extent, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul prefixBound last
  have cap : ((largeModulusAxes n).vol : ℝ) ≤ 4*n := by
    exact_mod_cast (largeModulusAxes_spec n hn).axes.upper.le
  calc
    _ ≤ 9 * (extent (paddedLargeAxes n 15) (largeModulusAxes n).l : ℝ) := by exact_mod_cast scale
    _ ≤ 9 * (Real.exp (((largeOddPart n).l : ℝ) * 15 / axisBudget n) * (largeModulusAxes n).vol) := by
      have h := paddedLarge_volume_exp n 15 hn
      push_cast at h ⊢
      linarith
    _ ≤ 9 * (Real.exp (((largeOddPart n).l : ℝ) * 15 / axisBudget n) * (4*n)) := by gcongr
    _ = _ := by ring

theorem paddedBatch_volume (n : ℕ) (hn : 0<n) :
    (extent (paddedBatchAxes n) (largeModulusAxes n).l : ℝ) ≤ 36*Real.exp 15*n := by
  refine (paddedBatch_volume_exp n hn).trans ?_
  have hlen : (largeOddPart n).l + 1 ≤ axisBudget n := (largeModulusAxes_spec n hn).axes.count
  have hB : (0:ℝ) < axisBudget n := by exact_mod_cast (show 0 < axisBudget n by omega)
  have hl : ((largeOddPart n).l : ℝ) ≤ axisBudget n := by exact_mod_cast (show _ ≤ _ by omega)
  have he : Real.exp (((largeOddPart n).l : ℝ) * 15 / axisBudget n) ≤ Real.exp 15 := by
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ hB]; nlinarith
  gcongr

abbrev LargeModulusSpec (n : ℕ) (x : PrimeList) := ModulusSpec n x (2^largeAxisLogBound n)

theorem largeAxes_logSpec (n : ℕ) (hn : 0 < n) : LargeModulusSpec n (largeModulusAxes n) := by
  let cert := (largeModulusAxes_spec n hn).axes
  exact ⟨cert.square, cert.lower, cert.upper, cert.count, fun i hi =>
    (cert.sizes i hi).trans (largeLimit_lt n).le⟩


def batchOrder (n : ℕ) : ℕ := largeAxisLogBound n+2
def IsBatchLargeLen (n : ℕ) : Prop := 2^batchOrder n≤n
instance (n : ℕ) : Decidable (IsBatchLargeLen n) := inferInstanceAs (Decidable (_≤_))
def batchLargeWorkModulus (n : ℕ) : ℕ :=
  (2*n)*(largeModulusAxes n).vol*2^batchOrder n
def batchWorkModulus (n : ℕ) : ℕ :=
  if IsBatchLargeLen n then batchLargeWorkModulus n else n

theorem batchWorkModulus_bound (n : ℕ) (hn : 0<n) :
    0<batchWorkModulus n ∧ batchWorkModulus n<8*n^3 :=
  chosenModulus_bound _ _ n hn (largeModulusAxes_spec n hn).axes.lower (largeModulusAxes_spec n hn).axes.upper

theorem batch_eta_dvd (n : ℕ) : 2*n∣batchLargeWorkModulus n :=
  ⟨(largeModulusAxes n).vol*2^batchOrder n,by unfold batchLargeWorkModulus; ring⟩
theorem batch_twoVol_dvd (n : ℕ) : 2*(largeModulusAxes n).vol∣batchLargeWorkModulus n :=
  ⟨n*2^batchOrder n,by unfold batchLargeWorkModulus; ring⟩
theorem batch_twoPow_dvd (n : ℕ) (j : ℕ) (hj : j≤batchOrder n) :
    2^j∣batchLargeWorkModulus n :=
  (pow_dvd_pow 2 hj).trans (dvd_mul_left _ _)

end
end PowerSaving.Modulus
end OAI

namespace OAI.PowerSaving.RAM.Bench
open Ty Modulus AxisTensor Finset
noncomputable section
universe U V
variable {ι : Type U} {κ : Type V} {m : Bool} {b : Bench m ι} {q : Bench m κ}
  {N k S : ι→ℕ}

def primeListTy := p (p w w) (a w)

def primeListT (x : PrimeList) : T primeListTy := ((x.l,x.vol),Tape.tab x.l x.q)

lemma primeListT_l (x : PrimeList) : (primeListT x).1.1 = x.l := rfl

lemma primeListT_vol (x : PrimeList) : (primeListT x).1.2 = x.vol := rfl

structure PrimeListIn (b : Bench m ι) (S : ι→ℕ) (x : ι→PrimeList) : Prop where
  tape : b.PolyMoves S primeListTy fun i => primeListT (x i)
  countB : Small b.size fun i => (x i).l
  volume : Small b.size fun i => (x i).vol
  countS : Small S fun i => (x i).l

namespace PrimeListIn
variable {x : ι→PrimeList}

lemma dimL (h : b.PrimeListIn S x) : b.WordIn S fun i => (x i).l := ⟨h.tape.fst.fst, h.countB⟩

lemma volL (h : b.PrimeListIn S x) : b.WordIn S fun i => (x i).vol := ⟨h.tape.fst.snd, h.volume⟩

lemma dataL (h : b.PrimeListIn S x) :
    b.PolyMoves S (a w) fun i => Tape.tab (x i).l (x i).q := h.tape.snd

end PrimeListIn

lemma oddPrime_word {c : Bench m ι} {S' r : ι → ℕ} (hr : c.WordIn S' r) (hs : Small S' r) :
    c.WordIn S' fun i => if OddPrime (r i) then 1 else 0 := by
  let cnt : ι → ℕ → ℕ := fun i j => ∑ d ∈ range j,
    (if 1 < d then 1 else 0) * (if r i % d < 1 then 1 else 0)
  have cle : ∀ i j, cnt i j ≤ j := fun i j =>
    (sum_le_sum (g := fun _ => 1) fun d _ => by split_ifs <;> simp).trans (by simp)
  have I := FreeReads.climbs (t := w) c r cnt
  have hj := climbIndex (t := w) hr cnt
  have tok : (c.climbs r w cnt).WordIn (fun d => S' d.i) fun d => cnt d.i d.j :=
    ⟨PolyMoves.token (t := w) c r S' cnt, (hr.small.reindex During.i).mono fun d => (cle _ _).trans d.hj.le⟩
  have step := tok.add ((WordIn.cmp (WordIn.wc 1) hj).mul
    (WordIn.cmp ((hr.transfer I).residue hj) (WordIn.wc 1)))
  have cG : c.WordIn S' fun i => cnt i (r i) :=
    ⟨loopPoly (t := w) hr hs cnt ((PolyCan.wc 0).congr fun i => by simp [cnt])
      (step.dry.congr fun d => by simp only [cnt, sum_range_succ]),
     hr.small.mono fun i => cle _ _⟩
  refine ((WordIn.cmp (WordIn.wc 2) hr).mul (WordIn.cmp cG (WordIn.wc 1))).congr fun i => ?_
  have key : cnt i (r i) = 0 ↔ ∀ d < r i, ¬ (1 < d ∧ r i % d = 0) := by
    simp only [cnt]; rw [sum_eq_zero_iff]
    constructor
    · intro hz d hd hh
      have := hz d (mem_range.2 hd); simp [hh.1, hh.2] at this
    · intro hz d hd
      have := hz d (mem_range.1 hd)
      by_cases h1 : 1 < d
      · rw [if_pos h1, if_neg (fun h3 => this ⟨h1, by omega⟩), mul_zero]
      · rw [if_neg h1, zero_mul]
  by_cases h2 : 2 < r i
  · rw [if_pos h2, one_mul]
    have e : OddPrime (r i) ↔ cnt i (r i) < 1 := by
      rw [Nat.lt_one_iff, key]
      constructor
      · rintro ⟨hp, -⟩ d hd ⟨h1, h3⟩
        exact (Nat.prime_def_lt'.1 hp).2 d h1 hd (Nat.dvd_of_mod_eq_zero h3)
      · intro hz
        exact ⟨Nat.prime_def_lt'.2 ⟨by omega, fun d h1 hd hdv =>
          hz d hd ⟨h1, Nat.mod_eq_zero_of_dvd hdv⟩⟩, h2⟩
    by_cases hb : OddPrime (r i)
    · rw [if_pos hb, if_pos (e.1 hb)]
    · rw [if_neg hb, if_neg (fun h => hb (e.2 h))]
  · rw [if_neg h2, zero_mul, if_neg (fun hb : OddPrime (r i) => h2 hb.2)]

lemma pushQ_moves {c : Bench m ι} {S' : ι → ℕ} {x : ι → PrimeList} {r : ι → ℕ}
    (hx : c.PolyMoves S' primeListTy fun i => primeListT (x i)) (hl : c.WordIn S' fun i => (x i).l)
    (hlS : Small S' fun i => (x i).l) (hv : c.WordIn S' fun i => (x i).vol) (hr : c.WordIn S' r) :
    c.PolyMoves S' primeListTy fun i => primeListT ((x i).pushQ (r i)) := by
  have l1 : c.WordIn S' fun i => (x i).l + 1 := hl.add (WordIn.wc 1)
  have arr : c.PolyMoves S' (a w) fun i =>
      Tape.tab ((x i).l + 1) (fun j => if j = (x i).l then r i else (x i).q j) := by
    refine tabPoly l1 (hlS.add (Small.const _ 1)) _ ?_
    have I := FreeReads.scan c (fun i => (x i).l + 1)
    have hj := scanIndex l1
    have f := WordIn.cmp hj (hl.transfer I)
    have tp := (PolyMoves.transfer hx.snd I).look hj.dry
    refine (PolyCan.branch f.dry (hr.transfer I).dry tp).congr fun d => ?_
    have hd := d.hj
    by_cases e : d.j = (x d.i).l
    · simp [e]
    · have : d.j < (x d.i).l := by omega
      simp [e, this, primeListT, Tape.look_tab]
  exact ((l1.dry.pair (hv.mul hr).dry).pair arr).congr fun i => rfl

lemma greedySelected_le (select : ℕ → Prop) [DecidablePred select] (N : ℕ) :
    ∀ j, (greedyPrimes N j select).l ≤ j := greedySieve_l select N


lemma largePrime_word {c : Bench m ι} {S' B p : ι→ℕ}
    (hB : c.WordIn S' B) (hp : c.WordIn S' p) (hs : Small S' p) :
    c.WordIn S' fun i => if LargePrime (B i) (p i) then 1 else 0 := by
  refine (((WordIn.wc 1).sub (hp.cmp hB)).mul (oddPrime_word hp hs)).congr fun i => ?_
  by_cases h : p i < B i
  · simp [LargePrime,h,Nat.not_le.mpr h]
  · have h' : B i≤p i := Nat.le_of_not_gt h
    simp [LargePrime,h,h']


structure LenCtx (b : Bench m ι) (S n : ι→ℕ) : Prop where
  num : b.FreeWord n
  budgetFree : b.FreeWord S
  budget_eq : ∀ i, axisBudget (n i)=S i
  pos : ∀ i, 0<n i

namespace LenCtx
variable {n : ι→ℕ} {f : ι→κ}

lemma transfer {S n : κ→ℕ} (h : q.LenCtx S n) (g : b.FreeReads q f) :
    b.LenCtx (fun i => S (f i)) fun i => n (f i) :=
  ⟨h.num.transfer g, h.budgetFree.transfer g, fun _ => h.budget_eq _, fun _ => h.pos _⟩

lemma budgetPow_small (h : b.LenCtx S n) : Small b.size fun i => 2^S i :=
  (h.num.small.mul (Small.const _ 4)).mono fun i => by
    rw [← h.budget_eq]; have := axisBudget_pow (n i) (h.pos i); omega


lemma sieveAxesWithin (h : b.LenCtx S n) {P : ι → ℕ → Prop}
    [∀ i, DecidablePred (P i)] (J : ι → ℕ)
    (hP : ∀ i q, P i q → OddPrime q)
    (hJ : b.WordIn S J) (hJS : Small S fun i => J i + 1)
    (hcount : ∀ i, axisBudget (n i) ≤ sieveCount (P i) (J i + 1))
    (hselect : (b.climbs (fun i => J i + 1) primeListTy
      (fun i j => primeListT (greedySieve (P i) (2 * n i) j))).WordIn
        (fun d => S d.i) (fun d => if P d.i d.j then 1 else 0)) :
    b.PrimeListIn S fun i =>
      (greedySieve (P i) (2 * n i) (J i + 1)).pushQ
        (twoPartFill (2 * n i) (greedySieve (P i) (2 * n i) (J i + 1)).vol
          (axisBudget (n i))) := by
  let X := fun i => greedySelected (P i) (2*n i) (J i+1)
  let Y := fun i => twoPartFill (2*n i) (X i).vol (axisBudget (n i))
  have NG : b.WordIn S fun i => 2 * n i := (WordIn.wc 2).mul (h.num.grain S)
  set L : ι → ℕ := fun i => J i + 1
  have LG : b.WordIn S L := hJ.add (WordIn.wc 1)
  have LS : Small S L := hJS
  have topv : ∀ i j, (greedySelected (P i) (2 * n i) j).vol ≤ 2 * n i := fun i j =>
    (greedySelected_state (P i) (hP i) (by have := h.pos i; omega) j).top
  let gx : ι → ℕ → T primeListTy := fun i j => primeListT (greedySelected (P i) (2 * n i) j)
  have odd : b.PolyMoves S primeListTy fun i => primeListT (X i) := by
    refine loopPoly LG LS gx ((((PolyCan.wc 0).pair (PolyCan.wc 1)).pair (tabPoly (t := w) (WordIn.wc 0) (Small.const S 0)
      (fun (_ : ι) (_ : ℕ) => (0:ℕ)) (PolyCan.wc 0))).congr fun i => rfl) ?_
    have st := PolyMoves.token b L S gx
    have jG := climbIndex LG gx
    have jS : Small (fun d : During L => S d.i) During.j := (LS.reindex During.i).mono fun d => d.hj.le
    have vG : (b.climbs L primeListTy gx).WordIn (fun d => S d.i) fun d => (greedySelected (P d.i) (2 * n d.i) d.j).vol :=
      ⟨st.fst.snd.congr fun d => primeListT_vol _, (NG.small.reindex During.i).mono fun d => topv _ _⟩
    refine (PolyCan.branch (hselect.mul (WordIn.cmp (vG.mul jG) ((NG.transfer (FreeReads.climbs b L gx)).add
      (WordIn.wc 1)))).dry st (pushQ_moves st ⟨st.fst.fst, ((LS.trans h.budgetFree.small).reindex During.i).mono
      fun d => (greedySelected_le _ _ _).trans d.hj.le⟩ (jS.mono fun d => greedySelected_le _ _ _) vG jG)).congr fun d => ?_
    show _ = primeListT (if P d.i d.j ∧ (greedySelected (P d.i) (2 * n d.i) d.j).vol * d.j ≤ 2 * n d.i then _ else _)
    by_cases hb1 : P d.i d.j
    · by_cases hb : (greedySelected (P d.i) (2 * n d.i) d.j).vol * d.j ≤ 2 * n d.i
      · rw [if_pos (And.intro hb1 hb), if_neg (by simp [hb1]; omega)]
      · rw [if_neg (not_and_of_not_right _ hb), if_pos (by simp [hb1]; omega)] <;> rfl
    · rw [if_neg (not_and_of_not_left _ hb1), if_pos (by simp [hb1])] <;> rfl
  have spec := fun i => (selectedAxes_spec (P i) (hP i) (n i) _ _
    (h.pos i) (hcount i) le_rfl).axes
  have ol : ∀ i, (X i).l < S i := fun i => h.budget_eq i ▸ (spec i).count
  have ovG : b.WordIn S fun i => (X i).vol :=
    ⟨odd.fst.snd.congr fun i => primeListT_vol _, NG.small.mono fun i => topv i _⟩
  let tx : ι → ℕ → ℕ := fun i k => twoPartFill (2 * n i) (X i).vol k
  have tle : ∀ i k, twoPartFill (2 * n i) (X i).vol k ≤ 2^k := fun i k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      show (if _ then _ else _) ≤ _; rw [pow_succ]; split_ifs
      · exact Nat.mul_le_mul_right 2 ih
      · omega
  have twoG : b.WordIn S fun i => Y i := by
    refine ⟨(loopPoly (t := w) (h.budgetFree.grain S) (Small.self S) tx (PolyCan.wc 1) ?_).congr fun i => by
        show twoPartFill _ _ (S i) = twoPartFill _ _ (axisBudget (n i)); rw [h.budget_eq],
      h.budgetPow_small.mono fun i => h.budget_eq i ▸ tle i _⟩
    have tok : (b.climbs S w tx).WordIn (fun d => S d.i) fun d => tx d.i d.j :=
      ⟨PolyMoves.token (t := w) b S S tx, (h.budgetPow_small.reindex During.i).mono fun d =>
        (tle _ _).trans (Nat.pow_le_pow_right (by norm_num) d.hj.le)⟩
    have I := FreeReads.climbs (t := w) b S tx
    refine (PolyCan.branch (WordIn.cmp ((ovG.transfer I).mul tok) (NG.transfer I)).dry tok.dry
      (tok.mul (WordIn.wc 2)).dry).congr fun d => ?_
    show _ = if (X d.i).vol * tx d.i d.j < 2 * n d.i then tx d.i d.j * 2 else tx d.i d.j
    by_cases e : (X d.i).vol * tx d.i d.j < 2 * n d.i <;> simp [e]
  have tp : b.PolyMoves S primeListTy fun i => primeListT ((X i).pushQ (Y i)) :=
    pushQ_moves odd ⟨odd.fst.fst.congr fun i => primeListT_l _, h.budgetFree.small.mono fun i => (ol i).le⟩
      ((Small.self S).mono fun i => (ol i).le) ovG twoG
  refine ⟨tp, h.budgetFree.small.mono fun i => h.budget_eq i ▸ (spec i).count,
    (h.num.small.mul (Small.const _ 4)).mono fun i => (spec i).upper.le.trans_eq (Nat.mul_comm 4 _),
    (Small.self S).mono fun i => h.budget_eq i ▸ (spec i).count⟩

lemma sieveAxes_in (h : b.LenCtx S n) {P : ι → ℕ → Prop}
    [∀ i, DecidablePred (P i)] (J E : ι → ℕ)
    (hP : ∀ i q, P i q → OddPrime q)
    (hJ : b.WordIn S J) (hJS : Small S fun i => J i + 1)
    (hcount : ∀ i, axisBudget (n i) ≤ sieveCount (P i) (J i + 1))
    (hcut : ∀ i, 2 * J i < 2 ^ E i)
    (hselect : (b.climbs (fun i => J i + 1) primeListTy
      (fun i j => primeListT (greedySieve (P i) (2 * n i) j))).WordIn
        (fun d => S d.i) (fun d => if P d.i d.j then 1 else 0)) :
    b.PrimeListIn S fun i =>
      (greedySieve (P i) (2 * n i) (J i + 1)).pushQ
        (twoPartFill (2 * n i) (greedySieve (P i) (2 * n i) (J i + 1)).vol
          (axisBudget (n i))) :=
  h.sieveAxesWithin J hP hJ hJS hcount hselect


lemma batchLimitS (h : b.LenCtx S n) : Small S fun i => largePrimeSearchLimit (n i)+1 :=
  ((((Small.const S 16).mul (((Small.self S).add (Small.self S)).add (Small.const S 4))).pow 2).add
    (Small.const S 1)).mono fun i => by
    unfold largePrimeSearchLimit primeSearchBound
    rw [h.budget_eq]
lemma batchLimitG (h : b.LenCtx S n) : b.WordIn S fun i => largePrimeSearchLimit (n i) := by
  have sG := h.budgetFree.grain S
  let x := ((WordIn.wc 16).mul ((sG.add sG).add (.wc 4)))
  refine (x.mul x).congr fun i => ?_
  dsimp [x,largePrimeSearchLimit,primeSearchBound]
  rw [h.budget_eq]
  ring
lemma batchPowOrderS (h : b.LenCtx S n) : Small S fun i => 2^batchOrder (n i) :=
  ((Small.const S 32).mul ((h.batchLimitS).mono fun i => Nat.le_succ _)).mono fun i => by
    have H := largeAxisLogBound_pow (n i)
    unfold batchOrder
    rw [pow_add]
    norm_num
    omega
lemma batchOrderS (h : b.LenCtx S n) : Small S fun i => batchOrder (n i) :=
  h.batchPowOrderS.mono fun i => Nat.lt_two_pow_self.le
lemma batchOrderG (h : b.LenCtx S n) : b.WordIn S fun i => batchOrder (n i) :=
  ((((WordIn.wc 2).mul h.batchLimitG).logtwo
    (((h.batchLimitS).mono fun i => Nat.le_succ _).mul (Small.const S 2) |>.mono fun i =>
      (mul_comm _ _).le)).add (.wc 2)).add (.wc 2)
lemma batchPowOrderG (h : b.LenCtx S n) : b.WordIn S fun i => 2^batchOrder (n i) :=
  WordIn.twoPow h.batchOrderG h.batchOrderS (h.batchPowOrderS.trans h.budgetFree.small)

lemma largeModulusAxes_in (h : b.LenCtx S n) : b.PrimeListIn S fun i => largeModulusAxes (n i) := by
  let J : ι → ℕ := fun i => largePrimeSearchLimit (n i)
  let L : ι → ℕ := fun i => J i + 1
  let gx : ι → ℕ → T primeListTy := fun i j =>
    primeListT (largeGreedyPrimes (axisBudget (n i)) (2 * n i) j)
  have LG : b.WordIn S L := h.batchLimitG.add (WordIn.wc 1)
  have LS : Small S L := h.batchLimitS
  have jG := climbIndex LG gx
  have jS : Small (fun d : During L => S d.i) During.j :=
    (LS.reindex During.i).mono fun d => d.hj.le
  have hB : (b.climbs L primeListTy gx).WordIn
      (fun d => S d.i) (fun d => axisBudget (n d.i)) := by
    exact (((h.budgetFree.grain S).transfer (FreeReads.climbs b L gx)).congr
      fun d => (h.budget_eq d.i).symm)
  have hselect := largePrime_word hB jG jS
  exact h.sieveAxes_in (P := fun i q => LargePrime (axisBudget (n i)) q)
    J (fun i => largeAxisLogBound (n i)) (fun i q hp => hp.2)
    h.batchLimitG h.batchLimitS
    (fun i => largePrime_count_ge (axisBudget (n i)) (axisBudget (n i)))
    (fun i => largeLimit_lt (n i)) hselect

private lemma thresholdWord {t : ι → ℕ} (h : b.LenCtx S n) (ht : b.WordIn S t) :
    b.WordIn S fun i => if t i ≤ n i then 0 else 1 :=
  ((h.num.grain S).cmp ht).congr fun i => by split <;> rename_i c <;> simp_all


lemma batchLargeLen_word (h : b.LenCtx S n) :
    b.WordIn S fun i => if IsBatchLargeLen (n i) then 0 else 1 :=
  h.thresholdWord h.batchPowOrderG

lemma chosenModulus_word {v t : ι → ℕ} (h : b.LenCtx S n) (vol : b.WordIn S v) (ht : b.WordIn S t) :
    b.WordIn S fun i => if t i ≤ n i then 2*n i*v i*t i else n i := by
  have len := h.num.grain S
  have big := (((WordIn.wc 2).mul len).mul vol).mul ht
  refine ⟨(PolyCan.branch (h.thresholdWord ht).dry big.dry len.dry).congr fun i => ?_,
    (big.small.max len.small).mono fun i => ?_⟩
  · by_cases c : t i ≤ n i <;> simp [c]
  · split <;> simp


lemma batchWorkModulus_grain (h : b.LenCtx S n) :
    b.WordIn S fun i => batchWorkModulus (n i) :=
  h.chosenModulus_word h.largeModulusAxes_in.volL h.batchPowOrderG

end LenCtx

lemma FreeWord.axisBudget_moves (h : b.FreeWord N) (g : ∀ i, 0<N i) :
    b.Moves N w (fun i => axisBudget (N i)) ∧
    (b.extend w (fun i => axisBudget (N i))).LenCtx (fun i => axisBudget (N i)) N := by
  have hs : Small b.size fun i => axisBudget (N i) :=
    (h.small.mul (Small.const _ 4)).mono fun i => by have := axisBudget_le (N i) (g i); omega
  have h2 : b.FreeWord fun i => 2 * N i := (WordIn.wc 2).mul h
  have lm : b.Moves N w fun i => Nat.log 2 (2 * N i) :=
    (FreeWord.logM h2).weaken ⟨2, fun i => show 2 * N i + 1 ≤ 2 * (N i + 1) by omega⟩
  have mv : b.Moves N w fun i => axisBudget (N i) :=
    Can.wadd lm (Can.wc 1) hs
  refine ⟨mv, ⟨h.transfer (FreeReads.extend b _), ⟨(newestMoves b _).toPoly _, hs⟩, fun _ => rfl, g⟩⟩


lemma FreeWord.batchWorkModulus_moves {N : ι→ℕ} (h : b.FreeWord N) (g : ∀ i,0<N i) :
    ∃ d : ℕ,b.Moves (fun i => N i+(axisBudget (N i)+2)^d) w fun i => batchWorkModulus (N i) := by
  obtain ⟨mv,ctx⟩ := h.axisBudget_moves g
  obtain ⟨d,hd⟩ := ctx.batchWorkModulus_grain.dry
  exact ⟨d,Can.bind (mv.weaken (Dom.of_le fun i => Nat.le_add_right _ _))
    (Can.mono hd fun i => Nat.le_add_left _ _)⟩

end
end OAI.PowerSaving.RAM.Bench
end

namespace OAI.PowerSaving.Modulus
open AxisTensor Spectral ReelKit
noncomputable section
def batchDepths (n : ℕ) : Axes := fun i => axisBudget ((largeModulusAxes n).q i)
def batchRoots (n : ℕ) : Line := fun i => root (2^batchDepths n i)
def batchChirps (n : ℕ) (ret : Bool) : Line := fun i =>
  axisRoot (signedRoot ret (2*(largeModulusAxes n).vol))
    (largeModulusAxes n).vol ((largeModulusAxes n).q i)
theorem batchChirps_sq (n : ℕ) (hn : 0<n) (ret : Bool) (i : ℕ) :
    (batchChirps n ret i)^2=
      axisRoot (signedRoot ret (largeModulusAxes n).vol) (largeModulusAxes n).vol ((largeModulusAxes n).q i) := by
  have hp : 0<(largeModulusAxes n).vol := by have := (largeAxes_logSpec n hn).lower; omega
  unfold batchChirps axisRoot
  rw [←pow_mul,Nat.mul_comm _ 2,pow_mul,signedRoot_sq _ hp ret]
theorem batchDepths_bound (n : ℕ) (hn : 0<n) {i : ℕ}
    (hi : i<(largeModulusAxes n).l) :
    batchDepths n i≤largeAxisLogBound n+2 := by
  have H := (largeAxes_logSpec n hn).sizes i hi
  have he : 2*(largeModulusAxes n).q i≤2^(largeAxisLogBound n+1) := by
    rw [pow_succ]
    omega
  have h := Nat.log_mono_right (b:=2) he
  rw [Nat.log_pow (by decide : 1<2)] at h
  unfold batchDepths axisBudget
  omega
theorem actualBatchAxisData (n : ℕ) (hn : 0<n) (ret : Bool) {i : ℕ}
    (hi : i<(largeModulusAxes n).l) :
    BatchAxisData (paddedBatchAxes n i) ((largeModulusAxes n).q i)
      (batchDepths n i) (batchRoots n i) (batchChirps n ret i) := by
  have H := largeAxes_logSpec n hn
  have hp := paddedBatchAxis_spec n hn hi
  have hN : 0<(largeModulusAxes n).vol := by have := H.lower; omega
  have hi' : 0<(largeModulusAxes n).q i := by have := H.square.isles.good i hi; omega
  have hz : PrimRoot (signedRoot ret (extent (largeModulusAxes n).q (largeModulusAxes n).l))
      (extent (largeModulusAxes n).q (largeModulusAxes n).l) :=
    primitive_pr _ (H.square.agrees ▸ hN) ret
  have hR := axisRoot_primitive H.square.isles hz i hi
  rw [←H.square.agrees,←batchChirps_sq n hn ret i] at hR
  refine ⟨hp.1,(axisBudget_above _).le,
    (axisBudget_pow _ hi').trans (Nat.mul_le_mul_left 4 hp.1),hp.2.2.1,
    root_primitive _ (by positivity),?_,hR⟩
  intro h0
  have hne := hR.ne_zero hi'.ne'
  rw [h0,zero_pow (by decide : 2≠0)] at hne
  exact hne rfl
theorem largeModulusAxes_two (n : ℕ) (hn : 0<n)
    (hlarge : 2^largeAxisLogBound n≤n) : 2≤(largeModulusAxes n).l := by
  have H := largeAxes_logSpec n hn
  by_contra h
  have hpos : 0<(largeModulusAxes n).l := by
    simp only [largeModulusAxes,PrimeList.pushQ]
    omega
  have h1 : (largeModulusAxes n).l=1 := by omega
  have hV := H.square.agrees
  rw [h1] at hV
  simp only [extent,one_mul] at hV
  have hS := H.sizes 0 (by omega)
  have hN := H.lower
  omega

end
end OAI.PowerSaving.Modulus

end
