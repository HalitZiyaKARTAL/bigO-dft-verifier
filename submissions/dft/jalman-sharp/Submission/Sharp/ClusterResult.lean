import Submission.Sharp.ClusterBundle
import Submission.Sharp.ClusterAddress
import Submission.Sharp.Thin

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

/-! # Choosing the pool and private pair parameters -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster

variable {d K : ℕ}

namespace Tuning
open Sampling
variable {c b q s z : ℕ}

def half (d K : ℕ) := 3*d/K+1
def bits (d K : ℕ) := 2*half d K
def pairs (K : ℕ) := (linksConstant+1)*K^3

def loss (c : ℕ) := 10000*11^4*c

def calls (c b : ℕ) := 10000*(17+11^4*(8*c*b)) + c*64*b

theorem pair_pos (hk : 1≤K) : 1 ≤ pairs K := by
  unfold pairs
  exact Nat.mul_pos (Nat.succ_pos _) (pow_pos hk _)

theorem bits_pos (d K : ℕ) : 1 ≤ bits d K := Nat.mul_pos (by decide) (Nat.succ_pos _)

theorem half_lower (hk : 1≤K) : 3*d ≤ half d K * K := by
  rw [mul_comm (half d K)]
  exact (Nat.lt_mul_div_succ (3*d) hk).le

theorem bits_upper (le : K ≤ d) : bits d K * K ≤ 8*d := by
  unfold bits half
  rw [mul_assoc,add_mul,one_mul]
  have a := Nat.div_mul_le_self (3*d) K
  omega

theorem bits_bound (hk : 1≤K) (le : K ≤ d) : bits d K ≤ 8*d :=
  (Nat.le_mul_of_pos_right _ hk).trans (bits_upper le)

theorem edges_fit (hk : 1≤K) {r : ℕ} (few : r ≤ d*linksConstant) :
    r*K^2 ≤ bits d K * pairs K := by
  have a : d ≤ bits d K * K := by
    rw [bits,mul_assoc]
    have v := half_lower (d:=d) hk
    omega
  refine (Nat.mul_le_mul_right _ (few.trans
    (Nat.mul_le_mul a (Nat.le_succ linksConstant)))).trans ?_
  unfold pairs
  simp only [Nat.succ_eq_add_one]
  exact le_of_eq (by ring)

theorem calls_pos (c b : ℕ) : 1 ≤ calls c b := by
  unfold calls
  omega

theorem exact_size (hq : q ≤ 8*d) : c*q^2*b ≤ calls c b * d^2 := by
  calc
    _ ≤ c*(8*d)^2*b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 2))
    _ = c*64*b*d^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem cost (hd : 1≤d) (hz : 1≤z) (hq : q ≤ 8*d) :
    10000*(12*d*z+11^4*(c*q*b.sqrt*z+c*s))+5 ≤ calls c b*d*z+loss c*s := by
  have dz : 1≤d*z := Nat.mul_pos hd hz
  have bound : c*q*b.sqrt*z ≤ 8*c*b*d*z := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left c hq)
      (Nat.sqrt_le_self b))).trans ?_
    exact le_of_eq (by ring)
  unfold calls loss
  simp only [add_mul,mul_add,mul_assoc] at bound ⊢
  omega
end Tuning
end Cluster
end
end Sharp

/-! # Choosing a fixed cluster width for geometric contraction -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster

variable {n d K : ℕ}

namespace Recurrence
open Tuning
attribute [local irreducible] Sharp.tower
variable {c r q z b C a : ℕ}

def next (c r q : ℕ) := 2*(c*q*r+1)
def slope (c r : ℕ) := 16*c*r+2
def width (c r : ℕ) := 2*(loss c*r)*slope c r + 1

theorem width_pos (c r : ℕ) : 1≤width c r := Nat.succ_pos _

theorem next_pos (c r q : ℕ) : 1≤next c r q := Nat.mul_pos (by decide) (Nat.succ_pos _)

theorem q_factor (hk : K≤d) (hq : q*K ≤ 8*d) : next c r q * K ≤ slope c r * d := by
  unfold next slope
  calc
    _ = 2*c*r*(q*K)+2*K := by ring
    _ ≤ 2*c*r*(8*d)+2*d :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hq) (Nat.mul_le_mul_left 2 hk)
    _ = _ := by ring

theorem shrink (hk : width c r ≤ d) (eq : q=bits d (width c r)) :
    2*(loss c*r)*next c r q < d := by
  have hq : q * width c r ≤ 8*d := by rw [eq]; exact bits_upper hk
  have t := q_factor (c:=c) (r:=r) hk hq
  have good : 0<d := (width_pos c r).trans hk
  apply Nat.lt_of_mul_lt_mul_right (a:=width c r)
  calc
    _ = 2*(loss c*r)*(next c r q * width c r) := by ring
    _ ≤ 2*(loss c*r)*(slope c r*d) := Nat.mul_le_mul_left _ t
    _ < d*width c r := by
      rw [← mul_assoc,mul_comm d (width c r)]
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) good

theorem child_size (hn : n ≤ (2^(c*q))^r) : 2*Nat.clog 2 (n+1) ≤ next c r q := by
  have h : n+1 ≤ 2^(c*q*r+1) := by
    rw [pow_succ,pow_mul]
    have p : 0 < (2^(c*q))^r := by positivity
    omega
  exact Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow h)

theorem child_lt (hc : 1≤c) (hr : 1≤r) (hk : width c r ≤ d)
    (eq : q=bits d (width c r)) : next c r q < d := by
  have p : 0 < 2*(loss c*r) := by unfold loss; positivity
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ p) (shrink hk eq)

def factor (c r b : ℕ) := 2*calls c b + 2^(width c r + 20000000)

theorem factor_pos (c r b : ℕ) : 1≤factor c r b := by
  exact (Nat.mul_pos (by decide : 0<2) (calls_pos c b)).trans_le (Nat.le_add_right _ _)

theorem calls_bound (c r b : ℕ) : 2*calls c b ≤ factor c r b :=
  Nat.le_add_right _ _

theorem total (hk : width c r ≤ d) (eq : q=bits d (width c r))
    (cap : 2*calls c b ≤ C) :
    calls c b*d*z+loss c*(r*(C*next c r q*z)) ≤ C*d*z := by
  have h := (shrink hk eq).le
  have central := Nat.add_le_add
    (Nat.mul_le_mul_right d cap) (Nat.mul_le_mul_left C h)
  have e : calls c b*d + loss c*(r*(C*next c r q)) ≤ C*d := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<2 by decide)
    calc
      _ = 2*calls c b*d+C*(2*(loss c*r)*next c r q) := by ring
      _ ≤ C*d+C*d := central
      _ = 2*(C*d) := by ring
  exact (le_of_eq (by ring : calls c b*d*z+loss c*(r*(C*next c r q*z)) =
    (calls c b*d+loss c*(r*(C*next c r q)))*z)).trans (Nat.mul_le_mul_right _ e)
end Recurrence
end Cluster
end
end Sharp

/-! # Elementary order estimates for one stage of the cluster construction -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster

variable {n d R : ℕ}

namespace Size
open Ordered Layout
attribute [local irreducible] Sharp.tower
variable {n d p q b t u h m : ℕ} {G : Type} [Fintype G]

theorem depth {h i v u : ℕ} (e : u ≤ tower h v) (hi : h ≤ i) :
    u ≤ tower i v := e.trans (tower.depth _ hi)

theorem dim (d : ℕ) : d ≤ tower 0 (d+2) := by rw [tower_zero]; omega

theorem group (hn : n ≤ 2^d) (card : Fintype.card G ≤ (2^(2*d+n)).factorial) :
    Fintype.card G ≤ tower 20 (d+2) := by
  have e := tower.const 2 (d+2)
  have nd := hn.trans (tower.pow' e (dim d))
  have a := tower.pow' e (tower.add' (tower.mul' e (dim d)) nd)
  exact depth ((card.trans (Nat.factorial_le_pow _)).trans (tower.pow a a)) (by omega)

theorem slots (d : ℕ) : Fintype.card (Board d) ≤ tower 10 (d+2) := by
  rw [boards_card]
  exact depth (tower.pow' (tower.const 4 _) (tower.mul (dim d) (dim d))) (by omega)

theorem controls (hq : q ≤ 8*d) :
    q ≤ tower 10 (d+2) :=
  hq.trans (tower.mul' (tower.const 8 _) (dim d))

theorem pairs (hq : q ≤ 8*d) (eq : p=q*b) :
    p ≤ tower (b+12) (d+2) := by
  rw [eq]
  exact depth (tower.mul' (controls hq) (tower.const b _)) (by omega)

theorem count (hq : q ≤ 8*d) (e : R=2^q) : R ≤ tower 13 (d+2) := by
  rw [e]
  exact tower.pow' (tower.const 2 _) (controls hq)

theorem registers (hq : q ≤ 8*d) (e : R=2^q) (eq : p=q*b) :
    Fintype.card (Registers R p) ≤ tower (b+20) (d+2) := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Binary.card]
  have l := tower.pow' (tower.const 2 _) (pairs hq eq)
  exact depth (tower.pow' (tower.mul l l) (count hq e)) (by omega)

theorem seed (hq : q ≤ 8*d) (e : R=2^q) (eq : p=q*b) (P : Isolation d Letter) :
    Fintype.card (Seed P R p) ≤ tower (b+22) (d+2) := by
  rw [Fintype.card_prod,Fintype.card_coe]
  have a : P.source.card ≤ Fintype.card (Board d) := card_le_univ _
  exact depth (tower.mul' (a.trans (slots d)) (registers hq e eq)) (by omega)

theorem tag (hq : q ≤ 8*d) (e : R=2^q) : 2^R ≤ tower 16 (d+2) :=
  tower.pow' (tower.const 2 _) (count hq e)

theorem cover_bound (hq : q ≤ 8*d) (e : R=2^q) (eq : p=q*b) :
    cover d R p 4 ≤ tower (b+24) (d+2) := by
  rw [cover,Fintype.card_prod]
  exact depth (tower.mul' (tower.pow' (tag hq e) (tower.const 4 _))
    (tower.mul' (slots d) (registers hq e eq))) (by omega)

theorem allow_bound (hq : q ≤ 8*d) (e : R=2^q) :
    allow d R q b 4 m ≤ tower (b+24+m) (d+2) := by
  have a := tower.add' (controls hq) (tower.const b _)
  have v := tower.mul' (tower.pow' (tag hq e) (tower.const 4 _)) (slots d)
  have h := tower.add' (tower.add' a v) (tower.const 2 _)
  exact depth (tower.apply h m) (by omega)

theorem multiplicity (hq : q ≤ 8*d) (eq : p=q*b) (P : Isolation d Letter)
    (num : t=P.family.card * 2^p) : t ≤ tower (b+17) (d+2) := by
  rw [num]
  have a := P.count
  rw [letters_card] at a
  exact depth (tower.mul' (a.trans (tower.pow' (tower.const 4 _) (dim d)))
    (tower.pow' (tower.const 2 _) (pairs hq eq))) (by omega)
end Size
end Cluster
end
end Sharp

/-! # The public copy count contributed by a local address -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster

variable {n d R : ℕ}

namespace Size
open Ordered Layout
attribute [local irreducible] Sharp.tower
variable {n d p q b t m : ℕ} {G : Type} [Fintype G]

theorem width_bound (hn : n ≤ 2^d) (g : Fintype.card G ≤ tower 20 (d+2)) :
    Lift.width G n d ≤ tower 25 (d+2) := by
  have e := tower.const 2 (d+2)
  have nd := hn.trans (tower.pow' e (dim d))
  exact depth (tower.mul' (tower.pow' g e) (tower.mul' (tower.mul' e (dim d)) nd)) (by omega)

theorem overhead_bound (hn : n ≤ 2^d) (g : Fintype.card G ≤ tower 20 (d+2))
    (hq : q ≤ 8*d) (e : R=2^q) (eq : p=q*b) (P : Isolation d Letter)
    (num : t=P.family.card * 2^p) :
    overhead G n d t R p P ≤ tower (b+80) (d+2) := by
  have a := tower.const 2 (d+2)
  have nd := hn.trans (tower.pow' a (dim d))
  have axes := tower.mul' (multiplicity hq eq P num) (width_bound hn g)
  have ex := tower.add' (tower.add' (tower.add' nd (tower.mul' a (dim d))) axes) (tower.const 1 _)
  have side := tower.pow' a (tower.mul' (tower.const 64 _) ex)
  have period := tower.mul side side
  have batch := tower.pow' a (tower.mul' (tower.const 65 _) ex)
  have large := tower.pow' period axes
  exact depth (tower.mul' (tower.mul' (seed hq e eq P) large) batch) (by omega)

def scope (m b : ℕ) := b+80+m

theorem local_bound (hq : q ≤ 8*d) (e : R=2^q) (eq : p=q*b) :
    allow d R q b 4 m ≤ tower (scope m b) (d+2) ∧
    cover d R p 4 ≤ tower (scope m b) (d+2) ∧ 2^R ≤ tower (scope m b) (d+2) :=
  ⟨depth (allow_bound hq e) (by unfold scope; omega),
   depth (cover_bound hq e eq) (by unfold scope; omega),
   depth (tag hq e) (by unfold scope; omega)⟩
end Size
end Cluster
end
end Sharp

/-! # One adjacency stage with an absolute sparse coefficient -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster

variable {d : ℕ}
open Sampling Tuning
attribute [local irreducible] Sharp.tower
variable {c m b a : ℕ}

def room (m b d : ℕ) := tower (Size.scope m b) (d+2)

def charge (u c a : ℕ) := (u*a^c)^(9^4)*u
end Cluster
end
end Sharp

/-! # Elementary label counts throughout a shrinking recursion -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster

variable {d : ℕ}

namespace Recurrence
open Tuning
attribute [local irreducible] Sharp.tower
variable {c r q H b m a D E : ℕ}
variable {u v M : ℕ}

def branching (c r : ℕ) := (1+(1+r)*c)*9^4+1

def labels (M c r d : ℕ) := M^(branching c r ^ d)

def reserve (m b c H : ℕ) := Size.scope m b + c + H + 32

theorem branch_pos (c r : ℕ) : 1 ≤ branching c r := Nat.succ_pos _

theorem labels_pos (p : 1≤M) : 1 ≤ labels M c r d := Nat.one_le_pow _ _ p

theorem exponent_bound (lt : D<d) :
    (1+(1+branching c r^D*r)*c)*9^4+1 ≤ branching c r^d := by
  refine le_trans ?_ (Nat.pow_le_pow_right (branch_pos c r) lt)
  rw [pow_succ]
  have p : 1 ≤ branching c r^D := Nat.one_le_pow _ _ (branch_pos _ _)
  calc
    _ ≤ (branching c r^D+(branching c r^D+branching c r^D*r)*c)*9^4+
          branching c r^D :=
      Nat.add_le_add (Nat.mul_le_mul_right _
        (Nat.add_le_add p (Nat.mul_le_mul_right _ (Nat.add_le_add_right p _)))) p
    _ = branching c r^D * branching c r := by
      generalize branching c r^D = a
      unfold branching
      ring

theorem charge_bound (p : 1≤M) (lo : u≤M) (hi : v≤M) (lt : D<d) :
    charge u c (v * (labels M c r D)^r) ≤ labels M c r d := by
  unfold charge labels
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left
    (Nat.mul_le_mul lo (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hi) _)) _) lo).trans ?_
  apply le_trans _ (Nat.pow_le_pow_right p (exponent_bound lt))
  simp only [pow_add,pow_mul,pow_one,le_refl]

theorem room_lower (m b d : ℕ) : 1 ≤ room m b d :=
  (show 1≤d+2 by omega).trans (tower.input _ _)

theorem room_upper (e : d≤E) :
    room m b d ≤ tower (reserve m b c H) (E+2) :=
  tower.both (by unfold reserve; omega) (Nat.add_le_add_right e _)

theorem sparse_upper (hq : q ≤ 8*d) (e : d≤E) :
    tower H (2^(c*q)+room m b d+2) ≤ tower (reserve m b c H) (E+2) := by
  have t := tower.pow' (tower.const 2 _) (tower.mul' (tower.const c _) (Size.controls hq))
  have v := tower.add' (tower.add' t (le_refl (tower (Size.scope m b) (d+2))))
    (tower.const 2 _)
  exact (tower.apply v H).trans (tower.both
    (by unfold reserve Size.scope; omega) (Nat.add_le_add_right e _))

theorem cap (N c r d : ℕ) :
    labels (tower N (d+2)) c r d ≤ tower (N+branching c r+6) (d+2) := by
  exact Size.depth (tower.pow' (le_refl (tower N (d+2)))
    (tower.pow' (tower.const (branching c r) _) (Size.dim d))) (by omega)
end Recurrence
end Cluster
end
end Sharp
