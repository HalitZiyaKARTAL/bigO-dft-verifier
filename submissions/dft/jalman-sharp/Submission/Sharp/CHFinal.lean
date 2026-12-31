import Submission.Sharp.CService
import Submission.Sharp.CRect

set_option autoImplicit false

set_option maxHeartbeats 600000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4096

-- Sharp.CHDims
namespace Sharp.Abel.Product.Plan
open scoped Classical
open Finset
open Sharp.Abel.Shared Sharp.Abel.RowBatch

noncomputable section
attribute [local irreducible] tower

variable {w : ℕ} {M n m q r g z τ C s b t u : ℕ}
open tower
variable {d x y : ℕ}

theorem hRounds (a : q ≤ tower 0 n) : rounds q ≤ tower 2 n :=
  add' ((Nat.log2_le_self q).trans a) (one _)

theorem hCount (a : q ≤ tower 0 n) : count q 0 ≤ tower 36 n := by
  rw [count_rule,ite_eq_left (show 0 < rounds q by unfold rounds;omega),Nat.sub_zero]
  exact pow' (twicePow (tower.const 32 _)) (hRounds a)

theorem hWidth (a : q ≤ tower 0 n) (h : b ≤ tower 4 n) :
    Shared.width q b 0 ≤ tower 40 n :=
  mul' (mul a a) (mul' (hCount a) h)

theorem hReserve (a : q ≤ tower 0 n) (h : b ≤ tower 4 n)
    (k : C ≤ tower 0 n) : reserveBits C q b ≤ tower 43 n :=
  add' (mul' k (hWidth a h)) (twicePow (mul k a))

theorem hOrder (a : M ≤ tower 0 n) : order M ≤ tower 7 n :=
  fct (mul' (tower.const 2 _) a)

theorem hPrivate (a : q ≤ tower 0 n) (h : b ≤ tower 4 n)
    (k : C ≤ tower 0 n) (y : g ≤ tower 0 n) (x : r ≤ tower 0 n) :
    privateBits C q r g b ≤ tower 46 n := by
  have z := mul' (hCount a) h
  have d := add' (one _) (mul' (mul k x) x)
  have m := add' (one _) (mul' (tower.const 2 _) z)
  exact mul' y (add' d (mul' (mul x x) m))

theorem hInput (a : q ≤ tower 0 n) (h : b ≤ tower 4 n)
    (k : C ≤ tower 0 n) (y : g ≤ tower 0 n) (x : r ≤ tower 0 n)
    (u : M ≤ tower 0 n) (t : τ ≤ tower 0 n) :
    inputH s C M q r g b τ ≤ tower (s+180) n := by
  have o := hOrder u
  have z := hPrivate a h k y x
  have m := add' (hReserve a h k) z
  have d := add' z (mul' y (mul' (mul x x) (add o o)))
  have e := tower.apply (add' (add' (mul k a) m) (tower.const 2 _)) 120
  have w := tower.apply (add' (add' (hWidth a h) u) (tower.const 2 _)) s
  exact elevate (add' (add' (add' t d) e) w) (by omega)
end
end Sharp.Abel.Product.Plan

-- Sharp.CHRun
namespace Sharp.Abel.Product.Plan
open scoped Classical
open Finset
open Sharp.Abel.Shared Sharp.Abel.RowBatch

noncomputable section
attribute [local irreducible] tower
variable {J : Type} [Fintype J] [DecidableEq J]

variable {f : Flag J}
variable {v : ℕ} {M n m q r g H τ C c s b t u : ℕ}
open tower
variable {d x y : ℕ}

theorem hEngine (a : q ≤ tower 0 n) (h : b ≤ tower 4 n)
    (k : C ≤ tower 0 n) (y : g ≤ tower 0 n) (x : r ≤ tower 0 n)
    (u : M ≤ tower 0 n) (t : τ ≤ tower 0 n) (l : H ≤ tower 0 n) :
    engineH s c C M q r g b H τ ≤ tower (s+c+205) n := by
  have e := hInput (s:=s) a h k y x u t
  have i := twicePow (hPrivate a h k y x)
  have o := one n
  have v := tower.const 2 n
  have f := add' o (mul' (add' (hRounds a) o) l)
  have j := tower.apply (add' (add' (add' (add' (add' a h) i) i) e) v) c
  have m := add' j (mul' f (add' (mul' v j) o))
  exact elevate m (by omega)

theorem hRect (k : C ≤ tower 0 n) (y : g ≤ tower 0 n) (x : r ≤ tower 0 n)
    (t : τ ≤ tower d n) : rectH C C g r τ ≤ tower (d+40) n := by
  have o := one n
  have v := tower.const 2 n
  have root := add' ((Nat.sqrt_le_self _).trans y) o
  have top := add' ((Nat.div_le_self _ 2).trans y) root
  have f := fct top
  have k' := mul' k root
  have m := add' (mul' (add' (add' k' f) o) (add' t o)) (mul' k' f)
  have j := mul' (tower.const 3 _) (mul' (add' top o) (mul' v m))
  have stages := twicePow (mul' k (pow' (add' ((Nat.log2_le_self _).trans x) o) v))
  exact elevate (mul' stages (add' y j)) (by omega)
end
end Sharp.Abel.Product.Plan

-- Sharp.CRStep
namespace Sharp.Abel.Product.Plan
open scoped Classical
open Finset
open Sharp.Abel.Shared Sharp.Abel.RowBatch
open OAI.PowerSaving (knot)
noncomputable section
attribute [local irreducible] tower
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {f : Flag J}
variable {M q r g L z H τ C c s b t : ℕ}
open Sharp.Abel.Schedule.Sweep

def finalH (s c C M q r g b H τ rem : ℕ) :=
  g*(r*r)*(count q 0*b+order M) +
    rectH C C g r (engineH s c C M q r g b H τ) + g*(r*r)*order M + tower s (rem+M+2)

attribute [local irreducible] count engineH

theorem repeat_group (U : Profile M) (q : ℕ) :
    Fintype.card (GroupAt (Space U) q 0) ≤ 2^(count q 0*(2*bits U)) := by
  rw [Fintype.card_fun,Fintype.card_fin,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (size_upper U) _

theorem repeat_rep (U : Profile M) (q : ℕ) :
    Rep (mainTone (tone U) q).matrix (count q 0 • U) := by
  rw [mainTone,Tone.power_matrix]
  have h := (standard U).tensor (Fin (count q 0))
  rw [Fintype.card_fin] at h
  exact h

theorem group_cap (U : Profile M) (q : ℕ) :
    CBound (knot (order M)) (mainTone (tone U) q).matrix (order M) :=
  (((rooted U).power (Fin (count q 0))).valid (Nat.factorial_pos _)).2

theorem rows {coarse exact : Bool} {U : Profile M} (sh : ShortAt (knot (order M)) C)
    (sw : CBand (knot (order M)) C) (hr : 1 ≤ r) (hg : 1 ≤ g)
    (cnt : g*2^(2*C*r) ≤ 2^q)
    (a : Service coarse exact s c C M q r g (2*bits U) L z H τ (tone U) (knot (order M))) :
    let b := 2*bits U
    Bill (copies q r g • U)
      (priceAt C C g r (cost coarse exact C q b L H) (fixed coarse exact C M q b L H))
      (storage coarse C q r g b z) (if exact then 1 else length q H)
      (g*(r*r)*(count q 0*b+order M) +
        rectH C C g r (engineH s c C M q r g b H τ) + g*(r*r)*order M) := by
  obtain ⟨I,fi,di,f,pos,card,len,eng⟩ := a
  rw [mul_assoc 2] at cnt
  have k : C*r ≤ q := by
    have h := (Nat.le_mul_of_pos_left _ hg).trans cnt
    have d := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h
    omega
  have ca := repeat_group U q
  have cap := group_cap U q
  have t := rectangle sh sw hr eng ca cap (by unfold inputH; omega) k cnt pos card len
  have z' := Switch.strip_profile _ ca cap (repeat_rep U q) t
  change Bill ((2*Fintype.card (Fin g × Fin (r*r))) • count q 0 • U) _ _ _ _ at z'
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← mul_smul] at z'
  exact z'
end
end Sharp.Abel.Product.Plan

/-! # Coefficient size per accelerated step -/
namespace Sharp.Abel.Product.Plan
open scoped Classical
open Finset
open Sharp.Abel.Shared Sharp.Abel.RowBatch

noncomputable section
attribute [local irreducible] tower

variable {v w : ℕ} {M n m q r g L z H τ C c s b p t u : ℕ}
open tower
theorem hFinal (a : q ≤ tower 0 n) (h : b ≤ tower 4 n)
    (k : C ≤ tower 0 n) (y : g ≤ tower 0 n) (x : r ≤ tower 0 n)
    (u : M ≤ tower 0 n) (t : τ ≤ tower 0 n) (l : H ≤ tower 0 n) (w' : w ≤ tower 0 n)
    (e : s+c+300 ≤ C) :
    finalH s c C M q r g b H τ w ≤ tower C n := by
  have z := hEngine (s:=s) (c:=c) a h k y x u t l
  have m := hRect k y x z
  have i := mul' y (mul x x)
  have d := hOrder u
  have v := mul' i (add' (mul' (hCount a) h) d)
  exact elevate (add' (add' (add' v m) (mul' i d))
    (tower.apply (add' (add w' u) (tower.const 2 _)) s)) (by omega)

theorem copy_height {U V W : Profile M} (hg : 1 ≤ g) (hr : 1 ≤ r)
    (hq : C ≤ q) (e : s+c+300 ≤ C) (d : V = copies q r g • U + W) (L z H τ : ℕ) :
    finalH s c C M q r g (2*bits U) H τ (bits W) ≤ height C (bits V) M q r g L z H τ := by
  have p : 1 ≤ count q 0 := by
    rw [count_rule]
    split
    · exact Nat.one_le_pow _ _ (by unfold digit; positivity)
    · omega
  have pc : 1 ≤ copies q r g := Nat.mul_pos
    (Nat.mul_pos (by decide) (Nat.mul_pos hg (Nat.mul_pos hr hr))) p
  have l := Nat.le_mul_of_pos_left (bits U) pc
  have h : bits V = copies q r g * bits U + bits W := by rw [d,bits_add,bits_scale]
  unfold height
  exact hFinal (by rw [tower_zero];omega)
    (mul' (tower.const 2 _) (show bits U ≤ tower 0 _ by rw [tower_zero];omega))
    (by rw [tower_zero];omega) (by rw [tower_zero];omega) (by rw [tower_zero];omega)
    (by rw [tower_zero];omega) (by rw [tower_zero];omega) (by rw [tower_zero];omega)
    (by rw [tower_zero];omega) e
end
end Sharp.Abel.Product.Plan
