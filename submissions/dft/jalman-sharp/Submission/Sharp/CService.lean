import Submission.Sharp.CStarHeight
import Submission.Sharp.CRowArray
import Submission.Sharp.CClosureBase

set_option autoImplicit false

set_option maxRecDepth 7000

-- Sharp.CCoarse
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {X I J : Type}

set_option synthInstance.maxSize 1024
variable {σ : ℕ}
variable {ζ : ℂ}

namespace Star
open Sharp.Cluster.Coarse Sharp.Stars
attribute [local irreducible] tower
variable {q c u : ℕ}
set_option exponentiation.threshold 4096
theorem coarse [Fintype X] [DecidableEq X] (hc : 2318≤c) (hq : 1≤q)
    (M : Sq X) (size : Fintype.card X ≤ 2^u) (small : Sparse M (2^q)) (bd : CBound ζ M σ) :
    CRate ζ (Flag.flat (Fin (2^((2^q+u+2)^c)))) M ((q+1)^c) (capBits 120 (q+u+2) σ) := by
  rcases isEmpty_or_nonempty X with emp|ne
  · exact ((CCircuit.dense bd).rate _ (by simp)).grow (capBits.upper (capBits.seed _ _) (by decide))
  obtain ⟨I,fi,di,pos,spent,g⟩ := hreduce q hq
  obtain ⟨J,fj,dj,p,v,ready⟩ := reduce_exact bd small size g (by omega) pos
  have cap : Fintype.card J ≤ 2^((2^q+u+2)^c) := by
    apply (v.trans (Nat.mul_le_mul_right _ spent)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (store_cap _ _ (by omega))
  apply ((ready.pad_flat p (J:=Fin (2^((2^q+u+2)^c))) (by rwa [Fintype.card_fin])).mono
    (small_fee hq hc)).grow

  exact coarse_height size q σ
end Star
end
end Sharp.Abel

-- Sharp.CTuning
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {X Y Z I J : Type} {n l : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
set_option synthInstance.maxSize 1024
variable {τ σ ρ : ℕ}
variable {ζ : ℂ}
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {q b r : ℕ}

namespace RowBatch
open Sharp.Abel.Schedule
variable {s : Step I X} {g p d u C : ℕ} {f : Flag J}
open Sharp.Abel.Shared
variable {D : Type} [AddCommGroup D] [Fintype D] [DecidableEq D] {G : Tone D} {c N : ℕ}

open Sharp.Abel.Schedule.Sweep

variable {a h t : ℕ}
set_option synthInstance.maxSize 4096

theorem tune (v : ShortAt ζ c) (e : c ≤ C) : ShortAt ζ C := by
  intro r hr X fx dx V sq together
  obtain ⟨I,fi,di,s,hf,cap,len,mass,bd,eq⟩ := v _ hr X V sq together
  refine ⟨I,fi,di,s,hf,cap.trans ?_,len.trans ?_,mass.trans ?_,?_,eq⟩
  · gcongr
  · unfold stages;gcongr
  · gcongr
  · intro z hz
    obtain ⟨a,b,g,l,P,w,t,sp,h,u,f⟩ := bd z hz
    exact ⟨a,b,g,l,P,w,t.trans (by gcongr),sp,h,fun i => (u i).trans (by gcongr),f⟩

theorem tune_band (v : CBand ζ c) (e : c ≤ C) : CBand ζ C := by
  intro n hn X fx dx V sq together I fi di f p τ call
  apply CRate.mono (v n hn X V sq together I f p τ ?_) (by gcongr)
  intro Y fy dy le P sparse bd comm nil d hd
  exact call Y le P sparse bd comm nil d (hd.trans (by gcongr))

theorem Engine.raise (v : Engine ζ f G q N p u σ τ)
    {p' u' : ℕ} (a : p ≤ p') (b : u ≤ u') (e : τ ≤ ρ) : Engine ζ f G q N p' u' σ ρ := by
  intro I X Y _ _ _ _ _ _ _ S Z t le card light hU hV eq d w η hw
  exact ((v I X Y S Z t le card light hU hV eq d w η hw).mono (by gcongr)).grow
    (polyH.mono e le_rfl le_rfl)
end RowBatch
end
end Sharp.Abel

/-! # Simultaneous Fourier calls and sparse supply for one induction step -/
namespace Sharp.Abel.Product.Plan
open scoped Classical
open Finset
open Sharp.Abel.Shared Sharp.Abel.RowBatch

noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
attribute [local irreducible] tower
variable {X I J : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J]

variable {ζ : ℂ} {f : Flag J} [AddCommGroup X] {G : Tone X}
variable {M q r g L z H τ C c s b t : ℕ}

def matrixBits (C q r g b : ℕ) := reserveBits C q b + privateBits C q r g b

def inputH (s C M q r g b τ : ℕ) :=
  τ + sizeH g (C*r*r) (r*r) (count q 0*b) (order M) +
    tower 120 (C*q + matrixBits C q r g b + 2) + tower s (Shared.width q b 0 + M + 2)

def engineH (s c C M q r g b H τ : ℕ) :=
  let N := 2^privateBits C q r g b
  adjustH (ceiling c q b N N (inputH s C M q r g b τ)) (length q H)

def cost (coarse exact : Bool) (C q b L H : ℕ) :=
  Shared.rate C q b L (sparsePrice coarse C q) + (if exact then length q H else 1)

def fixed (coarse exact : Bool) (C M q b L H : ℕ) :=
  if exact then length q H *
    (Shared.rate C q b L (sparsePrice coarse C q)+Shared.rate C q b (C*M^2) (2^(C*q))+3)
  else 0

def space (coarse : Bool) (C q r g b z : ℕ) :=
  (rounds q+1)*z + sparseBits coarse C q r g b + reserveBits C q b

def Service (coarse exact : Bool) (s c C M q r g b L z H τ : ℕ) (G : Tone X) (ζ : ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (f : Flag I),
    0 < Fintype.card I ∧ Fintype.card I ≤ 2^space coarse C q r g b z ∧
    f.len ≤ (if exact then 1 else length q H) ∧
    Engine ζ f G q (2^privateBits C q r g b)
      (cost coarse exact C q b L H) (fixed coarse exact C M q b L H)
      (inputH s C M q r g b τ) (engineH s c C M q r g b H τ)

theorem reserve_le (e : c ≤ C) : reserve c q b ≤ 2^reserveBits C q b := by
  unfold reserve reserveBits
  gcongr

theorem rate_le {k a d : ℕ} (e : c ≤ C) (j : k ≤ L) (h : a ≤ d) :
    Shared.rate c q b k a ≤ Shared.rate C q b L d := by
  unfold Shared.rate
  gcongr

theorem input_le : τ ≤ inputH s C M q r g b τ := by unfold inputH;omega

theorem sparse_supply (e : c ≤ C) (hc : 2318 ≤ C) (hq : C ≤ q) (f : Flag J) :
    Supply ζ (f.prod (Flag.flat (Fin (2^sparseBits true C q r g b)))) c q
      (reserve c q b * 2^privateBits C q r g b) (sparsePrice true C q) (inputH s C M q r g b τ) := by
  intro W fw dw A size sp η h
  have dim : Fintype.card W ≤ 2^matrixBits C q r g b := by
    rw [matrixBits,pow_add]
    exact size.trans (Nat.mul_le_mul_right _ (reserve_le e))
  have t := Star.coarse hc (show 1 ≤ C*q by exact Nat.mul_pos (by omega) (by omega))
    A dim (sp.mono (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right q e))) h
  apply (t.right f).grow
  exact Nat.mul_le_mul_right _ (by unfold inputH;omega)
end
end Sharp.Abel.Product.Plan

-- Sharp.CFlatCore
namespace Sharp.Abel.Product.Plan
open scoped Classical
open Finset
open Sharp.Abel.Shared Sharp.Abel.RowBatch

noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
attribute [local irreducible] tower
variable {X I J : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J]

variable {ζ : ℂ} {f : Flag J} [AddCommGroup X] {G : Tone X}
variable {M m q L z H C c s b t σ : ℕ}

theorem adjust_mono (t : ℕ) {a b : ℕ} (h : a ≤ b) : adjustH t a ≤ adjustH t b :=
  Nat.add_le_add le_rfl (Nat.mul_le_mul_right (2*t+1) h)

attribute [local irreducible] adjustH inputH reserveBits privateBits Shared.ceiling

theorem flat_core (N : ℕ)
    (bc : Bound c) (e : c ≤ C) (hq : C ≤ q)
    (hb : 1 ≤ b) (card : Fintype.card X ≤ 2^b)
    (hm : 2 ≤ m) (hm' : m ≤ 2^(q/4)) (val : G.Valid ζ m)
    (hn : 1 ≤ L) (pos : 0 < Fintype.card J)
    (size : Fintype.card J ≤ 2^((rounds q+1)*z))
    (len : f.len ≤ length q H)
    (call : Calls ζ f G q b L σ)
    (hs : 1 ≤ s*M^2) (sc : s ≤ C)
    (sl : Calls ζ (Flag.flat Unit) G q b (s*M^2) σ) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (h : Flag I),
      0 < Fintype.card I ∧ Fintype.card I ≤ 2^((rounds q+1)*z + reserveBits C q b) ∧
      h.len ≤ 1 ∧ Engine ζ h G q N (cost false true C q b L H)
        (fixed false true C M q b L H) σ (adjustH (ceiling c q b N N σ) (length q H)) := by
  obtain ⟨K,fk,dk,pk,lk,eng⟩ := correction bc (e.trans hq) hb card hm hm' val
    N hn hs call sl
  have pp : (2:ℕ)^(c*q) ≤ 2^(C*q) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ e)
  have a := rate_le (q:=q) (b:=b) (L:=L) e le_rfl pp
  have d := rate_le (q:=q) (b:=b) e (Nat.mul_le_mul_right (M^2) sc) pp
  refine ⟨J × K,_,_,Flag.flat _,?_,?_,le_rfl,eng.raise (Nat.add_le_add a len)
    (Nat.mul_le_mul len (Nat.add_le_add_right (Nat.add_le_add a d) 3)) ?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_pos pos pk
  · rw [Fintype.card_prod,pow_add]
    exact Nat.mul_le_mul size (lk.trans (reserve_le e))
  · exact adjust_mono _ len

theorem widest (q b i : ℕ) : Shared.width q b i ≤ Shared.width q b 0 := by
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_right
  rw [count_rule,count_rule]
  rw [ite_eq_left (show 0 < rounds q by unfold rounds;omega),Nat.sub_zero]
  split
  · exact Nat.pow_le_pow_right (by unfold digit; decide) (Nat.sub_le ..)
  · exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_left (by unfold digit;decide) _)
end
end Sharp.Abel.Product.Plan

-- Sharp.CServiceFlat
namespace Sharp.Abel.Product.Plan
open scoped Classical
open Finset
open Sharp.Abel.Shared Sharp.Abel.RowBatch

noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
attribute [local irreducible] tower
variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

variable {ζ : ℂ} {f : Flag J} [AddCommGroup X] {G : Tone X}
variable {M m q r g L z H τ C c s b : ℕ}

theorem flat_service
    (bc : Bound c) (e : c ≤ C) (hq : C ≤ q)
    (hb : 1 ≤ b) (card : Fintype.card X ≤ 2^b)
    (hm : 2 ≤ m) (hm' : m ≤ 2^(q/4)) (val : G.Valid ζ m)
    (hn : 1 ≤ L) (pos : 0 < Fintype.card J)
    (size : Fintype.card J ≤ 2^((rounds q+1)*z))
    (len : f.len ≤ length q H)
    (call : Calls ζ f G q b L τ)
    (hs : 1 ≤ s*M^2) (sc : s ≤ C)
    (sl : Calls ζ (Flag.flat Unit) G q b (s*M^2) (inputH s C M q r g b τ)) :
    Service false true s c C M q r g b L z H τ G ζ := by

  exact flat_core (2^privateBits C q r g b) bc e hq hb card hm hm' val hn pos size len
    (fun i hi => (call i hi).grow input_le) hs sc sl
end
end Sharp.Abel.Product.Plan

-- Sharp.CServiceRaw
namespace Sharp.Abel.Product.Plan
open scoped Classical
open Finset
open Sharp.Abel.Shared Sharp.Abel.RowBatch

noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
attribute [local irreducible] tower
variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

variable {ζ : ℂ} {f : Flag J} [AddCommGroup X] {G : Tone X}
variable {M m q r g L z H τ C c s b : ℕ}

theorem raw_service {coarse : Bool}
    (bc : Bound c) (e : c ≤ C) (hq : C ≤ q)
    (hb : 1 ≤ b) (card : Fintype.card X ≤ 2^b)
    (hm : 2 ≤ m) (hm' : m ≤ 2^(q/4)) (val : G.Valid ζ m)
    (hn : 1 ≤ L) (pos : 0 < Fintype.card J)
    (size : Fintype.card J ≤ 2^((rounds q+1)*z + sparseBits coarse C q r g b))
    (len : f.len ≤ length q H)
    (sparse : Supply ζ f c q (reserve c q b * 2^privateBits C q r g b)
      (sparsePrice coarse C q) (inputH s C M q r g b τ))
    (call : Calls ζ f G q b L τ) :
    Service coarse false s c C M q r g b L z H τ G ζ := by
  obtain ⟨K,fk,dk,pk,lk,eng⟩ := ordinary bc (e.trans hq) hb card hm hm' val hn sparse
    (fun i hi => (call i hi).grow input_le)
  refine ⟨J × K,_,_,f.prod (Flag.flat K),?_,?_,?_,eng.raise ?_ le_rfl ?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_pos pos pk
  · rw [Fintype.card_prod,space,pow_add]
    exact Nat.mul_le_mul size (lk.trans (reserve_le e))
  · change f.len*1 ≤ length q H
    simpa using len
  · exact Nat.add_le_add_right (rate_le e le_rfl le_rfl) 1
  · exact Nat.le_add_right _ _

theorem raw (coarse : Bool)
    (bc : Bound c) (e : c ≤ C) (hc : 2318 ≤ C) (hq : C ≤ q)
    (hb : 1 ≤ b) (card : Fintype.card X ≤ 2^b)
    (hm : 2 ≤ m) (hm' : m ≤ 2^(q/4)) (val : G.Valid ζ m)
    (hn : 1 ≤ L) (pos : 0 < Fintype.card J)
    (size : Fintype.card J ≤ 2^((rounds q+1)*z))
    (len : f.len ≤ length q H)
    (call : Calls ζ f G q b L τ) :
    Service coarse false s c C M q r g b L z H τ G ζ := by
  cases coarse with
  | false =>
    refine raw_service bc e hq hb card hm hm' val hn pos size len ?_ call
    intro W fw dw A dim sp η h
    apply (direct f _ W A dim sp η h).mono
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ e)
  | true =>
    refine raw_service bc e hq hb card hm hm' val hn ?_ ?_ ?_
      (sparse_supply e hc hq f) (fun i hi => (call i hi).left _)
    · rw [Fintype.card_prod,Fintype.card_fin]; exact Nat.mul_pos pos (Nat.two_pow_pos _)
    · rw [Fintype.card_prod,Fintype.card_fin,pow_add];exact Nat.mul_le_mul_right _ size
    · change f.len*1 ≤ length q H
      simpa using len
end
end Sharp.Abel.Product.Plan

-- Sharp.CService
namespace Sharp.Abel.Product.Plan
open scoped Classical
open Finset
open Sharp.Abel.Shared Sharp.Abel.RowBatch
open OAI.PowerSaving (knot)
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
attribute [local irreducible] tower
variable {J : Type} [Fintype J] [DecidableEq J]

variable {f : Flag J}
variable {M q r g L z H τ C c s p : ℕ}

theorem service (coarse exact : Bool) (bc : Bound c) (slow : Slow s)
    (hs : 1 ≤ s) (sc : s ≤ C) (e : c ≤ C) (hc : 2318 ≤ C)
    (hq : C ≤ q) (hm : 2 ≤ M) (hord : order M ≤ 2^(q/4))
    (hn : 1 ≤ L) (ex : exact = true → coarse = false) (U : Profile M)
    (hb : 1 ≤ bits U)
    (kids : ∀ i ≤ rounds q, Bill (child U q i) (L*((bits (child U q i)).sqrt+1)) z H τ) :
    Service coarse exact s c C M q r g (2*bits U) L z H τ (tone U) (knot (order M)) := by
  have hb' : bits U ≤ 2 * bits U := by omega
  have hp : 1 ≤ 2 * bits U := by omega
  have ho : 2 ≤ order M :=
    (show 2 ≤ Nat.factorial 2 by decide).trans (Nat.factorial_le (by omega))
  obtain ⟨J,fj,dj,f,p,a,l,h⟩ := children hb' kids
  cases exact with
  | false => exact raw coarse bc e hc hq hp (size_upper U) ho hord (valid U) hn p a l h
  | true =>
    rw [ex rfl]
    refine flat_service bc e hq hp (size_upper U) ho hord (valid U) hn p a l h
      (Nat.mul_pos hs (pow_pos (by omega) _)) sc ?_
    exact slow_calls slow hb' (fun i _ => widest q _ i) (Nat.le_add_left ..) (Flag.flat Unit)
end
end Sharp.Abel.Product.Plan
