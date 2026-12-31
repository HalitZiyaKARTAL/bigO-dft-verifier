import Submission.Sharp.ClusterCoarse
import Submission.Sharp.HStarReduce
import Submission.Sharp.HLiftAddress
import Submission.Sharp.HTower

set_option autoImplicit false

/-! # A fixed elementary majorant through a contracting recurrence -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {J : Type} {n : ℕ}

set_option synthInstance.maxSize 1024
variable {τ : ℕ}

attribute [local irreducible] tower
variable {F J L e d : ℕ}

def fuel (F d τ : ℕ) := (4*F*F)^(d+1)*(τ+1)

namespace fuel

theorem pos (h : 1 ≤ F) : 1 ≤ fuel F d τ :=
  Nat.mul_pos (Nat.one_le_pow _ _ (by positivity)) (Nat.succ_pos _)

theorem seed (h : 1 ≤ F) : τ ≤ fuel F d τ :=
  (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by positivity)))

theorem contains (h : 1 ≤ F) : F ≤ fuel F d τ := by
  have a : F ≤ 4*F*F := Nat.le_mul_of_pos_left _ (by omega)
  exact (a.trans (Nat.le_self_pow (Nat.succ_ne_zero _) _ : 4*F*F ≤ (4*F*F)^(d+1))).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem mono (h : 1 ≤ F) (e : n ≤ d) : fuel F n τ ≤ fuel F d τ :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) (Nat.succ_le_succ e))

theorem next (h : 1 ≤ F) (e : n < d) (i : J ≤ F) (j : L ≤ F) :
    J*(L*(fuel F n τ+1)+1) ≤ fuel F d τ := by
  apply le_trans _ (mono h e)
  have b : 1 ≤ fuel F n τ := pos h
  have z : 1 ≤ F * fuel F n τ := Nat.mul_pos h b
  have a : L*(fuel F n τ+1)+1 ≤ 4*F*fuel F n τ := by
    apply (Nat.add_le_add_right (Nat.mul_le_mul j (Nat.add_le_add_left b _)) 1).trans
    nlinarith
  apply (Nat.mul_le_mul i a).trans
  simp only [fuel,pow_succ (4*F*F) (n+1)]
  exact le_of_eq (by ring)

theorem upper (h : F ≤ tower e (d+2)) :
    fuel F d τ ≤ capBits (e+15) (d+2) τ := by
  have z : d+1 ≤ tower 0 (d+2) := by rw [tower_zero];omega
  exact capBits.upper
    (show fuel F d τ ≤ capBits (max (max (max 4 e+2) e+2) 0+3) (d+2) τ from
      Nat.mul_le_mul_right _ (tower.pow' (tower.mul' (tower.mul' (tower.const 4 _) h) h) z))
    (by omega)
end fuel
end
end Sharp

-- Sharp.HCoarseGradient
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
namespace Cluster

variable {X : Type} {n K : ℕ}

namespace Coarse
open Walsh Lift Sites
variable {m a h : ℕ}
variable {τ σ : ℕ}
set_option synthInstance.maxSize 8192
variable {I J W Y U : Type}

def potH (n s τ : ℕ) := n*(s+1)+τ+1

theorem hbracket_rate {K : Type} [Fintype X] [Fintype K] [DecidableEq K] {f : Flag K}
    {A B : Op X} (a : HRate f A n τ) (b : HRate f B m σ) :
    HRate f (bracket A B) (n+m+(m+n)+1) (τ+σ+(σ+τ)) :=
  (a.mul b).sub (b.mul a)
namespace Toggle
variable [DecidableEq I] (L : Toggle I W Y) [DecidableEq W]
variable [Fintype U] [DecidableEq U] {f : Flag U}

theorem hrate [Fintype I] [Fintype Y] [DecidableEq Y] [Fintype W]
    (g : HRate f (adj n) m τ) (eq : Fintype.card I=n) :
    HRate f (∑ i, perm (L.step i)) m τ := by
  rw [L.direct (Fintype.equivFinOfCardEq eq)]
  exact (g.copyRight Y).reindex _ _
end Toggle

variable {I J W Y : Type} [DecidableEq I]

namespace Toggle
variable [Fintype J] (L : Toggle I W Y) (ι : J ↪ I)

theorem hpotential {w : W → J → ℚ} (h : ∀ x i, Weak σ (w x i)) (x : W) :
    Weak (Fintype.card J * (σ+1)) (L.potential ι w x) := by
  rw [← card_univ]
  apply Weak.sum
  intro i _
  split
  · rw [zero_mul];exact Weak.zero
  · rw [one_mul];exact h x _
variable [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U] {f : Flag U}

theorem hweighted_rate [Fintype I] [Fintype Y] [DecidableEq Y]
    {w : W → J → ℚ} (fixed : L.Frozen ι w) (hw : ∀ x i, Weak σ (w x i))
    (g : HRate f (adj n) m τ) (eq : Fintype.card I=n) :
    HRate f (L.weighted ι w) (4*m+3) (10*potH n σ τ) := by
  rw [L.weighted_eq ι fixed]
  have e := L.hpotential ι (σ:=σ) (w:=fun _ _ => 1) (fun _ _ => Weak.one)
  have v := hbracket_rate (HRate.diagonal f e)
    (hbracket_rate (HRate.diagonal f (L.hpotential ι hw)) (L.hrate g eq))
  apply (v.mono (by omega)).grow
  have z := Nat.mul_le_mul_right (σ+1) ((Fintype.card_le_of_embedding ι).trans eq.le)
  unfold potH
  omega
end Toggle
end Coarse
end Cluster
end
end Sharp

-- Sharp.HCoarseControl
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
namespace Cluster

variable {X T : Type} {n d : ℕ}

namespace Coarse
open Walsh Lift Sites
variable {m a t : ℕ}
variable {τ : ℕ}
set_option synthInstance.maxSize 8192
variable {I J W U : Type} [Fintype I] [Fintype J] [Fintype W] [DecidableEq W] [Fintype X]
variable {Z Y : Type} [Fintype T] [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
    [DecidableEq X]

namespace Switch
variable (S : Switch I J W) (P : I → T → Equiv.Perm X)
  (d : I → T → X → ℚ) (w : J → T → ℚ)
  (L : Toggle Z (W × X) Y) (ι : I × T ↪ Z)
variable [Fintype U] [DecidableEq U] {f : Flag U}

omit [Fintype I] [Fintype J] [Fintype W] [DecidableEq W] in
theorem hweight (i : I) (j : J) (x : W) : Weak 0 (S.weight i j x) := by
  have k : S.weight i j x * (S.weight i j x - 1) = 0 := by
    rw [mul_sub,mul_one,S.square,sub_self]
  rcases mul_eq_zero.mp k with v|v
  · rw [v];exact Weak.zero
  · rw [sub_eq_zero.mp v];exact Weak.one

theorem hattach_rate
    (moves : ∀ i t v x, L.step (ι (i,t)) (v,x) = (v,P i t x))
    (freeze : ∀ i t j a x, d i t (P j a x) = d i t x)
    (bd : ∀ i t x, Weak 0 (d i t x)) (bw : ∀ i t, Weak 0 (w i t))
    (g : HRate f (adj n) m τ) (eq : Fintype.card Z=n) :
    HRate f (S.attach (fun i j => pulses (P i) (d i) (w j))) (4*m+3)
      (10*potH n (Fintype.card J) τ) := by
  rw [S.attached _ _ _ _ _ moves]
  apply L.hweighted_rate ι (S.fixed _ _ _ _ _ moves freeze) _ g eq
  intro x u
  have e : Weak (Fintype.card J) (∑ j, S.weight u.1 j x.1 * w j u.2) := by
    simpa only [card_univ,Nat.zero_add,mul_one] using
      (Weak.sum (t:=0) univ (fun j _ => (S.hweight u.1 j x.1).mul (bw j u.2)))
  exact e.mul (bd _ _ _)
end Switch

variable [Fintype U] [DecidableEq U] {f : Flag U}

omit [DecidableEq X] in
theorem hchain_rate (F : Fin 5 → Op X) (g : ∀ i, HRate f (F i) n τ) :
    HRate f (chain F) (46*n+15) (46*τ) := by
  have a := hbracket_rate (g 1) (g 0)
  have b := hbracket_rate (g 2) a
  have c := hbracket_rate (g 3) b
  exact ((hbracket_rate (g 4) c).mono (by omega)).grow (by omega)
end Coarse
end Cluster
end
end Sharp

-- Sharp.HCoarseRates
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
namespace Cluster

variable {T : Type} {n : ℕ}

namespace Coarse
open Walsh Lift Sites
variable {q p a h t : ℕ}
variable {τ : ℕ}
set_option synthInstance.maxSize 8192
variable {S : Type} [DecidableEq S]
set_option synthInstance.maxSize 1024
variable [Fintype S]
variable {W J U : Type} [Fintype W] [DecidableEq W] [Fintype J]
    [Fintype U] [DecidableEq U] {f : Flag U}

theorem hletter_rate (B : Switch (Track S q) J W) (v : J → Leaf q) (t : Fin 5)
    (g : HRate f (adj (Fintype.card (Pin S q))) n τ) :
    HRate f (B.attach (fun u j => factor u (v j) t)) (4*n+3) (10*potH (Fintype.card (Pin S q)) (Fintype.card J) τ) := by
  simp_rw [factor_pulses]
  exact B.hattach_rate (T:=Fin q) (fun u => punch u t) (fun u _ => weight u t)
    (fun j => allowed (v j) t) (columnToggle W S q) (pinBlock S q t)
    (fun _ _ _ _ => rfl) (fun i _ j a x => weight_freeze i j t a x)
    (fun u _ x => by
      simp only [weight,parity]
      split
      · exact Weak.one
      · exact Weak.sign (mul_self_eq_one_iff.mp (Toggle.sign_square _)))
    (fun j a => by unfold allowed;split <;> first | exact Weak.one | exact Weak.zero) g rfl

theorem hcolumn_chain (B : Switch (Track S q) J W) (v : J → Leaf q)
    (g : HRate f (adj (Fintype.card (Pin S q))) n τ) :
    HRate f (B.attach (fun u j => chain (factor u (v j)))) (184*n+153) (460*potH (Fintype.card (Pin S q)) (Fintype.card J) τ) := by
  have eq := B.chain_eq (fun u j => factor u (v j))
    (fun u w ne j k i l => factor_comm u w (v j) (v k) i l (.inl ne))
  rw [← eq]
  exact ((hchain_rate _ (fun t => hletter_rate B v t g)).mono (by omega)).grow (by omega)

theorem hrow_rate (B : Switch S J W) (w : J → Word q → ℚ)
    (hw : ∀ j x, Weak 0 (w j x))
    (g : HRate f (adj (Fintype.card (Mark S q))) n τ) :
    HRate f (B.attach (fun i j => weigh (rowOp i) (w j))) (4*n+3) (10*potH (Fintype.card (Mark S q)) (Fintype.card J) τ) := by
  have z := B.hattach_rate (T:=Word q) row (fun _ _ _ => 1) w (rowToggle W S q)
    (Function.Embedding.refl _) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ => Weak.one) hw g rfl
  simpa only [pulses_const,weigh,rowOp] using z

theorem hcolumn_rate (B : Switch S J W) (v : J → Leaf q)
    (g : HRate f (adj (Fintype.card (Pin S q))) n τ) :
    HRate f (B.attach (fun i j => weigh (colOp i) (indicator (v j)))) (184*n+153) (476*potH (Fintype.card (Pin S q)) (Fintype.card J) τ) := by
  let D := B.along (Prod.fst : Track S q → S)
  have e := hcolumn_chain D v g
  simp_rw [chain_eval] at e
  rw [D.attach_smul] at e
  have z := e.smul (show Weak 16 ((16:ℚ)⁻¹) by exact_mod_cast (Weak.cast 16).inv)
  rw [smul_smul,inv_mul_cancel₀ (by norm_num),one_smul] at z
  have t := B.along_sum (fun i c j => clause (i,c) (v j))
  simp_rw [all_columns] at t
  apply (z.of_eq t).grow
  have pos : 1 ≤ potH (Fintype.card (Pin S q)) (Fintype.card J) τ := by unfold potH; omega
  omega

theorem hleafWeight (π : Tone → ZMod 2) (p : Leaf q) (i : Word q) :
    Weak 0 (leafWeight π p i) := by
  have h := Weak.prod (v:=fun t : Fin 5 => if e : t ∈ live p.1 then
      pair (π (tones p.1 t) + π (common p.1)) (if i t = p.2 ⟨t,e⟩ then 0 else 1) else 1)
    (t:=0) univ (by
      intro t _
      split
      · unfold Walsh.pair
        split <;> split <;> exact Weak.one.neg
      · exact Weak.one)
  exact h.mono (by simp)
end Coarse
end Cluster
end
end Sharp

-- Sharp.HCoarseResidue
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
namespace Cluster

variable {X : Type} {n : ℕ}

namespace Coarse
open Walsh Lift Sites
variable {q r m a : ℕ}
variable {τ σ : ℕ}
set_option synthInstance.maxSize 8192
section
variable {I J W U : Type} [Fintype I] [Fintype J] [Fintype W] [DecidableEq W] [Fintype X]
variable [Fintype U] [DecidableEq U] {f : Flag U}

theorem Switch.hrate (S : Switch I J W) (v : J → Leaf q)
    (A B : I → Word q → Op X) (rows : ∀ i k, i≠k → ∀ x y, Commute (A i x) (A k y))
    (columns : ∀ i k, i≠k → ∀ x y, Commute (A i x) (B k y))
    (row : ∀ w : J → Word q → ℚ, (∀ j x, Weak 0 (w j x)) → HRate f (S.attach (fun i j => weigh (A i) (w j))) n τ)
    (col : HRate f (S.attach (fun i j => weigh (B i) (indicator (v j)))) m σ) :
    HRate f (S.attach (fun i j => residue (A i) (B i) (v j))) (6*n+5*m+4) (6*τ+5*σ+1) := by
  let l (i : I) (j : J) := weigh (A i) (first (v j))
  let r (i : I) (j : J) := weigh (A i) (second (v j))
  let c (i : I) (j : J) := weigh (B i) (indicator (v j))
  have e : HRate f (S.attach (fun i j => bracket (r i j) (c i j))) (n+m+(m+n)+1) (τ+σ+(σ+τ)) := by
    rw [← S.bracket_eq]
    · exact hbracket_rate (row _ (fun j x => hleafWeight _ _ _)) col
    · exact fun i k ne _ _ => weigh_comm (columns i k ne) _ _
  have g : HRate f (S.attach (fun i j => bill (A i) (B i) (v j))) (6*n+4*m+3) (6*τ+4*σ) := by
    change HRate f (S.attach (fun i j => bracket (l i j) (bracket (r i j) (c i j)))) _ _
    rw [← S.bracket_eq]
    · exact ((hbracket_rate (row _ (fun j x => hleafWeight _ _ _)) e).mono (by omega)).grow (by omega)
    · exact fun i k ne _ _ => bracket_comm (weigh_comm (rows i k ne) _ _)
        (weigh_comm (columns i k ne) _ _)
  rw [show S.attach (fun i j => residue (A i) (B i) (v j)) =
    (2:ℚ) • S.attach c - S.attach (fun i j => bill (A i) (B i) (v j)) by
      rw [← S.attach_smul,← S.attach_sub]; rfl]
  exact (((col.smul Weak.two).sub g).mono (by omega)).grow (by omega)
end

variable {S : Type} [DecidableEq S]
set_option synthInstance.maxSize 1024
variable [Fintype S]
variable {W J U : Type} [Fintype W] [DecidableEq W] [Fintype J]
    [Fintype U] [DecidableEq U] {f : Flag U}

theorem hresidue_rate (B : Switch S J W) (v : J → Leaf q)
    (a : HRate f (adj (Fintype.card (Mark S q))) n τ)
    (b : HRate f (adj (Fintype.card (Pin S q))) n τ) :
    HRate f (B.attach (fun i j => residue (rowOp i) (colOp i) (v j))) (944*n+787) (6*(10*potH (Fintype.card (Mark S q)) (Fintype.card J) τ)+
        5*(476*potH (Fintype.card (Pin S q)) (Fintype.card J) τ)+1) := by
  exact (B.hrate v rowOp colOp (fun i k _ => rowOp_comm i k)
    (fun _ _ e => colOp_away e) (fun w hw => hrow_rate B w hw a)
    (hcolumn_rate B v b)).mono (by omega)
end Coarse
end Cluster
end
end Sharp

-- Sharp.HCoarseCircuit
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
namespace Cluster
open scoped Kronecker
variable {X : Type} {n d : ℕ}

namespace Coarse
open Walsh Lift Sites
variable {q r m p a h t : ℕ}
variable {τ σ : ℕ}
set_option synthInstance.maxSize 8192
open Stars
variable {k : ℕ} [Fintype X] [DecidableEq X]

namespace Star
variable (L : Stars.Alphabet k d) [NeZero k]
variable {U : Type} [Fintype U] [DecidableEq U] {f : Flag U}

theorem htolls (g : HRate f (adj (k*k)) n τ) :
    HRate f (front L) (6*n+5) (6*τ+8*k+1) ∧ HRate f (rear L) (6*n+5) (6*τ+8*k+1) := by
  obtain ⟨x,y⟩ := L.out_hrate Unit g
  refine ⟨x,?_⟩
  exact Sites.hrate_relabel y (L.twist (sample 0)) (L.back_apply (sample 0))

theorem hpass_rate {M : Fin k → Fin k → Op X} (g : HRate f (adj (k*k)) n τ)
    (h : HRate f ((switcher L).attach M) m σ) : HRate f (pass L M) (36*n+4*m+33) (36*τ+48*k+6+4*σ) := by
  obtain ⟨front,back⟩ := htolls L g
  rw [← routing]
  exact ((hbracket_rate (back.copyRight X) (hbracket_rate h (front.copyRight X))).mono (by omega)).grow (by omega)
variable {Y : Type} [Fintype Y] [DecidableEq Y]

omit [DecidableEq X] [DecidableEq Y] in
theorem hread (θ : Fin k → X ≃ Y) (M : Fin k → Fin k → Op Y) (A : Op X)
    (h : ∀ i, (∑ j, M i j).submatrix (θ i) (θ i) = A)
    (lo : 4*k ≤ 2^d) (hi : 2^d ≤ 8*k)
    (g : HRate f (pass L M) n τ) :
    HRate (f.prod (Flag.flat (L.Label Unit))) A (16*n) τ := by
  refine g.extract _ _ (select_inj L θ) (select_matrix L θ M A h) ?_
  have e := L.ratio Unit (NeZero.pos k) lo hi
  rw [Fintype.card_unit,mul_one] at e
  rw [Fintype.card_prod,Fintype.card_congr (θ 0)]
  exact Nat.mul_le_mul_right _ e
end Star

section
variable {k : ℕ} [NeZero k] {I : Type} [Fintype I] [DecidableEq I]

theorem hcircuit (L : Stars.Alphabet k d) (v : Fin k ≃ Leaf q)
    (lo : 4*k ≤ 2^d) (hi : 2^d ≤ 8*k) (price : 1≤n) (hq : 1 ≤ q) (sk : k ≤ 1024*q^3)
    (star : HRate (Flag.flat I) (adj (k*k)) n τ)
    (rows : HRate (Flag.flat I) (adj (Fintype.card (Mark (Fin k) q))) n τ)
    (cols : HRate (Flag.flat I) (adj (Fintype.card (Pin (Fin k) q))) n τ) :
    HRate (Flag.flat ((I × L.Label Unit) × Aux (Fin k) q)) (adj (q^9)) (120000*n) (20000 * potH (span q) (span q) τ) := by
  let M (i j : Fin k) := residue (rowOp i) (colOp i) (v j)
  let A := ((1 : Op (Aux (Fin k) q)) ⊗ₖ adj (q^9))
  have h (i : Fin k) : (∑ j, M i j).submatrix (dest i q) (dest i q) = (2048:ℚ) • A := by
    have eq := v.sum_comp (fun p => residue (rowOp i) (colOp i) p)
    unfold M
    rw [eq]
    exact decode i q
  have a := hresidue_rate (Star.switcher L) v rows cols
  have b := Star.hpass_rate L star a
  have e := Star.hread L (fun i => dest i q) M ((2048:ℚ) • A) h lo hi b
  have z := e.smul (show Weak 11 ((2048:ℚ)⁻¹) from Weak.inv (by unfold Weak Ram.bounded;decide))
  rw [smul_smul,inv_mul_cancel₀ (by norm_num),one_smul,Flag.prod_flat] at z
  have f := z.fold
  rw [Flag.prod_flat] at f
  apply (f.mono (by omega)).grow
  have hk : 1 ≤ k := NeZero.pos k
  obtain ⟨a,r,t,_⟩ := all_small hk hq sk
  have ek := (Nat.le_mul_of_pos_right k hk).trans a
  rw [Fintype.card_fin]
  have l := Nat.mul_le_mul r (Nat.succ_le_succ ek)
  have j := Nat.mul_le_mul t (Nat.succ_le_succ ek)
  have z := ek.trans (Nat.le_mul_of_pos_right (span q) (Nat.succ_pos (span q)))
  simp only [Nat.succ_eq_add_one] at l j z
  unfold potH
  omega
end
end Coarse
end Cluster
end
end Sharp

-- Sharp.HCoarseBatch
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
namespace Cluster

variable {n d : ℕ}

namespace Coarse
open Walsh Lift Sites
variable {q r m p a h t : ℕ}
variable {τ σ : ℕ}
set_option synthInstance.maxSize 8192
open Stars
set_option synthInstance.maxSize 8192
variable {k : ℕ}
variable {I : Type} [Fintype I] [DecidableEq I] {u v b c : ℕ}

def HBatch (n p b τ : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I),
    0 < Fintype.card I ∧ Fintype.card I ≤ 2^b ∧ HRate (Flag.flat I) (adj n) p τ

theorem HBatch.mono (h : HBatch n p b τ) (le : p≤u) (cap : b≤c) : HBatch n u c τ := by
  obtain ⟨I,fi,di,pos,size,rate⟩ := h
  exact ⟨I,fi,di,pos,size.trans (Nat.pow_le_pow_right (by decide) cap),rate.mono le⟩

theorem HBatch.grow (h : HBatch n p b τ) (le : τ ≤ σ) : HBatch n p b σ := by
  obtain ⟨I,fi,di,pos,size,g⟩ := h
  exact ⟨I,fi,di,pos,size,g.grow le⟩

theorem HBatch.direct (n b : ℕ) : HBatch n n b 0 := by
  refine ⟨Unit,inferInstance,inferInstance,Fintype.card_pos,by rw [Fintype.card_unit]; exact Nat.one_le_pow _ _ (by decide),?_⟩
  have low (i : Fin n) : HCircuit (Lift.perm (Lift.flip i)) 0 0 := by
    apply HCircuit.cheap (Lift.perm_height _)
    intro x y z h g
    apply (Lift.flip i).injective
    by_cases e : x=Lift.flip i y
    · by_cases f : x=Lift.flip i z
      · exact e.symm.trans f
      · exact False.elim (g (by simp [perm_apply,f]))
    · exact False.elim (h (by simp [perm_apply,e]))
  have a := HCircuit.sum univ _ (fun _ => 0) (fun i _ => low i)
  rw [Lift.flip_sum] at a
  exact (a.rate _ (by simp [mul_comm])).grow (by simp)

theorem hstep (hq : 1≤q) (hn : 1≤n) (pi : 0 < Fintype.card I)
    (bits : Fintype.card I ≤ 2^b)
    (h : ∀ m, m ≤ span q → HRate (Flag.flat I) (adj m) n τ) :
    HBatch (q^9) (120000*n) (b+span q) (20000*potH (span q) (span q) τ) := by
  let _ : NeZero q := ⟨by omega⟩
  let k := Fintype.card (Leaf q)
  have hk : 1 ≤ k := Fintype.card_pos
  let _ : NeZero k := ⟨by omega⟩
  obtain ⟨d,lo,hi,⟨L⟩⟩ := alphabet k hk
  have size : k ≤ 1024*q^3 := leaf_count q
  obtain ⟨a,r,t,_⟩ := all_small hk hq size
  have g := hcircuit L (Fintype.equivFin (Leaf q)).symm lo hi hn hq size (h _ a) (h _ r) (h _ t)
  refine ⟨_,_,_,?_,?_,g⟩
  · rw [Fintype.card_prod,Fintype.card_prod]
    exact Nat.mul_pos (Nat.mul_pos pi (label_exists L lo hi hk)) Fintype.card_pos
  · rw [Fintype.card_prod,Fintype.card_prod,mul_assoc,pow_add]
    exact Nat.mul_le_mul bits (added L hi hk hq size)

namespace Projection
theorem hshrink (g : HRate (Flag.flat I) (adj n) p τ) (le : m≤n) :
    HRate (Flag.flat (I × Cube (n-m))) (adj m) (4*p+3) (10*potH n 0 τ) := by
  have e : Fintype.card (Fin m ⊕ Fin (n-m)) = n := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Nat.add_sub_of_le le]
  have v := (changes m (n-m)).hweighted_rate (selected m (n-m))
    ((changes _ _).unit_frozen _) (σ:=0) (fun _ _ => Weak.one) g e
  rw [weighted] at v
  simpa only [Flag.prod_flat] using v.fold
end Projection

theorem HBatch.reduce (h : HBatch n p b τ) (le : m≤n) : HBatch m (4*p+3) (b+n) (10*potH n 0 τ) := by
  obtain ⟨I,fi,di,pos,size,g⟩ := h
  refine ⟨I × Cube (n-m),inferInstance,inferInstance,?_,?_,Projection.hshrink g le⟩
  · rw [Fintype.card_prod]; exact Nat.mul_pos pos Fintype.card_pos
  rw [Fintype.card_prod,Binary.card,pow_add]
  exact Nat.mul_le_mul size (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))

theorem HBatch.full (h : HBatch n p b τ) : HRate (Flag.flat (Fin (2^b))) (adj n) (2*p) τ := by
  obtain ⟨I,fi,di,pos,size,g⟩ := h
  exact g.pad_flat pos (by rwa [Fintype.card_fin])

theorem HBatch.expand (h : HBatch n p b τ) (hq : 1≤q) (le : span q ≤ n) :
    HBatch (q^9) (120000*(2*(4*p+3))) (b+n+span q) (20000*potH (span q) (span q) (10*potH n 0 τ)) := by
  apply hstep (I:=Fin (2^(b+n))) hq (by omega) Fintype.card_pos (Fintype.card_fin _).le
  exact fun _ e => (h.reduce (e.trans le)).full
end Coarse
end Cluster
end
end Sharp

-- Sharp.HCoarseGrid
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
namespace Cluster

namespace Coarse
open Walsh Lift Sites
variable {q a h : ℕ}
variable {τ : ℕ}
set_option synthInstance.maxSize 8192
open Stars
set_option synthInstance.maxSize 8192

variable {u v : ℕ}
variable {Q l : ℕ}
attribute [local irreducible] tower

theorem order_size (le : l ≤ Q) : order l ≤ tower 12 (Q+2) :=
  tower.pow' (tower.twicePow (le.trans (tower.dim Q))) (tower.const 9 _)

theorem grid_size (le : l ≤ Q) (sh : span q ≤ order l) :
    span q*(span q+1)+10*order l+11 ≤ tower 40 (Q+2) := by
  have o := order_size le
  have s := sh.trans o
  exact tower.elevate (tower.add' (tower.add' (tower.mul' s (tower.add' s (tower.one _)))
    (tower.mul' (tower.const 10 _) o)) (tower.const 11 _)) (by decide)

def tank (Q : ℕ) := tower 40 (Q+2)

theorem htank (Q : ℕ) : 20000 ≤ tank Q :=
  (show 20000 ≤ 2^15 by decide).trans
    (tower.elevate (tower.twicePow (tower.const 15 (Q+2))) (by decide))

theorem hgrid (l : ℕ) (le : l ≤ Q) :
    HBatch (order l) (fee l) (store l) (fuel (tank Q) l 0) := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    by_cases h : l<128
    · exact ((HBatch.direct _ _).mono (fee_base h) le_rfl).grow (Nat.zero_le _)
    have large := le_of_not_gt h
    have v := (drop large).le.trans le
    have child := ih _ (drop large) v
    have e := child.expand (Nat.one_le_pow _ _ (by decide)) (fit l)
    apply (e.mono (fee_child large) (store_child large)).grow
    have z := htank Q
    have u := fuel.next (τ:=0) (show 1 ≤ tank Q by omega)
      (drop large) z (grid_size v (fit l))
    apply le_trans _ u
    apply Nat.mul_le_mul_left
    unfold potH
    rw [mul_add _ (fuel _ _ _) 1,mul_one,zero_add,mul_one]
    have a := Nat.mul_le_mul_right (fuel (tank Q) (Coarse.child l) 0)
      (show 10 ≤ span (2^l)*(span (2^l)+1)+10*order (Coarse.child l)+11 by omega)
    omega

theorem hreduce (q : ℕ) (hq : 1 ≤ q) :
    HBatch ((2*2^q+1)*(2*2^q+1)) (4*fee q+3) (store q+order q) (tower 60 (q+2)) := by
  apply ((hgrid q (le_refl q)).reduce (enough hq)).grow
  have z := fuel.upper (τ:=0) (le_refl (tower 40 (q+2)))
  rw [capBits,zero_add,mul_one] at z
  simp only [potH,zero_add,mul_one]
  exact tower.elevate (tower.mul' (tower.const 10 _)
    (tower.add' (tower.add' (order_size (le_refl q)) z) (tower.one _))) (by decide)
end Coarse
end Cluster
end
end Sharp
