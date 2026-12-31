import Submission.Sharp.HCoarseGrid
import Submission.Sharp.HPanelReduce
import Submission.Sharp.PowerPanel

set_option autoImplicit false

-- Sharp.HCoarse
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
namespace Cluster

variable {X : Type}

namespace Coarse
open Walsh Lift Sites
variable {q p : ℕ}
variable {σ : ℕ}
set_option synthInstance.maxSize 8192
open Stars
set_option synthInstance.maxSize 8192
variable {k : ℕ}
variable {I : Type} [Fintype I] [DecidableEq I] {u v c : ℕ}

attribute [local irreducible] tower
set_option exponentiation.threshold 4096
theorem hsparse_rate [Fintype X] [DecidableEq X] (hc : 2318≤c) (hq : 1≤q)
    (M : Op X) (size : Fintype.card X ≤ 2^u) (small : Sparse M (2^q)) (bd : HBound M σ) :
    HRate (Flag.flat (Fin (2^((2^q+u+2)^c)))) M ((q+1)^c) (capBits 85 (q+2) σ) := by
  rcases isEmpty_or_nonempty X with emp|ne
  · exact ((HCircuit.dense bd).rate _ (by simp)).grow (capBits.upper (capBits.seed _ _) (by decide))
  obtain ⟨I,fi,di,pos,spent,g⟩ := hreduce q hq
  obtain ⟨J,fj,dj,p,v,ready⟩ := Stars.hreduce_exact bd small size g (by omega) pos
  have cap : Fintype.card J ≤ 2^((2^q+u+2)^c) := by
    apply (v.trans (Nat.mul_le_mul_right _ spent)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (store_cap _ _ (by omega))
  apply ((ready.pad_flat p (J:=Fin (2^((2^q+u+2)^c))) (by rwa [Fintype.card_fin])).mono
    (small_fee hq hc)).grow
  have o := tower.one (q+2)
  have u := tower.add' (tower.mul' (tower.const 2 _) (tower.twicePow (tower.dim q))) o
  have i := capBits.bigger (tower.mul' (tower.const 36 _) (le_refl (tower 60 (q+2)))) σ
  have j := capBits.bigger (tower.mul' (tower.const 48 _) u) σ
  have k := capBits.bigger (tower.const 6 (q+2)) σ
  have w := capBits.mul (tower.const 4 _) (capBits.mul u
    (capBits.add (capBits.seed (q+2) σ) (capBits.bigger o σ)))
  exact capBits.upper (capBits.add (capBits.add (capBits.add i j) k) w) (by decide)
end Coarse
end Cluster
end
end Sharp

-- Sharp.HPanelRaw
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {X I J : Type} {n m : ℕ}

set_option synthInstance.maxSize 1024
variable {τ σ : ℕ}
open Marker
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {f : Flag I}
    {p z H b a C P u v s : ℕ}

variable {B c : ℕ}
open RowBatch

namespace Panel
variable {R : Panel C m}

def HDown (R : Panel C m) (c p u : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J),
    0 < Fintype.card J ∧ Fintype.card J ≤ 2^u ∧
    Shared.HSupply (Flag.flat J) c R.q R.b R.dim p (tower 85 (c*R.q+2))

theorem HDown.fast (k : HKit C B c) (R : Panel C m) (ch : 2318 ≤ P) :
    HDown R c ((c*R.q+1)^P) ((2^(c*R.q)+R.sparseBits c+2)^P) := by
  refine ⟨Fin (2^((2^(c*R.q)+R.sparseBits c+2)^P)),inferInstance,inferInstance,
    Fintype.card_pos,(Fintype.card_fin _).le,?_⟩
  intro X fx dx M hx su σ hσ
  rw [R.reserve_eq] at hx
  apply (Cluster.Coarse.hsparse_rate ch (Nat.mul_pos k.hc R.hq) M hx su hσ).grow
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)
theorem HDown.direct (R : Panel C m) (c : ℕ) : HDown R c (2^(c*R.q)) 0 :=
  ⟨Unit,inferInstance,inferInstance,Fintype.card_pos,by simp,RowBatch.hdirect _ _ le_rfl⟩

theorem HDown.lift (sp : Shared.HSupply (Flag.flat J) c R.q R.b R.dim p (tower 85 (c*R.q+2)))
    (f : Flag I) (b : ℕ) :
    Shared.HSupply (f.prod (Flag.flat (J × Walsh.Bits (Fin b)))) c R.q R.b R.dim p (tower 85 (c*R.q+2)) := by
  intro X fx dx M hx su σ bd
  have v := (sp X M hx su σ bd).left (Flag.flat (Walsh.Bits (Fin b)))
  rw [Flag.prod_flat] at v
  exact v.right f

def innerH (R : Panel C m) (c τ : ℕ) := tower 85 (c*R.q+2)+τ+R.w+τ+R.w
def rawH (R : Panel C m) (B c τ : ℕ) := R.recurH B c (R.innerH c τ)
theorem hraw (k : HKit C B c) (R : Panel C m) (dw : R.HDown c s u) (hw : HBatch R.w p z H τ)
    (le : 4*p+2 ≤ n) (ls : s ≤ n) :
    HBatch m (R.rawCost B c n) (z+(u+R.w+R.bits c)) H (R.rawH B c τ) := by
  obtain ⟨I,fi,di,f,pos,card,len,w⟩ := hw
  obtain ⟨J,fj,dj,hj,sj,sp⟩ := dw
  let T := J × Walsh.Bits (Fin R.w)
  have pt : 2^R.w ≤ Fintype.card T := by
    rw [Fintype.card_prod,Walsh.card,Fintype.card_fin]
    exact Nat.le_mul_of_pos_left _ hj
  have ht : Fintype.card T ≤ 2^(u+R.w) := by
    rw [Fintype.card_prod,Walsh.card,Fintype.card_fin,pow_add]
    exact Nat.mul_le_mul_right _ sj
  have sparse : Shared.HSupply (f.prod (Flag.flat T)) c R.q R.b R.dim n (R.innerH c τ) :=
    fun X _ _ M h s σ bd => ((HDown.lift (R:=R) sp f R.w X M h s σ bd).mono ls).grow
      (Nat.mul_le_mul_right _ (by unfold innerH;omega))
  have small (j : ℕ) (bj : j ≤ R.w) : HRate (f.prod (Flag.flat T)) (walsh j) n (R.innerH c τ) :=
    ((Walsh.hsmaller w bj pt).mono le).grow (by unfold innerH;omega)
  rw [← add_assoc,← add_assoc]
  refine hreduce k R (by omega) ?_ ?_ ?_ sparse (small _ le_rfl) ?_ (small _ R.rest_le)
  · rw [Fintype.card_prod]
    exact Nat.mul_pos pos (lt_of_lt_of_le (by positivity) pt)
  · rw [Fintype.card_prod,add_assoc,pow_add]
    exact Nat.mul_le_mul card ht
  · change f.len*1 ≤ _
    simpa using len
  · intro a ha
    apply small
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 ha)) R.edge_le
end Panel
end
end Sharp

-- Sharp.HPanelStep
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {n m l : ℕ}

set_option synthInstance.maxSize 1024
variable {τ : ℕ}
open Marker
variable {p z H t a e C D u v s : ℕ}

variable {B c : ℕ}
open RowBatch

namespace Panel
theorem hstep (k : HKit C B c) (R : Panel C m) (dw : R.HDown c s u)
    (hs : s ≤ R.w.sqrt) (hw : HBatch R.w (R.w.sqrt*t) z H τ) :
    HBatch m (m.sqrt * (loss C B c * (t+1))) (z+(u+R.w+R.bits c)) H (R.rawH B c τ) := by
  let n := 7*(R.w.sqrt*(t+1))
  have w := R.hw'
  have hn : 1 ≤ n := by unfold n;rw [mul_add];omega
  have v := R.hraw (n:=n) k dw hw (by unfold n;rw [mul_add];omega)
    (by unfold n;rw [mul_add];omega)
  apply v.mono _ le_rfl le_rfl
  have h := R.charge (B:=B) (c:=c) (p:=c*n+1) (u:=0) (t:=n) hn
    (by rw [add_mul,one_mul];omega) (by simp) (Nat.le_mul_of_pos_left _ R.hg')
  exact h.trans (R.total le_rfl)

theorem hexact_child (hyp : HExactHyp s t τ) (e : l ≤ s) :
    HRate (Flag.flat Unit) (walsh l) (s.sqrt*t) τ := by
  apply (hyp l e).rate
  rw [Fintype.card_finset,Fintype.card_fin,mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sqrt_le_sqrt e))

theorem htiny (R : Panel C m) (hyp : HExactHyp R.w t τ) (v : R.edge.sqrt * t ≤ n) :
    HSmall (Flag.flat Unit) R.q R.b n τ := by
  intro j h
  have e : 2*j*R.b ≤ R.edge := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h)
  apply (hexact_child (s:=R.edge) (fun l w => hyp _ (w.trans R.edge_le)) e).mono v

theorem hcorrected (k : HKit C B c) (R : Panel C m)
    (hd : 1 ≤ D) (hf : D * (stages C R.r * H) ≤ R.g.sqrt)
    (hl : 1 ≤ H) (hu : H ≤ R.w.sqrt) (hc : 2^(c*R.q) ≤ R.w.sqrt)
    (hQ : D^2 ≤ 2*R.q) (hyp : HExactHyp R.w t τ)
    (hw : HBatch R.w (R.w.sqrt*(a+t/D)) z H τ) :
    HBatch m (m.sqrt * (loss C B c * (a+t/D+1))) (z+R.bits c) 1 (R.correctH B c H τ) := by
  let n := R.w.sqrt*(a+t/D+1)
  have cap : R.w.sqrt ≤ n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have eq : t ≤ D*(a+t/D+1) := by
    have v := Nat.lt_mul_div_succ t hd
    exact v.le.trans (Nat.mul_le_mul_left _ (by omega))
  have w : R.w.sqrt*t ≤ D*n := by
    apply (Nat.mul_le_mul_left _ eq).trans
    exact le_of_eq (by unfold n;ring)
  have v : R.edge.sqrt*t ≤ n := by
    apply (Nat.mul_le_mul_left _ eq).trans
    rw [←mul_assoc,mul_comm R.edge.sqrt]
    exact Nat.mul_le_mul_right _ (R.narrow hQ)
  have paid := R.hcorrect (n:=n) (t:=D*n) k (hc.trans cap) (Nat.le_mul_of_pos_left _ hd)
    (hw.mono (Nat.mul_le_mul_left _ (Nat.le_succ _)) le_rfl le_rfl)
    (R.htiny hyp v) ((hexact_child hyp le_rfl).mono w)
    ((hexact_child hyp R.rest_le).mono w)
  apply paid.mono _ le_rfl le_rfl
  apply (R.correction_cost B c hd hf hl (hu.trans cap)).trans
  exact R.total (Nat.le_mul_of_pos_left _ (by decide : 0<7))
end Panel
end
end Sharp

-- Sharp.HPanelCap
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {I : Type} {m : ℕ}

set_option synthInstance.maxSize 1024
variable {τ σ : ℕ}
open Marker
variable [Fintype I] [DecidableEq I] {f : Flag I} {H t b a e C u v s : ℕ}

variable {B c g : ℕ}
open RowBatch

namespace Panel
attribute [local irreducible] tower

theorem g_dim (R : Panel C m) : R.g ≤ tower 0 (m+2) :=
  le_trans ((Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos R.hr R.hr)).trans
      ((Nat.le_mul_of_pos_right _ R.hb).trans R.volume))) (tower.dim _)

theorem w_dim (R : Panel C m) : R.w ≤ tower (C+15) (m+2) := by
  have k := tower.const 2 (m+2)
  have v := tower.add' (tower.const C (m+2)) k
  exact tower.elevate (((Nat.le_mul_of_pos_left _ R.hg).trans R.bounded).trans
    (tower.mul' (tower.mul' k (tower.pow' v k)) (tower.dim _))) (by omega)

theorem r_dim (R : Panel C m) : R.r ≤ tower (C+15) (m+2) := R.width_large.trans R.w_dim
theorem b_dim (R : Panel C m) : R.b ≤ tower (C+15) (m+2) := R.width_bits.trans R.w_dim

theorem q_dim (R : Panel C m) : R.q ≤ tower (C+20) (m+2) :=
  tower.elevate (tower.mul' (tower.add' (tower.const C _) (tower.const 2 _)) R.r_dim) (by omega)

theorem d_dim (R : Panel C m) : R.dim ≤ tower (C+40) (m+2) := by
  have i := tower.const 1 (m+2)
  have t := tower.mul' (tower.mul' (tower.const C _) R.r_dim) R.r_dim
  have u := tower.mul' (tower.mul' (tower.const 2 _) (tower.mul' R.r_dim R.r_dim)) R.b_dim
  exact tower.elevate (tower.twicePow (tower.mul' R.g_dim (tower.add' (tower.add' i t) u))) (by omega)

theorem inner_cap (R : Panel C m) (c τ : ℕ) :
    R.innerH c τ ≤ capBits (C+c+120) (m+2) τ := by
  have s := tower.apply (tower.add' (tower.mul' (tower.const c _) R.q_dim) (tower.const 2 _)) 85
  have a := capBits.seed (m+2) τ
  have b := capBits.bigger R.w_dim τ
  exact capBits.upper (capBits.add (capBits.add (capBits.add (capBits.add
    (capBits.bigger s τ) a) b) a) b) (by omega)

theorem common_cap (R : Panel C m) (ht : σ ≤ capBits (C+c+120) (m+2) τ) :
    R.commonH c σ ≤ capBits (C+c+310) (m+2) τ := by
  have u := capBits.add ht (capBits.bigger (tower.mul' R.q_dim R.b_dim) τ)
  exact Shared.totalCap.cap (e:=C+c+130)
    (tower.elevate (tower.const c _) (by omega)) (tower.elevate R.d_dim (by omega))
    (tower.elevate R.q_dim (by omega)) (tower.elevate R.b_dim (by omega))
    (capBits.upper u (by omega))

theorem rect_cap (R : Panel C m) (B : ℕ) (ht : σ ≤ capBits e (m+2) τ) :
    rectH C B R.g R.r R.b σ ≤ capBits (C+B+e+80) (m+2) τ := by
  have o := tower.one (m+2)
  have k := tower.const 2 (m+2)
  have g := R.g_dim
  have root := (Nat.sqrt_le_self _).trans g
  have s := tower.add' root o
  have top := tower.add' ((Nat.div_le_self _ 2).trans g) s
  have f := tower.fct top
  have d := tower.mul' (tower.const B _) s
  have a := capBits.mul (tower.add' (tower.add' d f) o) (capBits.add ht (capBits.bigger o τ))
  have poly := capBits.add a (capBits.bigger (tower.mul' d f) τ)
  have sweep := capBits.mul (tower.const 3 _) (capBits.mul (tower.add' top o) (capBits.mul k poly))
  have y := capBits.mul (R.fast.trans root) (capBits.add (capBits.bigger g τ) sweep)
  have w := tower.mul' g (tower.mul' (tower.mul' R.r_dim R.r_dim) R.b_dim)
  exact capBits.upper (capBits.add y (capBits.bigger w τ)) (by omega)

def overheadHeight (C B c : ℕ) := 2*C+B+c+450

theorem raw_cap (R : Panel C m) (B c τ : ℕ) :
    R.rawH B c τ ≤ capBits (overheadHeight C B c) (m+2) τ := by
  have e := R.inner_cap c τ
  exact capBits.upper (capBits.add (R.rect_cap B (R.common_cap e)) e)
    (by unfold overheadHeight;omega)

theorem correct_cap (R : Panel C m) (B c τ : ℕ) (h : H ≤ R.w.sqrt) :
    R.correctH B c H τ ≤ capBits (overheadHeight C B c) (m+2) τ := by
  have e := capBits.seed (m+2) τ
  have s := R.common_cap (c:=c) (capBits.upper e (by omega))
  have u := h.trans ((Nat.sqrt_le_self _).trans R.w_dim)
  have j := capBits.add s (capBits.mul u (capBits.add
    (capBits.mul (tower.const 2 _) s) (capBits.bigger (tower.one _) τ)))
  exact capBits.upper (capBits.add (R.rect_cap B j) e) (by unfold overheadHeight;omega)
end Panel
end
end Sharp

-- Sharp.HLogReduction
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {n m : ℕ}

set_option synthInstance.maxSize 1024
variable {τ : ℕ}
open Filter
variable {z H t b e C P u B c g k : ℕ}
open Panel
attribute [local irreducible] tower

def HScale (L H m w z : ℕ) : Prop :=
  ∀ t h b τ : ℕ, HBatch w (w.sqrt*t) b h τ →
    HBatch m (m.sqrt*(L*(t+1))) (b+z) h (capBits H (m+2) τ)

def HLogReduction (L H : ℕ) (w z : ℕ → ℕ) : Prop :=
  Poly Nat.log2 w ∧ Poly id z ∧ Tendsto w atTop atTop ∧
    ∀ᶠ m in atTop, 1 ≤ w m ∧ w m ≤ m ∧ HScale L H m (w m) (z m)

def composeH (H e : ℕ) := max H (max e 1+1)+2

theorem composeH.le (h : n ≤ m) (H e τ : ℕ) :
    capBits H (m+2) (capBits e (n+2) τ) ≤ capBits (composeH H e) (m+2) τ := by
  have d : m+2 ≤ tower 0 (m+2) := by rw [tower_zero]
  exact capBits.upper (capBits.apply d (capBits.le (le_refl e)
    (Nat.add_le_add_right h 2) (le_refl τ)) H) (by unfold composeH;omega)

namespace Panel
theorem hnarrow_scale (k : HKit C B c) (ch : 2318 ≤ P) (R : Panel C m)
    (e : R.r = m.log2) (d : R.b = Narrow.side C c P R.r) (j : R.g = Narrow.rep C c P m) :
    HScale (loss C B c) (overheadHeight C B c) m (Narrow.width C c P m) (Narrow.extra C c P m) := by
  have w : Narrow.width C c P m = R.w := by unfold Narrow.width Panel.w Panel.q; rw [d,e]
  have z : Narrow.extra C c P m =
      (2^(c*R.q)+R.sparseBits c+2)^P + R.w + R.bits c := by
    unfold Panel.sparseBits Panel.bits RowBatch.overhead
    rw [←w,j,d]
    unfold Panel.q
    rw [e]
    rfl
  have u : (c*R.q+1)^P ≤ R.w.sqrt := by
    rw [Nat.le_sqrt,←pow_two]
    exact le_trans (le_of_eq d.symm) R.width_bits
  rw [w,z]
  intro t h b τ hw
  exact (R.hstep k (HDown.fast k R ch) u hw).grow (R.raw_cap ..)

theorem hlogarithmic (k : HKit C B c) (ch : 2318 ≤ P) :
    HLogReduction (loss C B c) (overheadHeight C B c) (Narrow.width C c P) (Narrow.extra C c P) := by
  refine ⟨Narrow.width_poly ..,Narrow.extra_poly ..,?_,?_⟩
  · apply tendsto_atTop.mpr
    intro j
    filter_upwards [Narrow.build C c P,logTop.eventually (eventually_ge_atTop j)] with m h z
    obtain ⟨R,e,d,g⟩ := h
    have w : Narrow.width C c P m = R.w := by unfold Narrow.width Panel.w Panel.q; rw [d,e]
    rw [w]
    exact le_trans (e.symm ▸ z : j ≤ R.r) R.width_large
  · filter_upwards [Narrow.build C c P,(Narrow.width_poly C c P).small] with m h le
    obtain ⟨R,e,d,g⟩ := h
    refine ⟨?_,le,hnarrow_scale k ch R e d g⟩
    have w : Narrow.width C c P m = R.w := by unfold Narrow.width Panel.w Panel.q; rw [d,e]
    rw [w]
    exact R.pos_w

namespace Long
theorem hord (k : HKit C B c) : ∀ᶠ m : ℕ in atTop,
    ∃ w z : ℕ, 1 ≤ w ∧ w < m ∧ w^depth C c ≤ m^(depth C c-1) ∧
      z^depth C c ≤ m^(depth C c-1) ∧ HScale (loss C B c) (overheadHeight C B c) m w z := by
  filter_upwards [fits C c 1 (le_refl 1)] with m h
  obtain ⟨R,fit⟩ := h
  refine ⟨R.w,0 + R.w + R.bits c,R.pos_w,fit.smaller,
    (Nat.pow_le_pow_left (Nat.le_add_left ..) _).trans fit.size,?_,?_⟩
  · rw [zero_add,add_comm]; exact fit.size
  · intro t h b τ hw
    exact (R.hstep k (HDown.direct R c) fit.sparse hw).grow (R.raw_cap ..)
end Long
end Panel
end
end Sharp
