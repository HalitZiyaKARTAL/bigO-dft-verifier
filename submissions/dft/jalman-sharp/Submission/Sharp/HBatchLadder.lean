import Submission.Sharp.HThin
import Submission.Sharp.HClockCost
import Submission.Sharp.HLogReduction
import Submission.Sharp.SharpWalsh

set_option autoImplicit false

-- Sharp.HScheduleCost
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {X I J : Type} {n m l : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
set_option synthInstance.maxSize 1024
variable {τ : ℕ}

namespace Clock
def HProduct : Prop :=
  ∃ C e : ℕ, 1 ≤ C ∧
    ∀ (m t h d τ : ℕ), 1 ≤ h → h ≤ d → C*d^2 ≤ m → 1 ≤ t → HExactHyp m t τ →
    ∀ (X : Type) [Fintype X] [DecidableEq X], Fintype.card X ≤ 2^(2*m) →
    ∀ V : Fin (h*h) → Matrix X X ℚ, (∀ i, HBound (V i) 0) →
    (∀ i, V i * V i = 1) → (∀ i j, V i * V j = V j * V i) →
    (∀ w, w.length ≤ C*h → supportBound (word V w) (2^d)) →
    HReady X (word V (List.finRange (h*h))) e m (C*d*t) (capBits e (m+2) τ)

theorem word_height [Fintype X] [DecidableEq X] {V : I → Matrix X X ℚ}
    (u : ∀ i, HBound (V i) τ) (w : List I) :
    HBound (word V w) (powHeight (Fintype.card X) w.length τ) := by
  induction w with
  | nil => exact HBound.one
  | cons i w ih =>
    apply ((u i).mul ih).grow
    rw [List.length_cons,powHeight,powHeight,pow_succ]
    have p : 1 ≤ (Fintype.card X+Fintype.card X+1)^w.length := Nat.one_le_pow _ _ (by omega)
    generalize (Fintype.card X+Fintype.card X+1)^w.length = b at *
    nlinarith [Nat.mul_le_mul_left (Fintype.card X*(τ+1)) p]
end Clock

namespace Schedule
open Clock Cluster
variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] {k r t e a P : ℕ}
    {F : Fin k → Matrix X X ℚ} {s : Step I X}

attribute [local irreducible] tower

theorem Step.ValidBounded.height (h : s.ValidBounded F P) (v : ∀ i, HBound (F i) 0)
    (cap : Fintype.card X ≤ 2^(2*m)) (small : P ≤ m) : HBound s.R (tower 24 (m+2)) := by
  obtain ⟨_,_,_,n,M,w,l,_,b,r,u⟩ := h
  rw [u]
  have a : m ≤ tower 0 (m+2) := by rw [tower_zero]; omega
  have g := tower.const 2 (m+2)
  have i := tower.const 1 (m+2)
  have z := cap.trans (tower.pow' g (tower.mul' g a))
  have f := tower.add' (tower.add z z) i
  have e (j : Fin n) : HBound (word F (w j)) (tower 16 (m+2)) := by
    apply (word_height v _).grow
    rw [powHeight,zero_add,mul_one]
    exact Cluster.Size.depth (tower.pow' f ((r j).trans (small.trans a))) (by omega)
  have t (j : Fin n) : HBound (M j) 1 := b j
  apply (HBound.all (fun j => (t j).kron (e j))).grow
  rw [Fintype.card_fin]
  exact Cluster.Size.depth (tower.mul' (l.trans (tower.pow' g (small.trans a)))
    (tower.add' (tower.add' i (le_refl (tower 16 (m+2)))) i)) (by omega)

theorem Step.hextend [Fintype J] [DecidableEq J] {f : Flag J}
    (s : Step I X) (h : HFlagged f s.R n τ) : HFlagged f s.inside n τ := by
  let i : (s.active × X) → (I × X) := fun y => (y.1.val,y.2)
  have inj : Function.Injective i := by
    intro a b e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (@Prod.snd I X) e)
  apply HFlagged.extend i inj
  · apply h.of_eq
    ext ⟨a,x⟩ ⟨b,y⟩
    simp [i,inside,a.property,b.property]
  · rintro ⟨a,x⟩ ⟨b,y⟩ nz
    have hb : b ∈ s.active := by
      by_contra out
      simp [i,inside,a.property,out] at nz
    exact ⟨(⟨b,hb⟩,y),rfl⟩
  · rintro ⟨a,x⟩ out ⟨b,y⟩
    have ha : a ∉ s.active := fun e => out ⟨(⟨a,e⟩,x),rfl⟩
    simp only [inside,Matrix.of_apply,dite_eq_right ha]
    split
    · exact Weak.one
    · exact Weak.zero
  · rintro ⟨a,x⟩ out ⟨b,y⟩ nz
    have ha : a ∉ s.active := fun e => out ⟨(⟨a,e⟩,x),rfl⟩
    by_contra ne
    simp [inside,ha,ne] at nz

theorem Step.hbudget (s : Step I X) (u : Sparse s.mono 1) (b : HBound s.mono 1) (h : HPrice s.R n a τ) :
    HBudget s.eval (s.active.card * Fintype.card X * n) a (1+τ) := by
  obtain ⟨J,fj,dj,f,p,q,w,g⟩ := h.budget
  have v := ((u.hcheap b).copyRight X).flag f
  rw [mul_zero,mul_zero] at v
  rw [Fintype.card_prod,Fintype.card_coe] at g
  exact (v.mul (s.hextend g)).budget p q w (by rw [zero_add])

theorem hbook (S : List (Step I X))
    (h : ∀ z ∈ S, HBudget z.eval (z.active.card * Fintype.card X * n) a τ) :
    HBudget (S.map Step.eval).prod
      ((S.map fun z => z.active.card).sum * Fintype.card X * n) (a^S.length) (S.length*τ) := by
  induction S with
  | nil => simpa using (HCircuit.one (X:= I × X)).budget_one
  | cons z S ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.prod_cons,List.length_cons,pow_succ',Nat.succ_mul,add_comm (S.length*τ),
      add_mul,add_mul]
    exact (h z (List.mem_cons_self ..)).mul (ih (fun j hj => h _ (List.mem_cons_of_mem _ hj)))
end Schedule
end
end Sharp

-- Sharp.HScheduleClock
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {X I : Type} {m : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
set_option synthInstance.maxSize 1024
variable {τ : ℕ}

namespace Schedule
open Clock Cluster

theorem hclockProduct (short : ShortBounded) (adj : HAdjacent) :
    Clock.HProduct := by
  obtain ⟨C,hc,sh⟩ := short
  obtain ⟨B,e,hb,sp⟩ := hthin adj
  let D := B*(C+1)^2
  refine ⟨D,e+34,Nat.mul_pos hb (Nat.pow_pos (Nat.succ_pos C)),?_⟩
  intro m t r d τ r1 rd fit ht hyp X _ _ cap V v sq co words
  obtain ⟨cd,rr,small⟩ := clock_fit hb hc rd fit
  obtain ⟨I,fi,di,S,pos,ci,len,vol,valid,eq⟩ := sh r r1 X V sq co
  have ci' : Fintype.card I ≤ 2^m := ci.trans (Nat.pow_le_pow_right (by decide) rr)
  have hsz (s : Step I X) : Fintype.card (s.active × X) ≤ 2^(3*m) := by
    rw [Fintype.card_prod,Fintype.card_coe,show 3*m=m+2*m by omega,pow_add]
    exact Nat.mul_le_mul ((card_le_univ _).trans ci') cap
  have one (z : Step I X) (hz : z ∈ S) :
      HBudget z.eval (z.active.card * Fintype.card X * (B*(C*r+d)*t)) (tower e (m+2)) (1+capBits (e+24) (m+2) τ) := by
    have h := valid z hz
    have u := h.valid.sparse (d:=d) (fun w hw => words w (hw.trans (Nat.mul_le_mul_right _ cd)))
    have w := h.height v cap ((Nat.le_mul_of_pos_right _ r1).trans rr)
    exact z.hbudget h.1 h.2.1 (sp m t (C*r+d) τ 24 (by omega) small ht hyp _ _ (hsz z) u w).price
  have u := hbook S one
  rw [eq] at u
  have hh := active_bound S vol
  have q := u.fold (m:=Fintype.card X * (D*d*t)) pos (by
    calc
      _ ≤ C * Fintype.card I * Fintype.card X * (B*(C*r+d)*t) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh)
      _ = Fintype.card I * (Fintype.card X * (C*(B*(C*r+d)*t))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (clock_price rd)))
  have cm : C ≤ m := (Nat.le_mul_of_pos_right _ r1).trans ((Nat.le_mul_of_pos_right _ r1).trans rr)
  have rm : r ≤ m := (Nat.le_mul_of_pos_left _ (Nat.mul_pos hc r1)).trans rr
  refine (((q.price le_rfl).mono le_rfl ((clock_labels C r m e _ _ cm rm len ci').trans
    (tower.depth _ (by omega)))).grow ?_).ready
  have x : C ≤ tower 2 (m+2) := (cm.trans (Nat.le_add_right _ _)).trans (tower.input ..)
  have y : r.log2+1 ≤ tower 0 (m+2) := by
    have := Nat.log2_le_self r; rw [tower_zero]; omega
  have z : (r.log2+1)^2 ≤ tower 2 (m+2) := by rw [pow_two];exact tower.mul y y
  have p : S.length ≤ tower 7 (m+2) := len.trans (tower.pow' (tower.const 2 _) (tower.mul x z))
  exact capBits.upper (capBits.mul p (capBits.add (capBits.bigger (tower.const 1 _) τ)
      (le_refl (capBits (e+24) (m+2) τ)))) (by omega)
end Schedule
end
end Sharp

-- Sharp.HClockInterior
namespace Sharp.Clock
open Finset
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
variable {τ : ℕ}
variable {X : Type} [Fintype X] [DecidableEq X] {h m k : ℕ}

omit [Fintype X] in
theorem parity_height (s t : Finset X) : Weak 0 (parity s t) := by
  simpa [parity] using (Weak.one (t:=0)).neg.pow (s ∩ t).card

theorem group_height (m h k : ℕ) (i : Fin (h*h)) : HBound (groups m h k i) 0 := by
  intro x y
  simp only [groups,gate,Matrix.of_apply]
  split
  · exact parity_height ..
  · exact Weak.zero

def HInterior : Prop :=
  ∃ C e : ℕ, 1 ≤ C ∧
    ∀ (m t h k l τ : ℕ), 1 ≤ h → h ≤ m → 1 ≤ k → k ≤ 2^l → m ≤ h*h*k →
    C*((2*C+l)*h)^2 ≤ m → 1 ≤ t → HExactHyp m t τ →
    HReady _ (openClock (Fin m) h) e m (C*((2*C+l)*h)*t) (capBits e (m+2) τ)

theorem hinterior (hyp : HProduct) : HInterior := by
  obtain ⟨C,e,hc,p⟩ := hyp
  refine ⟨C,e,hc,?_⟩
  intro m t h k l τ hh hm hk kl fit md ht a
  let d := (2*C+l)*h
  have hd : h ≤ d := Nat.le_mul_of_pos_left h (by omega)
  have work := p m t h d τ hh hd md ht a _ (volume_le hm)
    (groups m h k) (group_height m h k) (fun _ => gate_square _ _) (groups_comm m h k)
    (words (group m k) (groups_small m hk) hk kl)
  obtain ⟨I,fi,di,f,g,pos,card,len,bound,cost⟩ := work
  refine ⟨I,fi,di,f,g,pos,card,len,?_,cost⟩
  rw [← groups_word hk fit]
  exact bound.mul (HFlagged.diagonal f fun x => parity_height univ x.2)
end
end Sharp.Clock

-- Sharp.HClockSmall
namespace Sharp.Clock
open Finset
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
variable {τ : ℕ}

attribute [local irreducible] tower
variable {h m : ℕ}

def HPrice (a b e m t τ : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (f : Flag I) (g : ℕ),
    0 < Fintype.card I ∧ Fintype.card I ≤ tower e (m+2) ∧ f.len ≤ tower e (m+2) ∧
    HFlagged f (walsh m) g (capBits e (m+2) τ) ∧ a*g ≤ Fintype.card I * 2^m * m.sqrt * (a*b+t)
variable {a b e e' p t : ℕ}

theorem hlarge_price {c : ℕ}
    (bh : HReady _ (bridge (Fin m) m) e m b (tower e (m+2)))
    (op : HReady _ (openClock (Fin m) h) e' m c (capBits e' (m+2) τ))
    (ph : 1 ≤ h) (hm : h ≤ m)
    (le : a*(2*((b+2)*m+h*c)) ≤ h*m.sqrt*(a*p+t)) :
    HPrice a p (max e e'+12) m t τ := by
  obtain ⟨I,fi,di,f,n,pos,card,len,work,cost⟩ := bh
  obtain ⟨J,fj,dj,g,n',pos',card',len',work',cost'⟩ := op
  rw [volume] at cost cost'
  let _ : NeZero h := ⟨Nat.ne_of_gt ph⟩
  have bnd := hcombine hm (work.mono cost) (work'.mono cost')
  refine ⟨(I × J) × Fin h,inferInstance,inferInstance,_,_,?_,?_,?_,bnd.grow ?_,?_⟩
  · simp only [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_pos (Nat.mul_pos pos pos') ph
  · rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin]
    exact tower.elevate (tower.mul (tower.mul' card card')
      ((hm.trans (Nat.le_add_right _ 2)).trans (tower.input _ _))) (by omega)
  · change f.len * g.len * 1 ≤ _
    rw [mul_one]
    exact (tower.mul' len len').trans (tower.depth _ (by omega))
  · have u := capBits.bigger (tower.fct (tower.dim m)) τ
    have v := capBits.add (capBits.add (capBits.add u
      (capBits.bigger (le_refl (tower e (m+2))) τ)) u) (le_refl (capBits e' (m+2) τ))
    exact capBits.upper (capBits.add (capBits.add v (capBits.bigger (tower.dim m) τ)) v) (by omega)
  · rw [Fintype.card_prod _ (Fin h),Fintype.card_fin]
    have z := Nat.mul_le_mul_left (Fintype.card (I × J)*2^m) le
    linarith only [z]

theorem hbase_price (pm : 1 ≤ m) (large : 2^m ≤ b) : HPrice a b e m t τ := by
  let f := Flag.flat Unit
  have u : 1 ≤ tower e (m+2) := le_trans (by omega) (tower.input _ _)
  have v := (HCircuit.dense (HBound.walsh (t:=capBits e (m+2) τ) m)).flag f
  rw [Fintype.card_finset,Fintype.card_fin] at v
  refine ⟨Unit,inferInstance,inferInstance,f,_,Fintype.card_pos,by simpa using u,u,v,?_⟩
  simp only [Fintype.card_unit,one_mul]
  have h := Nat.mul_le_mul_left (a*2^m) large
  have w := Nat.mul_le_mul_left (a*b*2^m) (show 1 ≤ m.sqrt from Nat.sqrt_pos.mpr pm)
  have q := Nat.zero_le (2^m*m.sqrt*t)
  linarith only [h,w,q]

theorem hsmall_uniform (ip : HInterior) (bd : HBoundary) :
    ∃ e : ℕ, ∀ a : ℕ, 1 ≤ a → ∃ b : ℕ,
      ∀ m t τ : ℕ, 1 ≤ m → 1 ≤ t → HExactHyp m t τ → HPrice a b e m t τ := by
  obtain ⟨C,e',hc,inter⟩ := ip
  obtain ⟨B,e,bound⟩ := bd
  refine ⟨max e e'+12,?_⟩
  intro a ha
  obtain ⟨p,s⟩ := choose_power a C
  let b := max ((B+2)*8*2^p) (2^(2^p*2^p))
  refine ⟨b,?_⟩
  intro m t τ pm pt hyp
  by_cases large : 2^p ≤ m.sqrt
  · obtain ⟨h,ph,hm,le,fit,vol⟩ := choose_clock large
    have ready := inter m t h (2^(2*p+2)) (2*p+2) τ ph hm (by exact Nat.one_le_pow _ _ (by decide)) le_rfl fit
      (choice_width ha hc s le) pt hyp
    refine hlarge_price (bound m pm) ready ph hm ((choice_price s le vol t B).trans ?_)
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (le_max_left _ _)) _)
  exact hbase_price pm ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.sqrt_lt.mp (lt_of_not_ge large)).le).trans (le_max_right _ _))
end
end Sharp.Clock

-- Sharp.HClockBase
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {I : Type} {m : ℕ}

set_option synthInstance.maxSize 1024
variable {τ : ℕ}

def HInitial (e : ℕ) : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∃ B : ℕ, 1 ≤ B ∧
  ∀ m t τ : ℕ, 1 ≤ m → 1 ≤ t → HExactHyp m t τ →
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (f : Flag I),
    0 < Fintype.card I ∧ Fintype.card I ≤ tower e (m+2) ∧
    f.len ≤ tower e (m+2) ∧ HRate f (walsh m) (m.sqrt*(B+t/a)) (capBits e (m+2) τ)

theorem hinitial : ∃ e, HInitial e := by
  obtain ⟨e,h⟩ := Clock.hsmall_uniform
    (Clock.hinterior (Schedule.hclockProduct Schedule.shortBounded hadjacency)) (Clock.hboundary Clock.hselector)
  refine ⟨e,?_⟩
  intro a ha
  obtain ⟨B,w⟩ := h a ha
  refine ⟨B+1,by omega,?_⟩
  intro m t τ hm ht wht
  obtain ⟨I,fi,di,f,g,pos,bnd,len,v,le⟩ := w _ _ _ hm ht wht
  refine ⟨I,fi,di,f,pos,bnd,len,v.rate ?_⟩
  rw [Fintype.card_finset,Fintype.card_fin]
  apply Nat.le_of_mul_le_mul_left _ (show 0<a from ha)
  apply le.trans
  have u : a*B+t ≤ a*(B+1+t/a) := by
    have := Nat.mod_add_div t a
    have := Nat.mod_lt t ha
    rw [mul_add,mul_add,mul_one]
    omega
  exact (Nat.mul_le_mul_left _ u).trans (le_of_eq (by ring))
end
end Sharp

-- Sharp.HCompression
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {I : Type} {n m : ℕ}

set_option synthInstance.maxSize 1024
variable {τ : ℕ}
open Filter
variable {p z H t b a e u v s g : ℕ}
variable {L : ℕ} {f h w z : ℕ → ℕ}

def HSaves (z h : ℕ → ℕ) : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∃ b e : ℕ, ∀ m t τ : ℕ, 1 ≤ m → 1 ≤ t → HExactHyp m t τ →
    HBatch m (m.sqrt*(b+t/a)) (z m) (h m) (capBits e (m+2) τ)

theorem hbase_range {z₀ : ℕ} (pm : 1 ≤ m) (h : m ≤ n) (ph : 1 ≤ H) :
    HBatch m (m.sqrt*(2^n+u)) z₀ H τ := by
  apply HBatch.dense _ ph
  exact (Nat.pow_le_pow_right (by decide : 0<2) h).trans ((Nat.le_add_right ..).trans
    (Nat.le_mul_of_pos_left _ (Nat.sqrt_pos.mpr pm)))

namespace HSaves

theorem tail (pos : ∀ m, 1 ≤ h m)
    (work : ∀ a : ℕ, 1 ≤ a → ∃ b e : ℕ, ∀ᶠ m : ℕ in atTop,
     ∀ t τ : ℕ, 1 ≤ t → HExactHyp m t τ → HBatch m (m.sqrt*(b+t/a)) (z m) (h m) (capBits e (m+2) τ)) : HSaves z h := by
  intro a ha
  obtain ⟨b,e,p⟩ := work a ha
  obtain ⟨M,hM⟩ := eventually_atTop.mp p
  refine ⟨max (2^M) b,e,?_⟩
  intro m t τ pm pt hyp
  by_cases e : M ≤ m
  · exact (hM m e t τ pt hyp).mono
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (le_max_right ..) _)) le_rfl le_rfl
  exact (hbase_range pm (le_of_not_ge e) (pos _)).mono
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (le_max_left ..) _)) le_rfl le_rfl

theorem step (hl : 1 ≤ L) (red : HLogReduction L H w z) (pos : ∀ m, 1 ≤ h m)
    (s : HSaves f h) :
    HSaves (fun m => f (w m) + z m) (fun m => h (w m)) := by
  apply tail (fun _ => pos _)
  intro a ha
  obtain ⟨b,e,hb⟩ := s (a*L) (Nat.mul_pos ha hl)
  refine ⟨L*(b+1),composeH H e,?_⟩
  filter_upwards [red.2.2.2] with m e
  intro t τ pt hyp
  obtain ⟨pw,wm,scale⟩ := e
  exact ((scale _ _ _ _ (hb _ t τ pw pt (hyp.restrict wm))).mono
    (Nat.mul_le_mul_left _ (saving ha hl ..)) le_rfl le_rfl).grow (composeH.le wm ..)

theorem larger {y v : ℕ → ℕ} (s : HSaves f h) (pos : ∀ m, 1 ≤ v m)
    (le : ∀ᶠ m in atTop, f m ≤ y m ∧ h m ≤ v m) : HSaves y v := by
  apply tail pos
  intro a ha
  obtain ⟨b,e,hb⟩ := s a ha
  refine ⟨b,e,?_⟩
  filter_upwards [le,eventually_ge_atTop 1] with m h pm
  intro t τ pt hyp
  exact (hb _ _ _ pm pt hyp).mono le_rfl h.1 h.2

theorem initial_tower (g : HInitial e) :
    HSaves (fun m => tower e (big 1 m)) (fun m => tower e (big 1 m)) := by
  intro a ha
  obtain ⟨b,_,u⟩ := g a ha
  refine ⟨b,e,?_⟩
  intro m t τ pm pt hyp
  obtain ⟨I,fi,di,f,pos,card,len,v⟩ := u m t τ pm pt hyp
  simp only [big,pow_one]
  exact ⟨I,fi,di,f,pos,card.trans Nat.lt_two_pow_self.le,len,v⟩
end HSaves
end
end Sharp

-- Sharp.HFlagShort
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {m : ℕ}

set_option synthInstance.maxSize 1024

open Filter
variable {z H t b e C P u v s B c g : ℕ}
variable {L : ℕ} {h w z : ℕ → ℕ}

theorem level.hsmaller (red : HLogReduction L H w z) (e P : ℕ) :
    ∀ᶠ m in atTop, level (e+1) P (w (w m)) ≤ tower e m := by
  filter_upwards [two_logs red.1 red.2.2.1 P,eventually_ge_atTop 1] with m h pos
  have v := (Nat.pow_le_pow_right (by decide : 0<2) h).trans
    (Nat.log2_self_le (show m ≠ 0 from by omega))
  unfold level
  rw [Nat.add_comm e 1,←tower.comp]
  exact tower.mono e v

theorem HSaves.compress (hl : 1 ≤ L) (red : HLogReduction L H w z)
    (sv : HSaves (level (e+1) P) (level (e+1) P)) :
    ∃ Q : ℕ, HSaves (level e Q) (level e Q) := by
  have add := red.1.from_log.chain (red.2.1.pull red.2.2.1)
  obtain ⟨Q,b⟩ := ((Poly.self id).add add).add red.2.1
  have sh := (sv.step hl red (level.one _ _)).step hl red (fun _ => level.one ..)
  refine ⟨Q,sh.larger (level.one _ _) ?_⟩
  filter_upwards [b,level.hsmaller red e P] with m h v
  have u : level (e+1) P (w (w m)) + z (w m) + z m ≤ level e Q m := by
    apply (Nat.add_le_add_right ((Nat.add_le_add_right v _).trans (tower.increment ..)) _).trans
    exact (tower.increment ..).trans (tower.mono _ h)
  exact ⟨u, (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans u)⟩

theorem HSaves.endpoints (hl : 1 ≤ L) (red : HLogReduction L H w z)
    (sv : HSaves (level e P) (level e P)) :
    ∃ Q, HSaves (big Q) (big Q) := by
  induction e generalizing P with
  | zero => exact ⟨P,sv⟩
  | succ e ih =>
    obtain ⟨Q,u⟩ := sv.compress hl red
    exact ih u

theorem hsaves_poly (kit : HKit C B c) (ch : 2318 ≤ P) :
    ∃ Q, HSaves (big Q) (big Q) := by
  obtain ⟨e,h⟩ := hinitial
  exact HSaves.endpoints (e:=e) (P:=1) (Panel.hloss ..) (Panel.hlogarithmic kit ch)
    (HSaves.initial_tower h)

theorem hshort_flags (kit : HKit C B c) (ch : 2318 ≤ P) :
    ∃ Q, HSaves (big Q) (fun m => big Q m.log2) := by
  obtain ⟨j,h⟩ := hsaves_poly kit ch
  have red := Panel.hlogarithmic kit ch
  have s := h.step (Panel.hloss ..) red (big_pos _)
  obtain ⟨u,bu⟩ := red.1.bigOf j
  obtain ⟨v,bv⟩ := (red.1.from_log.bigOf j).add red.2.1
  refine ⟨max u v,s.larger (fun _ => big_pos ..) ?_⟩
  filter_upwards [bu,bv] with m g t
  exact ⟨t.trans (big_mono (le_max_right ..) le_rfl),g.trans (big_mono (le_max_left ..) le_rfl)⟩
end
end Sharp

-- Sharp.HExactSavings
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {m : ℕ}

set_option synthInstance.maxSize 1024
variable {τ : ℕ}
open Filter
variable {p z t b a e C P u v s B c k : ℕ}
variable {h w z : ℕ → ℕ}

attribute [local irreducible] tower
open Panel Panel.Long

def HBefore (m t τ : ℕ) := HExactHyp (m-1) t τ

theorem HBefore.earlier {j : ℕ} (h : HBefore m t τ) (e : j < m) : HExactHyp j t τ :=
  HExactHyp.restrict h (by omega)

theorem HBefore.restrict {j : ℕ} (h : HBefore m t τ) (e : j ≤ m) : HBefore j t τ :=
  HExactHyp.restrict h (by omega)

def HExactSaves (z : ℕ → ℕ) : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∃ b e : ℕ, ∀ m t τ : ℕ, 1 ≤ m → 1 ≤ t → HBefore m t τ →
    HBatch m (m.sqrt*(b+t/a)) (z m) 1 (capBits e (m+2) τ)

theorem HExactSaves.tail
    (work : ∀ a : ℕ, 1 ≤ a → ∃ b e : ℕ, ∀ᶠ m : ℕ in atTop,
     ∀ t τ : ℕ, 1 ≤ t → HBefore m t τ → HBatch m (m.sqrt*(b+t/a)) (z m) 1 (capBits e (m+2) τ)) : HExactSaves z := by
  intro a ha
  obtain ⟨b,e,p⟩ := work a ha
  obtain ⟨M,hM⟩ := eventually_atTop.mp p
  refine ⟨max (2^M) b,e,?_⟩
  intro m t τ pm pt hyp
  by_cases e : M ≤ m
  · exact (hM m e t τ pt hyp).mono
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (le_max_right ..) _)) le_rfl le_rfl
  exact (hbase_range pm (le_of_not_ge e) (le_refl 1)).mono
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (le_max_left ..) _)) le_rfl le_rfl

theorem hcorrection_saves (k : HKit C B c)
    (s : HSaves (big P) (fun m => big P m.log2)) :
    HExactSaves (big (P+1)) := by
  apply HExactSaves.tail
  intro a ha
  have hl := hloss C B c
  have hd := Nat.mul_pos ha hl
  obtain ⟨b,e,hb⟩ := s _ hd
  refine ⟨loss C B c * (b+1),composeH (overheadHeight C B c) e,?_⟩
  filter_upwards [fits C c P hd] with m fit
  intro t τ pt hyp
  obtain ⟨R,h⟩ := fit
  have child := hyp.earlier h.smaller
  have w := hb R.w t τ R.pos_w pt child
  have v := R.hcorrected k hd h.stages (big_pos ..) h.height h.sparse h.privateSize
    (child.grow (by
      have u := tower.input e (R.w+2)
      exact (Nat.le_succ τ).trans
        (Nat.le_mul_of_pos_left (τ+1) (show 0 < tower e (R.w+2) by omega)))) w
  exact ((v.mono (Nat.mul_le_mul_left _ (saving ha hl ..)) (Fit.budget h) le_rfl).grow
    (R.correct_cap B c _ h.height)).grow (composeH.le h.smaller.le ..)

theorem hexact_saves (k : HKit C B c) : ∃ P, HExactSaves (big P) := by
  obtain ⟨P,h⟩ := hshort_flags k (le_refl 2318)
  exact ⟨P+1,hcorrection_saves k h⟩
end
end Sharp

-- Sharp.HBatchLadder
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {m : ℕ}

set_option synthInstance.maxSize 1024
variable {τ ξ : ℕ}
open Filter
variable {p z H t b a e C D P u s B c r g : ℕ}
variable {L : ℕ} {h w z : ℕ → ℕ}
open Panel

def HPowerReduction (L D H : ℕ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∃ w z : ℕ, 1 ≤ w ∧ w < m ∧
    w^D ≤ m^(D-1) ∧ z^D ≤ m^(D-1) ∧ HScale L H m w z

def HLadder (d e K : ℕ) : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∃ b ξ : ℕ,
  ∀ T m t τ : ℕ, 1 ≤ T → 1 ≤ m → m ≤ T^d → 1 ≤ t → HBefore m t τ →
    HBatch m (m.sqrt*(b+t/a)) (K*T^e) 1 (capBits ξ (m+2) τ)

namespace HLadder
variable {d K T : ℕ}

theorem start (sv : HExactSaves (big P)) (D : ℕ) :
    HLadder D (D*(P+1)) (3^P) := by
  intro a ha
  obtain ⟨b,ξ,p⟩ := sv a ha
  refine ⟨b,ξ,?_⟩
  intro T m t τ pos pm bound pt hyp
  apply (p m t τ pm pt hyp).mono le_rfl _ le_rfl
  have u : 1 ≤ T^D := Nat.one_le_pow _ _ pos
  unfold big
  apply (Nat.pow_le_pow_left (show m+2 ≤ 3*T^D from by omega) P).trans
  rw [mul_pow,←pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (Nat.mul_le_mul_left _ (Nat.le_succ _)))

theorem next (hl : 1 ≤ L) (hd : 1 ≤ D) (red : HPowerReduction L D H)
    (lo : D ≤ d) (hi : d ≤ e) (sv : HLadder d e K) : HLadder (d+1) e (K+1) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp red
  intro a ha
  obtain ⟨b,ξ,hb⟩ := sv (a*L) (Nat.mul_pos ha hl)
  refine ⟨max (L*(b+1)) (2^M),composeH H ξ,?_⟩
  intro T m t τ pos pm cap pt hyp
  by_cases u : M ≤ m
  · obtain ⟨w,z,pw,small,r,s,g⟩ := hM m u
    have child := hb T w t τ pos pw (Ladder.fit hd lo pos cap r) pt (hyp.restrict small.le)
    apply ((g _ _ _ _ child).grow (composeH.le small.le ..)).mono _ _ le_rfl
    · exact Nat.mul_le_mul_left _ ((saving ha hl ..).trans (Nat.add_le_add_right
        (le_max_left ..) _))
    · rw [add_mul,one_mul]
      exact Nat.add_le_add_left ((Ladder.fit hd lo pos cap s).trans (Nat.pow_le_pow_right pos hi)) _
  · exact (hbase_range pm (le_of_not_ge u) (le_refl 1)).mono
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (le_max_right ..) _)) le_rfl le_rfl

theorem climb (hl : 1 ≤ L) (hd : 1 ≤ D) (red : HPowerReduction L D H)
    (start : HLadder D e K) (lo : D ≤ d) (hi : d ≤ e+1) :
    ∃ K', HLadder d e K' := by
  induction lo with
  | refl => exact ⟨K,start⟩
  | @step d h ih =>
    obtain ⟨x,b⟩ := ih (by omega)
    exact ⟨x+1,next hl hd red h (by omega) b⟩

theorem close (sv : HLadder (e+1) e K) : HExactSaves id := by
  apply HExactSaves.tail
  intro a ha
  obtain ⟨b,ξ,p⟩ := sv a ha
  refine ⟨b,ξ,?_⟩
  filter_upwards [Dyadic.squeeze (show 1 ≤ e+1 by omega) K,eventually_ge_atTop 1] with m le pm
  intro t τ pt hyp
  exact (p _ m t τ (Dyadic.hroof ..) pm (Dyadic.high (by omega) _) pt hyp).mono le_rfl le le_rfl
end HLadder

theorem hcheap_batch : HExactSaves id := by
  obtain ⟨C,B,c,kit⟩ := htoolkit
  obtain ⟨P,sv⟩ := hexact_saves kit
  let D := Long.depth C c
  have red : HPowerReduction (loss C B c) D (overheadHeight C B c) := Long.hord kit
  obtain ⟨K,lad⟩ := HLadder.climb (hloss ..) (Long.depth_pos ..) red (HLadder.start sv D)
    (d:=D*(P+1)+1) (by rw [mul_add,mul_one];omega) le_rfl
  exact HLadder.close lad
end
end Sharp
