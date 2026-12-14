import Submission.SparseWalsh
import Submission.SpinPlan
import Submission.WeightedAdjacencyClosed

section


namespace Pro8.Label
open Finset Pro8.JointSelector Pro8.ListCode64 Pro8.CodedWalsh
open Pro8.Shear (field field_lt update change_here)
noncomputable section
set_option maxHeartbeats 1100000

def label (a b t : ℕ) := field (6*slots a) b t
def setLabel (a b v t : ℕ) := update b (label a b t ^^^ v) t
def read (a b v : ℕ) := Bare.pull (setLabel a b v)

variable {a b w v r q δ ε : ℕ}

theorem bounded (a b t : ℕ) : label a b t < volume a := by
  rw [volume_binary]
  exact field_lt .. 

theorem xor_lt (hw : w < volume a) (hv : v < volume a) : w ^^^ v < volume a := by
  rw [volume_binary] at *
  exact Nat.xor_lt_two_pow hw hv

theorem set_eq (hv : v < volume a) (b t : ℕ) :
    label a b (setLabel a b v t) = v := by
  have h := xor_lt (bounded a b t) hv
  rw [volume_binary] at h
  change field (6*slots a) b (update b (label a b t ^^^ v) t) = _
  rw [change_here h]
  change label a b t ^^^ (label a b t ^^^ v) = _
  simp [←Nat.xor_assoc]

theorem set_set (hw : w < volume a) (b v t : ℕ) :
    setLabel a b v (setLabel a b w t) = setLabel a b v t := by
  unfold setLabel
  rw [show label a b (update b (label a b t ^^^ w) t) = w from set_eq hw b t,
    Bare.change_join,Nat.xor_comm (w ^^^ v),Nat.xor_assoc]
  simp [←Nat.xor_assoc w]

theorem set_self (a b t : ℕ) : setLabel a b (label a b t) t = t := by
  simp [setLabel,update]

theorem read_at (a b v : ℕ) (x : Line) (t : ℕ) : read a b v x t = x (setLabel a b v t) := rfl

theorem read_ext (a b : ℕ) {A B : Op} (h : ∀ w, w < volume a → read a b w * A = read a b w * B) :
    A = B := by
  apply LinearMap.ext
  intro x
  funext t
  have p := congrArg (fun z : Op => z x t) (h _ (bounded a b t))
  simpa only [Module.End.mul_apply,read_at,set_self] using p

theorem move_bound (hr : r < slots a) (hd : δ < 64) (hw : w < volume a) :
    move r δ w < volume a := xor_lt hw (mask_lt hr hd)

theorem changed (r w : ℕ) (hd : δ < 64) :
    digit (move r δ w) r = digit w r ^^^ δ := by
  have e : digit (mask r δ) r = δ := by
    rw [digit,mask,Nat.mul_div_cancel _ (Nat.pow_pos (by decide)),Nat.mod_eq_of_lt hd]
  rw [move,digit_xor,e]

theorem same (w : ℕ) (hd : δ < 64) (h : r ≠ q) :
    digit (move r δ w) q = digit w q := by
  rw [move,digit_xor,other_mask h hd,Nat.xor_zero]

theorem digit_lt (w r : ℕ) : digit w r < 64 := Nat.mod_lt _ (by decide)

theorem small_xor {x y : ℕ} (hx : x < 64) (hy : y < 64) : x ^^^ y < 64 :=
  Nat.xor_lt_two_pow (n := 6) hx hy

def Stable (a b : ℕ) (A : Op) := ∀ v, v < volume a → Commute (read a b v) A

abbrev Entries := ℕ → ℕ → ℕ → Op

def Matrix (a b : ℕ) (F : Entries) := ∀ r, r < slots a → ∀ d, d < 64 → ∀ c, c < 64 →
  Stable a b (F r d c)

def slot (a b r : ℕ) (F : Entries) : Op where
  toFun x t := ∑ δ ∈ range 64,
    F r (digit (label a b t) r) (digit (label a b t) r ^^^ δ) x
      (setLabel a b (move r δ (label a b t)) t)
  map_add' x y := by funext t; simp only [map_add,Pi.add_apply,sum_add_distrib]
  map_smul' z x := by
    funext t
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,mul_sum,RingHom.id_apply]

variable {F G : Entries}

theorem read_slot_raw (F : Entries) (b r : ℕ) (hw : w < volume a) :
    read a b w * slot a b r F = ∑ δ ∈ range 64, read a b (move r δ w) *
      F r (digit w r) (digit w r ^^^ δ) := by
  apply LinearMap.ext
  intro x
  funext t
  simp only [Module.End.mul_apply,read_at,LinearMap.sum_apply,Finset.sum_apply]
  change (∑ δ ∈ range 64, F r (digit (label a b (setLabel a b w t)) r)
    (digit (label a b (setLabel a b w t)) r ^^^ δ) x
    (setLabel a b (move r δ (label a b (setLabel a b w t))) (setLabel a b w t))) = _
  simp only [set_eq hw,set_set hw]

theorem read_slot (hf : Matrix a b F) (hr : r < slots a) (hw : w < volume a) :
    read a b w * slot a b r F = ∑ δ ∈ range 64, F r (digit w r) (digit w r ^^^ δ) *
      read a b (move r δ w) := by
  rw [read_slot_raw _ _ _ hw]
  refine sum_congr rfl fun δ h => ?_
  exact (hf r hr _ (digit_lt ..) _ (small_xor (digit_lt ..) (mem_range.mp h)) _
    (move_bound hr (mem_range.mp h) hw)).eq

theorem slots_commute (hf : Matrix a b F) (hg : Matrix a b G)
    (hr : r < slots a) (hq : q < slots a) (h : r ≠ q)
    (p : ∀ d, d<64 → ∀ c, c<64 → ∀ i, i<64 → ∀ j, j<64 → Commute (F r d c) (G q i j)) :
    Commute (slot a b r F) (slot a b q G) := by
  apply read_ext a b
  intro w hw
  rw [←mul_assoc,←mul_assoc,read_slot hf hr hw,read_slot hg hq hw,sum_mul,sum_mul]
  have one {d e : ℕ} {A : Entries} (hg : Matrix a b A) (he : e<slots a)
      (hd : d<slots a) (hne : d≠e) (B : ℕ → Op) :
      ∑ δ ∈ range 64, B δ * read a b (move d δ w) * slot a b e A =
      ∑ δ ∈ range 64, ∑ η ∈ range 64, B δ * (A e (digit w e) (digit w e ^^^ η) *
         read a b (move e η (move d δ w))) := by
    refine sum_congr rfl fun δ hδ => ?_
    rw [mul_assoc,read_slot hg he (move_bound hd (mem_range.mp hδ) hw),mul_sum,
      same w (mem_range.mp hδ) hne]
  rw [one hg hq hr h,one hf hr hq h.symm,sum_comm]
  refine sum_congr rfl fun η hη => sum_congr rfl fun δ hδ => ?_
  rw [←mul_assoc,←mul_assoc,
    (p _ (digit_lt ..) _ (small_xor (digit_lt ..) (mem_range.mp hδ))
       _ (digit_lt ..) _ (small_xor (digit_lt ..) (mem_range.mp hη))).eq,
    move_commute]

theorem slot_commute {A : Op} (ha : Stable a b A) (F : Entries)
    (h : ∀ d, d<64 → ∀ c, c<64 → Commute (F r d c) A)
    (hr : r < slots a) : Commute (slot a b r F) A := by
  apply read_ext a b
  intro w hw
  rw [←mul_assoc,←mul_assoc,(ha w hw).eq,mul_assoc A,read_slot_raw _ _ _ hw,
    sum_mul,mul_sum]
  refine sum_congr rfl fun δ hδ => ?_
  rw [mul_assoc,(h _ (digit_lt ..) _ (small_xor (digit_lt ..) (mem_range.mp hδ))).eq,
    ←mul_assoc,(ha _ (move_bound hr (mem_range.mp hδ) hw)).eq,mul_assoc]

end
end Pro8.Label

end

section


namespace Pro8.Bare
open Finset Pro8.JointSelector Pro8.Shear
noncomputable section
set_option maxHeartbeats 800000

def Apart (f a b : ℕ) := a+f≤b ∨ b+f≤a

theorem Apart.symm {f a b : ℕ} (h : Apart f a b) : Apart f b a := Or.symm h

def pairStep (f j a b u v t : ℕ) := update (j+f) v (update a u
  (update b u (update j (field f a t ^^^ field f b t) t)))

variable {f j k a b c d u v : ℕ}

theorem edge_y (ha : j+2*f≤a) (hb : j+2*f≤b) (t : ℕ) :
    field f (j+f) (edge f j a b t) = field f (j+f) t := by
  rw [edge,change_other (field_lt ..) (Or.inr (by omega : j+f+f≤a)),
    change_other (field_lt ..) (Or.inr (by omega : j+f+f≤b)),
    change_other (Nat.xor_lt_two_pow (field_lt ..) (field_lt ..)) (Or.inl le_rfl)]

theorem edge_a (ha : j+2*f≤a) (sep : Apart f a b) (t : ℕ) :
    field f a (edge f j a b t) = field f a t ^^^ field f (j+f) t := by
  rw [edge,change_here (field_lt ..),change_other (field_lt ..) (Or.symm sep),
    change_other (Nat.xor_lt_two_pow (field_lt ..) (field_lt ..)) (Or.inl (by omega : j+f≤a))]

theorem edge_b (hb : j+2*f≤b) (sep : Apart f a b) (t : ℕ) :
    field f b (edge f j a b t) = field f b t ^^^ field f (j+f) t := by
  rw [edge,change_other (field_lt ..) sep,change_here (field_lt ..),
    change_other (Nat.xor_lt_two_pow (field_lt ..) (field_lt ..)) (Or.inl (by omega : j+f≤b))]

theorem edge_other (hc : j+2*f≤c) (ac : Apart f a c) (bc : Apart f b c) (t : ℕ) :
    field f c (edge f j a b t) = field f c t := by
  rw [edge,change_other (field_lt ..) ac,change_other (field_lt ..) bc,
    change_other (Nat.xor_lt_two_pow (field_lt ..) (field_lt ..)) (Or.inl (by omega : j+f≤c))]

theorem edge_square (ha : j+2*f≤a) (hb : j+2*f≤b) (sep : Apart f a b) (t : ℕ) :
    edge f j a b (edge f j a b t) = t := by
  have e (x y z : ℕ) : (x ^^^ z) ^^^ (y ^^^ z) = x ^^^ y := by
    rw [Nat.xor_assoc,Nat.xor_comm y z,←Nat.xor_assoc z,Nat.xor_self,Nat.zero_xor]
  rw [edge,edge_y ha hb,edge_a ha sep,edge_b hb sep,e,edge,
    change_commute j a,change_commute j b,change_twice,change_commute b a,
    change_twice,change_twice]

theorem R_square (ha : j+2*f≤a) (hb : j+2*f≤b) (sep : Apart f a b) :
    R f j a b * R f j a b = 1 := by
  rw [R,box_mul,←box_one f (j+f)]
  apply congrArg
  apply LinearMap.ext
  intro x
  funext t
  exact congrArg x (edge_square ha hb sep t)

theorem edge_cross (ha : j+2*f≤a) (hb : j+2*f≤b) (hc : j+2*f≤c)
    (ab : Apart f a b) (ac : Apart f a c) (bc : Apart f b c) (t : ℕ) :
    edge f j a c (edge f j a b t) = cnot f j (j+f) (edge f j b c t) := by
  have e (x y z w : ℕ) : (x ^^^ w ^^^ z) ^^^ (x ^^^ y) = w ^^^ (y ^^^ z) := by
    rw [Nat.xor_comm (x ^^^ w ^^^ z),Nat.xor_assoc x w,Nat.xor_assoc,
      Nat.xor_comm y,Nat.xor_assoc,←Nat.xor_assoc x x,Nat.xor_self,Nat.zero_xor,
      Nat.xor_assoc,Nat.xor_comm z y]
  rw [edge,edge_y ha hb,edge_a ha ab,edge_other hc ac bc,
    cnot,edge_y hb hc,edge,edge,change_commute j a,change_commute j b,
    change_join,e,change_commute c a,change_twice,change_commute c b,
    change_commute j b,change_commute j c,change_join]

theorem R_cross (ha : j+2*f≤a) (hb : j+2*f≤b) (hc : j+2*f≤c)
    (ab : Apart f a b) (ac : Apart f a c) (bc : Apart f b c) :
    R f j a b * R f j a c = R f j b c * K f j := by
  rw [R,R,R,K_box,box_mul,box_mul]
  apply congrArg
  apply LinearMap.ext
  intro x
  funext t
  exact congrArg x (edge_cross ha hb hc ab ac bc t)

theorem step_other (hc : j+2*f≤c) (ac : Apart f a c) (bc : Apart f b c)
    (hu : u<2^f) (hv : v<2^f) (t : ℕ) :
    field f c (pairStep f j a b u v t) = field f c t := by
  rw [pairStep,change_other hv (Or.inl (by omega : j+f+f≤c)),change_other hu ac,
    change_other hu bc,change_other (Nat.xor_lt_two_pow (field_lt ..) (field_lt ..))
      (Or.inl (by omega : j+f≤c))]

theorem step_commute {u' v' : ℕ}
    (ha : k+2*f≤a) (hb : k+2*f≤b) (hc : j+2*f≤c) (hd : j+2*f≤d)
    (ac : Apart f a c) (ad : Apart f a d) (bc : Apart f b c) (bd : Apart f b d)
    (hu : u<2^f) (hv : v<2^f) (hu' : u'<2^f) (hv' : v'<2^f) (t : ℕ) :
    pairStep f j a b u v (pairStep f k c d u' v' t) =
      pairStep f k c d u' v' (pairStep f j a b u v t) := by
  conv => lhs; rw [pairStep]
  conv => rhs; rw [pairStep]
  rw [step_other ha ac.symm ad.symm hu' hv',step_other hb bc.symm bd.symm hu' hv',
    step_other hc ac bc hu hv,step_other hd ad bd hu hv]
  simp only [pairStep,update,Nat.xor_assoc]
  ac_rfl

end
end Pro8.Bare

end

section

namespace Pro8.Bare
open Finset Pro8.JointSelector Pro8.Shear Pro8.ChargedChart
noncomputable section
set_option maxHeartbeats 900000

abbrev Moves := ℕ → ℕ → ℕ → ℕ

def packet (f : ℕ) (A : Moves) : Op :=
  ((2:ℂ)^f)⁻¹ • ∑ u ∈ range (2^f), ∑ v ∈ range (2^f), chi f u v • pull (A u v)

def privateStep (f j u v t : ℕ) := update (j+f) v (update j u t)

variable {f j k a b c d h : ℕ} {A B : Moves}

theorem packet_apply (f : ℕ) (A : Moves) (x : Line) (t : ℕ) :
    packet f A x t = ((2:ℂ)^f)⁻¹ * ∑ u ∈ range (2^f), ∑ v ∈ range (2^f),
      chi f u v * x (A u v t) := by
  simp only [packet,LinearMap.smul_apply,LinearMap.sum_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]
  rfl

theorem packet_R (ha : j+2*f≤a) (hb : j+2*f≤b) :
    R f j a b = packet f (pairStep f j a b) := by
  apply LinearMap.ext
  intro x
  funext t
  rw [R_kernel ha hb,packet_apply]
  rfl

theorem packet_K (f j : ℕ) : K f j = packet f (privateStep f j) := by
  apply LinearMap.ext
  intro x
  funext t
  rw [K_apply,packet_apply]
  rfl

theorem packet_left {C : Op}
    (e : ∀ u<2^f, ∀ v<2^f, Commute (pull (A u v)) C) : Commute (packet f A) C := by
  have scale {X : Op} (z : ℂ) (p : Commute X C) : Commute (z • X) C := by
    unfold Commute SemiconjBy
    rw [smul_mul_assoc,mul_smul_comm,p.eq]
  unfold packet
  refine scale _ (Commute.sum_left _ _ _ fun u hu => Commute.sum_left _ _ _ fun v hv => ?_)
  exact scale _ (e u (mem_range.mp hu) v (mem_range.mp hv))

theorem packet_commute
    (e : ∀ u<2^f, ∀ v<2^f, ∀ p<2^f, ∀ q<2^f, ∀ t, A u v (B p q t) = B p q (A u v t)) :
    Commute (packet f A) (packet f B) := by
  refine packet_left fun u hu v hv => Commute.symm (packet_left fun p hp q hq => ?_)
  unfold Commute SemiconjBy
  apply LinearMap.ext
  intro x
  funext t
  exact congrArg x (e u hu v hv p hp q hq t)


theorem R_commute (ha : j+2*f≤a) (hb : j+2*f≤b) (hc : k+2*f≤c) (hd : k+2*f≤d)
    (ka : k+2*f≤a) (kb : k+2*f≤b) (jc : j+2*f≤c) (jd : j+2*f≤d)
    (ac : Apart f a c) (ad : Apart f a d) (bc : Apart f b c) (bd : Apart f b d) :
    Commute (R f j a b) (R f k c d) := by
  rw [packet_R ha hb,packet_R hc hd]
  exact packet_commute fun _ hu _ hv _ hp _ hq =>
    step_commute ka kb jc jd ac ad bc bd hu hv hp hq

theorem R_K (ha : j+2*f≤a) (hb : j+2*f≤b) (ka : k+2*f≤a) (kb : k+2*f≤b) :
    Commute (R f j a b) (K f k) := by
  rw [packet_R ha hb,packet_K]
  refine packet_commute fun u _ v _ p hp q hq t => ?_
  unfold pairStep privateStep
  rw [change_other hq (Or.inl (by omega : k+f+f≤a)),change_other hp (Or.inl (by omega : k+f≤a)),
    change_other hq (Or.inl (by omega : k+f+f≤b)),change_other hp (Or.inl (by omega : k+f≤b))]
  simp only [update,Nat.xor_assoc]
  ac_rfl



end
end Pro8.Bare

end

section


namespace Pro8.Label
open Finset Pro8.JointSelector Pro8.ListCode64 Pro8.Bare Pro8.Shear
open Pro8.ChargedChart (diag)
open Pro8.JordanWigner (generator)
noncomputable section
set_option maxHeartbeats 1200000

def upper (c : ℕ) (z : Line) (u : ℕ → ℕ) : Op where
  toFun x t := z (t/2^c) * x (update c (u (t/2^c)) t)
  map_add' _ _ := by funext; exact mul_add .. 
  map_smul' _ _ := by funext; exact mul_left_comm .. 

def Below (b : ℕ) (A : Op) :=
  ∀ c, b ≤ c → ∀ z u, Commute A (upper c z u)

variable {a b c f j p q h k : ℕ} {A B : Op}

theorem below_move {g : ℕ → ℕ}
    (hold : ∀ c, b≤c → ∀ t, g t/2^c=t/2^c)
    (slide : ∀ c, b≤c → ∀ v t, g (update c v t) = update c v (g t)) :
    Below b (pull g) := by
  intro c hc z u
  unfold Commute SemiconjBy
  apply LinearMap.ext
  intro x
  funext t
  change z (g t/2^c) * x (update c (u (g t/2^c)) (g t)) =
    z (t/2^c) * x (g (update c (u (t/2^c)) t))
  rw [hold c hc,slide c hc]

theorem low_field (m : ℕ) (h : j+m≤c) (v t : ℕ) :
    field m j (update c v t) = field m j t := by
  exact change_other (Nat.lt_two_pow_self (n := v)) (Or.inr h) t

theorem read_below {v : ℕ} (a b : ℕ) (hv : v<volume a) :
    Below (b+6*slots a) (read a b v) := by
  refine below_move ?_ ?_
  · intro c hc t
    have e := xor_lt (bounded a b t) hv
    rw [volume_binary] at e
    exact change_high e hc _
  · intro c hc u t
    unfold setLabel label
    rw [low_field _ hc,change_commute]

theorem Below.stable (e : Below b A) (a : ℕ) : Stable a b A := by
  intro v _
  have h : read a b v = upper b (fun _ => 1) (fun t => (t%2^(6*slots a)) ^^^ v) := by
    apply LinearMap.ext
    intro x
    funext t
    exact (one_mul _).symm
  rw [h]
  exact (e b (le_refl b) _ _).symm

theorem Below.tag (e : Below b A) (h : b ≤ c) (j : ℕ) :
    Commute A (generator c j) := by
  have d : generator c j = upper c (fun t => WeightedAdjacency.signed t j) (fun _ => 2^j) := by
    apply LinearMap.ext
    intro x
    funext t
    change _ * x (t ^^^ 2^(c+j)) = _ * x (t ^^^ (2^j*2^c))
    rw [Nat.add_comm c j,pow_add]
  rw [d]
  exact e _ h _ _

theorem Below.gain (e : Below b A) (h : b ≤ c) (z : Line) :
    Commute A (diag (fun t => z (t/2^c))) := by
  have d : diag (fun t => z (t/2^c)) = upper c z (fun _ => 0) := by
    apply LinearMap.ext
    intro x
    funext t
    change z (t/2^c) * x t = z (t/2^c) * x (update c 0 t)
    simp [update]
  rw [d]
  exact e _ h _ _

theorem Below.mono (e : Below b A) (h : b ≤ c) : Below c A :=
  fun l hl => e l (h.trans hl)

theorem Below.mul (x : Below b A) (y : Below b B) : Below b (A*B) :=
  fun c hc z u => (x c hc z u).mul_left (y c hc z u)

theorem Below.smul (x : Below b A) (r : ℂ) : Below b (r • A) := by
  intro c hc z u
  unfold Commute SemiconjBy
  rw [smul_mul_assoc,mul_smul_comm,(x c hc z u).eq]

theorem below_one (b : ℕ) : Below b 1 := by
  intro c _ z u
  exact Commute.one_left _

theorem below_K (fit : j+2*f ≤ b) : Below b (K f j) := by
  rw [packet_K]
  intro c hc z u
  refine packet_left fun v hv w hw => ?_
  have h : Below b (pull (privateStep f j v w)) := by
    refine below_move ?_ ?_
    · intro d hd t
      rw [privateStep,change_high hw (by omega : j+f+f≤d),change_high hv (by omega : j+f≤d)]
    · intro d _ s t
      rw [privateStep,privateStep,change_commute j d,change_commute (j+f) d]
  exact h c hc z u

theorem below_R (jp : j+2*f≤p) (jq : j+2*f≤q) (bp : p+f≤b) (bq : q+f≤b) :
    Below b (R f j p q) := by
  rw [packet_R jp jq]
  intro c hc z u
  refine packet_left fun v hv w hw => ?_
  have h : Below b (pull (pairStep f j p q v w)) := by
    refine below_move ?_ ?_
    · intro d hd t
      have ht := Nat.xor_lt_two_pow (field_lt f p t) (field_lt f q t)
      rw [pairStep,change_high hw (by omega : j+f+f≤d),change_high hv (bp.trans hd),
        change_high hv (bq.trans hd),change_high ht (by omega : j+f≤d)]
    · intro d hd s t
      rw [pairStep,pairStep,low_field f (bp.trans hd),low_field f (bq.trans hd),
        change_commute j d,change_commute q d,change_commute p d,change_commute (j+f) d]
  exact h c hc z u


theorem gain_stable (h : b+6*slots a≤c) (z : Line) :
    Stable a b (diag (fun t => z (t/2^c))) := by
  intro v hv
  exact (read_below a b hv).gain h z

theorem below_slot {F : Entries}
    (hf : ∀ d, d<64 → ∀ u, u<64 → Below b (F j d u)) (hj : j<slots a) :
    Below (b+6*slots a) (slot a b j F) := by
  intro c hc z u
  have h : Stable a b (upper c z u) := by
    intro v hv
    exact read_below a b hv c hc z u
  exact slot_commute h F (fun d hd t ht => hf d hd t ht c (by omega) z u) hj

end
end Pro8.Label

end

section

namespace Pro8.Bare
open Pro8.JointSelector Pro8.Shear
open Pro8.MixedLifts (Executes)
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 1000000
universe u


variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.T} {f k j a' b' fee W Z : ι → ℕ} {A : ι → Op}
local notation "B0" => antimix mode bank head
local notation "Do" => Executes mode cl bank (fun i => 2^k i) (hdr := hdr) head

theorem chart_paid (q : Ready B0 k f)
    (gain : (B0).Moves (fun _ => 0) sc (fun i => ((2:ℂ)^f i)⁻¹))
    (ha : (B0).FreeWord a') (hb : (B0).FreeWord b')
    (ua : ∀ i, a' i+f i≤k i) (ub : ∀ i, b' i+f i≤k i)
    (supply : Slab.Walsh mode cl bank f fee)
    (run : Do A W Z) :
    Do (fun i => let P := pull (cnot (f i) (b' i) (a' i))
                 P * box (f i) (a' i) (A i) * P)
      (fun i => 11*2^k i+W i) (fun i => 2*(Slab.rows (k i) (f i)*fee i)+Z i) := by
  have leg := cnot_paid (cl := cl) q hb ha ub fun i => (Nat.le_add_right ..).trans (ua i)
  have mid := box_paid q.hw gain ha q.f ua supply run
  exact (chain (chain leg mid) leg).mono (fun _ => by dsimp; omega) fun _ => by simp



end
end Pro8.Bare

end

section

namespace Pro8.Bare
open Finset Pro8.JointSelector Pro8.Shear
noncomputable section
set_option maxHeartbeats 900000

def gap (f a b t : ℕ) := field f a t ^^^ field f b t
def swap (f a b t : ℕ) := update a (gap f a b t) (update b (gap f a b t) t)

variable {f a b j u v k : ℕ}

theorem gap_lt (f a b t : ℕ) : gap f a b t < 2^f :=
  Nat.xor_lt_two_pow (field_lt ..) (field_lt ..)

theorem swap_fields (sep : Apart f a b) (t : ℕ) :
    field f a (swap f a b t) = field f b t ∧ field f b (swap f a b t) = field f a t := by
  have h := gap_lt f a b t
  rw [swap,change_here h,change_other h (Or.symm sep),change_other h sep,change_here h,gap,
    ←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.xor_comm (field f a t),
    ←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  exact ⟨rfl,rfl⟩

theorem swap_unit (sep : Apart f a b) (t : ℕ) :
    swap f a b (swap f a b t) = t := by
  have g : gap f a b (swap f a b t) = gap f a b t := by
    rw [gap,(swap_fields sep t).1,(swap_fields sep t).2,Nat.xor_comm]; rfl
  rw [swap,g,swap,change_commute b a,change_twice,change_twice]

theorem swap_push (sep : Apart f a b) (hv : v<2^f) (t : ℕ) :
    swap f a b (update b v t) = update a v (swap f a b t) := by
  have g : gap f a b (update b v t) = gap f a b t ^^^ v := by
    rw [gap,change_here hv,change_other hv (Or.symm sep),←Nat.xor_assoc]; rfl
  rw [swap,g,change_join,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,swap,change_join,
    Nat.xor_comm v]

theorem swap_lower (hj : j+f≤a) (hb : j+f≤b) (hu : u<2^f) (t : ℕ) :
    swap f a b (update j u t) = update j u (swap f a b t) := by
  have g : gap f a b (update j u t) = gap f a b t := by
    rw [gap,change_other hu (Or.inl hj),change_other hu (Or.inl hb)]; rfl
  rw [swap,g,change_commute b j,change_commute a j,swap]

theorem swap_inside (ha : a+f≤k) (hb : b+f≤k) {t : ℕ} (ht : t<2^k) :
    swap f a b t < 2^k :=
  change_lt (change_lt ht (gap_lt ..) hb) (gap_lt ..) ha

def selectK (f : ℕ) (p : ℕ → ℕ) : Op where
  toFun x t := K f (p t) x t
  map_add' x y := by funext t; rw [map_add]; rfl
  map_smul' z x := by funext t; rw [map_smul]; rfl

def rail (f a : ℕ) (p : ℕ → ℕ) (t : ℕ) := swap f (p t+f) a t
def selectMove (f a : ℕ) (p : ℕ → ℕ) (t : ℕ) := cnot f (p t) a t

structure Choice (f a : ℕ) (p : ℕ → ℕ) : Prop where
  fit : ∀ t, p t+2*f≤a
  high : ∀ t s, t/2^(a+f) = s/2^(a+f) → p t = p s

variable {p : ℕ → ℕ}
namespace Choice
variable (h : Choice f a p)
include h

theorem fixed (hj : j+f≤a+f) (hu : u<2^f) (t : ℕ) :
    p (update j u t) = p t := h.high _ _ (change_high hu hj t)

theorem fixed_rail (t : ℕ) : p (rail f a p t) = p t := by
  have y : p t+f+f ≤ a+f := by have := h.fit t; omega
  rw [rail,swap,h.fixed y (gap_lt ..),h.fixed le_rfl (gap_lt ..)]

theorem chart :
    selectK f p = pull (rail f a p) * box f a (pull (selectMove f a p)) * pull (rail f a p) := by
  apply LinearMap.ext
  intro x
  funext t
  let w := rail f a p t
  let j := p t
  have j0 : j+2*f≤a := h.fit t
  have sep : Apart f (j+f) a := Or.inl (by omega)
  have low : j+f≤a := by omega
  have leg (u : ℕ) (hu : u<2^f) :
      selectMove f a p (update a (field f a w ^^^ u) w) =
      update a (field f a w ^^^ u) (update j u w) := by
    rw [selectMove,h.fixed le_rfl (Nat.xor_lt_two_pow (field_lt ..) hu),cnot,
      Slab.field_change hu,change_commute]
    have e : p w = j := h.fixed_rail t
    rw [e]
  have hold (u : ℕ) (hu : u<2^f) : field f a (update j u w) = field f a w :=
    change_other hu (Or.inl low) w
  change K f j x t = box f a (pull (selectMove f a p)) (pull (rail f a p) x) w
  rw [K_apply,box_entry _ _ _ _ _ _ leg hold]
  refine congrArg _ (sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_)
  change _ = _ * x (rail f a p (update a v (update j u w)))
  have e : p w = j := h.fixed_rail t
  rw [rail,h.fixed le_rfl (mem_range.mp hv),h.fixed (by omega : j+f≤a+f) (mem_range.mp hu),
    e,swap_push sep (mem_range.mp hv),swap_lower le_rfl low (mem_range.mp hu)]
  have y : swap f (j+f) a w = t := swap_unit sep t
  rw [y]

end Choice

end
end Pro8.Bare

end

section

namespace Pro8.Bare
open Pro8.JointSelector Pro8.Shear
open Pro8.MixedLifts (Executes)
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 1100000
universe u

variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.T} {f k j a' b' fee x : ι → ℕ} {b : Bench mode ι}
  {P : ι → ℕ → ℕ}

local notation "B0" => antimix mode bank head
local notation "Do" => Executes mode cl bank (fun i => 2^k i) (hdr := hdr) head

theorem read_swap (q : Ready b k f) (ha : b.FreeWord a') (hb : b.FreeWord b')
    (ax : ∀ i, a' i≤k i) (bx : ∀ i, b' i≤k i) (hx : b.FreeWord x) :
    b.FreeWord (fun i => swap (f i) (a' i) (b' i) (x i)) := by
  have w (i : ι) : 2^f i ≤ cap (f i) := Nat.pow_le_pow_right (by decide) (by omega)
  have v := q.xor (readField q ha ax hx) (readField q hb bx hx)
    (fun i => (field_lt ..).trans_le (w i)) (fun i => (field_lt ..).trans_le (w i))
  exact updateField q ha ax v (fun _ => gap_lt ..)
    (updateField q hb bx v (fun _ => gap_lt ..) hx)

theorem chosen_ready (q : Ready B0 k f)
    (gain : (B0).Moves (fun _ => 0) sc (fun i => ((2:ℂ)^f i)⁻¹))
    (ha : (B0).FreeWord a') (fit : ∀ i, a' i+f i≤k i)
    (hp : ((B0).scan (fun i => 2^k i)).FreeWord (fun d => P d.i d.j))
    (law : ∀ i, Choice (f i) (a' i) (P i))
    (supply : Slab.Walsh mode cl bank f fee) :
    Do (fun i => selectK (f i) (P i)) (fun i => 12*2^k i)
      (fun i => 2*(Slab.rows (k i) (f i)*fee i)) := by
  let n i := 2^k i
  let E := FreeReads.scan B0 n
  have ix : ((B0).scan n).FreeWord During.j := ⟨PolyCan.second,q.hw.during⟩
  have ax (i : ι) : a' i≤k i := (Nat.le_add_right ..).trans (fit i)
  have v (i : ι) (t : ℕ) : P i t+f i+f i≤k i := by
    have := (law i).fit t
    have := ax i
    omega
  have leg := permute (cl := cl) (pos := fun i => rail (f i) (a' i) (P i)) q.hw
    (read_swap (q.link E) (hp.add (q.f.transfer E)) (ha.transfer E)
      (fun d => (Nat.le_add_right ..).trans (v d.i d.j)) (fun d => ax d.i) ix)
    (fun i t => swap_inside (v i t) (fit i))
  have move := permute (cl := cl) (pos := fun i => selectMove (f i) (a' i) (P i)) q.hw
    (cnot_read (q.link E) hp (ha.transfer E) (fun d => by have := v d.i d.j; omega)
      (fun d => ax d.i) ix)
    (fun i t ht => change_lt ht (field_lt ..) ((Nat.le_add_right ..).trans (v i t)))
  have mid := box_paid q.hw gain ha q.f fit supply move
  simp only [fun i => (law i).chart]
  exact (chain (chain leg mid) leg).mono (fun _ => by dsimp; omega) fun _ => by simp


end
end Pro8.Bare

end
