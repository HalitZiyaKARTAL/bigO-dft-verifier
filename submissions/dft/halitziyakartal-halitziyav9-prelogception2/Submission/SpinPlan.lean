import Mathlib.Data.Nat.Sqrt
import Submission.CostCalculus
import Submission.JointRate
import Submission.SparseWalsh

section


namespace Pro8.Bare
open Finset Pro8.JointSelector Pro8.Shear
open Pro8.Slab (H H_apply H_square field_change)
noncomputable section
set_option maxHeartbeats 800000

def pull (g : ℕ → ℕ) : Op where
  toFun x t := x (g t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def box (f j : ℕ) (A : Op) : Op :=
  ((2:ℂ)^f)⁻¹ • (H f j * A * H f j)

theorem box_mul (f j : ℕ) (A B : Op) :
    box f j A * box f j B = box f j (A*B) := by
  have p : (2:ℂ)^f ≠ 0 := by exact pow_ne_zero _ (by norm_num)
  rw [box,box,box,smul_mul_assoc,mul_smul_comm,
    mul_assoc (H f j * A),←mul_assoc (H f j),←mul_assoc (H f j),H_square,
    smul_mul_assoc,one_mul,smul_mul_assoc,mul_smul_comm,←mul_assoc (H f j * A),
    mul_assoc (H f j) A,←mul_smul,←mul_smul,mul_assoc,inv_mul_cancel₀ p,mul_one]

theorem box_one (f j : ℕ) : box f j 1 = 1 := by
  rw [box,mul_one,H_square,←mul_smul,inv_mul_cancel₀ (by exact pow_ne_zero _ (by norm_num)),one_smul]


theorem box_entry (f j : ℕ) (S : ℕ → ℕ) (A : ℕ → ℕ) (x : Line) (t : ℕ)
    (leg : ∀ u < 2^f, S (update j (field f j t ^^^ u) t) =
      update j (field f j t ^^^ u) (A u))
    (hold : ∀ u < 2^f, field f j (A u) = field f j t) :
    box f j (pull S) x t =
      ((2:ℂ)^f)⁻¹ * ∑ u ∈ range (2^f), ∑ v ∈ range (2^f),
        chi f u v * x (update j v (A u)) := by
  rw [box,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,Module.End.mul_apply,
    Module.End.mul_apply,H_apply]
  refine congrArg _ (sum_congr rfl fun u hu => ?_)
  change chi f (field f j t) u * H f j x (S (update j (field f j t ^^^ u) t)) = _
  rw [leg u (mem_range.mp hu),H_apply,change_here
    (Nat.xor_lt_two_pow (field_lt ..) (mem_range.mp hu)),hold u (mem_range.mp hu),
    ←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,mul_sum,
    ←xor_sum (field_lt f j t) (fun v => chi f u v * x (update j v (A u)))]
  refine sum_congr rfl fun v _ => ?_
  rw [change_join,Nat.xor_comm u v,Nat.xor_assoc v u,Nat.xor_comm (field f j t) u,
    ←Nat.xor_assoc u,
    Nat.xor_self,Nat.zero_xor,chi_xor,chi_swap f (field f j t),←mul_assoc,
    mul_comm (chi f u (field f j t))]

def cnot (f a b t : ℕ) := update a (field f b t) t


theorem K_box (f j : ℕ) : K f j = box f (j+f) (pull (cnot f j (j+f))) := by
  apply LinearMap.ext
  intro x
  funext t
  rw [K_apply]
  symm
  refine box_entry f (j+f) _ (fun u => update j u t) x t ?_ ?_
  · intro u hu
    rw [cnot,field_change hu,change_commute]
  · intro u hu
    exact change_other hu (Or.inl le_rfl) t

def edge (f j a b t : ℕ) :=
  update a (field f (j+f) t)
    (update b (field f (j+f) t)
      (update j (field f a t ^^^ field f b t) t))

def R (f j a b : ℕ) := box f (j+f) (pull (edge f j a b))

def translate (f j a b t : ℕ) :=
  update (j+f) (field f a t) (update j (field f b t) t)

variable {f j a b : ℕ}

theorem R_kernel (ha : j+2*f≤a) (hb : j+2*f≤b) (x : Line) (t : ℕ) :
    R f j a b x t =
      ((2:ℂ)^f)⁻¹ * ∑ u ∈ range (2^f), ∑ v ∈ range (2^f),
      chi f u v * x (update (j+f) v (update a u (update b u
        (update j (field f a t ^^^ field f b t) t)))) := by
  refine box_entry f (j+f) _ (fun u => update a u (update b u
    (update j (field f a t ^^^ field f b t) t))) x t ?_ ?_
  · intro u hu
    have z := Nat.xor_lt_two_pow (field_lt f (j+f) t) hu
    rw [edge,field_change hu,change_other z (Or.inl (by omega : j+f+f≤a)),
      change_other z (Or.inl (by omega : j+f+f≤b)),change_commute j (j+f),
      change_commute b (j+f),change_commute a (j+f)]
  · intro u hu
    rw [change_other hu (Or.inr (by omega : j+f+f≤a)),
      change_other hu (Or.inr (by omega : j+f+f≤b)),change_other
      (Nat.xor_lt_two_pow (field_lt ..) (field_lt ..)) (Or.inl le_rfl)]

theorem R_box (ha : j+2*f≤a) (hb : j+2*f≤b) (sep : a+f≤b ∨ b+f≤a) :
    R f j a b = pull (cnot f b a) * box f a (pull (translate f j a b)) * pull (cnot f b a) := by
  apply LinearMap.ext
  intro x
  funext t
  let w := cnot f b a t
  let z := field f a t ^^^ field f b t
  have W : field f b w = z := by
    rw [show w = update b (field f a t) t from rfl,change_here (field_lt ..),Nat.xor_comm]
  have P (u : ℕ) (hu : u<2^f) :
      translate f j a b (update a (field f a w ^^^ u) w) =
        update a (field f a w ^^^ u) (update (j+f) u (update j z w)) := by
    rw [translate,field_change hu,change_other
      (Nat.xor_lt_two_pow (field_lt ..) hu) sep,W,change_commute j a,change_commute (j+f) a]
  have V (u : ℕ) (hu : u<2^f) :
      field f a (update (j+f) u (update j z w)) = field f a w := by
    rw [change_other hu (Or.inl (by omega : j+f+f≤a)),
      change_other (Nat.xor_lt_two_pow (field_lt ..) (field_lt ..)) (Or.inl (by omega : j+f≤a))]
  change _ = box f a (pull (translate f j a b)) (pull (cnot f b a) x) w
  rw [R_kernel ha hb,box_entry _ _ _ _ _ _ P V,sum_comm]
  refine congrArg _ (sum_congr rfl fun v hv => sum_congr rfl fun u hu => ?_)
  rw [chi_swap f v u]
  change _ * x _ = _ * x (cnot f b a (update a u (update (j+f) v (update j z w))))
  have wa : field f a w = field f a t :=
    change_other (field_lt ..) sep.symm _
  rw [cnot,change_here (mem_range.mp hu),V v (mem_range.mp hv),wa,
    change_commute a (j+f),change_commute b (j+f),change_commute b a,
    change_commute b j (field f a t ^^^ u)]
  unfold w cnot
  rw [change_join,Nat.xor_assoc,Nat.xor_comm u (field f a t),←Nat.xor_assoc,
    Nat.xor_self,Nat.zero_xor,change_commute b j]

end
end Pro8.Bare

end

section


namespace Pro8.Shear
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 1700000
universe u v

abbrev kitTy := p SpinBlock.toolsTy (a w)
def kit (H f : ℕ) : kitTy.T := (SpinBlock.tools H,xorGrid (2*f))

variable {mode : Bool} {ι : Type u} {κ : Type v} {b : Bench mode ι} {d : Bench mode κ}
  {H F x y : ι → ℕ} {φ : κ → ι}

theorem build (h : b.FreeWord H) (f : b.FreeWord F)
    (hw : Small b.size fun i => 2^H i) (fit : ∀ i, 4*F i ≤ H i) :
    b.Moves (fun i => 2^H i) kitTy (fun i => kit (H i) (F i)) := by
  have hq := (WordIn.wc 2).mul f
  have hc : Small b.size (fun i => 2^(2*F i)) :=
    hw.mono fun i => Nat.pow_le_pow_right (by decide) (by have := fit i; omega)
  have work := Can.xor_prepare_quadratic hq.toMoves hc
  have tab : b.Moves (fun i => 2^H i) (a w) (fun i => xorGrid (2*F i)) :=
    (work.mono fun i => by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by have := fit i; omega)).congr
      fun _ => (xorGrid_eq _).symm
  exact (SpinBlock.prepare h hw).pair tab

structure Ready (b : Bench mode ι) (H F : ι → ℕ) : Prop where
  hw : Small b.size fun i => 2^H i
  fit : ∀ i, 4*F i ≤ H i
  f : b.FreeWord F
  prep : b.Moves (fun _ => 0) kitTy (fun i => kit (H i) (F i))

variable (q : Ready b H F)
include q

theorem Ready.link (E : d.FreeReads b φ) :
    Ready d (fun i => H (φ i)) (fun i => F (φ i)) :=
  ⟨(q.hw.reindex φ).trans E.covers,fun i => q.fit (φ i),q.f.transfer E,q.prep.transfer E⟩

theorem Ready.tools : SpinBlock.Ready b H := ⟨q.hw,q.prep.fst⟩

theorem Ready.power : b.FreeWord (fun i => 2^F i) :=
  q.tools.power q.f fun i => by have := q.fit i; omega

theorem Ready.size : b.FreeWord (fun i => cap (F i)) :=
  q.tools.power ((WordIn.wc 2).mul q.f) fun i => by have := q.fit i; omega

theorem Ready.xor (a : b.FreeWord x) (c : b.FreeWord y)
    (hx : ∀ i, x i < cap (F i)) (hy : ∀ i, y i < cap (F i)) :
    b.FreeWord (fun i => x i ^^^ y i) := by
  have ix := (a.mul q.size).add c
  have tab : b.Moves (fun _ => 0) (Ty.a w) (fun i => xorGrid (2*F i)) := q.prep.snd
  exact ⟨((Can.look tab ix.toMoves).congr fun i => xorGrid_lookup _ _ _ (hx i) (hy i)).toPoly _,
    q.size.small.mono fun i => (Nat.xor_lt_two_pow (hx i) (hy i)).le⟩





end
end Pro8.Shear

end

section

namespace Pro8.Bare
open Finset Pro8.JointSelector Pro8.Shear
open Pro8.MixedLifts (Executes)
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 1100000
universe u

variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.T} {N : ι → ℕ} {A B : ι → Op}
  {f g : ι → ℕ} {pos : ι → ℕ → ℕ} {gain : ι → JointSelector.Line}
  {b : Bench mode ι} {j x y : ι → ℕ}

theorem onePass (hw : Small bank.B N)
    (p : ((antimix mode bank head).scan N).FreeWord (fun d => pos d.i d.j))
    (z : ((antimix mode bank head).scan N).Moves (fun _ => 0) sc (fun d => gain d.i d.j))
    (inside : ∀ i t, t<N i → pos i t<N i)
    (eq : ∀ i (x : JointSelector.Line) t, A i x t = gain i t * x (pos i t)) :
    Executes mode cl bank N (hdr := hdr) head A N (fun _ => 0) := by
  let F := bank.comap (Prod.fst : ι × JointSelector.Line → ι)
  let env (t : ι × JointSelector.Line) := (head t.1,Tape.tab (N t.1) t.2)
  let C := antimix mode F (s := Ty.p hdr (ary cl)) env
  let n (t : ι × JointSelector.Line) := N t.1
  let extend (d : During n) : During N := ⟨d.i.1,d.j,d.hj⟩
  have E : (C.scan n).FreeReads ((antimix mode bank head).scan N) extend :=
    ⟨Can.first.fst.pair Can.second,Small.self _⟩
  have data : C.Moves (fun _ => 0) (ary cl) (fun t => Tape.tab (n t) t.2) := Can.second
  have len : C.FreeWord n := ⟨(Can.len data (hw.reindex Prod.fst)).toPoly _,hw.reindex Prod.fst⟩
  have read := Can.pick (t := c cl) (n := fun d : During n => n d.i)
    (fun d => d.i.2) (data.transfer (FreeReads.scan C n)) (p.transfer E).toMoves
    fun d => inside _ _ d.hj
  have out := arrayNow (t := c cl) len (fun t => A t.1 t.2)
    (((z.transfer E).mul read).congr fun d => (eq _ _ _).symm)
  exact Able.of_can out

theorem permute (hw : Small bank.B N)
    (p : ((antimix mode bank head).scan N).FreeWord (fun d => pos d.i d.j))
    (inside : ∀ i t, t<N i → pos i t<N i) :
    Executes mode cl bank N (hdr := hdr) head (fun i => pull (pos i)) N (fun _ => 0) :=
  onePass (gain := fun _ _ => 1) hw p Can.one inside (fun _ _ _ => (one_mul _).symm)

theorem chain {W Z : ι → ℕ}
    (left : Executes mode cl bank N (hdr := hdr) head A W f)
    (right : Executes mode cl bank N (hdr := hdr) head B Z g) :
    Executes mode cl bank N (hdr := hdr) head (fun i => A i * B i)
      (fun i => Z i+W i) (fun i => g i+f i) :=
  twice (s := p hdr (ary cl)) (u := fun t : ι × JointSelector.Line => (head t.1,Tape.tab (N t.1) t.2))
    (hdr := hdr) (hdr' := hdr) (v := fun t => head t.1) (w' := fun t => head t.1)
    (bank := bank.comap Prod.fst) (x := Prod.snd) (y := fun t => B t.1 t.2)
    (z := fun t => A t.1 (B t.1 t.2)) Can.first Can.first Can.second right
      (left.atInput fun t => B t.1 t.2)

theorem scale (hw : Small bank.B N) (q : ι → ℂ)
    (read : (antimix mode bank head).Moves (fun _ => 0) sc q) :
    Executes mode cl bank N (hdr := hdr) head (fun i => q i • (1:Op)) N (fun _ => 0) := by
  have ix : ((antimix mode bank head).scan N).FreeWord During.j := ⟨PolyCan.second,hw.during⟩
  exact onePass (pos := fun _ i => i) (gain := fun i _ => q i) hw ix
    (read.transfer (FreeReads.scan _ N)) (fun _ _ h => h) (fun _ _ _ => rfl)

theorem scale_word (hf : b.FreeWord f) (small : ∀ i, f i≤g i) :
    b.Moves (fun i => 2^g i) sc (fun i => ((2:ℂ)^f i)⁻¹) := by
  let s (_ : ι) (j : ℕ) := ((2:ℂ)^j)⁻¹
  have u : b.Moves (fun _ => 0) sc (fun i => s i 0) := Can.one.congr fun _ => by simp [s]
  have old := tokenNow (t := sc) b f s
  have next := old.mul ((Can.one.add Can.one).inv fun _ => by norm_num)
  have calc' := repeatM (t := sc) (u := fun _ _ => 0) hf s u
    (next.congr fun d => by simp only [s,pow_succ,one_add_one_eq_two,mul_inv_rev]; ring)
  exact calc'.mono fun i => by simpa using (small i).trans Nat.lt_two_pow_self.le

theorem readField (q : Ready b g f) (hj : b.FreeWord j) (fit : ∀ i, j i≤g i)
    (hx : b.FreeWord x) : b.FreeWord (fun i => field (f i) (j i) (x i)) :=
  (hx.div (q.tools.power hj fit)).residue q.power

theorem updateField (q : Ready b g f) (hj : b.FreeWord j) (fit : ∀ i, j i≤g i)
    (hy : b.FreeWord y) (short : ∀ i, y i<2^f i) (hx : b.FreeWord x) :
    b.FreeWord (fun i => update (j i) (y i) (x i)) := by
  have s := q.tools.power hj fit
  have w (i : ι) : 2^f i ≤ cap (f i) := Nat.pow_le_pow_right (by decide) (by omega)
  have z := q.xor (readField q hj fit hx) hy
    (fun i => (field_lt ..).trans_le (w i)) (fun i => (short i).trans_le (w i))
  exact ((hx.residue s).add (s.mul (z.add (q.power.mul ((hx.div s).div q.power))))).congr
    fun i => (change_formula (short i) ..).symm

theorem cnot_read {a b' : ι → ℕ} (q : Ready b g f)
    (ha : b.FreeWord a) (hb : b.FreeWord b') (ax : ∀ i, a i≤g i) (bx : ∀ i, b' i≤g i)
    (hx : b.FreeWord x) : b.FreeWord (fun i => cnot (f i) (a i) (b' i) (x i)) :=
  updateField q ha ax (readField q hb bx hx) (fun _ => field_lt ..) hx

theorem cnot_paid {a b' : ι → ℕ} (q : Ready (antimix mode bank head) g f)
    (ha : (antimix mode bank head).FreeWord a) (hb : (antimix mode bank head).FreeWord b')
    (fit : ∀ i, a i+f i≤g i) (bx : ∀ i, b' i≤g i) :
    Executes mode cl bank (fun i => 2^g i) (hdr := hdr) head
      (fun i => pull (cnot (f i) (a i) (b' i))) (fun i => 2^g i) (fun _ => 0) := by
  let E := FreeReads.scan (antimix mode bank head) (fun i => 2^g i)
  have ix : ((antimix mode bank head).scan (fun i => 2^g i)).FreeWord During.j :=
    ⟨PolyCan.second,q.hw.during⟩
  exact permute (pos := fun i => cnot (f i) (a i) (b' i)) q.hw
    (cnot_read (q.link E) (ha.transfer E) (hb.transfer E)
      (fun d => (Nat.le_add_right ..).trans (fit d.i)) (fun d => bx d.i) ix)
    (fun i _ ht => change_lt ht (field_lt ..) (fit i))

end
end Pro8.Bare

end

section

namespace Pro8.Bare
open Finset Pro8.JointSelector Pro8.Shear
open Pro8.MixedLifts (Executes)
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 1200000
universe u

abbrev cacheTy := p kitTy sc
def cache (k f : ℕ) : cacheTy.T := (kit k f,((2:ℂ)^f)⁻¹)

variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.T} {N : ι → ℕ} {A : ι → Op}
  {f k j a' b' fee W Z : ι → ℕ} {b : Bench mode ι}

local notation "B0" => antimix mode bank head
local notation "V" => fun i => 2^k i
local notation "Do" => Executes mode cl bank (fun i => 2^k i) (hdr := hdr) head

theorem cache_paid (hk : b.FreeWord k) (hf : b.FreeWord f)
    (hw : Small b.size (fun i => 2^k i)) (fit : ∀ i, 4*f i≤k i) :
    b.Moves (fun i => 2^k i) cacheTy (fun i => cache (k i) (f i)) :=
  (Shear.build hk hf hw fit).pair (scale_word hf fun i => by have := fit i; omega)

theorem box_paid (hw : Small bank.B (fun i => 2^k i))
    (gain : (B0).Moves (fun _ => 0) sc (fun i => ((2:ℂ)^f i)⁻¹))
    (hj : (B0).FreeWord j) (hf : (B0).FreeWord f) (fit : ∀ i, j i+f i≤k i)
    (supply : Slab.Walsh mode cl bank f fee)
    (run : Do A W Z) :
    Do (fun i => box (f i) (j i) (A i)) (fun i => 9*2^k i+W i)
      (fun i => 2*(Slab.rows (k i) (f i)*fee i)+Z i) := by
  have H := Slab.walsh fit hw hj hf supply
  have D := scale (cl := cl) hw _ gain
  have p := chain D (chain (chain H run) H)
  have eq (i : ι) : (((2:ℂ)^f i)⁻¹ • (1:Op)) * (Slab.H (f i) (j i) * A i * Slab.H (f i) (j i))
      = box (f i) (j i) (A i) := by rw [smul_mul_assoc,one_mul]; rfl
  simp only [eq] at p
  exact p.mono (fun _ => by dsimp; omega) fun _ => by dsimp; omega



end
end Pro8.Bare

end

section

namespace Pro8.Orbit
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.WeightedAdjacency Pro8.Slab
noncomputable section
set_option maxHeartbeats 2600000
universe u

def standard (n : ℕ) := ∑ j : Fin n, JordanWigner.gamma j.val

variable {mode : Bool} {cl : Paint} {ι : Type u} {r : Port} {bank : Bank r ι}
  {m n k : ι → ℕ} {F : ∀ i, Frame (m i) (n i) (k i)}
  {hdr : Ty} {head : ι → hdr.T} {work fee : ι → ℕ}


end
end Pro8.Orbit

end

section

namespace Pro8
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.WeightedAdjacency Pro8.Orbit
open Pro8.MixedLifts (Executes)
noncomputable section
set_option maxHeartbeats 2300000
universe u
variable {mode : Bool} {cl : Paint} {ι : Type u} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.T} {W P : ι → ℕ}

namespace SpinBlock
variable {s : ι → Shape} {b : Bench mode ι}


local notation "N" => (fun i => 2^Shape.k (s i))


end SpinBlock
end
end Pro8

end

section

namespace Pro8.SpinBlock
open Finset OAI.PowerSaving Pro8.WeightedAdjacency Pro8.Orbit
open Pro8.CliffordCNOT (cat cat_lt low high signs)
open Pro8.Slab (rebuild cat_mod cat_div trunc)
noncomputable section
set_option maxHeartbeats 1600000

def turn (a b x : ℕ) := cat b (x%2^a) (x/2^a)
def rotated (a b : ℕ) (f : Vec) : Vec := fun y => f (turn b a y)
def padded (w : ℕ) (f : Vec) : Vec := fun y => signed y w * f y

variable {a b i k w n x : ℕ}

theorem upper (h : a+b=k) (hx : x<2^k) : x/2^a<2^b := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),←pow_add,Nat.add_comm,h]
  exact hx

theorem turn_lt (h : a+b=k) (hx : x<2^k) : turn a b x < 2^k :=
  (cat_lt (Nat.mod_lt x (Nat.two_pow_pos a)) (upper h hx)).trans_eq
    (by rw [←pow_add,h])

theorem undo (h : a+b=k) (hx : x<2^k) (hi : i<b) :
    turn b a (WeightedAdjacency.flip (turn a b x) i) = WeightedAdjacency.flip x (a+i) := by
  have ht := upper h hx
  have hu := valid_flip ht hi
  rw [turn,turn,low ht hi,cat_mod hu,cat_div hu,
    ←high (Nat.mod_lt x (Nat.two_pow_pos a)),rebuild]

theorem sign_prefix (h : a+b=k) (hx : x<2^k) (hi : i<b) :
    signed x a * signed (turn a b x) i = signed x (a+i) := by
  rw [←trunc i b _ hi,turn,cat_mod (upper h hx),signed,signed,signed,sum_range_add,pow_add]
  refine congrArg (_ * ·) (congrArg ((-1:ℂ)^·) (sum_congr rfl fun j _ => ?_))
  simp only [Nat.testBit_eq_decide_div_mod_eq,Nat.div_div_eq_div_mul,pow_add]

theorem rotate (h : a+b=k) (hx : x<2^k) (hw : w≤b) (f : Vec) :
    adj a signed f x + signed x a * adj w signed (rotated a b f) (turn a b x) =
      adj (a+w) signed f x := by
  rw [adj,adj,adj,sum_range_add,mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun i hi => ?_)
  have lt := (mem_range.mp hi).trans_le hw
  rw [rotated,undo h hx lt,←mul_assoc,sign_prefix h hx lt]

theorem trim (hw : w≤n) (f : Vec) (x : ℕ) :
    (1+1:ℂ)⁻¹ * (adj n signed f x - signed x w * adj n signed (padded w f) x) =
      adj w signed f x := by
  have sqw : signed x w * signed x w = 1 := by
    rw [←sq,signed,←pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  rw [adj,adj,adj,mul_sum,←sum_sub_distrib,mul_sum]
  have step (j : ℕ) : (1+1:ℂ)⁻¹ * (signed x j * f (WeightedAdjacency.flip x j) -
      signed x w * (signed x j * padded w f (WeightedAdjacency.flip x j))) =
      if j<w then signed x j * f (WeightedAdjacency.flip x j) else 0 := by
    rw [padded,signs]
    split_ifs
    · linear_combination ((1+1:ℂ)⁻¹ * signed x j * f (WeightedAdjacency.flip x j)) * sqw
    · linear_combination -((1+1:ℂ)⁻¹ * signed x j * f (WeightedAdjacency.flip x j)) * sqw
  simp_rw [step]
  rw [←sum_filter]
  have eq : (range n).filter (fun j => j<w) = range w := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [eq]

end
end Pro8.SpinBlock

end

section

namespace Pro8.SpinBlock
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.WeightedAdjacency Pro8.Orbit
noncomputable section
set_option maxHeartbeats 1800000
universe u

variable {mode : Bool} {cl : Paint} {ι : Type u} {b : Bench mode ι}
  {k x a d l n : ι → ℕ} {f : ι → Vec}

theorem Ready.turn (q : Ready b k) (ha : b.FreeWord a) (hd : b.FreeWord d)
    (hx : b.FreeWord x) (eq : ∀ i, a i+d i=k i) :
    b.FreeWord (fun i => SpinBlock.turn (a i) (d i) (x i)) := by
  have L := q.power ha fun i => (Nat.le_add_right ..).trans_eq (eq i)
  have H := q.power hd fun i => (Nat.le_add_left ..).trans_eq (eq i)
  exact ((hx.residue L).mul H).add (hx.div L)

variable (q : Ready b k) (ha : b.FreeWord a) (hd : b.FreeWord d) (hl : b.FreeWord l)
  (eq : ∀ i, a i+d i=k i) (fit : ∀ i, l i≤d i)
include q ha hd hl eq fit

theorem feed_pair
    (data : b.Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (2^k i) (f i))) :
    b.Moves (fun i => 2^k i) (ary cl) (fun i => Tape.tab (2^k i) (rotated (a i) (d i) (f i))) ∧
    b.Moves (fun i => 2^k i) (ary cl)
      (fun i => Tape.tab (2^k i) (padded (l i) (rotated (a i) (d i) (f i)))) := by
  let N i := 2^k i
  have len : b.FreeWord N := ⟨(Can.len data q.hw).toPoly _,q.hw⟩
  let E := FreeReads.scan b N
  have j := scanIndex len
  have rev i : d i+a i=k i := (Nat.add_comm ..).trans (eq i)
  have addr := (q.transfer E).turn (hd.transfer E) (ha.transfer E) j fun t => rev t.i
  have val := Can.pick (t := c cl) (n := fun t : During N => N t.i)
    (fun t => f t.i) (data.transfer E) addr.toMoves fun t => turn_lt (rev t.i) t.hj
  have ph := (q.transfer E).phase j (hl.transfer E) fun t =>
    (fit t.i).trans ((Nat.le_add_left ..).trans_eq (eq t.i))
  exact ⟨arrayNow (t := c cl) len (fun i => rotated (a i) (d i) (f i)) val,
    arrayNow (t := c cl) len (fun i => padded (l i) (rotated (a i) (d i) (f i))) (ph.mul val)⟩

theorem combine_pair (cut : ∀ i, l i≤n i)
    (old : b.Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (2^k i) (standard (a i) (f i))))
    (left : b.Moves (fun _ => 0) (ary cl)
      (fun i => Tape.tab (2^k i) (standard (n i) (rotated (a i) (d i) (f i)))))
    (right : b.Moves (fun _ => 0) (ary cl)
      (fun i => Tape.tab (2^k i) (standard (n i) (padded (l i) (rotated (a i) (d i) (f i)))))) :
    b.Moves (fun i => 2^k i) (ary cl)
      (fun i => Tape.tab (2^k i) (standard (a i+l i) (f i))) := by
  let N i := 2^k i
  have len : b.FreeWord N := ⟨(Can.len old q.hw).toPoly _,q.hw⟩
  let E := FreeReads.scan b N
  have j := scanIndex len
  have r := q.transfer E
  have addr := r.turn (ha.transfer E) (hd.transfer E) j fun t => eq t.i
  have first := Can.pick (t := c cl) (n := fun t : During N => N t.i)
    (fun t => standard (a t.i) (f t.i)) (old.transfer E) j.toMoves fun t => t.hj
  have u := Can.pick (t := c cl) (n := fun t : During N => N t.i)
    (fun t => standard (n t.i) (rotated (a t.i) (d t.i) (f t.i)))
    (left.transfer E) addr.toMoves fun t => turn_lt (eq t.i) t.hj
  have v := Can.pick (t := c cl) (n := fun t : During N => N t.i)
    (fun t => standard (n t.i) (padded (l t.i) (rotated (a t.i) (d t.i) (f t.i))))
    (right.transfer E) addr.toMoves fun t => turn_lt (eq t.i) t.hj
  have ph := r.phase addr (hl.transfer E) fun t =>
    (fit t.i).trans ((Nat.le_add_left ..).trans_eq (eq t.i))
  have lo := r.phase j (ha.transfer E) fun t => (Nat.le_add_right ..).trans_eq (eq t.i)
  have half : (b.scan N).Moves (fun _ => 0) sc (fun _ => ((1:ℂ)+1)⁻¹) :=
    (Can.one.add Can.one).inv fun _ => by norm_num
  refine arrayNow (t := c cl) len (fun i => standard (a i+l i) (f i))
    ((first.add (lo.mul (half.mul (u.sub (ph.mul v))))).congr fun t => ?_)
  simp only [standard,JordanWigner.sum_eq]
  rw [trim (cut t.i),rotate (eq t.i) t.hj (fit t.i)]

end
end Pro8.SpinBlock

end

section

namespace Pro8.SpinBlock
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.WeightedAdjacency Pro8.Orbit
open Pro8.MixedLifts (Executes)
noncomputable section
set_option maxHeartbeats 2300000
universe u

variable {mode : Bool} {cl : Paint} {ι : Type u} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.T} {W P V G k a d l n : ι → ℕ}
local notation "N" => (fun i => (2:ℕ)^k i)
local notation "Run" => Executes mode cl bank N (hdr := hdr) head
local notation "C" => ctx mode bank head

theorem append (q : Ready C k)
    (ha : (C).FreeWord a) (hd : (C).FreeWord d) (hl : (C).FreeWord l)
    (eq : ∀ i, a i+d i=k i) (fit : ∀ i, l i≤d i) (cut : ∀ i, l i≤n i)
    (old : Run (fun i => standard (a i)) V G)
    (run : Run (fun i => standard (n i)) W P) :
    Run (fun i => standard (a i+l i)) (fun i => V i+2*W i+3*2^k i)
      (fun i => G i+2*P i) := by
  let φ (t : ι × Vec) := t.1
  let K := bank.comap φ
  let size (t : ι × Vec) := 2^k t.1
  let src (t : ι × Vec) := (head t.1,Tape.tab (size t) t.2)
  let b := ctx (s := p hdr (ary cl)) mode K src
  have E : b.FreeReads C φ := ⟨Can.first,Small.self _⟩
  have data : b.Moves (fun _ => 0) (ary cl) (fun t => Tape.tab (size t) t.2) := Can.second
  have top : b.Moves size hdr (fun t => head t.1) := Can.first
  have pair := feed_pair (q.transfer E) (ha.transfer E) (hd.transfer E) (hl.transfer E)
    (fun t => eq t.1) (fun t => fit t.1) data
  let x (t : ι × Vec) := rotated (a t.1) (d t.1) t.2
  let y (t : ι × Vec) := padded (l t.1) (x t)
  have left := (Able.of_can (b := K) (top.pair pair.1)).comp (run.atInput x)
  have right := (Able.of_can (b := K) (top.pair pair.2)).comp (run.atInput y)
  have both := Able.fork old (left.fork right)
  let out (t : ι × Vec) := (Tape.tab (size t) (standard (a t.1) t.2),
    Tape.tab (size t) (standard (n t.1) (x t)),Tape.tab (size t) (standard (n t.1) (y t)))
  let R := p (ary cl) (p (ary cl) (ary cl))
  let D := FreeReads.extend (t := R) b out
  let B := b.extend R out
  have final : B.Moves (fun _ => 0) R out := newestMoves (t := R) b out
  have finish := combine_pair (cl := cl) (b := B) (n := fun t : ι × Vec => n t.1) (f := Prod.snd)
    (q.transfer (D.next E)) (ha.transfer (D.next E)) (hd.transfer (D.next E))
    (hl.transfer (D.next E)) (fun t => eq t.1) (fun t => fit t.1) (fun t => cut t.1)
    final.fst final.snd.fst final.snd.snd
  exact (both.save (Able.of_can finish)).mono (fun _ => by simp only [size,id_eq,φ]; omega)
    fun _ => by dsimp; omega

theorem base (hw : Small bank.B N) :
    Run (fun _ => standard 0) N (fun _ => 0) := by
  let K := bank.comap (Prod.fst : ι × Vec → ι)
  let size (t : ι × Vec) := 2^k t.1
  let src (t : ι × Vec) := (head t.1,Tape.tab (size t) t.2)
  let b := ctx (s := p hdr (ary cl)) mode K src
  have data : b.Moves (fun _ => 0) (ary cl) (fun t => Tape.tab (size t) t.2) := Can.second
  have len : b.FreeWord size :=
    ⟨(Can.len data (hw.reindex Prod.fst)).toPoly _,hw.reindex Prod.fst⟩
  have step := arrayNow (t := c cl) len (fun t => standard 0 t.2)
    (Can.zero.congr fun _ => by simp [standard])
  exact Able.of_can step

end
end Pro8.SpinBlock

end

section

namespace Pro8.SpinBlock
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.WeightedAdjacency Pro8.Orbit
open Pro8.MixedLifts (Executes)
noncomputable section
set_option maxHeartbeats 2300000
universe u

variable {mode : Bool} {cl : Paint} {ι : Type u} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.T} {W P k n : ι → ℕ}
local notation "N" => (fun i => (2:ℕ)^k i)
local notation "Run" => Executes mode cl bank N (hdr := hdr) head
local notation "C" => (ctx mode bank head)

def group (a m k : ℕ) := min (a*m) k

theorem many (q : Ready C k)
    (hk : (C).FreeWord k) (hn : (C).FreeWord n)
    (run : Run (fun i => standard (n i)) W P) (M : ℕ) :
    Run (fun i => standard (group M (n i) (k i)))
      (fun i => 2^k i + M*(2*W i+3*2^k i)) (fun i => M*(2*P i)) := by
  induction M with
  | zero =>
    simpa only [group,Nat.zero_mul,Nat.zero_min,add_zero] using
      base (mode := mode) (cl := cl) (hdr := hdr) (bank := bank) (head := head) q.hw
  | succ m ih =>
    let a i := group m (n i) (k i)
    let d i := k i-a i
    let l i := min (n i) (d i)
    have ha : (C).FreeWord a :=
      (hk.sub (hk.sub ((WordIn.wc m).mul hn))).congr fun i => by dsimp [a,group]; omega
    have hd : (C).FreeWord d := hk.sub ha
    have hl : (C).FreeWord l := (hn.sub (hn.sub hd)).congr fun i => by dsimp [l]; omega
    have h := append q ha hd hl (fun i => by dsimp [a,group,d]; omega)
      (fun _ => min_le_right ..) (fun _ => min_le_left ..) ih run
    have eq : (fun i => group (m+1) (n i) (k i)) = fun i => a i+l i := by
      funext i
      dsimp [group,a,l,d]
      rw [Nat.succ_mul]
      omega
    exact (Able.cong h (fun _ => rfl) (fun t => by dsimp only; rw [congrFun eq t.1])).mono
      (fun _ => by dsimp only; rw [Nat.succ_mul m]; omega) fun _ => by dsimp only; rw [Nat.succ_mul m]

end
end Pro8.SpinBlock

end

section

namespace Pro8.Register
open Finset WeightedAdjacency JordanWigner
noncomputable section
set_option maxHeartbeats 1200000

structure Layout where
  m : ℕ
  d : ℕ
  a : ℕ
  w : ℕ
  pos : 0<w
  gap : w<d
  fit : a+w≤d

namespace Layout
variable (s : Layout) {i j : ℕ}
def cap := s.m*s.d
def n := s.m*s.w
def lower (i : ℕ) := s.d*(i/s.w) + (s.a+i%s.w)
def skip (u : ℕ) := u + if u<s.a then 0 else s.w
def upper (i : ℕ) := s.d*(i/(s.d-s.w)) + s.skip (i%(s.d-s.w))
def src (i : ℕ) := if i<s.n then s.lower i else s.upper (i-s.n)

theorem short : s.n ≤ s.cap := Nat.mul_le_mul_left _ s.gap.le
theorem lo (i : ℕ) : s.a+i%s.w < s.d := by
  have := Nat.mod_lt i s.pos
  have := s.fit
  omega

theorem hi (i : ℕ) : s.skip (i%(s.d-s.w)) < s.d := by
  have := Nat.mod_lt i (Nat.sub_pos_of_lt s.gap)
  unfold skip
  split <;> omega

private theorem ascending (d w : ℕ) (f : ℕ → ℕ) (b : ∀ i, f (i%w)<d)
    (m : StrictMono f) : StrictMono (fun i => d*(i/w)+f (i%w)) := by
  intro i j h
  dsimp
  rcases (Nat.div_le_div_right h.le (c := w)).eq_or_lt with e|l
  · have h₁ := Nat.div_add_mod i w
    rw [e] at h₁
    have h₂ := Nat.div_add_mod j w
    rw [e]
    exact Nat.add_lt_add_left (m (by omega)) _
  · have v := Nat.mul_le_mul_left d l
    rw [Nat.mul_succ] at v
    have := b i
    omega

theorem ordered : StrictMono s.lower :=
  ascending s.d s.w (s.a+·) s.lo fun _ _ h => Nat.add_lt_add_left h _
theorem others : StrictMono s.upper :=
  ascending s.d (s.d-s.w) s.skip s.hi (by
    intro i j h
    unfold skip
    split <;> split <;> omega)

theorem apart (i j : ℕ) : s.lower i ≠ s.upper j := by
  intro h
  have e := congrArg (· % s.d) h
  simp only [lower,upper,Nat.mul_add_mod,Nat.mod_eq_of_lt (s.lo i),Nat.mod_eq_of_lt (s.hi j)] at e
  unfold skip at e
  have := Nat.mod_lt i s.pos
  split at e <;> omega

theorem unique : Function.Injective s.src := by
  intro i j h
  unfold src at h
  split at h <;> split at h
  · exact s.ordered.injective h
  · exact (s.apart _ _ h).elim
  · exact (s.apart _ _ h.symm).elim
  · have := s.others.injective h
    omega

theorem inside (h : i<s.cap) : s.src i<s.cap := by
  unfold src
  split
  next l =>
    have q := (Nat.div_lt_iff_lt_mul s.pos).mpr l
    have r := Nat.mul_le_mul_left s.d q
    rw [Nat.mul_succ,Nat.mul_comm s.d s.m] at r
    have := s.lo i
    unfold cap lower
    omega
  next l =>
    have w : i-s.n < s.m*(s.d-s.w) := by
      rw [Nat.mul_sub]
      unfold cap at h
      unfold n at *
      omega
    have q := (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt s.gap)).mpr w
    have r := Nat.mul_le_mul_left s.d q
    rw [Nat.mul_succ,Nat.mul_comm s.d s.m] at r
    have := s.hi (i-s.n)
    unfold cap upper
    omega

theorem covers (h : i<s.cap) : ∃ j, j<s.cap ∧ s.src j=i := by
  let e (j : Fin s.cap) : Fin s.cap := ⟨s.src j,s.inside j.isLt⟩
  have inj : Function.Injective e := fun _ _ eq => Fin.ext (s.unique (congrArg Fin.val eq))
  obtain ⟨j,hj⟩ := Finite.injective_iff_surjective.mp inj ⟨i,h⟩
  exact ⟨j,j.isLt,congrArg Fin.val hj⟩
end Layout
end
end Pro8.Register

end

section

namespace Pro8.Register
open Finset WeightedAdjacency
noncomputable section
set_option maxHeartbeats 1100000

variable {x y d j : ℕ}
theorem low (h : x<2^d) (hj : j<d) (y : ℕ) :
    (x + 2^d*y).testBit j = x.testBit j := by
  have e := Nat.testBit_mod_two_pow (x+2^d*y) d j
  simpa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,hj] using e.symm

theorem high (h : x<2^d) (hj : d≤j) (y : ℕ) :
    (x + 2^d*y).testBit j = y.testBit (j-d) := by
  conv => lhs; rw [←Nat.sub_add_cancel hj,Nat.testBit_add]
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt h,zero_add]

namespace Layout
variable (s : Layout) {k i : ℕ}

def digits (x t : ℕ) := ∑ j ∈ range t,
  2^j * if x.testBit (s.src j) then 1 else 0
def pack (x : ℕ) := s.digits x s.cap + 2^s.cap * (x/2^s.cap)

theorem limit (x t : ℕ) : s.digits x t < 2^t := by
  induction t with
  | zero => simp [digits]
  | succ t ih =>
    rw [digits,sum_range_succ,pow_succ]
    unfold digits at ih
    split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega

theorem digit (x : ℕ) (h : j<d) : (s.digits x d).testBit j = x.testBit (s.src j) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [digits,sum_range_succ]
    change (s.digits x d + 2^d * if x.testBit (s.src d) then 1 else 0).testBit j = _
    rcases (show j≤d by omega).eq_or_lt with e|l
    · subst j
      rw [high (s.limit x d) le_rfl]
      cases x.testBit (s.src d) <;> simp
    · rw [low (s.limit x d) l]
      exact ih l

theorem bottom (x : ℕ) (h : i<s.cap) : (s.pack x).testBit i = x.testBit (s.src i) :=
  (low (s.limit x s.cap) h _).trans (s.digit x h)

theorem top (x : ℕ) (h : s.cap≤ i) : (s.pack x).testBit i = x.testBit i := by
  rw [pack,high (s.limit x s.cap) h,←Nat.testBit_add,Nat.sub_add_cancel h]

theorem perm : Function.Injective s.pack := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro i
  rcases lt_or_ge i s.cap with l|l
  · obtain ⟨j,hj,rfl⟩ := s.covers l
    rw [←s.bottom x hj,eq,s.bottom _ hj]
  · rw [←s.top x l,eq,s.top _ l]

theorem bounded (h : s.cap≤k) (hx : x<2^k) : s.pack x<2^k := by
  have q : x/2^s.cap < 2^(k-s.cap) := by
    apply Nat.div_lt_of_lt_mul
    rwa [←pow_add,Nat.add_sub_of_le h]
  have v := Nat.mul_le_mul_left (2^s.cap) q
  rw [Nat.mul_succ,←pow_add,Nat.add_sub_of_le h] at v
  have := s.limit x s.cap
  unfold pack
  omega

theorem onto (h : s.cap≤k) (hx : x<2^k) : ∃ j, j<2^k ∧ s.pack j=x := by
  let e (j : Fin (2^k)) : Fin (2^k) := ⟨s.pack j,s.bounded h j.isLt⟩
  have inj : Function.Injective e := fun _ _ eq => Fin.ext (s.perm (congrArg Fin.val eq))
  obtain ⟨j,hj⟩ := Finite.injective_iff_surjective.mp inj ⟨x,hx⟩
  exact ⟨j,j.isLt,congrArg Fin.val hj⟩

theorem toggle (x : ℕ) (h : j<s.n) :
    s.pack (WeightedAdjacency.flip x (s.lower j)) = WeightedAdjacency.flip (s.pack x) j := by
  have a : j<s.cap := h.trans_le s.short
  have u : s.src j = s.lower j := ite_eq_left h
  rw [←u]
  apply Nat.eq_of_testBit_eq
  intro i
  rcases lt_or_ge i s.cap with l|l
  · rw [s.bottom _ l,WeightedAdjacency.flip,WeightedAdjacency.flip,Nat.testBit_xor,Nat.testBit_xor,
      s.bottom _ l]
    by_cases eq : j=i
    · subst i
      simp
    · simp [eq,show s.src j≠s.src i from fun e => eq (s.unique e)]
  · rw [s.top _ l,WeightedAdjacency.flip,WeightedAdjacency.flip,Nat.testBit_xor,Nat.testBit_xor,
      s.top _ l]
    simp [(a.trans_le l).ne,((s.inside a).trans_le l).ne]

theorem local_digits (x : ℕ) : s.digits (x%2^s.cap) s.cap = s.digits x s.cap := by
  refine sum_congr rfl fun j hj => ?_
  simp [Nat.testBit_mod_two_pow,s.inside (mem_range.mp hj)]

theorem local_pack (x : ℕ) : s.pack (x%2^s.cap) = s.pack x%2^s.cap := by
  rw [pack,pack,s.local_digits,Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)),mul_zero,
    add_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (s.limit _ _)]
end Layout
end
end Pro8.Register

end

section

namespace Pro8.Register.Layout
open Finset Pro8.WeightedAdjacency Pro8.JordanWigner OAI.PowerSaving
noncomputable section
set_option maxHeartbeats 1100000

variable (s : Layout) {k i j : ℕ}
def ratio (x j : ℕ) := signed x (s.lower j) * signed (s.pack x) j
def factor (x j : ℕ) := if (s.pack x).testBit j then s.ratio x j else 1
def gauge (x : ℕ) := ∏ j ∈ range s.n, s.factor x j

private theorem unitSign (x j : ℕ) : signed x j * signed x j = 1 := by
  rw [←sq,signed,←pow_mul,Nat.mul_comm,pow_mul]
  norm_num

theorem unitFactor (x j : ℕ) : s.factor x j * s.factor x j = 1 := by
  unfold factor ratio
  split
  · rw [mul_mul_mul_comm,unitSign,unitSign,one_mul]
  · rw [one_mul]

theorem unit (x : ℕ) : s.gauge x * s.gauge x = 1 := by
  rw [gauge,←prod_mul_distrib]
  exact prod_eq_one fun _ _ => s.unitFactor ..

theorem same_ratio (x i : ℕ) (hj : j<s.n) :
    s.ratio (WeightedAdjacency.flip x (s.lower j)) i = s.ratio x i := by
  rw [ratio,ratio,s.toggle _ hj,CliffordCNOT.signs,CliffordCNOT.signs]
  simp only [s.ordered.lt_iff_lt]
  split <;> simp

theorem edge (x : ℕ) (hj : j<s.n) :
    s.gauge x * s.gauge (WeightedAdjacency.flip x (s.lower j)) = s.ratio x j := by
  rw [gauge,gauge,←prod_mul_distrib,prod_eq_single_of_mem j (mem_range.mpr hj)]
  · rw [factor,factor,s.same_ratio _ _ hj,s.toggle _ hj]
    cases e : (s.pack x).testBit j <;> simp [WeightedAdjacency.flip,Nat.testBit_xor,e]
  · intro i _ ne
    have e : s.factor (WeightedAdjacency.flip x (s.lower j)) i = s.factor x i := by
      rw [factor,factor,s.same_ratio _ _ hj,s.toggle _ hj]
      simp [WeightedAdjacency.flip,Nat.testBit_xor,ne.symm]
    rw [e,s.unitFactor]

theorem local_gauge (x : ℕ) : s.gauge (x%2^s.cap) = s.gauge x := by
  refine prod_congr rfl fun j hj => ?_
  have a := mem_range.mp hj
  have b := a.trans_le s.short
  have c := s.inside b
  rw [src,ite_eq_left a] at c
  simp [factor,ratio,s.local_pack,Nat.testBit_mod_two_pow,b,Slab.trunc _ _ _ b,Slab.trunc _ _ _ c]

def action := ∑ j ∈ range s.n, gamma (s.lower j)

theorem groups : s.action = ∑ b ∈ range s.m, ∑ j ∈ range s.w, gamma (s.d*b+(s.a+j)) := by
  have h (m : ℕ) : (∑ j ∈ range (m*s.w), gamma (s.lower j)) =
      ∑ b ∈ range m, ∑ j ∈ range s.w, gamma (s.d*b+(s.a+j)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]
      refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
      rw [lower,DigitArith.div_join (mem_range.mp hj),DigitArith.mod_join (mem_range.mp hj)]
  exact h s.m

def pull : Op where
  toFun f x := s.gauge x * f (s.pack x)
  map_add' f g := by funext x; exact mul_add ..
  map_smul' z f := by funext x; exact mul_left_comm _ z _

def push : Op where
  toFun f x := let j := Function.invFun s.pack x
               s.gauge j * f j
  map_add' f g := by funext x; exact mul_add ..
  map_smul' z f := by funext x; exact mul_left_comm _ z _

theorem push_at (x : ℕ) (f : WeightedAdjacency.Line) : s.push f (s.pack x) = s.gauge x * f x := by
  change s.gauge (Function.invFun s.pack (s.pack x)) * f (Function.invFun s.pack (s.pack x)) = _
  rw [Function.leftInverse_invFun s.perm x]


theorem push_pull : s.push * s.pull = 1 := by
  apply LinearMap.ext
  intro f
  funext x
  obtain ⟨y,_,rfl⟩ := s.onto (le_max_right x s.cap)
    (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (le_max_left x s.cap)))
  rw [Module.End.mul_apply,s.push_at]
  change s.gauge y * (s.gauge y * f (s.pack y)) = f (s.pack y)
  rw [←mul_assoc,s.unit,one_mul]

theorem release : s.pull * Orbit.standard s.n * s.push = s.action := by
  apply LinearMap.ext
  intro f
  funext x
  change s.gauge x * (Orbit.standard s.n (s.push f)) (s.pack x) = eval f x s.action
  rw [Orbit.standard,sum_eq,action,map_sum,adj,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  change _ = generator 0 (s.lower j) f x
  have h := mem_range.mp hj
  rw [←s.toggle _ h,s.push_at,JordanWigner.apply,pow_zero,Nat.div_one,zero_add]
  rw [←mul_assoc,←mul_assoc,mul_right_comm (s.gauge x),s.edge _ h,ratio,mul_assoc (signed x _) _ (signed (s.pack x) j),
    unitSign,mul_one]

theorem restore : s.push * s.action * s.pull = Orbit.standard s.n := by
  rw [←s.release,←mul_assoc,←mul_assoc,s.push_pull,one_mul,mul_assoc,s.push_pull,mul_one]

end
end Pro8.Register.Layout

end

section


namespace Pro8.Bare
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 600000
universe u

theorem half_poly (d : ℕ) : ∃ C : ℕ, ∀ k : ℕ, (k+2)^d ≤ C*2^(k/2) := by
  obtain ⟨p,hp⟩ := Filter.eventually_atTop.1
    (Pro9.B10.JointRate.polynomial_volume ((5:ℝ)^d) d)
  let C := (2*(p+1)+2)^d
  refine ⟨C,fun k => ?_⟩
  by_cases h : p+1 ≤ k/2
  · have e : (5:ℕ)^d * (k/2)^d ≤ (2:ℕ)^(k/2) := by
      exact_mod_cast hp (k/2) (by omega)
    refine (Nat.pow_le_pow_left (show k+2 ≤ 5*(k/2) by omega) d).trans ?_
    rw [mul_pow]
    exact e.trans (Nat.le_mul_of_pos_left _ (by unfold C; positivity))
  · exact (Nat.pow_le_pow_left (by omega : k+2 ≤ 2*(p+1)+2) d).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

variable {mode : Bool} {ι : Type u} {b : Bench mode ι} {k n x y j : ι → ℕ}
  {t : Ty}

theorem half_cost (d : ℕ) (fit : ∀ i, n i ≤ 2^(k i/2)) :
    Dom (fun i => 2^k i) (fun i => (n i+1)*(k i+2)^d) := by
  obtain ⟨C,hC⟩ := half_poly d
  refine ⟨2*C+1,fun i => ?_⟩
  have w := Nat.two_pow_pos (k i/2)
  have e : (n i+1)*(k i+2)^d ≤ 2*C*2^k i := by
    calc
      _ ≤ (2*2^(k i/2)) * (C*2^(k i/2)) :=
        Nat.mul_le_mul (by have := fit i; omega) (hC _)
      _ = 2*C*2^(k i/2+k i/2) := by rw [pow_add]; ring
      _ ≤ 2*C*2^k i := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  dsimp only
  rw [add_mul (2*C) 1,one_mul,mul_add (2*C)]
  have := Nat.two_pow_pos (k i)
  omega

theorem table (hn : b.WordIn k n) (fit : ∀ i, n i ≤ 2^(k i/2))
    (f : ι → ℕ → t.T)
    (cell : (b.scan n).PolyMoves (fun d => k d.i) t fun d => f d.i d.j) :
    b.Moves (fun i => 2^k i) (a t) (fun i => Tape.tab (n i) (f i)) := by
  obtain ⟨d,g⟩ := hn.dry
  obtain ⟨e,q⟩ := cell
  have mk := Can.tab (t := t) (v := f) (uB := fun i _ => (k i+2)^(d+e))
    (PolyCan.up g (Nat.le_add_right _ e)) (PolyCan.up q (Nat.le_add_left _ d)) hn.small
  have hc := half_cost (d+e) fit
  refine mk.weaken ((hc.add hc).trans (Dom.of_le fun i => ?_))
  rw [sum_const',add_mul,one_mul]
  have w : 1 ≤ (k i+2)^(d+e) := one_le_pow₀ (by omega)
  have l := Nat.mul_le_mul_left (n i) w
  rw [mul_one] at l
  omega

theorem compact (hk : Small b.size (fun i => 2^k i)) (hn : b.WordIn k n)
    (fit : ∀ i, n i≤k i) : b.WordIn k (fun i => 2^n i) :=
  hn.twoPow ((Small.self k).mono fit)
    (hk.mono fun i => Nat.pow_le_pow_right (by decide) (fit i))

theorem foldScalar (hn : b.WordIn k n) (small : Small k n) (f : ι → ℕ → ℂ)
    (cell : (b.scan n).PolyMoves (fun d => k d.i) sc (fun d => f d.i d.j))
    (z : ℂ) (g : ι → ℕ → ℂ) (op : ℂ → ℂ → ℂ)
    (init : b.PolyMoves k sc (fun _ => z))
    (zero : ∀ i, g i 0 = z)
    (step : ∀ i j, g i (j+1) = op (g i j) (f i j))
    (join : ∀ {κ : Type u} {c : Bench mode κ} {h : κ → ℕ} {x y : κ → ℂ},
      c.PolyMoves h sc x → c.PolyMoves h sc y → c.PolyMoves h sc (fun i => op (x i) (y i))) :
    b.PolyMoves k sc (fun i => g i (n i)) := by
  refine loopPoly (t := sc) hn small g (init.congr fun i => (zero i).symm) ?_
  let C := b.climbs n sc g
  have u : C.FreeReads (b.scan n) id :=
    ⟨Can.first.pair Can.second.fst,Small.self _⟩
  exact (join (c := C) (h := fun d => k d.i) (PolyMoves.token (t := sc) b n k g)
    (PolyMoves.transfer (q := b.scan n) (b := C) (t := sc) (S := fun d => k d.i)
      (x := fun d : During n => f d.i d.j) cell u)).congr fun d => (step _ _).symm

theorem sumScalar (hn : b.WordIn k n) (small : Small k n) (f : ι → ℕ → ℂ)
    (cell : (b.scan n).PolyMoves (fun d => k d.i) sc (fun d => f d.i d.j)) :
    b.PolyMoves k sc (fun i => ∑ t ∈ range (n i), f i t) :=
  foldScalar hn small f cell 0 (fun i j => ∑ t ∈ range j, f i t) (· + ·)
    PolyCan.zero (fun _ => by simp) (fun _ _ => sum_range_succ ..) (fun h g => h.add g)

theorem prodScalar (hn : b.WordIn k n) (small : Small k n) (f : ι → ℕ → ℂ)
    (cell : (b.scan n).PolyMoves (fun d => k d.i) sc (fun d => f d.i d.j)) :
    b.PolyMoves k sc (fun i => ∏ t ∈ range (n i), f i t) :=
  foldScalar hn small f cell 1 (fun i j => ∏ t ∈ range j, f i t) (· * ·)
    PolyCan.one (fun _ => by simp) (fun _ _ => prod_range_succ ..) (fun h g => h.mul g)

theorem bitValue (hk : Small b.size (fun i => 2^k i))
    (hx : b.WordIn k x) (hj : b.WordIn k j) (fit : ∀ i, j i≤k i) :
    b.WordIn k (fun i => if (x i).testBit (j i) then 1 else 0) := by
  have p := compact hk hj fit
  exact ((hx.div p).residue (.wc 2)).congr fun i => by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_true_eq]
    split <;> omega

theorem character (hk : Small b.size (fun i => 2^k i))
    (hn : b.WordIn k n) (fit : ∀ i, n i≤k i)
    (hx : b.WordIn k x) (hy : b.WordIn k y) :
    b.PolyMoves k sc (fun i => Shear.chi (n i) (x i) (y i)) := by
  let E := FreeReads.scan b n
  have p := hk.reindex (During.i (n := n))
  have q (d : During n) : d.j≤k d.i := d.hj.le.trans (fit _)
  have a := bitValue (b := b.scan n) p (hx.transfer E) (scanIndex hn) q
  have c := bitValue (b := b.scan n) p (hy.transfer E) (scanIndex hn) q
  refine prodScalar hn ((Small.self k).mono fit)
    (fun i t => if (x i).testBit t && (y i).testBit t then -1 else 1) ?_
  refine ((a.mul c).dry.branch PolyCan.one PolyCan.one.neg).congr fun d => ?_
  cases (x d.i).testBit d.j <;> cases (y d.i).testBit d.j <;> simp

end
end Pro8.Bare

end

section

namespace Pro8.Bare
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 700000
universe u

variable {mode : Bool} {ι : Type u} {b : Bench mode ι} {k n : ι → ℕ} {t : Ty}

theorem sumWord (hn : b.WordIn k n) (small : Small k n) (f : ι → ℕ → ℕ)
    (cell : (b.scan n).WordIn (fun d => k d.i) fun d => f d.i d.j) :
    b.WordIn k (fun i => ∑ r ∈ range (n i), f i r) := by
  let g (i : ι) (p : ℕ) := ∑ r ∈ range p, f i r
  obtain ⟨a,ha⟩ := cell.small
  have e (i : ι) (p : ℕ) (hp : p≤n i) : g i p ≤ n i * (b.size i+2)^a := by
    have size := Nat.mul_le_mul_right ((b.size i+2)^a) hp
    rw [←sum_const' p] at size
    exact (sum_le_sum fun r hr => ha ⟨i,r,(mem_range.mp hr).trans_le hp⟩).trans size
  have w := hn.small.mul (Small.poly b.size a)
  refine ⟨loopPoly (t := Ty.w) hn small g ((PolyCan.wc 0).congr fun i => by simp [g]) ?_,
    w.mono fun i => e i _ le_rfl⟩
  let C := b.climbs n Ty.w g
  have u : C.FreeReads (b.scan n) id := ⟨Can.first.pair Can.second.fst,Small.self _⟩
  have old : C.WordIn (fun d => k d.i) (fun d => g d.i d.j) :=
    ⟨PolyMoves.token (t := Ty.w) b n k g,
      (w.reindex During.i).mono fun d => e _ _ d.hj.le⟩
  have now : C.WordIn (fun d => k d.i) (fun d => f d.i d.j) := cell.transfer u
  exact (old.add now).dry.congr fun _ => (sum_range_succ ..).symm

theorem expand (hw : Small b.size (fun i => 2^k i)) (hk : b.FreeWord k)
    (hn : b.WordIn k n) (fit : ∀ i, 2*n i≤k i)
    (f : ι → ℕ → t.T) (same : ∀ i x, f i (x%2^n i) = f i x)
    (cell : (b.scan (fun i => 2^n i)).PolyMoves (fun d => k d.i) t fun d => f d.i d.j) :
    b.Moves (fun i => 2^k i) (a t) (fun i => Tape.tab (2^k i) (f i)) := by
  let N i := 2^k i
  let r i := 2^n i
  let v i := Tape.tab (r i) (f i)
  have hs := compact hw hn (fun i => by have := fit i; omega)
  have make : b.Moves N (a t) v := table (t := t) hs
    (fun i => Nat.pow_le_pow_right (by decide) (by have := fit i; omega)) f cell
  have len : b.Moves N w N := Can.wTwo hk.toMoves.anyCost hk.small hw
    (Dom.of_le fun _ => Nat.lt_two_pow_self.le)
  let C := b.extend (a t) v
  let A := FreeReads.extend (t := a t) b v
  let E := FreeReads.scan C N
  have z : C.Moves (fun _ => 0) (a t) v := newestMoves (t := a t) b v
  have width : C.FreeWord r := ⟨(Can.len z hs.small).toPoly _,hs.small⟩
  have j : (C.scan N).FreeWord During.j := ⟨PolyCan.second,hw.during⟩
  have read := Can.pick (t := t) (n := fun d : During N => r d.i)
    (fun d => f d.i) (z.transfer E) (j.residue (width.transfer E)).toMoves
    (fun _ => Nat.mod_lt _ (Nat.two_pow_pos _))
  have done := Can.tab (t := t) (v := f) (uB := fun _ _ => 0)
    (len.transfer A) (read.congr fun d => same _ d.j) hw
  exact make.bind (done.weaken ((Dom.two N).trans (Dom.of_le fun _ => by simp)))

end
end Pro8.Bare

end

section

namespace Pro8.Match
open Finset hiding diag
open Pro8.JointSelector Pro8.ChargedChart Pro8.Bare
open Pro8.Shear (chi chi_swap chi_xor chi_unit field update change_here
  change_other change_commute)
noncomputable section
set_option maxHeartbeats 1800000

def chirp (f j x : ℕ) := chi f (field f j x) (field f (j+f) x)

def sheet (m f x : ℕ) := ∏ i ∈ range m, chirp f (2*f*i) x

def note (f j p x : ℕ) := if p<f then chi f (field f (j+f) x) (2^p)
  else chi f (field f j x) (2^(p-f))

def flip (j : ℕ) : Op where
  toFun g x := g (WeightedAdjacency.flip x j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {f j k p q m i u v : ℕ}

theorem bit_eq (j p x : ℕ) : WeightedAdjacency.flip x (j+p) = update j (2^p) x := by
  rw [WeightedAdjacency.flip, add_comm j, pow_add, update]

theorem block_gap {i b : ℕ} (h : i ≠ b) (f : ℕ) :
    2*f*i + 2*f ≤ 2*f*b ∨ 2*f*b + 2*f ≤ 2*f*i := by
  rw [←Nat.mul_succ, ←Nat.mul_succ]
  exact (Nat.lt_or_gt_of_ne h).imp (Nat.mul_le_mul_left _) (Nat.mul_le_mul_left _)

theorem sheet_unit (m f x : ℕ) : sheet m f x * sheet m f x = 1 := by
  rw [sheet, ←prod_mul_distrib]
  exact prod_eq_one fun _ _ => chi_unit ..

private theorem cross (h : u < 2^f) (j x : ℕ) :
    field f (j+f) (update j u x) = field f (j+f) x :=
  change_other h (Or.inl le_rfl) x

private theorem below (h : v < 2^f) (j x : ℕ) :
    field f j (update (j+f) v x) = field f j x :=
  change_other h (Or.inr le_rfl) x

private theorem chirp_change (j x : ℕ) (h : p < 2*f) :
    chirp f j (WeightedAdjacency.flip x (j+p)) = note f j p x * chirp f j x := by
  unfold note chirp
  by_cases hp : p < f
  · have hu := Nat.pow_lt_pow_right (by decide : 1<2) hp
    rw [ite_eq_left hp, bit_eq, change_here hu, cross hu, chi_swap, chi_xor, chi_swap f
      (field f (j+f) x) (field f j x), mul_comm]
  · have hv := Nat.pow_lt_pow_right (by decide : 1<2) (show p-f<f by omega)
    rw [ite_eq_right hp, show j+p=j+f+(p-f) by omega, bit_eq, below hv,
      change_here hv, chi_xor, mul_comm]

private theorem chirp_other (h : p < 2*f) (sep : j+2*f≤k ∨ k+2*f≤j) (x : ℕ) :
    chirp f k (WeightedAdjacency.flip x (j+p)) = chirp f k x := by
  have hp := Nat.pow_lt_pow_right (by decide : 1<2) h
  rw [chirp, bit_eq, change_other hp (m:=f) (b:=k) (by omega : j+2*f≤k ∨ k+f≤j),
    change_other hp (m:=f) (b:=k+f) (by omega : j+2*f≤k+f ∨ k+f+f≤j), chirp]

theorem sheet_change (hi : i<m) (hp : p<2*f) (x : ℕ) :
    sheet m f (WeightedAdjacency.flip x (2*f*i+p)) =
      note f (2*f*i) p x * sheet m f x := by
  let y := WeightedAdjacency.flip x (2*f*i+p)
  have h (z : ℕ) : sheet m f z =
      chirp f (2*f*i) z * ∏ b ∈ (range m).erase i, chirp f (2*f*b) z :=
    (mul_prod_erase _ _ (mem_range.mpr hi)).symm
  have off : (∏ b ∈ (range m).erase i, chirp f (2*f*b) y) =
      ∏ b ∈ (range m).erase i, chirp f (2*f*b) x := by
    apply prod_congr rfl
    intro b hb
    exact chirp_other hp (block_gap (mem_erase.mp hb).1.symm f) x
  rw [h y, h x, off, chirp_change _ _ hp, mul_assoc]

private theorem low (hp : p<f) (j : ℕ) :
    K f j * (diag (note f j p) * flip (j+p)) = diag (note f j p) * K f j := by
  have h := Nat.pow_lt_pow_right (by decide : 1<2) hp
  apply LinearMap.ext
  intro g
  funext x
  simp only [Module.End.mul_apply]
  rw [K_apply, diag_apply, K_apply,
    ←xor_sum h (fun u => ∑ v ∈ range (2^f), chi f u v *
      g (update (j+f) v (update j u x))), mul_left_comm (note f j p x), mul_sum _ _ (note f j p x)]
  apply congrArg (fun z : ℂ => ((2:ℂ)^f)⁻¹ * z)
  apply sum_congr rfl
  intro u hu
  rw [mul_sum]
  apply sum_congr rfl
  intro v hv
  rw [diag_apply]
  change _ * (_ * g (WeightedAdjacency.flip _ (j+p))) = _
  rw [bit_eq, change_commute j (j+f), change_join, Nat.xor_comm (2^p),
    note, ite_eq_left hp, change_here (mem_range.mp hv), cross (mem_range.mp hu),
    chi_swap f (_ ^^^ v), chi_xor, chi_swap f (2^p) (field f (j+f) x),
    note, ite_eq_left hp, chi_swap f (u ^^^ (2^p)), chi_xor,
    chi_swap f v u, chi_swap f v (2^p)]
  ring

private theorem high (hp : p < 2*f) (hl : ¬ (p<f)) (j : ℕ) :
    K f j * (diag (note f j p) * flip (j+p)) = diag (note f j p) * K f j := by
  have h := Nat.pow_lt_pow_right (by decide : 1<2) (show p-f<f by omega)
  apply LinearMap.ext
  intro g
  funext x
  simp only [Module.End.mul_apply]
  rw [K_apply, diag_apply, K_apply,
    mul_left_comm (note f j p x), mul_sum _ _ (note f j p x)]
  apply congrArg (fun z : ℂ => ((2:ℂ)^f)⁻¹ * z)
  apply sum_congr rfl
  intro u hu
  rw [←xor_sum h (fun v => chi f u v * g (update (j+f) v (update j u x))), mul_sum]
  apply sum_congr rfl
  intro v hv
  rw [diag_apply]
  change _ * (_ * g (WeightedAdjacency.flip _ (j+p))) = _
  rw [show j+p=j+f+(p-f) by omega, bit_eq, change_join, Nat.xor_comm (2^(p-f)),
    note, ite_eq_right hl, below (mem_range.mp hv), change_here (mem_range.mp hu),
    chi_swap f (_ ^^^ u), chi_xor, chi_swap f (2^(p-f)) (field f j x),
    chi_swap f (2^(p-f)) u, note, ite_eq_right hl, chi_xor]
  ring

theorem spectral (hi : i<m) (hp : p<2*f) :
    K f (2*f*i) * diag (sheet m f) * flip (2*f*i+p) =
      diag (note f (2*f*i) p) * (K f (2*f*i) * diag (sheet m f)) := by
  let j := 2*f*i
  have move : diag (sheet m f) * flip (j+p) =
      diag (note f j p) * flip (j+p) * diag (sheet m f) := by
    apply LinearMap.ext
    intro g
    funext x
    change sheet m f x * g (WeightedAdjacency.flip x (j+p)) =
      note f j p x * (sheet m f (WeightedAdjacency.flip x (j+p)) *
      g (WeightedAdjacency.flip x (j+p)))
    have h : note f j p x * note f j p x = 1 := by
      unfold note
      split <;> exact chi_unit ..
    rw [sheet_change hi hp, ←mul_assoc, ←mul_assoc, h, one_mul]
  have roll : K f j * (diag (note f j p) * flip (j+p)) = diag (note f j p) * K f j :=
    if h : p<f then low h j else high hp h j
  rw [mul_assoc, move, ←mul_assoc, roll, mul_assoc]

theorem spectrum (hi : i<m) (hp : p<2*f) (hq : q<2*f) :
    K f (2*f*i) * diag (sheet m f) * pair (2*f*i+p) (2*f*i+q) =
      diag (fun x => note f (2*f*i) p x * note f (2*f*i) q x) *
        (K f (2*f*i) * diag (sheet m f)) := by
  rw [show pair (2*f*i+p) (2*f*i+q) = flip (2*f*i+p) * flip (2*f*i+q) by rfl,
    ←mul_assoc, spectral hi hp, mul_assoc, spectral hi hq, diag_mul, mul_assoc (diag _) (diag _)]

end
end Pro8.Match

end

section

namespace Pro8.Match
open Finset hiding diag
open Pro8.JointSelector Pro8.ChargedChart Pro8.Bare
open Pro8.Shear (field update change_other)
noncomputable section
set_option maxHeartbeats 1600000
variable {I : Type*}

def start (f : ℕ) (p : I → ℕ) (v : ℕ × I) := 2*f*v.1 + p v.2

def blockD (f b : ℕ) (s : Finset I) (p q : I → ℕ) (w : I → ℂ) (x : ℕ) :=
  ∑ i ∈ s, w i * (note f (2*f*b) (p i) x * note f (2*f*b) (q i) x)

def D (m f : ℕ) (s : Finset I) (p q : I → ℕ) (w : I → ℂ) (x : ℕ) :=
  ∑ b ∈ range m, blockD f b s p q w x

def input (m f : ℕ) (s : Finset I) (p q : I → ℕ) (x : ℕ) :=
  right (range m ×ˢ s) (start f p) (start f q) x * sheet m f x

def output (m f : ℕ) (s : Finset I) (p q : I → ℕ) (x : ℕ) :=
  left (range m ×ˢ s) (start f p) (start f q) x * sheet m f x

theorem diag_sum (s : Finset I) (w : I → ℂ) (g : I → Line) :
    diag (fun x => ∑ i ∈ s, w i * g i x) = ∑ i ∈ s, w i • diag (g i) := by
  apply LinearMap.ext
  intro x
  funext t
  simp only [diag_apply, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul, sum_mul, mul_assoc]

private theorem outside {f k j u v : ℕ} (hu : u<2^f) (hv : v<2^f)
    (sep : j+2*f≤k ∨ k+2*f≤j) (p x : ℕ) :
    note f k p (update (j+f) v (update j u x)) = note f k p x := by
  have h (a : ℕ) (lo : k≤a) (hi : a≤k+f) :
      field f a (update (j+f) v (update j u x)) = field f a x := by
    rw [change_other hv (by omega : j+f+f≤a ∨ a+f≤j+f),
      change_other hu (by omega : j+f≤a ∨ a+f≤j)]
  unfold note
  rw [h k le_rfl (Nat.le_add_right ..), h (k+f) (Nat.le_add_right ..) le_rfl]

variable (m f : ℕ) (s : Finset I) (p q : I → ℕ) (w : I → ℂ)

theorem away {b c : ℕ} (ne : b ≠ c) :
    Commute (K f (2*f*b)) (diag (blockD f c s p q w)) := by
  show K f (2*f*b) * diag (blockD f c s p q w) = _
  apply LinearMap.ext
  intro g
  funext x
  rw [Module.End.mul_apply, K_apply, Module.End.mul_apply, diag_apply, K_apply,
    mul_left_comm (blockD f c s p q w x), mul_sum _ _ (blockD f c s p q w x)]
  apply congrArg (fun z : ℂ => ((2:ℂ)^f)⁻¹ * z)
  apply sum_congr rfl
  intro u hu
  rw [mul_sum]
  apply sum_congr rfl
  intro v hv
  have fix := outside (mem_range.mp hu) (mem_range.mp hv) (block_gap ne f)
  simp only [diag_apply, blockD, fix]
  ring

theorem D_eq :
    diag (D m f s p q w) = ∑ b ∈ range m, diag (blockD f b s p q w) := by
  unfold D
  simpa only [one_mul, one_smul] using
    diag_sum (range m) (fun _ => 1) (fun b => blockD f b s p q w)

theorem sheet_sq : diag (sheet m f) * diag (sheet m f) = 1 := by
  rw [←diag_mul]
  simpa only [sheet_unit] using (show diag (fun _ => 1) = (1:Op) from diag_one)

variable (fit : ∀ i ∈ s, p i < q i ∧ q i < 2*f)
  (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → compatible (p i) (q i) (p j) (q j))

include fit in
theorem block (b : ℕ) (hb : b<m) :
    (∑ i ∈ s, w i • pair (2*f*b+p i) (2*f*b+q i)) =
      diag (sheet m f) * (K f (2*f*b) * diag (blockD f b s p q w) * K f (2*f*b)) *
        diag (sheet m f) := by
  let S := diag (sheet m f)
  let A := K f (2*f*b)
  let X := ∑ i ∈ s, w i • pair (2*f*b+p i) (2*f*b+q i)
  have h : A * S * X = diag (blockD f b s p q w) * (A * S) := by
    unfold X blockD
    rw [diag_sum s w (fun i x => note f (2*f*b) (p i) x * note f (2*f*b) (q i) x),
      mul_sum, sum_mul]
    apply sum_congr rfl
    intro i hi
    obtain ⟨hp,hq⟩ := fit i hi
    rw [mul_smul_comm, smul_mul_assoc, spectrum hb (hp.trans hq) hq]
  have l : S * A * (A * S) = 1 := by
    rw [←mul_assoc, mul_assoc S A, show A * A = 1 from K_square .., mul_one]
    exact sheet_sq m f
  calc
    X = S * A * (A * S * X) := by rw [←mul_assoc, l, one_mul]
    _ = _ := by rw [h]; simp only [A, S, mul_assoc]

include fit in
theorem bare_eq :
    bare (range m ×ˢ s) (start f p) (start f q) (fun e => w e.2) =
      diag (sheet m f) *
        (∑ b ∈ range m, K f (2*f*b) * diag (blockD f b s p q w) * K f (2*f*b)) *
          diag (sheet m f) := by
  rw [bare, sum_product, mul_sum, sum_mul]
  exact sum_congr rfl fun b hb => block m f s p q w fit b (mem_range.mp hb)

include fit sep in
theorem prepared :
    edges (range m ×ˢ s) (start f p) (start f q) (fun e => w e.2) =
      diag (output m f s p q) *
        (∑ b ∈ range m, K f (2*f*b) * diag (blockD f b s p q w) * K f (2*f*b)) *
          diag (input m f s p q) := by
  have lt : ∀ e ∈ range m ×ˢ s, start f p e < start f q e :=
    fun _ he => Nat.add_lt_add_left (fit _ (mem_product.mp he).2).1 _
  have ok : ∀ e ∈ range m ×ˢ s, ∀ d ∈ range m ×ˢ s, e ≠ d →
      compatible (start f p e) (start f q e) (start f p d) (start f q d) := by
    rintro ⟨b,i⟩ h ⟨c,j⟩ k ne
    have hi := (mem_product.mp h).2
    have hj := (mem_product.mp k).2
    have a := fit i hi
    have z := fit j hj
    dsimp only [start, compatible]
    by_cases bc : b=c
    · subst c
      have v := sep i hi j hj (fun e => ne (by rw [e]))
      unfold compatible at v
      omega
    · have v := block_gap bc f
      omega
  rw [matching _ _ _ lt ok, bare_eq m f s p q w fit]
  unfold output input
  rw [diag_mul, diag_mul, (diag_commute (right _ _ _) (sheet m f)).eq]
  simp only [mul_assoc]

include fit sep in
theorem evaluate (x : Line) :
    edges (range m ×ˢ s) (start f p) (start f q) (fun e => w e.2) x =
      let z := diag (input m f s p q) x
      let B := diag (D m f s p q w)
      diag (output m f s p q) (B z - (2:ℂ)⁻¹ • (Path.current (T m f) B z 2 2).2) := by
  have a := Path.pencil_value (range m) (fun b => K f (2*f*b))
    (fun b => diag (blockD f b s p q w)) (fun _ _ => K_square ..)
    (fun _ _ _ _ _ => K_commute ..) (fun _ _ _ _ h => away f s p q w h)
    (diag (input m f s p q) x)
  dsimp only
  rw [prepared m f s p q w fit sep, Module.End.mul_apply, Module.End.mul_apply, a,
    D_eq, T]

end
end Pro8.Match

end

section

namespace Pro8.Tree
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.Bare Pro8.Match
noncomputable section
set_option maxHeartbeats 850000
universe u
variable {mode : Bool} {ι : Type u} {b : Bench mode ι} {k n x j f i : ι → ℕ}

theorem count_at (hw : Small b.size (fun i => 2^k i)) (hx : b.WordIn k x)
    (hn : b.WordIn k n) (fit : ∀ i, n i≤k i) :
    b.WordIn k (fun i => countBits (x i) (n i)) := by
  exact sumWord hn ((Small.self _).mono fit)
    (fun i t => if (x i).testBit t then 1 else 0)
    (bitValue (b := b.scan n) (hw.reindex During.i) (hx.transfer (FreeReads.scan b n))
      (scanIndex hn) fun d => d.hj.le.trans (fit d.i))

theorem phase_at (hn : b.WordIn k n) : b.PolyMoves k sc (fun i => phase (n i)) := by
  refine (((hn.div (.wc 2)).residue (.wc 2)).dry.branch PolyCan.one PolyCan.one.neg).congr ?_
  intro i
  have eq (t : ℕ) : (-1:ℂ)^(t%2) = (-1:ℂ)^t := by
    conv => rhs; rw [←Nat.mod_add_div t 2,pow_add,pow_mul]
    norm_num
  rw [phase,←eq]
  rcases Nat.mod_two_eq_zero_or_one (n i/2) with e|e <;> simp [e]

theorem field_at (hw : Small b.size (fun i => 2^k i)) (hx : b.WordIn k x)
    (hf : b.WordIn k f) (hj : b.WordIn k j) (fit : ∀ i, j i + f i ≤ k i) :
    b.WordIn k (fun i => Shear.field (f i) (j i) (x i)) :=
  (hx.div (compact hw hj fun i => (Nat.le_add_right ..).trans (fit i))).residue
    (compact hw hf fun i => (Nat.le_add_left ..).trans (fit i))

theorem fields (hw : Small b.size (fun i => 2^k i)) (hx : b.WordIn k x)
    (hf : b.WordIn k f) (hj : b.WordIn k j) (fit : ∀ i, j i + 2*f i ≤ k i) :
    b.WordIn k (fun i => Shear.field (f i) (j i) (x i)) ∧
    b.WordIn k (fun i => Shear.field (f i) (j i+f i) (x i)) :=
  ⟨field_at hw hx hf hj (fun i => by have := fit i; omega),
   field_at hw hx hf (hj.add hf) (fun i => by have := fit i; omega)⟩

theorem chirp_at (hw : Small b.size (fun i => 2^k i)) (hx : b.WordIn k x)
    (hf : b.WordIn k f) (hj : b.WordIn k j) (fit : ∀ i, j i + 2*f i ≤ k i) :
    b.PolyMoves k sc (fun i => chirp (f i) (j i) (x i)) := by
  obtain ⟨l,r⟩ := fields hw hx hf hj fit
  exact character hw hf (fun i => by have := fit i; omega) l r

theorem note_at (hw : Small b.size (fun i => 2^k i)) (hx : b.WordIn k x)
    (hf : b.WordIn k f) (hj : b.WordIn k j) (fit : ∀ i, j i + 2*f i ≤ k i)
    (hp : b.WordIn k n) (lt : ∀ i, n i<2*f i) :
    b.PolyMoves k sc (fun i => note (f i) (j i) (n i) (x i)) := by
  obtain ⟨l,r⟩ := fields hw hx hf hj fit
  have small (i : ι) : f i≤k i := by have := fit i; omega
  have u := character hw hf small r (compact hw hp fun i => by have := lt i; have := fit i; omega)
  have v := character hw hf small l
    (compact hw (hp.sub hf) fun i => by have := lt i; have := fit i; omega)
  exact ((hp.cmp hf).dry.branch v u).congr fun i => by
    unfold note
    split <;> simp

theorem block_fit {m f i : ℕ} (hi : i<m) : 2*f*i+2*f ≤ 2*f*m := by
  rw [←Nat.mul_succ]
  exact Nat.mul_le_mul_left _ hi

variable {m : ι → ℕ}

theorem sheet_at (hw : Small b.size (fun i => 2^k i)) (hx : b.WordIn k x)
    (hm : b.WordIn k m) (hf : b.WordIn k f) (short : ∀ i, m i ≤ k i)
    (fit : ∀ i, 2*f i*m i ≤ k i) :
    b.PolyMoves k sc (fun i => sheet (m i) (f i) (x i)) := by
  let E := FreeReads.scan b m
  have step := scanIndex hm
  have size := hf.transfer E
  refine prodScalar hm ((Small.self k).mono short)
    (fun i t => chirp (f i) (2*f i*t) (x i)) ?_
  exact chirp_at (b := b.scan m) (hw.reindex During.i) (hx.transfer E) size
    (((WordIn.wc 2).mul size).mul step) fun d => (block_fit d.hj).trans (fit d.i)

theorem count_trunc {p a : ℕ} (fit : p≤a) (x : ℕ) :
    countBits (x%2^a) p = countBits x p := by
  refine sum_congr rfl fun j hj => ?_
  simp [Nat.testBit_mod_two_pow,(mem_range.mp hj).trans_le fit]

theorem field_trunc {f j a : ℕ} (fit : j+f≤a) (x : ℕ) :
    Shear.field f j (x%2^a) = Shear.field f j x := by
  have h (t : ℕ) : Shear.field f j t = t%2^(j+f)/2^j := by
    rw [Shear.field,pow_add,Nat.mul_comm (2^j),Nat.mod_mul_left_div_self]
  rw [h,h,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 fit)]

theorem note_trunc {f j a : ℕ} (fit : j+2*f≤a) (p x : ℕ) :
    note f j p (x%2^a) = note f j p x := by
  rw [note,field_trunc (by omega : j+f≤a),field_trunc (by omega : j+f+f≤a),note]

theorem sheet_trunc (m f x : ℕ) :
    sheet m f (x%2^(2*f*m)) = sheet m f x := by
  refine prod_congr rfl fun i hi => ?_
  have := block_fit (f:=f) (mem_range.mp hi)
  rw [chirp,field_trunc (by omega : 2*f*i+f≤2*f*m),
    field_trunc (by omega : 2*f*i+f+f≤2*f*m),chirp]

end
end Pro8.Tree

end

section

namespace Pro8.Register
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.WeightedAdjacency Pro8.Bare
noncomputable section
set_option maxHeartbeats 1200000
universe u v
variable {mode : Bool} {ι : Type u} {κ : Type v} {b : Bench mode ι}
  {g : ι → Layout} {k j x y : ι → ℕ}

structure Ready (b : Bench mode ι) (k : ι → ℕ) (g : ι → Layout) : Prop where
  hw : Small b.size (fun i => 2^k i)
  fit : ∀ i, 2*(g i).cap≤k i
  m : b.WordIn k (fun i => (g i).m)
  d : b.WordIn k (fun i => (g i).d)
  a : b.WordIn k (fun i => (g i).a)
  w : b.WordIn k (fun i => (g i).w)

def Layout.entry (s : Layout) (x : ℕ) : Orbit.moveTy.T := (s.pack x,s.gauge x)
def Layout.book (s : Layout) := Tape.tab (2^s.cap) s.entry

private theorem prefixSign (hw : Small b.size (fun i => 2^k i))
    (hx : b.WordIn k x) (hj : b.WordIn k j) (fit : ∀ i, j i≤k i) :
    b.PolyMoves k sc (fun i => signed (x i) (j i)) := by
  have count := Tree.count_at hw hx hj fit
  exact (Tree.phase_at ((WordIn.wc 2).mul count)).congr fun i => by
    rw [Match.phase,Nat.mul_div_cancel_left _ (by decide : 0<2)]
    rfl

namespace Ready
variable (q : Ready b k g)
include q

theorem transfer {c : Bench mode κ} {φ : κ → ι} (e : c.FreeReads b φ) :
    Ready c (fun t => k (φ t)) (fun t => g (φ t)) :=
  ⟨(q.hw.reindex φ).trans e.covers,fun t => q.fit (φ t),q.m.transfer e,q.d.transfer e,
    q.a.transfer e,q.w.transfer e⟩

theorem cap : b.WordIn k (fun i => (g i).cap) := q.m.mul q.d
theorem n : b.WordIn k (fun i => (g i).n) := q.m.mul q.w
theorem bound (i : ι) : (g i).cap ≤ k i := by have := q.fit i; omega

theorem lower (hj : b.WordIn k j) : b.WordIn k (fun i => (g i).lower (j i)) :=
  (q.d.mul (hj.div q.w)).add (q.a.add (hj.residue q.w))

theorem src (hj : b.WordIn k j) (lt : ∀ i, j i < (g i).cap) :
    b.WordIn k (fun i => (g i).src (j i)) := by
  have u := hj.sub q.n
  have r := q.d.sub q.w
  have t := u.residue r
  have shift := (WordIn.wc 1).sub (t.cmp q.a)
  have high := (q.d.mul (u.div r)).add (t.add (shift.mul q.w))
  refine ⟨((hj.cmp q.n).dry.branch high.dry (q.lower hj).dry).congr ?_,
    q.cap.small.mono fun i => ((g i).inside (lt i)).le⟩
  intro i
  dsimp only [Layout.src,Layout.upper,Layout.skip]
  by_cases h : j i < (g i).n
  · simp [h]
  · simp [h]
    split <;> simp

theorem pack (hx : b.WordIn k x) : b.WordIn k (fun i => (g i).pack (x i)) := by
  let n i := (g i).cap
  let e := FreeReads.scan b n
  have t := q.transfer e
  have r := scanIndex q.cap
  have idx := t.src r (fun d => d.hj)
  have v := bitValue t.hw (hx.transfer e) idx fun d => ((g d.i).inside d.hj).le.trans (q.bound d.i)
  have p := compact t.hw r fun d => d.hj.le.trans (q.bound d.i)
  have low := sumWord q.cap ((Small.self k).mono q.bound)
    (fun i j => 2^j * if (x i).testBit ((g i).src j) then 1 else 0) (p.mul v)
  have D := compact q.hw q.cap q.bound
  exact low.add (D.mul (hx.div D))

theorem gauge (hx : b.WordIn k x) (hy : b.WordIn k (fun i => (g i).pack (x i))) :
    b.PolyMoves k sc (fun i => (g i).gauge (x i)) := by
  let n i := (g i).n
  let e := FreeReads.scan b n
  have t := q.transfer e
  have r := scanIndex q.n
  have bound (i : ι) := (g i).short.trans (q.bound i)
  have l (d : During n) := d.hj.le.trans (bound d.i)
  have h (d : During n) : (g d.i).lower d.j ≤ k d.i := by
    have z := (g d.i).inside (d.hj.trans_le (g d.i).short)
    rw [Layout.src,ite_eq_left d.hj] at z
    exact z.le.trans (q.bound d.i)
  have u := prefixSign t.hw (hx.transfer e) (t.lower r) h
  have v := prefixSign t.hw (hy.transfer e) r l
  have j := bitValue t.hw (hy.transfer e) r l
  exact prodScalar q.n ((Small.self k).mono bound) (fun i j => (g i).factor (x i) j)
    ((j.dry.branch PolyCan.one (u.mul v)).congr fun d => by
      unfold Layout.factor Layout.ratio
      split <;> simp_all only [ite_true,ite_false,one_ne_zero])

theorem build :
    b.Moves (fun i => 2^k i) (Ty.a Orbit.moveTy) (fun i => (g i).book) := by
  have len := compact q.hw q.cap q.bound
  let e := FreeReads.scan b (fun i => 2^(g i).cap)
  have t := q.transfer e
  have j := scanIndex len
  have p := t.pack j
  exact table (t := Orbit.moveTy) len
    (fun i => Nat.pow_le_pow_right (by decide) (by have := q.fit i; omega))
    (fun i => (g i).entry) (p.dry.pair (t.gauge j p))
end Ready
end
end Pro8.Register

end

section

namespace Pro8.Register
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.Orbit Pro8.JointSelector Pro8.MixedLifts
noncomputable section
set_option maxHeartbeats 1800000
universe u

namespace Layout
variable (s : Layout) {k : ℕ}
theorem rebuild (x : ℕ) :
    s.pack (x%2^s.cap)+2^s.cap*(x/2^s.cap) = s.pack x := by
  rw [pack,s.local_digits,Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)),mul_zero,add_zero]
  rfl

def scatter (f : Vec) (x : ℕ) := (s.pack x, s.gauge x * f x)

theorem scatter_eq (h : s.cap≤k) (f : Vec) :
    Tape.sow (2^k) (2^k) 0 (s.scatter f) = Tape.tab (2^k) (s.push f) := by
  refine Tape.ext_look (Tape.len_sow ..) 0 fun j hj => ?_
  rw [Tape.len_sow] at hj
  obtain ⟨x,hx,rfl⟩ := s.onto h hj
  have last : ∀ z, x<z → z<2^k → (s.scatter f z).1 ≠ s.pack x :=
    fun _ hz _ e => hz.ne (s.perm e.symm)
  rw [Tape.sow_look_written (f := s.scatter f) hj hx rfl last,Tape.look_tab,
    ite_eq_left hj,s.push_at]
  rfl
end Layout

variable {mode : Bool} {ι : Type u} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.T} {k W P : ι → ℕ} {g : ι → Layout}
local notation "N" => (fun i => 2^k i)
local notation "env" => antimix mode bank head
local notation "Run" => Executes mode cl bank N (hdr := hdr) head

theorem moves (hw : Small bank.B N) (fit : ∀ i, (g i).cap ≤ k i)
    (book : (env).Moves (fun _ => 0) (a moveTy) fun i => (g i).book) :
    Run (fun i => (g i).pull) N (fun _ => 0) ∧ Run (fun i => (g i).push) N (fun _ => 0) := by
  let φ (t : ι × Vec) := t.1
  let K := bank.comap φ
  let u (t : ι × Vec) := (head t.1,Tape.tab (2^k t.1) t.2)
  let b := antimix mode K (s := p hdr (ary cl)) u
  let n (t : ι × Vec) := 2^k t.1
  have e : b.FreeReads (env) φ := ⟨Can.first,Small.self _⟩
  have data : b.Moves (fun _ => 0) (ary cl) (fun t => Tape.tab (n t) t.2) := Can.second
  have len : b.FreeWord n := ⟨(Can.len data (hw.reindex φ)).toPoly _,hw.reindex φ⟩
  have tab := book.transfer e
  have size : Small b.size (fun t => 2^(g t.1).cap) :=
    (hw.reindex φ).mono fun t => Nat.pow_le_pow_right (by decide) (fit _)
  have step : b.FreeWord (fun t => 2^(g t.1).cap) :=
    ⟨(Can.len tab size).toPoly _,size⟩
  let E := FreeReads.scan b n
  have j := scanIndex len
  have D := step.transfer E
  have cell := Can.pick (t := moveTy) (n := fun d : During n => 2^(g d.i.1).cap)
    (fun d => (g d.i.1).entry) (tab.transfer E) (j.residue D).toMoves
    (fun _ => Nat.mod_lt _ (Nat.two_pow_pos _))
  have bound (d : During n) := (g d.i.1).bounded (fit _) d.hj
  have lo : (b.scan n).FreeWord (fun d => (g d.i.1).pack (d.j%2^(g d.i.1).cap)) :=
    ⟨cell.fst.toPoly _,(len.small.reindex During.i).mono fun d => by
      rw [Layout.local_pack]
      exact (Nat.mod_le ..).trans (bound d).le⟩
  have pos := (lo.add (D.mul (j.div D))).congr fun d => (g d.i.1).rebuild d.j
  have sign := cell.snd.congr fun d => (g d.i.1).local_gauge d.j
  have read := Can.pick (t := c cl) (n := fun d : During n => n d.i)
    (fun d => d.i.2) (data.transfer E) pos.toMoves bound
  have read' := Can.pick (t := c cl) (n := fun d : During n => n d.i)
    (fun d => d.i.2) (data.transfer E) j.toMoves fun d => d.hj
  exact ⟨Able.of_can (arrayNow (t := c cl) len (fun t => (g t.1).pull t.2) (sign.mul read)),
    Able.of_can ((scatterNow (t := c cl) len (fun t => (g t.1).scatter t.2)
      (pos.toMoves.pair (sign.mul read'))).congr fun t => (g t.1).scatter_eq (fit _) t.2)⟩

theorem paid (q : Ready (env) k g) :
    (Run (fun i => standard (g i).n) W P →
      Run (fun i => (g i).action) (fun i => 3*2^k i+W i) P) ∧
    (Run (fun i => (g i).action) W P →
      Run (fun i => standard (g i).n) (fun i => 3*2^k i+W i) P) := by
  let h := p hdr (a moveTy)
  let v (i : ι) : h.T := (head i,(g i).book)
  obtain ⟨a,b⟩ := moves (mode := mode) (cl := cl) (bank := bank) (hdr := h) (head := v)
    (g := g) q.hw q.bound Can.second
  have view : (antimix mode bank v).Moves (fun _ => 0) hdr head := Can.first
  have start : (env).Moves N h v := Can.id.pair q.build
  constructor
  · intro run
    have go := CodedOrbit.compose (CodedOrbit.compose a (run.header view)) b
    have eq := funext (fun i => (g i).release)
    rw [eq] at go
    exact Able.mono (go.header start) (fun _ => by dsimp; omega) (fun _ => by simp)
  · intro run
    have go := CodedOrbit.compose (CodedOrbit.compose b (run.header view)) a
    have eq := funext (fun i => (g i).restore)
    rw [eq] at go
    exact Able.mono (go.header start) (fun _ => by dsimp; omega) (fun _ => by simp)

end
end Pro8.Register

end

section

namespace Pro8.Tree
open Finset hiding diag
open Pro8.JointSelector Pro8.ChargedChart
noncomputable section
set_option maxHeartbeats 1500000

def part (m h e L side : ℕ) :=
  Match.edges (range m ×ˢ range (length e L))
    (Match.start (2^h) (low h e side)) (Match.start (2^h) (high h e)) (fun _ => 1)

def aggregate (m n : ℕ) :=
  (part m (n+1) 0 ((n+1)/2) 0 + part m (n+1) 0 ((n+1)/2) 1) +
  (part m (n+1) 1 (n/2) 0 + part m (n+1) 1 (n/2) 1)

def lastStage (m n : ℕ) := part m (n+1) n 1 0 + part m (n+1) n 1 1

variable {h e L side : ℕ}

theorem part_value (m : ℕ) (fit : e+2*L≤h+1) (bit : side<2) (x : Line) :
    part m h e L side x =
      let s := range (length e L)
      let p := low h e side
      let q := high h e
      let z := diag (Match.input m (2^h) s p q) x
      let B := diag (Match.D m (2^h) s p q (fun _ => 1))
      diag (Match.output m (2^h) s p q)
        (B z - (2:ℂ)⁻¹ • (Path.current (Bare.T m (2^h)) B z 2 2).2) :=
  Match.evaluate m (2^h) (range (length e L)) (low h e side) (high h e) (fun _ => 1)
    (fun _ ht => endpoints fit bit (mem_range.mp ht))
    (fun _ ht _ hu ne => separated fit (mem_range.mp ht) (mem_range.mp hu) ne side) x

theorem part_eq (m h e L : ℕ) (bitSide : side<2) :
    part m h e L side =
      ∑ r ∈ range L, ∑ b ∈ range m,
        ∑ t ∈ range (2^(e+2*r)), edge h b (e+2*r) (2*t+side) := by
  unfold part Match.edges
  rw [sum_product]
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [←sum_rows e L (fun r t => edge h b r (2*t+side))]
  apply sum_congr rfl
  intro t _
  have z : (2*index e t+side)/2 = index e t := by omega
  simp only [Match.start, low, high, one_smul, edge, Tree.bit, offset, width, parent, z]

private theorem halves (n : ℕ) (F : ℕ → Op) :
    (∑ i ∈ range (2*n), F i) = (∑ i ∈ range n, F (2*i+0)) + ∑ i ∈ range n, F (2*i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]
    simp only [Nat.add_zero]
    abel

private theorem split (n : ℕ) (F : ℕ → Op) :
    (∑ i ∈ range n, F i) = (∑ i ∈ range ((n+1)/2), F (0+2*i)) +
      ∑ i ∈ range (n/2), F (1+2*i) := by
  have a := halves (n/2) F
  simp only [Nat.zero_add, Nat.add_zero, Nat.add_comm 1] at *
  by_cases even : n%2=0
  · rw [show (n+1)/2 = n/2 by omega, ←a, show 2*(n/2)=n by omega]
  · rw [show (n+1)/2 = n/2+1 by omega, sum_range_succ (fun i => F (2*i))]
    have extra := sum_range_succ F (2*(n/2))
    rw [show 2*(n/2)+1=n by omega] at extra
    rw [extra,a]
    abel

theorem levels (m : ℕ) (fit : e+2*L≤h+1) :
    part m h e L 0 + part m h e L 1 = ∑ r ∈ range L, stage m h (e+2*r) := by
  rw [part_eq _ _ _ _ (by decide : 0<2), part_eq _ _ _ _ (by decide : 1<2),
    ←sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  rw [←sum_add_distrib, stage_eq m (show e+2*r<h by have := mem_range.mp hr; omega)]
  apply sum_congr rfl
  intro b _
  rw [pow_succ' (2:ℕ), halves]

theorem aggregate_eq (m n : ℕ) :
    aggregate m n = ∑ i ∈ range n, stage m (n+1) i := by
  rw [aggregate, levels m (by omega : 0+2*((n+1)/2)≤n+1+1),
    levels m (by omega : 1+2*(n/2)≤n+1+1), split n (stage m (n+1))]

theorem last_eq (m n : ℕ) : lastStage m n = stage m (n+1) n := by
  rw [lastStage, levels m (by omega : n+2*1≤n+1+1)]
  simp


end
end Pro8.Tree

end

section

namespace Pro8.Tree
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.Bare Pro8.Match
noncomputable section
set_option maxHeartbeats 800000
universe u v

structure Batch where
  k : ℕ
  m : ℕ
  h : ℕ
  e : ℕ
  L : ℕ
  side : ℕ
  fit : e+2*L≤h+1
  bit : side<2
  pos : 0<m
  room : 4*2^h*m≤k

namespace Batch
variable (q : Batch)

def f := 2^q.h
def n := length q.e q.L
def p := low q.h q.e q.side
def r := high q.h q.e
def width := 2*q.f*q.m

theorem bound : 2*q.width≤q.k := by
  rw [width,f,←Nat.mul_assoc,←Nat.mul_assoc]
  exact q.room

theorem size : 2*q.f ≤ q.k := by
  have h : 2*q.f ≤ q.width := Nat.le_mul_of_pos_right _ q.pos
  have := q.bound
  omega

theorem height : q.h+1≤q.k := by
  have h : q.h < q.f := Nat.lt_two_pow_self
  have := q.size
  omega

theorem count : q.m≤q.k := by
  have h : q.m≤q.width := Nat.le_mul_of_pos_left _ (by unfold f; positivity)
  have := q.bound
  omega

theorem slots : q.n≤q.k := (length_le q.fit).trans q.size

theorem pair {t : ℕ} (ht : t<q.n) : q.p t<q.r t ∧ q.r t<2*q.f :=
  endpoints q.fit q.bit ht

theorem coords {i t : ℕ} (hi : i<q.m) (ht : t<q.n) :
    2*q.f*i + q.p t < q.width ∧ 2*q.f*i + q.r t < q.width := by
  have hb : 2*q.f*i+2*q.f ≤ q.width := block_fit hi
  have := q.pair ht
  omega
end Batch

variable {mode : Bool} {ι : Type u} {κ : Type v} {b : Bench mode ι} {g : ι → Batch}
abbrev bits (g : ι → Batch) (i : ι) := (g i).k

structure Staged (b : Bench mode ι) (g : ι → Batch) : Prop where
  hw : Small b.size (fun i => 2^(g i).k)
  m : b.WordIn (bits g) (fun i => (g i).m)
  h : b.WordIn (bits g) (fun i => (g i).h)
  e : b.WordIn (bits g) (fun i => (g i).e)
  L : b.WordIn (bits g) (fun i => (g i).L)
  side : b.WordIn (bits g) (fun i => (g i).side)

namespace Staged
variable (s : Staged b g)
include s

theorem lift {c : Bench mode κ} {φ : κ → ι} (r : c.FreeReads b φ) :
    Staged c (fun t => g (φ t)) :=
  ⟨(s.hw.reindex φ).trans r.covers,s.m.transfer r,s.h.transfer r,s.e.transfer r,s.L.transfer r,
    s.side.transfer r⟩

theorem f : b.WordIn (bits g) (fun i => (g i).f) :=
  compact s.hw s.h fun i => (Nat.le_succ _).trans (g i).height

theorem n : b.WordIn (bits g) (fun i => (g i).n) := by
  have v := compact s.hw (s.e.add ((WordIn.wc 2).mul s.L)) fun i =>
    (g i).fit.trans (g i).height
  have w := compact s.hw s.e fun i =>
    (Nat.le_add_right ..).trans ((g i).fit.trans (g i).height)
  exact (v.sub w).div (.wc 3)

theorem ends {t : ι → ℕ} (ht : b.WordIn (bits g) t) (lt : ∀ i, t i < (g i).n) :
    b.WordIn (bits g) (fun i => (g i).p (t i)) ∧
    b.WordIn (bits g) (fun i => (g i).r (t i)) := by
  have last := compact s.hw (s.h.add (.wc 1)) fun i => (g i).height
  have first := compact s.hw s.e fun i =>
    (Nat.le_add_right ..).trans ((g i).fit.trans (g i).height)
  have stop (i : ι) : row (g i).e (t i) + 2 ≤ bits g i := by
    obtain ⟨r,hr,he,_⟩ := decode (lt i)
    have p := (g i).fit.trans (g i).height
    unfold bits
    omega
  have raw := ((WordIn.wc 3).mul ht).add first
  have price : Small (bits g) (fun i => 3*t i + 2^(g i).e) := by
    refine (((Small.const _ 3).mul (Small.self _)).add (Small.self _)).mono fun i => ?_
    have v : 2^(g i).e ≤ 2^((g i).h+1) := Nat.pow_le_pow_right (by decide)
      ((Nat.le_add_right ..).trans (g i).fit)
    have z : 2^(g i).e ≤ bits g i := v.trans (by rw [pow_succ']; exact (g i).size)
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ((lt i).le.trans (g i).slots)) z
  have r : b.WordIn (bits g) (fun i => row (g i).e (t i)) :=
    s.e.add ((WordIn.wc 2).mul (((raw.logtwo price).sub s.e).div (.wc 2)))
  have u := compact s.hw r fun i => (Nat.le_add_right ..).trans (stop i)
  have v := compact s.hw (r.add (.wc 1)) fun i => by have := stop i; unfold bits at this; omega
  have w := compact s.hw (r.add (.wc 2)) stop
  have j := ht.sub ((u.sub first).div (.wc 3))
  exact ⟨(last.sub w).add (((WordIn.wc 2).mul j).add s.side),
    (last.sub v).add ((u.sub (.wc 1)).sub j)⟩

end Staged
end
end Pro8.Tree

end

section

namespace Pro8.Tree
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.Bare Pro8.Match
noncomputable section
set_option maxHeartbeats 950000
universe u

abbrev triple := p sc (p sc sc)

namespace Batch
variable (q : Batch)

def signs (x : ℕ) :=
  Match.count (range q.m ×ˢ range q.n) (start q.f q.p) (start q.f q.r) x

def weight (x : ℕ) := D q.m q.f (range q.n) q.p q.r (fun _ => 1) x

def sample (x : ℕ) : triple.T :=
  (input q.m q.f (range q.n) q.p q.r x,q.weight x,output q.m q.f (range q.n) q.p q.r x)

theorem short_signs (x : ℕ) : q.signs (x%2^q.width) = q.signs x := by
  unfold signs Match.count
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hb,ht⟩ := mem_product.mp hi
  obtain ⟨u,v⟩ := q.coords (mem_range.mp hb) (mem_range.mp ht)
  rw [flag,start,start,count_trunc u.le,count_trunc v.le,flag]

theorem short_weight (x : ℕ) : q.weight (x%2^q.width) = q.weight x := by
  unfold weight D
  refine sum_congr rfl fun i hi => sum_congr rfl fun t _ => ?_
  have v : 2*q.f*i+2*q.f ≤ q.width := block_fit (mem_range.mp hi)
  rw [note_trunc v,note_trunc v]

theorem short_sample (x : ℕ) : q.sample (x%2^q.width) = q.sample x := by
  change (phase (q.signs _) * sheet q.m q.f _,q.weight _,
    -phase (q.signs _+1)*sheet q.m q.f _) = _
  have e : sheet q.m q.f (x%2^q.width) = sheet q.m q.f x := sheet_trunc ..
  rw [e,q.short_signs,q.short_weight]
  rfl

end Batch

namespace Staged
variable {mode : Bool} {ι : Type u} {b : Bench mode ι} {g : ι → Batch}
  (s : Staged b g) {x i : ι → ℕ}
include s

theorem samples (hx : b.WordIn (bits g) x) :
    b.PolyMoves (bits g) triple (fun i => (g i).sample (x i)) := by
  let m i := (g i).m
  let n i := (g i).n
  let w i := (g i).width
  have calls (i : ι) : w i ≤ bits g i := by
    have := (g i).bound
    unfold w bits
    omega
  have am : Small (bits g) m := (Small.self _).mono fun i => (g i).count
  have an : Small (bits g) n := (Small.self _).mono fun i => (g i).slots
  have sd := sheet_at s.hw hx s.m s.f (fun i => (g i).count) calls
  let E := FreeReads.scan b m
  let n' (d : During m) := n d.i
  let F := FreeReads.scan (b.scan m) n'
  let G := F.next E
  have R := s.lift G
  have idx := scanIndex s.m
  have t := scanIndex (s.n.transfer E)
  have P (d : During n') := (g d.i.i).pair d.hj
  have J := ((WordIn.wc 2).mul R.f).mul (idx.transfer F)
  have Jfit (d : During n') : 2*(g d.i.i).f*d.i.j + 2*(g d.i.i).f ≤ bits g d.i.i :=
    (block_fit d.i.hj).trans (calls d.i.i)
  have u := hx.transfer G
  obtain ⟨p,r⟩ := R.ends t (fun d => d.hj)
  have np := note_at R.hw u R.f J Jfit p (fun d => (P d).1.trans (P d).2)
  have nr := note_at R.hw u R.f J Jfit r (fun d => (P d).2)
  have block := sumScalar (s.n.transfer E) (an.reindex During.i)
    (fun d t => let z := g d.i
                note z.f (2*z.f*d.j) (z.p t) (x d.i) * note z.f (2*z.f*d.j) (z.r t) (x d.i))
    (np.mul nr)
  have a : b.PolyMoves (bits g) sc (fun i => (g i).weight (x i)) := by
    refine sumScalar s.m am
      (fun i j => let z := g i
                  blockD z.f j (range z.n) z.p z.r (fun _ => 1) (x i)) ?_
    exact block.congr fun _ => by simp only [blockD,one_mul]
  have cp := count_at R.hw u (J.add p)
    (fun d => ((g d.i.i).coords d.i.hj d.hj).1.le.trans (calls _))
  have cr := count_at R.hw u (J.add r)
    (fun d => ((g d.i.i).coords d.i.hj d.hj).2.le.trans (calls _))
  have flags := sumWord (s.n.transfer E) (an.reindex During.i)
    (fun d t => let z := g d.i
                flag (2*z.f*d.j+z.p t) (2*z.f*d.j+z.r t) (x d.i))
    ((cp.add cr).residue (.wc 2))
  have cnt : b.WordIn (bits g) (fun i => (g i).signs (x i)) := by
    have val := sumWord s.m am (fun i j => let z := g i
                                            ∑ t ∈ range z.n, flag (2*z.f*j+z.p t)
                                              (2*z.f*j+z.r t) (x i)) flags
    exact val.congr fun i => by rw [Batch.signs,Match.count,sum_product]; rfl
  exact ((phase_at cnt).mul sd).pair (a.pair ((phase_at (cnt.add (.wc 1))).neg.mul sd))

theorem fill (hk : b.FreeWord (bits g)) :
    b.Moves (fun i => 2^(g i).k) (a triple)
      (fun i => Tape.tab (2^(g i).k) (g i).sample) := by
  have width := ((WordIn.wc 2).mul s.f).mul s.m
  have size := compact s.hw width fun i =>
    (show (g i).width≤(g i).k by have := (g i).bound; omega)
  exact expand (t := triple) s.hw hk width (fun i => (g i).bound) (fun i => (g i).sample)
    (fun i => (g i).short_sample)
    ((s.lift (FreeReads.scan b (fun i => 2^(g i).width))).samples (scanIndex size))
end Staged

theorem diagonals {mode : Bool} {ι : Type u} {b : Bench mode ι} {k m h e L side : ι → ℕ}
    (hk : b.FreeWord k) (hm : b.FreeWord m) (hh : b.FreeWord h)
    (he : b.FreeWord e) (hL : b.FreeWord L) (hs : b.FreeWord side)
    (fit : ∀ i, e i + 2*L i≤h i+1) (bit : ∀ i, side i<2)
    (pos : ∀ i, 0<m i) (room : ∀ i, 4*2^h i*m i≤k i)
    (hw : Small b.size (fun i => 2^k i)) :
    b.Moves (fun i => 2^k i) (a triple)
      (fun i => Tape.tab (2^k i) fun x =>
        let s := range (length (e i) (L i))
        let p := low (h i) (e i) (side i)
        let q := high (h i) (e i)
        (input (m i) (2^h i) s p q x,
         D (m i) (2^h i) s p q (fun _ => 1) x,
         output (m i) (2^h i) s p q x)) := by
  let g (i : ι) : Batch := ⟨k i,m i,h i,e i,L i,side i,fit i,bit i,pos i,room i⟩
  have p : Staged b g := ⟨hw,hm.grain k,hh.grain k,he.grain k,hL.grain k,hs.grain k⟩
  exact p.fill hk

end
end Pro8.Tree

end

section

namespace Pro8.Tree
open Finset hiding diag
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector Pro8.MixedLifts Pro8.ChargedChart
noncomputable section
set_option maxHeartbeats 1200000
universe u
variable {mode : Bool} {cl : Paint} {ι : Type u} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.T} {N U F : ι → ℕ}

private theorem shade (len : Small bank.B N) (cells : ι → ℕ → triple.T)
    (get : triple.T → ℂ)
    (read : ∀ {κ : Type u} {b : Bench mode κ} {z : κ → triple.T},
      b.Moves (fun _ => 0) triple z → b.Moves (fun _ => 0) sc (fun i => get (z i))) :
    Executes mode cl bank N (hdr := p hdr (a triple))
      (fun i => (head i,Tape.tab (N i) (cells i)))
      (fun i => diag (fun x => get (cells i x))) N (fun _ => 0) := by
  let K := bank.comap (Prod.fst : ι × JointSelector.Line → ι)
  let src (t : ι × JointSelector.Line) :=
    ((head t.1,Tape.tab (N t.1) (cells t.1)),Tape.tab (N t.1) t.2)
  let b := antimix mode K (s := p (p hdr (a triple)) (ary cl)) src
  let count (t : ι × JointSelector.Line) := N t.1
  have data : b.Moves (fun _ => 0) (ary cl) (fun t => Tape.tab (count t) t.2) := Can.second
  have book : b.Moves (fun _ => 0) (a triple)
      (fun t => Tape.tab (count t) (cells t.1)) := Can.first.snd
  have n : b.FreeWord count :=
    ⟨(Can.len data (len.reindex Prod.fst)).toPoly _,len.reindex Prod.fst⟩
  let E := FreeReads.scan b count
  have j := scanIndex n
  have val := Can.pick (t := c cl) (n := fun t : During count => count t.i)
    (fun t => t.i.2) (data.transfer E) j.toMoves fun t => t.hj
  have row := Can.pick (t := triple) (n := fun t : During count => count t.i)
    (fun t => cells t.i.1) (book.transfer E) j.toMoves fun t => t.hj
  exact Able.of_can (b := K) (arrayNow (t := c cl) n _ ((read (b := b.scan count) row).mul val))

theorem tripleRun {l d r' : ι → JointSelector.Line} {A : ι → Op}
    (len : Small bank.B N)
    (prep : (antimix mode bank head).Moves N (a triple)
      (fun i => Tape.tab (N i) (fun x => (l i x,d i x,r' i x))))
    (a0 : Executes mode cl bank N head A U F) :
    Executes mode cl bank N head
      (fun i => diag (r' i) * (diag (d i) - (2:ℂ)⁻¹ •
        (Path.ad (A i))^[2] (diag (d i))) * diag (l i))
      (fun i => 4*U i+9*N i+4) (fun i => 4*F i) := by
  let cells (i : ι) (x : ℕ) : triple.T := (l i x,d i x,r' i x)
  let h i := (head i,Tape.tab (N i) (cells i))
  have x := shade (mode := mode) (cl := cl) (head := head) len cells Prod.fst (fun w => w.fst)
  have y := shade (mode := mode) (cl := cl) (head := head) len cells (fun t => t.2.1) (fun w => w.snd.fst)
  have z := shade (mode := mode) (cl := cl) (head := head) len cells (fun t => t.2.2) (fun w => w.snd.snd)
  have u := a0.header (hdr := p hdr (a triple)) (head := h) (U := fun _ => 0) Can.first
  have center := PathPaid.second len u y
  have result := CodedOrbit.compose (CodedOrbit.compose z center) x
  have make : (antimix mode bank head).Moves N (p hdr (a triple)) h := Can.id.pair prep
  exact Able.mono (result.header make) (fun _ => by dsimp;omega) (fun _ => by dsimp;omega)

variable {k m h e L side : ι → ℕ}
local notation "env" => antimix mode bank head
local notation "vol" => (fun i => 2^k i)
local notation "Run" => Executes mode cl bank (vol) (hdr := hdr) head

theorem part_paid (hk : (env).FreeWord k) (hm : (env).FreeWord m)
    (hh : (env).FreeWord h) (he : (env).FreeWord e) (hL : (env).FreeWord L)
    (hs : (env).FreeWord side) (fit : ∀ i, e i + 2*L i≤h i+1)
    (bit : ∀ i, side i<2) (pos : ∀ i, 0<m i) (room : ∀ i, 4*2^h i*m i≤k i)
    (hw : Small bank.B (vol)) (supply : Run (fun i => Bare.T (m i) (2^h i)) U F) :
    Run (fun i => part (m i) (h i) (e i) (L i) (side i))
      (fun i => 4*U i+9*2^k i+4) (fun i => 4*F i) := by
  let s i := range (length (e i) (L i))
  let a i := low (h i) (e i) (side i)
  let b i := high (h i) (e i)
  let l i := Match.input (m i) (2^h i) (s i) (a i) (b i)
  let d i := Match.D (m i) (2^h i) (s i) (a i) (b i) (fun _ => 1)
  let o i := Match.output (m i) (2^h i) (s i) (a i) (b i)
  have prep := diagonals hk hm hh he hL hs fit bit pos room hw
  have result := tripleRun (l := l) (d := d) (r' := o) hw prep supply
  have eq (i : ι) : part (m i) (h i) (e i) (L i) (side i) =
      diag (o i) * (diag (d i) - (2:ℂ)⁻¹ •
        (Path.ad (Bare.T (m i) (2^h i)))^[2] (diag (d i))) * diag (l i) := by
    apply LinearMap.ext
    intro x
    rw [part_value (m i) (fit i) (bit i)]
    dsimp only
    rw [Path.current_end]
    rfl
  rw [funext eq]
  exact result

end
end Pro8.Tree

end

section

namespace Pro8.Tree
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector Pro8.MixedLifts Pro8.PathPaid
noncomputable section
set_option maxHeartbeats 1800000
universe u
variable {mode : Bool} {cl : Paint} {ι : Type u} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.T} {k m n U V F G : ι → ℕ}
local notation "env" => antimix mode bank head
local notation "vol" => (fun i => 2^k i)
local notation "Run" => Executes mode cl bank (vol) (hdr := hdr) head

theorem unscale {N : ι → ℕ} {A B : ι → Op}
    (len : Small bank.B N) (d : (env).FreeWord n)
    (given : Executes mode cl bank N head A U F)
    (eq : ∀ i, A i = (2:ℕ)^(n i) • B i) :
    Executes mode cl bank N head B (fun i => U i+n i+N i) F := by
  let φ : ι × JointSelector.Line → ι := Prod.fst
  let K := bank.comap φ
  let b := antimix mode K (s := p hdr (ary cl)) (fun t => (head t.1,Tape.tab (N t.1) t.2))
  have j : b.FreeReads (env) φ := ⟨Can.first,Small.self _⟩
  have degree := d.transfer j
  have c := degree.toMoves.pipe (JordanTape.powerHalf degree.small)
  have act := ((Able.of_can (b := K) c).fork given).comp (Able.of_can
    (JordanTape.scale (cl := cl) (mode := mode) (len.reindex φ)
      (fun i => ((2:ℂ)⁻¹)^(n i.1)) (fun i => A i.1 i.2)))
  refine (act.cong (fun _ => rfl) (fun t => ?_)).mono (fun _ => by dsimp [φ];omega)
    (fun _ => by simp)
  rw [eq]
  change Tape.tab _ (((2:ℂ)⁻¹)^(n t.1) • ((2:ℕ)^(n t.1) • B t.1 t.2)) = _
  rw [JordanProduct.restore]

def work (N n U V : ℕ) :=
  (64*n+16)*U + 2*(n+1)*V + (158*n+40)*N + 69*n+17

def fee (n F G : ℕ) := (64*n+16)*F + 2*(n+1)*G

theorem paid (hk : (env).FreeWord k) (hm : (env).FreeWord m)
    (hn : (env).FreeWord n) (pos : ∀ i, 0<m i) (room : ∀ i, 4*2^(n i+1)*m i≤k i)
    (hw : Small bank.B (vol)) (pencil : Run (fun i => Bare.T (m i) (2^(n i+1))) U F)
    (root : Run (fun i => line (m i) (n i+1) 0) V G) :
    Run (fun i => line (m i) (n i+1) (n i+1))
      (fun i => work (2^k i) (n i) (U i) (V i)) (fun i => fee (n i) (F i) (G i)) := by
  have height := hn.add (.wc 1)
  have both {e L : ι → ℕ} (he : (env).FreeWord e) (hL : (env).FreeWord L)
      (fit : ∀ i, e i+2*L i≤n i+1+1) :=
    plus hw (part_paid hk hm height he hL (WordIn.wc 0) fit (fun _ => by decide)
      pos room hw pencil) (part_paid hk hm height he hL (WordIn.wc 1) fit (fun _ => by decide)
      pos room hw pencil)
  have even := both (WordIn.wc 0) (height.div (.wc 2)) (fun _ => by omega)
  have odd := both (WordIn.wc 1) (hn.div (.wc 2)) (fun _ => by omega)
  have last := both hn (WordIn.wc 1) (fun _ => by dsimp;omega)
  have result := PathPaid.final hw hn (plus hw even odd) root last
  have law (i : ι) :
      Path.ad (lastStage (m i) (n i))
        ((Path.ad (aggregate (m i) (n i)))^[n i] (line (m i) (n i+1) 0)) =
        (2:ℕ)^(n i+1) • line (m i) (n i+1) (n i+1) := by
    rw [last_eq,aggregate_eq,tree]
  exact Able.mono (unscale hw height result law)
    (fun _ => le_of_eq (by dsimp only [work]; ring))
    (fun _ => le_of_eq (by dsimp only [fee]; ring))

end
end Pro8.Tree

end

section

namespace Pro8.Tree
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.Orbit Pro8.JointSelector Pro8.MixedLifts
noncomputable section
set_option maxHeartbeats 2000000
universe u

def chart (m h r : ℕ) (hr : r≤h) : Register.Layout where
  m := m
  d := 2*2^h
  a := offset h r
  w := 2^r
  pos := Nat.two_pow_pos _
  gap := by have := Nat.pow_le_pow_right (by decide : 0<2) hr; have := Nat.two_pow_pos h; omega
  fit := by
    have := Nat.pow_le_pow_right (by decide : 0<2) hr
    rw [offset,width,width,pow_succ',pow_succ']
    omega

theorem chart_action (m h r : ℕ) (hr : r≤h) :
    (chart m h r hr).action = line m h r := by
  rw [Register.Layout.groups,line_eq m hr]
  rfl

variable {mode : Bool} {ι : Type u} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.T} {k m n h t U V F G : ι → ℕ}
local notation "N" => (fun i => 2^k i)
local notation "env" => antimix mode bank head
local notation "Run" => Executes mode cl bank N (hdr := hdr) head

theorem chart_ready (hm : (env).FreeWord m) (hh : (env).FreeWord h)
    (ht : (env).FreeWord t) (le : ∀ i, t i≤h i) (pos : ∀ i, 0<m i)
    (room : ∀ i, 4*2^h i*m i≤k i) (hw : Small bank.B N) :
    Register.Ready (env) k (fun i => chart (m i) (h i) (t i) (le i)) := by
  have fit (i : ι) : h i+1 ≤ k i := by
    have p : 4*2^h i ≤ k i := (Nat.le_mul_of_pos_right _ (pos i)).trans (room i)
    have := Nat.lt_two_pow_self (n := h i)
    omega
  have v := Bare.compact (b := env) hw (hh.grain k) (fun i => (Nat.le_succ _).trans (fit i))
  have z := Bare.compact (b := env) hw (ht.grain k)
    (fun i => (le i).trans ((Nat.le_succ _).trans (fit i)))
  have u := (WordIn.wc 2).mul v
  refine ⟨hw,?_,hm.grain k,u,?_,z⟩
  · intro i
    change 2*(m i*(2*2^h i)) ≤ k i
    exact le_trans (le_of_eq (by ring : 2*(m i*(2*2^h i))=4*2^h i*m i)) (room i)
  · exact (u.sub ((WordIn.wc 2).mul z)).congr fun i => by
      dsimp only [chart,offset,width]
      rw [pow_succ',pow_succ']

def blockWork (vol n U V : ℕ) := work vol n U V + (4*n+8)*vol

theorem block (hk : (env).FreeWord k) (hm : (env).FreeWord m)
    (hn : (env).FreeWord n) (pos : ∀ i, 0<m i) (room : ∀ i, 4*2^(n i+1)*m i≤k i)
    (hw : Small bank.B N) (pencil : Run (fun i => Bare.T (m i) (2^(n i+1))) U F)
    (root : Run (fun i => standard (m i)) V G) :
    Run (fun i => standard (m i*2^(n i+1)))
      (fun i => blockWork (2^k i) (n i) (U i) (V i)) (fun i => fee (n i) (F i) (G i)) := by
  have ht := hn.add (.wc 1)
  let s i := chart (m i) (n i+1) 0 (Nat.zero_le _)
  have q : Register.Ready (env) k s := chart_ready hm ht (.wc 0) (fun _ => Nat.zero_le _) pos room hw
  let head' (i : ι) : (p hdr (a moveTy)).T := (head i,(s i).book)
  let b := antimix mode bank head'
  have e : b.FreeReads (env) id := ⟨Can.first,Small.self _⟩
  have view : b.Moves (fun _ => 0) hdr head := Can.first
  have seed : (env).Moves N (p hdr (a moveTy)) head' := Can.id.pair q.build
  obtain ⟨pull,push⟩ := Register.moves (mode := mode) (cl := cl) (bank := bank)
    (hdr := p hdr (a moveTy)) (head := head') (g := s) hw q.bound Can.second
  have given := root.header view
  have len : m = fun i => (s i).n := funext fun i => (Nat.mul_one _).symm
  have src : Executes mode cl bank N (hdr := p hdr (a moveTy)) head'
      (fun i => standard (s i).n) (fun i => 0+V i) G := by
    simpa only [←congrFun len] using given
  have start := CodedOrbit.compose (CodedOrbit.compose pull src) push
  have changeRoot := funext fun i => (s i).release.trans (chart_action _ _ _ (Nat.zero_le _))
  rw [changeRoot] at start
  have tree := paid (hk.transfer e) (hm.transfer e) (hn.transfer e) pos room hw
    (pencil.header view) start
  let v i := chart (m i) (n i+1) (n i+1) le_rfl
  have leaf : Register.Ready (env) k v := chart_ready hm ht ht (fun _ => le_rfl) pos room hw
  have changeLeaf : (fun i => line (m i) (n i+1) (n i+1)) = fun i => (v i).action :=
    funext fun i => (chart_action _ _ _ le_rfl).symm
  have final := tree.header seed
  dsimp only [id_eq] at final
  rw [changeLeaf] at final
  have out := (Register.paid (cl := cl) leaf).2 final
  exact Able.mono out (fun _ => le_of_eq (by dsimp only [blockWork,work];ring))
    (fun _ => le_of_eq (by dsimp only [fee];ring))

end
end Pro8.Tree

end

section

namespace Pro8.Tree
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.Orbit Pro8.JointSelector Pro8.MixedLifts
noncomputable section
set_option maxHeartbeats 1900000
universe u

def coverWork (M vol W : ℕ) := 2*vol+M*(2*W+3*vol)
def coverFee (M P : ℕ) := M*(2*P)

variable {mode : Bool} {ι : Type u} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.T} {k m n U V F G : ι → ℕ}
local notation "N" => (fun i => 2^k i)
local notation "env" => antimix mode bank head
local notation "Run" => Executes mode cl bank N (hdr := hdr) head

theorem cover (M : ℕ) (hk : (env).FreeWord k) (hm : (env).FreeWord m)
    (hn : (env).FreeWord n) (pos : ∀ i, 0<m i) (room : ∀ i, 4*2^(n i+1)*m i≤k i)
    (fill : ∀ i, k i ≤ M*(m i*2^(n i+1)))
    (hw : Small bank.B N) (pencil : Run (fun i => Bare.T (m i) (2^(n i+1))) U F)
    (root : Run (fun i => standard (m i)) V G) :
    Run (fun i => standard (k i))
      (fun i => coverWork M (2^k i) (blockWork (2^k i) (n i) (U i) (V i)))
      (fun i => coverFee M (fee (n i) (F i) (G i))) := by
  have given := block hk hm hn pos room hw pencil root
  let h (i : ι) : (p hdr SpinBlock.toolsTy).T := (head i,SpinBlock.tools (k i))
  let b := antimix mode bank h
  have q : SpinBlock.Ready b k := ⟨hw,Can.second⟩
  have e : b.FreeReads (env) id := ⟨Can.first,Small.self _⟩
  have stride := q.power ((hn.transfer e).add (.wc 1)) fun i => by
    have a : 4*2^(n i+1)≤k i := (Nat.le_mul_of_pos_right _ (pos i)).trans (room i)
    have := Nat.lt_two_pow_self (n := n i+1)
    dsimp
    omega
  have len : b.FreeWord (fun i => m i*2^(n i+1)) := (hm.transfer e).mul stride
  have view : b.Moves (fun _ => 0) hdr head := Can.first
  have seed : (env).Moves N (p hdr SpinBlock.toolsTy) h := Can.id.pair (SpinBlock.prepare hk hw)
  have go := SpinBlock.many (hdr := p hdr SpinBlock.toolsTy) (head := h) q (hk.transfer e)
    len (given.header view) M
  have eq : (fun i => standard (SpinBlock.group M (m i*2^(n i+1)) (k i))) =
      fun i => standard (k i) := funext fun i => by rw [SpinBlock.group,min_eq_right (fill i)]
  rw [eq] at go
  exact Able.mono (go.header seed) (fun _ => le_of_eq (by dsimp only [coverWork];ring))
    (fun _ => le_rfl)


theorem child (M : ℕ) (hk : (env).FreeWord k) (hm : (env).FreeWord m)
    (hn : (env).FreeWord n) (pos : ∀ i, 0<m i) (room : ∀ i, 4*2^(n i+1)*m i≤k i)
    (fill : ∀ i, k i ≤ M*(m i*2^(n i+1)))
    (hw : Small bank.B N) (pencil : Run (fun i => Bare.T (m i) (2^(n i+1))) U F)
    (root : CliffordCNOT.Signed mode cl bank m (fun i _ => G i)) :
    Run (fun i => standard (k i))
      (fun i => coverWork M (2^k i) (blockWork (2^k i) (n i) (U i) (4*2^k i)))
      (fun i => coverFee M (fee (n i) (F i) (Slab.rows (k i) (m i)*G i))) := by
  have fit (i : ι) : 0+m i≤k i := by
    rw [zero_add]
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (room i)
  have rows := Slab.signed (head := head) (a := fun _ => 0) (I := fun i => Fin (m i))
    (fun _ => Equiv.refl _) fit hw (.wc 0) hm root
  exact cover M hk hm hn pos room fill hw pencil rows

end
end Pro8.Tree

end

section

namespace Pro8.SpinBlock
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.WeightedAdjacency Pro8.Orbit
open Pro8.MixedLifts (Executes)
noncomputable section
set_option maxHeartbeats 2300000
universe u
variable {mode : Bool} {cl : Paint} {ι : Type u} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.T} {W P : ι → ℕ} {s : ι → Shape}

local notation "N" => (fun i => 2^Shape.k (s i))
local notation "Run" => Executes mode cl bank N (hdr := hdr) head


end
end Pro8.SpinBlock

end

section

namespace Pro8.SpinBlock
noncomputable section
set_option maxHeartbeats 1900000

def scale (x : ℕ) := Nat.sqrt (x*(Nat.log 2 (x+1)+1)-1)+1
def raw (p q x : ℕ) := x-((p*scale x + (q-1))/q)
def bits (p q k : ℕ) :=
  let x := Nat.log 2 k
  min (x-5) (raw p q x) - 1 + 1
def blocks (p q k : ℕ) := 2^bits p q k - 1
def level (p q k : ℕ) := Nat.log 2 (k/(8*blocks p q k))
def block (p q k : ℕ) := 2^level p q k

variable {k : ℕ} (p q : ℕ)

theorem unclamped (lo : 1 ≤ raw p q (Nat.log 2 k))
    (hi : raw p q (Nat.log 2 k)+5 ≤ Nat.log 2 k) :
    bits p q k = raw p q (Nat.log 2 k) := by
  dsimp [bits]
  omega

theorem blocks_pos (k : ℕ) : 0<blocks p q k := by
  have : 2^1 ≤ (2:ℕ)^bits p q k := Nat.pow_le_pow_right (by decide) (Nat.succ_pos _)
  unfold blocks
  omega

theorem available (hk : 64≤k) : 2^bits p q k * 32 ≤ k := by
  have hl : 6≤Nat.log 2 k := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hk
  calc
    _ = 2^(bits p q k+5) := by rw [pow_add]; rfl
    _ ≤ 2^Nat.log 2 k := Nat.pow_le_pow_right (by decide) (by dsimp [bits]; omega)
    _ ≤ _ := Nat.pow_log_le_self _ (by omega)

theorem ample (hk : 64≤k) : 4 ≤ k/(8*blocks p q k) := by
  have hm := blocks_pos p q k
  have h := available p q hk
  rw [Nat.le_div_iff_mul_le (by omega)]
  unfold blocks
  omega

theorem level_two (hk : 64≤k) : 2≤level p q k := by
  have h := ample p q hk
  exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr h

theorem block_four (hk : 64≤k) : 4 ∣ block p q k := pow_dvd_pow 2 (level_two p q hk)

theorem small_block (hk : 64≤k) : block p q k ≤ k/(8*blocks p q k) :=
  Nat.pow_log_le_self _ (by have := ample p q hk; omega)

theorem bounded (hk : 64≤k) :
    8*(blocks p q k*block p q k) ≤ k ∧ k < 16*(blocks p q k*block p q k) := by
  have hm := blocks_pos p q k
  have h : 0<8*blocks p q k := by omega
  constructor
  · exact (le_of_eq (by ring)).trans ((Nat.le_div_iff_mul_le h).mp (small_block p q hk))
  · have he := Nat.lt_pow_succ_log_self (b := 2) (by decide) (k/(8*blocks p q k))
    exact ((Nat.div_lt_iff_lt_mul h).mp he).trans_eq (by rw [pow_succ]; unfold block level; ring)



end
end Pro8.SpinBlock

end

section

namespace Pro8.SpinBlock
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 2100000
universe u

theorem poly_bound (d k : ℕ) : (k+2)^d ≤ (d+2)^d*2^k := by
  by_cases hd : d=0
  · subst d
    rw [pow_zero,pow_zero,one_mul]
    have := Nat.two_pow_pos k
    omega
  have f : k+2≤(d+2)*2^(k/d) := by
    have h := Nat.lt_mul_div_succ k (show 0<d by omega)
    have q : k/d+1≤2^(k/d) := Nat.lt_two_pow_self (n := k/d)
    have hp := Nat.two_pow_pos (k/d)
    have v := Nat.mul_le_mul_left d q
    rw [Nat.add_mul]
    omega
  exact (Nat.pow_le_pow_left f d).trans (by
    rw [mul_pow,←pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self ..)))

variable {mode : Bool} {ι : Type u} {b : Bench mode ι} {x k : ι → ℕ}

theorem linear {s t : Ty} {u : ι → s.T} {v : ι → t.T}
    (h : PolyCan mode k k s t u v) :
    Can mode (fun i => 2^k i) s t u v (fun i => 2^k i) := by
  obtain ⟨d,h⟩ := h
  refine (Can.ambient h ((Small.self _).mono fun _ => Nat.lt_two_pow_self.le)).weaken
    ⟨(d+2)^d+1,fun i => ?_⟩
  have := poly_bound d (k i)
  dsimp only
  rw [Nat.add_mul,Nat.mul_add]
  have := Nat.two_pow_pos (k i)
  omega

theorem sqrt (hx : b.PolyWord x) : b.PolyWord fun i => Nat.sqrt (x i) := by
  let C : Bench mode ι := ⟨b.size,w,x⟩
  have v : C.FreeWord x := ⟨PolyCan.id,hx.small⟩
  have run := ProResearch.PaidMetadata.integer_sqrt_moves v
  exact ⟨hx.dry.pipe (PolyCan.of_can run hx.small),hx.small.mono fun _ => Nat.sqrt_le_self _⟩

abbrev specTy := p w (p w w)
def spec (a b k : ℕ) : specTy.T := (k,blocks a b k,block a b k)

theorem program (a c : ℕ) (hk : b.PolyWord k) (base : ∀ i, 64≤k i) :
    b.Computes specTy (fun i => spec a c (k i)) := by
  have x := hk.logtwo hk.small
  have y := x.add (.wc 1)
  have z := (y.logtwo y.small).add (.wc 1)
  have D := (sqrt ((x.mul z).sub (.wc 1))).add (.wc 1)
  have A := x.sub ((((WordIn.wc a).mul D).add (.wc (c-1))).div (.wc c))
  have bitsWord : b.PolyWord (fun i => bits a c (k i)) :=
    ((((x.sub (.wc 5)).minimum A).sub (.wc 1)).add (.wc 1))
  have M : Small b.size (fun i => 2^bits a c (k i)) :=
    hk.small.mono fun i => by have := available a c (base i); omega
  have m := (bitsWord.twoPow bitsWord.small M).sub (.wc 1)
  have ratio := hk.div ((WordIn.wc 8).mul m)
  have log := ratio.logtwo ratio.small
  have u : Small b.size (fun i => block a c (k i)) :=
    hk.small.mono fun i => (small_block a c (base i)).trans (Nat.div_le_self ..)
  have d := log.twoPow log.small u
  exact hk.dry.pair (m.dry.pair d.dry)


end
end Pro8.SpinBlock

end
