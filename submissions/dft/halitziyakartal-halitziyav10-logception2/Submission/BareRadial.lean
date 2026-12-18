prelude
import Submission.SparseWalsh

section
open Nat (add_le_add_left le_add_right le_of_lt le_refl le_trans lt_of_lt_of_le mod_lt
  mul_le_mul_left mul_succ ne_of_lt succ_mul succ_pos two_pow_pos xor_assoc xor_comm xor_self
  zero_le zero_lt_of_lt)
section
open OAI.PowerSaving.RAM.SumRing
noncomputable section
open OAI.PowerSaving hiding Line

open OAI.PowerSaving.RAM
open Venue hiding cat

namespace Pro8
open JointSelector
variable [σ:Venue]
section
open Shear
namespace Label
open ListCode64 Bare CodedWalsh
open ChargedChart (diag)
open JordanWigner (generator)

variable {a b c f j p q h k : Nat} {A B : Op}
section
def upper (c : Nat) (z : Line) (u : Nat → Nat) : Op :=
  diag (fun t=>z (t/2^c)) * pull (fun t=>update c (u (t/2^c)) t)

def Below (b : Nat) (A : Op) :=
  ∀ c, b ≤ c → ∀ z u, Commute A (upper c z u)

theorem below_move {g : Nat → Nat}
    (hold : ∀ c, b≤c → ∀ t, g t/2^c=t/2^c)
    (slide : ∀ c, b≤c → ∀ v t, g (update c v t) = update c v (g t)) :
    Below b (pull g) := by
  intro c hc z u
  unfold Commute
  refine Op.point fun x t=>?_
  change z (g t/2^c) * x (update c (u (g t/2^c)) (g t)) =
    z (t/2^c) * x (g (update c (u (t/2^c)) t))
  rw [hold c hc,slide c hc]

omit σ in
theorem low_field (m : Nat) (h : j+m≤c) (v t : Nat) :
    field m j (update c v t) = field m j t := by
  exact change_other (Nat.lt_two_pow_self (n := v)) (Or.inr h) t

theorem Below.tag (e : Below b A) (h : b ≤ c) (j : Nat) :
    Commute A (generator c j) := by
  have d : generator c j = upper c (fun t => WeightedAdjacency.signed t j) (fun _ => 2^j) := by
    apply Op.ext
    intro x
    funext t
    change _ * x (t ^^^ 2^(c+j)) = _ * x (t ^^^ (2^j*2^c))
    rw [Nat.add_comm c j,Nat.pow_add]
  rw [d]
  exact e _ h _ _

theorem Below.gain (e : Below b A) (h : b ≤ c) (z : Line) :
    Commute A (diag (fun t => z (t/2^c))) := by
  have d : diag (fun t => z (t/2^c)) = upper c z (fun _ => 0) := by
    apply Op.ext
    intro x
    funext t
    change z (t/2^c) * x t = z (t/2^c) * x (update c 0 t)
    simp [update]
  rw [d]
  exact e _ h _ _

theorem Below.mono (e : Below b A) (h : b ≤ c) : Below c A :=
  fun l hl => e l (le_trans h hl)

theorem Below.mul (x : Below b A) (y : Below b B) : Below b (A*B) :=
  fun c hc z u => (x c hc z u).mul_left (y c hc z u)

theorem Below.smul (x : Below b A) (r : σ.K) : Below b (r • A) := by
  intro c hc z u
  unfold Commute
  rw [Op.smul_mul,Op.mul_smul,(x c hc z u).eq]

theorem below_one (b : Nat) : Below b 1 := by
  intro c _ z u
  exact (Commute.one_right _).symm

end
open Slab
theorem below_shift {n u:Nat}(l:u<2^n)(p:j+n≤b):Below b (shift j u):=
 below_move (fun _ g=>change_high l (p.via g)) fun _ _ _ _=>change_commute .. 
theorem below_K (fit:j+2*f≤b):Below b (K f j):=by
 unfold Bare.K
 apply Below.smul
 intro c g z v
 refine Commute.sum_left _ _ _ fun u l=>Commute.sum_left _ _ _ fun r w=>?_
 exact (((below_shift l (by omega:j+f≤b)).mul (below_shift w (by omega:j+f+f≤b))).smul _) _ g z v
theorem below_H (fit:j+f≤b):Below b (H f j):=by
 intro c g z v
 unfold Commute
 refine Op.point fun x t=>?_
 simp only [Op.mul_apply,H_delta,upper,ChargedChart.diag_apply]
 change S _ _=z _*H f j x (update c _ t)
 rw [H_delta,S_lmul]
 refine S_congr fun y l=>?_
 change _*(z _*x (update c _ _))=_
 rw [change_high l (fit.via g),low_field f (fit.via g),change_commute c,mul_left_comm]
theorem below_diag (v:Line)(p:∀c,b≤c→∀u t,v (update c u t)=v t):Below b (diag v):=by
 intro c g z u
 unfold Commute
 refine Op.point fun x t=>?_
 change v t*(z _*x (update c _ _))=z _*(v (update c _ _)*_)
 rw [p c g,mul_left_comm]
end Label
namespace Bare
def selectK (f : Nat) (p : Nat → Nat) : Op where
  toFun x t := K f (p t) x t
  map_add x y := by funext t; rw [Op.map_add]; rfl
  map_smul z x := by funext t; rw [Op.map_smul]; rfl

open CliffordCNOT Pro8.Slab

def pack (n : Nat) (p : Nat → Nat) (t : Nat) := cat n (row (p t) n t) (col (p t) n t)
def unpack (n : Nat) (p : Nat → Nat) (t : Nat) := atCell (p t) n (t/2^n) (t%2^n)

structure Choice (n a : Nat) (p : Nat → Nat) : Prop where
  fit : ∀ t, p t+n≤a
  freeze : ∀ t u, u<2^n → p (cat n (row (p t) n t) u) = p t

namespace Choice
variable {n a k f t v : Nat} {p : Nat → Nat}

section
omit σ
theorem above (fit : ∀ t,p t+n≤a) (high : ∀ t s,t/2^a=s/2^a → p t=p s) :
    Choice n a p := by
  refine ⟨fit,fun t u hu => high _ _ ?_⟩
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (fit t)
  have h : 2^a = 2^n*2^(p t)*2^d := by rw [e,Nat.add_comm (p t),Nat.pow_add,Nat.pow_add]
  rw [h,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,cat_div hu,row,
    cat_div (mod_lt _ (two_pow_pos _)),Nat.mul_comm (2^n),←Nat.div_div_eq_div_mul,
    ←Nat.div_div_eq_div_mul]

theorem ports {C V : Nat} (q : SpanFit (p t) n C V) (ht : t<V) :
    pack n p t < V ∧ unpack n p t < V :=
  ⟨Nat.lt_of_lt_of_eq (cat_lt (row_lt q ht) (col_lt ..)) q.vol,cell_lt q
    ((Nat.div_lt_iff_lt_mul (two_pow_pos _)).mpr (Nat.lt_of_lt_of_eq ht q.vol.symm)) (mod_lt _ (two_pow_pos _))⟩

theorem carry (h : Choice n a p) (hv : v<2^n) (t : Nat) :
    unpack n p (update 0 v (pack n p t)) = update (p t) v t := by
  have c := col_lt (p t) n t
  have w := Nat.xor_lt_two_pow c hv
  have e : update 0 v (pack n p t) = cat n (row (p t) n t) (col (p t) n t ^^^ v) := by
    rw [pack,change_formula hv,field,Nat.pow_zero,Nat.mod_one,Nat.div_one,cat_mod c,cat_div c,cat,
      Nat.zero_add,Nat.one_mul,Nat.add_comm,Nat.mul_comm (2^n)]
  rw [e,unpack,h.freeze t _ w,cat_div w,cat_mod w,same_index w]
  change update _ (col _ _ _ ^^^ (col _ _ _ ^^^ v)) _ = _
  rw [←xor_assoc,xor_self,Nat.zero_xor]

end
theorem chart (h : Choice (2*f) a p) :
    selectK f p = pull (pack (2*f) p) * K f 0 * pull (unpack (2*f) p) := by
  refine Op.point fun x t=>?_
  change K f (p t) x t = K f 0 (fun z=>x (unpack (2*f) p z)) (pack (2*f) p t)
  rw [Label.foldedK,Label.foldedK]
  refine congrArg _ (Venue.S_congr fun v hv => ?_)
  rw [h.carry hv]

end Choice

end Bare
end
universe u
open OAI.PowerSaving.RAM.Bench Ty
namespace PathPaid
variable {ι:Type u} {mode:Bool} {cl:Paint} {r:Port} {bank:Bank r ι}
  {hdr:Ty} {head:ι→hdr.Cell} {N:ι→Nat} {A:ι→Op}

theorem Turn.pull {b:Bench mode ι} {pos:ι→Nat→Nat}
    (p:(b.scan N).FreeWord (fun d=>pos d.i d.j)) (inside:∀i t,t<N i → pos i t<N i) :
    Turn b N cl (fun i x=>Bare.pull (pos i) x) := by
  have t:=Turn.route (cl:=cl) (pos:=pos) (gain:=fun _ _=>1) (p.toMoves.pair Can.one) inside
  simp only [one_mul] at t
  exact t

end PathPaid
theorem Shear.Ready.walk {ι:Type u} {mode:Bool} {b:Bench mode ι} {k f:ι→Nat}
    (g:Shear.Ready b k f) :
    (b.scan (fun i=>2^k i)).FreeReads b During.i ∧ (b.scan (fun i=>2^k i)).FreeWord During.j :=
  ⟨.scan ..,Can.second,g.hw.during⟩

namespace Bare
open Shear MixedLifts
variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.Cell} {f k j a' b' fee x : ι → Nat} {b : Bench mode ι}
  {P : ι → Nat → Nat}

theorem puncture {N : ι → Nat} {p : ι → Nat → Nat}
    (q : SpinBlock.Ready b k) (hn : b.FreeWord (fun i=>2^N i))
    (hp : b.FreeWord (fun i=>p i (x i))) (fit : ∀ i,p i (x i)≤k i) (hx : b.FreeWord x) :
    b.FreeWord (fun i=>pack (N i) (p i) (x i)) ∧
    b.FreeWord (fun i=>unpack (N i) (p i) (x i)) := by
  have l := q.power hp fit
  let c : Bench mode ι := ⟨b.size,Ty.p w (Ty.p w w),fun i=>(2^N i,2^p i (x i),x i)⟩
  have n : c.FreeWord (fun i=>2^N i) := ⟨Can.first,hn.small⟩
  have a : c.FreeWord (fun i=>2^p i (x i)) := ⟨Can.second.fst,l.small⟩
  have t : c.FreeWord x := ⟨Can.second.snd,hx.small⟩
  have e : b.FreeReads c id := ⟨hn.toMoves.pair (l.toMoves.pair hx.toMoves),Small.self _⟩
  exact ⟨(((((t.div a).div n).mul a).add (t.residue a)).mul n |>.add ((t.div a).residue n)).transfer e,
    (((((t.div n).div a).mul n).add (t.residue n)).mul a |>.add ((t.div n).residue a)).transfer e⟩

variable [Venue.Char0]
theorem chosen_ready {G : ι → JointSelector.Line} (q : Ready (antimix mode bank head) k f)
    (fit : ∀ i, a' i≤k i)
    (hp : ((antimix mode bank head).scan (fun i=>2^k i)).FreeWord (fun d => P d.i d.j))
    (dye : ((antimix mode bank head).scan (fun i=>2^k i)).Now sc (fun d=>G d.i d.j))
    (law : ∀ i, Choice (2*f i) (a' i) (P i))
    (supply : Slab.Walsh mode cl bank f fee) :
    Executes mode cl bank (hdr:=hdr) (fun i=>2^k i) head (fun i => ChargedChart.diag (G i)*selectK (f i) (P i))
      (fun i=>6*2^k i)
      (fun i => 2*(Slab.rows (k i) (f i)*fee i)) := by
  obtain ⟨E,ix⟩ := q.walk
  have twice i:=Nat.le_of_add_left_le (le_trans ((law i).fit 0) (fit i))
  have size i:f i+f i≤k i:=by rw [←Nat.two_mul]; exact twice i
  have sm i:0+f i≤k i:=by rw [Nat.zero_add];exact Nat.le_of_add_right_le (size i)
  have lim i t := Choice.ports (p:=P i) (t:=t) (Slab.dyadic (le_trans ((law i).fit t) (fit i)))
  have width := q.tools.power ((WordIn.wc 2).mul q.f) twice
  obtain ⟨hi,lo⟩ := puncture (p:=fun d=>P d.i) (q.link E).tools (width.transfer E) hp
    (fun t=>Nat.le_of_add_right_le (le_trans ((law t.i).fit t.j) (fit t.i))) ix
  have move := PathPaid.Turn.pull (cl:=cl) (pos:=fun i=>cnot (f i) 0 (f i))
    (cnot_read (q.link E) (.wc 0) (q.f.transfer E) (fun d=>sm d.i)
      (fun d=>Nat.le_of_add_right_le (size d.i)) ix During.hj)
    (fun i _ ht=>change_lt ht (field_lt ..) (sm i))
  let L i:=ChargedChart.diag (G i)*pull (pack (2*f i) (P i))
  let R i:=pull (unpack (2*f i) (P i))
  let M i:=pull (cnot (f i) 0 (f i))
  let H i:=Slab.H (f i) (f i)
  let u i:=((2:σ.K)^f i)⁻¹
  let h i:=(head i,u i)
  let b:=antimix mode bank (s:=p hdr sc) h
  let e:=FreeReads.extend (t:=sc) (antimix mode bank head) u
  have w:=Slab.rolling (hdr:=p hdr sc) (head:=h) (a:=f)
    (fun i=>WHT.walshLine (f i)) (fun i x=>H i x) (fun _ _ _=>Slab.H_row ..) (fun i=>Slab.dyadic (size i))
    (q.power.transfer e) (q.f.transfer e) (q.power.transfer e) supply
  have gate:=PathPaid.Stream.wire (mode:=mode) (cl:=cl) (bank:=bank) (hdr:=p hdr sc) (head:=h)
    (N:=fun i=>2^k i) (A:=fun i x=>M i x) (fun _ _ g x l rd=>move (f:=g) (x:=x) (l.next e) rd)
  have both:PathPaid.Stream mode cl bank (hdr:=p hdr sc) h (fun i=>2^k i) (fun i x=>H i (M i (H i x)))
    (fun i=>2*(2^k i+Slab.rows (k i) (f i))) (fun i=>2*(Slab.rows (k i) (f i)*fee i)):=by
    intro s v x _ _ d t
    simpa only [Nat.two_mul,Nat.add_assoc,PathPaid.nil_nat,Nat.add_zero] using w d (gate d (w d t))
  have exit:=PathPaid.Turn.route (cl:=cl) (pos:=fun i=>pack (2*f i) (P i)) (gain:=G)
    (hi.toMoves.pair dye) (fun i t h=>(lim i t h).1)
  have entry:=PathPaid.Turn.pull (cl:=cl) (pos:=fun i=>unpack (2*f i) (P i)) lo (fun i t h=>(lim i t h).2)
  have r:b.Now sc u:=Can.second
  have m:=Slab.emit q.hw both (fun i x j=>u i*L i x j) (fun i x=>R i x)
    (fun _ a g x l rd=>(r.transfer ((FreeReads.scan a (fun j=>2^k (g j))).next l)).mul (exit (f:=g) (x:=x) (l.next e) rd))
    (fun _ _ g x l rd=>entry (f:=g) (x:=x) (l.next e) rd)
  have m:=MixedLifts.Executes.header (a:=fun i=>u i • (L i*H i*(M i*H i*R i))) m (Can.id.pair (ratio q.f))
  simp only [fun i=>(law i).chart,K_box,Nat.zero_add,box,Op.mul_smul,Op.smul_mul,mul_assoc]
  simp only [H,L,R,M,u,mul_assoc] at m
  exact m.mono (fun i=>by
    have:=size i.1;have:=(Nat.lt_two_pow_self (n:=k i.1));have:=Slab.rows_le (k i.1) (f i.1)
    dsimp;omega) (fun _=>by dsimp;omega)

end Bare
end Pro8
end

end
section
open OAI.PowerSaving.RAM Venue SumRing
namespace Pro8.Label
open JointSelector Shear Slab
namespace Scheme
variable [F:Venue]
theorem HK {n b q:Nat}(h:n≤q)(x:Line):
 H n 0 (Bare.K b q x)=Bare.K b q (H n 0 x):=by
 funext t
 rw [H_delta,Bare.K_apply]
 simp only [Bare.K_apply,H_delta,S_lmul]
 rw [S_comm]
 refine S_congr fun i _=>?_
 rw [S_comm]
 refine S_congr fun j _=>S_congr fun k _=>?_
 rw [low_field _ (by omega:0+n≤q+b),low_field _ (by omega:0+n≤q),change_commute q 0,change_commute (q+b) 0]
 ac_rfl
end Scheme
end Pro8.Label
end
section
open OAI.PowerSaving.RAM.SumRing
noncomputable section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue
variable [σ:Venue]

namespace Pro8.Label

open Pro8.JointSelector Pro8.ListCode64 Pro8.CodedWalsh
open Pro8.ChargedChart (diag)
open Pro8.JordanProduct (Chart word sign)
set_option maxHeartbeats 1300000

abbrev Gains := Nat → Line

def gain (c : Nat) (lam : Gains) (i : Nat) := diag (fun t => lam i (t/2^c))
variable {a f c n m j : Nat} {lam : Gains}

theorem tag_gain (fit : m+j<c) (z : Line) :
    Commute (JordanWigner.generator m j) (diag (fun t => z (t/2^c))) := by
  unfold Commute
  apply Op.ext
  intro x
  funext t
  have p : 2^(m+j)<2^c := Nat.pow_lt_pow_right (by decide) fit
  simp only [Op.mul_apply,JordanWigner.apply,ChargedChart.diag_apply,
    WeightedAdjacency.flip,Nat.xor_div_two_pow,Nat.div_eq_of_lt p,Nat.xor_zero]
  exact mul_left_comm ..

end Pro8.Label
end
noncomputable section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty
open Venue hiding cat start
variable [σ:Venue]

universe u
namespace Pro8
namespace JointSelector.Op
theorem zero_smul (A:Op) : (0:σ.K) • A=0:=point fun _ _=>zero_mul _
theorem add_smul (a b:σ.K) (A:Op) : (a+b) • A=a • A+b • A:=point fun _ _=>right_distrib .. 
theorem sum_mask (F:Nat→Op) {n m:Nat} (h:m≤n) :
    S (fun i=>if i<m then F i else 0) n=S F m:=
  S_lens F id id (·<m) (fun _ hi=>⟨lt_of_lt_of_le hi h,hi,rfl⟩) (fun _ _ z=>⟨z,rfl⟩)
end JointSelector.Op

end Pro8
end
open OAI.PowerSaving.RAM Venue
open OAI.PowerSaving hiding Line
namespace Pro8.Label
open JointSelector ListCode64 CodedWalsh
inductive Route
  | coded (back : Bool)
  | free
end Pro8.Label
end
end

section
open Nat (div_le_self div_lt_iff_lt_mul le_add_right le_mul_of_pos_left le_mul_of_pos_right
  le_of_add_left_le le_of_add_right_le le_of_eq le_of_lt le_refl le_trans lt_of_lt_of_le
  lt_succ_of_lt lt_succ_self mod_lt mul_le_mul mul_le_mul_left mul_le_mul_right mul_succ ne_of_gt
  pow_le_pow_right sub_le succ_mul testBit_xor two_mul two_pow_pos zero_le)
section
open OAI.PowerSaving.RAM.SumRing
noncomputable section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty
open Venue hiding cat start
variable [σ:Venue]
universe u
namespace Pro8
open JointSelector Bare Shear
namespace Label
section
open ListCode64
def prefixGain (m : Nat) : Gains := fun i _ => if i<m then 1 else 0

end

open JordanWigner (generator)
open WeightedAdjacency (signed)
open ChargedChart (diag)

section
def Motion.slabTag (e b n i : Nat)(z:Line):=
  S (fun j=>z j • (generator e (b+i)*generator e (b+n+j))) n

def poles (e b n : Nat) (z : Gains) (D : Nat → Op) :=
  S (fun i=>Motion.slabTag e b n i (z i)*D i) n

namespace Motion
open WeightedAdjacency renaming flip → tog
variable {m n j f l h c : Nat} {p : Nat → Nat}

section
omit σ
theorem as_update (x m j : Nat) : tog x (m+j) = update m (2^j) x := by
  rw [WeightedAdjacency.flip,update,Nat.pow_add,Nat.mul_comm]

theorem change (hj : j<n) (x m : Nat) : field n m (tog x (m+j)) = tog (field n m x) j := by
  rw [as_update,change_here (Nat.pow_lt_pow_right (by decide) hj)]
  rfl

end

end Motion
end

variable {m:Nat}

theorem Below.slab {A : Op} (low : Below m A) (b n i:Nat)(V:Line) :
    Commute A (Motion.slabTag m b n i V) := by
  refine Commute.sum_right _ _ _ fun j _=>?_
  rw [Commute,Op.mul_smul,Op.smul_mul,((low.tag (le_refl _) _).mul_right (low.tag (le_refl _) _)).eq]

end Label
open MixedLifts (Executes)
open Orbit
namespace Label.Motion
open JordanWigner (generator)
open WeightedAdjacency (subset)
open ChargedChart (diag)

open WeightedAdjacency (signed)
variable {e b c : Nat}

section
theorem sign_split (x e b j : Nat) :
    signed (x/2^e) (b+j) = signed (x/2^(e+b)) j * signed (x/2^e) b := by
  rw [←Orbit.prefix_mul,Nat.div_div_eq_div_mul,←Nat.pow_add,mul_comm]

theorem sign_prefix (h : e+b≤c) (j t : Nat) :
    signed (WeightedAdjacency.flip t (c+j)/2^e) b = signed (t/2^e) b := by
  unfold signed
  congr 1
  refine Bill.congr_total fun i hi=>?_
  rw [Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,WeightedAdjacency.same_bit _ (by omega)]
end

def weighed (e b n c : Nat) (z : Gains) := S (fun i=>gain c z i * generator e (b+i)) n
def mark (m n c : Nat) (z : Gains) :=
  diag (fun t => subset n (fun i => z i (t/2^c)) (field n m t))

def cloak (m n a t : Nat) := Match.phase (Match.countBits (field n m t) n+a)

def pulseAd (e b n : Nat) (B : Op) :=
  Path.ad (diag (cloak (e+b) n 1) * Slab.slab (e+b) n) B *
    diag (fun t => cloak (e+b) n 0 t * signed (t/2^e) b)

variable [Venue.Char0]
theorem weighed_ad {n : Nat} (fit : e+b+n≤c) (z : Gains) :
    pulseAd e b n (mark (e+b) n c z) = weighed e b n c z := by
  rw [pulseAd,Path.ad,Slab.slab,S_lmul,S_mul,S_lmul,←S_sub,S_mul,weighed]
  refine S_congr fun i hi => Op.point fun x t=> ?_
  have j := hi
  have high : WeightedAdjacency.flip t (e+b+i) / 2^c = t / 2^c := by
    rw [WeightedAdjacency.flip,Nat.xor_div_two_pow,Nat.div_eq_of_lt
      (Nat.pow_lt_pow_right (by decide) (by omega : e+b+i<c)),Nat.xor_zero]
  simp only [cloak,mark,Op.sub_apply,Pi.sub_apply,Op.mul_apply,ChargedChart.diag_apply,
    JordanWigner.apply,change j,high,gain,Nat.add_zero,←Nat.add_assoc e b i,
    sign_split t e b i,sign_prefix (e:=e) (b:=b) (le_refl _)]
  rw [←Match.edge_phase j (fun i => z i (t/2^c)) (field n (e+b) t)]
  have fuse (u v a b s t x:σ.K) :
      a*(s*(u*(b*t*x)))-v*(a*(s*(b*t*x)))=a*b*(u-v)*(s*t*x) := by
    simp only [sub_eq_add_neg,left_distrib,mul_neg,
      mul_comm,mul_left_comm]
  exact fuse ..


def mesh (m b n:Nat)(z:Gains):=S (fun i=>S (fun j=>z i j •
  (generator m (b+i)*generator m (b+n+j))) n) n
def thread (n:Nat)(z:Gains)(i y:Nat):=subset n (z i) (y%2^n)
theorem loom (m b n : Nat) (z : Gains) :
    pulseAd m (b+n) n (weighed m b n (m+b+n) (thread n z)) = mesh m b n z := by
  let S := ChargedChart.diag (cloak (m+b+n) n 1) * Slab.slab (m+b+n) n
  rw [pulseAd,←Nat.add_assoc m b n,Path.ad,weighed,mesh,S_lmul,S_mul,←S_sub,S_mul]
  refine S_congr fun i hi => ?_
  have lt : m+(b+i)<m+b+n := by have := hi;omega
  have cs : Commute (generator m (b+i)) S :=
    (tag_gain lt (fun t => Match.phase (Match.countBits (t%2^n) n+1))).mul_right
      (Commute.sum_right _ _ _ fun j _ => JordanWigner.separate _ lt)
  have hg : Commute (generator m (b+i)) (gain (m+b+n) (thread n z) i) := tag_gain lt (thread n z i)
  rw [←hg.eq,←mul_assoc S,←cs.eq,mul_assoc (generator m (b+i)) S,
    mul_assoc (generator m (b+i)) _ S,←Op.mul_sub,mul_assoc]
  let w : Gains := fun j _ => z i j
  have single : gain (m+b+n) (thread n z) i = mark (m+b+n) n (m+b+n+n) w := by
    refine Op.point fun x t=> ?_

    rfl
  have e := weighed_ad (e:=m) (b:=b+n) (le_refl (m+(b+n)+n)) w (n:=n)
  rw [←Nat.add_assoc m b n] at e
  rw [←single] at e
  unfold pulseAd Path.ad at e
  rw [←Nat.add_assoc m b n] at e

  rw [e,weighed,S_lmul]
  refine S_congr fun j _=>?_
  have f : gain (m+b+n+n) w j = z i j • (1:Op):=Op.ext fun x=>rfl
  rw [f,Op.smul_mul,one_mul,Op.mul_smul]
end Label.Motion

variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.Cell} {K N F : ι → Nat}

namespace Label.Motion
open CliffordCNOT (cat cat_lt)
section
variable {D : ι → Nat}

def Stroke (b:Bench mode ι) (K:ι→Nat) (cl:Paint) (τ:Ty) (V:ι→Nat→τ.Cell) (A:ι→Op) :=
  (b.scan (fun i=>2^K i)).Now τ (fun t=>V t.i t.j) →
  PathPaid.Turn b (fun i=>2^K i) cl (fun i x=>A i x)

theorem keyed {τ : Ty} {M : ι → Nat} {y : ι → Nat → Nat} {b:Bench mode ι}
    (g:Shear.Ready b K F) (m:b.FreeWord M) (n:b.FreeWord N) (w:b.FreeWord D)
    (fit:∀i,M i≤K i) (space:∀i,D i+N i≤K i/2)
    (turn:ι→Nat→Nat→τ.Cell)
    (cell:∀{κ:Type u}{d:Bench mode κ}{φ:κ→ι}{S Y:κ→Nat},
      d.FreeReads b φ → d.FreeWord S → d.FreeWord Y →
      (∀ i, S i<2^N (φ i)) → (∀ i, Y i<2^D (φ i)) →
      d.PolyMoves (fun i=>K (φ i)) τ (fun i=>turn (φ i) (S i) (Y i)))
    (yx:(b.scan (fun i=>2^K i)).FreeWord (fun t=>y t.i t.j))
    (yb:∀i t,t<2^K i→y i t<2^D i):
    ∃v,b.Moves (fun i=>2^K i) (Ty.a τ) v ∧
      ((b.extend (Ty.a τ) v).scan (fun i=>2^K i)).Now τ
        (fun t=>turn t.i (field (N t.i) (M t.i) t.j) (y t.i t.j)):=by
  let P i:=2^(D i+N i)
  let T i t:=turn i (t%2^N i) (t/2^N i)
  have lim i:=le_trans (space i) (div_le_self ..)
  have a:=g.tools.power n fun i=>le_of_add_left_le (lim i)
  have len:=g.tools.power (w.add n) lim
  refine ⟨fun i=>Tape.tab (P i) (T i),table (t:=τ) (len.grain _)
    (fun i=>pow_le_pow_right (by decide) (by have:=space i;omega)) T ?_,?_⟩
  · let e:=FreeReads.scan b P
    have x:=scanIndex len
    exact cell e (x.residue (a.transfer e)) (x.div (a.transfer e))
      (fun _=>mod_lt _ (two_pow_pos _)) fun t=>
        (div_lt_iff_lt_mul (two_pow_pos _)).mpr (by rw [←Nat.pow_add];exact t.hj)
  obtain ⟨H,x⟩:=g.walk
  have sx:=(g.link H).read (n.transfer H) (m.transfer H) (fun t=>le_of_add_left_le (lim t.i)) (fun _=>fit _) x
  have key:=(yx.mul (a.transfer H)).add sx
  have e : ((b.extend (Ty.a τ) (fun i=>Tape.tab (P i) (T i))).scan (fun i=>2^K i)).FreeReads
      (b.scan (fun i=>2^K i)) id:=⟨Can.first.fst.pair Can.second,Small.self _⟩
  have r:=Can.pick (n:=fun t:During (fun i=>2^K i)=>P t.i) (t:=τ) (fun t=>T t.i)
    Can.first.snd (key.transfer e).toMoves
    (fun t=>by simpa only [P,Nat.pow_add,cat,id] using cat_lt (yb _ _ t.hj) (field_lt ..))
  exact r.congr fun t=>by
    change T t.i (cat (N t.i) (y t.i t.j) (field (N t.i) (M t.i) t.j))=_
    unfold T
    rw [Slab.cat_div (field_lt ..),Slab.cat_mod (field_lt ..)]

theorem triplePage (hw:Small bank.B fun i=>2^K i) {τ:Ty}{X:ι→Nat→τ.Cell}{A:ι→Op}
 (u:∃v,(antimix mode bank head).Moves (fun i=>2^K i) (Ty.a τ) v ∧
      ((antimix mode bank (s:=p hdr (Ty.a τ)) (fun i=>(head i,v i))).scan (fun i=>2^K i)).Now τ (fun t=>X t.i t.j))
 (r:∀{b:Bench mode ι},b.FreeReads (antimix mode bank head) id→Stroke b K cl τ X A):
 PathPaid.Page mode cl bank (hdr:=hdr) head (fun i=>2^K i) A (fun i=>2^K i) (fun i=>2^K i) 0:=by
 obtain ⟨v,pay,w⟩:=u
 exact ⟨_,_,pay,PathPaid.Turn.toE hw (r ⟨Can.first,Small.self _⟩ w)⟩
theorem glaze {A : ι→Nat→σ.K} {b:Bench mode ι}
    : Stroke b K cl sc A (fun i=>ChargedChart.diag (A i)) :=
  fun h=>.route (pos:=fun _=>id) (gain:=A) (Can.second.pair h) (fun _ _ l=>l)

theorem flip {b:Bench mode ι} {P : ι→Nat→Nat}
    (g : Shear.Ready b K F)
    (bound : ∀ i t, t<2^K i → P i t<2^K i)
    : Stroke b K cl w P (fun i=>pull (fun t=>t ^^^ P i t)) := by
  intro h
  obtain ⟨H,x⟩:=g.walk
  have q:=g.link H
  exact .pull (pos:=fun i t=>t ^^^ P i t)
    (q.xor x ⟨h.toPoly _,q.hw.mono fun t=>le_of_lt (bound t.i t.j t.hj)⟩
      (fun t=>t.hj) (fun t=>bound _ _ t.hj)) (fun i t z=>Nat.xor_lt_two_pow z (bound i t z))

end
variable {M A L H sf : ι → Nat} {Z : ι → Gains}

abbrev Signal (b : Bench mode ι) (n a k : ι → Nat) (z : ι → Gains) : Prop :=
  ∀ {κ : Type u} {c : Bench mode κ} {φ : κ → ι} {j t : κ → Nat},
    c.FreeReads b φ → c.FreeWord j → c.FreeWord t → (∀ i, j i<n (φ i)) →
    (∀ i, t i<2^a (φ i)) → c.PolyMoves (fun i => k (φ i)) sc (fun i => z (φ i) (j i) (t i))
variable (g : Shear.Ready (antimix mode bank head) K F) (hm : (antimix mode bank head).FreeWord M) (hn : (antimix mode bank head).FreeWord N)
include g hm hn

theorem dye_paid {y : ι → Nat → Nat}
    (ha : (antimix mode bank head).FreeWord A) (fit : ∀ i,M i≤K i) (space : ∀ i,A i+N i≤K i/2)
    (yx : ((antimix mode bank head).scan (fun i=>2^K i)).FreeWord (fun t => y t.i t.j))
    (yb : ∀ i t, t<2^K i → y i t<2^A i)
    (price : Signal (antimix mode bank head) N A K Z) :
    PathPaid.Page mode cl bank (hdr:=hdr) head (fun i=>2^K i) (fun i => ChargedChart.diag (fun t =>
      WeightedAdjacency.subset (N i) (fun j => Z i j (y i t)) (field (N i) (M i) t))) (fun i=>2^K i) (fun i=>2^K i) 0 := by
  have sz i:=le_of_add_left_le (le_trans (space i) (div_le_self ..))
  refine triplePage g.hw ?_ (fun _=>glaze)
  refine keyed (τ:=sc) (y:=y) g hm hn ha fit space
    (fun i s y=>WeightedAdjacency.subset (N i) (fun j=>Z i j y) s) ?_ yx yb
  intro κ d φ S Y E hs hy _ ey
  have n := hn.transfer E
  refine sumScalar (n.grain _) ((Small.self _).mono (fun i => sz (φ i)))
    (fun i j => if (S i).testBit j then Z (φ i) j (Y i) else 0) ?_
  let R := FreeReads.scan d (fun i => N (φ i))
  have bit := (g.link (R.next E)).bit (hs.transfer R) (scanIndex n) (fun t => le_trans (le_of_lt t.hj) (sz _))
  have v := price (R.next E) (scanIndex n) (hy.transfer R) (fun t=>t.hj) (fun t=>ey t.i)
  exact (PolyCan.branch (bit.toMoves.toPoly _) v (Can.zero.toPoly _)).congr fun t => by
    split <;> simp_all

theorem mark_paid (ha : (antimix mode bank head).FreeWord A) (hk : (antimix mode bank head).FreeWord K)
    (fit : ∀ i, M i+N i ≤ K i-A i) (space : ∀ i, A i+N i≤K i/2)
    (weights : Signal (antimix mode bank head) N A K Z) :
    PathPaid.Page mode cl bank (hdr:=hdr) head (fun i=>2^K i) (fun i => mark (M i) (N i) (K i-A i) (Z i)) (fun i=>2^K i) (fun i=>2^K i) 0 := by
  obtain ⟨H,ix⟩ := g.walk
  have mul (i : ι) := Nat.add_sub_of_le (le_of_add_right_le (le_trans (space i) (div_le_self ..)))
  have c := g.tools.power (hk.sub ha) fun i => sub_le (K i) (A i)
  refine dye_paid (Z:=Z) (y:=fun i t=>t/2^(K i-A i)) g hm hn ha
    (fun i=>le_of_add_right_le (le_trans (fit i) (sub_le ..))) space (ix.div (c.transfer H))
    (fun i t h => (div_lt_iff_lt_mul (two_pow_pos _)).mpr (by rw [←Nat.pow_add,mul];exact h)) weights

theorem pulse_paid {D : ι → Op} {L U V P : ι → Nat}
    (hp : (antimix mode bank head).FreeWord P) (fit : ∀ i, M i+P i+N i ≤ K i)
    (signed : CliffordCNOT.Signed mode cl bank N (fun i _ => sf i))
    (drv : PathPaid.Page mode cl bank (hdr:=hdr) head (fun i=>2^K i) D L U V) :
    PathPaid.Page mode cl bank (hdr:=hdr) head (fun i=>2^K i) (fun i=>pulseAd (M i) (P i) (N i) (D i)) L
      (fun i => 8*2^K i+2*U i) (fun i => 2*(Slab.rows (K i) (N i)*sf i+V i)) := by
  obtain ⟨t,l,prep,z⟩:=drv
  refine ⟨t,l,prep,?_⟩
  let e:=FreeReads.extend (t:=t) (antimix mode bank head) l
  have g:=g.link e
  have hm:=hm.transfer e
  have hp:=hp.transfer e
  have hn:=hn.transfer e
  let B1:=(antimix mode bank head).extend t l
  obtain ⟨H,ix⟩ := g.walk
  have lim i:=le_of_add_right_le (fit i)
  have c := (g.link H).read (hn.transfer H) ((hm.add hp).transfer H)
    (fun t=>le_of_add_left_le (fit t.i)) (fun t=>lim t.i) ix
  have mask (a:Nat) : (B1.scan (fun i=>2^K i)).Now sc
      (fun t=>cloak (M t.i+P t.i) (N t.i) a t.j) := by
    obtain ⟨_,h⟩ := Tree.phase_at (((g.link H).tools.population c (hn.transfer H)
      (fun t=>le_of_add_left_le (fit t.i))).add (.wc a))
    exact Can.weaken h (Dom.const _ _)
  have p := g.tools.power hm (fun i=>le_of_add_right_le (lim i))
  have q := (g.link H).tools.phase (ix.div (p.transfer H)) (hp.transfer H)
    (fun t=>le_of_add_left_le (lim t.i))
  have w := glaze (cl:=cl) (K:=K) (b:=B1) (A:=fun i=>cloak (M i+P i) (N i) 1) (mask 1)
  have y := glaze (cl:=cl) (K:=K) (b:=B1) (A:=fun i t=>
    cloak (M i+P i) (N i) 0 t * WeightedAdjacency.signed (t/2^M i) (P i)) ((mask 0).mul q)
  have x:=Slab.signed (hdr:=Ty.p hdr t) (head:=fun i=>(head i,l i)) (n:=N)
    fit g.hw g.tools.power (hm.add hp) hn signed (fun i=>ChargedChart.diag (cloak (M i+P i) (N i) 1)) w
  have a:=PathPaid.Turn.toE (head:=fun i=>(head i,l i)) (hdr:=Ty.p hdr t)
    (A:=fun i=>ChargedChart.diag (fun j=>cloak (M i+P i) (N i) 0 j * WeightedAdjacency.signed (j/2^M i) (P i))) g.hw y
  exact (Bare.chain (PathPaid.diff g.hw (Bare.chain x z) (Bare.chain z x)) a).mono
    (fun _=>by dsimp;omega) (fun _=>by dsimp;omega)

theorem paid [Venue.Char0] {B : ι → Nat} (hb : (antimix mode bank head).FreeWord B) {W : ι → Gains} (ha : (antimix mode bank head).FreeWord A) (hk : (antimix mode bank head).FreeWord K)
    (fit : ∀ i, M i+B i+N i ≤ K i-A i) (space : ∀ i, A i+N i≤K i/2)
    {R:ι→Nat} (hr:(antimix mode bank head).FreeWord R) (l:∀i,R i≤N i)
    (zero:∀i j y,R i≤j→W i j y=0)
    (weights : Signal (antimix mode bank head) R A K W)
    (signed : CliffordCNOT.Signed mode cl bank N (fun i _ => sf i)) :
    Executes mode cl bank (fun i=>2^K i) (hdr:=hdr) head (fun i => weighed (M i) (B i) (N i) (K i-A i) (W i))
      (fun i => 11*2^K i) (fun i => 2*(Slab.rows (K i) (N i)*sf i)) := by
  have z := mark_paid (cl:=cl) g (hm.add hb) hr ha hk
    (fun i=>by have:=l i;have:=fit i;omega) (fun i=>by have:=l i;have:=space i;omega) weights
  have eq i:mark (M i+B i) (N i) (K i-A i) (W i)=mark (M i+B i) (R i) (K i-A i) (W i):=by
    unfold mark
    congr 1
    funext t
    unfold WeightedAdjacency.subset
    conv=>lhs;arg 2;rw [←Nat.add_sub_of_le (l i)]
    rw [Venue.cat,S_null (f:=fun j=>if (field (N i) (M i+B i) t).testBit (R i+j) then W i (R i+j) (t/2^(K i-A i)) else 0)
       (by intro j _;rw [zero _ _ _ (le_add_right ..)];split <;> rfl),add_zero]
    exact S_congr fun j a=>by rw [field,field,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow];simp [a,lt_of_lt_of_le a (l i)]
  simp only [←eq] at z
  have run:=pulse_paid g hm hn hb (fun i=>le_trans (fit i) (sub_le ..)) signed z
  simp only [fun i => (weighed_ad (fit i) (W i)).symm]
  exact run.emit.mono (fun _=>by dsimp;omega) (fun _=>by dsimp;omega)

abbrev Cloth (b:Bench mode ι)(n k:ι→Nat)(z:ι→Gains):Prop:=
 ∀ {κ:Type u}{c:Bench mode κ}{φ:κ→ι}{j t:κ→Nat},
 c.FreeReads b φ→c.FreeWord j→c.FreeWord t→(∀ i,j i<n (φ i))→(∀ i,t i<n (φ i))→
 c.PolyMoves (fun i=>k (φ i)) sc (fun i=>z (φ i) (j i) (t i))
theorem strand {B:ι→Nat} (hb:(antimix mode bank head).FreeWord B) {W:ι→Gains}
    (fit:∀i,M i+B i+N i≤K i)(space:∀i,N i+N i≤K i/2)
    (weights:Cloth (antimix mode bank head) N K W):
    PathPaid.Page mode cl bank head (fun i=>2^K i)
      (fun i=>mark (M i+B i) (N i) (M i+B i+N i) (thread (N i) (W i)))
      (fun i=>2^K i) (fun i=>2^K i) 0:=by
  obtain ⟨H,ix⟩ := g.walk
  have sz i:=le_of_add_left_le (fit i)
  refine dye_paid (Z:=fun i j y=>WeightedAdjacency.subset (N i) (W i j) y)
    (y:=fun i=>field (N i) (M i+B i+N i)) g (hm.add hb) hn hn (fun i=>le_of_add_right_le (fit i)) space
    ((g.link H).read (hn.transfer H) (((hm.add hb).add hn).transfer H) (fun _=>sz _)
      (fun t=>fit _) ix) (fun _ _ _ => field_lt ..) ?_
  intro κ b φ j y E hj hy lt _
  have n:=hn.transfer E
  refine sumScalar (n.grain _) ((Small.self _).mono (fun i=>sz (φ i)))
    (fun i r=>if (y i).testBit r then W (φ i) (j i) r else 0) ?_
  let R:=FreeReads.scan b (fun i=>N (φ i))
  have bit:=(g.link (R.next E)).bit (hy.transfer R) (scanIndex n) (fun t=>le_trans (le_of_lt t.hj) (sz _))
  have w:=weights (R.next E) (hj.transfer R) (scanIndex n) (fun _=>lt _) (fun t=>t.hj)
  exact (PolyCan.branch (bit.toMoves.toPoly _) w (Can.zero.toPoly _)).congr fun i=>by cases (y i.i).testBit i.j<;>simp

end Label.Motion

end Pro8
end
section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue
variable [σ:Venue]
namespace Pro8.Label
open Bench Ty
open Pro8.JointSelector
open Pro8.MixedLifts (Executes)
noncomputable section
universe u
variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.Cell} {N W Z U V D : ι → Nat} {A B : ι → Op}
  {F : ι → Nat → Op}


theorem _root_.Pro8.Tree.unscalePair [Venue.Char0] {n F G:ι→Nat} {T:ι→Op}
    (len:Small bank.B N) (d:(antimix mode bank head).FreeWord n)
    (a:Executes mode cl bank N head A U F) (b:Executes mode cl bank N head B V G)
    (eq:∀i,A i+B i=(2:σ.K)^n i • T i) :
    Executes mode cl bank N head T (fun i=>U i+V i+n i+N i) (fun i=>F i+G i):=by
  let f:=Prod.fst (α:=ι) (β:=Line)
  have x:=a.fork b
  have p:=x.fork (Able.of_can (Can.first.then_do ((Bare.ratio d).reindex f)))
  have g:=p.comp (Able.of_can (PathPaid.scaledAdd (cl:=cl) (b:=⟨_,_,_⟩) (len.reindex f)
    Can.second Can.first.fst Can.first.snd true))
  refine (g.cong (fun _=>rfl) (fun i=>?_)).mono
    (fun _=>le_refl _) (fun _=>by simp)
  apply congrArg (Tape.tab _)
  change ((2:σ.K)^n i.1)⁻¹ • ((A i.1+B i.1) i.2) = _
  rw [eq,←Spectral.invPower]
  exact JordanProduct.restore _ _

theorem dynamic_sum (hw : Small bank.B N) (hd : (antimix mode bank head).FreeWord D)
    (h : Executes mode cl (bank.comap (During.i (n:=D)))
      (hdr:=p hdr w) (fun t=>N t.i) (fun t=>(head t.i,t.j)) (fun t => F t.i t.j)
      (fun t => W t.i) (fun t => Z t.i)) :
    Executes mode cl bank N head (fun i => S (F i) (D i))
      (fun i => N i+D i*(W i+N i+1)) (fun i => D i*Z i) := by
  let K := bank.comap (Prod.fst : ι × JointSelector.Line → ι)
  let src (t : ι × JointSelector.Line) := (head t.1,Tape.tab (N t.1) t.2)
  let b := antimix mode K (s := p hdr (ary cl)) src
  let n (t : ι × JointSelector.Line) := D t.1
  have E : b.FreeReads (antimix mode bank head) Prod.fst := ⟨Can.first,Small.self _⟩
  have hn : b.FreeWord n := hd.transfer E
  let v (t : ι × JointSelector.Line) (j : Nat) : (ary cl).Cell :=
    Tape.tab (N t.1) ((S (F t.1) j) t.2)
  have start : Able mode K (p hdr (ary cl)) (ary cl) src (fun t => v t 0)
      (fun t => N t.1) (fun _ => 0) := by
    simp only [v,Venue.start]
    exact zero_paid (mode := mode) (cl := cl) (head := head) (hdr := hdr) (bank := bank) hw
  let idx (d : During n) : During D := ⟨d.i.1,d.j,d.hj⟩
  let T := p (p hdr (ary cl)) (p w (ary cl))
  let y (d : During n) := (src d.i,d.j,v d.i d.j)
  have body : Able mode (K.comap (During.i (n := n))) T (ary cl) y
      (fun d => v d.i (d.j+1)) (fun d => W d.i.1+N d.i.1) (fun d => Z d.i.1) := by
    have a:=PathPaid.runAt (s:=T) (input:=y) (x:=fun d=>d.i.2) h idx
      (Can.first.fst.pair Can.second.fst) Can.first.snd
    have g:=((Able.of_can (W:=fun _=>0) Can.second.snd).fork a).comp
      (Able.of_can (PathPaid.collapse (hw.reindex (fun d:During n=>d.i.1))))
    refine (g.cong (fun _=>rfl) (fun d=>?_)).mono (fun _=>by simp [idx]) (fun _=>by simp [idx])
    simp only [v,idx,Venue.next,Op.add_apply]
    apply congrArg (Tape.tab _);funext i;simp [one_mul]
  have full := Able.loop (v := v) (Wb := fun i _ => W i.1+N i.1) (Zb := fun i _ => Z i.1)
    (Able.of_can hn.toMoves) start body hn.small
  refine full.mono (fun i => ?_) (fun i => ?_) <;>
    simp only [Bill.constant,n]
  · rw [mul_succ];omega
  omega

end
end Pro8.Label
end
section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty
open Venue hiding start
variable [σ:Venue]
namespace Pro8.Label
open JointSelector ListCode64 CodedWalsh
noncomputable section
universe u
variable {ι : Type u} {mode : Bool} {b : Bench mode ι}
  {K X Y B A R : ι → Nat}

theorem test_equal (hx : b.FreeWord X) (hy : b.FreeWord Y) :
    b.Now sc (fun i => if X i=Y i then 1 else 0) := by
  have t := (hx.sub hy).add (hy.sub hx)
  exact (t.toMoves.branch Can.one Can.zero).congr fun i => by
    by_cases h : X i=Y i
    · simp [h]
    · rw [ite_eq_right h,ite_eq_right (by omega)]

end
end Pro8.Label

end
open OAI.PowerSaving.RAM Venue
open OAI.PowerSaving hiding Line
namespace Pro8.Label.Scheme
open JointSelector ListCode64 CodedWalsh JordanProduct
set_option maxHeartbeats 1200000
variable [F:Venue] 
def steer (A B:Op):=B-(2:F.K)⁻¹ • Path.iter A 2 B
theorem steerS (A:Op)(f:Nat→Op)(n:Nat):steer A (S f n)=S (fun j=>steer A (f j)) n:=by
 have P (g:Nat→Op):Path.ad A (S g n)=S (fun j=>Path.ad A (g j)) n:=Path.jaw_sum ..
 change S f n - (2:F.K)⁻¹ • Path.ad A (Path.ad A (S f n))=_
 rw [P,P,←Op.sum_smul,←S_sub];rfl
end Pro8.Label.Scheme
end

section
open Nat (div_le_self div_lt_iff_lt_mul le_add_right le_mul_of_pos_left le_mul_of_pos_right
  le_of_add_left_le le_of_add_right_le le_of_eq le_of_lt le_refl le_trans lt_of_lt_of_le
  lt_succ_of_lt lt_succ_self mod_lt mul_le_mul mul_le_mul_left mul_le_mul_right mul_succ ne_of_gt
  pow_le_pow_right sub_le succ_mul testBit_xor two_mul two_pow_pos zero_le)
section
open OAI.PowerSaving.RAM.SumRing
noncomputable section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty
open Venue hiding cat start
variable [σ:Venue]
universe u
namespace Pro8
open JointSelector Bare Shear

section
namespace Label.Motion
open JordanWigner (generator)
open WeightedAdjacency (signed)
open WeightedAdjacency renaming flip → tog
section
variable {m n j a l e r : Nat} {W:Nat→Nat→Nat}
def exchange (a l:Nat)(W:Nat→Nat→Nat)(j x:Nat):=
  x ^^^ W (field a l x) j

def castWire (m n a l:Nat)(W:Nat→Nat→Nat)(x:Nat):=
  x ^^^ pulse (W (field a l x)) (field n m x) n

theorem bend_all (bound:∀y,y<2^a→∀i,i<n→W y i<2^l)
    (low:l+a≤e)(hj:j<n)(V:Line):
    let B:=pull (castWire (e+r) n a l W)
    B*slabTag e r n j V*B=slabTag e r n j V*pull (exchange a l W j):=by
  let m:=e+r
  let B:=pull (castWire m n a l W)
  have keep (c x:Nat)(h:l≤c):castWire m n a l W x/2^c=x/2^c:=by
    rw [castWire,Nat.xor_div_two_pow,Nat.div_eq_of_lt
      (lt_of_lt_of_le (Hinge.combL (bound _ (field_lt ..)) _) (pow_le_pow_right (by decide) h)),Nat.xor_zero]
  have em:l+a≤m:=low.via (le_add_right ..)
  dsimp only
  rw [slabTag,S_lmul,S_mul,S_mul]
  refine S_congr fun k _=>?_
  rw [Op.mul_smul,Op.smul_mul,Op.smul_mul]
  apply congrArg (V k • ·)
  refine Op.point fun x t=>?_
  change generator e (r+j) (generator e (r+n+k) (fun i=>x (castWire m n a l W i)))
    (castWire m n a l W t) =
    generator e (r+j) (generator e (r+n+k) (fun i=>x (exchange a l W j i))) t
  simp only [JordanWigner.apply,JordanWigner.shift,keep _ _ (by omega:l≤e)]
  congr 4
  have fl (x:Nat):field a l (tog x (m+j))=field a l x:=by rw [as_update,low_field a em]
  have stay (d c:Nat)(h:l≤c):field d c (castWire m n a l W t)=field d c t:=by
    rw [field,keep c t h,field]
  rw [←Nat.add_assoc e r j,←Nat.add_assoc e (r+n) k,←Nat.add_assoc e r n,
    show e+r=m from rfl,as_update _ (m+n),as_update _ (m+n),castWire,
    low_field a (em.via (le_add_right m n)),low_field n (le_refl _),
    change hj,fl,stay _ l (le_refl _),stay _ m (by omega),toggle,ite_eq_left hj,
    exchange,low_field a (em.via (le_add_right m n)),fl,castWire]
  unfold WeightedAdjacency.flip update
  generalize pulse _ _ _ = y
  rw [show t ^^^ y ^^^ 2^(m+j) ^^^ (2^k*2^(m+n)) ^^^ (y ^^^ W (field a l t) j) =
    t ^^^ 2^(m+j) ^^^ (2^k*2^(m+n)) ^^^ W (field a l t) j ^^^ (y ^^^ y) from by ac_rfl]
  simp

end
variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.Cell} {K N F M D L : ι → Nat}

structure LiveWire (b:Bench mode ι)(K N D L:ι→Nat)(W:ι→Nat→Nat→Nat):Prop where
  fits:∀i y,y<2^D i→∀j,j<N i→W i y j<2^L i
  read:∀{κ:Type u}{q:Bench mode κ}{φ:κ→ι}{y j:κ→Nat},
    q.FreeReads b φ→q.FreeWord y→q.FreeWord j→(∀x,y x<2^D (φ x))→(∀x,j x<N (φ x))→
    q.FreeWord fun x=>W (φ x) (y x) (j x)

theorem cast_paid {W:ι→Nat→Nat→Nat} (g:Shear.Ready (antimix mode bank head) K F)
    (hm:(antimix mode bank head).FreeWord M)(hn:(antimix mode bank head).FreeWord N)
    (hd:(antimix mode bank head).FreeWord D)(hl:(antimix mode bank head).FreeWord L)
    (fit:∀i,M i+N i≤K i)(lo:∀i,L i+D i≤M i)
    (space:∀i,D i+N i≤K i/2)(live:LiveWire (antimix mode bank head) K N D L W):
    PathPaid.Page mode cl bank (hdr:=hdr) head (fun i=>2^K i)
      (fun i=>pull (castWire (M i) (N i) (D i) (L i) (W i))) (fun i=>2^K i) (fun i=>2^K i) 0:=by
  obtain ⟨R,ix⟩:=g.walk
  have sz (i:ι):N i≤K i:=by have:=fit i;omega
  have b (i:ι)(y:Nat)(l:y<2^D i)(j:Nat)(a:j<N i):W i y j<2^K i:=
    lt_of_lt_of_le (live.fits i y l j a) (pow_le_pow_right (by decide) (by have:=lo i;have:=fit i;omega))
  have data:=(g.link R).read (hd.transfer R) (hl.transfer R)
    (fun t=>by have:=lo t.i;have:=fit t.i;omega) (fun t=>by have:=lo t.i;have:=fit t.i;omega) ix
  refine triplePage g.hw ?_ fun e=>flip (g.link e) (fun i _ _=>Hinge.combL (b i _ (field_lt ..)) _)
  refine keyed (τ:=w) (y:=fun i=>field (D i) (L i)) g hm hn hd (fun i=>le_of_add_right_le (fit i))
    space (fun i s y=>pulse (W i y) s (N i)) ?_ data (fun _ _ _=>field_lt ..)
  intro κ d φ S Y E hs hy _ l
  let V i:=W (φ i) (Y i)
  let A:=FreeReads.scan d (fun i=>N (φ i))
  have ht:=hn.transfer E
  exact (g.link E).comb (W:=V) ht hs (fun i=>sz (φ i)) (fun i=>b _ _ (l i))
    ((live.read (A.next E) (hy.transfer A) (scanIndex ht) (fun t=>l t.i) (fun t=>t.hj)).toMoves.toPoly _)

end Label.Motion

namespace Label
open Motion Slab
open Pro9.B10.Sparse (shift_read)
structure Rack where
 n:Nat
 b:Nat
 m:Nat
structure Pin where
 x:Nat
 y:Nat
 p:Nat
 off:Nat
namespace Rack
variable (c:Rack)
def block:=2*c.b*c.m
def span:=c.block+c.b*c.m
def cap:=c.n+c.span
def atP (p:Nat):=c.n+2*c.b*p
def atF (p:Nat):=c.n+c.block+c.b*p
def safe (z:Pin):Prop:=z.x+c.b≤c.n ∧ z.y+c.b≤c.n ∧ z.p<c.m
def row (z:Pin)(u:Nat):=if z.off=0 then
   field c.b (2*c.b*z.p+c.b) u*2^z.y ^^^ field c.b (c.block+c.b*z.p) u*2^z.x
 else 0
def raw (z:Pin):=pull (fun t=>t ^^^ c.row z (field c.span c.n t))
def tile (p:Nat):=Bare.K c.b (c.atP p)
def base:=S c.tile c.m
def light (z:Pin)(u v t:Nat):=
   chi c.b (field c.b z.x t) (field c.b u t ^^^ field c.b v t)
def shift (z:Pin)(u v t:Nat):=
   update u (field c.b z.y t) (update v (field c.b z.y t) t)
def dir (z:Pin)(u v:Nat):=
   Bare.box c.n 0 (ChargedChart.diag (c.light z u v)*pull (c.shift z u v))
def placed (z:Pin):=c.tile z.p*c.raw z*c.tile z.p
variable {c} {z:Pin}{p q a v:Nat}
section
omit σ
theorem first (l:p<c.m):c.atP p+2*c.b≤c.n+c.block:=by
  unfold atP block;rw [Nat.add_assoc,←mul_succ];exact Nat.add_le_add_left (mul_le_mul_left _ l) _
theorem last (l:p<c.m):c.atF p+c.b≤c.cap:=by
  unfold atF cap span block;rw [Nat.add_assoc,←mul_succ,←Nat.add_assoc c.n];exact Nat.add_le_add_left (mul_le_mul_left _ l) _
theorem rowL (h:c.safe z)(u:Nat):c.row z u<2^c.n:=by
  unfold row;split
  · exact Nat.xor_lt_two_pow (mask_below (field_lt ..) h.2.1) (mask_below (field_lt ..) h.1)
  exact two_pow_pos _
theorem unfoldX (h:c.safe z)(e:z.off=0)(t:Nat):
 t ^^^ c.row z (field c.span c.n t)=
 update z.y (field c.b (c.atP z.p+c.b) t) (update z.x (field c.b (c.atF z.p) t) t):=by
  have u:=mul_le_mul_left (2*c.b) h.2.2
  rw [mul_succ] at u
  have d:=mul_le_mul_left c.b h.2.2;rw [mul_succ] at d
  rw [row,ite_eq_left e,Shear.nest (by unfold span block;omega),Shear.nest (by unfold span block;omega)]
  unfold atP atF update
  simp only [Nat.add_assoc]
  ac_rfl
end
theorem readX (h:c.safe z)(e:z.off=0)(x:Line)(t:Nat):
 H c.n 0 (c.raw z x) t=chi c.b (field c.b z.x t) (field c.b (c.atF z.p) t)*
  (chi c.b (field c.b z.y t) (field c.b (c.atP z.p+c.b) t)*H c.n 0 x t):=by
  let v:=field c.b (c.atF z.p) t
  let u:=field c.b (c.atP z.p+c.b) t
  have a:H c.n 0 (c.raw z x) t=H c.n 0 (Bare.shift z.x v (Bare.shift z.y u x)) t:=by
    rw [H_delta,H_delta]
    refine S_congr fun y l=>?_
    change _ * x (_ ^^^ c.row z (field c.span c.n _))=_
    rw [unfoldX h e,change_other l (Or.inl (by unfold atP;omega)),change_other l (Or.inl (by unfold atF;omega))]
    rfl
  rw [a,shift_read (f:=c.b) (u:=v) (field_lt ..) h.1,shift_read (f:=c.b) (u:=u) (field_lt ..) h.2.1]
variable [Venue.Char0]
theorem readDir (c:Rack)(z:Pin)(u v:Nat)(x:Line)(t:Nat):
 H c.n 0 (c.dir z u v x) t=c.light z u v t*H c.n 0 x (c.shift z u v t):=by
  have a (X:Line):H c.n 0 (H c.n 0 X) t=(2:σ.K)^c.n*X t:=by
    change (H c.n 0*H c.n 0) X t=_
    rw [H_square];rfl
  rw [dir,Bare.box,Op.smul_apply,Op.map_smul,Pi.smul_apply,Op.mul_apply,Op.mul_apply,a,←mul_assoc,
    inv_mul_cancel (Pro9.B10.Sparse.square_nz _),one_mul];rfl

omit [Venue.Char0] in
theorem quiet (c:Rack)(h:z.off≠0):c.raw z=1:=by
  refine Op.point fun x t=>?_
  change x (t ^^^ c.row z _)=x t
  rw [row,ite_eq_right h,Nat.xor_zero]
theorem fired (h:c.safe z)(e:z.off=0)(x:Line)(t:Nat):
 H c.n 0 (c.placed z x) t=chi c.b (field c.b z.x t) (field c.b (c.atF z.p) t)*
  (chi c.b (field c.b z.y t) (field c.b (c.atP z.p+c.b) t)*
   H c.n 0 x (update (c.atP z.p) (field c.b z.y t) t)):=by
  let A:=Bare.K c.b (c.atP z.p)
  let y:=H c.n 0 (A x)
  have l:c.n≤c.atP z.p:=le_add_right ..
  have j:A y=H c.n 0 x:=by
    rw [show y=A (H c.n 0 x) from Scheme.HK l _,←Op.mul_apply,
      show A*A=1 from Bare.K_square ..];rfl
  have q:=first h.2.2
  have w:c.n+c.block≤c.atF z.p:=le_add_right ..
  have:=h.1;have:=h.2.1
  let d:=field c.b z.y t
  rw [placed,tile,Op.mul_apply,Op.mul_apply,Scheme.HK l,←j]
  unfold A
  rw [Bare.K_apply]
  conv => rhs;rw [Bare.K_apply,←xor_sum (show d<2^c.b from field_lt ..)]
  simp only [S_lmul]
  refine S_congr fun u a=>S_congr fun v b=>?_
  rw [readX h e,low_field _ (by omega:z.x+c.b≤c.atP z.p+c.b),low_field _ (h.1.via l),
      low_field _ (by omega:z.y+c.b≤c.atP z.p+c.b),low_field _ (h.2.1.via l),
      change_other b (by omega),change_other a (by omega),change_here b,change_other a (by omega),
      chi_xor,chi_swap _ (u^^^d),chi_xor,chi_swap _ v u,chi_swap _ v d,change_join]
  simp only [y,A,d,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  ac_rfl
omit σ [Venue.Char0] in
theorem disjoint (e:q≠p)(b n:Nat):
 n+b*p+b≤n+b*q ∨ n+b*q+b≤n+b*p:=by
  simp only [Nat.add_assoc,←mul_succ]
  exact (Nat.lt_or_gt_of_ne (Ne.symm e)).imp (fun h=>Nat.add_le_add_left (mul_le_mul_left _ h) _)
    (fun h=>Nat.add_le_add_left (mul_le_mul_left _ h) _)
omit [Venue.Char0] in
theorem other (h:c.safe z)(l:p<c.m)(r:p≠z.p):Commute (c.tile p) (c.raw z):=by
  by_cases e:z.off=0
  · unfold Commute
    refine Op.point fun x t=>?_
    let A:=c.atP p
    have first0:=first l
    have b:=disjoint r (2*c.b) c.n
    have f:c.n+c.block≤c.atF z.p:=le_add_right ..
    change Bare.K c.b (c.atP p) (fun u=>x (u ^^^ c.row z (field c.span c.n u))) t=
      Bare.K c.b (c.atP p) x (t ^^^ c.row z _)
    rw [Bare.K_apply,Bare.K_apply]
    apply congrArg
    refine S_congr fun y hy=>S_congr fun u hu=>?_
    change c.atP z.p+2*c.b≤c.atP p ∨ c.atP p+2*c.b≤c.atP z.p at b
    rw [unfoldX h e,unfoldX h e,
      change_other hu (by omega),change_other hy (by omega),
      change_other hu (by omega),change_other hy (by omega)]
    simp only [update,Nat.xor_assoc];ac_rfl
  unfold Commute;rw [quiet c e,mul_one,one_mul]
def start (c:Rack)(e r n:Nat)(f:Nat→Pin)(z:Gains):=
  poles e r n z (fun i=>c.raw (f i))
def whorl (c:Rack)(X:Op):=Scheme.steer c.base X
omit [Venue.Char0] in
theorem gather (c:Rack) (X:Nat→Op)(n:Nat):
 c.whorl (S X n)=S (fun j=>c.whorl (X j)) n:=by
  exact Scheme.steerS ..
theorem focus {e r n:Nat}{f:Nat→Pin}(h:∀i,i<n→c.safe (f i))(l:c.cap≤e)(z:Gains):
 c.whorl (c.start e r n f z)=poles e r n z (fun i=>c.placed (f i)):=by
  let T i:=slabTag e r n i (z i)
  let D i:=T i*c.raw (f i)
  have H {j:Nat}(u:j<c.m)(i:Nat):Commute (c.tile j) (T i):=by
    have k:=first u
    exact (below_K (k.via ((show c.n+c.block≤c.cap by unfold cap span;omega).via l))).slab ..
  have X:=Path.pencil c.m c.tile n D (fun i=>(f i).p) (fun i g=>(h i g).2.2)
    (fun _ _=>K_square ..) (fun _ _ _ _ _=>K_commute ..) (fun j b i a ne=>
      (H b i).mul_right (other (h i a) b ne))
  refine X.trans (S_congr fun i a=>?_)
  unfold D placed
  rw [←mul_assoc (c.tile _),(H (h i a).2.2 i).eq,mul_assoc (T i),mul_assoc (T i)]
end Rack

variable {ι κ:Type u}{mode:Bool}{K N:ι→Nat}{b:Bench mode ι}{C:ι→Rack}{Z:ι→Nat→Pin}
structure Rig (b:Bench mode ι)(K:ι→Nat)(C:ι→Rack):Prop where
  kit:Shear.Ready b K (fun i=>(C i).b)
  n:b.FreeWord fun i=>(C i).n
  m:b.FreeWord fun i=>(C i).m
  count:∀i,(C i).m≤K i
  room:∀i,(C i).cap≤K i
  half:∀i,(C i).block≤K i/2

def Pins (b:Bench mode ι)(N:ι→Nat)(Z:ι→Nat→Pin):Prop:=
  ∀{κ:Type u}{q:Bench mode κ}{φ:κ→ι}{j:κ→Nat},q.FreeReads b φ→q.FreeWord j→(∀i,j i<N (φ i))→
  q.FreeWord (fun i=>(Z (φ i) (j i)).x) ∧ q.FreeWord (fun i=>(Z (φ i) (j i)).y) ∧
  q.FreeWord (fun i=>(Z (φ i) (j i)).p) ∧ q.FreeWord (fun i=>(Z (φ i) (j i)).off)

namespace Rig
variable (g:Rig b K C)
include g
theorem lift {q:Bench mode κ}{φ:κ→ι}(e:q.FreeReads b φ):
 Rig q (fun i=>K (φ i)) (fun i=>C (φ i)):=
  ⟨g.kit.link e,g.n.transfer e,g.m.transfer e,fun _=>g.count _,fun _=>g.room _,fun _=>g.half _⟩
theorem block:b.FreeWord (fun i=>(C i).block):=((WordIn.wc 2).mul g.kit.f).mul g.m
theorem span:b.FreeWord (fun i=>(C i).span):=g.block.add (g.kit.f.mul g.m)
theorem cap:b.FreeWord (fun i=>(C i).cap):=g.n.add g.span
theorem wire (p:Pins b N Z)(h:∀i j,j<N i→(C i).safe (Z i j)):
 LiveWire b K N (fun i=>(C i).span) (fun i=>(C i).n) (fun i y j=>(C i).row (Z i j) y):=by
  refine ⟨fun i _ _ j l=>Rack.rowL (h i j l) _,?_⟩
  intro κ d φ y j E w t _ a
  obtain ⟨X,Y,i,u⟩:=p E t a
  let q:=g.lift E
  have l (v:κ):=(h (φ v) (j v) (a v))
  have r (v:κ):=(g.room (φ v))
  have L (v:κ):=Rack.first (l v).2.2
  have F (v:κ):(C (φ v)).b≤K (φ v):=by have:=q.kit.fit v;omega
  have A (v:κ):=(l v).1
  have B (v:κ):=(l v).2.1
  have m (v:κ):(C (φ v)).n≤K (φ v):=(le_add_right ..).via (r v)
  have P:=((WordIn.wc 2).mul q.kit.f).mul i
  have R:=q.kit.read q.kit.f (P.add q.kit.f) F (fun v=>by
    have:=L v;have:=g.half (φ v);unfold Rack.atP at *;omega) w
  have S:=q.kit.read q.kit.f (q.block.add (q.kit.f.mul i)) F (fun v=>by
    have:=Rack.last (l v).2.2;have:=r v;unfold Rack.atF at *;omega) w
  have R':=R.mul (q.kit.tools.power Y fun v=>le_of_add_right_le ((B v).via (m v)))
  have S':=S.mul (q.kit.tools.power X fun v=>le_of_add_right_le ((A v).via (m v)))
  exact u.branch (q.kit.xor R' S' (fun v=>mask_below (field_lt ..) ((B v).via (m v)))
    (fun v=>mask_below (field_lt ..) ((A v).via (m v)))) (.wc 0)

end Rig
end Label
end

section
namespace Label
open Path
theorem ad_r {x y:Op}(h:Commute x y)(z:Op):ad x (z*y)=ad x z*y:=by
  rw [ad,ad,Op.sub_mul,mul_assoc z y,←h.eq,mul_assoc x,mul_assoc z]
theorem ad_l {x y:Op}(h:Commute x y)(z:Op):ad x (y*z)=y*ad x z:=by
  rw [ad,ad,Op.mul_sub,←mul_assoc,h.eq,mul_assoc y,mul_assoc y]
structure Shuttle (m:Nat) where
  swap:Nat→Op
namespace Shuttle
def mix (p q:Nat):σ.K:=if q=p then 0 else ((Nat.cast q:σ.K)-Nat.cast p)⁻¹
variable {m:Nat}(s:Shuttle m)
def bank:=S s.swap m
def wave (p:Nat):=S (fun q=>mix p q • s.swap q) m
def bridge (p:Nat):=s.swap p*s.wave p
def weighted (p:Nat):=(Nat.cast p:σ.K) • s.bridge p
def couple (x y:Op):=x+(s.bank*ad x s.bank-(ad y (S s.bridge m)-ad x (S s.weighted m)))
theorem linear (x y:Nat→Op)(n:Nat):
 s.couple (S x n) (S y n)=S (fun i=>s.couple (x i) (y i)) n:=by
  unfold couple ad
  rw [S_mul x,S_lmul _ x,←S_sub,S_lmul,S_mul y,S_lmul _ y,←S_sub,S_mul x,S_lmul _ x,←S_sub,←S_sub,←S_sub,←S_add]
variable {X:Op}{t p:Nat}
theorem project (l:t<m)(out:∀q<m,t≠q→Commute X (s.swap q))(p:Nat):
 ad X (s.wave p)=mix p t • ad X (s.swap t):=by
  change jaw X X _=_
  rw [wave,jaw_sum,S_pick (k:=t) l,jaw_smul]
  · rfl
  intro j hj h
  rw [jaw_smul,jaw,(out j hj (Ne.symm h)).eq,diagonal]
  exact Op.point fun _ _=>mul_zero _
theorem singled (l:t<m)(out:∀q<m,t≠q→Commute X (s.swap q)):
 ad X s.bank=ad X (s.swap t):=by
  change jaw X X _=_
  rw [bank,jaw_sum,S_pick (k:=t) l]
  · rfl
  intro j hj h
  rw [jaw,(out j hj (Ne.symm h)).eq,diagonal]

theorem extract [Venue.Char0] (l:t<m)
    (e:s.swap t*s.swap t=1)(out:∀q<m,t≠q→Commute X (s.swap q)):
 s.couple X ((Nat.cast t:σ.K) • X)=s.swap t*X*s.swap t:=by
  have adj (u v:σ.K)(D:Op):ad (u • X) D-ad X (v • D)=(u-v) • ad X D:=by
    have k:ad (u • X) D=u • ad X D:=by
      rw [ad,Op.smul_mul,Op.mul_smul,ad];exact Op.point fun _ _=>(mminus ..).symm
    rw [k,show ad X (v • D)=v • ad X D from jaw_smul X X v D]
    refine Op.point fun f i=>?_
    change u*(ad X D f i)-v*(ad X D f i)=(u-v)*(ad X D f i)
    rw [sub_eq_add_neg u v,right_distrib,neg_mul,sub_eq_add_neg]
  have asSum (A:Op)(z:Nat→Op):ad A (S z m)=S (fun p=>ad A (z p)) m:=jaw_sum _ _ _ _
  rw [couple,s.singled l out,asSum,asSum,bank,S_mul,←S_sub,←S_sub,S_pick (k:=t) l]
  · rw [weighted,adj,diagonal,Op.zero_smul,sub_eq_add_neg _ 0,←zero_sub,diagonal,add_zero,
        ad,Op.mul_sub,←mul_assoc,←mul_assoc,e,one_mul,add_comm,minus_plus]
  intro p r h
  have nz:(Nat.cast t:σ.K)-Nat.cast p≠0:=fun g=>h (cast_inj.mp (subnull g)).symm
  rw [weighted,adj,bridge,ad_l (out p r h.symm),s.project l out,mix,ite_eq_right h.symm,
    Op.mul_smul,←Op.smul_mul_smul,mul_inv_cancel nz,Op.smul_one,diagonal]

open MixedLifts PathPaid
variable {ι:Type u}{mode:Bool}{cl:Paint}{r:Port}{bank:Bank r ι}{hdr:Ty}{head:ι→hdr.Cell}
 {N M P W F Y L:ι→Nat}{f g:ι→Op}{C:∀i,Shuttle (M i)}
theorem mix_paid [Venue.Char0] {b:Bench mode ι} (a:b.FreeWord P)(q:b.FreeWord M)
    (p:∀i,P i≤N i)(h:∀i,M i≤N i):b.Moves N sc fun i=>mix (P i) (M i):=by
  have r:=((q.sub a).add (a.sub q)).toMoves
  have d:=(q.numeralM.mono h).sub (a.numeralM.mono p)
  refine Can.testz (r.anyCost (V:=N)) (Can.zero.congr ?_) ?_
  · intro i
    have x:M i.val=P i.val:=by have:=i.2;omega
    exact (ite_eq_left x).symm
  have l (i:{i // M i-P i+(P i-M i)≠0}):M i.val≠P i.val:=by have:=i.2;omega
  exact ((d.reindex Subtype.val).inv fun i v=>l i (cast_inj.mp (subnull v))).congr fun i=>(ite_eq_right (l i)).symm

abbrev Series (mode:Bool)(cl:Paint)(bank:Bank r ι){hdr:Ty}(head:ι→hdr.Cell)
    (N M:ι→Nat)(U:ι→Nat→Op)(W:ι→Nat):Prop:=
  Executes mode cl (bank.comap (During.i (n:=M))) (fun t=>N t.i)
    (hdr:=Ty.p hdr Ty.w) (fun t=>(head t.i,t.j)) (fun t=>U t.i t.j) (fun t=>W t.i) 0

def meter (n m:Nat):=13*(m*(m*n))
abbrev Aux (mode:Bool)(cl:Paint)(bank:Bank r ι){hdr:Ty}(head:ι→hdr.Cell)
    (N M:ι→Nat)(f:ι→Op):Prop:=
  Executes mode cl bank N head f (fun i=>meter (N i) (M i)) 0

theorem compileWave [Venue.Char0] (size:Small bank.B N)
    (m:(antimix mode bank head).FreeWord M)(h:∀i,M i≤N i)(p:∀i,0<M i)
    (E:Series mode cl bank head N M (fun i=>(C i).swap) (fun i=>N i)):
    Series mode cl bank head N M (fun i=>(C i).wave) (fun i=>6*(M i*N i)):=by
  let b:=bank.comap (During.i (n:=M))
  let Y (i:During M):=M i.i
  let H (i:During M):=(head i.i,i.j)
  let U (i:During Y):During M:=⟨i.i.i,i.j,i.hj⟩
  have sz:Small b.B (fun i=>N i.i):=size.reindex During.i
  have g:(antimix mode b (s:=Ty.p hdr Ty.w) H).FreeWord Y:=m.transfer (FreeReads.scan (antimix mode bank head) M)
  let z:=b.comap (During.i (n:=Y))
  have V:Executes mode cl z (hdr:=Ty.p hdr Ty.w) (fun i=>N i.i.i) (fun i=>(head i.i.i,i.j))
      (fun i=>(C i.i.i).swap i.j) (fun i=>N i.i.i) 0:=
    Able.reindex E (fun i:During Y × JointSelector.Line=>(U i.1,i.2))
  have B:=V.header (hdr:=Ty.p (Ty.p hdr Ty.w) Ty.w) (head:=fun i=>(H i.i,i.j))
    (U:=fun _=>0) (Can.first.fst.pair Can.second)
  have x:=scanIndex m
  have w:=mix_paid (x.transfer (FreeReads.scan ((antimix mode bank head).scan M) Y)) (scanIndex g)
    (N:=fun i=>N i.i.i) (fun i=>(le_of_lt i.i.hj).via (h _)) (fun i=>(le_of_lt i.hj).via (h _))
  have a:=scale (sz.reindex During.i) B w
  have u:=dynamic_sum (F:=fun i j=>mix i.j j • (C i.i).swap j) (N:=fun i=>N i.i)
    (W:=fun i=>0+N i.i+N i.i+N i.i) (Z:=0) sz g a
  refine u.mono ?_ (fun _=>by simp)
  rintro ⟨i,_⟩
  have r:=le_mul_of_pos_left (N i.i) (p i.i)
  have q:=h i.i
  dsimp only [Y]
  rw [Nat.zero_add,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_one]
  omega

theorem compile [Venue.Char0] (size:Small bank.B N)
    (m:(antimix mode bank head).FreeWord M)(h:∀i,M i≤N i)(p:∀i,0<M i)
    (E:Series mode cl bank head N M (fun i=>(C i).swap) (fun i=>N i)):
   Aux mode cl bank head N M (fun i=>(C i).bank) ∧
   Aux mode cl bank head N M (fun i=>S (C i).bridge (M i)) ∧
   Aux mode cl bank head N M (fun i=>S (C i).weighted (M i)):=by
  have finish {D:ι→Nat→Op}
      (a:Series mode cl bank head N M D (fun i=>10*(M i*N i))):
      Aux mode cl bank head N M (fun i=>S (D i) (M i)):=by
    refine (dynamic_sum (F:=D) (W:=fun i=>10*(M i*N i)) (Z:=0) size m a).mono ?_ (fun _=>by simp)
    rintro ⟨i,_⟩
    have r:=le_mul_of_pos_left (N i) (p i)
    have s:=le_mul_of_pos_left (M i*N i) (p i)
    have q:=h i
    dsimp only [meter]
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm (M i) 10,Nat.mul_one]
    omega
  have sz:=size.reindex (During.i (n:=M))
  have V:=compileWave (C:=C) size m h p E
  have J:=Bare.chain E V
  have k:=(FreeWord.numeralM (scanIndex m)).mono (W':=fun i=>N i.i) (fun i=>(le_of_lt i.hj).via (h _))
  have D:=scale sz J k
  refine ⟨finish (D:=fun i=>(C i).swap) ?_,finish (D:=fun i=>(C i).bridge) ?_,
    finish (D:=fun i=>(C i).weighted) ?_⟩
  · exact E.mono (fun i=>by have:=le_mul_of_pos_left (N i.1.i) (p i.1.i);dsimp only;omega) (fun _=>le_refl _)
  · exact J.mono (fun i=>by have:=le_mul_of_pos_left (N i.1.i) (p i.1.i);dsimp only;omega) (fun _=>by simp)
  · exact D.mono (fun i=>by have:=le_mul_of_pos_left (N i.1.i) (p i.1.i);dsimp only;omega) (fun _=>by simp)

theorem group (x y:Op):
  s.bank*x*s.bank+x*(1+S s.weighted m)-(s.bank*s.bank+S s.weighted m)*x-ad y (S s.bridge m)
  =s.couple x y:=by
  have f (x u v z:Op):(z+(x+u))-v=x+(z-(v-u)):=by
    rw [sub_eq_add_neg z,oppminus,sub_eq_add_neg,←add_assoc z x u,add_comm z x,
      add_assoc x,add_assoc x,add_assoc z,sub_eq_add_neg u]
  rw [left_distrib x,mul_one,right_distrib _ _ x,spread,mul_assoc s.bank x,mul_assoc s.bank s.bank,
    ←Op.mul_sub,sub_eq_add_neg (x+_),add_assoc x,←sub_eq_add_neg,f]
  rfl
theorem couple_paid [Venue.Char0] (size:Small bank.B N)
    (m:(antimix mode bank head).FreeWord M)(h:∀i,M i≤N i)(p:∀i,0<M i)
    (E:Series mode cl bank head N M (fun i=>(C i).swap) (fun i=>N i))
    (x:Executes mode cl bank N head f W F)(y:Executes mode cl bank N head g W F):
   Executes mode cl bank N head (fun i=>(C i).couple (f i) (g i))
     (fun i=>5*W i+8*meter (N i) (M i)+8*N i) (fun i=>5*F i):=by
  obtain ⟨l,b,a⟩:=compile (C:=C) size m h p E
  have I:Executes mode cl bank N head (fun _=>1) 0 0:=Able.of_can Can.second
  have k:=plus size (Bare.chain (Bare.chain l x) l) (Bare.chain x (plus size I a))
  have w:=Bare.chain (plus size (Bare.chain l l) a) x
  have z:=PathPaid.diff size (Bare.chain y b) (Bare.chain b y)
  have val:=PathPaid.diff size (PathPaid.diff size k w) z
  have r i:=(C i).group (f i) (g i)
  rw [←funext r]
  exact val.mono (fun i=>by dsimp only;have z:(0:ι→Nat) i.1=0:=rfl;omega) (fun i=>by dsimp only;have z:(0:ι→Nat) i.1=0:=rfl;omega)
end Shuttle
end Label
end

section
namespace Label

open Slab
structure Dock (R:Rack) (w:Nat) where
  x:Nat→Nat
  y:Nat→Nat
  h:∀p,p<R.m→R.cap≤x p ∧ R.cap≤y p ∧ x p+R.b≤w ∧ y p+R.b≤w ∧
       (x p+R.b≤y p ∨ y p+R.b≤x p)
namespace Dock
open Nat (xor_lt_two_pow xor_assoc xor_comm xor_self xor_zero)
variable {R:Rack}{w p q n:Nat}{z:Pin}(D:Dock R w)
def a (p t:Nat):=field R.b (R.atP p) t ^^^ field R.b (D.x p) t
def b (p t:Nat):=field R.b (R.atF p) t ^^^ (field R.b (D.x p) t ^^^ field R.b (D.y p) t)
def turn (p t:Nat):=update (R.atP p) (D.a p t)
 (update (R.atF p) (D.b p t) (update (D.x p) (D.a p t) (update (D.y p) (D.a p t^^^D.b p t) t)))
def μ (p t:Nat):=chi R.b (D.a p t) (field R.b (R.atP p+R.b) t)
def E (p:Nat):=ChargedChart.diag (D.μ p)*pull (D.turn p)
def showAt (p:Nat) (z:Pin):=if z.off=0 then R.dir z (D.x p) (D.y p) else 1

section
omit σ
theorem aL (p t:Nat):D.a p t<2^R.b:=xor_lt_two_pow (field_lt ..) (field_lt ..)
theorem bL (p t:Nat):D.b p t<2^R.b:=xor_lt_two_pow (field_lt ..) (xor_lt_two_pow (field_lt ..) (field_lt ..))
theorem geo (l:p<R.m):R.n≤R.atP p ∧ R.atP p+2*R.b≤R.atF p ∧ R.atF p+R.b≤R.cap ∧
 R.cap≤D.x p ∧ R.cap≤D.y p ∧ D.x p+R.b≤w ∧ D.y p+R.b≤w ∧
 (D.x p+R.b≤D.y p ∨ D.y p+R.b≤D.x p):=
 ⟨le_add_right ..,(Rack.first l).via (le_add_right ..),by have:=Rack.last l;omega,D.h p l⟩
private theorem selfX (a b:Nat) : a ^^^ (a ^^^ b) = b := by rw [←xor_assoc,xor_self,Nat.zero_xor]
private theorem flipX (a b c:Nat):a^^^(b^^^c)=b^^^(a^^^c):=by ac_rfl
theorem bits (l:p<R.m) (t:Nat):
 D.a p (D.turn p t)=D.a p t ∧ D.b p (D.turn p t)=D.b p t ∧
 field R.b (R.atP p+R.b) (D.turn p t)=field R.b (R.atP p+R.b) t ∧
 field R.b (R.atF p) (D.turn p t)=field R.b (D.x p) t^^^field R.b (D.y p) t:=by
 obtain ⟨_,g,u,v,s,_,_,q⟩:=D.geo l
 have i:=D.aL p t
 have j:=D.bL p t
 have k:=xor_lt_two_pow i j
 unfold a b
 simp (disch:=omega) only [turn,change_here i,change_here j,change_here k,change_other i,change_other j,change_other k]
 simp [a,b,xor_assoc,xor_comm,flipX,selfX]
end
theorem square (l:p<R.m):D.E p*D.E p=1:=by
 refine Op.point fun x t=>?_
 obtain ⟨h,j,k,_⟩:=D.bits l t
 change D.μ p t*(D.μ p (D.turn p t)*x (D.turn p (D.turn p t)))=x t
 have q:D.μ p (D.turn p t)=D.μ p t:=by rw [μ,h,k];rfl
 rw [q,←mul_assoc,show D.μ p t*D.μ p t=1 from chi_unit ..,one_mul]
 apply congrArg
 rw [turn,h,j]
 simp [turn,update,xor_comm,flipX,selfX]

theorem away {c d v:Nat}(l:p<R.m)
 (j:c+d≤R.atP p ∨ R.atP p+2*R.b≤c ∧ c+d≤R.atF p ∨ R.atF p+R.b≤c ∧ c+d≤R.cap ∨ w≤c)
 (h:v<2^d) (t:Nat):field d c (D.turn p t)=field d c t ∧
 D.turn p (update c v t)=update c v (D.turn p t) ∧ D.μ p (update c v t)=D.μ p t:=by
 obtain ⟨_,g,u,m,s,o,y,_⟩:=D.geo l
 have i:=D.aL p t;have k:=D.bL p t
 simp (disch:=omega) only [turn,change_other i,change_other k,change_other (xor_lt_two_pow i k)]
 simp (disch:=omega) only [μ,a,b,change_other h]
 simp only [update];ac_rfl
theorem below (l:p<R.m):Below w (D.E p):=by
 have T (n) (u:w≤n) (v t:Nat):=D.away l (Or.inr (Or.inr (Or.inr u))) (Nat.lt_two_pow_self (n:=v)) t
 refine (below_diag _ (fun n u v t=>(T n u v t).2.2)).mul
    (below_move (fun n u t=>?_) fun n u v t=>(T n u v t).2.1)
 obtain ⟨_,g,j,m,k,o,x,_⟩:=D.geo l
 have i:=D.aL p t;have h:=D.bL p t
 simp (disch:=omega) only [turn,change_high i,change_high h,change_high (xor_lt_two_pow i h)]
theorem thru (l:p<R.m) (x:Line) (t:Nat):
 H R.n 0 (D.E p x) t=D.μ p t*H R.n 0 x (D.turn p t):=by
 rw [H_delta,H_delta,S_lmul]
 refine S_congr fun v h=>?_
 obtain ⟨a,b,c⟩:=D.away l (Or.inl (by have:=(D.geo l).1;omega:0+R.n≤R.atP p)) h t
 rw [E,Op.mul_apply,ChargedChart.diag_apply,a,c]
 change _*(D.μ p t*x (D.turn p (update 0 v t)))=_
 rw [b];ac_rfl

theorem push (l:p<R.m){v:Nat}(u:v<2^R.b) (t:Nat):
 let r:=update (D.x p) v (update (D.y p) v t)
 D.turn p r=update (R.atP p) v (D.turn p t) ∧
 D.μ p r=D.μ p t*chi R.b v (field R.b (R.atP p+R.b) t):=by
 obtain ⟨_,g,i,m,k,_,_,j⟩:=D.geo l
 intro r
 have x:D.a p r=D.a p t^^^v:=by
   simp (disch:=omega) only [r,a,change_here u,change_other u,xor_assoc]
 have y:D.b p r=D.b p t:=by
   simp (disch:=omega) [r,b,change_here u,change_other u,xor_assoc,xor_comm,flipX,selfX]
 constructor
 · rw [turn,x,y,←change_join,←change_join,show D.a p t^^^v^^^D.b p t=(D.a p t^^^D.b p t)^^^v by ac_rfl,←change_join]
   simp [turn,r,update,xor_assoc,xor_comm,flipX,selfX]
 rw [μ,x,μ,chi_swap,chi_xor,chi_swap,chi_swap _ _ v]
 simp (disch:=omega) only [r,change_other u]

include σ in
theorem low (l:p<R.m){j:Nat}(a:j+R.b≤R.n) (t:Nat):
 field R.b j (D.turn p t)=field R.b j t:=
 (D.away l (Or.inl (a.via (D.geo l).1)) (two_pow_pos _) t).1
variable [Venue.Char0]
theorem send (l:p<R.m) (k:R.safe z) (r:z.p=p):D.E p*R.placed z=D.showAt p z*D.E p:=by
 subst p
 unfold showAt;split
 · rename_i h
   refine H_compare R.n fun x=>funext fun t=>?_
   obtain ⟨a,b⟩:=D.push l (field_lt R.b z.y t) t
   obtain ⟨_,_,d,y⟩:=D.bits l t
   rw [Op.mul_apply,D.thru l,Rack.fired k h,D.low l k.1,D.low l k.2.1,d,y,
     Op.mul_apply,R.readDir,D.thru l,Rack.light,Rack.shift,b,a]
   ac_rfl
 rw [Rack.placed,Rack.quiet R (by assumption),mul_one,Rack.tile,K_square,mul_one,one_mul]

theorem other (l:p<R.m) (k:R.safe z) (r:p≠z.p):Commute (D.E p) (R.placed z):=by
 by_cases h:z.off=0
 · refine H_compare R.n fun x=>funext fun t=>?_
   have a:=Rack.disjoint r (2*R.b) R.n
   have b:=Rack.disjoint r R.b (R.n+R.block)
   have i:=Rack.first l;have j:=Rack.first k.2.2
   have u:=Rack.last l;have w:=Rack.last k.2.2
   unfold Rack.atP at i j;unfold Rack.atF at u w
   obtain ⟨_,x',y⟩:=D.away l (c:=R.atP z.p) (d:=R.b)
    (by unfold Rack.atP Rack.atF;omega) (field_lt R.b z.y t) t
   have e:=(D.away l (c:=R.atF z.p) (d:=R.b) (by unfold Rack.atP Rack.atF;omega) (two_pow_pos _) t).1
   have f:=(D.away l (c:=R.atP z.p+R.b) (d:=R.b) (by unfold Rack.atP Rack.atF;omega) (two_pow_pos _) t).1
   rw [Op.mul_apply,D.thru l,Rack.fired k h,D.low l k.1,D.low l k.2.1,e,f,Op.mul_apply,
        Rack.fired k h,D.thru l,x',y]
   ac_rfl
 rw [Rack.placed,Rack.quiet R h,mul_one,Rack.tile,K_square]
 exact Commute.one_right _
end Dock

open MixedLifts PathPaid
set_option maxHeartbeats 520000 in
theorem Dock.paid {ι:Type u}{mode:Bool}{cl:Paint}{r:Port}{bank:Bank r ι}{hdr:Ty}{head:ι→hdr.Cell}
  {K W:ι→Nat}{R:ι→Rack} {D:∀i,Dock (R i) (W i)}
  (g:Rig (antimix mode bank head) K R) (l:∀i,W i≤K i)
  (u:((antimix mode bank head).scan (fun i=>(R i).m)).FreeWord (fun d=>(D d.i).x d.j))
  (v:((antimix mode bank head).scan (fun i=>(R i).m)).FreeWord (fun d=>(D d.i).y d.j)):
  Shuttle.Series mode cl bank head (fun i=>2^K i) (fun i=>(R i).m)
    (fun i=>(D i).E) (fun i=>2^K i):=by
  let F:=FreeReads.scan (antimix mode bank head) (fun i=>(R i).m)
  let t:=bank.comap (During.i (n:=fun i=>(R i).m))
  have q:Rig (antimix mode t (s:=Ty.p hdr Ty.w) (fun i=>(head i.i,i.j))) (fun i=>K i.i)
      (fun i=>R i.i):=g.lift F
  let d:=((WordIn.wc 2).mul q.kit.f).mul (scanIndex g.m)
  obtain ⟨E,y⟩:=q.kit.walk
  let s:=q.kit.link E
  let I:=During (fun i=>(R i).m)
  let J:=During (fun i:I=>2^K i.i)
  let b:=(antimix mode t (s:=Ty.p hdr Ty.w) (fun i=>(head i.i,i.j))).scan (fun i=>2^K i.i)
  let H (j:J):=K j.i.i
  let n (j:J):=(R j.i.i).b
  have z (j:J):n j≤H j:=(le_mul_of_pos_left _ (by decide:0<4)).via (s.fit j)
  let G (w x:J→Nat):=b.FreeWord x ∧ ∀j,x j<2^w j
  have A {p:J→Nat}(a:b.FreeWord p) (h:∀j,p j+n j≤H j):G n (fun i=>field (n i) (p i) i.j):=
    ⟨s.read s.f a z (fun j=>le_of_add_right_le (h j)) y,fun _=>field_lt ..⟩
  have X {x y:J→Nat}(a:G n x) (c:G n y):G n (fun i=>x i^^^y i):=
    ⟨s.xor a.1 c.1 (fun i=>lt_of_lt_of_le (a.2 i) (pow_le_pow_right (by decide) (z i)))
      (fun i=>lt_of_lt_of_le (c.2 i) (pow_le_pow_right (by decide) (z i))),
     fun i=>Nat.xor_lt_two_pow (a.2 i) (c.2 i)⟩
  have U {p x v:J→Nat}(a:b.FreeWord p) (h:∀j,p j+n j≤H j) (d:G n v) (t:G H x):
    G H (fun i=>update (p i) (v i) (x i)):=
   ⟨s.xor t.1 (d.1.mul (s.tools.power a fun i=>le_of_add_right_le (h i))) t.2
      (fun i=>mask_below (d.2 i) (h i)),fun i=>change_lt (t.2 i) (d.2 i) (h i)⟩
  have f (j:J):=(D j.i.i).geo j.i.hj
  let a:=(q.n.add d).transfer E
  let c:=((q.n.add q.block).add (q.kit.f.mul (scanIndex g.m))).transfer E
  let x:=u.transfer E
  let k:=v.transfer E
  have Y:∀j:J,(D j.i.i).y j.i.j+n j≤H j:=fun j=>(f j).2.2.2.2.2.2.1.via (l _)
  have B:∀j:J,(R j.i.i).atF j.i.j+n j≤H j:=fun j=>(f j).2.2.1.via ((f j).2.2.2.2.1.via (le_of_add_right_le (Y j)))
  have P:∀j:J,(R j.i.i).atP j.i.j+n j≤H j:=fun j=>by have:=(f j).2.1;have:=B j;unfold n at *;omega
  have L:∀j:J,(D j.i.i).x j.i.j+n j≤H j:=fun j=>(f j).2.2.2.2.2.1.via (l _)
  have i:=X (A a P) (A x L)
  have j:=X (A c B) (X (A x L) (A k Y))
  have r:=A (p:=fun j=>(R j.i.i).atP j.i.j+n j) (a.add s.f) (fun j=>by have:=(f j).2.1;have:=B j;unfold n at *;omega)
  have m:=s.chiNow i.1 r.1 s.f i.2 r.2 z
  have h:=U a P i (U c B j (U x L i (U k Y (X i j) ⟨y,During.hj⟩)))
  refine (Turn.toE (bank:=t) (head:=fun i:I=>(head i.i,i.j)) (hdr:=Ty.p hdr Ty.w)
    (A:=fun i:I=>(D i.i).E i.j) (cl:=cl) q.kit.hw ?_)
  exact Turn.route (pos:=fun i:I=>(D i.i).turn i.j) (gain:=fun i:I=>(D i.i).μ i.j)
    (h.1.toMoves.pair m) fun i j u=>h.2 ⟨i,j,u⟩
end Label
end

section
namespace Label

namespace Resolver
open Motion Path
open ChargedChart (diag)
variable {e b c n r i j:Nat}{x y:Op}
structure Loom where
  R:Rack
  w:Nat
  e:Nat
  t:Nat
  q:Nat
  Z:Nat
  doc:Dock R w
  B:Nat→Op
  room:R.cap≤w
  top:w≤e
  qpos:0<q
  m:R.m=t*q
  cutoff:∀p,p<R.m→Below e (B p)
  free:∀p,p<R.m→∀X,Below w X→Commute X (B p)
namespace Loom
open DigitArith
variable (s:Loom)
def N:=s.q*s.Z
def key (b i:Nat):=b*s.q+i/s.Z
def shuttle:Shuttle s.R.m:=⟨s.doc.E⟩
def node (b i:Nat)(z:Line)(v:Pin):=
 slabTag s.e (s.N*b) s.N i z*s.R.placed v*s.B (s.key b i)
def hit (b i:Nat)(z:Line)(v:Pin):=
 slabTag s.e (s.N*b) s.N i z*(s.doc.showAt (s.key b i) v*s.B (s.key b i))
variable {s} {p a:Nat} {v:Pin}
theorem index (h:i<s.N):i/s.Z<s.q:=by
  have pos:0<s.Z:=Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (zero_le _) h)
  exact (div_lt_iff_lt_mul pos).mpr h
theorem keyL (r:b<s.t)(h:i<s.N):s.key b i<s.R.m:=by
  rw [Loom.m]
  exact DigitArith.lt_join r (index h)

variable [Venue.Char0]
theorem resolve (l:b<s.t)(h:i<s.N)(u:s.R.safe v)(y:v.p=s.key b i)(z:Line):
 s.shuttle.couple (s.node b i z v) ((Nat.cast (s.key b i):σ.K) • s.node b i z v)=s.hit b i z v:=by
  let p:=s.key b i
  have r:=keyL l h
  have E (q)(t:q<s.R.m):Below s.e (s.doc.E q):=(s.doc.below t).mono s.top
  have other (q)(t:q<s.R.m)(n:p≠q):Commute (s.node b i z v) (s.doc.E q):=
    (((E q t).slab ..).symm.mul_left (s.doc.other t u (by rw [y];exact Ne.symm n)).symm).mul_left
      (s.free p r _ (s.doc.below t)).symm
  rw [s.shuttle.extract (X:=s.node b i z v) r (s.doc.square r) other]
  change s.doc.E p*(slabTag _ _ _ i z*s.R.placed v*s.B p)*s.doc.E p=_
  have f:Commute (s.doc.E p) (slabTag s.e (s.N*b) s.N i z):=(E p r).slab ..
  rw [←mul_assoc,←mul_assoc,f.eq,mul_assoc (slabTag ..) (s.doc.E p),s.doc.send r u y,
    mul_assoc,mul_assoc,(s.free p r _ (s.doc.below r)).symm.eq,mul_assoc (s.doc.showAt ..),
    ←mul_assoc (s.doc.E p),s.doc.square r,one_mul]
  rfl

variable (s) (Z:Nat→Nat→Pin) (L:Nat→Gains)
def amp (m:Bool)(b:Nat):Gains:=fun i j=>(if m then (Nat.cast (s.key b i):σ.K) else 1)*L b i j
def pulse (m:Bool):=S (fun b=>S (fun i=>s.node b i (s.amp L m b i) (Z b i)) s.N) s.t
def all:=S (fun b=>S (fun i=>s.hit b i (L b i) (Z b i)) s.N) s.t
theorem resolveAll (h:∀b,b<s.t→∀i,i<s.N→s.R.safe (Z b i))
 (k:∀b,b<s.t→∀i,i<s.N→(Z b i).p=s.key b i):s.shuttle.couple (s.pulse Z L false) (s.pulse Z L true)=s.all Z L:=by
  unfold pulse all
  rw [Shuttle.linear]
  refine S_congr fun b l=>?_
  rw [Shuttle.linear]
  refine S_congr fun i r=>?_
  have f (u:σ.K):s.node b i (fun j=>u*L b i j) (Z b i)=u • s.node b i (L b i) (Z b i):=by
    unfold node slabTag
    simp only [Op.smul_mul_smul,Op.sum_smul,Op.smul_mul]
  unfold amp;rw [f,f];simp only [Bool.false_eq_true,↓reduceIte,Op.smul_one]
  exact resolve l r (h b l i r) (k b l i r) _
end Loom
theorem wrapSteer (K X:Op)(h:Commute K X)(g:Op):
 Scheme.steer K (g*X)=Scheme.steer K g*X:=by
  change g*X-(2:σ.K)⁻¹ • ad K (ad K (g*X))=_
  rw [ad_r h,ad_r h,Scheme.steer,Op.sub_mul,Op.smul_mul];rfl


theorem route {d:Nat}{f z:Nat→Op}(h:∀i,i<d→Below e (z i))(b n:Nat):
    pulseAd e b n (S (fun i=>f i*z i) d)=S (fun i=>pulseAd e b n (f i)*z i) d:=by
  unfold pulseAd
  change jaw _ _ _*_=_
  rw [jaw_sum,S_mul]
  refine S_congr fun i l=>?_
  have g:=h i l
  have w:Commute (diag (cloak (e+b) n 1)*Slab.slab (e+b) n) (z i):=
    ((g.gain (le_add_right e b) (fun t=>Match.phase (Match.countBits (t%2^n) n+1))).mul_right
     (Commute.sum_right _ _ _ fun j _=>g.tag (le_add_right ..) j)).symm
  have a:=g.gain (le_refl e) (fun t=>Match.phase (Match.countBits (field n b t) n+0)*WeightedAdjacency.signed t b)
  simp only [field,Nat.div_div_eq_div_mul,←Nat.pow_add] at a
  rw [show jaw _ _ (f i*z i)=_ from ad_r w (f i),mul_assoc]
  simp only [cloak,field]
  rw [a.eq,←mul_assoc]

namespace Loom
variable {s:Loom}{p:Nat}
theorem cast (g:p<s.R.m)(d:Nat)(z:Nat→Pin)(u:∀i,i<s.N→s.R.safe (z i)):
    Commute (pull (castWire (s.e+d) s.N s.R.span s.R.n (fun y i=>s.R.row (z i) y))) (s.B p):=by
  let W (y i:Nat):=s.R.row (z i) y
  let H (i t:Nat):=Motion.pulse (W (field s.R.span s.R.n t)) i s.N
  let f (i:Nat):=pull (fun t=>t ^^^ H i t)
  let G (i:Nat):=diag (fun t=>if field s.N (s.e+d) t=i then 1 else 0)
  have a:pull (castWire (s.e+d) s.N s.R.span s.R.n W)=S (fun i=>G i*f i) (2^s.N):=by
    refine Op.point fun x t=>?_
    rw [Op.sum_apply,S_pick (field_lt s.N (s.e+d) t)]
    · simp only [G,Op.mul_apply,ChargedChart.diag_apply,↓reduceIte,one_mul];rfl
    exact fun i _ n=>by simp only [G,Op.mul_apply,ChargedChart.diag_apply,ite_eq_right n.symm,zero_mul]
  rw [a]
  refine Commute.sum_left _ _ _ fun i _=>Commute.mul_left ?_ (s.free p g _ (below_move ?_ ?_))
  · exact ((s.cutoff p g).gain (le_add_right ..) (fun t=>if t%2^s.N=i then 1 else 0)).symm
  · intro m l t
    have k:H i t<2^s.R.n:=Hinge.combL (fun j e=>Rack.rowL (u _ e) _) _
    rw [Nat.xor_div_two_pow,Nat.div_eq_of_lt (lt_of_lt_of_le k (pow_le_pow_right (by decide)
      ((le_add_right ..).via (s.room.via l)))),Nat.xor_zero]
  intro m l v t
  unfold H
  rw [low_field _ (s.room.via l),update,update]
  ac_rfl

theorem whirl (g:p<s.R.m)(x:Op):s.R.whorl (x*s.B p)=s.R.whorl x*s.B p:=by
  have a:Commute s.R.base (s.B p):=Commute.sum_left _ _ _ fun _ h=>s.free p g _
    (below_K ((Rack.first h).via ((show s.R.n+s.R.block≤s.R.cap from Nat.add_le_add_left (le_add_right ..) _).via s.room)))
  exact wrapSteer _ _ a x
variable (s:Loom)
def cut (A:Gains)(r:Nat):Gains:=fun i j=>(if i/s.Z=r then 1 else 0)*A i j
def load (b:Nat)(A:Gains)(r:Nat):=mark (s.e+s.N*b) s.N (s.e+s.N*b+s.N) (thread s.N (s.cut A r))
def seed (b:Nat)(A:Gains):=S (fun r=>s.load b A r*s.B (b*s.q+r)) s.q
def castOp (b:Nat)(f:Nat→Pin):=pull (castWire (s.e+s.N*b) s.N s.R.span s.R.n (fun y i=>s.R.row (f i) y))
def line (b:Nat)(f:Nat→Pin)(A:Gains):=s.castOp b f *
  pulseAd s.e (s.N*b+s.N) s.N (pulseAd s.e (s.N*b) s.N (s.seed b A))*s.castOp b f

variable {s}
theorem focus [Venue.Char0] {f:Nat→Pin}(k:b<s.t)(u:∀i,i<s.N→s.R.safe (f i))(A:Gains):
    s.R.whorl (s.line b f A)=S (fun i=>s.node b i (A i) (f i)) s.N:=by
  let v r:=s.B (b*s.q+r)
  have idx r (h:r<s.q):b*s.q+r<s.R.m:=by rw [s.m];exact DigitArith.lt_join k h
  have bd r h:=s.cutoff _ (idx r h)
  rw [line,seed,route bd,route bd,S_lmul,S_mul,Rack.gather]
  simp only [load,weighed_ad (le_refl (s.e+s.N*b+s.N)),loom]
  refine Eq.trans (b:=S (fun r=>poles s.e (s.N*b) s.N (s.cut A r) (fun i=>s.R.placed (f i))*v r) s.q)
    (S_congr fun r h=>?_) ?_
  · have L:Commute (s.castOp b f) (v r):=cast (idx r h) _ _ u
    rw [←mul_assoc,mul_assoc _ (s.B _),L.symm.eq,←mul_assoc,whirl (idx r h)]
    have E:s.castOp b f*mesh s.e (s.N*b) s.N (s.cut A r)*s.castOp b f=s.R.start s.e (s.N*b) s.N f (s.cut A r):=by
      rw [mesh,S_lmul,S_mul,Rack.start,poles]
      exact S_congr fun i hi=>bend_all (fun _ _ _ e=>Rack.rowL (u _ e) _) (s.room.via s.top) hi _
    rw [E,Rack.focus u (s.room.via s.top)]
  simp only [poles,S_mul];rw [S_comm];refine S_congr fun i h=>?_
  rw [S_pick (index h)]
  · simp only [cut,↓reduceIte,one_mul,node,key,v,slabTag]
  intro j _ n
  have t:slabTag s.e (s.N*b) s.N i (s.cut A j i)=0:=S_null fun _ _=>by
    simp only [cut,ite_eq_right n.symm,zero_mul,Op.zero_smul]
  rw [t,zero_mul,zero_mul]
end Loom

end Resolver
end Label
end

section
namespace Label

namespace Resolver
open Motion PathPaid MixedLifts
structure Digit where
 width:Nat
 atBit:Nat
 src:Nat
 dst:Nat
 low:src<2^width
 high:dst<2^width
namespace Digit
variable (d:Digit)
def gate:=upper d.atBit (fun t=>if t%2^d.width=d.dst then 1 else 0) (fun _=>d.src ^^^ d.dst)
theorem below {k:Nat}(l:d.atBit+d.width≤k):Below k d.gate:=by
  have p:=Nat.xor_lt_two_pow d.low d.high
  refine (below_diag _ ?_).mul (below_move (fun _ h _=>change_high p (l.via h) _) (fun _ _ _ _=>change_commute ..))
  intro m h v t
  change (if field d.width d.atBit (update m v t)=d.dst then (1:σ.K) else 0)=_
  rw [low_field _ (l.via h)];rfl
theorem free {k:Nat}(h:k≤d.atBit)(x:Op)(l:Below k x):Commute x d.gate:=l _ h _ _

variable {ι:Type u}{mode:Bool}{cl:Paint}{r:Port}{bank:Bank r ι}{hdr:Ty}{head:ι→hdr.Cell}
 {K M F:ι→Nat}{D:ι→Nat→Digit}
theorem series
    (q:Ready (antimix mode bank head) K F)
    (fit:∀i j,j<M i→(D i j).atBit+(D i j).width≤K i)
    (a:((antimix mode bank head).scan M).FreeWord fun i=>(D i.i i.j).atBit)
    (f:((antimix mode bank head).scan M).FreeWord fun i=>(D i.i i.j).width)
    (u:((antimix mode bank head).scan M).FreeWord fun i=>(D i.i i.j).src)
    (v:((antimix mode bank head).scan M).FreeWord fun i=>(D i.i i.j).dst):
 Shuttle.Series mode cl bank head (fun i=>2^K i) M (fun i j=>(D i j).gate) (fun i=>2^K i):=by
  let b:=bank.comap (During.i (n:=M))
  have k:Ready (antimix mode b (s:=Ty.p hdr Ty.w) (fun i=>(head i.i,i.j))) (fun i=>K i.i) (fun i=>F i.i):=
    q.link (FreeReads.scan (antimix mode bank head) M)
  have p (i:During M):=(fit i.i i.j i.hj)
  have t (i:During M):=pow_le_pow_right (by decide:0<2) (le_of_add_left_le (p i))
  have h:=k.xor u v (fun i=>lt_of_lt_of_le (D i.i i.j).low (t i))
    (fun i=>lt_of_lt_of_le (D i.i i.j).high (t i))
  have l (i:During M):=Nat.xor_lt_two_pow (D i.i i.j).low (D i.i i.j).high
  obtain ⟨E,x⟩:=k.walk
  have r:=k.link E
  have c:=r.read (f.transfer E) (a.transfer E) (fun _=>le_of_add_left_le (p _)) (fun _=>le_of_add_right_le (p _)) x
  have y:=r.xor x ((h.mul (k.tools.power a (fun i=>le_of_add_right_le (p i)))).transfer E) (fun i=>i.hj)
    (fun i=>mask_below (l _) (p _))
  have z:=Turn.route (cl:=cl) (pos:=fun i t=>update (D i.i i.j).atBit ((D i.i i.j).src ^^^ (D i.i i.j).dst) t)
    (gain:=fun i t=>if field (D i.i i.j).width (D i.i i.j).atBit t=(D i.i i.j).dst then 1 else 0)
    (y.toMoves.pair (test_equal c (v.transfer E))) (fun i _ e=>change_lt e (l i) (p i))
  exact Turn.toE (A:=fun i=>(D i.i i.j).gate) k.hw z
end Digit
structure Spun {ι:Type u}{mode:Bool}(b:Bench mode ι)(K:ι→Nat)(s:ι→Loom)
    (Z:ι→Nat→Nat→Pin)(L:ι→Nat→Gains):Prop where
 rig:Rig b K (fun i=>(s i).R)
 t:b.FreeWord fun i=>(s i).t
 q:b.FreeWord fun i=>(s i).q
 z:b.FreeWord fun i=>(s i).Z
 e:b.FreeWord fun i=>(s i).e
 pos:∀i,0<(s i).t
 room:∀i,(s i).e+(s i).N*((s i).t+1)≤K i
 space:∀i,(s i).R.span+(s i).N≤K i/2
 slots:∀i,(s i).N+(s i).N≤K i/2
 x:(b.scan fun i=>(s i).R.m).FreeWord fun d=>(s d.i).doc.x d.j
 y:(b.scan fun i=>(s i).R.m).FreeWord fun d=>(s d.i).doc.y d.j
 pins:Pins (b.scan fun i=>(s i).t) (fun i=>(s i.i).N) (fun i=>Z i.i i.j)
 safe:∀i d,d<(s i).t→∀j,j<(s i).N→(s i).R.safe (Z i d j)
 key:∀i d,d<(s i).t→∀j,j<(s i).N→(Z i d j).p=(s i).key d j
 born:Cloth (b.scan fun i=>(s i).t) (fun i=>(s i.i).N) (fun i=>K i.i) (fun i=>L i.i i.j)
namespace Spun
variable {ι:Type u}{mode:Bool}{b:Bench mode ι}{s:ι→Loom}{K:ι→Nat}
  {Z:ι→Nat→Nat→Pin}{L:ι→Nat→Gains}(p:Spun b K s Z L)
include p in
theorem N:b.FreeWord fun i=>(s i).N:=p.q.mul p.z
include p in
theorem prices (m:Bool):Cloth ((b.scan fun i=>(s i).t).scan fun i=>(s i.i).q)
    (fun i=>(s i.i.i).N) (fun i=>K i.i.i)
    (fun i=>(s i.i.i).cut ((s i.i.i).amp (L i.i.i) m i.i.j) i.j):=by
  intro κ d φ j r E u v h l
  let G:=E.next (FreeReads.scan (b.scan fun i=>(s i).t) fun i=>(s i.i).q)
  have y:=p.born G u v h l
  have a:=p.q.transfer (FreeReads.scan b fun i=>(s i).t)
  have cost:=test_equal (u.div (p.z.transfer (G.next (FreeReads.scan ..)))) ((scanIndex a).transfer E)
  refine (cost.toPoly _).mul ?_
  cases m with
  |false=>exact y.congr fun i=>by simp [Loom.amp,one_mul]
  |true=>
    have f:=p.pins G u h
    have k:d.FreeWord (fun i=>(s (φ i).i.i).key (φ i).i.j (j i)):=
      f.2.2.1.congr fun i=>p.key _ _ (φ i).i.hj _ (h i)
    have w:=PolyCan.of_can k.numeralM ((Small.self (fun i=>K (φ i).i.i)).mono fun i=>
      (le_of_lt (Loom.keyL (φ i).i.hj (h i))).via (p.rig.count _))
    exact w.mul y

variable {cl:Paint}{r:Port}{bank:Bank r ι}{hdr:Ty}{head:ι→hdr.Cell}
  {U V sf:ι→Nat}(g:Spun (antimix mode bank head) K s Z L)
include g in
theorem play [Venue.Char0] (m:Bool)
  (B:Shuttle.Series mode cl bank head (fun i=>2^K i) (fun i=>(s i).R.m)
    (fun i=>(s i).B) (fun i=>2^K i))
  (signed:CliffordCNOT.Signed mode cl bank (fun i=>(s i).N) (fun i _=>sf i))
  (T:Executes mode cl bank (fun i=>2^K i) head (fun i=>(s i).R.base) U V):
  Executes mode cl bank (fun i=>2^K i) head (fun i=>(s i).pulse (Z i) (L i) m)
    (fun i=>4*U i+384*((s i).R.m*2^K i))
    (fun i=>4*V i+18*((s i).t*(Slab.rows (K i) (s i).N*sf i))):=by
  let D i:=(s i).t
  let M i:=(s i).R.m
  let Q (i:During D):=(s i.i).q
  let b:=bank.comap (During.i (n:=D))
  let H (i:During D):=(head i.i,i.j)
  let A:=antimix mode b (s:=Ty.p hdr Ty.w) H
  let E:=FreeReads.scan (antimix mode bank head) D
  let G:=FreeReads.scan A Q
  have r:Rig A (fun i=>K i.i) (fun i=>(s i.i).R):=g.rig.lift E
  have w:A.FreeWord Q:=g.q.transfer E
  have n:=g.N.transfer E
  have e:=g.e.transfer E
  have p:=n.mul (scanIndex g.t)
  have fit (i:During D):(s i.i).e+(s i.i).N*i.j+(s i.i).N+(s i.i).N≤K i.i:=by
    have l:=mul_le_mul_left (s i.i).N i.hj
    have u:=g.room i.i
    dsimp only [D] at l;rw [mul_succ] at l u;omega
  have lim i:=le_of_add_right_le (fit i)
  let Y (i:During Q):During M:=⟨i.i.i,i.i.j*Q i.i+i.j,by
    unfold M Q;rw [(s i.i.i).m];exact DigitArith.lt_join i.i.hj i.hj⟩
  let d:=b.comap (During.i (n:=Q))
  have V':Executes mode cl d (hdr:=Ty.p hdr Ty.w) (fun i=>2^K i.i.i) (fun i=>(head i.i.i,(Y i).j))
      (fun i=>(s i.i.i).B (Y i).j) (fun i=>2^K i.i.i) 0:=
    Able.reindex B (fun i:During Q × JointSelector.Line=>(Y i.1,i.2))
  have key:=(((scanIndex g.t).transfer G).mul (w.transfer G)).add (scanIndex w)
  have W:=V'.header (hdr:=Ty.p (Ty.p hdr Ty.w) Ty.w) (head:=fun i:During Q=>(H i.i,i.j))
    (U:=fun _=>0) (Can.first.fst.pair key.toMoves)
  have l:=strand (bank:=d) (hdr:=Ty.p (Ty.p hdr Ty.w) Ty.w) (head:=fun i:During Q=>(H i.i,i.j))
    (W:=fun i:During Q=>(s i.i.i).cut ((s i.i.i).amp (L i.i.i) m i.i.j) i.j)
    (cl:=cl) (r.kit.link G) (e.transfer G) (n.transfer G) (p.transfer G)
    (fun i=>lim i.i) (fun i=>g.slots _) (g.prices m)
  let amp (i:During D):=(s i.i).amp (L i.i) m i.j
  have z:=dynamic_sum (F:=fun i j=>(s i.i).load i.j (amp i) j*(s i.i).B (i.j*Q i+j))
    (W:=fun i=>0+2^K i.i+(2^K i.i+2^K i.i)) (Z:=0) r.kit.hw w (Bare.chain l.emit W)
  have drv:Page mode cl b (hdr:=Ty.p hdr Ty.w) H (fun i=>2^K i.i)
      (fun i=>(s i.i).seed i.j (amp i)) 0 (fun i=>6*(Q i*2^K i.i)) 0:=by
    refine ⟨Ty.p hdr Ty.w,H,Can.id,?_⟩
    apply (z.header (hdr:=Ty.p (Ty.p hdr Ty.w) (Ty.p hdr Ty.w)) (head:=fun i=>(H i,H i)) (U:=fun _=>0) Can.first).mono
    · rintro ⟨i,_⟩
      have u:=le_mul_of_pos_left (2^K i.i) (show 0<Q i from (s i.i).qpos)
      have a:=le_mul_of_pos_right (Q i) (two_pow_pos (K i.i))
      dsimp only; simp only [Nat.mul_add,Nat.zero_add,Nat.mul_one];omega
    exact fun _=>by simp
  have sig:CliffordCNOT.Signed mode cl b (fun t=>(s t.i).N) (fun t _=>sf t.i):=
    Able.reindex signed (fun i:During D × JointSelector.Line=>(i.1.i,i.2))
  have p1:=pulse_paid r.kit e n p lim sig drv
  have p2:=pulse_paid r.kit e n (p.add n) (fun i=>by rw [←Nat.add_assoc];exact fit i) sig p1
  obtain ⟨t,v,prep,R⟩:=cast_paid (cl:=cl) r.kit (e.add p) n r.span r.n lim
    (fun i=>((s i.i).room.via (s i.i).top).via (le_add_right ..)) (fun _=>g.space _)
    (r.wire g.pins (fun i=>g.safe _ _ i.hj))
  have a:=p2.emit.header (hdr:=Ty.p (Ty.p hdr Ty.w) t) (head:=fun i=>(H i,v i)) (U:=fun _=>0) Can.first
  have R':=(Bare.chain (Bare.chain R a) R).header (Can.id.pair prep)
  let X i j:=(s i).line j (Z i j) ((s i).amp (L i) m j)
  have run:=dynamic_sum (F:=X) (W:=fun i=>52*((s i).q*2^K i))
    (Z:=fun i=>6*(Slab.rows (K i) (s i).N*sf i)) g.rig.kit.hw g.t (R'.mono
      (fun i=>by dsimp [Q];have u:=le_mul_of_pos_left (2^K i.1.i) (s i.1.i).qpos;omega)
      (fun _=>by dsimp;omega))
  have eq (i:ι):(s i).R.whorl (S (X i) (s i).t)=(s i).pulse (Z i) (L i) m:=by
    rw [Rack.gather];exact S_congr fun j h=>Loom.focus h (g.safe i j h) _
  have out:=PathPaid.steerM g.rig.kit.hw T run
  unfold Rack.whorl Scheme.steer at eq
  simp only [eq] at out
  apply out.mono <;>rintro ⟨i,_⟩ <;>dsimp only
  · have a:=le_mul_of_pos_left (2^K i) (s i).qpos
    have b:=le_mul_of_pos_left (2^K i) (g.pos i)
    have c:=mul_le_mul_left (s i).t a
    have d:=le_mul_of_pos_right (s i).t (two_pow_pos (K i))
    have:=two_pow_pos (K i)
    rw [(s i).m,Nat.mul_assoc,Nat.mul_add (s i).t,Nat.mul_add (s i).t,
       Nat.mul_left_comm (s i).t 52,Nat.mul_one];omega
  rw [Nat.mul_left_comm (s i).t 6,←Nat.mul_assoc 3];exact le_refl _

include g in
theorem project [Venue.Char0]
  (B:Shuttle.Series mode cl bank head (fun i=>2^K i) (fun i=>(s i).R.m)
    (fun i=>(s i).B) (fun i=>2^K i))
  (signed:CliffordCNOT.Signed mode cl bank (fun i=>(s i).N) (fun i _=>sf i))
  (T:Executes mode cl bank (fun i=>2^K i) head (fun i=>(s i).R.base) U V):
  Executes mode cl bank (fun i=>2^K i) head (fun i=>(s i).all (Z i) (L i))
    (fun i=>2^20*(U i+(s i).R.m*((s i).R.m*2^K i)))
    (fun i=>2^20*(V i+(s i).t*(Slab.rows (K i) (s i).N*sf i))):=by
  have cap (i:ι):(s i).w≤K i:= (s i).top.via (le_of_add_right_le (g.room i))
  have E:=Dock.paid (D:=fun i=>(s i).doc) (cl:=cl) g.rig cap g.x g.y
  have l (i:ι):(s i).R.m≤2^K i:=(g.rig.count i).via (le_of_lt Nat.lt_two_pow_self)
  have pos (i:ι):0<(s i).R.m:=by rw [(s i).m];exact Nat.mul_pos (g.pos i) (s i).qpos
  have h:=Shuttle.couple_paid (C:=fun i=>(s i).shuttle) g.rig.kit.hw g.rig.m l pos
    E (g.play false B signed T) (g.play true B signed T)
  simp only [fun i=>(s i).resolveAll _ _ (g.safe i) (g.key i)] at h
  apply h.mono <;>rintro ⟨i,_⟩ <;>dsimp only
  · have a:=le_mul_of_pos_left (2^K i) (pos i)
    have b:=le_mul_of_pos_left ((s i).R.m*2^K i) (pos i)
    rw [Shuttle.meter];omega
  omega

include g in
theorem physical [Venue.Char0] {D:ι→Nat→Digit}
  (fit:∀i j,j<(s i).R.m→(D i j).atBit+(D i j).width≤K i)
  (a:((antimix mode bank head).scan fun i=>(s i).R.m).FreeWord fun i=>(D i.i i.j).atBit)
  (f:((antimix mode bank head).scan fun i=>(s i).R.m).FreeWord fun i=>(D i.i i.j).width)
  (u:((antimix mode bank head).scan fun i=>(s i).R.m).FreeWord fun i=>(D i.i i.j).src)
  (v:((antimix mode bank head).scan fun i=>(s i).R.m).FreeWord fun i=>(D i.i i.j).dst)
  (supplied:∀i,(s i).B=fun j=>(D i j).gate)
  (signed:CliffordCNOT.Signed mode cl bank (fun i=>(s i).N) (fun i _=>sf i))
  (T:Executes mode cl bank (fun i=>2^K i) head (fun i=>(s i).R.base) U V):
  Executes mode cl bank (fun i=>2^K i) head (fun i=>(s i).all (Z i) (L i))
    (fun i=>2^20*(U i+(s i).R.m*((s i).R.m*2^K i)))
    (fun i=>2^20*(V i+(s i).t*(Slab.rows (K i) (s i).N*sf i))):=by
  refine g.project ?_ signed T
  simp only [supplied]
  exact Digit.series (D:=D) g.rig.kit fit a f u v
end Spun
end Resolver
end Label
end

end Pro8
end
end
end
