prelude
import Init.Grind.Ring.Field
import Submission.EngineCost
theorem Prod.rEq {A:Type _} {B:Type _} {x y:A×B} (h:x.1=y.1) (k:x.2=y.2) : x=y :=
  congr (congrArg (@Prod.mk A B) h) k

open Nat (le_add_right le_of_eq le_of_lt le_of_not_lt le_refl le_trans log2_zero lt_of_lt_of_le
  lt_succ_of_lt mod_lt mul_le_mul_left mul_pos sub_le zero_le zero_lt_of_lt)
section
namespace OAI.PowerSaving

namespace Tape
variable {α : Type _}
@[simp] theorem look_of_lt (v : Tape α) (z : α) {i} (h : i < v.len) :
    v.look i z = v.pos ⟨i,h⟩ := by simp [look, h]
end Tape

namespace RAM.Bench
variable [Scalar] {ι : Type _} {m : Bool} {b : Bench m ι} {n : ι→Nat}
theorem WordIn.branch {x y : ι→Nat} (h : b.FreeWord n) (g : b.FreeWord x) (j : b.FreeWord y) :
    b.FreeWord fun i => if n i=0 then x i else y i :=
  ⟨PolyCan.branch h.dry g.dry j.dry, (g.small.add j.small).mono fun _ => by split <;> first | apply le_add_right | apply Nat.le_add_left⟩
end RAM.Bench

end OAI.PowerSaving


namespace OAI.PowerSaving.ReelKit
open RAM
variable [σ : Scalar]

abbrev Wire := Nat → σ.A
local instance : OfNat σ.A 1 := ⟨σ.one⟩
local instance : Mul σ.A := ⟨σ.mul⟩
local instance : Add σ.A := ⟨σ.add⟩

local instance : Sub σ.A := ⟨σ.sub⟩
class Butterfly : Prop where
  unit : ∀ x : σ.A, 1*x=x

variable [pulse : Butterfly]
attribute [local simp] Butterfly.unit

structure Stroke where
  ix : Nat → Nat
  partner : Nat → Nat

namespace Stroke
def applyC (u:Stroke) (x:Wire) : Wire := fun i =>
  if u.partner i = i then x i else if i<u.partner i then x i+x (u.partner i) else x (u.partner i)-x i
def send (u:Stroke) (d x:Wire) : Wire:=u.applyC fun i=>d i*x (u.ix i)
structure Sound (u:Stroke) (n:Nat):Prop where
  bdix : ∀ i<n, u.ix i<n
  bdp : ∀ i<n, u.partner i<n
  pair : ∀ i, u.partner (u.partner i)=i
end Stroke
abbrev Reel:=Nat→Stroke
namespace Reel
def reach (p:Reel) (d:Nat→Wire) (x:Wire):Nat→Wire
  |0=>x
  |s+1=>(p s).send (d s) (reach p d x s)
theorem fixed (k:Nat) (x:Wire):reach (fun _=>⟨id,id⟩) (fun _ _=>1) x k=x:=by
  induction k with
  | zero=>rfl
  | succ k ih=>funext i;simp [reach,ih,Stroke.send,Stroke.applyC]
end Reel
open Reel Stroke
def rail (m:Nat) (o:Bool) (x:Wire) : Wire := fun k=>x (if o then m+k else k)
def harness (m n:Nat) (r:Bool):Stroke:=
  ⟨id,if r then fun j=>if j<n then m+j else if m≤j ∧ j<m+n then j-m else j else id⟩
def dye (m n:Nat) (o:Bool) (f g:Wire):Wire:=fun j=>if j<n then (if o then g else f) j else
  if m≤j ∧ j<m+n then (if o then f else g) (j-m) else 1
def gate (m n:Nat) (o r:Bool) (f g:Wire):= (harness m n r).send (dye m n o f g)
variable {m n k:Nat}
omit σ pulse in
theorem harness_safe (h:n≤m) (e:2*m≤k) (r:Bool) : (harness m n r).Sound k := by
  refine ⟨fun _ h=>h,?_,?_⟩
  · intro j hj
    cases r <;> simp only [harness,Bool.false_eq_true,↓reduceIte,id_eq]
    · exact hj
    repeat' first | omega | split
  · intro j
    cases r
    · rfl
    simp only [harness,↓reduceIte]
    repeat' first | omega | split
def mix (o r:Bool) (a b:σ.A):=if r then if o then b-a else a+b else a
theorem gate_read (h:n≤m) (o r:Bool) (f g x:Wire) (hk:k<m) :
    let y:=(gate m n o r f g) x
    let a:=rail m o x k
    let b:=rail m (!o) x k
    (rail m o y k=if k<n then mix o r (f k*a) (g k*b) else a) ∧
    (rail m (!o) y k=if k<n then mix (!o) r (g k*b) (f k*a) else b) := by
  have y:¬m+k<n:=by omega
  have e:m≠0:=by omega
  have p:k<m+k:=by omega
  cases o <;> cases r <;> by_cases t:k<n <;>
    simp [rail,gate,mix,harness,dye,send,applyC,y,t,e,p,Nat.not_lt.mpr (le_of_lt p),Nat.not_le.mpr hk]
def negFiberIndex (n k : Nat) : Nat := if k=0 then 0 else n-k
omit σ pulse in
theorem negFiberIndex_lt {n k : Nat} (hk : k<n) : negFiberIndex n k<n := by
  unfold negFiberIndex
  have p:=zero_lt_of_lt hk
  split;exact p;rename_i h;exact Nat.sub_lt p (Nat.pos_of_ne_zero h)

namespace FourierReel

def route (p w i : Nat) :=
  let j := if i<p then i else i-p
  j/w*(w+w)+j%w+(if i<p then 0 else w)

def sweep (d s:Nat):Stroke:=
  let p:=2^(d-1)
  let w:=2^(d-(s+1))
  ⟨fun i=>if i<p+p then route p w i else i,(harness p p true).partner⟩

def gloss (d:Nat)(A B:Nat→Wire)(s:Nat):Wire:=
  let p:=2^(d-1)
  let w:=2^(d-(s+1))
  dye p p false (A w) (B w)

omit σ pulse in
theorem sound_sweep {d s n:Nat} (l:2^d≤n)(hs:s<d):(sweep d s).Sound n:=by
  let p := 2^(d-1)
  let w := 2^(d-(s+1))
  have e : p=2^s*w := by unfold p w; rw [←Nat.pow_add,Nat.add_comm s 1,Nat.sub_add_eq,Nat.add_sub_of_le (Nat.le_sub_of_add_le hs)]
  have m : 2^d=p+p := by unfold p; rw [←Nat.mul_two,←Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (zero_lt_of_lt hs)]
  have a : ∀i<p+p,route p w i<p+p := by
    intro i hi
    let j:=if i<p then i else i-p
    have l : j<2^s*w := by rw [←e]; unfold j;split;assumption;rename_i q;exact Nat.sub_lt_left_of_lt_add (le_of_not_lt q) hi
    have o : 0<w := Nat.two_pow_pos _
    have k := (Nat.div_lt_iff_lt_mul o).mpr l
    change j/w*(w+w)+j%w+(if i<p then 0 else w)<p+p
    rw [show p+p=2^s*(w+w) by rw [Nat.mul_add,e],Nat.add_assoc]
    exact DigitArith.lt_join k (show j%w+(if i<p then 0 else w)<w+w from by
      exact Nat.add_lt_add_of_lt_of_le (mod_lt j o) (by split;exact zero_le _;exact le_refl _))
  have b:=harness_safe (le_refl p) (by rwa [Nat.two_mul,←m]:2*p≤n) true
  refine ⟨fun i h=>?_,b.bdp,b.pair⟩
  unfold sweep;dsimp only
  split;rename_i j;exact Nat.lt_of_lt_of_le (a i j) (m ▸ l);exact h
theorem tail {n d:Nat}(h:2^d≤n)(A B:Nat→Wire)(x:Wire)(s:Nat)(l:s≤d):
    reach (sweep d) (gloss d A B) x s n=x n:=by
  induction s with
  | zero=>rfl
  | succ s ih=>
    have u:2^(d-1)+2^(d-1)≤n:=by rwa [←Nat.mul_two,←Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega:1≤d)]
    have a:¬n<2^(d-1):=by omega
    simp [reach,sweep,gloss,send,applyC,harness,dye,a,Nat.not_lt.mpr u,ih (Nat.le_of_succ_le l)]

end FourierReel
end OAI.PowerSaving.ReelKit


namespace OAI.PowerSaving.RAM.Bench
open Ty
variable [Scalar] {ι : Type _} {m : Bool} {b : Bench m ι} {t : Ty}
theorem pick_all {n k : ι→Nat} (x : ι→Nat→Cell t)
    (h : b.Now (a t) fun i => Tape.tab (n i) (x i)) (g : b.FreeWord k) :
    b.Now t fun i => if k i<n i then x i (k i) else t.pad :=
  (Can.look h g.toMoves).congr fun _ => by simp [Tape.look_tab]
end OAI.PowerSaving.RAM.Bench

namespace OAI
namespace PowerSaving.RAM
open Ty ReelKit ReelKit.Stroke
variable [σ : Scalar]

universe U V
namespace Bench
variable {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {q : Bench m κ}

variable {ν : Type U} {c : Bench m ι} {d : Bench m ν}
theorem PolyReads.res {P : ν → Prop} {f : ν → ι} (hf : d.PolyReads c f) : (d.onlyWhere P).PolyReads c fun k => f k.1 := (restricted d P).next hf
theorem Computes.ite {P : ι → Prop} [DecidablePred P] {t} {x y : ι → Cell t} (h : c.Decides P) (a : c.Computes t x) (b : c.Computes t y) :
    c.Computes t fun k => if P k then x k else y k := branchM h (pull (restricted _ _) a) (pull (restricted _ _) b)

end Bench
end PowerSaving.RAM
end OAI

namespace OAI.PowerSaving.AxisTensor
open RAM ReelKit PowBlock
namespace PowBlock
def less (i j:Nat):Nat:=if i<j then 1 else 0
def extra (i j:Nat):=less i j+less j i
def seats (i j:Nat):=1+less i j-less j i
theorem mass {u:Nat→Nat} {r:Nat} (bd:∀i<r,u i<r) (inv:∀i,u (u i)=i) :
    Bill.total (fun i=>seats i (u i)) r=r := by
  let f i:=seats i (u i)
  have e:Bill.total f r=Bill.total (fun i=>f (u i)) r:=by
    simpa only [ite_true,Bill.total] using (Ranges.lens (e:=(0:Nat)) (m:=fun x y:Nat=>x+y) (n:=r) (b:=r) f u u (fun _=>True)
      (fun i hi=>⟨bd i hi,trivial,inv i⟩) (fun i hi _=>⟨bd i hi,inv i⟩))
  have t:=Bill.add_total f (fun i=>f (u i)) r
  rw [←e,Bill.congr_total (b:=fun _=>2) (fun i _=>by
    unfold f seats less;rw [inv];split <;> split <;> omega),Bill.constant] at t
  change Bill.total f r=r
  omega

end PowBlock
end OAI.PowerSaving.AxisTensor

namespace OAI.PowerSaving.RAM.Bench
open Ty
noncomputable section
section
universe U
variable {scale:Nat→Nat}
structure Plan (scale:Nat→Nat) where
  volume : Nat → Nat
  order : Nat → Nat
  axisCost : Nat → Nat
  volume_bounds : ∀ n, 0 < n → 2*n ≤ volume n ∧ volume n < 4*n
namespace Plan
abbrev large (method : Plan scale) (n : Nat) := 2^method.order n ≤ n
def modulus (method : Plan scale) (n : Nat) :=
  if method.large n then (2*n)*method.volume n*2^method.order n else n
def budget (method : Plan scale) (n : Nat) := n + method.axisCost n
end Plan

variable {method : Plan scale}
theorem Plan.modulusBound (method : Plan scale) (n : Nat) (hn : 0<n) :
    0<method.modulus n ∧ method.modulus n<8*n^3 := by
  obtain ⟨l,u⟩:=method.volume_bounds n hn
  unfold modulus
  split
  · rename_i h
    have p:=mul_pos (show 0<2 by decide) hn
    refine ⟨mul_pos (mul_pos p (lt_of_lt_of_le p l)) (Nat.two_pow_pos _),?_⟩
    have a:=mul_le_mul_left (2*n*method.volume n) h
    have b:=Nat.mul_lt_mul_of_pos_left u (show 0<2*n*n from mul_pos p hn)
    rw [Nat.mul_right_comm (2*n) (method.volume n) n] at a
    apply Nat.lt_of_le_of_lt a
    rw [←Nat.mul_assoc _ 4 n,Nat.mul_right_comm _ n 4,Nat.mul_right_comm 2 n 4] at b
    simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,←Nat.mul_assoc] using b
  · exact ⟨hn,Nat.lt_of_le_of_lt (Nat.le_self_pow (by decide:3≠0) _)
      (by simpa using Nat.mul_lt_mul_of_pos_right (by decide:1<8) (Nat.pow_pos hn (n:=3)))⟩
variable [z:Scalar] {ι:Type U} {m:Bool} {b:Bench m ι} {s t:Ty} {n:ι→Nat}
abbrev MethodMoves (method : Plan scale) (b : Bench m ι) (n : ι→Nat) (t : Ty) (x : ι→Cell t) : Prop :=
  b.Moves (fun i=>method.budget (n i)) t x
namespace MethodMoves
variable {x y : ι→Cell t}
theorem of_moves {W} (h : b.Moves W t x) (g : Dom n W) : b.MethodMoves method n t x :=
  (h.weaken g).mono fun _=>le_add_right ..
end MethodMoves
abbrev Sizes := {n : Nat // 0<n}
abbrev entry : Sizes→Nat := Subtype.val
abbrev CostWitness:=Nat
def Plan.total (method : Plan scale) (a b : CostWitness) (N : Nat→Nat) (n : Nat) :=
  (a+1+b)*(method.budget (N n)+1)

def lengthOnly : Bench false Sizes := ⟨entry,w,entry⟩
theorem lengthOnly_word : lengthOnly.FreeWord entry := ⟨Can.id,Small.self _⟩
structure Plan.Preparation (method : Plan scale) : Prop where
  order : ∀ {N : Nat→Nat}, (lengthOnly.FreeWord fun i => N (entry i)) →
    (∀ i : Sizes, 0<N (entry i)) →
    lengthOnly.MethodMoves method (fun i => N (entry i)) w (fun i => method.modulus (N (entry i)))
  small : ∀ (N : Sizes→Nat), (∀ i, 0 < N i) → Small N fun i => method.budget (N i)
def convLen (n : Nat) := 2*n-1
end
variable [z:Scalar] {scale:Nat→Nat} {P:Plan scale}
abbrev Signal := Nat→z.A

def Plan.Fixed (P:Plan scale) (m:Bool) (N:Nat→Nat) {X:Type}
    (t:Ty) (cl:Paint) (x:Nat→X→t.Cell) (y:Nat→X→Signal) : Prop :=
  ∃ (o:Prog false w w) (s:Prog m t (a (c cl))) (a b:CostWitness) (d:Nat), ∀ n,0<n →
    let u:=(n+2)^d
    let v:=exec o n
    v.val=P.modulus (N n) ∧ P.total a b N n+10*(n+2)≤u ∧ v.peak≤u ∧ v.valid ∧
      0<P.modulus (N n) ∧ P.modulus (N n)<8*N n^3 ∧ P.modulus (N n)≤u ∧
      ∀ k, let r:=exec s (x n k)
           r.valid ∧ r.peak≤u ∧ v.work+1+r.work≤P.total a b N n ∧ r.val=Tape.tab (N n) (y n k)

theorem Plan.Preparation.fixed (prep:P.Preparation) {m:Bool} {N:Nat→Nat} {X:Type}
    {t:Ty} {cl:Paint} {x:Nat→X→t.Cell} {y:Nat→X→Signal}
    (hk:lengthOnly.FreeWord (fun i=>N (entry i))) (h:∀ n,0<n→0<N n ∧ N n≤2*n)
    (task:(Bench.mk (m:=m) (fun i:Sizes×X=>i.1.val) t (fun i=>x i.1.val i.2)).MethodMoves
      P (fun i=>N i.1.val) (a (c cl)) (fun i=>Tape.tab (N i.1.val) (y i.1.val i.2))) :
    P.Fixed m N t cl x y := by
  obtain ⟨s,b,p,r⟩:=Can.unfold_bound task
  obtain ⟨o,a,q,ho⟩ := Can.unfold_bound (prep.order hk (fun i => (h _ i.2).1))
  let M i := N (entry i)
  have g : Small entry M := ((Small.const _ 2).mul (Small.self _)).mono fun i => (h _ i.2).2
  have H : Small entry (fun i=>P.total a b N (entry i)) :=
    (Small.const _ (a+1+b)).mul (((prep.small M (fun i => (h _ i.property).1)).trans g).add (.const _ 1))
  have hu := (Small.self entry).add (Small.const _ 2)
  have hp := ((Small.const _ 8).mul (g.pow 3)).mono
    (fun i => (P.modulusBound _ (h _ i.property).1).2 |> le_of_lt)
  obtain ⟨c,hc⟩ := (((H.add ((Small.const _ 10).mul hu)).max (hu.pow q)).max (hu.pow p)).max hp
  refine ⟨o,s,a,b,c,fun n hn => ?_⟩
  have hx : max (max (max (P.total a b N n + 10*(n+2)) ((n+2)^q)) ((n+2)^p)) (P.modulus (N n)) ≤
      (n+2)^c := hc ⟨n,hn⟩
  have h1 := Nat.max_le.mp hx
  have h2 := Nat.max_le.mp h1.1
  have h3 := Nat.max_le.mp h2.1
  have Ho := ho ⟨n,hn⟩
  have HH := P.modulusBound _ (h n hn).1
  exact ⟨Ho.result,h3.1,le_trans Ho.bound h3.2,Ho.valid,HH.1,HH.2,h1.2,
    fun i=>let hr:=r (⟨n,hn⟩,i); ⟨hr.valid,le_trans hr.bound h2.2,by
      apply le_trans (Nat.add_le_add (Nat.add_le_add_right Ho.time 1) hr.time)
      change a*(P.budget (N n)+1)+1+b*(P.budget (N n)+1)≤(a+1+b)*(P.budget (N n)+1)
      rw [Nat.add_mul,Nat.add_mul,Nat.one_mul];omega,hr.result⟩⟩

end
end OAI.PowerSaving.RAM.Bench

namespace OAI.PowerSaving.RAM.Bench
open AxisTensor Ty
noncomputable section
universe U
variable [z:Scalar] {ι:Type U} {m:Bool} {b:Bench m ι} {cl:Paint} {l:ι→Nat} {r:ι→Axes} {x:ι→Nat→z.A}
namespace AxisReels
theorem scatterView {t:Ty} {x:ι→Nat→Cell t} {N P : ι → Nat} {C : ι → Nat → Nat} (hn : b.FreeWord N) (hp : b.FreeWord P)
    (dst : (b.scan N).Now w fun e => C e.i e.j)
    (pick:(b.scan N).Now t fun e=>x e.i e.j) :
    b.Moves (fun i => P i + N i) (a t) fun i =>
      Tape.sow (P i) (N i) t.pad (fun j => (C i j, x i j)) := by
  exact (Can.sow (t := t) (v := fun i j => (C i j, x i j)) (uB := fun _ _ => 0)
    hp.toMoves hn.toMoves (dst.pair pick) hp.small hn.small).mono fun i => by rw [Bill.empty]; simp

end AxisReels
end
end OAI.PowerSaving.RAM.Bench
end
namespace OAI.PowerSaving.RAM
open Ty
universe U
theorem log_step (A j : Nat) : (A/2^j/2, A.log2 - (A/2^j).log2 + (if 1 < A/2^j then 1 else 0)) =
    (A/2^(j+1), A.log2 - (A/2^(j+1)).log2) := by
  have h : (A/2^j).log2≤A.log2 := by
    by_cases z : A/2^j=0
    · rw [z,log2_zero]; exact zero_le _
    exact (Nat.le_log2 (show A≠0 by intro t;rw [t,Nat.zero_div] at z;contradiction)).2
      (le_trans (Nat.log2_self_le z) (Nat.div_le_self _ _))
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  refine Prod.rEq rfl ?_
  dsimp only
  have d:=Nat.log2_def (A/2^j)
  change A.log2- _ + (if 2≤A/2^j then 1 else 0)=_
  split
  next p=>
    rw [ite_eq_left p] at d
    rw [d] at h ⊢
    rw [Nat.sub_add_eq,Nat.sub_add_cancel (Nat.le_sub_of_add_le (by rw [Nat.add_comm];exact h))]
  next p=>
    rw [ite_eq_right p] at d
    rw [d,Nat.div_eq_of_lt (Nat.lt_of_not_ge p),log2_zero];rfl

variable [Scalar] {ι : Type U} {m : Bool}
namespace Can
variable {s : Ty} {x : ι → Cell s} {B W A : ι → Nat}
theorem log2C (h : Can m B s w x A W) (hh : Small B A) (ha : Dom W A) : Can m B s w x (fun i => (A i).log2) W := by
  have hA := hh.reindex (During.i (n := A))
  exact weaken (congr (snd (loop (uB := fun _ _ => 0)
    (v := fun i j => (A i / 2^j, (A i).log2 - (A i / 2^j).log2)) h (congr (pair h (wc 0)) fun i => by simp)
    (congr (pair (wdiv (fst (snd second)) (wc 2) (hA.mono fun d => le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)))
      (wadd (snd (snd second)) (wlt (wc 1) (fst (snd second))) (hA.mono fun d =>
        le_trans (le_of_eq (congrArg Prod.snd (log_step (A d.i) d.j))) (le_trans (sub_le _ _) (Nat.log2_le_self _)))))
      fun d => log_step (A d.i) d.j) hh)) fun i => by
        simp [Nat.div_eq_of_lt (Nat.lt_pow_self (by decide : 1 < 2) : A i < 2 ^ A i),log2_zero])
    ((((Dom.self W).add (Dom.self W)).add ha).trans (Dom.of_le fun i => by rw [Bill.empty];exact le_refl _))
end Can
namespace Bench
variable {b:Bench m ι} {n S:ι→Nat}
theorem polySweep {t:Ty} (h:b.PolyWord n) (f:ι→Nat→Cell t)
    (g:b.Computes t fun i=>f i 0)
    (k:∀{C:Bench m (During n)}, C.PolyReads b During.i → C.PolyWord During.j →
      C.Now t (fun d=>f d.i d.j) → C.Computes t fun d=>f d.i (d.j+1)) :
    b.Computes t fun i=>f i (n i) :=
  loop h f g (k (PolyReads.climbs b n f) (climbIndex h f) (tokenNow b n f))
theorem WordIn.logarithm (h : b.WordIn S n) (g : Small S n) : b.WordIn S fun i => (n i).log2 :=
  h.lin g (fun _ a => Can.log2C a h.small) (h.small.mono fun _ => Nat.log2_le_self _)
theorem FreeWord.logarithmM (h : b.FreeWord n) : b.Moves n w fun i => (n i).log2 :=
  Can.log2C (h.toMoves.anyCost (V := n)) h.small (Dom.self n)
end Bench
end OAI.PowerSaving.RAM
namespace OAI.PowerSaving.RAM.Bill
theorem append_total (f:Nat→Nat) (a b:Nat) :
    total f (a+b)=total f a+total (fun j=>f (a+j)) b := Ranges.cat f a b
end OAI.PowerSaving.RAM.Bill
namespace OAI.PowerSaving.RAM.SumRing
export Lean.Grind.Semiring (add_assoc add_comm add_zero mul_assoc zero_mul mul_zero one_mul mul_one
  left_distrib right_distrib pow_zero pow_succ pow_add pow_one pow_two one_pow
  ofNat_eq_natCast natCast_zero natCast_one natCast_succ natCast_mul natCast_add natCast_pow)
export Lean.Grind.CommSemiring (mul_comm mul_left_comm mul_pow)
export Lean.Grind.Ring (sub_eq_add_neg neg_mul mul_neg neg_add_cancel)
export Lean.Grind.Field (inv_mul_cancel mul_inv_cancel div_eq_mul_inv zero_ne_one inv_mul inv_one inv_inv inv_zero inv_eq_zero_iff)
attribute [scoped instance] Lean.Grind.Semiring.natCast
section
variable {A:Type} [Lean.Grind.Ring A]
theorem plus_zero (x:A):0+x=x:=(add_comm ..).trans (add_zero _)
theorem rotate (a b c d:A):a+b+(c+d)=a+c+(b+d):=by
  rw [add_assoc,←add_assoc b,add_comm b c,add_assoc c,←add_assoc]
section
open Lean.Grind.AddCommGroup
theorem minus_plus (x y:A):x-y+y=x:=sub_add_cancel
theorem apart {x y z:A} (h:x+y=z):x=z-y:=(sub_eq_iff.mpr h.symm).symm
theorem subnull {x y:A} (h:x-y=0):x=y:=sub_eq_zero_iff.mp h
theorem diagonal (x:A): x-x=0:=sub_self _
theorem opp (x:A): - -x=x:=neg_neg _
theorem neg_plus (x y:A): -(x+y)= -x+ -y:=neg_add ..
theorem oppminus (x y:A): -(x-y)=y-x:=neg_sub ..
end
theorem spread (a b c d:A):(a+b)-(c+d)=a-c+(b-d):=by
  symm;apply apart;rw [rotate,minus_plus,minus_plus]
theorem reverse_eq {x y z:A} (h:x-y=z):x=y+z:=by rw [←h,add_comm y,minus_plus]
theorem minusminus (x y:A):x-(x-y)=y:=by
  rw [sub_eq_add_neg,oppminus,add_comm,minus_plus]
theorem mminus (a b c:A):a*(b-c)=a*b-a*c:=by
  rw [sub_eq_add_neg,left_distrib,mul_neg,sub_eq_add_neg]
theorem two_add : (2:A)=1+1:=Lean.Grind.Semiring.ofNat_succ 1
theorem twomul (x:A): 2*x=x+x:=by rw [two_add,right_distrib,one_mul]
theorem zero_sub (x:A) : 0-x= -x := by rw [sub_eq_add_neg,plus_zero]
theorem add_cut (x y z:A):(x+z)-(y+z)=x-y:=by
  symm;apply apart;rw [←add_assoc,minus_plus]
end
variable {A:Type} [Lean.Grind.Field A]
theorem cancel {x y z:A} (h:z≠0) (e:z*x=z*y):x=y:=by
  rw [←one_mul x,←inv_mul_cancel h,mul_assoc,e,←mul_assoc,inv_mul_cancel h,one_mul]
theorem nonz {x y:A} (h:x≠0) (k:y≠0):x*y≠0 := fun e=>k (cancel h (e.trans (mul_zero _).symm))
end OAI.PowerSaving.RAM.SumRing
namespace OAI.PowerSaving.RAM.SumRing
private theorem alc {A:Type} [Lean.Grind.Ring A] (a b c:A):a+(b+c)=b+(a+c):=by
  rw [←add_assoc,add_comm a b,add_assoc]
theorem xlc (a b c:Nat):a^^^(b^^^c)=b^^^(a^^^c):=by
  rw [←Nat.xor_assoc,Nat.xor_comm a b,Nat.xor_assoc]
theorem xcancel (a b:Nat):a^^^(a^^^b)=b:=by
  rw [←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
macro "ac0" : tactic => do
  let bank := "sadd_assoc.sadd_comm.a.wplus_zero.sadd_zero.smul_assoc.cmul_comm.cmul_left_comm.smul_one.sone_mul.nadd_assoc.nadd_left_comm.nadd_comm.nzero_add.nadd_zero.nmul_assoc.nmul_left_comm.nmul_comm.nmul_one.none_mul.nxor_assoc.wxlc.nxor_comm.wxcancel.nxor_self.nzero_xor.nxor_zero"
  let empty := Lean.mkNullNode #[]
  let args : Lean.TSyntaxArray [`Lean.Parser.Tactic.simpStar,`Lean.Parser.Tactic.simpErase,`Lean.Parser.Tactic.simpLemma] :=
    (Lean.Syntax.splitNameLit bank.toRawSubstring).toArray.map fun r =>
      let k := Substring.Raw.Internal.front r
      let p := if k == 's' then `Lean.Grind.Semiring else if k == 'c' then `Lean.Grind.CommSemiring else
        if k == 'w' then `OAI.PowerSaving.RAM.SumRing else `Nat
      let n := if k == 'a' then ``alc else Lean.Name.str p (Substring.Raw.Internal.toString (Substring.Raw.Internal.drop r 1))
      ⟨Lean.Syntax.node3 .none `Lean.Parser.Tactic.simpLemma empty empty (Lean.mkCIdent n).raw⟩
  `(tactic| simp only [$args,*])
end OAI.PowerSaving.RAM.SumRing
open OAI.PowerSaving.RAM.SumRing
namespace Pro9.B10.Sparse
variable {F : Type} [Lean.Grind.Field F]

def root (L i : Nat) : F := Nat.cast L - 1 - 2*Nat.cast i
def gain (L i : Nat) (s : F) := (s + (2*Nat.cast i+1-Nat.cast L)) / (Nat.cast i+1)
def term (L : Nat) (s : F) : Nat → F
  | 0 => 1
  | j+1 => gain L j s * term L s j

def residue (L : Nat) (s : F) := term L s L
private abbrev t (L i j : Nat) : F := term L (root L i) j
theorem gain_num (A i j:F):A-1-2*i+(2*j+1-A)=2*(j-i):=by
  calc
    _ = ((A-1)+(2*j+1))-(2*i+A) := (spread (A-1) (2*j+1) (2*i) A).symm
    _ = _ := by
      rw [add_comm (2*j) 1,←add_assoc,minus_plus,add_comm A (2*j),add_cut,mminus]
private theorem vanish {L i j : Nat} (h:i<j) : (t L i j:F) = 0 := by
  induction j with
  | zero =>exact False.elim (Nat.not_lt_zero _ h)
  | succ j ih =>
    rw [t,term,gain,root,gain_num]
    by_cases q:i=j
    · subst i;rw [diagonal,mul_zero,div_eq_mul_inv,zero_mul,zero_mul]
    · have z:=ih (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) q)
      unfold t root at z;rw [z,mul_zero]

variable (nz : ∀ j:Nat, (Nat.cast j:F)+1 ≠ 0)
include nz
omit nz in
theorem residue_at {L i : Nat} (h:i<L) : (residue L (root L i):F) = 0 := vanish h

theorem clean {L : Nat} {s : F} (h:∀i<L,s≠root L i) : residue L s≠0 := by
  have v (j:Nat) (p:j≤L) : term L s j≠0 := by
    induction j with
    | zero => rw [term]; exact Ne.symm zero_ne_one
    | succ j ih =>
      have h0:=h j p
      have g:=gain_num (Nat.cast L:F) (Nat.cast j) (Nat.cast j)
      rw [diagonal,mul_zero] at g
      have v:s+(2*Nat.cast j+1-Nat.cast L)≠0:=fun q=>h0 ((apart q).trans (apart g).symm)
      have w:(Nat.cast j+1:F)⁻¹≠0:=by
        intro q;have e:=inv_mul_cancel (nz j);rw [q,zero_mul] at e;exact zero_ne_one e
      rw [term,gain,div_eq_mul_inv]
      exact nonz (nonz v w) (ih (le_of_lt p))
  exact v L (le_refl _)
end Pro9.B10.Sparse

namespace OAI.PowerSaving.RAM
class Venue where
  K : Type
  law : Lean.Grind.Field K
attribute [reducible] Venue.K Venue.law
attribute [instance] Venue.law
variable [F:Venue]
@[reducible] instance (priority := low) fieldScalar : Scalar :=
  ⟨F.K,0,1,(·+·),(·-·),(·*·),Inv.inv⟩

namespace Venue
abbrev P (f:Nat→F.K) (n:Nat) : F.K := Ranges.prod f n
theorem unit (f:Nat→F.K) : P f 0=1 := rfl
theorem times (f:Nat→F.K) (n:Nat) : P f (n+1)=P f n * f n := rfl
end Venue

namespace Venue
class Char0 : Prop where
  inj : ∀ {a b:Nat}, (Nat.cast a:F.K)=Nat.cast b → a=b
variable [Char0]
theorem cast_inj {a b:Nat} : (Nat.cast a:F.K)=Nat.cast b ↔ a=b :=
  ⟨Char0.inj, congrArg _⟩
theorem cast_nz {n:Nat} : (Nat.cast n:F.K)≠0 ↔ n≠0 := by
  rw [←show (Nat.cast 0:F.K)=0 from natCast_zero]
  exact not_congr cast_inj
theorem den (j:Nat) : (Nat.cast j:F.K)+1≠0 := by
  rw [←show (Nat.cast (j+1):F.K)=Nat.cast j+1 from natCast_succ j]
  exact cast_nz.2 (Nat.succ_ne_zero j)
end Venue
theorem SumRing.two_ne_zero [Venue.Char0] : (2:F.K)≠0:=by
  rw [ofNat_eq_natCast 2];exact Venue.cast_nz.2 (by decide : 2≠0)

open Ty
variable {ι:Type _} {m:Bool} {B W:ι→Nat} {s:Ty} {x:ι→Cell s} {cl:Paint} {f:ι→F.K}
theorem PolyCan.neg (h:PolyCan m B W s (c cl) x f) :
    PolyCan m B W s (c cl) x (fun i=> -f i) :=
  (Can.sub .zero h).congr fun _=>zero_sub _
theorem Can.neg (h:Can m B s (c cl) x f W) : Can m B s (c cl) x (fun i=> -f i) W :=
  (Can.sub .zero h).congr fun _=>zero_sub _
theorem Can.natC (n:Nat) : Can m B s sc x (fun _=>(Nat.cast n:F.K)) W := by
  induction n with
  | zero => exact zero.congr fun _=>(natCast_zero (α:=F.K)).symm
  | succ n ih => exact (add ih one).congr fun _=>(natCast_succ n).symm
namespace Bench
theorem Computes.cast {c:Bench m ι} {N:ι→Nat} (h:c.PolyWord N) : c.Computes sc fun i=>(Nat.cast (N i):F.K) :=
  polySweep (t:=sc) h (fun _ j=>(Nat.cast j:F.K)) (Can.zero.congr fun _=>natCast_zero.symm)
    fun _ _ a=>((a.toPoly _).add Can.one).congr fun _=>(natCast_succ _).symm
theorem FreeWord.numeralM {b:Bench m ι} {n:ι→Nat} (h:b.FreeWord n) :
    b.Moves n sc fun i=>(Nat.cast (n i):F.K) := by
  refine sweep (t:=sc) h (fun _ j=>(Nat.cast j:F.K))
    (Can.zero.congr fun _=>(natCast_zero (α:=F.K)).symm) ?_
  intro _ _ _ _ v
  exact (v.add Can.one).congr fun d=>(natCast_succ d.j).symm
end Bench
end OAI.PowerSaving.RAM

namespace OAI.PowerSaving.RAM.Venue
section
variable {R:Type} [Lean.Grind.Ring R]
def S {X:Type} [OfNat X 0] [Add X] (f:Nat→X) (n:Nat) := Ranges.fold 0 (·+·) f n
instance : Ranges.Law (0:R) (·+·):=⟨add_zero,add_assoc,add_comm⟩
instance {X:Type} [Lean.Grind.CommRing X] : Ranges.Law (1:X) (·*·):=⟨mul_one,mul_assoc,mul_comm⟩
theorem start (f:Nat→R) : S f 0=0 := rfl
theorem next (f:Nat→R) (n:Nat) : S f (n+1)=S f n + f n := rfl
theorem cat (f:Nat→R) (n k:Nat) :
    S f (n+k)=S f n + S (fun j=>f (n+j)) k := Ranges.cat f n k
theorem blocks (f:Nat→R) (a b:Nat) :
    S f (a*b)=S (fun i=>S (fun j=>f (i*b+j)) b) a := Ranges.blocks f a b
theorem _root_.Pro8.Hinge.liftS [F:Venue] (f:Nat→Nat) (n:Nat):
    (Nat.cast (Bill.total f n):F.K)=S (fun i=>(Nat.cast (f i):F.K)) n :=
  Ranges.push (fun x:Nat=>(Nat.cast x:F.K)) natCast_zero natCast_add f n
theorem S_congr {n:Nat} {f g:Nat→R} (e:∀i<n,f i=g i) : S f n=S g n := Ranges.congr e
theorem S_zero (n:Nat) : S (fun _=>(0:R)) n=0 := Ranges.empty n
theorem S_add (f g:Nat→R) (n:Nat) : S (fun i=>f i+g i) n=S f n+S g n := Ranges.merge f g n
theorem S_mul (f:Nat→R) (n:Nat) (c:R) : S f n*c=S (fun i=>f i*c) n := Ranges.push (·*c) (zero_mul _) (fun _ _=>right_distrib ..) f n
theorem S_lmul (c:R) (f:Nat→R) (n:Nat) : c*S f n=S (fun i=>c*f i) n := Ranges.push (c*·) (mul_zero _) (fun _ _=>left_distrib ..) f n
theorem S_comm (f:Nat→Nat→R) (n m:Nat) :
    S (fun i=>S (f i) m) n=S (fun j=>S (fun i=>f i j) n) m := Ranges.flip f n m
theorem S_delta (f:Nat→R) (k n:Nat) :
    S (fun j=>if j=k then f j else 0) n=if k<n then f k else 0 := Ranges.delta f k n
theorem S_antidiag (f:Nat→R)(r j n:Nat):
    S (fun s=>if r+s=j then f s else 0) n=if r≤j ∧ j-r<n then f (j-r) else 0:=by
  by_cases h:r≤j
  · have e (s:Nat):r+s=j ↔ s=j-r:=by omega
    simp only [h,true_and,e,S_delta]
  have e (s:Nat):r+s≠j:=by omega
  simp [e,h,S_zero]
theorem S_pick {f:Nat→R} {k n:Nat} (h:k<n) (p:∀j<n,j≠k→f j=0) : S f n=f k := Ranges.pick h p
theorem S_sub (a b:Nat→R) (n:Nat) : S (fun j=>a j-b j) n = S a n-S b n := by
  induction n with
  | zero=>rw [start,start,start,diagonal]
  | succ n ih=>rw [next,next,next,ih,spread]
theorem S_null {n:Nat} {f:Nat→R} (h:∀i<n,f i=0):S f n=0:=(S_congr h).trans (S_zero _)
end
variable [F:Venue]
theorem P_congr {n:Nat} {f g:Nat→F.K} (e:∀i<n,f i=g i) : P f n=P g n := Ranges.congr e
theorem P_front (f:Nat→F.K) (n:Nat) : P f (n+1)=f 0*P (fun i=>f (i+1)) n := by
  induction n with
  | zero => rw [times,unit,unit,one_mul,mul_one]
  | succ n ih => rw [times,ih,times,mul_assoc]
theorem P_one (n:Nat) : P (fun _=>1) n = 1 := Ranges.empty n
theorem P_mul (f g:Nat→F.K) (n:Nat) : P (fun i=>f i*g i) n=P f n*P g n := Ranges.merge f g n
theorem P_nz {f:Nat→F.K} {n:Nat} (e:∀i<n,f i≠0) : P f n≠0 := by
  induction n with
  | zero => rw [unit];exact Ne.symm zero_ne_one
  | succ n ih =>
    rw [times]
    exact nonz (ih fun i h=>e i (lt_succ_of_lt h)) (e n (Nat.lt_succ_self _))
end OAI.PowerSaving.RAM.Venue
section
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Venue
variable [F:Venue]
namespace Pro8.Shear
def chi (f x y:Nat) : F.K := P (fun i=>if x.testBit i && y.testBit i then -1 else 1) f
theorem chi_swap (f x y:Nat) : chi f x y=chi f y x :=
  P_congr fun _ _=>by rw [Bool.and_comm]
end Pro8.Shear
namespace Pro8.Slab
open Shear
theorem chi_trunc (n x y:Nat) : chi n (x%2^n) y=chi n x y := by
  refine P_congr fun i hi=>?_
  simp [Nat.testBit_mod_two_pow,hi]
theorem chi_div (n r x y:Nat) :
    chi (n+r) x y=chi n x y*chi r (x/2^n) (y/2^n) := by
  induction r with
  | zero=>simp only [Nat.add_zero,chi,unit,mul_one]
  | succ r ih=>
    unfold chi at *
    rw [←Nat.add_assoc,times,ih,times,mul_assoc]
    simp only [Nat.testBit_div_two_pow,Nat.add_comm n]
end Pro8.Slab
end
namespace OAI.PowerSaving
open RAM RAM.Venue ReelKit
variable [F:Venue]
abbrev Line := Nat→F.K
def WHT.walshLine (k:Nat) (x:Line) : Line := fun j=>
  S (fun l=>P (fun t=>if j.testBit t && l.testBit t then (-1:F.K) else 1) k*x l) (2^k)
theorem Spectral.invPower (x:F.K) (n:Nat) : x⁻¹^n=(x^n)⁻¹ := by
  induction n with
  | zero => rw [pow_zero,pow_zero,inv_one]
  | succ n ih => rw [pow_succ,pow_succ,ih,inv_mul]
namespace AxisTensor
abbrev IdxMat := Nat→Nat→F.K
def idxApply (n:Nat) (A:IdxMat) (x:Line) : Line :=
  fun i=>S (fun j=>A i j*x j) n
abbrev blockRippleMat : Nat→IdxMat:=Pro8.Shear.chi
def blockRipple (k:Nat) (x:Line) : Line := idxApply (2^k) (blockRippleMat k) x
end AxisTensor

end OAI.PowerSaving

namespace OAI.PowerSaving.RAM.Venue
variable {R:Type} [Lean.Grind.Ring R]
theorem S_lens (f:Nat→R) (p q:Nat→Nat) (test:Nat→Prop) [DecidablePred test] {n m:Nat}
    (left:∀k<m,p k<n ∧ test (p k) ∧ q (p k)=k)
    (right:∀j<n,test j→q j<m ∧ p (q j)=j) :
    S (fun j=>if test j then f j else 0) n=S (fun k=>f (p k)) m := Ranges.lens f p q test left right
theorem S_prefix (f:Nat→R){m n:Nat}(h:m≤n):S (fun j=>if j<m then f j else 0) n=S f m:=
  S_lens f id id (·<m) (fun _ a=>⟨lt_of_lt_of_le a h,a,rfl⟩) (fun _ _ a=>⟨a,rfl⟩)
end OAI.PowerSaving.RAM.Venue
namespace OAI.PowerSaving
open RAM Venue ReelKit
variable [F:Venue]
namespace AxisTensor
open PowBlock
def idxOne : IdxMat := fun i j=>if j=i then 1 else 0
def axisKron (r : Axes) (X : Nat → IdxMat) : Nat → IdxMat
  | 0 => fun _ _ => 1
  | j+1 => fun i k => axisKron r X j (i/r j) (k/r j) * X j (i%r j) (k%r j)

end AxisTensor
end OAI.PowerSaving
namespace OAI.PowerSaving.AxisTensor
open RAM Venue ReelKit Stroke Reel PowBlock
variable [F:Venue]
attribute [local simp] one_mul zero_mul mul_zero mul_one add_zero
attribute [local simp] plus_zero

theorem idxApply_congr {n:Nat} (A:IdxMat) {x y:Line} (e:∀j<n,x j=y j) (i:Nat) :
    idxApply n A x i=idxApply n A y i := S_congr fun j hj=>by rw [e j hj]
theorem idxApply_idxOne {n i:Nat} (x:Line) (hi:i<n) : idxApply n idxOne x i=x i := by
  refine Eq.trans ?_ ((S_delta x i n).trans (ite_eq_left hi))
  exact S_congr fun j _=>by unfold idxOne;split <;> simp_all
theorem axisKron_idxOne {r : Axes} {l : Nat} (h : Splits r l) :
    ∀ i < extent r l, ∀ k < extent r l, axisKron r (fun _ => idxOne) l i k = idxOne i k := by
  induction l with
  | zero =>
    intro i hi k hk
    simp [extent] at hi hk;subst i;subst k;simp [axisKron,idxOne]
  | succ l ih =>
    intro i hi k hk
    simp only [axisKron]
    rw [ih (h.cut l.le_succ) _ (h.div_lt hi) _ (h.div_lt hk)]
    simp only [idxOne]
    have e : (k / r l = i / r l ∧ k % r l = i % r l) ↔ k=i :=
      ⟨fun ⟨a,b⟩ => by rw [← Nat.div_add_mod k (r l),← Nat.div_add_mod i (r l),a,b], by rintro rfl; simp⟩
    by_cases a:k / r l = i / r l <;> simp [←e,a]

theorem axisKron_apply_join (s : Axes) (X : Nat→IdxMat) (l : Nat)
    (x : Line) {a b : Nat} (hb : b<s l) :
    idxApply (extent s (l+1)) (axisKron s X (l+1)) x (a*s l+b) =
      idxApply (extent s l) (axisKron s X l)
        (fun k => idxApply (s l) (X l) (fun j => x (k*s l+j)) b) a := by
  simp only [idxApply,extent]
  rw [blocks]
  refine S_congr fun k hk => ?_
  rw [S_lmul]
  refine S_congr fun j hj => ?_
  have hj' := hj
  simp only [axisKron,DigitArith.div_join hb,DigitArith.mod_join hb,
    DigitArith.div_join hj',DigitArith.mod_join hj']
  exact mul_assoc ..
end OAI.PowerSaving.AxisTensor
namespace OAI.PowerSaving.AxisTensor
open RAM Venue
def shiftedAxes (s : Axes) (a : Nat) : Axes := fun j => s (a+j)
theorem extent_append (s : Axes) (a : Nat) :
    ∀ b, extent s (a+b)=extent s a*extent (shiftedAxes s a) b
  | 0 => by simp [extent]
  | b+1 => by
    rw [←Nat.add_assoc a b 1,extent,extent,extent_append s a b]
    simp only [shiftedAxes]
    exact Nat.mul_assoc ..
theorem axisKron_split [F:Venue] (s:Axes) (X:Nat→IdxMat) (a b i j:Nat) :
    let e:=extent (shiftedAxes s a) b
    axisKron s X (a+b) i j=axisKron s X a (i/e) (j/e) *
      axisKron (shiftedAxes s a) (fun k=>X (a+k)) b (i%e) (j%e) := by
  induction b generalizing i j with
  | zero => simp [extent,axisKron,mul_one]
  | succ b ih =>
    dsimp only
    rw [←Nat.add_assoc a b 1]
    simp only [axisKron]
    rw [ih]
    simp only [extent,shiftedAxes,Nat.div_div_eq_div_mul,mul_assoc]
    rw [Nat.mul_comm (extent (shiftedAxes s a) b) (s (a+b))]
    simp only [Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod]
end OAI.PowerSaving.AxisTensor

namespace Pro9.B10.Sparse
open OAI.PowerSaving.RAM Venue
variable [F:Venue]
def predict (L:Nat) (s:F.K) := S (term L s) L
end Pro9.B10.Sparse

namespace OAI.PowerSaving.RAM
variable [F:Venue]
scoped instance : Std.Associative (fun (x y:F.K)=>x*y) := ⟨mul_assoc⟩
scoped instance : Std.Commutative (fun (x y:F.K)=>x*y) := ⟨mul_comm⟩
scoped instance : Std.Associative (fun (x y:F.K)=>x+y) := ⟨add_assoc⟩
scoped instance : Std.Commutative (fun (x y:F.K)=>x+y) := ⟨add_comm⟩
end OAI.PowerSaving.RAM
namespace OAI.PowerSaving.AxisTensor
open RAM Venue ReelKit Stroke Reel PowBlock
variable [F:Venue]
def sample (s t:PowBlock) (x:Line) :=
  blockRipple t.height (fun k=>x (t.row k)) s.seat

end OAI.PowerSaving.AxisTensor

namespace OAI.PowerSaving.RAM.SumRing
export Venue (S S_mul S_lmul S_add S_congr S_sub S_null S_pick S_comm)
end OAI.PowerSaving.RAM.SumRing
