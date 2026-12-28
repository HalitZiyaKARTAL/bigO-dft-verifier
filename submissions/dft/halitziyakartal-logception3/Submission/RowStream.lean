prelude
import Submission.CubeCalls

open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing
open Venue hiding cat start
universe u
open Nat (le_trans le_of_lt le_refl lt_of_lt_of_le pow_le_pow_right two_pow_pos)
open Nat (le_add_right le_mul_of_pos_left mul_le_mul_left le_of_add_right_le)

namespace Pro8.Stream238
section
open JointSelector Bare ChargedChart MixedLifts JordanProduct
open Hinge (chunk)
set_option maxHeartbeats 1400000
noncomputable section
-- StreamStep
/- A polynomial reader for the two score tables. -/
variable [σ:Venue]

def guard (j k:Nat) (w:Op):Op:=if j≤k ∧ k≤j+1 then w else 0

def next (s:Option Bool) (r y c i:Nat) (a b e:Op):Op:=
 let u:=a+guard y c e
 let v:=b-guard c y e
 if s=none then b else if r=0 then (if i=0 then a else 0)
 else if i=0 then (if s.getD false then u else (2:σ.K)⁻¹ • (u+v))
 else if i=r then (2:σ.K)⁻¹ • (u-v) else 0

theorem next_sum (s:Option Bool) (r y c i:Nat) (a b e:Nat→Op) (m:Nat):
 S (fun j=>next s r y c i (a j) (b j) (e j)) m=
 next s r y c i (S a m) (S b m) (S e m):=by
 have g (y c:Nat):S (fun j=>guard y c (e j)) m=guard y c (S e m):=by
   unfold guard
   by_cases h:y≤c ∧ c≤y+1 <;> simp [h,S_zero]
 simp only [next]
 split <;> repeat' first | split | solve | simp only [S_add,S_sub,Op.sum_smul,g,S_zero]

theorem next_mul (s:Option Bool) (r y c i:Nat) (a b e w:Op):
 next s r y c i a b e*w=next s r y c i (a*w) (b*w) (e*w):=by
 have g (y c:Nat):guard y c e*w=guard y c (e*w):=by
   unfold guard
   split <;> rfl
 simp only [next]
 split <;> repeat' first | split | solve | simp only [Op.smul_mul,right_distrib,Op.sub_mul,g,zero_mul]
 
theorem next_scale (s:Option Bool) (r y c i:Nat) (a b e:σ.K) (w:Op):
 next s r y c i (a • w) (b • w) (e • w) =
 (if s=none then b else if r=0 then (if i=0 then a else 0)
  else Walk.blend (s.getD false) r i (a+Walk.gate y c e) (b-Walk.gate c y e)) • w:=by
 have z:(0:σ.K) • w=0:=Op.point fun _ _=>zero_mul _
 have g (y c:Nat):guard y c (e • w)=Walk.gate y c e • w:=by
   unfold guard Walk.gate
   split <;> simp [z]
 have p (a b:σ.K):(a+b) • w=a • w+b • w:=Op.point fun _ _=>right_distrib ..
 have q (a b:σ.K):(a-b) • w=a • w-b • w:=by
   apply Op.point
   intro f j
   change (a-b)*w f j=a*w f j-b*w f j
   rw [mul_comm,mminus,mul_comm _ a,mul_comm _ b]
 simp only [next,g,Walk.blend]
 split <;> repeat' first | split | solve | simp only [p,q,z,Op.smul_mul_smul]
omit σ
theorem block {a b i j:Nat} (x:i<a) (y:j<b):i*b+j<a*b:=by
 apply lt_of_lt_of_le (Nat.add_lt_add_left y _)
 rw [←Nat.succ_mul]
 exact Nat.mul_le_mul_right _ x

theorem quotient {b j:Nat} (i:Nat) (h:j<b):(i*b+j)/b=i:=by
 rw [Nat.mul_comm,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h,Nat.zero_add]

theorem remain {b j:Nat} (i:Nat) (h:j<b):(i*b+j)%b=j:=by
 rw [Nat.mul_comm,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

def states (d t:Nat):=(d+1)*((2*t+1)*(t+1))
def slot (m t i r y p:Nat):=(r*((2*t+1)*(t+1))+(y*(t+1)+p))*m+i
variable {m d t i r y p:Nat}
theorem fits (hi:i<m) (hr:r≤d) (hy:y≤2*t) (hp:p≤t):slot m t i r y p<states d t*m:=
 block (block (Nat.lt_succ_of_le hr) (block (Nat.lt_succ_of_le hy) (Nat.lt_succ_of_le hp))) hi

def applyAt (m t j:Nat) {α:Type} (F:Nat→Nat→Nat→Nat→α):α:=
 let k:=j/m
 let l:=k%((2*t+1)*(t+1))
 F (j%m) (k/((2*t+1)*(t+1))) (l/(t+1)) (l%(t+1))

theorem read_slot (hi:i<m) (hy:y≤2*t) (hp:p≤t) {α:Type}
 (F:Nat→Nat→Nat→Nat→α):applyAt m t (slot m t i r y p) F=F i r y p:=by
 have b:=Nat.lt_succ_of_le hp
 have c:=block (Nat.lt_succ_of_le hy) b
 unfold applyAt slot
 simp only [quotient _ hi,remain _ hi,quotient _ c,remain _ c,quotient _ b,remain _ b]

def advance (p j:Nat):=if j=0 then p else p+1
def done (s:Option Bool) (h r:Nat):Prop:=h=0 ∧ r≠0 ∧ s≠none
instance doneDec (s:Option Bool) (h r:Nat):Decidable (done s h r):=by unfold done;infer_instance
include σ
def edge (s:Option Bool) (h r k:Nat) (a:Op) (l:Nat):Op:=if l=k then (if done s h r then 0 else a) else 0
def accept (s:Option Bool) (h r:Nat) (w:Op):Op:=if done s h r then 0 else w
theorem edge_sum {s:Option Bool}{n k:Nat}(hk:k<n) (h r:Nat) (a:Op) (w:Nat→Op):
 S (fun l=>edge s h r k a l*w l) n=a*accept s h r (w k):=by
 rw [S_pick hk fun l _ hl=>by rw [edge,ite_eq_right hl,zero_mul]]
 unfold edge accept
 rw [ite_eq_left rfl]
 split <;> simp [zero_mul,mul_zero]
end
end

section
open JointSelector Bare ChargedChart MixedLifts JordanProduct Shear
open Hinge (chunk)
set_option maxHeartbeats 1800000
noncomputable section
section
variable [σ:Venue]
section
-- StreamWord
abbrev Letters:=Nat→Nat→Nat→Nat→Op
variable (A:Letters) (s:Option Bool) (L t:Nat)

def grade (L t x:Nat) (s:Option Bool) (h r y:Nat):σ.K:=
 match s with
 |none=>1
 |some z=>Walk.tree L t x z h r y

theorem grade_step (x h r y:Nat):
 grade L t x s (h+1) r y=
   let c:=t-(h+1)
   let z:=grade L t x s h
   let i:=chunk L x h
   if s=none then z r y else if r=0 then (if i=0 then z r (y+2) else 0) else
     Walk.blend (s.getD false) r i (z r (y+2)+Walk.gate y c (z (r-1) (c+1)))
       (z r y-Walk.gate c y (z (r-1) (c+1))):=by
 cases s
 · rfl
 simp only [grade,Walk.tree,Option.getD,reduceCtorEq,ite_false]

def route (i:Nat) (x:Nat):Nat→Nat→Op
 |0,_=>1
 |h+1,p=>
   let a:=chunk L x h
   A i h p a*route i x h (advance p a)

def weighted (i h p r y:Nat):Op:=
 S (fun x=>grade L t x s h r y • route A L i x h p) (2^(L*h))

theorem sameWord {x z h:Nat} (e:∀j<h,chunk L x j=chunk L z j) (i p r y:Nat):
 grade L t x s h r y=grade L t z s h r y ∧
 route A L i x h p=route A L i z h p:=by
 induction h generalizing p r y with
 | zero=>cases s <;> simp [grade,Walk.tree,route]
 | succ h ih=>
   have a:=ih (fun j hj=>e _ (by omega))
   simp only [grade_step,route,e h (by omega),(a p r (y+2)).1,(a p r y).1,
    (a p (r-1) (t-(h+1)+1)).1,(a (advance p (chunk L z h)) r y).2,and_self]

theorem pushWord (i h p r y:Nat) {a x:Nat} (ha:a<2^L) (hx:x<2^(L*h)):
 let z:=a*2^(L*h)+x
 let c:=t-(h+1)
 let Q:=A i h p a
 let q:=advance p a
 let w (r y:Nat):=Q*(grade L t x s h r y • route A L i x h q)
 grade L t z s (h+1) r y • route A L i z (h+1) p=
 next s r y c a (w r (y+2)) (w r y) (w (r-1) (c+1)):=by
 intro z c Q q w
 have hhigh:chunk L z h=a:=by rw [chunk,field,show z=a*2^(L*h)+x from rfl,quotient a hx,Nat.mod_eq_of_lt ha]
 have low (j:Nat)(hj:j<h):chunk L z j=chunk L x j:=by
   have lt:=Nat.mul_le_mul_left L hj
   rw [Nat.mul_succ] at lt
   rw [chunk,←field_trunc lt,remain a hx];rfl
 have w0 (r y:Nat): w r y=grade L t z s h r y • (Q*route A L i z h q):=by
   have v:=sameWord A s L t low i q r y
   unfold w
   rw [v.1,v.2,Op.mul_smul]
 rw [w0,w0,w0,next_scale,grade_step,route]
 simp only [hhigh]
 rfl

theorem weighted_succ (i h p r y:Nat):
 let c:=t-(h+1)
 let w (a r y:Nat):=A i h p a*weighted A s L t i h (advance p a) r y
 weighted A s L t i (h+1) p r y=
 S (fun a=>next s r y c a (w a r (y+2)) (w a r y) (w a (r-1) (c+1))) (2^L):=by
 intro c w
 unfold weighted
 rw [Nat.mul_succ,Nat.add_comm (L*h),Nat.pow_add,blocks]
 refine S_congr fun a ha=>?_
 unfold w weighted
 rw [S_lmul,S_lmul,S_lmul,←next_sum]
 exact S_congr fun x hx=>pushWord A s L t i h p r y ha hx

theorem weighted_zero (i p r y:Nat):weighted A s L t i 0 p r y=accept s 0 r 1:=by
 have z:(0:σ.K) • (1:Op)=0:=Op.point fun _ _=>zero_mul _
 cases s <;> by_cases h:r=0 <;> simp [weighted,grade,Walk.tree,route,h,accept,done,S,Ranges.fold,Op.smul_one,z] <;> exact plus_zero _

def transition (m h i r y p a l:Nat):Op:=
 let c:=t-(h+1)
 let k (r y:Nat):=slot m t i r y (advance p a)
 let w (r y:Nat):=edge s h r (k r y) (A i h p a) l
 next s r y c a (w r (y+2)) (w r y) (w (r-1) (c+1))

def row (m h z l:Nat):Op:=applyAt m t z fun i r y p=>
 S (fun a=>transition A s t m h i r y p a l) (2^L)

variable {m a d:Nat}
variable (C:Chart (states d t*m) a t)

theorem eval (shape:∀h z l,C.factor h z l=row A s L t m h z l)
 (h i p r y:Nat) (hi:i<m) (hr:r≤d) (hy:y≤2*(t-h)) (hp:p≤t-h) (ht:h≤t):
 accept s h r (word C h (slot m t i r y p))=weighted A s L t i h p r y:=by
 induction h generalizing r y p with
 | zero=>rw [word,weighted_zero]
 | succ h ih=>
   have atSlot (l:Nat):C.factor h (slot m t i r y p) l=
     S (fun a=>transition A s t m h i r y p a l) (2^L):=by
     rw [shape,row,read_slot hi (by omega) (by omega)]
   rw [accept,ite_eq_right (by unfold done;omega),word,weighted_succ]
   simp only [atSlot,S_mul]
   rw [S_comm]
   refine S_congr fun j _=>?_
   simp only [transition,next_mul,next_sum]
   have hq:advance p j≤t-h:=by unfold advance;split <;> omega
   have ev (r y:Nat) (hr:r≤d) (hy:y≤2*(t-h)):
     S (fun l=>edge s h r (slot m t i r y (advance p j)) (A i h p j) l * word C h l)
        (states d t*m)=A i h p j * weighted A s L t i h (advance p j) r y:=by
     rw [edge_sum (fits hi hr (by omega) (by omega)),ih _ r y hr hy hq (by omega)]
   rw [ev _ _ hr (by omega),ev _ _ hr (by omega),ev _ _ (by omega) (by omega)]

def endpoint (m d t:Nat)(B:Nat→Op)(z:Nat):Op:=
 if z/m =d*((2*t+1)*(t+1)) then B (z%m) else 0

theorem consume (B:Nat→Op)
 (shape:∀h z l,C.factor h z l=row A s L t m h z l)
 (last:∀z,C.weight z=endpoint m d t B z) (ht:0<t):
 C.output=S (fun i=>weighted A s L t i t 0 d 0*B i) m:=by
 rw [Chart.output,blocks]
 have hd:d*((2*t+1)*(t+1))<states d t:=by
   exact block (Nat.lt_succ_self d) (Nat.mul_pos (Nat.succ_pos (2*t)) (Nat.succ_pos t))
 rw [S_pick hd fun j _ hne=>by
   rw [←S_zero m]
   exact S_congr fun i hi=>by rw [last,endpoint,quotient _ hi,ite_eq_right hne,mul_zero]]
 refine S_congr fun i hi=>?_
 rw [last,endpoint,remain _ hi,quotient _ hi,ite_eq_left rfl]
 have e:=eval A s L t C shape t i 0 d 0 hi (le_refl _) (Nat.zero_le _) (Nat.zero_le _) (le_refl _)
 rw [accept,ite_eq_right (by unfold done;omega)] at e
 simp only [slot,Nat.zero_mul,Nat.add_zero] at e
 rw [e]
end

section
-- StreamChart
theorem zeroR (x:Op):Commute x 0:=by rw [Commute,mul_zero,zero_mul]
theorem addR {x a b:Op}(ha:Commute x a)(hb:Commute x b):Commute x (a+b):=by
 rw [Commute,left_distrib,right_distrib,ha.eq,hb.eq]
theorem scaleR (z:σ.K) {x a:Op}(ha:Commute x a):Commute x (z • a):=by
 rw [Commute,Op.smul_mul,Op.mul_smul,ha.eq]

theorem nextR {x a b e:Op}(s:Option Bool)(r y c j:Nat)(ha:Commute x a)(hb:Commute x b)(he:Commute x e):
 Commute x (next s r y c j a b e):=by
 have g (c y:Nat):Commute x (guard c y e):=by unfold guard;split;exact he;exact zeroR _
 have u:=addR ha (g y c)
 have v:=hb.sub_right (g c y)
 simp only [next]
 split
 · exact hb
 split
 · split;exact ha;exact zeroR _
 split
 · split;exact u;exact scaleR _ (addR u v)
 split;exact scaleR _ (u.sub_right v);exact zeroR _

theorem edgeR {s:Option Bool}{x w:Op}(h r k l:Nat)(a:Commute x w):Commute x (edge s h r k w l):=by
 unfold edge;split
 · split;exact zeroR _;exact a
 exact zeroR _

variable {m d a L t:Nat} {A:Letters} {B:Nat→Op}

theorem rowR {x:Op} (s:Option Bool) {h z:Nat} (l:Nat) (hi:z<states d t*m)
 (ha:∀i p j,i<m→p≤t→j<2^L→Commute x (A i h p j)):
 Commute x (row A s L t m h z l):=by
 have hm:0<m:=by cases m with | zero=>simp at hi | succ _=>exact Nat.succ_pos _
 unfold row applyAt
 refine Commute.sum_right _ _ _ fun j hj=>?_
 simp only [transition]
 have g:=ha (z%m) (z/m%((2*t+1)*(t+1))%(t+1)) j
             (Nat.mod_lt _ hm) (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))) hj
 exact nextR _ _ _ _ _ (edgeR _ _ _ _ g) (edgeR _ _ _ _ g) (edgeR _ _ _ _ g)

theorem endpointR {x:Op} {z:Nat} (hi:z<states d t*m)
 (hb:∀i<m,Commute x (B i)):
 Commute x (endpoint m d t B z):=by
 have hm:0<m:=by cases m with | zero=>simp at hi | succ _=>exact Nat.succ_pos _
 unfold endpoint
 split;exact hb _ (Nat.mod_lt _ hm);exact zeroR _

structure Apart (A:Letters)(B:Nat→Op)(m d L t a:Nat):Prop where
 ff : ∀h k i p j i' p' j', h<k→k<t→i<m→p≤t→j<2^L→i'<m→p'≤t→j'<2^L→
    Commute (A i h p j) (A i' k p' j')
 fw : ∀h i p j k,h<t→i<m→p≤t→j<2^L→k<m→Commute (A i h p j) (B k)
 tf : ∀h k z i p j,h≤t→k<t→z<states d t*m→i<m→p≤t→j<2^L→
    Commute (sign (states d t*m) a h z) (A i k p j)
 tw : ∀h z i,h≤t→z<states d t*m→i<m→Commute (sign (states d t*m) a h z) (B i)

def build (f:Apart A B m d L t a)(s:Option Bool):Chart (states d t*m) a t where
 factor:=row A s L t m
 weight:=endpoint m d t B
 ff h k z y z' y' hk kt hz _ hz' _:=by
   refine rowR s y' hz' fun i p j hi hp hj=>Commute.symm ?_
   exact rowR s y hz fun i' p' j' hi' hp' hj'=>(f.ff h k i' p' j' i p j hk kt hi' hp' hj' hi hp hj).symm
 fw h z y u ht hz _ hu:=by
   refine endpointR hu fun i hi=>Commute.symm ?_
   exact rowR s y hz fun i' p' j' hi' hp' hj'=>(f.fw h i' p' j' i ht hi' hp' hj' hi).symm
 tf h k z u v ht kt hz hu _:=rowR s v hu fun i p j=>f.tf h k z i p j ht kt hz
 tw h z u ht hz hu:=endpointR hu fun i=>f.tw h z i ht hz

theorem contract (f:Apart A B m d L t a)(s:Option Bool)(ht:0<t):
 let C:=build f s
 let W:=finish C
 let E:=Path.iter C.earlier t C.marker
 W*E+E*W=(2:σ.K)^(t+1) •
   S (fun i=>S (fun x=>grade L t x s t d 0 • (route A L i x t 0*B i)) (2^(L*t))) m:=by
 intro C W E
 rw [show W*E+E*W=_ from charge C,consume A s L t C B (fun _ _ _=>rfl) (fun _=>rfl) ht]
 simp only [weighted,S_mul,Op.smul_mul]
end

section
-- StreamGroups

def test (s:Option Bool) (h r g v:Nat):σ.K:=if v=g then (if done s h r then 0 else 1) else 0

def gateStep (s:Option Bool) (h t r y p j v:Nat):σ.K:=
 let c:=t-(h+1)
 let k (r y:Nat):=r*((2*t+1)*(t+1))+(y*(t+1)+advance p j)
 let w (r y:Nat):σ.K:=test s h r (k r y) v
 if s=none then w r y else if r=0 then (if j=0 then w r (y+2) else 0)
 else Walk.blend (s.getD false) r j (w r (y+2)+Walk.gate y c (w (r-1) (c+1)))
  (w r y-Walk.gate c y (w (r-1) (c+1)))

variable {m d t a i k:Nat}
theorem edge_case {s:Option Bool} (hi:i<m) (hk:k<m) (h r g v:Nat)(w:Op):
 edge s h r (g*m+i) w (v*m+k)=test s h r g v • (if k=i then w else 0):=by
 have e:v*m+k=g*m+i ↔ v=g ∧ k=i:=by
   constructor
   · intro z
     exact ⟨by rw [←quotient v hk,z,quotient g hi],by rw [←remain v hk,z,remain g hi]⟩
   rintro ⟨rfl,rfl⟩;rfl
 have z (w:Op):(0:σ.K) • w=0:=Op.point fun _ _=>zero_mul _
 unfold edge test
 simp only [e]
 by_cases h:v=g <;> by_cases b:k=i <;> simp [h,b,z] <;> split <;> simp [Op.smul_one,z]
variable (A:Letters) (s:Option Bool) (L:Nat)

def coeff (s:Option Bool) (h t u v j:Nat):σ.K:=
 gateStep s h t (u/((2*t+1)*(t+1))) (u%((2*t+1)*(t+1))/(t+1)) (u%(t+1)) j v

theorem row_case (hi:i<m) (hk:k<m) (h u v:Nat):
 row A s L t m h (u*m+i) (v*m+k)=
 S (fun j=>coeff s h t u v j • (if k=i then A i h (u%(t+1)) j else 0)) (2^L):=by
 unfold row applyAt
 simp only [remain _ hi,quotient _ hi,Nat.mod_mul_left_mod]
 refine S_congr fun j _=>?_
 simp only [transition,slot,edge_case hi hk,next_scale]
 rfl

def paired (A:Letters)(m d t a h u v j:Nat):Op:=
 S (fun i=>sign (states d t*m) a (h+1) (u*m+i)*sign (states d t*m) a h (v*m+i)*
    A i h (u%(t+1)) j) m

def grouped (A:Letters)(s:Option Bool)(L m d t a:Nat):Op:=
 S (fun h=>S (fun u=>S (fun v=>S
  (fun j=>coeff s h t u v j • paired A m d t a h u v j) (2^L)) (states d t)) (states d t)) t

variable {B:Nat→Op}
theorem link_case (f:Apart A B m d L t a) (hi:i<m) (h u v:Nat):
 S (fun k=>link (build f s) h (u*m+i) (v*m+k)) m=
 S (fun j=>coeff s h t u v j •
  (sign (states d t*m) a (h+1) (u*m+i)*sign (states d t*m) a h (v*m+i)*
   A i h (u%(t+1)) j)) (2^L):=by
 rw [S_pick hi]
 · simp only [link,build,row_case A s L hi hi,ite_true,S_lmul,Op.mul_smul]
 intro k hk hne
 have z (c:σ.K):c • (0:Op)=0:=Op.point fun _ _=>mul_zero _
 simp only [link,build,row_case A s L hi hk,ite_eq_right hne,z,S_zero,mul_zero]

theorem grouped_eq (f:Apart A B m d L t a):
 (build f s).earlier=grouped A s L m d t a:=by
 unfold Chart.earlier grouped
 refine S_congr fun h _=>?_
 unfold stage
 rw [blocks]
 refine S_congr fun u _=>?_
 simp only [blocks]
 rw [S_comm]
 refine S_congr fun v _=>?_
 simp only [paired,←Op.sum_smul]
 conv=>rhs;rw [S_comm]
 exact S_congr fun i hi=>link_case A s L f hi h u v
end

section
open Bench Ty Label Label.Panel Label.Motion
section
-- StreamPaid

def home (m d t:Nat):=states d t*m*t+d*((2*t+1)*(t+1))*m
omit σ in
theorem home_room (m d t:Nat):home m d t+m≤states d t*m*(t+1):=by
 have z:d*((2*t+1)*(t+1))<states d t:=
   block (Nat.lt_succ_self d) (Nat.mul_pos (Nat.succ_pos (2*t)) (Nat.succ_pos t))
 rw [home,Nat.add_assoc,←Nat.succ_mul,Nat.mul_succ]
 exact Nat.add_le_add_left (Nat.mul_le_mul_right _ z) _

variable {m a d L t n:Nat} {A:Letters} {B:Gains}

theorem finish_eq (f:Apart A (gain n B) m d L t a) (s:Option Bool):
 finish (build f s)=weighed a (home m d t) m n B:=by
 rw [finish,blocks]
 have hd:d*((2*t+1)*(t+1))<states d t:=
   block (Nat.lt_succ_self d) (Nat.mul_pos (Nat.succ_pos (2*t)) (Nat.succ_pos t))
 rw [S_pick hd fun j _ hne=>by
   rw [←S_zero m]
   exact S_congr fun i hi=>by simp only [build,endpoint,quotient _ hi,ite_eq_right hne,zero_mul]]
 refine S_congr fun i hi=>?_
 simp only [build,endpoint,quotient _ hi,remain _ hi,ite_true,JordanProduct.sign,JordanProduct.bit,home,Nat.add_assoc]

def fee (t s e f:Nat):Nat:=
 let h:=2*t*f+(t+1)*s
 h+2*e+(2*e+h)

section
variable [Venue.Char0] {ι:Type u} {mode:Bool} {cl:Paint} {r:Port} {bank:Bank r ι}
 {hdr:Ty} {head:ι→hdr.Cell}
 {K U V M D W T R H G J sf ef:ι→Nat} {letters:ι→Letters} {pay:ι→Gains}

theorem pathPaid (s:Option Bool)
 (g:Ready (antimix mode bank head) K V)
 (top:(antimix mode bank head).FreeWord W)
 (slots:(antimix mode bank head).FreeWord M)
 (len:(antimix mode bank head).FreeWord T)
 (high:(antimix mode bank head).FreeWord D)
 (size:(antimix mode bank head).FreeWord K)
 (width:(antimix mode bank head).FreeWord fun i=>states (R i) (T i)*M i)
 (place:(antimix mode bank head).FreeWord fun i=>home (M i) (R i) (T i))
 (positive:∀i,0<T i)
 (sep:∀i,Apart (letters i) (gain (K i-D i) (pay i)) (M i) (R i) (H i) (T i) (W i))
 (fit:∀i,W i+states (R i) (T i)*M i*(T i+1)≤K i-D i)
 (space:∀i,D i+M i≤K i/2)
 (zero:∀i j y,M i≤j→pay i j y=0)
 (signal:Signal (antimix mode bank head) M D K pay)
 (startCube:CliffordCNOT.Signed mode cl bank (fun i=>states (R i) (T i)*M i) (fun i _=>sf i))
 (endCube:CliffordCNOT.Signed mode cl bank M (fun i _=>ef i))
 (links:Executes mode cl bank (fun i=>2^K i) head
   (fun i=>grouped (letters i) s (H i) (M i) (R i) (T i) (W i)) U G):
 Executes mode cl bank (fun i=>2^K i) head
   (fun i=>S (fun j=>S (fun x=>grade (H i) (T i) x s (T i) (R i) 0 •
    (route (letters i) (H i) j x (T i) 0*gain (K i-D i) (pay i) j)) (2^(H i*T i))) (M i))
   (fun i=>routeWork (T i) (2^K i) (U i))
   (fun i=>fee (T i) (Slab.rows (K i) (states (R i) (T i)*M i)*sf i)
    (Slab.rows (K i) (M i)*ef i) (G i)):=by
 let C i:=build (sep i) s
 let J i:=states (R i) (T i)*M i
 have cap i:W i+J i*T i+J i≤K i-D i:=by
   rw [Nat.add_assoc,←Nat.mul_succ]
   exact fit i
 have init:Executes mode cl bank (fun i=>2^K i) head (fun i=>(C i).marker)
     (fun i=>3*2^K i) (fun i=>Slab.rows (K i) (J i)*sf i):=by
   have eq i:(C i).marker=Slab.slab (W i) (J i):=by
     unfold Chart.marker JordanProduct.layer Slab.slab
     refine S_congr fun j _=>?_
     change JordanWigner.generator (W i) (J i*0+j) * 1=_
     rw [Nat.mul_zero,Nat.zero_add,mul_one]
   simp only [eq]
   have h:=Slab.signed (head:=head) (k:=K) (n:=J) (a:=W)
     (fun i=>by have:=cap i;omega) g.hw g.tools.power top width startCube
   simp only [one_mul] at h
   exact h
 have useLinks:Executes mode cl bank (fun i=>2^K i) head (fun i=>(C i).earlier) U G:=by
   simp only [C,grouped_eq]
   exact links
 have h:=PathPaid.execute g.hw len useLinks init
 have f:=Motion.paid (W:=pay) g top slots place high size
     (fun i=>by rw [Nat.add_assoc];exact Nat.le_trans (Nat.add_le_add_left (home_room ..) _) (fit i))
     space slots (fun _=>le_refl _) zero signal endCube
 refine Tree.unscalePair g.hw (len.add (.wc 1)) (Bare.chain f h) (Bare.chain h f) ?_
 intro i
 rw [←finish_eq (sep i) s]
 exact contract (sep i) s (positive i)
end
end

-- StreamSigns

def unitSign (s:Option Bool)(j:Nat):σ.K:=if s=none then 1 else if j=0 then 1 else -1

def orient (s:Option Bool)(A:Letters):Letters:=fun i h p j=>unitSign s j • A i h p j

theorem Apart.oriented {A:Letters} {B:Nat→Op} {m d L t a:Nat} (f:Apart A B m d L t a)(s:Option Bool):
 Apart (orient s A) B m d L t a where
 ff h k i q j i' q' j' x y u v w r g e:=
   (scaleR _ (scaleR _ (f.ff h k i q j i' q' j' x y u v w r g e)).symm).symm
 fw h i p j k x y u v w:=(scaleR _ (f.fw h i p j k x y u v w).symm).symm
 tf h k z i p j x y u v w r:=scaleR _ (f.tf h k z i p j x y u v w r)
 tw:=f.tw

theorem oriented (s:Option Bool)(A:Letters)(L i x h p:Nat):
 route (orient s A) L i x h p=
 Venue.P (fun j=>unitSign s (chunk L x j)) h • route A L i x h p:=by
 induction h generalizing p with
 |zero=>exact (Op.smul_one 1).symm
 |succ h ih=>
  rw [route,route,Venue.times]
  simp only [orient,ih,Op.smul_mul,Op.mul_smul]
  rw [←Op.smul_mul_smul,mul_comm]

theorem noTax (A:Letters)(L i x h p:Nat):
 route (orient none A) L i x h p=route A L i x h p:=by
 rw [oriented]
 simp only [unitSign,ite_true,P_one,Op.smul_one]

theorem taxed (s:Bool)(A:Letters)(c:Panel)(i x:Nat):
 route (orient (some s) A) c.L i x c.t 0=c.tax x • route A c.L i x c.t 0:=by
 rw [oriented]
 rfl
end
end
end
end
end Pro8.Stream238

section
open OAI.PowerSaving RAM
open Nat (le_trans le_of_lt le_refl mul_le_mul_left mul_le_mul_right two_pow_pos)
namespace Pro8.Stream238
open Hinge CounterSupport
-- DenseRadix
/- Dense upper marks. The unused digits of the alphabet represent
   unrestricted data. No per-position carry bit is needed. -/

structure Dense where
  L:Nat
  J:Nat
namespace Dense
variable (v:Dense)

def r:=2*v.L+3+v.J
def P:=2^v.r
def M:=2^v.L*2^v.J
def Q:=v.P-v.M
def t:=3*(2^v.L-1)
def bits:=v.r*v.t
def mark (i p letter:Nat):=v.Q+letter+2^v.L*chunk v.J i p
def off (x j:Nat):=chunk v.r x j+1-v.Q
def clean (n x:Nat):Bool:=decide (Bill.total (v.off x) n=0)
def plain (x:Nat):Bool:=v.clean v.t x
def card:=Rank.before v.plain (2^v.bits)

theorem split:v.P=(8*2^v.L)*v.M:=by
  unfold P r M
  rw [show 8=2^3 by rfl,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
  congr 1;omega
theorem reserve:2*v.t*v.M≤v.P:=by
  rw [v.split];exact mul_le_mul_right _ (by unfold t;omega)
theorem posM:0<v.M:=Nat.mul_pos (two_pow_pos _) (two_pow_pos _)
theorem span:v.Q+v.M=v.P:=by
  have z:v.M≤v.P:=by rw [v.split];exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (two_pow_pos _))
  exact Nat.sub_add_cancel z
theorem pos:0<v.Q:=by
  have e:=le_trans (mul_le_mul_right v.M (show 2≤8*2^v.L by have:=two_pow_pos v.L;omega))
    (Nat.le_of_eq v.split.symm)
  have:=v.posM;have:=v.span;omega

theorem mark_lt {a:Nat} (i p:Nat) (h:a<2^v.L):v.mark i p a<v.P:=by
  have e:=mul_le_mul_left (2^v.L) (show chunk v.J i p+1≤2^v.J from Nat.mod_lt _ (two_pow_pos _))
  rw [Nat.mul_succ] at e
  rw [←v.span]
  unfold mark M;omega
theorem marked (i p a:Nat):v.Q≤v.mark i p a:=by unfold mark;omega

theorem read_letter {a:Nat} (i p:Nat) (h:a<2^v.L):
    (v.mark i p a-v.Q)%2^v.L=a:=by
  rw [mark,Nat.add_assoc,Nat.add_sub_cancel_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
theorem read_chunk {a:Nat} (i p:Nat) (h:a<2^v.L):
    (v.mark i p a-v.Q)/2^v.L=chunk v.J i p:=by
  rw [mark,Nat.add_assoc,Nat.add_sub_cancel_left,Nat.add_mul_div_left _ _ (two_pow_pos _),
    Nat.div_eq_of_lt h,Nat.zero_add]

theorem clean_iff (n x:Nat):v.clean n x=true ↔ ∀j<n,chunk v.r x j<v.Q:=by
  unfold clean
  rw [decide_eq_true_eq]
  induction n with
  | zero=>simp [Bill.total,Ranges.first]
  | succ n ih=>
    change Bill.total (v.off x) n+v.off x n=0↔_
    rw [Nat.add_eq_zero_iff,ih]
    unfold off
    constructor
    · rintro ⟨w,h⟩ j l
      by_cases e:j=n
      · subst j;omega
      exact w j (by omega)
    intro w
    exact ⟨fun j h=>w j (by omega),by have:=w n (by omega);omega⟩

theorem plain_iff (x:Nat):v.plain x=true ↔ ∀j<v.t,chunk v.r x j<v.Q:=v.clean_iff _ _
end Dense
end Pro8.Stream238

namespace Pro8.Stream238.Dense
open Hinge Walk Label
-- DenseRead
/- A reverse-order label decoder. Reverse addresses count positive
   letters strictly above the current position, matching Stream238.route. -/
variable (v:Dense)
def pick (x j:Nat):=chunk v.L x j
def cell (w j:Nat):=chunk v.r w j
def tail (x j:Nat):=active v.L x v.t-active v.L x j
def write (i x w j:Nat):=
  if v.pick x j=0 then v.cell w j else v.mark i (v.tail x (j+1)) (v.pick x j)
def middle (i x w:Nat):=pack v.r v.t (v.write i x w)
def quiet (x w z:Nat):Prop:=∀j<v.t,v.pick x j=0→v.cell w j=v.cell z j
def tag (y j:Nat):=if v.cell y j<v.Q then 0 else (v.cell y j-v.Q)%2^v.L
def unpacked (y:Nat):=pack v.L v.t (v.tag y)
def extract (y j:Nat):=
  if v.tag y j=0 then 0 else
    2^(v.J*v.tail (v.unpacked y) (j+1))*((v.cell y j-v.Q)/2^v.L)
def decode (y:Nat):=Bill.total (v.extract y) v.t
def site (m y:Nat):=min (m-1) (v.decode y)

theorem write_lt (i x w j:Nat):v.write i x w j<2^v.r:=by
  unfold write
  split
  · exact inWord ..
  exact v.mark_lt _ _ (inWord ..)
theorem middle_lt (i x w:Nat):v.middle i x w<2^v.bits:=bound (v.write_lt i x w) _
theorem tag_lt (y j:Nat):v.tag y j<2^v.L:=by
  unfold tag;split;exact two_pow_pos _;exact Nat.mod_lt _ (two_pow_pos _)

variable {v} {w z x i j:Nat}
theorem digit (v:Dense) (i x w:Nat) (h:j<v.t):
    v.cell (v.middle i x w) j=v.write i x w j:=take (v.write_lt i x w) h
theorem paired (v:Dense) (i x w z:Nat):
    v.middle i x w=v.middle i x z ↔ v.quiet x w z:=by
  rw [←unpack (v.middle_lt i x w) (v.middle_lt i x z)]
  constructor
  · intro e j h a
    have t:v.cell (v.middle i x w) j=v.cell (v.middle i x z) j:=e j h
    rw [digit _ _ _ _ h,digit _ _ _ _ h,write,write,ite_eq_left a,ite_eq_left a] at t
    exact t
  intro e j h
  unfold middle; rw [take (v.write_lt i x w) h,take (v.write_lt i x z) h,write,write]
  split;exact e j h (by assumption);rfl

theorem flag (u:v.plain w=true) (i x:Nat) (h:j<v.t):
    v.tag (v.middle i x w) j=v.pick x j:=by
  rw [tag,digit _ _ _ _ h,write]
  split
  · rename_i p
    unfold cell;rw [p,ite_eq_left ((v.plain_iff _).mp u j h)]
  unfold pick;rw [ite_eq_right (Nat.not_lt_of_ge (v.marked ..)),v.read_letter _ _ (inWord ..)]

theorem recover (u:v.plain w=true) (i:Nat) (p:x<2^(v.L*v.t)):
    v.unpacked (v.middle i x w)=x:=by
  apply (unpack (bound (v.tag_lt _) v.t) p).mp
  intro j h;rw [take (v.tag_lt _) h]
  exact flag u i x h

theorem drop (v:Dense) (x:Nat) (h:j<v.t):
    v.tail x j=v.tail x (j+1)+(if v.pick x j=0 then 0 else 1):=by
  have k:active v.L x (j+1)≤active v.L x v.t:=by
    have l (n:Nat):v.t=j+1+n→active v.L x (j+1)≤active v.L x v.t:=by
      intro e;rw [e]
      unfold active Bill.total
      rw [Ranges.cat _ (j+1) n];exact Nat.le_add_right ..
    exact l (v.t-(j+1)) (by omega)
  have g:active v.L x (j+1)=active v.L x j+(if v.pick x j=0 then 0 else 1):=rfl
  unfold tail;omega

theorem retrieve (u:v.plain w=true) (i:Nat) (p:x<2^(v.L*v.t)) (h:j≤v.t):
    Bill.total (v.extract (v.middle i x w)) j+i%2^(v.J*v.tail x j)=
      i%2^(v.J*active v.L x v.t):=by
  induction j with
  | zero=>simp [tail,active,Bill.Prefix.start]
  | succ j ih=>
    rw [←ih (by omega),Bill.Prefix.step,extract,flag u i x h,recover u i p,digit _ _ _ _ h,write,
      drop v x h]
    split
    · simp only [Nat.add_zero]
    rw [v.read_chunk _ _ (show v.pick x j<2^v.L from inWord ..),walk_prefix]
    omega

def Wide (v:Dense) (m:Nat):Prop:=m≤2^(v.J*2^v.L)

theorem read {m:Nat} (u:v.plain w=true) (p:x<2^(v.L*v.t)) (hi:i<m)
    (z:v.Wide m) (g:2^v.L≤active v.L x v.t):v.decode (v.middle i x w)=i:=by
  have r:=retrieve u i p (le_refl v.t)
  have l:=Nat.lt_of_lt_of_le hi (le_trans z
    (Nat.pow_le_pow_right (by decide:0<2) (mul_le_mul_left v.J g)))
  rw [tail,Nat.sub_self,Nat.mul_zero,Nat.pow_zero,Nat.mod_one,Nat.add_zero,Nat.mod_eq_of_lt l] at r
  exact r

theorem chosen {m:Nat} (u:v.plain w=true) (p:x<2^(v.L*v.t)) (hi:i<m)
    (z:v.Wide m) (g:2^v.L≤active v.L x v.t):v.site m (v.middle i x w)=i:=by
  rw [site,read u p hi z g,Nat.min_eq_right (by omega)]

theorem unique {m r:Nat} (u:v.plain w=true) (u':v.plain z=true)
    (p:x<2^(v.L*v.t)) (p':r<2^(v.L*v.t)) (hi:i<m) (hj:j<m)
    (a:v.Wide m) (g:2^v.L≤active v.L x v.t) (e:v.middle i x w=v.middle j r z):
    i=j ∧ x=r ∧ v.quiet x w z:=by
  have f:=(recover u i p).symm.trans ((congrArg v.unpacked e).trans (recover u' j p'))
  subst r
  have h:=(read u p hi a g).symm.trans ((congrArg v.decode e).trans (read u' p hj a g))
  subst j
  exact ⟨rfl,rfl,(v.paired ..).mp e⟩
end Pro8.Stream238.Dense
end

section
open Nat (le_of_lt le_refl le_trans two_pow_pos)
namespace Pro8.Stream238.Arm
open JointSelector Bare ChargedChart MixedLifts JordanProduct Shear Label Label.Panel
set_option maxHeartbeats 1500000
noncomputable section
-- DenseArm
/- Upper marks and matrix units on the existing private XOR rails.
   'front' writes the query stripes, 'back' reads them in reverse.
   Adapted from Native2 PencilData. -/
variable [σ:Venue] (c:Panel) (v:Dense) (p:Route)
structure Match:Prop where
  r:c.r=v.r
  L:c.L=v.L

def swap (i j a d e:Nat):Prop:=
  e<v.Q ∧ d=(if a=0 then e else v.mark i j a)
def valid (i j a d e:Nat):Prop:=match p with
  | .free=> (a=0 ↔ d=e)
  | .coded false=>swap v i j a d e
  | .coded true=>swap v i j a e d
open scoped Classical
def elem (i h j a d e:Nat):Op:=
  if valid v p i j a d e then c.dir i a h (c.LHS p d e) (RHS p d e) else 0
def edge (i h j a d e:Nat):Op:=elem c v p i h j a d e*(c.token h d e).gate
def letters (i h j a:Nat):Op:=S (fun d=>S (edge c v p i h j a d) c.P) c.P
open Resolver DigitArith

variable {c} {i l h k d e z w:Nat}
theorem elemL (hi:i<c.m) (hh:h<c.t) (hd:d<c.P) (he:e<c.P) (j a:Nat):
    Below c.start (elem c v p i h j a d e):=by
  unfold elem
  split
  · exact signL _ hi hh (lim p hd he).1 (lim p hd he).2
  intro u q r s
  rw [Commute,zero_mul,mul_zero]

theorem edgeL (hi:i<c.m) (hh:h<c.t) (hd:d<c.P) (he:e<c.P) (j a:Nat):
    Below c.top (edge c v p i h j a d e):=
  ((elemL v p hi hh hd he j a).mono (Nat.le_add_right ..)).mul
    (Digit.below _ (away hh))

variable [Venue.Char0]
theorem inter (hi:i<c.m) (hl:l<c.m) (u:h<k) (hk:k<c.t)
    (hd:d<c.P) (he:e<c.P) (hz:z<c.P) (hw:w<c.P) (j a j' a':Nat):
    Commute (edge c v p i h j a d e) (edge c v p l k j' a' z w):=by
  have hh:=Nat.lt_trans u hk
  have g:=elemL v p hi hh hd he j a
  have b:=elemL v p hl hk hz hw j' a'
  have x:Commute (elem c v p i h j a d e) (elem c v p l k j' a' z w):=by
    unfold elem
    split <;>split
    · exact other hi hl hh hk (Nat.ne_of_lt u) ..
    all_goals simp only [Commute,zero_mul,mul_zero]
  exact ((x.mul_right (Digit.free _ (Nat.le_add_right ..) _ g)).mul_left
    ((Digit.free _ (Nat.le_add_right ..) _ b).symm.mul_right
      (Digit.free _ (show c.start+c.r*h+c.r≤c.start+c.r*k by
      rw [Nat.add_assoc,←Nat.mul_succ];exact Nat.add_le_add_left (Nat.mul_le_mul_left _ u) _) _
        (Digit.below _ (le_refl _)))))

theorem ff (hi:i<c.m) (hl:l<c.m) (u:h<k) (hk:k<c.t) (j a j' a':Nat):
    Commute (letters c v p i h j a) (letters c v p l k j' a'):=by
  refine Commute.sum_left _ _ _ fun d hd=>Commute.sum_left _ _ _ fun e he=>?_
  refine Commute.sum_right _ _ _ fun z hz=>Commute.sum_right _ _ _ fun w hw=>?_
  exact inter v p hi hl u hk hd he hz hw j a j' a'

theorem fw (i h:Nat) (hl:l<c.m) (j a:Nat):
    Commute (letters c v p i h j a) (Bare.K c.f (c.pos l)):=by
  have g:Below c.start (Bare.K c.f (c.pos l)):=below_K (le_trans (fit hl)
    (le_trans (show c.n≤c.rack.cap from Nat.le_add_right ..) (Nat.le_add_right ..)))
  refine Commute.sum_left _ _ _ fun d _=>Commute.sum_left _ _ _ fun e _=>?_
  refine Commute.mul_left ?_ (Digit.free _ (Nat.le_add_right ..) _ g).symm
  unfold elem;split
  · exact privateK c hl ..
  rw [Commute,mul_zero,zero_mul]

omit [Venue.Char0] in
theorem low (hi:i<c.m) (hk:h<c.t) (j a:Nat):Below c.top (letters c v p i h j a):=by
  intro k l x y
  exact Commute.sum_left _ _ _ fun _ hd=>Commute.sum_left _ _ _ fun _ he=>
    edgeL v p hi hk hd he j a k l x y

theorem split (a:Nat) (q:c.top≤a):
    Apart (letters c v p) (fun i=>Bare.K c.f (c.pos i)) c.m c.d c.L c.t a:=by
  refine ⟨fun _ _ _ _ _ _ _ _ u hk hi _ _ hl _ _=>ff v p hi hl u hk ..,
    fun _ _ _ _ _ _ _ _ _ hl=>fw v p _ _ hl ..,?_,?_⟩
  · intro _ _ _ _ _ _ _ hk _ hi _ _
    exact ((low v p hi hk _ _).tag q _).symm
  intro _ _ _ _ _ hi
  have fit':c.n≤c.top:=le_trans (show c.n≤c.rack.cap from Nat.le_add_right ..)
    (le_trans (show c.rack.cap≤c.start from Nat.le_add_right ..) (Nat.le_add_right ..))
  exact ((below_K (fit hi)).tag (le_trans fit' q) _).symm

theorem splitGain (z:Nat) (B:Gains)
    (q:c.top+states c.d c.t*c.m*(c.t+1)≤z):
    Apart (letters c v p) (gain z B) c.m c.d c.L c.t c.top:=by
  have t:=split (c:=c) v p c.top (le_refl _)
  refine ⟨t.ff,?_,t.tf,?_⟩
  · intro _ _ _ _ _ hk hi _ _ _
    exact (low v p hi hk _ _).gain (le_trans (Nat.le_add_right ..) q) _
  intro h d i hh hd _
  refine tag_gain (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ?_ _) q) _
  exact Nat.lt_of_lt_of_le (different 0 hd (Nat.lt_succ_of_le hh))
    (by rw [JordanProduct.bit,Nat.add_zero];exact le_refl _)
end
end Pro8.Stream238.Arm
end

namespace Pro8.Stream238
open JointSelector Bare ChargedChart MixedLifts JordanProduct Shear
open Hinge (chunk)
set_option maxHeartbeats 1800000
noncomputable section
section
variable [σ:Venue]
open Bench Ty Label Label.Panel Label.Motion
open Resolver DigitArith 
-- StreamPin

namespace Wire
variable (c:Panel) (p:Route)
def stripe (c:Panel)(h x y:Nat):=h*c.q+(x*c.P+y)
def port (i h j x y:Nat):Pin:=
 ⟨c.locAt i j 0,c.locAt i j 1,stripe c h x y,c.switchOff p (stripe c h x y) j⟩

variable {c} {i h j x y:Nat}

omit σ in
theorem safe (hi:i<c.m)(hh:h<c.t)(hj:j≤c.d)(hx:x<c.P)(hy:y<c.P):
 c.rack.safe (port c p i h j x y):=
 ⟨entryBd hi hj (by decide) (Nat.zero_lt_of_lt hh),
  entryBd hi hj (by decide) (Nat.zero_lt_of_lt hh),lt_join hh (lt_join hx hy)⟩

theorem meaning [Venue.Char0] (hj:j≤c.d) (x y i h:Nat):
 (c.dock p).showAt (stripe c h x y) (port c p i h j x y)=
 c.dir i j (c.shard (stripe c h x y)) (c.hand p (stripe c h x y)) (c.glove p (stripe c h x y)):=by
 let r:=stripe c h x y
 rw [Dock.showAt]
 change (if c.switchOff p r j=0 then _ else _)=c.dir i j (c.shard r) (c.hand p r) (c.glove p r)
 by_cases g:j=0
 · rw [g,skip,switchOff,ite_eq_left rfl,ite_eq_right (by decide)]
 by_cases d:c.hand p r=c.glove p r
 · rw [d,same,switchOff,ite_eq_right g,ite_eq_left d,ite_eq_right (by decide)]
 rw [switchOff,ite_eq_right g,ite_eq_right d,ite_eq_left rfl]
 have k (u t:Nat):=beamAt (Nat.pos_of_ne_zero g) hj i u t
 refine Bare.H_compare c.rack.n fun z=>funext fun t=>?_
 rw [Rack.readDir,show c.rack.n=c.n from rfl,rd]
 unfold r at d ⊢
 simp only [Panel.dock,wrist,ite_eq_right d,port,Rack.light,Rack.shift,rack,k];rfl
def g (c:Panel):=states c.d c.t
variable (c) (v:Dense) (s:Option Bool)
open scoped Classical
def scalar (h u w j i x y:Nat):σ.K:=
 if Arm.valid v p i (u%(c.t+1)) j x y then coeff s h c.t u w j * unitSign s j else 0
def twin (h u w i:Nat):Op:=
 JordanProduct.sign (g c*c.m) c.top (h+1) (u*c.m+i) *
 JordanProduct.sign (g c*c.m) c.top h (w*c.m+i)
def raw (h u w j i x y:Nat) (on:Bool):Op:=
 let K:=port c p i h j x y
 let F:=scalar c p v s h u w j i x y • twin c h u w i
 let X:=if on then (Nat.cast K.p:σ.K) • F else F
 X*c.rack.raw K*(c.hook K.p).gate
variable {c} {u w:Nat}
theorem focus [Venue.Char0] (hi:i<c.m)(hh:h<c.t)(hj:j<2^c.L)(hx:x<c.P)(hy:y<c.P):
 (c.loom p).shuttle.couple (c.rack.whorl (raw c p v s h u w j i x y false))
  (c.rack.whorl (raw c p v s h u w j i x y true))=
 (coeff s h c.t u w j * unitSign s j) • (twin c h u w i*Arm.edge c v p i h (u%(c.t+1)) j x y):=by
 let F:=scalar c p v s h u w j i x y • twin c h u w i
 have eq:=reassemble (s:=c.loom p) (u:=port c p i h j x y)
   (safe p hi hh (by unfold d;omega) hx hy) F fun X hX=>
      scaleR _ ((hX.tag (le_refl _) _).mul_right (hX.tag (le_refl _) _))
 refine eq.trans ?_
 change F*((c.dock p).showAt (stripe c h x y) (port c p i h j x y) *
   (c.hook (stripe c h x y)).gate)=_
 rw [meaning p (by unfold d;omega)]
 have q:x*c.P+y<c.q:=lt_join hx hy
 simp only [F,scalar,Arm.edge,Arm.elem,hand,glove,hook,shard,a0,a1,stripe,
   div_join q,mod_join q,div_join hy,mod_join hy]
 split
 · rw [Op.smul_mul]
 rw [Op.zero_smul,zero_mul,zero_mul,mul_zero]
 exact (Op.point fun _ _=>mul_zero _).symm

def pile (c:Panel) (p:Route) (v:Dense) (s:Option Bool)(on:Bool):Op:=
 S (fun h=>S (fun u=>S (fun w=>S (fun j=>S (fun x=>S (fun y=>S
  (fun i=>raw c p v s h u w j i x y on) c.m) c.P) c.P) (2^c.L)) (g c)) (g c)) c.t

theorem reassembleAll [Venue.Char0] (c:Panel):
 (c.loom p).shuttle.couple (c.rack.whorl (pile c p v s false))
  (c.rack.whorl (pile c p v s true))=
 grouped (orient s (Arm.letters c v p)) s c.L c.m c.d c.t c.top:=by
 unfold pile grouped
 rw [Rack.gather,Rack.gather,Shuttle.linear]
 refine S_congr fun h hh=>?_
 rw [Rack.gather,Rack.gather,Shuttle.linear]
 refine S_congr fun u _=>?_
 rw [Rack.gather,Rack.gather,Shuttle.linear]
 refine S_congr fun w _=>?_
 rw [Rack.gather,Rack.gather,Shuttle.linear]
 refine S_congr fun j hj=>?_
 unfold paired orient Arm.letters
 simp only [S_lmul,←Op.sum_smul,Op.mul_smul,←Op.smul_mul_smul]
 rw [Rack.gather,Rack.gather,Shuttle.linear]
 conv=>rhs;rw [S_comm]
 refine S_congr fun x hx=>?_
 rw [Rack.gather,Rack.gather,Shuttle.linear]
 conv=>rhs;rw [S_comm]
 refine S_congr fun y hy=>?_
 rw [Rack.gather,Rack.gather,Shuttle.linear]
 exact S_congr fun i hi=>focus p v s hi hh hj hx hy
end Wire

-- StreamMesh

namespace Wire
open JordanWigner (generator skew)
variable (c:Panel) (p:Route) (v:Dense) (s:Option Bool)
def base (h w:Nat):=g c*c.m*h+w*c.m
def gap (u w:Nat):=(g c+u-w)*c.m
def qTable (h u w j x y:Nat)(on:Bool):Gains:=fun i k=>
 if i=k then if i<c.m then
  let z:=scalar c p v s h u w j i x y
  if on then (Nat.cast (stripe c h x y):σ.K)*z else z
 else 0 else 0
def castRow (h j x y z i:Nat):=if i<c.m then c.rack.row (port c p i h j x y) z else 0
def bend (h u w j x y:Nat):Op:=
 pull (castWire (c.top+base c h w+gap c u w) (gap c u w) c.rack.span c.rack.n (castRow c p h j x y))
def unit (h u w j x y:Nat) (on:Bool):Op:=
 let E:=bend c p h u w j x y
 let A:=fired c.top (base c h w) (gap c u w)
    (meshSeed c.top (base c h w) (gap c u w) (qTable c p v s h u w j x y on))
 (-(E*A*E*(c.hook (stripe c h x y)).gate))
variable {c} {i h u w j x y:Nat}
omit σ in
theorem ge (u:Nat) (hw:w<g c):c.m≤gap c u w:=
 Nat.le_mul_of_pos_left _ (by omega)
omit σ in
theorem hit (h u:Nat)(hw:w<g c):
 base c h w+gap c u w=g c*c.m*(h+1)+u*c.m:=by
 rw [base,gap,Nat.add_assoc,←Nat.add_mul, Nat.add_sub_of_le (by omega),Nat.add_mul,Nat.mul_succ,Nat.add_assoc]
omit σ in
theorem room (hh:h<c.t)(hu:u<g c)(hw:w<g c):
 base c h w+gap c u w+gap c u w≤g c*c.m*(c.t+3):=by
 rw [hit h u hw,Nat.mul_add _ c.t 3]
 have a:g c*c.m*(h+1)≤g c*c.m*c.t:=Nat.mul_le_mul_left (g c*c.m) hh
 have b:=Nat.mul_le_mul_right c.m (le_of_lt hu)
 have e:gap c u w≤g c*c.m+g c*c.m:=by
   rw [gap,←Nat.add_mul]
   exact Nat.mul_le_mul_right _ (by omega)
 omega

omit σ in
theorem cast_bound (hh:h<c.t)(hj:j<2^c.L)(hx:x<c.P)(hy:y<c.P)
 (z i:Nat):castRow c p h j x y z i<2^c.rack.n:=by
 unfold castRow
 split
 · exact Rack.rowL (safe (j:=j) p (by assumption) hh (by unfold d;omega) hx hy) _
 exact Nat.two_pow_pos _

theorem unit_eq [Venue.Char0] (hh:h<c.t)(hw:w<g c)(hj:j<2^c.L)(hx:x<c.P)(hy:y<c.P)(on:Bool):
 unit c p v s h u w j x y on=
 S (fun i=>raw c p v s h u w j i x y on) c.m:=by
 have bound:∀z,z<2^c.rack.span→∀i,i<gap c u w→castRow c p h j x y z i<2^c.rack.n:=
    fun z _ i _=>cast_bound p hh hj hx hy z i
 have low:c.rack.n+c.rack.span≤c.top:=(c.loom p).room.via (c.loom p).top
 dsimp only [unit]
 have Sneg (f:Nat→Op) (n:Nat): -(S f n)=S (fun i=> -(f i)) n:=by
    induction n with
    | zero=>rw [Venue.start,Venue.start,Lean.Grind.AddCommGroup.neg_zero]
    | succ n ih=>rw [Venue.next,Venue.next,neg_plus,ih]
 rw [firedMesh,mesh,S_lmul,S_mul,S_mul,Sneg,←S_prefix _ (ge u hw)]
 refine S_congr fun i hi=>?_
 rw [S_pick hi]
 · rw [qTable,ite_eq_left rfl]
   by_cases a:i<c.m
   · have ne:base c h w+i≠base c h w+gap c u w+i:=by omega
     rw [ite_eq_left a,ite_eq_left a,Op.mul_smul,Op.smul_mul,bend,upperBend bound low hi hi,
       skew _ _ _ ne,neg_mul]
     have shift:Bare.pull (Motion.exchange c.rack.span c.rack.n (castRow c p h j x y) i)=c.rack.raw (port c p i h j x y):=by
       apply congrArg Bare.pull
       funext b
       simp only [Motion.exchange,castRow,ite_eq_left a]
     have ns (v:σ.K) (x:Op):v • (-x)= -(v • x):=Op.point fun _ _=>mul_neg ..
     rw [hit h u hw]
     cases on <;> simp only [raw,twin,JordanProduct.sign,JordanProduct.bit,
       Op.smul_mul,←Op.smul_mul_smul,neg_mul,ns,opp,ite_true,Bool.false_eq_true,ite_false,base,Nat.add_assoc,shift] <;> rfl
   rw [ite_eq_right a,ite_eq_right a,Op.zero_smul,mul_zero,zero_mul,zero_mul,Lean.Grind.AddCommGroup.neg_zero]
 intro k _ ne
 rw [qTable,ite_eq_right (Ne.symm ne),Op.zero_smul]

def units (c:Panel)(p:Route)(v:Dense)(s:Option Bool)(on:Bool):Op:=
 S (fun h=>S (fun u=>S (fun w=>S (fun j=>S (fun x=>S
  (fun y=>unit c p v s h u w j x y on) c.P) c.P) (2^c.L)) (g c)) (g c)) c.t

theorem pile_eq [Venue.Char0] (c:Panel)(on:Bool):
 units c p v s on=pile c p v s on:=by
 refine S_congr fun h hh=>S_congr fun _ _=>S_congr fun w hw=>S_congr fun j hj=>
    S_congr fun x hx=>S_congr fun y hy=>?_
 exact unit_eq p v s hh hw hj hx hy on

theorem meshFull [Venue.Char0] (c:Panel):
 (c.loom p).shuttle.couple (c.rack.whorl (units c p v s false))
  (c.rack.whorl (units c p v s true))=
 grouped (orient s (Arm.letters c v p)) s c.L c.m c.d c.t c.top:=by
 rw [pile_eq,pile_eq,reassembleAll]
end Wire

-- StreamStockPay

namespace Wire
variable {mode:Bool} {ι κ:Type u} {b:Bench mode ι} {o:Bench mode κ}
 {φ:κ→ι} {K:ι→Nat} {C:ι→Panel} {V:ι→Dense}
structure Stock (b:Bench mode ι)(K:ι→Nat)(C:ι→Panel)(V:ι→Dense):Prop extends ThinStock b K C where
 matchD:∀i, Arm.Match (C i) (V i)
 space:∀i, (C i).top + g (C i)*(C i).m*((C i).t+3)+(C i).m ≤ K i
 small:∀i, 8*(g (C i)*(C i).m) ≤ K i
 rack:∀i,4*(C i).rack.span≤K i
 countK:∀i,(C i).M≤K i
namespace Stock
variable (q:Stock b K C V)
include q
theorem move (e:o.FreeReads b φ):
 Stock o (fun i=>K (φ i)) (fun i=>C (φ i)) (fun i=>V (φ i)):=
 ⟨q.toThinStock.lift e,fun _=>q.matchD _,fun _=>q.space _,fun _=>q.small _,fun _=>q.rack _,fun _=>q.countK _⟩

theorem rig:Rig b K (fun i=>(C i).rack):=by
  have bdB (i:ι):(C i).b≤(C i).f:=le_mul_of_pos_left _ (by
    have:=(q.shape i).time;unfold Panel.t at *;omega:0<(C i).d)
  exact ⟨⟨q.kit.tools,fun i=>(mul_le_mul_left _ (bdB i)).via (q.kit.fit i),q.depth⟩,
    ((WordIn.wc 2).mul q.kit.f).mul q.m,q.t.mul q.pairs,fun i=>q.countK i,
    fun i=>(le_add_right ..).via (q.shape i).startK,
    fun i=>(le_add_right ..).via (show (C i).rack.span≤K i/2 by have:=q.rack i;omega)⟩

theorem groups:b.FreeWord fun i=>g (C i):=
 (q.d.add (.wc 1)).mul ((((WordIn.wc 2).mul q.t).add (.wc 1)).mul (q.t.add (.wc 1)))
theorem slots:b.FreeWord fun i=>g (C i)*(C i).m:=q.groups.mul q.m

theorem gap_limit (i:ι) {u:Nat} (hu:u<g (C i)) (w:Nat):
  4*gap (C i) u w≤K i:=by
 have e:gap (C i) u w≤g (C i)*(C i).m+g (C i)*(C i).m:=by
   rw [gap,←Nat.add_mul]
   exact Nat.mul_le_mul_right _ (by omega)
 have:=q.small i;omega
end Stock
end Wire

-- StreamAxes

namespace Wire
variable {mode:Bool} {ι κ:Type u} {b:Bench mode ι} {o:Bench mode κ}
 {φ:κ→ι} {K:ι→Nat} {C:ι→Panel} {V:ι→Dense}
variable {I U W J X Y:ι→Nat}
structure Axes (b:Bench mode ι)(K:ι→Nat)(C:ι→Panel)(V:ι→Dense)
    (I U W J X Y:ι→Nat):Prop extends Stock b K C V where
 h:b.FreeWord I
 u:b.FreeWord U
 w:b.FreeWord W
 j:b.FreeWord J
 x:b.FreeWord X
 y:b.FreeWord Y
 hh:∀i,I i<(C i).t
 hu:∀i,U i<g (C i)
 hw:∀i,W i<g (C i)
 hj:∀i,J i<2^(C i).L
 hx:∀i,X i<(C i).P
 hy:∀i,Y i<(C i).P

namespace Axes
variable (q:Axes b K C V I U W J X Y)
include q
theorem lift (e:o.FreeReads b φ):
 Axes o (K ∘ φ) (C ∘ φ) (V ∘ φ) (I ∘ φ) (U ∘ φ) (W ∘ φ) (J ∘ φ) (X ∘ φ) (Y ∘ φ):=
 ⟨q.move e,q.h.transfer e,q.u.transfer e,q.w.transfer e,q.j.transfer e,q.x.transfer e,q.y.transfer e,
   fun _=>q.hh _,fun _=>q.hu _,fun _=>q.hw _,fun _=>q.hj _,fun _=>q.hx _,fun _=>q.hy _⟩

theorem off:b.FreeWord fun i=>base (C i) (I i) (W i):=
 (q.slots.mul q.h).add (q.w.mul q.m)
theorem width:b.FreeWord fun i=>gap (C i) (U i) (W i):=
 ((q.groups.add q.u).sub q.w).mul q.m
theorem pilot:b.FreeWord fun i=>stripe (C i) (I i) (X i) (Y i):=
 (q.h.mul q.pairs).add ((q.x.mul q.P).add q.y)
theorem fit (i:ι):
 (C i).top+base (C i) (I i) (W i)+gap (C i) (U i) (W i)+gap (C i) (U i) (W i)≤K i:=by
 have:=q.space i
 have:=room (q.hh i) (q.hu i) (q.hw i);omega
theorem small_gap (i:ι):4*gap (C i) (U i) (W i)≤K i:=q.gap_limit i (q.hu i) _
theorem stripe_bound (i:ι):stripe (C i) (I i) (X i) (Y i)<(C i).M:=lt_join (q.hh i) (lt_join (q.hx i) (q.hy i))

theorem endpoints (p:Route):
 (b.FreeWord fun i=>(C i).hand p (stripe (C i) (I i) (X i) (Y i))) ∧
 b.FreeWord fun i=>(C i).glove p (stripe (C i) (I i) (X i) (Y i)):=by
 have r:=q.pilot.residue q.pairs
 have d:=r.div q.P
 have e:=r.residue q.P
 cases p with
 |free=>exact ⟨d,e⟩
 |coded a=>cases a
           · exact ⟨q.P,e⟩
           exact ⟨q.P,d⟩

theorem pins (p:Route):
 Pins b (fun i=>(C i).m) (fun i l=>port (C i) p l (I i) (J i) (X i) (Y i)):=by
 intro κ o φ j E R _
 have z:=q.lift E
 have a:=z.endpoints p
 have f:=z.kit.f
 have m:=((WordIn.wc 2).mul f).mul R
 have u (k:Nat):=(m.add ((WordIn.wc k).mul f)).add (z.depth.mul (z.j.sub (.wc 1)))
 exact ⟨u 0,u 1,z.pilot,Panel.Stock.eqF z.j (.wc 0) (.wc 1) (Panel.Stock.eqF a.1 a.2 (.wc 1) (.wc 0))⟩

theorem live (p:Route):
 LiveWire b K (fun i=>gap (C i) (U i) (W i)) (fun i=>(C i).rack.span) (fun i=>(C i).rack.n)
   (fun i=>castRow (C i) p (I i) (J i) (X i) (Y i)):=by
 refine ⟨fun i _ _ l _=>cast_bound p (q.hh i) (q.hj i) (q.hx i) (q.hy i) _ l,?_⟩
 have real:=q.rig.wire (q.pins p) fun i _ hi=>safe p hi (q.hh i)
    (show J i≤(C i).d by have:=q.hj i;unfold Panel.d;omega) (q.hx i) (q.hy i)
 intro κ o φ y j E R H hy _
 have z:=q.lift E
 have r:=real.read E R (H.residue z.m) hy (fun i=>Nat.mod_lt _ (z.shape i).mp)
 have ans:=Panel.Stock.eqF ((H.add (.wc 1)).sub z.m) (.wc 0) r (.wc 0)
 have e (i:κ):castRow (C (φ i)) p (I (φ i)) (J (φ i)) (X (φ i)) (Y (φ i)) (y i) (j i)=
    if j i+1-(C (φ i)).m=0 then (C (φ i)).rack.row
      (port (C (φ i)) p (j i%(C (φ i)).m) (I (φ i)) (J (φ i)) (X (φ i)) (Y (φ i))) (y i)
     else 0:=by
   unfold castRow
   split
   · rename_i l;rw [Nat.mod_eq_of_lt l,ite_eq_left (by omega)]
   rw [ite_eq_right (by omega)]
 simp only [e]
 exact ans

end Axes
variable {cl:Paint}{r:Port}{bank:Bank r ι}{hdr:Ty}{head:ι→hdr.Cell}
namespace Axes
variable (q:Axes (antimix mode bank head) K C V I U W J X Y)
include q
theorem bend_paid (p:Route):
 Executes mode cl bank (fun i=>2^K i) head
   (fun i=>bend (C i) p (I i) (U i) (W i) (J i) (X i) (Y i))
     (fun i=>2*2^K i) 0:=by
 have step:=Motion.cast_paid (cl:=cl) q.kit ((q.top.add q.off).add q.width)
    q.width q.rig.span q.rig.n (q.fit)
    (fun i=>by
      have e:(C i).rack.n+(C i).rack.span≤(C i).top:=((C i).loom p).room.via ((C i).loom p).top
      exact e.via ((le_add_right ..).via (le_add_right ..)))
    (fun i=>by have:=q.rack i;have:=q.small_gap i;omega) (q.live p)
 exact step.emit.mono (fun _=>by dsimp;omega) (fun _=>le_refl _)
end Axes
end Wire

-- StreamUnitPay

namespace Wire
variable {mode:Bool} {ι κ:Type u} {b:Bench mode ι} {o:Bench mode κ}
 {φ:κ→ι} {K:ι→Nat} {C:ι→Panel} {V:ι→Dense}
variable {I U W J X Y:ι→Nat}
variable {cl:Paint}{r:Port}{bank:Bank r ι}{hdr:Ty}{head:ι→hdr.Cell}
open PathPaid
open Nat (le_of_add_left_le)
namespace Axes
variable (q:Axes (antimix mode bank head) K C V I U W J X Y)
include q
theorem gate_paid :
 Executes mode cl bank (fun i=>2^K i) head
   (fun i=>((C i).hook (stripe (C i) (I i) (X i) (Y i))).gate)
   (fun i=>2^K i) 0:=by
 let D i:=(C i).hook (stripe (C i) (I i) (X i) (Y i))
 have p (i:ι):(D i).atBit+(D i).width≤K i:=
    (away (c:=C i) (shardL (q.stripe_bound i))).via (by have:=q.space i;omega)
 have k:=q.kit
 let z:=q.pilot.residue q.pairs
 have a:=(q.start.add (q.r.mul (q.pilot.div q.pairs)))
 have f:=q.r
 have u:=(z.residue q.P).residue q.P
 have v:=(z.div q.P).residue q.P
 have t (i:ι):=pow_le_pow_right (by decide:0<2) (le_of_add_left_le (p i))
 have h:=k.xor u v (fun i=>lt_of_lt_of_le (D i).low (t i))
   (fun i=>lt_of_lt_of_le (D i).high (t i))
 have l (i:ι):=Nat.xor_lt_two_pow (D i).low (D i).high
 obtain ⟨E,x⟩:=k.walk
 have r:=k.link E
 have c:=r.read (f.transfer E) (a.transfer E) (fun _=>le_of_add_left_le (p _)) (fun _=>le_of_add_right_le (p _)) x
 have y:=r.xor x ((h.mul (k.tools.power a (fun i=>le_of_add_right_le (p i)))).transfer E) (fun i=>i.hj)
   (fun i=>mask_below (l _) (p _))
 have r0:=Turn.route (cl:=cl) (pos:=fun i t=>update (D i).atBit ((D i).src ^^^ (D i).dst) t)
   (gain:=fun i t=>if field (D i).width (D i).atBit t=(D i).dst then 1 else 0)
   (y.toMoves.pair (test_equal c (v.transfer E))) (fun i _ e=>change_lt e (l i) (p i))
 exact Turn.toE k.hw r0

theorem unit_paid {sf:ι→Nat} (p:Route) (s:Option Bool) (on:Bool)
 (signed:CliffordCNOT.Signed mode cl bank (fun i=>gap (C i) (U i) (W i)) (fun i _=>sf i))
 (weights:Cloth (antimix mode bank head) (fun i=>gap (C i) (U i) (W i)) K
  (fun i=>qTable (C i) p (V i) s (I i) (U i) (W i) (J i) (X i) (Y i) on)):
 Executes mode cl bank (fun i=>2^K i) head
   (fun i=>unit (C i) p (V i) s (I i) (U i) (W i) (J i) (X i) (Y i) on)
     (fun i=>40*2^K i)
     (fun i=>6*(Slab.rows (K i) (gap (C i) (U i) (W i))*sf i)):=by
 have pay:=Motion.strand (cl:=cl) (W:=fun i=>qTable (C i) p (V i) s (I i) (U i) (W i) (J i) (X i) (Y i) on) q.kit q.top q.width q.off
    (fun i=>le_of_add_right_le (q.fit i))
    (fun i=>by have:=q.small_gap i;omega)
    (fun e x y a b=>weights e x y a b)
 have wire:=q.bend_paid (cl:=cl) p
 have fire:=firePaid q.kit q.top q.off q.width q.fit signed pay.emit
 have flip:(antimix mode bank head).Moves (fun _=>0) sc (fun _=> -(1:σ.K)):=Can.one.neg
 have run:=PathPaid.scale q.kit.hw (Bare.chain (Bare.chain (Bare.chain wire fire) wire)
   q.gate_paid) flip
 have neg (x:Op):(-(1:σ.K)) • x= -x:=
   Op.point fun _ _=>by simp only [Op.smul_apply,Op.neg_apply,Pi.smul_apply,Pi.neg_apply,neg_mul,one_mul]
 simp only [neg] at run
 exact run.mono (fun _=>by dsimp;omega) (fun _=>by dsimp;omega)
end Axes
end Wire

-- StreamCloth

namespace Wire
variable {mode:Bool} {ι κ:Type u} {b:Bench mode ι} {o:Bench mode κ}
 {φ:κ→ι} {K:ι→Nat} {C:ι→Panel} {V:ι→Dense}
variable {I U W J X Y:ι→Nat}

def Check (b:Bench mode ι)(P:ι→Prop):Prop:=∃x,b.FreeWord x ∧ ∀i,P i ↔ x i=0
namespace Check
variable {P Q:ι→Prop} {Z T:ι→Nat}
theorem pick {t:Ty} [DecidablePred P] {x y:ι→t.Cell}
 (h:Check b P)(a:b.PolyMoves K t x)(c:b.PolyMoves K t y):
 b.PolyMoves K t fun i=>if P i then x i else y i:=by
 obtain ⟨z,f,v⟩:=h
 refine ((f.toMoves.toPoly _).branch a c).congr fun i=>?_
 simp only [v]
theorem eq (z:b.FreeWord Z)(t:b.FreeWord T):Check b fun i=>Z i=T i:=
 ⟨_,(z.sub t).add (t.sub z),fun _=>by dsimp;omega⟩
theorem lt (z:b.FreeWord Z)(t:b.FreeWord T):Check b fun i=>Z i<T i:=
 ⟨_,(z.add (.wc 1)).sub t,fun _=>by dsimp;omega⟩
theorem le (z:b.FreeWord Z)(t:b.FreeWord T):Check b fun i=>Z i≤T i:=
 ⟨_,z.sub t,fun _=>by dsimp;omega⟩
theorem both (x:Check b P)(y:Check b Q):Check b fun i=>P i ∧ Q i:=by
 obtain ⟨_,a,p⟩:=x
 obtain ⟨_,c,q⟩:=y
 exact ⟨_,a.add c,fun i=>by dsimp;rw [p,q];omega⟩
theorem neg (x:Check b P):Check b fun i=>¬P i:=by
 obtain ⟨z,a,p⟩:=x
 exact ⟨_,(WordIn.wc 1).sub a,fun i=>by dsimp;rw [p];omega⟩
theorem iff (x:Check b P)(y:Check b Q):Check b fun i=>P i ↔ Q i:=by
 obtain ⟨z,a,p⟩:=x
 obtain ⟨t,c,q⟩:=y
 refine ⟨_,(Panel.Stock.eqF a (.wc 0) c ((WordIn.wc 1).sub c)),fun i=>?_⟩
 dsimp;rw [p,q];split <;>omega
end Check

theorem testM (s:Option Bool) (h:b.FreeWord I)(r:b.FreeWord U)(g:b.FreeWord W)(v:b.FreeWord J):
 b.PolyMoves K sc fun i=>test s (I i) (U i) (W i) (J i):=by
 refine (Check.eq v g).pick ?_ Can.zero
 have f:= (Check.eq h (.wc 0)).both (Check.eq r (.wc 0)).neg
 cases s
 · simp only [done,ne_eq,not_true_eq_false,and_false,ite_false]
   exact Can.one
 simp only [done,ne_eq,reduceCtorEq,not_false_eq_true,and_true]
 exact f.pick Can.zero Can.one

theorem gateM {Y:ι→σ.K}(h:b.FreeWord I)(r:b.FreeWord U)(y:b.PolyMoves K sc Y):
 b.PolyMoves K sc fun i=>Walk.gate (I i) (U i) (Y i):=
 ((Check.le h r).both (Check.le r (h.add (.wc 1)))).pick y Can.zero

variable [Venue.Char0]
theorem blendM {A B:ι→σ.K}(s:Bool) (r:b.FreeWord I)(j:b.FreeWord J)
 (a:b.PolyMoves K sc A)(c:b.PolyMoves K sc B):
 b.PolyMoves K sc fun i=>Walk.blend s (I i) (J i) (A i) (B i):=by
 have d:b.PolyMoves K sc fun _=>(2:σ.K)⁻¹:=by
   have z:b.PolyMoves K sc fun _=>(1:σ.K)+1:=Can.one.add Can.one
   simp only [←two_add] at z
   exact z.inv fun _=>two_ne_zero
 refine (Check.eq j (.wc 0)).pick ?_ ((Check.eq j r).pick (d.mul (a.sub c)) Can.zero)
 cases s
 · exact d.mul (a.add c)
 exact a

theorem coeffM {T:ι→Nat}(s:Option Bool)(h:b.FreeWord I)(t:b.FreeWord T)
 (u:b.FreeWord U)(w:b.FreeWord W)(j:b.FreeWord J):
 b.PolyMoves K sc fun i=>coeff s (I i) (T i) (U i) (W i) (J i):=by
 have a:=t.add (.wc 1)
 have g:=(((WordIn.wc 2).mul t).add (.wc 1)).mul a
 have r:=u.div g
 have y:=(u.residue g).div a
 have p:=u.residue a
 have c:=t.sub (h.add (.wc 1))
 have z:=Panel.Stock.eqF j (.wc 0) p (p.add (.wc 1))
 have v {X Y:ι→Nat}(x:b.FreeWord X)(y:b.FreeWord Y):=
   testM (K:=K) s h x ((x.mul g).add ((y.mul a).add z)) w
 have n:=v r (y.add (.wc 2))
 have m:=v r y
 have e:=v (r.sub (.wc 1)) (c.add (.wc 1))
 unfold coeff gateStep
 by_cases S:s=none
 · simp only [S,ite_true]
   subst s; exact m
 simp only [ite_eq_right S]
 exact (Check.eq r (.wc 0)).pick ((Check.eq j (.wc 0)).pick n Can.zero)
    (blendM (s.getD false) r j (n.add (gateM y c e)) (m.sub (gateM c y e)))

omit [Venue.Char0] in
theorem signM (s:Option Bool)(j:b.FreeWord J):
 b.PolyMoves K sc fun i=>unitSign s (J i):=by
 cases s
 · exact Can.one
 exact (Check.eq j (.wc 0)).pick Can.one (PolyCan.neg Can.one)

namespace Axes
variable (q:Axes b K C V I U W J X Y)
include q
omit [Venue.Char0] in
theorem decode : b.FreeWord fun i=>(V i).J:=by
 have h:=q.r.sub (((WordIn.wc 2).mul q.L).add (.wc 3))
 have e (i:ι):(C i).r-(2*(C i).L+3)=(V i).J:=by
   rw [(q.matchD i).r,(q.matchD i).L,Dense.r,Nat.add_sub_cancel_left]
 simp only [e] at h
 exact h
omit [Venue.Char0] in
theorem below (i:ι):(V i).J≤(C i).r:=by rw [(q.matchD i).r,Dense.r];omega

omit [Venue.Char0] in
theorem alpha : b.FreeWord fun i=>2^(V i).L:=by
 have h:=q.kit.tools.power q.L (fun i=>(q.shape i).bdL.via (q.shape i).bdR)
 simp only [fun i=>(q.matchD i).L] at h
 exact h

omit [Venue.Char0] in
theorem quiet : b.FreeWord fun i=>(V i).Q:=by
 have h:=q.P
 unfold Panel.P at h
 simp only [fun i=>(q.matchD i).r] at h
 exact h.sub (q.alpha.mul (q.kit.tools.power q.decode (fun i=>(q.below i).via (q.shape i).bdR)))

omit [Venue.Char0] in
theorem markM {Z:ι→Nat} (z:b.FreeWord Z):
 b.FreeWord fun i=>(V i).mark (Z i) (U i%((C i).t+1)) (J i):=by
 have a:=q.u.residue (q.t.add (.wc 1))
 have l:=q.kit.read q.decode (q.decode.mul a)
  (fun i=>(q.below i).via (q.shape i).bdR)
  (fun i=>(Nat.mul_le_mul (q.below i)
   (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)))).via (q.shape i).dimK) z
 exact (q.quiet.add q.j).add (q.alpha.mul l)

omit [Venue.Char0] in
theorem valid {Z:ι→Nat} (z:b.FreeWord Z) (p:Route):
 Check b fun i=>Arm.valid (V i) p (Z i) (U i%((C i).t+1)) (J i) (X i) (Y i):=by
 cases p with
 |free=>exact (Check.eq q.j (.wc 0)).iff (Check.eq q.x q.y)
 |coded a=>
   cases a
   · exact (Check.lt q.y q.quiet).both
       (Check.eq q.x (Panel.Stock.eqF q.j (.wc 0) q.y (q.markM z)))
   exact (Check.lt q.x q.quiet).both
       (Check.eq q.y (Panel.Stock.eqF q.j (.wc 0) q.x (q.markM z)))

open scoped Classical
theorem price (p:Route)(s:Option Bool)(on:Bool):
 Cloth b (fun i=>gap (C i) (U i) (W i)) K
  (fun i=>qTable (C i) p (V i) s (I i) (U i) (W i) (J i) (X i) (Y i) on):=by
 intro κ o φ j t E a d _ _
 have z:=q.lift E
 refine (Check.eq a d).pick ((Check.lt a z.m).pick ?_ Can.zero) Can.zero
 have r:=coeffM (K:=K ∘ φ) s z.h z.t z.u z.w z.j
 have w:=(z.valid a p).pick (r.mul (signM s z.j)) Can.zero
 cases on
 · exact w
 have x:=PolyCan.of_can (FreeWord.numeralM z.pilot)
    ((Small.self (fun i=>K (φ i))).mono fun i=>(le_of_lt (z.stripe_bound i)).via (z.countK i))
 exact x.mul w

omit q in
theorem paid {cl:Paint}{r:Port}{bank:Bank r ι}{hdr:Ty}{head:ι→hdr.Cell}{sf:ι→Nat}
 (z:Axes (antimix mode bank head) K C V I U W J X Y)
 (p:Route) (s:Option Bool) (on:Bool)
 (signed:CliffordCNOT.Signed mode cl bank (fun i=>gap (C i) (U i) (W i)) (fun i _=>sf i)):
 Executes mode cl bank (fun i=>2^K i) head
   (fun i=>unit (C i) p (V i) s (I i) (U i) (W i) (J i) (X i) (Y i) on)
     (fun i=>40*2^K i)
     (fun i=>6*(Slab.rows (K i) (gap (C i) (U i) (W i))*sf i)):=
 z.unit_paid p s on signed (fun e x y a b=>z.price p s on e x y a b)
end Axes
end Wire

-- StreamIndex

namespace Wire
variable {mode:Bool} {ι κ:Type u} {b:Bench mode ι} {o:Bench mode κ}
 {φ:κ→ι} {K:ι→Nat} {C:ι→Panel} {V:ι→Dense}
variable {I U W J X Y:ι→Nat}
def total (c:Panel):=((((c.t*g c)*g c)*2^c.L)*c.P)*c.P
def atXY (c:Panel)(z:Nat):=z/c.P/c.P
def atUW (c:Panel)(z:Nat):=atXY c z/2^c.L
def high (c:Panel)(z:Nat):=atUW c z/g c/g c
def left (c:Panel)(z:Nat):=atUW c z/g c%g c
def right (c:Panel)(z:Nat):=atUW c z%g c
def letter (c:Panel)(z:Nat):=atXY c z%2^c.L
def src (c:Panel)(z:Nat):=z/c.P%c.P
def dst (c:Panel)(z:Nat):=z%c.P
def entry (c:Panel)(p:Route)(v:Dense)(s:Option Bool)(on:Bool)(z:Nat):Op:=
 unit c p v s (high c z) (left c z) (right c z) (letter c z) (src c z) (dst c z) on

theorem launch (c:Panel)(p:Route)(v:Dense)(s:Option Bool)(on:Bool):
 S (entry c p v s on) (total c)=units c p v s on:=by
 unfold total units
 rw [blocks,blocks,blocks,blocks,blocks]
 refine S_congr fun i _=>S_congr fun u hu=>S_congr fun w hw=>S_congr fun j hj=>
    S_congr fun x hx=>S_congr fun y hy=>?_
 simp only [entry,high,left,right,letter,src,dst,atUW,atXY,quotient _ hy,
   quotient _ hx,quotient _ hj,quotient _ hw,quotient _ hu,
   remain _ hy,remain _ hx,remain _ hj,remain _ hw,remain _ hu]

omit σ in
theorem count_pos (c:Panel):0<g c:=Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
omit σ in
theorem high_lt {z:Nat}{c:Panel}(h:z<total c): high c z<c.t:=
 (Nat.div_lt_iff_lt_mul (count_pos c)).2 ((Nat.div_lt_iff_lt_mul (count_pos c)).2
  ((Nat.div_lt_iff_lt_mul (two_pow_pos _)).2 ((Nat.div_lt_iff_lt_mul c.pp).2
    ((Nat.div_lt_iff_lt_mul c.pp).2 h))))

namespace Stock
variable (q:Stock b K C V)
include q
theorem letters:b.FreeWord fun i=>2^(C i).L:=
 q.kit.tools.power q.L fun i=>(q.shape i).bdL.via (q.shape i).bdR
theorem steps:b.FreeWord fun i=>total (C i):=
 (((((q.t.mul q.groups).mul q.groups).mul q.letters).mul q.P).mul q.P)
theorem scan :
 let M i:=total (C i)
 Axes (b.scan M) (K ∘ During.i) (C ∘ During.i) (V ∘ During.i)
  (fun i=>high (C i.i) i.j) (fun i=>left (C i.i) i.j) (fun i=>right (C i.i) i.j)
  (fun i=>letter (C i.i) i.j) (fun i=>src (C i.i) i.j) (fun i=>dst (C i.i) i.j):=by
 intro M
 let z:=q.move (FreeReads.scan b M)
 have a:=scanIndex q.steps
 have b:=a.div z.P
 have c:=b.div z.P
 have d:=c.div z.letters
 have e:=d.div z.groups
 exact ⟨z,e.div z.groups,e.residue z.groups,d.residue z.groups,c.residue z.letters,
   b.residue z.P,a.residue z.P,fun i=>high_lt i.hj,fun _=>Nat.mod_lt _ (count_pos _),
   fun _=>Nat.mod_lt _ (count_pos _),fun _=>Nat.mod_lt _ (two_pow_pos _),
   fun _=>Nat.mod_lt _ (Panel.pp _),fun _=>Nat.mod_lt _ (Panel.pp _)⟩
end Stock
end Wire

-- StreamRaw

namespace Wire
variable {mode:Bool} {ι κ:Type u} {b:Bench mode ι} {o:Bench mode κ}
 {φ:κ→ι} {K:ι→Nat} {C:ι→Panel} {V:ι→Dense}

open CounterSupport.Batch (len)
def work (c:Panel)(k:Nat):=2^k+total c*(40*2^k+2^k+1)
def cost (c:Panel)(k u:Nat):=total c*(6*(u*(2^k*len k^129)))
def Supply (mode:Bool)(cl:Paint){r:Port}(bank:Bank r ι) (K R:ι→Nat):Prop:=
 ∀{κ:Type u} (φ:κ→ι) (M:κ→Nat), (∀i,M i<K (φ i))→
 CliffordCNOT.Signed mode cl (bank.comap φ) M (fun i _=>R (φ i)*(2^M i*len (K (φ i))^129))

omit σ in
theorem flat (u:Nat){n k:Nat} (h:n≤k):
 Slab.rows k n*(u*(2^n*len k^129))=u*(2^k*len k^129):=by
 rw [Slab.rows,Nat.mul_left_comm,←Nat.mul_assoc (2^(k-n)),←Nat.pow_add,Nat.sub_add_cancel h]

namespace Stock
variable {cl:Paint}{r:Port}{bank:Bank r ι}{hdr:Ty}{head:ι→hdr.Cell}{R:ι→Nat}

theorem raw_paid [Venue.Char0] (q:Stock (antimix mode bank head) K C V)
 (sigma:Supply mode cl bank K R) (p:Route)(s:Option Bool)(on:Bool):
 Executes mode cl bank (fun i=>2^K i) head
   (fun i=>units (C i) p (V i) s on) (fun i=>work (C i) (K i)) (fun i=>cost (C i) (K i) (R i)):=by
 let M i:=total (C i)
 let b:=bank.comap (During.i (n:=M))
 let h (i:During M):(Ty.p hdr w).Cell:=(head i.i,i.j)
 let n (i:During M):=gap (C i.i) (left (C i.i) i.j) (right (C i.i) i.j)
 have z:Axes (antimix mode b h) (K ∘ During.i) (C ∘ During.i) (V ∘ During.i)
  (fun i=>high (C i.i) i.j) (fun i=>left (C i.i) i.j) (fun i=>right (C i.i) i.j)
  (fun i=>letter (C i.i) i.j) (fun i=>src (C i.i) i.j) (fun i=>dst (C i.i) i.j):=q.scan
 have down (i:During M):n i<K i.i:=by
   have l:4*n i≤K i.i:=z.small_gap i
   have:=Nat.lt_of_lt_of_le (q.shape i.i).mp (q.shape i.i).bdM
   omega
 have run:=z.paid p s on (sigma During.i n down)
 have agg:=dynamic_sum (F:=fun i=>entry (C i) p (V i) s on)
    (W:=fun i=>40*2^K i) (Z:=fun i=>6*(R i*(2^K i*len (K i)^129)))
    q.kit.hw q.steps (run.mono (fun _=>le_refl _)
       (fun i=>Nat.le_of_eq (congrArg (6*·) (flat _ (le_of_lt (down i.1))))))
 simp only [launch] at agg
 exact agg
end Stock
end Wire
end
end
end Pro8.Stream238

section
open Nat (le_of_add_left_le le_of_add_right_le)
open Bench Ty
namespace Pro8.Stream238.Wire.Stock
open Label Label.Panel Label.Motion
set_option maxHeartbeats 1900000
open Pro8 JointSelector Bare Shear Resolver Motion MixedLifts PathPaid
noncomputable section
-- StreamLinks
variable [σ:Venue]
variable {ι:Type u}{mode:Bool}{C:ι→Panel}{K U V:ι→Nat}
 {cl:Paint}{r:Port}{bank:Bank r ι}{hdr:Ty}{head:ι→hdr.Cell}
variable {D:ι→Dense}
variable (q:Stock (antimix mode bank head) K C D)
/- The dock swap and slab relocation use Wire.Stock from the outer schedule. -/
include q
theorem swap (p:Route):
    Shuttle.Series mode cl bank head (fun i=>2^K i) (fun i=>(C i).rack.m)
      (fun i=>((C i).loom p).shuttle.swap) (fun i=>2^K i):=by
  let E:=FreeReads.scan (antimix mode bank head) (fun i=>(C i).M)
  have h:=q.move E
  have u:=scanIndex q.rig.m
  have d:=(u.residue h.pairs).div h.P
  have e:=(u.residue h.pairs).residue h.P
  have D:((antimix mode bank head).scan (fun i=>(C i).M)).FreeWord
      (fun z=>(C z.i).hand p z.j) ∧
    ((antimix mode bank head).scan (fun i=>(C i).M)).FreeWord
      (fun z=>(C z.i).glove p z.j):=by
    cases p with
    | free =>exact ⟨d,e⟩
    | coded t => cases t;exact ⟨h.P,e⟩;exact ⟨h.P,d⟩
  have L {a:During (fun i=>(C i).M)→Nat}
      (x:((antimix mode bank head).scan (fun i=>(C i).M)).FreeWord a):=
    h.rig.cap.add (h.depth.mul ((u.div h.pairs).add (h.t.mul x)))
  exact Dock.paid (D:=fun i=>(C i).dock p) q.rig (fun i=>(q.shape i).startK)
    (L (Panel.Stock.eqF D.1 D.2 h.P D.1)) (L D.2)
theorem mount
 (h:Executes mode cl bank (fun i=>2^K i) head (fun i=>Bare.T (C i).M (C i).b) U V):
 Executes mode cl bank (fun i=>2^K i) head (fun i=>(C i).rack.base) (fun i=>U i+2*2^K i) V:=by
 obtain ⟨E,ix⟩:=q.kit.walk
 have a (i:ι):(C i).rack.n+(C i).rack.block≤K i:=by
   have u:=q.rig.room i;unfold Rack.cap Rack.span at u;omega
 have n:=q.kit.tools.power q.rig.block (fun i=>le_of_add_left_le (a i))
 let P i (_:Nat):=(C i).rack.n
 obtain ⟨p,u⟩:=puncture (p:=fun t=>P t.i) (x:=During.j) (N:=fun t=>(C t.i).rack.block) (q.kit.link E).tools (n.transfer E) (q.rig.n.transfer (f:=During.i) E)
    (fun t=>le_of_add_right_le (a t.i)) ix
 have b i t:=Choice.ports (p:=P i) (t:=t) (Slab.dyadic (a i))
 have L:=Turn.toE (mode:=mode) (head:=head) (cl:=cl) (A:=fun i=>Bare.pull (Bare.pack (C i).rack.block (P i)))
   q.kit.hw (Turn.pull (pos:=fun i=>Bare.pack (C i).rack.block (P i)) p (fun i t x=>(b i t x).1))
 have R:=Turn.toE (mode:=mode) (head:=head) (cl:=cl) (A:=fun i=>Bare.pull (Bare.unpack (C i).rack.block (P i)))
   q.kit.hw (Turn.pull (pos:=fun i=>Bare.unpack (C i).rack.block (P i)) u (fun i t x=>(b i t x).2))
 simp only [Rack.carryK]
 exact (Bare.chain (Bare.chain L h) R).mono
   (fun _=>by dsimp;omega) (fun _=>by dsimp;omega)

theorem links_paid [Venue.Char0] {R:ι→Nat}
 (sigma:Supply mode cl bank K R)
 (pilot:Executes mode cl bank (fun i=>2^K i) head (fun i=>Bare.T (C i).M (C i).b) U V)
 (p:Route)(s:Option Bool):
 Executes mode cl bank (fun i=>2^K i) head
   (fun i=>grouped (orient s (Arm.letters (C i) (D i) p)) s (C i).L (C i).m (C i).d (C i).t (C i).top)
   (fun i=>allWork (2^K i) (C i).M (U i+2*2^K i) (work (C i) (K i)))
   (fun i=>5*(4*V i+3*cost (C i) (K i) (R i))):=by
 have mark flag:=PathPaid.steerM q.kit.hw (q.mount (U:=U) (V:=V) pilot) (q.raw_paid sigma p s flag)
 have run:=Shuttle.couple_paid (C:=fun i=>((C i).loom p).shuttle) q.kit.hw q.rig.m
     (fun i=>Nat.le_trans (q.countK i) (Nat.le_of_lt Nat.lt_two_pow_self))
     (fun i=>Nat.mul_pos (q.shape i).time (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)))
     (q.swap p) (mark false) (mark true)
 have e i:=meshFull p (D i) s (C i)
 unfold Rack.whorl Scheme.steer at e
 simp only [e] at run
 exact run
end
end Pro8.Stream238.Wire.Stock
end
