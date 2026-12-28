prelude
import Submission.RowStream

open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing
open Venue hiding cat start
open Bench Ty
universe u
open Nat (le_of_lt le_refl le_trans two_pow_pos zero_le)
open Nat (le_trans le_of_lt le_refl pow_le_pow_right two_pow_pos)

namespace Pro8.Stream238.Arm
open JointSelector Bare ChargedChart MixedLifts JordanProduct Shear Label Label.Panel
open scoped Classical
section
set_option maxHeartbeats 1500000
noncomputable section
-- DenseWalk
/- Specialize the stream's top-first traversal to the dense matrix units. -/
variable [σ:Venue] (c:Panel) (b:Dense) (p:Route)
def path (i x:Nat):Nat→Op
 |0=>1
 |j+1=>letters c b p i j (b.tail x (j+1)) (c.pick x j)*path i x j

def trace (i x w v:Nat):Nat→Op
 |0=>1
 |j+1=>elem c b p i j (b.tail x (j+1)) (c.pick x j) (c.atV w j) (c.atV v j)*trace i x w v j
variable {c b p} {i j x k w r:Nat}

omit σ in
theorem Match.time (f:Match c b):c.t=b.t:=by unfold Panel.t Panel.d Dense.t;rw [f.L]
omit σ in
theorem Match.volume (f:Match c b):c.volume=2^b.bits:=by unfold Panel.volume Dense.bits;rw [f.r,f.time]
omit σ in
theorem Match.pick (f:Match c b) (x j:Nat):c.pick x j=b.pick x j:=by
  unfold Panel.pick Dense.pick;rw [f.L]
omit σ in
theorem Match.cell (f:Match c b) (w j:Nat):c.atV w j=b.cell w j:=by
  unfold Panel.atV Dense.cell;rw [f.r]

theorem route_eq (f:Match c b) (p:Route) (i x:Nat) (h:j≤c.t):
    route (letters c b p) c.L i x j (b.tail x j)=path c b p i x j:=by
  induction j with
  | zero=>rfl
  | succ j ih=>
    have e:advance (b.tail x (j+1)) (Hinge.chunk c.L x j)=b.tail x j:=by
      change advance _ (c.pick x j)=_
      rw [f.pick,b.drop (j:=j) x (by rw [←f.time];exact h)]
      unfold advance;split <;>rfl
    rw [route,path,e,ih (by omega)]
    rfl

theorem openPhase (b:Dense) (u:i<c.m) (h:w<c.volume) (r:j<c.t) (p:Route) (l a:Nat):
 c.V w*letters c b p i j l a=S (fun e=>elem c b p i j l a (c.atV w j) e*c.V (c.move w j e)) c.P:=by
 rw [letters,S_lmul,S_pick (c.letter w j)]
 · rw [S_lmul]
   refine S_congr fun e k=>?_
   rw [edge,←mul_assoc,(peer (elemL b p u r (c.letter w j) k l a) w).eq,mul_assoc,openToken h r (c.letter w j) k,ite_eq_left rfl]
 intro d s t
 rw [S_lmul]
 exact S_null fun e k=>by rw [edge,←mul_assoc,(peer (elemL b p u r s k l a) w).eq,mul_assoc,
    openToken h r s k,ite_eq_right (Ne.symm t),mul_zero]

theorem steady (b:Dense) (p:Route)(i x w v:Nat)(h:j≤r)(l:k<c.P):
 trace c b p i x (c.move w r k) v j=trace c b p i x w v j:=by
 induction j with
 |zero=>rfl
 |succ j ih=>rw [trace,trace,past l (show j≠r by omega),ih (by omega)]

theorem scan (b:Dense) (u:i<c.m) (h:w<c.volume) (a:j≤c.t) (p:Route) (x:Nat):
 c.V w*path c b p i x j=S (fun v=>if c.rest j w v then trace c b p i x w v j*c.V v else 0) c.volume:=by
 induction j generalizing w with
 |zero=>
   have f {v:Nat}(l:v<c.volume):c.rest 0 w v↔w=v:=
    ⟨fun g=>(unpack h l).mp (fun j hj=>g j (zero_le _) hj),fun e _ _ _=>by rw [e]⟩
   rw [S_pick h,ite_eq_left ((f h).mpr rfl),path,trace,mul_one,one_mul]
   exact fun _ l b=>ite_eq_right fun a=>b ((f l).mp a).symm
 |succ j ih=>
   rw [path,←mul_assoc,openPhase b u h a,S_mul]
   simp only [mul_assoc]
   rw [S_congr (fun e l=>congrArg (elem c b p i j (b.tail x (j+1)) (c.pick x j) (c.atV w j) e * ·)
     (ih (inMove h a l) (le_of_lt a)))]
   simp only [S_lmul];rw [S_comm]
   refine S_congr fun v _=>?_
   rw [S_pick (c.letter v j)]
   · rw [after a (c.letter v j),steady b p i x w v (le_refl _) (c.letter v j),trace]
     split <;> simp_all only [and_true,↓reduceIte,mul_assoc,mul_zero]
   intro d l g
   rw [after a l,ite_eq_right (fun r=>g r.2),mul_zero]

theorem erase (c:Panel) (b:Dense) (p:Route) (i x w v j:Nat):
 trace c b p i x w v j=if ∀k<j,valid b p i (b.tail x (k+1)) (c.pick x k) (c.atV w k) (c.atV v k)
 then c.unrolled p i x w v j else 0:=by
 induction j with
 |zero=>
   rw [ite_eq_left (fun _ k=>by omega)]
   cases p <;>rfl
 |succ j ih=>
   rw [trace,ih,elem];simp only [Nat.forall_lt_succ_right]
   split <;>split <;> simp_all only [and_true,and_false,↓reduceIte,mul_zero,zero_mul]
   rw [ite_eq_left (show ∀k:Nat,k<j→True from fun _ _=>trivial)]
   cases p with
   |free=>rfl
   |coded z=>cases z <;>rfl

theorem route_scan (f:Match c b) (u:i<c.m) (h:w<c.volume) (p:Route) (x:Nat):
    c.V w*route (letters c b p) c.L i x c.t 0=
      S (fun v=>trace c b p i x w v c.t*c.V v) c.volume:=by
  have e:=route_eq f p i x (le_refl _)
  have e0:b.tail x c.t=0:=by rw [f.time,Dense.tail,Nat.sub_self]
  rw [e0] at e
  rw [e,scan b u h (le_refl _) p x]
  exact S_congr fun _ _=>ite_eq_left (fun _ l r=>by omega)
omit σ in
theorem paired (f:Match c b) (h:w<c.volume) (i x v:Nat):
    (∀j<c.t, swap b i (b.tail x (j+1)) (c.pick x j) (c.atV w j) (c.atV v j)) ↔
    b.plain v=true ∧ w=b.middle i x v:=by
  rw [f.volume] at h
  rw [b.plain_iff,←Label.unpack h (b.middle_lt i x v)]
  simp only [swap,f.pick,f.cell,f.time]
  constructor
  · intro e
    exact ⟨fun j h=>(e j h).1,fun j h=>by
      change b.cell w j=b.cell (b.middle i x v) j
      rw [Dense.digit _ _ _ _ h]
      exact (e j h).2⟩
  rintro ⟨a,z⟩ j l
  refine ⟨a j l,?_⟩
  change b.cell w j=b.write i x v j
  rw [←Dense.digit _ _ _ _ l];exact z j l

theorem front (f:Match c b) (h:w<c.volume) (i x v:Nat):
    trace c b (.coded false) i x w v c.t=
    if b.plain v=true ∧ w=b.middle i x v then c.arm i x v c.t else 0:=by
  rw [erase]
  simp only [valid,paired f h,unrolled,Bool.false_eq_true,↓reduceIte]
theorem back (f:Match c b) {v:Nat} (h:v<c.volume) (i x w:Nat):
    trace c b (.coded true) i x w v c.t=
    if b.plain w=true ∧ v=b.middle i x w then c.arm i x w c.t else 0:=by
  rw [erase]
  simp only [valid,paired f h,unrolled,↓reduceIte]

theorem free (c:Panel) (b:Dense) (i x w v:Nat):
    trace c b .free i x w v c.t=
    if c.exactSlots x w v then c.bridge i x w v c.t else 0:=by
  rw [erase]
  by_cases q:c.exactSlots x w v
  · exact (ite_eq_left q).trans (ite_eq_left q).symm
  exact (ite_eq_right q).trans (ite_eq_right q).symm
end
end

section
set_option maxHeartbeats 1600000
noncomputable section
section
variable [σ:Venue] (c:Panel) (b:Dense)
section
-- DenseSelect
/- Exact selector and pivot on the occupied rows, retaining the indexed gain. -/
def word (p:Route) (i x:Nat):=route (letters c b p) c.L i x c.t 0
def enter:=S (fun i=>S (word c b (.coded false) i) c.count) c.m
def close (i x:Nat):=
  if c.d<c.s x c.t then c.refund x • word c b (.coded true) i x else 0
def exit:=S (fun i=>S (close c b i) c.count) c.m
def loose (n:Nat) (L:Gains):=S (fun i=>S (fun x=>gain n L i*
    ((c.tax x*c.stamp x) • word c b .free i x)) c.count) c.m
def aim (t:Nat):=c.pos (b.site c.m (c.home t))
def boost (n:Nat) (L:Gains) (t:Nat):=L (b.site c.m (c.home t)) (t/2^n)
def center (n:Nat) (L:Gains):=diag (boost c b n L)*Bare.selectK c.f (aim c b)
def emit (n:Nat) (L:Gains):=exit c b*(center c b n L*enter c b)+loose c b n L

variable {c b} {i j x y w z n:Nat}
omit σ in
theorem Match.count (f:Match c b) (p:x<c.count):x<2^(b.L*b.t):=by
  rw [←f.L,←f.time];exact p

omit σ in
theorem Match.live (f:Match c b) (h:c.d<c.s x c.t):2^b.L≤Walk.active b.L x b.t:=by
  rw [←f.L,←f.time]
  unfold Panel.d Panel.s at h
  have:=two_pow_pos c.L;omega

omit σ in
theorem Match.middle (f:Match c b) (i x w:Nat):b.middle i x w<c.volume:=by
  rw [f.volume];exact b.middle_lt ..

omit σ in
theorem Match.quiet (f:Match c b) (x w z:Nat):b.quiet x w z↔c.quiet x w z:=by
  unfold Dense.quiet Panel.quiet
  simp only [f.time,f.pick,f.cell]

theorem pivot (b:Dense) (H:c.top≤n) (L:Gains) (p:y<c.volume)
    (u:b.site c.m y=i) (a:i<c.m):
    c.V y*center c b n L=gain n L i*(Bare.K c.f (c.pos i)*c.V y):=by
  have A:c.V y*Bare.selectK c.f (aim c b)=Bare.K c.f (c.pos i)*c.V y:=by
    rw [←(peer (below_K ((fit a).via c.margin)) y).eq]
    refine Op.point fun x t=>?_
    change Bare.K c.f (aim c b (c.place y t)) x (c.place y t)=Bare.K c.f (c.pos i) x (c.place y t)
    rw [aim,home_at p,u]
  have D:c.V y*diag (boost c b n L)=gain n L i*c.V y:=by
    rw [gain,←((Vlow p).gain H (L i)).eq]
    refine Op.point fun x t=>?_
    rw [Op.mul_apply,see,ChargedChart.diag_apply,boost,home_at p,u];rfl
  rw [center,←mul_assoc,D,mul_assoc,A]

theorem reverse (f:Match c b) (a:i<c.m) (h:w<c.volume) (u:b.plain w=true) (x:Nat):
    c.V w*word c b (.coded true) i x=c.arm i x w c.t*c.V (b.middle i x w):=by
  rw [word,route_scan f a h,S_pick (f.middle i x w)]
  · rw [back f (f.middle i x w),ite_eq_left ⟨u,rfl⟩]
  intro v hv e
  rw [back f hv,ite_eq_right (fun z=>e z.2),zero_mul]

theorem select (f:Match c b) (C:b.Wide c.m) (a:i<c.m) (p:x<c.count)
    (u:b.plain w=true) (g:c.d<c.s x c.t):
    c.V (b.middle i x w)*enter c b=S (fun v=>
      if b.plain v=true ∧ c.quiet x w v then c.arm i x v c.t*c.V v else 0) c.volume:=by
  have eq (l r:Nat) (hl:l<c.m):
      c.V (b.middle i x w)*word c b (.coded false) l r=
      S (fun v=>if b.plain v=true ∧ b.middle i x w=b.middle l r v
        then c.arm l r v c.t*c.V v else 0) c.volume:=by
    rw [word,route_scan f hl (f.middle i x w)]
    refine S_congr fun v _=>?_
    rw [front f (f.middle i x w)];split;rfl;exact zero_mul _
  have unique {l r v:Nat} (hl:l<c.m) (hr:r<c.count)
      (e:b.plain v=true ∧ b.middle i x w=b.middle l r v):i=l ∧ x=r:=
    let z:=Dense.unique u e.1 (f.count p) (f.count hr) a hl C (f.live g) e.2
    ⟨z.1,z.2.1⟩
  rw [enter,S_lmul,S_pick a]
  · rw [S_lmul,S_pick p]
    · rw [eq i x a]
      simp only [Dense.paired,f.quiet]
    intro r hr ne
    rw [eq i r a]
    exact S_null fun _ _=>ite_eq_right fun e=>ne (unique a hr e).2.symm
  intro l hl ne
  rw [S_lmul]
  exact S_null fun r hr=>by rw [eq l r hl];exact S_null fun _ _=>ite_eq_right fun e=>ne (unique hl hr e).1.symm
end

section
-- DenseSolve

variable {c:Panel} {b:Dense} {i x y w n:Nat}
theorem fuse (f:Match c b) (C:b.Wide c.m) (H:c.top≤n) (L:Gains) (a:i<c.m) (p:x<c.count)
    (h:w<c.volume) (u:b.plain w=true):
    c.V w*close c b i x*(center c b n L*enter c b)=
      S (fun v=>if b.plain v=true then gain n L i*(c.rebate i w v x*c.V v) else 0) c.volume:=by
  rw [close]
  split
  · rename_i g
    have A:Commute (c.arm i x w c.t) (gain n L i):=(armL a (le_refl _) _ _).gain
      ((Nat.le_add_right ..).via H) _
    rw [Op.mul_smul,reverse f a h u,Op.smul_mul,mul_assoc,←mul_assoc (c.V _),
      pivot b H L (f.middle i x w) (Dense.chosen u (f.count p) a C (f.live g)) a,
      mul_assoc (gain ..),mul_assoc (Bare.K ..),select f C a p u g]
    simp only [S_lmul,←Op.sum_smul]
    refine S_congr fun v _=>?_
    rw [rebate]
    by_cases s:b.plain v=true
    · rw [ite_eq_left s]
      by_cases q:c.quiet x w v
      · rw [ite_eq_left ⟨s,q⟩,ite_eq_left ⟨g,q⟩,Op.smul_mul,Op.mul_smul,clasp,
          ←mul_assoc (c.arm i x w c.t),A.eq]
        simp only [mul_assoc]
      rw [ite_eq_right (fun z=>q z.2),ite_eq_right (fun z=>q z.2)]
      simp only [mul_zero,zero_mul]
      exact Op.point fun _ _=>mul_zero _
    rw [ite_eq_right s,ite_eq_right (fun z=>s z.1)]
    simp only [mul_zero];exact Op.point fun _ _=>mul_zero _
  rename_i g
  rw [mul_zero,zero_mul]
  symm
  exact S_null fun v _=>by simp only [rebate,g,false_and,ite_false,zero_mul,mul_zero,ite_self]

theorem loose_read (f:Match c b) (H:c.top≤n) (L:Gains) (a:i<c.m)
    (h:w<c.volume) (x:Nat):
    c.V w*(gain n L i*((c.tax x*c.stamp x) • word c b .free i x))=
    S (fun v=>gain n L i*(c.gift i w v x*c.V v)) c.volume:=by
  have e:Commute (c.V w) (gain n L i):=(Vlow h).gain H _
  rw [←mul_assoc,e.eq,mul_assoc,Op.mul_smul,word,route_scan f a h,
    ←Op.sum_smul,S_lmul]
  refine S_congr fun v _=>?_
  rw [free,gift]
  by_cases q:c.exactSlots x w v
  · rw [ite_eq_left q,ite_eq_left q,Op.smul_mul]
  rw [ite_eq_right q,ite_eq_right q,zero_mul,zero_mul,Op.zero_smul,zero_mul]
  congr 1
  exact Op.point fun _ _=>mul_zero _

theorem read (f:Match c b) (C:b.Wide c.m) (H:c.top≤n) (L:Gains)
    (h:w<c.volume) (u:b.plain w=true):
    c.V w*emit c b n L=S (fun i=>S (fun v=>
      gain n L i*(((if b.plain v=true then S (c.rebate i w v) c.count else 0)+
        S (c.gift i w v) c.count)*c.V v)) c.volume) c.m:=by
  rw [emit,left_distrib,←mul_assoc,exit,loose,S_lmul,S_mul,S_lmul,←S_add]
  refine S_congr fun i a=>?_
  rw [S_lmul,S_mul,S_lmul,←S_add]
  have r (x:Nat) (p:x<c.count):=fuse f C H L a p h u
  rw [S_add,S_congr r,S_congr (fun x _=>loose_read f H L a h x)]
  simp only [←S_add]
  rw [S_comm]
  refine S_congr fun v _=>?_
  by_cases q:b.plain v=true
  · simp only [q,ite_true,S_add,S_mul,S_lmul,right_distrib,left_distrib]
  simp only [q,Bool.false_eq_true,ite_false,plus_zero,S_mul,S_lmul]

theorem correct [Venue.Char0] (f:Match c b) (C:b.Wide c.m) (H:c.top≤n) (L:Gains)
    (h:w<c.volume) (u:b.plain w=true) (T:Op)
    (mask:∀v<c.volume,b.plain v≠true→c.V v*T=0):
    c.V w*emit c b n L*T=c.V w*Bare.weighted c.m c.f (fun i t=>L i (t/2^n))*T:=by
  rw [read f C H L h u,S_mul,Bare.weighted,S_lmul,S_mul]
  refine S_congr fun i a=>?_
  rw [S_mul,S_pick h]
  · change _=c.V w*(gain n L i*Bare.K c.f (c.pos i))*T
    rw [ite_eq_left u,balance a h h,ite_eq_left rfl,←mul_assoc (c.V w),gain,
      ((Vlow h).gain H (L i)).eq,mul_assoc (diag ..) (c.V w), (peer (below_K ((fit a).via c.margin)) w).eq]
  intro v hv ne
  by_cases q:b.plain v=true
  · rw [ite_eq_left q,balance a h hv,ite_eq_right (Ne.symm ne),zero_mul,mul_zero,zero_mul]
  rw [mul_assoc,mul_assoc,mask v hv q,mul_zero,mul_zero]
end
end
end
end
end Pro8.Stream238.Arm

section
open OAI.PowerSaving RAM
open Nat (le_trans le_of_lt le_refl mul_le_mul_left mul_le_mul_right two_pow_pos)
namespace Pro8.Stream238.Dense
open Hinge CounterSupport
-- DenseCount
variable (v:Dense)

theorem lane (n x:Nat) {i:Nat} (h:i<v.P):
    v.clean (n+1) (x*v.P+i)=true ↔ i<v.Q ∧ v.clean n x=true:=by
  have low:chunk v.r (x*v.P+i) 0=i:=by unfold P at h; simp [chunk,Shear.field,P,Nat.mod_eq_of_lt h]
  have high (j:Nat):chunk v.r (x*v.P+i) (j+1)=chunk v.r x j:=by
    unfold chunk Shear.field
    rw [Nat.mul_succ,Nat.add_comm (v.r*j),Nat.pow_add,←Nat.div_div_eq_div_mul]
    change (x*v.P+i)/v.P/2^(v.r*j)%v.P=_
    rw [Nat.add_comm (x*v.P),Nat.add_mul_div_right _ _ (show 0<v.P from Nat.two_pow_pos _),
      Nat.div_eq_of_lt h,Nat.zero_add]
    rfl
  rw [v.clean_iff,v.clean_iff]
  constructor
  · intro w
    exact ⟨low ▸ w 0 (by omega),fun j hj=>high j ▸ w (j+1) (by omega)⟩
  rintro ⟨a,b⟩ j hj
  cases j with
  | zero=>rw [low];exact a
  | succ j=>rw [high];exact b j (by omega)

theorem strip (n x:Nat):
    Bill.total (fun i=>if v.clean (n+1) (x*v.P+i) then 1 else 0) v.P=
      (if v.clean n x then 1 else 0)*v.Q:=by
  let b:=if v.clean n x then 1 else 0
  let f i:=if v.clean (n+1) (x*v.P+i) then 1 else 0
  have l:Bill.total f v.Q=v.Q*b:=by
    rw [←Bill.constant]
    apply Bill.congr_total
    intro i hi
    have h:i<v.P:=by have:=v.span;omega
    unfold f b
    simp only [v.lane n x h,and_iff_right hi]
  have r:Bill.total (fun i=>f (v.Q+i)) v.M=0:=by
    apply Eq.trans _ (Bill.empty v.M)
    apply Bill.congr_total
    intro i hi
    have a:v.Q+i<v.P:=by have:=v.span;omega
    unfold f
    exact ite_eq_right (by rw [v.lane n x a];omega)
  change Bill.total f v.P=b*v.Q
  rw [←v.span,Bill.total,Ranges.cat]
  change Bill.total f v.Q + Bill.total (fun i=>f (v.Q+i)) v.M=_
  rw [l,r,Nat.add_zero,Nat.mul_comm]

theorem card_eq:v.card=v.Q^v.t:=by
  have e (n:Nat):Rank.before (v.clean n) (v.P^n)=v.Q^n:=by
    induction n with
    | zero=>rfl
    | succ n ih=>
      rw [Nat.pow_succ,Nat.pow_succ,←ih]
      unfold Rank.before
      rw [←Bill.total_mul]
      refine Eq.trans (Ranges.blocks (e:=0) (m:=(·+·)) _ _ _) ?_
      exact Bill.congr_total fun i _=>v.strip n i
  unfold card plain bits
  rw [Nat.pow_mul]
  exact e _

theorem cardPos:0<v.card:=by rw [v.card_eq];exact Nat.pow_pos v.pos

theorem cover:2^v.bits≤2*v.card:=by
  have a:v.Q≤v.P:=by have:=v.span;omega
  have p:0<v.P:=two_pow_pos _
  have loss (n:Nat):v.P*v.P^n≤v.P*v.Q^n+n*v.M*v.P^n:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      have b:=mul_le_mul_right v.P ih
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc (n*v.M), ←Nat.pow_succ] at b
      have c:v.P*v.Q^n*v.P=v.P*v.Q^(n+1)+v.M*v.Q^n*v.P:=by
        rw [Nat.pow_succ,Nat.mul_assoc v.P (v.Q^n),Nat.mul_comm v.M (v.Q^n),
          Nat.mul_right_comm (v.Q^n) v.M,Nat.mul_left_comm v.P,←Nat.mul_assoc,←Nat.mul_assoc,
          Nat.mul_comm v.P (v.Q^n), ←Nat.mul_add,v.span]
      rw [c] at b
      have y:=mul_le_mul_right v.P (mul_le_mul_left v.M (Nat.pow_le_pow_left a n))
      rw [Nat.mul_assoc v.M (v.P^n),←Nat.pow_succ] at y
      rw [Nat.succ_mul, Nat.add_mul (n*v.M)]
      rw [Nat.add_comm (n*v.M*(v.P^(n+1))),←Nat.add_assoc]
      exact le_trans b (Nat.add_le_add_right (Nat.add_le_add_left y _) _)
  have z:=loss v.t
  have l:=mul_le_mul_right (v.P^v.t) v.reserve
  rw [Nat.mul_assoc 2,Nat.mul_assoc 2] at l
  rw [v.card_eq,bits,Nat.pow_mul]
  change v.P^v.t≤_
  apply Nat.le_of_mul_le_mul_left _ p
  rw [Nat.mul_left_comm v.P 2]
  omega
end Pro8.Stream238.Dense
end

section
namespace Pro8.Stream238
open GrayMask GrayBank Bare JointSelector ChargedChart MixedLifts CounterSupport
set_option maxHeartbeats 950000
-- DensePack
/- Two rank-contiguous copies suffice for the unmarked base. -/

structure Seat extends Dense where
  tags:Nat
  k:Nat
  fit:tags+toDense.bits≤k
  positive:0<toDense.t
namespace Seat
variable (v:Seat)
theorem bits_le:v.bits≤v.k:=by have:=v.fit;omega
theorem r_le:v.r≤v.k:=le_trans (Nat.le_mul_of_pos_right _ v.positive) v.bits_le
theorem t_le:v.t≤v.k:=le_trans
  (Nat.le_mul_of_pos_left _ (show 0<v.r by unfold Dense.r;omega)) v.bits_le
end Seat
end Pro8.Stream238
end

section
namespace Pro8.Stream238.Seat
open GrayMask GrayBank Bare CounterSupport
set_option maxHeartbeats 1000000
-- DenseRank
def lim (v:Seat):Nat:=v.k+2^v.bits
noncomputable section
variable [σ:Venue] {mode:Bool} {ι:Type u} {b:Bench mode ι} {V:ι→Seat}
structure Plan (b:Bench mode ι) (V:ι→Seat):Prop where
  tools:SpinBlock.Ready b (fun i=>(V i).k)
  hr:b.FreeWord (fun i=>(V i).r)
  hq:b.FreeWord (fun i=>(V i).Q)
  htime:b.FreeWord (fun i=>(V i).t)
  ht:b.FreeWord (fun i=>(V i).tags)

namespace Plan
variable {x j:ι→Nat} (g:Plan b V)
include g
theorem link {κ:Type u} {c:Bench mode κ} {φ:κ→ι} (e:c.FreeReads b φ):Plan c (V ∘ φ):=
  ⟨g.tools.transfer e,g.hr.transfer e,g.hq.transfer e,g.htime.transfer e,g.ht.transfer e⟩
theorem hb:b.FreeWord (fun i=>(V i).bits):=g.hr.mul g.htime
theorem kit:Shear.Ready b (fun i=>(V i).k) (fun _=>0):=⟨g.tools,fun _=>Nat.zero_le _,.wc 0⟩
theorem keepM (hx:b.FreeWord x) :
    b.WordIn (fun i=>(V i).lim) (fun i=>bit ((V i).plain (x i))):=by
  let E:=FreeReads.scan b (fun i=>(V i).t)
  let G:=g.link E
  have j:=scanIndex g.htime
  have read:=G.kit.read G.hr (G.hr.mul j) (fun i=>(V i.i).r_le)
    (fun i=>le_trans (Nat.mul_le_mul_left _ (le_of_lt i.hj)) (V i.i).bits_le) (hx.transfer E)
  have t:=sumWord (g.htime.grain (fun i=>(V i).lim))
    ((Small.self _).mono (fun i=>le_trans (V i).t_le (Nat.le_add_right ..)))
    (fun i=>(V i).off (x i)) (((read.add (.wc 1)).sub G.hq).grain _)
  exact sameM t (.wc 0)
end Plan
end

def Thin {ι:Type u} (V:ι→Seat):Prop:=∀d:Nat,∃C:Nat,∀i,d*(V i).bits≤(V i).k+C

open Batch.EdgeFrame
def layout (v:Seat):Catalog true:=
  ⟨v.k,v.bits,v.tags,v.plain,fun x=>bit (v.plain x),v.fit,
    le_trans (by unfold Dense.r;omega:2≤v.r) (Nat.le_mul_of_pos_right _ v.positive),
    v.cardPos,fun _ _=>rfl⟩
variable [σ:Venue] {mode:Bool} {ι:Type u} {b:Bench mode ι} {V:ι→Seat}
theorem Plan.catalog (g:Plan b V):Catalog.Plan b (layout ∘ V):=
  ⟨g.tools,g.hb,g.ht,fun e x=>let f:=(g.link e).keepM x;⟨f,f⟩⟩
end Pro8.Stream238.Seat
end

namespace Pro8.Stream238
open JointSelector Bare ChargedChart MixedLifts Shear Label Label.Panel CounterSupport
set_option maxHeartbeats 1500000
noncomputable section
-- DenseCover
open Batch.EdgeFrame
variable [σ:Venue]
namespace Seat
variable (s:Seat)
theorem packLow (j:Nat):Below (s.tags+s.bits) (s.layout.pack j):=by
  simp only [Catalog.pack,ite_true]
  apply Below.mul
  · apply below_diag
    intro k l x t
    have eq:s.layout.field (update k x t)=s.layout.field t:=low_field _ l _ _
    rw [Catalog.keep,Catalog.serial,eq];rfl
  apply below_move
  · intro k l x
    exact change_high (Nat.xor_lt_two_pow (s.layout.field_lt x)
      (show s.layout.serial j x%2^s.bits<2^s.bits from Nat.mod_lt _ (two_pow_pos _))) l x
  intro k l y x
  have eq:s.layout.field (update k y x)=s.layout.field x:=low_field _ l _ _
  simp only [Catalog.decode,Catalog.putStatus,Catalog.serial,eq,change_commute _ k]

theorem packHigh (j:Nat) (X:Op) (l:Below s.tags X):Commute X (s.layout.pack j):=by
  let r t:=Rank.before s.plain (t%2^s.bits)+s.card*j
  let z t:=if (s.plain (t%2^s.bits) && decide (r t<2^s.bits)) then (1:σ.K) else 0
  let u t:=(t%2^s.bits) ^^^ (r t%2^s.bits)
  exact l _ (le_refl _) z u

variable {s} {c:Panel} {n:Nat}

omit σ in
theorem home_field (h:Arm.Match c s.toDense) (o:s.tags=c.start) (x:Nat):
    s.layout.field x=c.home x:=by
  change Slab.col s.tags s.bits x=c.home x
  unfold Panel.home Slab.col Shear.field
  rw [o,h.r,h.time];rfl

theorem packW (h:Arm.Match c s.toDense) (o:s.tags=c.start) (H:c.top≤n) (L:Gains) (j:Nat):
    Commute (Bare.weighted c.m c.f (fun i x=>L i (x/2^n))) (s.layout.pack j):=by
  have room:s.tags+s.bits≤n:=by
    unfold Panel.top at H
    rw [h.r,h.time] at H
    rw [o];exact H
  refine Commute.sum_left _ _ _ fun i a=>
    (((s.packLow j).gain room (L i)).symm.mul_left (s.packHigh j _ ?_))
  rw [o]
  exact below_K ((Label.Panel.fit a).via c.margin)

theorem mask (h:Arm.Match c s.toDense) (o:s.tags=c.start) (j:Nat):
    ∀v<c.volume,s.plain v≠true→c.V v*s.layout.pack j=0:=by
  intro v a b
  refine Op.point fun x t=>?_
  have r:s.layout.keep j (c.place v t)=false:=by
    rw [Catalog.keep,home_field h o,home_at a]
    simp [layout,b]
  simp only [Op.mul_apply,see,Catalog.pack,ite_true,diag_apply,r,Bool.false_eq_true,ite_false,zero_mul]
  rfl

theorem correct [Venue.Char0] (h:Arm.Match c s.toDense) (o:s.tags=c.start) (C:s.Wide c.m)
    (H:c.top≤n) (L:Gains):
    s.layout.CorrectOnActive 1 (Arm.emit c s.toDense n L) (Bare.weighted c.m c.f (fun i x=>L i (x/2^n))):=by
  intro j _ x t a
  rw [home_field h o] at a
  have z:=Arm.correct h C H L (c.homeL t) a (s.layout.pack j) (mask h o j)
  have p:=congrArg (fun y:Op=>y x t) z
  rw [mul_assoc,mul_assoc, (packW h o H L j).eq] at z
  have q:=congrArg (fun y:Op=>y x t) z
  simpa only [Op.mul_apply,see,place,Nat.xor_self,Nat.zero_mul,Nat.xor_zero,update] using q
end Seat
end
end Pro8.Stream238

namespace Pro8.Stream238.Arm
open JointSelector Bare ChargedChart MixedLifts JordanProduct Shear Label Label.Panel
open scoped Classical
set_option maxHeartbeats 1600000
noncomputable section
-- DenseTax
variable [σ:Venue] (c:Panel) (b:Dense)
def style:Route→Option Bool
  |.coded false=>none
  |.coded true=>some true
  |.free=>some false

def lamp (p:Route) (L:Gains):Gains:=if p=.free then L else prefixGain c.m
def leg (p:Route) (n:Nat) (L:Gains):Op:=S (fun i=>S (fun x=>
    grade c.L c.t x (style p) c.t c.d 0 •
      (route (orient (style p) (letters c b p)) c.L i x c.t 0*gain n (lamp c p L) i))
    (2^(c.L*c.t))) c.m
def tri (n:Nat) (L:Gains):Op:=
  ((Nat.cast c.m:σ.K) • (1:Op) - leg c b (.coded true) n L)*
    (center c b n L*leg c b (.coded false) n L)+leg c b .free n L

variable {c:Panel} {b:Dense} {i x y w n:Nat}
theorem bright {m:Nat} (h:i<m)(n:Nat): gain n (prefixGain m) i=1:=by
  simp only [gain,prefixGain,h,ite_true,diag_one]

theorem in_eq (c:Panel)(b:Dense)(n:Nat)(L:Gains):
    leg c b (.coded false) n L=enter c b:=by
  refine S_congr fun i h=>S_congr fun x _=>?_
  simp only [style,grade,lamp,reduceCtorEq,ite_false,bright h,noTax,mul_one,Op.smul_one]
  rfl

theorem routeLow (b:Dense)(p:Route)(h:i<c.m)(a:y≤c.t)(x j:Nat):
    Below c.top (route (letters c b p) c.L i x y j):=by
  induction y generalizing j with
  | zero=>intro _ _ _ _;rw [route,Commute,one_mul,mul_one]
  | succ y ih=>
    rw [route]
    exact (low b p h a _ _).mul (ih (Nat.le_of_lt a) _)

theorem loose_eq (b:Dense)(q:c.top≤n)(L:Gains):
    leg c b .free n L=loose c b n L:=by
  refine S_congr fun i h=>S_congr fun x _=>?_
  simp only [style,lamp,ite_true,taxed,Op.smul_mul,←Op.smul_mul_smul,word,Op.mul_smul]
  rw [gain,((routeLow b .free h (le_refl _) x 0).gain q (L i)).eq,mul_comm]
  rfl
theorem fix (c:Panel)(b:Dense)(n:Nat)(L:Gains):
    exit c b+leg c b (.coded true) n L=S (fun i=>word c b (.coded true) i 0) c.m:=by
  rw [exit,leg,←S_add]
  refine S_congr fun i h=>?_
  change _ + S _ c.count=_
  simp only [style,lamp,reduceCtorEq,ite_false,bright h,taxed,mul_one,←Op.smul_mul_smul]
  change S _ _ + S (fun x=>(c.bill x*c.tax x) • word c b (.coded true) i x) c.count=_
  rw [←S_add,S_pick (show 0<c.count from two_pow_pos _)]
  · have f:c.bill 0=1:=Walk.initial c.honest (blankS c)
    have z:c.tax 0=1:=(P_congr (g:=fun _=>1) (fun j _=>ite_eq_left (blank c j))).trans (P_one _)
    simp only [close,blankS,Nat.not_lt_zero,ite_false,plus_zero,z,f,mul_one,Op.smul_one]
  intro x hx ne
  by_cases g:c.d<c.s x c.t
  · rw [close,ite_eq_left g,refund,mul_comm (c.bill x),←Op.add_smul,neg_add_cancel,Op.zero_smul]
  have u:c.bill x=0:=Walk.swept c.honest (Nat.pos_of_ne_zero fun q=>ne (lowS hx q)) (Nat.le_of_not_gt g)
  simp only [close,ite_eq_right g,u,zero_mul,Op.zero_smul,plus_zero]

omit σ in
theorem Match.still (f:Match c b)(p:w<c.volume)(i:Nat):
    b.middle i 0 w=w:=by
  rw [f.volume] at p
  apply (Label.unpack (b.middle_lt i 0 w) p).mp
  intro j l
  change b.cell (b.middle i 0 w) j=b.cell w j
  rw [Dense.digit _ _ _ _ l,Dense.write,←f.pick,blank,ite_eq_left rfl]

theorem multiple (X:Op)(m:Nat):S (fun _=>X) m=(Nat.cast m:σ.K) • X:=by
  induction m with
  | zero=>rw [natCast_zero,Op.zero_smul];rfl
  | succ m ih=>
    rw [natCast_succ,Op.add_smul,Op.smul_one,←ih]
    rfl

variable [Venue.Char0]
theorem out_eq (f:Match c b)(h:w<c.volume)(u:b.plain w=true)(n:Nat)(L:Gains):
    c.V w*exit c b=c.V w*((Nat.cast c.m:σ.K) • (1:Op) - leg c b (.coded true) n L):=by
  rw [apart (fix c b n L)]
  rw [Op.mul_sub,Op.mul_sub,S_lmul,Op.mul_smul,mul_one,←multiple]
  refine congrArg (·-_) (S_congr fun i hi=>?_)
  have a (j:Nat):c.arm i 0 w j=1:=by
    induction j with
    | zero=>rfl
    | succ j ih=>rw [arm,blank,skip,ih,one_mul]
  rw [reverse f hi h u,a,one_mul,f.still h]

theorem express (f:Match c b) (h:w<c.volume) (u:b.plain w=true) (q:c.top≤n) (L:Gains):
    c.V w*tri c b n L=c.V w*emit c b n L:=by
  rw [tri,emit,in_eq,loose_eq b q,left_distrib,left_distrib,←mul_assoc,←mul_assoc (c.V w) (exit c b),
    out_eq f h u n L]

theorem ready {s:Seat} (h:Match c s.toDense) (o:s.tags=c.start) (C:s.Wide c.m)
    (H:c.top≤n) (L:Gains):
    s.layout.CorrectOnActive 1 (tri c s.toDense n L) (Bare.weighted c.m c.f (fun i x=>L i (x/2^n))):=by
  intro j l x t a
  refine Eq.trans ?_ (Seat.correct h o C H L j l x t a)
  rw [Seat.home_field h o] at a
  have z:=express h (c.homeL t) a H L
  have q:=congrArg (fun y:Op=>y (s.layout.pack j x) t) z
  simpa only [Op.mul_apply,see,place,Nat.xor_self,Nat.zero_mul,Nat.xor_zero,update] using q
end
end Pro8.Stream238.Arm

section
open Nat (le_of_lt le_refl le_trans mul_le_mul mul_le_mul_left le_mul_of_pos_right
  pow_le_pow_right sub_le)
namespace Pro8.Stream238
open Bare Shear Label Label.Panel
set_option maxHeartbeats 1700000
noncomputable section
-- DenseGear
/- Polynomial table construction for the reverse-order dense decoder.
   Adapted from Native2 Label.Panel.Gear in Hinge. -/
variable [σ:Venue] {m:Bool} {ι:Type _} {b:Bench m ι} {x j:ι→Nat} {c:ι→Panel} {v:ι→Dense}
namespace Arm
variable (g:Gear b c) (f:∀i,Match (c i) (v i)) (time:∀i,0<(c i).t)
include g f
theorem denseJ:b.PolyWord fun i=>(v i).J:=by
  refine (g.r.sub (((WordIn.wc 2).mul g.data.bits).add (.wc 3))).congr fun i=>?_
  rw [(f i).r,(f i).L,Dense.r]
  omega

include time
theorem denseQ:b.PolyWord fun i=>(v i).Q:=by
  have z:Small b.size fun i=>2^(v i).J:=g.width.mono fun i=>pow_le_pow_right (by decide)
    (le_trans (by rw [(f i).r,Dense.r];omega:(v i).J≤(c i).r) (le_mul_of_pos_right _ (time i)))
  refine ((g.Pword time).sub (g.data.letters.mul ((denseJ g f).pow2 z))).congr fun i=>?_
  rw [Panel.P,(f i).r,(f i).L];rfl

theorem denseTag (Y:b.PolyWord x)(I:b.PolyWord j)(l:∀i,j i<(c i).t):
    b.PolyWord fun i=>(v i).tag (x i) (j i):=by
  have w:b.PolyWord fun i=>(v i).cell (x i) (j i):=
    (g.atWord Y I l).congr fun i=>(f i).cell _ _
  have r:=denseQ g f time
  have e:b.PolyWord fun i=>2^(v i).L:=g.data.letters.congr fun i=>by rw [(f i).L]
  exact iteN (Decides.lt w r) (.wc 0) ((w.sub r).residue e)

theorem denseUnpack (Y:b.PolyWord x):b.PolyWord fun i=>(v i).unpacked (x i):=by
  let e:=PolyReads.scan b (fun i=>(c i).t)
  have a:=g.moved e
  have h:=scanIndex g.data.total
  have z:=((a.data.bits.mul h).pow2 (a.data.room.mono fun i=>
    pow_le_pow_right (by decide) (mul_le_mul_left _ (le_of_lt i.hj))))
  have T:=denseTag (v:=fun i=>v i.i) a (fun _=>f _) (fun _=>time _) (draw e Y) h (fun i=>i.hj)
  refine (sumWord g.data.total g.data.total.small (fun i j=>2^((c i).L*j)*(v i).tag (x i) j)
    (z.mul T)).congr fun i=>?_
  rw [(f i).L,(f i).time];rfl

omit time in
theorem densePower (Y:b.PolyWord x)(I:b.PolyWord j)(l:∀i,j i≤(c i).t):
    b.PolyWord fun i=>2^((v i).J*(v i).tail (x i) (j i)):=by
  have h:=g.rank Y g.data.total (fun _=>le_refl _)
  have z:b.PolyWord fun i=>(v i).tail (x i) (j i):=by
    refine (h.sub (g.rank Y I l)).congr fun i=>?_
    rw [Panel.s,Panel.s,(f i).L,(f i).time];rfl
  refine ((denseJ g f).mul z).pow2 (g.width.mono fun i=>pow_le_pow_right (by decide)
    (mul_le_mul (by rw [(f i).r,Dense.r];omega) ?_))
  rw [Dense.tail,←(f i).time,←(f i).L]
  exact le_trans (sub_le ..) (Gear.sBound ..)

theorem denseSite (Y:b.PolyWord x):b.PolyWord fun i=>(v i).site (c i).m (x i):=by
  let e:=PolyReads.scan b (fun i=>(c i).t)
  have a:=g.moved e
  have h:=scanIndex g.data.total
  have w: (b.scan _).PolyWord fun i=>(v i.i).cell (x i.i) i.j:=
    (a.atWord (draw e Y) h (fun i=>i.hj)).congr fun i=>(f i.i).cell _ _
  have q:=draw e (denseQ g f time)
  have k:=denseTag (v:=fun i=>v i.i) a (fun _=>f _) (fun _=>time _) (draw e Y) h (fun i=>i.hj)
  have z:=densePower (v:=fun i=>v i.i) a (fun _=>f _) (draw e (denseUnpack g f time Y))
    (h.add (.wc 1)) (fun i=>i.hj)
  have p:=draw e (show b.PolyWord (fun i=>2^(v i).L) from g.data.letters.congr fun i=>by rw [(f i).L])
  refine (g.mword.sub (.wc 1)).minimum ?_
  refine (sumWord g.data.total g.data.total.small (fun i=>(v i).extract (x i))
    (iteN (Decides.eq k (.wc 0)) (.wc 0) (z.mul ((w.sub q).div p)))).congr fun i=>?_
  rw [(f i).time];rfl
end Arm
end
end Pro8.Stream238
end

section
open Nat (le_mul_of_pos_right le_of_lt le_refl mul_le_mul mul_le_mul_left mul_le_mul_right
  pow_le_pow_right sub_le two_pow_pos zero_le)
namespace Pro8.Label.Panel
open Pro8 JointSelector Bare Shear Resolver Motion MixedLifts PathPaid
noncomputable section
-- DenseCenter
variable [σ:Venue]
open Pro8.Stream238
section
variable {ι:Type u}{mode:Bool}{C:ι→Panel}{K Z wf:ι→Nat}{E:ι→Dense}
 {cl:Paint}{r:Port}{bank:Bank r ι}{hdr:Ty}{head:ι→hdr.Cell}
namespace ThinStock
variable (q:ThinStock (antimix mode bank head) K C)
/- The generic
   Gear code only needs a polynomial bound on the label volume. -/
include q
theorem denseCenter [Char0] (h:∀i,Arm.Match (C i) (E i)) (wa:Slab.Walsh mode cl bank (fun i=>(C i).f) wf)
 (m:(antimix mode bank head).FreeWord Z)(on:Bool):
 Executes mode cl bank (fun i=>2^K i) head
 (fun i=>Arm.center (C i) (E i) (K i-(C i).m) ((C i).drive on (Z i))) (fun i=>7*2^K i)
 (fun i=>2*(Slab.rows (K i) (C i).f*wf i)):=by
 let D i:=K i-(C i).m
 have R (i:ι):(C i).start≤K i:=(q.shape i).startK
 obtain ⟨v,pay,g⟩:=keyed (τ:=Ty.w) (y:=fun _ _=>0) q.kit q.start
   (q.r.mul q.t) (.wc 0) R (fun i=>by have:=(q.shape i).label;omega)
   (fun i v _=>(E i).site (C i).m v) (by
      intro κ t φ S Y f j _ l _
      have r:=q.lift f
      have a:=r.vol.mono fun i=>le_of_lt (l i)
      exact r.run j j j a a a (fun t b _ _=>(Arm.denseSite (v:=fun i=>E (φ i)) t (fun _=>h _) (fun _=>(q.shape _).time) b).dry))
   (.wc 0) (fun _ _ _=>two_pow_pos _)
 let b:=antimix mode bank (s:=Ty.p hdr (Ty.a Ty.w)) (fun i=>(head i,v i))
 have p:=q.lift (show b.FreeReads (antimix mode bank head) id from ⟨Can.first,Small.self _⟩)
 have li (i:ι)(x:Nat):(E i).site (C i).m x<(C i).m:=by
    have:=(q.shape i).mp;unfold Dense.site;omega
 have law i:Bare.Choice (2*(C i).f) (C i).start (Arm.aim (C i) (E i)):=by
    refine Bare.Choice.above (fun _=>(fit (li _ _)).via (C i).margin) ?_
    intro t s h; simp only [Arm.aim,home,field,h]
 have i:b.FreeWord (fun j=>(C j).m):=p.m
 have z:(b.scan (fun i=>2^K i)).FreeWord (fun t=>(E t.i).site (C t.i).m ((C t.i).home t.j)):=
    ⟨g.toPoly _,(i.small.reindex During.i).mono fun _=>le_of_lt (li ..)⟩
 have pos:=((WordIn.wc 2).mul (p.kit.f.transfer (FreeReads.scan b (fun i=>2^K i)))).mul z
 obtain ⟨H,x⟩:=p.kit.walk
 have hy:=x.div ((p.kit.link H).tools.power ((p.k.sub p.m).transfer H) (fun _=>sub_le ..))
 have gain:=(p.lift H).arm ((m.transfer (show b.FreeReads _ id from ⟨Can.first,Small.self _⟩)).transfer H)
   on z hy (fun _=>li ..)
 have out:=Bare.chosen_ready (hdr:=Ty.p hdr (Ty.a Ty.w)) (head:=fun i=>(head i,v i))
    (P:=fun i=>Arm.aim (C i) (E i)) (G:=fun i=>Arm.boost (C i) (E i) (D i) ((C i).drive on (Z i)))
    p.kit R pos gain law wa
 exact (out.header (Can.id.pair pay)).mono (fun _=>by dsimp;omega) (fun _=>le_refl _)
end ThinStock
end
end
end Pro8.Label.Panel
end

section
namespace Pro8.Stream238
open Label
-- DenseTri
/- Common fee contract for three streamed paths, center selection,
   empty-word correction and two reversible occupancy passes. -/
def triWork (K U:Nat):=2*(3*U+16*2^K)
def triFee (K f wf F:Nat):=2*(3*F+2*(Slab.rows K f*wf))
/-- The same three legs serve the two outputs. Only the gain changes. -/
noncomputable def Arm.tune [σ:Venue] (plain:Bool) (c:Panel):Gains:=
  fun i x=>if i<c.m then c.drive plain c.m i x else 0
noncomputable def Arm.readout [σ:Venue] (plain:Bool) (c:Panel) (k:Nat):JointSelector.Op:=
  if plain then Bare.T c.m c.f else Bare.weighted c.m c.f (Halo.tune c.m (k-c.m))
end Pro8.Stream238
end

section
open Nat (le_trans le_mul_of_pos_right le_of_lt le_refl mul_le_mul mul_le_mul_left
  mul_le_mul_right pow_le_pow_right sub_le two_pow_pos zero_le)
namespace Pro8.Label.Panel
open Pro8 JointSelector Bare Shear Resolver Motion MixedLifts PathPaid
noncomputable section
-- DenseWeighted
variable [σ:Venue]
open Pro8.Stream238
section
variable {ι:Type u}{mode:Bool}{C:ι→Panel}{K U F wf:ι→Nat}{E:ι→Dense}
 {cl:Paint}{r:Port}{bank:Bank r ι}{hdr:Ty}{head:ι→hdr.Cell}
namespace ThinStock
set_option maxHeartbeats 2000000
variable (q:ThinStock (antimix mode bank head) K C)
    (h:∀i,Arm.Match (C i) (E i)) (w:∀i,(E i).Wide (C i).m)
    (room:∀i,(C i).top≤K i-(C i).m)
include q
theorem castUnit :
    Executes mode cl bank (fun i=>2^K i) head
      (fun i=>(Nat.cast (C i).m:σ.K) • (1:Op)) (fun i=>3*2^K i) 0:=by
  let b:Bench mode ι:=⟨K,Ty.w,fun i=>(C i).m⟩
  have M:b.PolyWord (fun i=>(C i).m):=⟨Can.id,(Small.self K).mono fun i=>(q.shape i).bdM⟩
  have p:(antimix mode bank head).Moves (fun i=>2^K i) sc (fun i=>(Nat.cast (C i).m:σ.K)):=
    (q.m.toMoves.weaken (Dom.const _ _)).then_do
      (Can.ambient (SpinBlock.linear (Computes.cast M)) q.kit.hw)
  have one:Executes mode cl bank (fun i=>2^K i) head (fun _=>1) (fun i=>2^K i) 0:=
    PathPaid.Turn.toE q.kit.hw .skip
  exact (PathPaid.scale q.kit.hw one p).mono (fun _=>by dsimp;omega) (fun _=>le_refl _)

include h room
def seats (i:ι):Seat:=
  ⟨E i,(C i).start,K i,by
    rw [Dense.bits,←(h i).r,←(h i).time]
    exact (room i).via (sub_le ..),by rw [←(h i).time];exact (q.shape i).time⟩

theorem plan :Seat.Plan (antimix mode bank head) (seats q h room):=by
  have r:(antimix mode bank head).FreeWord fun i=>(E i).r:=q.r.congr fun i=>(h i).r
  have l:(antimix mode bank head).FreeWord fun i=>(E i).L:=q.L.congr fun i=>(h i).L
  have j:(antimix mode bank head).FreeWord fun i=>(E i).J:=by
    refine (r.sub (((WordIn.wc 2).mul l).add (.wc 3))).congr fun i=>?_
    rw [Dense.r];omega
  have V:=q.kit.tools.power r fun i=>by rw [←(h i).r];exact (q.shape i).bdR
  have A:=q.kit.tools.power l fun i=>by rw [←(h i).L];exact (q.shape i).bdL.via (q.shape i).bdR
  have B:=q.kit.tools.power j fun i=>le_trans
    (show (E i).J≤(C i).r by rw [(h i).r,Dense.r];omega) (q.shape i).bdR
  exact ⟨q.kit.tools,r,V.sub (A.mul B),q.t.congr fun i=>(h i).time,q.start⟩

theorem narrow:Seat.Thin (seats q h room):=by
  intro d
  obtain ⟨N,hN⟩:=Pro9.B10.Q64.exponential (d*256) 1
  refine ⟨d*256*N,fun i=>?_⟩
  change d*(E i).bits≤K i+_
  rw [Dense.bits,←(h i).r,←(h i).time]
  apply le_trans (Nat.mul_le_mul_left d (q.shape i).dim)
  rw [←Nat.mul_assoc]
  by_cases u:N≤(C i).a
  · have e:=hN u
    simp only [Nat.pow_one] at e
    exact le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
      (le_trans e (le_trans (q.shape i).key (Nat.le_add_right ..)))
  exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_left ..)

omit room h in
theorem tuneCenter [Char0] (plain:Bool) (a:∀i,Arm.Match (C i) (E i)) (wa:Slab.Walsh mode cl bank (fun i=>(C i).f) wf):
    Executes mode cl bank (fun i=>2^K i) head
      (fun i=>Arm.center (C i) (E i) (K i-(C i).m) (Arm.tune plain (C i))) (fun i=>7*2^K i)
      (fun i=>2*(Slab.rows (K i) (C i).f*wf i)):=by
  have eq (i:ι):Arm.boost (C i) (E i) (K i-(C i).m) (Arm.tune plain (C i))=
      Arm.boost (C i) (E i) (K i-(C i).m) ((C i).drive plain (C i).m):=by
    funext x
    have e:(E i).site (C i).m ((C i).home x)<(C i).m:=by
      have:=(q.shape i).mp;unfold Dense.site;omega
    rw [Arm.boost,Arm.boost,Arm.tune,ite_eq_left e]
  simp only [Arm.center,eq]
  exact q.denseCenter a wa q.m plain

include w
theorem denseReadout [Char0] (plain:Bool) (wa:Slab.Walsh mode cl bank (fun i=>(C i).f) wf)
    (legs:∀p,Executes mode cl bank (fun i=>2^K i) head
      (fun i=>Arm.leg (C i) (E i) p (K i-(C i).m) (Arm.tune plain (C i))) U F):
    Executes mode cl bank (fun i=>2^K i) head
      (fun i=>Arm.readout plain (C i) (K i))
      (fun i=>triWork (K i) (U i)) (fun i=>triFee (K i) (C i).f (wf i) (F i)):=by
  have rev:=PathPaid.diff q.kit.hw q.castUnit (legs (.coded true))
  have front:=Bare.chain (q.tuneCenter plain h wa) (legs (.coded false))
  have run:=PathPaid.plus q.kit.hw (Bare.chain rev front) (legs .free)
  have eq (i:ι):Arm.readout plain (C i) (K i)=
      Bare.weighted (C i).m (C i).f (fun j x=>Arm.tune plain (C i) j (x/2^(K i-(C i).m))):=by
    cases plain
    · refine S_congr fun j hj=>?_
      simp only [Arm.tune,hj,ite_true,drive,Bool.false_eq_true,ite_false]
      rfl
    · refine S_congr fun j hj=>?_
      simp only [Arm.tune,drive,ite_true,prefixGain,hj,ChargedChart.diag_one,one_mul]
  have paid:Executes mode cl bank (fun i=>2^K i) head
      (fun i=>Arm.tri (C i) (E i) (K i-(C i).m) (Arm.tune plain (C i)))
      (fun i=>3*U i+13*2^K i) (fun i=>3*F i+2*(Slab.rows (K i) (C i).f*wf i)):=
      run.mono (fun _=>by dsimp;omega) (fun _=>by dsimp;omega)
  simp only [eq]
  have guard (i:ι):=(Arm.ready (s:=seats q h room i) (h i) rfl (w i) (room i) (Arm.tune plain (C i)))
  exact ((q.plan h room).catalog.cover (m:=1) (q.narrow h room) (fun i=>(E i).cover) paid guard).mono
    (fun _=>by dsimp [triWork,seats,Seat.layout];omega) (fun _=>le_refl _)
end ThinStock
end
end
end Pro8.Label.Panel
end
