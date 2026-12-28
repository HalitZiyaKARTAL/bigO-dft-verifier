prelude
import Submission.ThinBounds

set_option maxHeartbeats 3200000

section
open Nat (le_of_lt le_trans mul_le_mul_left mul_le_mul_right le_refl two_pow_pos
  pow_le_pow_left)
section
open Pro8 Pro8.ListCode64

section
namespace Pro9.B10.Q64.Fixed.Inner
open SquarePanel
theorem sqSum (x y:Nat) {a b t:Nat} (p:0<x) (q:0<y) (u:a^2≤x^2*t) (v:b^2≤y^2*t):
    (a+b)^2≤(x+y)^2*t:=by
  have step {m n r s:Nat} (h:0<m) (e:m*s≤n*r) (g:r^2≤m^2*t):
      (r+s)^2≤(m+n)^2*t:=by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos h (n:=2))
    rw [←Nat.mul_pow]
    apply le_trans (pow_le_pow_left (show m*(r+s)≤(m+n)*r by rw [Nat.mul_add,Nat.add_mul];omega) _)
    rw [Nat.mul_pow,Nat.mul_left_comm (m^2)]
    exact mul_le_mul_left _ g
  rcases Nat.le_total (x*b) (y*a) with l|l
  · exact step p l u
  rw [Nat.add_comm a,Nat.add_comm x];exact step q l v
end Pro9.B10.Q64.Fixed.Inner
end

end

section
namespace Pro8.Mark204.Move
/- A simultaneous relocation of all paired payload bits. First lay
   out m pairs of b-bit halves followed by 2*m*q spare bits. Move each
   full chunk into an f-1 bit lane of a padded pair. The two spare
   bits become the unused high lane positions. Put the residual pairs
   after all padded pairs. No fresh storage is assumed. -/
structure Grid where
  m:Nat
  q:Nat
  f:Nat
  r:Nat
  b:Nat
  wide:2≤f
  pos:0<q
  split:b=q*(f-1)+r

theorem unpack {x d:Nat} (u:Nat) (h:x<d):
    (u*d+x)/d=u ∧ (u*d+x)%d=x:=by
  rw [Nat.add_comm,Nat.mul_comm u,Nat.add_mul_div_left _ _ (by omega:0<d),
    Nat.div_eq_of_lt h,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  exact ⟨rfl,rfl⟩

theorem bound {u n x d:Nat} (h:u<n) (e:x<d):u*d+x<n*d:=by
  have a:=mul_le_mul_right d h
  rw [Nat.succ_mul] at a
  omega

theorem parts {x n d:Nat} (p:x<n*d) :
    x/d<n ∧ x%d<d ∧ x/d*d+x%d=x:=by
  have h:0<d:=Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) p)
  exact ⟨(Nat.div_lt_iff_lt_mul h).mpr p,Nat.mod_lt _ h,Nat.div_add_mod' ..⟩

namespace Grid
variable (g:Grid)
def payload:=2*g.m*g.b
def lanes:=2*(g.m*g.q)
def front:=g.lanes*g.f
def total:=g.front+2*g.m*g.r

def send (j:Nat):Nat:=
  if j<g.payload then
    let i:=j/g.b
    let x:=j%g.b
    if x<g.q*(g.f-1) then
      ((i/2*g.q+x/(g.f-1))*2+i%2)*g.f+x%(g.f-1)
    else g.front+(i*g.r+(x-g.q*(g.f-1)))
  else (j-g.payload)*g.f+(g.f-1)

def read (d:Nat):Nat:=
  if d<g.front then
    let y:=d/g.f
    let z:=d%g.f
    if z<g.f-1 then
      (y/2/g.q*2+y%2)*g.b+(y/2%g.q*(g.f-1)+z)
    else g.payload+y
  else
    let y:=d-g.front
    y/g.r*g.b+(g.q*(g.f-1)+y%g.r)

theorem size:g.total=g.payload+g.lanes:=by
  unfold total front payload lanes
  have a:g.f=(g.f-1)+1:=by have:=g.wide;omega
  rw [g.split]
  rw [Nat.mul_add,show 2*(g.m*g.q)*g.f=2*(g.m*g.q)*(g.f-1)+2*(g.m*g.q)
        by rw [←Nat.mul_succ,Nat.succ_eq_add_one,←a]]
  ac0

theorem span:g.total=2*g.f*(g.m*g.q)+2*g.r*g.m:=by
  unfold total front lanes;ac0

variable {i s j w:Nat}
def site (i s x:Nat):=(i*2+s)*g.b+x
def block (i s j w:Nat):=((i*g.q+j)*2+s)*g.f+w
def extra (i s w:Nat):=g.front+((i*2+s)*g.r+w)

theorem chunk (hi:i<g.m) (hs:s<2) (hj:j<g.q) (hw:w<g.f-1):
    let x:=g.site i s (j*(g.f-1)+w)
    let y:=g.block i s j w
    x<g.total ∧ g.send x=y ∧ g.read y=x ∧ y<g.total:=by
  have h:i*2+s<2*g.m:=by omega
  have u:=bound hj hw
  have a:j*(g.f-1)+w<g.b:=by have:=g.split;omega
  have b:(i*2+s)*g.b+(j*(g.f-1)+w)<g.payload:=bound h a
  have l:(i*g.q+j)*2+s<g.lanes:=by have:=bound hi hj;unfold lanes;omega
  have t:w<g.f:=by omega
  have e:((i*g.q+j)*2+s)*g.f+w<g.front:=bound l t
  dsimp only [site,block]
  refine ⟨by rw [g.size];omega,?_,?_,by unfold total;omega⟩
  · simp only [send,ite_eq_left b,(unpack _ a).1,(unpack _ a).2,ite_eq_left u,
      (unpack _ hs).1,(unpack _ hs).2,(unpack _ hw).1,(unpack _ hw).2]
  simp only [read,ite_eq_left e,(unpack _ t).1,(unpack _ t).2,ite_eq_left hw,
    (unpack _ hs).1,(unpack _ hs).2,(unpack _ hj).1,(unpack _ hj).2]

theorem last (hi:i<g.m) (hs:s<2) (hw:w<g.r):
    let x:=g.site i s (g.q*(g.f-1)+w)
    let y:=g.extra i s w
    x<g.total ∧ g.send x=y ∧ g.read y=x ∧ y<g.total:=by
  have h:i*2+s<2*g.m:=by omega
  have a:g.q*(g.f-1)+w<g.b:=by have:=g.split;omega
  have b:(i*2+s)*g.b+(g.q*(g.f-1)+w)<g.payload:=bound h a
  have z:=bound h hw
  dsimp only [site,extra]
  refine ⟨by rw [g.size];omega,?_,?_,by unfold total;omega⟩
  · simp only [send,ite_eq_left b,(unpack _ a).1,(unpack _ a).2,
      Nat.not_lt.mpr (Nat.le_add_right ..),↓reduceIte,Nat.add_sub_cancel_left]
  simp only [read,Nat.not_lt.mpr (Nat.le_add_right ..),↓reduceIte,Nat.add_sub_cancel_left,
    (unpack _ hw).1,(unpack _ hw).2]

theorem restores {v:Nat} (hv:v<g.total):g.read (g.send v)=v ∧ g.send v<g.total:=by
  by_cases h:v<g.payload
  · obtain ⟨u,t,d⟩:=parts (show v<2*g.m*g.b from h)
    obtain ⟨hi,hs,z⟩:=parts (show v/g.b<g.m*2 by omega)
    have sub {x y:Nat}(e:x=v)(w:x<g.total ∧ g.send x=y ∧ g.read y=x ∧ y<g.total):
        g.read (g.send v)=v ∧ g.send v<g.total:=by
      rw [←e,w.2.1,w.2.2.1]
      exact ⟨rfl,w.2.2.2⟩
    by_cases r:v%g.b<g.q*(g.f-1)
    · obtain ⟨hj,hw,a⟩:=parts r
      exact sub (by rw [site,z,a,d]) (g.chunk hi hs hj hw)
    have l:=g.split
    have w:v%g.b-g.q*(g.f-1)<g.r:=by omega
    exact sub (by rw [site,z,Nat.add_sub_of_le (Nat.le_of_not_gt r),d]) (g.last hi hs w)
  have j:v-g.payload<g.lanes:=by rw [g.size] at hv;omega
  have e:g.f-1<g.f:=by have:=g.wide;omega
  have t:(v-g.payload)*g.f+(g.f-1)<g.front:=bound j e
  rw [send,ite_eq_right h]
  refine ⟨?_,by unfold total;omega⟩
  simp only [read,ite_eq_left t,(unpack _ e).1,(unpack _ e).2,Nat.lt_irrefl,
    ↓reduceIte,Nat.add_sub_of_le (Nat.le_of_not_gt h)]

end Grid
end Pro8.Mark204.Move
end

end

section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing
open Venue hiding cat start
open Pro8 Pro8.JointSelector Pro8.Bare Pro8.ChargedChart Pro8.MixedLifts
section
open Nat (le_of_lt le_trans mul_le_mul_left mul_le_mul_right le_refl two_pow_pos)
namespace Pro8.Mark204.Move
section
/- Tabulate only the low field, preserving every higher bit. The
   inverse is verified before use, including both unused flag lanes. -/
def lowWord (n:Nat) (p:Nat→Nat) (x:Nat):Nat:=
  CubeReturn.word (fun i=>x.testBit (p i%n)) n
def word (n:Nat) (p:Nat→Nat) (x:Nat):Nat:=
  lowWord n p (x%2^n)+2^n*(x/2^n)
def bitAt (n:Nat) (p:Nat→Nat) (i:Nat):Nat:=if i<n then p i%n else i

variable {n k i j x:Nat} {p:Nat→Nat}
theorem lowBound (n:Nat) (p:Nat→Nat) (x:Nat):lowWord n p x<2^n:=CubeReturn.word_bound ..
theorem lowBit (h:i<n) (p:Nat→Nat) (x:Nat):
    (lowWord n p x).testBit i=x.testBit (p i%n):=by rw [lowWord,CubeReturn.bit_word,ite_eq_left h]

theorem wordBit (n:Nat) (p:Nat→Nat) (x i:Nat):
    (word n p x).testBit i=x.testBit (bitAt n p i):=by
  by_cases l:i<n
  · have t:=Nat.mod_lt (p i) (by omega:0<n)
    have e:(word n p x)%2^n=lowWord n p (x%2^n):=by
      rw [word,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (lowBound ..)]
    have a:=congrArg (fun z:Nat=>z.testBit i) e
    simpa only [bitAt,↓reduceIte,Nat.testBit_mod_two_pow,l,decide_true,Bool.true_and,
      lowBit l,t] using a
  have e:(word n p x)/2^n=x/2^n:=by
    rw [word,Nat.add_mul_div_left _ _ (two_pow_pos _),Nat.div_eq_of_lt (lowBound ..),Nat.zero_add]
  have a:=congrArg (fun z:Nat=>z.testBit (i-n)) e
  simpa only [bitAt,ite_eq_right l,Nat.testBit_div_two_pow,Nat.sub_add_cancel (Nat.le_of_not_gt l)] using a

theorem bounded (p:Nat→Nat) (h:n≤k) (hx:x<2^k):word n p x<2^k:=by
  have e:(word n p x)/2^n=x/2^n:=by
    rw [word,Nat.add_mul_div_left _ _ (two_pow_pos _),Nat.div_eq_of_lt (lowBound ..),Nat.zero_add]
  have a:2^k=2^(k-n)*2^n:=by rw [←Nat.pow_add,Nat.sub_add_cancel h]
  rw [a] at hx ⊢
  rw [←Nat.div_lt_iff_lt_mul (two_pow_pos _),e,Nat.div_lt_iff_lt_mul (two_pow_pos _)]
  exact hx

namespace Grid
variable (g:Grid)
theorem inverse (i:Nat):bitAt g.total g.read (bitAt g.total g.send i)=i:=by
  by_cases h:i<g.total
  · have e:=g.restores h
    simp only [bitAt,ite_eq_left h,Nat.mod_eq_of_lt e.2,ite_eq_left e.2,e.1,Nat.mod_eq_of_lt h]
  simp [bitAt,h]

theorem undo (x:Nat):word g.total g.send (word g.total g.read x)=x:=by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [wordBit,wordBit,g.inverse]

variable [σ:Venue]
def U:Op:=pull (word g.total g.send)
def V:Op:=pull (word g.total g.read)

theorem release:g.V*g.U=1:=by
  refine Op.point fun v x=>?_
  exact congrArg v (g.undo _)

theorem flip (h:i<g.total):Match.flip (g.send i)*g.U=g.U*Match.flip i:=by
  refine Op.point fun v y=>?_
  change v (word g.total g.send (WeightedAdjacency.flip y (g.send i)))=
    v (WeightedAdjacency.flip (word g.total g.send y) i)
  refine congrArg v (Nat.eq_of_testBit_eq fun j=>?_)
  have a:bitAt g.total g.send i=g.send i:=by
    rw [bitAt,ite_eq_left h,Nat.mod_eq_of_lt (g.restores h).2]
  have u:g.send i=bitAt g.total g.send j ↔ i=j:=by
    rw [←a]
    exact ⟨fun e=>by rw [←g.inverse i,e,g.inverse],congrArg _⟩
  simp [WeightedAdjacency.flip,wordBit,Nat.testBit_two_pow,u]
end Grid
end

section
open Bench Ty
universe u
variable [σ:Venue] {mode:Bool} {ι:Type u} {b:Bench mode ι} {k x y j n:ι→Nat}
theorem choose {u v:ι→Nat} (a:b.FreeWord x) (c:b.FreeWord y) (z:b.FreeWord u) (w:b.FreeWord v):
    b.FreeWord (fun i=>if x i<y i then u i else v i):=by
  refine ⟨((a.cmp c).dry.branch w.dry z.dry).congr (fun i=>?_), (z.small.add w.small).mono fun _=>?_⟩
  · split <;>simp
  split <;>omega

structure Words (b:Bench mode ι) (g:ι→Grid):Prop where
  hm:b.FreeWord fun i=>(g i).m
  hq:b.FreeWord fun i=>(g i).q
  hf:b.FreeWord fun i=>(g i).f
  hr:b.FreeWord fun i=>(g i).r
  hb:b.FreeWord fun i=>(g i).b

namespace Words
variable {g:ι→Grid} (h:Words b g)
include h

theorem link {κ:Type u} {d:Bench mode κ} {φ:κ→ι} (e:d.FreeReads b φ):
    Words d (g ∘ φ):=⟨h.hm.transfer e,h.hq.transfer e,h.hf.transfer e,h.hr.transfer e,h.hb.transfer e⟩

theorem total:b.FreeWord fun i=>(g i).total:=
  (((WordIn.wc 2).mul (h.hm.mul h.hq)).mul h.hf).add (((WordIn.wc 2).mul h.hm).mul h.hr)

theorem send (l:b.FreeWord j):b.FreeWord fun i=>(g i).send (j i):=by
  have two:b.FreeWord (fun _=>2):=.wc 2
  have pay:=(two.mul h.hm).mul h.hb
  have top:=(two.mul (h.hm.mul h.hq)).mul h.hf
  have d:=h.hf.sub (.wc 1)
  have i:=l.div h.hb
  have x:=l.residue h.hb
  have a:=(((i.div two).mul h.hq).add (x.div d)).mul two
  have y:=((a.add (i.residue two)).mul h.hf).add (x.residue d)
  have z:=top.add ((i.mul h.hr).add (x.sub (h.hq.mul d)))
  exact choose l pay (choose x (h.hq.mul d) y z) (((l.sub pay).mul h.hf).add d)

theorem read (l:b.FreeWord j):b.FreeWord fun i=>(g i).read (j i):=by
  have two:b.FreeWord (fun _=>2):=.wc 2
  have pay:=(two.mul h.hm).mul h.hb
  have top:=(two.mul (h.hm.mul h.hq)).mul h.hf
  have d:=h.hf.sub (.wc 1)
  have y:=l.div h.hf
  have z:=l.residue h.hf
  have a:=((((y.div two).div h.hq).mul two).add (y.residue two)).mul h.hb
  have v:=a.add ((((y.div two).residue h.hq).mul d).add z)
  have r:=l.sub top
  have u:=((r.div h.hr).mul h.hb).add ((h.hq.mul d).add (r.residue h.hr))
  exact choose l top (choose z d v (pay.add y)) u
end Words
end

end Pro8.Mark204.Move
end

section
namespace Pro8.Mark204.Move.Grid
variable [σ:Venue] (g:Grid) {i j n x y u v h t a:Nat}
/- Reassemble each Walsh pair from its adjacent chunks, then its
   residual block, conjugating the full sum by the same bit movement. -/
def plane (x y:Nat):Op:=
  (2:σ.K)⁻¹ • ((1:Op)+Match.flip x+Match.flip y-Match.flip x*Match.flip y)

theorem one (hx:x<g.total) (hy:y<g.total) (ex:g.send x=u) (ey:g.send y=v):
    plane u v*g.U=g.U*plane x y:=by
  subst u v
  simp only [plane,Op.smul_mul,Op.mul_smul,Op.sub_mul,Op.mul_sub,right_distrib,left_distrib,
    one_mul,mul_one,mul_assoc,g.flip hx,g.flip hy]
  rw [←mul_assoc (Match.flip (g.send x)),g.flip hx,mul_assoc]

theorem grow
    (map:∀w<n,h+(a+w)<g.total ∧ h+g.b+(a+w)<g.total ∧
      g.send (h+(a+w))=u+w ∧ g.send (h+g.b+(a+w))=u+t+w):
    slice t u n*(g.U*slice g.b h a)=g.U*slice g.b h (a+n):=by
  induction n with
  | zero=>rw [sliceZero,one_mul,Nat.add_zero]
  | succ n ih=>
    have e:=map n (Nat.lt_succ_self _)
    rw [sliceStep,mul_assoc,ih (fun w hw=>map w (by omega)),←Nat.add_assoc,sliceStep _ _ (a+n)]
    change plane (u+n) (u+t+n)*(g.U*_)=g.U*(plane (h+(a+n)) (h+g.b+(a+n))*_)
    rw [←mul_assoc,g.one e.1 e.2.1 e.2.2.1 e.2.2.2,mul_assoc]

omit σ in
theorem position (i s a:Nat):g.site i s a=2*g.b*i+s*g.b+a:=by
  unfold site;rw [Nat.add_mul];ac0

theorem run (hi:i<g.m) (hj:j≤g.q):
    across (fun z=>low g.f (2*g.f*(i*g.q+z))) j*g.U=
      g.U*slice g.b (2*g.b*i) (j*(g.f-1)):=by
  induction j with
  | zero=>rw [across,one_mul,Nat.zero_mul,sliceZero,mul_one]
  | succ j ih=>
    rw [across,mul_assoc,ih (by omega),low,Nat.succ_mul j]
    refine g.grow (fun w hw=>?_)
    have e:=g.chunk hi (by decide:0<2) hj hw
    have l:=g.chunk hi (by decide:1<2) hj hw
    simp only [position,block,Nat.zero_mul,Nat.one_mul,Nat.add_zero,Nat.add_mul ((i*g.q+j)*2) 1 g.f] at e l
    rw [show 2*g.f*(i*g.q+j)=(i*g.q+j)*2*g.f by ac0]
    exact ⟨e.1,l.1,e.2.1,l.2.1⟩

theorem finish [Venue.Char0] (hi:i<g.m):
    (Bare.K g.r (2*g.f*(g.m*g.q)+2*g.r*i)*across (fun j=>low g.f (2*g.f*(i*g.q+j))) g.q)*g.U=
      g.U*Bare.K g.b (2*g.b*i):=by
  rw [mul_assoc,g.run hi (Nat.le_refl _)]
  rw [←sliceK,←sliceK]
  conv => rhs;arg 2;arg 3;rw [g.split]
  refine g.grow (fun w hw=>?_)
  have e:=g.last hi (by decide:0<2) hw
  have l:=g.last hi (by decide:1<2) hw
  simp only [position,extra,Nat.zero_mul,Nat.one_mul,Nat.add_zero,Nat.add_mul (i*2) 1 g.r] at e l
  have z:2*g.f*(g.m*g.q)+2*g.r*i=g.front+i*2*g.r:=by unfold front lanes;ac0
  rw [z,Nat.add_assoc g.front _ w,Nat.add_assoc g.front _ g.r,Nat.add_assoc g.front _ w]
  exact ⟨e.1,l.1,e.2.1,l.2.1⟩

theorem conjugate [Venue.Char0]:g.V*endProduct g.m g.q g.f g.r*g.U=Bare.T g.m g.b:=by
  rw [mul_assoc,endProduct,S_mul,S_lmul,T]
  refine S_congr (fun i hi=>?_)
  rw [g.finish hi,←mul_assoc,g.release,one_mul]
end Pro8.Mark204.Move.Grid
end

section
open Nat (le_of_lt le_trans mul_le_mul_left mul_le_mul_right le_refl two_pow_pos)
namespace Pro8.Mark204.Move
open Bench Ty
universe u
variable [σ:Venue] {mode:Bool} {ι:Type u} {cl:Paint} {port:Port} {bank:Bank port ι}
  {hdr:Ty} {head:ι→hdr.Cell} {k n:ι→Nat} {r:ι→Nat→Nat}
/- The two code tables have 2^n entries for n≤k-k/4. Computing each
   entry via n word operations, installing the tables, and applying
   the two low-field permutations are all charged. -/
theorem move (q:SpinBlock.Ready (antimix mode bank head) k)
    (hn:(antimix mode bank head).FreeWord n)
    (room:∀i,n i≤k i-k i/4)
    (program:((antimix mode bank head).scan n).FreeWord fun i=>r i.i i.j):
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>Bare.pull (word (n i) (r i))) (fun i=>2^k i) 0:=by
  let b:=antimix mode bank head
  let T i:=2^n i
  have fit i:n i≤k i:=le_trans (room i) (Nat.sub_le ..)
  have count:b.FreeWord T:=q.power hn fit
  let E:=FreeReads.scan b T
  let F:=FreeReads.scan (b.scan T) (fun i=>n i.i)
  let Y:=F.next E
  let L:=FreeReads.select (n:=n) (f:=fun i:During (fun i:During T=>n i.i)=>⟨i.i.i,i.j,i.hj⟩) Y Can.second
  have i:=scanIndex (hn.transfer E)
  have r₀:=(program.transfer L).residue (hn.transfer Y)
  have ix:=(q.transfer Y).power r₀ (fun i=>le_trans (le_of_lt (Nat.mod_lt _
    (Nat.lt_of_le_of_lt (Nat.zero_le _) i.hj))) (fit _))
  have row:(b.scan T).WordIn (fun v=>k v.i)
      (fun v=>lowWord (n v.i) (r v.i) v.j):=
    CounterSupport.wordM (q.transfer E) ((hn.grain k).transfer E) (fun v=>fit v.i)
      (fun v j=>v.j.testBit (r v.i j%n v.i))
      (bitValue ((((scanIndex count).transfer F).div ix).grain _))
  let table i:=lowWord (n i) (r i)
  have prep:=Bare.table (t:=w) (count.grain k)
    (fun i=>Nat.pow_le_pow_right (by decide) (room i)) table row.dry
  let H i:(p hdr (Ty.a w)).Cell:=(head i,Tape.tab (T i) (table i))
  let c:=antimix mode bank H
  let D:=During (fun i=>2^k i)
  let M:=FreeReads.scan c (fun i=>2^k i)
  let G:=M.next (FreeReads.extend (t:=Ty.a w) b (fun i=>Tape.tab (T i) (table i)))
  let R:=c.scan (fun i=>2^k i)
  have j:R.FreeWord During.j:=⟨Can.second,q.hw.during⟩
  have t:=count.transfer G
  have key:=j.residue t
  have v:=Can.pick (t:=w) (n:=fun v:D=>T v.i) (fun v=>table v.i)
    Can.first.snd key.toMoves (fun _=>Nat.mod_lt _ (two_pow_pos _))
  have low:R.FreeWord (fun v=>table v.i (v.j%T v.i)):=
    ⟨v.toPoly _,t.small.mono fun _=>le_of_lt (lowBound ..)⟩
  have x:=PathPaid.Turn.toE (cl:=cl) (head:=H) (mode:=mode) (bank:=bank)
    (A:=fun i=>Bare.pull (word (n i) (r i))) q.hw
    (.pull (pos:=fun i=>word (n i) (r i)) (low.add (t.mul (j.div t)))
       (fun i _ h=>bounded _ (fit i) h))
  exact (x.header (head:=head) (Can.id.pair prep)).weaken (Dom.two _) (fun _=>le_refl _)

theorem restore [Venue.Char0] {g:ι→Grid} {W F:ι→Nat} (q:SpinBlock.Ready (antimix mode bank head) k)
    (h:Words (antimix mode bank head) g)
    (room:∀i,(g i).total≤k i-k i/4)
    (base:Executes mode cl bank (fun i=>2^k i) head
      (fun i=>endProduct (g i).m (g i).q (g i).f (g i).r) W F):
    Executes mode cl bank (fun i=>2^k i) head (fun i=>Bare.T (g i).m (g i).b)
      (fun i=>W i+2*2^k i) F:=by
  let E:=FreeReads.scan (antimix mode bank head) (fun i=>(g i).total)
  have left:=move (cl:=cl) (r:=fun i=>(g i).read) q h.total room
    ((h.link E).read (scanIndex h.total))
  have right:=move (cl:=cl) (r:=fun i=>(g i).send) q h.total room
    ((h.link E).send (scanIndex h.total))
  rw [←funext (fun i=>(g i).conjugate)]
  exact (CodedOrbit.compose (CodedOrbit.compose left base) right).mono
    (fun _=>by dsimp;omega) (fun _=>by dsimp;simp)
end Pro8.Mark204.Move
end

end

section
/- Execute the strict child on every row with the physical base of
   the active pencil fixed at zero. -/
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing
open Venue hiding cat start
open Pro8.JointSelector Pro8.Bare Pro8.ChargedChart Pro8.MixedLifts
namespace Pro8.Mark204
open Shear Slab Bench Ty
set_option maxHeartbeats 750000
noncomputable section
universe u
variable [σ:Venue] {mode:Bool} {ι:Type u}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {k m f n U F:ι→Nat}
theorem carryK {n f h:Nat} (fit:h+2*f≤n) (v:Line) (t:Nat):
    K f h (Slab.slice 0 n v (row 0 n t)) (col 0 n t) = K f h v t:=by
  rw [Label.foldedK,Label.foldedK]
  refine congrArg _ (S_congr fun u hu=>?_)
  have e:u*2^h<2^n:=by
    apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hu (Nat.two_pow_pos h))
    rw [←Nat.pow_add,Nat.add_comm]
    exact Nat.pow_le_pow_right (by decide) fit
  have a:update h u (col 0 n t)<2^n:=Nat.xor_lt_two_pow (col_lt ..) e
  rw [Slab.slice,same_index a]
  have id:field n 0 t=col 0 n t:=rfl
  rw [id]
  simp [update,←Nat.xor_assoc (col 0 n t)]

theorem carryT {n m f:Nat} (fit:2*f*m≤n) (v:Line) (t:Nat):
    T m f (Slab.slice 0 n v (row 0 n t)) (col 0 n t)=T m f v t:=by
  rw [T,Op.sum_apply,Op.sum_apply]
  exact S_congr fun i hi=>carryK (Nat.le_trans (Tree.block_fit hi) fit) v t

theorem batch (q:SpinBlock.Ready (antimix mode bank head) k)
    (hn:(antimix mode bank head).FreeWord n) (le:∀i,n i≤k i)
    (fit:∀i,2*f i*m i≤n i)
    (child:Executes mode cl bank (fun i=>2^n i) (hdr:=w) n
      (fun i=>T (m i) (f i)) U F):
    Executes mode cl bank (fun i=>2^k i) head (fun i=>T (m i) (f i))
      (fun i=>3*2^k i+rows (k i) (n i)*U i) (fun i=>rows (k i) (n i)*F i):=by
  have t:=rollingCharged (a:=fun _=>0) (n:=n) (head:=head) (work:=U) (fee:=F)
    (fun i x=>T (m i) (f i) x) (fun i x=>T (m i) (f i) x)
    (fun i=>carryT (fit i)) (fun i=>dyadic (show 0+n i≤k i by simpa using le i))
    (by simp only [Nat.pow_zero];exact .wc 1) hn (q.power hn le) child
  exact (emit q.hw t (h:=.skip) (q:=.skip)).mono (fun i=>by
    have:=rows_le (k i.1) (n i.1);dsimp;omega) (fun _=>Nat.le_refl _)
end
end Pro8.Mark204

open Pro8
end

