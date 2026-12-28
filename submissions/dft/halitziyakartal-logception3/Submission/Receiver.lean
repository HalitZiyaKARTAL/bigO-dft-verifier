prelude
import Submission.CompactOuter

section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving RAM Bench Ty ReelKit Spectral Modulus SumRing
open OAI.PowerSaving.RAM.Venue
open Pro9.B10 LineWalsh
namespace Pro9.B10.Q64.Compact.CyclicFold
noncomputable section
variable [F:Venue]
abbrev Vec := Nat → F.K

def cyclic (n : Nat) (x y : Vec) (j : Nat) : F.K :=
  SumRing.S (fun r => SumRing.S (fun s => if (r+s)%n=j then x r*y s else 0) n) n

theorem fold {n j : Nat} (hj : j<n) (x y : Vec) :
    cyclic n x y j = linearCoeff n x y j + linearCoeff n x y (j+n) := by
  unfold cyclic linearCoeff
  rw [←S_add]
  refine S_congr fun r hr => ?_
  rw [←S_add]
  refine S_congr fun s hs => ?_
  by_cases h : r+s<n
  · rw [Nat.mod_eq_of_lt h, ite_eq_right (by omega : ¬r+s=j+n), add_zero]
  rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h), Nat.mod_eq_of_lt (by omega : r+s-n<n),
    ite_eq_right (by omega : ¬r+s=j), plus_zero]
  split <;> split <;> first | rfl | omega

theorem beyond {n j : Nat} (hj : convLen n≤j) (x y : Vec) :
    linearCoeff n x y j = 0 := by
  unfold convLen at hj
  unfold linearCoeff
  refine (S_congr fun r hr => ?_).trans (S_zero n)
  refine (S_congr fun s hs => ?_).trans (S_zero n)
  exact ite_eq_right (by omega)

theorem foldPaid {ι : Type} {b : Bench true ι} {n : ι→Nat} {x y : ι→Vec}
    (hn : b.FreeWord n)
    (data : b.Now (a (c .both)) (fun i => Tape.tab (convLen (n i)) (linearCoeff (n i) (x i) (y i)))) :
    b.Moves n (a (c .both)) (fun i => Tape.tab (n i) (cyclic (n i) (x i) (y i))) := by
  let z (i : During n) := linearCoeff (n i.i) (x i.i) (y i.i)
  have E := FreeReads.scan b n
  have low := Can.pick (t:=c .both) (n:=fun d : During n => convLen (n d.i))
    z (data.transfer E) (scanIndex hn).toMoves (fun d => by have := d.hj; unfold convLen; omega)
  have high := pick_all (t:=c .both) (n:=fun d : During n => convLen (n d.i))
    z (data.transfer E) ((scanIndex hn).add (hn.transfer E))
  refine arrayNow hn _ ((low.add high).congr fun d => ?_)
  change z d d.j+(if d.j+n d.i<convLen (n d.i) then z d (d.j+n d.i) else (0 : F.K))=_
  rw [fold d.hj]
  split
  · rfl
  next h => rw [beyond (Nat.le_of_not_lt h)]


variable [Quarter] [PhaseLaw]
abbrev Input := p w (p sc (p (a (c .left)) (a (c .right))))
abbrev Job := Sizes × Vec × Vec
def load (d:Nat→Nat) (i : Job) : Input.Cell :=
  (i.1.val,knot ((batchPlan d).modulus (convLen i.1.val)),Tape.tab i.1.val i.2.1,Tape.tab i.1.val i.2.2)

theorem folded {d:Nat→Nat}
    (h:(batchPlan d).Task true convLen convLen Input .both
      (fun n (x:Vec×Vec)=>(n,knot ((batchPlan d).modulus (convLen n)),Tape.tab n x.1,Tape.tab n x.2))
      (fun n x=>linearCoeff n x.1 x.2)):
    (batchPlan d).Task true convLen id Input .both
      (fun n (x:Vec×Vec)=>(n,knot ((batchPlan d).modulus (convLen n)),Tape.tab n x.1,Tape.tab n x.2))
      (fun n x=>cyclic n x.1 x.2):=by
  let n (i:Job):=i.1.val
  let B:Bench true Job:=⟨n,Input,load d⟩
  have w:B.FreeWord n:=⟨Can.first.toPoly _,Small.self _⟩
  refine Pro9.B10.Sparse.hold h (fun e data=>?_)
  exact (foldPaid (n:=n) (x:=fun i:Job=>i.2.1) (y:=fun i:Job=>i.2.2) (w.transfer e) data).mono
    (fun i=>by unfold Plan.budget convLen;dsimp [n];omega)
end
end Pro9.B10.Q64.Compact.CyclicFold
end

/- The native output and cost contract for Logception3. -/
open Pro9.B10 LineWalsh

open Nat (le_trans)
open OAI.PowerSaving RAM Bench Ty Modulus ReelKit Spectral SumRing
open Venue hiding cat
namespace Pro9.B10.Q64
namespace Fixed.Wrap
variable [F:Venue]
abbrev Vec := Compact.CyclicFold.Vec (F:=F)
def cyclic (n:Nat) (x y:Vec) (j:Nat) := Compact.CyclicFold.cyclic n x y j
end Fixed.Wrap
namespace Iterated.Wrap
abbrev Input := Compact.CyclicFold.Input
end Iterated.Wrap
end Pro9.B10.Q64
namespace Pro9.B10.Q64.Iterated.Audit
open Fixed
def segment63 : Nat→Nat→Nat
  | 0,_=>1
  | k+1,m=>(m-1)*segment63 k (lg m)

theorem segment63_eq (m:Nat):segment63 (star m) m=lower m:=by
  induction m using Nat.strongRecOn with
  | ind m ih=>
    unfold lower
    rw [prod]
    split
    · rw [star,ite_eq_left (by assumption),segment63]
    rename_i q
    have e:1<m:=by omega
    rw [star_step e,segment63,ih _ (descent e)]
    rfl

def product63 (n:Nat):=segment63 (star n-1) (lg n)
theorem product63_eq (n:Nat):product63 n=lower (lg n):=by
  unfold product63
  by_cases h:1<n
  · rw [star_step h,Nat.add_sub_cancel,segment63_eq]
  have p:lg n=0:=by unfold lg;rw [ite_eq_left (by omega)]
  rw [p,star,ite_eq_left (by omega),segment63]
  unfold lower;rw [prod,ite_eq_left (by decide)]

def cost63 (C E n:Nat):=C*n*(product63 n).sqrt*2^(E*star n)
noncomputable section
variable [F:Venue]
def pairInput (n:Nat) (r:F.K) (x:Wrap.Vec×Wrap.Vec):Wrap.Input.Cell :=
  (n,r,Tape.tab n x.1,Tape.tab n x.2)
end
end Pro9.B10.Q64.Iterated.Audit
namespace Pro9.B10.Q64.Iterated.Explicit
open Fixed
open Compact (Prices Within prepare)
open Audit (cost63 product63_eq pairInput)
theorem oneRadical (P s:Nat):
    P.sqrt * 2^(69*s) ≤ (P * 2^(138*s)).sqrt := by
  have b:(P.sqrt * 2^(69*s))^2 ≤ P * 2^(138*s) := by
    rw [Nat.mul_pow,show 138*s=(69*s)*2 by omega,←Nat.pow_mul]
    exact Nat.mul_le_mul_right _ (sq_l P)
  apply Nat.le_of_not_lt
  intro h
  exact Nat.not_le_of_lt (sq_h _) (Nat.le_trans (Nat.pow_le_pow_left h 2) b)

noncomputable section
variable [F:Venue] [Quarter] [PhaseLaw]
omit F [Quarter] [PhaseLaw] in
private theorem length_dvd_modulus (d:Nat→Nat) (N:Nat):N∣(batchPlan d).modulus N := by
  unfold Plan.modulus
  split
  · exact ⟨2*(batchPlan d).volume N*2^(batchPlan d).order N,by ac0⟩
  · exact Nat.dvd_refl _
def OutputAt (E:Nat) (d:Nat→Nat) (mode:Bool) (N L:Nat→Nat) {X:Type} (t:Ty) (cl:Paint)
    (load:Nat→F.K→X→t.Cell) (out:Nat→X→(Nat→F.K)) : Prop :=
  ∃(o:Prog false w w) (s:Prog mode t (a (c cl))) (C p:Nat),
    ∀ n, 0<n →
      let v:=exec o n
      let m:=v.val
      v.valid ∧ v.peak≤(n+2)^p ∧ m=(batchPlan d).modulus (N n) ∧
      0<m ∧ m<8*N n^3 ∧ N n∣m ∧ PrimRoot (knot m) m ∧ knot m^(m/N n)=knot (N n) ∧
        ∀ x, let z:=exec s (load n (knot m) x)
             z.valid ∧ z.peak≤(n+2)^p ∧ z.val=Tape.tab (L n) (out n x) ∧
             v.work+1+z.work+10*(n+2)≤(n+2)^p ∧
             v.work+1+z.work≤cost63 C E n
def AllAt (E:Nat) (d:Nat→Nat):Prop :=
  OutputAt E d false id id (p w (p sc (a (c .left)))) .left
      (fun n r (x:Wrap.Vec)=>(n,r,Tape.tab n x))
      (fun n x=>freq n (knot n) x) ∧
  OutputAt E d true convLen convLen Wrap.Input .both pairInput
      (fun n x=>linearCoeff n x.1 x.2) ∧
  OutputAt E d true convLen id Wrap.Input .both pairInput
      (fun n x=>Wrap.cyclic n x.1 x.2)

variable {d:Nat→Nat} {mode:Bool} {N L:Nat→Nat} {X:Type} {t:Ty} {cl:Paint}
  {load:Nat→F.K→X→t.Cell} {out:Nat→X→(Nat→F.K)}
/-- Close preprocessing and execution together, for arbitrary output length. -/
private theorem wireAt [Venue.Char0] (bounds:Prices d) (span:∀n,n≤N n ∧ N n≤2*n)
    (hk:lengthOnly.FreeWord fun i=>N (entry i))
    (task:(batchPlan d).Task mode N L t cl
      (fun n x=>load n (knot ((batchPlan d).modulus (N n))) x) out):
    OutputAt 69 d mode N L t cl load out:=by
  have prep:=prepare bounds
  let M i:=N (entry i)
  have pos (i:Sizes):0<M i:=le_trans i.2 (span _).1
  obtain ⟨s,b,p,r⟩:=Can.unfold_bound task
  obtain ⟨o,a,q,ho⟩:=Can.unfold_bound (prep.order hk pos)
  obtain ⟨C,bill⟩:=bounds span a b
  let P:=batchPlan d
  have g:Small entry M:=((Small.const _ 2).mul (Small.self _)).mono fun i=>(span _).2
  have total:Small entry (fun i=>P.total a b N (entry i)):=
    (Small.const _ (a+1+b)).mul (((prep.small M pos).trans g).add (.const _ 1))
  have u:=(Small.self entry).add (Small.const _ 2)
  obtain ⟨degree,cap⟩:=((total.add ((Small.const _ 10).mul u)).max (u.pow q)).max (u.pow p)
  refine ⟨o,s,C,degree,fun n hn=>?_⟩
  have h:max (max (P.total a b N n+10*(n+2)) ((n+2)^q)) ((n+2)^p)≤(n+2)^degree:=cap ⟨n,hn⟩
  obtain ⟨pair,pb⟩:=Nat.max_le.mp h
  obtain ⟨poly,qb⟩:=Nat.max_le.mp pair
  have v:=ho ⟨n,hn⟩
  obtain ⟨positive,bound⟩:=P.modulusBound (N n) (le_trans hn (span _).1)
  have div:=length_dvd_modulus d (N n)
  dsimp only
  erw [show (exec o n).val=P.modulus (N n) from v.result]
  refine ⟨v.valid,le_trans v.bound qb,rfl,positive,bound,div,knot_primitive _ positive,
    knot_factor positive div,fun x=>?_⟩
  have z:=r (⟨n,hn⟩,x)
  have tim:=(Nat.add_le_add (Nat.add_le_add_right v.time 1) z.time)
  have fee:a*(P.budget (N n)+1)+1+b*(P.budget (N n)+1)≤P.total a b N n:=by
    unfold Plan.total
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul];omega
  have paid:=le_trans tim fee
  refine ⟨z.valid,le_trans z.bound pb,z.result,le_trans (Nat.add_le_add_right paid _) poly,?_⟩
  rw [cost63,product63_eq,Nat.mul_assoc C n,Nat.mul_assoc C]
  exact le_trans paid (bill n hn)

end
variable [F:Venue] [Venue.Char0] [Quarter] [PhaseLaw]
theorem transferAt {d:Nat→Nat}
    (engine:∀mode:Bool, FourierKernel.{0} (batchPlan d) mode) (bounds:Prices d):AllAt 69 d:=by
  have straight:∀n:Nat,n≤id n ∧ id n≤2*n:=by simp [id,Nat.two_mul]
  have padded:∀n:Nat,n≤convLen n ∧ convLen n≤2*n:=
    fun n=>⟨by cases n <;> simp [convLen,Nat.two_mul],Nat.sub_le ..⟩
  have length:lengthOnly.FreeWord fun i=>convLen (entry i):=
    ((WordIn.wc 2).mul lengthOnly_word).sub (WordIn.wc 1)
  have right:=(engine true).paired
  refine ⟨wireAt bounds straight lengthOnly_word (engine false).deliver,
    wireAt bounds padded length right,wireAt bounds padded length (Compact.CyclicFold.folded right)⟩

theorem fromRuns [Dual] [Reflect]
    (run:Runs (fun k=>2^k*Compact.invoice k)):∃d:Nat→Nat,AllAt 69 d :=by
  obtain ⟨d,engine,prices⟩:=Compact.outer run
  exact ⟨d,transferAt engine prices⟩
end Pro9.B10.Q64.Iterated.Explicit
