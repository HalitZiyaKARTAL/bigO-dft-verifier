/- The same recursive bank supplies
   the center Walsh and the unweighted child to either panel readout. -/
prelude
import Submission.RecursivePanel
section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty
open Venue hiding cat start
open Pro8 JointSelector MixedLifts Label JordanTape Stream238 Dot.Weave
open Nat (mul_le_mul_left le_of_lt le_refl le_trans)
namespace Pro9.B10.Q64.Fixed.Twin
open Joint (Kind Job)
open Joint.Kind
open StreamRoot (panel Good)
open CounterSupport.Batch (len)
noncomputable section
abbrev Plan:=Fine.Plan
def due (d:Plan) (u:Job):Nat:=
  match u.1 with
  | walsh=>min (d.due u.2) (Fixed.bill 0 u.2)
  | sign=>2^u.2*len u.2^129
  | pencil=>2^u.2*max 1 (Nested.price d.G u.2)

theorem wide (d:Plan) (u:Job):2^u.2≤due d u:=by
  unfold due; split
  · exact Nat.le_min.mpr ⟨Nat.le_mul_of_pos_right _ (Nat.succ_pos _),Nat.le_mul_of_pos_right _ (Nat.succ_pos _)⟩
  · exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (ypos _))
  exact Nat.le_mul_of_pos_right _ (Nat.le_max_left ..)

variable [σ:Venue]

def act (u:Job):Op:=
  match u.1 with
  |walsh=>Slab.H u.2 0
  |sign=>Orbit.standard u.2
  |pencil=>Bare.T (panel u.2).m (panel u.2).f

abbrev jobs:=Joint.fromJobs act
abbrev Frame (cl:Paint) (d:Plan):=Call.Frame jobs cl (due d)
abbrev branch (cl:Paint) (d:Plan):=Call.branch jobs cl (due d)
abbrev Body (mode:Bool) (cl:Paint) (d:Plan) (v:Nat→Prop):=Call.Body jobs mode cl (due d) v

variable {mode:Bool} {cl:Paint} {ι:Type} {d:Plan}
theorem finite [Venue.Char0] : Call.Finite jobs mode cl:=by
  intro ι r bank k L on below
  cases on
  · exact FiniteRows.walsh below
  · exact FiniteRows.orbit below
  · exact FiniteRows.pencil (fun n => (panel n).m) (fun n => (panel n).f)
      below (fun i => StreamRoot.footprint (k i))

theorem center (f:ι→Frame cl d) (k:ι→Nat) (down:∀i,k i<(f i).job.2)
    {v:Nat→Nat} (cap:∀n,due d (walsh,n)≤v n):
    Slab.Walsh mode cl ((branch cl d).comap f) k (fun i=>(f i).scalar*v (k i)):=by
  have j:=Call.use (mode:=mode) walsh f k down
  have z:=j.mono (fun _=>le_refl _) (fun i=>mul_le_mul_left (f i.1).scalar (cap (k i.1)))
  exact Able.cong z (fun _=>rfl) (fun _=>walsh_image ..)

theorem supply (f:ι→Frame cl d) (k:ι→Nat) (job:∀i,k i=(f i).job.2):
    Wire.Supply mode cl ((branch cl d).comap f) k (fun i=>(f i).scalar):=by
  intro κ φ m h
  have s:=Call.use (mode:=mode) sign (fun i=>f (φ i)) m
    (fun i=>by rw [←job];exact h i)
  simp only [jobs,Joint.fromJobs,act,Orbit.standard,JordanWigner.sum_eq,Executes] at s
  exact Able.mono s (fun _=>le_refl _) (fun i=>mul_le_mul_left _
    (mul_le_mul_left _ (Nat.pow_le_pow_left (ymono (le_of_lt (h i.1))) _)))

theorem call (f:ι→Frame cl d) (k:ι→Nat) (g:∀i,Good (k i))
    (down:∀i,k i<(f i).job.2):
    Executes mode cl ((branch cl d).comap f) (fun i=>2^k i) (hdr:=w) k
      (fun i=>Bare.T (panel (k i)).m (panel (k i)).f)
      (fun i=>2^k i*Nested.price d.G (k i)) (fun i=>(f i).scalar*(2^k i*Nested.price d.G (k i))):=by
  have x:=Call.use (mode:=mode) pencil f k down
  have eq i:=Nat.max_eq_right (Nested.live d.good.pos (g i))
  simp only [due,eq] at x
  exact x.mono (fun _=>Nat.zero_le _) (fun _=>le_refl _)
open Label.Panel
variable [Venue.Char0]

theorem readout {hdr:Ty} (f:ι→Frame cl d) (k:ι→Nat)
    (H:ι→hdr.Cell) (job:∀i,k i=(f i).job.2) (g:∀i,Good (k i)) (deep:∀i,Nested.Deep (k i))
    (t:ThinStock (antimix mode ((branch cl d).comap f) H) k (fun i=>panel (k i))):
    let q i:=Nested.cost (Nested.price d.G) (panel (k i))
    ∀plain,Executes mode cl ((branch cl d).comap f) (fun i=>2^k i) H
      (fun i=>Arm.readout plain (panel (k i)) (k i))
      (fun i=>2^k i*Fine.price (k i) (q i))
      (fun i=>(f i).scalar*2^k i*Fine.price (k i) (q i)):=by
  intro q plain
  let b:=(branch cl d).comap f
  have config i:=Nested.setup (g i) (deep i)
  let C i:=panel (k i)
  let next i:=Nested.L (C i)
  have child:=call (mode:=mode) f next deep
    (fun i=>by rw [←job];exact (config i).descent)
  rw [funext fun i=>Nested.row (show (panel (next i)).m=Nested.m (C i) from rfl)
    (show (panel (next i)).f=Nested.f (C i) from rfl)] at child
  let u i:=(f i).scalar
  let U i:=2^k i*q i
  have pilot:=Nested.run (Nested.price d.G) (C:=C) (mode:=mode) (k:=k) (cl:=cl)
    (bank:=b) (head:=H) (u:=u) config t (StreamPilot.narrow g)
    child
  have wa:=center (mode:=mode) (v:=Fixed.bill 0) f (fun i=>(panel (k i)).f)
    (fun i=>by rw [←job];exact StreamRoot.fdown (g i)) (fun _=>Nat.min_le_right ..)
  exact StreamRoot.assemble plain (C:=C) (R:=u) (U:=U) (V:=fun i=>u i*U i)
      (W:=fun i=>u i*Fixed.bill 0 (C i).f) (D:=fun i=>StreamRoot.home (k i))
      (StreamRoot.stock g t) (fun i=>StreamRoot.wide (k i)) (fun i=>StreamRoot.room (g i))
      (supply f k job) wa pilot (fun i=>Fine.workCap (g i) (q i))
      (fun i=>Fine.feeCap (g i) (u i) (q i))
end
end Pro9.B10.Q64.Fixed.Twin

namespace Pro9.B10.Q64.Fixed.Fine
open StreamRoot
noncomputable section
/- Build the charged job plan once. The public Walsh solver and
   the compact row proof both use this same recursive body. -/
variable [σ:Venue] [Venue.Char0]

def tariff {G:Nat→Nat} (okG:Factor G):Twin.Plan:=⟨G,okG,repairB,by decide⟩

theorem paidJobs (d:Fine.Plan) (reserve:repairB≤d.D)
    (grow:Tail fun k=>Nested.A*StreamRoot.z k*d.G (Nested.L (panel k))≤d.G k)
    (mode:Bool) (cl:Paint):∃valid,Tail valid ∧ Twin.Body mode cl d valid:=by
  obtain ⟨A,apos,repair⟩:=Halo.repair.{0} mode cl
  have all:=(Nested.eventual.and (Nested.close d.good.pos grow)).and
    (d.smallPrice.and (repairCost A apos d reserve))
  refine ⟨_,all,?_⟩
  change Twin.Body mode cl d _
  intro ι on f k good
  let B:=(Twin.branch cl d).comap f
  let u i:=(f i).scalar
  have hw:Small B.B (fun i=>2^k i):=Small.self _
  have sc i:Good (k i):=(good i).1.1.1
  have child i:Nested.Deep (k i):=(good i).1.1.2
  have close i:= (good i).1.2
  obtain ⟨s,H,load,g,wingCode⟩:=StreamRoot.mountWing mode hw sc
  have output:=Twin.readout (mode:=mode) f k H (fun _=>rfl) sc child g
  cases on with
  | sign=>
    have a:=CounterSupport.Batch.Drive.signed mode cl
    exact Able.mono (Able.of_can (a.reindex (Prod.map k id))) (fun _=>le_refl _) (fun _=>Nat.zero_le _)
  | pencil=>
    have plain:=output true
    simp only [Arm.readout,ite_true] at plain
    simp only [Twin.due]
    have r i:=le_trans (close i) (Nat.le_max_right 1 (Nested.price d.G (k i)))
    exact (plain.header load).mono (fun i=>Plain.workOK (Nat.le_max_left ..) (r i.1)) (fun i=>Plain.feeOK (r i.1) _)
  | walsh=>
    have room i:=(good i).2.2.1
    have small (i:ι):(panel (k i)).m<k i:=by
      have a:2*(panel (k i)).f*(panel (k i)).m+(panel (k i)).m≤k i:=Halo.Room.fits (room i)
      have b:0<2*(panel (k i)).f*(panel (k i)).m:=Nat.mul_pos (Nat.mul_pos (by decide)
        (fits (sc i)).1.nonzero) (g.shape i).mp
      omega
    have self (n:ι→Nat) (down:∀i,n i<k i):=Twin.center (mode:=mode) (v:=d.due) f n down (fun _=>Nat.min_le_left ..)
    have left:=self (fun i=>(panel (k i)).n) (fun i=>(fits (sc i)).1.taken)
    have top:=self (fun i=>(panel (k i)).m) small
    have rest:=self (fun i=>k i-(panel (k i)).n) (fun i=>(fits (sc i)).1.leftover)
    have task:=output false
    simp only [Arm.readout,Bool.false_eq_true,ite_false] at task
    let nm i:=(panel (k i)).m
    let nf i:=(panel (k i)).f
    have done:=repair (bank:=B) (head:=H) (m:=nm) (f:=nf) (h:=fun i=>StreamRoot.wing (k i)) (k:=k)
      g.m wingCode g.k g.kit room task left top rest

    have z i:=(good i).2.2.2 (u i) _ (close i)
    have eq (i:ι):Twin.due d (.walsh,k i)=d.due (k i):=
      Nat.min_eq_left (good i).2.1
    simp only [eq]
    refine (done.header load).mono ?_ (fun i=>(z i.1).2)
    rintro ⟨i,_⟩
    exact le_trans (Nat.add_le_add_right (Nat.le_add_right ..) _) (z i).1
theorem joined {G:Nat→Nat} (okG:Factor G)
    (grow:Tail fun k=>Nested.A*StreamRoot.z k*G (Nested.L (panel k))≤G k)
    :Fine.Solved G:=by
  intro mode cl
  let d:=tariff okG
  obtain ⟨_,good,pay⟩:=paidJobs d (le_refl _) grow mode cl
  have run:=Call.solve (mode:=mode) (cl:=cl) Twin.finite (Twin.due d) (Twin.wide d)
    good pay Joint.Kind.walsh (id:Nat→Nat)
  refine Can.weaken (Can.congr run (fun _=>walsh_image ..)) ⟨d.D,?_⟩
  intro i
  rw [Nat.mul_succ]
  exact Nat.add_le_add (le_trans (Nat.min_le_left ..) (d.toRate _)) d.live
end
end Pro9.B10.Q64.Fixed.Fine
end
