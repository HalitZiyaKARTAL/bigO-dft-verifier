prelude
import Submission.HalitZiyaKARTAL_31_SignedSweepsAndFrozenLayouts




section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 780000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace

open EntryClock.Instance.Mid Patch.Clock Patch.Clock.Record
variable {q : ι→Plan} {j f : ι→Nat}

def values (n t : Nat) : Tape F.K := Tape.tab (n+1) (fun k=>Threshold.u F.K k t)

theorem tariff (N : b.PolyWord n) (T : b.PolyWord t) :
    b.Computes sc (fun i=>Threshold.u F.K (n i) (t i)) := by
  let tab i := values (F:=F) (n i)
  have build : b.Computes (.a sc) (fun i=>tab i (t i)) := by
    refine Bench.loop (t:=.a sc) T tab ?_ ?_
    · refine Bench.tab (t:=sc) (N.add (.wc 1)) (fun _ k=>Threshold.u F.K k 0) ?_
      have z := Bench.scanIndex (N.add (.wc 1))
      refine (PolyCan.branch (t:=sc) z.dry Can.one Can.zero).congr ?_
      intro d
      cases d.j <;> rfl
    let c := b.climbs t (.a sc) tab
    have link : c.PolyReads b During.i := .climbs _ _ _
    let sz := (draw link N).add (.wc 1)
    refine Bench.tab (t:=sc) sz (fun i k=>Threshold.u F.K k (i.j+1)) ?_
    have curr := Bench.scanIndex sz
    have r := FreeReads.scan c (fun i=>n i.i+1)
    have tape : c.Computes (.a sc) (fun i=>tab i.i i.j) := Can.second.snd
    have arg := tape.transfer r
    have left := Can.pick (t:=sc) (fun i k=>Threshold.u F.K k i.i.j)
      arg (curr.sub (.wc 1)).dry (fun i=>Nat.lt_of_le_of_lt (Nat.sub_le ..) i.hj)

    have right := Can.pick (t:=sc) (fun i k=>Threshold.u F.K k i.i.j)
      arg curr.dry (fun i=>i.hj)
    refine (PolyCan.branch (t:=sc) curr.dry Can.zero (Can.sub left right)).congr ?_
    intro d
    cases d.j <;> rfl
  exact Can.pick (t:=sc) (fun i k=>Threshold.u F.K k (t i)) build N.dry
    (fun _=>Nat.lt_succ_self _)
#print axioms tariff

end
end HalitZiyaKARTALNative71.Gate
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 780000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace

open EntryClock.Instance.Mid Patch.Clock Patch.Clock.Record
variable {q : ι→Plan} {j f : ι→Nat}

omit F in
theorem pop_eq (n y : Nat) :
    pop (Record.kept n y) = Threshold.marks (Record.low (64*n) ((y-Record.offset n)%2^(64*n))) := by
  by_cases h : y<Record.offset n
  · rw [Record.kept,ite_eq_left h,Nat.sub_eq_zero_of_le (Nat.le_of_lt h),Nat.zero_mod]
    have z (k : Nat) : Threshold.marks (Record.low k 0) = 0 := by
      induction k with
      | zero=>rfl
      | succ k ih=>exact ih
    exact (z _).symm
  · simp only [Record.kept,ite_eq_right h,Record.read,schema,Patch.unpack,pop]

def counts (y n k : Nat) : Nat :=
  Threshold.marks (Record.low k (y/2^(n-k)))

omit F in
theorem boundCount (y n k : Nat) : counts y n k ≤ k := by
  have z (k y : Nat) : Threshold.marks (Record.low k y) ≤ k := by
    induction k generalizing y with
    | zero=>exact Nat.le_refl _
    | succ k ih=>
      rw [Record.low]
      cases y%2==1
      · exact Nat.le_succ_of_le (ih _)
      · exact Nat.succ_le_succ (ih _)
  exact z _ _

omit F in
theorem countNext (y n k : Nat) (lt : k<n) :
    counts y n (k+1) = counts y n k + y/2^(n-(k+1))%2 := by
  unfold counts
  rw [Record.low,Nat.div_div_eq_div_mul,←Nat.pow_succ,show (n-(k+1)).succ=n-k by omega]
  rcases Nat.mod_two_eq_zero_or_one (y/2^(n-(k+1))) with h|h <;> rw [h] <;> rfl

theorem countBits (N : b.PolyWord n) (J : b.PolyWord j)
    (room : Small b.size (fun i=>2^n i)) :
    b.PolyWord (fun i=>Threshold.marks (Record.low (n i) (j i))) := by
  let v i := counts (j i) (n i)
  have z : b.Computes w (fun i=>v i (n i)) := by
    refine Bench.loop (t:=w) N v (Can.wc 0) ?_
    let c := b.climbs n w v
    have p : c.PolyReads b During.i := .climbs _ _ _
    have k := climbIndex (t:=w) N v
    have pwr := ((draw p N).sub (k.add (.wc 1))).pow2
      ((room.reindex During.i).mono fun i=>Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
    have acc : c.PolyWord (fun i=>v i.i i.j) :=
      ⟨Can.second.snd,k.small.mono fun _=>boundCount ..⟩
    exact (acc.add (((draw p J).div pwr).residue (.wc 2))).dry.congr
      fun i=>(countNext _ _ _ i.hj).symm
  have out : b.PolyWord (fun i=>v i (n i)) := ⟨z,N.small.mono fun _=>boundCount ..⟩
  exact out.congr fun i=>by simp only [v,counts,Nat.sub_self,Nat.pow_zero,Nat.div_one]

theorem Meta.popCode (a : Meta b q) (J : b.PolyWord j) :
    b.PolyWord (fun i=>pop (Record.kept (q i).b (j i))) :=
  (countBits ((WordIn.wc 64).mul a.value) ((J.sub a.y).residue a.length) a.length.small).congr
    (fun _=>(pop_eq _ _).symm)
#print axioms Meta.popCode

end
end HalitZiyaKARTALNative71.Gate
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 780000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace

open EntryClock.Instance.Mid Patch.Clock Patch.Clock.Record
variable {q : ι→Plan} {j f : ι→Nat}

def pay (q : Plan) (j k : Nat) : F.K :=
  invoice F.K (29*q.b)
    ((((deckAtWord q j).data.drop (q.B-k)).map (Record.kept q.b)).map pop)

theorem payStart (q : Plan) (j : Nat) : pay (F:=F) q j 0=1 := by
  simp only [pay,Nat.sub_zero,←(deckAtWord q j).size,List.drop_length,List.map_nil,invoice]

theorem payStep (q : Plan) (j k : Nat) (lt : k<q.B) :
    let y := j/(R q)^(q.B-(k+1))%R q
    let a := pop (Record.kept q.b y)
    let v := pay (F:=F) q j k
    pay (F:=F) q j (k+1) = if a=0 then v else Threshold.u F.K (29*q.b) a * v := by
  intro y a v
  have v0 : q.B-(k+1)<q.B := by omega
  have t := List.drop_eq_getElem_cons (l:=(deckAtWord q j).data) (i:=q.B-(k+1))
    (by rw [Deck.size];exact v0)
  rw [show q.B-(k+1)+1=q.B-k by omega,deckWord _ _ _ v0] at t
  unfold pay
  rw [t,List.map_cons,List.map_cons,invoice]
  <;> rfl

theorem scaleEnd (q : Plan) (j : Nat) :
    let z := deckAtWord q j
    let n := Patch.flags z.frags
    z.scale F.K = if n=0 then 1 else -(pay (F:=F) q j q.B * Threshold.u F.K q.threshold n) := by
  simp only [Deck.scale,Deck.tally,pay,Nat.sub_self,List.drop_zero,Deck.frags,
    List.take_of_length_le (Nat.le_of_eq (deckAtWord q j).size)]

theorem Meta.payCode (a : Meta b q) (J : b.PolyWord j) :
    b.Computes sc (fun i=>pay (F:=F) (q i) (j i) (q i).B) := by
  let count i := (q i).B
  let fees i := pay (F:=F) (q i) (j i)
  refine Bench.loop (t:=sc) a.blocks fees ?_ ?_
  · exact Can.one.congr fun _=>(payStart _ _).symm
  let c := b.climbs count sc fees
  have link : c.PolyReads b During.i := .climbs _ _ _
  have z := a.via link
  have K : c.PolyWord During.j := climbIndex (t:=sc) a.blocks fees
  have t := z.blocks.sub (K.add (.wc 1))
  have rank := z.rank (draw link J) t (fun i=>by
    change count i.i-(i.j+1)<count i.i
    have := i.hj;omega)
  have weight := z.popCode rank
  have fee := tariff ((WordIn.wc 29).mul z.value) weight
  have acc : c.Computes sc (fun i=>fees i.i i.j) := Can.second.snd
  exact (PolyCan.branch weight.dry acc (Can.mul fee acc)).congr
    fun i=>(payStep _ _ _ i.hj).symm

theorem Meta.scaleCode (a : Meta b q) (J : b.PolyWord j) :
    b.Computes sc (fun i=>(deckAtWord (q i) (j i)).scale F.K) := by
  have flags := (a.decoder J).1
  have value := Can.mul (a.payCode J) (tariff a.threshold flags)
  exact (PolyCan.branch flags.dry Can.one (PolyCan.neg value)).congr fun _=>(scaleEnd _ _).symm
#print axioms Meta.scaleCode

end
end HalitZiyaKARTALNative71.Gate
end


section
namespace EntryClock.Instance.Mid
open Patch Patch.Clock Patch.Clock.Record
set_option maxHeartbeats 730000
set_option maxRecDepth 3000

structure Reader where
  seen : Bool
  skip : Nat
  rest : Nat
  value : Nat

namespace Reader
def move (s : Reader) (b : Bool) : Reader :=
  if b then
    if s.seen then ⟨true,0,s.rest/2^s.skip,s.value ^^^ (s.rest%2^s.skip)⟩
    else ⟨true,0,s.rest,s.value⟩
  else ⟨s.seen,s.skip+1,s.rest,s.value⟩

def stream (s : Reader) (bs : List Bool) :=
  if s.seen then Patch.Clock.restore s.value (Patch.unpack (afterMark s.skip bs) s.rest)
  else s.value :: Patch.Clock.restore s.value (Patch.unpack (gaps bs) s.rest)

theorem marked (s : Reader) (bs : List Bool) :
    s.stream (true::bs) = (s.move true).value :: (s.move true).stream bs := by
  rcases s with ⟨_|_,k,r,v⟩ <;> rfl
theorem free (s : Reader) (bs : List Bool) :
    s.stream (false::bs) = (s.move false).stream bs := by
  rcases s with ⟨_|_,k,r,v⟩ <;> rfl

def fetch (s : Reader) (bs : List Bool) (t : Nat) :=
  let a := bs.take t
  let u := a.foldl move s
  if bs[t]?=some true then some (u.move true).value else none

theorem decode (s : Reader) (bs : List Bool) (xs : List Nat)
    (h : bs.length≤xs.length+Patch.marks bs) (t : Nat) :
    (((weave bs (s.stream bs) xs)[t]?).getD (none,none)).1 = s.fetch bs t := by
  induction bs generalizing s xs t with
  | nil => cases t <;> rfl
  | cons b bs ih =>
    cases b
    · rw [List.length_cons,Patch.marks] at h
      cases xs with
      | nil =>
        have u : Patch.marks bs ≤ bs.length := by
          clear h ih
          induction bs with
          | nil => exact Nat.le_refl _
          | cons b bs z=>cases b <;> rw [Patch.marks,List.length_cons] <;> omega
        rw [List.length_nil] at h;omega
      | cons x xs =>
        rw [List.length_cons] at h
        rw [free,weave]
        cases t with
        | zero=>rfl
        | succ t=>exact ih (s.move false) xs (by omega) t
    · rw [List.length_cons,Patch.marks] at h
      rw [marked,weave]
      cases t with
      | zero=>rfl
      | succ t=>exact ih (s.move true) xs (by omega) t
#print axioms decode
end Reader
end EntryClock.Instance.Mid
end


section
namespace EntryClock.Instance.Mid
open Patch Patch.Clock Patch.Clock.Record
set_option maxHeartbeats 730000
set_option maxRecDepth 3000

namespace Reader
theorem takeFields (ws vs : List Nat) (x : Nat) :
   (Patch.unpack (ws++vs) x).take ws.length = Patch.unpack ws x := by
  induction ws generalizing x with
  | nil => rfl
  | cons w ws ih => rw [List.cons_append,List.length_cons,Patch.unpack,List.take_succ_cons,ih,Patch.unpack]
theorem lenFields (ws : List Nat) (x : Nat) :
    (Patch.unpack ws x).length=ws.length := by
  induction ws generalizing x with
  | nil => rfl
  | cons w ws ih => rw [Patch.unpack,List.length_cons,List.length_cons,ih]
theorem lenLow (n x : Nat) : (Record.low n x).length=n := by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>rw [Record.low,List.length_cons,ih]

def maskAt (n y : Nat) := Record.low (64*n) (y%2^(64*n))
def base (n y : Nat) := y/2^(64*n)/2^n
def start (n y : Nat) : Reader := ⟨false,0,base n y/2^(4*n),base n y%2^(4*n)⟩

theorem plain (r n t : Nat) :
    (((expose n (.inl r))[t]?).getD (none,none)).1=none := by
  rw [expose,List.getElem?_map]
  cases (Patch.unpack (List.replicate (64*n) 4) r)[t]? <;>rfl

theorem peek (n r t : Nat) :
    (((expose n (Record.kept n r))[t]?).getD (none,none)).1 =
      if r< Record.offset n then none else
        (start n (r-Record.offset n)).fetch (maskAt n (r-Record.offset n)) t := by
  by_cases a : r<Record.offset n
  · rw [Record.kept,ite_eq_left a,ite_eq_left a,plain]
  rw [Record.kept,ite_eq_right a,ite_eq_right a]
  let y := r-Record.offset n
  let bs := maskAt n y
  let ws := gaps bs
  let p := start n y
  let endFields := fill n bs :: List.replicate (64*n-Patch.marks bs) 4
  let cells := Patch.unpack (ws++endFields) p.rest
  change (((weave bs (p.value :: Patch.Clock.restore p.value (cells.take ws.length))
    (cells.drop (ws.length+1)))[t]?).getD (none,none)).1=_
  have a0 : cells.take ws.length=Patch.unpack ws p.rest := takeFields ..
  rw [a0]
  refine p.decode bs _ ?_ t
  have eq : bs.length=64*n := lenLow ..
  rw [List.length_drop,show cells.length=(ws++endFields).length from lenFields ..,
    List.length_append]
  unfold endFields
  rw [List.length_cons,List.length_replicate]
  omega
#print axioms peek
end Reader
end EntryClock.Instance.Mid
end


section
namespace EntryClock.Instance.Mid
open Patch Patch.Clock Patch.Clock.Record
set_option maxHeartbeats 730000
set_option maxRecDepth 3000

namespace Reader

theorem lowNth (n y t : Nat) (lt : t<n) :
    (Record.low n y)[t]? = some (y/2^t%2 == 1) := by
  induction n generalizing t y with
  | zero=>omega
  | succ n ih=>
    cases t with
    | zero=>rw [Record.low,Nat.pow_zero,Nat.div_one];rfl
    | succ t=>
      rw [Record.low,List.getElem?_cons_succ,ih _ _ (Nat.lt_of_succ_lt_succ lt),
        Nat.div_div_eq_div_mul,Nat.pow_succ']

def bit (n y k : Nat) := ((y%2^(64*n))/2^k%2 == 1)
def stage (n y k : Nat) := ((maskAt n y).take k).foldl move (start n y)

theorem advance (n y k : Nat) (lt : k<64*n) :
    stage n y (k+1) = (stage n y k).move (bit n y k) := by
  have h : k<(maskAt n y).length := by rw [maskAt,lenLow];exact lt
  have a : (maskAt n y)[k] = bit n y k :=
    Option.some.inj ((List.getElem?_eq_getElem h).symm.trans (lowNth _ _ _ lt))
  unfold stage
  rw [List.take_succ_eq_append_getElem h,List.foldl_append,a]
  rfl

theorem fetchEq (n y k : Nat) (lt : k<64*n) :
    (start n y).fetch (maskAt n y) k =
    if bit n y k then some (stage n y (k+1)).value else none := by
  rw [advance _ _ _ lt]
  unfold fetch
  rw [maskAt,lowNth _ _ _ lt]
  unfold bit stage maskAt
  cases (y%2^(64*n)/2^k%2==1) <;>rfl

theorem room (n y k : Nat) (le : k≤64*n) :
    (stage n y k).skip≤k ∧ (stage n y k).rest≤y ∧ (stage n y k).value<2^(64*n) := by
  induction k with
  | zero=>
    refine ⟨Nat.le_refl _,?_,?_⟩
    · exact Nat.le_trans (Nat.div_le_self ..) (Nat.le_trans (Nat.div_le_self ..) (Nat.div_le_self ..))
    · exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos (4*n)))
        (Nat.pow_le_pow_right (by decide) (by omega))
  | succ k ih=>
    obtain ⟨a,b,c⟩ := ih (Nat.le_of_succ_le le)
    rw [advance n y k le,move]
    split
    · split
      · exact ⟨Nat.zero_le _,Nat.le_trans (Nat.div_le_self ..) b,
          Nat.xor_lt_two_pow c (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
            (Nat.pow_le_pow_right (by decide) (Nat.le_trans a (Nat.le_of_succ_le le))))⟩
      · exact ⟨Nat.zero_le _,b,c⟩
    · exact ⟨Nat.succ_le_succ a,b,c⟩
#print axioms room
#print axioms fetchEq
end Reader
end EntryClock.Instance.Mid
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 780000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace

open EntryClock.Instance.Mid Patch.Clock Patch.Clock.Record
variable {q : ι→Plan} {j f : ι→Nat}

abbrev readTy := p w (p w (p w w))
def marks (r : Reader) : Nat × Nat × Nat × Nat :=
  (r.seen.toNat,r.skip,r.rest,r.value)

variable (a : Meta b q)
include a

theorem bitCode (J : b.PolyWord j) (T : b.PolyWord t)
    (lt : ∀i,t i<64*(q i).b) :
    b.PolyWord (fun i=>(Reader.bit (q i).b (j i) (t i)).toNat) := by
  have w0 := a.power T (fun i=>by have := lt i;omega)
  refine (((J.residue a.length).div w0).residue (.wc 2)).congr ?_
  intro i
  unfold Reader.bit
  rcases Nat.mod_two_eq_zero_or_one (j i%2^(64*(q i).b)/2^t i) with h|h <;> rw [h] <;>rfl

theorem startCode (J : b.PolyWord j) :
    b.Computes readTy (fun i=>marks (Reader.start (q i).b (j i))) := by
  have y := (J.div a.length).div a.radix
  have pow := a.power ((WordIn.wc 4).mul a.value) (fun _=>by omega)
  exact (Can.wc 0).pair ((Can.wc 0).pair (((y.div pow).dry).pair
    ((y.residue pow).dry)))

theorem nextCode (J : b.PolyWord j) (T : b.PolyWord t)
    (lt : ∀i,t i<64*(q i).b)
    (X : b.Computes readTy (fun i=>marks (Reader.stage (q i).b (j i) (t i)))) :
    b.Computes readTy (fun i=>marks (Reader.stage (q i).b (j i) (t i+1))) := by

  let r i := Reader.stage (q i).b (j i) (t i)
  have R0 (i : ι) := Reader.room (q i).b (j i) (t i) (Nat.le_of_lt (lt i))
  have s : b.PolyWord (fun i=>(r i).skip) := ⟨X.snd.fst,T.small.mono fun i=>(R0 i).1⟩
  have a0 : b.PolyWord (fun i=>(r i).rest) := ⟨X.snd.snd.fst,J.small.mono fun i=>(R0 i).2.1⟩
  have z : b.PolyWord (fun i=>(r i).value) :=
    ⟨X.snd.snd.snd,a.length.small.mono fun i=>Nat.le_of_lt (R0 i).2.2⟩
  have pre (i : ι) : (r i).skip≤64*(q i).b := Nat.le_trans (R0 i).1 (Nat.le_of_lt (lt i))
  have w0 := a.power s (fun i=>by have := pre i;omega)
  have n := (WordIn.wc 64).mul a.value
  have e := xorCode n n.small a.length.small z (a0.residue w0)
    (fun i=>(R0 i).2.2) (fun i=>Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) (pre i)))
  have next := ((a0.div w0).dry).pair e.dry
  have marked := (Can.wc 1).pair ((Can.wc 0).pair (PolyCan.branch X.fst X.snd.snd next))
  have skip := X.fst.pair (((s.add (.wc 1)).dry).pair X.snd.snd)
  refine (PolyCan.branch (bitCode a J T lt).dry skip marked).congr ?_

  intro i
  rw [Reader.advance _ _ _ (lt i)]
  unfold r
  cases Reader.bit (q i).b (j i) (t i) <;>
    cases h : Reader.stage (q i).b (j i) (t i) with
    | mk seen len rest value=>cases seen <;>rfl
#print axioms nextCode
#print axioms startCode

end
end HalitZiyaKARTALNative71.Gate
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 780000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace

open EntryClock.Instance.Mid Patch.Clock Patch.Clock.Record
variable {q : ι→Plan} {j f : ι→Nat}

def msg (b r t : Nat) :=
  (((expose b (Record.kept b r))[t]?).getD (none,none)).1
variable (a : Meta b q)
include a

theorem stageCode (J : b.PolyWord j) (T : b.PolyWord t)
    (lt : ∀i,t i≤64*(q i).b) :
    b.Computes readTy (fun i=>marks (Reader.stage (q i).b (j i) (t i))) := by
  let data i k := marks (Reader.stage (q i).b (j i) k)
  refine Bench.loop (t:=readTy) T data (startCode a J) ?_
  have p : (b.climbs t readTy data).PolyReads b During.i := .climbs _ _ _
  exact nextCode (a.via p) (draw p J) (climbIndex (t:=readTy) T data)
    (fun i=>Nat.lt_of_lt_of_le i.hj (lt i.i)) Can.second.snd

theorem msgCode (J : b.PolyWord j) (T : b.PolyWord t)
    (lt : ∀i,t i<64*(q i).b) :
    b.PolyWord (fun i=>(msg (q i).b (j i) (t i)).isSome.toNat) ∧
    b.PolyWord (fun i=>(msg (q i).b (j i) (t i)).getD 0) := by
  let r i := j i-Y (q i)
  have y : b.PolyWord r := J.sub a.y
  have wide := bitCode a y T lt
  have z0 := stageCode a y (T.add (.wc 1)) lt

  have z : b.PolyWord (fun i=>(Reader.stage (q i).b (r i) (t i+1)).value) :=
    ⟨z0.snd.snd.snd,a.length.small.mono fun i=>Nat.le_of_lt (Reader.room _ _ _ (lt i)).2.2⟩
  have f := ((WordIn.wc 1).sub (J.cmp a.y)).mul wide
  refine ⟨f.congr ?_,(z.mul f).congr ?_⟩
  all_goals
    intro i
    unfold msg
    rw [Reader.peek,Reader.fetchEq _ _ _ (lt i)]
    unfold r Y
    by_cases h : j i<Record.offset (q i).b <;>
      cases w : Reader.bit (q i).b (j i-Record.offset (q i).b) (t i) <;>
      simp only [h,ite_true,ite_false,Bool.false_eq_true,Option.isSome_none,Option.isSome_some,
        Option.getD_none,Option.getD_some,Bool.toNat_false,Bool.toNat_true,
        Nat.sub_self,Nat.sub_zero,Nat.mul_one,Nat.mul_zero]

theorem inspectCode (J : b.PolyWord j) (T : b.PolyWord t)
    (lt : ∀i,t i<Shared.ticks (q i)) :
    let z i := ((deckAtWord (q i) (j i)).inspect ⟨t i,lt i⟩).1
    b.PolyWord (fun i=>(z i).isSome.toNat) ∧ b.PolyWord (fun i=>(z i).getD 0) := by
  intro z
  have p := (WordIn.wc 64).mul a.value
  have val := a.rank J (T.div p) (fun i=>(q i).blockFits (lt i))
  have d := msgCode a val (T.residue p) (fun i=>Nat.mod_lt _ (Nat.mul_pos (by decide) (q i).pos))
  have eq (i : ι) : z i =
      msg (q i).b (j i/(R (q i))^(t i/pitch (q i))%R (q i)) (t i%pitch (q i)) := by
    dsimp only [z,Deck.inspect,Deck.chosen]
    rw [deckWord _ _ _ ((q i).blockFits (lt i))]
    rfl
  exact ⟨d.1.congr (fun i=>by rw [eq]),d.2.congr (fun i=>by rw [eq])⟩
#print axioms inspectCode

end
end HalitZiyaKARTALNative71.Gate
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 780000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace

open EntryClock.Instance.Mid Patch.Clock Patch.Clock.Record
variable {q : ι→Plan} {j f : ι→Nat}

open Chirp
variable {g offset width code : ι→Nat}

def allBank (q : Plan) (W : Nat) :=
  Codec.bank (Twin.digits W 17) (fun _=>Twin.blank W) (Shared.ticks q)

omit F in
theorem packedSize (q : Plan) (W : Nat) :
    (allBank q W).size = 2^(2*W*17*Shared.ticks q) := by
  rw [allBank,Codec.bank_size,Twin.digits,Codec.bank_size,Nat.pow_mul _ _ (Shared.ticks q),
    Nat.pow_mul _ _ 17]
  rfl
omit F in
theorem keyRead (q : Plan) (W t x : Nat) (lt : t<Shared.ticks q) :
    (((allBank q W).read x t) 0).val = x/2^(2*W*17*t)%2^(2*W) := by
  have cap : 2^(2*W) ∣ 2^(2*W*17) :=
    Nat.pow_dvd_pow 2 (Nat.le_mul_of_pos_right _ (by decide))
  rw [allBank,Duet.readBankDigit _ _ _ _ _ lt,Twin.digits,Codec.bank_size,
    Duet.readBankDigit _ _ _ _ _ (show 0<17 by decide)]
  simp only [Twin.digit,M,Nat.pow_zero,Nat.div_one,Nat.mod_mod,←Nat.pow_mul]
  rw [Nat.mod_mod_of_dvd _ cap]

theorem keyCode (W : b.PolyWord width) (X : b.PolyWord code)
    (Y0 : Small b.size (fun i=>(allBank (q i) (width i)).size))
    (T : b.PolyWord t) (lt : ∀i,t i<Shared.ticks (q i)) :
    b.PolyWord (fun i=>(((allBank (q i) (width i)).read (code i) (t i)) 0).val) := by
  have e := (WordIn.wc 2).mul W
  have p := ((e.mul (.wc 17)).mul T).pow2 (Y0.mono (fun i=>by
    rw [packedSize]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.le_of_lt (lt i)))))
  have m := e.pow2 (Y0.mono (fun i=>by
    rw [packedSize]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.le_trans (Nat.le_mul_of_pos_right _ (by decide : 0<17))
        (Nat.le_mul_of_pos_right _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (lt i))))))
  exact ((X.div p).residue m).congr fun i=>(keyRead _ _ _ _ (lt i)).symm
#print axioms keyCode

end
end HalitZiyaKARTALNative71.Gate
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 780000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace

open EntryClock.Instance.Mid Patch.Clock Patch.Clock.Record
variable {q : ι→Plan} {j f : ι→Nat}

open Chirp
variable {g offset width code : ι→Nat}


variable {B : ι→Nat}

theorem raiseWord (lim : Small B b.size) (x : b.PolyWord n) :
    (Shell.larger b B).WordIn b.size n :=
  ⟨PolyCan.weaken x.dry lim (.self _),x.small.trans lim⟩

theorem placement (lim : Small B b.size)
    (G : b.PolyWord g) (wide : Small B (fun i=>2^g i))
    (W : b.PolyWord width) (O : b.PolyWord offset) (V : b.PolyWord code)
    (fit : ∀i,width i≤g i) (room : ∀i,offset i≤g i) :
    (Shell.larger b B).WordIn b.size
      (fun i=>Chirp.place (g i) (offset i) (width i) (code i)) := by
  have p := (raiseWord lim G).twoPow G.small wide
  have f := (raiseWord lim W).twoPow W.small
    (wide.mono fun i=>Nat.pow_le_pow_right (by decide) (fit i))
  have d := (raiseWord lim O).twoPow O.small
    (wide.mono fun i=>Nat.pow_le_pow_right (by decide) (room i))
  have z := raiseWord lim V
  exact (((z.div f).mul p).add (z.residue f)).mul d

structure Packet (b : Bench mode ι) (B : ι→Nat) (d : ι→Shelf F.K) (h j f code : ι→Nat) : Prop where
  lim : Small B b.size
  wide : Small B (fun i=>2^(d i).G)
  G : b.PolyWord (fun i=>(d i).G)
  W : b.PolyWord (fun i=>(d i).W)
  T : b.PolyWord (fun i=>2^(2*(d i).v.b+64*(d i).v.m))
  facts : Meta b (fun i=>(d i).q)
  bank : Small b.size (fun i=>(allBank (d i).q (d i).W).size)
  J : b.PolyWord j
  A : b.PolyWord f
  X : b.PolyWord code
  bound : ∀ i,h i≤(d i).H
  own : ∀ i,f i<2^h i

namespace Packet
variable {d : ι→Shelf F.K} {h : ι→Nat} (a : Packet b B d h j f code)
include a
theorem via (r : c.PolyReads b u) (same : c.size=(fun i=>b.size (u i))) : Packet c (fun i=>B (u i)) (fun i=>d (u i))
    (fun i=>h (u i)) (fun i=>j (u i)) (fun i=>f (u i)) (fun i=>code (u i)) := by
  have lim : Small (fun i=>B (u i)) c.size := by
    rw [same];exact a.lim.reindex u
  exact ⟨lim,a.wide.reindex u,draw r a.G,draw r a.W,draw r a.T,a.facts.via r,
    (a.bank.reindex u).trans r.size,draw r a.J,draw r a.A,draw r a.X,
    fun i=>a.bound (u i),fun i=>a.own (u i)⟩

theorem room (i : ι) :
    (d i).W*((f i+1)*2^(2*(d i).v.b+64*(d i).v.m)) ≤ (d i).G :=
  Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (a.own i)))
    (Meter.homeWidth (d i).v.large (d i).lo (d i).eq (a.bound i)
      (w:=(d i).W) (g0:=(d i).G) rfl rfl).2
#print axioms placement
#print axioms room
end Packet

end
end HalitZiyaKARTALNative71.Gate
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 780000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace

open EntryClock.Instance.Mid Patch.Clock Patch.Clock.Record
variable {q : ι→Plan} {j f : ι→Nat}

open Chirp
variable {g offset width code : ι→Nat}


variable {B : ι→Nat}

variable {d : ι→Shelf F.K} {h : ι→Nat}
open EntryClock.Private
set_option quotPrecheck false
local notation "Big" => Shell.larger b B
local notation "Small2" => fun i=>2^(2*(d i).G)
local notation "Cap" => fun i=>2*(d i).G
local notation "Deck0" => fun i=>deckAtWord (d i).q (j i)
local notation "Book0" => fun i=>bookOf (K:=F.K) (w:=(d i).W) (d i).q (f i) ((Deck0) i) (fun _=>0)
local notation "Keys0" => fun i=>(allBank (d i).q (d i).W).read (code i)
local notation "Tick0" => fun i=>Shared.ticks (d i).q
local notation "Entry0" => fun i=>Mid.entry (d i).v (d i).q (f i) ((Book0) i) (d i).G ((Keys0) i)
local notation "Fold0" => fun i=>Mid.fold (d i).v (d i).q (f i) ((Book0) i) (d i).G ((Keys0) i)
namespace Packet
variable (a : Packet b B d h j f code)
include a

theorem bigRoom : Small B (Small2) :=
  (a.wide.mul a.wide).mono fun i=>by rw [Nat.two_mul,Nat.pow_add];exact Nat.le_refl _
theorem entryAt (T : b.PolyWord t) (lt : ∀ i,t i<(Tick0) i) :
    (Big).PolyMoves b.size (p sc w) (fun i=>(Entry0) i ⟨t i,lt i⟩) := by
  let read i := (((Deck0) i).inspect ⟨t i,lt i⟩).1
  have z := inspectCode a.facts a.J T lt
  have key := keyCode a.W a.X a.bank T lt
  have o := a.W.mul ((a.A.mul a.T).add (z.2.residue a.T))
  have g := placement a.lim a.G a.wide a.W o key (fun i=>(d i).fit)
    (fun i=>Nat.le_trans (Nat.le_add_right ..) ((d i).v.newRoom (f i) (a.room i) ((read i).getD 0)))
  refine (PolyCan.branch (t:=p sc w) (raiseWord a.lim z.1).dry
    (Can.one.pair (Can.wc 0)) ((PolyCan.neg Can.one).pair g.dry)).congr ?_
  intro i
  dsimp only [Mid.entry]
  rw [Book.beforeTick]
  have eq : (readData (d i).q (t i)
      ((((Book0) i).deck.atTime ((Book0) i).source (((Book0) i).cursor (t i)) ⟨t i,lt i⟩)).2).1 =
      (((Deck0) i).inspect ⟨t i,lt i⟩).1 := rfl
  rw [eq]
  cases h0 : (((Deck0) i).inspect ⟨t i,lt i⟩).1.isSome <;>rfl
#print axioms entryAt
end Packet

end
end HalitZiyaKARTALNative71.Gate
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 780000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace

open EntryClock.Instance.Mid Patch.Clock Patch.Clock.Record
variable {q : ι→Plan} {j f : ι→Nat}

open Chirp
variable {g offset width code : ι→Nat}


variable {B : ι→Nat}

variable {d : ι→Shelf F.K} {h : ι→Nat}
open EntryClock.Private
set_option quotPrecheck false
local notation "Big" => Shell.larger b B
local notation "Small2" => fun i=>2^(2*(d i).G)
local notation "Cap" => fun i=>2*(d i).G
local notation "Deck0" => fun i=>deckAtWord (d i).q (j i)
local notation "Book0" => fun i=>bookOf (K:=F.K) (w:=(d i).W) (d i).q (f i) ((Deck0) i) (fun _=>0)
local notation "Keys0" => fun i=>(allBank (d i).q (d i).W).read (code i)
local notation "Tick0" => fun i=>Shared.ticks (d i).q
local notation "Entry0" => fun i=>Mid.entry (d i).v (d i).q (f i) ((Book0) i) (d i).G ((Keys0) i)
local notation "Fold0" => fun i=>Mid.fold (d i).v (d i).q (f i) ((Book0) i) (d i).G ((Keys0) i)
namespace Packet
variable (a : Packet b B d h j f code)
include a

theorem tickStep (T : b.PolyWord t) (lt : ∀ i,t i<(Tick0) i)
    (state : (Big).PolyMoves b.size (p sc w) (fun i=>(Fold0) i (t i))) :
    (Big).PolyMoves b.size (p sc w) (fun i=>(Fold0) i (t i+1)) := by
  have code0 := a.entryAt T lt
  have first := Can.mul code0.fst state.fst
  have s (i : ι) : ((Entry0) i ⟨t i,lt i⟩).2 < (Small2) i :=
    Mid.safe _ _ _ _ _ _ (a.room i)
  have v (i : ι) : ((Fold0) i (t i)).2 < (Small2) i :=
    Mid.fits _ _ _ _ _ (a.room i) _
  have bits := (WordIn.wc 2).mul a.G
  have small := a.bigRoom
  have mask := xorCode (raiseWord a.lim bits) bits.small small
    ⟨code0.snd,small.mono fun i=>Nat.le_of_lt (s i)⟩
    ⟨state.snd,small.mono fun i=>Nat.le_of_lt (v i)⟩ s v
  exact (first.pair mask.dry).congr fun i=>by
    dsimp only
    rw [Mid.fold]
    dsimp only
    rw [dite_eq_left (lt i)]

theorem foldAll :
    (Big).PolyMoves b.size (p sc w) (fun i=>(Fold0) i ((Tick0) i)) := by
  let data := (Fold0)
  have T := a.facts.ticks
  have p₀ : (b.climbs (Tick0) (p sc w) data).PolyReads b During.i := .climbs _ _ _
  refine PolyCan.loop (t:=p sc w) (v:=data) (raiseWord a.lim T).dry (Can.one.pair (Can.wc 0))
    ?_ (T.small.trans a.lim) T.small
  exact (a.via p₀ rfl).tickStep (climbIndex (t:=p sc w) T data) (fun i=>i.hj) Can.second.snd
#print axioms foldAll
end Packet

end
end HalitZiyaKARTALNative71.Gate
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 780000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace

open EntryClock.Instance.Mid Patch.Clock Patch.Clock.Record
variable {q : ι→Plan} {j f : ι→Nat}

open Chirp
variable {g offset width code : ι→Nat}


variable {B : ι→Nat}

omit F in
theorem beforeStep (n y t : Nat) (lt : t<n) :
    (Bits.beforeBit ((Codec.word n).read y) (t+1)).toNat =
    ((Bits.beforeBit ((Codec.word n).read y) t).toNat + y/2^t%2)%2 := by
  rw [Bits.beforeBit,Codec.word,Duet.readBankDigit _ _ _ _ _ lt]
  have x : (Codec.bit.read (y/Codec.bit.size^t%Codec.bit.size)).toNat = y/2^t%2 := by
    change (y/2^t%2==1).toNat=_
    rcases Nat.mod_two_eq_zero_or_one (y/2^t) with h|h <;>rw [h] <;>rfl
  rw [←x]
  cases Bits.beforeBit _ t <;>cases Codec.bit.read _ <;>rfl

theorem bitParity (N : b.PolyWord n) (J : b.PolyWord j)
    (wide : Small b.size (fun i=>2^n i)) :
    b.PolyWord (fun i=>(Bits.beforeBit ((Codec.word (n i)).read (j i)) (n i)).toNat) := by
  let val i k := (Bits.beforeBit ((Codec.word (n i)).read (j i)) k).toNat
  have room (i : ι) (k : Nat) : val i k≤1 := by
    unfold val;cases Bits.beforeBit _ _ <;>decide
  refine ⟨Bench.loop (t:=w) N val (Can.wc 0) ?_,(Small.const _ 1).mono fun i=>room i _⟩
  have p : (b.climbs n w val).PolyReads b During.i := .climbs _ _ _

  have k := climbIndex (t:=w) N val
  have pwr := k.pow2 ((wide.reindex During.i).mono fun i=>
    Nat.pow_le_pow_right (by decide) (Nat.le_of_lt i.hj))
  have acc : (b.climbs n w val).PolyWord (fun i=>val i.i i.j) :=
    ⟨Can.second.snd,(Small.const _ 1).mono fun _=>room _ _⟩
  exact ((acc.add (((draw p J).div pwr).residue (.wc 2))).residue (.wc 2)).dry.congr
    fun i=>(beforeStep _ _ _ i.hj).symm

omit F in
theorem markerDigit (N m w y l : Nat) (lt : l<N) :
    ((Codec.all N m N w).read y).1 l =
      (Codec.word m).read ((y/2^(N+4*w*N)/2^(m*l))%2^m) := by
  change (Codec.marks N m).read (y/((Codec.word N).size*(Codec.regs N w).size)) l = _
  rw [Codec.marks,Duet.readBankDigit _ _ _ _ _ lt]
  simp only [Codec.word,Codec.regs,Codec.bank_size,Codec.bit,Codec.key,Codec.nat,Nat.pow_mul,Nat.pow_add]
#print axioms bitParity
#print axioms markerDigit

end
end HalitZiyaKARTALNative71.Gate
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 780000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace

open EntryClock.Instance.Mid Patch.Clock Patch.Clock.Record
variable {q : ι→Plan} {j f : ι→Nat}

open Chirp
variable {g offset width code : ι→Nat}


variable {B : ι→Nat}

set_option quotPrecheck false
variable {d : ι→Shelf F.K} {h : ι→Nat}
local notation "Grid" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "Flag" => fun i=>(d i).v.retained (d i).low (h i) (d i).n ((d i).rad (h i) (t i))
local notation "Route0" => Score.RouteCode b (Grid) (Flag)
local notation "Width0" => fun i=>Route.size ((Grid) i) ((Flag) i)
local notation "Live" => ∀i,0<(Width0) i
local notation "Heat" => fun i=>2^h i
local notation "Meta0" => Meta b (fun i=>(d i).q)

theorem Meta.poolCode (a : Meta b q) : b.PolyWord (fun i=>pool (q i)) := by
  have m := a.y.mul a.y
  have z := ((a.ticks.add a.blocks).add (.wc 1)).mul (m.mul m)
  refine z.congr ?_
  intro i
  unfold pool Shared.P Y Record.offset
  rw [←Nat.pow_add,←Nat.pow_add]
  rw [show 256*(q i).b+256*(q i).b+(256*(q i).b+256*(q i).b)=1024*(q i).b by omega]

theorem rawBit (g0 : Duet.Geometry d b h) (A : b.PolyWord f) (own : ∀i,f i<2^h i)
    (X : b.PolyWord j) :
    b.PolyWord (fun i=>(Bits.beforeBit ((((Grid) i).read (j i)).1 (f i)) (pool (d i).q)).toNat) := by
  have a := g0.grid
  have M := (ofGeometry d g0).poolCode

  have U := a.input.strip.page.count
  have K := a.input.strip.reg.unit.raw
  have R (i : ι) := Score.Router.rawForm (d i).v (d i).hp (h i) (pool (d i).q)
  have p := (U.add (K.mul U)).pow2 (a.raw.small.mono (fun i=>by
    rw [R]; exact Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)))
  have v := (M.mul A).pow2 (a.raw.small.mono (fun i=>by
    rw [R];exact Nat.pow_le_pow_right (by decide)
      (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt (own i))) (Nat.le_add_right ..))))
  have r := M.pow2 (a.raw.small.mono (fun i=>by
    rw [R];exact Nat.pow_le_pow_right (by decide)
      (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) (Nat.le_add_right ..))))
  refine (bitParity M (((X.div p).div v).residue r) r.small).congr ?_
  intro i
  dsimp only
  rw [Score.chart,markerDigit _ _ _ _ _ (own i),Instance.exactNibble _ (d i).hp]

theorem retBit (g0 : Duet.Geometry d b h) (A : b.PolyWord f) (own : ∀i,f i<2^h i)
    (r : Route0) (live : Live) (X : b.PolyWord j) :
    b.PolyWord (fun i=>(Bits.beforeBit
      (((retain ((Grid) i) ((Flag) i) (live i)).read (j i)).1 (f i)) (pool (d i).q)).toNat) := by
  refine (rawBit g0 A own (r.readRaw live X)).congr ?_
  intro i
  dsimp only
  rw [Codec.read_rank]
  exact Codec.valid _ _ (Fin.isLt _)
#print axioms retBit

end
end HalitZiyaKARTALNative71.Gate
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 780000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace

open EntryClock.Instance.Mid Patch.Clock Patch.Clock.Record
variable {q : ι→Plan} {j f : ι→Nat}

open Chirp
variable {g offset width code : ι→Nat}


variable {B : ι→Nat}

set_option quotPrecheck false
variable {d : ι→Shelf F.K} {h : ι→Nat}
local notation "Grid" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "Flag" => fun i=>(d i).v.retained (d i).low (h i) (d i).n ((d i).rad (h i) (t i))
local notation "Route0" => Score.RouteCode b (Grid) (Flag)
local notation "Width0" => fun i=>Route.size ((Grid) i) ((Flag) i)
local notation "Live" => ∀i,0<(Width0) i
local notation "Heat" => fun i=>2^h i
local notation "Meta0" => Meta b (fun i=>(d i).q)

local notation "Deck0" => fun i=>deckAtWord (d i).q (j i)
local notation "Keys0" => fun i=>(allBank (d i).q (d i).W).read (code i)
local notation "Big" => Shell.larger b B
local notation "Adr" => fun i=>Mid.address ((Deck0) i)
local notation "Span0" => fun i=>(d i).span (h i) (t i)
variable (live : ∀i,0<Route.size (Score.chart (d i).v (h i) (pool (d i).q))
  ((d i).v.retained (d i).low (h i) (d i).n ((d i).rad (h i) (t i))))
local notation "Trace0" => fun i=>retain ((Grid) i) ((Flag) i) (live i)

theorem Packet.signalCode (a : Packet b B d h j f code) (g0 : Duet.Geometry d b h)
    (r : Route0) (X : b.PolyWord n) :
    (Big).PolyMoves b.size (p sc w) (fun i=>Mid.signal (d i).v (d i).q (d i).G (f i)
      ((Deck0) i) ((((Trace0) i).read (n i)).1 (f i)) ((Keys0) i)) := by
  have bit := retBit g0 a.A a.own r live X
  have pay0 := a.facts.scaleCode a.J
  have val := a.foldAll
  have cost := Can.mul (PolyCan.weaken pay0 a.lim (Small.self _)) val.fst
  have signed := PolyCan.branch (raiseWord a.lim bit).dry cost (PolyCan.neg cost)
  refine (signed.pair val.snd).congr ?_
  intro i
  dsimp only [Mid.signal]
  have rule (x : Bool) (k : F.K) :
      (if x.toNat=0 then k else -k)=Graph.Signed.twist x k := by cases x <;> rfl
  rw [rule]
  <;>rfl
#print axioms Packet.signalCode

end
end HalitZiyaKARTALNative71.Gate
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 780000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace

open EntryClock.Instance.Mid Patch.Clock Patch.Clock.Record
variable {q : ι→Plan} {j f : ι→Nat}

open Chirp
variable {g offset width code : ι→Nat}


variable {B : ι→Nat}

set_option quotPrecheck false
variable {d : ι→Shelf F.K} {h : ι→Nat}
local notation "Grid" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "Flag" => fun i=>(d i).v.retained (d i).low (h i) (d i).n ((d i).rad (h i) (t i))
local notation "Route0" => Score.RouteCode b (Grid) (Flag)
local notation "Width0" => fun i=>Route.size ((Grid) i) ((Flag) i)
local notation "Live" => ∀i,0<(Width0) i
local notation "Heat" => fun i=>2^h i
local notation "Meta0" => Meta b (fun i=>(d i).q)

local notation "Deck0" => fun i=>deckAtWord (d i).q (j i)
local notation "Keys0" => fun i=>(allBank (d i).q (d i).W).read (code i)
local notation "Big" => Shell.larger b B
local notation "Adr" => fun i=>Mid.address ((Deck0) i)
local notation "Span0" => fun i=>(d i).span (h i) (t i)
variable (live : ∀i,0<Route.size (Score.chart (d i).v (h i) (pool (d i).q))
  ((d i).v.retained (d i).low (h i) (d i).n ((d i).rad (h i) (t i))))
local notation "Trace0" => fun i=>retain ((Grid) i) ((Flag) i) (live i)

theorem reduceGate (v : Instance F.K) (Q : Plan) (level len : Nat) {size : Nat} (z : Deck Q)
    (raw : Nat → Bits.Word) (keys : AllKeys size)
    (cap : 64*level≤Q.D) :
    let owner := address z % 2^level
    let zero : F.K × Nat := (0,0)
    Mid.gate v Q len (homeList level) z raw keys =
      if Patch.flags z.frags=0 then zero
      else if (if Patch.flags z.frags<Q.threshold then 1 else 0)=0 then
        if (if address z<2^level then 1 else 0)=0 then zero
        else if (guardWord owner (visibleDest z) z).toNat=0 then zero
        else Mid.signal v Q len owner z (raw owner) keys
      else zero := by
  dsimp only [Mid.gate]
  by_cases full : Q.threshold ≤ Patch.flags z.frags
  · rw [ite_eq_left full,findAddress z level cap full,ite_eq_right (Nat.not_lt.mpr full)]
    by_cases ok : address z < 2^level
    · rw [ite_eq_left ok,ite_eq_left ok, Nat.mod_eq_of_lt ok]
      cases e : guardWord (address z) (visibleDest z) z <;> simp [e]
    · simp [ok]
  · simp [full,Nat.lt_of_not_ge full]

def Verifier (b : Bench mode ι) (q : ι→Plan) : Prop :=
  ∀ {j f : ι→Nat}, b.PolyWord j → b.PolyWord f →
    b.PolyWord (fun i=>let z:=deckAtWord (q i) (j i)
                       (guardWord (f i) (visibleDest z) z).toNat)
#print axioms reduceGate

end
end HalitZiyaKARTALNative71.Gate
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 780000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace

open EntryClock.Instance.Mid Patch.Clock Patch.Clock.Record
variable {q : ι→Plan} {j f : ι→Nat}

open Chirp
variable {g offset width code : ι→Nat}


variable {B : ι→Nat}

set_option quotPrecheck false
variable {d : ι→Shelf F.K} {h : ι→Nat}
local notation "Grid" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "Flag" => fun i=>(d i).v.retained (d i).low (h i) (d i).n ((d i).rad (h i) (t i))
local notation "Route0" => Score.RouteCode b (Grid) (Flag)
local notation "Width0" => fun i=>Route.size ((Grid) i) ((Flag) i)
local notation "Live" => ∀i,0<(Width0) i
local notation "Heat" => fun i=>2^h i
local notation "Meta0" => Meta b (fun i=>(d i).q)

local notation "Deck0" => fun i=>deckAtWord (d i).q (j i)
local notation "Keys0" => fun i=>(allBank (d i).q (d i).W).read (code i)
local notation "Big" => Shell.larger b B
local notation "Adr" => fun i=>Mid.address ((Deck0) i)
local notation "Span0" => fun i=>(d i).span (h i) (t i)
variable (live : ∀i,0<Route.size (Score.chart (d i).v (h i) (pool (d i).q))
  ((d i).v.retained (d i).low (h i) (d i).n ((d i).rad (h i) (t i))))
local notation "Trace0" => fun i=>retain ((Grid) i) ((Flag) i) (live i)

local notation "Actual" => fun i=>Mid.gate (d i).v (d i).q (d i).G (homeList (h i))
  ((Deck0) i) ((((Trace0) i).read (n i)).1) ((Keys0) i)
structure SetUp (b : Bench mode ι) (B : ι→Nat) (d : ι→Shelf F.K) (h : ι→Nat) : Prop where
  lim : Small B b.size
  wide : Small B (fun i=>2^(d i).G)
  G : b.PolyWord (fun i=>(d i).G)
  W : b.PolyWord (fun i=>(d i).W)
  T : b.PolyWord (fun i=>2^(2*(d i).v.b+64*(d i).v.m))
  geom : Duet.Geometry d b h
  bound : ∀ i,h i≤(d i).H

theorem gateValue (a : SetUp b B d h) (clock : b.PolyWord t)
    (check : Verifier b (fun i=>(d i).q))
    (J : b.PolyWord j) (X : b.PolyWord code) (Y : b.PolyWord n) :
    (Big).PolyMoves b.size (p sc w) (Actual) := by
  have r : Route0 := a.geom.grid.route (a.geom.grid.clock clock)
  have fact := ofGeometry d a.geom
  have data := fact.decoder J
  have H := a.geom.grid.input.strip.page.count
  have A := data.2.residue H
  have bank := (Duet.spanCode d a.geom.grid clock a.geom.base).small.mono
    (fun i=>Nat.le_mul_of_pos_right ((allBank (d i).q (d i).W).size) (live i))

  have pkt : Packet b B d h j (fun i=>((Adr) i) % 2^h i) code :=
    ⟨a.lim,a.wide,a.G,a.W,a.T,fact,bank,J,A,X,a.bound,fun i=>Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have yes := pkt.signalCode live a.geom r Y
  have zero : (Big).PolyMoves b.size (p sc w) (fun _=>(0,0)) := Can.zero.pair (Can.wc 0)
  have ok := PolyCan.branch (raiseWord a.lim (check J A)).dry zero yes
  have own := PolyCan.branch (raiseWord a.lim (data.2.cmp H)).dry zero ok
  have good := PolyCan.branch (raiseWord a.lim (data.1.cmp fact.threshold)).dry own zero
  refine (PolyCan.branch (raiseWord a.lim data.1).dry zero good).congr ?_
  intro i
  exact (reduceGate _ _ _ _ _ _ _ ((d i).capDuet (h i) (a.bound i)).2.2.2).symm

#print axioms gateValue

end
end HalitZiyaKARTALNative71.Gate
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 780000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace

open EntryClock.Instance.Mid Patch.Clock Patch.Clock.Record
variable {q : ι→Plan} {j f : ι→Nat}

open Chirp
variable {g offset width code : ι→Nat}


variable {B : ι→Nat}

set_option quotPrecheck false
variable {d : ι→Shelf F.K} {h : ι→Nat}
local notation "Grid" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "Flag" => fun i=>(d i).v.retained (d i).low (h i) (d i).n ((d i).rad (h i) (t i))
local notation "Route0" => Score.RouteCode b (Grid) (Flag)
local notation "Width0" => fun i=>Route.size ((Grid) i) ((Flag) i)
local notation "Live" => ∀i,0<(Width0) i
local notation "Heat" => fun i=>2^h i
local notation "Meta0" => Meta b (fun i=>(d i).q)

local notation "Deck0" => fun i=>deckAtWord (d i).q (j i)
local notation "Keys0" => fun i=>(allBank (d i).q (d i).W).read (code i)
local notation "Big" => Shell.larger b B
local notation "Adr" => fun i=>Mid.address ((Deck0) i)
local notation "Span0" => fun i=>(d i).span (h i) (t i)
variable (live : ∀i,0<Route.size (Score.chart (d i).v (h i) (pool (d i).q))
  ((d i).v.retained (d i).low (h i) (d i).n ((d i).rad (h i) (t i))))
local notation "Trace0" => fun i=>retain ((Grid) i) ((Flag) i) (live i)

def one (s : Shelf F.K) (height time : Nat) (pos : 0<s.span height time)
    (i : Nat) : F.K × Nat :=
  let chart0 := Score.chart s.v height (pool s.q)
  let active := s.v.retained s.low height s.n (s.rad height time)
  let width0 := Route.size chart0 active
  let raw := retain chart0 active (Nat.pos_of_mul_pos_left pos)
  let bank := allBank s.q s.W
  Mid.gate s.v s.q s.G (homeList height) (deckAtWord s.q (i / s.span height time))
    (raw.read ((i % s.span height time) % width0)).1
    (bank.read ((i % s.span height time) / width0))

def line (s : Shelf F.K) (height time : Nat) (pos : 0<s.span height time) : Port.Row F.K :=
  ⟨0,(rankChart s.q).size*s.span height time,fun i=>
     [⟨0,i,(one s height time pos i).1,(one s height time pos i).2%2^(2*s.G)⟩],
    Nat.mul_pos (rankChart s.q).pos pos,Nat.one_dvd _⟩

theorem rowEq (s : Shelf F.K) (height time : Nat) (pos : 0<s.span height time)
    (hp : 0<height) (hl : height≤s.H) :
    (((s.pieces height hp hl time).middle false).rows) = [line s height time pos] := by
  have live : 0<Route.size (Score.chart s.v height (pool s.q))
      (s.v.retained s.low height s.n (s.rad height time)) := Nat.pos_of_mul_pos_left pos
  unfold Shelf.pieces
  dsimp only
  unfold Mid.program
  erw [dite_eq_left live]
  rfl

theorem SetUp.via (a : SetUp b B d h) (link : c.PolyReads b u)
    (eq : c.size=(fun i=>b.size (u i))) :

    SetUp c (fun i=>B (u i)) (fun i=>d (u i)) (fun i=>h (u i)) := by
  have lim : Small (fun i=>B (u i)) c.size := by rw [eq];exact a.lim.reindex u
  exact ⟨lim,a.wide.reindex u,draw link a.G,draw link a.W,draw link a.T,
    a.geom.via link eq,fun i=>a.bound (u i)⟩

#print axioms rowEq
#print axioms SetUp.via

end
end HalitZiyaKARTALNative71.Gate
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 780000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace

open EntryClock.Instance.Mid Patch.Clock Patch.Clock.Record
variable {q : ι→Plan} {j f : ι→Nat}

open Chirp
variable {g offset width code : ι→Nat}


variable {B : ι→Nat}

set_option quotPrecheck false
variable {d : ι→Shelf F.K} {h : ι→Nat}
local notation "Grid" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "Flag" => fun i=>(d i).v.retained (d i).low (h i) (d i).n ((d i).rad (h i) (t i))
local notation "Route0" => Score.RouteCode b (Grid) (Flag)
local notation "Width0" => fun i=>Route.size ((Grid) i) ((Flag) i)
local notation "Live" => ∀i,0<(Width0) i
local notation "Heat" => fun i=>2^h i
local notation "Meta0" => Meta b (fun i=>(d i).q)

local notation "Deck0" => fun i=>deckAtWord (d i).q (j i)
local notation "Keys0" => fun i=>(allBank (d i).q (d i).W).read (code i)
local notation "Big" => Shell.larger b B
local notation "Adr" => fun i=>Mid.address ((Deck0) i)
local notation "Span0" => fun i=>(d i).span (h i) (t i)
variable (live : ∀i,0<Route.size (Score.chart (d i).v (h i) (pool (d i).q))
  ((d i).v.retained (d i).low (h i) (d i).n ((d i).rad (h i) (t i))))
local notation "Trace0" => fun i=>retain ((Grid) i) ((Flag) i) (live i)

variable (pos : ∀i,0<(d i).span (h i) (t i))
local notation "One0" => fun i=>one (d i) (h i) (t i) (pos i) (n i)
local notation "Lines" => fun i=>line (d i) (h i) (t i) (pos i)

theorem oneCode (a : SetUp b B d h) (clock : b.PolyWord t)
    (check : Verifier b (fun i=>(d i).q)) (X : b.PolyWord n) :
    (Big).PolyMoves b.size (p sc w) (One0) := by
  have H := Duet.spanCode d a.geom.grid clock a.geom.base
  have M := (a.geom.grid.route (a.geom.grid.clock clock)).size
  have live0 : Live := fun i=>Nat.pos_of_mul_pos_left (pos i)
  exact gateValue live0 a clock check (X.div H) ((X.residue H).div M) ((X.residue H).residue M)

theorem oneBound (bound : ∀ i,h i≤(d i).H) (n : ι→Nat) (i : ι) :
    (one (d i) (h i) (t i) (pos i) (n i)).2 < 2^(2*(d i).G) := by
  exact Mid.valid (d i).v (d i).q _ _ _ (homeLimits (h i)).2
    (Meter.homeWidth (d i).v.large (d i).lo (d i).eq (bound i)
      (w:=(d i).W) (g0:=(d i).G) rfl rfl).2 _

theorem edgeCode (a : SetUp b B d h) (clock : b.PolyWord t)
    (check : Verifier b (fun i=>(d i).q)) (X : b.PolyWord n) :
    (Big).PolyMoves b.size edgesTy (fun i=>edges (((Lines) i).edges (n i))) := by
  have y := oneCode pos a clock check X
  have clip : (Big).PolyMoves b.size w (fun i=>((One0) i).2 % 2^(2*(d i).G)) :=
    y.snd.congr (fun i=>(Nat.mod_eq_of_lt (oneBound pos a.bound n i)).symm)
  exact Active.singleton (t:=edgeTy) edge
    (fun i=>⟨0,n i,((One0) i).1,((One0) i).2 % 2^(2*(d i).G)⟩)
    (((Can.wc 0).pair (raiseWord a.lim X).dry).pair (clip.pair y.fst))

#print axioms oneCode
#print axioms edgeCode

end
end HalitZiyaKARTALNative71.Gate
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 1700000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace

open EntryClock.Instance.Mid Patch.Clock Patch.Clock.Record
variable {q : ι→Plan} {j f : ι→Nat}

open Chirp
variable {g offset width code : ι→Nat}


variable {B : ι→Nat}

set_option quotPrecheck false
variable {d : ι→Shelf F.K} {h : ι→Nat}
local notation "Grid" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "Flag" => fun i=>(d i).v.retained (d i).low (h i) (d i).n ((d i).rad (h i) (t i))
local notation "Route0" => Score.RouteCode b (Grid) (Flag)
local notation "Width0" => fun i=>Route.size ((Grid) i) ((Flag) i)
local notation "Live" => ∀i,0<(Width0) i
local notation "Heat" => fun i=>2^h i
local notation "Meta0" => Meta b (fun i=>(d i).q)

local notation "Deck0" => fun i=>deckAtWord (d i).q (j i)
local notation "Keys0" => fun i=>(allBank (d i).q (d i).W).read (code i)
local notation "Big" => Shell.larger b B
local notation "Adr" => fun i=>Mid.address ((Deck0) i)
local notation "Span0" => fun i=>(d i).span (h i) (t i)
variable (live : ∀i,0<Route.size (Score.chart (d i).v (h i) (pool (d i).q))
  ((d i).v.retained (d i).low (h i) (d i).n ((d i).rad (h i) (t i))))
local notation "Trace0" => fun i=>retain ((Grid) i) ((Flag) i) (live i)

variable (pos : ∀i,0<(d i).span (h i) (t i))
local notation "One0" => fun i=>one (d i) (h i) (t i) (pos i) (n i)
local notation "Lines" => fun i=>line (d i) (h i) (t i) (pos i)

def CheckAll (mode : Bool) : Prop :=
  ∀ {ι : Type} {b : Bench mode ι} {q : ι→Plan}, Meta b q → Verifier b q

theorem lineCode (a : SetUp b B d h) (clock : b.PolyWord t)
    (check : CheckAll (F:=F) mode) :
    (Big).PolyMoves b.size (.a rowTy) (fun i=>sequence [((Lines) i)]) := by
  let size i := (rankChart (d i).q).size*(d i).span (h i) (t i)
  have data := Duet.bandData d a.geom clock
  have S : b.PolyWord size := data.full.mul data.span
  have fetch : (b.scan size).PolyReads b During.i := .scan _ _
  have inner := a.via fetch rfl
  have cells := edgeCode (d:=fun i:During size=>d i.i) (h:=fun i=>h i.i) (t:=fun i=>t i.i)
    (b:=b.scan size) (n:=During.j) (fun i=>pos i.i) inner (draw fetch clock)
    (check (ofGeometry _ inner.geom)) (Bench.scanIndex S)
  have count := raiseWord a.lim S
  have mesh : (Big).PolyMoves b.size edgeNet (fun i=>net ((Lines) i)) :=
    PolyCan.tab (t:=edgesTy) (v:=fun i k=>edges (((Lines) i).edges k))
      count.dry cells count.small S.small
  exact Active.singleton (t:=rowTy) opcode (Lines)
    (((Can.wc 0).pair (Can.wc 1)).pair ((count.div (.wc 1)).dry.pair mesh))
#print axioms lineCode

end
end HalitZiyaKARTALNative71.Gate
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 780000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace

open EntryClock.Instance.Mid Patch.Clock Patch.Clock.Record
variable {q : ι→Plan} {j f : ι→Nat}

open Chirp
variable {g offset width code : ι→Nat}


variable {B : ι→Nat}

set_option quotPrecheck false
variable {d : ι→Shelf F.K} {h : ι→Nat}
local notation "Grid" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "Flag" => fun i=>(d i).v.retained (d i).low (h i) (d i).n ((d i).rad (h i) (t i))
local notation "Route0" => Score.RouteCode b (Grid) (Flag)
local notation "Width0" => fun i=>Route.size ((Grid) i) ((Flag) i)
local notation "Live" => ∀i,0<(Width0) i
local notation "Heat" => fun i=>2^h i
local notation "Meta0" => Meta b (fun i=>(d i).q)

local notation "Deck0" => fun i=>deckAtWord (d i).q (j i)
local notation "Keys0" => fun i=>(allBank (d i).q (d i).W).read (code i)
local notation "Big" => Shell.larger b B
local notation "Adr" => fun i=>Mid.address ((Deck0) i)
local notation "Span0" => fun i=>(d i).span (h i) (t i)
variable (live : ∀i,0<Route.size (Score.chart (d i).v (h i) (pool (d i).q))
  ((d i).v.retained (d i).low (h i) (d i).n ((d i).rad (h i) (t i))))
local notation "Trace0" => fun i=>retain ((Grid) i) ((Flag) i) (live i)

local notation "Filter" => fun i=>(d i).span (h i) (t i)≠0
local notation "Job" => {i//(Filter) i}
local notation "Budget" => fun i:(Job)=>b.size i.val
local notation "Here" => ((Big).onlyWhere (Filter))

theorem SetUp.gate (a : SetUp b B d h) (hp : ∀ i,0<h i) (clock : b.PolyWord t)
    (check : CheckAll (F:=F) mode) :
    Active.Code mode (Here).size (Budget) (Here).tray (Here).env
      (fun i:(Job)=>((d i.val).pieces (h i.val) (hp i.val) (a.bound i.val) (t i.val)).middle false) := by
  have link : (b.onlyWhere (Filter)).PolyReads b Subtype.val := .along _ _
  have good := a.via link rfl
  have x := lineCode (d:=fun i:(Job)=>d i.val) (h:=fun i=>h i.val) (t:=fun i=>t i.val)
    (b:=b.onlyWhere (Filter)) (fun i=>Nat.pos_of_ne_zero i.property) good (draw link clock) check
  refine x.congr ?_
  intro i
  exact congrArg sequence (rowEq (d i.val) (h i.val) (t i.val)
    (Nat.pos_of_ne_zero i.property) (hp i.val) (a.bound i.val)).symm
#print axioms SetUp.gate

end
end HalitZiyaKARTALNative71.Gate
end


section
namespace EntryClock.Instance.Mid.Validation
open Patch Patch.Clock Patch.Clock.Record PhaseClock Shared
set_option maxHeartbeats 830000
set_option maxRecDepth 3700
variable {b lim t : Nat} {bs : List Bool} {vs ss : List Nat}

def pull (b lim : Nat) : Nat → List Visible → Record.Tape b
  | _,[]=>[]
  | t,y::ys=>((if t<lim then y.1.map (Packet.low (4*b)) else none),
      Fin.ofNat 16 (y.2.getD 0))::pull b lim (t+1) ys

def legal (b lim : Nat) : Nat → List Bool → List Nat → Prop
  | _,[],_=>True
  | t,false::xs,vs=>legal b lim (t+1) xs vs
  | t,true::xs,v::vs=>t<lim ∧ v<2^(4*b) ∧ legal b lim (t+1) xs vs
  | _,_,_=>False

theorem weaveLength (hv : vs.length=marks bs) (hs : ss.length+marks bs=bs.length) :
    (weave bs vs ss).length=bs.length := by
  induction bs generalizing vs ss with
  | nil=>rfl
  | cons a bs ih=>
    cases a
    · rw [marks] at hv hs
      cases ss with
      | nil=>
        have := gap_bound bs
        simp only [List.length_nil,List.length_cons] at hs
        omega
      | cons s ss=>
        rw [List.length_cons,List.length_cons] at hs
        rw [weave,List.length_cons,List.length_cons,ih hv (by omega)]
    · rw [marks] at hv hs
      cases vs with
      | nil=>simp at hv
      | cons v vs=>
        rw [List.length_cons] at hv hs
        rw [weave,List.length_cons,List.length_cons,ih (by omega) (by omega)]


theorem woven (lim t : Nat) (hv : vs.length=marks bs) (hs : ss.length+marks bs=bs.length)
    (bound : ∀ s∈ss,s<16) :
    let ys := pull b lim t (weave bs vs ss)
    Record.select ys bs=ys ∧
    (permit ys bs → Record.free ys=ss) ∧
    ((permit ys bs ∧ (Record.ticks ys).filterMap id=vs) ↔ legal b lim t bs vs) := by
  induction bs generalizing t vs ss with
  | nil=>
    simp only [List.length_nil,marks,Nat.add_zero] at hv hs
    obtain rfl := List.eq_nil_of_length_eq_zero hv
    obtain rfl := List.eq_nil_of_length_eq_zero hs
    exact ⟨rfl,fun _=>rfl,⟨fun _=>trivial,fun _=>⟨trivial,rfl⟩⟩⟩
  | cons c bs ih=>
    cases c
    · rw [marks] at hv hs
      cases ss with
      | nil=>
        have := gap_bound bs
        simp only [List.length_nil,List.length_cons] at hs
        omega
      | cons s ss=>
        rw [List.length_cons,List.length_cons] at hs
        obtain ⟨sel,free0,cond⟩ := ih (t+1) hv (by omega : ss.length+marks bs=bs.length)
          (fun y e=>bound _ (List.mem_cons_of_mem _ e))
        have p : (Fin.ofNat 16 s).val=s := Nat.mod_eq_of_lt (bound _ (List.mem_cons_self ..))
        simp only [weave,pull,Option.map_none,ite_self,Option.getD_some,Record.select,
          Bool.false_eq_true,sel,permit,Record.ticks,List.map_cons,Threshold.compatible,
          Record.free,List.filterMap_cons,id_eq,p,legal]
        exact ⟨trivial,fun z=>congrArg (List.cons s) (free0 z),cond⟩

    · rw [marks] at hv hs
      cases vs with
      | nil=>simp at hv
      | cons v vs=>
        rw [List.length_cons] at hv hs
        obtain ⟨sel,free0,cond⟩ := ih (t+1) (by omega : vs.length=marks bs) (by omega) bound
        by_cases ht : t<lim
        · have val : (Packet.low (4*b) v).val=v ↔ v<2^(4*b) :=
            ⟨fun e=>e ▸ (Packet.low (4*b) v).isLt,fun e=>Nat.mod_eq_of_lt e⟩
          simp only [weave,pull,ite_eq_left ht,Option.map_some,Record.select,ite_true,sel,
            Record.free,permit,Record.ticks,List.map_cons,Threshold.compatible,
            List.filterMap_cons,id_eq,List.cons.injEq,val,legal]
          simp only [permit,Record.ticks] at cond
          exact ⟨trivial,free0,by grind⟩
        · simp [weave,pull,ht,Record.select,sel,permit,Record.ticks,Threshold.compatible,legal]

#print axioms woven

end EntryClock.Instance.Mid.Validation
end


section
namespace EntryClock.Instance.Mid.Validation
open Patch Patch.Clock Patch.Clock.Record PhaseClock Shared
set_option maxHeartbeats 830000
set_option maxRecDepth 3700
variable {b lim t : Nat} {bs : List Bool} {vs ss : List Nat}

theorem wireUnpack (ws : List Nat) (x : Nat) (bound : x<2^ws.sum) :
    wire ws (Patch.unpack ws x)=x := by
  induction ws generalizing x with
  | nil=>simp only [List.sum_nil,Nat.pow_zero] at bound;exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bound)).symm
  | cons w ws ih=>
    rw [List.sum_cons,Nat.pow_add,Nat.mul_comm] at bound
    rw [Patch.unpack,wire,ih _ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr bound),Nat.mod_add_div]

theorem lowValue (k x : Nat) (bound : x<2^k) :
    maskValue (Record.low k x)=x := by
  induction k generalizing x with
  | zero=>rw [Nat.pow_zero] at bound;exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bound)).symm
  | succ k ih=>
    rw [Nat.pow_succ] at bound
    rw [Record.low]
    have e := Nat.mod_add_div x 2
    rcases Nat.mod_two_eq_zero_or_one x with h|h <;> rw [h] at e ⊢ <;>
      simp only [BEq.rfl,show (0==1) = false by rfl,maskValue,ih _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr bound)] <;> omega

theorem dropFields (ws vs : List Nat) (x : Nat) :
    (Patch.unpack (ws++vs) x).drop ws.length=Patch.unpack vs (x/2^ws.sum) := by
  induction ws generalizing x with
  | nil=>simp
  | cons w ws ih=>
    rw [List.cons_append,List.length_cons,List.sum_cons,Nat.pow_add,Patch.unpack,
      List.drop_succ_cons,ih,Nat.div_div_eq_div_mul]

theorem freeSmall (k x : Nat) :
    ∀ z∈Patch.unpack (List.replicate k 4) x,z<16 := by
  induction k generalizing x with
  | zero=>simp [Patch.unpack]

  | succ k ih=>
    rw [List.replicate_succ,Patch.unpack]
    exact fun z h=> (List.mem_cons.mp h).elim
      (fun e=>e.symm ▸ Nat.mod_lt x (by decide : 0<16)) (ih _ _)

theorem laterRestore (n : Nat) (xs : List Nat) :
    later n ((Patch.Clock.restore n xs).map some)=xs := by
  induction xs generalizing n with
  | nil=>rfl
  | cons y ys ih=>rw [Patch.Clock.restore,List.map_cons,later,←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,ih]
#print axioms laterRestore

end EntryClock.Instance.Mid.Validation
end


section
namespace EntryClock.Instance.Mid.Validation
open Patch Patch.Clock Patch.Clock.Record PhaseClock Shared
set_option maxHeartbeats 830000
set_option maxRecDepth 3700
variable {b lim t : Nat} {bs : List Bool} {vs ss : List Nat}

open Reader
theorem moreCount (k : Nat) (xs : List Bool) : (afterMark k xs).length=marks xs := by
  induction xs generalizing k with
  | nil=>rfl
  | cons a xs ih=>cases a <;>simp only [marks,afterMark,List.length_cons,ih]
theorem gapCount (xs : List Bool) : (gaps xs).length=marks xs-1 := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>cases a <;>simp only [marks,gaps,moreCount,ih,Nat.add_sub_cancel]
theorem restoreCount (v : Nat) (xs : List Nat) : (Patch.Clock.restore v xs).length=xs.length := by
  induction xs generalizing v with
  | nil=>rfl
  | cons a xs ih=>rw [Patch.Clock.restore,List.length_cons,List.length_cons,ih]

def padding (b y : Nat) := fill b (Reader.maskAt b y)
def suffix (b y : Nat) := (start b y).rest/2^(gaps (Reader.maskAt b y)).sum
def tail (b y : Nat) := Patch.unpack (List.replicate (64*b-marks (Reader.maskAt b y)) 4)
  (suffix b y/2^(padding b y))
def messageList (b y : Nat) := (start b y).stream (Reader.maskAt b y)
def markedKeep (b y : Nat) : Keep := .inr (Reader.maskAt b y,messageList b y,tail b y)

theorem keptHigh {r : Nat} (h : Record.offset b≤r) :
    Record.kept b r=markedKeep b (r-Record.offset b) := by
  rw [Record.kept,ite_eq_right (Nat.not_lt.mpr h)]
  let y := r-Record.offset b
  let bs := Reader.maskAt b y
  let endFields := fill b bs :: List.replicate (64*b-marks bs) 4
  let fields := Patch.unpack (gaps bs ++ endFields) (start b y).rest
  change Sum.inr (bs,(start b y).value ::
    Patch.Clock.restore (start b y).value (fields.take (gaps bs).length),
    fields.drop ((gaps bs).length+1))=_
  unfold fields
  rw [takeFields,←List.drop_drop,dropFields]
  rfl

theorem messageLen (b y : Nat) : (messageList b y).length=marks (Reader.maskAt b y)-1+1 := by
  change ((start b y).value :: Patch.Clock.restore (start b y).value
    (Patch.unpack (gaps (Reader.maskAt b y)) (start b y).rest)).length=_
  rw [List.length_cons,restoreCount,lenFields,gapCount]

theorem tailLen (b y : Nat) : (tail b y).length+marks (Reader.maskAt b y)=(Reader.maskAt b y).length := by
  have h := gap_bound (Reader.maskAt b y)
  rw [tail,lenFields,List.length_replicate]
  rw [Reader.maskAt,lenLow] at *
  omega
#print axioms keptHigh
#print axioms tailLen

end EntryClock.Instance.Mid.Validation
end


section
namespace EntryClock.Instance.Mid.Validation
open Patch Patch.Clock Patch.Clock.Record PhaseClock Shared
set_option maxHeartbeats 830000
set_option maxRecDepth 3700
variable {b lim t : Nat} {bs : List Bool} {vs ss : List Nat}

def payload (b lim t : Nat) (k : Keep) := pull b lim t (expose b k)
def matchesKeep (b lim t : Nat) (k : Keep) : Prop :=
  let y:=payload b lim t k
  permit y (pickMask b k) ∧ Record.retain (Record.select y (pickMask b k))=k

theorem pullLength (b lim t : Nat) (l : List Visible) : (pull b lim t l).length=l.length := by
  induction l generalizing t with
  | nil=>rfl
  | cons y ys ih=>rw [pull,List.length_cons,List.length_cons,ih]

theorem unmarked (lim t : Nat) (ss : List Nat) (h : ∀ s∈ss,s<16) :
    let ys := pull b lim t (ss.map (fun s=>(none,some s)))
    let flags := List.replicate ss.length false
    permit ys flags ∧ Record.select ys flags=ys ∧ hits ys=0 ∧ shorts ys=ss := by
  induction ss generalizing t with
  | nil=>exact ⟨trivial,rfl,rfl,rfl⟩
  | cons s ss ih=>
    obtain ⟨p,sel,zero,st⟩ := ih (t+1) (fun x e=>h x (List.mem_cons_of_mem s e))
    have e : (Fin.ofNat 16 s).val=s := Nat.mod_eq_of_lt (h _ (List.mem_cons_self ..))
    simp only [List.map_cons,pull,Option.map_none,ite_self,Option.getD_some,List.length_cons,
      List.replicate_succ,Record.select,Bool.false_eq_true,sel,shorts,e]
    exact ⟨p,trivial,zero,congrArg (List.cons s) st⟩

theorem lowKeep (lim t : Nat) {r : Nat} (h : r<Record.offset b) :
    matchesKeep b lim t (.inl r) := by
  have y := unmarked (b:=b) lim t _ (freeSmall (64*b) r)
  rw [Reader.lenFields,List.length_replicate] at y
  refine ⟨y.1,?_⟩
  dsimp only [pickMask,payload,expose]
  rw [y.2.1,Record.retain,ite_eq_left y.2.2.1,y.2.2.2,wireUnpack]
  rw [fours,show 4*(64*b)=256*b by omega]
  exact h

theorem highMarks (v : matchesKeep b lim t (.inr (bs,vs,ss))) : 0<marks bs := by
  obtain ⟨p,e⟩ := v
  have a := (selection p).2
  unfold Record.retain hits at e
  rw [a] at e
  split at e
  · contradiction
  · exact Nat.pos_of_ne_zero ‹_›

theorem highKeep (lim t : Nat) (many : 0<marks bs)
    (hv : vs.length=marks bs) (hs : ss.length+marks bs=bs.length)
    (bound : ∀ s∈ss,s<16) :
    matchesKeep b lim t (.inr (bs,vs,ss)) ↔ legal b lim t bs vs := by
  obtain ⟨sel,f,cond⟩ := woven (b:=b) lim t hv hs bound
  dsimp only [matchesKeep,payload,pickMask,expose]
  rw [← cond]
  apply and_congr_right
  intro p
  have e := (selection p).2
  rw [sel] at e ⊢
  simp only [Record.retain,hits,e,ite_eq_right (Nat.ne_of_gt many),f p,Sum.inr.injEq,
    Prod.mk.injEq, true_and,and_true]
#print axioms lowKeep
#print axioms highKeep

end EntryClock.Instance.Mid.Validation
end


section
namespace EntryClock.Instance.Mid.Validation
open Patch Patch.Clock Patch.Clock.Record PhaseClock Shared
set_option maxHeartbeats 830000
set_option maxRecDepth 3700
variable {b lim t : Nat} {bs : List Bool} {vs ss : List Nat}

open Reader
variable {r y : Nat}

def tag (b y : Nat) := y/2^(64*b)%2^b
def pad (b y : Nat) := suffix b y%2^(padding b y)
def changesList (b y : Nat) := Patch.unpack (gaps (Reader.maskAt b y)) (start b y).rest
def packet (b y tag0 pad0 : Nat) := maskValue (Reader.maskAt b y) :: tag0 ::
   (start b y).value :: (changesList b y ++ pad0 :: tail b y)

theorem unpackExact (b y : Nat) :
    Patch.unpack (schema b (Reader.maskAt b y)) y=packet b y (tag b y) (pad b y) := by
  unfold packet
  rw [show maskValue (Reader.maskAt b y)=y%2^(64*b) from lowValue _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
  rw [schema,Patch.unpack,Patch.unpack,Patch.unpack]
  let bs := Reader.maskAt b y
  let xs := fill b bs :: List.replicate (64*b-marks bs) 4
  have e := List.take_append_drop (gaps bs).length (Patch.unpack (gaps bs++xs) (start b y).rest)
  rw [takeFields,dropFields] at e
  exact congrArg (fun l=>y%2^(64*b)::tag b y::(start b y).value::l) e.symm

theorem unpackValid (ws : List Nat) (x : Nat) : Valid ws (Patch.unpack ws x) := by
  induction ws generalizing x with
  | nil=>exact validNil
  | cons w ws ih=>exact validCons (Nat.mod_lt _ (Nat.two_pow_pos _)) (ih _)

theorem packedBack (b y i c : Nat) :
    Valid (schema b (Reader.maskAt b y)) (packet b y (digit (2^b) i c) 0) := by
  have h := maskBound (Reader.maskAt b y)
  rw [show (Reader.maskAt b y).length=64*b from lenLow ..] at h
  exact validCons h (validCons (Nat.mod_lt _ (Nat.two_pow_pos _))
    (validCons (Nat.mod_lt _ (Nat.two_pow_pos _)) (Record.join (unpackValid _ _)
    (validCons (Nat.two_pow_pos _) (unpackValid _ _)))))
#print axioms packedBack
#print axioms unpackExact

end EntryClock.Instance.Mid.Validation
end


section
namespace EntryClock.Instance.Mid.Validation
open Patch Patch.Clock Patch.Clock.Record PhaseClock Shared
set_option maxHeartbeats 830000
set_option maxRecDepth 3700
variable {b lim t : Nat} {bs : List Bool} {vs ss : List Nat}

open Reader
variable {r y : Nat}

theorem blankLen (bs : List Bool) (h : marks bs=0) (v : List Nat) (s : List Nat)
    (e : s.length=bs.length) : (weave bs v s).length=bs.length := by
  induction bs generalizing s with
  | nil=>rfl
  | cons c bs ih=>
    cases c
    · cases s with
      | nil=>simp at e
      | cons x s=>rw [weave,List.length_cons,List.length_cons,ih h s (Nat.succ.inj e)]
    · simp [marks] at h

theorem payloadLen (b lim t r : Nat) : (payload b lim t (Record.kept b r)).length=64*b := by
  rw [payload,pullLength]
  by_cases a : r<Record.offset b
  · rw [Record.kept,ite_eq_left a,expose,List.length_map,lenFields,List.length_replicate]
  rw [keptHigh (Nat.le_of_not_gt a),markedKeep,expose]
  let y := r-Record.offset b
  have len : (Reader.maskAt b y).length=64*b := lenLow ..
  have ht := tailLen b y
  have hm := messageLen b y
  rw [←len]
  by_cases z : marks (Reader.maskAt b y)=0
  · exact blankLen _ z _ _ (by rw [z,Nat.add_zero] at ht;exact ht)
  · exact weaveLength (bs:=Reader.maskAt b y) (vs:=messageList b y) (by omega) ht

theorem matchesHigh (b y lim t : Nat) :
    matchesKeep b lim t (markedKeep b y) ↔
      0<marks (Reader.maskAt b y) ∧ legal b lim t (Reader.maskAt b y) (messageList b y) := by
  by_cases m : 0<marks (Reader.maskAt b y)
  · have hm := messageLen b y
    rw [and_iff_right m]
    exact highKeep lim t m (by omega) (tailLen b y) (freeSmall _ _)
  · exact iff_of_false (fun h=>m (highMarks h)) (fun h=>m h.1)
#print axioms payloadLen
#print axioms matchesHigh

end EntryClock.Instance.Mid.Validation
end


section
namespace EntryClock.Instance.Mid.Validation
open Patch Patch.Clock Patch.Clock.Record PhaseClock Shared
set_option maxHeartbeats 830000
set_option maxRecDepth 3700
variable {b lim t : Nat} {bs : List Bool} {vs ss : List Nat}

open Reader
variable {r y : Nat}

theorem sendHigh (b y i c : Nat) :
    send b i c [markedKeep b y] =
     [Record.offset b + wire (schema b (Reader.maskAt b y)) (packet b y (digit (2^b) i c) 0)] := by
  have h : diffs (messageList b y)=changesList b y := by
    change later (start b y).value
      ((Patch.Clock.restore (start b y).value (changesList b y)).map some) = changesList b y
    exact laterRestore _ _
  rw [markedKeep,send,send,h]
  rfl

theorem canonical (i c : Nat) (many : 29*b ≤ marks (Reader.maskAt b y))
    (bound : y < 2^(244*b)) :
    send b i c [markedKeep b y] = [Record.offset b+y] ↔
      tag b y = digit (2^b) i c ∧ pad b y=0 := by
  rw [sendHigh,List.cons.injEq,and_iff_left rfl,Nat.add_right_inj]
  constructor
  · intro e
    have a := (Record.recover (packedBack b y i c)).1
    rw [e,unpackExact] at a
    simpa only [packet,List.cons.injEq,List.append_cancel_left_eq,true_and,and_true] using a
  · rintro ⟨x,z⟩
    rw [←x,←z,←unpackExact]
    have w := mask_rank_width (show (Reader.maskAt b y).length=64*b from lenLow ..) many
    apply wireUnpack
    have m : (schema b (Reader.maskAt b y)).sum=244*b := by
      simp only [schema,List.sum_cons,List.sum_append,fours,fill]
      omega
    rw [m]
    exact bound
#print axioms canonical

end EntryClock.Instance.Mid.Validation
end


section
namespace EntryClock.Instance.Mid.Validation
open Patch Patch.Clock Patch.Clock.Record PhaseClock Shared
set_option maxHeartbeats 830000
set_option maxRecDepth 3700
variable {b lim t : Nat} {bs : List Bool} {vs ss : List Nat}

open Reader
variable {r y : Nat}

def tapes (b lim : Nat) : Nat → List Nat → Record.Tape b
  | _,[]=>[]
  | t,r::rs=>payload b lim t (Record.kept b r) ++ tapes b lim (t+64*b) rs

theorem tapesLength (b lim t : Nat) (rs : List Nat) :
    (tapes b lim t rs).length=64*b*rs.length := by
  induction rs generalizing t with
  | nil=>rfl
  | cons r rs ih=>
    rw [tapes,List.length_append,payloadLen,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

def slot (b lim t : Nat) (y : Visible) : Record.Slot b :=
  (if t<lim then y.1.map (Packet.low (4*b)) else none,Fin.ofNat 16 (y.2.getD 0))

theorem pullGet (b lim t : Nat) (ys : List Visible) (k : Nat) (h : k<ys.length) :
    (pull b lim t ys)[k]?=some (slot b lim (t+k) ((ys[k]?).getD (none,none))) := by
  induction ys generalizing t k with
  | nil=>contradiction
  | cons y ys ih=>
    cases k with
    | zero=>rfl
    | succ k=>
      rw [pull,List.getElem?_cons_succ,List.getElem?_cons_succ,ih _ _ (Nat.lt_of_succ_lt_succ h),
        show t+1+k=t+k.succ by omega]

theorem tapesGet (b lim t : Nat) (rs : List Nat) (j k : Nat) (hj : j<rs.length) (hk : k<64*b) :
    (tapes b lim t rs)[64*b*j+k]? =
    some (slot b lim (t+(64*b*j+k)) (((expose b (Record.kept b rs[j]))[k]?).getD (none,none))) := by
  induction rs generalizing t j with
  | nil=>contradiction
  | cons r rs ih=>
    have p := payloadLen b lim t r
    rw [tapes]
    cases j with
    | zero=>
      rw [Nat.mul_zero,Nat.zero_add,List.getElem?_append_left (show k<_ from Nat.lt_of_lt_of_eq hk p.symm)]
      rw [payload,pullLength] at p
      exact pullGet _ _ _ _ _ (Nat.lt_of_lt_of_eq hk p.symm)
    | succ j=>
      rw [Nat.mul_succ,List.getElem?_append_right (by omega),p,
        show 64*b*j+64*b+k-64*b=64*b*j+k by omega,ih _ _ (Nat.lt_of_succ_lt_succ hj),
        show t+64*b+(64*b*j+k)=t+(64*b*j+64*b+k) by omega]
      rfl
#print axioms tapesGet

end EntryClock.Instance.Mid.Validation
end


section
namespace EntryClock.Instance.Mid.Validation
open Patch Patch.Clock Patch.Clock.Record PhaseClock Shared
set_option maxHeartbeats 830000
set_option maxRecDepth 3700
variable {b lim t : Nat} {bs : List Bool} {vs ss : List Nat}

theorem witnessEq {q : Plan} (d : Deck q) :
    witness d (visibleDest d)=tapes q.b (Shared.ticks q) 0 d.data := by
  refine List.ext_getElem (by rw [tapesLength,d.size,witness,List.length_map,List.length_range]) ?_
  intro x hx hk
  have pos : 0<pitch q := Nat.mul_pos (by decide) q.pos
  rw [tapesLength,Nat.mul_comm] at hk
  have h : x/pitch q < d.data.length := (Nat.div_lt_iff_lt_mul pos).mpr hk
  have good := tapesGet _ (Shared.ticks q) 0 d.data _ _ h (Nat.mod_lt x pos)
  rw [show 64*q.b*(x/pitch q)+x%pitch q=x from Nat.div_add_mod ..,Nat.zero_add] at good
  have bound : x/pitch q < q.B := by rw [← d.size]; exact h
  rw [outAt,←Option.some.injEq,← List.getElem?_eq_getElem,good,message,visibleDest,exposed,
    dite_eq_left bound,slot]
  by_cases u : x<Shared.ticks q
  · rw [dite_eq_left u,ite_eq_left u];rfl
  · rw [dite_eq_right u,ite_eq_right u];rfl
#print axioms witnessEq

end EntryClock.Instance.Mid.Validation
end


section
namespace EntryClock.Instance.Mid.Validation
open Patch Patch.Clock Patch.Clock.Record PhaseClock Shared
set_option maxHeartbeats 830000
set_option maxRecDepth 3700
variable {b lim t : Nat} {bs : List Bool} {vs ss : List Nat}

def masks (b : Nat) (rs : List Nat) := (rs.map (Record.kept b)).map (pickMask b)
def goodMask (b : Nat) (m : Threshold.Mask) :=
  Threshold.marks m=0 ∨ 29*b≤Threshold.marks m
def test (b lim i c t r : Nat) : Prop :=
  let k := Record.kept b r
  matchesKeep b lim t k ∧ goodMask b (pickMask b k) ∧ send b i c [k]=[r]

def all (b lim i : Nat) : Nat → Nat → List Nat → Prop
  | _,_,[]=>True
  | c,t,r::rs=>test b lim i c t r ∧
    all b lim i (c+(fragment b r).isSome.toNat) (t+64*b) rs

def core (b lim i c t : Nat) (rs : List Nat) : Prop :=
  let ys := tapes b lim t rs
  let ms := masks b rs
  Threshold.matchAll (signals rs.length ys) ms ∧
    Threshold.enough (29*b) ms=true ∧
    checkOne b i c rs ((blocks rs.length (Record.select ys ms.flatten)).map Record.retain)

theorem coreIff (b lim i c t : Nat) (rs : List Nat) :
    core b lim i c t rs ↔ all b lim i c t rs := by
  induction rs generalizing c t with
  | nil=>exact ⟨fun _=>trivial,fun _=>⟨trivial,rfl,trivial⟩⟩
  | cons r rs ih=>
    let k := Record.kept b r
    let x := payload b lim t k
    let xs := tapes b lim (t+64*b) rs
    let m := pickMask b k
    let ms := masks b rs
    have len : x.length=64*b := payloadLen ..

    have e : signals (rs.length+1) (x++xs)=Record.ticks x::signals rs.length xs := by
      rw [signals,blocks,←len,List.take_left,List.drop_left];rfl
    rw [all,← ih]
    change ((Threshold.matchAll (signals (rs.length+1) (x++xs)) (m::ms)) ∧
      Threshold.enough (29*b) (m::ms)=true ∧
      checkOne b i c (r::rs) ((blocks (rs.length+1)
      (Record.select (x++xs) (m::ms).flatten)).map Record.retain)) ↔
      ((permit x m ∧ Record.retain (Record.select x m)=k) ∧ goodMask b m ∧ send b i c [k]=[r]) ∧
      (Threshold.matchAll (signals rs.length xs) ms ∧ Threshold.enough (29*b) ms=true ∧
        checkOne b i (c+(fragment b r).isSome.toNat) rs
          ((blocks rs.length (Record.select xs ms.flatten)).map Record.retain))
    rw [e,Threshold.matchAll,Threshold.enough,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,decide_eq_true_eq,List.flatten_cons]
    unfold goodMask permit
    by_cases z : Threshold.compatible (Record.ticks x) m ∧
      Threshold.matchAll (signals rs.length xs) ms ∧ Threshold.enough (29*b) ms=true
    · have pp : permit x m := z.1
      have ln := (selection pp).1.trans len
      have p := (selected_blocks (show xs.length=64*b*rs.length from tapesLength ..) z.2.1 z.2.2).1
      rw [(permit_append pp p).2,blocks,←ln,List.take_left,List.drop_left,List.map_cons,checkOne]
      unfold k
      grind
    · grind
#print axioms coreIff

end EntryClock.Instance.Mid.Validation
end


section
namespace EntryClock.Instance.Mid.Validation
open Patch Patch.Clock Patch.Clock.Record PhaseClock Shared
set_option maxHeartbeats 830000
set_option maxRecDepth 3700
variable {b lim t : Nat} {bs : List Bool} {vs ss : List Nat}

variable {q : Plan}

def countOK (q : Plan) (d : Deck q) :=
    Patch.flags d.frags=0 ∨ q.threshold≤Patch.flags d.frags

theorem coreFlags (i : Nat) (d : Deck q)
    (a : core q.b (Shared.ticks q) i 0 0 d.data) :
    Patch.flags d.frags=Threshold.flags d.masks := by
  obtain ⟨h,e,c⟩ := a
  rw [Deck.frags,count_read,(replayTest .. |>.mp c).2]
  exact (selected_blocks (tapesLength ..) h e).2.2

theorem guardIff (i : Nat) (d : Deck q) :
    guardWord i (visibleDest d) d=true ↔
    countOK q d ∧ all q.b (Shared.ticks q) i 0 0 d.data := by
  rw [guardWord,witnessEq,strictDeck_iff,validDeck,←coreIff]
  have a : core q.b (Shared.ticks q) i 0 0 d.data ↔
      Threshold.matchAll (signals q.B (tapes q.b (Shared.ticks q) 0 d.data)) d.masks ∧
        Threshold.enough (29*q.b) d.masks=true ∧ checkOne q.b i 0 d.data
          ((blocks q.B (Record.select (tapes q.b (Shared.ticks q) 0 d.data) d.masks.flatten)).map Record.retain) := by
    dsimp only [core]
    rw [d.size]
    rfl
  constructor
  · rintro ⟨m,e,c⟩
    have k := a.mpr ⟨m,legalEnough e,c⟩
    refine ⟨?_,k⟩
    rw [countOK,coreFlags i d k]
    simp only [Threshold.keep,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at e
    exact e.imp_right And.left

  · rintro ⟨m,k⟩
    obtain ⟨h,e,c⟩ := a.mp k
    rw [countOK,coreFlags i d k] at m
    refine ⟨h,?_,c⟩
    simpa only [Threshold.keep,e,Bool.and_true,Bool.or_eq_true,decide_eq_true_eq] using m
#print axioms guardIff

end EntryClock.Instance.Mid.Validation
end


section
namespace EntryClock.Instance.Mid.Validation
open Patch Patch.Clock Patch.Clock.Record PhaseClock Shared
set_option maxHeartbeats 830000
set_option maxRecDepth 3700
variable {b lim t : Nat} {bs : List Bool} {vs ss : List Nat}

def active (b lim i c t y : Nat) : Prop :=
  29*b≤marks (Reader.maskAt b y) ∧
  legal b lim t (Reader.maskAt b y) (messageList b y) ∧
  tag b y = digit (2^b) i c ∧ pad b y=0

theorem testIff (b lim i c t r : Nat) (hp : 0<b)
    (bound : r<Record.offset b+2^(244*b)) :
    test b lim i c t r ↔ r<Record.offset b ∨ active b lim i c t (r-Record.offset b) := by
  by_cases h : r<Record.offset b
  · have z (n : Nat) : Threshold.marks (List.replicate n false)=0 := by
      induction n with
      | zero=>rfl
      | succ n ih=>rw [List.replicate_succ];exact ih
    simp only [test,Record.kept,ite_eq_left h]
    exact ⟨fun _=>Or.inl h,fun _=>⟨lowKeep _ _ h,Or.inl (z _),rfl⟩⟩
  let y := r-Record.offset b
  have ky : Record.kept b r=markedKeep b y := keptHigh (Nat.le_of_not_gt h)
  have ly : y<2^(244*b) := by unfold y;omega
  have eq : r=Record.offset b+y := (Nat.add_sub_of_le (Nat.le_of_not_gt h)).symm
  rw [or_iff_right h]
  change ((matchesKeep b lim t (Record.kept b r)) ∧
    goodMask b (pickMask b (Record.kept b r)) ∧ send b i c [Record.kept b r]=[r]) ↔ active b lim i c t y
  rw [ky,matchesHigh,goodMask,←marks_eq,eq,active]

  have e : pickMask b (markedKeep b y)=Reader.maskAt b y := rfl
  rw [e]
  by_cases m : 29*b≤marks (Reader.maskAt b y)
  · rw [canonical i c m ly]
    have z : 0<marks (Reader.maskAt b y) := by omega
    grind
  · grind
#print axioms testIff

end EntryClock.Instance.Mid.Validation
end


section
namespace EntryClock.Instance.Mid.Validation
open Patch Patch.Clock Patch.Clock.Record PhaseClock Shared
set_option maxHeartbeats 830000
set_option maxRecDepth 3700
variable {b lim t : Nat} {bs : List Bool} {vs ss : List Nat}

theorem legalIff (b lim t : Nat) (s : Reader) (bs : List Bool) :
    legal b lim t bs (s.stream bs) ↔
    ∀ k v, s.fetch bs k=some v → t+k<lim ∧ v<2^(4*b) := by
  induction bs generalizing s t with
  | nil=>simp [legal,Reader.fetch]
  | cons a bs ih=>
    have next (k : Nat) : s.fetch (a::bs) (k+1)=(s.move a).fetch bs k := by
      simp only [Reader.fetch,List.take_succ_cons,List.foldl_cons,List.getElem?_cons_succ]
    cases a
    · rw [Reader.free,legal,ih]
      constructor
      · rintro h (_|k) v m
        · contradiction
        · rw [next] at m;exact ⟨by have := (h k v m).1;omega,(h k v m).2⟩
      · intro h k v m
        rw [←next] at m
        exact ⟨by have := (h _ _ m).1;omega,(h _ _ m).2⟩
    · rw [Reader.marked,legal,ih]
      constructor
      · rintro ⟨x,y,h⟩ (_|k) v m
        · exact (Option.some.inj m) ▸ And.intro x y
        · rw [next] at m;exact ⟨by have := (h k v m).1;omega,(h k v m).2⟩
      · intro h
        have z := h 0 (s.move true).value rfl
        refine ⟨z.1,z.2,?_⟩
        intro k v m
        rw [←next] at m
        exact ⟨by have := (h _ _ m).1;omega,(h _ _ m).2⟩
#print axioms legalIff

end EntryClock.Instance.Mid.Validation
end
