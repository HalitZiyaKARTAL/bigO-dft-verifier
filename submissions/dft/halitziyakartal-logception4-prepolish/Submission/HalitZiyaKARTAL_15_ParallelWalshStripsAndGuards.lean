import Submission.HalitZiyaKARTAL_14_PageRanksAndOccupiedLayouts




section
namespace EntryClock.Wiring
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Merge PaperCompact
variable {K I J H : Type} [CommRing K] {p : Phases K}

theorem Piece.bind {f : Data I K → Nat → K} (h : Piece p f)
    (v : Data J K → Data I K) (hv : ByRows p v) : Piece p (fun x => f (v x)) := by
  induction h with
  | get i => exact hv i
  | zero => exact .zero
  | plus _ _ s t => exact .plus s t
  | scale c _ s => exact .scale c s
  | call j _ s => exact .call j s

namespace Column
variable [DecidableEq H] (f : H → Cell J K) (h : ∀ i, ByRows p (f i))

abbrev Fields (H J : Type) := H → Bool × J

def actOne (x : Data (Fields H J) K) (i : H) : Data (Fields H J) K := fun u =>
  x u + if (u i).1 then f i (fun z => x (lower u i z)) (u i).2 else 0

def runSeries (hs : List H) : Cell (Fields H J) K := fun x => hs.foldl (actOne f) x

include h in
theorem runRows (hs : List H) : ByRows p (runSeries f hs) := by
  suffices ∀ y, ByRows p y → ByRows p (fun x : Data (Fields H J) K => runSeries f hs (y x))
    from this id (fun i => .get i)
  induction hs with
  | nil => exact fun _ a => a
  | cons i hs ih =>
    intro y hy
    apply ih (fun x => actOne f (y x) i)
    intro u
    unfold actOne
    apply Piece.plus (hy u)
    split
    · exact (h i (u i).2).bind _ (fun z => hy (lower u i z))
    · exact .zero

def rowOp (f : Cell J K) (hf : ByRows p f) : Op K (J × Nat) where
  app x z := f (fun u d => x (u,d)) z.1 z.2
  linear x y z := congrFun ((hf z.1).mix (fun u d => x (u,d)) (fun u d => y (u,d))) z.2

theorem runSeries_eval (hs : List H) (x : Data (Fields H J) K) (u : Fields H J) (d : Nat) :
    runSeries f hs x u d =
      (series Unit f h hs.reverse).app (fun z => x z.1 z.2.2) (u,(),d) := by
  induction hs generalizing x with
  | nil => simp only [runSeries,series,List.reverse_nil,List.map_nil,pageProduct,Op.one_apply,List.foldl_nil]
  | cons i hs ih =>
    have sw : series Unit f h (i::hs).reverse =
        series Unit f h hs.reverse * (1+atom Unit i (f i) (h i)) := by
      rw [List.reverse_cons,series,series,List.map_append,List.map_singleton]
      generalize hs.reverse.map _ = zs
      induction zs with
      | nil => simp only [List.nil_append,pageProduct,mul_one,one_mul]
      | cons b zs hz => rw [List.cons_append,pageProduct,pageProduct,hz,mul_assoc]
    rw [sw,Op.mul_apply]
    rw [show runSeries f (i::hs) x = runSeries f hs (actOne f x i) from rfl,ih]
    congr 1
    funext y
    simp only [Op.add_apply,Op.one_apply,atom,actOne]
    split <;> rfl

theorem reverseRun (hs : List H) (nd : hs.Nodup) :
    let R := rowOp (runSeries f hs) (runRows f h hs)
    let C := sign (fun z : Fields H J × Nat => parityBit hs.reverse z.1)
    R*C*(R*C) = 1 := by
  intro R C
  have e := reverseSeries Unit f h hs.reverse (List.pairwise_reverse.mpr (nd.imp (fun h => Ne.symm h)))
  apply Op.point
  rintro x ⟨u,d⟩
  have z := congrArg (fun o => Op.app o (fun t => x (t.1,t.2.2)) (u,(),d)) e
  simp only [R,C,Op.mul_apply,rowOp,sign,Op.one_apply,runSeries_eval f h]
  simpa only [Op.mul_apply,paritySign,sign,Op.one_apply] using z

#print axioms reverseRun
end Column
end EntryClock.Wiring
end


section
namespace EntryClock.Wiring
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Merge PaperCompact

variable {K : Type} [CommRing K] {m : Nat} (r : Forest K (2^m) (8*m+8) 8)
    (U G : Nat) (p : Phases K) (idx : Nat → Nat → Nat)

abbrev GuardVector := Column.Fields Nat r.X
abbrev UpperVector := Column.Fields Nat (GuardVector r)
def guardOp (a b : Nat) : Column.Cell r.X K := p.lifted r (idx a b) r.a
def upperOp (a : Nat) := Column.runSeries (guardOp r p idx a) (List.range' 0 G)
def allUppers := Column.runSeries (upperOp r G p idx) (List.range' 0 U)

theorem guardOpRows (a b : Nat) : ByRows p (guardOp r p idx a b) :=
  fun z => liftedRows (r:=r) (q:=p) (fun j => ⟨j,rfl⟩) (idx a b) id (fun i => .get i) z

theorem upperOpRows (a : Nat) : ByRows p (upperOp r G p idx a) :=
  Column.runRows _ (guardOpRows r p idx a) _

theorem allUppersRows : ByRows p (allUppers r U G p idx) :=
  Column.runRows _ (upperOpRows r G p idx) _

def unpackVector (u : UpperVector r) : Cells r.X :=
  ⟨fun a => (u a).1,fun a => (u a).2⟩

def pickGuards (t : Cells r.X) (a : Nat) (x : Data (Cells r.X) K) : Data (GuardVector r) K :=
  fun v => x { t with guard := fun k => if k=a then v else t.guard k }

local notation "W" => many r U G idx

theorem oneGuard {a b : Nat} (ha : a<U) (hb : b<G) (t : Cells r.X)
    (x : Data (Cells r.X) K) :
    pickGuards r t a ((W).factor p a b x) =
      Column.actOne (guardOp r p idx a) (pickGuards r t a x) b := by
  funext v
  have e (z : r.X) :
      (fun k j => if k=a ∧ j=b then (false,z) else (if k=a then v else t.guard k) j) =
      (fun k => if k=a then Column.lower v b z else t.guard k) := by
    funext k j
    by_cases h : k=a <;> simp [h,Column.lower]
  simp only [pickGuards,factor,many,ha,hb,decide_true,Bool.true_and,and_self,ite_true,
    Column.actOne,guardOp,e]
  rfl

theorem guardColumn {a : Nat} (ha : a<U) (t : Cells r.X) (x : Data (Cells r.X) K) :
    pickGuards r t a ((List.range' 0 G).foldl (fun y b => (W).factor p a b y) x) =
      upperOp r G p idx a (pickGuards r t a x) := by
  suffices ∀ bs : List Nat, (∀ b ∈ bs, b < G) →
      pickGuards r t a (bs.foldl (fun y b => (W).factor p a b y) x) =
        Column.runSeries (guardOp r p idx a) bs (pickGuards r t a x) from
    this _ (by intro b h;simpa using List.mem_range'.mp h)
  intro bs
  induction bs generalizing x with
  | nil => intro _;rfl
  | cons b bs ih =>
    intro mem
    rw [List.foldl_cons,ih _ (fun c hc => mem _ (List.mem_cons_of_mem _ hc)),
      oneGuard r U G p idx ha (mem b (List.mem_cons_self ..))]
    rfl

def viewAll (x : Data (Cells r.X) K) : Data (UpperVector r) K := fun u => x (unpackVector r u)

theorem pickBase (t : Cells r.X) (a : Nat) (x : Data (Cells r.X) K) :
    pickGuards r t a x (t.guard a) = x t := by
  have eq : (fun k => if k=a then t.guard a else t.guard k) = t.guard := by
    funext k
    split
    · next h => rw [h]
    · rfl
  unfold pickGuards
  rw [eq]

theorem oneUpper {a : Nat} (ha : a<U) (x : Data (Cells r.X) K) :
    viewAll r (x + (List.range' 0 G).foldl (fun y b => (W).factor p a b y)
      ((W).opening a x)) =
      Column.actOne (upperOp r G p idx) (viewAll r x) a := by
  funext u
  let t := unpackVector r u
  let z := (W).opening a x
  change x t + (List.range' 0 G).foldl (fun y b => (W).factor p a b y) z t =
    x t + if (u a).1 then upperOp r G p idx a (fun v => x (unpackVector r (Column.lower u a v))) (u a).2
          else 0
  rw [← pickBase r t a ((List.range' 0 G).foldl (fun y b => (W).factor p a b y) z),guardColumn r U G p idx ha]
  cases h : (u a).1 with
  | false =>
    have e : pickGuards r t a z = 0 := by
      funext v
      simp [pickGuards,z,opening,t,unpackVector,many,h]
      rfl
    rw [e]
    exact congrArg (x t + ·) ((upperOpRows r G p idx a _).none)
  | true =>
    have e : pickGuards r t a z = fun v => x (unpackVector r (Column.lower u a v)) := by
      funext v
      simp only [pickGuards,z,opening,t,unpackVector,many,ha,decide_true,h,Bool.true_and,ite_true]
      congr 2 <;> funext k <;> unfold Column.lower <;> split <;> rfl
    rw [e]
    rfl

theorem product_nested (x : Data (Cells r.X) K) :
    viewAll r ((W).product p x) = allUppers r U G p idx (viewAll r x) := by
  generalize h : List.range' 0 U = xs
  have mem : ∀ a ∈ xs, a<U := by intro a h';rw [← h] at h';simpa using List.mem_range'.mp h'
  unfold allUppers Column.runSeries product
  change viewAll r ((List.range' 0 U).foldl (fun y a => y + (List.range' 0 G).foldl
    (fun z b => (W).factor p a b z) ((W).opening a y)) x) = _
  rw [h]
  clear h
  induction xs generalizing x with
  | nil => rfl
  | cons a xs ih =>
    rw [List.foldl_cons,List.foldl_cons,ih _ (fun c hc => mem _ (List.mem_cons_of_mem _ hc)),
      oneUpper r U G p idx (mem a (List.mem_cons_self ..))]

#print axioms product_nested
def packVector (t : Cells r.X) : UpperVector r := fun a => (t.upper a,t.guard a)
def unpackAt (i : Addr r U G) := packVector r (get r U G i)
def projectAll (y : Data (UpperVector r) K) : Data (Addr r U G) K :=
  fun i => y (unpackAt r U G i)

theorem projectProduct (y : Data (UpperVector r) K) :
    projectAll r U G (allUppers r U G p idx y) =
      (physical r U G idx).product p (projectAll r U G y) := by
  let x := fun t => y (packVector r t)
  change projectAll r U G (allUppers r U G p idx (viewAll r x)) =
    (physical r U G idx).product p (pull r U G x)
  rw [← product_nested,pullProduct]
  rfl

theorem projectIdeal (y : Data (UpperVector r) K) :
    projectAll r U G (allUppers r U G p (ordinal m) y) =
      idealCell r U G p (projectAll r U G y) := by
  rw [projectProduct,idealCell,← pullProduct,retract]

def upperParity (u : UpperVector r) := Column.parityBit (List.range' 0 U).reverse u

def packSign (x : Addr r U G × Nat) := upperParity r U (unpackAt r U G x.1)

def packOp := Column.rowOp (idealCell r U G p)
  (idealRows (p:=p) (q:=p) r U G (fun j => ⟨j,rfl⟩))

def upperFull := Column.rowOp (allUppers r U G p idx) (allUppersRows r U G p idx)
def upperSign : Op K (UpperVector r × Nat) := sign (fun z => upperParity r U z.1)

theorem upperReverse : upperFull r U G p idx * upperSign r U *
    (upperFull r U G p idx * upperSign r U) = 1 :=
  Column.reverseRun _ (upperOpRows r G p idx) _ (List.nodup_range' 1)

def through (x : UpperVector r × Nat → K) (z : Addr r U G × Nat) :=
  x (unpackAt r U G z.1,z.2)

theorem throughOne (x : UpperVector r × Nat → K) :
    through r U G ((upperFull r U G p (ordinal m) * upperSign r U).app x) =
      (packOp r U G p * sign (packSign r U G)).app (through r U G x) := by
  funext z
  exact congrFun (congrFun (projectIdeal r U G p
    (fun u d => (upperSign r U).app x (u,d))) z.1) z.2


theorem packedReverse :
    packOp r U G p * sign (packSign r U G) * (packOp r U G p * sign (packSign r U G)) = 1 := by
  apply Op.point
  intro x z
  let y : UpperVector r × Nat → K := fun v => x (put r U G (unpackVector r v.1),v.2)
  have eq : through r U G y = x := by
    funext v
    change x (put r U G (get r U G v.1),v.2) = x v
    rw [put_get]
  have a := congrArg (fun o => through r U G (Op.app o y)) (upperReverse r U G p (ordinal m))
  rw [show (1 : Op K (UpperVector r × Nat)).app y = y by funext i;exact Op.one_apply y i] at a
  rw [Op.mul_apply,throughOne,throughOne,eq] at a
  rw [Op.mul_apply,a,Op.one_apply]

theorem pageRestore : Bit.lowerList (sign (packSign r U G)) (1+Bit.down (packOp r U G p)) =
    Bit.duplicate (packOp r U G p) :=
  Bit.lowerEval _ _ (sign_sq _) (packedReverse r U G p)

def guardFull (a : Nat) := Column.rowOp (upperOp r G p idx a) (upperOpRows r G p idx a)
def guardSign : Op K (GuardVector r × Nat) :=
  sign (fun z => Column.parityBit (List.range' 0 G).reverse z.1)

theorem guardReverse (a : Nat) :
    guardFull r G p idx a * guardSign r G * (guardFull r G p idx a * guardSign r G) = 1 :=
  Column.reverseRun _ (guardOpRows r p idx a) _ (List.nodup_range' 1)

theorem upperRestore (a : Nat) :
    Bit.lowerList (guardSign r G) (1+Bit.down (guardFull r G p idx a)) =
      Bit.duplicate (guardFull r G p idx a) :=
  Bit.lowerEval _ _ (sign_sq _) (guardReverse r G p idx a)

#print axioms pageRestore
#print axioms upperRestore
end EntryClock.Wiring
end


section
namespace EntryClock.Wiring.Parallel
open Lean.Grind Lean.Grind.Semiring Graph Merge
variable {K H J : Type} [CommRing K] [DecidableEq H] {p : Phases K}
abbrev Local (K J : Type) [CommRing K] := Op K (J × Nat)
abbrev Wide (K H J : Type) [CommRing K] := Local K (H → J)
def read (a : Local K J) (x : Data J K) (j : J) (d : Nat) :=
  a.app (fun y => x y.1 y.2) (j,d)
def Good (p : Phases K) (a : Local K J) := ByRows p (read a)
theorem Good.mul {f g : Local K J} (a : Good p f) (b : Good p g) :
    Good p (f*g) := fun j => (a j).bind _ b

def put (u : H → J) (i : H) (j : J) : H → J := fun k => if k=i then j else u k
theorem atSelf (u : H → J) (i : H) (j : J) : put u i j i=j := by simp [put]
theorem forget (u : H → J) (i : H) (j t : J) : put (put u i j) i t = put u i t := by
  funext k;unfold put;split <;> rfl
theorem restore (u : H → J) (i : H) : put u i (u i) = u := by
  funext k;unfold put;split <;> grind
def mount (i : H) (a : Local K J) : Wide K H J where
  app x y := a.app (fun z => x (put y.1 i z.1,z.2)) (y.1 i,y.2)
  linear _ _ _ := a.linear _ _ _

theorem mount_mul (i : H) (a b : Local K J) : mount i (a*b) = mount i a * mount i b := by
  apply Op.point
  intro x y
  simp only [mount,Op.mul_apply,forget,atSelf]

theorem separate {i j : H} (ne : i ≠ j) {a b : Local K J} (ha : Good p a) (hb : Good p b) :
    mount i a * mount j b = mount j b * mount i a := by
  apply Op.point
  rintro x ⟨u,d⟩
  have sw (z w : J) : put (put u j w) i z = put (put u i z) j w := by
    funext k;unfold put;split <;> split <;> grind
  have e (z : J) : put u i z j = u j := by simp [put,Ne.symm ne]
  have f (z : J) : put u j z i = u i := by simp [put,ne]
  simp only [mount,Op.mul_apply,sw,e,f]
  exact congrFun ((ha (u i)).interchange (hb (u j))
    (fun z w d => x (put (put u i z) j w,d))) d

def wave (f : H → Local K J) : List H → Wide K H J
  | [] => 1
  | i::hs => mount i (f i) * wave f hs

theorem cross {f : H → Local K J} (hf : ∀ i, Good p (f i)) {g : Local K J} (hg : Good p g)
    {hs : List H} {i : H} (no : i ∉ hs) : wave f hs * mount i g = mount i g * wave f hs := by
  induction hs with
  | nil => rw [wave,one_mul,mul_one]
  | cons j hs ih =>
    simp only [List.mem_cons,_root_.not_or] at no
    rw [wave,mul_assoc,ih no.2,←mul_assoc,separate (Ne.symm no.1) (hf j) hg,mul_assoc]

theorem wave_mul {f g : H → Local K J} (hf : ∀ i, Good p (f i)) (hg : ∀ i, Good p (g i))
    {hs : List H} (nd : hs.Nodup) :
    wave (fun i => f i * g i) hs = wave f hs * wave g hs := by
  induction hs with
  | nil => rw [wave,wave,wave,mul_one]
  | cons i hs ih =>
    obtain ⟨hi,nh⟩ := List.nodup_cons.mp nd
    rw [wave,wave,wave,ih nh,mount_mul,←mul_assoc,←mul_assoc,
      mul_assoc _ (mount i (g i)),←cross hf (hg i) hi]
    simp only [mul_assoc]

#print axioms separate
#print axioms wave_mul
end EntryClock.Wiring.Parallel
end


section
namespace EntryClock.Instance.Copies.Track
open Lean.Grind Graph.Signed
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (h : Nat)
local notation "A" => fixedChart v h
local notation "ZeroMarks" => (fun _ _ : Nat => false)

def read (k : Nat) := v.extract ((ZeroMarks),(A).read (k%(A).size))
def valid (z : v.Strip) := (A).ok (unpackStrip v z)

theorem decode (hp : 0<v.b) (k : Nat) :
    unpackStrip v (read v h k) = (A).read (k%(A).size) := by
  let z := (A).read (k%(A).size)
  have good : (A).ok z := (A).valid _ (Nat.mod_lt _ (A).pos)
  have hr := (Codec.bank_ok ..).mp good.2
  refine Prod.ext rfl ?_
  funext i
  change z.2 i % 2^v.bits = z.2 i
  apply Nat.mod_eq_of_lt
  by_cases hi : i < 2^h
  · rw [←v.exactNibble hp];exact hr.1 i hi
  · rw [hr.2 i (Nat.le_of_not_lt hi)]; exact Nat.two_pow_pos _

theorem goodRead (hp : 0<v.b) (k : Nat) : valid v h (read v h k) := by
  unfold valid
  rw [decode v h hp k]
  exact (A).valid _ (Nat.mod_lt _ (A).pos)

theorem unpad (hp : 0<v.b) (k : Nat) :
    physicalSlot v h (k/(A).size) (read v h k) = k := by
  rw [physicalSlot,decode v h hp,(A).rank_read _ (Nat.mod_lt _ (A).pos),Nat.div_add_mod']

theorem atSlot (i : Nat) (z : v.Strip) (ok : valid v h z) :
    read v h (physicalSlot v h i z) = z := by
  rw [read,physicalSlot,Port.mod_at _ (Fin.isLt _),(A).read_rank _ ok,stripRead]

theorem validIff (hp : 0<v.b) (z : v.Strip) :
    valid v h z ↔ ∀ i, 2^h ≤ i → (z i).1 = false ∧ (z i).2.val = 0 := by
  constructor
  · intro ok i hi
    exact ⟨(Codec.word_ok ..).mp ok.1 i hi,((Codec.bank_ok ..).mp ok.2).2 i hi⟩
  intro e
  refine ⟨(Codec.word_ok ..).mpr (fun i hi => (e i hi).1), (Codec.bank_ok ..).mpr
    ⟨fun i _ => ?_,fun i hi => (e i hi).2⟩⟩
  change (z i).2.val < 2^(4*Raw.width v.bits)
  rw [v.exactNibble hp]
  exact (z i).2.isLt


abbrev Sections := Nat → Nat → EntryClock.Data v.Strip K

def display (x : Sections v) : Port.Bank K :=
  fun l d k => x l (k/(A).size) (read v h k) d

def extend (src : Port.Bank K) : Sections v :=
  fun l i z d => src l d (physicalSlot v h i z)

theorem displayExtend (hp : 0<v.b) (src : Port.Bank K) :
    display v h (extend v h src) = src := by
  funext l d k
  exact congrArg (src l d) (unpad v h hp k)

theorem displaySlot (x : Sections v) (l d high : Nat) (z : v.Strip) (ok : valid v h z) :
    display v h x l d (physicalSlot v h high z) = x l high z d := by
  have e : physicalSlot v h high z / (A).size = high := Port.div_at _ (Fin.isLt _)
  rw [display,e,atSlot v h high z ok]

#print axioms displayExtend
#print axioms displaySlot
#print axioms validIff
end EntryClock.Instance.Copies.Track
end


section



namespace EntryClock.EarlyWalsh
open Lean.Grind Lean.Grind.Semiring Lean.Grind.Ring Window Chirp
variable {K : Type} [CommRing K]

theorem splitSign (a b x y : Nat) :
    (sign (a+b) x y : K) =
      sign a (x%2^a) (y%2^a) * sign b (x/2^a) (y/2^a) := by
  induction a generalizing x y with
  | zero => simp [sign,one_mul]
  | succ a ih =>
    rw [Nat.succ_add,sign,sign,Nat.pow_succ',Nat.mod_mul_right_mod,
      Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,
      ← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,ih]
    split <;> simp only [neg_mul]

def swapWord (w t : Nat) := t%2^w * 2^w + t/2^w

theorem high {w t : Nat} (ht : t < M w) : t / 2^w < 2^w := by
  apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).2
  rwa [← Nat.pow_add,← Nat.two_mul]

theorem swap_lt {w t : Nat} (ht : t < M w) : swapWord w t < M w := by
  rw [M,Nat.two_mul,Nat.pow_add]
  exact Port.below (Nat.mod_lt _ (Nat.pow_pos (by decide))) (high ht)

theorem polarSwap {w t : Nat} (ht : t < M w) (j : Nat) :
    (polar w (swapWord w t) j : K) = sign (2*w) t j := by
  rw [polar,swapWord,Port.mod_at _ (high ht),Port.div_at _ (high ht),
    Nat.two_mul,splitSign,Chirp.sym w (j%2^w),CommRing.mul_comm]

theorem mulSum (a : K) (f : Nat → K) (n : Nat) :
    a * sum f n = sum (fun j => a * f j) n := by
  induction n with
  | zero => simp only [sum,mul_zero]
  | succ n ih => rw [sum,sum,left_distrib,ih]

theorem norm (half : K) (hh : half + half = 1) (w : Nat) :
    ((1:K)+1)^w * half^w = 1 := by
  induction w with
  | zero => rw [pow_zero,pow_zero,mul_one]
  | succ w ih =>
    rw [pow_succ,pow_succ,← mul_assoc,mul_assoc _ (1+1),
      CommRing.mul_comm (1+1),← mul_assoc,ih,one_mul,right_distrib,one_mul,hh]

theorem flat (half : K) (w : Nat) (x : Nat → K) (s : Nat) :
    kernel half w x s =
      half^w * sum (fun j => C w j * x (s ^^^ j)) (M w) := by
  rw [words,kernel]

theorem reindex (half : K) (w : Nat) (x : Nat → K) {s : Nat} (hs : s < M w) :
    kernel half w x s =
      half^w * sum (fun j => C w (s ^^^ j) * x j) (M w) := by
  rw [flat]
  unfold M
  rw [← Chirp.translate (fun j => C w (s ^^^ j) * x j) (2*w) s hs]
  refine congrArg _ (sum_congr fun j _ => ?_)
  rw [Nat.xor_comm j s,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]


def W (n : Nat) (x : Nat → K) (t : Nat) : K :=
  sum (fun j => sign n t j * x j) (2^n)

theorem walsh (half : K) (hh : half + half = 1) (scale : K)
    (w : Nat) (x : Nat → K) {t : Nat} (ht : t < M w) :
    scale * ((1:K)+1)^w * C w (swapWord w t) *
        kernel half w (fun j => C w j * x j) (swapWord w t) =
      scale * W (2*w) x t := by
  rw [reindex half w _ (swap_lt ht),← mul_assoc, mul_assoc _ (C w (swapWord w t)),
    CommRing.mul_comm (C w (swapWord w t)),← mul_assoc,mul_assoc scale,
    norm half hh,mul_one,mul_assoc]
  refine congrArg (scale * ·) ?_
  rw [mulSum]
  refine sum_congr fun j _ => ?_
  rw [prod,polarSwap ht]
  have h1 := sq (K:=K) w (swapWord w t)
  have h2 := sq (K:=K) w j
  grind

#print axioms walsh
end EntryClock.EarlyWalsh
end


section
namespace EntryClock.EarlyWalsh
open EntryClock.Instance.Copies.Serial Graph.Signed.Stationary.Grid.Wire

abbrev Low := Nat → Bool
abbrev Step (A : Type) := Sum A Low

variable {A : Type}

def live (xs : List (Step A)) := xs.filterMap Sum.getRight?
def bill (cost : A → Nat) (xs : List (Step A)) :=
  ((xs.filterMap Sum.getLeft?).map cost).sum

def expand (xs : List (Step A)) (f : Low → List (Step A)) :=
  xs.flatMap (Sum.elim (fun a => [.inl a]) f)


theorem expandLive (xs : List (Step A)) (f : Low → List (Step A)) (g : Low → List Low)
    (e : ∀ l, live (f l) = g l) : live (expand xs f) = (live xs).flatMap g := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    unfold expand live at *
    cases z <;> simp only [List.flatMap_cons,Sum.elim,List.filterMap_append,
      List.filterMap_cons,List.filterMap_nil,Sum.getRight?,ih,e,List.nil_append]

theorem expandBill (cost : A → Nat) (xs : List (Step A)) (f : Low → List (Step A))
    (a : Nat) (e : ∀ l, bill cost (f l) = a) :
    bill cost (expand xs f) = bill cost xs + (live xs).length*a := by
  induction xs with
  | nil => simp [expand,bill,live]
  | cons z xs ih =>
    have append (u v : List (Step A)) : bill cost (u ++ v) = bill cost u + bill cost v := by
      simp only [bill,List.filterMap_append,List.map_append,List.sum_append]
    rw [expand,List.flatMap_cons,append]
    change _ + bill cost (expand xs f) = _
    rw [ih]
    cases z <;> simp only [Sum.elim,e] <;>
      simp only [live,bill,List.filterMap_cons,List.filterMap_nil,Sum.getRight?,Sum.getLeft?,
        List.length_cons,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.succ_mul] <;> omega

theorem three {X Y : Type} (l : List X) (f g : X → Y) :
    (l.flatMap (fun x => [f x,g x,f x])).Perm (l.map f ++ l.map g ++ l.map f) := by
  induction l with
  | nil => exact .refl _
  | cons x l ih =>
    simp only [List.flatMap_cons,List.map_cons,List.cons_append,List.nil_append]
    apply List.Perm.cons
    rw [List.append_assoc,List.cons_append]
    apply List.Perm.trans _ (List.perm_middle (l₁:=l.map f) (a:=g x)).symm
    apply List.Perm.cons
    rw [← List.append_assoc]
    exact (List.Perm.cons _ ih).trans List.perm_middle.symm

def copies (n : Nat) (xs : List Low) := (List.replicate n xs).flatten

theorem copiesCount (n : Nat) (xs : List Low) : (copies n xs).length = n*xs.length := by
  rw [copies,List.length_flatten,List.map_replicate]
  simpa only [List.map_replicate,List.length_replicate] using constantSum (List.replicate n ()) xs.length

theorem tripleCopies (n : Nat) (xs : List Low) :
    (copies n xs ++ copies n xs ++ copies n xs) = copies (3*n) xs := by
  rw [copies,←List.flatten_append,←List.flatten_append,List.replicate_append_replicate,
    List.replicate_append_replicate,show n+n+n=3*n by omega,copies]

theorem clone (n : Nat) (xs : List Low) :
    ((copies n xs).flatMap (fun l => [l,l,l])).Perm (copies (3*n) xs) := by
  have h := three (copies n xs) id id
  simpa only [List.map_id,tripleCopies,id_eq] using h

theorem clone9 (n : Nat) (xs : List Low) :
    ((copies n xs).flatMap (fun l => [l,l,l,l,l,l,l,l,l])).Perm (copies (3*(3*n)) xs) := by
  have h := (List.Perm.flatMap_right (fun l => [l,l,l]) (clone n xs)).trans (clone _ xs)
  rw [List.flatMap_assoc] at h
  exact h

variable (go : Nat → Low → Bool → A) (guard : Low → Bool → A)
   (pages : Low → List (Step A))

def fork (i : Nat) (l : Low) : List (Step A) :=
  [.inl (go i l true),.inr (markAt i true l),.inl (go i l false),
   .inr (markAt i false l),.inl (go i l true),.inr (markAt i true l),.inl (go i l false)]

def spine : Nat → List (Step A)
  | 0 => [.inr (fun _ => false),.inr (fun _ => false),.inr (fun _ => false)]
  | p+1 => expand (spine p) (fork go (p+1))

def guardAt (l : Low) : List (Step A) :=
  [.inr l,.inl (guard l true),.inr l,.inl (guard l false),.inr l]

def guarded (p : Nat) := expand (spine go p) (guardAt guard)



def script (p : Nat) :=
  expand (guarded go guard p) (fun l => pages l ++ pages l ++ pages l)

theorem spineLive (p : Nat) : (live (spine go p)).Perm (copies 3 (words p)) := by
  induction p with
  | zero => exact .refl _
  | succ p ih =>
    let f := markAt (p+1) true
    let g := markAt (p+1) false
    rw [spine,expandLive _ _ (fun l => [f l,g l,f l]) (fun _ => rfl)]
    apply (List.Perm.flatMap_right _ ih).trans
    have e := three (copies 3 (words p)) f g
    apply e.trans
    rw [copies,List.map_flatten,List.map_flatten,List.map_replicate,List.map_replicate]
    change (copies 3 ((words p).map f) ++ copies 3 ((words p).map g) ++
      copies 3 ((words p).map f)).Perm (copies 3 ((words p).map f ++ (words p).map g ++ (words p).map f))
    have q (a b : List Low) : (copies 3 a ++ copies 3 b ++ copies 3 a).Perm
        (copies 3 (a ++ b ++ a)) := by
      have k := (three (List.replicate 3 ()) (fun _ => a) (fun _ => b)).symm.flatten
      rw [List.flatMap_replicate,List.map_replicate,List.map_replicate,
        List.flatten_append,List.flatten_append,List.flatten_flatten,List.map_replicate] at k
      simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc,copies] using k
    exact q _ _

theorem guardLive (p : Nat) : (live (guarded go guard p)).Perm (copies 9 (words p)) := by
  rw [guarded,expandLive _ _ (fun l => [l,l,l]) (fun _ => rfl)]
  exact (List.Perm.flatMap_right _ (spineLive go p)).trans (clone _ _)

theorem scriptLive (p : Nat) (page : ∀ l, live (pages l) = [l,l,l]) :
    (live (script go guard pages p)).Perm (copies 81 (words p)) := by
  rw [script,expandLive _ _ (fun l => [l,l,l,l,l,l,l,l,l]) (by
    intro l;unfold live at *;rw [List.filterMap_append,List.filterMap_append,page];rfl)]
  exact (List.Perm.flatMap_right _ (guardLive go guard p)).trans (clone9 _ _)

#print axioms scriptLive
end EntryClock.EarlyWalsh
end


section
namespace EntryClock.Wiring.Parallel
open Lean.Grind Lean.Grind.Semiring Graph Merge
variable {K H J I : Type} [CommRing K] [DecidableEq H] {p : Phases K}

def applySign (f : I → Bool × I) (x : Data I K) : Data I K :=
  fun u d => if (f u).1 then -x (f u).2 d else x (f u).2 d

def twist (f : I → Bool × I) : Local K I where
  app x z := applySign f (fun u d => x (u,d)) z.1 z.2
  linear _ _ _ := by simp only [applySign];split <;> grind

theorem goodTwist (p : Phases K) (f : I → Bool × I) : Good p (K:=K) (twist f) := by
  intro i
  unfold read
  simp only [twist,applySign]
  split
  · have a := Piece.scale (-1) (Piece.get (p:=p) (f i).2)
    simpa only [Ring.neg_mul,one_mul] using a
  · exact Piece.get _

def signedList (f : H → J → Bool × J) : List H → (H → J) → Bool × (H → J)
  | [], u => (false,u)
  | i::hs, u =>
    let a := f i (u i)
    let b := signedList f hs (put u i a.2)
    (a.1 ^^ b.1,b.2)

theorem signedWave (f : H → J → Bool × J) (hs : List H) :
    wave (fun i => twist (K:=K) (f i)) hs = twist (signedList f hs) := by
  induction hs with
  | nil =>
    apply Op.point
    intro x y
    simp [wave,twist,applySign,signedList]
  | cons i hs ih =>
    rw [wave,ih]
    apply Op.point
    rintro x ⟨u,d⟩
    simp only [Op.mul_apply,mount,twist,applySign,signedList]
    by_cases ha : (f i (u i)).1 <;> by_cases hb : (signedList f hs (put u i (f i (u i)).2)).1 <;> simp [ha,hb] <;> grind

def regroup (a : Bit.Row K (J × Nat)) : Local K (Bool × J) where
  app x z := a.app (fun t => x ((t.1,t.2.1),t.2.2)) (z.1.1,z.1.2,z.2)
  linear _ _ _ := a.linear _ _ _

theorem regroupMul (a b : Bit.Row K (J × Nat)) :
    regroup (a*b) = regroup a * regroup b := by
  apply Op.point
  intro x z
  rfl
def update (g : Local K J) := regroup (1+Bit.down g)

theorem update_eq (g : Local K J) (x : (Bool × J) × Nat → K) (z : (Bool × J) × Nat) :
    (update g).app x z = x z +
      if z.1.1 then g.app (fun t => x ((false,t.1),t.2)) (z.1.2,z.2) else 0 := by
  simp only [update,regroup,Op.add_apply,Op.one_apply,Bit.down,Bit.pair,Op.zero_apply,add_zero]

theorem goodUpdate {g : Local K J} (h : Good p g) : Good p (update g) := by
  intro i
  unfold read
  simp only [update_eq]
  apply Piece.plus (.get i)
  split
  · exact (h i.2).bind (fun x y => x (false,y)) (fun _ => .get _)
  · exact .zero

#print axioms signedWave
#print axioms goodUpdate
end EntryClock.Wiring.Parallel
end


section
namespace EntryClock.Instance.Copies.Track
open Lean.Grind Lean.Grind.Semiring Graph.Signed
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (h g : Nat)
local notation "A" => fixedChart v h
variable (hp : 0<v.b) (room : trackBits v h ≤ g)
include hp room in
theorem highBound {k : Nat} (hk : k<2^g) :
    k/(A).size < 2^(g-trackBits v h) := by
  rw [Nat.div_lt_iff_lt_mul (A).pos,trackSize v h hp,←Nat.pow_add,Nat.sub_add_cancel room]
  exact hk

variable (toSrc : v.Strip → v.Strip) (weight : v.Strip → K)
def slotFrom (k : Nat) := physicalSlot v h (k/(A).size) (toSrc (read v h k))



def gather (hp : 0<v.b) (room : trackBits v h ≤ g) : Port.Box K (2*g) (2^g) g where
  rows := [⟨0,2^g,fun i => [⟨0,slotFrom v h toSrc i,weight (read v h i),0⟩],
    Nat.two_pow_pos _,Nat.one_dvd _⟩]
  good := by
    refine ⟨⟨.inl rfl,?_⟩,trivial⟩
    intro i hi e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨Nat.le_refl _,slotFits v h hp room (highBound v h g hp room hi) _,Nat.two_pow_pos _⟩
  square := rfl
local notation "Box0" => gather v h g toSrc weight hp room
theorem paid (j : Nat) (rate : Nat → Nat) :
    (Box0).fee = 2*(2^g) ∧ (Box0).cost j rate = 0 := by
  simp only [Port.Box.fee,Port.Box.cost,gather,Port.bill,Port.price,Port.scans,ite_true,
    Port.Row.count,List.length_cons,List.length_nil,Port.total_const,Nat.one_mul,
    Nat.zero_add,Nat.add_zero,Nat.mul_one,Nat.two_mul,and_self]

theorem evalGather (c : K) (src : Port.Bank K) (l d k : Nat) :
    (Box0).eval c src l d k = weight (read v h k) * src l d (slotFrom v h toSrc k) := by
  simp only [Port.Box.eval,gather,List.length_cons,List.length_nil,Port.newest,
    Port.Row.eval,ite_true,Port.sumEdges,Window.arithmetic,Nat.xor_zero,add_zero]

abbrev Transform := EntryClock.Data v.Strip K → EntryClock.Data v.Strip K
def along (f : Transform v) (x : Sections v) : Sections v := fun l i => f (x l i)
def step : Transform v := fun x z d => weight z * x (toSrc z) d

theorem onDisplay (ok : ∀ z, valid v h z → valid v h (toSrc z))
    (c : K) (x : Sections v) :
    (Box0).eval c (display v h x) = display v h (along v (step v toSrc weight) x) := by
  funext l d k
  rw [evalGather,slotFrom,displaySlot v h x l d _ _ (ok _ (goodRead v h hp k))]
  rfl

#print axioms paid
#print axioms onDisplay
end EntryClock.Instance.Copies.Track
end


section
namespace EntryClock.EarlyWalsh
open Lean.Grind Lean.Grind.Semiring Lean.Grind.Ring Window Chirp



structure Order (g : Nat) where
  pack : Nat → Nat
  unpack : Nat → Nat
  into : ∀ i, i < 2^g → pack i < 2^g
  back : ∀ i, i < 2^g → unpack i < 2^g
  inv : ∀ i, i < 2^g → unpack (pack i) = i
  out : ∀ i, i < 2^g → pack (unpack i) = i

def natural (g : Nat) : Order g :=
  ⟨id,id,fun _ h => h,fun _ h => h,fun _ _ => rfl,fun _ _ => rfl⟩

structure Admitted (g w : Nat) : Prop where
  room : 4*w ≤ g
  dyad : ∃ j : Nat, w = 2^j

variable {K : Type} [CommRing K] {g w : Nat} (A : Admitted g w)
  (o : Order g) (k : Nat)

theorem Admitted.pos (a : Admitted g w) : 0 < w := by
  obtain ⟨j,e⟩ := a.dyad
  rw [e]
  exact Nat.pow_pos (by decide)

theorem Admitted.small (a : Admitted g w) : w < g := by
  have := a.pos
  have := a.room
  omega

theorem Admitted.dvd (a : Admitted g w) : M w ∣ 2^g := by
  have := a.room
  exact Nat.pow_dvd_pow 2 (by omega : 2*w ≤ g)

theorem Admitted.block (a : Admitted g w) {i : Nat} (hi : i < 2^g) :
    i / M w < 2^g / M w := by
  apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide) : 0<M w)).2
  change i < 2^g / M w * M w
  rwa [Nat.div_mul_cancel a.dvd]

theorem Admitted.join (a : Admitted g w) {b t : Nat}
    (hb : b < 2^g / M w) (ht : t < M w) : b*M w + t < 2^g := by
  have h := Port.below hb ht
  rwa [Nat.div_mul_cancel a.dvd] at h

def preRow (a : Admitted g w) (p : Order g) : Port.Row K :=
  ⟨w,2^g,fun i => [⟨0,p.pack i,C w i,0⟩],
    Nat.pow_pos (by decide),Nat.pow_dvd_pow 2 a.room⟩


theorem truncSign (w x y : Nat) :
    (sign w x y : K) = sign w (x%2^w) (y%2^w) := by
  have h := splitSign (K:=K) w 0 x y
  simpa only [Nat.add_zero,sign,mul_one] using h

theorem truncC (w i : Nat) : (C w i : K) = C w (i%M w) := by
  rw [C,C,M,Nat.two_mul,Nat.pow_add,Nat.mod_mul_right_mod,
    Nat.mod_mul_right_div_self,truncSign w (i%2^w),Nat.mod_mod]

def pre (a : Admitted g w) (p : Order g) (z : Nat) : Port.Box K z (2^g) g where
  rows := [preRow a p]
  good := by
    refine ⟨⟨.inr ⟨a.small,a.dyad⟩,?_⟩,trivial⟩
    intro x hx y hy
    obtain rfl := List.mem_singleton.mp hy
    exact ⟨Nat.le_refl _,p.into _ hx,Nat.pow_pos (by decide)⟩
  square := rfl

def pick (w i : Nat) := i / M w * M w + swapWord w (i%M w)

theorem pick_lt (a : Admitted g w) {i : Nat} (hi : i < 2^g) :
    pick w i < 2^g :=
  a.join (a.block hi) (swap_lt (Nat.mod_lt _ (Nat.pow_pos (by decide) : 0<M w)))

def post (a : Admitted g w) (p : Order g) (z : Nat) (scale : K) :
    Port.Box K z (2^g) g where
  rows := [⟨0,2^g,fun i => [⟨0,pick w (p.unpack i),
    scale*((1:K)+1)^w*C w (swapWord w (p.unpack i%M w)),0⟩],
    Nat.pow_pos (by decide),Nat.one_dvd _⟩]
  good := by
    refine ⟨⟨.inl rfl,?_⟩,trivial⟩
    intro x hx y hy
    obtain rfl := List.mem_singleton.mp hy
    exact ⟨Nat.le_refl _,pick_lt a (p.back _ hx),Nat.pow_pos (by decide)⟩
  square := rfl



def box (a : Admitted g w) (p : Order g) (z : Nat) (scale : K) :
    Port.Box K z (2^g) g :=
  (pre a p z).serial (post a p z scale)

theorem offset (a : Nat) {j b : Nat} (hj : j < 2^b) :
    a / 2^b * 2^b + ((a%2^b) ^^^ j) = a ^^^ j := by
  have e := Nat.div_add_mod' (a ^^^ j) (2^b)
  rw [divX,Nat.div_eq_of_lt hj,Nat.xor_zero,Nat.xor_mod_two_pow,Nat.mod_eq_of_lt hj] at e
  exact e

theorem offsetM (b : Nat) {t j : Nat} (ht : t < M w) (hj : j < M w) :
    ((b*M w+t) ^^^ j) = b*M w + (t ^^^ j) := by
  have e := offset (b*M w+t) hj
  change (b*M w+t)/M w*M w + ((b*M w+t)%M w ^^^ j) = _ at e
  rw [Port.div_at b ht,Port.mod_at b ht] at e
  exact e.symm

theorem pre_eval (a : Admitted g w) (p : Order g) (z : Nat) (half : K)
    (x : Port.Bank K) (h d b t : Nat) (ht : t < M w) :
    (pre a p z).eval half x h d (b*M w + t) =
      kernel half w (fun j => C w j * x h d (p.pack (b*M w+j))) t := by
  simp only [Port.Box.eval,pre,List.length_cons,List.length_nil,Port.newest]
  rw [Window.row_kernel _ _ (Nat.ne_of_gt a.pos),flat,flat]
  simp only [preRow,Port.Row.block,Port.sumEdges,Window.arithmetic,Nat.xor_zero,add_zero]
  refine congrArg _ (sum_congr fun j hj => ?_)
  have hj' : j < 2^(4*w) :=
    Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega : 2*w ≤ 4*w))
  rw [offset _ hj',offsetM b ht hj,truncC w (b*M w+(t ^^^ j)),
    Port.mod_at b (show t ^^^ j < M w from Nat.xor_lt_two_pow ht hj)]

theorem eval (a : Admitted g w) (p : Order g) (z : Nat) (half : K) (hh : half + half = 1)
    (scale : K) (x : Port.Bank K) (h d b t : Nat) (hb : b < 2^g / M w) (ht : t < M w) :
    (box a p z scale).eval half x h d (p.pack (b*M w + t)) =
      scale * W (2*w) (fun j => x h d (p.pack (b*M w+j))) t := by
  have hi := a.join hb ht
  rw [box,Port.Box.serial_eval _ _ _ _ _ _ _ (p.into _ hi)]
  generalize hy : (pre a p z).eval half x = y
  simp only [Port.Box.eval,post,List.length_cons,List.length_nil,Port.newest,Port.Row.eval,
    ite_true,Port.sumEdges,Window.arithmetic,Nat.xor_zero,add_zero,p.inv _ hi,pick,
    Port.mod_at b ht,Port.div_at b ht]
  rw [← hy,pre_eval a p z half x h d b _ (swap_lt ht)]
  exact walsh half hh scale w _ ht

theorem charges (a : Admitted g w) (p : Order g) (z : Nat) (scale : K)
    (J : Nat) (rate : Nat → Nat) :
    (box a p z scale).fee = 4 * 2^g ∧
    (box a p z scale).cost J rate = J * 2^g * rate w := by
  rw [box,Port.Box.serial_fee,Port.Box.serial_cost]
  simp only [Port.Box.fee,Port.Box.cost,pre,post,preRow,Port.bill,
    Port.exact_price,Port.scans,ite_true,ite_eq_right (Nat.ne_of_gt a.pos),Port.Row.count,
    List.length_cons,List.length_nil,Port.total_const,Nat.one_mul,Nat.zero_add,Nat.add_zero,Nat.mul_one]
  exact ⟨by omega,trivial⟩

#print axioms eval
#print axioms charges
end EntryClock.EarlyWalsh
end


section
namespace EntryClock.Wiring.Parallel
open Lean.Grind Lean.Grind.Semiring Graph Merge
variable {K H J : Type} [CommRing K] [DecidableEq H] {p : Phases K}

def first (c : J → Bool) (u : Bool × J) := (u.1 ^^ (u.1 && c u.2), u)
def back (c : J → Bool) (u : Bool × J) := (c u.2 ^^ (!u.1), !u.1,u.2)
def fore (c : J → Bool) (u : Bool × J) := (u.1 ^^ c u.2, !u.1,u.2)
def last (c : J → Bool) (u : Bool × J) := (u.1 && c u.2, !u.1,u.2)
def revSign (K : Type) [CommRing K] (c : J → Bool) : Local K J :=
  sign (fun y => c y.1)
def output (g : Local K J) := regroup (Bit.duplicate g)

theorem first_eq (c : J → Bool) :
    regroup (sign Prod.fst * Bit.control (revSign K c)) = twist (first c) := by
  apply Op.point
  rintro x ⟨⟨b,j⟩,d⟩
  cases b <;> cases h : c j <;>
    simp [regroup,Op.mul_apply,sign,Bit.control,Bit.pair,revSign,twist,applySign,first,h] <;> grind

theorem back_eq (c : J → Bool) :
    regroup (Bit.directInv (revSign K c)) = twist (back c) := by
  apply Op.point
  rintro x ⟨⟨b,j⟩,d⟩
  cases b <;> cases h : c j <;>
    simp [regroup,Bit.directInv,Op.mul_apply,sign,Bit.switch,Bit.duplicate,Bit.pair,
      revSign,twist,applySign,back,h] <;> grind

theorem fore_eq (c : J → Bool) :
    regroup (Bit.direct (revSign K c)) = twist (fore c) := by
  apply Op.point
  rintro x ⟨⟨b,j⟩,d⟩
  cases b <;> cases h : c j <;>
    simp [regroup,Bit.direct,Op.mul_apply,sign,Bit.switch,Bit.duplicate,Bit.pair,
      revSign,twist,applySign,fore,h] <;> grind

theorem last_eq (c : J → Bool) :
    regroup (Bit.control (revSign K c) * Bit.switch) = twist (last c) := by
  apply Op.point
  rintro x ⟨⟨b,j⟩,d⟩
  cases b <;> cases h : c j <;>
    simp [regroup,Op.mul_apply,sign,Bit.control,Bit.switch,Bit.pair,revSign,
      twist,applySign,last,h] <;> grind

theorem single (g : Local K J) (c : J → Bool)
    (law : g * revSign K c * (g * revSign K c) = 1) :
    twist (last c) * update g * twist (fore c) * update g * twist (back c) *
      update g * twist (first c) = output g := by
  rw [← last_eq,← fore_eq,← back_eq,← first_eq]
  unfold update output
  simp only [← regroupMul]
  rw [← Bit.lowerEval g (revSign K c) (sign_sq _) law]
  simp only [Bit.lowerList,mul_assoc]

theorem signedList_out (f : H → J → Bool × J) (hs : List H)
    (u : H → J) (i : H) (no : i ∉ hs) : (signedList f hs u).2 i = u i := by
  induction hs generalizing u with
  | nil => rfl
  | cons j hs ih =>
    simp only [List.mem_cons,_root_.not_or] at no
    simp only [signedList,ih _ no.2,put,no.1,ite_false]

#print axioms single
#print axioms signedList_out
end EntryClock.Wiring.Parallel
end


section
namespace EntryClock.Instance.Copies.Track
open Lean.Grind PhaseClock PaperCompact Graph.Signed
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (h : Nat)
variable {w g : Nat} (fit : w ≤ g)

theorem lowerClosed (hp : 0<v.b) {i : Nat} (small : i < 2^h)
    {z : v.Strip} (ok : valid v h z) (a : Fin (2^v.bits)) :
    valid v h (Wiring.Column.lower z i a) := by
  rw [validIff v h hp] at *
  intro k hk
  simp only [Wiring.Column.lower,ite_eq_right (by omega : k≠i)]
  exact ok k hk

theorem congruent (hp : 0<v.b) (hs : List Nat) (small : ∀ i∈hs, i<2^h)
    (x y : EntryClock.Data v.Strip K)
    (same : ∀ z, valid v h z → x z = y z) :
    ∀ z, valid v h z →
      hs.foldr (homeStep v fit) x z = hs.foldr (homeStep v fit) y z := by
  induction hs with
  | nil => exact same
  | cons i hs ih =>
    intro z ok
    have rest := ih (fun j hj => small j (List.mem_cons_of_mem _ hj))
    have eq : (fun a => hs.foldr (homeStep v fit) x (Wiring.Column.lower z i a)) =
        (fun a => hs.foldr (homeStep v fit) y (Wiring.Column.lower z i a)) :=
      funext fun a => rest _ (lowerClosed v h hp (small i List.mem_cons_self) ok a)
    funext d
    simp only [List.foldr_cons,homeStep,eq,rest z ok]

variable (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u) (low : Nat → Bool)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "G" => Meter.g u
local notation "D" => dimensions u large
local notation "Pos" => And.left (D)
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))
local notation "H" => Meter.height u (M) (B)
local notation "Room" => And.left (Meter.homeRoom (Base) (Fit) (eq:=rfl) (Nat.le_refl (H)))
local notation "V" => actualInstance inv u large low
local notation "A" => fixedChart (V) (H)
local notation "Hs" => List.range' 0 (2^(H))

theorem liveDisplay (x : Sections (V)) :
    idealBranch inv u large low (display (V) (H) x) =
    display (V) (H) (along (V) (fun z => (Hs).foldr (homeStep (V) (Room)) z) x) := by
  funext l d k
  let z := read (V) (H) k
  have ok : valid (V) (H) z := goodRead (V) (H) (Pos) k
  have a := readStrip inv u large low (display (V) (H) x) l d (k/(A).size) z ok
  rw [show physicalSlot (V) (H) (k/(A).size) z = k from unpad (V) (H) (Pos) k] at a
  refine a.trans (congrFun (congruent (V) (H) (Room) (Pos) (Hs) ?_
    _ (x l (k/(A).size)) ?_ z ok) d)
  · intro i hi
    simpa using List.mem_range'.mp hi
  · intro y hy
    funext t
    exact displaySlot (V) (H) x l t (k/(A).size) y hy

#print axioms congruent
#print axioms liveDisplay
end EntryClock.Instance.Copies.Track
end


section
namespace EntryClock.EarlyWalsh
open Lean.Grind Lean.Grind.Semiring Lean.Grind.Ring Window Graph Merge.Bit
variable {K : Type} [CommRing K]

theorem sumAdd (f g : Nat → K) (n : Nat) :
    sum (fun i => f i + g i) n = sum f n + sum g n := by
  induction n with
  | zero => simp only [sum,add_zero]
  | succ n ih => simp only [sum,ih];grind

theorem sumNeg (f : Nat → K) (n : Nat) :
    sum (fun i => -(f i)) n = -sum f n := by
  induction n with
  | zero => rw [sum,sum];grind
  | succ n ih => simp only [sum,ih];grind

theorem binary (n : Nat) (x : Nat → K) (t : Nat) :
    W (n+1) x t =
      W n (fun i => x (i*2+0)) (t/2) +
      (if t%2 = 1 then -(W n (fun i => x (i*2+1)) (t/2))
        else W n (fun i => x (i*2+1)) (t/2)) := by
  unfold W
  rw [Nat.pow_succ,Pair.pairs,sumAdd]
  have z : 0 < 2 := by decide
  have o : 1 < 2 := by decide
  by_cases h : t%2 = 1
  · simp only [sign,Port.mod_at _ z,Port.div_at _ z,Port.mod_at _ o,
      Port.div_at _ o,h,true_and,Nat.zero_ne_one,ite_false,ite_true,neg_mul,sumNeg]
  · simp only [sign,Port.mod_at _ z,Port.div_at _ z,Port.mod_at _ o,
      Port.div_at _ o,h,false_and,ite_false]

def unitLayer (half : K) (back : Bool) : Row K Nat :=
  if back then invWalsh half else Merge.Bit.walsh



def tensor (half : K) (back : Bool) : Nat → (Nat → K) → Nat → K
  | 0, x, _ => x 0
  | n+1, x, t =>
    (unitLayer half back).app
      (fun p => tensor half back n (fun i => x (i*2+(if p.1 then 1 else 0))) p.2)
      (decide (t%2 = 1), t/2)

def factor (half : K) (back : Bool) (n : Nat) : K := if back then half^n else 1

theorem tensorW (half : K) (back : Bool) (n : Nat) (x : Nat → K) (t : Nat) :
    tensor half back n x t = factor half back n * W n x t := by
  induction n generalizing t x with
  | zero => simp [tensor,factor,W,sum,sign,pow_zero,one_mul];grind
  | succ n ih =>
    rw [tensor,binary]
    cases back <;> by_cases h : t%2 = 1 <;>
      simp only [unitLayer,invWalsh,Merge.Bit.walsh,pair,Op.neg_apply,Op.one_apply,Op.scalar_apply,
        h,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,ih,factor,pow_succ,one_mul] <;>
      grind

theorem tensor_eval {g w : Nat} (a : Admitted g w) (p : Order g) (z : Nat)
    (half : K) (hh : half + half = 1) (back : Bool)
    (x : Port.Bank K) (h d b t : Nat) (hb : b < 2^g / Chirp.M w) (ht : t < Chirp.M w) :
    (box a p z (factor half back (2*w))).eval half x h d (p.pack (b*Chirp.M w + t)) =
      tensor half back (2*w) (fun j => x h d (p.pack (b*Chirp.M w+j))) t := by
  rw [tensorW,eval a p z half hh _ _ _ _ _ _ hb ht]

#print axioms tensor_eval
end EntryClock.EarlyWalsh
end


section
namespace EntryClock.Wiring.Parallel
open Lean.Grind Lean.Grind.Semiring Graph Merge
variable {K H J : Type} [CommRing K] [DecidableEq H] {p : Phases K} {hs : List H}

structure Realizes (p : Phases K) (hs : List H) (f : H → Local K J) (a : Wide K H J) : Prop where
  good : ∀ i, Good p (f i)
  eq : wave f hs = a

theorem Realizes.mul {f g : H → Local K J} {a b : Wide K H J}
    (s : Realizes p hs f a) (t : Realizes p hs g b) (nd : hs.Nodup) :
    Realizes p hs (fun i => f i * g i) (a*b) :=
  ⟨fun i => (s.good i).mul (t.good i), by rw [wave_mul s.good t.good nd,s.eq,t.eq]⟩

def together (hs : List H) (f : J → Bool × J) := signedList (fun _ : H => f) hs

theorem realizedSign (p : Phases K) (hs : List H) (f : J → Bool × J) :
    Realizes p hs (fun _ => twist f) (twist (together hs f)) :=
  ⟨fun _ => goodTwist p f, signedWave _ _⟩

theorem waveSeven (g : H → Local K J) (c : J → Bool)
    (good : ∀ i, Good p (g i)) (law : ∀ i, g i * revSign K c * (g i * revSign K c) = 1)
    (nd : hs.Nodup) :
    let u := wave (fun i => update (g i)) hs
    twist (together hs (last c)) * u * twist (together hs (fore c)) * u *
      twist (together hs (back c)) * u * twist (together hs (first c)) =
      wave (fun i => output (g i)) hs := by
  have u : Realizes p hs (fun i => update (g i)) (wave (fun i => update (g i)) hs) :=
    ⟨fun i => goodUpdate (good i),rfl⟩
  have a := (realizedSign p hs (last c)).mul u nd
  have b := (a.mul (realizedSign p hs (fore c)) nd).mul u nd
  have d := (b.mul (realizedSign p hs (back c)) nd).mul u nd
  have e := (d.mul (realizedSign p hs (first c)) nd).eq
  simp only [single _ c (law _)] at e
  exact e.symm

def pass (g : H → Local K J) (i : H) (x : Data (H → Bool × J) K) : Data (H → Bool × J) K :=
  fun z d => x z d + if (z i).1 then read (g i) (fun a => x (Column.lower z i a)) (z i).2 d
                      else 0

def restored (g : H → Local K J) (i : H) (x : Data (H → Bool × J) K) : Data (H → Bool × J) K :=
  fun z d => read (g i) (fun a => x (put z i ((z i).1,a))) (z i).2 d

theorem read_mul (a b : Local K J) (x : Data J K) : read (a*b) x = read a (read b x) := rfl

theorem read_pass (g : H → Local K J) (hs : List H) (x : Data (H → Bool × J) K) :
    read (wave (fun i => update (g i)) hs) x = hs.foldr (pass g) x := by
  induction hs with
  | nil => funext z d; simp [wave,read]
  | cons i hs ih =>
    rw [wave,read_mul,ih,List.foldr_cons]
    funext z d
    simp only [read,mount,update_eq,restore]
    rfl

theorem read_restored (g : H → Local K J) (hs : List H) (x : Data (H → Bool × J) K) :
    read (wave (fun i => output (g i)) hs) x = hs.foldr (restored g) x := by
  induction hs with
  | nil => funext z d; simp [wave,read]
  | cons i hs ih =>
    rw [wave,read_mul,ih,List.foldr_cons]
    funext z d
    cases h : (z i).1 <;>
      simp [read,mount,output,regroup,Bit.duplicate,Bit.pair,h,restored,add_zero] <;> grind

theorem parallelRestore (g : H → Local K J) (c : J → Bool)
    (good : ∀ i, Good p (g i)) (law : ∀ i, g i * revSign K c * (g i * revSign K c) = 1)
    (nd : hs.Nodup) (x : Data (H → Bool × J) K) :
    let u := hs.foldr (pass g)
    applySign (together hs (last c)) (u (applySign (together hs (fore c))
      (u (applySign (together hs (back c)) (u (applySign (together hs (first c)) x)))))) =
        hs.foldr (restored g) x := by
  have eq := congrArg (fun a => read a x) (waveSeven g c good law nd)
  simp only [read_mul,read_pass,read_restored] at eq
  exact eq

#print axioms waveSeven
#print axioms parallelRestore
end EntryClock.Wiring.Parallel
end


section
namespace EntryClock.Instance.Copies.Track
open Lean.Grind Lean.Grind.Semiring Graph.Signed Wiring.Parallel
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (h g : Nat)
abbrev Digit := Bool × Fin (2^v.bits)
abbrev Change := Digit v → Bool × Digit v
def signs (f : Change v) := signedList (fun _ : Nat => f) (List.range' 0 (2^h))
variable (hp : 0<v.b) (room : trackBits v h ≤ g) (f : Change v)
include hp in
theorem signsClosed {z : v.Strip} (ok : valid v h z) :
    valid v h (signs v h f z).2 := by
  rw [validIff v h hp] at *
  intro i hi
  have no : i ∉ List.range' 0 (2^h) := by
    intro a
    have := List.mem_range'.mp a
    omega
  rw [signs,signedList_out _ _ _ _ no]
  exact ok i hi

def signBox (hp : 0<v.b) (room : trackBits v h ≤ g) (f : Change v) :=
  gather v h g (fun z => (signs v h f z).2)
    (fun z => if (signs v h f z).1 then -1 else 1) hp room

theorem signPaid (j : Nat) (rate : Nat → Nat) :
    (signBox v h g hp room f).fee = 2*(2^g) ∧ (signBox v h g hp room f).cost j rate = 0 :=
  paid v h g hp room _ _ j rate

theorem signEval (c : K) (x : Sections v) :
    (signBox v h g hp room f).eval c (display v h x) =
      display v h (along v (applySign (signs v h f)) x) := by
  unfold signBox
  rw [onDisplay v h g hp room _ _ (fun _ hz => signsClosed v h hp f hz)]
  apply congrArg (display v h)
  funext l i z d
  simp only [along,step,applySign]
  split <;> simp only [Ring.neg_mul,one_mul]

#print axioms signPaid
#print axioms signEval
end EntryClock.Instance.Copies.Track
end


section
namespace EntryClock.EarlyWalsh
open Lean.Grind Instance.Copies
variable {K : Type} [CommRing K]



theorem admission {u b m i : Nat} (base : 10≤m) (lo : 2^(8*m) ≤ b)
    (eq : b = Rate.lg u) (hi : i ≤ m) :
    let w := Meter.width (Meter.g u) (Meter.r b 10000) i
    Admitted (Meter.g u) w ∧
      2*w = Meter.homes u m b * (Meter.size m b / 256^i) := by
  intro w
  obtain ⟨_,_,big,_,_,geom⟩ := Meter.geometry base lo eq
  let h := Meter.height u m b
  let e := 2*b+64*m-(8*i+1)
  have eh : e+1+8*i = 2*b+64*m := by unfold e;omega
  have grid : Meter.size m b = (2^e*2)*256^i := by
    rw [gridExponent,show (256:Nat)=2^8 by decide,←Nat.pow_mul,←Nat.pow_succ,←Nat.pow_add,eh]
  have count : Meter.size m b / 256^i = 2^e * 2 := by
    rw [grid,Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
  have geo : Meter.g u = 2^(h+e) * (2 * Meter.r b 10000 * 256^i) := by
    rw [←geom,grid,Nat.pow_add]
    unfold h
    ac_rfl
  have ex : w = 2^(h+e) :=
    Nat.div_eq_of_eq_mul_left (Nat.mul_pos (by omega) (Nat.pow_pos (by decide))) geo
  refine ⟨⟨?_,⟨_,ex⟩⟩,?_⟩
  · rw [ex,geo,Nat.mul_comm 4]
    apply Nat.mul_le_mul_left
    exact Nat.le_trans (by omega : 4≤2*Meter.r b 10000)
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  · rw [ex,count,Nat.pow_add,Meter.homes]
    unfold h
    ac_rfl

variable (u : Nat) (large : 2^80 ≤ Rate.lg u)
local notation "P" => heightIndex u
local notation "B" => Rate.lg u
local notation "G" => Meter.g u

def width (u i : Nat) := Meter.width (Meter.g u) (Meter.r (Rate.lg u) 10000) i
def count (u i : Nat) := Meter.homes u (heightIndex u) (Rate.lg u) *
    (Meter.size (heightIndex u) (Rate.lg u) / 256^i)

include large in
theorem actual (i : Nat) (hi : i ≤ P) :
    Admitted (G) (width u i) ∧ 2*width u i = count u i :=
  admission (dimensions u large).2.1 (dimensions u large).2.2.1 rfl hi

open PaperCompact
def layer (inv : Division K) (i : Nat) (hi : i ≤ P) (p : Order (G)) (back : Bool) :
    Port.Box K (2*(G)) (2^(G)) (G) :=
  box (actual u large i hi).1 p _ (factor (inv.inv 1) back (2*width u i))

theorem layer_eval (inv : Division K) (i : Nat) (hi : i ≤ P)
    (p : Order (G)) (back : Bool) (x : Port.Bank K) (h d b t : Nat)
    (hb : b < 2^(G) / 2^count u i) (ht : t < 2^count u i) :
    (layer u large inv i hi p back).eval (inv.inv 1) x h d (p.pack (b*2^count u i+t)) =
      tensor (inv.inv 1) back (count u i) (fun j => x h d (p.pack (b*2^count u i+j))) t := by
  rw [←(actual u large i hi).2] at hb ht ⊢
  exact tensor_eval (actual u large i hi).1 p _ _ (halfLaw inv) back x h d b t hb ht

theorem layer_fee (inv : Division K) (i : Nat) (hi : i ≤ P)
    (p : Order (G)) (back : Bool) :
    (layer u large inv i hi p back).fee = 4 * 2^(G) ∧
    (layer u large inv i hi p back).cost 1 (Meter.cost 10000) =
      2^(G) * Meter.cost 10000 (width u i) := by
  unfold layer
  simpa only [Nat.one_mul] using
    charges (actual u large i hi).1 p (2*(G)) (factor (inv.inv 1) back (2*width u i)) 1 (Meter.cost 10000)

#print axioms admission
#print axioms layer_eval
#print axioms layer_fee
end EntryClock.EarlyWalsh
end


section
namespace EntryClock.Wiring.Parallel
theorem together_out {H J : Type} [DecidableEq H] (hs : List H) (f : J → Bool × J)
    (u : H → J) (i : H) (no : i ∉ hs) : (together hs f u).2 i = u i :=
  signedList_out _ _ _ _ no
#print axioms together_out
end EntryClock.Wiring.Parallel

namespace EntryClock.Instance.Copies
open Lean.Grind PhaseClock PaperCompact PaperCutoff PaperCompact.Cross Graph Wiring.Parallel
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) {g w : Nat} (fit : w ≤ g)

def privateSign (j : Fin (2^v.bits)) : Bool :=
  Wiring.upperParity v.forest v.U (Wiring.unpackAt v.forest v.U v.G j)

def packedHomePhases (k : Nat) : Phases K :=
  Phases.paired v.half v.hh g w fit (fun i => w*(k*2^(2*v.b+64*v.m)+i))

def packedHome (k : Nat) : Local K (Fin (2^v.bits)) :=
  Wiring.packOp v.forest v.U v.G (packedHomePhases v fit k)

theorem packedHomeRows (k : Nat) :
    Good (Phases.paired v.half v.hh g w fit id) (packedHome v fit k) :=
  Wiring.idealRows v.forest v.U v.G (p:=Phases.paired v.half v.hh g w fit id)
    (q:=packedHomePhases v fit k) (fun j => ⟨w*(k*2^(2*v.b+64*v.m)+j),rfl⟩)

theorem packedHomeReverse (k : Nat) :
    packedHome v fit k * revSign K (privateSign v) * (packedHome v fit k * revSign K (privateSign v)) = 1 :=
  Wiring.packedReverse v.forest v.U v.G (packedHomePhases v fit k)


theorem pageStrip (hs : List Nat) (nd : hs.Nodup) (x : Data v.Strip K) :
    let u := hs.foldr (homeStep v fit)
    let c := privateSign v
    applySign (together hs (last c)) (u (applySign (together hs (fore c))
      (u (applySign (together hs (back c)) (u (applySign (together hs (first c)) x)))))) =
      hs.foldr (Wiring.Parallel.restored (packedHome v fit)) x :=
  parallelRestore (packedHome v fit) (privateSign v) (packedHomeRows v fit) (packedHomeReverse v fit) nd x

#print axioms packedHomeRows
#print axioms packedHomeReverse
#print axioms pageStrip
end EntryClock.Instance.Copies
end


section
namespace EntryClock.EarlyWalsh
open EntryClock.Instance.Copies.Serial Graph.Signed.Stationary.Grid.Wire

variable {A : Type}
  (go : Nat → Low → Bool → A) (guard : Low → Bool → A)
  (pages : Low → List (Step A))
  (cost : A → Nat) (rate : Nat → Nat)

theorem spineBill (p : Nat)
    (e : ∀ i, i≤p → ∀ l b, cost (go i l b) = rate i) :
    bill cost (spine go p) = 4 * Series.span (fun i => 3^i*rate i) 1 p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have len := (spineLive go p).length_eq
    rw [copiesCount,wordCount] at len
    have amt (l : Low) : bill cost (fork go (p+1) l) = 4 * rate (p+1) := by
      simp only [fork,bill,List.filterMap_cons,List.filterMap_nil,Sum.getLeft?,List.map_cons,
        List.map_nil,List.sum_cons,List.sum_nil,e _ (Nat.le_refl _)]
      omega
    rw [spine,expandBill _ _ _ _ amt,ih (fun i h => e i (by omega)),len,
      addLast,Nat.add_comm 1 p,Nat.mul_add,Nat.pow_succ]
    apply congrArg (Nat.add _)
    ac_rfl

theorem scriptBill (p pageFee : Nat)
    (e : ∀ i, i≤p → ∀ l b, cost (go i l b) = rate i)
    (g : ∀ l b, cost (guard l b) = rate p)
    (f : ∀ l, bill cost (pages l) = pageFee) :
    bill cost (script go guard pages p) =
      4 * Series.span (fun i => 3^i*rate i) 1 p + 6*(3^p*rate p) + 27*3^p*pageFee := by
  have len := (spineLive go p).length_eq
  have len' := (guardLive go guard p).length_eq
  rw [copiesCount,wordCount] at len len'
  have a (l : Low) : bill cost (guardAt guard l) = 2 * rate p := by
    simp only [guardAt,bill,List.filterMap_cons,List.filterMap_nil,Sum.getLeft?,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,g]
    omega
  have b (l : Low) : bill cost (pages l ++ pages l ++ pages l) = 3*pageFee := by
    have c := f l
    unfold bill at *
    rw [List.filterMap_append,List.filterMap_append,List.map_append,List.map_append,
      List.sum_append,List.sum_append,c]
    omega
  rw [script,expandBill cost _ _ _ b,len',guarded,expandBill cost _ _ _ a,
    len,spineBill go cost rate p e]
  rw [show (3*3^p)*(2*rate p) = 6*(3^p*rate p) by rw [show 6=3*2 by decide];ac_rfl,
    show (9*3^p)*(3*pageFee) = 27*3^p*pageFee by rw [show 27=9*3 by decide];ac_rfl]

theorem sums (p : Nat) :
    2*Series.span (fun i => 3^i) 1 p + 3 = 3*3^p := by
  induction p with
  | zero => rfl
  | succ p ih => rw [addLast,Nat.add_comm 1 p,Nat.pow_succ];omega

open Lean.Grind Instance.Copies PaperCompact
variable {K : Type} [CommRing K] (inv : Division K)
  (u : Nat) (large : 2^80 ≤ Rate.lg u)
local notation "P" => heightIndex u
local notation "G" => Meter.g u
local notation "B" => 2^(G)
local notation "R" => Meter.r (Rate.lg u) 10000
local notation "Box" => Port.Box K (2*(G)) (B) (G)
local notation "Call" => (fun b : (Box) => Port.Box.cost b 1 (Meter.cost 10000))



def merged (place : Nat → Low → Order (G)) (i : Nat) (l : Low) (back : Bool) : (Box) :=
  layer u large inv (min i (P)) (Nat.min_le_right ..) (place i l) back

def terminal (place : Low → Order (G)) (l : Low) (back : Bool) : (Box) :=
  layer u large inv (P) (Nat.le_refl _) (place l) back

variable (place : Nat → Low → Order (Meter.g u)) (last : Low → Order (Meter.g u))
  (bottom : Low → List (Step (Port.Box K (2*Meter.g u) (2^Meter.g u) (Meter.g u))))

def program := script (merged inv u large place) (terminal inv u large last) bottom (P)
local notation "Prog" => program inv u large place last bottom

theorem selectors (page : ∀ l, live (bottom l) = [l,l,l]) :
    (live (Prog)).Perm (List.replicate 81 (words (P))).flatten :=
  scriptLive _ _ _ _ page

theorem calls (page : ∀ l, bill (Call) (bottom l) = 0) :
    bill (Call) (Prog) = (B) * Meter.early 10000 56 (G) (R) (P) := by
  have e (i : Nat) (h : i ≤ P) (l : Low) (b : Bool) :
      (Call) (merged inv u large place i l b) = (B)*Meter.cost 10000 (width u i) := by
    dsimp only;rw [merged,(layer_fee u large inv _ _ _ _).2,Nat.min_eq_left h]
  have g (l : Low) (b : Bool) :
      (Call) (terminal inv u large last l b) = (B)*Meter.cost 10000 (width u (P)) :=
    (layer_fee u large inv _ _ _ _).2
  rw [program,scriptBill (merged inv u large place) (terminal inv u large last) bottom (Call) (fun i => (B)*Meter.cost 10000 (width u i)) _ _ e g page,
    Nat.mul_zero,Nat.add_zero,Meter.early]
  have s : (fun i => 3^i*((B)*Meter.cost 10000 (width u i))) =
      (fun i => (B)*Meter.term 10000 56 (G) (R) i) := by
    funext i
    rw [Nat.mul_left_comm]
    rfl
  rw [s,EntryClock.Instance.Copies.Serial.factor,Nat.mul_left_comm (3^(P)) (B),Nat.mul_add]
  rw [Nat.mul_left_comm 4 (B),Nat.mul_left_comm 6 (B)]
  rfl

theorem fees (page : ∀ l, bill Port.Box.fee (bottom l) = 8*(B)) :
    bill Port.Box.fee (Prog) + 24*(B) = 264*3^(P)*(B) := by
  have e (i : Nat) (_ : i ≤ P) (l : Low) (b : Bool) :
      (merged inv u large place i l b).fee = 4*(B) :=
    (layer_fee u large inv _ _ _ _).1
  have g (l : Low) (b : Bool) : (terminal inv u large last l b).fee = 4*(B) :=
    (layer_fee u large inv _ _ _ _).1
  rw [program,scriptBill (merged inv u large place) (terminal inv u large last) bottom Port.Box.fee (fun _ => 4*(B)) _ _ e g page]
  have q : (fun i : Nat => 3^i*(4*(B))) = (fun i => 4*(B)*3^i) := by
    funext i;exact Nat.mul_comm _ _
  rw [q,EntryClock.Instance.Copies.Serial.factor]
  have z := congrArg (· * (B)) (sums (P))
  grind

#print axioms selectors
#print axioms calls
#print axioms fees
end EntryClock.EarlyWalsh
end


section
namespace EntryClock.EarlyWalsh
open Merge Lean.Grind

variable {X : Type} {g : Nat}
def exchange (a b : Pack X) (i : Nat) :=
  i / 2^a.bits * 2^b.bits + b.put (a.get (i%2^a.bits))

theorem exchangeBound (a b : Pack X) (same : a.bits = b.bits) (fit : a.bits ≤ g)
    (i : Nat) (hi : i < 2^g) : exchange a b i < 2^g := by
  have dvd := Nat.pow_dvd_pow 2 fit
  have j : i/2^a.bits < 2^g/2^a.bits := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),Nat.div_mul_cancel dvd];exact hi
  rw [same] at j dvd
  have e := Port.below j (b.bound (a.get (i%2^a.bits)))
  rw [Nat.div_mul_cancel dvd] at e
  unfold exchange
  rwa [same] at *

theorem exchangeInverse (a b : Pack X) (i : Nat) :
    exchange b a (exchange a b i) = i := by
  rw [exchange,exchange,Port.div_at _ (b.bound _),Port.mod_at _ (b.bound _),
    b.left,a.right _ (Nat.mod_lt _ (Nat.two_pow_pos _)),Nat.div_add_mod']

def rechart (a b : Pack X) (same : a.bits = b.bits) (fit : b.bits ≤ g) : Order g where
  pack := exchange a b
  unpack := exchange b a
  into := exchangeBound a b same (same.symm ▸ fit)
  back := exchangeBound b a same.symm fit
  inv i _ := exchangeInverse a b i
  out i _ := exchangeInverse b a i

namespace Guards
variable (x : Pack X) (q u r : Nat)
abbrev Private (X : Type) (q u r : Nat) := Fin q → Wiring.Fields X u r
abbrev Other (X : Type) (q u r : Nat) := Fin q → Fin u → Bool × (Fin r → X)
abbrev Controls (q u r : Nat) := Fin q → Fin u → Fin r → Bool

def other (y : Private X q u r) : Other X q u r :=
  fun i j => ((y i j).1,fun k => ((y i j).2 k).2)
def flags (y : Private X q u r) : Controls q u r :=
  fun i j k => ((y i j).2 k).1
def merge (a : Other X q u r) (b : Controls q u r) : Private X q u r :=
  fun i j => ((a i j).1,fun k => (b i j k,(a i j).2 k))

def ordinary : Pack (Private X q u r) :=
  ((Pack.bit.pair ((Pack.bit.pair x).vector r)).vector u).vector q
def payload : Pack (Other X q u r) :=
  ((Pack.bit.pair (x.vector r)).vector u).vector q
def bits : Pack (Controls q u r) := ((Pack.bit.vector r).vector u).vector q



def grouped : Pack (Private X q u r) where
  bits := ((payload x q u r).pair (bits q u r)).bits
  put y := ((payload x q u r).pair (bits q u r)).put (other q u r y,flags q u r y)
  get i :=
    let y := ((payload x q u r).pair (bits q u r)).get i
    merge q u r y.1 y.2
  bound _ := ((payload x q u r).pair (bits q u r)).bound _
  left y := by rw [Pack.left];rfl
  right i h := ((payload x q u r).pair (bits q u r)).right i h

theorem liveBits : (bits q u r).bits = q * (u*r) := by
  simp only [bits,Pack.width,Pack.bit,Nat.mul_one]

theorem same : (grouped x q u r).bits = (ordinary x q u r).bits := by
  change (payload x q u r).bits + (bits q u r).bits = _
  rw [liveBits]
  simp only [payload,ordinary,Pack.width,Pack.pair,Pack.bit,Nat.mul_add,Nat.mul_one]
  grind

def order (room : (ordinary x q u r).bits ≤ g) : Order g :=
  rechart _ _ (same x q u r) room

theorem packed (room : (ordinary x q u r).bits ≤ g) (high : Nat)
    (a : Other X q u r) (b : Controls q u r) :
    (order x q u r room).pack
      ((high*2^(payload x q u r).bits + (payload x q u r).put a)*2^(q*(u*r)) +
        (bits q u r).put b) =
    high*2^(ordinary x q u r).bits + (ordinary x q u r).put (merge q u r a b) := by
  rw [← liveBits,Nat.add_mul,Nat.mul_assoc,←Nat.pow_add,Nat.add_assoc]
  change exchange (grouped x q u r) (ordinary x q u r)
    (high*2^(grouped x q u r).bits + (grouped x q u r).put (merge q u r a b)) = _
  rw [exchange,Port.div_at _ (Pack.bound _ _),Port.mod_at _ (Pack.bound _ _),Pack.left]

#print axioms packed
end Guards
end EntryClock.EarlyWalsh
end


section
namespace EntryClock.Wiring.Parallel
open Lean.Grind Lean.Grind.Semiring Graph Merge
variable {K H J : Type} [CommRing K] [DecidableEq H]

def fixedPayload (f : Bool × J → Bool × Bool × J) := ∀ y, (f y).2.2 = y.2

theorem together_payload (hs : List H) {f : Bool × J → Bool × Bool × J}
    (hf : fixedPayload f) (u : H → Bool × J) (i : H) :
    ((together hs f u).2 i).2 = (u i).2 := by
  unfold together
  induction hs generalizing u with
  | nil => rfl
  | cons j hs ih =>
    simp only [signedList,ih,put]
    split
    · next e => rw [e]; exact hf _
    · rfl

variable {m : Nat} (r : Forest K (2^m) (8*m+8) 8) (U G : Nat) (p : Phases K)

abbrev UpperPull := Bool × GuardVector r → Bool × Bool × GuardVector r
def ups (f : UpperPull r) := together (List.range' 0 U).reverse f
def repack (u : UpperVector r) := Wiring.put r U G (unpackVector r u)
def packedPull (f : UpperPull r) (j : Addr r U G) : Bool × Addr r U G :=
  let a := ups r U f (unpackAt r U G j)
  (a.1,repack r U G a.2)

theorem packedExact {f : UpperPull r} (hf : fixedPayload f) (j : Addr r U G) :
    unpackAt r U G (packedPull r U G f j).2 = (ups r U f (unpackAt r U G j)).2 := by
  have valid : Canon r U G (unpackVector r (ups r U f (unpackAt r U G j)).2) := by
    have t := canonical r U G j
    constructor
    · intro a bad
      have no : a ∉ (List.range' 0 U).reverse := by
        intro h; apply bad
        simpa using List.mem_range'.mp (List.mem_reverse.mp h)
      simp only [ups,unpackVector,together_out _ _ _ a no]
      exact t.1 a bad
    · intro a b bad
      simp only [ups,unpackVector,together_payload _ hf]
      exact t.2 a b bad
  change packVector r (get r U G (Wiring.put r U G _)) = _
  rw [get_put _ _ _ _ valid]
  rfl

theorem throughPull {f : UpperPull r} (hf : fixedPayload f) (x : UpperVector r × Nat → K) :
    through r U G ((twist (ups r U f)).app x) =
      (twist (packedPull r U G f)).app (through r U G x) := by
  funext z
  simp only [twist,applySign,through,packedExact r U G hf]
  rfl

theorem throughFull (x : UpperVector r × Nat → K) :
    through r U G ((upperFull r U G p (ordinal m)).app x) =
      (packOp r U G p).app (through r U G x) := by
  funext z
  exact congrFun (congrFun (projectIdeal r U G p (fun u d => x (u,d))) z.1) z.2

#print axioms packedExact
#print axioms throughPull
#print axioms throughFull
end EntryClock.Wiring.Parallel
end


section
namespace EntryClock.Instance.Copies.Track
open Lean.Grind Wiring.Parallel
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (h g : Nat) (hp : 0<v.b) (room : trackBits v h ≤ g)
local notation "Stage" => Sum (Port.Box K (2*g) (2^g) g) (Nat → Bool)
variable (a b c d : Change v) (body : List (Sum (Port.Box K (2*g) (2^g) g) (Nat → Bool)))

def block : List (Stage) :=
  .inl (signBox v h g hp room a) :: (body ++
  .inl (signBox v h g hp room b) :: (body ++
  .inl (signBox v h g hp room c) :: (body ++
  [.inl (signBox v h g hp room d)])))

local notation "S" => block v h g hp room a b c d body

theorem blockTags :
    (S).filterMap Sum.getRight? =
      (body.filterMap Sum.getRight?) ++ ((body.filterMap Sum.getRight?) ++
      (body.filterMap Sum.getRight?)) := by
  simp only [block,List.filterMap_cons,List.filterMap_append,Sum.getRight?,
    List.filterMap_nil,List.append_nil]

theorem blockBills (j : Nat) (rate : Nat → Nat) :
    (((S).filterMap Sum.getLeft?).map Port.Box.fee).sum =
      8*2^g + 3*((body.filterMap Sum.getLeft?).map Port.Box.fee).sum ∧
    (((S).filterMap Sum.getLeft?).map (fun y => y.cost j rate)).sum =
      3*((body.filterMap Sum.getLeft?).map (fun y => y.cost j rate)).sum := by
  have p (f : Change v) := signPaid v h g hp room f j rate
  simp only [block,List.filterMap_cons,List.filterMap_append,Sum.getLeft?,
    List.filterMap_nil,List.map_cons,List.map_nil,List.map_append,List.sum_append,
    List.sum_cons,List.sum_nil,(p _).1,(p _).2]
  omega

def four (F : Transform v) : Transform v := fun x =>
  applySign (signs v h d) (F (applySign (signs v h c)
    (F (applySign (signs v h b) (F (applySign (signs v h a) x))))))

theorem blockEval (t : K) (live : (Nat → Bool) → Port.Bank K → Port.Bank K)
    (F : Transform v)
    (eval : ∀ x, body.foldl (fun y s => Sum.elim (fun q => q.eval t) live s y) (display v h x) =
      display v h (along v F x)) (x : Sections v) :
    (S).foldl (fun y s => Sum.elim (fun q => q.eval t) live s y) (display v h x) =
      display v h (along v (four v h a b c d F) x) := by
  simp only [block,List.foldl_cons,List.foldl_nil,List.foldl_append,Sum.elim_inl,signEval,eval]
  rfl

#print axioms blockTags
#print axioms blockBills
#print axioms blockEval
end EntryClock.Instance.Copies.Track
end


section
namespace EntryClock.EarlyWalsh.Guards
open Lean.Grind Merge Graph.Signed Instance.Copies
set_option synthInstance.maxSize 512
variable {X : Type}

theorem regs {width : Nat} (x : Pack X) (n : Nat)
    (same : 4*Raw.width width = x.bits)
    (y : Fin n → X) (t : Nat → Nat) (ht : ∀ i : Fin n, t i = x.put (y i)) :
    ((Codec.regs n (Raw.width width)).rank t).val = (x.vector n).put y := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    change ((Codec.regs n (Raw.width width)).rank (Codec.tail t)).val * 2^(4*Raw.width width)
      + t 0 % 2^(4*Raw.width width) =
        (x.vector n).put (fun i => y i.succ) * 2^x.bits + x.put (y 0)
    rw [ih (fun i => y i.succ) (Codec.tail t) (fun i => ht i.succ),same,
      show t 0 = x.put (y 0) from ht 0,Nat.mod_eq_of_lt (x.bound _)]

variable {K : Type} [CommRing K] (v : Instance K) (h : Nat)
local notation "C" => Wiring.codec v.forest v.U v.G
local notation "Q" => 2^h
local notation "Full" => ordinary v.forest.pack (Q) v.U v.G
local notation "Sub" => payload v.forest.pack (Q) v.U v.G
local notation "Num" => (Q)*(v.U*v.G)
local notation "A" => fixedChart v h
local notation "Pg" => Codec.word (Q)

def strip (page : Nat → Bool) (y : Private v.forest.X (Q) v.U v.G) : v.Strip :=
  fun i => (page i,if hi : i < Q then ⟨(C).put (y ⟨i,hi⟩),(C).bound _⟩ else 0)

theorem privateWidth : (Full).bits = (Q)*v.bits := Pack.width (C) (Q)

theorem atSlot (hp : 0<v.b) (high : Nat) (page : Nat → Bool)
    (y : Private v.forest.X (Q) v.U v.G) :
    physicalSlot v h high (strip v h page y) =
      (high*(Pg).size + ((Pg).rank page).val)*2^(Full).bits + (Full).put y := by
  have home := regs (width:=v.bits) (C) (Q) (v.exactNibble hp) y
    (unpackStrip v (strip v h page y)).2 (fun i => by simp only [unpackStrip,strip,dite_eq_left i.isLt])
  have size : (Codec.regs (Q) (Raw.width v.bits)).size = 2^(Full).bits := by
    rw [Codec.regs,Codec.bank_size,privateWidth]
    change (2^(4*Raw.width v.bits))^(Q) = _
    rw [v.exactNibble hp,←Nat.pow_mul,Nat.mul_comm v.bits]
  let r := Codec.regs (Q) (Raw.width v.bits)
  change high*((Pg).size*r.size) + (((Pg).rank page).val*r.size +
    (r.rank (unpackStrip v (strip v h page y)).2).val) = _
  unfold r
  rw [home,size,Nat.add_mul,Nat.add_assoc,Nat.mul_assoc]
  rfl

theorem room {g : Nat} (fit : trackBits v h ≤ g) : (Full).bits ≤ g := by
  rw [privateWidth]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ 1)) fit

def fixed (high : Nat) (page : Nat → Bool) (a : Other v.forest.X (Q) v.U v.G) :=
  (high*(Pg).size + ((Pg).rank page).val)*2^(Sub).bits + (Sub).put a

theorem reserved : (Sub).bits + (Num) = (Full).bits := by
  rw [← liveBits]
  exact same _ _ _ _

theorem fixedBound {g : Nat} (fit : trackBits v h ≤ g)
    (high : Nat) (hh : high < 2^(g-trackBits v h)) (page : Nat → Bool)
    (a : Other v.forest.X (Q) v.U v.G) :
    fixed v h high page a < 2^g / 2^(Num) := by
  have pg := Port.below hh ((Pg).rank page).isLt
  have z := Port.below pg ((Sub).bound a)
  have sum : g-trackBits v h + (Q) + (Sub).bits + (Num) = g := by
    have q := reserved v h
    rw [privateWidth] at q
    unfold trackBits at *
    rw [Nat.mul_add,Nat.mul_one] at fit ⊢
    omega
  have e : 2^g / 2^(Num) = (2^(g-trackBits v h)*(Pg).size)*2^(Sub).bits := by
    apply Nat.div_eq_of_eq_mul_left (Nat.two_pow_pos _)
    rw [Codec.word,Codec.bank_size]
    change 2^g = (2^(g-trackBits v h)*2^(Q))*2^(Sub).bits*2^(Num)
    rw [←Nat.pow_add,←Nat.pow_add,←Nat.pow_add,sum]
  rwa [e]

theorem fixedSlot {g : Nat} (fit : trackBits v h ≤ g) (hp : 0<v.b)
    (high : Nat) (page : Nat → Bool)
    (a : Other v.forest.X (Q) v.U v.G) (b : Controls (Q) v.U v.G) :
    (order v.forest.pack (Q) v.U v.G (room v h fit)).pack
      (fixed v h high page a * 2^(Num) + (bits (Q) v.U v.G).put b) =
    physicalSlot v h high (strip v h page (merge (Q) v.U v.G a b)) := by
  rw [atSlot v h hp,fixed,packed]

#print axioms atSlot
#print axioms fixedBound
#print axioms fixedSlot
end EntryClock.EarlyWalsh.Guards
end


section
namespace EntryClock.EarlyWalsh
open EntryClock.Instance.Copies.Serial Graph.Signed.Stationary.Grid.Wire
open Lean.Grind Instance.Copies PaperCompact
variable {K : Type} [CommRing K] (inv : Division K)
  (u : Nat) (large : 2^80 ≤ Rate.lg u)
  (place : Nat → Low → Order (Meter.g u)) (last : Low → Order (Meter.g u))
  (upper : Low → List (Step (Port.Box K (2*Meter.g u) (2^Meter.g u) (Meter.g u))))
local notation "P" => heightIndex u
local notation "G" => Meter.g u
local notation "B" => 2^(G)
local notation "R" => Meter.r (Rate.lg u) 10000
local notation "Box" => Port.Box K (2*(G)) (B) (G)
local notation "Call" => (fun b : (Box) => Port.Box.cost b 1 (Meter.cost 10000))
local notation "Spine" => guarded (merged inv u large place) (terminal inv u large last) (P)


def upperProgram := expand (Spine) upper
local notation "Prog" => upperProgram inv u large place last upper

theorem upperSelectors (page : ∀ l, live (upper l) = [l,l,l,l,l,l,l,l,l]) :
    (live (Prog)).Perm (List.replicate 81 (words (P))).flatten := by
  rw [upperProgram,expandLive _ _ _ page]
  exact (List.Perm.flatMap_right _ (guardLive _ _ _)).trans (clone9 _ _)

theorem upperBill (c : (Box) → Nat) (z : Nat) (b : ∀ l, bill c (upper l) = z) :
    bill c (Prog) = bill c (Spine) + (9*3^(P))*z := by
  have len := (guardLive (merged inv u large place) (terminal inv u large last) (P)).length_eq
  rw [copiesCount,wordCount] at len
  rw [upperProgram,expandBill _ _ _ _ b,len]

theorem upperCalls (page : ∀ l, bill (Call) (upper l) = 0) :
    bill (Call) (Prog) = (B) * Meter.early 10000 56 (G) (R) (P) := by
  have h := calls inv u large place last (fun _ => []) (fun _ => rfl)
  rw [program,script,expandBill _ _ _ 0 (fun _ => rfl),Nat.mul_zero,Nat.add_zero] at h
  rw [upperBill inv u large place last upper _ _ page,Nat.mul_zero,Nat.add_zero]
  exact h

theorem upperFees (page : ∀ l, bill Port.Box.fee (upper l) = 32*(B)) :
    bill Port.Box.fee (Prog) + 24*(B) = 336*3^(P)*(B) := by
  rw [upperBill inv u large place last upper _ _ page]
  have e (i : Nat) (_ : i ≤ P) (l : Low) (b : Bool) :
      (merged inv u large place i l b).fee = 4*(B) :=
    (layer_fee u large inv _ _ _ _).1
  have g (l : Low) (b : Bool) : (terminal inv u large last l b).fee = 4*(B) :=
    (layer_fee u large inv _ _ _ _).1
  have h := scriptBill (merged inv u large place) (terminal inv u large last) (fun _ => [])
    Port.Box.fee (fun _ => 4*(B)) (P) 0 e g (fun _ => rfl)
  rw [script,expandBill _ _ _ 0 (fun _ => rfl),Nat.mul_zero,Nat.add_zero] at h
  have q : (fun i : Nat => 3^i*(4*(B))) = (fun i => 4*(B)*3^i) := by
    funext i;exact Nat.mul_comm _ _
  rw [h,q,EntryClock.Instance.Copies.Serial.factor]
  have z := congrArg (· * (B)) (sums (P))
  grind

#print axioms upperSelectors
#print axioms upperCalls
#print axioms upperFees
end EntryClock.EarlyWalsh
end


section
namespace EntryClock.Wiring.Parallel
open Lean.Grind Lean.Grind.Semiring Graph Merge
variable {K H J : Type} [CommRing K] [DecidableEq H] {p : Phases K}

theorem updateWave (g : H → Column.Cell J K) (h : ∀ i, ByRows p (g i)) (hs : List H) :
    wave (fun i => update (Column.rowOp (g i) (h i))) hs.reverse =
      Column.rowOp (Column.runSeries g hs) (Column.runRows g h hs) := by
  apply Op.point
  rintro x ⟨u,d⟩
  have e := read_pass (fun i => Column.rowOp (g i) (h i)) hs.reverse (fun y n => x (y,n))
  rw [List.foldr_reverse] at e
  have eq : (fun i y => pass (fun i => Column.rowOp (g i) (h i)) i y) =
      (fun i y => Column.actOne g y i) := by
    funext i y z a
    simp only [pass,read,Column.actOne,Column.rowOp]
    split <;> rfl
  change _ = hs.foldl (fun y i => pass _ i y) _ at e
  simp only [show pass (fun i => Column.rowOp (g i) (h i)) = _ from eq] at e
  exact congrFun (congrFun e u) d

variable {m : Nat} (r : Forest K (2^m) (8*m+8) 8) (U G : Nat) (q : Phases K)
def guardParity (u : GuardVector r) := Column.parityBit (List.range' 0 G).reverse u
def restoredUppers := wave (fun a => output (guardFull r G q (ordinal m) a))
  (List.range' 0 U).reverse
def restoredPack : Local K (Addr r U G) where
  app x z := (restoredUppers r U G q).app (fun y => x (repack r U G y.1,y.2))
    (unpackAt r U G z.1,z.2)
  linear _ _ _ := (restoredUppers r U G q).linear _ _ _

local notation "C" => guardParity r G

theorem upperSeven :
    let A := upperFull r U G q (ordinal m)
    twist (ups r U (last C)) * A * twist (ups r U (fore C)) * A *
      twist (ups r U (back C)) * A * twist (ups r U (first C)) = restoredUppers r U G q := by
  have h : ∀ i, Good q (guardFull r G q (ordinal m) i) := upperOpRows r G q (ordinal m)
  have e := waveSeven (guardFull r G q (ordinal m)) (C) h (guardReverse r G q (ordinal m))
    (hs:=(List.range' 0 U).reverse) (List.pairwise_reverse.mpr ((List.nodup_range' 1).imp (fun a => Ne.symm a)))
  have a : wave (fun i => update (guardFull r G q (ordinal m) i)) (List.range' 0 U).reverse =
      upperFull r U G q (ordinal m) := updateWave _ (upperOpRows r G q (ordinal m)) _
  simp only [a] at e
  exact e

theorem packedSeven :
    let A := packOp r U G q
    twist (packedPull r U G (last C)) * A * twist (packedPull r U G (fore C)) * A *
      twist (packedPull r U G (back C)) * A * twist (packedPull r U G (first C)) =
        restoredPack r U G q := by
  apply Op.point
  intro x z
  let y : UpperVector r × Nat → K := fun u => x (repack r U G u.1,u.2)
  have eq : through r U G y = x := by
    funext v
    change x (Wiring.put r U G (get r U G v.1),v.2) = x v
    rw [put_get]
  have e := congrArg (fun a => through r U G (Op.app a y)) (upperSeven r U G q)
  simp only [Op.mul_apply,throughFull,throughPull r U G (f:=first C) (fun _ => rfl),
    throughPull r U G (f:=back C) (fun _ => rfl),throughPull r U G (f:=fore C) (fun _ => rfl),
    throughPull r U G (f:=last C) (fun _ => rfl),eq] at e
  exact congrFun e z

#print axioms updateWave
#print axioms upperSeven
#print axioms packedSeven
end EntryClock.Wiring.Parallel
end


section
namespace EntryClock.EarlyWalsh.Guards
open Lean.Grind Merge Graph.Signed Instance.Copies PaperCompact
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K]

theorem tensorCongr (c : K) (back : Bool) (n : Nat) (x y : Nat → K) (t : Nat)
    (h : ∀ j, j < 2^n → x j = y j) :
    tensor c back n x t = tensor c back n y t := by
  rw [tensorW,tensorW]
  refine congrArg _ (Window.sum_congr fun j hj => ?_)
  rw [h _ hj]

variable (v : Instance K) (h : Nat)
local notation "Q" => 2^h
local notation "Num" => (Q)*(v.U*v.G)
local notation "Bits" => bits (Q) v.U v.G

def guardOrder {g : Nat} (fit : trackBits v h ≤ g) :=
  order v.forest.pack (Q) v.U v.G (room v h fit)

def slot (high : Nat) (page : Nat → Bool) (a : Other v.forest.X (Q) v.U v.G)
    (b : Controls (Q) v.U v.G) :=
  physicalSlot v h high (strip v h page (merge (Q) v.U v.G a b))

theorem guardEval {g w : Nat} (k : Nat) (hp : 0<v.b)
    (admission : Admitted g w) (fit : trackBits v h ≤ g) (num : 2*w = Num)
    (half : K) (hh : half+half=1) (back : Bool) (x : Port.Bank K) (l d high : Nat)
    (hi : high < 2^(g-trackBits v h)) (page : Nat → Bool)
    (a : Other v.forest.X (Q) v.U v.G) (b : Controls (Q) v.U v.G) :
    (box admission (guardOrder v h fit) k (factor half back (2*w))).eval half x l d
      (slot v h high page a b) =
    tensor half back (Num)
      (fun j => x l d (slot v h high page a ((Bits).get j))) ((Bits).put b) := by
  have ht := (Bits).bound b
  rw [liveBits] at ht
  have hb := fixedBound v h fit high hi page a
  rw [←num] at hb ht
  have e := tensor_eval admission (guardOrder v h fit) k half hh back x l d
    (fixed v h high page a) ((Bits).put b) hb ht
  unfold guardOrder at e
  rw [Chirp.M,num,fixedSlot v h fit hp] at e
  rw [num]
  apply e.trans
  apply tensorCongr
  intro j hj
  have r : (Bits).put ((Bits).get j) = j := (Bits).right j (by rwa [liveBits])
  have s := fixedSlot v h fit hp high page a ((Bits).get j)
  rw [r] at s
  exact congrArg (x l d) s

theorem sizeEnd (m b : Nat) :
    Meter.size m b / 256^m = 2^(2*b) * 2^(56*m) := by
  apply Nat.div_eq_of_eq_mul_left (Nat.pow_pos (by decide))
  rw [gridExponent,show (256:Nat)=2^8 by decide,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add,
    show 2*b+56*m+8*m=2*b+64*m by omega]

variable (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u) (low : Low)
local notation "G0" => Meter.g u
local notation "P" => heightIndex u
local notation "B" => Rate.lg u
local notation "H" => Meter.height u (P) (B)
local notation "V" => actualInstance inv u large low
local notation "C" => bits (2^(H)) (Instance.U (V)) (Instance.G (V))

theorem enough : trackBits (V) (H) ≤ G0 :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0<4))
    (trackBudget (V) (dimensions u large).2.2.1 rfl)

def actualOrder : Order (G0) := guardOrder (V) (H) (enough inv u large low)

theorem actualCount : 2*width u (P) = 2^(H)*((V).U*(V).G) := by
  rw [(actual u large _ (Nat.le_refl (P))).2,count,sizeEnd]
  rfl




theorem actualGuard (back : Bool) (x : Port.Bank K) (l d high : Nat)
    (hi : high < 2^((G0)-trackBits (V) (H))) (page : Nat → Bool)
    (a : Other (V).forest.X (2^(H)) (V).U (V).G)
    (b : Controls (2^(H)) (V).U (V).G) :
    (terminal inv u large (actualOrder inv u large) low back).eval (inv.inv 1) x l d
      (slot (V) (H) high page a b) =
    tensor (inv.inv 1) back (2^(H)*((V).U*(V).G))
      (fun j => x l d (slot (V) (H) high page a ((C).get j))) ((C).put b) :=
  guardEval (V) (H) _ (dimensions u large).1 (actual u large _ (Nat.le_refl (P))).1
    (enough inv u large low) (actualCount inv u large low) _ (halfLaw inv) back x l d high hi page a b

#print axioms guardEval
#print axioms actualOrder
#print axioms actualGuard
end EntryClock.EarlyWalsh.Guards
end


section
namespace EntryClock.Wiring.Parallel
open Lean.Grind Lean.Grind.Semiring Graph Merge
variable {K H J : Type} [CommRing K] [DecidableEq H] {p : Phases K}

theorem output_app (g : Local K J) (x : (Bool × J) × Nat → K) (z : (Bool × J) × Nat) :
    (output g).app x z = g.app (fun w => x ((z.1.1,w.1),w.2)) (z.1.2,z.2) := by
  cases h : z.1.1 <;> simp [output,regroup,Bit.duplicate,Bit.pair,h,add_zero] <;> grind

theorem Good.output {g : Local K J} (h : Good p g) : Good p (Parallel.output g) := by
  intro z
  unfold read
  simp only [output_app]
  exact (h z.2).bind (fun x j => x (z.1,j)) (fun _ => .get _)

theorem output_mul (g h : Local K J) : output (g*h) = output g * output h := by
  apply Op.point
  intro x y
  simp only [Op.mul_apply,output_app]

def keepPage (f : J → Bool × J) (z : Bool × J) : Bool × Bool × J :=
  ((f z.2).1,z.1,(f z.2).2)

theorem output_twist (f : J → Bool × J) : output (twist (K:=K) f) = twist (keepPage f) := by
  apply Op.point
  intro x y
  rw [output_app]
  rfl

theorem liftSeven (g t : H → Local K J) (a b c d : J → Bool × J)
    (good : ∀ i, Good p (g i))
    (single : ∀ i, twist d * g i * twist c * g i * twist b * g i * twist a = t i)
    {hs : List H} (nd : hs.Nodup) (x : Data (H → Bool × J) K) :
    let u := hs.foldr (restored g)
    applySign (together hs (keepPage d)) (u (applySign (together hs (keepPage c))
      (u (applySign (together hs (keepPage b)) (u (applySign (together hs (keepPage a)) x)))))) =
        hs.foldr (restored t) x := by
  have h (i : H) : twist (keepPage d) * output (g i) * twist (keepPage c) * output (g i) *
      twist (keepPage b) * output (g i) * twist (keepPage a) = output (t i) := by
    rw [← single i]
    simp only [output_mul,output_twist]
  have u : Realizes p hs (fun i => output (g i)) (wave (fun i => output (g i)) hs) :=
    ⟨fun i => (good i).output,rfl⟩
  have r := (realizedSign p hs (keepPage d)).mul u nd
  have s := (r.mul (realizedSign p hs (keepPage c)) nd).mul u nd
  have z := (s.mul (realizedSign p hs (keepPage b)) nd).mul u nd
  have e := (z.mul (realizedSign p hs (keepPage a)) nd).eq
  simp only [h] at e
  have eq := congrArg (fun a => read a x) e.symm
  simp only [read_mul,read_restored] at eq
  exact eq

#print axioms Good.output
#print axioms liftSeven
end EntryClock.Wiring.Parallel
end


section
open Lean.Grind Merge EntryClock
namespace EntryClock.EarlyWalsh
structure Focus {X : Type} (p : Pack X) (n : Nat) where
  Y : Type
  Z : Type
  controls : Pack Z
  other : Pack Y
  cut : X → Y × Z
  fuse : Y × Z → X
  left : ∀ x, fuse (cut x) = x
  right : ∀ y, cut (fuse y) = y
  bits : other.bits + controls.bits = p.bits
  size : controls.bits = n

namespace Focus
variable {X : Type} {p : Pack X} {n : Nat} (s : Focus p n)

def top (q : Pack X) : Focus (Pack.bit.pair q) 1 where
  Y := X
  Z := Bool
  controls := Pack.bit
  other := q
  cut := Prod.swap
  fuse := Prod.swap
  left _ := rfl
  right _ := rfl
  bits := Nat.add_comm _ _
  size := rfl

def skip (s : Focus p n) : Focus (Pack.bit.pair p) n where
  Y := Bool × s.Y
  Z := s.Z
  controls := s.controls
  other := Pack.bit.pair s.other
  cut x := ((x.1,(s.cut x.2).1),(s.cut x.2).2)
  fuse y := (y.1.1,s.fuse (y.1.2,y.2))
  left x := by simp only [s.left]
  right y := by simp only [s.right]
  bits := by simp only [Pack.pair,Nat.add_assoc,s.bits]
  size := s.size

def twin (s : Focus p n) : Focus p.double (2*n) where
  Y := s.Y × s.Y
  Z := s.Z × s.Z
  controls := s.controls.double
  other := s.other.double
  cut x := (((s.cut x.1).1,(s.cut x.2).1),((s.cut x.1).2,(s.cut x.2).2))
  fuse y := (s.fuse (y.1.1,y.2.1),s.fuse (y.1.2,y.2.2))
  left x := by simp only [s.left]
  right y := by simp only [s.right]
  bits := by simp only [Pack.double];have := s.bits;omega
  size := by simp only [Pack.double,s.size,Nat.two_mul]

def many (s : Focus p n) (k : Nat) : Focus (p.vector k) (k*n) where
  Y := Fin k → s.Y
  Z := Fin k → s.Z
  controls := s.controls.vector k
  other := s.other.vector k
  cut x := (fun i => (s.cut (x i)).1,fun i => (s.cut (x i)).2)
  fuse y := fun i => s.fuse (y.1 i,y.2 i)
  left x := by simp only [s.left]
  right y := by simp only [s.right]
  bits := by rw [Pack.width,Pack.width,Pack.width,←Nat.mul_add,s.bits]
  size := by rw [Pack.width,s.size]

def chart (s : Focus p n) : Pack X where
  bits := p.bits
  put x := (s.other.pair s.controls).put (s.cut x)
  get i := s.fuse ((s.other.pair s.controls).get i)
  left x := by rw [Pack.left,s.left]
  right i h := by
    rw [s.right]
    exact Pack.right _ i (by change i < 2^(s.other.bits+s.controls.bits);rwa [s.bits])
  bound x := by
    rw [←s.bits]
    exact Pack.bound _ _

def order {g : Nat} (s : Focus p n) (h : p.bits ≤ g) : Order g := rechart s.chart p rfl h

theorem packed {g : Nat} (s : Focus p n) (h : p.bits ≤ g)
    (i : Nat) (a : s.Y) (b : s.Z) :
    (s.order h).pack ((i*2^s.other.bits+s.other.put a)*2^n+s.controls.put b) =
    i*2^p.bits + p.put (s.fuse (a,b)) := by
  rw [←congrArg (fun t => (2:Nat)^t) s.size,Nat.add_mul,Nat.mul_assoc,←Nat.pow_add,s.bits,Nat.add_assoc]
  have e : s.other.put a*2^s.controls.bits+s.controls.put b = s.chart.put (s.fuse (a,b)) := by
    simp only [chart,s.right,Pack.pair]
  rw [e]
  change exchange s.chart p (i*2^s.chart.bits+s.chart.put (s.fuse (a,b))) = _
  rw [exchange,Port.div_at _ (Pack.bound _ _),Port.mod_at _ (Pack.bound _ _),Pack.left]

#print axioms packed
end Focus
end EntryClock.EarlyWalsh
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind PhaseClock PaperCompact PaperCutoff PaperCompact.Cross Graph Wiring.Parallel
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) {g w : Nat} (fit : w ≤ g)

def four (a b c d : v.Strip → Bool × v.Strip) (u : Data v.Strip K → Data v.Strip K)
    (x : Data v.Strip K) :=
  applySign d (u (applySign c (u (applySign b (u (applySign a x))))))

def pageTriple (hs : List Nat) :=
  let c := privateSign v
  four v (together hs (first c)) (together hs (back c))
    (together hs (fore c)) (together hs (last c)) (hs.foldr (homeStep v fit))

theorem pageTriple_eq (hs : List Nat) (nd : hs.Nodup) :
    pageTriple v fit hs = hs.foldr (Wiring.Parallel.restored (packedHome v fit)) :=
  funext (pageStrip v fit hs nd)

def guardHome (k : Nat) : Local K (Fin (2^v.bits)) :=
  restoredPack v.forest v.U v.G (packedHomePhases v fit k)

def upperMap (hs : List Nat) (f : UpperPull v.forest) : v.Strip → Bool × v.Strip :=
  together hs (keepPage (packedPull v.forest v.U v.G f))

def pageNine (hs : List Nat) :=
  let c := guardParity v.forest v.G
  four v (upperMap v hs (first c)) (upperMap v hs (back c))
    (upperMap v hs (fore c)) (upperMap v hs (last c)) (pageTriple v fit hs)



theorem upperStrip (hs : List Nat) (nd : hs.Nodup) (x : Data v.Strip K) :
    pageNine v fit hs x = hs.foldr (Wiring.Parallel.restored (guardHome v fit)) x := by
  unfold pageNine
  rw [pageTriple_eq v fit hs nd]
  let c := guardParity v.forest v.G
  let f := packedPull v.forest v.U v.G
  exact liftSeven (packedHome v fit) (guardHome v fit)
    (f (first c)) (f (back c)) (f (fore c)) (f (last c))
    (packedHomeRows v fit)
    (fun k => packedSeven v.forest v.U v.G (packedHomePhases v fit k)) nd x

#print axioms pageTriple_eq
#print axioms upperStrip
end EntryClock.Instance.Copies
end


section
namespace EntryClock.EarlyWalsh.Focus
open Lean.Grind Merge
variable {K : Type} [CommRing K] {a : K} (e : a+a=1) (low : Nat → Bool)

def transport {t s t' s' n : Nat} (et : t=t') (es : s=s')
    (r : Forest K t' s' 8) (h : Forest K t s 8 = Forest K t' s' 8)
    (f : Focus r.pack n) : Focus (h.mpr r).pack n := by
  subst t;subst s
  exact f

def down {t s k n : Nat} (r : Forest K t s (k+1)) (f : Focus r.pack n) :
    Focus r.double.pack (2*n) := f.twin

def wrap {t s n : Nat} (r : Forest K t s 0) (b : Bool) (f : Focus r.pack n) :
    Focus (r.branch e b).pack n := f.skip

def head {t s : Nat} (r : Forest K t s 0) (b : Bool) :
    Focus (r.branch e b).pack 1 := top r.pack

def branchFocus {t s n : Nat} (r : Forest K t s 8) (b : Bool) (f : Focus r.pack n) :
    Focus (r.double.double.double.double.double.double.double.double.branch e b).pack (256*n) := by
  have z1 := down r f
  have z2 := down r.double z1
  have z3 := down r.double.double z2
  have z4 := down r.double.double.double z3
  have z5 := down r.double.double.double.double z4
  have z6 := down r.double.double.double.double.double z5
  have z7 := down r.double.double.double.double.double.double z6
  have z8 := down r.double.double.double.double.double.double.double z7
  rw [show 256*n = 2*(2*(2*(2*(2*(2*(2*(2*n))))))) by omega]
  exact wrap e _ b z8

def parent (i : Nat) (pos : 0<i) :
    (p : Nat) → i≤p → Focus (Forest.tree e low p).pack (256^(p-i))
  | 0, h => by omega
  | p+1, hi => by
    rw [Forest.tree]
    apply transport (Nat.pow_succ 2 p) rfl
    apply transport (Nat.mul_comm (2^p) 2) rfl
    apply transport rfl (congrArg (· + 8) (Nat.mul_succ 8 p))
    by_cases h : i=p+1
    · rw [h,Nat.sub_self,Nat.pow_zero]
      exact head e _ _
    · rw [show p+1-i=p-i+1 by omega,Nat.pow_succ']
      exact branchFocus e _ _ (parent i pos p (by omega))

def sites (i p : Nat) (pos : 0<i) (hi : i≤p) (q u r : Nat) :
    Focus ((Wiring.codec (Forest.tree e low p) u r).vector q) (q*(u*(r*256^(p-i)))) :=
  ((((parent e low i pos p hi).skip.many r).skip.many u).many q)

#print axioms parent
#print axioms sites
end EntryClock.EarlyWalsh.Focus
end


section
namespace EntryClock.Instance.Copies.Track
open Lean.Grind Wiring.Parallel
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (h g : Nat) (hp : 0<v.b)
    (room : trackBits v h ≤ g) (low : Nat → Bool)
local notation "Stage" => Sum (Port.Box K (2*g) (2^g) g) (Nat → Bool)
local notation "C" => privateSign v

def pageBlock : List (Stage) :=
  block v h g hp room (first (C)) (back (C)) (fore (C)) (last (C)) [.inr low]

local notation "P" => pageBlock v h g hp room low
local notation "D" => guardParity v.forest v.G
local notation "Pull" => (fun f => keepPage (packedPull v.forest v.U v.G f))

def upperBlock : List (Stage) :=
  block v h g hp room ((Pull) (first (D))) ((Pull) (back (D)))
    ((Pull) (fore (D))) ((Pull) (last (D))) (P)

local notation "U" => upperBlock v h g hp room low

theorem pageTags : (P).filterMap Sum.getRight? = [low,low,low] := rfl
theorem upperTags : (U).filterMap Sum.getRight? = List.replicate 9 low := rfl

theorem pagePrice (j : Nat) (rate : Nat → Nat) :
    (((P).filterMap Sum.getLeft?).map Port.Box.fee).sum = 8*2^g ∧
    (((P).filterMap Sum.getLeft?).map (fun y => y.cost j rate)).sum = 0 := by
  unfold pageBlock
  rw [(blockBills _ _ _ _ _ _ _ _ _ _ j rate).1,(blockBills _ _ _ _ _ _ _ _ _ _ j rate).2]
  simp only [List.filterMap_cons,List.filterMap_nil,Sum.getLeft?,List.map_nil,List.sum_nil,
    Nat.mul_zero,Nat.add_zero,and_self]

theorem upperPrice (j : Nat) (rate : Nat → Nat) :
    (((U).filterMap Sum.getLeft?).map Port.Box.fee).sum = 32*2^g ∧
    (((U).filterMap Sum.getLeft?).map (fun y => y.cost j rate)).sum = 0 := by
  unfold upperBlock
  rw [(blockBills _ _ _ _ _ _ _ _ _ _ j rate).1,(blockBills _ _ _ _ _ _ _ _ _ _ j rate).2]
  rw [(pagePrice _ _ _ _ _ _ j rate).1,(pagePrice _ _ _ _ _ _ j rate).2]
  omega

variable {w : Nat} (fit : w ≤ g) (t : K) (live : (Nat → Bool) → Port.Bank K → Port.Bank K)
local notation "Hs" => List.range' 0 (2^h)
local notation "Run" => (fun y s => Sum.elim (fun q : Port.Box K (2*g) (2^g) g => Port.Box.eval q t) live s y)
variable (ev : ∀ x, live low (display v h x) =
    display v h (along v (fun z => (List.range' 0 (2^h)).foldr (homeStep v fit) z) x))
include ev in
theorem pageAction (x : Sections v) :
    (P).foldl (Run) (display v h x) = display v h (along v (pageTriple v fit (Hs)) x) :=
  blockEval v h g hp room (first (C)) (back (C)) (fore (C)) (last (C)) [.inr low]
    t live ((Hs).foldr (homeStep v fit)) ev x

include ev in
theorem upperAction (x : Sections v) :
    (U).foldl (Run) (display v h x) = display v h (along v (pageNine v fit (Hs)) x) :=
  blockEval v h g hp room ((Pull) (first (D))) ((Pull) (back (D)))
    ((Pull) (fore (D))) ((Pull) (last (D))) (P) t live (pageTriple v fit (Hs))
    (pageAction v h g hp room low fit t live ev) x

#print axioms upperAction
#print axioms upperPrice
#print axioms upperTags
end EntryClock.Instance.Copies.Track
end


section
namespace EntryClock.Wiring.Parallel
open Lean.Grind Lean.Grind.Semiring Graph Merge
variable {K J H : Type} [CommRing K] [DecidableEq H] {p : Phases K}

theorem goodOne (p : Phases K) : Good p (1 : Local K J) := by
  intro j
  unfold read; simp only [Op.one_apply]
  exact .get _

theorem Good.mount {f : Local K J} (h : Good p f) (i : H) : Good p (Parallel.mount i f) :=
  fun u => (h (u i)).bind (fun x z => x (put u i z)) (fun _ => .get _)

theorem goodWave {f : H → Local K J} (h : ∀ i, Good p (f i)) (hs : List H) :
    Good p (wave f hs) := by
  induction hs with
  | nil => rw [wave]; exact goodOne _
  | cons i hs ih => rw [wave]; exact ((h i).mount i).mul ih

def allSame (hs : List H) (a : Local K J) := wave (fun _ => a) hs

def sandwich (a b c d u : Local K J) := d * u * c * u * b * u * a

structure Shape (p : Phases K) (a b c d : Local K J) : Prop where
  A : Good p a
  B : Good p b
  C : Good p c
  D : Good p d

variable {a b c d : Local K J}

theorem Shape.many (h : Shape p a b c d) (hs : List H) :
    Shape p (allSame hs a) (allSame hs b) (allSame hs c) (allSame hs d) :=
  ⟨goodWave (fun _ => h.A) hs,goodWave (fun _ => h.B) hs,
   goodWave (fun _ => h.C) hs,goodWave (fun _ => h.D) hs⟩

theorem Shape.out (h : Shape p a b c d) :
    Shape p (output a) (output b) (output c) (output d) :=
  ⟨h.A.output,h.B.output,h.C.output,h.D.output⟩

theorem waveSandwich (h : Shape p a b c d) {f g : H → Local K J}
    (hf : ∀ i, Good p (f i)) (eq : ∀ i, sandwich a b c d (f i) = g i)
    {hs : List H} (nd : hs.Nodup) :
    sandwich (allSame hs a) (allSame hs b) (allSame hs c) (allSame hs d) (wave f hs) =
      wave g hs := by
  have u : Realizes p hs f (wave f hs) := ⟨hf,rfl⟩
  have k (v : Local K J) (hv : Good p v) :
      Realizes p hs (fun _ => v) (allSame hs v) := ⟨fun _ => hv,rfl⟩
  have i := (k d h.D).mul u nd
  have j := (i.mul (k c h.C) nd).mul u nd
  have z := (j.mul (k b h.B) nd).mul u nd
  have e := (z.mul (k a h.A) nd).eq
  unfold sandwich at eq
  simp only [eq] at e
  exact e.symm

theorem outputSandwich {f g : Local K J} (e : sandwich a b c d f = g) :
    sandwich (output a) (output b) (output c) (output d) (output f) = output g := by
  rw [← e]
  simp only [sandwich,output_mul]

#print axioms waveSandwich
#print axioms outputSandwich
end EntryClock.Wiring.Parallel
end


section
namespace EntryClock.EarlyWalsh.Focus
open Lean.Grind Merge Instance.Copies PaperCompact
set_option synthInstance.maxSize 512

theorem sizeAt (m b i : Nat) (le : i ≤ m) :
    Meter.size m b / 256^i = 2^(2*b)*(2^(56*m)*256^(m-i)) := by
  apply Nat.div_eq_of_eq_mul_left (Nat.pow_pos (by decide))
  have q := Nat.div_mul_cancel (show 256^m ∣ Meter.size m b from by
    rw [gridExponent,show (256:Nat)=2^8 by decide,←Nat.pow_mul]
    exact Nat.pow_dvd_pow 2 (by omega))
  rw [Guards.sizeEnd] at q
  rw [←q,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel le]

variable {K : Type} [CommRing K]
  (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u) (low : Low)
local notation "G0" => Meter.g u
local notation "P" => heightIndex u
local notation "B" => Rate.lg u
local notation "H" => Meter.height u (P) (B)
local notation "V" => actualInstance inv u large low
local notation "Full" => Guards.ordinary (Forest.pack (Instance.forest (V))) (2^(H)) (Instance.U (V)) (Instance.G (V))

def actualSites (i : Nat) (pos : 0<i) (hi : i≤P) :
    Focus (Full) ((2^(H))*((V).U*((V).G*256^((P)-i)))) :=
  sites (halfLaw inv) low i (P) pos hi (2^(H)) (V).U (V).G

def actualOrder (i : Nat) (l : Low) : Order (G0) :=
  if h : 0<i ∧ i≤P then
    (actualSites inv u large l i h.1 h.2).order
      (Guards.room _ _ (Guards.enough inv u large l))
  else natural (G0)

theorem actualCount (i : Nat) (hi : i≤P) :
    2*width u i = 2^(H)*((V).U*((V).G*256^((P)-i))) := by
  rw [(actual u large _ hi).2,count,sizeAt _ _ _ hi]
  rfl

#print axioms actualOrder
#print axioms actualCount
end EntryClock.EarlyWalsh.Focus
end


section
namespace EntryClock.Instance.Copies.Track
open Lean.Grind PhaseClock PaperCompact Graph.Signed Wiring.Parallel
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
variable {K : Type} [CommRing K] (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u) (low : Nat → Bool)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "G" => Meter.g u
local notation "D" => dimensions u large
local notation "Pos" => And.left (D)
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))
local notation "H" => Meter.height u (M) (B)
local notation "Room" => And.left (Meter.homeRoom (Base) (Fit) (eq:=rfl) (Nat.le_refl (H)))
local notation "V" => actualInstance inv u large low
local notation "Hs" => List.range' 0 (2^(H))
local notation "Cost" => Meter.cost 10000
local notation "Stage" => Sum (Port.Box K (2*(G)) (2^(G)) (G)) (Nat → Bool)
local notation "Run" => (fun y s => Serial.execute inv u large s y)

theorem enough : trackBits (V) (H) ≤ (G) :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0<4)) (trackBudget (V) (Fit) rfl)

local notation "Cap" => enough inv u large low

def pageScript : List (Stage) := pageBlock (V) (H) (G) (Pos) (Cap) low
local notation "P" => pageScript inv u large low

theorem pageSelectors : (P).filterMap Sum.getRight? = List.replicate 3 low :=
  pageTags (V) (H) (G) (Pos) (Cap) low

theorem pageBills :
    (((P).filterMap Sum.getLeft?).map Port.Box.fee).sum = 8*2^(G) ∧
    (((P).filterMap Sum.getLeft?).map (fun y => y.cost 1 (Cost))).sum = 0 :=
  pagePrice (V) (H) (G) (Pos) (Cap) low 1 (Cost)

theorem pageDisplay (x : Sections (V)) :
    (P).foldl (Run) (display (V) (H) x) = display (V) (H)
      (along (V) ((Hs).foldr (Wiring.Parallel.restored (packedHome (V) (Room)))) x) := by
  have a := pageAction (V) (H) (G) (Pos) (Cap) low (Room) (inv.inv 1)
    (idealBranch inv u large) (liveDisplay inv u large low) x
  have eq : pageTriple (V) (Room) (Hs) =
      (Hs).foldr (Wiring.Parallel.restored (packedHome (V) (Room))) :=
    pageTriple_eq (V) (Room) (Hs) (List.nodup_range' 1)
  rw [eq] at a
  exact a

def upperScript : List (Stage) := upperBlock (V) (H) (G) (Pos) (Cap) low
local notation "U" => upperScript inv u large low

theorem upperSelectors : (U).filterMap Sum.getRight? = List.replicate 9 low :=
  upperTags (V) (H) (G) (Pos) (Cap) low

theorem upperBills :
    (((U).filterMap Sum.getLeft?).map Port.Box.fee).sum = 32*2^(G) ∧
    (((U).filterMap Sum.getLeft?).map (fun y => y.cost 1 (Cost))).sum = 0 :=
  upperPrice (V) (H) (G) (Pos) (Cap) low 1 (Cost)

theorem upperDisplay (x : Sections (V)) :
    (U).foldl (Run) (display (V) (H) x) = display (V) (H)
      (along (V) ((Hs).foldr (Wiring.Parallel.restored (guardHome (V) (Room)))) x) := by
  have a := upperAction (V) (H) (G) (Pos) (Cap) low (Room) (inv.inv 1)
    (idealBranch inv u large) (liveDisplay inv u large low) x
  have eq : pageNine (V) (Room) (Hs) =
      (Hs).foldr (Wiring.Parallel.restored (guardHome (V) (Room))) :=
    funext (upperStrip (V) (Room) (Hs) (List.nodup_range' 1))
  rw [eq] at a
  exact a

#print axioms pageDisplay
#print axioms upperDisplay
#print axioms upperBills
end EntryClock.Instance.Copies.Track
end


section
namespace EntryClock.Wiring.Parallel
open Lean.Grind Lean.Grind.Semiring Graph Merge
variable {K J : Type} [CommRing K] {p : Phases K}

theorem goodZero (p : Phases K) : Good p (0 : Local K J) := by
  intro j
  unfold read
  simp only [Op.zero_apply]
  exact .zero
theorem Good.add {a b : Local K J} (ha : Good p a) (hb : Good p b) : Good p (a+b) :=
  fun j => .plus (ha j) (hb j)
theorem Good.neg {a : Local K J} (ha : Good p a) : Good p (-a) := by
  intro j
  unfold read
  simpa only [read,Op.neg_apply,Ring.neg_mul,one_mul] using Piece.scale (-1) (ha j)
theorem goodScalar (p : Phases K) (k : K) : Good p (Op.scalar k : Local K J) := by
  intro j
  unfold read
  simp only [Op.scalar_apply]
  exact .scale k (.get j)

theorem pairRows {a b c d : Local K J} (ha : Good p a) (hb : Good p b) (hc : Good p c)
    (hd : Good p d) : Good p (regroup (Bit.pair a b c d)) := by
  rintro ⟨i,j⟩
  unfold read
  simp only [regroup,Bit.pair]
  have h {f : Local K J} (hf : Good p f) (u : Bool) :=
    (hf j).bind (fun x : Data (Bool × J) K => fun z => x (u,z)) (fun _ => .get _)
  cases i
  · exact .plus (h ha false) (h hb true)
  · exact .plus (h hc false) (h hd true)

theorem goodControl {a : Local K J} (ha : Good p a) : Good p (regroup (Bit.control a)) :=
  pairRows (goodOne _) (goodZero _) (goodZero _) ha

theorem goodDiag (p : Phases K) (c : J → Bool) : Good p (revSign K c) :=
  goodTwist p (fun j => (c j,j))

theorem goodFloor (p : Phases K) :
    Good p (regroup (sign Prod.fst : Bit.Row K (J × Nat))) :=
  goodTwist p (fun z : Bool × J => (z.1,z))

def midBack (h : K) (c : J → Bool) :=
  regroup (Bit.guardBack (revSign K c) h * sign Prod.fst)
def midFore (K : Type) [CommRing K] (c : J → Bool) :=
  regroup (Bit.switch * Bit.guardForward (revSign K c))

theorem guardShape (p : Phases K) (h : K) (c : J → Bool) :
    Shape p (twist (first c)) (midBack h c) (midFore K c) (twist (last c)) := by
  refine ⟨goodTwist _ _,?_,?_,goodTwist _ _⟩
  · simp only [midBack,Bit.guardBack,regroupMul]
    have q := goodScalar (J:=J) p h
    exact (((((goodDiag p c).output.mul (goodControl q.neg)).mul
      (pairRows q q q q.neg)).mul (goodFloor p)).mul (goodFloor p))
  · simp only [midFore,Bit.guardForward,regroupMul]
    have one := goodOne (J:=J) p
    have zero := goodZero (J:=J) p
    exact (pairRows zero one one zero).mul
      ((((goodFloor p).mul (pairRows one one one one.neg)).mul
        (goodControl (one.add one).neg)).mul (goodDiag p c).output)

variable {m : Nat} (r : Forest K (2^m) (8*m+8) 8) (q : Phases K) {h : K}
def endGuard (i : Nat) := output (1 + q.onData r i r.a)

theorem guardSingle (hh : h+h=1) (i : Nat) :
    sandwich (twist (first r.p)) (midBack h r.p) (midFore K r.p) (twist (last r.p))
      (update (q.onData r i r.a)) = endGuard r q i := by
  rw [← first_eq,← last_eq]
  unfold sandwich midBack midFore endGuard update output
  simp only [← regroupMul]
  rw [← Phases.guardRestore q r i hh]
  simp only [Bit.guardList,Phases.guardBody,revSign,mul_assoc]

#print axioms guardShape
#print axioms guardSingle
end EntryClock.Wiring.Parallel
end


section
namespace EntryClock.EarlyWalsh.Focus
open Lean.Grind Merge Instance.Copies PaperCompact
set_option synthInstance.maxSize 512
variable {K X : Type} [CommRing K] {g w n : Nat} {p : Pack X}

def rank (s : Focus p n) (high : Nat) (a : s.Y) (b : s.Z) :=
  high * 2^p.bits + p.put (s.fuse (a,b))

theorem atRank (s : Focus p n) (fit : p.bits ≤ g)
    (admission : Admitted g w) (num : 2*w=n)
    (half : K) (hh : half+half=1) (back : Bool) (x : Port.Bank K) (k l d high : Nat)
    (hi : high < 2^(g-p.bits)) (a : s.Y) (b : s.Z) :
    (box admission (s.order fit) k (factor half back (2*w))).eval half x l d
      (s.rank high a b) =
    tensor half back n
      (fun j => x l d (s.rank high a (s.controls.get j))) (s.controls.put b) := by
  have ht := s.controls.bound b
  rw [s.size,←congrArg (fun t => (2:Nat)^t) num] at ht
  have bound : 2^g/2^n = 2^(g-p.bits)*2^s.other.bits := by
    apply Nat.div_eq_of_eq_mul_left (Nat.two_pow_pos _)
    have eq := s.bits
    rw [s.size] at eq
    rw [←Nat.pow_add,←Nat.pow_add,Nat.add_assoc,eq,Nat.sub_add_cancel fit]
  have hb := Port.below hi (s.other.bound a)
  rw [←bound,←congrArg (fun t => (2:Nat)^t) num] at hb
  have e := tensor_eval admission (s.order fit) k half hh back x l d _ _ hb ht
  rw [Chirp.M,num,s.packed fit] at e
  rw [num]
  apply e.trans
  apply Guards.tensorCongr
  intro j hj
  have r := s.packed fit high a (s.controls.get j)
  rw [s.controls.right _ (by rwa [s.size])] at r
  exact congrArg (x l d) r

variable (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u) (low : Low)
  (i : Nat) (pos : 0<i) (hi : i ≤ heightIndex u)
local notation "G0" => Meter.g u
local notation "P" => heightIndex u
local notation "B" => Rate.lg u
local notation "H" => Meter.height u (P) (B)
local notation "V" => actualInstance inv u large low
local notation "S" => actualSites inv u large low i pos hi
local notation "D" => Guards.ordinary (Forest.pack (Instance.forest (V))) (2^(H)) (Instance.U (V)) (Instance.G (V))



theorem actualMerge (back : Bool) (x : Port.Bank K) (l d high : Nat)
    (bound : high < 2^((G0)-(D).bits)) (a : (S).Y) (b : (S).Z) :
    (merged inv u large (actualOrder inv u large) i low back).eval (inv.inv 1) x l d
      ((S).rank high a b) =
    tensor (inv.inv 1) back (2^(H)*((V).U*((V).G*256^((P)-i))))
      (fun j => x l d ((S).rank high a ((S).controls.get j))) ((S).controls.put b) := by
  have e := atRank (S) (Guards.room _ _ (Guards.enough inv u large low))
    (actual u large i hi).1 (actualCount inv u large low i hi)
    _ (halfLaw inv) back x (2*(G0)) l d high bound a b
  unfold merged
  have r (j : Nat) (hj : j ≤ P) (eq : j=i) :
      layer u large inv j hj (actualOrder inv u large i low) back =
      layer u large inv i hi ((S).order (Guards.room _ _ (Guards.enough inv u large low))) back := by
    subst j
    rw [actualOrder,dite_eq_left (show 0<i ∧ i≤P from ⟨pos,hi⟩)]
  rw [r _ _ (Nat.min_eq_left hi)]
  exact e

#print axioms atRank
#print axioms actualMerge
end EntryClock.EarlyWalsh.Focus
end


section
namespace EntryClock.Instance.Copies.Track
open Lean.Grind PhaseClock PaperCompact Graph.Signed Wiring.Parallel
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
variable {K : Type} [CommRing K] (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u) (low : Nat → Bool)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "G" => Meter.g u
local notation "D" => dimensions u large
local notation "Pos" => And.left (D)
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))
local notation "H" => Meter.height u (M) (B)
local notation "Room" => And.left (Meter.homeRoom (Base) (Fit) (eq:=rfl) (Nat.le_refl (H)))
local notation "V" => actualInstance inv u large low
local notation "Hs" => List.range' 0 (2^(H))
local notation "Cost" => Meter.cost 10000
local notation "Stage" => Sum (Port.Box K (2*(G)) (2^(G)) (G)) (Nat → Bool)
local notation "Run" => (fun y s => Serial.execute inv u large s y)



theorem payRepeated (xs : List (Stage)) (n a : Nat)
    (tags : xs.filterMap Sum.getRight? = List.replicate n low)
    (bills : ((xs.filterMap Sum.getLeft?).map Port.Box.fee).sum = a*2^(G) ∧
      ((xs.filterMap Sum.getLeft?).map (fun y => y.cost 1 (Cost))).sum = 0)
    (f : Transform (V)) (act : ∀ x, xs.foldl (Run) (display (V) (H) x) =
      display (V) (H) (along (V) f x)) :
    Serial.Implements (2*(G)) (2^(G)) (G) (inv.inv 1) 1 (Cost) id
      (fun src => display (V) (H) (along (V) f (extend (V) (H) src)))
      (a*2^(G) + n*Serial.costScan u large low) (n*Serial.costChild u large low) := by
  obtain ⟨b,e,s,t⟩ := Serial.buildScript inv u large xs
  refine ⟨b,?_,?_,?_⟩
  · intro src
    have eq := act (extend (V) (H) src)
    rw [displayExtend (V) (H) (Pos) src] at eq
    intro l d k hd hk
    exact (e src l d k hd hk).trans (congrFun (congrFun (congrFun eq l) d) k)
  · rw [Serial.separate,bills.1,tags,List.map_replicate,List.sum_replicate_nat] at s
    exact s
  · rw [Serial.separate,bills.2,Nat.zero_add,tags,List.map_replicate,List.sum_replicate_nat] at t
    exact t

theorem paidPage :
    Serial.Implements (2*(G)) (2^(G)) (G) (inv.inv 1) 1 (Cost) id
      (fun src => display (V) (H) (along (V)
        ((Hs).foldr (Wiring.Parallel.restored (packedHome (V) (Room))))
        (extend (V) (H) src)))
      (8*2^(G) + 3*Serial.costScan u large low) (3*Serial.costChild u large low) :=
  payRepeated inv u large low (pageScript inv u large low) 3 8 (pageSelectors inv u large low)
    (pageBills inv u large low) _ (pageDisplay inv u large low)

theorem paidUpper :
    Serial.Implements (2*(G)) (2^(G)) (G) (inv.inv 1) 1 (Cost) id
      (fun src => display (V) (H) (along (V)
        ((Hs).foldr (Wiring.Parallel.restored (guardHome (V) (Room))))
        (extend (V) (H) src)))
      (32*2^(G) + 9*Serial.costScan u large low) (9*Serial.costChild u large low) :=
  payRepeated inv u large low (upperScript inv u large low) 9 32 (upperSelectors inv u large low)
    (upperBills inv u large low) _ (upperDisplay inv u large low)

#print axioms paidPage
#print axioms paidUpper
end EntryClock.Instance.Copies.Track
end


section
namespace EntryClock.Wiring.Parallel
open Lean.Grind Lean.Grind.Semiring Graph Merge
variable {K : Type} [CommRing K] {m : Nat} (r : Forest K (2^m) (8*m+8) 8)
  (U G : Nat) (q : Phases K) {h : K}

def guardReady (a : Nat) := wave (fun b => endGuard r q (ordinal m a b)) (List.range' 0 G).reverse
def allReady := wave (fun a => output (guardReady r G q a)) (List.range' 0 U).reverse
def gang (f : Local K (Bool × r.X)) :=
  allSame (List.range' 0 U).reverse (output (allSame (List.range' 0 G).reverse f))

theorem reverseND (n : Nat) : (List.range' 0 n).reverse.Nodup :=
  List.pairwise_reverse.mpr ((List.nodup_range' 1).imp (fun a => Ne.symm a))

theorem guardLive (a : Nat) :
    wave (fun b => update (q.onData r (ordinal m a b) r.a)) (List.range' 0 G).reverse =
      guardFull r G q (ordinal m) a :=
  updateWave _ (guardOpRows r q (ordinal m) a) _

theorem guardRow (hh : h+h=1) (a : Nat) :
    let f := allSame (H:=Nat) (J:=Bool × r.X) (K:=K) (List.range' 0 G).reverse
    sandwich (f (twist (first r.p))) (f (midBack h r.p)) (f (midFore K r.p))
      (f (twist (last r.p))) (guardFull r G q (ordinal m) a) = guardReady r G q a := by
  rw [← guardLive]
  exact waveSandwich (guardShape q h r.p)
    (fun b => goodUpdate (g:=q.onData r (ordinal m a b) r.a) (guardOpRows r q (ordinal m) a b))
    (fun b => guardSingle r q hh (ordinal m a b)) (reverseND G)

local notation "F" => gang r U G
theorem guardGrid (hh : h+h=1) :
    sandwich ((F) (twist (first r.p))) ((F) (midBack h r.p)) ((F) (midFore K r.p))
      ((F) (twist (last r.p))) (restoredUppers r U G q) = allReady r U G q := by
  have a := ((guardShape q h r.p).many (List.range' 0 G).reverse).out
  exact waveSandwich a (fun i => Good.output
    (g:=guardFull r G q (ordinal m) i) (upperOpRows r G q (ordinal m) i))
    (fun i => outputSandwich (guardRow r G q hh i)) (reverseND U)

theorem gangShape (h : K) :
    Shape q ((F) (twist (first r.p))) ((F) (midBack h r.p)) ((F) (midFore K r.p))
      ((F) (twist (last r.p))) :=
  (((guardShape q h r.p).many (List.range' 0 G).reverse).out).many (List.range' 0 U).reverse

#print axioms guardRow
#print axioms guardGrid
#print axioms gangShape
end EntryClock.Wiring.Parallel
end


section
namespace EntryClock.Wiring.Parallel
open Lean.Grind Lean.Grind.Semiring Graph Merge
variable {K I : Type} [CommRing K]

def Respects (P : I → Prop) (a : Local K I) :=
  ∀ x y : I × Nat → K, (∀ u, P u → ∀ d, x (u,d) = y (u,d)) →
    ∀ u, P u → ∀ d, a.app x (u,d) = a.app y (u,d)

theorem Respects.mul {P : I → Prop} {f g : Local K I} (hf : Respects P f)
    (hg : Respects P g) : Respects P (f*g) :=
  fun x y e => hf _ _ (hg x y e)

theorem respectsWave {f : Nat → Local K I} {P : (Nat → I) → Prop} {n : Nat}
    (h : ∀ i, i<n → Respects P (mount i (f i))) :
    Respects P (wave f (List.range' 0 n).reverse) := by
  suffices ∀ hs : List Nat, (∀ i ∈ hs, i<n) → Respects P (wave f hs) from
    this _ (by intro i hi;simpa using List.mem_range'.mp (List.mem_reverse.mp hi))
  intro hs
  induction hs with
  | nil =>
    rw [wave]
    intro _ x y e u hu d
    rw [Op.one_apply,Op.one_apply,e _ hu]
  | cons i hs ih =>
    intro mem
    rw [wave]
    exact (h i (mem i (List.mem_cons_self ..))).mul
      (ih (fun j hj => mem _ (List.mem_cons_of_mem _ hj)))

variable {m : Nat} (r : Forest K (2^m) (8*m+8) 8) (U G : Nat)
def inRange (v : GuardVector r) :=
  ∀ b, ¬ b<G → v b = (false,r.pack.get 0)
def onGrid (u : UpperVector r) := Canon r U G (unpackVector r u)

theorem respectsGuard (f : Nat → Local K (Bool × r.X)) :
    Respects (inRange r G) (wave f (List.range' 0 G).reverse) := by
  apply respectsWave
  intro i hi x y e u hu d
  have eq : (fun z : (Bool × r.X) × Nat => x (put u i z.1,z.2)) =
      (fun z => y (put u i z.1,z.2)) := by
    funext z
    apply e
    intro b bad
    simp [put,show b ≠ i by omega,hu _ bad]
  simp only [mount,eq]

theorem respectsGrid (f : Nat → Local K (GuardVector r)) (h : ∀ i, Respects (inRange r G) (f i)) :
    Respects (onGrid r U G) (wave (fun i => output (f i)) (List.range' 0 U).reverse) := by
  apply respectsWave
  intro i hi x y e u hu d
  simp only [mount,output_app]
  have valid : inRange r G (u i).2 := fun b bad => hu.2 i b (fun t => bad t.2)
  apply h i _ _ _ _ valid
  intro z hz n
  apply e
  constructor
  · intro a bad
    simp only [unpackVector,put,show a ≠ i by omega,ite_false]
    exact hu.1 _ bad
  · intro a b bad
    by_cases eq : a=i
    · subst a
      simp only [unpackVector,atSelf]
      exact hz _ (fun lt => bad ⟨hi,lt⟩)
    · simp only [unpackVector,put,eq,ite_false]
      exact hu.2 a b bad

theorem respectsGang (f : Local K (Bool × r.X)) :
    Respects (onGrid r U G) (gang r U G f) :=
  respectsGrid _ _ _ _ (fun _ => respectsGuard _ _ _)

theorem respectsLive (q : Phases K) :
    Respects (onGrid r U G) (restoredUppers r U G q) := by
  apply respectsGrid
  intro i
  rw [← guardLive]
  exact respectsGuard _ _ _

#print axioms respectsGang
#print axioms respectsLive
end EntryClock.Wiring.Parallel
end


section
namespace EntryClock.Instance.Copies.Track
open Lean.Grind PhaseClock PaperCompact Graph.Signed Wiring.Parallel
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
variable {K : Type} [CommRing K] (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u) (low : Nat → Bool)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "G" => Meter.g u
local notation "D" => dimensions u large
local notation "Pos" => And.left (D)
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))
local notation "H" => Meter.height u (M) (B)
local notation "Room" => And.left (Meter.homeRoom (Base) (Fit) (eq:=rfl) (Nat.le_refl (H)))
local notation "V" => actualInstance inv u large low
local notation "Hs" => List.range' 0 (2^(H))
local notation "Cost" => Meter.cost 10000
local notation "Stage" => Sum (Port.Box K (2*(G)) (2^(G)) (G)) (Nat → Bool)
local notation "Run" => (fun y s => Serial.execute inv u large s y)

open Graph.Signed.Stationary.Grid.Wire
local notation "Q" => Meter.homes u (M) (B)
local notation "Bank" => 2^(G)
local notation "W" => Meter.r (B) 10000
local notation "Over" => 81*3^(M)*(Meter.lastIndex (M) (B)+1)
local notation "Early" => (Bank)*Meter.early 10000 56 (G) (W) (M)
local notation "Keys" => Meter.allKey (Serial.keyFee u large) (fun _ => Meter.lastIndex (M) (B)) (M)

set_option exponentiation.threshold 5000 in
include large in
theorem overheadRoom : 3^(M)*(Bank) ≤ Serial.scanFee u 0 := by
  have n : 3^(M) ≤ (B) := by
    refine Nat.le_trans ?_ (Fit)
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have bound : 3^(M) ≤ (2^(B))^4660 :=
    Nat.le_trans n (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.le_self_pow (by decide : (4660:Nat) ≠ 0) (2^(B))))
  have pos : 0 < Meter.window (Q) (Series.density 0) := by
    rw [Meter.window,Series.density,Nat.div_one]
    have a : 0 < (Q) := Nat.two_pow_pos _
    have b := Nat.lt_succ_sqrt (Q)
    apply Nat.lt_of_not_ge
    intro h
    rw [show Nat.sqrt (Q) = 0 by omega] at b
    omega
  rw [Serial.scanFee,Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ bound)
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) pos))

variable (place : Nat → EarlyWalsh.Low → EarlyWalsh.Order (Meter.g u))



def projection : List (Stage) := EarlyWalsh.upperProgram inv u large place
    (EarlyWalsh.Guards.actualOrder inv u large) (upperScript inv u large)
local notation "Xs" => projection inv u large place

theorem counted :
    ((Xs).filterMap Sum.getRight?).Perm (List.replicate 81 (Serial.words (M))).flatten ∧
    (((Xs).filterMap Sum.getLeft?).map Port.Box.fee).sum + 24*(Bank) = 336*3^(M)*(Bank) ∧
    (((Xs).filterMap Sum.getLeft?).map (fun b => b.cost 1 (Cost))).sum = (Early) :=
  ⟨EarlyWalsh.upperSelectors inv u large place _ _ (upperSelectors inv u large),
   EarlyWalsh.upperFees inv u large place _ _ (fun l => (upperBills inv u large l).1),
   EarlyWalsh.upperCalls inv u large place _ _ (fun l => (upperBills inv u large l).2)⟩

theorem mounted :
    Serial.Implements (2*(G)) (Bank) (G) (inv.inv 1) 1 (Cost) id
      (fun src => (Xs).foldl (Run) src)
      (Series.span (fun _ => (336+1)*Serial.scanFee u 0) 0 (1+(Over))) ((Early)+(Keys)) := by
  obtain ⟨perm,rows,early⟩ := counted inv u large place
  apply Serial.mount inv u large _ 336 perm _ (Nat.le_of_eq early)
  refine Nat.le_trans (Nat.le_add_right _ (24*(Bank))) ?_
  rw [rows,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (overheadRoom u large)

#print axioms counted
#print axioms mounted
end EntryClock.Instance.Copies.Track
end


section
namespace EntryClock.Wiring.Parallel
open Lean.Grind Lean.Grind.Semiring Graph Merge
variable {K : Type} [CommRing K] {m : Nat} (r : Forest K (2^m) (8*m+8) 8)
  (U G : Nat) {p : Phases K}

def compress (a : Local K (UpperVector r)) : Local K (Addr r U G) where
  app x z := a.app (fun y => x (repack r U G y.1,y.2)) (unpackAt r U G z.1,z.2)
  linear _ _ _ := a.linear _ _ _

theorem compressGood {a : Local K (UpperVector r)} (h : Good p a) :
    Good p (compress r U G a) :=
  fun j => (h (unpackAt r U G j)).bind (fun x y => x (repack r U G y)) (fun _ => .get _)

theorem compressMul {a : Local K (UpperVector r)} (h : Respects (onGrid r U G) a)
    (b : Local K (UpperVector r)) :
    compress r U G (a*b) = compress r U G a * compress r U G b := by
  apply Op.point
  rintro x ⟨u,d⟩
  simp only [compress,Op.mul_apply]
  apply h _ _ _ (unpackAt r U G u) (canonical r U G u)
  intro y hy n
  change _ = b.app _ (packVector r (get r U G (Wiring.put r U G (unpackVector r y))),n)
  rw [get_put _ _ _ _ hy]
  rfl

theorem compressSeven {a b c d t u : Local K (UpperVector r)}
    (hb : Respects (onGrid r U G) b) (hc : Respects (onGrid r U G) c)
    (hd : Respects (onGrid r U G) d) (hu : Respects (onGrid r U G) u)
    (eq : sandwich a b c d u = t) :
    sandwich (compress r U G a) (compress r U G b) (compress r U G c)
      (compress r U G d) (compress r U G u) = compress r U G t := by
  rw [← eq]
  simp only [sandwich,mul_assoc,compressMul r U G hb,compressMul r U G hc,
    compressMul r U G hd,compressMul r U G hu]

def packedGang (f : Local K (Bool × r.X)) := compress r U G (gang r U G f)
def packedReady (q : Phases K) := compress r U G (allReady r U G q)

local notation "F" => packedGang r U G
theorem packedGrid {h : K} (hh : h+h=1) (q : Phases K) :
    sandwich ((F) (twist (first r.p))) ((F) (midBack h r.p)) ((F) (midFore K r.p))
      ((F) (twist (last r.p))) (restoredPack r U G q) = packedReady r U G q :=
  compressSeven r U G (respectsGang _ _ _ _) (respectsGang _ _ _ _) (respectsGang _ _ _ _)
    (respectsLive _ _ _ _) (guardGrid r U G q hh)

theorem packedShape (p : Phases K) (h : K) :
    Shape p ((F) (twist (first r.p))) ((F) (midBack h r.p)) ((F) (midFore K r.p))
      ((F) (twist (last r.p))) := by
  have a := gangShape r U G p h
  exact ⟨compressGood _ _ _ a.A,compressGood _ _ _ a.B,
    compressGood _ _ _ a.C,compressGood _ _ _ a.D⟩

#print axioms compressMul
#print axioms packedGrid
#print axioms packedShape
end EntryClock.Wiring.Parallel
end


section
namespace EntryClock.Wiring.Parallel
open Lean.Grind Lean.Grind.Semiring Graph Merge
variable {K I : Type} [CommRing K] {p : Phases K}
  {a b c d u : Local K I}

theorem readSandwich (a b c d u : Local K I) (x : Data I K) :
    read (sandwich a b c d u) x =
    read d (read u (read c (read u (read b (read u (read a x)))))) := by
  simp only [sandwich,read_mul]

theorem Good.sandwich (hu : Good p u) (s : Shape p a b c d) :
    Good p (Parallel.sandwich a b c d u) :=
  (((((s.D.mul hu).mul s.C).mul hu).mul s.B).mul hu).mul s.A

theorem guardMany (s : Shape p a b c d) {f t : Nat → Local K I}
    (hf : ∀ k, Good p (f k)) (eq : ∀ k, sandwich a b c d (f k) = t k)
    {hs : List Nat} (nd : hs.Nodup) (x : Data (Nat → Bool × I) K) :
    let w := fun z => read (allSame hs (output z))
    let y := hs.foldr (restored f)
    w d (y (w c (y (w b (y (w a x)))))) = hs.foldr (restored t) x := by
  have h := waveSandwich s.out (fun k => (hf k).output)
    (fun k => outputSandwich (eq k)) nd
  have e := congrArg (fun v => read v x) h
  simp only [readSandwich,read_restored] at e
  exact e
#print axioms guardMany
end EntryClock.Wiring.Parallel

namespace EntryClock.Instance.Copies
open Lean.Grind PhaseClock PaperCompact PaperCutoff PaperCompact.Cross Graph Wiring.Parallel
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) {g w : Nat} (fit : w ≤ g)

theorem guardHomeRows (k : Nat) :
    Good (Phases.paired v.half v.hh g w fit id) (guardHome v fit k) := by
  unfold guardHome
  rw [← packedSeven v.forest v.U v.G (packedHomePhases v fit k)]
  apply (packedHomeRows v fit k).sandwich
  exact ⟨goodTwist _ _,goodTwist _ _,goodTwist _ _,goodTwist _ _⟩

def terminalHome (k : Nat) : Local K (Fin (2^v.bits)) :=
  packedReady v.forest v.U v.G (packedHomePhases v fit k)

def guardLayer (hs : List Nat) (f : Local K (Bool × v.forest.X)) :=
  Wiring.Parallel.read (allSame hs (Wiring.Parallel.output (packedGang v.forest v.U v.G f)))

def pageTwentySeven (hs : List Nat) (x : Data v.Strip K) :=
  let f := guardLayer v hs
  let c := v.forest.p
  let y := pageNine v fit hs
  f (twist (last c)) (y (f (midFore K c) (y (f (midBack v.half c) (y (f (twist (first c)) x))))))



theorem guardStrip (hs : List Nat) (nd : hs.Nodup) (x : Data v.Strip K) :
    pageTwentySeven v fit hs x = hs.foldr (Wiring.Parallel.restored (terminalHome v fit)) x := by
  have h := funext (upperStrip v fit hs nd)
  unfold pageTwentySeven
  rw [h]
  exact guardMany (packedShape v.forest v.U v.G _ v.half) (guardHomeRows v fit)
    (fun k => packedGrid v.forest v.U v.G v.hh (packedHomePhases v fit k)) nd x

#print axioms guardHomeRows
#print axioms guardStrip
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Wiring.Parallel
open Lean.Grind Lean.Grind.Semiring Graph Merge
variable {K J : Type} [CommRing K] {p : Phases K}
  {m : Nat} (r : Forest K (2^m) (8*m+8) 8) (U G : Nat)

theorem gangGood {a : Local K (Bool × r.X)} (h : Good p a) : Good p (gang r U G a) :=
  goodWave (fun _ => (goodWave (fun _ => h) _).output) _

theorem gangMul {a b : Local K (Bool × r.X)} (ha : Good p a) (hb : Good p b) :
    gang r U G (a*b) = gang r U G a * gang r U G b := by
  have e : allSame (List.range' 0 G).reverse (a*b) =
      allSame (List.range' 0 G).reverse a * allSame (List.range' 0 G).reverse b :=
    wave_mul (fun _ => ha) (fun _ => hb) (reverseND G)
  unfold gang
  rw [e,output_mul]
  exact wave_mul (fun _ => (goodWave (fun _ => ha) _).output)
    (fun _ => (goodWave (fun _ => hb) _).output) (reverseND U)

theorem packedGangMul {a b : Local K (Bool × r.X)} (ha : Good p a) (hb : Good p b) :
    packedGang r U G (a*b) = packedGang r U G a * packedGang r U G b := by
  unfold packedGang
  rw [gangMul r U G ha hb,compressMul r U G (respectsGang _ _ _ _)]

theorem layerMul {a b : Local K (Bool × r.X)} (ha : Good p a) (hb : Good p b)
    {hs : List Nat} (nd : hs.Nodup) :
    allSame hs (output (packedGang r U G (a*b))) =
      allSame hs (output (packedGang r U G a)) * allSame hs (output (packedGang r U G b)) := by
  rw [packedGangMul r U G ha hb,output_mul]
  exact wave_mul (fun _ => (compressGood r U G (gangGood r U G ha)).output)
    (fun _ => (compressGood r U G (gangGood r U G hb)).output) nd

def backD (h : K) (c : J → Bool) :=
  output (revSign K c) * regroup (Bit.control (-(Op.scalar h : Local K J)))
def foreD (K : Type) [CommRing K] (c : J → Bool) :=
  regroup (Bit.control (-(1+1 : Local K J))) * output (revSign K c)
def afterFore (u : Bool × J) : Bool × Bool × J := (!u.1,!u.1,u.2)
def forwardWalsh (K J : Type) [CommRing K] := regroup (Bit.walsh : Bit.Row K (J × Nat))
def reverseWalsh (h : K) (J : Type) := regroup (Bit.invWalsh h : Bit.Row K (J × Nat))

theorem after_eq : regroup (Bit.switch * sign Prod.fst : Bit.Row K (J × Nat)) =
    twist afterFore := by
  apply Op.point
  rintro x ⟨⟨b,j⟩,d⟩
  cases b <;> simp [regroup,Bit.switch,Bit.pair,sign,Op.mul_apply,twist,applySign,
    afterFore,add_zero,AddCommMonoid.zero_add]

theorem midBack_eq (h : K) (c : J → Bool) :
    midBack h c = backD h c * reverseWalsh h J := by
  unfold midBack Bit.guardBack
  rw [mul_assoc _ (sign Prod.fst),sign_sq,mul_one]
  simp only [regroupMul,backD,reverseWalsh,output]

theorem midFore_eq (c : J → Bool) :
    midFore K c = twist afterFore * (forwardWalsh K J * foreD K c) := by
  rw [← after_eq]
  simp only [midFore,Bit.guardForward,regroupMul,forwardWalsh,foreD,output,mul_assoc]

#print axioms layerMul
#print axioms midBack_eq
#print axioms midFore_eq
end EntryClock.Wiring.Parallel
end


section
namespace EntryClock.Wiring.Parallel
open Lean.Grind Lean.Grind.Semiring Graph Merge
variable {K J : Type} [CommRing K] (p : Phases K)

theorem goodBackD (h : K) (c : J → Bool) : Good p (backD h c) :=
  (goodDiag p c).output.mul (goodControl (goodScalar p h).neg)
theorem goodForeD (c : J → Bool) : Good p (foreD K c) :=
  (goodControl ((goodOne p).add (goodOne p)).neg).mul (goodDiag p c).output
theorem goodForwardWalsh (J : Type) : Good p (forwardWalsh K J) :=
  pairRows (goodOne _) (goodOne _) (goodOne _) (goodOne _).neg
theorem goodReverseWalsh (h : K) (J : Type) : Good p (reverseWalsh h J) :=
  pairRows (goodScalar _ _) (goodScalar _ _) (goodScalar _ _) (goodScalar _ _).neg

theorem backD_formula (h : K) (c : J → Bool) (x : (Bool × J) × Nat → K)
    (b : Bool) (j : J) (d : Nat) :
    (backD h c).app x ((b,j),d) =
      (if c j then -1 else 1) * (if b then -h else 1) * x ((b,j),d) := by
  cases b <;> cases e : c j <;>
    simp [backD,Op.mul_apply,output_app,revSign,sign,regroup,Bit.control,Bit.pair,
      Op.neg_apply,Op.scalar_apply,e] <;> grind

theorem foreD_formula (c : J → Bool) (x : (Bool × J) × Nat → K)
    (b : Bool) (j : J) (d : Nat) :
    (foreD K c).app x ((b,j),d) =
      (if b then -(1+1) else 1) * (if c j then -1 else 1) * x ((b,j),d) := by
  cases b <;> cases e : c j <;>
    simp [foreD,Op.mul_apply,output_app,revSign,sign,regroup,Bit.control,Bit.pair,
      Op.neg_apply,Op.add_apply,e] <;> grind

#print axioms backD_formula
#print axioms foreD_formula
end EntryClock.Wiring.Parallel

namespace EntryClock.Instance.Copies
open Lean.Grind PhaseClock PaperCompact PaperCutoff PaperCompact.Cross Graph Wiring.Parallel
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) {g w : Nat} (fit : w ≤ g)
    {hs : List Nat} (nd : hs.Nodup)
local notation "J" => v.forest.X
local notation "F" => guardLayer v hs
local notation "C" => v.forest.p

theorem guardFactor {p : Phases K} {a b : Local K (Bool × v.forest.X)}
    (ha : Good p a) (hb : Good p b) (nd : hs.Nodup) (x : Data v.Strip K) :
    (F) (a*b) x = (F) a ((F) b x) := by
  unfold guardLayer
  rw [layerMul v.forest v.U v.G ha hb nd,read_mul]

theorem guardStripSplit (nd : hs.Nodup) (x : Data v.Strip K) :
    let y := pageNine v fit hs
    let x₁ := y ((F) (twist (first (C))) x)
    let x₂ := y ((F) (backD v.half (C)) ((F) (reverseWalsh v.half (J)) x₁))
    let x₃ := y ((F) (twist afterFore) ((F) (forwardWalsh K (J)) ((F) (foreD K (C)) x₂)))
    (F) (twist (last (C))) x₃ = hs.foldr (Wiring.Parallel.restored (terminalHome v fit)) x := by
  rw [← guardStrip v fit hs nd]
  let p := packedHomePhases v fit 0
  simp only [pageTwentySeven,midBack_eq,midFore_eq,
    guardFactor v (goodBackD p v.half (C)) (goodReverseWalsh p v.half (J)) nd,
    guardFactor v (goodTwist p (@afterFore (J)))
      ((goodForwardWalsh p (J)).mul (goodForeD p (C))) nd,
    guardFactor v (goodForwardWalsh p (J)) (goodForeD p (C)) nd]

#print axioms guardFactor
#print axioms guardStripSplit
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Wiring.Parallel
open Lean.Grind Lean.Grind.Semiring Graph Merge
variable {K H J : Type} [CommRing K] [DecidableEq H] {m : Nat}
    (r : Forest K (2^m) (8*m+8) 8) (U G : Nat)

theorem allSameTwist (hs : List H) (f : J → Bool × J) :
    allSame hs (twist (K:=K) f) = twist (together hs f) := signedWave _ _

theorem compressTwist (f : UpperPull r) :
    compress r U G (twist (ups r U f)) = twist (packedPull r U G f) := by
  apply Op.point
  intro x y
  rfl

def guardChange (f : Bool × r.X → Bool × Bool × r.X) :=
  keepPage (packedPull r U G (keepPage (together (List.range' 0 G).reverse f)))

theorem changeFull (f : Bool × r.X → Bool × Bool × r.X) (hs : List Nat) :
    allSame hs (output (packedGang r U G (twist f))) = twist (together hs (guardChange r U G f)) := by
  unfold packedGang gang guardChange
  simp only [allSameTwist,output_twist]
  rw [show together (List.range' 0 U).reverse
      (keepPage (together (List.range' 0 G).reverse f)) =
      ups r U (keepPage (together (List.range' 0 G).reverse f)) from rfl,
    compressTwist,output_twist,allSameTwist]

#print axioms changeFull
end EntryClock.Wiring.Parallel

namespace EntryClock.Instance.Copies
open Lean.Grind PhaseClock PaperCompact PaperCutoff PaperCompact.Cross Graph Wiring.Parallel
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) {g w : Nat} (fit : w ≤ g)
    {hs : List Nat}
local notation "J" => v.forest.X
local notation "C" => v.forest.p

theorem guardSignStrip (hs : List Nat) (f : Bool × v.forest.X → Bool × Bool × v.forest.X)
    (x : Data v.Strip K) :
    guardLayer v hs (twist f) x =
      applySign (together hs (guardChange v.forest v.U v.G f)) x := by
  unfold guardLayer
  rw [changeFull]
  rfl

def terminalProgram (hs : List Nat) (x : Data v.Strip K) :=
  let s := fun f => applySign (K:=K) (together hs (guardChange v.forest v.U v.G f))
  let f := guardLayer v hs
  let y := pageNine v fit hs
  let x₁ := y (s (first (C)) x)
  let x₂ := y (f (backD v.half (C)) (f (reverseWalsh v.half (J)) x₁))
  let x₃ := y (s afterFore (f (forwardWalsh K (J)) (f (foreD K (C)) x₂)))
  s (last (C)) x₃

theorem terminalStrip (nd : hs.Nodup) (x : Data v.Strip K) :
    terminalProgram v fit hs x = hs.foldr (Wiring.Parallel.restored (terminalHome v fit)) x := by
  have h := guardStripSplit v fit nd x
  simp only [guardSignStrip] at h
  exact h

#print axioms guardSignStrip
#print axioms terminalStrip
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind PhaseClock PaperCompact PaperCutoff PaperCompact.Cross Graph Wiring.Parallel
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) {g w : Nat} (fit : w ≤ g)
local notation "R" => v.forest



def terminalStep (k : Nat) (x : Data v.Strip K) : Data v.Strip K :=
  fun z d =>
    let f := fun a b => (1 + (packedHomePhases v fit k).onData (R) (Wiring.ordinal v.m a b) (R).a)
    let sect := fun u => x (Wiring.Parallel.put z k ((z k).1,repack (R) v.U v.G u))
    let applyUpper := fun a (y : Data (Wiring.UpperVector (R)) K) u =>
      (List.range' 0 v.G).reverse.foldr (Wiring.Parallel.restored (f a))
        (fun t => y (Wiring.Parallel.put u a ((u a).1,t))) (u a).2
    (List.range' 0 v.U).reverse.foldr applyUpper sect
      (Wiring.unpackAt (R) v.U v.G (z k).2) d

theorem terminalStep_eq : Wiring.Parallel.restored (terminalHome v fit) = terminalStep v fit := by
  funext k x z d
  let q := packedHomePhases v fit k
  let sect := fun u => x (Wiring.Parallel.put z k ((z k).1,repack (R) v.U v.G u))
  let u := Wiring.unpackAt (R) v.U v.G (z k).2
  change Wiring.Parallel.read (allReady (R) v.U v.G q) sect u d = _
  have step :
      Wiring.Parallel.restored (guardReady (R) v.G q) =
        (fun a (y : Data (Wiring.UpperVector (R)) K) u =>
          (List.range' 0 v.G).reverse.foldr (Wiring.Parallel.restored
            (fun b => 1 + q.onData (R) (Wiring.ordinal v.m a b) (R).a))
            (fun t => y (Wiring.Parallel.put u a ((u a).1,t))) (u a).2) := by
    funext a y s
    exact congrFun (read_restored
      (fun b => 1 + q.onData (R) (Wiring.ordinal v.m a b) (R).a)
      (List.range' 0 v.G).reverse (fun t => y (Wiring.Parallel.put s a ((s a).1,t)))) (s a).2
  unfold allReady
  rw [read_restored,step]
  rfl

variable (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u) (low : Nat → Bool)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "D" => dimensions u large
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))
local notation "H" => Meter.height u (M) (B)
local notation "Room" => And.left (Meter.homeRoom (Base) (Fit) (eq:=rfl) (Nat.le_refl (H)))
local notation "V" => actualInstance inv u large low
local notation "Homes" => List.range' 0 (2^(H))

theorem branchTerminal (x : Data (V).Strip K) :
    terminalProgram (V) (Room) (Homes) x = (Homes).foldr (terminalStep (V) (Room)) x := by
  rw [terminalStrip _ _ (List.nodup_range' 1),terminalStep_eq]

#print axioms terminalStep_eq
#print axioms branchTerminal
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Wiring.Parallel
open Lean.Grind Lean.Grind.Semiring Graph
variable {K J : Type} [CommRing K]
def Diagonal (a : Local K J) (w : J → K) : Prop :=
  ∀ x j d, a.app x (j,d) = w j * x (j,d)

def collect (w : J → K) (hs : List Nat) (y : Nat → J) :=
  hs.foldr (fun i t => w (y i)*t) 1

theorem Diagonal.together {a : Local K J} {w : J → K} (h : Diagonal a w) (hs : List Nat) :
    Diagonal (allSame hs a) (collect w hs) := by
  induction hs with
  | nil =>
    intro x j d
    simp only [allSame,wave,Op.one_apply,collect,List.foldr_nil,one_mul]
  | cons i hs ih =>
    intro x j d
    unfold allSame at *
    simp only [wave,Op.mul_apply,mount,h _ _ _,restore,ih _ _ _,collect,List.foldr_cons,mul_assoc]

theorem Diagonal.out {a : Local K J} {w : J → K} (h : Diagonal a w) :
    Diagonal (output a) (fun j => w j.2) := by
  intro x j d
  rw [output_app,h]

variable {m : Nat} (r : Forest K (2^m) (8*m+8) 8) (U G : Nat)
def gangWeight (w : Bool × r.X → K) (j : Addr r U G) :=
  collect (fun y : Bool × GuardVector r => collect w (List.range' 0 G).reverse y.2)
    (List.range' 0 U).reverse (unpackAt r U G j)

theorem packedDiag {a : Local K (Bool × r.X)} {w : Bool × r.X → K} (ha : Diagonal a w) :
    Diagonal (packedGang r U G a) (gangWeight r U G w) := by
  have e := ((ha.together (List.range' 0 G).reverse).out).together (List.range' 0 U).reverse
  intro x j d
  have q : repack r U G (unpackAt r U G j) = j := put_get r U G j
  simp only [packedGang,compress,gang,e _ _ _,q]
  rfl

#print axioms packedDiag
end EntryClock.Wiring.Parallel
end


section
namespace EntryClock.Instance.Copies.Track
open Lean.Grind Wiring.Parallel
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (h g : Nat) (hp : 0<v.b)
    (room : trackBits v h ≤ g)
local notation "Hs" => List.range' 0 (2^h)
local notation "R" => v.forest

def guardWeight (w : Bool × v.forest.X → K) :=
  collect (fun z : Digit v => gangWeight (R) v.U v.G w z.2) (Hs)

def scalarBox (hp : 0<v.b) (room : trackBits v h ≤ g) (w : Bool × v.forest.X → K) :=
  gather v h g id (guardWeight v h w) hp room

theorem scalarAction {a : Local K (Bool × v.forest.X)}
    {w : Bool × v.forest.X → K} (ha : Diagonal a w) (t : K) (x : Sections v) :
    (scalarBox v h g hp room w).eval t (display v h x) =
      display v h (along v (guardLayer v (Hs) a) x) := by
  have p := ((packedDiag (R) v.U v.G ha).out).together (Hs)
  unfold scalarBox
  rw [onDisplay v h g hp room id _ (fun _ ok => ok)]
  apply congrArg (display v h)
  funext l i z d
  exact (p (fun y => x l i y.1 y.2) z d).symm

theorem scalarPrice (w : Bool × v.forest.X → K) (j : Nat) (rate : Nat → Nat) :
    (scalarBox v h g hp room w).fee = 2*2^g ∧ (scalarBox v h g hp room w).cost j rate = 0 :=
  paid v h g hp room _ _ j rate

def backWeight (z : Bool × v.forest.X) : K :=
  (if (R).p z.2 then -1 else 1) * (if z.1 then -v.half else 1)
def foreWeight (z : Bool × v.forest.X) : K :=
  (if z.1 then -(1+1) else 1) * (if (R).p z.2 then -1 else 1)

theorem backAction (t : K) (x : Sections v) :
    (scalarBox v h g hp room (backWeight v)).eval t (display v h x) =
      display v h (along v (guardLayer v (Hs) (backD v.half (R).p)) x) :=
  scalarAction v h g hp room (fun y z d => backD_formula v.half (R).p y z.1 z.2 d) t x

theorem foreAction (t : K) (x : Sections v) :
    (scalarBox v h g hp room (foreWeight v)).eval t (display v h x) =
      display v h (along v (guardLayer v (Hs) (foreD K (R).p)) x) :=
  scalarAction v h g hp room (fun y z d => foreD_formula (R).p y z.1 z.2 d) t x

#print axioms scalarPrice
#print axioms backAction
#print axioms foreAction
end EntryClock.Instance.Copies.Track
end


section
namespace EntryClock.Instance.Copies.Track
open Lean.Grind PhaseClock PaperCompact Graph.Signed Wiring.Parallel
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
variable {K : Type} [CommRing K] (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u) (low : Nat → Bool)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "G" => Meter.g u
local notation "D" => dimensions u large
local notation "Pos" => And.left (D)
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))
local notation "H" => Meter.height u (M) (B)
local notation "Room" => And.left (Meter.homeRoom (Base) (Fit) (eq:=rfl) (Nat.le_refl (H)))
local notation "V" => actualInstance inv u large low
local notation "Hs" => List.range' 0 (2^(H))
local notation "Cost" => Meter.cost 10000
local notation "Stage" => Sum (Port.Box K (2*(G)) (2^(G)) (G)) (Nat → Bool)
local notation "Run" => (fun y s => Serial.execute inv u large s y)

open EarlyWalsh Graph.Signed.Stationary.Grid.Wire
local notation "Cap" => enough inv u large low
local notation "Y" => upperScript inv u large low
local notation "Bank" => 2^(G)
local notation "Pay" => (fun b : Port.Box K (2*(G)) (Bank) (G) => Port.Box.cost b 1 (Cost))
local notation "R" => Instance.forest (V)
local notation "Change0" => guardChange (R) (Instance.U (V)) (Instance.G (V))
local notation "Sg" => signBox (V) (H) (G) (Pos) (Cap)
local notation "Sc" => scalarBox (V) (H) (G) (Pos) (Cap)
local notation "Call" => EarlyWalsh.terminal inv u large (Guards.actualOrder inv u large) low


def guardProgram : List (Stage) :=
  [.inl ((Sg) ((Change0) (first (R).p)))] ++ (Y) ++
  [.inl ((Call) true),.inl ((Sc) (backWeight (V)))] ++ (Y) ++
  [.inl ((Sc) (foreWeight (V))),.inl ((Call) false),.inl ((Sg) ((Change0) afterFore))] ++ (Y) ++
  [.inl ((Sg) ((Change0) (last (R).p)))]

local notation "Z" => guardProgram inv u large low

theorem guardSelectors : live (Z) = List.replicate 27 low := by
  unfold EarlyWalsh.live guardProgram
  simp only [List.filterMap_append,List.filterMap_cons,Sum.getRight?,List.filterMap_nil,
    upperSelectors]
  rfl

theorem guardPrice :
    bill Port.Box.fee (Z) = 114*(Bank) ∧
    bill (Pay) (Z) = 2*((Bank)*Meter.cost 10000 (EarlyWalsh.width u (M))) := by
  have s (f : Change (V)) := signPaid (V) (H) (G) (Pos) (Cap) f 1 (Cost)
  have c (w : Bool × (R).X → K) := scalarPrice (V) (H) (G) (Pos) (Cap) w 1 (Cost)
  have z (d : Bool) := layer_fee u large inv (M) (Nat.le_refl (M)) (Guards.actualOrder inv u large low) d
  have y := upperBills inv u large low
  simp only [bill,guardProgram,List.filterMap_append,List.filterMap_cons,Sum.getLeft?,
    List.filterMap_nil,List.map_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.sum_append,y.1,y.2,(s _).1,(s _).2,(c _).1,(c _).2,EarlyWalsh.terminal,(z _).1,(z _).2]
  omega

#print axioms guardSelectors
#print axioms guardPrice
end EntryClock.Instance.Copies.Track
end


section
namespace EntryClock.Instance.Copies.Track
open Lean.Grind PhaseClock PaperCompact Graph.Signed Wiring.Parallel
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
variable {K : Type} [CommRing K] (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u) (low : Nat → Bool)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "G" => Meter.g u
local notation "D" => dimensions u large
local notation "Pos" => And.left (D)
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))
local notation "H" => Meter.height u (M) (B)
local notation "Room" => And.left (Meter.homeRoom (Base) (Fit) (eq:=rfl) (Nat.le_refl (H)))
local notation "V" => actualInstance inv u large low
local notation "Hs" => List.range' 0 (2^(H))
local notation "Cost" => Meter.cost 10000
local notation "Stage" => Sum (Port.Box K (2*(G)) (2^(G)) (G)) (Nat → Bool)
local notation "Run" => (fun y s => Serial.execute inv u large s y)

open EarlyWalsh Graph.Signed.Stationary.Grid.Wire
local notation "Bank" => 2^(G)
local notation "Pay" => (fun b : Port.Box K (2*(G)) (Bank) (G) => Port.Box.cost b 1 (Cost))
local notation "Go" => EarlyWalsh.merged inv u large (Focus.actualOrder inv u large)
local notation "X" => spine (Go) (M)
local notation "W" => Meter.r (B) 10000
local notation "Over" => 81*3^(M)*(Meter.lastIndex (M) (B)+1)
local notation "Early" => (Bank)*Meter.early 10000 56 (G) (W) (M)
local notation "Keys" => Meter.allKey (Serial.keyFee u large) (fun _ => Meter.lastIndex (M) (B)) (M)



def guards : List (Stage) := EarlyWalsh.expand (X) (guardProgram inv u large)
local notation "Z" => guards inv u large

theorem allTags : (live (Z)).Perm (EarlyWalsh.copies 81 (Serial.words (M))) := by
  rw [guards,expandLive _ _ _ (guardSelectors inv u large)]
  have h := (List.Perm.flatMap_right (fun l => [l,l,l]) (spineLive (Go) (M))).trans (EarlyWalsh.clone _ _)
  have q := (List.Perm.flatMap_right (fun l => [l,l,l,l,l,l,l,l,l]) h).trans (clone9 _ _)
  rw [List.flatMap_assoc] at q
  exact q

theorem spineCount : (live (X)).length = 3*3^(M) := by
  rw [(spineLive (Go) (M)).length_eq,copiesCount,Serial.wordCount]

theorem allFees : bill Port.Box.fee (Z) + 24*(Bank) = 366*3^(M)*(Bank) := by
  have e (i : Nat) (_ : i ≤ M) (l : Low) (b : Bool) : ((Go) i l b).fee = 4*(Bank) :=
    (layer_fee u large inv _ _ _ _).1
  rw [guards,expandBill _ _ _ (114*(Bank)) (fun l => (guardPrice inv u large l).1),
    spineCount,spineBill (Go) _ (fun _ => 4*(Bank)) (M) e]
  have q : (fun i : Nat => 3^i*(4*(Bank))) = (fun i => 4*(Bank)*3^i) := by
    funext i;exact Nat.mul_comm _ _
  rw [q,Serial.factor]
  have z := congrArg (· * (Bank)) (sums (M))
  grind

theorem allEarly : bill (Pay) (Z) = (Early) := by
  have e (i : Nat) (h : i ≤ M) (l : Low) (b : Bool) :
      (Pay) ((Go) i l b) = (Bank)*Meter.cost 10000 (EarlyWalsh.width u i) := by
    dsimp only;rw [EarlyWalsh.merged,(layer_fee u large inv _ _ _ _).2,Nat.min_eq_left h]
  rw [guards,expandBill _ _ _ _ (fun l => (guardPrice inv u large l).2),spineCount,
    spineBill (Go) (Pay) (fun i => (Bank)*Meter.cost 10000 (EarlyWalsh.width u i)) (M) e,Meter.early]
  have s : (fun i => 3^i*((Bank)*Meter.cost 10000 (EarlyWalsh.width u i))) =
      (fun i => (Bank)*Meter.term 10000 56 (G) (W) i) := by
    funext i
    rw [Nat.mul_left_comm]
    rfl
  rw [s,Serial.factor]
  change 4*((Bank)*_) + (3*3^(M))*(2*((Bank)*Meter.cost 10000 (EarlyWalsh.width u (M)))) =
    (Bank)*(4*_ + 6*(3^(M)*Meter.cost 10000 (EarlyWalsh.width u (M))))
  rw [Nat.mul_add (Bank),show 6=3*2 by decide]
  ac_rfl

theorem builtGuards :
    Serial.Implements (2*(G)) (Bank) (G) (inv.inv 1) 1 (Cost) id
      (fun src => (Z).foldl (Run) src)
      (Series.span (fun _ => (366+1)*Serial.scanFee u 0) 0 (1+(Over))) ((Early)+(Keys)) := by
  apply Serial.mount inv u large _ 366 (allTags inv u large) _ (Nat.le_of_eq (allEarly inv u large))
  change bill Port.Box.fee (Z) ≤ _
  refine Nat.le_trans (Nat.le_add_right _ (24*(Bank))) ?_
  rw [allFees,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (overheadRoom u large)

#print axioms allFees
#print axioms allTags
#print axioms allEarly
#print axioms builtGuards
end EntryClock.Instance.Copies.Track
end
