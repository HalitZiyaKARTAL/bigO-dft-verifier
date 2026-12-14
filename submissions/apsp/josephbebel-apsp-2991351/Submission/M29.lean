import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Subadditive
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Sublists
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Zify
import Mathlib.Topology.Instances.Real.Lemmas
import Submission.M17
import Submission.M26
import Submission.M28
import Submission.M4
import Submission.M5
import Submission.M6

set_option autoImplicit true
set_option maxHeartbeats 800000

section

/-!
Exact `F`-arithmetic mirror of `ActionReplay.coefficientsWith logInterval`
and of the mixture rows used by the price checker. Data that depends only on
an action (owner entropies, binomial terms, `omega`) is prepared once per
leaf in `Prep`, so the kernel shares it across all reference profiles.
-/

noncomputable section

namespace APSP.PriceCertificate.CertificateReflection

open APSP.PriceCertificate ActionReplay PriceTreeReplay

open private pt sub logTwo dot dotI omega groupCoefficients readAtom shellAtom readCoefficients
  tableCoefficients replicationAtom replicationIntervals startupBaseCoefficients from Submission.M5
open private zeroRows from Submission.M6

/-- Tangent lookup through the checked global table. -/
def fTan (n k : F) : FI × FI := fTangentWith tanTab n k

theorem fTan_val (n k : F) :
    ((fTan n k).1.val, (fTan n k).2.val) = tangentWith logInterval n.val k.val := by
  rw [fTan, fTangentWith_eq tanTab tanTab_ok]
  exact fTangent_val n k

/-- Owner entropies through the checked global table. -/
def fBinaryT (u : F) : FI := etab.eval fBinary u

theorem fBinaryT_eq (u : F) : fBinaryT u = fBinary u := ETree.eval_eq etab fBinary etab_ok u

@[simp] theorem val_fBinaryT (u : F) : (fBinaryT u).val = binaryWith logInterval u.val := by
  rw [fBinaryT_eq]; exact val_fBinary u

/-- Prefix binomial terms through the checked table of the concrete geometry. -/
def fBinT (c v d : F) : FI :=
  if F.eqb c binC && F.eqb v binV then btab.eval (fBin binC binV) d else fBin c v d

theorem fBinT_eq (c v d : F) : fBinT c v d = fBin c v d := by
  unfold fBinT
  split
  next h =>
    simp only [Bool.and_eq_true] at h
    rw [F.eq_of_eqb h.1, F.eq_of_eqb h.2]
    exact ETree.eval_eq btab _ btab_ok d
  next => rfl

/-- `g + s * q`, skipping the product when `q` is the grid zero and `g` is on the grid. -/
def FI.addMulPt (g : FI) (s : F) (q : FI) : FI :=
  if FI.onGrid g && FI.onGrid q && q.lo.num == 0 && q.hi.num == 0 then g else FI.add g (FI.mulPt s q)

theorem grid_round (n : Int) :
    roundDown ActionReplay.scale (⟨n, scaleDen⟩ : F).val = (⟨n, scaleDen⟩ : F).val ∧
      roundUp ActionReplay.scale (⟨n, scaleDen⟩ : F).val = (⟨n, scaleDen⟩ : F).val := by
  have h1 := F.val_down ⟨n, scaleDen⟩
  have h2 := F.val_up ⟨n, scaleDen⟩
  have hd : F.down ⟨n, scaleDen⟩ = ⟨n, scaleDen⟩ := by simp [F.down]
  have hu : F.up ⟨n, scaleDen⟩ = ⟨n, scaleDen⟩ := by simp [F.up, F.down, F.neg]
  rw [hd] at h1
  rw [hu] at h2
  exact ⟨h1.symm, h2.symm⟩

@[simp] theorem FI.val_addMulPt (g : FI) (s : F) (q : FI) :
    (FI.addMulPt g s q).val =
      Interval.add ActionReplay.scale g.val (Interval.mul ActionReplay.scale (Interval.point s.val) q.val) := by
  unfold FI.addMulPt
  split
  next h =>
    simp only [FI.onGrid, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6⟩ := h
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := g
    obtain ⟨⟨e, f⟩, ⟨i, j⟩⟩ := q
    simp only at h1 h2 h3 h4 h5 h6
    rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
      Nat.eq_of_beq_eq_true h4] at *
    subst h5 h6
    have hz : (⟨0, scaleDen⟩ : F).val = 0 := by simp [F.val]
    simp only [FI.val, hz, Interval.mul, Interval.point, Interval.add, Interval.enclose, mul_zero,
      min_self, max_self]
    have z1 : roundDown ActionReplay.scale 0 = 0 := by simp [roundDown]
    have z2 : roundUp ActionReplay.scale 0 = 0 := by simp [roundUp, roundDown]
    rw [z1, z2, add_zero, add_zero, (grid_round a).1, (grid_round c).2]
  next => simp


/-! ### Generic list homomorphisms -/

theorem foldl_hom {α β γ δ : Type} (v : α → γ) (w : β → δ) (f : α → β → α) (g : γ → δ → γ)
    (h : ∀ a b, v (f a b) = g (v a) (w b)) :
    ∀ (xs : List β) (s : α), v (xs.foldl f s) = (xs.map w).foldl g (v s)
  | [], _ => rfl
  | x :: xs, s => by simp only [List.foldl_cons, List.map_cons]; rw [foldl_hom v w f g h xs, h]


theorem zip_map_both {α β γ δ : Type} (f : α → γ) (g : β → δ) :
    ∀ (xs : List α) (ys : List β), (xs.map f).zip (ys.map g) = (xs.zip ys).map fun p => (f p.1, g p.2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by simp [zip_map_both f g xs ys]



/-- Interval multiplication by the point zero. -/
theorem mul_point_zero (b : Interval) :
    Interval.mul scale (Interval.point 0) b = ⟨0, 0⟩ := by
  simp [Interval.mul, Interval.point, Interval.enclose, roundDown, roundUp]

/-- Zero, stored on the rounding grid so that the grid fast paths apply. -/
def zeroI : FI := ⟨⟨0, scaleDen⟩, ⟨0, scaleDen⟩⟩

@[simp] theorem val_zeroI : zeroI.val = ⟨0, 0⟩ := by simp [zeroI, FI.val, F.val]

/-- Two, on the rounding grid. -/
def twoG : F := ⟨2 * 2^96, scaleDen⟩

@[simp] theorem val_twoG : twoG.val = 2 := by norm_num [twoG, F.val, scaleDen]

/-! ### Scalars -/

def fdot : List F → List F → F
  | x :: xs, y :: ys => F.norm (F.add (F.mul x y) (fdot xs ys))
  | _, _ => F.zero

theorem val_fdot : ∀ xs ys : List F, (fdot xs ys).val = dot (xs.map F.val) (ys.map F.val)
  | [], _ => by simp [fdot, dot]
  | _ :: _, [] => by simp [fdot, dot]
  | x :: xs, y :: ys => by
    simp only [fdot, F.val_norm, F.val_add, F.val_mul, val_fdot xs ys, dot, List.map_cons, List.zip_cons_cons,
      List.sum_cons]

def fOmega (a k : F) : F :=
  let large := F.max a (F.max F.one k)
  let small := F.min a (F.min F.one k)
  let middle := F.sub (F.sub (F.add (F.add a F.one) k) large) small
  F.add (F.add large middle)
    (F.div (F.pow (F.max F.zero (F.sub (F.mul (F.add large middle) small) (F.mul large middle))) 2)
      (F.mul (F.mul (F.mul ⟨4, 0⟩ large) middle) small))

theorem val_fOmega (a k : F) : (fOmega a k).val = omega a.val k.val := by
  have h4 : (⟨4, 0⟩ : F).val = 4 := by norm_num [F.val]
  simp [fOmega, omega, h4]

/-! ### Entropy tangents in the coefficient rows -/

def fGroup (c rp rs s0 : F) (mask u : List F) : List FI :=
  let t := fTan rp rs
  FI.add (FI.mulPt (F.sub c F.one) t.1) (FI.mulPt s0 (FI.add t.1 t.2)) ::
    (mask.zip u).map fun (m, ui) =>
      if m.num == 0 && ui.num == 0 then zeroI
      else FI.sub (FI.mulPt m t.1) (FI.mulPt ui (FI.add t.1 t.2))

theorem val_fGroup (c rp rs s0 : F) (mask u : List F) :
    (fGroup c rp rs s0 mask u).map FI.val =
      groupCoefficients logInterval c.val rp.val rs.val s0.val (mask.map F.val) (u.map F.val) := by
  have ht := fTan_val rp rs
  simp only [fGroup, groupCoefficients, ← ht, List.map_cons, List.zip_map, List.map_map]
  congr 1
  · simp [pt]
  · apply List.map_congr_left
    rintro ⟨m, ui⟩ _
    simp only [Function.comp_apply, Prod.map]
    split
    next h =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have hm : m.val = 0 := (F.val_eq_zero m).mpr h.1
      have hu : ui.val = 0 := (F.val_eq_zero ui).mpr h.2
      simp [hm, hu, pt, sub, mul_point_zero, Interval.add, Interval.neg, Interval.enclose,
        roundDown, roundUp]
    next => simp [pt, sub]

def fReadAtom (n ref u mask : F) (h : FI) : FI × FI :=
  if mask.num == 0 then (zeroI, zeroI)
  else
    let t := fTan n (F.add ref (F.mul u (F.sub n ref)))
    (FI.mulPt (F.mul mask n) (FI.sub (FI.add t.1 (FI.mulPt u t.2)) h),
      FI.mulPt mask (FI.add (FI.add (FI.mulPt (F.sub F.one u) t.2) h) (FI.point twoG)))

theorem val_fReadAtom (n ref u mask : F) :
    ((fReadAtom n ref u mask (fBinaryT u)).1.val, (fReadAtom n ref u mask (fBinaryT u)).2.val) =
      readAtom logInterval n.val ref.val u.val mask.val (binaryWith logInterval u.val) := by
  unfold fReadAtom readAtom
  split
  next h =>
    have hm : mask.val = 0 := (F.val_eq_zero mask).mpr (beq_iff_eq.mp h)
    simp [hm, pt, mul_point_zero]
  next =>
    have ht := fTan_val n (F.add ref (F.mul u (F.sub n ref)))
    simp only [F.val_add, F.val_mul, F.val_sub] at ht
    rw [← ht]
    simp [pt, sub, val_fBinaryT]

def fReadAtoms (sizes ref u mask : List F) : List (FI × FI) :=
  ((sizes.zip ref).zip ((u.zip (u.map fBinaryT)).zip mask)).map
    fun ((n, r), ((ui, h), m)) => fReadAtom n r ui m h

/-- The read row from shells `(n, ref)` and `((u, h), mask)`. -/
def fRead (sizes ref u mask : List F) : List FI :=
  let atoms := fReadAtoms sizes ref u mask
  (atoms.foldl (fun acc atom => FI.add acc atom.1) zeroI) :: atoms.map Prod.snd

theorem val_fReadAtoms : ∀ (sizes ref u mask : List F),
    (fReadAtoms sizes ref u mask).map (fun p => (p.1.val, p.2.val)) =
      (((sizes.map F.val).zip (ref.map F.val)).zip ((u.map F.val).zip (mask.map F.val))).map
        (shellAtom logInterval)
  | [], _, _, _ => by simp [fReadAtoms]
  | _ :: _, [], _, _ => by simp [fReadAtoms]
  | _ :: _, _ :: _, [], _ => by simp [fReadAtoms]
  | _ :: _, _ :: _, _ :: _, [] => by simp [fReadAtoms]
  | n :: ns, r :: rs, ui :: us, m :: ms => by
    have ih := val_fReadAtoms ns rs us ms
    simp only [fReadAtoms, List.map_cons, List.zip_cons_cons] at ih ⊢
    rw [ih]
    congr 1
    exact val_fReadAtom n r ui m

theorem val_fRead (sizes ref u mask : List F) :
    (fRead sizes ref u mask).map FI.val = readCoefficients logInterval
      (((sizes.map F.val).zip (ref.map F.val)).zip ((u.map F.val).zip (mask.map F.val))) := by
  simp only [fRead, readCoefficients, List.map_cons]
  rw [← val_fReadAtoms]
  congr 1
  · rw [foldl_hom FI.val (fun p : FI × FI => (p.1.val, p.2.val)) _
      (fun acc (atom : Interval × Interval) => Interval.add scale acc atom.1)
      (fun a b => FI.val_add a b.1)]
    rw [val_zeroI]
    rfl
  · simp only [List.map_map]
    rfl

def fTable (c v d p : F) (depth : Nat) (bin : FI) (mask : List F) : FI × List FI :=
  if Nat.beq depth 0 then (zeroI, mask.map fun _ => zeroI)
  else
    let t := fTan (F.sub c d) p
    (FI.sub (FI.add (FI.add bin (FI.mulPt (F.sub c d) t.1)) (FI.mulPt (F.sub F.one d) t.2))
        (FI.point (F.mul F.two v)),
      mask.map fun m => if m.num == 0 then zeroI else FI.mulPt m (FI.sub (FI.point twoG) t.2))

theorem val_fTable (c v d p : F) (depth : Nat) (mask : List F) :
    let r := fTable c v d p depth (fBin c v d) mask
    (r.1.val, r.2.map FI.val) =
      tableCoefficients logInterval c.val v.val d.val p.val depth (mask.map F.val) := by
  intro r
  unfold r fTable tableCoefficients
  cases depth with
  | zero =>
    simp only [Nat.beq, ite_true]
    simp [pt, Interval.point, List.map_map, Function.comp_def]
  | succ n =>
    have hb : Nat.beq (n+1) 0 = false := rfl
    have hd : ¬ (n+1 = 0) := by omega
    rw [hb, if_neg Bool.false_ne_true, if_neg hd]
    have ht := fTan_val (F.sub c d) p
    simp only [F.val_sub] at ht
    rw [← ht]
    dsimp only
    rw [Prod.mk.injEq]
    constructor
    · simp [fBin, val_fBinomial, pt, sub, F.val_one]
    · simp only [List.map_map]
      apply List.map_congr_left
      intro m _
      simp only [Function.comp_apply]
      split
      next h =>
        have hm : m.val = 0 := (F.val_eq_zero m).mpr (beq_iff_eq.mp h)
        simp [hm, pt, mul_point_zero]
      next => simp [pt, sub]

def fRepl (t : FI × FI) (m ui : F) (h : FI) : FI :=
  if m.num == 0 && ui.num == 0 then zeroI
  else FI.sub (FI.add (FI.mulPt m t.1) (FI.mulPt ui t.2)) h

def fDotI (a : List F) (b : List FI) : FI :=
  (a.zip b).foldl (fun s (x, y) => FI.addMulPt s x y) zeroI

theorem val_fDotI (a : List F) (b : List FI) :
    (fDotI a b).val = dotI (a.map F.val) (b.map FI.val) := by
  unfold fDotI dotI
  rw [foldl_hom FI.val (fun p : F × FI => (p.1.val, p.2.val)) _
    (fun s (xy : ℚ × Interval) => Interval.add scale s (Interval.mul scale (pt xy.1) xy.2))
    (fun s xy => by simp [pt])]
  simp only [zip_map_both, List.map_map, val_zeroI]
  rfl

def fStartup (c v d p w : F) (depth : Nat) (sizes mask u : List F) (bin : FI) (allEq : Bool) :
    List FI :=
  let tb := fTable c v d p depth bin mask
  if allEq then tb.1 :: tb.2
  else
    let t := fTan p w
    let extra := (mask.zip (u.zip (u.map fBinaryT))).map fun (m, (ui, h)) => fRepl t m ui h
    FI.add tb.1 (fDotI sizes extra) :: List.zipWith FI.sub tb.2 extra

theorem val_fReplList (p w : F) : ∀ (mask u : List F),
    ((mask.zip (u.zip (u.map fBinaryT))).map fun (m, (ui, h)) =>
        fRepl (fTan p w) m ui h).map FI.val =
      replicationIntervals logInterval p.val w.val (mask.map F.val) (u.map F.val)
  | [], _ => by simp [replicationIntervals]
  | _ :: _, [] => by simp [replicationIntervals]
  | m :: ms, ui :: us => by
    have ih := val_fReplList p w ms us
    have ht := fTan_val p w
    unfold replicationIntervals at ih ⊢
    simp only [List.map_cons, List.zip_cons_cons]
    rw [ih]
    congr 1
    simp only [fRepl, replicationAtom, ← ht]
    split
    next h =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have hm : m.val = 0 := (F.val_eq_zero m).mpr h.1
      have hu : ui.val = 0 := (F.val_eq_zero ui).mpr h.2
      simp [hm, hu, pt, sub, mul_point_zero, val_fBinaryT, binaryWith, entropyInterval,
        Interval.div, Interval.add, Interval.neg, Interval.enclose, roundDown, roundUp]
    next => simp [pt, sub, val_fBinaryT]

theorem val_fStartup (c v d p w : F) (depth : Nat) (sizes mask u : List F) (owners : List ℚ) :
    (fStartup c v d p w depth sizes mask u (fBin c v d)
        (owners.all (· == owners.headD 0))).map FI.val =
      startupBaseCoefficients logInterval c.val v.val d.val p.val w.val depth (sizes.map F.val)
        (mask.map F.val) (u.map F.val) owners := by
  have htab := val_fTable c v d p depth mask
  unfold fStartup startupBaseCoefficients
  dsimp only at htab
  rw [← htab]
  split
  next h => simp [h]
  next h =>
    simp only [h, Bool.false_eq_true, ite_false]
    have ht := fTan_val p w
    have hextra := val_fReplList p w mask u
    simp only [List.map_cons, FI.val_add, val_fDotI, hextra, List.map_zipWith]
    congr 1
    rw [← hextra, List.zipWith_map]
    simp [sub]

/-! ### Actions -/

structure Prep where
  depth : Nat
  u : List F
  mask : List F
  d : F
  bin : FI
  allEq : Bool
  W : F
  a : F
  k : F
  weight : F

def mkPrep (sizes : List F) (c v xi : F) (act : Action) : Prep :=
  let owners := act.owners.map F.ofRat
  let d := F.norm (fsum (sizes.take act.depth))
  { depth := act.depth
    u := List.replicate act.depth F.zero ++ owners
    mask := List.replicate act.depth F.zero ++ List.replicate owners.length F.one
    d := d
    bin := fBinT c v d
    allEq := act.owners.all (· == act.owners.headD 0)
    W := F.norm (F.add (F.norm (fOmega (F.ofRat act.a) (F.ofRat act.k))) xi)
    a := F.ofRat act.a
    k := F.ofRat act.k
    weight := F.ofRat act.weight }

def fZipAdd (s : F) (xs ys : List FI) : List FI :=
  List.zipWith (fun g q => FI.addMulPt g s q) xs ys

theorem val_fZipAdd (s : F) (xs ys : List FI) :
    (fZipAdd s xs ys).map FI.val =
      List.zipWith (fun g q => Interval.add scale g (Interval.mul scale (pt s.val) q))
        (xs.map FI.val) (ys.map FI.val) := by
  simp [fZipAdd, List.map_zipWith, List.zipWith_map, pt]

def fCoeffs (sizes ref : List F) (c v : F) (P : Prep) : List (List FI) :=
  let privateMass := List.zipWith F.sub sizes ref
  let p := fdot P.mask privateMass
  let x := fdot P.mask ref
  let w := fdot P.u privateMass
  let startupBase := fStartup c v P.d p w P.depth sizes P.mask P.u P.bin P.allEq
  let z := fGroup c (F.norm (F.add (F.add (F.sub c F.one) x) w)) w (fdot sizes P.u) P.mask P.u
  [fZipAdd (F.norm (F.sub (F.sub P.W P.k) F.one)) startupBase z,
   fZipAdd (F.norm (F.sub (F.sub P.W P.k) P.a)) (fRead sizes ref P.u P.mask) z,
   z.map (FI.mulPt P.k)]

theorem map_mulPt_val (k : F) (z : List FI) :
    (z.map (FI.mulPt k)).map FI.val = (z.map FI.val).map (fun q => Interval.mul scale (pt k.val) q) := by
  simp [List.map_map, Function.comp_def, pt]

theorem val_fCoeffs (sizes ref : List F) (c v xi : F) (act : Action) :
    (fCoeffs sizes ref c v (mkPrep sizes c v xi act)).map (·.map FI.val) =
      coefficientsWith logInterval (sizes.map F.val) (ref.map F.val) c.val v.val act.depth
        act.owners act.a act.k xi.val := by
  have hu : (mkPrep sizes c v xi act).u.map F.val = List.replicate act.depth 0 ++ act.owners := by
    simp [mkPrep, List.map_map, Function.comp_def]
  have hmask : (mkPrep sizes c v xi act).mask.map F.val =
      List.replicate act.depth (0 : ℚ) ++ List.replicate act.owners.length 1 := by
    simp [mkPrep]
  have hd : (mkPrep sizes c v xi act).d.val = ((sizes.map F.val).take act.depth).sum := by
    simp [mkPrep, List.map_take]
  have hW : (mkPrep sizes c v xi act).W.val = omega act.a act.k + xi.val := by
    simp [mkPrep, val_fOmega]
  have hk : (mkPrep sizes c v xi act).k.val = act.k := by simp [mkPrep]
  have ha : (mkPrep sizes c v xi act).a.val = act.a := by simp [mkPrep]
  have hdepth : (mkPrep sizes c v xi act).depth = act.depth := rfl
  have hbin : (mkPrep sizes c v xi act).bin = fBin c v (mkPrep sizes c v xi act).d :=
    fBinT_eq c v _
  have hall : (mkPrep sizes c v xi act).allEq = act.owners.all (· == act.owners.headD 0) := rfl
  have hpm : (List.zipWith F.sub sizes ref).map F.val =
      List.zipWith (· - ·) (sizes.map F.val) (ref.map F.val) := by
    rw [List.map_zipWith, List.zipWith_map]
    simp
  unfold fCoeffs coefficientsWith
  simp only [List.map_cons, List.map_nil]
  rw [val_fZipAdd, val_fZipAdd, hbin, hall, val_fStartup, val_fGroup, val_fRead, map_mulPt_val,
    val_fGroup]
  simp only [val_fdot, hu, hmask, hpm, hd, hW, hk, ha, hdepth, F.val_add, F.val_sub, F.val_one,
    F.val_norm]

/-! ### Mixture rows -/

def fZeroRows (n : Nat) : List (List FI) := List.replicate 3 (List.replicate (n+1) zeroI)

def fAddWeightedRows (weight : F) (acc atom : List (List FI)) : List (List FI) :=
  List.zipWith (fun l r => List.zipWith (fun x y => FI.addMulPt x weight y) l r) acc atom

def fMixRows (n : Nat) (atoms : List (F × List (List FI))) : List (List FI) :=
  atoms.foldl (fun acc (weight, atom) => fAddWeightedRows weight acc atom) (fZeroRows n)

def rowsVal (rows : List (List FI)) : List (List Interval) := rows.map (·.map FI.val)

theorem val_fAddWeightedRows (weight : F) (acc atom : List (List FI)) :
    rowsVal (fAddWeightedRows weight acc atom) =
      addWeightedRows weight.val (rowsVal acc) (rowsVal atom) := by
  simp [rowsVal, fAddWeightedRows, addWeightedRows, addWeightedRow, List.map_zipWith,
    List.zipWith_map, pt]

theorem val_fMixRows (n : Nat) (atoms : List (F × List (List FI))) :
    rowsVal (fMixRows n atoms) =
      mixRows n (atoms.map fun (w, rows) => (w.val, rowsVal rows)) := by
  unfold fMixRows mixRows
  rw [foldl_hom rowsVal (fun (p : F × List (List FI)) => (p.1.val, rowsVal p.2)) _
    (fun acc (p : ℚ × List (List Interval)) => addWeightedRows p.1 acc p.2)
    (fun acc p => val_fAddWeightedRows p.1 acc p.2)]
  congr 1
  simp [rowsVal, fZeroRows, zeroRows, Interval.point]

/-- Per-leaf context computed once: converted geometry and per-action preparations. -/
structure LeafCtx where
  sizes : List F
  c : F
  v : F
  preps : List Prep

def mkLeafCtx (g : Geometry) (actions : List Action) : LeafCtx :=
  let sizes := g.sizes.map F.ofRat
  let c := F.ofRat g.c
  let v := F.ofRat g.v
  ⟨sizes, c, v, actions.map (mkPrep sizes c v (F.ofRat g.xi))⟩

def fLeafRows (ctx : LeafCtx) (reference : List ℚ) : List (List FI) :=
  let ref := reference.map F.ofRat
  fMixRows ctx.sizes.length (ctx.preps.map fun P => (P.weight, fCoeffs ctx.sizes ref ctx.c ctx.v P))

theorem val_fLeafRows (g : Geometry) (actions : List Action) (reference : List ℚ) :
    rowsVal (fLeafRows (mkLeafCtx g actions) reference) =
      mixRows g.sizes.length (actions.map (actionAtomWith logInterval g reference)) := by
  have hs : (g.sizes.map F.ofRat).map F.val = g.sizes := by
    simp [List.map_map, Function.comp_def]
  have hr : (reference.map F.ofRat).map F.val = reference := by
    simp [List.map_map, Function.comp_def]
  simp only [fLeafRows, mkLeafCtx, val_fMixRows, List.map_map, List.length_map]
  congr 1
  apply List.map_congr_left
  intro act _
  simp only [Function.comp_apply, actionAtomWith, mkPrep, F.val_ofRat]
  congr 1
  have := val_fCoeffs (g.sizes.map F.ofRat) (reference.map F.ofRat) (F.ofRat g.c) (F.ofRat g.v)
    (F.ofRat g.xi) act
  rw [hs, hr, F.val_ofRat, F.val_ofRat, F.val_ofRat] at this
  exact this

end APSP.PriceCertificate.CertificateReflection

end
end

section

/-!
Kernel-reflection checker for the concrete dual price certificate.

`fastAt` walks the price partition like `checkDecodedAt`, recomputing every
clip, but checks each leaf vertex with the sorting-free dual threshold test
(`checkVertexThreshold`).  Its only extra input is a hint tree giving one
rational threshold per polygon vertex.  Acceptance implies acceptance of the
original `checkDecodedAt`, so a kernel evaluation of `fastAt` on concrete
data proves `checkDecoded`.
-/

noncomputable section

namespace APSP.PriceCertificate.CertificateReflection

open APSP.PriceCertificate PriceTreeReplay ActionReplay

open private leafActions referenceAt from Submission.M6

/-- Per-vertex threshold hints, shaped like the price partition. -/
inductive Hints where
  | leaf (thresholds : List ℚ)
  | cut (inside outside : Hints)
  | skip

/-- Interval rows of a leaf mixture at one reference profile. -/
def leafRows (g : Geometry) (actions : List Action) (reference : List ℚ) : List (List Interval) :=
  mixRows g.sizes.length (actions.map (actionAtomWith logInterval g reference))

theorem fLeafRows_eq (g : Geometry) (actions : List Action) (reference : List ℚ) :
    rowsVal (fLeafRows (mkLeafCtx g actions) reference) = leafRows g actions reference :=
  val_fLeafRows g actions reference

def fastVertex (ctx : LeafCtx) (g : Geometry) (node : ReplayLeaf)
    (actions : List Action) (price : List ℚ) (threshold : ℚ) : Bool :=
  match referenceAt node price with
  | .ok r => checkVertexThreshold g actions price r (rowsVal (fLeafRows ctx r)) threshold
  | .error _ => false

def fastVertices (ctx : LeafCtx) (g : Geometry) (node : ReplayLeaf)
    (actions : List Action) : List (List ℚ) → List ℚ → Bool
  | [], _ => true
  | p :: ps, t :: ts => fastVertex ctx g node actions p t && fastVertices ctx g node actions ps ts
  | _ :: _, [] => false

def fastLeaf (g : Geometry) (node : ReplayLeaf)
    (polygon : List (List ℚ)) (thresholds : List ℚ) : Bool :=
  match leafActions g node with
  | .ok actions => fastVertices (mkLeafCtx g actions) g node actions polygon thresholds
  | .error _ => false

def fastAt (g : Geometry) : ReplayTree → Hints → List (List ℚ) → Bool
  | _, _, [] => true
  | .leaf node, .leaf ts, polygon => fastLeaf g node polygon ts
  | .cut normal inside outside, .cut hi ho, polygon =>
    match checkedClip polygon normal (-1), checkedClip polygon normal 1 with
    | .ok left, .ok right => fastAt g inside hi left && fastAt g outside ho right
    | _, _ => false
  | _, _, _ => false

theorem fastVertex_sound (g : Geometry) (node : ReplayLeaf) (actions : List Action)
    (hact : leafActions g node = .ok actions) (price : List ℚ) (t : ℚ)
    (h : fastVertex (mkLeafCtx g actions) g node actions price t = true) :
    checkLeafVertex g node price = true := by
  unfold fastVertex at h
  split at h
  next r href =>
    rw [fLeafRows_eq] at h
    exact checkLeafVertexFromAtoms_sound g node price r actions _ hact href rfl
      (checkVertexAtoms_of_mixed _ _ _ _ _ _ rfl (checkVertexThreshold_sound _ _ _ _ _ _ h))
  next => contradiction

theorem fastVertices_sound (g : Geometry) (node : ReplayLeaf) (actions : List Action)
    (hact : leafActions g node = .ok actions) :
    ∀ (polygon : List (List ℚ)) (ts : List ℚ),
      fastVertices (mkLeafCtx g actions) g node actions polygon ts = true →
      ∀ p ∈ polygon, checkLeafVertex g node p = true
  | [], _, _ => by simp
  | p :: ps, t :: ts, h => by
    simp only [fastVertices, Bool.and_eq_true] at h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact fastVertex_sound g node actions hact q t h.1
    · exact fastVertices_sound g node actions hact ps ts h.2 q hq
  | _ :: _, [], h => by simp [fastVertices] at h




/-! ### Per-group composition

Kernel checks slow down superlinearly with the amount of work in one
declaration, so each reference group of a leaf is checked in its own theorem
and the groups are reassembled here. -/

theorem fastLeaf_vertices (g : Geometry) (node : ReplayLeaf) (polygon : List (List ℚ))
    (ts : List ℚ) (h : fastLeaf g node polygon ts = true) :
    ∀ p ∈ polygon, checkLeafVertex g node p = true := by
  unfold fastLeaf at h
  split at h
  next actions hact => exact fastVertices_sound g node actions hact polygon ts h
  next => contradiction

theorem forall_append {C : List ℚ → Prop} {P Q : List (List ℚ)}
    (hP : ∀ p ∈ P, C p) (hQ : ∀ p ∈ Q, C p) : ∀ p ∈ P ++ Q, C p := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact hP p h
  · exact hQ p h

theorem leaf_cover (g : Geometry) (node : ReplayLeaf) (polygon S : List (List ℚ))
    (hS : ∀ p ∈ S, checkLeafVertex g node p = true)
    (hsub : polygon.all (fun p => S.contains p) = true) :
    checkDecodedAt g (.leaf node) polygon = true := by
  apply checkDecodedAt_leaf
  intro p hp
  have := List.all_eq_true.mp hsub p hp
  exact hS p (List.elem_iff.mp this)


end APSP.PriceCertificate.CertificateReflection

end
end

section

/-!
Kernel-friendly table lookups (tangent trie, entropy and binomial tables)
and list fusions used by the row mirror.
-/

noncomputable section

namespace APSP.PriceCertificate.CertificateReflection.K

open APSP.PriceCertificate CertificateReflection

/-! ### Grid multiply-accumulate -/

def iaddMulPt (g : FI) (s : F) (q : FI) : FI :=
  (kif kand (kand (kand (ionGrid g) (ionGrid q)) (iz q.lo.num)) (iz q.hi.num) then g else (iaddI g (imulPt s q)))

@[simp] theorem iaddMulPt_eq (g : FI) (s : F) (q : FI) : iaddMulPt g s q = FI.addMulPt g s q := by
  unfold iaddMulPt FI.addMulPt
  simp only [kif_eq, kand_eq, kcond_and, kite_and]
  simp only [ionGrid_eq, iz_eq, iaddI_eq, imulPt_eq]
  cases FI.onGrid g && FI.onGrid q && q.lo.num == 0 && q.hi.num == 0 <;> simp

/-! ### Fused list traversals -/

def lzw4 {α β γ δ ε : Type} (f : α → β → γ → δ → ε) (a : List α) :
    List β → List γ → List δ → List ε :=
  List.rec (fun _ _ _ => []) (fun x _ r bs cs ds =>
    List.rec (motive := fun _ => List ε) [] (fun b bs _ =>
      List.rec (motive := fun _ => List ε) [] (fun c cs _ =>
        List.rec (motive := fun _ => List ε) [] (fun d ds _ => f x b c d :: r bs cs ds) ds) cs) bs) a

def lfold2 {α β γ : Type} (f : α → β → γ → α) (a : List β) : List γ → α → α :=
  List.rec (fun _ s => s) (fun x _ r ys s => List.rec (motive := fun _ => α) s (fun y ys _ => r ys (f s x y)) ys) a

theorem zip_map_pair {α β γ : Type} (f : α → β → γ) (l : List α) (m : List β) :
    ((l.zip m).map fun (p : α × β) => f p.1 p.2) = List.zipWith f l m := by
  induction l generalizing m with
  | nil => rfl
  | cons x xs ih => cases m <;> simp_all

theorem zip3_map {α β γ ε : Type} (g : β → γ) (f : α → β → γ → ε) (a : List α) (c : List β) :
    ((a.zip (c.zip (c.map g))).map fun (p : α × β × γ) => f p.1 p.2.1 p.2.2) =
      List.zipWith (fun x y => f x y (g y)) a c := by
  induction a generalizing c with
  | nil => rfl
  | cons x xs ih => cases c <;> simp_all

theorem zip4_map {α β γ δ ε ζ : Type} (g : γ → δ)
    (F : α → β → γ → ε → δ → ζ) (a : List α) (b : List β) (c : List γ) (d : List ε) :
    (((a.zip b).zip ((c.zip (c.map g)).zip d)).map
        fun (p : (α × β) × ((γ × δ) × ε)) => F p.1.1 p.1.2 p.2.1.1 p.2.2 p.2.1.2) =
      lzw4 (fun x y z w => F x y z w (g z)) a b c d := by
  induction a generalizing b c d with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      cases c with
      | nil => rfl
      | cons z zs =>
        cases d with
        | nil => rfl
        | cons w ws =>
          simp only [List.zip_cons_cons, List.map_cons]
          rw [ih]; rfl

theorem lfold2_eq {α β γ : Type} (f : α → β → γ → α) (a : List β) (b : List γ) (s : α) :
    ((a.zip b).foldl (fun s (p : β × γ) => f s p.1 p.2) s) = lfold2 f a b s := by
  induction a generalizing b s with
  | nil => rfl
  | cons x xs ih => cases b <;> simp_all [lfold2]

/-! ### Tangent trie -/

noncomputable def kOGet (t : OTrie) : Nat → Option (FI × FI) :=
  OTrie.rec (motive := fun _ => Nat → Option (FI × FI)) (fun _ => Option.none)
    (fun v i => (kif Nat.beq i 0 then (some v) else Option.none))
    (fun _ _ gl gr i => (kif Nat.beq (Nat.mod i 2) 0 then (gl (Nat.div i 2)) else (gr (Nat.div i 2)))) t

theorem kOGet_eq (t : OTrie) (i : Nat) : kOGet t i = t.get i := by
  induction t generalizing i with
  | none => rfl
  | leaf v => show (kif _ then _ else _) = _; simp [OTrie.get, kif_eq, Bool.cond_eq_ite]
  | node l r ihl ihr =>
    show (kif _ then kOGet l _ else kOGet r _) = _
    rw [ihl, ihr]; simp only [kif_eq, OTrie.get, kif_eq, kand_eq, kcond_and, kite_and, Bool.cond_eq_ite, Nat.beq_eq]; rfl

def kclamp : Int → Nat
  | .ofNat m => (kif Nat.ble m 0 then 1 else ((kif Nat.ble 65535 m then 65535 else m)))
  | .negSucc _ => 1

theorem kclamp_eq (z : Int) : kclamp z = (max 1 (min 65535 z)).toNat := by
  cases z with
  | ofNat m =>
    simp only [kclamp, kif_eq, kand_eq, kcond_and, kite_and, Bool.cond_eq_ite]
    split <;> rename_i h1
    · simp at h1; subst h1; rfl
    · split <;> rename_i h2
      · simp [Int.ofNat_eq_natCast] at h1 h2 ⊢; omega
      · simp [Int.ofNat_eq_natCast] at h1 h2 ⊢; omega
  | negSucc m => simp only [kclamp]; omega

def kTanIdx (n k : F) : Nat :=
  (kif iz n.num then 32768 else (kclamp (ffloor (fadd (fdiv (fmul ⟨65536, 0⟩ k) n) ⟨1, 1⟩))))

theorem kTanIdx_eq (n k : F) : kTanIdx n k = (fTangentIdx n k).toNat := by
  unfold kTanIdx fTangentIdx
  rw [iz_eq]
  cases n.num == 0
  · simp [kclamp_eq]
  · rfl

noncomputable def kTan (n k : F) : FI × FI :=
  match kOGet tanTab (kTanIdx n k) with
  | some v => v
  | Option.none => fTangent n k

@[simp] theorem kTan_eq (n k : F) : kTan n k = fTan n k := by
  unfold kTan fTan fTangentWith
  rw [kOGet_eq, kTanIdx_eq]
  generalize tanTab.get _ = o; cases o <;> rfl

/-! ### Entropy and binomial tables -/

def kEFind (k : Nat) (q : F) (es : List (Nat × F × FI)) : Option FI :=
  List.rec Option.none (fun e _ r => (kif kand (Nat.beq e.1 k) (feqb e.2.1 q) then (some e.2.2) else r)) es

theorem kEFind_eq (k : Nat) (q : F) (es : List (Nat × F × FI)) :
    kEFind k q es = ETree.find k q es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    show (kif _ then _ else kEFind k q es) = _
    rw [ih, feqb_eq]; simp [kif_eq, kcond_and, kite_and, ETree.find, kif_eq, kand_eq, kcond_and, kite_and, Bool.cond_eq_ite]

noncomputable def kEGet (t : ETree) : Nat → F → Option FI :=
  ETree.rec (motive := fun _ => Nat → F → Option FI) (fun _ _ => Option.none)
    (fun key _ _ gl gr k q => (kif Nat.blt k key then (gl k q) else (gr k q)))
    (fun es k q => kEFind k q es) t

theorem kEGet_eq (t : ETree) (k : Nat) (q : F) : kEGet t k q = t.get k q := by
  induction t with
  | none => rfl
  | branch key l r ihl ihr =>
    show (kif _ then kEGet l k q else kEGet r k q) = _
    rw [ihl, ihr]; simp [kif_eq, ETree.get, kif_eq, kand_eq, kcond_and, kite_and, Bool.cond_eq_ite]
  | chunk es => exact kEFind_eq k q es

def kekey (x : F) : Nat := Nat.add (Nat.mul x.den 18446744073709551616) (Int.toNat x.num)

theorem kekey_eq (x : F) : kekey x = ekey x := by
  simp [kekey, ekey]

noncomputable def kEEval (t : ETree) (f : F → FI) (q : F) : FI :=
  match kEGet t (kekey q) q with
  | some v => v
  | Option.none => f q

@[simp] theorem kEEval_eq (t : ETree) (f : F → FI) (q : F) : kEEval t f q = t.eval f q := by
  unfold kEEval ETree.eval; rw [kEGet_eq, kekey_eq]
  generalize t.get _ _ = o; cases o <;> rfl

noncomputable def kBinaryT (u : F) : FI := kEEval etab fBinary u

@[simp] theorem kBinaryT_eq (u : F) : kBinaryT u = fBinaryT u := by simp [kBinaryT, fBinaryT]

noncomputable def kBinT (c v d : F) : FI :=
  (kif kand (feqb c binC) (feqb v binV) then (kEEval btab (fBin binC binV) d) else (fBin c v d))

@[simp] theorem kBinT_eq (c v d : F) : kBinT c v d = fBinT c v d := by
  unfold kBinT fBinT; simp [kif_eq, kand_eq, kcond_and, kite_and, Bool.cond_eq_ite]

end APSP.PriceCertificate.CertificateReflection.K

end
end

section

/-!
Kernel-friendly mirror of the coefficient rows (`fCoeffs`) and the leaf
mixture (`fLeafRows`), proved equal to the originals.
-/

noncomputable section

namespace APSP.PriceCertificate.CertificateReflection.K

open APSP.PriceCertificate CertificateReflection ActionReplay PriceTreeReplay

theorem isubI_fun : isubI = FI.sub := by funext a b; exact isubI_eq a b

def kzeroI : FI := ⟨⟨.ofNat 0, SD⟩, ⟨.ofNat 0, SD⟩⟩

@[simp] theorem kzeroI_eq : kzeroI = zeroI := by simp [kzeroI, zeroI, SD_eq]

def ktwoG : F := ⟨.ofNat 158456325028528675187087900672, SD⟩

@[simp] theorem ktwoG_eq : ktwoG = twoG := by simp [ktwoG, twoG, SD_eq]

def kdot (xs : List F) : List F → F :=
  List.rec (fun _ => kzero)
    (fun x _ r ys => List.rec (motive := fun _ => F) kzero (fun y ys _ => fnorm (fadd (fmul x y) (r ys))) ys) xs

@[simp] theorem kdot_eq (xs ys : List F) : kdot xs ys = fdot xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => show fnorm (fadd (fmul x y) (kdot xs ys)) = _; rw [ih]; simp [fdot]

def kfsum (xs : List F) : F := List.rec kzero (fun x _ r => fadd x r) xs

@[simp] theorem kfsum_eq (xs : List F) : kfsum xs = fsum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => show fadd x (kfsum xs) = _; rw [ih]; simp [fsum]

noncomputable def kGroup (c rp rs s0 : F) (mask u : List F) : List FI :=
  let t := kTan rp rs
  let t12 := iaddI t.1 t.2
  iaddI (imulPt (fsub c kone) t.1) (imulPt s0 t12) ::
    lzw (fun m ui => (kif kand (iz m.num) (iz ui.num) then kzeroI else (isubI (imulPt m t.1) (imulPt ui t12))))
      mask u

attribute [local simp] kif_eq kand_eq kcond_and kite_and Bool.cond_eq_ite

@[simp] theorem kGroup_eq (c rp rs s0 : F) (mask u : List F) :
    kGroup c rp rs s0 mask u = fGroup c rp rs s0 mask u := by
  have h := zip_map_pair (fun m ui => if (m.num == 0 && ui.num == 0) = true then zeroI
    else (FI.mulPt m (fTan rp rs).1).sub (FI.mulPt ui ((fTan rp rs).1.add (fTan rp rs).2))) mask u
  beta_reduce at h
  simp only [kGroup, fGroup, kTan_eq, iaddI_eq, imulPt_eq, fsub_eq, kone_eq, lzw_eq, iz_eq,
    isubI_eq, kzeroI_eq, kif_eq, kand_eq, kcond_and, kite_and, Bool.cond_eq_ite]
  rw [h]

noncomputable def kReadAtom (n ref u mask : F) (h : FI) : FI × FI :=
  (kif iz mask.num then (kzeroI, kzeroI) else (let t := kTan n (fadd ref (fmul u (fsub n ref)))
     (imulPt (fmul mask n) (isubI (iaddI t.1 (imulPt u t.2)) h),
      imulPt mask (iaddI (iaddI (imulPt (fsub kone u) t.2) h) (FI.point ktwoG)))))

@[simp] theorem kReadAtom_eq (n ref u mask : F) (h : FI) :
    kReadAtom n ref u mask h = fReadAtom n ref u mask h := by
  simp only [kReadAtom, fReadAtom, kTan_eq, iaddI_eq, imulPt_eq, fsub_eq, kone_eq, iz_eq,
    isubI_eq, kzeroI_eq, fadd_eq, fmul_eq, ktwoG_eq, kif_eq, kand_eq, kcond_and, kite_and, Bool.cond_eq_ite]

noncomputable def kRead (sizes ref u mask : List F) : List FI :=
  let atoms := lzw4 (fun n r ui m => kReadAtom n r ui m (kBinaryT ui)) sizes ref u mask
  lfoldl (fun acc atom => iaddI acc atom.1) atoms kzeroI :: lmap Prod.snd atoms

@[simp] theorem kRead_eq (sizes ref u mask : List F) : kRead sizes ref u mask = fRead sizes ref u mask := by
  have h := zip4_map fBinaryT (fun n r ui m h => fReadAtom n r ui m h) sizes ref u mask
  simp only [kRead, fRead, fReadAtoms, kReadAtom_eq, kBinaryT_eq, lfoldl_eq, lmap_eq,
    iaddI_eq, kzeroI_eq]
  rw [← h]

noncomputable def kTable (c v d p : F) (depth : Nat) (bin : FI) (mask : List F) : FI × List FI :=
  (kif Nat.beq depth 0 then (kzeroI, lmap (fun _ => kzeroI) mask) else (let t := kTan (fsub c d) p
     (isubI (iaddI (iaddI bin (imulPt (fsub c d) t.1)) (imulPt (fsub kone d) t.2))
        (FI.point (fmul F.two v)),
      lmap (fun m => (kif iz m.num then kzeroI else (imulPt m (isubI (FI.point ktwoG) t.2)))) mask)))

@[simp] theorem kTable_eq (c v d p : F) (depth : Nat) (bin : FI) (mask : List F) :
    kTable c v d p depth bin mask = fTable c v d p depth bin mask := by
  simp only [kTable, fTable, kTan_eq, iaddI_eq, imulPt_eq, fsub_eq, kone_eq, iz_eq,
    isubI_eq, kzeroI_eq, fmul_eq, ktwoG_eq, lmap_eq, kif_eq, kand_eq, kcond_and, kite_and, Bool.cond_eq_ite]

def kRepl (t : FI × FI) (m ui : F) (h : FI) : FI :=
  (kif kand (iz m.num) (iz ui.num) then kzeroI else (isubI (iaddI (imulPt m t.1) (imulPt ui t.2)) h))

@[simp] theorem kRepl_eq (t : FI × FI) (m ui : F) (h : FI) : kRepl t m ui h = fRepl t m ui h := by
  simp only [kRepl, fRepl, iz_eq, kzeroI_eq, isubI_eq, iaddI_eq, imulPt_eq, kif_eq, kand_eq, kcond_and, kite_and, Bool.cond_eq_ite]

def kDotI (a : List F) (b : List FI) : FI := lfold2 (fun s x y => iaddMulPt s x y) a b kzeroI

@[simp] theorem kDotI_eq (a : List F) (b : List FI) : kDotI a b = fDotI a b := by
  simp only [kDotI, fDotI, ← lfold2_eq, iaddMulPt_eq, kzeroI_eq]

noncomputable def kStartup (c v d p w : F) (depth : Nat) (sizes mask u : List F) (bin : FI)
    (allEq : Bool) : List FI :=
  let tb := kTable c v d p depth bin mask
  (kif allEq then (tb.1 :: tb.2) else (let t := kTan p w
     let extra := lzw (fun m ui => kRepl t m ui (kBinaryT ui)) mask u
     iaddI tb.1 (kDotI sizes extra) :: lzw isubI tb.2 extra))

@[simp] theorem kStartup_eq (c v d p w : F) (depth : Nat) (sizes mask u : List F) (bin : FI)
    (allEq : Bool) :
    kStartup c v d p w depth sizes mask u bin allEq = fStartup c v d p w depth sizes mask u bin allEq := by
  have h := zip3_map fBinaryT (fun m ui h => fRepl (fTan p w) m ui h) mask u
  simp only [kStartup, fStartup, kTable_eq, kTan_eq, kRepl_eq, kBinaryT_eq, kDotI_eq, lzw_eq,
    iaddI_eq, isubI_eq, isubI_fun, kif_eq, kand_eq, kcond_and, kite_and, Bool.cond_eq_ite]
  rw [h]

end APSP.PriceCertificate.CertificateReflection.K

end
end

section

/-!
`F`-arithmetic version of the per-vertex dual threshold test
`checkVertexThreshold` and of the action validity guard `leafActions`,
so the kernel never normalises rationals on the hot path.
-/

noncomputable section

namespace APSP.PriceCertificate.CertificateReflection.K

open APSP.PriceCertificate CertificateReflection ActionReplay PriceTreeReplay

open private leafActions validAction priceRows budgetRows addPricedRow thresholdPriceCheck
  supportPenalty from Submission.M6

/-! ### Values of `F` lists -/

def vals (xs : List F) : List ℚ := xs.map F.val

def kBudgetRow (row : List FI) (budget : F) : List F :=
  (iaddI (row.headD ⟨⟨0, 0⟩, ⟨0, 0⟩⟩) (FI.point (fneg budget))).hi :: lmap FI.hi row.tail

theorem kBudgetRow_val (row : List FI) (budget : F) :
    vals (kBudgetRow row budget) = budgetUpperRow (row.map FI.val) budget.val := by
  have hpt : (FI.point (fneg budget)).val = Interval.point (-budget.val) := by
    simp [FI.val, FI.point, Interval.point, fneg_eq]
  cases row with
  | nil =>
    have h0 : (⟨⟨0, 0⟩, ⟨0, 0⟩⟩ : FI).val = Interval.point 0 := by simp [FI.val, F.val, Interval.point]
    simp only [kBudgetRow, budgetUpperRow, vals, List.map_nil, List.headD_nil, List.tail_nil,
      lmap_eq, List.map_cons, iaddI_eq]
    rw [← h0, ← hpt, ← FI.val_add]; rfl
  | cons r rs =>
    simp only [kBudgetRow, budgetUpperRow, vals, List.map_cons, List.headD_cons, List.tail_cons,
      lmap_eq, iaddI_eq, List.map_map]
    rw [← hpt, ← FI.val_add]; rfl

def kBudgetRows (weight : F) (rows : List (List FI)) (budgets : List F) : List (List F) :=
  lzw (fun row b => kBudgetRow row (fmul weight b)) rows budgets

theorem kBudgetRows_val (weight : F) (rows : List (List FI)) (budgets : List F) :
    (kBudgetRows weight rows budgets).map vals =
      budgetRows weight.val (rowsVal rows) (vals budgets) := by
  unfold kBudgetRows budgetRows rowsVal vals
  rw [lzw_eq]
  induction rows generalizing budgets with
  | nil => rfl
  | cons r rs ih =>
    cases budgets with
    | nil => rfl
    | cons b bs =>
      simp only [List.zipWith_cons_cons, List.map_cons, List.zip_cons_cons]
      rw [ih bs]
      congr 1
      have := kBudgetRow_val r (fmul weight b)
      simp only [vals, fmul_eq, F.val_mul] at this ⊢
      exact this

def kPriceRows (n : Nat) (rows : List (List F)) (prices : List F) : List F :=
  lfold2 (fun acc row p => lzw (fun a b => fadd a (fmul p b)) acc row) rows prices
    (lrep (Nat.succ n) kzero)

theorem kPriceRows_val (n : Nat) (rows : List (List F)) (prices : List F) :
    vals (kPriceRows n rows prices) = priceRows n (rows.map vals) (vals prices) := by
  unfold kPriceRows priceRows
  rw [← lfold2_eq]
  have h := foldl_hom vals (fun (p : List F × F) => (vals p.1, p.2.val))
    (fun s (p : List F × F) => lzw (fun a b => fadd a (fmul p.2 b)) s p.1)
    (fun acc (rp : List ℚ × ℚ) => addPricedRow acc rp.1 rp.2)
    (fun a b => by
      simp only [vals, lzw_eq, addPricedRow, List.map_zipWith, List.zipWith_map, fadd_eq, fmul_eq,
        F.val_add, F.val_mul])
    (rows.zip prices) (lrep (Nat.succ n) kzero)
  rw [h, show vals prices = prices.map F.val from rfl, zip_map_both]
  have hi : vals (lrep (Nat.succ n) kzero) = List.replicate (n+1) 0 := by simp [vals, kzero, F.val]
  rw [hi]

def kTPC (coeff caps : List F) (mass threshold : F) : Bool :=
  let shells := coeff.tail.zip caps
  kand (kand (kand (fle kzero mass) (shells.all fun sc => fle kzero sc.2))
      (fle mass (kfsum (lmap Prod.snd shells))))
    (flt (fadd (fadd (coeff.headD kzero) (fmul threshold mass))
      (kfsum (lmap (fun sc => fmul (fmax kzero (fsub sc.1 threshold)) sc.2) shells))) kzero)

theorem kTPC_eq (coeff caps : List F) (mass threshold : F) :
    kTPC coeff caps mass threshold =
      thresholdPriceCheck (vals coeff) (vals caps) mass.val threshold.val := by
  have hz : kzero.val = 0 := by simp [kzero, F.val]
  have hhead : (coeff.headD kzero).val = (vals coeff).headD 0 := by
    cases coeff <;> simp [vals, hz]
  have hshell : (vals coeff).tail.zip (vals caps) =
      (coeff.tail.zip caps).map fun sc => (sc.1.val, sc.2.val) := by
    cases coeff <;> simp [vals, zip_map_both]
  unfold kTPC thresholdPriceCheck supportPenalty
  simp only [kand_eq, kcond_and, kif_eq, fle_eq, flt_eq, F.le_iff, F.lt_iff, lmap_eq, kfsum_eq,
    val_fsum, fadd_eq, fmul_eq, fmax_eq, fsub_eq, F.val_add, F.val_mul, F.val_max, F.val_sub, hz,
    hhead, hshell, List.map_map, List.all_map, Function.comp_def]

/-! ### The vertex test -/

def kPriceF (price : List ℚ) : List F :=
  lzw fmul (lmap F.ofRat price) [kone, kone, ⟨.ofNat 1, 999⟩]

theorem kPriceF_val (price : List ℚ) :
    vals (kPriceF price) = List.zipWith (· * ·) price [1, 1, 1/1000] := by
  have h3 : (⟨.ofNat 1, 999⟩ : F).val = 1/1000 := by norm_num [F.val]
  have h1 : kone.val = 1 := by simp [kone, F.val]
  rcases price with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
    simp [kPriceF, vals, h1] <;> norm_num [F.val]

def kWeight (actions : List Action) : F := kfsum (lmap (fun a => F.ofRat a.weight) actions)

theorem kWeight_val (actions : List Action) : (kWeight actions).val = (actions.map Action.weight).sum := by
  simp [kWeight, List.map_map, Function.comp_def]

def kCheckThr (g : Geometry) (actions : List Action) (price reference : List ℚ)
    (rows : List (List FI)) (threshold : ℚ) : Bool :=
  !(price.length ≠ 3 || !(price.all (· ≥ 0))) &&
    !(reference.length ≠ g.sizes.length || !(reference.zip g.sizes).all (fun (x,n) => 0 ≤ x ∧ x ≤ n)) &&
    kTPC (kPriceRows (llen g.sizes) (kBudgetRows (kWeight actions) rows (lmap F.ofRat g.budgets))
      (kPriceF price)) (lmap F.ofRat g.sizes) (F.ofRat g.v) (F.ofRat threshold)

theorem vals_ofRat (xs : List ℚ) : vals (lmap F.ofRat xs) = xs := by
  simp [vals, List.map_map, Function.comp_def]

theorem kCheckThr_eq (g : Geometry) (actions : List Action) (price reference : List ℚ)
    (rows : List (List FI)) (threshold : ℚ) :
    kCheckThr g actions price reference rows threshold =
      checkVertexThreshold g actions price reference (rowsVal rows) threshold := by
  unfold kCheckThr checkVertexThreshold
  rw [kTPC_eq, kPriceRows_val, kBudgetRows_val, kPriceF_val, kWeight_val, vals_ofRat, vals_ofRat,
    F.val_ofRat, F.val_ofRat, llen_eq]

/-! ### Action validity -/

def kValid (n : Nat) (a : Action) : Bool :=
  kand (kand (kand (kand (kand (Nat.blt a.depth n) (Nat.beq (Nat.add a.depth (llen a.owners)) n))
    (ilt (Int.ofNat 0) a.weight.num)) (ilt (Int.ofNat 0) a.a.num))
    (ilt (Int.ofNat a.k.den) a.k.num))
    (a.owners.all fun u => kand (ilt (Int.ofNat 0) u.num) (ilt u.num (Int.ofNat u.den)))

theorem rat_one_lt (q : ℚ) : 1 < q ↔ (q.den : Int) < q.num := by
  rw [← Rat.num_div_den q]
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  rw [one_lt_div hd, Rat.num_div_den q]
  exact_mod_cast Iff.rfl

theorem rat_lt_one (q : ℚ) : q < 1 ↔ q.num < (q.den : Int) := by
  rw [← Rat.num_div_den q]
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  rw [div_lt_one hd, Rat.num_div_den q]
  exact_mod_cast Iff.rfl

theorem kValid_eq (g : Geometry) (a : Action) :
    kValid g.sizes.length a = decide (validAction g a) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  unfold kValid validAction
  simp only [kand_eq, kcond_and, kif_eq, ilt_eq, llen_eq, Bool.and_eq_true, decide_eq_true_eq,
    Nat.blt_eq, Nat.beq_eq, Nat.add_eq, List.all_eq_true, gt_iff_lt]
  simp only [Int.ofNat_eq_natCast, Nat.cast_zero, Rat.num_pos, ← rat_one_lt, ← rat_lt_one]
  tauto

def kLeafActions (g : Geometry) (node : ReplayLeaf) : Except String (List Action) :=
  let actions := node.actions
  kif kor actions.isEmpty (!actions.all (kValid (llen g.sizes))) then .error "invalid action mixture"
  else .ok actions
where kor (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) b true a

theorem kLeafActions_eq (g : Geometry) (node : ReplayLeaf) : kLeafActions g node = leafActions g node := by
  have h : (fun a => kValid (llen g.sizes) a) = fun a => decide (validAction g a) := by
    funext a; rw [llen_eq]; exact kValid_eq g a
  have hor (a b : Bool) : kLeafActions.kor a b = (a || b) := by cases a <;> rfl
  unfold kLeafActions leafActions
  simp only [kif_eq, hor, h]
  cases node.actions.isEmpty || !node.actions.all (fun a => decide (validAction g a)) <;> rfl

end APSP.PriceCertificate.CertificateReflection.K

end
end

section

/-!
Kernel-friendly leaf check `kLeaf`, equal to `fastLeaf`. Shards state
`kLeaf … = true` and are consumed through `kLeaf_vertices`.
-/

noncomputable section

namespace APSP.PriceCertificate.CertificateReflection.K

open APSP.PriceCertificate CertificateReflection ActionReplay PriceTreeReplay

open private leafActions referenceAt from Submission.M6

attribute [local simp] Bool.cond_eq_ite

def kOmega (a k : F) : F :=
  let large := fmax a (fmax kone k)
  let small := fmin a (fmin kone k)
  let middle := fsub (fsub (fadd (fadd a kone) k) large) small
  fadd (fadd large middle)
    (fdiv (F.pow (fmax kzero (fsub (fmul (fadd large middle) small) (fmul large middle))) 2)
      (fmul (fmul (fmul ⟨4, 0⟩ large) middle) small))

@[simp] theorem kOmega_eq (a k : F) : kOmega a k = fOmega a k := by
  simp only [kOmega, fOmega, fmax_eq, fmin_eq, fsub_eq, fadd_eq, fdiv_eq, fmul_eq, kone_eq, kzero_eq]

noncomputable def kPrep (sizes : List F) (c v xi : F) (act : Action) : Prep :=
  let owners := lmap F.ofRat act.owners
  let d := fnorm (kfsum (ltake sizes act.depth))
  { depth := act.depth
    u := lapp (lrep act.depth kzero) owners
    mask := lapp (lrep act.depth kzero) (lrep (llen owners) kone)
    d := d
    bin := kBinT c v d
    allEq := act.owners.all (· == act.owners.headD 0)
    W := fnorm (fadd (fnorm (kOmega (F.ofRat act.a) (F.ofRat act.k))) xi)
    a := F.ofRat act.a
    k := F.ofRat act.k
    weight := F.ofRat act.weight }

@[simp] theorem kPrep_eq (sizes : List F) (c v xi : F) (act : Action) :
    kPrep sizes c v xi act = mkPrep sizes c v xi act := by
  simp only [kPrep, mkPrep, lmap_eq, fnorm_eq, kfsum_eq, ltake_eq, lapp_eq, lrep_eq, llen_eq,
    kzero_eq, kone_eq, kBinT_eq, fadd_eq, kOmega_eq]

def kZipAdd (s : F) (xs ys : List FI) : List FI := lzw (fun g q => iaddMulPt g s q) xs ys

@[simp] theorem kZipAdd_eq (s : F) (xs ys : List FI) : kZipAdd s xs ys = fZipAdd s xs ys := by
  simp [kZipAdd, fZipAdd]

noncomputable def kCoeffs (sizes ref : List F) (c v : F) (P : Prep) : List (List FI) :=
  let privateMass := lzw fsub sizes ref
  let p := kdot P.mask privateMass
  let x := kdot P.mask ref
  let w := kdot P.u privateMass
  let startupBase := kStartup c v P.d p w P.depth sizes P.mask P.u P.bin P.allEq
  let z := kGroup c (fnorm (fadd (fadd (fsub c kone) x) w)) w (kdot sizes P.u) P.mask P.u
  [kZipAdd (fnorm (fsub (fsub P.W P.k) kone)) startupBase z,
   kZipAdd (fnorm (fsub (fsub P.W P.k) P.a)) (kRead sizes ref P.u P.mask) z,
   lmap (imulPt P.k) z]

theorem fsub_fun : fsub = F.sub := by funext a b; exact fsub_eq a b

theorem imulPt_fun (k : F) : imulPt k = FI.mulPt k := by funext b; exact imulPt_eq k b

@[simp] theorem kCoeffs_eq (sizes ref : List F) (c v : F) (P : Prep) :
    kCoeffs sizes ref c v P = fCoeffs sizes ref c v P := by
  simp only [kCoeffs, fCoeffs, lzw_eq, fsub_fun, kdot_eq, kStartup_eq, kGroup_eq, fnorm_eq,
    fadd_eq, kone_eq, kZipAdd_eq, kRead_eq, lmap_eq, imulPt_fun, F.sub]

def kAddW (weight : F) (acc atom : List (List FI)) : List (List FI) :=
  lzw (fun l r => lzw (fun x y => iaddMulPt x weight y) l r) acc atom

def kMix (n : Nat) (atoms : List (F × List (List FI))) : List (List FI) :=
  lfoldl (fun acc wa => kAddW wa.1 acc wa.2) atoms (lrep 3 (lrep (Nat.succ n) kzeroI))

@[simp] theorem kMix_eq (n : Nat) (atoms : List (F × List (List FI))) :
    kMix n atoms = fMixRows n atoms := by
  simp [kMix, fMixRows, kAddW, fAddWeightedRows, fZeroRows]

noncomputable def kLeafCtx (g : Geometry) (actions : List Action) : LeafCtx :=
  let sizes := lmap F.ofRat g.sizes
  let c := F.ofRat g.c
  let v := F.ofRat g.v
  ⟨sizes, c, v, lmap (kPrep sizes c v (F.ofRat g.xi)) actions⟩

theorem kPrep_fun (sizes : List F) (c v xi : F) : kPrep sizes c v xi = mkPrep sizes c v xi := by
  funext a; exact kPrep_eq sizes c v xi a

@[simp] theorem kLeafCtx_eq (g : Geometry) (actions : List Action) :
    kLeafCtx g actions = mkLeafCtx g actions := by
  simp only [kLeafCtx, mkLeafCtx, lmap_eq, kPrep_fun]

noncomputable def kLeafRows (ctx : LeafCtx) (reference : List ℚ) : List (List FI) :=
  let ref := lmap F.ofRat reference
  kMix (llen ctx.sizes) (lmap (fun P => (P.weight, kCoeffs ctx.sizes ref ctx.c ctx.v P)) ctx.preps)

@[simp] theorem kLeafRows_eq (ctx : LeafCtx) (reference : List ℚ) :
    kLeafRows ctx reference = fLeafRows ctx reference := by
  simp only [kLeafRows, fLeafRows, lmap_eq, llen_eq, kMix_eq, kCoeffs_eq]

noncomputable def kVertex (ctx : LeafCtx) (g : Geometry) (node : ReplayLeaf)
    (actions : List Action) (price : List ℚ) (threshold : ℚ) : Bool :=
  match referenceAt node price with
  | .ok r => kCheckThr g actions price r (kLeafRows ctx r) threshold
  | .error _ => false

theorem kVertex_eq (ctx : LeafCtx) (g : Geometry) (node : ReplayLeaf)
    (actions : List Action) (price : List ℚ) (threshold : ℚ) :
    kVertex ctx g node actions price threshold = fastVertex ctx g node actions price threshold := by
  unfold kVertex fastVertex
  generalize referenceAt node price = o
  cases o <;> simp [kCheckThr_eq]

noncomputable def kVertices (ctx : LeafCtx) (g : Geometry) (node : ReplayLeaf)
    (actions : List Action) : List (List ℚ) → List ℚ → Bool
  | [], _ => true
  | p :: ps, t :: ts => kVertex ctx g node actions p t && kVertices ctx g node actions ps ts
  | _ :: _, [] => false

theorem kVertices_eq (ctx : LeafCtx) (g : Geometry) (node : ReplayLeaf) (actions : List Action) :
    ∀ ps ts, kVertices ctx g node actions ps ts = fastVertices ctx g node actions ps ts
  | [], _ => rfl
  | p :: ps, t :: ts => by
    simp only [kVertices, fastVertices, kVertex_eq, kVertices_eq ctx g node actions ps ts]
  | _ :: _, [] => rfl

/-- The kernel-friendly leaf check. -/
noncomputable def kLeaf (g : Geometry) (node : ReplayLeaf)
    (polygon : List (List ℚ)) (thresholds : List ℚ) : Bool :=
  match kLeafActions g node with
  | .ok actions => kVertices (kLeafCtx g actions) g node actions polygon thresholds
  | .error _ => false

theorem kLeaf_eq (g : Geometry) (node : ReplayLeaf) (polygon : List (List ℚ)) (ts : List ℚ) :
    kLeaf g node polygon ts = fastLeaf g node polygon ts := by
  unfold kLeaf fastLeaf
  rw [kLeafActions_eq]
  generalize leafActions g node = o
  cases o <;> simp [kVertices_eq]

theorem kLeaf_vertices (g : Geometry) (node : ReplayLeaf) (polygon : List (List ℚ))
    (ts : List ℚ) (h : kLeaf g node polygon ts = true) :
    ∀ p ∈ polygon, checkLeafVertex g node p = true :=
  fastLeaf_vertices g node polygon ts (by rw [← kLeaf_eq]; exact h)

end APSP.PriceCertificate.CertificateReflection.K

end
end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators

/-- The product of the query's two route ratios, after cancelling the
ordinary-site label factor common to the candidate and eligible lists. -/
noncomputable def alignedQueryRouteRatio (h b τ l d r j₀ : ℕ) : ℝ :=
  ((h.choose r : ℝ) * 4^r) /
    ((b.choose l : ℝ) * τ.choose d * 4^l * (τ-d).choose j₀ * 3^j₀)



/-- The product of the base's two sampling ratios after the common
resolve-site and free-label factors have cancelled. -/
noncomputable def alignedBaseReplicationRatio (N h b τ d j₀ j₁ : ℕ) : ℝ :=
  (((N-b).choose d : ℝ) * (N-b-d).choose (j₀+j₁)) /
    ((τ.choose d : ℝ) * (τ-d).choose j₀ * (N-h).choose j₁)





/-- Exact rational sampling rate for a uniform lower bound on hit-list size. -/
def alignedUniformSampleRate (eligible margin : ℕ) : ℚ :=
  min 1 ((margin : ℚ) / eligible)

def alignedUniformSampleBound (eligible margin size : ℕ) : ℕ :=
  2 * (⌈alignedUniformSampleRate eligible margin * (size : ℚ)⌉₊ + margin)

/-- Natural-number threshold used when the full-catalog branch has been bypassed. -/
def alignedUniformSampleBoundInteger (eligible margin size : ℕ) : ℕ :=
  2 * ((margin * size) ⌈/⌉ eligible + margin)





def alignedUniformSample {C E : Type*} [DecidableEq C] (events : Finset E)
    (cover : E → Bool) (members : E → Finset C) (schedule : List C)
    (eligible margin : ℕ) : Finset C :=
  if eligible ≤ margin then schedule.toFinset else
    alignedSampleChoices events (alignedUniformSampleRate eligible margin) (fun _ _ => 1)
      (alignedCoverCapTake cover members) schedule
      (alignedCoverCapWeight cover (fun e =>
        alignedUniformSampleBound eligible margin (schedule.toFinset ∩ members e).card))

/-- Run the integer sampler using an explicit event indexing. The
full-catalog branch handles sampling rates of one. -/
def alignedUniformSampleIndexed {C E : Type*} [DecidableEq C] {n : ℕ}
    (events : Finset E) (index : Fin n ≃ ↥events)
    (cover : E → Bool) (members : E → Finset C) (schedule : List C)
    (unique : schedule.Nodup) (eligible margin : ℕ) : Finset C :=
  if eligible ≤ margin then ⟨schedule, unique⟩ else
    let candidates := schedule.toFinset
    let eventData := Vector.ofFn fun i : Fin n => (cover (index i).val, members (index i).val)
    let bounds := Vector.ofFn fun i : Fin n =>
      let event := eventData.get i
      if event.1 then 0 else
        alignedUniformSampleBoundInteger eligible margin (candidates ∩ event.2).card
    let take (i : Fin n) (c : C) : ℕ :=
      let event := eventData.get i
      if c ∈ event.2 then (if event.1 then 0 else 2) else 1
    alignedSampleChoicesInteger eligible margin (Finset.univ.sup bounds.get)
      take schedule unique bounds.get (fun _ => 1)


/-- Compute candidate membership directly from an event predicate. -/
def alignedUniformSampleIndexedUsing {C E : Type*} [DecidableEq C] {n : ℕ}
    (events : Finset E) (index : Fin n ≃ ↥events)
    (cover : E → Bool) (hit : E → C → Prop) [DecidableRel hit] (schedule : List C)
    (unique : schedule.Nodup) (eligible margin : ℕ) : Finset C :=
  if eligible ≤ margin then ⟨schedule, unique⟩ else
    let eventData := Vector.ofFn fun i : Fin n => (index i).val
    let bounds := Vector.ofFn fun i : Fin n =>
      let event := eventData.get i
      if cover event then 0 else
        alignedUniformSampleBoundInteger eligible margin (schedule.countP fun c => decide (hit event c))
    let take (i : Fin n) (c : C) : ℕ :=
      let event := eventData.get i
      if hit event c then (if cover event then 0 else 2) else 1
    alignedSampleChoicesInteger eligible margin (Finset.univ.sup bounds.get)
      take schedule unique bounds.get (fun _ => 1)


/-- Sort the finite event set once to index its cached potential terms. -/
def alignedSamplingEventIndex {E : Type*} [LinearOrder E] (events : Finset E) :
    Fin events.card ≃ ↥events :=
  let entries := events.sort.toArray
  let specification := (events.orderIsoOfFin rfl).toEquiv
  let read (i : Fin events.card) : ↥events :=
    ⟨entries[i.val]'(by simpa [entries, Finset.length_sort] using i.isLt), by
      have h := List.get_mem events.sort ⟨i.val, by simpa [Finset.length_sort] using i.isLt⟩
      simpa only [entries, List.getElem_toArray, List.get_eq_getElem] using
        (events.mem_sort (· ≤ ·)).mp h⟩
  have same (i : Fin events.card) : read i = specification i := by
    apply Subtype.ext
    simp [read, entries, specification, Finset.coe_orderIsoOfFin_apply, Finset.orderEmbOfFin_apply]
  { toFun := read
    invFun := specification.symm
    left_inv := fun i => (congrArg specification.symm (same i)).trans (specification.symm_apply_apply i)
    right_inv := fun e => (same (specification.symm e)).trans (specification.apply_symm_apply e) }

def alignedUniformSampleOrdered {C E : Type*} [DecidableEq C] [LinearOrder E]
    (events : Finset E) (cover : E → Bool) (members : E → Finset C)
    (schedule : List C) (eligible margin : ℕ) : Finset C :=
  if unique : schedule.Nodup then
    alignedUniformSampleIndexed events (alignedSamplingEventIndex events)
      cover members schedule unique eligible margin
  else alignedUniformSample events cover members schedule eligible margin


/-- Count conditional-potential visits for the uniform sampler, including
the full-catalog branch in which no potentials are evaluated. -/
def alignedUniformSampleCounted {C E : Type*} [DecidableEq C] (events : Finset E)
    (cover : E → Bool) (members : E → Finset C) (schedule : List C)
    (eligible margin : ℕ) : Finset C × ℕ :=
  if eligible ≤ margin then (schedule.toFinset, 0) else
    alignedSampleChoicesCounted events (alignedUniformSampleRate eligible margin) (fun _ _ => 1)
      (alignedCoverCapTake cover members) schedule
      (alignedCoverCapWeight cover (fun e =>
        alignedUniformSampleBound eligible margin (schedule.toFinset ∩ members e).card))





/-- Enumerate only the labelings of the given private mask. The ranks
range over four labels per ordinary coordinate. -/
def alignedOwnerLabelSchedule {I : Type*} [Fintype I] [LinearOrder I]
    (mask : Finset I) : List (I → Option (Bool × Bool)) :=
  let coords := ((maskᶜ : Finset I).orderIsoOfFin rfl).toEquiv
  let rank := (Equiv.arrowCongr coords.symm (Equiv.refl (Bool × Bool))).trans
    (alignedLabelRank (maskᶜ : Finset I).card)
  (List.finRange (4 ^ (maskᶜ : Finset I).card)).map
    (fun i => ((alignedOwnerFixedMaskEquiv mask).symm (rank.symm i)).val)


theorem alignedOwnerLabelSchedule_nodup {I : Type*} [Fintype I] [LinearOrder I]
    (mask : Finset I) : (alignedOwnerLabelSchedule mask).Nodup := by
  unfold alignedOwnerLabelSchedule
  dsimp only
  apply List.Nodup.map _ (List.nodup_finRange _)
  intro a b h
  apply Equiv.injective _
  apply (alignedOwnerFixedMaskEquiv mask).symm.injective
  exact Subtype.ext h




/-- Base events cap copies, and query events cap routed masks. -/
def alignedProfileMaskLimit {I : Type*} [Fintype I] [DecidableEq I]
    (b l d : ℕ) (event : (I → Option (Bool × Bool)) ⊕ (I → Option (Bool × Bool))) :
    Finset (Finset I) :=
  event.elim
    (fun base => alignedOwnerEditMasks (alignedBasePrivateSites base) l d)
    (fun query =>
      let q := alignedBasePrivateSites query
      q.powersetCard (q.card - (q.card - b + l - d)))

/-- The label limits count total changes for a copied base and only
query-ordinary changes for a routed query. -/
def alignedProfileLabelLimit {I : Type*} [Fintype I] [DecidableEq I]
    (mask : Finset I) (j₀ j₁ : ℕ)
    (event : (I → Option (Bool × Bool)) ⊕ (I → Option (Bool × Bool))) :
    Finset (I → Option (Bool × Bool)) :=
  match event with
  | .inl base => Finset.univ.filter fun word => alignedBasePrivateSites word = mask ∧
      (alignedOwnerRelabelSites (fun _ => none) word base true).card = j₀ + j₁
  | .inr query => Finset.univ.filter fun word => alignedBasePrivateSites word = mask ∧
      (alignedOwnerRelabelSites query word query false).card = j₁

private def alignedProfileLabelLimitHit {I : Type*} [Fintype I] [DecidableEq I]
    (mask : Finset I) (j₀ j₁ : ℕ)
    (event : (I → Option (Bool × Bool)) ⊕ (I → Option (Bool × Bool)))
    (word : I → Option (Bool × Bool)) : Prop :=
  match event with
  | .inl base => alignedBasePrivateSites word = mask ∧
      (alignedOwnerRelabelSites (fun _ => none) word base true).card = j₀ + j₁
  | .inr query => alignedBasePrivateSites word = mask ∧
      (alignedOwnerRelabelSites query word query false).card = j₁

private instance {I : Type*} [Fintype I] [DecidableEq I]
    (mask : Finset I) (j₀ j₁ : ℕ) : DecidableRel (alignedProfileLabelLimitHit mask j₀ j₁) :=
  fun event word => by
    cases event <;> unfold alignedProfileLabelLimitHit <;> infer_instance

/-- Rank words over the four ordinary labels and the private symbol in
ambient site order. -/
def alignedProfileWordCode {I : Type*} [Fintype I] [LinearOrder I] :
    (I → Option (Bool × Bool)) ≃ Fin (5 ^ Fintype.card I) :=
  let sites := (Equiv.subtypeUnivEquiv (p := fun i : I => i ∈ (Finset.univ : Finset I))
    (fun _ => Finset.mem_univ _)).symm.trans
      (Finset.univ.orderIsoOfFin Finset.card_univ).symm.toEquiv
  let label := (finTwoEquiv.symm.prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  let digit := (Equiv.optionCongr label).trans (finSuccEquiv 4).symm
  (Equiv.arrowCongr sites digit).trans (alignedWordRank (Equiv.refl (Fin 5)) _)

private abbrev alignedSamplingEventOrder {A W : Type*} {a w : ℕ}
    (incidence : A ≃ Fin a) (word : W ≃ Fin w) : LinearOrder (A ⊕ (W ⊕ W)) :=
  let code := (incidence.sumCongr ((word.sumCongr word).trans finSumFinEquiv)).trans finSumFinEquiv
  LinearOrder.lift' code code.injective

private def alignedProfileMaskHit {I : Type*} [Fintype I] [DecidableEq I]
    (b l d : ℕ) (event : (Finset I × Finset I) ⊕
      ((I → Option (Bool × Bool)) ⊕ (I → Option (Bool × Bool)))) (mask : Finset I) : Prop :=
  match event with
  | .inl pair => AlignedOwnerMaskEligible pair.1 pair.2 mask l d
  | .inr (.inl base) =>
      let original := alignedBasePrivateSites base
      (original \ mask).card = l ∧ (mask \ original).card = d
  | .inr (.inr query) =>
      let original := alignedBasePrivateSites query
      mask ⊆ original ∧ mask.card = original.card - (original.card - b + l - d)

private instance {I : Type*} [Fintype I] [DecidableEq I] (b l d : ℕ) :
    DecidableRel (alignedProfileMaskHit (I := I) b l d) :=
  fun event mask => by
    rcases event with pair | (base | query) <;>
      unfold alignedProfileMaskHit AlignedOwnerMaskEligible <;> infer_instance

/-- Run the deterministic mask sampler on the projected incidence pairs
and the base and query cap events. -/
def alignedProfileMaskSample {I : Type*} [Fintype I] [LinearOrder I]
    (incidences : Finset ((I → Option (Bool × Bool)) × (I → Option (Bool × Bool))))
    (bases queries : Finset (I → Option (Bool × Bool)))
    (schedule : List (Finset I)) (b τ l d margin : ℕ) : Finset (Finset I) :=
  let privatePair := fun p : (I → Option (Bool × Bool)) × (I → Option (Bool × Bool)) =>
    (alignedBasePrivateSites p.1, alignedBasePrivateSites p.2)
  let candidates := schedule.toFinset
  let eligibleMask := fun p : Finset I × Finset I =>
    letI : DecidablePred (fun m => AlignedOwnerMaskEligible p.1 p.2 m l d) :=
      fun m => by unfold AlignedOwnerMaskEligible; infer_instance
    candidates.filter (fun m => AlignedOwnerMaskEligible p.1 p.2 m l d)
  let maskCode := alignedMaskCode (I := I)
  letI := alignedSamplingEventOrder ((maskCode.prodCongr maskCode).trans finProdFinEquiv)
    (alignedProfileWordCode (I := I))
  let events := (incidences.image privatePair).disjSum (bases.disjSum queries)
  let cover := Sum.elim (fun _ => true) (fun _ => false)
  if unique : schedule.Nodup then
    alignedUniformSampleIndexedUsing events (alignedSamplingEventIndex events)
      cover (alignedProfileMaskHit b l d) schedule unique (b.choose l * τ.choose d) margin
  else
    alignedUniformSample events cover (Sum.elim eligibleMask (alignedProfileMaskLimit b l d))
      schedule (b.choose l * τ.choose d) margin

/-- Run the deterministic label sampler for one selected mask, restricting
the incidence events to those eligible at that mask. -/
def alignedProfileLabelSample {I : Type*} [Fintype I] [LinearOrder I]
    (incidences : Finset ((I → Option (Bool × Bool)) × (I → Option (Bool × Bool))))
    (bases queries : Finset (I → Option (Bool × Bool)))
    (mask : Finset I) (h τ l d j₀ j₁ margin : ℕ) : Finset (I → Option (Bool × Bool)) :=
  letI : DecidablePred (fun p : (I → Option (Bool × Bool)) × (I → Option (Bool × Bool)) =>
    AlignedOwnerMaskEligible (alignedBasePrivateSites p.1) (alignedBasePrivateSites p.2) mask l d) :=
      fun _ => by unfold AlignedOwnerMaskEligible; infer_instance
  let atMask := incidences.filter fun p =>
    AlignedOwnerMaskEligible (alignedBasePrivateSites p.1) (alignedBasePrivateSites p.2) mask l d
  let schedule := alignedOwnerLabelSchedule mask
  let eligibleLabel := fun (p : (I → Option (Bool × Bool)) × (I → Option (Bool × Bool))) w =>
    alignedBasePrivateSites w = mask ∧
      (alignedOwnerRelabelSites p.1 w p.2 true).card = j₀ ∧
      (alignedOwnerRelabelSites p.1 w p.2 false).card = j₁
  let hit := Sum.elim eligibleLabel (alignedProfileLabelLimitHit mask j₀ j₁)
  letI : DecidableRel hit := fun e w => by
    cases e <;> dsimp only [hit, eligibleLabel, Sum.elim] <;> infer_instance
  let wordCode := alignedProfileWordCode (I := I)
  letI := alignedSamplingEventOrder ((wordCode.prodCongr wordCode).trans finProdFinEquiv) wordCode
  let events := atMask.disjSum (bases.disjSum queries)
  alignedUniformSampleIndexedUsing events (alignedSamplingEventIndex events)
    (Sum.elim (fun _ => true) (fun _ => false)) hit schedule (alignedOwnerLabelSchedule_nodup mask)
    (4 ^ l * ((τ - d).choose j₀ * (Fintype.card I - h).choose j₁) * 3 ^ (j₀ + j₁)) margin




open APSP.PriceCertificate in
/-- The logarithmic rate of the exact capped high-box allocation, with
explicit finite errors on both sides. -/
theorem alignedGlobalMaskBlocks_log_bounds {I : Type*} [Fintype I] [LinearOrder I]
    (p : ℕ) (hp : 5 * p ≤ Fintype.card I + 1) :
    let N := Fintype.card I
    let S := ∑ code, alignedMaskBlockSize (fun _ : Unit => (Finset.univ : Finset I))
      (fun _ => p) code
    let E := selectionEntropy N p + ((N - p : ℕ) : ℝ) * Real.log 4
    E - Real.log ((N : ℝ) + 1) ≤ Real.log (S : ℝ) ∧
      Real.log (S : ℝ) ≤ E + Real.log ((p : ℝ) + 1) := by
  let N := Fintype.card I
  let S := ∑ code, alignedMaskBlockSize (fun _ : Unit => (Finset.univ : Finset I))
    (fun _ => p) code
  let term : ℝ := (N.choose p : ℝ) * 4 ^ (N - p)
  have hpN : p ≤ N := by dsimp [N]; omega
  have hc : 0 < (N.choose p : ℝ) := by exact_mod_cast Nat.choose_pos hpN
  have ht : 0 < term := by dsimp [term]; positivity
  have hlo : term ≤ (S : ℝ) := by
    dsimp [term, S, N]
    exact_mod_cast alignedGlobalMaskBlocks_ge_cutoff (I := I) p
  have hhi : (S : ℝ) ≤ ((p : ℝ) + 1) * term := by
    dsimp [term, S, N]
    exact_mod_cast alignedGlobalMaskBlocks_le_cutoff (I := I) p hp
  have hlog : Real.log term =
      Real.log (N.choose p : ℝ) + ((N - p : ℕ) : ℝ) * Real.log 4 := by
    dsimp only [term]
    rw [Real.log_mul hc.ne' (by positivity), Real.log_pow]
  have hl := Real.log_le_log ht hlo
  have hu := Real.log_le_log (ht.trans_le hlo) hhi
  rw [Real.log_mul (by positivity : (p : ℝ) + 1 ≠ 0) ht.ne', hlog] at hu
  rw [hlog] at hl
  obtain ⟨he₁, he₂⟩ := log_choose_entropy_bounds N p hpN
  change selectionEntropy N p - Real.log ((N : ℝ) + 1) ≤ _ at he₁
  change _ ≤ selectionEntropy N p at he₂
  change selectionEntropy N p + ((N-p : ℕ) : ℝ) * Real.log 4 - Real.log ((N : ℝ) + 1) ≤
    Real.log (S : ℝ) ∧ Real.log (S : ℝ) ≤
      selectionEntropy N p + ((N-p : ℕ) : ℝ) * Real.log 4 + Real.log ((p : ℝ) + 1)
  constructor <;> linarith

/-- Reference dot product at the selected lifted coordinates. The optimized
implementation must realize this value through its prescribed-entry routine. -/
def foldedEntry {K : Type*} (block : Finset K) (A B : K → ℤ)
    (T width : ℤ) (d : ℕ) [NeZero d] : ℕ :=
  let r := (-T) % (d : ℤ)
  let row := r % width
  let col := r / width
  ∑ k ∈ block, ∑ s : ZMod d,
    (if s = (A k : ZMod d) + (row : ZMod d) then (1 : ℕ) else 0) *
    (if s = -(B k : ZMod d) - ((width*col : ℤ) : ZMod d) then 1 else 0)


/-- The final block classifier reads the existing count and one count per
unused prime. Its input can be supplied by any exact prescribed-entry routine. -/
def classifyReadout (pool : Finset ℕ) (hne : pool.Nonempty) (read : ℕ → ℕ)
    (m cutoff : ℕ) : Certificate :=
  classifyTrial pool.card cutoff ((pool.image fun p => read (m*p)).min'
    (hne.image _)) (read m)




/-- The folded selectors and cyclic unit monomials determine the selected
coefficient at the Euclidean row and column digits. -/
def cyclicFoldedEntry {K : Type*} (block : Finset K) (A B : K → ℤ)
    (T width : ℤ) (d q : ℕ) [NeZero d] [NeZero q] : ℕ :=
  let r := (-T) % (d : ℤ)
  let row := r % width
  let col := r / width
  ∑ k ∈ block, ∑ s : ZMod d,
    ((if s = (A k : ZMod d) + (row : ZMod d) then (1 : ℕ) else 0) *
     (if s = -(B k : ZMod d) - ((width*col : ℤ) : ZMod d) then 1 else 0)) *
    (∑ u : ZMod q, (if u = (A k : ZMod q) then (1 : ℕ) else 0) *
      (if (T : ZMod q)-u = (B k : ZMod q) then 1 else 0))



/-- The physical row and column depend on the original pair and target,
so every middle block can use the same request list. -/
def cyclicRequestPosition {I J : Type*} (T : I → J → ℤ)
    (d width height : ℕ) [NeZero d] (hw : 0 < width)
    (fit : d ≤ height*width) (i : I) (j : J) : (I × Fin width) × (J × Fin height) := by
  let r := (-T i j) % (d : ℤ)
  have digits := fullFold_digits d (T i j) width height (by exact_mod_cast hw) (by exact_mod_cast fit)
  exact ((i, ⟨(r % width).toNat, by dsimp [r]; have := digits.1.2; omega⟩),
    (j, ⟨(r / width).toNat, by dsimp [r]; have := digits.2.1.2; omega⟩))



noncomputable def cyclicLeftMatrix {I K : Type*} (block : Finset K) (A : I → K → ℤ)
    (d q width : ℕ) : Matrix (I × Fin width) (block × ZMod d) (AddMonoidAlgebra ℤ (ZMod q)) :=
  fun i k => if k.2 = (A i.1 k.1 : ZMod d) + (i.2.val : ZMod d)
    then AddMonoidAlgebra.single (A i.1 k.1 : ZMod q) 1 else 0

noncomputable def cyclicRightMatrix {J K : Type*} (block : Finset K) (B : K → J → ℤ)
    (d q width height : ℕ) : Matrix (block × ZMod d) (J × Fin height) (AddMonoidAlgebra ℤ (ZMod q)) :=
  fun k j => if k.2 = -(B k.1 j.1 : ZMod d) - ((width*j.2.val : ℕ) : ZMod d)
    then AddMonoidAlgebra.single (B k.1 j.1 : ZMod q) 1 else 0




/-- The all-edges layer returns the flat pair indices marked by the
scheduled filter on the full block-major incidence array. -/
def blockMajorAllEdges (threshold U gapBits n blockSize rounds : ℕ)
    (read : ℕ → Array ℕ) : Finset ℕ :=
  let cells := (n+blockSize-1)/blockSize*(n*n)
  (runScheduledEquality threshold U gapBits blockSize rounds
    (fun i : Fin cells => i.val % (n*n)) read Finset.univ (Nat.log 2 cells+1)).marked




open Classical in
/-- For one owner group and coefficient, use only rows routed to this group
and requesting this coefficient. Job columns share the same selector. -/
noncomputable def alignedOwnerCoefficientProduct
    {B G Q L J R : Type*} {K : G → Type*} [Fintype B] [∀ g, Fintype (K g)] [DecidableEq G] [Semiring R]
    (copied : G → B → Prop) (key : ∀ g, B → K g)
    (route : Q → Finset G) (request : Q → L)
    (select : Q → ∀ g, K g → Prop) (value : B → L → J → R) (group : G) (ell : L) :
    Matrix {q // group ∈ route q ∧ request q = ell} J R :=
  let selector : Matrix {q // group ∈ route q ∧ request q = ell} (K group) R :=
    fun q k => if select q.val group k then 1 else 0
  let columns : Matrix (K group) J R :=
    fun k j => alignedCompressedOwnerValue copied key (fun b => value b ell j) group k
  selector * columns

open Classical in
/-- Summing the selected matrix entries over the routed groups recovers
the requested coefficient at every job column. -/
theorem alignedOwnerCoefficientProduct_readout
    {B G Q L J R : Type*} {K : G → Type*} [Fintype B] [Fintype G] [∀ g, Fintype (K g)]
    [DecidableEq G] [Semiring R]
    (copied : G → B → Prop) (key : ∀ g, B → K g)
    (route : Q → Finset G) (request : Q → L)
    (select : Q → ∀ g, K g → Prop) (value : B → L → J → R)
    (incident : Q → B → Prop) (owner : Q → B → G)
    (hcopy : ∀ q b, incident q b → copied (owner q b) b)
    (hselect : ∀ q group b, copied group b →
      (select q group (key group b) ↔ incident q b ∧ owner q b = group))
    (hroute : ∀ q group k, select q group k → group ∈ route q)
    (q : Q) (j : J) :
    (∑ group ∈ (route q).attach,
      alignedOwnerCoefficientProduct copied key route request select value group.val
        (request q) ⟨q, group.property, rfl⟩ j) =
      ∑ b, if incident q b then value b (request q) j else 0 := by
  let work := fun g => ∑ k, if select q g k then
    alignedCompressedOwnerValue copied key (fun b => value b (request q) j) g k else 0
  calc
    _ = ∑ group ∈ (route q).attach, work group.val := by
      apply Finset.sum_congr rfl
      intro group _
      simp only [alignedOwnerCoefficientProduct, work]
      apply Finset.sum_congr rfl
      intro k _
      split <;> simp_all
    _ = ∑ group ∈ route q, work group := Finset.sum_attach _ _
    _ = ∑ group, work group := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro group _ hnot
      unfold work
      apply Finset.sum_eq_zero
      intro k _
      exact if_neg (fun h => hnot (hroute q group k h))
    _ = _ := alignedCompressedOwner_sum copied key (incident q) (owner q) (select q)
      (fun b => value b (request q) j) (hcopy q) (hselect q)



/-- Rounding a real tile width down to a positive integer loses at most
a factor of two when the requested width is at least one. -/
theorem alignedTile_floor_half (x : ℝ) (hx : 1 ≤ x) :
    x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have hfloor := Nat.lt_floor_add_one x
  have hone : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
    have hn : 1 ≤ ⌊x⌋₊ := by
      by_contra! hz
      have he : ⌊x⌋₊ = 0 := by omega
      rw [he, Nat.cast_zero] at hfloor
      linarith
    exact_mod_cast hn
  linarith

/-- The ceiling number of rectangular tiles gives a startup and a
per-row term. This lemma charges the tiles at the supplied scalar cost. -/
theorem alignedRectangularTileWork_le (rows jobs : ℕ) (A a k W C : ℝ)
    (hA : 1 ≤ A) (ha : 0 ≤ a) (hk : 0 ≤ k) (hC : 0 ≤ C)
    (hjobs : A^k ≤ (jobs : ℝ)) :
    let rowTile := ⌊A^a⌋₊
    let colTile := ⌊A^k⌋₊
    (⌈(rows : ℝ) / rowTile⌉₊ : ℝ) * (⌈(jobs : ℝ) / colTile⌉₊ : ℝ) * (C * A^W) ≤
      8 * C * (jobs : ℝ) * (A^(W-k) + (rows : ℝ) * A^(W-k-a)) := by
  dsimp only
  have hAp : 0 < A := by linarith
  have hrow : 1 ≤ A^a := Real.one_le_rpow hA ha
  have hcol : 1 ≤ A^k := Real.one_le_rpow hA hk
  have hrf := alignedTile_floor_half (A^a) hrow
  have hcf := alignedTile_floor_half (A^k) hcol
  have hrp : 0 < (⌊A^a⌋₊ : ℝ) := by linarith
  have hcp : 0 < (⌊A^k⌋₊ : ℝ) := by linarith
  have hr : (⌈(rows : ℝ) / ⌊A^a⌋₊⌉₊ : ℝ) ≤ 1 + 2 * ((rows : ℝ) / A^a) := by
    have h := (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg rows) hrp.le)).le
    have hd := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) rows)
      (by positivity : 0 < A^a / 2) hrf
    rw [div_div_eq_mul_div, mul_comm (rows : ℝ) 2, mul_div_assoc] at hd
    linarith
  have hc : (⌈(jobs : ℝ) / ⌊A^k⌋₊⌉₊ : ℝ) ≤ 4 * ((jobs : ℝ) / A^k) := by
    have h := (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg jobs) hcp.le)).le
    have hd := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) jobs)
      (by positivity : 0 < A^k / 2) hcf
    rw [div_div_eq_mul_div, mul_comm (jobs : ℝ) 2, mul_div_assoc] at hd
    have hj : (1 : ℝ) ≤ (jobs : ℝ) / A^k :=
      (le_div_iff₀ (by positivity : 0 < A^k)).mpr (by simpa using hjobs)
    linarith
  calc
    _ ≤ (1 + 2 * ((rows : ℝ) / A^a)) * (4 * ((jobs : ℝ) / A^k)) * (C * A^W) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hr hc (by positivity) (by positivity)) (by positivity)
    _ ≤ (2 + 2 * ((rows : ℝ) / A^a)) * (4 * ((jobs : ℝ) / A^k)) * (C * A^W) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
    _ = _ := by
      rw [Real.rpow_sub hAp, Real.rpow_sub hAp, Real.rpow_sub hAp]
      ring

theorem alignedTileCount_eq_ceil (n width : ℕ) (hw : 0 < width) :
    n ⌈/⌉ width = ⌈(n : ℝ) / width⌉₊ := by
  apply eq_of_forall_ge_iff
  intro k
  rw [ceilDiv_le_iff_le_smul hw, Nat.ceil_le, div_le_iff₀ (by exact_mod_cast hw)]
  change n ≤ width * k ↔ _
  rw [mul_comm (k : ℝ)]
  exact_mod_cast (Iff.rfl : n ≤ width * k ↔ n ≤ width * k)

/-- Locate the tile containing an existing matrix row or column. -/
def alignedTileIndex {n : ℕ} (width : ℕ) (hw : 0 < width) (i : Fin n) :
    Fin (n ⌈/⌉ width) :=
  ⟨i.val / width, by
    rw [alignedTileCount_eq_ceil n width hw]
    apply Nat.lt_ceil.mpr
    apply (lt_div_iff₀ (by exact_mod_cast hw)).mpr
    exact_mod_cast (Nat.div_mul_le_self i.val width).trans_lt i.isLt⟩

/-- Materialize the products of padded row and column tiles once. -/
def alignedRectangularTiles {R : Type*} [Zero R]
    {rows inner cols : ℕ} (height width : ℕ)
    (kernel : Matrix (Fin height) (Fin inner) R → Matrix (Fin inner) (Fin width) R →
      Matrix (Fin height) (Fin width) R)
    (left : Matrix (Fin rows) (Fin inner) R) (right : Matrix (Fin inner) (Fin cols) R) :
    Vector (Vector (Matrix (Fin height) (Fin width) R) (cols ⌈/⌉ width))
      (rows ⌈/⌉ height) :=
  Vector.ofFn fun r => Vector.ofFn fun c =>
    kernel
      (fun i z => if hi : r.val * height + i.val < rows then left ⟨_,hi⟩ z else 0)
      (fun z j => if hj : c.val * width + j.val < cols then right z ⟨_,hj⟩ else 0)


theorem alignedRectangularTileCountWork_le (rows jobs : ℕ) (A a k W C : ℝ)
    (hA : 1 ≤ A) (ha : 0 ≤ a) (hk : 0 ≤ k) (hC : 0 ≤ C)
    (hjobs : A^k ≤ (jobs : ℝ)) :
    ((rows ⌈/⌉ ⌊A^a⌋₊ : ℕ) : ℝ) * ((jobs ⌈/⌉ ⌊A^k⌋₊ : ℕ) : ℝ) * (C * A^W) ≤
      8 * C * (jobs : ℝ) * (A^(W-k) + (rows : ℝ) * A^(W-k-a)) := by
  have hp (x : ℝ) (hx : 0 ≤ x) : 0 < ⌊A^x⌋₊ := by
    have h := alignedTile_floor_half (A^x) (Real.one_le_rpow hA hx)
    have hr : (0 : ℝ) < ⌊A^x⌋₊ := by
      have ha' : 0 < A^x := by positivity
      linarith
    exact_mod_cast hr
  rw [alignedTileCount_eq_ceil _ _ (hp a ha), alignedTileCount_eq_ceil _ _ (hp k hk)]
  exact alignedRectangularTileWork_le rows jobs A a k W C hA ha hk hC hjobs

/-- Coefficient arrays of a fixed bilinear multiplication formula. -/
structure RectangularBilinearFormula (R I K J T : Type*) where
  leftWeight : T → I × K → R
  rightWeight : T → K × J → R
  outputWeight : I × J → T → R

/-- Share the linear forms and their scalar products across output entries. -/
def RectangularBilinearFormula.eval {R I K J T : Type*} [CommSemiring R]
    [Fintype I] [Fintype K] [Fintype J] [Fintype T]
    (f : RectangularBilinearFormula R I K J T)
    (A : Matrix I K R) (B : Matrix K J R) : Matrix I J R :=
  let leftForms := fun t => ∑ p : I × K, f.leftWeight t p * A p.1 p.2
  let rightForms := fun t => ∑ q : K × J, f.rightWeight t q * B q.1 q.2
  let products := fun t => leftForms t * rightForms t
  fun i j => ∑ t, f.outputWeight (i,j) t * products t

/-- A finite coefficient check suffices to verify a scaled bilinear formula on
all inputs. The coefficient of a pair of matrix entries is the scale precisely
when they form the requested output through a common inner index. -/
theorem RectangularBilinearFormula.eval_scaled {R I K J T : Type*} [CommSemiring R]
    [Fintype I] [Fintype K] [Fintype J] [Fintype T] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (f : RectangularBilinearFormula R I K J T) (scale : R)
    (h : ∀ i j (p : I × K) (q : K × J),
      (∑ t, f.outputWeight (i,j) t * f.leftWeight t p * f.rightWeight t q) =
        if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then scale else 0)
    (A : Matrix I K R) (B : Matrix K J R) (i : I) (j : J) :
    f.eval A B i j = scale * (A * B) i j := by
  unfold RectangularBilinearFormula.eval
  dsimp only
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ p : I × K, ∑ q : K × J, ∑ t,
        (f.outputWeight (i,j) t * f.leftWeight t p * f.rightWeight t q) *
          (A p.1 p.2 * B q.1 q.2) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro t _
      ac_rfl
    _ = ∑ p : I × K, ∑ q : K × J,
        (if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then scale else 0) * (A p.1 p.2 * B q.1 q.2) := by
      simp_rw [← Finset.sum_mul, h]
    _ = _ := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      simp only [Fintype.sum_prod_type]
      simp [ite_and, Finset.sum_ite_eq, eq_comm]


/-- Tensor two fixed formulas by multiplying their corresponding weights. -/
def RectangularBilinearFormula.tensor {R I K J T I' K' J' T' : Type*} [Mul R]
    (f : RectangularBilinearFormula R I K J T) (g : RectangularBilinearFormula R I' K' J' T') :
    RectangularBilinearFormula R (I × I') (K × K') (J × J') (T × T') where
  leftWeight t p :=
    f.leftWeight t.1 (p.1.1,p.2.1) * g.leftWeight t.2 (p.1.2,p.2.2)
  rightWeight t q :=
    f.rightWeight t.1 (q.1.1,q.2.1) * g.rightWeight t.2 (q.1.2,q.2.2)
  outputWeight ij t :=
    f.outputWeight (ij.1.1,ij.2.1) t.1 * g.outputWeight (ij.1.2,ij.2.2) t.2


/-- Apply a product of two coefficient maps with two successive matrix
products. The intermediate index changes one axis at a time. -/
def alignedTensorLinearPasses {R A B C D : Type*} [Semiring R] [Fintype C] [Fintype D]
    (u : Matrix A C R) (v : Matrix B D R) (input : Matrix C D R) : Matrix A B R :=
  let middle := u * input
  middle * v.transpose


/-- Reference semantics for applying a fixed coefficient map along each
axis of an input. -/
def alignedTensorLinearPower {R A B : Type*} [Semiring R] [Fintype B]
    (weight : A → B → R) :
    (n : ℕ) → ((Fin n → B) → R) → (Fin n → A) → R
  | 0, input, _ => input Fin.elim0
  | n+1, input, out =>
    let middle := fun b => alignedTensorLinearPower weight n (fun tail => input (Fin.cons b tail))
    ∑ b, weight (out 0) b * middle b (Fin.tail out)

theorem alignedTensorLinearPower_apply {R A B : Type*} [CommSemiring R] [Fintype B]
    (weight : A → B → R) (n : ℕ) (input : (Fin n → B) → R) (out : Fin n → A) :
    alignedTensorLinearPower weight n input out =
      ∑ x : Fin n → B, (∏ i, weight (out i) (x i)) * input x := by
  induction n with
  | zero =>
    rw [alignedTensorLinearPower, Fintype.sum_eq_single Fin.elim0]
    · simp
    · intro x hx
      exact (hx (funext fun i => i.elim0)).elim
  | succ n ih =>
    rw [alignedTensorLinearPower]
    simp_rw [ih, Finset.mul_sum]
    calc
      _ = ∑ x : B × (Fin n → B),
          weight (out 0) x.1 * ((∏ i, weight (Fin.tail out i) (x.2 i)) * input (Fin.cons x.1 x.2)) :=
        (Fintype.sum_prod_type _).symm
      _ = _ := by
        apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => B)) _ _
        intro x
        let word : Fin (n+1) → B := Fin.cons x.1 x.2
        change _ = (∏ i, weight (out i) (word i)) * input word
        rw [Fin.prod_univ_succ]
        simp only [word, Fin.cons_zero, Fin.cons_succ, Fin.tail]
        ac_rfl

/-- Materialize the intermediate transforms for the fixed first input
letter, then evaluate all output words from those saved arrays. -/
def alignedTensorLinearArray {R : Type*} [Semiring R] {a b : ℕ} (weight : Fin a → Fin b → R) :
    (n : ℕ) → ((Fin n → Fin b) → R) → Vector R (a^n)
  | 0, input => Vector.ofFn fun _ => input Fin.elim0
  | n+1, input =>
    let middle : Vector (Vector R (a^n)) b := Vector.ofFn fun digit =>
      alignedTensorLinearArray weight n (fun tail => input (Fin.cons digit tail))
    Vector.ofFn fun index =>
      let out := (alignedWordRank (Equiv.refl (Fin a)) (n+1)).symm index
      let tail := alignedWordRank (Equiv.refl (Fin a)) n (Fin.tail out)
      ∑ digit, weight (out 0) digit * (middle.get digit).get tail


/-- The digitwise tensor power of a rectangular formula. -/
def RectangularBilinearFormula.power {R I K J T : Type*} [CommMonoid R]
    (f : RectangularBilinearFormula R I K J T) (n : ℕ) :
    RectangularBilinearFormula R (Fin n → I) (Fin n → K) (Fin n → J) (Fin n → T) where
  leftWeight t p := ∏ s, f.leftWeight (t s) (p.1 s,p.2 s)
  rightWeight t q := ∏ s, f.rightWeight (t s) (q.1 s,q.2 s)
  outputWeight ij t := ∏ s, f.outputWeight (ij.1 s,ij.2 s) (t s)

theorem RectangularBilinearFormula.power_coeff_scaled {R I K J T : Type*}
    [CommSemiring R] [Fintype T] [DecidableEq I] [DecidableEq K] [DecidableEq J]
    (f : RectangularBilinearFormula R I K J T) (scale : R)
    (hf : ∀ i j (p : I × K) (q : K × J),
      (∑ t, f.outputWeight (i,j) t * f.leftWeight t p * f.rightWeight t q) =
        if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then scale else 0)
    (n : ℕ) (i : Fin n → I) (j : Fin n → J)
    (p : (Fin n → I) × (Fin n → K)) (q : (Fin n → K) × (Fin n → J)) :
    (∑ t, (f.power n).outputWeight (i,j) t *
      (f.power n).leftWeight t p * (f.power n).rightWeight t q) =
      if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then scale^n else 0 := by
  simp only [RectangularBilinearFormula.power, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (s : Fin n) (t : T) =>
    f.outputWeight (i s,j s) t * f.leftWeight t (p.1 s,p.2 s) * f.rightWeight t (q.1 s,q.2 s))]
  simp_rw [hf]
  by_cases h : p.1 = i ∧ q.2 = j ∧ p.2 = q.1
  · simp [h]
  · rw [if_neg h]
    have he : ∃ s : Fin n, ¬ (p.1 s = i s ∧ q.2 s = j s ∧ p.2 s = q.1 s) := by
      by_contra hn
      push Not at hn
      exact h ⟨funext fun s => (hn s).1, funext fun s => (hn s).2.1, funext fun s => (hn s).2.2⟩
    obtain ⟨s, hs⟩ := he
    exact Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)


/-- Evaluate the tensor power by the two input transforms, coordinatewise
scalar products, and the output transform. -/
def RectangularBilinearFormula.evalPower {R I K J T : Type*}
    [CommSemiring R] [Fintype I] [Fintype K] [Fintype J] [Fintype T]
    (f : RectangularBilinearFormula R I K J T) (n : ℕ)
    (A : Matrix (Fin n → I) (Fin n → K) R)
    (B : Matrix (Fin n → K) (Fin n → J) R) : Matrix (Fin n → I) (Fin n → J) R :=
  let leftForms := alignedTensorLinearPower f.leftWeight n (fun p => A (fun s => (p s).1) (fun s => (p s).2))
  let rightForms := alignedTensorLinearPower f.rightWeight n (fun q => B (fun s => (q s).1) (fun s => (q s).2))
  let products := fun t => leftForms t * rightForms t
  fun i j => alignedTensorLinearPower f.outputWeight n products (fun s => (i s,j s))

theorem RectangularBilinearFormula.evalPower_eq {R I K J T : Type*}
    [CommSemiring R] [Fintype I] [Fintype K] [Fintype J] [Fintype T]
    (f : RectangularBilinearFormula R I K J T) (n : ℕ)
    (A : Matrix (Fin n → I) (Fin n → K) R)
    (B : Matrix (Fin n → K) (Fin n → J) R) :
    f.evalPower n A B = (f.power n).eval A B := by
  ext i j
  unfold RectangularBilinearFormula.evalPower RectangularBilinearFormula.eval
  dsimp only
  rw [alignedTensorLinearPower_apply]
  apply Finset.sum_congr rfl
  intro t _
  simp only [RectangularBilinearFormula.power, alignedTensorLinearPower_apply]
  congr 1
  congr 1
  · exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => I) (fun _ => K))
      _ _ (fun _ => rfl)
  · exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => K) (fun _ => J))
      _ _ (fun _ => rfl)


/-- The finite-index implementation stores both input transforms and the
coordinatewise products before evaluating the output transform. -/
def RectangularBilinearFormula.evalPowerArray {R : Type*} [CommSemiring R]
    {i₀ k₀ j₀ r₀ : ℕ}
    (f : RectangularBilinearFormula R (Fin i₀) (Fin k₀) (Fin j₀) (Fin r₀)) (n : ℕ)
    (A : Matrix (Fin n → Fin i₀) (Fin n → Fin k₀) R)
    (B : Matrix (Fin n → Fin k₀) (Fin n → Fin j₀) R) :
    Matrix (Fin n → Fin i₀) (Fin n → Fin j₀) R :=
  let rank := alignedWordRank (Equiv.refl (Fin r₀)) n
  let outRank := alignedWordRank (Equiv.refl (Fin (i₀*j₀))) n
  let leftForms := alignedTensorLinearArray
    (fun t p => f.leftWeight t (finProdFinEquiv.symm p)) n
    (fun p => A (fun s => (finProdFinEquiv.symm (p s)).1) (fun s => (finProdFinEquiv.symm (p s)).2))
  let rightForms := alignedTensorLinearArray
    (fun t q => f.rightWeight t (finProdFinEquiv.symm q)) n
    (fun q => B (fun s => (finProdFinEquiv.symm (q s)).1) (fun s => (finProdFinEquiv.symm (q s)).2))
  let products := Vector.ofFn fun t => leftForms.get t * rightForms.get t
  let output := alignedTensorLinearArray (fun p t => f.outputWeight (finProdFinEquiv.symm p) t)
    n (fun t => products.get (rank t))
  fun i j => output.get (outRank (fun s => finProdFinEquiv (i s,j s)))

theorem alignedTensorLinearPower_reindex_input {R A B C : Type*}
    [CommSemiring R] [Fintype B] [Fintype C] (e : B ≃ C) (weight : A → B → R)
    (n : ℕ) (input : (Fin n → B) → R) (out : Fin n → A) :
    alignedTensorLinearPower (fun a c => weight a (e.symm c)) n
      (fun word => input (fun s => e.symm (word s))) out =
        alignedTensorLinearPower weight n input out := by
  rw [alignedTensorLinearPower_apply, alignedTensorLinearPower_apply]
  exact Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) e.symm) _ _ (fun _ => rfl)



/-- Scalar arithmetic for the materialized transform. At each level there
are `b` recursive arrays and `a^(n+1)` length-`b` dot products. This
allows one addition and one multiplication for every dot-product term. -/
def alignedTensorLinearScalarWork (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => b * alignedTensorLinearScalarWork a b n + 2*b*a^(n+1)


/-- Scalar arithmetic of the two input transforms, the retained scalar
products, and the output transform. -/
def alignedBilinearPowerScalarWork (i k j r n : ℕ) : ℕ :=
  alignedTensorLinearScalarWork r (i*k) n + alignedTensorLinearScalarWork r (k*j) n +
    r^n + alignedTensorLinearScalarWork (i*j) r n


theorem alignedRankPower_le_rate (k r n : ℕ) (A W : ℝ)
    (hW : 0 ≤ W) (hA : 0 ≤ A) (hrank : (r : ℝ) ≤ (k : ℝ)^W)
    (hpad : (k : ℝ)^n ≤ (k : ℝ) * A) :
    (r : ℝ)^n ≤ (k : ℝ)^W * A^W := by
  calc
    _ ≤ ((k : ℝ)^W)^n := pow_le_pow_left₀ (by positivity) hrank _
    _ = ((k : ℝ)^n)^W := by
      rw [← Real.rpow_natCast ((k : ℝ)^W), ← Real.rpow_natCast (k : ℝ)]
      rw [← Real.rpow_mul (by positivity : 0 ≤ (k : ℝ)),
        ← Real.rpow_mul (by positivity : 0 ≤ (k : ℝ)), mul_comm W]
    _ ≤ ((k : ℝ) * A)^W := Real.rpow_le_rpow (by positivity) hpad hW
    _ = _ := Real.mul_rpow (Nat.cast_nonneg _) hA






/-- Multiply a rational coefficient by a common denominator using integer
arithmetic. The division in the scale factor is exact. -/
def alignedClearRationalCoeff (D : ℕ) (q : ℚ) : ℤ :=
  q.num * (D / q.den : ℕ)

theorem alignedClearRationalCoeff_cast (D : ℕ) (q : ℚ) (hD : q.den ∣ D) :
    (alignedClearRationalCoeff D q : ℚ) = (D : ℚ) * q := by
  have h := Nat.div_mul_cancel hD
  have hc : ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) = D := by exact_mod_cast h
  have hn : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hdiv : ((D / q.den : ℕ) : ℚ) = (D : ℚ) / (q.den : ℚ) :=
    (eq_div_iff hn).mpr hc
  unfold alignedClearRationalCoeff
  rw [Int.cast_mul, Int.cast_natCast, hdiv]
  conv_rhs => rw [← q.num_div_den]
  ring

def RectangularBilinearFormula.clearDenominators {I K J T : Type*}
    (f : RectangularBilinearFormula ℚ I K J T) (DL DR DO : ℕ) :
    RectangularBilinearFormula ℤ I K J T where
  leftWeight t p := alignedClearRationalCoeff DL (f.leftWeight t p)
  rightWeight t q := alignedClearRationalCoeff DR (f.rightWeight t q)
  outputWeight p t := alignedClearRationalCoeff DO (f.outputWeight p t)

theorem RectangularBilinearFormula.clearDenominators_coeff {I K J T : Type*}
    [Fintype T] [DecidableEq I] [DecidableEq K] [DecidableEq J]
    (f : RectangularBilinearFormula ℚ I K J T) (DL DR DO : ℕ)
    (hL : ∀ t p, (f.leftWeight t p).den ∣ DL)
    (hR : ∀ t q, (f.rightWeight t q).den ∣ DR)
    (hO : ∀ p t, (f.outputWeight p t).den ∣ DO)
    (hf : ∀ i j (p : I × K) (q : K × J),
      (∑ t, f.outputWeight (i,j) t * f.leftWeight t p * f.rightWeight t q) =
        if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then 1 else 0)
    (i : I) (j : J) (p : I × K) (q : K × J) :
    (∑ t, (f.clearDenominators DL DR DO).outputWeight (i,j) t *
      (f.clearDenominators DL DR DO).leftWeight t p * (f.clearDenominators DL DR DO).rightWeight t q) =
      if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then (DL : ℤ) * DR * DO else 0 := by
  apply Int.cast_injective (α := ℚ)
  simp only [RectangularBilinearFormula.clearDenominators, Int.cast_sum, Int.cast_mul,
    alignedClearRationalCoeff_cast _ _ (hL _ _), alignedClearRationalCoeff_cast _ _ (hR _ _),
    alignedClearRationalCoeff_cast _ _ (hO _ _)]
  calc
    _ = ((DL : ℚ)*DR*DO) * (∑ t, f.outputWeight (i,j) t * f.leftWeight t p * f.rightWeight t q) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by rw [hf]; split <;> simp_all


/-- The product of a finite list of denominators gives an executable common
denominator, with no search for a rational representation. -/
def alignedCommonDenominator {A : Type*} [Fintype A] (coeff : A → ℚ) : ℕ :=
  ∏ a, (coeff a).den

theorem alignedCommonDenominator_pos {A : Type*} [Fintype A] (coeff : A → ℚ) :
    0 < alignedCommonDenominator coeff :=
  Finset.prod_pos (fun _ _ => Rat.den_pos _)

theorem alignedCommonDenominator_dvd {A : Type*} [Fintype A] (coeff : A → ℚ) (a : A) :
    (coeff a).den ∣ alignedCommonDenominator coeff :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ a)


/-- Scalar work including the shared scale power and one division per
materialized output. The base formula and its common denominators are fixed. -/
def alignedIntegerPowerScalarWork (i k j r n : ℕ) : ℕ :=
  alignedBilinearPowerScalarWork i k j r n + n + (i*j)^n




set_option backward.isDefEq.respectTransparency false in
/-- Zero-padding the shared dimension of a tile preserves its product. -/
theorem alignedPadInner_mul {R : Type*} [Semiring R] {I J : Type*}
    {inner padded : ℕ} (h : inner ≤ padded)
    (A : Matrix I (Fin inner) R) (B : Matrix (Fin inner) J R)
    (i : I) (j : J) :
    let A' : Matrix I (Fin padded) R :=
      fun x z => if hz : z.val < inner then A x ⟨z.val, hz⟩ else 0
    let B' : Matrix (Fin padded) J R :=
      fun z y => if hz : z.val < inner then B ⟨z.val, hz⟩ y else 0
    (A' * B') i j = (A * B) i j := by
  dsimp only
  rw [Matrix.mul_apply, Matrix.mul_apply]
  symm
  let e := Fin.castLEEmb h
  apply Fintype.sum_of_injective e e.injective
  · intro z hz
    have hout : ¬ z.val < inner := by
      intro hlt
      exact hz ⟨⟨z.val, hlt⟩, Fin.ext rfl⟩
    simp [hout]
  · intro z
    change A i z * B z j =
      (if hz : z.val < inner then A i ⟨z.val, hz⟩ else 0) *
      (if hz : z.val < inner then B ⟨z.val, hz⟩ j else 0)
    simp [z.isLt]






/-- Interpolate one coefficient of a polynomial bilinear formula.
Evaluation at each node uses its own copy of the scalar products. -/
noncomputable def RectangularBilinearFormula.interpolateCoeff
    {I K J T S : Type*} [Fintype S] [DecidableEq S]
    (f : RectangularBilinearFormula (Polynomial ℚ) I K J T)
    (node : S → ℚ) (degree : ℕ) :
    RectangularBilinearFormula ℚ I K J (S × T) where
  leftWeight st p := (f.leftWeight st.2 p).eval (node st.1)
  rightWeight st p := (f.rightWeight st.2 p).eval (node st.1)
  outputWeight p st := (Lagrange.basis Finset.univ node st.1).coeff degree *
    (f.outputWeight p st.2).eval (node st.1)








open Polynomial in
/-- The polynomial approximation to the full Coppersmith–Winograd tensor. -/
noncomputable def fullCWPolynomial (q : ℕ) (x₀ y₀ z₀ xBoundary yBoundary zBoundary : ℚ)
    (x y z : Fin q → ℚ) : Polynomial ℚ :=
  X * (∑ a : Fin q, (C x₀+X*C (x a))*(C y₀+X*C (y a))*(C z₀+X*C (z a))) -
    (C x₀+X^2*(∑ a : Fin q, C (x a))-X^3*C xBoundary)*
    (C y₀+X^2*(∑ a : Fin q, C (y a))-X^3*C yBoundary)*
    (C z₀+X^2*(∑ a : Fin q, C (z a))-X^3*C zBoundary) + (1-X*(q : Polynomial ℚ))*(C x₀*C y₀*C z₀)




/-- Coordinate labels for the full tensor. The right summand contains
the zero label and the boundary label, in that order. -/
abbrev CWCoordinate (q : ℕ) := Fin q ⊕ Bool

def cwBasis {q : ℕ} (a b : CWCoordinate q) : ℚ := if a = b then 1 else 0

noncomputable def fullCWCoordinatePolynomial {q : ℕ} (a b c : CWCoordinate q) : Polynomial ℚ :=
  fullCWPolynomial q (cwBasis a (.inr false)) (cwBasis b (.inr false)) (cwBasis c (.inr false))
    (cwBasis a (.inr true)) (cwBasis b (.inr true)) (cwBasis c (.inr true))
    (fun i => cwBasis a (.inl i)) (fun i => cwBasis b (.inl i)) (fun i => cwBasis c (.inl i))

/-- The full tensor has three diagonal middle blocks and three scalar
boundary blocks. -/
def fullCWTensor {q : ℕ} : CWCoordinate q → CWCoordinate q → CWCoordinate q → ℚ
  | .inr false, .inl i, .inl j
  | .inl i, .inr false, .inl j
  | .inl i, .inl j, .inr false => if i = j then 1 else 0
  | .inr true, .inr false, .inr false
  | .inr false, .inr true, .inr false
  | .inr false, .inr false, .inr true => 1
  | _, _, _ => 0


open Polynomial in
/-- The mode weights in the `q+2` polynomial rank-one terms. -/
noncomputable def cwModeWeight {q : ℕ} (t a : CWCoordinate q) : Polynomial ℚ :=
  match t with
  | .inl i => C (cwBasis a (.inr false)) + X*C (cwBasis a (.inl i))
  | .inr false => C (cwBasis a (.inr false)) +
      X^2*(∑ i : Fin q, C (cwBasis a (.inl i))) - X^3*C (cwBasis a (.inr true))
  | .inr true => C (cwBasis a (.inr false))

open Polynomial in
noncomputable def cwTermWeight {q : ℕ} : CWCoordinate q → Polynomial ℚ
  | .inl _ => X
  | .inr false => -1
  | .inr true => 1-X*(q : Polynomial ℚ)

noncomputable def cwCoordinateTerm {q : ℕ} (a b c t : CWCoordinate q) : Polynomial ℚ :=
  cwTermWeight t * cwModeWeight t c * cwModeWeight t a * cwModeWeight t b



/-- At a middle coordinate, label 0 makes the left variable scalar,
label 1 makes the right variable scalar, and label 2 makes the output scalar. -/
def cwMiddleLeft {q n : ℕ} (o : Fin n → Fin 3)
    (i : {s // o s = 1} → Fin q) (k : {s // o s = 2} → Fin q)
    (s : Fin n) : CWCoordinate q :=
  if h : o s = 1 then .inl (i ⟨s,h⟩)
  else if h : o s = 2 then .inl (k ⟨s,h⟩) else .inr false

def cwMiddleRight {q n : ℕ} (o : Fin n → Fin 3)
    (k : {s // o s = 2} → Fin q) (j : {s // o s = 0} → Fin q)
    (s : Fin n) : CWCoordinate q :=
  if h : o s = 2 then .inl (k ⟨s,h⟩)
  else if h : o s = 0 then .inl (j ⟨s,h⟩) else .inr false

def cwMiddleOutput {q n : ℕ} (o : Fin n → Fin 3)
    (i : {s // o s = 1} → Fin q) (j : {s // o s = 0} → Fin q)
    (s : Fin n) : CWCoordinate q :=
  if h : o s = 1 then .inl (i ⟨s,h⟩)
  else if h : o s = 0 then .inl (j ⟨s,h⟩) else .inr false


/-- Restrict the polynomial tensor power to a single middle-block pattern. -/
noncomputable def cwMiddleFormula (q n : ℕ) (o : Fin n → Fin 3) :
    RectangularBilinearFormula (Polynomial ℚ)
      ({s // o s = 1} → Fin q) ({s // o s = 2} → Fin q) ({s // o s = 0} → Fin q)
      (Fin n → CWCoordinate q) where
  leftWeight t p := ∏ s, cwModeWeight (t s) (cwMiddleLeft o p.1 p.2 s)
  rightWeight t q' := ∏ s, cwModeWeight (t s) (cwMiddleRight o q'.1 q'.2 s)
  outputWeight ij t := ∏ s, cwTermWeight (t s) * cwModeWeight (t s) (cwMiddleOutput o ij.1 ij.2 s)










/-- An explicit isolated family: on each consecutive triple, choose
either `(0,1,2)` or its cyclic shift `(1,2,0)`. -/
def cwBinaryPattern {m : ℕ} (bits : Fin m → Bool) (s : Fin (m*3)) : Fin 3 :=
  let p : Fin m × Fin 3 := finProdFinEquiv.symm s
  if bits p.1 then p.2 + 1 else p.2


/-- Each scalar-position set has one coordinate per binary choice. -/
def cwBinaryPattern_fiber {m : ℕ} (bits : Fin m → Bool) (r : Fin 3) :
    {s // cwBinaryPattern bits s = r} ≃ Fin m where
  toFun s := (finProdFinEquiv.symm s.val : Fin m × Fin 3).1
  invFun i :=
    ⟨finProdFinEquiv (i, if bits i then r-1 else r), by
      simp only [cwBinaryPattern, Equiv.symm_apply_apply]
      cases bits i <;> simp⟩
  left_inv s := by
    apply Subtype.ext
    let p : Fin m × Fin 3 := finProdFinEquiv.symm s.val
    have hp : (if bits p.1 then p.2+1 else p.2) = r := s.property
    change finProdFinEquiv (p.1, if bits p.1 then r-1 else r) = s.val
    have he : (if bits p.1 then r-1 else r) = p.2 := by
      cases hb : bits p.1
      · simpa [hb] using hp.symm
      · simp only [hb, ite_true] at hp
        rw [← hp]
        simp
    rw [he, Prod.eta]
    exact finProdFinEquiv.apply_symm_apply s.val
  right_inv i := by simp




/-- A mode sees only its own scalar-position set in the middle
component of a pattern. -/
def cwScalarMask {n : ℕ} (r : Fin 3) (p : Fin n → Fin 3) : Fin n → Bool :=
  fun s => decide (p s = r)



def cwMaskWeight {n : ℕ} {R : Type*} [AddCommMonoid R]
    (weight : Fin n → R) (mask : Fin n → Bool) : R :=
  ∑ s, if mask s then weight s else 0

/-- The standard three affine hashes form an arithmetic progression
whenever the three selected coordinate sets form a partition. -/
theorem cwMiddle_hash_progression {n : ℕ} {R : Type*} [Field R] [NeZero (2 : R)]
    (weight : Fin n → R) (α β : R) (a b c : Fin n → Fin 3)
    (h : ∀ s, (if a s = 0 then 1 else 0 : ℕ) + (if b s = 1 then 1 else 0 : ℕ) +
      (if c s = 2 then 1 else 0 : ℕ) = 1) :
    let x := α + cwMaskWeight weight (cwScalarMask 0 a)
    let y := β + cwMaskWeight weight (cwScalarMask 1 b)
    let z := (α + β + (∑ s, weight s) - cwMaskWeight weight (cwScalarMask 2 c)) / 2
    x + y = 2*z := by
  have hs : cwMaskWeight weight (cwScalarMask 0 a) +
      cwMaskWeight weight (cwScalarMask 1 b) + cwMaskWeight weight (cwScalarMask 2 c) =
      ∑ s, weight s := by
    simp only [cwMaskWeight, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    have hloc := h s
    by_cases ha : a s = 0 <;> by_cases hb : b s = 1 <;> by_cases hc : c s = 2 <;>
      simp [cwScalarMask, ha, hb, hc] at hloc ⊢
  dsimp only
  rw [← hs]
  field_simp
  ring

noncomputable def cwCollisionPairs {n : ℕ} (good : Finset (Fin n → Fin 3)) :
    Finset ((Fin n → Fin 3) × (Fin n → Fin 3)) := by
  classical
  exact (good ×ˢ good).filter fun p =>
    p.1 ≠ p.2 ∧ ∃ r, cwScalarMask r p.1 = cwScalarMask r p.2

noncomputable def cwPrunedPatterns {n : ℕ} (good : Finset (Fin n → Fin 3)) :
    Finset (Fin n → Fin 3) := by
  classical
  exact good \ ((cwCollisionPairs good).image Prod.fst)




noncomputable def cwEligiblePatterns {n : ℕ}
    (eligible : Fin 3 → (Fin n → Bool) → Prop) : Finset (Fin n → Fin 3) := by
  classical
  exact Finset.univ.filter fun p => ∀ r, eligible r (cwScalarMask r p)


def cwAffineHash {n : ℕ} {R : Type*} [Field R]
    (weight : Fin n → R) (offset : R × R) (r : Fin 3) (mask : Fin n → Bool) : R :=
  if r = 0 then offset.1 + cwMaskWeight weight mask
  else if r = 1 then offset.2 + cwMaskWeight weight mask
  else (offset.1 + offset.2 + (∑ s, weight s) - cwMaskWeight weight mask)/2

theorem cwAffineHash_pattern_progression {n : ℕ} {R : Type*} [Field R] [NeZero (2 : R)]
    (weight : Fin n → R) (offset : R × R) (p : Fin n → Fin 3) :
    cwAffineHash weight offset 0 (cwScalarMask 0 p) +
      cwAffineHash weight offset 1 (cwScalarMask 1 p) =
      2 * cwAffineHash weight offset 2 (cwScalarMask 2 p) := by
  apply cwMiddle_hash_progression weight offset.1 offset.2 p p p
  intro s
  generalize p s = r
  fin_cases r <;> decide

/-- For fixed coordinate weights and a fixed pattern, valid offset
pairs are in bijection with the allowed progression-free colors. -/
def cwEligibleOffsetEquiv {n : ℕ} {R : Type*} [Field R] [NeZero (2 : R)] [DecidableEq R]
    (weight : Fin n → R) (p : Fin n → Fin 3) (colors : Finset R)
    (hfree : ∀ x ∈ colors, ∀ y ∈ colors, ∀ z ∈ colors,
      x+y = 2*z → x = y) :
    {offset : R × R // ∀ r, cwAffineHash weight offset r (cwScalarMask r p) ∈ colors} ≃
      {color // color ∈ colors} := by
  let u := cwMaskWeight weight (cwScalarMask 0 p)
  let v := cwMaskWeight weight (cwScalarMask 1 p)
  have hz (offset : R × R) (color : R) (hx : offset.1+u = color)
      (hy : offset.2+v = color) :
      cwAffineHash weight offset 2 (cwScalarMask 2 p) = color := by
    have hp := cwAffineHash_pattern_progression weight offset p
    change offset.1+u + (offset.2+v) =
      2 * cwAffineHash weight offset 2 (cwScalarMask 2 p) at hp
    rw [hx, hy, ← two_mul] at hp
    exact (mul_left_cancel₀ (NeZero.ne (2 : R)) hp).symm
  refine {
    toFun := fun s => ⟨s.val.1+u, s.property 0⟩
    invFun := fun c => ⟨(c.val-u,c.val-v), ?_⟩
    left_inv := ?_
    right_inv := ?_
  }
  · intro r
    fin_cases r
    · change c.val-u+u ∈ colors
      rw [sub_add_cancel]
      exact c.property
    · change c.val-v+v ∈ colors
      rw [sub_add_cancel]
      exact c.property
    · change cwAffineHash weight (c.val-u,c.val-v) 2 (cwScalarMask 2 p) ∈ colors
      rw [hz _ c.val (sub_add_cancel _ _) (sub_add_cancel _ _)]
      exact c.property
  · intro s
    have he : s.val.1+u = s.val.2+v :=
      hfree _ (s.property 0) _ (s.property 1) _ (s.property 2)
        (cwAffineHash_pattern_progression weight s.val p)
    apply Subtype.ext
    apply Prod.ext
    · exact add_sub_cancel_right _ _
    · change s.val.1+u-v = s.val.2
      rw [he, add_sub_cancel_right]
  · intro c
    apply Subtype.ext
    exact sub_add_cancel _ _







abbrev CWHashSeed (n : ℕ) (R : Type*) := (Fin n → R) × (R × R)

abbrev cwHashEligible {n : ℕ} {R : Type*} [Field R] (colors : Finset R)
    (seed : CWHashSeed n R) (p : Fin n → Fin 3) : Prop :=
  ∀ r, cwAffineHash seed.1 seed.2 r (cwScalarMask r p) ∈ colors





def cwPositions {n : ℕ} (r : Fin 3) (p : Fin n → Fin 3) : Finset (Fin n) :=
  Finset.univ.filter fun s => p s = r






/-- Assign labels by two disjoint scalar-position sets. The third set
is the complement of their union. -/
def cwPatternOfSets {n : ℕ} (A B : Finset (Fin n)) (i : Fin n) : Fin 3 :=
  if i ∈ A then 0 else if i ∈ B then 1 else 2


private def cwShapeChoices (n a b : ℕ) :
    Finset (Σ _ : Finset (Fin n), Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard a).sigma
    (fun A => Aᶜ.powersetCard b)

def cwShapePatterns (n a b : ℕ) : Finset (Fin n → Fin 3) :=
  (cwShapeChoices n a b).image (fun p => cwPatternOfSets p.1 p.2)








/-- The interpolation nodes and polynomial rank term indices shared by
all restrictions of the same Coppersmith–Winograd tensor power. -/
abbrev CWPowerTerm (q n : ℕ) := Fin (n*9+1) × (Fin n → CWCoordinate q)

noncomputable def cwPowerInputWeight {q n : ℕ} (t : CWPowerTerm q n)
    (a : Fin n → CWCoordinate q) : ℚ :=
  (∏ s, cwModeWeight (t.2 s) (a s)).eval (t.1.val : ℚ)

noncomputable def cwPowerOutputWeight {q n : ℕ} (t : CWPowerTerm q n)
    (c : Fin n → CWCoordinate q) : ℚ :=
  (Lagrange.basis Finset.univ (fun i : Fin (n*9+1) => (i.val : ℚ)) t.1).coeff (3*n) *
    (∏ s, cwTermWeight (t.2 s) * cwModeWeight (t.2 s) (c s)).eval (t.1.val : ℚ)





/-- Substitute one independent matrix product for each scalar product
of an outer formula. The composed formula uses the inner direct sum's
term indices, so its rank bound does not pay for a separate copy per
outer term. -/
def RectangularBilinearFormula.composeDiagonal
    {R I K J I' K' J' L T : Type*} [CommSemiring R] [Fintype L]
    (f : RectangularBilinearFormula R I K J L)
    (inner : L → RectangularBilinearFormula R I' K' J' T) :
    RectangularBilinearFormula R (I × I') (K × K') (J × J') T where
  leftWeight t p := ∑ a, f.leftWeight a (p.1.1,p.2.1) * (inner a).leftWeight t (p.1.2,p.2.2)
  rightWeight t q := ∑ b, f.rightWeight b (q.1.1,q.2.1) * (inner b).rightWeight t (q.1.2,q.2.2)
  outputWeight ij t := ∑ c, f.outputWeight (ij.1.1,ij.2.1) c * (inner c).outputWeight (ij.1.2,ij.2.2) t




















/-- Evaluation and interpolation give a decomposition of
ordinary convolution with exactly the output length as its term count. -/
theorem convolutionTensor_rank_upper_field (K : Type) [Field K] [CharZero K] (r s : ℕ) :
    ∃ (X : Fin (r+s-1) → Fin r → K) (Y : Fin (r+s-1) → Fin s → K)
      (Z : Fin (r+s-1) → Fin (r+s-1) → K),
      ∀ i j k, (∑ t, Z t k * X t i * Y t j) =
        if i.val + j.val = k.val then 1 else 0 := by
  let node (t : Fin (r+s-1)) : K := t.val
  have hn : Function.Injective node := by
    intro a b h
    apply Fin.ext
    change (a.val : K) = (b.val : K) at h
    exact_mod_cast h
  refine ⟨fun t i => node t ^ i.val, fun t j => node t ^ j.val,
    fun t k => (Lagrange.basis Finset.univ node t).coeff k.val, ?_⟩
  intro i j k
  let P : Polynomial K := Polynomial.X ^ (i.val + j.val)
  have hdeg : P.degree < Fintype.card (Fin (r+s-1)) := by
    rw [Fintype.card_fin]
    apply Polynomial.degree_le_natDegree.trans_lt
    apply WithBot.coe_lt_coe.mpr
    rw [show P.natDegree = i.val+j.val by simp [P]]
    have hi := i.isLt
    have hj := j.isLt
    change i.val + j.val < r+s-1
    omega
  have hP : P = Lagrange.interpolate Finset.univ node (fun t => P.eval (node t)) :=
    Lagrange.eq_interpolate hn.injOn (by simpa using hdeg)
  have hcoeff := congrArg (fun Q : Polynomial K => Q.coeff k.val) hP
  rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at hcoeff
  calc
    _ = ∑ t, (Polynomial.C (P.eval (node t)) *
        Lagrange.basis Finset.univ node t).coeff k.val := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Polynomial.coeff_C_mul]
      simp [P, pow_add]
      ring
    _ = P.coeff k.val := hcoeff.symm
    _ = _ := by simp [P, Polynomial.coeff_X_pow, eq_comm]


/-- Wolstenholme's inequality in the form used to convert the angular
constraint on tensor characters into a weighted exponent bound. -/
theorem rectangular_wolstenholme (A B C u v w : ℝ)
    (hangles : A+B+C = Real.pi) :
    2*(v*w*Real.cos A + w*u*Real.cos B + u*v*Real.cos C) ≤ u^2 + v^2 + w^2 := by
  have hA : Real.cos A = -(Real.cos C * Real.cos B - Real.sin C * Real.sin B) := by
    have he : A = Real.pi - (C+B) := by linarith
    rw [he, Real.cos_pi_sub, Real.cos_add]
  have hB := Real.sin_sq_add_cos_sq B
  have hC := Real.sin_sq_add_cos_sq C
  have hid :
      (u-v*Real.cos C-w*Real.cos B)^2 + (v*Real.sin C-w*Real.sin B)^2 =
        u^2+v^2+w^2 - 2*(v*w*Real.cos A+w*u*Real.cos B+u*v*Real.cos C) := by
    rw [hA]
    linear_combination w^2*hB + v^2*hC
  have hnonneg := add_nonneg
    (sq_nonneg (u-v*Real.cos C-w*Real.cos B))
    (sq_nonneg (v*Real.sin C-w*Real.sin B))
  rw [hid] at hnonneg
  linarith

/-- The angular constraint implies the input/output-size exponent on
the branch where the smallest coefficient is at most the harmonic threshold. -/
theorem rectangular_angle_size_bound (a b c A B C : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a+b) (hc : c ≤ a*b/(a+b))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hA' : A ≤ Real.pi/2) (hB' : B ≤ Real.pi/2) (hC' : C ≤ Real.pi/2)
    (hsum : Real.pi/2 ≤ A+B+C) :
    a*Real.cos A^2 + b*Real.cos B^2 + c*Real.cos C^2 ≤ a+b := by
  let t := (Real.pi/2)/(A+B+C)
  have hsum' : 0 < A+B+C := (half_pos Real.pi_pos).trans_le hsum
  have ht : 0 ≤ t := div_nonneg (half_pos Real.pi_pos).le hsum'.le
  have ht' : t ≤ 1 := (div_le_one hsum').2 hsum
  have he : 2*(t*A)+2*(t*B)+2*(t*C) = Real.pi := by
    calc
      _ = 2*(t*(A+B+C)) := by ring
      _ = _ := by dsimp [t]; rw [div_mul_cancel₀ _ hsum'.ne']; ring
  have hmono (D : ℝ) (hD : 0 ≤ D) (hD' : D ≤ Real.pi/2) :
      Real.cos D^2 ≤ Real.cos (t*D)^2 := by
    have hle : t*D ≤ D := mul_le_of_le_one_left hD ht'
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg ht hD)
      (by linarith [Real.pi_pos]) hle
    have hnon := Real.cos_nonneg_of_mem_Icc (show D ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [Real.pi_pos], hD'⟩)
    exact pow_le_pow_left₀ hnon hcos _
  have hangle := rectangular_wolstenholme _ _ _ b a (a+b) he
  have hdouble (D : ℝ) : Real.cos (2*D) = 2*Real.cos D^2-1 := by
    rw [Real.cos_two_mul]
  simp only [hdouble] at hangle
  have hbound : (a+b)*(a*Real.cos (t*A)^2 + b*Real.cos (t*B)^2) +
      a*b*Real.cos (t*C)^2 ≤ (a+b)*(a+b) := by
    nlinarith only [hangle]
  calc
    _ ≤ a*Real.cos A^2 + b*Real.cos B^2 + (a*b/(a+b))*Real.cos C^2 := by
      gcongr
    _ ≤ a*Real.cos (t*A)^2 + b*Real.cos (t*B)^2 + (a*b/(a+b))*Real.cos (t*C)^2 :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hmono A hA hA') ha)
        (mul_le_mul_of_nonneg_left (hmono B hB hB') hb))
        (mul_le_mul_of_nonneg_left (hmono C hC hC') (div_nonneg (mul_nonneg ha hb) hab.le))
    _ ≤ a+b := by
      apply le_of_mul_le_mul_left _ hab
      calc
        _ = (a+b)*(a*Real.cos (t*A)^2 + b*Real.cos (t*B)^2) +
            a*b*Real.cos (t*C)^2 := by
          field_simp [hab.ne']
        _ ≤ _ := hbound

/-- The two sorted selector shapes of the APSP witness lie on the
size-bound branch of the angular estimate. -/
theorem apsp_selector_angle_bounds (A B C : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hA' : A ≤ Real.pi/2) (hB' : B ≤ Real.pi/2) (hC' : C ≤ Real.pi/2)
    (hsum : Real.pi/2 ≤ A+B+C) :
    11*Real.cos A^2 + (11/10)*Real.cos B^2 + Real.cos C^2 ≤ 121/10 ∧
    10*Real.cos A^2 + Real.cos B^2 + (9/10)*Real.cos C^2 ≤ 11 := by
  constructor
  · convert rectangular_angle_size_bound 11 (11/10) 1 A B C
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hA hB hC hA' hB' hC' hsum using 1 <;> ring
  · convert rectangular_angle_size_bound 10 1 (9/10) A B C
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hA hB hC hA' hB' hC' hsum using 1 <;> ring

/-- A quadratic nonnegative on all positive ratios constrains its
linear coefficient, including when either endpoint coefficient vanishes. -/
theorem quadratic_positive_ratio_bound (A B C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : ∀ t > 0, 0 ≤ A*t^2+B*t+C) : -2*Real.sqrt (A*C) ≤ B := by
  by_cases hb : 0 ≤ B
  · linarith [Real.sqrt_nonneg (A*C)]
  · have hd : discrim A B C ≤ 0 := by
      apply discrim_le_zero
      intro t
      by_cases ht : 0 < t
      · simpa only [pow_two] using h t ht
      · exact add_nonneg (add_nonneg (mul_nonneg hA (mul_self_nonneg t))
          (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hb) (le_of_not_gt ht))) hC
    have hs := Real.sq_sqrt (mul_nonneg hA hC)
    unfold discrim at hd
    by_contra! he
    have hmul := mul_pos (show 0 < -B - 2*Real.sqrt (A*C) by linarith)
      (show 0 < -B + 2*Real.sqrt (A*C) by linarith [Real.sqrt_nonneg (A*C)])
    nlinarith only [hd, hs, hmul]

/-- The pairwise rational bound forces a lower bound on the product
of the two directed offsets. -/
theorem rectangular_pair_offset_bound (p q c d : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hp' : p ≤ 1) (hq' : q ≤ 1)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ t > 0, p/(1+c*t) + q*t/(t+d) ≤ 1) :
    Real.sqrt (p*q) - Real.sqrt ((1-p)*(1-q)) ≤ Real.sqrt (c*d) := by
  have hquad (t : ℝ) (ht : 0 < t) :
      0 ≤ ((1-q)*c)*t^2+(1-p-q+c*d)*t+(1-p)*d := by
    have h₁ : 0 < 1+c*t := by positivity
    have h₂ : 0 < t+d := by positivity
    have hh := mul_nonneg (sub_nonneg.mpr (h t ht)) (mul_nonneg h₁.le h₂.le)
    calc
      0 ≤ (1-(p/(1+c*t)+q*t/(t+d)))*((1+c*t)*(t+d)) := hh
      _ = _ := by
        field_simp [h₁.ne', h₂.ne']
        ring
  have hlin := quadratic_positive_ratio_bound _ _ _
    (mul_nonneg (sub_nonneg.mpr hq') hc) (mul_nonneg (sub_nonneg.mpr hp') hd) hquad
  have he : Real.sqrt (((1-q)*c)*((1-p)*d)) =
      Real.sqrt ((1-p)*(1-q)) * Real.sqrt (c*d) := by
    rw [show ((1-q)*c)*((1-p)*d) = ((1-p)*(1-q))*(c*d) by ring,
      Real.sqrt_mul (mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hq'))]
  rw [he] at hlin
  have hs₁ := Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hq'))
  have hs₂ := Real.sq_sqrt (mul_nonneg hc hd)
  have hs₃ := Real.sq_sqrt (mul_nonneg hp hq)
  by_contra! hbad
  have hmul := mul_pos
    (show 0 < Real.sqrt (p*q) - (Real.sqrt ((1-p)*(1-q)) + Real.sqrt (c*d)) by linarith)
    (show 0 < Real.sqrt (p*q) + (Real.sqrt ((1-p)*(1-q)) + Real.sqrt (c*d)) by
      linarith [Real.sqrt_nonneg ((1-p)*(1-q)), Real.sqrt_nonneg (c*d)])
  nlinarith only [hlin, hs₁, hs₂, hs₃, hmul]

/-- In the first quadrant the offset inequality bounds the cosine
of the sum of the two dot-product angles. -/
theorem rectangular_pair_angle_bound (A B c d : ℝ)
    (hA : 0 ≤ A) (hA' : A ≤ Real.pi/2) (hB : 0 ≤ B) (hB' : B ≤ Real.pi/2)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ t > 0, Real.cos A^2/(1+c*t) + Real.cos B^2*t/(t+d) ≤ 1) :
    Real.cos (A+B) ≤ Real.sqrt (c*d) := by
  have hs (x : ℝ) : 1 - Real.cos x^2 = Real.sin x^2 := by
    linarith [Real.sin_sq_add_cos_sq x]
  have hp (x : ℝ) : Real.cos x^2 ≤ 1 := by
    linarith [hs x, sq_nonneg (Real.sin x)]
  have hcpos (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ Real.pi/2) : 0 ≤ Real.cos x :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hx'⟩
  have hspos (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ Real.pi/2) : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_pos])
  have hab := rectangular_pair_offset_bound _ _ c d
    (sq_nonneg (Real.cos A)) (sq_nonneg (Real.cos B)) (hp A) (hp B) hc hd h
  rw [hs A, hs B, Real.sqrt_mul (sq_nonneg (Real.cos A)),
    Real.sqrt_mul (sq_nonneg (Real.sin A)),
    Real.sqrt_sq (hcpos A hA hA'), Real.sqrt_sq (hcpos B hB hB'),
    Real.sqrt_sq (hspos A hA hA'), Real.sqrt_sq (hspos B hB hB')] at hab
  simpa only [Real.cos_add] using hab

/-- Three pairwise cosine bounds and the three directed offset
budgets imply the angular constraint. -/
theorem rectangular_angles_of_offsets (A B C ab ac ba bc ca cb : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hab : 0 ≤ ab) (hac : 0 ≤ ac) (hba : 0 ≤ ba)
    (hbc : 0 ≤ bc) (hca : 0 ≤ ca) (hcb : 0 ≤ cb)
    (hbudgetA : ab+ac ≤ 1) (hbudgetB : ba+bc ≤ 1) (hbudgetC : ca+cb ≤ 1)
    (hAB : Real.cos (A+B) ≤ Real.sqrt (ab*ba))
    (hAC : Real.cos (A+C) ≤ Real.sqrt (ac*ca))
    (hBC : Real.cos (B+C) ≤ Real.sqrt (bc*cb)) :
    Real.pi/2 ≤ A+B+C := by
  by_contra! hsmall
  have hcos (D : ℝ) (hlo : -(Real.pi/2) < D) (hhi : D < Real.pi/2) :
      0 < Real.cos D := Real.cos_pos_of_mem_Ioo ⟨hlo,hhi⟩
  have ha := hcos A (by linarith [Real.pi_pos]) (by linarith)
  have hb := hcos B (by linarith [Real.pi_pos]) (by linarith)
  have hc := hcos C (by linarith [Real.pi_pos]) (by linarith)
  have row (X Y Z : ℝ) (hy : 0 ≤ Y) (hz : 0 ≤ Z) (hx : 0 ≤ X)
      (hs : X+Y+Z < Real.pi/2) :
      Real.cos X < Real.cos (X+Y)*Real.cos Y + Real.cos (X+Z)*Real.cos Z := by
    have h₁ := Real.two_mul_cos_mul_cos (X+Y) Y
    have h₂ := Real.two_mul_cos_mul_cos (X+Z) Z
    rw [show X+Y-Y = X by ring] at h₁
    rw [show X+Z-Z = X by ring] at h₂
    have h₃ := Real.cos_add_cos (X+Y+Y) (X+Z+Z)
    rw [show (X+Y+Y+(X+Z+Z))/2 = X+Y+Z by ring,
      show (X+Y+Y-(X+Z+Z))/2 = Y-Z by ring] at h₃
    have hpos := mul_pos (hcos (X+Y+Z) (by linarith [Real.pi_pos]) hs)
      (hcos (Y-Z) (by linarith) (by linarith))
    linarith only [h₁,h₂,h₃,hpos]
  have hrowA := mul_lt_mul_of_pos_right (row A B C hB hC hA hsmall) ha
  have hrowB := mul_lt_mul_of_pos_right (row B A C hA hC hB (by linarith)) hb
  have hrowC := mul_lt_mul_of_pos_right (row C A B hA hB hC (by linarith)) hc
  rw [add_comm B A] at hrowB
  rw [add_comm C A, add_comm C B] at hrowC
  have pair (X Y c d : ℝ) (hx : 0 ≤ Real.cos X) (hy : 0 ≤ Real.cos Y)
      (hc : 0 ≤ c) (hd : 0 ≤ d) (h : Real.cos (X+Y) ≤ Real.sqrt (c*d)) :
      2*Real.cos (X+Y)*Real.cos X*Real.cos Y ≤ c*Real.cos X^2+d*Real.cos Y^2 := by
    have hmul := mul_le_mul_of_nonneg_right h (mul_nonneg hx hy)
    rw [Real.sqrt_mul hc] at hmul
    have hsq := sq_nonneg (Real.sqrt c*Real.cos X - Real.sqrt d*Real.cos Y)
    nlinarith only [hmul, hsq, congrArg (fun z : ℝ => z*Real.cos X^2) (Real.sq_sqrt hc),
      congrArg (fun z : ℝ => z*Real.cos Y^2) (Real.sq_sqrt hd)]
  have hpAB := pair A B ab ba ha.le hb.le hab hba hAB
  have hpAC := pair A C ac ca ha.le hc.le hac hca hAC
  have hpBC := pair B C bc cb hb.le hc.le hbc hcb hBC
  have hboundA := mul_le_mul_of_nonneg_right hbudgetA (sq_nonneg (Real.cos A))
  have hboundB := mul_le_mul_of_nonneg_right hbudgetB (sq_nonneg (Real.cos B))
  have hboundC := mul_le_mul_of_nonneg_right hbudgetC (sq_nonneg (Real.cos C))
  nlinarith only [hrowA,hrowB,hrowC,hpAB,hpAC,hpBC,hboundA,hboundB,hboundC]

/-- The ratio inequalities and the offset budgets imply the two
weighted bounds needed by the selector shapes. -/
theorem apsp_selector_bounds_of_ratios (A B C ab ac ba bc ca cb : ℝ)
    (hA : A ∈ Set.Icc 0 (Real.pi/2)) (hB : B ∈ Set.Icc 0 (Real.pi/2))
    (hC : C ∈ Set.Icc 0 (Real.pi/2))
    (hab : 0 ≤ ab) (hac : 0 ≤ ac) (hba : 0 ≤ ba)
    (hbc : 0 ≤ bc) (hca : 0 ≤ ca) (hcb : 0 ≤ cb)
    (hbudgetA : ab+ac ≤ 1) (hbudgetB : ba+bc ≤ 1) (hbudgetC : ca+cb ≤ 1)
    (hAB : ∀ t > 0, Real.cos A^2/(1+ab*t) + Real.cos B^2*t/(t+ba) ≤ 1)
    (hAC : ∀ t > 0, Real.cos A^2/(1+ac*t) + Real.cos C^2*t/(t+ca) ≤ 1)
    (hBC : ∀ t > 0, Real.cos B^2/(1+bc*t) + Real.cos C^2*t/(t+cb) ≤ 1) :
    11*Real.cos A^2 + (11/10)*Real.cos B^2 + Real.cos C^2 ≤ 121/10 ∧
    10*Real.cos A^2 + Real.cos B^2 + (9/10)*Real.cos C^2 ≤ 11 := by
  apply apsp_selector_angle_bounds A B C hA.1 hB.1 hC.1 hA.2 hB.2 hC.2
  exact rectangular_angles_of_offsets A B C ab ac ba bc ca cb hA.1 hB.1 hC.1
    hab hac hba hbc hca hcb hbudgetA hbudgetB hbudgetC
    (rectangular_pair_angle_bound A B ab ba hA.1 hA.2 hB.1 hB.2 hab hba hAB)
    (rectangular_pair_angle_bound A C ac ca hA.1 hA.2 hC.1 hC.2 hac hca hAC)
    (rectangular_pair_angle_bound B C bc cb hB.1 hB.2 hC.1 hC.2 hbc hcb hBC)

/-- Comparison at positive increments bounds the right derivative at
zero when the functions agree there. -/
theorem deriv_zero_le_of_pos_comparison (f g : ℝ → ℝ) (df dg : ℝ)
    (hf : HasDerivAt f df 0) (hg : HasDerivAt g dg 0)
    (hzero : f 0 = g 0) (h : ∀ x > 0, f x ≤ g x) : df ≤ dg := by
  have hd := (hg.sub hf).hasDerivWithinAt (s := Set.Ioi 0)
  have hlim := hasDerivWithinAt_iff_tendsto_slope.mp hd
  have he : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi 0 := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff]
    exact ⟨And.left, fun hx => ⟨hx,hx.ne'⟩⟩
  rw [he] at hlim
  apply sub_nonneg.mp
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  rw [slope_fun_def_field]
  simp only [Pi.sub_apply, hzero, sub_self, sub_zero]
  exact div_nonneg (sub_nonneg.mpr (h x hx')) hx'.le

/-- Taking the first-order coefficient of the finite increment comparison
gives the two-variable ratio inequality. -/
theorem rectangular_ratio_of_finite_increment (p q c d r s : ℝ)
    (hc : 0 ≤ c) (hr : 0 < r) (hs : 0 < s)
    (h : ∀ e > 0,
      (1+e*r/(r+d*s))^q * (1+e*s/(s+c*(1+e)*r))^p ≤ 1+e) :
    p*s/(s+c*r) + q*r/(r+d*s) ≤ 1 := by
  let F : ℝ → ℝ := fun e => 1+e*r/(r+d*s)
  let G : ℝ → ℝ := fun e => 1+e*s/(s+c*(1+e)*r)
  have hF : HasDerivAt F (r/(r+d*s)) 0 := by
    simpa [F] using (((hasDerivAt_id (0 : ℝ)).mul_const r).div_const (r+d*s)).const_add 1
  have hden : 0 < s+c*r := by positivity
  have hdG : HasDerivAt (fun e : ℝ => s+c*(1+e)*r) (c*r) 0 := by
    simpa [mul_comm] using (((hasDerivAt_id (0 : ℝ)).const_add 1).const_mul c |>.mul_const r).const_add s
  have hG : HasDerivAt G (s/(s+c*r)) 0 := by
    have he : s*(s+c*r)*((s+c*r)⁻¹*(s+c*r)⁻¹) = s*(s+c*r)⁻¹ := by
      field_simp [hden.ne']
    simpa [G, div_eq_mul_inv, pow_two, he] using
      (((hasDerivAt_id (0 : ℝ)).mul_const s).div hdG (by simpa using hden.ne')).const_add 1
  have hF0 : F 0 = 1 := by simp [F]
  have hG0 : G 0 = 1 := by simp [G]
  have hprod : HasDerivAt (fun e => F e ^ q * G e ^ p)
      (p*s/(s+c*r) + q*r/(r+d*s)) 0 := by
    have hF' : HasDerivAt (fun e => F e ^ q) (r/(r+d*s)*q) 0 := by
      simpa only [hF0, Real.one_rpow, mul_one] using
        hF.rpow_const (p := q) (Or.inl (by rw [hF0]; norm_num))
    have hG' : HasDerivAt (fun e => G e ^ p) (s/(s+c*r)*p) 0 := by
      simpa only [hG0, Real.one_rpow, mul_one] using
        hG.rpow_const (p := p) (Or.inl (by rw [hG0]; norm_num))
    have hpq := hF'.mul hG'
    simp only [hF0, hG0, Real.one_rpow, mul_one, one_mul] at hpq
    rw [show r/(r+d*s)*q+s/(s+c*r)*p = p*s/(s+c*r)+q*r/(r+d*s) by ring] at hpq
    exact hpq
  exact deriv_zero_le_of_pos_comparison _ _ _ _ hprod
    (by simpa using (hasDerivAt_id (0 : ℝ)).const_add 1)
    (by simp [hF0,hG0]) h

/-- Homogeneity combines the two directed coordinate growth estimates
into the pairwise ratio inequality. -/
theorem rectangular_ratio_of_coordinate_growth (g : ℝ → ℝ → ℝ) (p q c d : ℝ)
    (hc : 0 ≤ c)
    (hpos : ∀ r s, 0 < r → 0 < s → 0 < g r s)
    (hhom : ∀ k r s, 0 < k → 0 < r → 0 < s → g (k*r) (k*s) = k*g r s)
    (hfirst : ∀ r s h, 0 < r → 0 < s → 0 < h →
      g r s * (1+h*r/(r+d*s))^q ≤ g ((1+h)*r) s)
    (hsecond : ∀ r s h, 0 < r → 0 < s → 0 < h →
      g r s * (1+h*s/(s+c*r))^p ≤ g r ((1+h)*s)) :
    ∀ t > 0, p/(1+c*t) + q*t/(t+d) ≤ 1 := by
  intro t ht
  suffices h : ∀ e > 0, (1+e*t/(t+d*1))^q * (1+e*1/(1+c*(1+e)*t))^p ≤ 1+e by
    simpa using rectangular_ratio_of_finite_increment p q c d t 1 hc ht one_pos h
  intro e he
  have hscale : 0 < 1+e := by positivity
  have ht' : 0 < (1+e)*t := mul_pos hscale ht
  have hx := hfirst t 1 e ht one_pos he
  have hy := hsecond ((1+e)*t) 1 e ht' one_pos he
  have hbase : 0 ≤ (1+e*1/(1+c*(1+e)*t))^p := by
    apply Real.rpow_nonneg
    positivity
  have hz := mul_le_mul_of_nonneg_right hx hbase
  have hfinal := hz.trans (by simpa only [mul_assoc] using hy)
  rw [hhom (1+e) t 1 hscale ht one_pos] at hfinal
  apply le_of_mul_le_mul_left _ (hpos t 1 ht one_pos)
  simpa only [mul_assoc, mul_comm (1+e) (g t 1)] using hfinal

/-- An affine upper envelope and a lower increment slope yield the
multiplicative increase for a powered convolution profile. -/
theorem rectangular_power_growth_of_affine (F : ℝ → ℝ) (L c p x y : ℝ)
    (hF : 0 ≤ F x) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hx : 0 < x) (hy : 0 ≤ y)
    (hupper : F x ≤ L*(x+c)) (hincr : F x+L*y ≤ F (x+y)) :
    (F x)^p * (1+y/(x+c))^p ≤ (F (x+y))^p := by
  have hden : 0 < x+c := by positivity
  have hb : 0 ≤ 1+y/(x+c) := by positivity
  rw [← Real.mul_rpow hF hb]
  apply Real.rpow_le_rpow (mul_nonneg hF hb) _ hp
  calc
    _ = F x + (F x/(x+c))*y := by ring
    _ ≤ F x + L*y := by
      gcongr
      exact (div_le_iff₀ hden).2 hupper
    _ ≤ _ := hincr

/-- After shifting the profile argument by one half, the coupled
tripling inequalities compare values at (x) and (3x). They force
the limiting slopes to agree and bound the sum of the two profiles. -/
theorem rectangular_common_slope_tripling (F G : ℝ → ℝ) (LF LG : ℝ)
    (hf : Filter.Tendsto (fun x => F x / x) Filter.atTop (nhds LF))
    (hg : Filter.Tendsto (fun x => G x / x) Filter.atTop (nhds LG))
    (hF : ∀ x > (1/2 : ℝ), 2*F x+G x ≤ F (3*x))
    (hG : ∀ x > (1/2 : ℝ), F x+2*G x ≤ G (3*x)) :
    LF = LG ∧ ∀ x > (1/2 : ℝ), F x+G x ≤ 2*LF*x := by
  have hscale : Filter.Tendsto (fun x : ℝ => 3*x) Filter.atTop Filter.atTop :=
    (Filter.tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 3)).2 Filter.tendsto_id
  have hcompare (f g : ℝ → ℝ) (l m : ℝ)
      (hf : Filter.Tendsto (fun x => f x / x) Filter.atTop (nhds l))
      (hg : Filter.Tendsto (fun x => g x / x) Filter.atTop (nhds m))
      (h : ∀ x > (1/2 : ℝ), 2*f x+g x ≤ f (3*x)) : m ≤ l := by
    have hlim : (2*l+m)/3 ≤ l := by
      apply le_of_tendsto_of_tendsto (((hf.const_mul 2).add hg).div_const 3) (hf.comp hscale)
      filter_upwards [Filter.eventually_gt_atTop (1/2 : ℝ)] with x hx
      have hx' : 0 < x := by linarith
      change (2*(f x/x)+g x/x)/3 ≤ f (3*x)/(3*x)
      calc
        _ = (2*f x+g x)/(3*x) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (h x hx) (by positivity)
    linarith
  have he : LF = LG := le_antisymm
    (hcompare G F LG LF hg hf (fun x hx => by simpa only [add_comm] using hG x hx))
    (hcompare F G LF LG hf hg hF)
  refine ⟨he, fun x hx => ?_⟩
  have hx' : 0 < x := by linarith
  let X (n : ℕ) : ℝ := 3^n*x
  have hX : Filter.Tendsto X Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).atTop_mul_const hx'
  have hXlarge (n : ℕ) : (1/2 : ℝ) < X n := by
    have hpow : (1 : ℝ) ≤ 3^n := one_le_pow₀ (by norm_num)
    exact hx.trans_le (by simpa [X] using mul_le_mul_of_nonneg_right hpow hx'.le)
  have hXstep (n : ℕ) : X (n+1) = 3*X n := by simp [X,pow_succ]; ring
  have hstep (n : ℕ) : F (X n)/X n+G (X n)/X n ≤ F (X (n+1))/X (n+1)+G (X (n+1))/X (n+1) := by
    have h := add_le_add (hF (X n) (hXlarge n)) (hG (X n) (hXlarge n))
    have hn : 0 < X n := by linarith [hXlarge n]
    rw [hXstep]
    calc
      _ = (3*(F (X n)+G (X n)))/(3*X n) := by ring
      _ ≤ (F (3*X n)+G (3*X n))/(3*X n) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith
      _ = _ := by ring
  have hmono : Monotone (fun n => F (X n)/X n+G (X n)/X n) := monotone_nat_of_le_succ hstep
  have hlim : F x/x+G x/x ≤ LF+LG := by
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds ((hf.comp hX).add (hg.comp hX))
    intro n
    simpa [X] using hmono (Nat.zero_le n)
  have hsum : (F x+G x)/x ≤ LF+LG := by rwa [add_div]
  have hb := (div_le_iff₀ hx').mp hsum
  rw [← he] at hb
  linarith

/-- A common positive slope and the combined envelope produce two
individual affine envelopes whose offsets sum to at most one. -/
theorem rectangular_offsets_of_common_slope (F G : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (hF : ∀ x > 0, L*x ≤ F x) (hG : ∀ x > 0, L*x ≤ G x)
    (hFi : ∀ x y, 0 < x → x ≤ y → F x+L*(y-x) ≤ F y)
    (hGi : ∀ x y, 0 < x → x ≤ y → G x+L*(y-x) ≤ G y)
    (hsum : ∀ x > 0, F x+G x ≤ L*(2*x+1)) :
    ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ c+d ≤ 1 ∧
      (∀ x > 0, F x ≤ L*(x+c)) ∧ (∀ x > 0, G x ≤ L*(x+d)) := by
  let U (x : ℝ) := F x/L-x
  let V (x : ℝ) := G x/L-x
  have hU (x : ℝ) (hx : 0 < x) : 0 ≤ U x := by
    exact sub_nonneg.mpr ((le_div_iff₀ hL).2 (by simpa [mul_comm] using hF x hx))
  have hV (x : ℝ) (hx : 0 < x) : 0 ≤ V x := by
    exact sub_nonneg.mpr ((le_div_iff₀ hL).2 (by simpa [mul_comm] using hG x hx))
  have hUV (x : ℝ) (hx : 0 < x) : U x+V x ≤ 1 := by
    have h := (div_le_iff₀ hL).2 (show F x+G x ≤ (2*x+1)*L by
      simpa [mul_comm] using hsum x hx)
    dsimp [U,V]
    rw [add_div] at h
    linarith
  have hUi (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : U x ≤ U y := by
    have h := div_le_div_of_nonneg_right (hFi x y hx hxy) hL.le
    rw [add_div, mul_comm L, mul_div_cancel_right₀ _ hL.ne'] at h
    dsimp [U]
    linarith
  have hVi (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : V x ≤ V y := by
    have h := div_le_div_of_nonneg_right (hGi x y hx hxy) hL.le
    rw [add_div, mul_comm L, mul_div_cancel_right₀ _ hL.ne'] at h
    dsimp [V]
    linarith
  let S := U '' Set.Ioi 0
  let T := V '' Set.Ioi 0
  have hSne : S.Nonempty := ⟨U 1, ⟨1,by simp,rfl⟩⟩
  have hTne : T.Nonempty := ⟨V 1, ⟨1,by simp,rfl⟩⟩
  have hST (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : U x+V y ≤ 1 :=
    (add_le_add (hUi x (max x y) hx (le_max_left _ _))
      (hVi y (max x y) hy (le_max_right _ _))).trans (hUV _ (hx.trans_le (le_max_left _ _)))
  have hSb : BddAbove S := ⟨1, by
    rintro _ ⟨x,hx,rfl⟩
    linarith [hUV x hx,hV x hx]⟩
  have hTb : BddAbove T := ⟨1, by
    rintro _ ⟨x,hx,rfl⟩
    linarith [hUV x hx,hU x hx]⟩
  have hsup : sSup S + sSup T ≤ 1 := by
    have h := csSup_le hSne (show ∀ z ∈ S, z ≤ 1-sSup T by
      rintro _ ⟨x,hx,rfl⟩
      have hh := csSup_le hTne (show ∀ z ∈ T, z ≤ 1-U x by
        rintro _ ⟨y,hy,rfl⟩
        linarith [hST x y hx hy])
      linarith)
    linarith
  refine ⟨sSup S,sSup T,(hU 1 zero_lt_one).trans (le_csSup hSb ⟨1,by simp,rfl⟩),
    (hV 1 zero_lt_one).trans (le_csSup hTb ⟨1,by simp,rfl⟩),hsup,?_,?_⟩
  · intro x hx
    have h := le_csSup hSb (show U x ∈ S from ⟨x,hx,rfl⟩)
    rw [mul_comm L]
    apply (div_le_iff₀ hL).1
    dsimp [U] at h
    linarith
  · intro x hx
    have h := le_csSup hTb (show V x ∈ T from ⟨x,hx,rfl⟩)
    rw [mul_comm L]
    apply (div_le_iff₀ hL).1
    dsimp [V] at h
    linarith

/-- A nonnegative, increasing, concave convolution profile
has a limiting slope, which is a lower bound on every forward secant. -/
theorem rectangular_concave_profile_slope (F : ℝ → ℝ)
    (hconc : ConcaveOn ℝ (Set.Ioi 0) F) (hmono : MonotoneOn F (Set.Ioi 0))
    (hpos : ∀ x > 0, 0 ≤ F x) :
    ∃ L : ℝ, 0 ≤ L ∧ Filter.Tendsto (fun x => F x/x) Filter.atTop (nhds L) ∧
      (∀ x y, 0 < x → x ≤ y → F x+L*(y-x) ≤ F y) ∧
      ∀ x > 0, L*x ≤ F x := by
  let D (x : ℝ) := slope F 1 (max 2 x)
  have hD : Antitone D := by
    intro x y hxy
    apply hconc.antitoneOn_slope_gt (by simp : (1 : ℝ) ∈ Set.Ioi 0)
    · have hx := le_max_left (2 : ℝ) x
      exact ⟨show 0 < max 2 x by linarith, show 1 < max 2 x by linarith⟩
    · have hy := le_max_left (2 : ℝ) y
      exact ⟨show 0 < max 2 y by linarith, show 1 < max 2 y by linarith⟩
    · exact max_le_max_left _ hxy
  have hDb : BddBelow (Set.range D) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x,rfl⟩
    have hh := le_max_left (2 : ℝ) x
    dsimp [D]
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hmono (by simp) (by change 0 < max 2 x; linarith)
      (by linarith))) (by linarith)
  let L := ⨅ x, D x
  have hlimD : Filter.Tendsto D Filter.atTop (nhds L) := tendsto_atTop_ciInf hD hDb
  have hinv (c : ℝ) : Filter.Tendsto (fun x : ℝ => c/x) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero : Filter.Tendsto (fun x : ℝ => x⁻¹) Filter.atTop (nhds 0)).const_mul c
  have hopen (c : ℝ) : Filter.Tendsto (fun x : ℝ => 1-c/x) Filter.atTop (nhds 1) := by
    simpa using (hinv c).const_sub 1
  have hlim : Filter.Tendsto (fun x => F x/x) Filter.atTop (nhds L) := by
    have hh := (hlimD.mul (hopen 1)).add (hinv (F 1))
    simp only [mul_one, add_zero] at hh
    apply hh.congr'
    filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with x hx
    have hx₀ : x ≠ 0 := by linarith
    have hx₁ : x-1 ≠ 0 := by linarith
    dsimp [D]
    rw [max_eq_right hx.le, slope_def_field]
    field_simp [hx₀, hx₁]
    ring
  have hL : 0 ≤ L := by
    apply ge_of_tendsto hlim
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_nonneg (hpos x hx) hx.le
  have hsec (y : ℝ) : Filter.Tendsto (fun z => (F z-F y)/(z-y)) Filter.atTop (nhds L) := by
    have hh := (hlim.sub (hinv (F y))).div (hopen y) (by norm_num : (1 : ℝ) ≠ 0)
    simp only [sub_zero, div_one] at hh
    apply hh.congr'
    filter_upwards [Filter.eventually_gt_atTop (max 0 y)] with z hz
    have hz₀ : z ≠ 0 := (lt_of_le_of_lt (le_max_left _ _) hz).ne'
    have hzy : z-y ≠ 0 := by linarith [lt_of_le_of_lt (le_max_right 0 y) hz]
    change (F z/z-F y/z)/(1-y/z) = (F z-F y)/(z-y)
    field_simp [hz₀,hzy]
  have hinc (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : F x+L*(y-x) ≤ F y := by
    rcases hxy.eq_or_lt with rfl | hlt
    · simp
    have h : L ≤ (F y-F x)/(y-x) := by
      apply le_of_tendsto (hsec y)
      filter_upwards [Filter.eventually_gt_atTop y] with z hz
      exact hconc.slope_anti_adjacent hx (hx.trans (hlt.trans hz)) hlt hz
    have hh := (le_div_iff₀ (sub_pos.mpr hlt)).mp h
    linarith
  refine ⟨L,hL,hlim,hinc,?_⟩
  intro x hx
  by_contra! hbad
  have hL' : 0 < L := by
    by_contra! hn
    have he : L = 0 := le_antisymm hn hL
    simp [he,not_lt_of_ge (hpos x hx)] at hbad
  let z := (L*x-F x)/(2*L)
  have hz : 0 < z := div_pos (sub_pos.mpr hbad) (by positivity)
  have hF : 0 ≤ F x := hpos x hx
  have hzx : z ≤ x := (div_le_iff₀ (by positivity : 0 < 2*L)).2 (by nlinarith)
  have he : 2*L*z = L*x-F x := by
    dsimp [z]
    rw [mul_div_cancel₀ _ (by positivity : 2*L ≠ 0)]
  have hi := hinc z x hz hzx
  nlinarith only [hi,hpos z hz,he,hbad]

/-- Concavity and coupled tripling give the common increment slope
and both affine offset bounds for the unshifted profiles. -/
theorem rectangular_concave_profiles_affine (F G : ℝ → ℝ)
    (hFc : ConcaveOn ℝ (Set.Ioi 0) F) (hGc : ConcaveOn ℝ (Set.Ioi 0) G)
    (hFm : MonotoneOn F (Set.Ioi 0)) (hGm : MonotoneOn G (Set.Ioi 0))
    (hFl : ∀ x > 0, 0 < F x) (hGl : ∀ x > 0, 0 < G x)
    (hF : ∀ x > 0, 2*F x+G x ≤ F (3*x+1))
    (hG : ∀ x > 0, F x+2*G x ≤ G (3*x+1)) :
    ∃ L c d : ℝ, 0 < L ∧ 0 ≤ c ∧ 0 ≤ d ∧ c+d ≤ 1 ∧
      (∀ x > 0, F x ≤ L*(x+c)) ∧ (∀ x > 0, G x ≤ L*(x+d)) ∧
      (∀ x y, 0 < x → x ≤ y → F x+L*(y-x) ≤ F y) ∧
      (∀ x y, 0 < x → x ≤ y → G x+L*(y-x) ≤ G y) := by
  obtain ⟨LF,_,hlimF,hincF,hlowerF⟩ := rectangular_concave_profile_slope F hFc hFm (fun x hx => (hFl x hx).le)
  obtain ⟨LG,_,hlimG,hincG,hlowerG⟩ := rectangular_concave_profile_slope G hGc hGm (fun x hx => (hGl x hx).le)
  have hshift : Filter.Tendsto (fun x : ℝ => x-1/2) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.2
    intro y
    filter_upwards [Filter.eventually_ge_atTop (y+1/2)] with x hx
    linarith
  have hfactor : Filter.Tendsto (fun x : ℝ => 1-(1/2)/x) Filter.atTop (nhds 1) := by
    simpa only [div_eq_mul_inv, one_mul, mul_zero, sub_zero] using
      ((tendsto_inv_atTop_zero : Filter.Tendsto (fun x : ℝ => x⁻¹) Filter.atTop
        (nhds 0)).const_mul (2⁻¹)).const_sub 1
  have htranslate (H : ℝ → ℝ) (L : ℝ)
      (h : Filter.Tendsto (fun x => H x/x) Filter.atTop (nhds L)) :
      Filter.Tendsto (fun x => H (x-1/2)/x) Filter.atTop (nhds L) := by
    have hh := (h.comp hshift).mul hfactor
    rw [mul_one] at hh
    apply hh.congr'
    filter_upwards [Filter.eventually_gt_atTop (1/2 : ℝ)] with x hx
    change H (x-1/2)/(x-1/2)*(1-(1/2)/x) = H (x-1/2)/x
    rw [show 1-(1/2)/x = (x-1/2)/x by rw [sub_div, div_self (by linarith)]]
    rw [← mul_div_assoc, div_mul_cancel₀ _ (by linarith : x-1/2 ≠ 0)]
  have harg (x : ℝ) : 3*(x-1/2)+1 = 3*x-1/2 := by ring
  obtain ⟨he,hbound⟩ := rectangular_common_slope_tripling
    (fun x => F (x-1/2)) (fun x => G (x-1/2)) LF LG (htranslate F LF hlimF)
    (htranslate G LG hlimG)
    (fun x hx => by simpa only [harg] using hF (x-1/2) (sub_pos.mpr hx))
    (fun x hx => by simpa only [harg] using hG (x-1/2) (sub_pos.mpr hx))
  subst LG
  have hsum (x : ℝ) (hx : 0 < x) : F x+G x ≤ LF*(2*x+1) := by
    have h := hbound (x+1/2) (by linarith)
    rw [add_sub_cancel_right] at h
    linarith
  have hLF' : 0 < LF := by
    linarith [hsum 1 one_pos,hFl 1 one_pos,hGl 1 one_pos]
  obtain ⟨c,d,hc,hd,hcd,hupF,hupG⟩ := rectangular_offsets_of_common_slope F G LF
    hLF' hlowerF hlowerG hincF hincG hsum
  exact ⟨LF,c,d,hLF',hc,hd,hcd,hupF,hupG,hincF,hincG⟩

/-- Powered one-variable profiles for opposite orientations provide
the two coordinate growth bounds of a homogeneous convolution. -/
theorem rectangular_ratio_of_affine_profiles
    (g : ℝ → ℝ → ℝ) (F G : ℝ → ℝ) (p q c d LF LG : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hposF : ∀ x > 0, 0 < F x) (hposG : ∀ x > 0, 0 < G x)
    (hupF : ∀ x > 0, F x ≤ LF*(x+c)) (hupG : ∀ x > 0, G x ≤ LG*(x+d))
    (hincF : ∀ x y, 0 < x → x ≤ y → F x+LF*(y-x) ≤ F y)
    (hincG : ∀ x y, 0 < x → x ≤ y → G x+LG*(y-x) ≤ G y)
    (hrepF : ∀ r s, 0 < r → 0 < s → g r s = r*(F (s/r))^p)
    (hrepG : ∀ r s, 0 < r → 0 < s → g r s = s*(G (r/s))^q) :
    ∀ t > 0, p/(1+c*t) + q*t/(t+d) ≤ 1 := by
  have growth (H : ℝ → ℝ) (e c L a b h : ℝ)
      (he : 0 ≤ e) (hc : 0 ≤ c) (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
      (hpos : ∀ x > 0, 0 < H x) (hup : ∀ x > 0, H x ≤ L*(x+c))
      (hinc : ∀ x y, 0 < x → x ≤ y → H x+L*(y-x) ≤ H y) :
      (a*(H (b/a))^e) * (1+h*b/(b+c*a))^e ≤ a*(H ((1+h)*b/a))^e := by
    have hx : 0 < b/a := div_pos hb ha
    have hy : 0 ≤ h*b/a := by positivity
    have hi := hinc (b/a) (b/a+h*b/a) hx (by linarith)
    rw [add_sub_cancel_left] at hi
    have hin := rectangular_power_growth_of_affine H L c e (b/a) (h*b/a)
      (hpos _ hx).le hc he hx hy (hup _ hx) hi
    have he₁ : b/a+h*b/a = (1+h)*b/a := by ring
    have hden : 0 < b+c*a := by positivity
    have hxden : 0 < b/a+c := by positivity
    have he₂ : (h*b/a)/(b/a+c) = h*b/(b+c*a) := by
      field_simp [ha.ne',hden.ne',hxden.ne']
    rw [he₁,he₂] at hin
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hin ha.le
  apply rectangular_ratio_of_coordinate_growth g p q c d hc
  · intro r s hr hs
    rw [hrepF r s hr hs]
    exact mul_pos hr (Real.rpow_pos_of_pos (hposF _ (div_pos hs hr)) _)
  · intro k r s hk hr hs
    rw [hrepF _ _ (mul_pos hk hr) (mul_pos hk hs), hrepF r s hr hs,
      mul_div_mul_left _ _ hk.ne', mul_assoc]
  · intro r s h hr hs hh
    rw [hrepG r s hr hs, hrepG _ _ (by positivity) hs]
    exact growth G q d LG s r h hq hd hs hr hh hposG hupG hincG
  · intro r s h hr hs hh
    rw [hrepF r s hr hs, hrepF _ _ hr (by positivity)]
    exact growth F p c LF r s h hp hc hr hs hh hposF hupF hincF

/-- The weighted selector bounds stated directly in terms of the
three dot-product parameters. -/
theorem apsp_selector_parameter_bounds (p q r ab ac ba bc ca cb : ℝ)
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1)
    (hab : 0 ≤ ab) (hac : 0 ≤ ac) (hba : 0 ≤ ba)
    (hbc : 0 ≤ bc) (hca : 0 ≤ ca) (hcb : 0 ≤ cb)
    (hbudgetA : ab+ac ≤ 1) (hbudgetB : ba+bc ≤ 1) (hbudgetC : ca+cb ≤ 1)
    (hAB : ∀ t > 0, p/(1+ab*t) + q*t/(t+ba) ≤ 1)
    (hAC : ∀ t > 0, p/(1+ac*t) + r*t/(t+ca) ≤ 1)
    (hBC : ∀ t > 0, q/(1+bc*t) + r*t/(t+cb) ≤ 1) :
    11*p+(11/10)*q+r ≤ 121/10 ∧ 10*p+q+(9/10)*r ≤ 11 := by
  let angle (x : ℝ) := Real.arccos (Real.sqrt x)
  have hrange (x : ℝ) : angle x ∈ Set.Icc 0 (Real.pi/2) :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.2 (Real.sqrt_nonneg _)⟩
  have hcos (x : ℝ) (hx : x ∈ Set.Icc 0 1) : Real.cos (angle x)^2 = x := by
    have hu : Real.sqrt x ≤ 1 := by simpa using Real.sqrt_le_sqrt hx.2
    rw [show angle x = Real.arccos (Real.sqrt x) by rfl,
      Real.cos_arccos ((by norm_num : (-1 : ℝ) ≤ 0).trans (Real.sqrt_nonneg _)) hu,
      Real.sq_sqrt hx.1]
  have h := apsp_selector_bounds_of_ratios (angle p) (angle q) (angle r) ab ac ba bc ca cb
    (hrange _) (hrange _) (hrange _) hab hac hba hbc hca hcb hbudgetA hbudgetB hbudgetC
  simp only [hcos p hp, hcos q hq, hcos r hr] at h
  exact h hAB hAC hBC

/-- Monotonicity and midpoint concavity on positive lengths imply
concavity for arbitrary real mixture weights. -/
theorem rectangular_concave_of_midpoint (F : ℝ → ℝ)
    (hmono : MonotoneOn F (Set.Ioi 0))
    (hmid : ∀ x y, 0 < x → 0 < y → (F x+F y)/2 ≤ F ((x+y)/2)) :
    ConcaveOn ℝ (Set.Ioi 0) F := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 < x at hx
  change 0 < y at hy
  change a*F x+b*F y ≤ F (a*x+b*y)
  let X (t : ℝ) := (1-t)*x+t*y
  let D (t : ℝ) := (1-t)*F x+t*F y-F (X t)
  have hXlo (t : ℝ) (ht : t ∈ Set.Icc 0 1) : min x y ≤ X t := by
    dsimp [X]
    calc
      min x y = (1-t)*min x y+t*min x y := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) ht.1)
  have hX (t : ℝ) (ht : t ∈ Set.Icc 0 1) : 0 < X t :=
    (lt_min hx hy).trans_le (hXlo t ht)
  have hDmid (u v : ℝ) (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
      D ((u+v)/2) ≤ (D u+D v)/2 := by
    have h := hmid (X u) (X v) (hX u hu) (hX v hv)
    have he : X ((u+v)/2) = (X u+X v)/2 := by dsimp [X]; ring
    dsimp only [D]
    rw [he]
    linarith only [h]
  have hzero : D 0 = 0 := by simp [D,X]
  have hone : D 1 = 0 := by simp [D,X]
  let S := D '' Set.Icc 0 1
  have hne : S.Nonempty := ⟨D 0,⟨0,by simp,rfl⟩⟩
  have hbd : BddAbove S := by
    refine ⟨max (F x) (F y)-F (min x y), ?_⟩
    rintro _ ⟨t,ht,rfl⟩
    have hF := hmono (lt_min hx hy) (hX t ht) (hXlo t ht)
    have hchord : (1-t)*F x+t*F y ≤ max (F x) (F y) := by
      calc
        _ ≤ (1-t)*max (F x) (F y)+t*max (F x) (F y) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht.2))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1)
        _ = _ := by ring
    exact sub_le_sub hchord hF
  have hsup : sSup S ≤ sSup S/2 := by
    apply csSup_le hne
    rintro _ ⟨t,ht,rfl⟩
    rcases le_or_gt t (1/2 : ℝ) with h | h
    · have hv : 2*t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [ht.1],by linarith⟩
      have hhalf := hDmid 0 (2*t) (by simp) hv
      rw [show (0+2*t)/2 = t by ring,hzero,zero_add] at hhalf
      exact hhalf.trans (div_le_div_of_nonneg_right (le_csSup hbd ⟨_,hv,rfl⟩) (by norm_num))
    · have hv : 2*t-1 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith,by linarith [ht.2]⟩
      have hhalf := hDmid 1 (2*t-1) (by simp) hv
      rw [show (1+(2*t-1))/2 = t by ring,hone,zero_add] at hhalf
      exact hhalf.trans (div_le_div_of_nonneg_right (le_csSup hbd ⟨_,hv,rfl⟩) (by norm_num))
  have hDb : D b ≤ sSup S := le_csSup hbd ⟨b,⟨hb,by linarith⟩,rfl⟩
  have hDb' : D b ≤ 0 := by linarith
  have hea : 1-b = a := by linarith
  simpa only [D,X,hea,sub_nonpos] using hDb'


/-- The change of coordinates in the two-sector convolution splitting
combines the two inputs and removes the highest coefficient of the second. -/
noncomputable def convolutionSplitPlus {R : Type*} [CommRing R] (a b : Polynomial R) : Polynomial R :=
  a+b*Polynomial.X

noncomputable def convolutionSplitMinus {R : Type*} [CommRing R] (e : ℕ) (b : Polynomial R) : Polynomial R :=
  b-Polynomial.C (b.coeff e)*Polynomial.X^e

theorem convolutionSplit_top {R : Type*} [CommRing R] (e : ℕ)
    (a b : Polynomial R) (ha : a.natDegree ≤ e) :
    (convolutionSplitPlus a b).coeff (e+1) = b.coeff e := by
  rw [convolutionSplitPlus, Polynomial.coeff_add, Polynomial.coeff_mul_X,
    Polynomial.coeff_eq_zero_of_natDegree_lt (ha.trans_lt (Nat.lt_succ_self e)), zero_add]


/-- The original polynomial pair is recovered from the split coordinates. -/
theorem convolutionSplit_reconstruct {R : Type*} [CommRing R] (e : ℕ)
    (a b : Polynomial R) (ha : a.natDegree ≤ e) :
    let p := convolutionSplitPlus a b
    let h := convolutionSplitMinus e b
    let b' := h+Polynomial.C (p.coeff (e+1))*Polynomial.X^e
    b' = b ∧ p-b'*Polynomial.X = a := by
  dsimp only
  rw [convolutionSplit_top e a b ha]
  constructor <;> simp only [convolutionSplitPlus, convolutionSplitMinus] <;> ring

/-- In the split coordinates, multiplication by the shared input is
diagonal except for an upper-to-lower correction. This is the coefficient
identity underlying the two-sector degeneration. -/
theorem convolutionSplit_mul {R : Type*} [CommRing R] (d e : ℕ)
    (f a b : Polynomial R) (hf : f.natDegree ≤ d) (hb : b.natDegree ≤ e) :
    convolutionSplitPlus (f*a) (f*b) = f*convolutionSplitPlus a b ∧
      convolutionSplitMinus (d+e) (f*b) = f*convolutionSplitMinus e b +
        Polynomial.C (b.coeff e)*Polynomial.X^e * convolutionSplitMinus d f := by
  constructor
  · unfold convolutionSplitPlus
    ring
  · unfold convolutionSplitMinus
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hf hb, Polynomial.C_mul, pow_add]
    ring

/-- Every pair with the split degree limits comes from a pair of the
original degree. The zero polynomials are included in both coordinates. -/
theorem convolutionSplit_surjective {R : Type*} [CommRing R] (e : ℕ) (he : 0 < e)
    (p h : Polynomial R) (hp : p.natDegree ≤ e+1) (hh : h.natDegree ≤ e-1) :
    ∃ a b : Polynomial R, a.natDegree ≤ e ∧ b.natDegree ≤ e ∧
      convolutionSplitPlus a b = p ∧ convolutionSplitMinus e b = h := by
  let b := h+Polynomial.C (p.coeff (e+1))*Polynomial.X^e
  let a := p-b*Polynomial.X
  have hb : b.natDegree ≤ e := Polynomial.natDegree_add_le_of_degree_le
    (hh.trans (Nat.sub_le _ _)) (Polynomial.natDegree_C_mul_X_pow_le _ _)
  have hc : b.coeff e = p.coeff (e+1) := by
    have hzero := Polynomial.coeff_eq_zero_of_natDegree_lt
      (hh.trans_lt (by omega : e-1 < e))
    simp [b,hzero]
  refine ⟨a,b,?_,hb,?_,?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    have hbX : (b*Polynomial.X).natDegree ≤ e+1 :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add hb Polynomial.natDegree_X_le)
    by_cases hen : n = e+1
    · rw [hen]
      simp [a, Polynomial.coeff_mul_X, hc]
    · have hlt : e+1 < n := by omega
      simp [a, Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hlt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hbX.trans_lt hlt)]
  · simp [convolutionSplitPlus,a]
  · simp [convolutionSplitMinus,hc,b]

/-- Rescaling the lower input and output leaves the off-diagonal term
with a factor of the degeneration parameter. The formula at parameter
zero is the pair of independent products with the shared first input. -/
theorem convolutionSplit_scaled {R : Type*} [Field R] (d e : ℕ) (he : 0 < e)
    (f p h : Polynomial R) (hf : f.natDegree ≤ d)
    (hp : p.natDegree ≤ e+1) (hh : h.natDegree ≤ e-1)
    (u : R) (hu : u ≠ 0) :
    let b := Polynomial.C u⁻¹*h + Polynomial.C (p.coeff (e+1))*Polynomial.X^e
    let a := p-b*Polynomial.X
    a.natDegree ≤ e ∧ b.natDegree ≤ e ∧
      convolutionSplitPlus (f*a) (f*b) = f*p ∧
      Polynomial.C u*convolutionSplitMinus (d+e) (f*b) = f*h +
        Polynomial.C u*Polynomial.C (p.coeff (e+1))*Polynomial.X^e*convolutionSplitMinus d f := by
  let h' := Polynomial.C u⁻¹*h
  have hh' : h'.natDegree ≤ e-1 := (Polynomial.natDegree_C_mul_le _ _).trans hh
  obtain ⟨a,b,ha,hb,hp',hs'⟩ := convolutionSplit_surjective e he p h' hp hh'
  obtain ⟨heB,heA⟩ := convolutionSplit_reconstruct e a b ha
  rw [hp',hs'] at heB heA
  dsimp only at heB heA ⊢
  rw [heB] at heA
  rw [show Polynomial.C u⁻¹*h + Polynomial.C (p.coeff (e+1))*Polynomial.X^e = b from heB, heA]
  refine ⟨ha,hb,?_,?_⟩
  · rw [(convolutionSplit_mul d e f a b hf hb).1,hp']
  · rw [(convolutionSplit_mul d e f a b hf hb).2,hs',
      ← convolutionSplit_top e a b ha,hp']
    have hc : Polynomial.C u * Polynomial.C u⁻¹ = (1 : Polynomial R) := by
      rw [← Polynomial.C_mul, mul_inv_cancel₀ hu, Polynomial.C_1]
    calc
      _ = f*(Polynomial.C u * Polynomial.C u⁻¹)*h +
          Polynomial.C u*Polynomial.C (p.coeff (e+1))*Polynomial.X^e*convolutionSplitMinus d f := by
        dsimp [h']
        ring
      _ = _ := by rw [hc,mul_one]

/-- Sector labels for the second input and the output of the three-sector
splitting. Here (r,s) are the largest local indices, so the short
convolutions have input lengths (r+1,s+1). -/
def convolutionInputSector (r s y : ℕ) : Fin 3 :=
  if y < s+1 then 0 else if y < 2*s+r+2 then 1 else 2

def convolutionOutputSector (r s z : ℕ) : Fin 3 :=
  if z < s+r+1 then 0 else if z < 2*s+r+2 then 1 else 2

theorem convolution_outer_sector_stays (r s x y : ℕ) (hx : x ≤ r)
    (h : convolutionInputSector r s y ≠ 1) :
    convolutionOutputSector r s (x+y) = convolutionInputSector r s y := by
  unfold convolutionInputSector convolutionOutputSector at *
  split_ifs at * <;> simp_all <;> omega

/-- Polynomial coefficient obtained by rescaling the middle second input
and middle output by reciprocal factors. A nonzero off-sector
coefficient always carries one positive power of the parameter. -/
noncomputable def convolutionThreeSectorCoeff {R : Type*} [CommRing R]
    (r s x y z : ℕ) : Polynomial R :=
  if x+y = z then
    if convolutionInputSector r s y = convolutionOutputSector r s z then 1 else Polynomial.X
  else 0

theorem convolutionThreeSector_eval {R : Type*} [Field R]
    (r s x y z : ℕ) (hx : x ≤ r) (u : R) (hu : u ≠ 0) :
    (convolutionThreeSectorCoeff (R := R) r s x y z).eval u =
      (if x+y = z then 1 else 0) *
      (if convolutionInputSector r s y = 1 then u else 1) *
      (if convolutionOutputSector r s z = 1 then u⁻¹ else 1) := by
  by_cases hz : x+y = z
  · subst z
    by_cases hy : convolutionInputSector r s y = 1
    · by_cases ho : convolutionOutputSector r s (x+y) = 1
      · simp [convolutionThreeSectorCoeff,hy,ho,hu]
      · simp [convolutionThreeSectorCoeff,hy,ho,Ne.symm ho]
    · have hm := convolution_outer_sector_stays r s x y hx hy
      simp [convolutionThreeSectorCoeff,hm,hy]
  · simp [convolutionThreeSectorCoeff,hz]

theorem convolutionThreeSector_degree {R : Type*} [CommRing R] (r s x y z : ℕ) :
    (convolutionThreeSectorCoeff (R := R) r s x y z).natDegree ≤ 1 := by
  unfold convolutionThreeSectorCoeff
  split_ifs <;> simp [Polynomial.natDegree_X_le]

theorem convolutionThreeSector_constant {R : Type*} [CommRing R] (r s x y z : ℕ) :
    (convolutionThreeSectorCoeff (R := R) r s x y z).coeff 0 =
      if x+y = z ∧ convolutionInputSector r s y = convolutionOutputSector r s z
      then 1 else 0 := by
  by_cases hz : x+y = z
  · by_cases h : convolutionInputSector r s y = convolutionOutputSector r s z
    · simp [convolutionThreeSectorCoeff,hz,h]
    · simp [convolutionThreeSectorCoeff,hz,h]
  · simp [convolutionThreeSectorCoeff,hz]




/-- A finite Fourier average detects equality of sums of two sector
labels. The modulus is twice the number of sectors, so congruence
of the two sums implies equality. -/
theorem sharedLeg_fourier_filter {K : Type*} [Field K] [CharZero K]
    (M : ℕ) (hM : 0 < M) (ζ : K) (hζ : IsPrimitiveRoot ζ (2*M))
    (g h u v : Fin M) :
    (∑ l ∈ Finset.range (2*M),
      ζ ^ ((l : ℤ)*(g.val : ℤ)) * ζ ^ ((l : ℤ)*((u.val : ℤ)-h.val)) *
        (((2*M : ℕ) : K)⁻¹ * ζ ^ (-(l : ℤ)*(v.val : ℤ)))) =
      if g.val+u.val = h.val+v.val then 1 else 0 := by
  have hN : ((2*M : ℕ) : K) ≠ 0 := by exact_mod_cast (show 2*M ≠ 0 by omega)
  have hz : ζ ≠ 0 := hζ.ne_zero (by omega)
  let D : ℤ := (g.val : ℤ)+u.val-h.val-v.val
  have he : D = 0 ↔ g.val+u.val = h.val+v.val := by
    dsimp [D]
    omega
  calc
    _ = ((2*M : ℕ) : K)⁻¹ * ∑ l ∈ Finset.range (2*M), (ζ^D)^l := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [mul_left_comm _ _ (ζ ^ (-(l : ℤ)*(v.val : ℤ))), ← mul_assoc]
      rw [← zpow_add₀ hz, mul_assoc, ← zpow_add₀ hz, ← zpow_natCast, ← zpow_mul]
      congr 2
      dsimp [D]
      ring
    _ = _ := by
      by_cases hd : D = 0
      · rw [if_pos (he.mp hd)]
        simp only [hd,zpow_zero,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,
          inv_mul_cancel₀ hN]
      · rw [if_neg (fun e => hd (he.mpr e))]
        have hn : ζ^D ≠ 1 := by
          intro heq
          have hdvd := (hζ.zpow_eq_one_iff_dvd D).mp heq
          have hlo : -(2*(M : ℤ)) < D := by
            dsimp [D]
            have hh := h.isLt
            have hv := v.isLt
            omega
          have hhi : D < 2*(M : ℤ) := by
            dsimp [D]
            have hg := g.isLt
            have hu := u.isLt
            omega
          have hlt : D.natAbs < ((2*M : ℕ) : ℤ).natAbs := by omega
          exact hd (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hlt)
        have hpow : (ζ^D)^(2*M) = 1 := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm D, zpow_mul, hζ.zpow_eq_one, one_zpow]
        have hsum : ∑ l ∈ Finset.range (2*M), (ζ^D)^l = 0 := by
          apply eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero.mpr (Ne.symm hn))
          rw [mul_neg_geom_sum,hpow,sub_self]
        rw [hsum,mul_zero]

/-- Once the Fourier filter imposes equality of sums, the total
degeneration weight is a nonnegative square. -/
theorem sharedLeg_weight_eq_square {M : ℕ} (g h u v : Fin M)
    (he : g.val+u.val = h.val+v.val) :
    (g.val : ℤ)^2 + (2*(h.val : ℤ)*u.val-(h.val : ℤ)^2) -
      2*(h.val : ℤ)*v.val = ((g.val : ℤ)-h.val)^2 := by
  have hbal : (g.val : ℤ)+u.val = h.val+v.val := by exact_mod_cast he
  linear_combination (2*(h.val : ℤ))*hbal

noncomputable def sharedLeg_separationCoeff {K : Type*} [CommRing K]
    {M : ℕ} (μ : K) (g h u v : Fin M) : Polynomial K :=
  if g.val+u.val = h.val+v.val then
    Polynomial.C μ * Polynomial.X ^ (((g.val : ℤ)-h.val)^2).toNat
  else 0

/-- The constant coefficient keeps only the intended sector and equal
indices on the two dot-product legs. -/
theorem sharedLeg_separation_constant {K : Type*} [CommRing K]
    {M : ℕ} (μ : K) (g h u v : Fin M) :
    (sharedLeg_separationCoeff μ g h u v).coeff 0 =
      if g = h ∧ u = v then μ else 0 := by
  by_cases he : g.val+u.val = h.val+v.val
  · rw [sharedLeg_separationCoeff, if_pos he, Polynomial.coeff_C_mul_X_pow]
    have hz : (((g.val : ℤ)-h.val)^2).toNat = 0 ↔ g = h ∧ u = v := by
      constructor
      · intro hzero
        have hs : ((g.val : ℤ)-h.val)^2 = 0 := by
          have hcast := Int.toNat_of_nonneg (sq_nonneg ((g.val : ℤ)-h.val))
          rw [hzero, Int.natCast_zero] at hcast
          exact hcast.symm
        have hgh : (g.val : ℤ) = h.val := by nlinarith
        have huv : u.val = v.val := by omega
        exact ⟨Fin.ext (by exact_mod_cast hgh),Fin.ext huv⟩
      · rintro ⟨rfl,rfl⟩
        simp
    simp only [show (0 = (((g.val : ℤ)-h.val)^2).toNat) ↔ (g = h ∧ u = v) from eq_comm.trans hz]
  · have hn : ¬ (g = h ∧ u = v) := by rintro ⟨rfl,rfl⟩; exact he rfl
    simp [sharedLeg_separationCoeff,he,hn]

/-- At a nonzero parameter the polynomial coefficient is obtained
by summing the independently rescaled Fourier copies. -/
theorem sharedLeg_separation_eval {K : Type*} [Field K] [CharZero K]
    (M : ℕ) (hM : 0 < M) (ζ : K) (hζ : IsPrimitiveRoot ζ (2*M))
    (μ t : K) (ht : t ≠ 0) (g h u v : Fin M) :
    (sharedLeg_separationCoeff μ g h u v).eval t =
      ∑ l ∈ Finset.range (2*M),
        (ζ^((l : ℤ)*g.val) * t^((g.val : ℤ)^2)) *
        (ζ^((l : ℤ)*((u.val : ℤ)-h.val)) * t^(2*(h.val : ℤ)*u.val-(h.val : ℤ)^2)) *
        (((2*M : ℕ) : K)⁻¹ * ζ^(-(l : ℤ)*v.val) * t^(-(2*(h.val : ℤ)*v.val))) * μ := by
  let scale := t^((g.val : ℤ)^2) * t^(2*(h.val : ℤ)*u.val-(h.val : ℤ)^2) * t^(-(2*(h.val : ℤ)*v.val))
  calc
    _ = (if g.val+u.val = h.val+v.val then 1 else 0) * (scale*μ) := by
      by_cases he : g.val+u.val = h.val+v.val
      · have hweight := sharedLeg_weight_eq_square g h u v he
        simp only [sharedLeg_separationCoeff, he, ite_true, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_mul]
        dsimp only [scale]
        rw [← zpow_add₀ ht, ← zpow_add₀ ht, ← sub_eq_add_neg, hweight,
          ← zpow_natCast, Int.toNat_of_nonneg (sq_nonneg _), mul_comm]
      · simp [sharedLeg_separationCoeff, he]
    _ = _ := by
      rw [← sharedLeg_fourier_filter M hM ζ hζ g h u v, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      dsimp only [scale]
      ring

/-- Polynomial overhead disappears when comparing all positive powers. -/
theorem le_of_pow_le_polynomial_mul_pow (A B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (k : ℕ)
    (h : ∀ n : ℕ, A^n ≤ C*((n : ℝ)+1)^k*B^n) : A ≤ B := by
  by_contra! hbad
  rcases hB.eq_or_lt with hzero | hpos
  · exact (not_le_of_gt (by simpa [← hzero] using hbad : 0 < A)) (by simpa [← hzero] using h 1)
  let r := A/B
  have hr : 1 < r := (one_lt_div hpos).2 hbad
  have hr' : 0 < r := zero_lt_one.trans hr
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt k hr).const_mul (C*(2 : ℝ)^k)
  rw [mul_zero] at hlim
  have hh : (1 : ℝ) ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hbase : r^n ≤ C*((n : ℝ)+1)^k := by
      dsimp [r]
      rw [div_pow]
      exact (div_le_iff₀ (pow_pos hpos _)).2 (h n)
    have hbin : ((n : ℝ)+1)^k ≤ (2 : ℝ)^k*(n : ℝ)^k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have hh := hbase.trans (mul_le_mul_of_nonneg_left hbin hC)
    change 1 ≤ C*2^k*((n : ℝ)^k/r^n)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (pow_pos hr' _)).2
    simpa only [one_mul, mul_assoc] using hh
  norm_num at hh

/-- The multiplicity of each letter in a word, viewed as a bounded
integer for the finite count-vector space. -/
def sectorWordCounts {L : Type*} [DecidableEq L] {n : ℕ}
    (w : Fin n → L) (a : L) : Fin (n+1) :=
  ⟨(Finset.univ.filter fun i => w i = a).card,
    Nat.lt_succ_of_le (by
      simpa using (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => w i = a)))⟩

/-- Grouping a word product by letters gives the product of powers
specified by its count vector. -/
theorem sectorWord_prod_of_counts {L R : Type*} [Fintype L] [DecidableEq L]
    [CommMonoid R] {n : ℕ} (w : Fin n → L) (a : L → R) :
    (∏ i, a (w i)) = ∏ l, a l ^ (sectorWordCounts w l).val := by
  rw [← Finset.prod_fiberwise' Finset.univ w a]
  simp [sectorWordCounts]

/-- If each multiplicity class has bounded total weight, summing the
classes and removing the polynomial overhead bounds the sum of weights. -/
theorem sectorWord_sum_le_of_fiber_bound {L : Type*} [Fintype L] [DecidableEq L]
    (a : L → ℝ) (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (m : L → Fin (n+1)),
      ((Finset.univ.filter fun w : Fin n → L => sectorWordCounts w = m).card : ℝ) *
        (∏ l, a l ^ (m l).val) ≤ C*B^n) :
    (∑ l, a l) ≤ B := by
  classical
  apply le_of_pow_le_polynomial_mul_pow _ B C hB hC (Fintype.card L)
  intro n
  calc
    _ = ∑ w : Fin n → L, ∏ i, a (w i) := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) l => a l)]
      simp
    _ = ∑ m : L → Fin (n+1), ∑ w ∈ Finset.univ.filter (fun w => sectorWordCounts w = m),
        ∏ i, a (w i) := (Finset.sum_fiberwise Finset.univ sectorWordCounts (fun w : Fin n → L => ∏ i, a (w i))).symm
    _ ≤ ∑ _m : L → Fin (n+1), C*B^n := by
      apply Finset.sum_le_sum
      intro m _
      calc
        _ = ∑ _w ∈ Finset.univ.filter (fun w => sectorWordCounts w = m),
            ∏ l, a l ^ (m l).val := by
          apply Finset.sum_congr rfl
          intro w hw
          rw [sectorWord_prod_of_counts,(Finset.mem_filter.mp hw).2]
        _ ≤ C*B^n := by simpa only [Finset.sum_const,nsmul_eq_mul] using h n m
    _ = _ := by simp [Nat.cast_pow, mul_assoc, mul_left_comm, mul_comm]

/-- The class inequality from a shared-leg separation implies the
power-sum inequality for its sector values. Empty classes contribute zero. -/
theorem sectorWord_power_sum_of_separation {L : Type*} [Fintype L] [DecidableEq L]
    (value : L → ℝ) (parent p : ℝ) (hv : ∀ l, 0 ≤ value l)
    (hparent : 0 ≤ parent) (hp : 0 < p)
    (h : ∀ (n : ℕ) (m : L → Fin (n+1)),
      let M : ℝ := (Finset.univ.filter fun w : Fin n → L => sectorWordCounts w = m).card
      M^(1+p) * (∏ l, value l ^ (m l).val) ≤ 2*M*parent^n) :
    (∑ l, (value l)^(1/p)) ≤ parent^(1/p) := by
  apply sectorWord_sum_le_of_fiber_bound _ _ ((2 : ℝ)^(1/p))
    (Real.rpow_nonneg hparent _) (by positivity)
  intro n m
  let M : ℝ := (Finset.univ.filter fun w : Fin n → L => sectorWordCounts w = m).card
  have hM : 0 ≤ M := by positivity
  change M*(∏ l, ((value l)^(1/p)) ^ (m l).val) ≤ (2 : ℝ)^(1/p)*(parent^(1/p))^n
  rcases hM.eq_or_lt with he | hM'
  · rw [← he,zero_mul]
    positivity
  have hh := h n m
  change M^(1+p)*(∏ l, value l ^ (m l).val) ≤ 2*M*parent^n at hh
  rw [Real.rpow_add hM',Real.rpow_one,mul_assoc,mul_comm (2 : ℝ) M,mul_assoc] at hh
  have hcancel := le_of_mul_le_mul_left hh hM'
  have hprod : 0 ≤ ∏ l, value l ^ (m l).val := Finset.prod_nonneg (fun l _ => pow_nonneg (hv l) _)
  have hmPow : 0 ≤ M^p := Real.rpow_nonneg hM _
  have hpow := Real.rpow_le_rpow (mul_nonneg hmPow hprod) hcancel (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow hmPow hprod,
    Real.mul_rpow (by positivity) (pow_nonneg hparent _), ← Real.rpow_mul hM] at hpow
  have hep : p*(1/p) = 1 := by field_simp [hp.ne']
  rw [hep,Real.rpow_one, ← Real.rpow_natCast_mul hparent,
    mul_comm (n : ℝ), Real.rpow_mul_natCast hparent] at hpow
  rw [← Real.finsetProd_rpow _ _ (fun l _ => pow_nonneg (hv l) _) _] at hpow
  simp_rw [← Real.rpow_natCast_mul (hv _), mul_comm (_ : ℝ) (1/p), Real.rpow_mul_natCast (hv _)] at hpow
  exact hpow

/-- Words in a specified multiplicity class can index both unshared
legs of a tensor power. A nonzero coefficient uses the same word on
both legs, and within that word factors coordinate by coordinate. -/
theorem sectorWord_matched_power {K L X Y Z : Type*} [CommRing K]
    [Fintype L] [DecidableEq L] {n : ℕ} (m : L → Fin (n+1))
    (T : L → X → Y → Z → K) (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z)
    (a b : {w : Fin n → L // sectorWordCounts w = m}) :
    (∏ i, if a.val i = b.val i then T (a.val i) (x i) (y i) (z i) else 0) =
      if a = b then ∏ i, T (a.val i) (x i) (y i) (z i) else 0 := by
  by_cases h : a = b
  · subst b
    simp
  · have hd : ∃ i, a.val i ≠ b.val i := by
      by_contra hn
      push Not at hn
      exact h (Subtype.ext (funext hn))
    obtain ⟨i,hi⟩ := hd
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- The separation coefficient has degree at most the squared distance
between the extreme sector labels. -/
theorem sharedLeg_separation_degree {K : Type*} [CommRing K] {M : ℕ}
    (μ : K) (g h u v : Fin M) :
    (sharedLeg_separationCoeff μ g h u v).natDegree ≤ (M-1)^2 := by
  unfold sharedLeg_separationCoeff
  split
  · refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have hg := g.isLt
    have hh := h.isLt
    have hdiff : |(g.val : ℤ)-h.val| ≤ ((M-1 : ℕ) : ℤ) := abs_le.mpr ⟨by omega,by omega⟩
    have hs := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    rw [sq_abs, ← Nat.cast_pow] at hs
    exact_mod_cast (show ((((g.val : ℤ)-h.val)^2).toNat : ℤ) ≤ (((M-1)^2 : ℕ) : ℤ) by
      rw [Int.toNat_of_nonneg (sq_nonneg _)]
      exact hs)
  · simp


/-- A finite trilinear restriction is specified by one coefficient map
on each leg. -/
def FiniteTensorRestriction {K X Y Z U V W : Type*} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (T : X → Y → Z → K) (S : U → V → W → K) : Prop :=
  ∃ (A : X → U → K) (B : Y → V → K) (C : Z → W → K),
    ∀ u v w, S u v w = ∑ x, ∑ y, ∑ z, T x y z * A x u * B y v * C z w

/-- The direct sum of copies is supported on matching copy labels. -/
def finiteTensorCopies {K X Y Z L : Type*} [Zero K] [DecidableEq L]
    (T : X → Y → Z → K) : (L × X) → (L × Y) → (L × Z) → K :=
  fun x y z => if x.1 = y.1 ∧ x.1 = z.1 then T x.2 y.2 z.2 else 0

/-- A weighted sum of restrictions is a restriction of the direct sum.
The weight on each summand is absorbed into its first leg. -/
theorem finiteTensorCopies_restrict_sum {K X Y Z U V W L : Type*} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [DecidableEq L]
    (T : X → Y → Z → K) (S : L → U → V → W → K) (c : L → K)
    (hS : ∀ l, FiniteTensorRestriction T (S l)) :
    FiniteTensorRestriction (finiteTensorCopies (L := L) T) (fun u v w => ∑ l, c l*S l u v w) := by
  choose A B C h using hS
  refine ⟨fun x u => c x.1*A x.1 x.2 u, fun y v => B y.1 y.2 v,
    fun z w => C z.1 z.2 w, ?_⟩
  intro u v w
  simp only [Fintype.sum_prod_type, finiteTensorCopies]
  apply Finset.sum_congr rfl
  intro l _
  rw [h l]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_eq_single l]
  · apply Finset.sum_congr rfl
    intro y _
    rw [Fintype.sum_eq_single l]
    · apply Finset.sum_congr rfl
      intro z _
      simp only [and_self, ite_true]
      ac_rfl
    · intro z hz
      simp [Ne.symm hz]
  · intro y hy
    simp [Ne.symm hy]

/-- Interpolation turns a coefficient of a polynomial family into an
exact restriction of finitely many copies. The restriction hypothesis
is required only at the chosen interpolation nodes. -/
theorem finiteTensor_restrict_interpolated {K X Y Z U V W L : Type*} [Field K]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [DecidableEq L]
    (T : X → Y → Z → K) (P : U → V → W → Polynomial K)
    (node : L → K) (hn : Function.Injective node)
    (hdeg : ∀ u v w, (P u v w).degree < Fintype.card L)
    (hP : ∀ l, FiniteTensorRestriction T (fun u v w => (P u v w).eval (node l)))
    (d : ℕ) :
    FiniteTensorRestriction (finiteTensorCopies (L := L) T) (fun u v w => (P u v w).coeff d) := by
  have hh := finiteTensorCopies_restrict_sum T
    (fun l u v w => (P u v w).eval (node l))
    (fun l => (Lagrange.basis Finset.univ node l).coeff d) hP
  have he : (fun u v w => (P u v w).coeff d) =
      fun u v w => ∑ l, (Lagrange.basis Finset.univ node l).coeff d*(P u v w).eval (node l) := by
    funext u v w
    have hi : P u v w = Lagrange.interpolate Finset.univ node (fun l => (P u v w).eval (node l)) :=
      Lagrange.eq_interpolate hn.injOn (by simpa using hdeg u v w)
    have hc := congrArg (fun p : Polynomial K => p.coeff d) hi
    rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at hc
    simp only [Polynomial.coeff_C_mul] at hc
    exact hc.trans (Finset.sum_congr rfl (fun _ _ => mul_comm _ _))
  rwa [he]

/-- Restrictions can be tensor-powered coordinatewise. -/
theorem finiteTensor_restrict_power {K X Y Z U V W : Type*} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z]
    (T : X → Y → Z → K) (S : U → V → W → K) (h : FiniteTensorRestriction T S) (n : ℕ) :
    FiniteTensorRestriction (fun (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) =>
      ∏ i, T (x i) (y i) (z i))
      (fun (u : Fin n → U) (v : Fin n → V) (w : Fin n → W) => ∏ i, S (u i) (v i) (w i)) := by
  obtain ⟨A,B,C,hS⟩ := h
  refine ⟨fun x u => ∏ i, A (x i) (u i), fun y v => ∏ i, B (y i) (v i),
    fun z w => ∏ i, C (z i) (w i), ?_⟩
  intro u v w
  simp_rw [hS, Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

/-- A degree-D degeneration costs at most nD+1 copies when converted
to an exact restriction of the nth tensor power. -/
theorem finiteTensor_restrict_degeneration_power {K X Y Z U V W : Type*}
    [Field K] [CharZero K] [Fintype X] [Fintype Y] [Fintype Z]
    (T : X → Y → Z → K) (P : U → V → W → Polynomial K) (D n : ℕ)
    (hdeg : ∀ u v w, (P u v w).natDegree ≤ D)
    (hP : ∀ t : K, t ≠ 0 → FiniteTensorRestriction T (fun u v w => (P u v w).eval t)) :
    FiniteTensorRestriction (finiteTensorCopies (L := Fin (n*D+1))
      (fun (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) => ∏ i, T (x i) (y i) (z i)))
      (fun (u : Fin n → U) (v : Fin n → V) (w : Fin n → W) => ∏ i, (P (u i) (v i) (w i)).eval 0) := by
  let Q (u : Fin n → U) (v : Fin n → V) (w : Fin n → W) := ∏ i, P (u i) (v i) (w i)
  let node (l : Fin (n*D+1)) : K := (l.val : K)+1
  have hn : Function.Injective node := by
    intro a b h
    apply Fin.ext
    have he : (a.val : K) = b.val := add_right_cancel h
    exact_mod_cast he
  have hnz (l : Fin (n*D+1)) : node l ≠ 0 := by
    change (l.val : K)+1 ≠ 0
    exact_mod_cast Nat.succ_ne_zero l.val
  have hd u v w : (Q u v w).degree < Fintype.card (Fin (n*D+1)) := by
    have hd' : (Q u v w).natDegree ≤ n*D :=
      (Polynomial.natDegree_prod_le _ _).trans (by
        simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hdeg (u i) (v i) (w i)))
    rw [Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hd'))
  have hQ (l : Fin (n*D+1)) : FiniteTensorRestriction
      (fun (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) => ∏ i, T (x i) (y i) (z i))
      (fun u v w => (Q u v w).eval (node l)) := by
    simpa only [Q, Polynomial.eval_prod] using finiteTensor_restrict_power T
      (fun u v w => (P u v w).eval (node l)) (hP _ (hnz l)) n
  simpa only [Q, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod] using
    finiteTensor_restrict_interpolated _ Q node hn hd hQ 0

/-- Character laws used by interpolation, stated on finite tensor
coefficients. The power and copy laws are the finite forms of
multiplicativity and additivity. -/
structure FiniteTensorCharacter (K : Type) [CommSemiring K] where
  value : {X Y Z : Type} → [Fintype X] → [Fintype Y] → [Fintype Z] →
    (X → Y → Z → K) → ℝ
  nonneg : ∀ {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (T : X → Y → Z → K), 0 ≤ value T
  monotone : ∀ {X Y Z U V W : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype U] [Fintype V] [Fintype W] {T : X → Y → Z → K} {S : U → V → W → K},
    FiniteTensorRestriction T S → value S ≤ value T
  copies : ∀ {X Y Z L : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype L] [DecidableEq L] (T : X → Y → Z → K),
    value (finiteTensorCopies (L := L) T) = Fintype.card L * value T
  directSum : ∀ {X Y Z L : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype L] [DecidableEq L] (T : L → X → Y → Z → K),
    value (fun (x : X × L) (y : L × Y) (z : L × Z) =>
      if x.2 = y.1 ∧ y.1 = z.1 then T y.1 x.1 y.2 z.2 else 0) = ∑ l, value (T l)
  tensor : ∀ {X Y Z U V W : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype U] [Fintype V] [Fintype W] (T : X → Y → Z → K) (S : U → V → W → K),
    value (fun (x : X × U) (y : Y × V) (z : Z × W) =>
      T x.1 y.1 z.1 * S x.2 y.2 z.2) = value T * value S
  wordProduct : ∀ {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (n : ℕ) (T : Fin n → X → Y → Z → K),
    value (fun (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) =>
      ∏ i, T i (x i) (y i) (z i)) = ∏ i, value (T i)
  power : ∀ {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (T : X → Y → Z → K) (n : ℕ),
    value (fun (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) =>
      ∏ i, T (x i) (y i) (z i)) = (value T)^n

/-- Every character satisfying the finite restriction, copy, and power
laws is monotone under a polynomial degeneration. -/
theorem FiniteTensorCharacter.degeneration_le {K X Y Z U V W : Type}
    [Field K] [CharZero K] [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype U] [Fintype V] [Fintype W] (χ : FiniteTensorCharacter K)
    (T : X → Y → Z → K) (P : U → V → W → Polynomial K) (D : ℕ)
    (hdeg : ∀ u v w, (P u v w).natDegree ≤ D)
    (hP : ∀ t : K, t ≠ 0 → FiniteTensorRestriction T (fun u v w => (P u v w).eval t)) :
    χ.value (fun u v w => (P u v w).eval 0) ≤ χ.value T := by
  apply le_of_pow_le_polynomial_mul_pow _ _ ((D : ℝ)+1) (χ.nonneg T) (by positivity) 1
  intro n
  have h := χ.monotone (finiteTensor_restrict_degeneration_power T P D n hdeg hP)
  rw [χ.copies, χ.power T n, χ.power (fun u v w => (P u v w).eval 0) n, Fintype.card_fin] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (χ.nonneg T) n)
  push_cast
  rw [pow_one]
  have hn : 0 ≤ (n : ℝ) := by positivity
  have hD : 0 ≤ (D : ℝ) := by positivity
  nlinarith only [hn,hD]

/-- Reindexing the three legs and scaling them pointwise gives a finite
restriction. This includes deleting coordinates by restricting the index sets. -/
theorem finiteTensor_restrict_reindex_scale {K X Y Z U V W : Type*} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (T : X → Y → Z → K) (f : U → X) (g : V → Y) (h : W → Z)
    (a : U → K) (b : V → K) (c : W → K) :
    FiniteTensorRestriction T (fun u v w => T (f u) (g v) (h w)*a u*b v*c w) := by
  refine ⟨fun x u => if x = f u then a u else 0,
    fun y v => if y = g v then b v else 0, fun z w => if z = h w then c w else 0, ?_⟩
  intro u v w
  rw [Fintype.sum_eq_single (f u)]
  · rw [Fintype.sum_eq_single (g v)]
    · rw [Fintype.sum_eq_single (h w)]
      · simp
      · intro z hz
        simp [hz]
    · intro y hy
      simp [hy]
  · intro x hx
    simp [hx]

/-- For each nonzero parameter the separating polynomial is an actual
restriction of twice as many copies as there are matched sectors. -/
theorem sharedLeg_restrict_at_nonzero {K X Y Z : Type*} [Field K] [CharZero K]
    [Fintype X] [Fintype Y] [Fintype Z]
    (M : ℕ) (hM : 0 < M) (ζ : K) (hζ : IsPrimitiveRoot ζ (2*M))
    (T : Fin M → X → Y → Z → K) (t : K) (ht : t ≠ 0) :
    FiniteTensorRestriction (finiteTensorCopies (L := Fin (2*M))
      (fun (x : X) (y : Fin M × Y) (z : Fin M × Z) =>
        if y.1 = z.1 then T y.1 x y.2 z.2 else 0))
      (fun (x : X × Fin M) (y : Fin M × Y × Fin M) (z : Fin M × Z × Fin M) =>
        (sharedLeg_separationCoeff (if y.1 = z.1 then T y.1 x.1 y.2.1 z.2.1 else 0)
          x.2 y.1 y.2.2 z.2.2).eval t) := by
  classical
  let base (x : X) (y : Fin M × Y) (z : Fin M × Z) :=
    if y.1 = z.1 then T y.1 x y.2 z.2 else 0
  let A (l : ℕ) (x : X × Fin M) := ζ^((l : ℤ)*x.2.val)*t^((x.2.val : ℤ)^2)
  let B (l : ℕ) (y : Fin M × Y × Fin M) :=
    ζ^((l : ℤ)*((y.2.2.val : ℤ)-y.1.val))*t^(2*(y.1.val : ℤ)*y.2.2.val-(y.1.val : ℤ)^2)
  let C (l : ℕ) (z : Fin M × Z × Fin M) :=
    ((2*M : ℕ) : K)⁻¹*ζ^(-(l : ℤ)*z.2.2.val)*t^(-(2*(z.1.val : ℤ)*z.2.2.val))
  let S (l : Fin (2*M)) (x : X × Fin M) (y : Fin M × Y × Fin M) (z : Fin M × Z × Fin M) :=
    base x.1 (y.1,y.2.1) (z.1,z.2.1)*A l.val x*B l.val y*C l.val z
  have hs (l : Fin (2*M)) : FiniteTensorRestriction base (S l) :=
    finiteTensor_restrict_reindex_scale base Prod.fst (fun y => (y.1,y.2.1))
      (fun z => (z.1,z.2.1)) (A l.val) (B l.val) (C l.val)
  have hr := finiteTensorCopies_restrict_sum base S (fun _ => 1) hs
  convert hr using 1
  funext x y z
  simp only [one_mul,S]
  rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => base x.1 (y.1,y.2.1) (z.1,z.2.1)*A l x*B l y*C l z)]
  rw [sharedLeg_separation_eval M hM ζ hζ _ _ ht]
  apply Finset.sum_congr rfl
  intro l _
  by_cases he : y.1 = z.1
  · simp only [A,B,C,base,he,ite_true]
    ring
  · simp [base,he]

/-- Shared-leg separation bounds the sum of the sector values after
adjoining a dot-product leg of size M to each sector. -/
theorem sharedLeg_character_separation {K X Y Z : Type} [Field K] [CharZero K]
    [Fintype X] [Fintype Y] [Fintype Z] (χ : FiniteTensorCharacter K)
    (M : ℕ) (hM : 0 < M) (ζ : K) (hζ : IsPrimitiveRoot ζ (2*M))
    (T : Fin M → X → Y → Z → K) :
    (∑ l, χ.value (fun (x : X) (y : Y × Fin M) (z : Z × Fin M) =>
      if y.2 = z.2 then T l x y.1 z.1 else 0)) ≤
      (2*(M : ℝ))*χ.value (fun (x : X) (y : Fin M × Y) (z : Fin M × Z) =>
        if y.1 = z.1 then T y.1 x y.2 z.2 else 0) := by
  let base (x : X) (y : Fin M × Y) (z : Fin M × Z) :=
    if y.1 = z.1 then T y.1 x y.2 z.2 else 0
  let P (x : X × Fin M) (y : Fin M × Y × Fin M) (z : Fin M × Z × Fin M) :=
    sharedLeg_separationCoeff (base x.1 (y.1,y.2.1) (z.1,z.2.1)) x.2 y.1 y.2.2 z.2.2
  let B (l : Fin M) (x : X) (y : Y × Fin M) (z : Z × Fin M) :=
    if y.2 = z.2 then T l x y.1 z.1 else 0
  have h := χ.degeneration_le (finiteTensorCopies (L := Fin (2*M)) base) P ((M-1)^2)
    (fun _ _ _ => sharedLeg_separation_degree _ _ _ _ _)
    (fun t ht => sharedLeg_restrict_at_nonzero M hM ζ hζ T t ht)
  have he : (fun x y z => (P x y z).eval 0) =
      fun x y z => if x.2 = y.1 ∧ y.1 = z.1 then B y.1 x.1 y.2 z.2 else 0 := by
    funext x y z
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    dsimp only [P]
    rw [sharedLeg_separation_constant]
    by_cases h : y.1 = z.1 <;> simp [base,B,h,ite_and]
  rw [he,χ.directSum B,χ.copies,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at h
  exact h

/-- If adjoining the shared-leg dot product multiplies a sector value
by M to the character's dot exponent, the raw class bound has the
factor (M^{1+p}) on the separated side. -/
theorem sharedLeg_character_class_bound {K X Y Z : Type} [Field K] [CharZero K]
    [Fintype X] [Fintype Y] [Fintype Z] (χ : FiniteTensorCharacter K)
    (M : ℕ) (hM : 0 < M) (ζ : K) (hζ : IsPrimitiveRoot ζ (2*M))
    (T : Fin M → X → Y → Z → K) (p V parent : ℝ)
    (hsector : ∀ l, χ.value (fun (x : X) (y : Y × Fin M) (z : Z × Fin M) =>
      if y.2 = z.2 then T l x y.1 z.1 else 0) = (M : ℝ)^p*V)
    (hparent : χ.value (fun (x : X) (y : Fin M × Y) (z : Fin M × Z) =>
      if y.1 = z.1 then T y.1 x y.2 z.2 else 0) ≤ parent) :
    (M : ℝ)^(1+p)*V ≤ 2*(M : ℝ)*parent := by
  have h := sharedLeg_character_separation χ M hM ζ hζ T
  simp only [hsector,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [Real.rpow_add (by exact_mod_cast hM), Real.rpow_one, mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hparent (by positivity))

/-- A monotone value on positive integer dimensions that respects
powers is determined by its value at dimension two. -/
theorem dimension_value_eq_rpow (f : ℕ → ℝ) (hone : f 1 = 1)
    (hm : ∀ a b, 0 < a → a ≤ b → f a ≤ f b)
    (hpow : ∀ a n, 0 < a → f (a^n) = (f a)^n)
    (q : ℕ) (hq : 0 < q) :
    f q = (q : ℝ)^(Real.log (f 2)/Real.log 2) := by
  have hf (a : ℕ) (ha : 0 < a) : 1 ≤ f a := by rw [← hone]; exact hm 1 a one_pos ha
  have hf₂ : 0 < f 2 := zero_lt_one.trans_le (hf 2 (by decide))
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  let d := Real.log q / Real.log 2
  let y := Real.log (f q)
  let z := Real.log (f 2)
  have hz : 0 ≤ z := Real.log_nonneg (hf 2 (by decide))
  have hd : 0 ≤ d := div_nonneg (Real.log_nonneg hq') hlog₂.le
  have happrox (n : ℕ) : |(n : ℝ)*(y-d*z)| ≤ z := by
    let m := ⌊(n : ℝ)*d⌋₊
    have hn₀ : 0 ≤ (n : ℝ)*d := by positivity
    have hm₀ : (m : ℝ) ≤ (n : ℝ)*d := Nat.floor_le hn₀
    have hm₁ : (n : ℝ)*d < (m : ℝ)+1 := Nat.lt_floor_add_one _
    have he : ((n : ℝ)*d)*Real.log 2 = (n : ℝ)*Real.log q := by
      dsimp [d]
      rw [mul_assoc, div_mul_cancel₀ _ hlog₂.ne']
    have ord (a b : ℕ) : (2 : ℝ)^a ≤ (q : ℝ)^b ↔ (a : ℝ)*Real.log 2 ≤ (b : ℝ)*Real.log q := by
      rw [← Real.log_pow, ← Real.log_pow]
      exact (Real.log_le_log_iff (by positivity) (pow_pos (by linarith) _)).symm
    have hlo : 2^m ≤ q^n := by
      exact_mod_cast (ord m n).2 (he ▸ mul_le_mul_of_nonneg_right hm₀ hlog₂.le)
    have hhi : q^n ≤ 2^(m+1) := by
      have hh : (q : ℝ)^n ≤ (2 : ℝ)^(m+1) := by
        apply (Real.log_le_log_iff (pow_pos (by linarith) _) (by positivity)).1
        rw [Real.log_pow,Real.log_pow,Nat.cast_succ,← he]
        exact mul_le_mul_of_nonneg_right hm₁.le hlog₂.le
      exact_mod_cast hh
    have h₁ := hm _ _ (by positivity : 0 < (2 : ℕ)^m) hlo
    have h₂ := hm _ _ (pow_pos hq _) hhi
    rw [hpow 2 m (by decide),hpow q n hq] at h₁
    rw [hpow q n hq,hpow 2 (m+1) (by decide)] at h₂
    have hqpos : 0 < f q := zero_lt_one.trans_le (hf q hq)
    have hl₁ := Real.log_le_log (pow_pos hf₂ _) h₁
    have hl₂ := Real.log_le_log (pow_pos hqpos _) h₂
    rw [Real.log_pow,Real.log_pow] at hl₁ hl₂
    rw [Nat.cast_succ] at hl₂
    have hml := mul_le_mul_of_nonneg_right hm₀ hz
    have hmu := mul_le_mul_of_nonneg_right hm₁.le hz
    exact abs_le.mpr ⟨by nlinarith only [hl₁,hl₂,hml,hmu],
      by nlinarith only [hl₁,hl₂,hml,hmu]⟩
  have hyz : y = d*z := by
    by_contra hne
    have hpos : 0 < |y-d*z| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n,hn⟩ := exists_nat_gt (z/|y-d*z|)
    have hc := happrox n
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ))] at hc
    exact (not_lt_of_ge hc) ((div_lt_iff₀ hpos).1 hn)
  have hfq : 0 < f q := zero_lt_one.trans_le (hf q hq)
  rw [Real.rpow_def_of_pos (by linarith)]
  apply (Real.log_injOn_pos hfq (Real.exp_pos _))
  rw [Real.log_exp]
  change y = _
  rw [hyz]
  dsimp [d,z]
  ring

/-- A change of finite labels preserves the character value. -/
theorem FiniteTensorCharacter.reindex {K X Y Z U V W : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    (χ : FiniteTensorCharacter K) (T : X → Y → Z → K)
    (f : U ≃ X) (g : V ≃ Y) (h : W ≃ Z) :
    χ.value (fun u v w => T (f u) (g v) (h w)) = χ.value T := by
  classical
  apply le_antisymm
  · apply χ.monotone
    simpa only [mul_one] using finiteTensor_restrict_reindex_scale T f g h
      (fun _ => 1) (fun _ => 1) (fun _ => 1)
  · apply χ.monotone
    simpa only [mul_one,Equiv.apply_symm_apply] using
      finiteTensor_restrict_reindex_scale (fun u v w => T (f u) (g v) (h w))
        f.symm g.symm h.symm (fun _ => 1) (fun _ => 1) (fun _ => 1)

/-- A dot product has one scalar leg and two matching vector legs. -/
def finiteDotTensor (K : Type) [Zero K] [One K] (q : ℕ) : Unit → Fin q → Fin q → K :=
  fun _ y z => if y = z then 1 else 0

theorem FiniteTensorCharacter.dot_power {K : Type} [CommSemiring K]
    (χ : FiniteTensorCharacter K) (q n : ℕ) :
    χ.value (finiteDotTensor K (q^n)) = (χ.value (finiteDotTensor K q))^n := by
  let f : Unit ≃ (Fin n → Unit) := Equiv.ofUnique _ _
  let g : Fin (q^n) ≃ (Fin n → Fin q) := (Fintype.equivFinOfCardEq (by simp)).symm
  have h := χ.reindex (fun (x : Fin n → Unit) (y z : Fin n → Fin q) =>
    ∏ i, finiteDotTensor K q (x i) (y i) (z i)) f g g
  rw [χ.power (finiteDotTensor K q) n] at h
  have he : (fun x y z => ∏ i, finiteDotTensor K q (f x i) (g y i) (g z i)) =
      finiteDotTensor K (q^n) := by
    funext x y z
    by_cases hy : y = z
    · subst z
      simp [finiteDotTensor]
    · have hh : ∃ i, g y i ≠ g z i := by
        by_contra he
        push Not at he
        exact hy (g.injective (funext he))
      obtain ⟨i,hi⟩ := hh
      rw [show finiteDotTensor K (q^n) x y z = 0 by simp [finiteDotTensor,hy]]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  rwa [he] at h

/-- The exponent of a dot-product character is fixed by its value at
dimension two. -/
theorem FiniteTensorCharacter.dot_eq_rpow {K : Type} [CommSemiring K]
    (χ : FiniteTensorCharacter K) (hnormal : χ.value (fun (_ _ _ : Unit) => (1 : K)) = 1)
    (q : ℕ) (hq : 0 < q) :
    χ.value (finiteDotTensor K q) =
      (q : ℝ)^(Real.log (χ.value (finiteDotTensor K 2))/Real.log 2) := by
  apply dimension_value_eq_rpow (fun a => χ.value (finiteDotTensor K a)) _ _ _ q hq
  · have h := χ.reindex (fun (_ _ _ : Unit) => (1 : K))
      (Equiv.refl Unit) (Equiv.ofUnique (Fin 1) Unit) (Equiv.ofUnique (Fin 1) Unit)
    have he : finiteDotTensor K 1 = fun _ _ _ => 1 := by
      funext x y z
      simp [finiteDotTensor, Subsingleton.elim y z]
    rw [he]
    simpa only [hnormal] using h
  · intro a b _ hab
    apply χ.monotone
    change FiniteTensorRestriction (finiteDotTensor K b)
      (fun (_ : Unit) (v w : Fin a) => if v = w then 1 else 0)
    simpa only [finiteDotTensor,mul_one,Fin.castLE_inj] using
      finiteTensor_restrict_reindex_scale (finiteDotTensor K b) (id : Unit → Unit)
        (Fin.castLE hab) (Fin.castLE hab) (fun _ => 1) (fun _ => 1) (fun _ => 1)
  · intro a n _
    exact χ.dot_power a n

/-- Adjoining a dot product on the two unshared legs multiplies the
character value by the appropriate power of the dimension. -/
theorem FiniteTensorCharacter.tensor_dot_eq {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (χ : FiniteTensorCharacter K)
    (hnormal : χ.value (fun (_ _ _ : Unit) => (1 : K)) = 1)
    (T : X → Y → Z → K) (M : ℕ) (hM : 0 < M) :
    χ.value (fun (x : X) (y : Y × Fin M) (z : Z × Fin M) =>
      if y.2 = z.2 then T x y.1 z.1 else 0) =
      (M : ℝ)^(Real.log (χ.value (finiteDotTensor K 2))/Real.log 2) * χ.value T := by
  let f : X ≃ X × Unit := ⟨fun x => (x,()), Prod.fst, fun _ => rfl,
    fun ⟨_,_⟩ => rfl⟩
  have h := χ.reindex (fun (x : X × Unit) (y : Y × Fin M) (z : Z × Fin M) =>
    T x.1 y.1 z.1 * finiteDotTensor K M x.2 y.2 z.2) f (Equiv.refl _) (Equiv.refl _)
  rw [χ.tensor T (finiteDotTensor K M), χ.dot_eq_rpow hnormal M hM, mul_comm] at h
  have he : (fun x (y : Y × Fin M) (z : Z × Fin M) =>
      T (f x).1 y.1 z.1 * finiteDotTensor K M (f x).2 y.2 z.2) =
      (fun x y z => if y.2 = z.2 then T x y.1 z.1 else 0) := by
    funext x y z
    by_cases h : y.2 = z.2 <;> simp [f,finiteDotTensor,h]
  simpa only [Equiv.refl_apply,he] using h

/-- Restricting both unshared legs to words from a single count class
preserves the product tensor inside each matching word. -/
theorem sectorWord_class_restriction {K L X Y Z : Type} [CommRing K]
    [Fintype L] [DecidableEq L] [Fintype X] [Fintype Y] [Fintype Z]
    (T : L → X → Y → Z → K) {n M : ℕ} (m : L → Fin (n+1))
    (E : Fin M ≃ {w : Fin n → L // sectorWordCounts w = m}) :
    FiniteTensorRestriction
      (fun (x : Fin n → X) (y : Fin n → L × Y) (z : Fin n → L × Z) =>
        ∏ i, if (y i).1 = (z i).1 then T (y i).1 (x i) (y i).2 (z i).2 else 0)
      (fun (x : Fin n → X) (y : Fin M × (Fin n → Y)) (z : Fin M × (Fin n → Z)) =>
        if y.1 = z.1 then ∏ i, T ((E y.1).val i) (x i) (y.2 i) (z.2 i) else 0) := by
  classical
  let base (x : Fin n → X) (y : Fin n → L × Y) (z : Fin n → L × Z) :=
    ∏ i, if (y i).1 = (z i).1 then T (y i).1 (x i) (y i).2 (z i).2 else 0
  let fy (y : Fin M × (Fin n → Y)) (i : Fin n) := ((E y.1).val i,y.2 i)
  let fz (z : Fin M × (Fin n → Z)) (i : Fin n) := ((E z.1).val i,z.2 i)
  have h := finiteTensor_restrict_reindex_scale base id fy fz
    (fun _ => 1) (fun _ => 1) (fun _ => 1)
  convert h using 1
  funext x y z
  dsimp only [base,id,fy,fz]
  rw [mul_one,mul_one,mul_one,sectorWord_matched_power m T x y.2 z.2 (E y.1) (E z.1)]
  simp only [Equiv.apply_eq_iff_eq]

/-- The shared-leg tensor-character power-sum inequality. The root
hypothesis holds, for example, in the complex numbers. -/
theorem sharedLeg_character_power_sum {K L X Y Z : Type} [Field K] [CharZero K]
    [Fintype L] [DecidableEq L] [Fintype X] [Fintype Y] [Fintype Z]
    (χ : FiniteTensorCharacter K)
    (hnormal : χ.value (fun (_ _ _ : Unit) => (1 : K)) = 1)
    (hroot : ∀ M : ℕ, 0 < M → ∃ ζ : K, IsPrimitiveRoot ζ (2*M))
    (T : L → X → Y → Z → K)
    (p : ℝ) (hp : 0 < p) (hparam : p = Real.log (χ.value (finiteDotTensor K 2))/Real.log 2) :
    (∑ l, (χ.value (T l))^(1/p)) ≤
      (χ.value (fun (x : X) (y : L × Y) (z : L × Z) =>
        if y.1 = z.1 then T y.1 x y.2 z.2 else 0))^(1/p) := by
  classical
  let base (x : X) (y : L × Y) (z : L × Z) :=
    if y.1 = z.1 then T y.1 x y.2 z.2 else 0
  change _ ≤ (χ.value base)^(1/p)
  apply sectorWord_power_sum_of_separation (fun l => χ.value (T l))
    (χ.value base) p (fun l => χ.nonneg _) (χ.nonneg _) hp
  intro n m
  let W := {w : Fin n → L // sectorWordCounts w = m}
  let M := Fintype.card W
  have hcard : ((Finset.univ.filter fun w : Fin n → L => sectorWordCounts w = m).card) = M := by
    simp [W,M,Fintype.card_subtype]
  dsimp only
  rw [hcard]
  by_cases hM : M = 0
  · simp [hM, Real.zero_rpow (by linarith : 1+p ≠ 0)]
  have hM' : 0 < M := Nat.pos_of_ne_zero hM
  obtain ⟨ζ,hζ⟩ := hroot M hM'
  let E : Fin M ≃ W := (Fintype.equivFin W).symm
  let S (l : Fin M) (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) :=
    ∏ i, T ((E l).val i) (x i) (y i) (z i)
  apply sharedLeg_character_class_bound χ M hM' ζ hζ S
  · intro l
    rw [χ.tensor_dot_eq hnormal (S l) M hM', ← hparam]
    congr 1
    dsimp only [S]
    rw [χ.wordProduct n (fun i => T ((E l).val i)),
      sectorWord_prod_of_counts (E l).val (fun k => χ.value (T k)), (E l).property]
  · have h := χ.monotone (sectorWord_class_restriction T m E)
    rw [χ.power base n] at h
    exact h

/-- The ordinary convolution tensor, with each argument giving the
largest index of its input. -/
def finiteConvolutionTensor (K : Type*) [Zero K] [One K] (r s : ℕ) :
    Fin (r+1) → Fin (s+1) → Fin (r+s+1) → K :=
  fun x y z => if x.val+y.val = z.val then 1 else 0

/-- The three-sector polynomial, on the original finite tensor legs,
is a restriction at each nonzero parameter. -/
theorem convolutionThreeSector_restrict {K : Type} [Field K] (r s : ℕ)
    (t : K) (ht : t ≠ 0) :
    FiniteTensorRestriction (finiteConvolutionTensor K r (3*s+r+2))
      (fun (x : Fin (r+1)) (y : Fin (3*s+r+2+1)) (z : Fin (r+(3*s+r+2)+1)) =>
        (convolutionThreeSectorCoeff r s x.val y.val z.val).eval t) := by
  let A (_ : Fin (r+1)) : K := 1
  let B (y : Fin (3*s+r+2+1)) : K := if convolutionInputSector r s y.val = 1 then t else 1
  let C (z : Fin (r+(3*s+r+2)+1)) : K := if convolutionOutputSector r s z.val = 1 then t⁻¹ else 1
  have h := finiteTensor_restrict_reindex_scale (finiteConvolutionTensor K r (3*s+r+2))
    id id id A B C
  have he : (fun x y z => (convolutionThreeSectorCoeff (R := K) r s x.val y.val z.val).eval t) =
      fun x y z => finiteConvolutionTensor K r (3*s+r+2) x y z * A x * B y * C z := by
    funext x y z
    rw [convolutionThreeSector_eval r s _ _ _ (Nat.le_of_lt_succ x.isLt) t ht]
    simp only [finiteConvolutionTensor,A,B,C,mul_one]
  rwa [he]

/-- Dropping the cross-sector coefficients cannot increase any tensor
character. The comparison uses the full finite convolution at the
length required by the three-sector splitting. -/
theorem convolutionThreeSector_character_le {K : Type} [Field K] [CharZero K]
    (χ : FiniteTensorCharacter K) (r s : ℕ) :
    χ.value (fun (x : Fin (r+1)) (y : Fin (3*s+r+2+1)) (z : Fin (r+(3*s+r+2)+1)) =>
      if x.val+y.val = z.val ∧
        convolutionInputSector r s y.val = convolutionOutputSector r s z.val then (1 : K) else 0)
      ≤ χ.value (finiteConvolutionTensor K r (3*s+r+2)) := by
  have h := χ.degeneration_le (finiteConvolutionTensor K r (3*s+r+2))
    (fun (x : Fin (r+1)) (y : Fin (3*s+r+2+1)) (z : Fin (r+(3*s+r+2)+1)) =>
      convolutionThreeSectorCoeff r s x.val y.val z.val) 1
    (fun x y z => convolutionThreeSector_degree r s x.val y.val z.val)
    (convolutionThreeSector_restrict r s)
  have he : (fun (x : Fin (r+1)) (y : Fin (3*s+r+2+1)) (z : Fin (r+(3*s+r+2)+1)) =>
      (convolutionThreeSectorCoeff (R := K) r s x.val y.val z.val).eval 0) =
      fun x y z => if x.val+y.val = z.val ∧
        convolutionInputSector r s y.val = convolutionOutputSector r s z.val then 1 else 0 := by
    funext x y z
    rw [← Polynomial.coeff_zero_eq_eval_zero, convolutionThreeSector_constant]
  rwa [he] at h

/-- A tensor supported on equal sector labels restricts to a version
where the labels are explicit on both unshared legs. -/
theorem finiteTensor_restrict_matching_labels {K X Y Z L : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq L]
    (T : X → Y → Z → K) (f : Y → L) (g : Z → L) :
    FiniteTensorRestriction
      (fun x y z => if f y = g z then T x y z else 0)
      (fun x (y : L × Y) (z : L × Z) =>
        if y.1 = z.1 then (if f y.2 = y.1 ∧ g z.2 = y.1 then T x y.2 z.2 else 0) else 0) := by
  classical
  have h := finiteTensor_restrict_reindex_scale (fun x y z => if f y = g z then T x y z else 0)
    id Prod.snd Prod.snd (fun _ => 1)
    (fun (y : L × Y) => if f y.2 = y.1 then 1 else 0)
    (fun (z : L × Z) => if g z.2 = z.1 then 1 else 0)
  convert h using 1
  funext x y z
  by_cases hy : f y.2 = y.1 <;> by_cases hz : g z.2 = z.1 <;>
    by_cases he : y.1 = z.1 <;> simp_all

/-- The three-sector degeneration gives a power-sum bound for the
three convolution sectors in their original coordinate labels. -/
theorem convolutionThreeSector_character_power_sum {K : Type} [Field K] [CharZero K]
    (χ : FiniteTensorCharacter K)
    (hnormal : χ.value (fun (_ _ _ : Unit) => (1 : K)) = 1)
    (hroot : ∀ M : ℕ, 0 < M → ∃ ζ : K, IsPrimitiveRoot ζ (2*M))
    (r s : ℕ) (p : ℝ) (hp : 0 < p)
    (hparam : p = Real.log (χ.value (finiteDotTensor K 2))/Real.log 2) :
    (∑ l : Fin 3, (χ.value (fun (x : Fin (r+1)) (y : Fin (3*s+r+2+1))
        (z : Fin (r+(3*s+r+2)+1)) =>
      if convolutionInputSector r s y.val = l ∧ convolutionOutputSector r s z.val = l
      then finiteConvolutionTensor K r (3*s+r+2) x y z else 0))^(1/p)) ≤
      (χ.value (finiteConvolutionTensor K r (3*s+r+2)))^(1/p) := by
  let T := finiteConvolutionTensor K r (3*s+r+2)
  let f (y : Fin (3*s+r+2+1)) := convolutionInputSector r s y.val
  let g (z : Fin (r+(3*s+r+2)+1)) := convolutionOutputSector r s z.val
  let masked := fun (l : Fin 3) x y z => if f y = l ∧ g z = l then T x y z else 0
  have hsum := sharedLeg_character_power_sum χ hnormal hroot masked p hp hparam
  have hp' := one_div_nonneg.mpr hp.le
  refine hsum.trans (Real.rpow_le_rpow (χ.nonneg _) ?_ hp')
  have hrestrict := χ.monotone (finiteTensor_restrict_matching_labels T f g)
  refine hrestrict.trans ?_
  have he : (fun x y z => if f y = g z then T x y z else 0) =
      (fun (x : Fin (r+1)) (y : Fin (3*s+r+2+1)) (z : Fin (r+(3*s+r+2)+1)) =>
        if x.val+y.val = z.val ∧ f y = g z then (1 : K) else 0) := by
    funext x y z
    by_cases h : f y = g z <;> simp [T,finiteConvolutionTensor,h]
  rw [he]
  exact convolutionThreeSector_character_le χ r s

/-- The middle sector has the convolution output on its second leg. -/
def finiteConvolutionTensorTranspose (K : Type) [Zero K] [One K] (r s : ℕ) :
    Fin (r+1) → Fin (r+s+1) → Fin (s+1) → K :=
  fun x y z => finiteConvolutionTensor K r s x z y

/-- The three sector masks contain two ordinary small convolutions
and one small convolution with its last two legs exchanged. -/
theorem convolutionThreeSector_tripling {K : Type} [Field K] [CharZero K]
    (χ : FiniteTensorCharacter K)
    (hnormal : χ.value (fun (_ _ _ : Unit) => (1 : K)) = 1)
    (hroot : ∀ M : ℕ, 0 < M → ∃ ζ : K, IsPrimitiveRoot ζ (2*M))
    (r s : ℕ) (p : ℝ) (hp : 0 < p)
    (hparam : p = Real.log (χ.value (finiteDotTensor K 2))/Real.log 2) :
    2*(χ.value (finiteConvolutionTensor K r s))^(1/p) +
      (χ.value (finiteConvolutionTensorTranspose K r s))^(1/p) ≤
      (χ.value (finiteConvolutionTensor K r (3*s+r+2)))^(1/p) := by
  let mask (l : Fin 3) (x : Fin (r+1)) (y : Fin (3*s+r+2+1))
      (z : Fin (r+(3*s+r+2)+1)) :=
    if convolutionInputSector r s y.val = l ∧ convolutionOutputSector r s z.val = l
    then finiteConvolutionTensor K r (3*s+r+2) x y z else 0
  have h₀ : FiniteTensorRestriction (mask 0) (finiteConvolutionTensor K r s) := by
    let f (y : Fin (s+1)) : Fin (3*s+r+2+1) := ⟨y.val,by have := y.isLt; omega⟩
    let g (z : Fin (r+s+1)) : Fin (r+(3*s+r+2)+1) := ⟨z.val,by have := z.isLt; omega⟩
    have h := finiteTensor_restrict_reindex_scale (mask 0) id f g
      (fun _ => 1) (fun _ => 1) (fun _ => 1)
    convert h using 1
    funext x y z
    have hy := y.isLt
    have hz := z.isLt
    simp only [id_eq,mul_one,and_self,ite_true,mask,f,g,finiteConvolutionTensor,convolutionInputSector,convolutionOutputSector,
      hy, show z.val < s+r+1 by omega]
  have h₂ : FiniteTensorRestriction (mask 2) (finiteConvolutionTensor K r s) := by
    let f (y : Fin (s+1)) : Fin (3*s+r+2+1) := ⟨2*s+r+2+y.val,by have := y.isLt; omega⟩
    let g (z : Fin (r+s+1)) : Fin (r+(3*s+r+2)+1) := ⟨2*s+r+2+z.val,by have := z.isLt; omega⟩
    have h := finiteTensor_restrict_reindex_scale (mask 2) id f g
      (fun _ => 1) (fun _ => 1) (fun _ => 1)
    convert h using 1
    funext x y z
    simp only [id_eq,mul_one,and_self,ite_true,ite_false,mask,f,g,finiteConvolutionTensor,convolutionInputSector,convolutionOutputSector,
      show ¬ (2*s+r+2+y.val < s+1) by omega,
      show ¬ (2*s+r+2+y.val < 2*s+r+2) by omega,
      show ¬ (2*s+r+2+z.val < s+r+1) by omega,
      show ¬ (2*s+r+2+z.val < 2*s+r+2) by omega,
      show x.val+(2*s+r+2+y.val) = 2*s+r+2+z.val ↔ x.val+y.val = z.val by omega]
  have h₁ : FiniteTensorRestriction (mask 1) (finiteConvolutionTensorTranspose K r s) := by
    let f (x : Fin (r+1)) : Fin (r+1) := ⟨r-x.val,by omega⟩
    let g (y : Fin (r+s+1)) : Fin (3*s+r+2+1) := ⟨s+1+y.val,by have := y.isLt; omega⟩
    let h (z : Fin (s+1)) : Fin (r+(3*s+r+2)+1) := ⟨s+r+1+z.val,by have := z.isLt; omega⟩
    have hR := finiteTensor_restrict_reindex_scale (mask 1) f g h
      (fun _ => 1) (fun _ => 1) (fun _ => 1)
    convert hR using 1
    funext x y z
    have hx := x.isLt
    have hy := y.isLt
    have hz := z.isLt
    simp only [mul_one,and_self,ite_true,ite_false,mask,f,g,h,finiteConvolutionTensorTranspose,finiteConvolutionTensor,
      convolutionInputSector,convolutionOutputSector,
      show ¬ (s+1+y.val < s+1) by omega, show s+1+y.val < 2*s+r+2 by omega,
      show ¬ (s+r+1+z.val < s+r+1) by omega, show s+r+1+z.val < 2*s+r+2 by omega,
      show r-x.val+(s+1+y.val) = s+r+1+z.val ↔ x.val+z.val = y.val by omega]
  have hsum := convolutionThreeSector_character_power_sum χ hnormal hroot r s p hp hparam
  change (∑ l : Fin 3, (χ.value (mask l))^(1/p)) ≤ _ at hsum
  rw [Fin.sum_univ_three] at hsum
  have h₀' := Real.rpow_le_rpow (χ.nonneg _) (χ.monotone h₀) (one_div_nonneg.mpr hp.le)
  have h₁' := Real.rpow_le_rpow (χ.nonneg _) (χ.monotone h₁) (one_div_nonneg.mpr hp.le)
  have h₂' := Real.rpow_le_rpow (χ.nonneg _) (χ.monotone h₂) (one_div_nonneg.mpr hp.le)
  linarith only [hsum,h₀',h₁',h₂']

/-- A shifted polynomial coefficient is the contraction against
one slice of the convolution tensor. -/
theorem convolution_coeff_sum {K : Type*} [CommRing K] (e x k : ℕ)
    (f : Polynomial K) (hf : f.natDegree ≤ e) :
    (Polynomial.X^x*f).coeff k =
      ∑ j : Fin (e+1), (if x+j.val = k then 1 else 0)*f.coeff j.val := by
  rw [Polynomial.coeff_X_pow_mul']
  by_cases h : x ≤ k
  · rw [if_pos h]
    by_cases hk : k-x ≤ e
    · let j : Fin (e+1) := ⟨k-x,Nat.lt_succ_of_le hk⟩
      rw [Fintype.sum_eq_single j]
      · have hj : x+j.val = k := by dsimp [j]; omega
        simp [j,hj]
      · intro a ha
        have hh : x+a.val ≠ k := by
          intro he
          apply ha
          apply Fin.ext
          dsimp [j]
          omega
        simp [hh]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hf.trans_lt (Nat.lt_of_not_ge hk))]
      apply Eq.symm
      apply Finset.sum_eq_zero
      intro j _
      have hj := j.isLt
      have hh : x+j.val ≠ k := by omega
      simp [hh]
  · rw [if_neg h]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro j _
    have hh : x+j.val ≠ k := by omega
    simp [hh]

/-- Polynomial encoders on the unshared input leg and linear
decoders on the output leg give a restriction of matched convolutions. -/
theorem finiteConvolution_restrict_encoded {K U V L : Type*}
    [CommRing K] [Fintype L] [DecidableEq L]
    (d e : ℕ) (input : L → U → Polynomial K) (output : L → Fin (d+e+1) → V → K)
    (hinput : ∀ l u, (input l u).natDegree ≤ e) :
    FiniteTensorRestriction
      (fun (x : Fin (d+1)) (y : L × Fin (e+1)) (z : L × Fin (d+e+1)) =>
        if y.1 = z.1 then finiteConvolutionTensor K d e x y.2 z.2 else 0)
      (fun (x : Fin (d+1)) (u : U) (v : V) =>
        ∑ l, ∑ k, (Polynomial.X^x.val * input l u).coeff k.val * output l k v) := by
  refine ⟨fun x x' => if x=x' then 1 else 0,
    fun y u => (input y.1 u).coeff y.2.val,
    fun z v => output z.1 z.2 v, ?_⟩
  intro x u v
  rw [Fintype.sum_eq_single x]
  · simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro l _
    simp_rw [convolution_coeff_sum e x.val _ _ (hinput l u),Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.sum_eq_single l]
    · simp [finiteConvolutionTensor]
    · intro a ha
      simp [Ne.symm ha]
  · intro a ha
    simp [ha]

/-- Decoder for the two original output polynomials. The first split
coordinate adds a shift of the second product; the lower coordinate
reads only coefficients below its discarded top degree. -/
def convolutionSplitDecoder {K : Type*} [CommRing K] (N : ℕ) (t : K)
    (l : Fin 2) (j : Fin (N+1)) : Sum (Fin (N+2)) (Fin N) → K
  | .inl k => if j.val+l.val = k.val then 1 else 0
  | .inr k => if l = 1 ∧ j.val = k.val then t else 0

theorem convolutionSplitDecoder_correct {K : Type*} [CommRing K]
    (N : ℕ) (t : K) (f : Fin 2 → Polynomial K)
    (hf : ∀ l, (f l).natDegree ≤ N) (k : Sum (Fin (N+2)) (Fin N)) :
    (∑ l, ∑ j, (f l).coeff j.val * convolutionSplitDecoder N t l j k) =
      match k with
      | .inl j => (convolutionSplitPlus (f 0) (f 1)).coeff j.val
      | .inr j => (Polynomial.C t*convolutionSplitMinus N (f 1)).coeff j.val := by
  cases k with
  | inl j =>
    dsimp only
    rw [Fin.sum_univ_two, convolutionSplitPlus, Polynomial.coeff_add]
    have h₀ := convolution_coeff_sum N 0 j.val (f 0) (hf 0)
    have h₁ := convolution_coeff_sum N 1 j.val (f 1) (hf 1)
    simp only [pow_zero,pow_one,one_mul,zero_add] at h₀ h₁
    rw [mul_comm (f 1) Polynomial.X,h₀,h₁]
    simp only [convolutionSplitDecoder,Fin.val_zero,Fin.val_one,add_zero]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro k _ <;>
      rw [mul_comm] <;> simp only [add_comm]
  | inr j =>
    dsimp only
    rw [Fin.sum_univ_two, Polynomial.coeff_C_mul, convolutionSplitMinus,
      Polynomial.coeff_sub,Polynomial.coeff_C_mul_X_pow]
    have hj := j.isLt
    simp only [convolutionSplitDecoder, show (0 : Fin 2) ≠ 1 by decide, false_and,
      ite_false,mul_zero,Finset.sum_const_zero,zero_add,true_and,
      show j.val ≠ N by omega,sub_zero]
    let j' : Fin (N+1) := ⟨j.val, by omega⟩
    rw [Fintype.sum_eq_single j']
    · simp only [j',ite_true]
      exact mul_comm _ _
    · intro k hk
      have hne : k.val ≠ j.val := fun he => hk (Fin.ext he)
      simp [hne]

/-- Basis polynomials of the two split input coordinates. -/
noncomputable def convolutionSplitUpperBasis {K : Type*} [CommRing K] {e : ℕ} :
    Sum (Fin (e+2)) (Fin e) → Polynomial K
  | .inl j => Polynomial.X^j.val
  | .inr _ => 0

noncomputable def convolutionSplitLowerBasis {K : Type*} [CommRing K] {e : ℕ} :
    Sum (Fin (e+2)) (Fin e) → Polynomial K
  | .inl _ => 0
  | .inr j => Polynomial.X^j.val

/-- The rescaled two-sector coefficient as a polynomial in the
degeneration parameter, separate from the convolution variable. -/
noncomputable def convolutionTwoSectorCoeff {K : Type*} [CommRing K] (d e : ℕ)
    (x : Fin (d+1)) (u : Sum (Fin (e+2)) (Fin e)) :
    Sum (Fin (d+e+2)) (Fin (d+e)) → Polynomial K
  | .inl k => Polynomial.C ((Polynomial.X^x.val * convolutionSplitUpperBasis u).coeff k.val)
  | .inr k =>
    let f : Polynomial K := Polynomial.X^x.val
    let p : Polynomial K := convolutionSplitUpperBasis u
    let h : Polynomial K := convolutionSplitLowerBasis u
    Polynomial.C ((f*h).coeff k.val) + Polynomial.X *
      Polynomial.C ((Polynomial.C (p.coeff (e+1))*Polynomial.X^e *
        convolutionSplitMinus d f).coeff k.val)

theorem convolutionTwoSector_restrict {K : Type*} [Field K] (d e : ℕ)
    (he : 0 < e) (t : K) (ht : t ≠ 0) :
    FiniteTensorRestriction
      (fun (x : Fin (d+1)) (y : Fin 2 × Fin (e+1)) (z : Fin 2 × Fin (d+e+1)) =>
        if y.1 = z.1 then finiteConvolutionTensor K d e x y.2 z.2 else 0)
      (fun x u v => (convolutionTwoSectorCoeff d e x u v).eval t) := by
  let p (u : Sum (Fin (e+2)) (Fin e)) : Polynomial K := convolutionSplitUpperBasis u
  let h (u : Sum (Fin (e+2)) (Fin e)) : Polynomial K := convolutionSplitLowerBasis u
  let b u := Polynomial.C t⁻¹*h u + Polynomial.C ((p u).coeff (e+1))*Polynomial.X^e
  let a u := p u-b u*Polynomial.X
  let input (l : Fin 2) u := if l = 0 then a u else b u
  have hp (u) : (p u).natDegree ≤ e+1 := by
    cases u with
    | inl j => exact (Polynomial.natDegree_X_pow_le _).trans (Nat.le_of_lt_succ j.isLt)
    | inr _ => simp [p,convolutionSplitUpperBasis]
  have hh (u) : (h u).natDegree ≤ e-1 := by
    cases u with
    | inl _ => simp [h,convolutionSplitLowerBasis]
    | inr j => exact (Polynomial.natDegree_X_pow_le _).trans (by have := j.isLt; omega)
  have H (x : Fin (d+1)) u := convolutionSplit_scaled d e he (Polynomial.X^x.val) (p u) (h u)
    ((Polynomial.natDegree_X_pow_le _).trans (Nat.le_of_lt_succ x.isLt)) (hp u) (hh u) t ht
  have hinput (l : Fin 2) u : (input l u).natDegree ≤ e := by
    have hu := H 0 u
    by_cases hl : l = 0
    · simpa only [input,hl,ite_true] using hu.1
    · simpa only [input,hl,ite_false] using hu.2.1
  have hR := finiteConvolution_restrict_encoded d e input (convolutionSplitDecoder (d+e) t) hinput
  have heval : (fun (x : Fin (d+1)) (u : Sum (Fin (e+2)) (Fin e))
      (v : Sum (Fin (d+e+2)) (Fin (d+e))) => (convolutionTwoSectorCoeff d e x u v).eval t) =
      (fun x u v => ∑ l, ∑ k, (Polynomial.X^x.val*input l u).coeff k.val *
        convolutionSplitDecoder (d+e) t l k v) := by
    funext x u v
    have hf (l : Fin 2) : (Polynomial.X^x.val * input l u).natDegree ≤ d+e :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add
        ((Polynomial.natDegree_X_pow_le _).trans (Nat.le_of_lt_succ x.isLt)) (hinput l u))
    rw [convolutionSplitDecoder_correct (d+e) t _ hf v]
    have hup := (H x u).2.2.1
    have hlo := (H x u).2.2.2
    change convolutionSplitPlus (Polynomial.X^x.val*a u) (Polynomial.X^x.val*b u) = _ at hup
    change Polynomial.C t*convolutionSplitMinus (d+e) (Polynomial.X^x.val*b u) = _ at hlo
    cases v with
    | inl j =>
      simp only [convolutionTwoSectorCoeff,Polynomial.eval_C,input,ite_true,
        show (1 : Fin 2) ≠ 0 by decide,ite_false,hup]
      rfl
    | inr j =>
      simp only [convolutionTwoSectorCoeff,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
        Polynomial.eval_C,input,show (1 : Fin 2) ≠ 0 by decide,ite_false,hlo,
        Polynomial.coeff_add,Polynomial.coeff_C_mul,mul_assoc]
      rfl
  rwa [heval]

theorem convolutionTwoSector_degree {K : Type*} [CommRing K] (d e : ℕ)
    (x : Fin (d+1)) (u : Sum (Fin (e+2)) (Fin e)) (v : Sum (Fin (d+e+2)) (Fin (d+e))) :
    (convolutionTwoSectorCoeff (K := K) d e x u v).natDegree ≤ 1 := by
  cases v with
  | inl _ => simp [convolutionTwoSectorCoeff]
  | inr _ =>
    dsimp only [convolutionTwoSectorCoeff]
    apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    · exact (Polynomial.natDegree_mul_le).trans (by
        rw [Polynomial.natDegree_C, add_zero]
        exact Polynomial.natDegree_X_le)

/-- The finite two-sector degeneration supplies the corresponding
character comparison on the split coordinates. -/
theorem convolutionTwoSector_character_le {K : Type} [Field K] [CharZero K]
    (χ : FiniteTensorCharacter K) (d e : ℕ) (he : 0 < e) :
    χ.value (fun (x : Fin (d+1)) u v => (convolutionTwoSectorCoeff d e x u v).eval 0) ≤
      χ.value (fun (x : Fin (d+1)) (y : Fin 2 × Fin (e+1)) (z : Fin 2 × Fin (d+e+1)) =>
        if y.1 = z.1 then finiteConvolutionTensor K d e x y.2 z.2 else 0) :=
  χ.degeneration_le _ (convolutionTwoSectorCoeff d e) 1
    (convolutionTwoSector_degree d e) (convolutionTwoSector_restrict d e he)

/-- At parameter zero only the two matched convolution sectors survive. -/
theorem convolutionTwoSector_eval_zero {K : Type*} [CommRing K] (d e : ℕ)
    (x : Fin (d+1)) (u : Sum (Fin (e+2)) (Fin e)) (v : Sum (Fin (d+e+2)) (Fin (d+e))) :
    (convolutionTwoSectorCoeff (K := K) d e x u v).eval 0 =
      match u,v with
      | .inl y,.inl z => if x.val+y.val = z.val then 1 else 0
      | .inr y,.inr z => if x.val+y.val = z.val then 1 else 0
      | _,_ => 0 := by
  cases u <;> cases v <;> simp [convolutionTwoSectorCoeff,convolutionSplitUpperBasis,
    convolutionSplitLowerBasis,← pow_add,Polynomial.coeff_X_pow,eq_comm] <;> split <;> simp

/-- The character value of two matched copies is the character value
of the original tensor times the value of a size-two dot product. -/
theorem convolutionMatchedTwo_value {K : Type} [CommSemiring K]
    (χ : FiniteTensorCharacter K)
    (hnormal : χ.value (fun (_ _ _ : Unit) => (1 : K)) = 1) (d e : ℕ) (p : ℝ)
    (hparam : p = Real.log (χ.value (finiteDotTensor K 2))/Real.log 2) :
    χ.value (fun (x : Fin (d+1)) (y : Fin 2 × Fin (e+1)) (z : Fin 2 × Fin (d+e+1)) =>
      if y.1 = z.1 then finiteConvolutionTensor K d e x y.2 z.2 else 0) =
        (2 : ℝ)^p * χ.value (finiteConvolutionTensor K d e) := by
  have h := χ.reindex (fun (x : Fin (d+1)) (y : Fin (e+1) × Fin 2) (z : Fin (d+e+1) × Fin 2) =>
    if y.2 = z.2 then finiteConvolutionTensor K d e x y.1 z.1 else 0)
    (Equiv.refl _) (Equiv.prodComm _ _) (Equiv.prodComm _ _)
  rw [χ.tensor_dot_eq hnormal _ 2 (by decide), ← hparam] at h
  exact h

/-- Adjacent convolution lengths satisfy the finite midpoint
inequality after taking the inverse dot-exponent power. -/
theorem convolutionTwoSector_midpoint {K : Type} [Field K] [CharZero K]
    (χ : FiniteTensorCharacter K)
    (hnormal : χ.value (fun (_ _ _ : Unit) => (1 : K)) = 1)
    (hroot : ∀ M : ℕ, 0 < M → ∃ ζ : K, IsPrimitiveRoot ζ (2*M))
    (d e : ℕ) (he : 0 < e) (p : ℝ) (hp : 0 < p)
    (hparam : p = Real.log (χ.value (finiteDotTensor K 2))/Real.log 2) :
    (χ.value (finiteConvolutionTensor K d (e+1)))^(1/p) +
      (χ.value (finiteConvolutionTensor K d (e-1)))^(1/p) ≤
      2*(χ.value (finiteConvolutionTensor K d e))^(1/p) := by
  let U := Sum (Fin (e+2)) (Fin e)
  let V := Sum (Fin (d+e+2)) (Fin (d+e))
  let B (x : Fin (d+1)) (u : U) (v : V) := (convolutionTwoSectorCoeff (K := K) d e x u v).eval 0
  let f : U → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)
  let g : V → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)
  let S (l : Fin 2) x u v := if f u = l ∧ g v = l then B x u v else 0
  have hmasked : (fun x u v => if f u = g v then B x u v else 0) = B := by
    funext x u v
    cases u <;> cases v <;> simp [f,g,B,convolutionTwoSector_eval_zero]
  have hrestrict := χ.monotone (finiteTensor_restrict_matching_labels B f g)
  rw [hmasked] at hrestrict
  have hsum := sharedLeg_character_power_sum χ hnormal hroot S p hp hparam
  have h₀ : FiniteTensorRestriction (S 0) (finiteConvolutionTensor K d (e+1)) := by
    have h := finiteTensor_restrict_reindex_scale (S 0) id (Sum.inl : Fin (e+2) → U)
      (Sum.inl : Fin (d+e+2) → V) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    change FiniteTensorRestriction (S 0)
      (fun (x : Fin (d+1)) (y : Fin (e+2)) (z : Fin (d+e+2)) =>
        if x.val+y.val = z.val then 1 else 0)
    simpa [S,f,g,B,convolutionTwoSector_eval_zero,finiteConvolutionTensor,Nat.add_assoc] using h
  have h₁ : FiniteTensorRestriction (S 1) (finiteConvolutionTensor K d (e-1)) := by
    let fy (y : Fin (e-1+1)) : U := .inr (Fin.cast (by omega) y)
    let fz (z : Fin (d+(e-1)+1)) : V := .inr (Fin.cast (by omega) z)
    have h := finiteTensor_restrict_reindex_scale (S 1) id fy fz (fun _ => 1) (fun _ => 1) (fun _ => 1)
    change FiniteTensorRestriction (S 1)
      (fun (x : Fin (d+1)) (y : Fin (e-1+1)) (z : Fin (d+(e-1)+1)) =>
        if x.val+y.val = z.val then 1 else 0)
    simpa [S,f,g,B,fy,fz,convolutionTwoSector_eval_zero,finiteConvolutionTensor] using h
  have hB := convolutionTwoSector_character_le χ d e he
  rw [convolutionMatchedTwo_value χ hnormal d e p hparam] at hB
  have hpow := Real.rpow_le_rpow (χ.nonneg _) (hrestrict.trans hB) (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow (by positivity) (χ.nonneg _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    show p*(1/p) = 1 by field_simp [hp.ne'], Real.rpow_one] at hpow
  rw [Fin.sum_univ_two] at hsum
  have hhi := Real.rpow_le_rpow (χ.nonneg _) (χ.monotone h₀) (one_div_nonneg.mpr hp.le)
  have hlo := Real.rpow_le_rpow (χ.nonneg _) (χ.monotone h₁) (one_div_nonneg.mpr hp.le)
  exact (add_le_add hhi hlo).trans (hsum.trans hpow)

/-- A product of two blocks of length m has one remainder block and
at most one carry block in the basis of powers of X^m-1. -/
theorem convolutionReplication_block {K : Type*} [Field K] (m : ℕ) (hm : 0 < m)
    (a b : Polynomial K) (ha : a.natDegree < m) (hb : b.natDegree < m) :
    let P := (Polynomial.X : Polynomial K)^m-Polynomial.C 1
    let q := (a*b) %ₘ P
    let c := (a*b) /ₘ P
    q.natDegree < m ∧ c.natDegree < m ∧ q+P*c = a*b := by
  let P := (Polynomial.X : Polynomial K)^m-Polynomial.C 1
  have hmonic : P.Monic := Polynomial.monic_X_pow_sub_C 1 hm.ne'
  have hd : P.natDegree = m := Polynomial.natDegree_X_pow_sub_C
  have hne : P ≠ 1 := by
    intro he
    rw [he,Polynomial.natDegree_one] at hd
    omega
  refine ⟨?_,?_,Polynomial.modByMonic_add_div _ _⟩
  · change ((a*b) %ₘ P).natDegree < m
    rw [← hd]
    exact Polynomial.natDegree_modByMonic_lt (a*b) hmonic hne
  · change ((a*b) /ₘ P).natDegree < m
    rw [Polynomial.natDegree_divByMonic _ hmonic,hd]
    have hdeg : (a*b).natDegree ≤ a.natDegree+b.natDegree := Polynomial.natDegree_mul_le
    omega

/-- Remainder evaluation at a root of the block modulus equals
pointwise multiplication of the two evaluated blocks. -/
theorem convolutionReplication_eval {K : Type*} [Field K] (m : ℕ)
    (a b : Polynomial K) (α : K) (hα : α^m = 1) :
    ((a*b) %ₘ ((Polynomial.X : Polynomial K)^m-Polynomial.C 1)).eval α =
      a.eval α*b.eval α := by
  have h := congrArg (fun p : Polynomial K => p.eval α)
    (Polynomial.modByMonic_add_div (a*b) ((Polynomial.X : Polynomial K)^m-Polynomial.C 1))
  simpa only [Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,hα,sub_self,zero_mul,add_zero] using h

/-- Products in the block basis split into the no-carry block at
index a+b and the carry block at index a+b+1. -/
theorem convolutionReplication_basis_mul {K : Type*} [CommRing K]
    (P f g : Polynomial K) (a b : ℕ) :
    (f*P^a)*(g*P^b) = ((f*g) %ₘ P)*P^(a+b) + ((f*g) /ₘ P)*P^(a+b+1) := by
  calc
    _ = (f*g)*P^(a+b) := by rw [pow_add]; ring
    _ = (((f*g) %ₘ P)+P*((f*g) /ₘ P))*P^(a+b) :=
      congrArg (fun x => x*P^(a+b)) (Polynomial.modByMonic_add_div (f*g) P).symm
    _ = _ := by rw [pow_succ]; ring

/-- After input rescaling, the output block at a+b retains its weight,
and the carry block at a+b+1 acquires exactly one parameter factor. -/
theorem convolutionReplication_weights {K : Type*} [Field K]
    (t : K) (ht : t ≠ 0) (a b : ℕ) :
    t^(-(a : ℤ))*t^(-(b : ℤ))*t^((a+b : ℕ) : ℤ) = 1 ∧
      t^(-(a : ℤ))*t^(-(b : ℤ))*t^((a+b+1 : ℕ) : ℤ) = t := by
  constructor
  · rw [← zpow_add₀ ht,← zpow_add₀ ht]
    push_cast
    rw [show -(a : ℤ)+(-(b : ℤ))+((a : ℤ)+b) = 0 by ring,zpow_zero]
  · rw [← zpow_add₀ ht,← zpow_add₀ ht]
    push_cast
    rw [show -(a : ℤ)+(-(b : ℤ))+((a : ℤ)+b+1) = 1 by ring,zpow_one]


/-- Uniqueness of monic division makes both the quotient and
remainder linear in the dividend. -/
theorem convolutionMonicDiv_smul {K : Type*} [Field K] (P : Polynomial K)
    (hp : P.Monic) (t : K) (f : Polynomial K) :
    (t • f) /ₘ P = t • (f /ₘ P) ∧ (t • f) %ₘ P = t • (f %ₘ P) := by
  apply Polynomial.div_modByMonic_unique _ _ hp
  simp only [Polynomial.smul_eq_C_mul]
  constructor
  · calc
      _ = Polynomial.C t*((f %ₘ P)+P*(f /ₘ P)) := by ring
      _ = _ := by rw [Polynomial.modByMonic_add_div]
  · by_cases ht : t = 0
    · simpa [ht] using (Ne.bot_lt (show P.degree ≠ ⊥ from
        fun h => hp.ne_zero (Polynomial.degree_eq_bot.1 h)))
    · rw [Polynomial.degree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr ht)]
      exact Polynomial.degree_modByMonic_lt _ hp

noncomputable def convolutionMonicQuotient {K : Type*} [Field K]
    (P : Polynomial K) (hp : P.Monic) : Polynomial K →ₗ[K] Polynomial K where
  toFun f := f /ₘ P
  map_add' f g := by
    apply (Polynomial.div_modByMonic_unique (f /ₘ P+g /ₘ P) (f %ₘ P+g %ₘ P) hp ?_).1
    refine ⟨?_,(Polynomial.degree_add_le _ _).trans_lt
      (max_lt (Polynomial.degree_modByMonic_lt _ hp) (Polynomial.degree_modByMonic_lt _ hp))⟩
    calc
      _ = (f %ₘ P+P*(f /ₘ P)) + (g %ₘ P+P*(g /ₘ P)) := by ring
      _ = _ := by rw [Polynomial.modByMonic_add_div, Polynomial.modByMonic_add_div]
  map_smul' t f := (convolutionMonicDiv_smul P hp t f).1

noncomputable def convolutionMonicRemainder {K : Type*} [Field K]
    (P : Polynomial K) (hp : P.Monic) : Polynomial K →ₗ[K] Polynomial K where
  toFun f := f %ₘ P
  map_add' f g := Polynomial.add_modByMonic f g
  map_smul' t f := (convolutionMonicDiv_smul P hp t f).2

/-- Decode the nth block by removing n powers of the block modulus
and taking the remainder of the resulting polynomial. -/
noncomputable def convolutionBlockDecoder {K : Type*} [Field K]
    (P : Polynomial K) (hp : P.Monic) : ℕ → Polynomial K →ₗ[K] Polynomial K
  | 0 => convolutionMonicRemainder P hp
  | n+1 => (convolutionBlockDecoder P hp n).comp (convolutionMonicQuotient P hp)

theorem convolutionBlockDecoder_basis {K : Type*} [Field K]
    (P f : Polynomial K) (hp : P.Monic) (hf : f.degree < P.degree) (n a : ℕ) :
    convolutionBlockDecoder P hp n (f*P^a) = if n = a then f else 0 := by
  induction n generalizing a with
  | zero =>
    cases a with
    | zero =>
      simpa [convolutionBlockDecoder,convolutionMonicRemainder] using
        (Polynomial.modByMonic_eq_self_iff hp).2 hf
    | succ a =>
      simp only [convolutionBlockDecoder,convolutionMonicRemainder,LinearMap.coe_mk,
        AddHom.coe_mk, Nat.zero_ne_add_one, ite_false,pow_succ,← mul_assoc]
      exact Polynomial.mul_self_modByMonic hp
  | succ n ih =>
    cases a with
    | zero =>
      simp only [pow_zero,mul_one,convolutionBlockDecoder,LinearMap.comp_apply,
        convolutionMonicQuotient,LinearMap.coe_mk,AddHom.coe_mk,
        (Polynomial.divByMonic_eq_zero_iff hp).2 hf,map_zero,Nat.succ_ne_zero,ite_false]
    | succ a =>
      simp only [convolutionBlockDecoder,LinearMap.comp_apply,convolutionMonicQuotient,
        LinearMap.coe_mk,AddHom.coe_mk,Nat.succ_inj]
      rw [pow_succ,← mul_assoc,mul_comm (f*P^a) P,Polynomial.mul_divByMonic_cancel_left _ hp,ih]

/-- Decoding the rescaled product preserves the remainder at its
product index and leaves exactly one parameter factor on the carry. -/
theorem convolutionReplication_decoded {K : Type*} [Field K] (m : ℕ) (hm : 0 < m)
    (f g : Polynomial K) (hf : f.natDegree < m) (hg : g.natDegree < m)
    (t : K) (ht : t ≠ 0) (a b n : ℕ) :
    let P : Polynomial K := Polynomial.X^m-Polynomial.C 1
    let hp : P.Monic := Polynomial.monic_X_pow_sub_C _ hm.ne'
    t^(n : ℤ) • convolutionBlockDecoder P hp n
      ((t^(-(a : ℤ)) • (f*P^a))*(t^(-(b : ℤ)) • (g*P^b))) =
      (if n = a+b then (f*g) %ₘ P else 0) +
      (if n = a+b+1 then t • ((f*g) /ₘ P) else 0) := by
  let P : Polynomial K := Polynomial.X^m-Polynomial.C 1
  let hp : P.Monic := Polynomial.monic_X_pow_sub_C _ hm.ne'
  obtain ⟨hq,hc,_⟩ := convolutionReplication_block m hm f g hf hg
  have hP : P.degree = (m : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hp.ne_zero]
    exact congrArg (fun j : ℕ => (j : WithBot ℕ)) Polynomial.natDegree_X_pow_sub_C
  have small (q : Polynomial K) (hq : q.natDegree < m) : q.degree < P.degree := by
    rw [hP]
    exact q.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hq)
  change t^(n : ℤ) • convolutionBlockDecoder P hp n
    ((t^(-(a : ℤ)) • (f*P^a))*(t^(-(b : ℤ)) • (g*P^b))) = _
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,map_smul,smul_smul,
    mul_comm (t^(n : ℤ)),convolutionReplication_basis_mul,map_add,
    convolutionBlockDecoder_basis P _ hp (small _ hq),
    convolutionBlockDecoder_basis P _ hp (small _ hc),smul_add]
  have hw := convolutionReplication_weights t ht a b
  by_cases h₁ : n = a+b
  · subst n
    simp only [ite_true, if_neg (Nat.ne_of_lt (Nat.lt_succ_self (a+b))),
      hw.1,one_smul,smul_zero,add_zero]
  · by_cases h₂ : n = a+b+1
    · subst n
      simp only [ite_true, if_neg (Nat.ne_of_gt (Nat.lt_succ_self (a+b))),
        hw.2,smul_zero,zero_add]
    · simp [h₁,h₂]

/-- Polynomials of bounded degree expand in the finite monomial basis. -/
theorem finiteConvolution_monomial_expansion {K : Type*} [CommRing K]
    (d : ℕ) (f : Polynomial K) (hf : f.natDegree ≤ d) :
    f = ∑ i : Fin (d+1), Polynomial.C (f.coeff i.val)*Polynomial.X^i.val := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => Polynomial.C (f.coeff i)*Polynomial.X^i)]
  exact Polynomial.as_sum_range_C_mul_X_pow' f (Nat.lt_succ_of_le hf)

/-- Encoding both finite inputs as polynomials and linearly decoding
their product is a restriction of ordinary convolution. -/
theorem finiteConvolution_restrict_polynomial {K U V W : Type*} [CommRing K]
    (d e : ℕ) (A : U → Polynomial K) (B : V → Polynomial K)
    (C : W → Polynomial K →ₗ[K] K)
    (hA : ∀ u, (A u).natDegree ≤ d) (hB : ∀ v, (B v).natDegree ≤ e) :
    FiniteTensorRestriction (finiteConvolutionTensor K d e)
      (fun u v w => C w (A u*B v)) := by
  refine ⟨fun x u => (A u).coeff x.val, fun y v => (B v).coeff y.val,
    fun z w => C w (Polynomial.X^z.val), ?_⟩
  intro u v w
  dsimp only
  calc
    _ = ∑ x : Fin (d+1), ∑ y : Fin (e+1),
        (A u).coeff x.val * (B v).coeff y.val * C w (Polynomial.X^(x.val+y.val)) := by
      conv_lhs =>
        rw [finiteConvolution_monomial_expansion d (A u) (hA u),
          finiteConvolution_monomial_expansion e (B v) (hB v)]
      simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      have hp : Polynomial.C ((A u).coeff x.val)*Polynomial.X^x.val *
          (Polynomial.C ((B v).coeff y.val)*Polynomial.X^y.val) =
          ((A u).coeff x.val * (B v).coeff y.val) • (Polynomial.X^(x.val+y.val)) := by
        rw [Polynomial.smul_eq_C_mul, Polynomial.C_mul, pow_add]
        ring
      rw [hp,map_smul,smul_eq_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      let z : Fin (d+e+1) := ⟨x.val+y.val, by
        have hx := x.isLt
        have hy := y.isLt
        omega⟩
      rw [Fintype.sum_eq_single z]
      · simp [finiteConvolutionTensor,z]
      · intro w' hw'
        have hne : x.val+y.val ≠ w'.val := fun h => hw' (Fin.ext h.symm)
        simp [finiteConvolutionTensor,hne]

/-- The evaluation basis block for a root label and block index fits
inside the corresponding enlarged convolution input. -/
theorem convolutionReplication_encoded_degree {K : Type*} [Field K]
    (m r : ℕ) (hm : 0 < m) (α : Fin m → K) (hα : Function.Injective α)
    (i : Fin m) (a : Fin (r+1)) (t : K) :
    let P : Polynomial K := Polynomial.X^m-Polynomial.C 1
    (t • (Lagrange.basis Finset.univ α i * P^a.val)).natDegree ≤ m*(r+1)-1 := by
  let P : Polynomial K := Polynomial.X^m-Polynomial.C 1
  have hP : P.natDegree = m := Polynomial.natDegree_X_pow_sub_C
  have hbas : (Lagrange.basis Finset.univ α i).natDegree = m-1 := by
    simpa using Lagrange.natDegree_basis hα.injOn (Finset.mem_univ i)
  have ha : a.val ≤ r := Nat.le_of_lt_succ a.isLt
  have hm' := Nat.mul_le_mul_left m ha
  calc
    _ ≤ (Lagrange.basis Finset.univ α i * P^a.val).natDegree := by
      rw [Polynomial.smul_eq_C_mul]
      exact Polynomial.natDegree_C_mul_le _ _
    _ ≤ (Lagrange.basis Finset.univ α i).natDegree + (P^a.val).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ m*(r+1)-1 := by
      rw [hbas,Polynomial.natDegree_pow,hP,Nat.mul_succ,mul_comm a.val m]
      omega

/-- Evaluating two interpolation basis elements at a common root
selects exactly the matching copy label. -/
theorem convolutionReplication_basis_remainder_eval {K : Type*} [Field K]
    (m : ℕ) (α : Fin m → K) (hα : Function.Injective α)
    (hroot : ∀ i, α i^m = 1) (i j k : Fin m) :
    (((Lagrange.basis Finset.univ α i)*(Lagrange.basis Finset.univ α j)) %ₘ
      ((Polynomial.X : Polynomial K)^m-Polynomial.C 1)).eval (α k) =
      if i = k ∧ j = k then 1 else 0 := by
  rw [convolutionReplication_eval _ _ _ _ (hroot k)]
  have hb (l : Fin m) : (Lagrange.basis Finset.univ α l).eval (α k) =
      if l = k then 1 else 0 := by
    by_cases h : l = k
    · subst l
      simpa using Lagrange.eval_basis_self hα.injOn (Finset.mem_univ k)
    · rw [if_neg h]
      exact Lagrange.eval_basis_of_ne h (Finset.mem_univ _)
  rw [hb i,hb j]
  by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi,hj]

/-- The polynomial coefficient for replication separates the
no-carry and carry evaluations. -/
noncomputable def convolutionReplicationCoeff {K : Type*} [Field K] (m : ℕ)
    (α : Fin m → K) (i j k : Fin m) (a b n : ℕ) : Polynomial K :=
  let P : Polynomial K := Polynomial.X^m-Polynomial.C 1
  let F := Lagrange.basis Finset.univ α i * Lagrange.basis Finset.univ α j
  if n = a+b then Polynomial.C ((F %ₘ P).eval (α k))
  else if n = a+b+1 then Polynomial.X*Polynomial.C ((F /ₘ P).eval (α k)) else 0

/-- At nonzero parameters the replication polynomial is a finite
restriction of the enlarged convolution. -/
theorem convolutionReplication_restrict {K : Type*} [Field K]
    (m r s : ℕ) (hm : 0 < m) (α : Fin m → K) (hα : Function.Injective α)
    (t : K) (ht : t ≠ 0) :
    FiniteTensorRestriction (finiteConvolutionTensor K (m*(r+1)-1) (m*(s+1)-1))
      (fun (x : Fin m × Fin (r+1)) (y : Fin m × Fin (s+1)) (z : Fin m × Fin (r+s+1)) =>
        (convolutionReplicationCoeff m α x.1 y.1 z.1 x.2.val y.2.val z.2.val).eval t) := by
  let P : Polynomial K := Polynomial.X^m-Polynomial.C 1
  let hp : P.Monic := Polynomial.monic_X_pow_sub_C _ hm.ne'
  let B (i : Fin m) := Lagrange.basis Finset.univ α i
  let encode (n : ℕ) (x : Fin m × Fin (n+1)) := t^(-(x.2.val : ℤ)) • (B x.1 * P^x.2.val)
  let evalMap (k : Fin m) : Polynomial K →ₗ[K] K :=
    { toFun := fun f => f.eval (α k)
      map_add' := fun f g => Polynomial.eval_add
      map_smul' := fun a f => by simp [Polynomial.smul_eq_C_mul] }
  let decode (z : Fin m × Fin (r+s+1)) : Polynomial K →ₗ[K] K :=
    t^(z.2.val : ℤ) • ((evalMap z.1).comp (convolutionBlockDecoder P hp z.2.val))
  have hr := finiteConvolution_restrict_polynomial _ _ (encode r) (encode s) decode
    (fun x => convolutionReplication_encoded_degree m r hm α hα x.1 x.2 _)
    (fun x => convolutionReplication_encoded_degree m s hm α hα x.1 x.2 _)
  have he : (fun (x : Fin m × Fin (r+1)) (y : Fin m × Fin (s+1)) (z : Fin m × Fin (r+s+1)) =>
      (convolutionReplicationCoeff m α x.1 y.1 z.1 x.2.val y.2.val z.2.val).eval t) =
      (fun x y z => decode z (encode r x * encode s y)) := by
    funext x y z
    have hb (i : Fin m) : (B i).natDegree < m := by
      dsimp only [B]
      rw [Lagrange.natDegree_basis hα.injOn (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
      omega
    have h := congrArg (evalMap z.1)
      (convolutionReplication_decoded m hm (B x.1) (B y.1) (hb x.1) (hb y.1)
        t ht x.2.val y.2.val z.2.val)
    rw [map_smul,map_add] at h
    change _ = t^(z.2.val : ℤ) * evalMap z.1 (convolutionBlockDecoder P hp z.2.val
      (encode r x * encode s y))
    rw [← smul_eq_mul,h]
    by_cases h₀ : z.2.val = x.2.val+y.2.val
    · simp [convolutionReplicationCoeff,h₀,B,evalMap]
    · by_cases h₁ : z.2.val = x.2.val+y.2.val+1
      · simp [convolutionReplicationCoeff,h₁,B,evalMap,Polynomial.smul_eq_C_mul]
        exact mul_comm _ _
      · simp [convolutionReplicationCoeff,h₀,h₁,evalMap]
  rwa [he]

/-- Replication forces linear growth of the convolution character
when both input lengths are enlarged by the same positive factor. -/
theorem convolutionReplication_character {K : Type} [Field K] [CharZero K]
    (χ : FiniteTensorCharacter K) (m r s : ℕ) (hm : 0 < m)
    (α : Fin m → K) (hα : Function.Injective α) (hroot : ∀ i, α i^m = 1) :
    (m : ℝ)*χ.value (finiteConvolutionTensor K r s) ≤
      χ.value (finiteConvolutionTensor K (m*(r+1)-1) (m*(s+1)-1)) := by
  let P (x : Fin m × Fin (r+1)) (y : Fin m × Fin (s+1)) (z : Fin m × Fin (r+s+1)) :=
    convolutionReplicationCoeff m α x.1 y.1 z.1 x.2.val y.2.val z.2.val
  have hd (x : Fin m × Fin (r+1)) (y : Fin m × Fin (s+1)) (z : Fin m × Fin (r+s+1)) :
      (P x y z).natDegree ≤ 1 := by
    dsimp only [P,convolutionReplicationCoeff]
    split_ifs
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by
        rw [Polynomial.natDegree_C,add_zero]
        exact Polynomial.natDegree_X_le)
    · simp
  have h := χ.degeneration_le _ P 1 hd (convolutionReplication_restrict m r s hm α hα)
  have he : (fun x y z => (P x y z).eval 0) =
      finiteTensorCopies (L := Fin m) (finiteConvolutionTensor K r s) := by
    funext x y z
    have hbase := convolutionReplication_basis_remainder_eval m α hα hroot x.1 y.1 z.1
    by_cases h₀ : z.2.val = x.2.val+y.2.val
    · simp only [P,convolutionReplicationCoeff,if_pos h₀,Polynomial.eval_C,hbase,
        finiteTensorCopies,finiteConvolutionTensor,if_pos h₀.symm]
      by_cases hx : x.1 = z.1 <;> by_cases hy : y.1 = z.1 <;> simp [hx,hy] <;> exact Ne.symm hy
    · have h₀' : x.2.val+y.2.val ≠ z.2.val := Ne.symm h₀
      by_cases h₁ : z.2.val = x.2.val+y.2.val+1 <;>
        simp [P,convolutionReplicationCoeff,finiteTensorCopies,finiteConvolutionTensor,h₀,h₀',h₁]
  rwa [he,χ.copies,Fintype.card_fin] at h

/-- Rounding a scaled nonnegative length down changes the normalized
length by at most the reciprocal of the scale. -/
theorem scaled_floor_tendsto (x : ℝ) (hx : 0 ≤ x) :
    Filter.Tendsto (fun n : ℕ => (⌊(n : ℝ)*x⌋₊ : ℝ)/(n : ℝ))
      Filter.atTop (nhds x) := by
  have hinv : Filter.Tendsto (fun n : ℕ => 1/(n : ℝ)) Filter.atTop (nhds 0) := by
    rw [show (fun n : ℕ => 1/(n : ℝ)) = (fun t : ℝ => t⁻¹) ∘ (fun n : ℕ => (n : ℝ)) from
      funext fun _ => one_div _]
    exact (tendsto_inv_atTop_zero : Filter.Tendsto (fun t : ℝ => t⁻¹) Filter.atTop (nhds 0)).comp
      tendsto_natCast_atTop_atTop
  have hlo : Filter.Tendsto (fun n : ℕ => x-1/(n : ℝ)) Filter.atTop (nhds x) := by
    simpa only [sub_zero] using hinv.const_sub x
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    apply (le_div_iff₀ hn').2
    rw [sub_mul,div_mul_cancel₀ _ hn'.ne']
    linarith only [Nat.lt_floor_add_one ((n : ℝ)*x)]
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    exact (div_le_iff₀ hn').2 (by
      rw [mul_comm x]
      exact Nat.floor_le (mul_nonneg hn'.le hx))

/-- Normalized convolution values on the integer grid. -/
noncomputable def scaledConvolutionSample (F : ℕ → ℕ → ℝ) (x y : ℝ) (n : ℕ) : ℝ :=
  F ⌊(n : ℝ)*x⌋₊ ⌊(n : ℝ)*y⌋₊ / (n : ℝ)

noncomputable def scaledConvolutionProfile (F : ℕ → ℕ → ℝ) (x y : ℝ) : ℝ :=
  sSup (Set.range (scaledConvolutionSample F x y))

/-- Monotonicity and integer replication propagate each finite-scale
lower bound to all sufficiently large scales. -/
theorem scaledConvolution_tendsto (F : ℕ → ℕ → ℝ)
    (hnn : ∀ a b, 0 ≤ F a b)
    (hupper : ∀ a b, F a b ≤ (a : ℝ)+b)
    (hmono : ∀ a b c d, a ≤ c → b ≤ d → F a b ≤ F c d)
    (hrep : ∀ k a b : ℕ, (k : ℝ)*F a b ≤ F (k*a) (k*b))
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Filter.Tendsto (scaledConvolutionSample F x y) Filter.atTop
      (nhds (scaledConvolutionProfile F x y)) := by
  let A := scaledConvolutionSample F x y
  have hbd : BddAbove (Set.range A) := by
    refine ⟨x+y,?_⟩
    rintro _ ⟨n,rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa [A,scaledConvolutionSample] using add_nonneg hx hy
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    change F _ _ / (n : ℝ) ≤ x+y
    apply (div_le_iff₀ hn').2
    apply (hupper _ _).trans
    linarith only [Nat.floor_le (mul_nonneg hn'.le hx), Nat.floor_le (mul_nonneg hn'.le hy)]
  apply tendsto_order.2
  constructor
  · intro z hz
    obtain ⟨_,⟨m,rfl⟩,hm⟩ := exists_lt_of_lt_csSup (Set.range_nonempty A) hz
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · have hz' : z < 0 := by simpa [A,scaledConvolutionSample] using hm
      exact Filter.Eventually.of_forall fun n => hz'.trans_le (div_nonneg (hnn _ _) (by positivity))
    let f := F ⌊(m : ℝ)*x⌋₊ ⌊(m : ℝ)*y⌋₊
    have hquot : Filter.Tendsto (fun n : ℕ => ((n/m : ℕ) : ℝ)/(n : ℝ)) Filter.atTop
        (nhds (1/(m : ℝ))) := by
      simpa only [mul_one_div,Nat.floor_div_natCast,Nat.floor_natCast] using
        scaled_floor_tendsto (1/(m : ℝ)) (by positivity)
    have hlim : Filter.Tendsto (fun n : ℕ => ((n/m : ℕ) : ℝ)*f/(n : ℝ)) Filter.atTop (nhds (A m)) := by
      simpa [A,scaledConvolutionSample,f,div_eq_mul_inv,mul_left_comm,mul_assoc,mul_comm] using
        hquot.mul_const f
    filter_upwards [hlim.eventually (eventually_gt_nhds hm)] with n hn
    apply hn.trans_le
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hcompare (u : ℝ) (hu : 0 ≤ u) :
        (n/m)*⌊(m : ℝ)*u⌋₊ ≤ ⌊(n : ℝ)*u⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_mul]
      calc
        _ ≤ ((n/m : ℕ) : ℝ)*((m : ℝ)*u) :=
          mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg (by positivity) hu)) (by positivity)
        _ = (((n/m)*m : ℕ) : ℝ)*u := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self n m) hu
    exact (hrep (n/m) _ _).trans (hmono _ _ _ _ (hcompare x hx) (hcompare y hy))
  · intro z hz
    exact Filter.Eventually.of_forall fun n => (le_csSup hbd ⟨n,rfl⟩).trans_lt hz

/-- The normalized profile is homogeneous under positive integer
scaling, by restricting its defining limit to a subsequence. -/
theorem scaledConvolutionProfile_nat_scale (F : ℕ → ℕ → ℝ)
    (hnn : ∀ a b, 0 ≤ F a b)
    (hupper : ∀ a b, F a b ≤ (a : ℝ)+b)
    (hmono : ∀ a b c d, a ≤ c → b ≤ d → F a b ≤ F c d)
    (hrep : ∀ k a b : ℕ, (k : ℝ)*F a b ≤ F (k*a) (k*b))
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) (hk : 0 < k) :
    scaledConvolutionProfile F ((k : ℝ)*x) ((k : ℝ)*y) =
      (k : ℝ)*scaledConvolutionProfile F x y := by
  have hsub : Filter.Tendsto (fun n : ℕ => n*k) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_mono (g := fun n : ℕ => n*k) _ Filter.tendsto_id
    intro n
    exact Nat.le_mul_of_pos_right n hk
  have h := (scaledConvolution_tendsto F hnn hupper hmono hrep x y hx hy).comp hsub
  apply tendsto_nhds_unique
    (scaledConvolution_tendsto F hnn hupper hmono hrep _ _ (by positivity) (by positivity))
  apply (h.const_mul (k : ℝ)).congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [Function.comp_apply,scaledConvolutionSample,Nat.cast_mul,mul_assoc]
  field_simp [hn',hk']

/-- Coordinatewise monotonicity passes to the limiting profile. -/
theorem scaledConvolutionProfile_mono (F : ℕ → ℕ → ℝ)
    (hnn : ∀ a b, 0 ≤ F a b)
    (hupper : ∀ a b, F a b ≤ (a : ℝ)+b)
    (hmono : ∀ a b c d, a ≤ c → b ≤ d → F a b ≤ F c d)
    (hrep : ∀ k a b : ℕ, (k : ℝ)*F a b ≤ F (k*a) (k*b))
    {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxu : x ≤ u) (hyv : y ≤ v) :
    scaledConvolutionProfile F x y ≤ scaledConvolutionProfile F u v := by
  apply le_of_tendsto_of_tendsto'
    (scaledConvolution_tendsto F hnn hupper hmono hrep x y hx hy)
    (scaledConvolution_tendsto F hnn hupper hmono hrep u v (hx.trans hxu) (hy.trans hyv))
  intro n
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply hmono
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_left hxu (by positivity))
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_left hyv (by positivity))

/-- Positive rational scaling follows by clearing the denominator
with integer homogeneity. -/
theorem scaledConvolutionProfile_rat_scale (F : ℕ → ℕ → ℝ)
    (hnn : ∀ a b, 0 ≤ F a b)
    (hupper : ∀ a b, F a b ≤ (a : ℝ)+b)
    (hmono : ∀ a b c d, a ≤ c → b ≤ d → F a b ≤ F c d)
    (hrep : ∀ k a b : ℕ, (k : ℝ)*F a b ≤ F (k*a) (k*b))
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (q : ℚ) (hq : 0 < q) :
    scaledConvolutionProfile F ((q : ℝ)*x) ((q : ℝ)*y) =
      (q : ℝ)*scaledConvolutionProfile F x y := by
  let a := q.num.toNat
  let b := q.den
  have ha : 0 < a := by
    have hp := Rat.num_pos.mpr hq
    dsimp [a]
    omega
  have hb : 0 < b := q.den_pos
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have he : (b : ℝ)*(q : ℝ) = a := by
    rw [Rat.cast_def]
    have hcast : (a : ℝ) = (q.num : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg (Rat.num_pos.mpr hq).le)
    rw [hcast, mul_comm, div_mul_cancel₀ _ (show (q.den : ℝ) ≠ 0 from hb'.ne')]
  have h₁ := scaledConvolutionProfile_nat_scale F hnn hupper hmono hrep
    ((q : ℝ)*x) ((q : ℝ)*y) (mul_nonneg hq'.le hx) (mul_nonneg hq'.le hy) b hb
  have h₂ := scaledConvolutionProfile_nat_scale F hnn hupper hmono hrep x y hx hy a ha
  rw [← mul_assoc, he, ← mul_assoc, he,h₂] at h₁
  apply mul_left_cancel₀ hb'.ne'
  rw [← mul_assoc, he]
  exact h₁.symm

/-- Monotonicity and density of the positive rationals extend
homogeneity to positive real scales. -/
theorem scaledConvolutionProfile_real_scale (F : ℕ → ℕ → ℝ)
    (hnn : ∀ a b, 0 ≤ F a b)
    (hupper : ∀ a b, F a b ≤ (a : ℝ)+b)
    (hmono : ∀ a b c d, a ≤ c → b ≤ d → F a b ≤ F c d)
    (hrep : ∀ k a b : ℕ, (k : ℝ)*F a b ≤ F (k*a) (k*b))
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (t : ℝ) (ht : 0 < t) :
    scaledConvolutionProfile F (t*x) (t*y) = t*scaledConvolutionProfile F x y := by
  let G := scaledConvolutionProfile F
  have compare (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) : G (u*x) (u*y) ≤ G (v*x) (v*y) :=
    scaledConvolutionProfile_mono F hnn hupper hmono hrep
      (mul_nonneg hu.le hx) (mul_nonneg hu.le hy)
      (mul_le_mul_of_nonneg_right huv hx) (mul_le_mul_of_nonneg_right huv hy)
  have hscale (q : ℚ) (hq : 0 < q) : G ((q : ℝ)*x) ((q : ℝ)*y) = (q : ℝ)*G x y :=
    scaledConvolutionProfile_rat_scale F hnn hupper hmono hrep x y hx hy q hq
  apply le_antisymm
  · obtain ⟨q,_,hqt,hq⟩ := Real.exists_seq_rat_strictAnti_tendsto t
    apply ge_of_tendsto (hq.mul_const (G x y))
    apply Filter.Eventually.of_forall
    intro n
    have hn := ht.trans (hqt n)
    rw [← hscale (q n) (by exact_mod_cast hn)]
    exact compare t (q n) ht (hqt n).le
  · obtain ⟨q,_,hqt,hq⟩ := Real.exists_seq_rat_strictMono_tendsto t
    apply le_of_tendsto (hq.mul_const (G x y))
    filter_upwards [hq.eventually (eventually_gt_nhds ht)] with n hn
    rw [← hscale (q n) (by exact_mod_cast hn)]
    exact compare (q n) t hn (hqt n).le


/-- The finite convolution estimates needed to pass to the
homogeneous profile. Lengths are actual dimensions, including zero. -/
structure ConvolutionGridLaws (F : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ a b, 0 ≤ F a b
  upper : ∀ a b, F a b ≤ (a : ℝ)+b
  monotone : ∀ a b c d, a ≤ c → b ≤ d → F a b ≤ F c d
  replicate : ∀ k a b : ℕ, (k : ℝ)*F a b ≤ F (k*a) (k*b)

theorem ConvolutionGridLaws.power_tendsto {F : ℕ → ℕ → ℝ} (hF : ConvolutionGridLaws F)
    (x y q : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : 0 ≤ q) :
    Filter.Tendsto (fun n : ℕ => (scaledConvolutionSample F x y n)^q) Filter.atTop
      (nhds ((scaledConvolutionProfile F x y)^q)) :=
  (scaledConvolution_tendsto F hF.nonneg hF.upper hF.monotone hF.replicate x y hx hy).rpow_const
    (Or.inr hq)

theorem scaledFloor_eventually_pos (x : ℝ) (hx : 0 < x) :
    ∀ᶠ n : ℕ in Filter.atTop, 0 < ⌊(n : ℝ)*x⌋₊ := by
  filter_upwards [(scaled_floor_tendsto x hx.le).eventually (eventually_gt_nhds hx)]
    with n hn
  have hh := (div_pos_iff.mp hn).resolve_right (fun h => not_lt_of_ge (Nat.cast_nonneg n) h.2)
  exact_mod_cast hh.1

/-- The finite tripling estimate passes to real lengths. Flooring
the enlarged target leaves room for the tripled rounded source. -/
theorem scaledConvolutionProfile_tripling {F G : ℕ → ℕ → ℝ}
    (hF : ConvolutionGridLaws F) (hG : ConvolutionGridLaws G)
    (q : ℝ) (hq : 0 ≤ q)
    (htrip : ∀ a b : ℕ, 0 < a → 0 < b →
      2*(F a b)^q+(G a b)^q ≤ (F a (3*b+a))^q)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    2*(scaledConvolutionProfile F x y)^q+(scaledConvolutionProfile G x y)^q ≤
      (scaledConvolutionProfile F x (3*y+x))^q := by
  apply le_of_tendsto_of_tendsto_of_frequently
    (((hF.power_tendsto x y q hx.le hy.le hq).const_mul 2).add
      (hG.power_tendsto x y q hx.le hy.le hq))
    (hF.power_tendsto x (3*y+x) q hx.le (by positivity) hq)
  apply Filter.Eventually.frequently
  filter_upwards [scaledFloor_eventually_pos x hx, scaledFloor_eventually_pos y hy]
    with n ha hb
  let a := ⌊(n : ℝ)*x⌋₊
  let b := ⌊(n : ℝ)*y⌋₊
  let c := ⌊(n : ℝ)*(3*y+x)⌋₊
  have hc : 3*b+a ≤ c := by
    apply Nat.le_floor
    push_cast
    have hn : 0 ≤ (n : ℝ) := by positivity
    have ha' : (a : ℝ) ≤ (n : ℝ)*x := Nat.floor_le (mul_nonneg hn hx.le)
    have hb' : (b : ℝ) ≤ (n : ℝ)*y := Nat.floor_le (mul_nonneg hn hy.le)
    linarith only [ha',hb']
  have h := (htrip a b ha hb).trans
    (Real.rpow_le_rpow (hF.nonneg _ _) (hF.monotone a _ a c le_rfl hc) hq)
  change 2*(F a b/(n : ℝ))^q+(G a b/(n : ℝ))^q ≤ (F a c/(n : ℝ))^q
  rw [Real.div_rpow (hF.nonneg _ _) (by positivity),
    Real.div_rpow (hG.nonneg _ _) (by positivity),Real.div_rpow (hF.nonneg _ _) (by positivity)]
  rw [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right h (Real.rpow_nonneg (by positivity) _)

/-- Adjacent midpoint inequalities give the midpoint inequality
for any pair of positive integer endpoints with an integer midpoint. -/
theorem discrete_midpoint_of_adjacent (H : ℕ → ℝ)
    (h : ∀ n : ℕ, 0 < n → H n+H (n+2) ≤ 2*H (n+1))
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hm : a+b = 2*c) :
    H a+H b ≤ 2*H c := by
  let Δ (j : ℕ) := H (j+2)-H (j+1)
  have hd : Antitone Δ := by
    apply antitone_nat_of_succ_le
    intro j
    have hh := h (j+1) (by omega)
    dsimp only [Δ]
    linarith only [hh]
  have step (u v k : ℕ) (hu : 0 < u) (huv : u ≤ v) :
      H (v+k)-H v ≤ H (u+k)-H u := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := hd (show u+k-1 ≤ v+k-1 by omega)
      have eu : u+k-1+1 = u+k := by omega
      have ev : v+k-1+1 = v+k := by omega
      have eu' : u+k-1+2 = u+(k+1) := by omega
      have ev' : v+k-1+2 = v+(k+1) := by omega
      dsimp only [Δ] at hs
      rw [eu',ev',eu,ev] at hs
      linarith only [hs,ih]
  rcases le_total a b with hab | hba
  · have hu : a ≤ c := by omega
    have h₁ : a+(c-a) = c := by omega
    have h₂ : c+(c-a) = b := by omega
    have hh := step a c (c-a) ha hu
    rw [h₁,h₂] at hh
    linarith only [hh]
  · have hu : b ≤ c := by omega
    have h₁ : b+(c-b) = c := by omega
    have h₂ : c+(c-b) = a := by omega
    have hh := step b c (c-b) hb hu
    rw [h₁,h₂] at hh
    linarith only [hh]

/-- Doubling the scale aligns rounded endpoint lengths on an even
grid. Replication recovers their values, and the integer midpoint
stays below the rounded real midpoint. -/
theorem scaledConvolutionProfile_midpoint {F : ℕ → ℕ → ℝ}
    (hF : ConvolutionGridLaws F) (q : ℝ) (hq : 0 ≤ q)
    (hmid : ∀ a b : ℕ, 0 < a → 0 < b →
      (F a b)^q+(F a (b+2))^q ≤ 2*(F a (b+1))^q)
    (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (scaledConvolutionProfile F x y)^q+(scaledConvolutionProfile F x z)^q ≤
      2*(scaledConvolutionProfile F x ((y+z)/2))^q := by
  have hsub : Filter.Tendsto (fun n : ℕ => 2*n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) Filter.tendsto_id
  apply le_of_tendsto_of_tendsto_of_frequently
    ((hF.power_tendsto x y q hx.le hy.le hq).add (hF.power_tendsto x z q hx.le hz.le hq))
    (((hF.power_tendsto x ((y+z)/2) q hx.le (by positivity) hq).comp hsub).const_mul 2)
  apply Filter.Eventually.frequently
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ), scaledFloor_eventually_pos x hx,
    scaledFloor_eventually_pos y hy,scaledFloor_eventually_pos z hz] with n hn ha hb hc
  let a := ⌊(n : ℝ)*x⌋₊
  let b := ⌊(n : ℝ)*y⌋₊
  let c := ⌊(n : ℝ)*z⌋₊
  let A := ⌊((2*n : ℕ) : ℝ)*x⌋₊
  let B := ⌊((2*n : ℕ) : ℝ)*((y+z)/2)⌋₊
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have h2N : 0 < ((2*n : ℕ) : ℝ) := by positivity
  have hA : 2*a ≤ A := by
    apply Nat.le_floor
    push_cast
    linarith only [Nat.floor_le (mul_nonneg hN.le hx.le)]
  have hB : b+c ≤ B := by
    apply Nat.le_floor
    push_cast
    linarith only [Nat.floor_le (mul_nonneg hN.le hy.le),Nat.floor_le (mul_nonneg hN.le hz.le)]
  have hApos : 0 < A := (show 0 < 2*a by omega).trans_le hA
  have hlow (j : ℕ) : (F a j/(n : ℝ))^q ≤ (F A (2*j)/((2*n : ℕ) : ℝ))^q := by
    apply Real.rpow_le_rpow (div_nonneg (hF.nonneg _ _) hN.le) _ hq
    calc
      _ = (2*F a j)/((2*n : ℕ) : ℝ) := by push_cast; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right
        ((hF.replicate 2 a j).trans (hF.monotone _ _ _ _ hA le_rfl)) h2N.le
  have hi := discrete_midpoint_of_adjacent (fun j => (F A j)^q) (fun j hj => hmid A j hApos hj)
    (2*b) (2*c) (b+c) (by omega) (by omega) (by omega)
  have hi' := hi.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (hF.nonneg _ _) (hF.monotone A _ A _ le_rfl hB) hq) (by norm_num))
  change (F a b/(n : ℝ))^q+(F a c/(n : ℝ))^q ≤
    2*(F A B/((2*n : ℕ) : ℝ))^q
  refine (add_le_add (hlow b) (hlow c)).trans ?_
  simp only [Real.div_rpow (hF.nonneg _ _) h2N.le, ← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hi' (Real.rpow_nonneg h2N.le _)

theorem finiteConvolutionTensor_restrict_lengths {K : Type} [CommSemiring K]
    {r s u v : ℕ} (hr : r ≤ u) (hs : s ≤ v) :
    FiniteTensorRestriction (finiteConvolutionTensor K u v)
      (finiteConvolutionTensor K r s) := by
  change FiniteTensorRestriction (finiteConvolutionTensor K u v) (fun (x : Fin (r+1)) (y : Fin (s+1)) (z : Fin (r+s+1)) => if x.val+y.val = z.val then 1 else 0)
  simpa [finiteConvolutionTensor] using
    (finiteTensor_restrict_reindex_scale (finiteConvolutionTensor K u v)
      (Fin.castLE (Nat.succ_le_succ hr)) (Fin.castLE (Nat.succ_le_succ hs))
      (Fin.castLE (Nat.succ_le_succ (Nat.add_le_add hr hs)))
      (fun _ => 1) (fun _ => 1) (fun _ => 1))

/-- Extend the character's convolution values to lengths with an empty input. -/
noncomputable def convolutionCharacterGrid {K : Type} [Field K]
    (χ : FiniteTensorCharacter K) : ℕ → ℕ → ℝ
  | r+1, s+1 => χ.value (finiteConvolutionTensor K r s)
  | _, _ => 0

theorem convolutionCharacterGrid_nonneg {K : Type} [Field K]
    (χ : FiniteTensorCharacter K) (a b : ℕ) :
    0 ≤ convolutionCharacterGrid χ a b := by
  cases a <;> cases b <;> simp [convolutionCharacterGrid, χ.nonneg]

theorem convolutionCharacterGrid_mono {K : Type} [Field K]
    (χ : FiniteTensorCharacter K) {a b c d : ℕ} (ha : a ≤ c) (hb : b ≤ d) :
    convolutionCharacterGrid χ a b ≤ convolutionCharacterGrid χ c d := by
  cases a with
  | zero => exact convolutionCharacterGrid_nonneg χ c d
  | succ a =>
    cases b with
    | zero => exact convolutionCharacterGrid_nonneg χ c d
    | succ b =>
      cases c with
      | zero => omega
      | succ c =>
        cases d with
        | zero => omega
        | succ d =>
          exact χ.monotone (finiteConvolutionTensor_restrict_lengths
            (Nat.le_of_succ_le_succ ha) (Nat.le_of_succ_le_succ hb))

theorem convolutionCharacterGrid_replicate {K : Type} [Field K] [CharZero K]
    (χ : FiniteTensorCharacter K)
    (roots : ∀ m : ℕ, 0 < m → ∃ α : Fin m → K, Function.Injective α ∧ ∀ i, α i^m = 1)
    (m a b : ℕ) :
    (m : ℝ) * convolutionCharacterGrid χ a b ≤ convolutionCharacterGrid χ (m*a) (m*b) := by
  by_cases hm : m = 0
  · subst m
    simp [convolutionCharacterGrid]
  cases a with
  | zero => simp [convolutionCharacterGrid]
  | succ a =>
    cases b with
    | zero => simp [convolutionCharacterGrid]
    | succ b =>
      have hm' := Nat.pos_of_ne_zero hm
      obtain ⟨α,hα,hroot⟩ := roots m hm'
      have ha : (m*(a+1)-1)+1 = m*(a+1) :=
        Nat.sub_add_cancel (Nat.mul_pos hm' (Nat.succ_pos a))
      have hb : (m*(b+1)-1)+1 = m*(b+1) :=
        Nat.sub_add_cancel (Nat.mul_pos hm' (Nat.succ_pos b))
      rw [← ha, ← hb]
      exact convolutionReplication_character χ m a b hm' α hα hroot

theorem convolutionCharacter_upper {K : Type} [Field K] [CharZero K]
    (χ : FiniteTensorCharacter K) (hunit : χ.value (fun _ _ _ : Unit => (1 : K)) = 1)
    (r s : ℕ) :
    χ.value (finiteConvolutionTensor K r s) ≤ (r : ℝ)+s+1 := by
  let T := fun _ _ _ : Unit => (1 : K)
  have hd : (r+1)+(s+1)-1 = r+s+1 := by omega
  obtain ⟨X,Y,Z,h⟩ := convolutionTensor_rank_upper_field K (r+1) (s+1)
  have hR : FiniteTensorRestriction (finiteTensorCopies (L := Fin ((r+1)+(s+1)-1)) T)
      (fun (i : Fin (r+1)) (j : Fin (s+1)) (k : Fin ((r+1)+(s+1)-1)) =>
        if i.val+j.val = k.val then (1 : K) else 0) := by
    refine ⟨fun t i => X t.1 i, fun t j => Y t.1 j, fun t k => Z t.1 k, ?_⟩
    intro i j k
    dsimp only
    rw [← h i j k]
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, finiteTensorCopies, T]
    apply Finset.sum_congr rfl
    intro x _
    rw [Fintype.sum_eq_single x]
    · rw [Fintype.sum_eq_single x]
      · simp [mul_comm, mul_left_comm]
      · intro z hz
        simp [Ne.symm hz]
    · intro y hy
      simp [Ne.symm hy]
  have hle := χ.monotone hR
  rw [χ.copies,Fintype.card_fin,show χ.value T = 1 from hunit,mul_one] at hle
  rw [hd] at hle
  push_cast at hle
  exact hle

theorem convolutionCharacterGrid_laws {K : Type} [Field K] [CharZero K]
    (χ : FiniteTensorCharacter K)
    (roots : ∀ m : ℕ, 0 < m → ∃ α : Fin m → K, Function.Injective α ∧ ∀ i, α i^m = 1)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : K)) = 1) :
    ConvolutionGridLaws (convolutionCharacterGrid χ) where
  nonneg := convolutionCharacterGrid_nonneg χ
  monotone := fun _ _ _ _ => convolutionCharacterGrid_mono χ
  replicate := convolutionCharacterGrid_replicate χ roots
  upper a b := by
    cases a with
    | zero => simp [convolutionCharacterGrid]
    | succ a =>
      cases b with
      | zero => simp [convolutionCharacterGrid, add_nonneg]
      | succ b =>
        simp only [convolutionCharacterGrid, Nat.cast_succ]
        linarith [convolutionCharacter_upper χ hunit a b]

theorem convolutionCharacterGrid_laws_complex (χ : FiniteTensorCharacter ℂ)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : ℂ)) = 1) :
    ConvolutionGridLaws (convolutionCharacterGrid χ) := by
  refine convolutionCharacterGrid_laws χ (fun m hm => ?_) hunit
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / m)
  have hp : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
  refine ⟨fun i => ζ ^ i.val, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (hp.pow_inj i.isLt j.isLt hij)
  · intro i
    change (ζ ^ i.val) ^ m = 1
    rw [← pow_mul, Nat.mul_comm, pow_mul, hp.pow_eq_one, one_pow]

theorem convolutionCharacterProfile_midpoint (χ : FiniteTensorCharacter ℂ)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
    (p : ℝ) (hp : 0 < p)
    (hparam : p = Real.log (χ.value (finiteDotTensor ℂ 2))/Real.log 2)
    (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (scaledConvolutionProfile (convolutionCharacterGrid χ) x y)^(1/p) +
      (scaledConvolutionProfile (convolutionCharacterGrid χ) x z)^(1/p) ≤
      2*(scaledConvolutionProfile (convolutionCharacterGrid χ) x ((y+z)/2))^(1/p) := by
  refine scaledConvolutionProfile_midpoint (convolutionCharacterGrid_laws_complex χ hunit)
    (1/p) (by positivity) ?_ x y z hx hy hz
  intro a b ha hb
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      have hr (m : ℕ) (hm : 0 < m) : ∃ ζ : ℂ, IsPrimitiveRoot ζ (2*m) :=
        ⟨_, Complex.isPrimitiveRoot_exp (2*m) (by omega)⟩
      have hsub : b+1-1 = b := by omega
      have hvalue := congrArg (fun n => χ.value (finiteConvolutionTensor ℂ a n)) hsub
      have hmid := convolutionTwoSector_midpoint χ hunit hr a (b+1)
        (Nat.succ_pos b) p hp hparam
      change χ.value (finiteConvolutionTensor ℂ a (b+1+1))^(1/p) +
        χ.value (finiteConvolutionTensor ℂ a (b+1-1))^(1/p) ≤ _ at hmid
      rw [hvalue] at hmid
      simpa only [convolutionCharacterGrid] using (add_comm _ _).le.trans hmid

theorem FiniteTensorRestriction.swapLast {K X Y Z U V W : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z]
    {T : X → Y → Z → K} {S : U → V → W → K}
    (h : FiniteTensorRestriction T S) :
    FiniteTensorRestriction (fun x z y => T x y z) (fun u w v => S u v w) := by
  obtain ⟨A,B,C,h⟩ := h
  refine ⟨A,C,B,?_⟩
  intro u w v
  simp only
  rw [h]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro y _
  ac_rfl

/-- Precomposition by the exchange of the last two legs preserves the character laws. -/
def FiniteTensorCharacter.swapLast {K : Type} [CommSemiring K]
    (χ : FiniteTensorCharacter K) : FiniteTensorCharacter K where
  value T := χ.value (fun x z y => T x y z)
  nonneg T := χ.nonneg (fun x z y => T x y z)
  monotone h := χ.monotone h.swapLast
  copies := by
    intro X Y Z L _ _ _ _ _ T
    have h := χ.copies (L := L) (fun x z y => T x y z)
    convert h using 2
    funext x z y
    simp only [finiteTensorCopies, and_comm]
  directSum T := by
    have h := χ.directSum (fun l x z y => T l x y z)
    convert h using 2
    funext x z y
    by_cases hy : x.2 = y.1 <;> by_cases hz : y.1 = z.1 <;>
      simp_all [eq_comm]
  tensor T S := χ.tensor (fun x z y => T x y z) (fun u w v => S u v w)
  wordProduct n T := χ.wordProduct n (fun i x z y => T i x y z)
  power T n := χ.power (fun x z y => T x y z) n

theorem convolutionCharacterProfile_tripling (χ : FiniteTensorCharacter ℂ)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
    (p : ℝ) (hp : 0 < p)
    (hparam : p = Real.log (χ.value (finiteDotTensor ℂ 2))/Real.log 2)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    2*(scaledConvolutionProfile (convolutionCharacterGrid χ) x y)^(1/p) +
      (scaledConvolutionProfile (convolutionCharacterGrid χ.swapLast) x y)^(1/p) ≤
      (scaledConvolutionProfile (convolutionCharacterGrid χ) x (3*y+x))^(1/p) := by
  refine scaledConvolutionProfile_tripling (convolutionCharacterGrid_laws_complex χ hunit)
    (convolutionCharacterGrid_laws_complex χ.swapLast hunit) (1/p) (by positivity)
    ?_ x y hx hy
  intro a b ha hb
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      have hr (m : ℕ) (hm : 0 < m) : ∃ ζ : ℂ, IsPrimitiveRoot ζ (2*m) :=
        ⟨_, Complex.isPrimitiveRoot_exp (2*m) (by omega)⟩
      have htrip := convolutionThreeSector_tripling χ hunit hr a b p hp hparam
      have hmono : convolutionCharacterGrid χ (a+1) ((3*b+a+2)+1) ≤
          convolutionCharacterGrid χ (a+1) (3*(b+1)+(a+1)) :=
        convolutionCharacterGrid_mono χ le_rfl (by omega)
      exact htrip.trans (Real.rpow_le_rpow
        (convolutionCharacterGrid_nonneg χ (a+1) ((3*b+a+2)+1)) hmono (by positivity))

theorem scaledConvolutionProfile_pos {F : ℕ → ℕ → ℝ}
    (hF : ConvolutionGridLaws F) (h₁ : 0 < F 1 1)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < scaledConvolutionProfile F x y := by
  have hb : BddAbove (Set.range (scaledConvolutionSample F x y)) := by
    refine ⟨x+y, ?_⟩
    rintro _ ⟨n,rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa [scaledConvolutionSample] using add_nonneg hx.le hy.le
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    apply (div_le_iff₀ hn').2
    apply (hF.upper _ _).trans
    linarith only [Nat.floor_le (mul_nonneg hn'.le hx.le),
      Nat.floor_le (mul_nonneg hn'.le hy.le)]
  have he : ∀ᶠ n : ℕ in Filter.atTop,
      0 < n ∧ 0 < ⌊(n : ℝ)*x⌋₊ ∧ 0 < ⌊(n : ℝ)*y⌋₊ :=
    (Filter.eventually_gt_atTop 0).and
      ((scaledFloor_eventually_pos x hx).and (scaledFloor_eventually_pos y hy))
  obtain ⟨n,hn,ha,hb'⟩ := he.exists
  exact (div_pos (h₁.trans_le (hF.monotone _ _ _ _ ha hb')) (by exact_mod_cast hn)).trans_le
    (le_csSup hb ⟨n,rfl⟩)

theorem convolutionCharacterGrid_one {K : Type} [Field K]
    (χ : FiniteTensorCharacter K) (hunit : χ.value (fun _ _ _ : Unit => (1 : K)) = 1) :
    convolutionCharacterGrid χ 1 1 = 1 := by
  let e := Equiv.ofUnique (Fin 1) Unit
  have h := χ.reindex (fun _ _ _ : Unit => (1 : K)) e e e
  have he : finiteConvolutionTensor K 0 0 = fun _ _ _ => 1 := by
    funext x y z
    change (if x.val+y.val = z.val then (1 : K) else 0) = 1
    have hx := x.isLt
    have hy := y.isLt
    have hz := z.isLt
    rw [if_pos (by omega)]
  change χ.value (finiteConvolutionTensor K 0 0) = 1
  rw [he]
  exact h.trans hunit

noncomputable def convolutionCharacterPoweredProfile (χ : FiniteTensorCharacter ℂ)
    (p x : ℝ) : ℝ :=
  (scaledConvolutionProfile (convolutionCharacterGrid χ) 1 x)^(1/p)

theorem convolutionCharacterProfile_affine (χ : FiniteTensorCharacter ℂ)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
    (p : ℝ) (hp : 0 < p)
    (hparam : p = Real.log (χ.value (finiteDotTensor ℂ 2))/Real.log 2) :
    let F := convolutionCharacterPoweredProfile χ p
    let G := convolutionCharacterPoweredProfile χ.swapLast p
    ∃ L c d : ℝ, 0 < L ∧ 0 ≤ c ∧ 0 ≤ d ∧ c+d ≤ 1 ∧
      (∀ x > 0, F x ≤ L*(x+c)) ∧ (∀ x > 0, G x ≤ L*(x+d)) ∧
      (∀ x y, 0 < x → x ≤ y → F x+L*(y-x) ≤ F y) ∧
      (∀ x y, 0 < x → x ≤ y → G x+L*(y-x) ≤ G y) := by
  have hdot : χ.swapLast.value (finiteDotTensor ℂ 2) = χ.value (finiteDotTensor ℂ 2) := by
    change χ.value (fun x z y => finiteDotTensor ℂ 2 x y z) = _
    congr 1
    funext x y z
    simp only [finiteDotTensor, eq_comm]
  have hparam' : p = Real.log (χ.swapLast.value (finiteDotTensor ℂ 2))/Real.log 2 :=
    by rw [hdot]; exact hparam
  have hpos (C : FiniteTensorCharacter ℂ)
      (hu : C.value (fun _ _ _ : Unit => (1 : ℂ)) = 1) (x : ℝ) (hx : 0 < x) :
      0 < scaledConvolutionProfile (convolutionCharacterGrid C) 1 x :=
    scaledConvolutionProfile_pos (convolutionCharacterGrid_laws_complex C hu)
      (by rw [convolutionCharacterGrid_one C hu]; exact one_pos) one_pos hx
  have hmono (C : FiniteTensorCharacter ℂ)
      (hu : C.value (fun _ _ _ : Unit => (1 : ℂ)) = 1) :
      MonotoneOn (convolutionCharacterPoweredProfile C p) (Set.Ioi 0) := by
    intro x hx y _ hxy
    have h := convolutionCharacterGrid_laws_complex C hu
    exact Real.rpow_le_rpow (hpos C hu x hx).le
      (scaledConvolutionProfile_mono _ h.nonneg h.upper h.monotone h.replicate
        zero_le_one hx.le le_rfl hxy) (by positivity)
  have hconc (C : FiniteTensorCharacter ℂ)
      (hu : C.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
      (he : p = Real.log (C.value (finiteDotTensor ℂ 2))/Real.log 2) :
      ConcaveOn ℝ (Set.Ioi 0) (convolutionCharacterPoweredProfile C p) := by
    apply rectangular_concave_of_midpoint _ (hmono C hu)
    intro x y hx hy
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    rw [mul_comm]
    exact convolutionCharacterProfile_midpoint C hu p hp he 1 x y one_pos hx hy
  apply rectangular_concave_profiles_affine _ _
    (hconc χ hunit hparam) (hconc χ.swapLast hunit hparam')
    (hmono χ hunit) (hmono χ.swapLast hunit)
    (fun x hx => Real.rpow_pos_of_pos (hpos χ hunit x hx) _)
    (fun x hx => Real.rpow_pos_of_pos (hpos χ.swapLast hunit x hx) _)
  · intro x hx
    exact convolutionCharacterProfile_tripling χ hunit p hp hparam 1 x one_pos hx
  · intro x hx
    have hgrid : convolutionCharacterGrid χ.swapLast.swapLast = convolutionCharacterGrid χ := by
      funext a b
      cases a <;> cases b <;> rfl
    have h := convolutionCharacterProfile_tripling χ.swapLast hunit p hp hparam' 1 x one_pos hx
    rw [hgrid, add_comm] at h
    exact h

theorem FiniteTensorRestriction.swapFirst {K X Y Z U V W : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z]
    {T : X → Y → Z → K} {S : U → V → W → K}
    (h : FiniteTensorRestriction T S) :
    FiniteTensorRestriction (fun y x z => T x y z) (fun v u w => S u v w) := by
  obtain ⟨A,B,C,h⟩ := h
  refine ⟨B,A,C,?_⟩
  intro v u w
  simp only
  rw [h, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro z _
  ac_rfl

def FiniteTensorCharacter.swapFirst {K : Type} [CommSemiring K]
    (χ : FiniteTensorCharacter K) : FiniteTensorCharacter K where
  value T := χ.value (fun y x z => T x y z)
  nonneg T := χ.nonneg (fun y x z => T x y z)
  monotone h := χ.monotone h.swapFirst
  copies := by
    intro X Y Z L _ _ _ _ _ T
    have h := χ.copies (L := L) (fun y x z => T x y z)
    convert h using 2
    funext y x z
    simp only [finiteTensorCopies]
    by_cases hxy : x.1 = y.1 <;> simp_all [eq_comm]
  directSum := by
    intro X Y Z L _ _ _ _ _ T
    let D (y : Y × L) (x : L × X) (z : L × Z) :=
      if y.2 = x.1 ∧ x.1 = z.1 then T x.1 x.2 y.1 z.2 else 0
    have h := χ.directSum (L := L) (fun l y x z => T l x y z)
    have hre := χ.reindex D (Equiv.prodComm L Y) (Equiv.prodComm X L) (Equiv.refl (L × Z))
    convert hre.trans h using 2
    funext y x z
    change (if x.2 = y.1 ∧ y.1 = z.1 then T y.1 x.1 y.2 z.2 else 0) =
      (if y.1 = x.2 ∧ x.2 = z.1 then T x.2 x.1 y.2 z.2 else 0)
    by_cases hxy : x.2 = y.1
    · simp [hxy]
    · simp [hxy, Ne.symm hxy]
  tensor T S := χ.tensor (fun y x z => T x y z) (fun v u w => S u v w)
  wordProduct n T := χ.wordProduct n (fun i y x z => T i x y z)
  power T n := χ.power (fun y x z => T x y z) n

theorem convolutionCharacterGrid_swapFirst (χ : FiniteTensorCharacter ℂ) (a b : ℕ) :
    convolutionCharacterGrid χ.swapFirst a b = convolutionCharacterGrid χ b a := by
  cases a with
  | zero => cases b <;> rfl
  | succ a =>
    cases b with
    | zero => rfl
    | succ b =>
      change χ.value (fun y x z => finiteConvolutionTensor ℂ a b x y z) = _
      change _ = χ.value (finiteConvolutionTensor ℂ b a)
      have h := χ.reindex (finiteConvolutionTensor ℂ b a) (Equiv.refl (Fin (b+1)))
        (Equiv.refl (Fin (a+1))) (finCongr (by omega : a+b+1 = b+a+1))
      convert h using 2
      funext y x z
      simp [finiteConvolutionTensor, add_comm]

theorem convolutionCharacterProfile_swapFirst (χ : FiniteTensorCharacter ℂ) (x y : ℝ) :
    scaledConvolutionProfile (convolutionCharacterGrid χ.swapFirst) x y =
      scaledConvolutionProfile (convolutionCharacterGrid χ) y x := by
  unfold scaledConvolutionProfile
  congr 2
  funext n
  simp only [scaledConvolutionSample, convolutionCharacterGrid_swapFirst]

theorem convolutionCharacterProfile_ray (χ : FiniteTensorCharacter ℂ)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
    (p : ℝ) (hp : 0 < p) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    scaledConvolutionProfile (convolutionCharacterGrid χ) r s =
      r*(convolutionCharacterPoweredProfile χ p (s/r))^p := by
  have h := convolutionCharacterGrid_laws_complex χ hunit
  have hscale := scaledConvolutionProfile_real_scale _ h.nonneg h.upper h.monotone
    h.replicate 1 (s/r) zero_le_one (div_nonneg hs.le hr.le) r hr
  rw [mul_one, show r*(s/r) = s by field_simp] at hscale
  have hpos := scaledConvolutionProfile_pos h
    (by rw [convolutionCharacterGrid_one χ hunit]; exact one_pos) one_pos (div_pos hs hr)
  rw [convolutionCharacterPoweredProfile, ← Real.rpow_mul hpos.le, one_div_mul_cancel hp.ne',
    Real.rpow_one]
  exact hscale

theorem convolutionCharacterProfile_ratio_of_bounds (χ : FiniteTensorCharacter ℂ)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
    (p q c d L M : ℝ) (hp : 0 < p) (hq : 0 < q) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hup : ∀ x > 0, convolutionCharacterPoweredProfile χ p x ≤ L*(x+c))
    (hup' : ∀ x > 0, convolutionCharacterPoweredProfile χ.swapFirst q x ≤ M*(x+d))
    (hinc : ∀ x y, 0 < x → x ≤ y → convolutionCharacterPoweredProfile χ p x+L*(y-x) ≤
      convolutionCharacterPoweredProfile χ p y)
    (hinc' : ∀ x y, 0 < x → x ≤ y → convolutionCharacterPoweredProfile χ.swapFirst q x+M*(y-x) ≤
      convolutionCharacterPoweredProfile χ.swapFirst q y) :
    ∀ t > 0, p/(1+c*t) + q*t/(t+d) ≤ 1 := by
  have hpos (C : FiniteTensorCharacter ℂ)
      (hu : C.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
      (e x : ℝ) (hx : 0 < x) : 0 < convolutionCharacterPoweredProfile C e x :=
    Real.rpow_pos_of_pos (scaledConvolutionProfile_pos (convolutionCharacterGrid_laws_complex C hu)
      (by rw [convolutionCharacterGrid_one C hu]; exact one_pos) one_pos hx) _
  apply rectangular_ratio_of_affine_profiles (scaledConvolutionProfile (convolutionCharacterGrid χ))
    (convolutionCharacterPoweredProfile χ p) (convolutionCharacterPoweredProfile χ.swapFirst q)
    p q c d L M hp.le hq.le hc hd (hpos χ hunit p) (hpos χ.swapFirst hunit q)
    hup hup' hinc hinc' (convolutionCharacterProfile_ray χ hunit p hp)
  intro r s hr hs
  rw [← convolutionCharacterProfile_swapFirst χ s r]
  exact convolutionCharacterProfile_ray χ.swapFirst hunit q hq s r hs hr



theorem convolutionCharacter_selector_bounds (χ : FiniteTensorCharacter ℂ)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
    (p q r : ℝ) (hp : p ∈ Set.Ioc 0 1) (hq : q ∈ Set.Ioc 0 1) (hr : r ∈ Set.Ioc 0 1)
    (hP : p = Real.log (χ.value (finiteDotTensor ℂ 2))/Real.log 2)
    (hQ : q = Real.log (χ.swapFirst.value (finiteDotTensor ℂ 2))/Real.log 2)
    (hR : r = Real.log (χ.swapLast.swapFirst.value (finiteDotTensor ℂ 2))/Real.log 2) :
    11*p+(11/10)*q+r ≤ 121/10 ∧ 10*p+q+(9/10)*r ≤ 11 := by
  obtain ⟨L,ab,ac,_,hab,hac,hA,huAB,huAC,hiAB,hiAC⟩ :=
    convolutionCharacterProfile_affine χ hunit p hp.1 hP
  obtain ⟨M,ba,bc,_,hba,hbc,hB,huBA,huBC,hiBA,hiBC⟩ :=
    convolutionCharacterProfile_affine χ.swapFirst hunit q hq.1 hQ
  obtain ⟨N,ca,cb,_,hca,hcb,hC,huCA,huCB,hiCA,hiCB⟩ :=
    convolutionCharacterProfile_affine χ.swapLast.swapFirst hunit r hr.1 hR
  have braid :
      convolutionCharacterPoweredProfile χ.swapFirst.swapLast.swapFirst r =
        convolutionCharacterPoweredProfile χ.swapLast.swapFirst.swapLast r := rfl
  apply apsp_selector_parameter_bounds p q r ab ac ba bc ca cb
    ⟨hp.1.le,hp.2⟩ ⟨hq.1.le,hq.2⟩ ⟨hr.1.le,hr.2⟩
    hab hac hba hbc hca hcb hA hB hC
  · exact convolutionCharacterProfile_ratio_of_bounds χ hunit p q ab ba L M hp.1 hq.1
      hab hba huAB huBA hiAB hiBA
  · exact convolutionCharacterProfile_ratio_of_bounds χ.swapLast hunit p r ac ca L N hp.1 hr.1
      hac hca huAC huCA hiAC hiCA
  · refine convolutionCharacterProfile_ratio_of_bounds χ.swapFirst.swapLast hunit
      q r bc cb M N hq.1 hr.1 hbc hcb huBC ?_ hiBC ?_
    · simpa only [braid] using huCB
    · simpa only [braid] using hiCB

theorem convolutionCharacter_selector_bounds_nonneg (χ : FiniteTensorCharacter ℂ)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
    (p q r : ℝ) (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1)
    (hP : p = Real.log (χ.value (finiteDotTensor ℂ 2))/Real.log 2)
    (hQ : q = Real.log (χ.swapFirst.value (finiteDotTensor ℂ 2))/Real.log 2)
    (hR : r = Real.log (χ.swapLast.swapFirst.value (finiteDotTensor ℂ 2))/Real.log 2) :
    11*p+(11/10)*q+r ≤ 121/10 ∧ 10*p+q+(9/10)*r ≤ 11 := by
  rcases eq_or_lt_of_le hp.1 with hp₀ | hpPos
  · constructor <;> linarith only [hp₀, hq.2, hr.2]
  rcases eq_or_lt_of_le hq.1 with hq₀ | hqPos
  · constructor <;> linarith only [hq₀, hp.2, hr.2]
  rcases eq_or_lt_of_le hr.1 with hr₀ | hrPos
  · constructor <;> linarith only [hr₀, hp.2, hq.2]
  exact convolutionCharacter_selector_bounds χ hunit p q r
    ⟨hpPos,hp.2⟩ ⟨hqPos,hq.2⟩ ⟨hrPos,hr.2⟩ hP hQ hR

theorem FiniteTensorCharacter.dotParameter_mem_Icc {K : Type} [Field K]
    (χ : FiniteTensorCharacter K) (hunit : χ.value (fun _ _ _ : Unit => (1 : K)) = 1) :
    Real.log (χ.value (finiteDotTensor K 2))/Real.log 2 ∈ Set.Icc (0 : ℝ) 1 := by
  let T := fun _ _ _ : Unit => (1 : K)
  have hlo : 1 ≤ χ.value (finiteDotTensor K 2) := by
    have h := χ.monotone (finiteTensor_restrict_reindex_scale (finiteDotTensor K 2)
      (id : Unit → Unit) (fun _ : Unit => (0 : Fin 2)) (fun _ : Unit => (0 : Fin 2))
      (fun _ => 1) (fun _ => 1) (fun _ => 1))
    simpa [finiteDotTensor, hunit] using h
  have hhi : χ.value (finiteDotTensor K 2) ≤ 2 := by
    have hR : FiniteTensorRestriction (finiteTensorCopies (L := Fin 2) T) (finiteDotTensor K 2) := by
      refine ⟨fun _ _ => 1, fun y v => if y.1 = v then 1 else 0,
        fun z w => if z.1 = w then 1 else 0, ?_⟩
      intro u v w
      simp only [Fintype.sum_prod_type, Fintype.sum_unique, finiteTensorCopies, T,
        mul_one]
      simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      by_cases hvw : v = w
      · subst w
        simp [finiteDotTensor, eq_comm]
      · have hn (x : Fin 2) : ¬(x = v ∧ x = w) :=
          fun h => hvw (h.1.symm.trans h.2)
        simp [finiteDotTensor, hvw, hn]
    have h := χ.monotone hR
    rw [χ.copies, Fintype.card_fin, show χ.value T = 1 from hunit, mul_one] at h
    exact_mod_cast h
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  exact ⟨div_nonneg (Real.log_nonneg hlo) hlog.le,
    (div_le_iff₀ hlog).2 (by simpa using Real.log_le_log (zero_lt_one.trans_le hlo) hhi)⟩

/-- A matrix multiplication tensor with dimension parameters indexed by
the leg on which the corresponding index is absent. -/
def finiteSelectorTensor (K : Type) [Zero K] [One K] (a b c : ℕ) :
    (Fin b × Fin c) → (Fin a × Fin c) → (Fin a × Fin b) → K :=
  fun x y z => if y.1 = z.1 ∧ x.1 = z.2 ∧ x.2 = y.2 then 1 else 0

theorem FiniteTensorCharacter.selector_value {K : Type} [Field K]
    (χ : FiniteTensorCharacter K) (hunit : χ.value (fun _ _ _ : Unit => (1 : K)) = 1)
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    χ.value (finiteSelectorTensor K a b c) =
      (a : ℝ)^(Real.log (χ.value (finiteDotTensor K 2))/Real.log 2) *
      (b : ℝ)^(Real.log (χ.swapFirst.value (finiteDotTensor K 2))/Real.log 2) *
      (c : ℝ)^(Real.log (χ.swapLast.swapFirst.value (finiteDotTensor K 2))/Real.log 2) := by
  let A := finiteDotTensor K a
  let B (x : Fin b) (y : Unit) (z : Fin b) := finiteDotTensor K b y x z
  let C (x y : Fin c) (z : Unit) := finiteDotTensor K c z x y
  let AB (x : Unit × Fin b) (y : Fin a × Unit) (z : Fin a × Fin b) :=
    A x.1 y.1 z.1 * B x.2 y.2 z.2
  let ABC (x : (Unit × Fin b) × Fin c) (y : (Fin a × Unit) × Fin c)
      (z : (Fin a × Fin b) × Unit) := AB x.1 y.1 z.1 * C x.2 y.2 z.2
  let ex := Equiv.prodCongr (Equiv.punitProd (Fin b)).symm (Equiv.refl (Fin c))
  let ey := Equiv.prodCongr (Equiv.prodPUnit (Fin a)).symm (Equiv.refl (Fin c))
  let ez := (Equiv.prodPUnit (Fin a × Fin b)).symm
  have he := χ.reindex ABC ex ey ez
  have ht : (fun x y z => ABC (ex x) (ey y) (ez z)) = finiteSelectorTensor K a b c := by
    funext x y z
    simp only [ABC,AB,A,B,C,ex,ey,ez,Equiv.prodCongr_apply,
      finiteDotTensor,finiteSelectorTensor]
    split_ifs <;> simp_all
  rw [ht] at he
  calc
    _ = χ.value ABC := he
    _ = (χ.value A * χ.value B) * χ.value C := by
      rw [show χ.value ABC = χ.value AB * χ.value C from χ.tensor AB C,
        show χ.value AB = χ.value A * χ.value B from χ.tensor A B]
    _ = _ := by
      change (χ.value (finiteDotTensor K a) * χ.swapFirst.value (finiteDotTensor K b)) *
        χ.swapLast.swapFirst.value (finiteDotTensor K c) = _
      rw [χ.dot_eq_rpow hunit a ha, χ.swapFirst.dot_eq_rpow hunit b hb,
        χ.swapLast.swapFirst.dot_eq_rpow hunit c hc]

theorem convolutionCharacter_selector_values (χ : FiniteTensorCharacter ℂ)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
    (n : ℕ) (hn : 0 < n) :
    χ.value (finiteSelectorTensor ℂ (n^110) (n^11) (n^10)) ≤ (n : ℝ)^121 ∧
    χ.value (finiteSelectorTensor ℂ (n^100) (n^10) (n^9)) ≤ (n : ℝ)^110 := by
  let p := Real.log (χ.value (finiteDotTensor ℂ 2))/Real.log 2
  let q := Real.log (χ.swapFirst.value (finiteDotTensor ℂ 2))/Real.log 2
  let r := Real.log (χ.swapLast.swapFirst.value (finiteDotTensor ℂ 2))/Real.log 2
  obtain ⟨h₁,h₂⟩ := convolutionCharacter_selector_bounds_nonneg χ hunit p q r
    (χ.dotParameter_mem_Icc hunit) (χ.swapFirst.dotParameter_mem_Icc hunit)
    (χ.swapLast.swapFirst.dotParameter_mem_Icc hunit) rfl rfl rfl
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have h (a b c d : ℕ) (hle : (a : ℝ)*p+(b : ℝ)*q+(c : ℝ)*r ≤ d) :
      χ.value (finiteSelectorTensor ℂ (n^a) (n^b) (n^c)) ≤ (n : ℝ)^d := by
    rw [χ.selector_value hunit _ _ _ (pow_pos hn _) (pow_pos hn _) (pow_pos hn _)]
    change ((n^a : ℕ) : ℝ)^p * ((n^b : ℕ) : ℝ)^q * ((n^c : ℕ) : ℝ)^r ≤ _
    push_cast
    simp only [← Real.rpow_natCast (n : ℝ), ← Real.rpow_mul hn₀.le, ← Real.rpow_add hn₀]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ hle
  exact ⟨h 110 11 10 121 (by norm_num; linarith only [h₁]),
    h 100 10 9 110 (by norm_num; linarith only [h₂])⟩

/-- Rank at most `r` is restriction from `r` copies of the scalar tensor. -/
def FiniteTensorRankLE {K X Y Z : Type} [CommSemiring K]
    (T : X → Y → Z → K) (r : ℕ) : Prop :=
  FiniteTensorRestriction (finiteTensorCopies (L := Fin r) (fun _ _ _ : Unit => (1 : K))) T

set_option maxHeartbeats 800000 in
theorem finiteTensorRankLE_iff {K X Y Z : Type} [CommSemiring K]
    (T : X → Y → Z → K) (r : ℕ) :
    FiniteTensorRankLE T r ↔
      ∃ (A : Fin r → X → K) (B : Fin r → Y → K) (C : Fin r → Z → K),
        ∀ x y z, T x y z = ∑ t, A t x * B t y * C t z := by
  have hsum (A : Fin r → X → K) (B : Fin r → Y → K) (C : Fin r → Z → K) (x y z) :
      (∑ t : Fin r × Unit, ∑ u : Fin r × Unit, ∑ v : Fin r × Unit,
        finiteTensorCopies (fun _ _ _ : Unit => (1 : K)) t u v *
          A t.1 x * B u.1 y * C v.1 z) = ∑ t, A t x * B t y * C t z := by
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, finiteTensorCopies]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_eq_single t]
    · rw [Fintype.sum_eq_single t]
      · simp
      · intro v hv
        simp [Ne.symm hv]
    · intro u hu
      simp [Ne.symm hu]
  constructor
  · rintro ⟨A,B,C,h⟩
    refine ⟨fun t => A (t,()), fun t => B (t,()), fun t => C (t,()),
      ?_⟩
    intro x y z
    have h' := h x y z
    simp only [Fintype.sum_prod_type, Fintype.sum_unique] at h'
    rw [h']
    simpa only [Fintype.sum_prod_type, Fintype.sum_unique] using
      hsum (fun t => A (t,())) (fun t => B (t,())) (fun t => C (t,())) x y z
  · rintro ⟨A,B,C,h⟩
    exact ⟨fun t => A t.1, fun t => B t.1, fun t => C t.1,
      fun x y z => (h x y z).trans (hsum _ _ _ x y z).symm⟩

theorem finiteSelectorTensor_power_rank {K : Type} [CommSemiring K]
    (a b c k r : ℕ)
    (h : FiniteTensorRankLE (fun (x : Fin k → Fin b × Fin c)
      (y : Fin k → Fin a × Fin c) (z : Fin k → Fin a × Fin b) =>
        ∏ i, finiteSelectorTensor K a b c (x i) (y i) (z i)) r) :
    FiniteTensorRankLE (finiteSelectorTensor K (a^k) (b^k) (c^k)) r := by
  classical
  let e (d : ℕ) : Fin (d^k) ≃ (Fin k → Fin d) :=
    Fintype.equivOfCardEq (by simp)
  obtain ⟨A,B,C,hcoeff⟩ := (finiteTensorRankLE_iff _ _).1 h
  refine (finiteTensorRankLE_iff _ _).2
    ⟨fun t x => A t (fun i => (e b x.1 i, e c x.2 i)),
      fun t y => B t (fun i => (e a y.1 i, e c y.2 i)),
      fun t z => C t (fun i => (e a z.1 i, e b z.2 i)), ?_⟩
  intro x y z
  rw [← hcoeff]
  by_cases he : y.1 = z.1 ∧ x.1 = z.2 ∧ x.2 = y.2
  · simp [finiteSelectorTensor, he]
  · have hn : ¬ ∀ i, e a y.1 i = e a z.1 i ∧
        e b x.1 i = e b z.2 i ∧ e c x.2 i = e c y.2 i := by
      intro hall
      exact he ⟨(e a).injective (funext fun i => (hall i).1),
        (e b).injective (funext fun i => (hall i).2.1),
        (e c).injective (funext fun i => (hall i).2.2)⟩
    obtain ⟨i,hi⟩ := not_forall.mp hn
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp [finiteSelectorTensor,he]
    · simp [finiteSelectorTensor,hi]

theorem finiteSelectorTensor_formula {K : Type} [CommSemiring K] (a b c r : ℕ)
    (h : FiniteTensorRankLE (finiteSelectorTensor K a b c) r) :
    ∃ f : RectangularBilinearFormula K (Fin b) (Fin c) (Fin a) (Fin r),
      ∀ i j (p : Fin b × Fin c) (q : Fin c × Fin a),
        (∑ t, f.outputWeight (i,j) t * f.leftWeight t p * f.rightWeight t q) =
          if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then 1 else 0 := by
  obtain ⟨A,B,C,hcoeff⟩ := (finiteTensorRankLE_iff _ _).1 h
  refine ⟨⟨A, fun t (k,j) => B t (j,k), fun (i,j) t => C t (j,i)⟩, ?_⟩
  intro i j p q
  simpa [finiteSelectorTensor, and_comm, and_left_comm, mul_assoc, mul_left_comm, mul_comm]
    using (hcoeff p (q.2,q.1) (j,i)).symm

theorem finiteTensorRankLE_finite {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] (T : X → Y → Z → K) :
    FiniteTensorRankLE T (Fintype.card (X × Y)) := by
  classical
  let e := (Fintype.equivFin (X × Y)).symm
  refine (finiteTensorRankLE_iff _ _).2 ⟨fun t x => if (e t).1 = x then 1 else 0,
    fun t y => if (e t).2 = y then 1 else 0, fun t z => T (e t).1 (e t).2 z, ?_⟩
  intro x y z
  let f (p : X × Y) := (if p.1 = x then 1 else 0) * (if p.2 = y then 1 else 0) * T p.1 p.2 z
  change T x y z = ∑ t, f (e t)
  rw [Equiv.sum_comp e f, Fintype.sum_eq_single (x,y)]
  · simp [f]
  · intro p hp
    rcases p with ⟨u,v⟩
    by_cases hu : u = x
    · have hv : v ≠ y := fun h => hp (Prod.ext hu h)
      simp [f, hv]
    · simp [f, hu]

/-- The minimum number of scalar summands in a finite tensor decomposition. -/
noncomputable def finiteTensorRank {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] (T : X → Y → Z → K) : ℕ := by
  classical
  exact Nat.find ⟨_, finiteTensorRankLE_finite T⟩

theorem finiteTensorRank_spec {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] (T : X → Y → Z → K) :
    FiniteTensorRankLE T (finiteTensorRank T) := by
  classical
  exact Nat.find_spec (H := ⟨_, finiteTensorRankLE_finite T⟩)

theorem finiteTensorRank_min {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] {T : X → Y → Z → K} {r : ℕ} (h : FiniteTensorRankLE T r) :
    finiteTensorRank T ≤ r := by
  classical
  exact Nat.find_min' (H := ⟨_, finiteTensorRankLE_finite T⟩) h

theorem FiniteTensorRankLE.tensor {K X Y Z U V W : Type} [CommSemiring K]
    {T : X → Y → Z → K} {S : U → V → W → K} {r s : ℕ}
    (hT : FiniteTensorRankLE T r) (hS : FiniteTensorRankLE S s) :
    FiniteTensorRankLE (fun (x : X × U) (y : Y × V) (z : Z × W) =>
      T x.1 y.1 z.1 * S x.2 y.2 z.2) (r*s) := by
  classical
  obtain ⟨A,B,C,h⟩ := (finiteTensorRankLE_iff _ _).1 hT
  obtain ⟨D,E,F,h'⟩ := (finiteTensorRankLE_iff _ _).1 hS
  let e : Fin (r*s) ≃ Fin r × Fin s := Fintype.equivOfCardEq (by simp)
  refine (finiteTensorRankLE_iff _ _).2
    ⟨fun t x => A (e t).1 x.1 * D (e t).2 x.2,
      fun t y => B (e t).1 y.1 * E (e t).2 y.2,
      fun t z => C (e t).1 z.1 * F (e t).2 z.2, ?_⟩
  intro x y z
  let f (t : Fin r × Fin s) :=
    (A t.1 x.1 * D t.2 x.2) * (B t.1 y.1 * E t.2 y.2) * (C t.1 z.1 * F t.2 z.2)
  change _ = ∑ t, f (e t)
  rw [h, h', Equiv.sum_comp e f, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  dsimp [f]
  ac_rfl


theorem FiniteTensorRankLE.of_restriction {K X Y Z U V W : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z]
    {T : X → Y → Z → K} {S : U → V → W → K} {r : ℕ}
    (hr : FiniteTensorRankLE T r) (h : FiniteTensorRestriction T S) :
    FiniteTensorRankLE S r := by
  obtain ⟨A,B,C,h⟩ := h
  obtain ⟨D,E,F,hr⟩ := (finiteTensorRankLE_iff _ _).1 hr
  refine (finiteTensorRankLE_iff _ _).2
    ⟨fun t u => ∑ x, D t x * A x u, fun t v => ∑ y, E t y * B y v,
      fun t w => ∑ z, F t z * C z w, ?_⟩
  intro u v w
  simp_rw [h, hr, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Z)) (t := (Finset.univ : Finset (Fin r))),
    Finset.sum_comm (s := (Finset.univ : Finset Y)) (t := (Finset.univ : Finset (Fin r))),
    Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset (Fin r)))]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Z)) (t := (Finset.univ : Finset Y))]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  ac_rfl


def finiteTensorPower {K X Y Z : Type} [CommMonoid K]
    (T : X → Y → Z → K) (n : ℕ) :
    (Fin n → X) → (Fin n → Y) → (Fin n → Z) → K :=
  fun x y z => ∏ i, T (x i) (y i) (z i)

/-- The infimum of the positive-power rank roots. -/
noncomputable def finiteTensorAsymptoticRank {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] (T : X → Y → Z → K) : ℝ :=
  ⨅ n : ℕ, (finiteTensorRank (finiteTensorPower T (n+1)) : ℝ)^(1/(n+1 : ℝ))


theorem finiteTensorAsymptoticRank_nonneg {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] (T : X → Y → Z → K) : 0 ≤ finiteTensorAsymptoticRank T := by
  unfold finiteTensorAsymptoticRank
  exact le_ciInf fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem finiteTensorAsymptoticRank_lt_iff {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] (T : X → Y → Z → K) (R : ℝ) (hR : 0 < R) :
    finiteTensorAsymptoticRank T < R ↔
      ∃ n r : ℕ, 0 < n ∧ FiniteTensorRankLE (finiteTensorPower T n) r ∧ (r : ℝ) < R^n := by
  have hcmp (n r : ℕ) (hn : 0 < n) :
      (r : ℝ)^(1/(n : ℝ)) < R ↔ (r : ℝ) < R^n := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [← Real.rpow_natCast R n,
      ← Real.rpow_lt_rpow_iff (Real.rpow_nonneg (Nat.cast_nonneg r) _) hR.le hn',
      ← Real.rpow_mul (Nat.cast_nonneg r), one_div_mul_cancel hn'.ne', Real.rpow_one]
  constructor
  · intro h
    obtain ⟨_,⟨n,rfl⟩,hn⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) h
    exact ⟨n+1, _, Nat.succ_pos _, finiteTensorRank_spec _,
      (hcmp _ _ (Nat.succ_pos n)).1 (by simpa only [Nat.cast_succ] using hn)⟩
  · rintro ⟨n,r,hn,hr,hbound⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hbd : BddBelow (Set.range (fun m : ℕ =>
        (finiteTensorRank (finiteTensorPower T (m+1)) : ℝ)^(1/(m+1 : ℝ)))) :=
      ⟨0, by rintro _ ⟨m,rfl⟩; positivity⟩
    have hle : (finiteTensorRank (finiteTensorPower T (k+1)) : ℝ) ≤ r :=
      by exact_mod_cast finiteTensorRank_min hr
    calc
      finiteTensorAsymptoticRank T ≤
          (finiteTensorRank (finiteTensorPower T (k+1)) : ℝ)^(1/(k+1 : ℝ)) := ciInf_le hbd k
      _ ≤ (r : ℝ)^(1/(k+1 : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)
      _ < R := by simpa only [Nat.cast_succ] using (hcmp _ _ hn).2 hbound


theorem finiteTensorRank_power_add_le {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (T : X → Y → Z → K) (m n : ℕ) :
    finiteTensorRank (finiteTensorPower T (m+n)) ≤
      finiteTensorRank (finiteTensorPower T m) * finiteTensorRank (finiteTensorPower T n) := by
  let A := finiteTensorPower T m
  let B := finiteTensorPower T n
  let P (x : (Fin m → X) × (Fin n → X)) (y : (Fin m → Y) × (Fin n → Y))
      (z : (Fin m → Z) × (Fin n → Z)) := A x.1 y.1 z.1 * B x.2 y.2 z.2
  let split {V : Type} (f : Fin (m+n) → V) :=
    (fun i : Fin m => f (Fin.castAdd n i), fun j : Fin n => f (Fin.natAdd m j))
  classical
  have hR := finiteTensor_restrict_reindex_scale P split split split
    (fun _ => 1) (fun _ => 1) (fun _ => 1)
  have h : FiniteTensorRestriction P (finiteTensorPower T (m+n)) := by
    convert hR using 1
    funext x y z
    simp only [mul_one, P, A, B, split, finiteTensorPower, Fin.prod_univ_add]
  exact finiteTensorRank_min
    (((finiteTensorRank_spec A).tensor (finiteTensorRank_spec B)).of_restriction h)

theorem finiteTensorRank_pos_of_entry {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] {T : X → Y → Z → K}
    {x : X} {y : Y} {z : Z} (h : T x y z ≠ 0) : 0 < finiteTensorRank T := by
  by_contra! hn
  have he : finiteTensorRank T = 0 := by omega
  have hR := finiteTensorRank_spec T
  rw [he] at hR
  obtain ⟨A,B,C,hcoeff⟩ := (finiteTensorRankLE_iff _ _).1 hR
  exact h (by simpa using hcoeff x y z)

theorem finiteTensorRank_power_pos {K X Y Z : Type} [CommSemiring K] [Nontrivial K]
    [NoZeroDivisors K] [Fintype X] [Fintype Y]
    {T : X → Y → Z → K} {x : X} {y : Y} {z : Z} (h : T x y z ≠ 0) (n : ℕ) :
    0 < finiteTensorRank (finiteTensorPower T n) := by
  apply finiteTensorRank_pos_of_entry (x := fun _ => x) (y := fun _ => y) (z := fun _ => z)
  simpa [finiteTensorPower] using pow_ne_zero n h

theorem finiteTensorRank_log_subadditive {K X Y Z : Type} [CommSemiring K] [Nontrivial K]
    [NoZeroDivisors K] [Fintype X] [Fintype Y] [Fintype Z]
    {T : X → Y → Z → K} {x : X} {y : Y} {z : Z} (h : T x y z ≠ 0) :
    Subadditive (fun n => Real.log (finiteTensorRank (finiteTensorPower T n) : ℝ)) := by
  intro m n
  have hpos (i : ℕ) : 0 < (finiteTensorRank (finiteTensorPower T i) : ℝ) :=
    by exact_mod_cast finiteTensorRank_power_pos h i
  rw [← Real.log_mul (hpos m).ne' (hpos n).ne']
  exact Real.log_le_log (hpos (m+n)) (by exact_mod_cast finiteTensorRank_power_add_le T m n)

theorem finiteTensorRank_root_tendsto {K X Y Z : Type} [CommSemiring K] [Nontrivial K]
    [NoZeroDivisors K] [Fintype X] [Fintype Y] [Fintype Z]
    {T : X → Y → Z → K} {x : X} {y : Y} {z : Z} (h : T x y z ≠ 0) :
    Filter.Tendsto (fun n : ℕ => (finiteTensorRank (finiteTensorPower T n) : ℝ)^(1/(n : ℝ)))
      Filter.atTop (nhds (finiteTensorAsymptoticRank T)) := by
  let u (n : ℕ) := Real.log (finiteTensorRank (finiteTensorPower T n) : ℝ)
  have hs : Subadditive u := finiteTensorRank_log_subadditive h
  have hb : BddBelow (Set.range fun n => u n / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n,rfl⟩
    apply div_nonneg (Real.log_nonneg _) (Nat.cast_nonneg _)
    exact_mod_cast finiteTensorRank_power_pos h n
  have he (n : ℕ) : Real.exp (u n / n) =
      (finiteTensorRank (finiteTensorPower T n) : ℝ)^(1/(n : ℝ)) := by
    have hp : 0 < (finiteTensorRank (finiteTensorPower T n) : ℝ) := by
      exact_mod_cast finiteTensorRank_power_pos h n
    rw [Real.rpow_def_of_pos hp, div_eq_mul_inv, one_div, mul_comm]
  have ht := ((Real.continuous_exp.tendsto _).comp (hs.tendsto_lim hb)).congr
    (fun n => he n)
  have heq : Real.exp hs.lim = finiteTensorAsymptoticRank T := by
    apply le_antisymm
    · apply le_ciInf
      intro n
      rw [← Nat.cast_succ, ← he]
      exact Real.exp_le_exp.mpr (hs.lim_le_div hb (Nat.succ_ne_zero n))
    · apply ge_of_tendsto ht
      filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have hbd : BddBelow (Set.range (fun k : ℕ =>
          (finiteTensorRank (finiteTensorPower T (k+1)) : ℝ)^(1/(k+1 : ℝ)))) :=
        ⟨0, by rintro _ ⟨k,rfl⟩; positivity⟩
      simpa only [finiteTensorAsymptoticRank, Nat.cast_succ] using ciInf_le hbd m
  rwa [heq] at ht

theorem FiniteTensorRestriction.refl {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (T : X → Y → Z → K) :
    FiniteTensorRestriction T T := by
  classical
  simpa only [id_eq,mul_one] using
    finiteTensor_restrict_reindex_scale T id id id (fun _ => 1) (fun _ => 1) (fun _ => 1)

theorem FiniteTensorRestriction.trans {K X Y Z U V W I J L : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    {T : X → Y → Z → K} {S : U → V → W → K} {P : I → J → L → K}
    (h₁ : FiniteTensorRestriction T S) (h₂ : FiniteTensorRestriction S P) :
    FiniteTensorRestriction T P := by
  obtain ⟨A,B,C,h₁⟩ := h₁
  obtain ⟨D,E,F,h₂⟩ := h₂
  refine ⟨fun x i => ∑ u, A x u * D u i, fun y j => ∑ v, B y v * E v j,
    fun z l => ∑ w, C z w * F w l, ?_⟩
  intro i j l
  simp only [h₂,h₁,Finset.sum_mul,Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset W)) (t := (Finset.univ : Finset X)),
    Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset X)),
    Finset.sum_comm (s := (Finset.univ : Finset U)) (t := (Finset.univ : Finset X)),
    Finset.sum_comm (s := (Finset.univ : Finset W)) (t := (Finset.univ : Finset Y)),
    Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset Y)),
    Finset.sum_comm (s := (Finset.univ : Finset U)) (t := (Finset.univ : Finset Y)),
    Finset.sum_comm (s := (Finset.univ : Finset W)) (t := (Finset.univ : Finset Z)),
    Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset Z)),
    Finset.sum_comm (s := (Finset.univ : Finset U)) (t := (Finset.univ : Finset Z))]
  iterate 3
    apply Finset.sum_congr rfl
    intro _ _
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset W)) (t := (Finset.univ : Finset V)),
    Finset.sum_comm (s := (Finset.univ : Finset W)) (t := (Finset.univ : Finset U)),
    Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset U))]
  iterate 3
    apply Finset.sum_congr rfl
    intro _ _
  ac_rfl

/-- Tensor product of coefficient arrays, with corresponding legs paired. -/
def finiteTensorProduct {K X Y Z U V W : Type} [Mul K]
    (T : X → Y → Z → K) (S : U → V → W → K) :
    (X × U) → (Y × V) → (Z × W) → K :=
  fun x y z => T x.1 y.1 z.1 * S x.2 y.2 z.2

theorem FiniteTensorRestriction.tensor {K X Y Z U V W I J L I' J' L' : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    {T : X → Y → Z → K} {S : U → V → W → K} {P : I → J → L → K}
    {Q : I' → J' → L' → K}
    (hT : FiniteTensorRestriction T P) (hS : FiniteTensorRestriction S Q) :
    FiniteTensorRestriction (finiteTensorProduct T S) (finiteTensorProduct P Q) := by
  obtain ⟨A,B,C,hT⟩ := hT
  obtain ⟨D,E,F,hS⟩ := hS
  refine ⟨fun x i => A x.1 i.1 * D x.2 i.2, fun y j => B y.1 j.1 * E y.2 j.2,
    fun z l => C z.1 l.1 * F z.2 l.2, ?_⟩
  intro i j l
  simp only [finiteTensorProduct,hT,hS,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset U)),
    Finset.sum_comm (s := (Finset.univ : Finset Y)) (t := (Finset.univ : Finset V)),
    Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset V)),
    Finset.sum_comm (s := (Finset.univ : Finset Z)) (t := (Finset.univ : Finset W)),
    Finset.sum_comm (s := (Finset.univ : Finset Y)) (t := (Finset.univ : Finset W)),
    Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset W))]
  iterate 6
    apply Finset.sum_congr rfl
    intro _ _
  ac_rfl

/-- Finite tensors bundled with the index sets needed to compare tensors
whose dimensions differ. -/
structure FiniteTensor (K : Type) where
  X : Type
  Y : Type
  Z : Type
  [finiteX : Fintype X]
  [finiteY : Fintype Y]
  [finiteZ : Fintype Z]
  coeff : X → Y → Z → K

attribute [instance] FiniteTensor.finiteX FiniteTensor.finiteY FiniteTensor.finiteZ

instance {K : Type} [CommSemiring K] : Preorder (FiniteTensor K) where
  le S T := FiniteTensorRestriction T.coeff S.coeff
  le_refl T := FiniteTensorRestriction.refl T.coeff
  le_trans _ _ _ h₁ h₂ := FiniteTensorRestriction.trans h₂ h₁

def FiniteTensor.tensor {K : Type} [Mul K] (T S : FiniteTensor K) : FiniteTensor K where
  X := T.X × S.X
  Y := T.Y × S.Y
  Z := T.Z × S.Z
  coeff := finiteTensorProduct T.coeff S.coeff

theorem FiniteTensor.tensor_mono {K : Type} [CommSemiring K] {T S P Q : FiniteTensor K}
    (h₁ : T ≤ P) (h₂ : S ≤ Q) : T.tensor S ≤ P.tensor Q :=
  FiniteTensorRestriction.tensor h₁ h₂

/-- Coefficients of a direct sum vanish across distinct blocks. -/
def finiteTensorDirectSum {K X Y Z U V W : Type} [Zero K]
    (T : X → Y → Z → K) (S : U → V → W → K) :
    (X ⊕ U) → (Y ⊕ V) → (Z ⊕ W) → K
  | .inl x, .inl y, .inl z => T x y z
  | .inr u, .inr v, .inr w => S u v w
  | _, _, _ => 0

private def sumBlockMap {K X U I J : Type} [Zero K]
    (A : X → I → K) (D : U → J → K) : (X ⊕ U) → (I ⊕ J) → K
  | .inl x, .inl i => A x i
  | .inr u, .inr j => D u j
  | _, _ => 0

theorem FiniteTensorRestriction.directSum {K X Y Z U V W I J L I' J' L' : Type}
    [CommSemiring K] [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    {T : X → Y → Z → K} {S : U → V → W → K} {P : I → J → L → K}
    {Q : I' → J' → L' → K}
    (hT : FiniteTensorRestriction T P) (hS : FiniteTensorRestriction S Q) :
    FiniteTensorRestriction (finiteTensorDirectSum T S) (finiteTensorDirectSum P Q) := by
  obtain ⟨A,B,C,hT⟩ := hT
  obtain ⟨D,E,F,hS⟩ := hS
  refine ⟨sumBlockMap A D, sumBlockMap B E, sumBlockMap C F, ?_⟩
  intro i j l
  cases i <;> cases j <;> cases l <;>
    simp [Fintype.sum_sum_type, finiteTensorDirectSum, sumBlockMap, hT, hS]

def FiniteTensor.directSum {K : Type} [Zero K] (T S : FiniteTensor K) : FiniteTensor K where
  X := T.X ⊕ S.X
  Y := T.Y ⊕ S.Y
  Z := T.Z ⊕ S.Z
  coeff := finiteTensorDirectSum T.coeff S.coeff

theorem FiniteTensor.directSum_mono {K : Type} [CommSemiring K] {T S P Q : FiniteTensor K}
    (h₁ : T ≤ P) (h₂ : S ≤ Q) : T.directSum S ≤ P.directSum Q :=
  FiniteTensorRestriction.directSum h₁ h₂



/-- The natural number `n` in the tensor semiring is the diagonal tensor
consisting of `n` scalar blocks. -/
def FiniteTensor.diagonal (K : Type) [Zero K] [One K] (n : ℕ) : FiniteTensor K where
  X := Fin n × Unit
  Y := Fin n × Unit
  Z := Fin n × Unit
  coeff := finiteTensorCopies (fun _ _ _ : Unit => (1 : K))

theorem FiniteTensor.le_diagonal_iff {K : Type} [CommSemiring K] (T : FiniteTensor K) (n : ℕ) :
    T ≤ diagonal K n ↔ FiniteTensorRankLE T.coeff n := Iff.rfl

theorem FiniteTensor.diagonal_mono {K : Type} [CommSemiring K] {m n : ℕ} (h : m ≤ n) :
    diagonal K m ≤ diagonal K n := by
  classical
  let f (x : Fin m × Unit) : Fin n × Unit := (Fin.castLE h x.1, x.2)
  change FiniteTensorRestriction (diagonal K n).coeff (diagonal K m).coeff
  have he : (fun x y z => (diagonal K n).coeff (f x) (f y) (f z)) = (diagonal K m).coeff := by
    funext x y z
    simp [diagonal, finiteTensorCopies, f, Fin.castLE_inj]
  rw [← he]
  change FiniteTensorRestriction (diagonal K n).coeff
    (fun (x y z : Fin m × Unit) => (diagonal K n).coeff (f x) (f y) (f z))
  simpa only [mul_one] using finiteTensor_restrict_reindex_scale (diagonal K n).coeff f f f
    (fun _ => 1) (fun _ => 1) (fun _ => 1)

theorem FiniteTensor.mutualRestriction_of_reindex {K : Type} [CommSemiring K]
    (T S : FiniteTensor K) (ex : T.X ≃ S.X) (ey : T.Y ≃ S.Y) (ez : T.Z ≃ S.Z)
    (h : ∀ x y z, T.coeff x y z = S.coeff (ex x) (ey y) (ez z)) :
    T ≤ S ∧ S ≤ T := by
  classical
  constructor
  · change FiniteTensorRestriction S.coeff T.coeff
    have he : T.coeff = fun x y z => S.coeff (ex x) (ey y) (ez z) := by
      funext x y z
      exact h x y z
    rw [he]
    simpa only [mul_one] using
      finiteTensor_restrict_reindex_scale S.coeff ex ey ez (fun _ => 1) (fun _ => 1) (fun _ => 1)
  · change FiniteTensorRestriction T.coeff S.coeff
    have he : S.coeff = fun x y z => T.coeff (ex.symm x) (ey.symm y) (ez.symm z) := by
      funext x y z
      simp only [h, Equiv.apply_symm_apply]
    rw [he]
    simpa only [mul_one] using
      finiteTensor_restrict_reindex_scale T.coeff ex.symm ey.symm ez.symm
        (fun _ => 1) (fun _ => 1) (fun _ => 1)

theorem FiniteTensor.tensor_directSum_distrib {K : Type} [CommSemiring K]
    (T S P : FiniteTensor K) :
    (T.directSum S).tensor P ≤ (T.tensor P).directSum (S.tensor P) ∧
    (T.tensor P).directSum (S.tensor P) ≤ (T.directSum S).tensor P := by
  apply mutualRestriction_of_reindex _ _
    (Equiv.sumProdDistrib T.X S.X P.X) (Equiv.sumProdDistrib T.Y S.Y P.Y)
    (Equiv.sumProdDistrib T.Z S.Z P.Z)
  rintro ⟨x,u⟩ ⟨y,v⟩ ⟨z,w⟩
  cases x <;> cases y <;> cases z <;> first | rfl | exact zero_mul _

theorem FiniteTensor.directSum_assoc {K : Type} [CommSemiring K]
    (T S P : FiniteTensor K) :
    (T.directSum S).directSum P ≤ T.directSum (S.directSum P) ∧
    T.directSum (S.directSum P) ≤ (T.directSum S).directSum P := by
  apply mutualRestriction_of_reindex _ _
    (Equiv.sumAssoc T.X S.X P.X) (Equiv.sumAssoc T.Y S.Y P.Y)
    (Equiv.sumAssoc T.Z S.Z P.Z)
  rintro ((x | x) | x) ((y | y) | y) ((z | z) | z) <;> rfl

theorem FiniteTensor.tensor_assoc {K : Type} [CommSemiring K]
    (T S P : FiniteTensor K) :
    (T.tensor S).tensor P ≤ T.tensor (S.tensor P) ∧
    T.tensor (S.tensor P) ≤ (T.tensor S).tensor P := by
  apply mutualRestriction_of_reindex _ _
    (Equiv.prodAssoc T.X S.X P.X) (Equiv.prodAssoc T.Y S.Y P.Y)
    (Equiv.prodAssoc T.Z S.Z P.Z)
  intro x y z
  exact mul_assoc _ _ _

def FiniteTensor.empty (K : Type) : FiniteTensor K where
  X := Empty
  Y := Empty
  Z := Empty
  coeff := fun x => x.elim

def FiniteTensor.scalar (K : Type) [One K] : FiniteTensor K where
  X := Unit
  Y := Unit
  Z := Unit
  coeff := fun _ _ _ => 1

theorem FiniteTensor.directSum_comm {K : Type} [CommSemiring K] (T S : FiniteTensor K) :
    T.directSum S ≤ S.directSum T ∧ S.directSum T ≤ T.directSum S := by
  apply mutualRestriction_of_reindex _ _
    (Equiv.sumComm T.X S.X) (Equiv.sumComm T.Y S.Y) (Equiv.sumComm T.Z S.Z)
  rintro (x | x) (y | y) (z | z) <;> rfl

theorem FiniteTensor.tensor_comm {K : Type} [CommSemiring K] (T S : FiniteTensor K) :
    T.tensor S ≤ S.tensor T ∧ S.tensor T ≤ T.tensor S := by
  apply mutualRestriction_of_reindex _ _
    (Equiv.prodComm T.X S.X) (Equiv.prodComm T.Y S.Y) (Equiv.prodComm T.Z S.Z)
  intro x y z
  exact mul_comm _ _

theorem FiniteTensor.directSum_empty {K : Type} [CommSemiring K] (T : FiniteTensor K) :
    T.directSum (empty K) ≤ T ∧ T ≤ T.directSum (empty K) := by
  apply mutualRestriction_of_reindex _ _
    (Equiv.sumEmpty T.X Empty) (Equiv.sumEmpty T.Y Empty) (Equiv.sumEmpty T.Z Empty)
  rintro (x | x) (y | y) (z | z) <;>
    first | rfl | exact Empty.elim x | exact Empty.elim y | exact Empty.elim z

theorem FiniteTensor.tensor_scalar {K : Type} [CommSemiring K] (T : FiniteTensor K) :
    T.tensor (scalar K) ≤ T ∧ T ≤ T.tensor (scalar K) := by
  apply mutualRestriction_of_reindex _ _
    (Equiv.prodPUnit T.X) (Equiv.prodPUnit T.Y) (Equiv.prodPUnit T.Z)
  intro x y z
  exact mul_one _

theorem FiniteTensor.tensor_empty {K : Type} [CommSemiring K] (T : FiniteTensor K) :
    T.tensor (empty K) ≤ empty K ∧ empty K ≤ T.tensor (empty K) := by
  apply mutualRestriction_of_reindex _ _
    (Equiv.prodEmpty T.X) (Equiv.prodEmpty T.Y) (Equiv.prodEmpty T.Z)
  rintro ⟨x,⟨⟩⟩

/-- Tensor classes modulo mutual restriction, ordered by restriction. -/
abbrev FiniteTensorClass (K : Type) [CommSemiring K] :=
  Antisymmetrization (FiniteTensor K) (· ≤ ·)

def FiniteTensor.toClass {K : Type} [CommSemiring K] (T : FiniteTensor K) : FiniteTensorClass K :=
  toAntisymmetrization (· ≤ ·) T

theorem FiniteTensor.toClass_eq {K : Type} [CommSemiring K] {T S : FiniteTensor K}
    (h : T ≤ S ∧ S ≤ T) : T.toClass = S.toClass :=
  Quotient.sound h

namespace FiniteTensorClass

variable {K : Type} [CommSemiring K]

instance : Add (FiniteTensorClass K) :=
  ⟨Quotient.map₂ FiniteTensor.directSum fun _ _ h _ _ g =>
    ⟨FiniteTensor.directSum_mono h.1 g.1, FiniteTensor.directSum_mono h.2 g.2⟩⟩

instance : Mul (FiniteTensorClass K) :=
  ⟨Quotient.map₂ FiniteTensor.tensor fun _ _ h _ _ g =>
    ⟨FiniteTensor.tensor_mono h.1 g.1, FiniteTensor.tensor_mono h.2 g.2⟩⟩

instance : Zero (FiniteTensorClass K) := ⟨(FiniteTensor.empty K).toClass⟩
instance : One (FiniteTensorClass K) := ⟨(FiniteTensor.scalar K).toClass⟩

theorem mk_add (T S : FiniteTensor K) : T.toClass + S.toClass = (T.directSum S).toClass := rfl
theorem mk_mul (T S : FiniteTensor K) : T.toClass * S.toClass = (T.tensor S).toClass := rfl

private theorem add_comm' (a b : FiniteTensorClass K) : a+b = b+a := by
  induction a using Antisymmetrization.induction_on
  induction b using Antisymmetrization.induction_on
  exact FiniteTensor.toClass_eq (FiniteTensor.directSum_comm _ _)

private theorem mul_comm' (a b : FiniteTensorClass K) : a*b = b*a := by
  induction a using Antisymmetrization.induction_on
  induction b using Antisymmetrization.induction_on
  exact FiniteTensor.toClass_eq (FiniteTensor.tensor_comm _ _)

private theorem add_zero' (a : FiniteTensorClass K) : a+0 = a := by
  induction a using Antisymmetrization.induction_on
  exact FiniteTensor.toClass_eq (FiniteTensor.directSum_empty _)

private theorem mul_one' (a : FiniteTensorClass K) : a*1 = a := by
  induction a using Antisymmetrization.induction_on
  exact FiniteTensor.toClass_eq (FiniteTensor.tensor_scalar _)

private theorem mul_zero' (a : FiniteTensorClass K) : a*0 = 0 := by
  induction a using Antisymmetrization.induction_on
  exact FiniteTensor.toClass_eq (FiniteTensor.tensor_empty _)

private theorem right_distrib' (a b c : FiniteTensorClass K) : (a+b)*c = a*c+b*c := by
  induction a using Antisymmetrization.induction_on
  induction b using Antisymmetrization.induction_on
  induction c using Antisymmetrization.induction_on
  exact FiniteTensor.toClass_eq (FiniteTensor.tensor_directSum_distrib _ _ _)

instance : CommSemiring (FiniteTensorClass K) where
  add_assoc a b c := by
    induction a using Antisymmetrization.induction_on
    induction b using Antisymmetrization.induction_on
    induction c using Antisymmetrization.induction_on
    exact FiniteTensor.toClass_eq (FiniteTensor.directSum_assoc _ _ _)
  add_comm := add_comm'
  zero_add a := (add_comm' _ _).trans (add_zero' a)
  add_zero := add_zero'
  nsmul := nsmulRec
  mul_assoc a b c := by
    induction a using Antisymmetrization.induction_on
    induction b using Antisymmetrization.induction_on
    induction c using Antisymmetrization.induction_on
    exact FiniteTensor.toClass_eq (FiniteTensor.tensor_assoc _ _ _)
  mul_comm := mul_comm'
  one_mul a := (mul_comm' _ _).trans (mul_one' a)
  mul_one := mul_one'
  zero_mul a := (mul_comm' _ _).trans (mul_zero' a)
  mul_zero := mul_zero'
  right_distrib := right_distrib'
  left_distrib a b c := by rw [mul_comm' a (b+c), right_distrib', mul_comm' b a, mul_comm' c a]

theorem mk_le_mk (T S : FiniteTensor K) : T.toClass ≤ S.toClass ↔ T ≤ S :=
  toAntisymmetrization_le_toAntisymmetrization_iff

theorem add_mono {a b c d : FiniteTensorClass K} (h : a ≤ b) (g : c ≤ d) :
    a+c ≤ b+d := by
  induction a using Antisymmetrization.induction_on
  induction b using Antisymmetrization.induction_on
  induction c using Antisymmetrization.induction_on
  induction d using Antisymmetrization.induction_on
  exact (mk_le_mk _ _).2 (FiniteTensor.directSum_mono ((mk_le_mk _ _).1 h) ((mk_le_mk _ _).1 g))

theorem mul_mono {a b c d : FiniteTensorClass K} (h : a ≤ b) (g : c ≤ d) :
    a*c ≤ b*d := by
  induction a using Antisymmetrization.induction_on
  induction b using Antisymmetrization.induction_on
  induction c using Antisymmetrization.induction_on
  induction d using Antisymmetrization.induction_on
  exact (mk_le_mk _ _).2 (FiniteTensor.tensor_mono ((mk_le_mk _ _).1 h) ((mk_le_mk _ _).1 g))

end FiniteTensorClass

theorem FiniteTensor.diagonal_add {K : Type} [CommSemiring K] (m n : ℕ) :
    ((diagonal K m).directSum (diagonal K n)).toClass = (diagonal K (m+n)).toClass := by
  let e : ((Fin m × Unit) ⊕ (Fin n × Unit)) ≃ (Fin (m+n) × Unit) :=
    (Equiv.sumProdDistrib (Fin m) (Fin n) Unit).symm.trans
      (Equiv.prodCongr finSumFinEquiv (Equiv.refl Unit))
  have he (x : (Fin m × Unit) ⊕ (Fin n × Unit)) :
      (e x).1 = finSumFinEquiv (x.map Prod.fst Prod.fst) := by
    cases x <;> rfl
  apply toClass_eq
  apply mutualRestriction_of_reindex _ _ e e e
  intro x y z
  change (Fin m × Unit) ⊕ (Fin n × Unit) at x y z
  change finiteTensorDirectSum (diagonal K m).coeff (diagonal K n).coeff x y z =
    (if (e x).1 = (e y).1 ∧ (e x).1 = (e z).1 then 1 else 0)
  rw [he,he,he]
  simp only [Equiv.apply_eq_iff_eq]
  cases x <;> cases y <;> cases z <;> simp [finiteTensorDirectSum, diagonal, finiteTensorCopies]

theorem FiniteTensorClass.natCast_eq_diagonal {K : Type} [CommSemiring K] (n : ℕ) :
    (n : FiniteTensorClass K) = (FiniteTensor.diagonal K n).toClass := by
  have hzero : (0 : FiniteTensorClass K) = (FiniteTensor.diagonal K 0).toClass := by
    symm
    change (FiniteTensor.diagonal K 0).toClass = (FiniteTensor.empty K).toClass
    apply FiniteTensor.toClass_eq
    let e := Equiv.equivEmpty (Fin 0 × Unit)
    apply FiniteTensor.mutualRestriction_of_reindex _ _ e e e
    intro x _ _
    exact Fin.elim0 x.1
  have hone : (1 : FiniteTensorClass K) = (FiniteTensor.diagonal K 1).toClass := by
    symm
    change (FiniteTensor.diagonal K 1).toClass = (FiniteTensor.scalar K).toClass
    apply FiniteTensor.toClass_eq
    let e := (Equiv.prodPUnit (Fin 1)).trans (Equiv.ofUnique (Fin 1) Unit)
    apply FiniteTensor.mutualRestriction_of_reindex _ _ e e e
    intro x y z
    change (if x.1 = y.1 ∧ x.1 = z.1 then (1 : K) else 0) = 1
    simp [Subsingleton.elim x.1 y.1, Subsingleton.elim y.1 z.1]
  induction n with
  | zero => exact hzero
  | succ n ih =>
    rw [Nat.cast_succ, ih, hone, FiniteTensorClass.mk_add, FiniteTensor.diagonal_add]

theorem FiniteTensorClass.le_natCast_iff {K : Type} [CommSemiring K]
    (T : FiniteTensor K) (n : ℕ) :
    T.toClass ≤ (n : FiniteTensorClass K) ↔ FiniteTensorRankLE T.coeff n := by
  rw [natCast_eq_diagonal, mk_le_mk, FiniteTensor.le_diagonal_iff]

theorem FiniteTensorClass.exists_le_natCast {K : Type} [CommSemiring K]
    (a : FiniteTensorClass K) : ∃ n : ℕ, a ≤ (n : FiniteTensorClass K) := by
  induction a using Antisymmetrization.induction_on with
  | h T =>
    exact ⟨_, (le_natCast_iff T _).2 (finiteTensorRank_spec T.coeff)⟩

theorem FiniteTensorClass.zero_le_all {K : Type} [CommSemiring K] (a : FiniteTensorClass K) :
    0 ≤ a := by
  induction a using Antisymmetrization.induction_on with
  | h T =>
    apply (mk_le_mk (FiniteTensor.empty K) T).2
    refine ⟨fun _ => Empty.elim, fun _ => Empty.elim, fun _ => Empty.elim, ?_⟩
    intro x _ _
    exact Empty.elim x

theorem FiniteTensorClass.one_le_of_ne_zero {K : Type} [Field K]
    (a : FiniteTensorClass K) (ha : a ≠ 0) : 1 ≤ a := by
  induction a using Antisymmetrization.induction_on with
  | h T =>
    have hn : ∃ x y z, T.coeff x y z ≠ 0 := by
      by_contra! h
      apply ha
      apply FiniteTensor.toClass_eq
      refine ⟨?_, (mk_le_mk _ _).1 (zero_le_all T.toClass)⟩
      change FiniteTensorRestriction (FiniteTensor.empty K).coeff T.coeff
      refine ⟨Empty.elim, Empty.elim, Empty.elim, ?_⟩
      intro x y z
      haveI : IsEmpty (FiniteTensor.empty K).X := inferInstanceAs (IsEmpty Empty)
      simp [h x y z]
    obtain ⟨x,y,z,hxyz⟩ := hn
    apply (mk_le_mk (FiniteTensor.scalar K) T).2
    classical
    change FiniteTensorRestriction T.coeff (fun _ _ _ : Unit => (1 : K))
    simpa only [mul_inv_cancel₀ hxyz,mul_one] using
      finiteTensor_restrict_reindex_scale T.coeff (fun _ : Unit => x) (fun _ : Unit => y)
        (fun _ : Unit => z) (fun _ => (T.coeff x y z)⁻¹) (fun _ => 1) (fun _ => 1)

theorem FiniteTensor.diagonal_order_iff {K : Type} [Field K] (m n : ℕ) :
    diagonal K m ≤ diagonal K n ↔ m ≤ n := by
  refine ⟨?_, diagonal_mono⟩
  intro h
  have hr := (le_diagonal_iff _ _).1 h
  obtain ⟨A,B,C,hcoef⟩ := (finiteTensorRankLE_iff _ _).1 hr
  let M : Matrix (Fin m) (Fin n) K := fun i t => A t (i,())
  let N : Matrix (Fin n) (Fin m) K := fun t j => B t (j,()) * C t (j,())
  have hMN : M*N = 1 := by
    ext i j
    have hh := hcoef (i,()) (j,()) (j,())
    change (if i = j ∧ i = j then (1 : K) else 0) = _ at hh
    change (M*N) i j = (1 : Matrix (Fin m) (Fin m) K) i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [M,N,and_self,mul_assoc] using hh.symm
  calc
    m = Matrix.rank (1 : Matrix (Fin m) (Fin m) K) := by simp
    _ = (M*N).rank := by rw [hMN]
    _ ≤ M.rank := Matrix.rank_mul_le_left _ _
    _ ≤ n := Matrix.rank_le_width _

theorem FiniteTensorClass.natCast_order_iff {K : Type} [Field K] (m n : ℕ) :
    (m : FiniteTensorClass K) ≤ (n : FiniteTensorClass K) ↔ m ≤ n := by
  rw [natCast_eq_diagonal, natCast_eq_diagonal, mk_le_mk, FiniteTensor.diagonal_order_iff]

def FiniteTensor.ofCoefficients {K X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (T : X → Y → Z → K) : FiniteTensor K where
  X := X
  Y := Y
  Z := Z
  coeff := T

theorem FiniteTensorClass.mk_power_add {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (T : X → Y → Z → K) (m n : ℕ) :
    (FiniteTensor.ofCoefficients (finiteTensorPower T (m+n))).toClass =
      (FiniteTensor.ofCoefficients (finiteTensorPower T m)).toClass *
        (FiniteTensor.ofCoefficients (finiteTensorPower T n)).toClass := by
  let e (V : Type) : (Fin (m+n) → V) ≃ (Fin m → V) × (Fin n → V) :=
    (Equiv.arrowCongr (finSumFinEquiv (m := m) (n := n)).symm (Equiv.refl V)).trans
      (Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) V)
  rw [mk_mul]
  apply FiniteTensor.toClass_eq
  apply FiniteTensor.mutualRestriction_of_reindex _ _ (e X) (e Y) (e Z)
  intro x y z
  change (∏ i : Fin (m+n), T (x i) (y i) (z i)) =
    (∏ i : Fin m, T (x (Fin.castAdd n i)) (y (Fin.castAdd n i)) (z (Fin.castAdd n i))) *
    (∏ i : Fin n, T (x (Fin.natAdd m i)) (y (Fin.natAdd m i)) (z (Fin.natAdd m i)))
  exact Fin.prod_univ_add _

theorem FiniteTensorClass.mk_power {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (T : X → Y → Z → K) (n : ℕ) :
    (FiniteTensor.ofCoefficients (finiteTensorPower T n)).toClass =
      (FiniteTensor.ofCoefficients T).toClass ^ n := by
  have h₀ : (FiniteTensor.ofCoefficients (finiteTensorPower T 0)).toClass =
      (1 : FiniteTensorClass K) := by
    change _ = (FiniteTensor.scalar K).toClass
    apply FiniteTensor.toClass_eq
    let e (V : Type) : (Fin 0 → V) ≃ Unit := Equiv.ofUnique _ _
    apply FiniteTensor.mutualRestriction_of_reindex _ _ (e X) (e Y) (e Z)
    intro x y z
    change (∏ i : Fin 0, T (x i) (y i) (z i)) = (1 : K)
    simp
  have h₁ : (FiniteTensor.ofCoefficients (finiteTensorPower T 1)).toClass =
      (FiniteTensor.ofCoefficients T).toClass := by
    apply FiniteTensor.toClass_eq
    let e (V : Type) : (Fin 1 → V) ≃ V :=
      ⟨fun f => f 0, fun v _ => v, fun f => funext fun i =>
        congrArg f (Subsingleton.elim 0 i), fun _ => rfl⟩
    apply FiniteTensor.mutualRestriction_of_reindex _ _ (e X) (e Y) (e Z)
    intro x y z
    change (∏ i : Fin 1, T (x i) (y i) (z i)) = T (x 0) (y 0) (z 0)
    exact Fin.prod_univ_one _
  induction n with
  | zero => rw [pow_zero]; exact h₀
  | succ n ih => rw [pow_succ, ← ih, ← h₁, ← mk_power_add]

theorem FiniteTensorClass.mk_pow_le_natCast_iff {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (T : X → Y → Z → K) (k r : ℕ) :
    (FiniteTensor.ofCoefficients T).toClass ^ k ≤ (r : FiniteTensorClass K) ↔
      FiniteTensorRankLE (finiteTensorPower T k) r := by
  rw [← mk_power]
  exact le_natCast_iff _ _


theorem FiniteTensorClass.mk_wordProduct {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (n : ℕ) (T : Fin n → X → Y → Z → K) :
    (FiniteTensor.ofCoefficients (fun (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) =>
      ∏ i, T i (x i) (y i) (z i))).toClass =
      ∏ i, (FiniteTensor.ofCoefficients (T i)).toClass := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    let S : X → Y → Z → K := fun _ _ _ => 1
    have he : finiteTensorPower S 0 = fun _ _ _ => 1 := by
      funext x y z
      simp [finiteTensorPower]
    have h := mk_power S 0
    rw [he,pow_zero] at h
    exact h
  | succ n ih =>
    rw [Fin.prod_univ_succ, ← ih (fun i => T i.succ), mk_mul]
    let e (V : Type) : (Fin (n+1) → V) ≃ V × (Fin n → V) :=
      ⟨fun f => (f 0, fun i => f i.succ), fun p => Fin.cons p.1 p.2,
        by intro f; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp,
        by intro p; simp⟩
    apply FiniteTensor.toClass_eq
    apply FiniteTensor.mutualRestriction_of_reindex _ _ (e X) (e Y) (e Z)
    intro x y z
    exact Fin.prod_univ_succ _

theorem FiniteTensorClass.mk_copies {K X Y Z L : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [DecidableEq L] (T : X → Y → Z → K) :
    (FiniteTensor.ofCoefficients (finiteTensorCopies (L := L) T)).toClass =
      (Fintype.card L : FiniteTensorClass K) * (FiniteTensor.ofCoefficients T).toClass := by
  rw [natCast_eq_diagonal, mk_mul]
  let e (V : Type) : L × V ≃ (Fin (Fintype.card L) × Unit) × V :=
    Equiv.prodCongr ((Fintype.equivFin L).trans (Equiv.prodPUnit _).symm) (Equiv.refl V)
  apply FiniteTensor.toClass_eq
  apply FiniteTensor.mutualRestriction_of_reindex _ _ (e X) (e Y) (e Z)
  intro x y z
  change L × X at x
  change L × Y at y
  change L × Z at z
  change (if x.1 = y.1 ∧ x.1 = z.1 then T x.2 y.2 z.2 else 0) =
    (if Fintype.equivFin L x.1 = Fintype.equivFin L y.1 ∧
      Fintype.equivFin L x.1 = Fintype.equivFin L z.1 then 1 else 0) * T x.2 y.2 z.2
  simp only [Equiv.apply_eq_iff_eq]
  split_ifs <;> simp

private def indexedTensorSum {K X Y Z L : Type} [Zero K] [DecidableEq L]
    (T : L → X → Y → Z → K) : (L × X) → (L × Y) → (L × Z) → K :=
  fun x y z => if x.1 = y.1 ∧ x.1 = z.1 then T x.1 x.2 y.2 z.2 else 0

theorem FiniteTensorClass.mk_indexedSum_fin {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (n : ℕ) (T : Fin n → X → Y → Z → K) :
    (FiniteTensor.ofCoefficients (indexedTensorSum T)).toClass =
      ∑ i, (FiniteTensor.ofCoefficients (T i)).toClass := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_zero]
    change _ = (FiniteTensor.empty K).toClass
    apply FiniteTensor.toClass_eq
    apply FiniteTensor.mutualRestriction_of_reindex _ _
      (Equiv.equivEmpty (Fin 0 × X)) (Equiv.equivEmpty (Fin 0 × Y)) (Equiv.equivEmpty (Fin 0 × Z))
    intro x _ _
    exact Fin.elim0 x.1
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih (fun i => T i.succ), mk_add]
    let e (V : Type) : V ⊕ (Fin n × V) ≃ Fin (n+1) × V :=
      (Equiv.sumCongr (Equiv.punitProd V).symm (Equiv.refl _)).trans
        ((Equiv.sumProdDistrib Unit (Fin n) V).symm.trans
          (Equiv.prodCongr
            ((Equiv.sumComm Unit (Fin n)).trans
              ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm))
            (Equiv.refl V)))
    have el (V : Type) (v : V) : e V (.inl v) = (0,v) := by
      simp [e]
    have er (V : Type) (v : Fin n × V) : e V (.inr v) = (v.1.succ,v.2) := by
      simp [e]
    symm
    apply FiniteTensor.toClass_eq
    apply FiniteTensor.mutualRestriction_of_reindex _ _ (e X) (e Y) (e Z)
    intro x y z
    change X ⊕ (Fin n × X) at x
    change Y ⊕ (Fin n × Y) at y
    change Z ⊕ (Fin n × Z) at z
    change finiteTensorDirectSum (T 0) (indexedTensorSum (fun i : Fin n => T i.succ)) x y z =
      indexedTensorSum T (e X x) (e Y y) (e Z z)
    have hzero (i : Fin n) : (0 : Fin (n+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    cases x <;> cases y <;> cases z <;>
      simp [el,er,finiteTensorDirectSum,indexedTensorSum, Fin.succ_ne_zero,hzero]

theorem FiniteTensorClass.mk_indexedSum {K X Y Z L : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [DecidableEq L]
    (T : L → X → Y → Z → K) :
    (FiniteTensor.ofCoefficients (fun (x : X × L) (y : L × Y) (z : L × Z) =>
      if x.2 = y.1 ∧ y.1 = z.1 then T y.1 x.1 y.2 z.2 else 0)).toClass =
      ∑ l, (FiniteTensor.ofCoefficients (T l)).toClass := by
  let e := Fintype.equivFin L
  let S (l : Fin (Fintype.card L)) := T (e.symm l)
  have he := mk_indexedSum_fin (Fintype.card L) S
  rw [Equiv.sum_comp e.symm (fun l => (FiniteTensor.ofCoefficients (T l)).toClass)] at he
  refine Eq.trans ?_ he
  apply FiniteTensor.toClass_eq
  apply FiniteTensor.mutualRestriction_of_reindex _ _
    ((Equiv.prodComm X L).trans (Equiv.prodCongr e (Equiv.refl X)))
    (Equiv.prodCongr e (Equiv.refl Y)) (Equiv.prodCongr e (Equiv.refl Z))
  intro x y z
  change X × L at x
  change L × Y at y
  change L × Z at z
  change (if x.2 = y.1 ∧ y.1 = z.1 then T y.1 x.1 y.2 z.2 else 0) =
    (if e x.2 = e y.1 ∧ e x.2 = e z.1 then T (e.symm (e x.2)) x.1 y.2 z.2 else 0)
  simp only [Equiv.apply_eq_iff_eq, Equiv.symm_apply_apply]
  by_cases h : x.2 = y.1 <;> simp [h]

/-- A monotone semiring homomorphism supplies the coefficient-level character laws. -/
def FiniteTensorCharacter.ofSemiringHom {K : Type} [CommSemiring K]
    (f : FiniteTensorClass K →+* ℝ) (hf : Monotone f) : FiniteTensorCharacter K where
  value T := f (FiniteTensor.ofCoefficients T).toClass
  nonneg T := by
    rw [← f.map_zero]
    exact hf (FiniteTensorClass.zero_le_all _)
  monotone h := hf ((FiniteTensorClass.mk_le_mk _ _).2 h)
  copies T := by rw [FiniteTensorClass.mk_copies, map_mul, map_natCast]
  directSum T := by rw [FiniteTensorClass.mk_indexedSum, map_sum]
  tensor T S := map_mul f (FiniteTensor.ofCoefficients T).toClass (FiniteTensor.ofCoefficients S).toClass
  wordProduct n T := by rw [FiniteTensorClass.mk_wordProduct, map_prod]
  power T n := by
    change f (FiniteTensor.ofCoefficients (finiteTensorPower T n)).toClass = _
    rw [FiniteTensorClass.mk_power, map_pow]

theorem FiniteTensorCharacter.ofSemiringHom_normalized {K : Type} [CommSemiring K]
    (f : FiniteTensorClass K →+* ℝ) (hf : Monotone f) :
    (FiniteTensorCharacter.ofSemiringHom f hf).value (fun _ _ _ : Unit => (1 : K)) = 1 := by
  change f (1 : FiniteTensorClass K) = 1
  exact map_one f

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open scoped Matrix

/-- Load the left cyclic operand into padded Walsh address space. An address
outside the physical band contributes zero. -/
noncomputable def cyclicWalshLeftOperand {I K H L : Type} (block : Finset K)
    (A : I → K → ℤ) (d q width : ℕ)
    (middle : H → Option (block × ZMod d)) (row : L → Option (I × Fin width)) :
    H → L → AddMonoidAlgebra ℤ (ZMod q) :=
  fun h l => match middle h, row l with
    | some t, some i => cyclicLeftMatrix block A d q width i t
    | _, _ => 0

/-- Load the right cyclic operand into padded Walsh address space. -/
noncomputable def cyclicWalshRightOperand {J K H L : Type} (block : Finset K)
    (B : K → J → ℤ) (d q width height : ℕ)
    (middle : H → Option (block × ZMod d)) (col : L → Option (J × Fin height)) :
    H → L → AddMonoidAlgebra ℤ (ZMod q) :=
  fun h l => match middle h, col l with
    | some t, some j => cyclicRightMatrix block B d q width height t j
    | _, _ => 0


/-- Read an ordinary integer left operand for the full-fold schedule. -/
def fullFoldWalshLeftOperand {I K H L : Type} (block : Finset K)
    (A : I → K → ℤ) (d width : ℕ)
    (middle : H → Option (block × ZMod d)) (row : L → Option (I × Fin width))
    (h : H) (l : L) : ℤ :=
  match middle h, row l with
  | some t, some i => if t.2 = (A i.1 t.1 : ZMod d) + (i.2.val : ZMod d) then 1 else 0
  | _, _ => 0

/-- Read an ordinary integer right operand for the full-fold schedule. -/
def fullFoldWalshRightOperand {J K H L : Type} (block : Finset K)
    (B : K → J → ℤ) (d width height : ℕ)
    (middle : H → Option (block × ZMod d)) (col : L → Option (J × Fin height))
    (h : H) (l : L) : ℤ :=
  match middle h, col l with
  | some t, some j => if t.2 = -(B t.1 j.1 : ZMod d) - ((width*j.2.val : ℕ) : ZMod d) then 1 else 0
  | _, _ => 0






end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSP.PriceCertificate

open scoped BigOperators

def coveredQueries {S : Type*} [DecidableEq S]
    (queries : Finset (Finset S)) (mask : Finset S) : Finset (Finset S) :=
  queries.filter fun query => mask ⊆ query

/-- Double-count containments between uncovered queries and candidate masks. -/
theorem mask_incidence_count {S : Type*} [DecidableEq S]
    (sites : Finset S) (queries : Finset (Finset S)) (q d : ℕ)
    (valid : ∀ query ∈ queries, query ⊆ sites ∧ query.card = q) :
    (∑ mask ∈ sites.powersetCard d, (coveredQueries queries mask).card) =
      queries.card * q.choose d := by
  calc
    _ = ∑ mask ∈ sites.powersetCard d, ∑ query ∈ queries,
          if mask ⊆ query then (1 : ℕ) else 0 := by
      simp only [coveredQueries, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ query ∈ queries, ∑ mask ∈ sites.powersetCard d,
          if mask ⊆ query then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ _query ∈ queries, q.choose d := by
      apply Finset.sum_congr rfl
      intro query hq
      have masks : (sites.powersetCard d).filter (fun mask => mask ⊆ query) =
          query.powersetCard d := by
        ext mask
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨fun h => ⟨h.2,h.1.2⟩,
          fun h => ⟨⟨h.1.trans (valid query hq).1, h.2⟩,h.1⟩⟩
      rw [← Finset.sum_filter, masks, ← Finset.card_eq_sum_ones,
        Finset.card_powersetCard, (valid query hq).2]
    _ = _ := by simp

/-- A greedy mask covers at least the fraction
`choose(q,d) / choose(sites.card,d)` of the current uncovered queries. -/
theorem greedy_mask_fraction {S : Type*} [DecidableEq S]
    (sites : Finset S) (queries : Finset (Finset S)) (q d : ℕ)
    (hd : d ≤ sites.card)
    (valid : ∀ query ∈ queries, query ⊆ sites ∧ query.card = q) :
    ∃ mask ∈ sites.powersetCard d,
      queries.card * q.choose d ≤ (sites.card.choose d) * (coveredQueries queries mask).card := by
  have nonempty : (sites.powersetCard d).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos hd
  obtain ⟨mask, hmem, maximal⟩ := Finset.exists_max_image
    (sites.powersetCard d) (fun m => (coveredQueries queries m).card) nonempty
  refine ⟨mask,hmem,?_⟩
  rw [← mask_incidence_count sites queries q d valid, ← Finset.card_powersetCard]
  calc
    _ ≤ ∑ _m ∈ sites.powersetCard d, (coveredQueries queries mask).card :=
      Finset.sum_le_sum maximal
    _ = _ := by simp

/-- Selecting such a mask contracts the uncovered count in the
denominator-cleared recurrence used to size the catalog. -/
theorem greedy_mask_remaining {S : Type*} [DecidableEq S]
    (sites : Finset S) (queries : Finset (Finset S)) (q d : ℕ)
    (hd : d ≤ sites.card)
    (valid : ∀ query ∈ queries, query ⊆ sites ∧ query.card = q) :
    ∃ mask ∈ sites.powersetCard d,
      sites.card.choose d * (queries \ coveredQueries queries mask).card ≤
        (sites.card.choose d - q.choose d) * queries.card := by
  obtain ⟨mask,hmem,h⟩ := greedy_mask_fraction sites queries q d hd valid
  refine ⟨mask,hmem,?_⟩
  have partition := Finset.card_sdiff_add_card_eq_card
    (Finset.filter_subset (fun query => mask ⊆ query) queries)
  have balance := congrArg (fun n : ℕ => sites.card.choose d*n) partition
  rw [Nat.mul_add] at balance
  rw [Nat.sub_mul]
  have h' : q.choose d * queries.card ≤ sites.card.choose d * (coveredQueries queries mask).card := by
    simpa only [mul_comm (q.choose d) queries.card] using h
  change sites.card.choose d * (queries \ coveredQueries queries mask).card +
    sites.card.choose d * (coveredQueries queries mask).card = _ at balance
  omega

def remainingQueries {S : Type*} [DecidableEq S]
    (queries : Finset (Finset S)) (masks : List (Finset S)) : Finset (Finset S) :=
  match masks with
  | [] => queries
  | mask :: rest => remainingQueries (queries \ coveredQueries queries mask) rest

private def enumerateMaskSublists {S : Type*} : List S → ℕ → List (List S)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | site :: rest, d + 1 =>
    enumerateMaskSublists rest (d + 1) ++ (enumerateMaskSublists rest d).map (List.cons site)

private theorem enumerateMaskSublists_eq {S : Type*} (sites : List S) (d : ℕ) :
    enumerateMaskSublists sites d = sites.sublistsLen d := by
  induction sites generalizing d with
  | nil => cases d <;> simp [enumerateMaskSublists]
  | cons site rest ih => cases d <;> simp [enumerateMaskSublists, ih]

/-- Count recursion visits and list steps in fixed-size subset enumeration. -/
def enumerateMaskSublistsCounted {S : Type*} : List S → ℕ → List (List S) × ℕ
  | _, 0 => ([[]], 1)
  | [], _ + 1 => ([], 1)
  | site :: rest, d + 1 =>
    let (skip, skipWork) := enumerateMaskSublistsCounted rest (d + 1)
    let (take, takeWork) := enumerateMaskSublistsCounted rest d
    (skip ++ take.map (List.cons site), skipWork + takeWork + skip.length + take.length + 1)


/-- Enumerate fixed-size subsets in the order induced by the supplied site list. -/
def maskCandidates {S : Type*} [DecidableEq S] (sites : List S) (d : ℕ) :
    List (Finset S) :=
  (enumerateMaskSublists sites d).map List.toFinset

@[simp]
theorem mem_maskCandidates {S : Type*} [DecidableEq S] (sites : List S)
    (hn : sites.Nodup) (d : ℕ) (mask : Finset S) :
    mask ∈ maskCandidates sites d ↔ mask ∈ sites.toFinset.powersetCard d := by
  unfold maskCandidates
  rw [enumerateMaskSublists_eq]
  constructor
  · intro hm
    obtain ⟨picked, hp, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp hp
    exact Finset.mem_powersetCard.mpr
      ⟨fun x hx => List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp hx)),
        (List.toFinset_card_of_nodup (hn.sublist hsub)).trans hlen⟩
  · intro hm
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hm
    let picked := sites.filter (fun x => x ∈ mask)
    have heq : picked.toFinset = mask := by
      ext x
      simp only [picked, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun hx => ⟨List.mem_toFinset.mp (hsub hx), hx⟩⟩
    have hlist : List.Sublist picked sites := List.filter_sublist
    have hlen := List.toFinset_card_of_nodup (hn.sublist hlist)
    rw [heq, hcard] at hlen
    exact List.mem_map.mpr ⟨picked, List.mem_sublistsLen.mpr ⟨hlist, hlen.symm⟩, heq⟩

private def dropCovered {S : Type*} [DecidableEq S]
    (queries : Finset (Finset S)) (mask : Finset S) : Finset (Finset S) :=
  queries.filter (fun query => ¬ mask ⊆ query)

@[simp] private theorem dropCovered_eq {S : Type*} [DecidableEq S]
    (queries : Finset (Finset S)) (mask : Finset S) :
    dropCovered queries mask = queries \ coveredQueries queries mask := by
  ext q
  simp only [dropCovered, coveredQueries, Finset.mem_sdiff, Finset.mem_filter]
  tauto

/-- Run a fixed number of greedy rounds, breaking ties by the candidate order. -/
def runGreedyMasks {S : Type*} [DecidableEq S] (candidates : List (Finset S)) :
    ℕ → Finset (Finset S) → List (Finset S)
  | 0, _ => []
  | rounds + 1, queries =>
    match candidates.argmax (fun mask => (coveredQueries queries mask).card) with
    | none => []
    | some mask => mask :: runGreedyMasks candidates rounds (dropCovered queries mask)

/-- The executable argmax achieves at least the coverage of the averaging witness. -/
theorem runGreedyMasks_bound {S : Type*} [DecidableEq S]
    (sites : Finset S) (q d : ℕ) (hd : d ≤ sites.card) (rounds : ℕ)
    (queries : Finset (Finset S))
    (valid : ∀ query ∈ queries, query ⊆ sites ∧ query.card = q)
    (candidates : List (Finset S))
    (hcandidates : ∀ m, m ∈ candidates ↔ m ∈ sites.powersetCard d) :
    let masks := runGreedyMasks candidates rounds queries
    masks.length = rounds ∧
      (∀ mask ∈ masks, mask ∈ sites.powersetCard d) ∧
      (sites.card.choose d) ^ rounds * (remainingQueries queries masks).card ≤
        (sites.card.choose d - q.choose d) ^ rounds * queries.card := by
  induction rounds generalizing queries with
  | zero => exact ⟨rfl, by simp [runGreedyMasks], by simp [runGreedyMasks, remainingQueries]⟩
  | succ rounds ih =>
    obtain ⟨witness, hw, hwstep⟩ := greedy_mask_remaining sites queries q d hd valid
    let score := fun mask => (coveredQueries queries mask).card
    cases he : candidates.argmax score with
    | none =>
      have hempty := List.argmax_eq_none.mp he
      have hm := (hcandidates witness).mpr hw
      rw [hempty] at hm
      exact (List.not_mem_nil hm).elim
    | some mask =>
      have hm : mask ∈ candidates.argmax score := by simp [he]
      have hmask := (hcandidates mask).mp (List.argmax_mem hm)
      have hscore := List.le_of_mem_argmax ((hcandidates witness).mpr hw) hm
      have hremaining (m : Finset S) :
          (queries \ coveredQueries queries m).card + (coveredQueries queries m).card =
            queries.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
      have hle : (queries \ coveredQueries queries mask).card ≤
          (queries \ coveredQueries queries witness).card := by
        dsimp [score] at hscore
        have hwitness := hremaining witness
        have hselected := hremaining mask
        omega
      have hstep := (Nat.mul_le_mul_left (sites.card.choose d) hle).trans hwstep
      obtain ⟨hlength, hrest, hbound⟩ := ih (queries \ coveredQueries queries mask)
        (fun query hquery => valid query (Finset.mem_sdiff.mp hquery).1)
      let rest := runGreedyMasks candidates rounds (queries \ coveredQueries queries mask)
      dsimp only
      rw [runGreedyMasks, show candidates.argmax (fun m => (coveredQueries queries m).card) =
        some mask from he]
      simp only [dropCovered_eq]
      change (mask :: rest).length = rounds + 1 ∧ _ ∧ _
      refine ⟨by simp [rest, hlength], ?_, ?_⟩
      · intro m hmem
        rcases List.mem_cons.mp hmem with h | h
        · exact h ▸ hmask
        · exact hrest m h
      · simp only [remainingQueries, pow_succ]
        calc
          _ = sites.card.choose d * ((sites.card.choose d) ^ rounds *
                (remainingQueries (queries \ coveredQueries queries mask) rest).card) := by ac_rfl
          _ ≤ sites.card.choose d * ((sites.card.choose d - q.choose d) ^ rounds *
                (queries \ coveredQueries queries mask).card) := Nat.mul_le_mul_left _ hbound
          _ = (sites.card.choose d - q.choose d) ^ rounds *
                (sites.card.choose d * (queries \ coveredQueries queries mask).card) := by ac_rfl
          _ ≤ (sites.card.choose d - q.choose d) ^ rounds *
                ((sites.card.choose d - q.choose d) * queries.card) := Nat.mul_le_mul_left _ hstep
          _ = _ := by ac_rfl

private def countedArgmax {A : Type*} (score : A → ℕ) (items : List A) :
    Option A × ℕ :=
  items.foldl (fun (best, calls) item =>
    (List.argAux (fun a b => score b < score a) best item,
      calls + if best.isSome then 2 else 0)) (none, 0)


/-- Run the greedy catalog with an explicit count of candidate–query containment tests.
Each score scans the current pool once. Removing the selected mask scans it once more. -/
def runGreedyMasksCounted {S : Type*} [DecidableEq S] (candidates : List (Finset S)) :
    ℕ → Finset (Finset S) → List (Finset S) × ℕ
  | 0, _ => ([], 0)
  | rounds + 1, queries =>
    let (best, calls) := countedArgmax (fun mask => (coveredQueries queries mask).card) candidates
    match best with
    | none => ([], calls * queries.card)
    | some mask =>
      let (masks, tests) := runGreedyMasksCounted candidates rounds (dropCovered queries mask)
      (mask :: masks, tests + (calls + 1) * queries.card)


private theorem maskCandidates_toFinset {S : Type*} [DecidableEq S]
    (sites : List S) (hn : sites.Nodup) (q : ℕ) :
    (maskCandidates sites q).toFinset = sites.toFinset.powersetCard q := by
  ext query
  rw [List.mem_toFinset, mem_maskCandidates sites hn]

/-- Run the fixed-round construction for all queries on an ordered list of sites. -/
def runLocalMaskCatalog {S : Type*} [DecidableEq S] (sites : List S)
    (q d rounds : ℕ) : List (Finset S) :=
  runGreedyMasks (maskCandidates sites d) rounds (maskCandidates sites q).toFinset

theorem runLocalMaskCatalog_covers {S : Type*} [DecidableEq S] (sites : List S)
    (hn : sites.Nodup) (q d rounds : ℕ) (hd : d ≤ sites.length)
    (budget : (sites.length.choose d - q.choose d) ^ rounds * sites.length.choose q <
      (sites.length.choose d) ^ rounds) :
    let masks := runLocalMaskCatalog sites q d rounds
    masks.length = rounds ∧
      (∀ mask ∈ masks, mask ∈ sites.toFinset.powersetCard d) ∧
      (∀ query ∈ sites.toFinset.powersetCard q, ∃ mask ∈ masks, mask ⊆ query) := by
  let queries := sites.toFinset.powersetCard q
  have hcard := List.toFinset_card_of_nodup hn
  have hd' : d ≤ sites.toFinset.card := hcard.symm ▸ hd
  obtain ⟨hlen, hmasks, hbound⟩ := runGreedyMasks_bound sites.toFinset q d hd' rounds
    queries (fun _ hm => Finset.mem_powersetCard.mp hm) (maskCandidates sites d)
    (fun m => mem_maskCandidates sites hn d m)
  rw [hcard, show queries.card = sites.length.choose q by
    simp [queries, Finset.card_powersetCard, hcard]] at hbound
  simp only [runLocalMaskCatalog, maskCandidates_toFinset sites hn]
  refine ⟨hlen, hmasks, ?_⟩
  intro query hq
  by_contra hmiss
  have keep : ∀ (pool : Finset (Finset S)) (masks : List (Finset S)),
      query ∈ pool → (¬ ∃ mask ∈ masks, mask ⊆ query) →
      query ∈ remainingQueries pool masks := by
    intro pool masks
    induction masks generalizing pool with
    | nil => intro h _; exact h
    | cons mask rest ih =>
      intro hpool hnone
      apply ih
      · refine Finset.mem_sdiff.mpr ⟨hpool, ?_⟩
        intro hc
        exact hnone ⟨mask, List.mem_cons_self, (Finset.mem_filter.mp hc).2⟩
      · intro ⟨m, hm, hsub⟩
        exact hnone ⟨m, List.mem_cons_of_mem _ hm, hsub⟩
  have hpos := Finset.card_pos.mpr ⟨query, keep queries _ hq hmiss⟩
  have hmul := Nat.mul_le_mul_left ((sites.length.choose d) ^ rounds) (show 1 ≤ _ from hpos)
  rw [Nat.mul_one] at hmul
  exact (not_lt_of_ge (hmul.trans hbound)) budget



private theorem mask_budget_of_log (M L Q r : ℕ)
    (hLM : L ≤ M) (hLnat : 0 < L)
    (hceil : (M : ℝ) / L * Real.log (Q + 1) ≤ (r : ℝ)) :
    (M - L) ^ r * Q < M ^ r := by
  have hM : 0 < (M : ℝ) := by exact_mod_cast hLnat.trans_le hLM
  have hL : 0 < (L : ℝ) := by exact_mod_cast hLnat
  have hr : Real.log (Q + 1) ≤ (r : ℝ) * (L / M) := by
    have h := mul_le_mul_of_nonneg_right hceil (div_pos hL hM).le
    calc
      Real.log (Q + 1) = (M : ℝ) / L * Real.log (Q + 1) * (L / M) := by
        field_simp
      _ ≤ _ := h
  have hfrac : 0 ≤ (1 - (L : ℝ) / M) := by
    apply sub_nonneg.mpr
    exact (div_le_one hM).mpr (by exact_mod_cast hLM)
  have hpow : (1 - (L : ℝ) / M) ^ r ≤ Real.exp (-(Real.log (Q + 1))) := by
    calc
      _ ≤ (Real.exp (-(L : ℝ) / M)) ^ r := by
        apply pow_le_pow_left₀ hfrac
        have h := Real.add_one_le_exp (-(L : ℝ) / M)
        rw [neg_div] at h ⊢
        linarith
      _ ≤ _ := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        rw [neg_div, mul_neg]
        exact neg_le_neg hr
  have hratio : ((M - L : ℕ) : ℝ) / M = 1 - (L : ℝ) / M := by
    rw [Nat.cast_sub hLM, sub_div, div_self hM.ne']
  have hstrict : (((M - L : ℕ) : ℝ) / M) ^ r * (Q : ℝ) < 1 := by
    rw [hratio]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg Q))
    rw [Real.exp_neg, Real.exp_log (by positivity : 0 < (Q : ℝ) + 1),
      inv_mul_eq_div]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  rw [div_pow, div_mul_eq_mul_div, div_lt_one (pow_pos hM _)] at hstrict
  exact_mod_cast hstrict



/-- Adding the next shell multiplies the prefix ratio by the residual ratio. -/
theorem mask_ratio_step (n h a b : ℕ) (hab : a ≤ b) (hbh : b ≤ h) :
    ((n.choose a : ℝ) / h.choose a) *
      (((n - a).choose (b - a) : ℝ) / (h - a).choose (b - a)) =
      (n.choose b : ℝ) / h.choose b := by
  have ha : (h.choose a : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (hab.trans hbh)).ne'
  have hb : (h.choose b : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hbh).ne'
  have hr : ((h - a).choose (b - a) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.sub_le_sub_right hbh a)).ne'
  have hn' : (n.choose b : ℝ) * b.choose a =
      (n.choose a : ℝ) * (n - a).choose (b - a) := by
    exact_mod_cast Nat.choose_mul (n := n) hab
  have hh' : (h.choose b : ℝ) * b.choose a =
      (h.choose a : ℝ) * (h - a).choose (b - a) := by
    exact_mod_cast Nat.choose_mul (n := h) hab
  rw [div_mul_div_comm, ← hn', ← hh']
  have hc : (b.choose a : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hab).ne'
  field_simp

private theorem log_query_count_bound (n q : ℕ) :
    Real.log ((n.choose q : ℝ) + 1) ≤ (n : ℝ) + 1 := by
  let Q : ℝ := n.choose q
  have hQ : Q + 1 ≤ (2 : ℝ) ^ (n+1) := by
    have hu : Q ≤ (2 : ℝ) ^ n := by dsimp [Q]; exact_mod_cast Nat.choose_le_two_pow n q
    have hv : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    linarith
  have hlog : Real.log (Q + 1) ≤ (n : ℝ) + 1 := by
    calc
      _ ≤ Real.log ((2 : ℝ) ^ (n+1)) := Real.log_le_log (by dsimp [Q]; positivity) hQ
      _ ≤ _ := by
        rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
        have ht : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        exact mul_le_of_le_one_right (by positivity) ht
  exact hlog


/-- An integer budget for the greedy catalog on a local block. -/
def localMaskRounds (n q d : ℕ) : ℕ :=
  n.choose d * (n + 1) / q.choose d + 1

theorem localMaskRounds_bounds (n q d : ℕ) (hd : d ≤ q) (hq : q ≤ n) :
    let r := localMaskRounds n q d
    (n.choose d - q.choose d) ^ r * n.choose q < (n.choose d) ^ r ∧
    (r : ℝ) ≤ (n + 2) * ((n.choose d : ℝ) / q.choose d) := by
  let M := n.choose d
  let L := q.choose d
  let X := M * (n + 1)
  let r := X / L + 1
  change (M - L) ^ r * n.choose q < M ^ r ∧
    (r : ℝ) ≤ (n + 2) * ((M : ℝ) / L)
  have hLM : L ≤ M := Nat.choose_le_choose d hq
  have hLn : 0 < L := Nat.choose_pos hd
  have hL : 0 < (L : ℝ) := by exact_mod_cast hLn
  have hMn : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
  have hlow : X ≤ r * L := by
    have he := Nat.div_add_mod X L
    have hm := Nat.mod_lt X hLn
    dsimp [r]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (X / L) L]
    omega
  have hupp : (X / L) * L ≤ X := Nat.div_mul_le_self _ _
  have hlowR : (M : ℝ) * (n + 1) ≤ (r : ℝ) * L := by
    exact_mod_cast hlow
  have huppR : ((X / L : ℕ) : ℝ) * L ≤ (M : ℝ) * (n + 1) := by
    exact_mod_cast hupp
  have hLMR : (L : ℝ) ≤ M := by exact_mod_cast hLM
  constructor
  · apply mask_budget_of_log M L _ r hLM hLn
    calc
      _ ≤ ((M : ℝ) / L) * (n + 1) :=
        mul_le_mul_of_nonneg_left (log_query_count_bound n q) (div_nonneg hMn hL.le)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        exact (div_le_iff₀ hL).mpr hlowR
  · rw [← mul_div_assoc]
    apply (le_div_iff₀ hL).mpr
    dsimp only [r]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    nlinarith

/-- The local covering algorithm with its automatically chosen integer budget. -/
def buildLocalMaskCatalog {S : Type*} [DecidableEq S] (sites : List S)
    (q d : ℕ) : List (Finset S) :=
  runLocalMaskCatalog sites q d (localMaskRounds sites.length q d)

theorem buildLocalMaskCatalog_spec {S : Type*} [DecidableEq S] (sites : List S)
    (hn : sites.Nodup) (q d : ℕ) (hd : d ≤ q) (hq : q ≤ sites.length) :
    let masks := buildLocalMaskCatalog sites q d
    (masks.length : ℝ) ≤ (sites.length + 2) *
      ((sites.length.choose d : ℝ) / q.choose d) ∧
      (∀ mask ∈ masks, mask ∈ sites.toFinset.powersetCard d) ∧
      (∀ query ∈ sites.toFinset.powersetCard q, ∃ mask ∈ masks, mask ⊆ query) := by
  obtain ⟨hbudget, hsize⟩ := localMaskRounds_bounds sites.length q d hd hq
  obtain ⟨hlen, hmem, hcover⟩ := runLocalMaskCatalog_covers sites hn q d
    (localMaskRounds sites.length q d) (hd.trans hq) hbudget
  dsimp only [buildLocalMaskCatalog]
  exact ⟨by rw [hlen]; exact hsize, hmem, hcover⟩

theorem localMaskRounds_le (n q d : ℕ) :
    localMaskRounds n q d ≤ (n + 2) * 2 ^ n := by
  have hm := Nat.choose_le_two_pow n d
  have hd := Nat.div_le_self (n.choose d * (n + 1)) (q.choose d)
  have ht := Nat.mul_le_mul_right (n + 1) hm
  have hone : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
  unfold localMaskRounds
  calc
    _ ≤ 2 ^ n * (n + 1) + 1 := Nat.add_le_add_right (hd.trans ht) 1
    _ ≤ 2 ^ n * (n + 1) + 2 ^ n := Nat.add_le_add_left hone _
    _ = _ := by ring



/-- Extend a parent using the ordered list of remaining sites. -/
def buildMaskChildren {S : Type*} [DecidableEq S] (sites : List S) (parent : Finset S)
    (h b : ℕ) : List (Finset S) :=
  (buildLocalMaskCatalog (sites.filter (fun x => x ∉ parent))
    (h - parent.card) (b - parent.card)).map (fun shell => parent ∪ shell)

theorem buildMaskChildren_spec {S : Type*} [DecidableEq S]
    (sites : List S) (hn : sites.Nodup) (parent : Finset S) (h b : ℕ)
    (hp : parent ⊆ sites.toFinset)
    (hab : parent.card ≤ b) (hbh : b ≤ h) (hhn : h ≤ sites.toFinset.card) :
    let children := buildMaskChildren sites parent h b
    (children.length : ℝ) ≤ (sites.toFinset.card + 2) *
      (((sites.toFinset.card - parent.card).choose (b - parent.card) : ℝ) /
        (h - parent.card).choose (b - parent.card)) ∧
    (∀ child ∈ children, parent ⊆ child ∧ child ⊆ sites.toFinset ∧ child.card = b) ∧
    (∀ query ⊆ sites.toFinset, query.card = h → parent ⊆ query →
      ∃ child ∈ children, child ⊆ query) := by
  let rest := sites.filter (fun x => x ∉ parent)
  have hr : rest.Nodup := hn.filter _
  have heq : rest.toFinset = sites.toFinset \ parent := by
    ext x
    simp [rest]
  have hc : rest.length = sites.toFinset.card - parent.card := by
    rw [← List.toFinset_card_of_nodup hr, heq, Finset.card_sdiff_of_subset hp]
  obtain ⟨hlength, hshells, hcover⟩ := buildLocalMaskCatalog_spec rest hr
    (h - parent.card) (b - parent.card) (Nat.sub_le_sub_right hbh _) (by
      rw [hc]
      exact Nat.sub_le_sub_right hhn _)
  dsimp only [buildMaskChildren]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_map]
    rw [hc] at hlength
    refine hlength.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    gcongr
    exact Nat.sub_le ..
  · intro child hchild
    obtain ⟨shell, hs, rfl⟩ := List.mem_map.mp hchild
    obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp (by simpa only [heq] using hshells shell hs)
    refine ⟨Finset.subset_union_left, Finset.union_subset hp (hsub.trans Finset.sdiff_subset), ?_⟩
    rw [Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_right hsub Finset.sdiff_disjoint.symm), hc]
    omega
  · intro query hquery hc hparent
    obtain ⟨shell, hs, hsub⟩ := hcover (query \ parent) (by
      rw [heq, Finset.mem_powersetCard, Finset.card_sdiff_of_subset hparent, hc]
      exact ⟨fun x hx => Finset.mem_sdiff.mpr
        ⟨hquery (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩, rfl⟩)
    exact ⟨parent ∪ shell, List.mem_map_of_mem hs,
      Finset.union_subset hparent (hsub.trans Finset.sdiff_subset)⟩


private theorem flatMap_length_bound {A B : Type*} (items : List A) (f : A → List B)
    (bound : ℝ) (hf : ∀ x ∈ items, ((f x).length : ℝ) ≤ bound) :
    ((items.flatMap f).length : ℝ) ≤ items.length * bound := by
  induction items with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul]
    have hx := hf x List.mem_cons_self
    have ht := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    linarith

/-- Enumerate all mask histories in the requested layer, retaining their ancestors. -/
def buildNestedMaskCatalog {S : Type*} [DecidableEq S]
    (sites : List S) (h : ℕ) (sizes : ℕ → ℕ) :
    ℕ → List (Finset S × List (Finset S))
  | 0 => [(∅, [])]
  | depth + 1 => (buildNestedMaskCatalog sites h sizes depth).flatMap fun parent =>
    (buildMaskChildren sites parent.1 h (sizes (depth + 1))).map
      (fun child => (child, parent.1 :: parent.2))

/-- Build a covering list of full histories. A history stores its current mask followed
by its ancestors, so separate branches remain separate in the count. -/
theorem buildNestedMaskCatalog_spec {S : Type*} [DecidableEq S]
    (orderedSites : List S) (hn : orderedSites.Nodup) (h : ℕ)
    (hh : h ≤ orderedSites.toFinset.card)
    (sizes : ℕ → ℕ) (hzero : sizes 0 = 0) (hmono : Monotone sizes)
    (depth : ℕ) (hsize : sizes depth ≤ h) :
    let sites := orderedSites.toFinset;
    let paths := buildNestedMaskCatalog orderedSites h sizes depth;
    (paths.length : ℝ) ≤ (sites.card + 2 : ℝ) ^ depth *
      ((sites.card.choose (sizes depth) : ℝ) / h.choose (sizes depth)) ∧
    (∀ path ∈ paths, path.1 ⊆ sites ∧ path.1.card = sizes depth ∧
      path.2.length = depth ∧
      (path.1 :: path.2).IsChain (fun child parent => parent ⊆ child)) ∧
    (∀ query ⊆ sites, query.card = h → ∃ path ∈ paths, path.1 ⊆ query) := by
  let sites := orderedSites.toFinset
  induction depth with
  | zero =>
    refine ⟨by simp [hzero, buildNestedMaskCatalog], ?_, ?_⟩
    · simp [hzero, buildNestedMaskCatalog]
    · intro query _ _
      exact ⟨(∅, []), by simp [buildNestedMaskCatalog], Finset.empty_subset _⟩
  | succ depth ih =>
    have had := hmono (Nat.le_succ depth)
    let paths := buildNestedMaskCatalog orderedSites h sizes depth;
    obtain ⟨hlength, hpaths, hcover⟩ := ih (had.trans hsize)
    let children (p : Finset S × List (Finset S)) :=
      buildMaskChildren orderedSites p.1 h (sizes (depth + 1))
    have hspec (p) (hp : p ∈ paths) :=
      buildMaskChildren_spec orderedSites hn p.1 h (sizes (depth + 1))
        (hpaths p hp).1 ((hpaths p hp).2.1 ▸ had) hsize hh
    let extend (p : Finset S × List (Finset S)) :=
      (children p).map (fun child => (child, p.1 :: p.2))
    have hnext : buildNestedMaskCatalog orderedSites h sizes (depth + 1) =
        paths.flatMap extend := rfl
    dsimp only
    rw [hnext]
    refine ⟨?_, ?_, ?_⟩
    · let ratio : ℝ := ((sites.card - sizes depth).choose
          (sizes (depth + 1) - sizes depth) : ℝ) /
        (h - sizes depth).choose (sizes (depth + 1) - sizes depth)
      have hcount := flatMap_length_bound paths extend
        ((sites.card + 2 : ℝ) * ratio) (fun p hp => by
          have ht := (hspec p hp).1
          rw [(hpaths p hp).2.1] at ht
          simpa only [extend, children, List.length_map] using ht)
      have ht := mask_ratio_step sites.card h (sizes depth) (sizes (depth + 1)) had hsize
      change ((sites.card.choose (sizes depth) : ℝ) / h.choose (sizes depth)) * ratio =
        _ at ht
      refine hcount.trans ((mul_le_mul_of_nonneg_right hlength
        (by dsimp [ratio]; positivity)).trans_eq ?_)
      rw [pow_succ, ← ht]
      ring
    · intro path hp
      obtain ⟨parent, hparent, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨child, hc, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hsub, hsites, hcard⟩ := (hspec parent hparent).2.1 child hc
      obtain ⟨_, _, hlength, hchain⟩ := hpaths parent hparent
      exact ⟨hsites, hcard, by simp [hlength], List.isChain_cons_cons.mpr ⟨hsub, hchain⟩⟩
    · intro query hquery hcard
      obtain ⟨parent, hp, hsub⟩ := hcover query hquery hcard
      obtain ⟨child, hc, hchild⟩ := (hspec parent hp).2.2 query hquery hcard hsub
      refine ⟨(child, parent.1 :: parent.2), List.mem_flatMap.mpr ⟨parent, hp, ?_⟩,
        hchild⟩
      exact List.mem_map_of_mem hc

private def localMaskStepCap (n : ℕ) : ℕ := 9 * (n + 2) * (2 ^ n) ^ 3

private def countedMaskChildren {S : Type*} [DecidableEq S] (sites : List S)
    (parent : Finset S) (h b : ℕ) : List (Finset S) × ℕ :=
  let rest := sites.filter (fun x => x ∉ parent)
  let q := h - parent.card
  let d := b - parent.card
  let (maskLists, maskSteps) := enumerateMaskSublistsCounted rest d
  let (queryLists, querySteps) := enumerateMaskSublistsCounted rest q
  let (shells, tests) := runGreedyMasksCounted (maskLists.map List.toFinset)
    (localMaskRounds rest.length q d) (queryLists.map List.toFinset).toFinset
  (shells.map (fun shell => parent ∪ shell), maskSteps + querySteps + tests)



/-- Instrument the same nested construction, counting subset enumeration and containment tests at all parents. -/
def buildNestedMaskCatalogCounted {S : Type*} [DecidableEq S]
    (sites : List S) (h : ℕ) (sizes : ℕ → ℕ) :
    ℕ → List (Finset S × List (Finset S)) × ℕ
  | 0 => ([(∅, [])], 0)
  | depth + 1 =>
    let (parents, priorTests) := buildNestedMaskCatalogCounted sites h sizes depth
    let expanded := parents.map fun parent =>
      let (children, tests) := countedMaskChildren sites parent.1 h (sizes (depth + 1))
      (children.map (fun child => (child, parent.1 :: parent.2)), tests)
    (expanded.flatMap Prod.fst, priorTests + (expanded.map Prod.snd).sum)



/-- Retrieve the first compatible history from the stored layer. -/
def findMaskHistory {S : Type*} [DecidableEq S] (query : Finset S)
    (paths : List (Finset S × List (Finset S))) : Option (Finset S × List (Finset S)) :=
  paths.find? (fun path => decide (path.1 ⊆ query))

theorem findMaskHistory_spec {S : Type*} [DecidableEq S] (sites : List S)
    (hn : sites.Nodup) (h : ℕ) (hh : h ≤ sites.toFinset.card)
    (sizes : ℕ → ℕ) (hzero : sizes 0 = 0) (hmono : Monotone sizes)
    (depth : ℕ) (hsize : sizes depth ≤ h)
    (query : Finset S) (hq : query ⊆ sites.toFinset) (hcard : query.card = h) :
    let paths := buildNestedMaskCatalog sites h sizes depth
    ∃ path, findMaskHistory query paths = some path ∧ path ∈ paths ∧ path.1 ⊆ query := by
  let paths := buildNestedMaskCatalog sites h sizes depth
  obtain ⟨_, _, hcover⟩ := buildNestedMaskCatalog_spec sites hn h hh sizes hzero hmono depth hsize
  obtain ⟨witness, hw, hsub⟩ := hcover query hq hcard
  cases he : findMaskHistory query paths with
  | none =>
    have hn := List.find?_eq_none.mp he witness hw
    simp [hsub] at hn
  | some path =>
    exact ⟨path, he, List.mem_of_find?_eq_some he,
      of_decide_eq_true (List.find?_some (p := fun (p : Finset S × List (Finset S)) => decide (p.1 ⊆ query)) he)⟩


/-- A block's index refers to a list position, preserving duplicate endpoints and histories. -/
abbrev BlockMaskIndex {I S : Type*} [DecidableEq S] (sites : I → List S)
    (h : I → ℕ) (sizes : I → ℕ → ℕ) (depth : ℕ) :=
  ∀ i, Fin (buildNestedMaskCatalog (sites i) (h i) (sizes i) depth).length



end APSP.PriceCertificate

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Mixture sub-skeleton, layer 2: the local owner system of one unit

A *unit* is one small block of sites `Fin n` inside one geometric part. Every request query
has exactly `h` private sites in it (`UnitSpec`). This file fixes the combinatorial objects
that realize one menu action on one unit for one numerical profile.

* **Nested catalog.** `UnitSpec.catalog t` is the proved greedy catalog
  `buildNestedMaskCatalog` of `MaskCatalog`, with full histories. A query takes the first
  full-depth history inside its private set (`fullPath`). Its shells are the differences of
  successive levels, and the last shell is the rest of the private set.
* **Marginal table.** An action of depth `j` erases level `j` (`erased`). A base's key in the
  table of prefix `p` (`rawKey`) keeps the base outside the erased mask, plus the number of
  resolved sites in every erased shell. Every base with that key accepts the same queries
  (`KeyInc`). This is the key-determines property.
* **Per-shell owners.** An owner word `ω` refines a key by resolving exactly `w d` more sites
  in every visible shell `d ≥ j` (`Eligible`). The rates `w` come from the action's owner
  vector and the profile. The group of `(p,ω)` holds the keys below `ω` (`KeyFits`).
* **Sampled cover.** `S p` is a list of owner words. The owner of an incidence is the first
  eligible word (`firstOwner`), and the route of a query is every sampled word compatible with
  it (`RouteOK`).

`unitSys` packages this as a `MixSys`.

The key bound of
`unitSys_keys_le` holds. The eligible, copy and route counts are exactly the products of
binomials used in `unitSample_exists`.

Parts in this file (sizes in docstrings):
`UnitSpec.catalog_length_le` (S), `unitSys_correct` (M), `unitSys_keys_le` (S),
`unitSys_volume_le` (M; statement corrected, see its docstring), `unitSample_exists` (L).
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate
open scoped BigOperators
open Classical

noncomputable section

abbrev Ltr := Option (Bool × Bool)
abbrev Word (n : ℕ) := Fin n → Ltr

/-- Private sites of a word (`none`). -/
def privSet {n : ℕ} (w : Word n) : Finset (Fin n) := Finset.univ.filter fun i => w i = none

/-- Ordinary sites of a word. -/
def ordSet {n : ℕ} (w : Word n) : Finset (Fin n) := Finset.univ.filter fun i => w i ≠ none

/-- `AlignedDescends` on a unit: `b` keeps every ordinary label of `q`. -/
def MixDescends {n : ℕ} (q b : Word n) : Prop := ∀ i l, q i = some l → b i = some l

/-- Number of sites of `s` resolved (ordinary) in `b`. -/
def resolvedIn {n : ℕ} (s : Finset (Fin n)) (b : Word n) : ℕ := (s.filter fun i => b i ≠ none).card

theorem resolvedIn_le {n : ℕ} (s : Finset (Fin n)) (b : Word n) : resolvedIn s b ≤ n :=
  (Finset.card_le_univ _).trans (by simp)

/-- A mask history in the `MaskCatalog` convention: current mask and ancestors. -/
abbrev Hist (n : ℕ) := Finset (Fin n) × List (Finset (Fin n))

/-- Level `t` of a history of depth `depth` (level `depth` is the current mask). -/
def histLevel {n : ℕ} (depth : ℕ) (p : Hist n) (t : ℕ) : Finset (Fin n) :=
  if t = depth then p.1 else p.2.getD (depth-1-t) ∅

/-- The depth-`j` prefix of a depth-`depth` history. -/
def histTrunc {n : ℕ} (depth j : ℕ) (p : Hist n) : Hist n :=
  (histLevel depth p j, p.2.drop (depth-j))

/-- One unit: `n` sites, `h` query-private sites, `L` nested prefixes with cumulative mask
sizes `sizes` (`sizes t = ⌊m_t h⌋` for the witness prefixes `m_t`). -/
structure UnitSpec where
  n : ℕ
  h : ℕ
  L : ℕ
  sizes : ℕ → ℕ
  hzero : sizes 0 = 0
  hmono : Monotone sizes
  hsize : sizes L ≤ h
  hh : h ≤ n

namespace UnitSpec

variable (U : UnitSpec)

/-- The nested catalog of depth `t`, with histories. -/
def catalog (t : ℕ) : List (Hist U.n) :=
  buildNestedMaskCatalog (List.finRange U.n) U.h U.sizes t

/-- The query's full-depth history: the first one inside its private set. -/
def fullPath (q : Word U.n) : Option (Hist U.n) := findMaskHistory (privSet q) (U.catalog U.L)

/-- Size of shell `d` (`d < L`: between levels `d` and `d+1`; `d = L`: the rest). -/
def shellSize (d : Fin (U.L+1)) : ℕ :=
  if d.val < U.L then U.sizes (d.val+1) - U.sizes d.val else U.h - U.sizes U.L

/-- Shell `d` of a query (empty if the query has no history). -/
def shell (q : Word U.n) (d : Fin (U.L+1)) : Finset (Fin U.n) :=
  match U.fullPath q with
  | none => ∅
  | some p => if d.val < U.L then histLevel U.L p (d.val+1) \ histLevel U.L p d.val
      else privSet q \ p.1

/-- Resolved sites of `b` in every shell of `q`: the local numerical profile. -/
def profileOf (q b : Word U.n) : Fin (U.L+1) → ℕ := fun d => resolvedIn (U.shell q d) b

/-- Local incidences of profile `ρ`. -/
def Inc (ρ : Fin (U.L+1) → ℕ) (q b : Word U.n) : Prop :=
  (privSet q).card = U.h ∧ (U.fullPath q).isSome ∧ MixDescends q b ∧ U.profileOf q b = ρ

set_option linter.unusedVariables false in
/-- (S) Catalog size, from `buildNestedMaskCatalog_spec`:
`|catalog t| ≤ (n+2)^t · C(n, sizes t) / C(h, sizes t)`. -/
def catalog_length_le.stmt (t : ℕ) (ht : U.sizes t ≤ U.h) (_ :
    ((U.catalog t).length : ℝ) ≤
      ((U.n : ℝ)+2)^t * ((U.n.choose (U.sizes t) : ℝ) / U.h.choose (U.sizes t))) :
    Prop := True

end UnitSpec

/-- An action on a unit: depth `j` and the owner additions `w d` per shell (zero on erased
shells). `w d = ⌊u_d (s_d - ρ_d)⌋` for the action's owner rate `u_d`. -/
structure UnitAct (U : UnitSpec) where
  j : ℕ
  hj : j ≤ U.L
  w : Fin (U.L+1) → ℕ
  hw : ∀ d : Fin (U.L+1), d.val < j → w d = 0

namespace UnitAct

variable {U : UnitSpec} (A : UnitAct U)

/-- Depth-`j` prefixes (the marginal tables). -/
abbrev Pre : Type := Fin (U.catalog A.j).length

def pre (p : A.Pre) : Hist U.n := (U.catalog A.j).get p

/-- The erased mask of a prefix. -/
def erased (p : A.Pre) : Finset (Fin U.n) := (A.pre p).1

/-- Erased shell `d < j` of a prefix, from its history. -/
def pshell (p : A.Pre) (d : Fin (U.L+1)) : Finset (Fin U.n) :=
  histLevel A.j (A.pre p) (d.val+1) \ histLevel A.j (A.pre p) d.val

/-- The query's prefix: the depth-`j` truncation of its full history. -/
def prefixIdx (q : Word U.n) : Option A.Pre :=
  (U.fullPath q).bind fun p => (U.catalog A.j).finIdxOf? (histTrunc U.L A.j p)

/-- Raw marginal keys: the outside word and the erased-shell counts. -/
abbrev RawKey (U : UnitSpec) : Type := Word U.n × (Fin (U.L+1) → Fin (U.n+1))

/-- The marginal key of a base in the table of prefix `p`. -/
def rawKey (p : A.Pre) (b : Word U.n) : RawKey U :=
  (fun i => if i ∈ A.erased p then none else b i,
    fun d => if d.val < A.j then ⟨resolvedIn (A.pshell p d) b, Nat.lt_succ_of_le (resolvedIn_le _ _)⟩
      else 0)

/-- The key `κ` lies below the owner word `ω` with exactly `Σ w` unresolved sites, and has the
erased counts of profile `ρ`. -/
def KeyFits (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) (ω : Word U.n) (κ : RawKey U) : Prop :=
  (∀ i ∈ A.erased p, κ.1 i = none ∧ ω i = none) ∧ (∀ i l, κ.1 i = some l → ω i = some l) ∧
  (Finset.univ.filter fun i => κ.1 i = none ∧ ω i ≠ none).card = ∑ d, A.w d ∧
  (∀ d : Fin (U.L+1), d.val < A.j → (κ.2 d : ℕ) = ρ d) ∧ (∀ d : Fin (U.L+1), A.j ≤ d.val → κ.2 d = 0)

/-- `ω` is an eligible owner of the outside word `γ` for the query `q`: it resolves exactly
`w d` of `γ`'s private sites in every visible shell `d ≥ j`. -/
def Eligible (p : A.Pre) (q : Word U.n) (γ ω : Word U.n) : Prop :=
  (∀ i ∈ A.erased p, ω i = none) ∧ (∀ i l, γ i = some l → ω i = some l) ∧
  ∀ d : Fin (U.L+1), A.j ≤ d.val →
    ((U.shell q d).filter fun i => γ i = none ∧ ω i ≠ none).card = A.w d

/-- The key `κ` (of prefix `p`) is an incidence of profile `ρ` for `q`, decided from `κ`. -/
def KeyInc (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) (q : Word U.n) (κ : RawKey U) : Prop :=
  (privSet q).card = U.h ∧ (U.fullPath q).isSome ∧
  (∀ i ∉ A.erased p, ∀ l, q i = some l → κ.1 i = some l) ∧ (∀ i ∈ A.erased p, κ.1 i = none) ∧
  (∀ d : Fin (U.L+1), d.val < A.j → (κ.2 d : ℕ) = ρ d) ∧
  (∀ d : Fin (U.L+1), A.j ≤ d.val → resolvedIn (U.shell q d) κ.1 = ρ d)

/-- `ω` is routed for `q`: compatible with `q` and with `ρ d + w d` resolved sites in every
visible shell. -/
def RouteOK (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) (q ω : Word U.n) : Prop :=
  (∀ i ∈ A.erased p, ω i = none) ∧ MixDescends q ω ∧
  ∀ d : Fin (U.L+1), A.j ≤ d.val → resolvedIn (U.shell q d) ω = ρ d + A.w d

/-- Samples: one list of owner words per prefix. -/
abbrev Sample : Type := A.Pre → List (Word U.n)

/-- The first sampled eligible owner. -/
def firstOwner (S : A.Sample) (p : A.Pre) (q γ : Word U.n) : Option (Word U.n) :=
  (S p).find? fun ω => decide (A.Eligible p q γ ω)

/-- Sampled owner words of prefix `p`. -/
abbrev Smp (S : A.Sample) (p : A.Pre) : Type := {ω : Word U.n // ω ∈ (S p).toFinset}

/-- Groups: a sampled `(prefix, owner word)`, or the single junk group `none` (never
copied). Only sampled words are groups, so the group count is the sample size. -/
abbrev Grp (S : A.Sample) : Type := Option (Σ p : A.Pre, A.Smp S p)

def FitsG (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) : A.Grp S → RawKey U → Prop
  | none, _ => False
  | some ⟨p, ω⟩, κ => A.KeyFits ρ p ω.1 κ

def rawKeyG (S : A.Sample) : A.Grp S → Word U.n → RawKey U
  | none, _ => (fun _ => none, fun _ => 0)
  | some ⟨p, _⟩, b => A.rawKey p b

/-- The owner group of an incidence: the first eligible sampled word of its prefix. -/
def ownerG (S : A.Sample) (q b : Word U.n) : A.Grp S :=
  match A.prefixIdx q with
  | none => none
  | some p => match h : A.firstOwner S p q (A.rawKey p b).1 with
    | none => none
    | some ω => some ⟨p, ω, List.mem_toFinset.mpr (List.mem_of_find?_eq_some h)⟩

/-- The local owner system of action `A` at profile `ρ` with samples `S`. -/
def unitSys (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) : MixSys (Word U.n) (Word U.n) where
  G := A.Grp S
  fG := inferInstance
  dG := inferInstance
  K g := Option {κ : RawKey U // A.FitsG ρ S g κ}
  fK _ := inferInstance
  copied g b := A.FitsG ρ S g (A.rawKeyG S g b)
  key g b := if h : A.FitsG ρ S g (A.rawKeyG S g b) then some ⟨_, h⟩ else none
  owner q b := A.ownerG S q b
  select q g k := match k with
    | none => False
    | some κ => ∃ p ω, g = some ⟨p, ω⟩ ∧ A.prefixIdx q = some p ∧ A.KeyInc ρ p q κ.1 ∧
        A.firstOwner S p q κ.1.1 = some ω.1
  route q := match A.prefixIdx q with
    | none => ∅
    | some p => (Finset.univ.filter fun ω : A.Smp S p => A.RouteOK ρ p q ω.1).image
        fun ω => some ⟨p, ω⟩

/-- The sample covers profile `ρ`: every incidence has an eligible sampled owner. -/
def Covers (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) : Prop :=
  ∀ q b, U.Inc ρ q b → ∃ p, A.prefixIdx q = some p ∧ ∃ ω ∈ S p, A.Eligible p q (A.rawKey p b).1 ω

/-- Shape of the sampled words: private on the erased mask, with the ordinary count of a
routed word, `(n-h) + Σ_{d ≥ j} (ρ d + w d)`. -/
def Shaped (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) : Prop :=
  ∀ p, ∀ ω ∈ S p, (∀ i ∈ A.erased p, ω i = none) ∧
    (ordSet ω).card = (U.n-U.h) + ∑ d : Fin (U.L+1), if A.j ≤ d.val then ρ d + A.w d else 0

/-- Copies of a key in the sample of prefix `p`. -/
def copyCount (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (p : A.Pre) (κ : RawKey U) : ℕ :=
  ((S p).toFinset.filter fun ω => A.KeyFits ρ p ω κ).card

/-- Sampled owners routed for `q` under prefix `p`. -/
def routeCount (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (p : A.Pre) (q : Word U.n) : ℕ :=
  (Finset.univ.filter fun ω : A.Smp S p => A.RouteOK ρ p q ω.1).card

/-- Visible base-private mass `pout = Σ_{d ≥ j} (s_d - ρ_d)`. -/
def pout (ρ : Fin (U.L+1) → ℕ) : ℕ :=
  ∑ d : Fin (U.L+1), if A.j ≤ d.val then U.shellSize d - ρ d else 0

/-- Total owner additions. -/
def wsum : ℕ := ∑ d, A.w d

/-- Eligible owners of one incidence: `Π_{d ≥ j} C(s_d-ρ_d, w_d) · 4^{Σ w}`. -/
def eligCount (ρ : Fin (U.L+1) → ℕ) : ℕ :=
  (∏ d : Fin (U.L+1), if A.j ≤ d.val then (U.shellSize d - ρ d).choose (A.w d) else 1) * 4^A.wsum

/-- Owner words above one key: `C(pout, Σ w) · 4^{Σ w}`. -/
def aboveCount (ρ : Fin (U.L+1) → ℕ) : ℕ := (A.pout ρ).choose A.wsum * 4^A.wsum

/-- Owner words compatible with one query: `Π_{d ≥ j} C(s_d, ρ_d+w_d) · 4^{Σ_{d≥j}(ρ_d+w_d)}`. -/
def compatCount (ρ : Fin (U.L+1) → ℕ) : ℕ :=
  (∏ d : Fin (U.L+1), if A.j ≤ d.val then (U.shellSize d).choose (ρ d + A.w d) else 1) *
    4^(∑ d : Fin (U.L+1), if A.j ≤ d.val then ρ d + A.w d else 0)

/-- The sampler's polynomial list factor. -/
def listFactor (V : UnitSpec) : ℕ := (V.n+2)^(V.L+8)

/-! ## Parts -/

set_option linter.unusedVariables false in
/-- (M) Correctness of the local system: with a covering, shaped sample the owner facts hold
for the local incidences of profile `ρ`. Content: the key determines incidence and owner
(`KeyInc`, `firstOwner` read only the key and the query); the erased shells of the prefix are
the query's first `j` shells (`histTrunc` of a nested history, `buildNestedMaskCatalog_spec`);
an eligible owner fits the key (private sites of a descendant lie in the shells). -/
def unitSys_correct.stmt (ρ : Fin (U.L+1) → ℕ) (S : A.Sample)
    (hcov : A.Covers ρ S) (hshape : A.Shaped ρ S) (_ :
    (A.unitSys ρ S).Correct (U.Inc ρ)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (S) Keys of a sampled group: a key below `ω` is fixed by which `Σ w` ordinary sites of `ω`
it unresolves, so `keys ≤ 1 + C(|ord ω|, Σ w)` (the `1` is the junk key `none`). -/
def unitSys_keys_le.stmt (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (hshape : A.Shaped ρ S)
    (p : A.Pre) (ω : Word U.n) (hω : ω ∈ S p) (_ :
    (A.unitSys ρ S).keys (some ⟨p, ⟨ω, List.mem_toFinset.mpr hω⟩⟩ : A.Grp S) ≤
      1 + ((U.n-U.h) + ∑ d : Fin (U.L+1), if A.j ≤ d.val then ρ d + A.w d else 0).choose A.wsum) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M) Table volume by double counting: summed over all groups, keys are at most
`2 · |prefixes| · (outside words) · (copies per key) + 1`. Outside words have `pout` private
sites among the `n - sizes j` unerased sites and a letter elsewhere, and the `+1` is the junk
group. Proved as `unitSys_volume_le_fixed`. The earlier statement
had no `hρ` and no `+1`, and was false (`unitSys_volume_le_false`). -/
def unitSys_volume_le.stmt (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (hshape : A.Shaped ρ S)
    (hρ : ∀ d, ρ d ≤ U.shellSize d) (Cmax : ℕ) (hcopy : ∀ p κ, A.copyCount ρ S p κ ≤ Cmax) (_ :
    (∑ g : A.Grp S, (A.unitSys ρ S).keys g) ≤
      2 * (U.catalog A.j).length *
        (((U.n-U.sizes A.j).choose (A.pout ρ)) * 4^(U.n-U.sizes A.j-A.pout ρ)) * Cmax + 1) :
    Prop := True


/-- The route of a query is the routed sample of its prefix. -/
theorem unitSys_route_card (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (q : Word U.n) (p : A.Pre)
    (hp : A.prefixIdx q = some p) :
    ((A.unitSys ρ S).route q).card ≤ A.routeCount ρ S p q := by
  change (match A.prefixIdx q with
    | none => ∅
    | some p => (Finset.univ.filter fun ω : A.Smp S p => A.RouteOK ρ p q ω.1).image
        fun ω => (some ⟨p, ω⟩ : A.Grp S)).card ≤ _
  rw [hp]
  exact Finset.card_image_le

end UnitAct

end
end APSPResearch.Mix


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Equations over the rationals with a complex solution also have a solution
over a finite extension of the rationals. -/
theorem exists_finite_extension_solution {σ : Type} [Finite σ]
    (S : Set (MvPolynomial σ ℚ)) (a : σ → ℂ)
    (ha : ∀ p ∈ S, MvPolynomial.aeval a p = 0) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ E), Module.Finite ℚ E ∧
      ∃ b : σ → E, ∀ p ∈ S, MvPolynomial.aeval b p = 0 := by
  classical
  let I := Ideal.span S
  have hker : I ≤ RingHom.ker (MvPolynomial.aeval a).toRingHom := by
    apply Ideal.span_le.2
    intro p hp
    exact RingHom.mem_ker.2 (ha p hp)
  have hproper : I ≠ ⊤ := by
    intro he
    have h1 : (1 : MvPolynomial σ ℚ) ∈ RingHom.ker (MvPolynomial.aeval a).toRingHom :=
      hker (he ▸ Submodule.mem_top)
    simp at h1
  obtain ⟨J, hJ, hIJ⟩ := Ideal.exists_le_maximal I hproper
  let E := MvPolynomial σ ℚ ⧸ J
  let : Field E := Ideal.Quotient.field J
  let : Algebra.FiniteType ℚ E :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ J) Ideal.Quotient.mk_surjective
  let b (i : σ) : E := Ideal.Quotient.mk J (MvPolynomial.X i)
  have hab : MvPolynomial.aeval b = Ideal.Quotient.mkₐ ℚ J := by
    ext i
    rw [MvPolynomial.aeval_X]
    rfl
  refine ⟨E, ‹Field E›, inferInstance, finite_of_finite_type_of_isJacobsonRing ℚ E, b, ?_⟩
  intro p hp
  rw [hab]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (hIJ (Ideal.subset_span hp))

/-- A complex rank witness for a rational tensor can be realized over a finite
extension of the rationals with the same number of summands. -/
theorem finiteTensorRankLE_exists_numberField {X Y Z : Type}
    [Fintype X] [Fintype Y] [Fintype Z] (T : X → Y → Z → ℚ) (r : ℕ)
    (h : FiniteTensorRankLE (fun x y z => algebraMap ℚ ℂ (T x y z)) r) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ E), Module.Finite ℚ E ∧
      FiniteTensorRankLE (fun x y z => algebraMap ℚ E (T x y z)) r := by
  classical
  obtain ⟨A, B, C, hcoef⟩ := (finiteTensorRankLE_iff _ _).1 h
  let σ := (Fin r × X) ⊕ ((Fin r × Y) ⊕ (Fin r × Z))
  let left (t : Fin r) (x : X) : σ := .inl (t,x)
  let middle (t : Fin r) (y : Y) : σ := .inr (.inl (t,y))
  let right (t : Fin r) (z : Z) : σ := .inr (.inr (t,z))
  let a : σ → ℂ := Sum.elim (fun p => A p.1 p.2)
    (Sum.elim (fun p => B p.1 p.2) (fun p => C p.1 p.2))
  let equation (x : X) (y : Y) (z : Z) : MvPolynomial σ ℚ :=
    (∑ t, MvPolynomial.X (left t x) * MvPolynomial.X (middle t y) *
      MvPolynomial.X (right t z)) - MvPolynomial.C (T x y z)
  let equations : Set (MvPolynomial σ ℚ) := Set.range (fun p : X × Y × Z =>
    equation p.1 p.2.1 p.2.2)
  have ha : ∀ p ∈ equations, MvPolynomial.aeval a p = 0 := by
    rintro _ ⟨⟨x,y,z⟩, rfl⟩
    simpa [equation, a, left, middle, right] using sub_eq_zero.2 (hcoef x y z).symm
  obtain ⟨E, fE, algE, finE, b, hb⟩ := exists_finite_extension_solution equations a ha
  let : Field E := fE
  let : Algebra ℚ E := algE
  refine ⟨E, fE, algE, finE, (finiteTensorRankLE_iff _ _).2 ?_⟩
  refine ⟨fun t x => b (left t x), fun t y => b (middle t y), fun t z => b (right t z), ?_⟩
  intro x y z
  have hh := hb (equation x y z) ⟨(x,y,z), rfl⟩
  exact (sub_eq_zero.1 (by simpa only [equation, map_sub, map_sum, map_mul,
    MvPolynomial.aeval_X, MvPolynomial.aeval_C] using hh)).symm

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

theorem h2q3wi_clk (n len mid T Lq c : ℕ) (hT : T ≤ 11*mid) (hL : mid+1 ≤ Lq) (hc : 1 ≤ c) (hn : n ≤ len) :
    60*T+50*n+len*(2*T+1)*((T+T)*40+100)+700 ≤ 23000*((len+1)*(Lq^2*c)) := by
  have h1 : 2*T+1 ≤ 22*Lq := by omega
  have h2 : (T+T)*40+100 ≤ 980*Lq := by omega
  have h3 : (2*T+1)*((T+T)*40+100) ≤ 22*Lq*(980*Lq) := Nat.mul_le_mul h1 h2
  have h4 : len*((2*T+1)*((T+T)*40+100)) ≤ len*(22*Lq*(980*Lq)) := Nat.mul_le_mul_left _ h3
  have h5 : Lq ≤ Lq^2 := by nlinarith
  have h6 : 1 ≤ Lq := by omega
  have h7 : Lq^2*1 ≤ Lq^2*c := Nat.mul_le_mul_left _ hc
  have h8 : (len+1)*(Lq^2) ≤ (len+1)*(Lq^2*c) := Nat.mul_le_mul_left _ (by omega)
  have h9 : len*(22*Lq*(980*Lq)) = 21560*(len*Lq^2) := by ring
  have h10 : len*Lq^2 ≤ (len+1)*Lq^2 := Nat.mul_le_mul_right _ (by omega)
  have h11 : 1 ≤ Lq^2 := Nat.one_le_pow _ _ h6
  have h12 : len+1 ≤ (len+1)*Lq^2 := Nat.le_mul_of_pos_right _ (by omega)
  have : len*(2*T+1)*((T+T)*40+100) = len*((2*T+1)*((T+T)*40+100)) := by ring
  nlinarith
theorem h2q3wi_pw (n T : ℕ) (hn : 1 ≤ n) (h : 2^T ≤ 65536*n^2) : 5^(T+T) ≤ (2*n)^132 := by
  have e : 5^(T+T) ≤ (2^T)^5 := by
    rw [← pow_mul, pow_add]
    calc 5^T*5^T = 25^T := by rw [← mul_pow]; norm_num
      _ ≤ 32^T := Nat.pow_le_pow_left (by norm_num) T
      _ = 2^(T*5) := by rw [show (32:ℕ) = 2^5 by norm_num, ← pow_mul, mul_comm]
  have h2 : (2^T)^5 ≤ (65536*n^2)^5 := Nat.pow_le_pow_left h 5
  have h3 : (65536*n^2)^5 = 2^80*n^10 := by
    rw [mul_pow, ← pow_mul, show (65536:ℕ) = 2^16 by norm_num, ← pow_mul]
  have h4 : 2^80*n^10 ≤ 2^132*n^132 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    (Nat.pow_le_pow_right hn (by norm_num))
  rw [mul_pow]
  omega

end Frontier
end APSPResearch

end
