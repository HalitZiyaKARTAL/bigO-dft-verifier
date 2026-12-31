import Submission.Sharp.UniformSets
import Submission.Sharp.UniformMono
import Submission.Sharp.ClusterCharge
import Submission.Sharp.ScheduleCapacity

set_option autoImplicit false

/-! # Binary registers and their ordinary natural number layout -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

def cubeCode (n : ℕ) : Cube n ≃ Fin (2^n) := finFunctionFinEquiv (n:=n) (m:=2)

theorem readBit {n : ℕ} (x : Cube n) (i : Fin n) :
    (cubeCode n x).val.testBit i = decide (x i = 1) := by
  have eq : (cubeCode n x).val / 2^i.val % 2 = (x i).val := by
    change ((finFunctionFinEquiv.symm (finFunctionFinEquiv (m:=2) (n:=n) x)) i).val = _
    exact congrArg (@Fin.val 2) (congrFun ((finFunctionFinEquiv (n:=n) (m:=2)).symm_apply_apply x) i)
  rw [Nat.testBit_eq_decide_div_mod_eq,eq]
  exact (show ∀ t : ZMod 2, decide (t.val = 1) = decide (t = 1) by decide) _

theorem flipCode {n : ℕ} (x : Cube n) (i : Fin n) :
    (cubeCode n (x + bit i)).val = (cubeCode n x).val ^^^ 2^i.val := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j < n
  · let t : Fin n := ⟨j,h⟩
    rw [Nat.testBit_xor,readBit _ t,readBit _ t,Nat.testBit_two_pow]
    by_cases e : t = i
    · have eq : j = i.val := congrArg Fin.val e
      rw [Pi.add_apply,show bit i t = 1 by simp [bit,e],eq]
      exact (show ∀ u : ZMod 2, decide (u+1=1) = (decide (u=1) ^^ decide (i.val=i.val))
        by simp; decide) _
    · have ne : j ≠ i.val := fun p => e (Fin.ext p)
      rw [Pi.add_apply]
      simp [bit,e,Ne.symm ne,t]
  · have high := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt h)
    rw [Nat.testBit_lt_two_pow ((cubeCode _ _).isLt.trans_le high),
      Nat.testBit_lt_two_pow ((Nat.xor_lt_two_pow (cubeCode _ x).isLt
        (Nat.pow_lt_pow_right (by decide) i.isLt)).trans_le high)]
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ}
    {X : ι → Type} {x : Space b X} {n : ι → ℕ} {f : κ → ι}

def Space.z2 : Space b (fun _ => ZMod 2) := Space.fin (.wc 2)

def Space.cube (h : b.PolyWord n) (cap : Small b.size fun i => 2^n i) :
    Space b (fun i => Cube (n i)) :=
  (Space.fin h).arr Space.z2 cap

structure ZWord (b : Bench mode ι) (u : ι → ZMod 2) : Prop where
  val : b.PolyWord fun i => (u i).val

namespace ZWord
variable {u v : ι → ZMod 2}

theorem zero : ZWord b (fun _ => 0) := ⟨.wc 0⟩
theorem one : ZWord b (fun _ => 1) := ⟨.wc 1⟩

theorem add (h : ZWord b u) (j : ZWord b v) : ZWord b (fun i => u i + v i) :=
  ⟨(h.val.add j.val).residue (.wc 2)⟩

theorem eq (h : ZWord b u) (j : ZWord b v) : b.Decides fun i => u i=v i :=
  (Decides.eq h.val j.val).of_iff fun _ => (show ∀ x y : ZMod 2, x = y ↔ x.val = y.val by decide) _ _

theorem branch {P : ι → Prop} [DecidablePred P] (p : b.Decides P)
    (h : ZWord b u) (j : ZWord b v) : ZWord b (fun i => if P i then u i else v i) :=
  ⟨(iteN p h.val j.val).congr fun i => by split <;> rfl⟩

theorem sum [∀ i, Fintype (X i)] {u : ∀ i, X i → ZMod 2}
    (x : Space b X) (h : ZWord x.scan (fun j => u j.1 j.2)) :
    ZWord b (fun i => ∑ t, u i t) := by
  refine ⟨((x.sum (v:=fun i t => (u i t).val) h.val).residue (.wc 2)).congr ?_⟩
  intro i
  rw [← ZMod.val_natCast (n:=2)]
  simp [Nat.cast_sum]
end ZWord

structure CubeWord (b : Bench mode ι) (u : ∀ i, Cube (n i)) : Prop where
  val : b.PolyWord fun i => (cubeCode (n i) (u i)).val

namespace CubeWord
variable {u v : ∀ i, Cube (n i)}

theorem via (h : CubeWord b u) (e : c.PolyReads b f) :
    CubeWord c (fun j => u (f j)) := ⟨draw e h.val⟩

theorem read (h : CubeWord b u) (hn : b.PolyWord n)
    (cap : Small b.size fun i => 2^n i) {j : ∀ i, Fin (n i)}
    (t : b.PolyWord fun i => (j i).val) : ZWord b (fun i => u i (j i)) :=
  ⟨Space.read (x:=Space.fin hn) (y:=Space.z2) (cap:=cap) (u:=j) (v:=u) h.val t⟩

theorem build (hn : b.PolyWord n) (cap : Small b.size fun i => 2^n i)
    (h : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
      ∀ j : ∀ i, Fin (n (f i)), c.PolyWord (fun i => (j i).val) →
        ZWord c (fun i => u (f i) (j i))) :
    CubeWord b u :=
  ⟨Space.build (x:=Space.fin hn) (y:=Space.z2) (cap:=cap) (v:=u) (fun e j v => (h e j v).val)⟩

theorem eq (h : CubeWord b u) (g : CubeWord b v) : b.Decides fun i => u i = v i :=
  (Decides.eq h.val g.val).of_iff fun _ => ((cubeCode _).apply_eq_iff_eq.symm.trans Fin.ext_iff)

theorem zero (hn : b.PolyWord n) (cap : Small b.size fun i => 2^n i) :
    CubeWord b (fun _ => 0 : ∀ i, Cube (n i)) :=
  build hn cap fun _ _ _ => ZWord.zero
end CubeWord
end
end Sharp.Uniform

/-! # Native boxes with a finite indexing convention -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset
open Pro9.B10.Q64
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 6500

def vector {n : ℕ} {X : Type} (e : X ≃ Fin n) (j : ℕ) :=
  if h : j < n then some (e.symm ⟨j,h⟩) else none

theorem vector_get {n : ℕ} {X : Type} (e : X ≃ Fin n) (x : X) :
    vector e (e x).val = some x := by simp [vector]
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
  {X : ι → Type} {x : Space b X} {a : ι → Head} {d k : ι → ℕ}
  {T : Transform X X}

theorem Does.native (h : GenHead b a) (inEq : ∀ i, (a i).inputs = x.n i)
    (outEq : ∀ i, (a i).outputs = x.n i) (within : ∀ i, (a i).Within (d i))
    (ok : ∀ i v u, (a i).act (fun j => (vector (x.id i) j).elim 0 v) (x.rank i u) = T i v u) :
    Does x x d T (fun i => (a i).price) := by
  let l i := vector (x.id i)
  let p (i : ι) (u : X i) : Fin (a i).outputs :=
    ⟨x.rank i u,by rw [outEq]; exact (x.id i u).isLt⟩
  have gen : Gen b x.rank (finRank fun i => (a i).outputs) (fun i => Plan.call (a i) (l i)) := by
    refine Gen.call h l ?_
    intro κ c f e j v bound
    have lo (t) : j t < x.n (f t) := (bound t).trans_eq (inEq _)
    let u (t : κ) := (x.id (f t)).symm ⟨j t,lo t⟩
    have seen : c.PolyWord (fun t => x.rank (f t) (u t)) :=
      v.congr fun t => by simp [Space.rank,u]
    exact (Mark.input (x:=Rank.via x.rank f) (u:=u) seen).congr fun t => by
      simp only [l,vector,dite_eq_left (lo t)]
      rfl
  refine ⟨_,gen.post p (fun _ _ v => v),fun i => ⟨?_,(Plan.call_within (within i) _).post _,?_⟩⟩
  · funext v u
    rw [Plan.post_eval,Plan.call_eval]
    exact ok i v u
  · rw [Plan.post_price,Plan.call_price]

theorem adj_act {n : ℕ} (v : Cube n → ℂ) (x : Cube n) :
    act (adj n) v x = ∑ i : Fin n, v (x + bit i) := by
  simp only [act,adj_apply,Rat.cast_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [sum_eq_single (x + bit i)]
  · simp [Binary.cancel_right]
  · intro y _ ne
    have h : x ≠ y + bit i := fun e => ne (by rw [e,Binary.cancel_right])
    simp [h]
  · simp

theorem cube_act (n : ℕ) (v : Cube n → ℂ) (x : Cube n) :
    (Head.cube n).act (fun j => (vector (cubeCode n) j).elim 0 v) (cubeCode n x) =
      act (adj n) v x := by
  change Venue.S (fun i => (vector (cubeCode n) ((cubeCode n x).val ^^^ 2^i)).elim (0:ℂ) v) n = _
  rw [range_sum,Finset.sum_range,adj_act]
  refine sum_congr rfl ?_
  intro i _
  rw [← flipCode,vector_get]
  rfl

theorem Per.cube (h : b.PolyWord k) (cap : Small b.size fun i => 2^k i) :
    Per (Space.cube h cap) d (fun i => adj (k i)) (fun i => (Y (k i))^46) :=
  Does.native (GenHead.cube h cap) (fun _ => rfl) (fun _ => rfl) (fun _ => trivial)
    (fun _ => cube_act _)
end
end Sharp.Uniform

/-! # Uniform relabelings and commutators on arrays of identical cells -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 7800
open Sites Cluster
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
    {X Z I : ι → Type} {x : Space b X} {z : Space b Z} {s : Space b I}
    {d W V : ι → ℕ} [∀ i, Fintype (X i)] [∀ i, Fintype (I i)]
    {cap : Small b.size fun i => x.n i ^ s.n i} {large : Small b.size fun i => z.n i ^ s.n i}

omit [∀ i, Fintype (X i)] in
theorem Func.arr {E : ∀ i, X i ≃ Z i} (h : Func x z (fun i => E i)) :
    Func (s.arr x cap) (s.arr z large)
        (fun i => (Equiv.refl (I i)).arrowCongr (E i)) := by
  constructor
  intro κ c f e u a
  apply Space.build (x:=s.via e) (y:=z.via e) (cap:=(large.reindex f).trans e.size)
    (v:=fun j => ((Equiv.refl _).arrowCongr (E (f j))) (u j))
  intro μ r g l v p
  let w := l.next e
  have seen := Space.read (x:=s.via w) (y:=x.via w) (cap:=(cap.reindex _).trans w.size)
    (u:=v) (v:=fun j => u (g j)) (draw l a) p
  exact h.get w _ seen
variable [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (I i)]
    {A B : Mat X X}

theorem Per.totalDiag {v : ∀ i, X i → ℚ}
    (h : x.scan.Computes sc fun j => (v j.1 j.2:ℂ)) :
    Per (s.arr x cap) d (fun i => total (I i) (Matrix.diagonal (v i))) (fun _ => 1) := by
  let w := s.arr x cap
  let p := s.via w.base
  let dy (i : ι) (u : I i → X i) := ∑ t, v i (u t)
  refine (Per.diag (x:=w) (v:=dy) ?_).congr fun _ => (total_diag ..).symm
  let e := p.base.next w.base
  have val := Space.read (x:=s.via e) (y:=x.via e) (cap:=cap.reindex _)
      (v:=fun j => j.1.2) (u:=Sigma.snd) (draw p.base w.token) p.token
  have r := x.select e _ val
  refine (p.sumScalar (v:=fun j t => (v j.1 (j.2 t):ℂ)) (pull r h)).congr fun i => ?_
  simp [dy]

theorem Per.totalBracket
    (h : Per (s.arr x cap) d (fun i => total (I i) (A i)) W)
    (g : Per (s.arr x cap) d (fun i => total (I i) (B i)) V) :
    Per (s.arr x cap) d (fun i => total (I i) (bracket (A i) (B i)))
        (fun i => W i+V i+(V i+W i)+1) :=
  ((h.mul g).sub (g.mul h)).congr fun _ => (total_bracket ..).symm

theorem Per.totalRelabel [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)]
    (h : Per (s.arr x cap) d (fun i => total (I i) (A i)) W)
    {E : ∀ i, X i ≃ Z i} (p : Func x z (fun i => E i)) {C : Mat Z Z}
    (q : ∀ i u v, C i (E i u) (E i v) = A i u v) :
    Per (s.arr z large) d (fun i => total (I i) (C i)) W := by
  refine (h.reindex (p.arr (large:=large)) p.arr).congr fun i => ?_
  have eq : C i = Matrix.reindex (E i) (E i) (A i) := by
    ext u v
    simpa [Matrix.reindex_apply] using q i ((E i).symm u) ((E i).symm v)
  rw [eq,total_reindex]
end
end Sharp.Uniform

/-! # A total of raw local adjacencies by flattening one cube -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 7800
open Stars Sites Pro9.B10.Q64
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
    {X : ι → Type} {x : Space b X} {k d : ι → ℕ}

theorem Per.rawTotal [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {h : b.PolyWord k} {small : Small b.size fun i => 2^k i}
    {full : Small b.size fun i => (2^k i*x.n i)^k i}
    (large : Small b.size fun i => 2^(k i*k i))
    (u : Small b.size fun i => x.n i^k i) :
    Per ((Space.fin h).arr ((Space.cube h small).prod x) full)
      d (fun i => total (Fin (k i)) (raw (k i) (X i))) (fun i => (Y (k i*k i))^46) := by
  let s := Space.fin h
  let r := Space.cube h small
  let a := Space.cube (h.mul h) large
  let z := s.arr x u
  let E i := flatten (X i) ((s.prod s).id i)
  have p : Func (a.prod z) (s.arr (r.prod x) full) (fun i => (E i).symm) := by
    constructor
    intro κ c f e v w
    have A := Space.fst (x:=a.via e) (y:=z.via e) (a:=v) w
    have B := Space.snd (x:=a.via e) (y:=z.via e) (a:=v) w
    refine Space.build (x:=s.via e) (y:=(r.prod x).via e) (cap:=(full.reindex f).trans e.size)
      (v:=fun i => (E (f i)).symm (v i)) ?_
    intro μ l g t j q
    let D := t.next e
    have X := Space.read (x:=s.via D) (y:=x.via D) (cap:=(u.reindex _).trans D.size)
      (v:=fun i => (v (g i)).2) (u:=j) (draw t B) q
    have C : CubeWord l (fun i => ((E (f (g i))).symm (v (g i)) (j i)).1) := by
      refine CubeWord.build (draw D h) ((small.reindex _).trans D.size) ?_
      intro ν b' g' t' y m
      let D' := t'.next D
      have H : CubeWord b' (fun i => (v (g (g' i))).1) := ⟨draw (t'.next t) A⟩
      exact H.read (draw D' (h.mul h)) ((large.reindex _).trans D'.size)
        (j:=fun i => (s.prod s).id _ (j (g' i),y i))
        (Space.pair (x:=s.via D') (y:=s.via D') (u:=fun i => j (g' i)) (v:=y) (draw t' q) m)
    exact Space.pair (x:=r.via D) (y:=x.via D)
      (u:=fun i => ((E (f (g i))).symm (v (g i)) (j i)).1)
      (v:=fun i => (v (g i)).2 (j i)) C.val X
  refine (((Per.cube (d:=d) (h.mul h) large).right z).perm (r:=E) (s:=E) p.inv p.inv).congr ?_
  intro i
  ext v w
  exact (raw_total ((s.prod s).id i) v w).symm
end
end Sharp.Uniform

/-! # Binary labels for leaves, the center, and the transfer port -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 7800
open Stars Pro9.B10.Q64

theorem light {k : ℕ} (hk : 0 < k) :
    4*k < 2^Y (4*k) ∧ 2^Y (4*k) ≤ 8*k := by
  refine ⟨Nat.lt_log2_self,?_⟩
  rw [Y, logK, Nat.pow_succ']
  have h := Nat.log2_self_le (show 4*k ≠ 0 by omega)
  omega

def paletteAux {k : ℕ} (hk : 0 < k) (p : Fin k) : Fin (2^Y (4*k)) :=
  ⟨p.val+1, by have := (light hk).1; omega⟩

theorem emptyLabel {n : ℕ} : (cubeCode n 0).val = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i<n
  · rw [readBit 0 (⟨i,h⟩:Fin n)]
    simp
  · rw [Nat.testBit_lt_two_pow ((cubeCode _ _).isLt.trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h)))]
    simp

def palette (k : ℕ) (hk : 0 < k) : Alphabet k (Y (4*k)) where
  leaf := ⟨fun p => (cubeCode _).symm (paletteAux hk p),
    fun _ _ h => Fin.ext (Nat.add_right_cancel (congrArg Fin.val ((cubeCode _).symm.injective h)))⟩
  star := (cubeCode _).symm ⟨k+1,by have := (light hk).1; omega⟩
  star_ne h := by
    have t := congrArg (fun u => (cubeCode _ u).val) h
    simp [emptyLabel] at t
  nz i h := by
    have t := congrArg (fun u => (cubeCode _ u).val) h
    simp [emptyLabel,paletteAux] at t
  different i h := by
    have t := congrArg (fun u => (cubeCode _ u).val) h
    simp [paletteAux] at t
    omega
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ}
    {k : ι → ℕ} {f : κ → ι}

structure Palette (b : Bench mode ι) (k : ι → ℕ) : Prop where
  count : b.PolyWord k
  pos : ∀ i, 0 < k i
  large : Small b.size fun i => 2^(k i*k i)

namespace Palette
variable (p : Palette b k)

include p in
theorem via (e : c.PolyReads b f) : Palette c (fun j => k (f j)) :=
  ⟨draw e p.count,fun _ => p.pos _,(p.large.reindex _).trans e.size⟩
include p in
theorem small : Small b.size fun i => 2^k i :=
  p.large.mono fun i => Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (p.pos i))
include p in
theorem bits : b.PolyWord fun i => Y (4*k i) := by
  have t := (WordIn.wc 4).mul p.count
  exact (t.logarithm t.small).add (.wc 1)
include p in
theorem many : Small b.size fun i => 2^Y (4*k i) :=
  ((Small.const b.size 8).mul p.count.small).mono fun i => (light (p.pos i)).2

def index := Space.fin p.count
def register := Space.cube p.count p.small
def labels := Space.cube p.bits p.many
abbrev L (i : ι) := palette (k i) (p.pos i)

theorem leaf {u : ∀ i, Fin (k i)} (h : b.PolyWord fun i => (u i).val) :
    CubeWord b (fun i => (p.L i).leaf (u i)) :=
  ⟨(h.add (.wc 1)).congr fun _ => by simp [L,palette,paletteAux]⟩

theorem star : CubeWord b (fun i => (p.L i).star) :=
  ⟨(p.count.add (.wc 1)).congr fun _ => by simp [L,palette]⟩
include p in
theorem zero : CubeWord b (fun _ => 0 : ∀ i, Cube (Y (4*k i))) :=
  CubeWord.zero p.bits p.many
end Palette
end
end Sharp.Uniform

/-! # Computing syndrome labels and decoding site coordinates -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 7800
open Stars Pro9.B10.Q64
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
    {k : ι → ℕ} {X : ι → Type}

namespace CubeWord
variable {u v : ∀ i, Cube (k i)}

theorem add (hu : CubeWord b u) (hv : CubeWord b v) (h : b.PolyWord k)
    (cap : Small b.size fun i => 2^k i) : CubeWord b (fun i => u i + v i) := by
  refine build h cap ?_
  intro κ c f e j z
  have n := draw e h
  have l := (cap.reindex f).trans e.size
  exact ((hu.via e).read n l (j:=j) z).add ((hv.via e).read n l (j:=j) z)

theorem branch {P : ι → Prop} [DecidablePred P] (p : b.Decides P)
    (hu : CubeWord b u) (hv : CubeWord b v) :
    CubeWord b (fun i => if P i then u i else v i) :=
  ⟨(iteN p hu.val hv.val).congr fun _ => by split <;> rfl⟩

theorem sum [∀ i, Fintype (X i)] {u : ∀ i, X i → Cube (k i)}
    (h : b.PolyWord k) (cap : Small b.size fun i => 2^k i)
    (x : Space b X) (hu : CubeWord x.scan (fun j => u j.1 j.2)) :
    CubeWord b (fun i => ∑ j, u i j) := by
  refine build h cap ?_
  intro κ c f e j w
  let y := x.via e
  let d := x.select (y.base.next e) Sigma.snd y.token
  have v := (hu.via d).read (draw (y.base.next e) h) ((cap.reindex _).trans (y.base.next e).size)
    (j:=fun z => j z.1) (draw y.base w)
  have t := ZWord.sum (u:=fun i a => u (f i) a (j i)) y v
  simpa only [Finset.sum_apply] using t

theorem single (h : b.PolyWord k) (cap : Small b.size fun i => 2^k i)
    {j : ∀ i, Fin (k i)} (w : b.PolyWord fun i => (j i).val) : CubeWord b (fun i => bit (j i)) := by
  refine build h cap ?_
  intro κ c f e p z
  exact ZWord.branch ((Decides.eq z (draw e w)).of_iff
    (Q:=fun i => p i = j (f i)) fun _ => Fin.ext_iff) ZWord.one ZWord.zero
end CubeWord

namespace Palette
variable (p : Palette b k) {u : ∀ i, Cube (k i)} {z : ∀ i, Cube (Y (4*k i))}

theorem checkBits (h : CubeWord b u) : CubeWord b (fun i => (p.L i).checkBits (u i)) := by
  let t := p.via p.index.base
  let w := (h.via p.index.base).read t.count t.small (j:=Sigma.snd) p.index.token
  exact CubeWord.sum p.bits p.many p.index (CubeWord.branch (w.eq ZWord.zero) t.zero
      (t.leaf (u:=Sigma.snd) p.index.token))

theorem correct (h : CubeWord b z) : CubeWord b (fun i => (p.L i).correct (z i)) := by
  let t := p.via p.index.base
  have w := t.leaf (u:=Sigma.snd) p.index.token
  exact CubeWord.sum p.count p.small p.index (CubeWord.branch (w.eq (h.via p.index.base))
    (CubeWord.single t.count t.small (j:=Sigma.snd) p.index.token)
    (CubeWord.zero t.count t.small))

def symbol (x : Space b X) := p.labels.prod (p.register.prod x)

theorem decode (x : Space b X) :
    Func (p.register.prod (p.labels.prod x)) (p.symbol x) (fun i => (p.L i).decode (X i)) := by
  constructor
  intro κ c f e u a
  let t := p.via e
  let r := x.via e
  have w : CubeWord c (fun i => (u i).1) :=
    ⟨Space.fst (x:=t.register) (y:=t.labels.prod r) (a:=u) a⟩
  have v := Space.snd (x:=t.register) (y:=t.labels.prod r) (a:=u) a
  have z : CubeWord c (fun i => (u i).2.1) :=
    ⟨Space.fst (x:=t.labels) (y:=r) (a:=fun i => (u i).2) v⟩
  have s := z.add (t.checkBits w) t.bits t.many
  have m := w.add (t.correct s) t.count t.small
  have l := Space.snd (x:=t.labels) (y:=r) (a:=fun i => (u i).2) v
  let q j := (t.L j).decode _ (u j)
  exact Space.pair (x:=t.labels) (y:=t.register.prod r) (u:=fun j => (q j).1)
    (v:=fun j => (q j).2) s.val
    (Space.pair (x:=t.register) (y:=r) (u:=fun j => (q j).2.1) (v:=fun j => (q j).2.2)
      m.val l)
end Palette
end
end Sharp.Uniform

/-! # Products of binary and ternary signs in setup arithmetic -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 7800
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
    {X : ι → Type} {x : Space b X}

def Sign (q : ℚ) := q = 0 ∨ q = 1 ∨ q = -1

theorem Weight.minusOnePow {n : ι → ℕ} (h : b.PolyWord n) :
    Weight b (fun i => (-1:ℚ)^n i) := by
  refine (branch (Decides.eq (h.residue (.wc 2)) (.wc 0)) one one.neg).congr fun i => ?_
  have v := Nat.mod_add_div (n i) 2
  conv_rhs => rw [← v,pow_add,pow_mul]
  rcases Nat.mod_two_eq_zero_or_one (n i) with e|e <;> simp [e]

theorem Weight.prod [∀ i, Fintype (X i)] {u : ∀ i, X i → ℚ} (x : Space b X)
    (h : Weight x.scan (fun j => u j.1 j.2)) (s : ∀ i a, Sign (u i a)) :
    Weight b (fun i => ∏ a, u i a) := by
  have z : Pred x (fun i t => u i t = 0) := Pred.ofScan h.isZero
  have p : Pred x (fun i t => u i t = -1) := Pred.ofScan (h.eq Weight.one.neg)
  refine (Weight.branch z.some Weight.zero (Weight.minusOnePow p.card)).congr fun i => ?_
  split
  next e =>
    obtain ⟨a,w⟩ := e
    exact (prod_eq_zero (mem_univ a) w).symm
  next e =>
    rw [← prod_const,prod_filter]
    refine prod_congr rfl fun j _ => ?_
    rcases s i j with m|m|m
    · exact (e ⟨j,m⟩).elim
    all_goals norm_num [m]

theorem Weight.signBit {u : ι → ZMod 2} (h : ZWord b u) :
    Weight b (fun i => Cluster.signBit (u i)) :=
  branch (h.eq ZWord.zero) one one.neg

theorem Weight.gammaSign {n : ι → ℕ} (h : b.PolyWord n) (cap : Small b.size fun i => 2^n i)
    {p : ∀ i, Fin (n i)} (v : b.PolyWord fun i => (p i).val)
    {u : ∀ i, Cube (n i)} (a : CubeWord b u) :
    Weight b (fun i => Cluster.gammaSign (p i) (u i)) := by
  let s := Space.fin h
  let z i (j : Fin (n i)) := if j < p i then Cluster.signBit (u i j) else 1
  have bit := (a.via s.base).read (draw s.base h) (cap.reindex Sigma.fst) (j:=Sigma.snd) s.token
  have lt : s.scan.Decides (fun j => j.2 < p j.1) := Decides.lt s.token (draw s.base v)
  have w : Weight s.scan (fun j => z j.1 j.2) := branch lt (signBit bit) one
  refine (prod (u:=z) s w ?_).congr ?_
  · intro i j
    unfold z Cluster.signBit
    split_ifs <;> simp [Sign]
  · intro i
    have eq : Iio (p i) = univ.filter (fun j => j < p i) := by ext; simp
    rw [Cluster.gammaSign,eq,prod_filter]
end
end Sharp.Uniform

/-! # Multiplying entries drawn from a fixed nine-letter rational alphabet -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 100000
set_option maxRecDepth 7800
open TinySearch (rational)

def Ink (x : ℚ) := ∃ d : Fin 9, rational d = x

theorem Ink.zero : Ink 0 := ⟨⟨4,by decide⟩,by norm_num [rational]⟩
theorem Ink.one : Ink 1 := ⟨⟨6,by decide⟩,by norm_num [rational]⟩

structure Slot.Inked {k L : ℕ} (s : Slot k L) : Prop where
  mono : ∀ i j, Ink (s.mono i j)
  coeff : ∀ t i j, Ink (s.P t i j)
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {n : ι → ℕ}

namespace Weight

theorem digit (d : Fin 9) : Weight b (fun _ => rational d) :=
  (pair (.wc d.val) (.wc 4) (.wc 2) (fun _ => by decide)).congr fun _ => by simp [rational]

theorem powerDigit (d : Fin 9) (h : b.PolyWord n) (cap : Small b.size fun i => 4^n i) :
    Weight b (fun i => (rational d)^n i) := by
  let m := if d.val < 4 then 4-d.val else d.val-4
  have small : m ≤ 4 := by unfold m;split <;> omega
  have u := powerPoly (.wc m) h (cap.mono fun _ => Nat.pow_le_pow_left small _)
  have v := powerPoly (.wc 2) h (cap.mono fun _ => Nat.pow_le_pow_left (by decide) _)
  have pos := pair u (.wc 0) v (fun _ => Nat.two_pow_pos _)
  by_cases lt : d.val < 4
  · have eq : rational d = (-1:ℚ) * ((m:ℚ)/2) := by
      rw [rational]
      simp only [m,lt,ite_true,Nat.cast_sub lt.le,Nat.cast_ofNat]
      ring
    exact ((minusOnePow h).mul pos).congr fun _ => by rw [eq,mul_pow];simp [div_pow]
  have eq : rational d = (m:ℚ)/2 := by
    simp [rational,m,lt,Nat.cast_sub (le_of_not_gt lt)]
  exact pos.congr fun _ => by simp [eq,div_pow]

theorem constProd {D : Type} [Fintype D] {u : ι → D → ℚ}
    (h : ∀ d, Weight b (fun i => u i d)) : Weight b (fun i => ∏ d, u i d) := by
  classical
  suffices ∀ s : Finset D, Weight b (fun i => ∏ d ∈ s, u i d) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (one (b:=b))
  | insert d s l ih => exact ((h d).mul ih).congr fun _ => (prod_insert l).symm

theorem prodInk {X : ι → Type} [∀ i, Fintype (X i)] {u : ∀ i, X i → ℚ}
    (x : Space b X) (h : Weight x.scan (fun j => u j.1 j.2))
    (ok : ∀ i a, Ink (u i a)) (cap : Small b.size fun i => 4^x.n i) :
    Weight b (fun i => ∏ t, u i t) := by
  have p (d : Fin 9) : Pred x (fun i a => rational d = u i a) :=
    Pred.ofScan ((digit d).eq h)
  have inject : Function.Injective rational := by
    intro i j e
    unfold rational at e
    apply Fin.ext
    have eq : (i.val:ℚ) = j.val := by linarith
    exact_mod_cast eq
  let count (i : ι) (d : Fin 9) := (univ.filter fun t => rational d = u i t).card
  have z (d : Fin 9) : Weight b (fun i => (rational d)^count i d) :=
    powerDigit d (p d).card (cap.mono fun i => Nat.pow_le_pow_right (by decide)
      ((card_le_univ _).trans (x.card i).le))
  refine (constProd (u:=fun i d => (rational d)^count i d) z).congr fun i => ?_
  unfold count
  simp_rw [← prod_const,prod_filter]
  rw [prod_comm]
  apply prod_congr rfl
  intro a _
  obtain ⟨d,e⟩ := ok i a
  rw [← e]
  simp [inject.eq_iff]
end Weight
end
end Sharp.Uniform
