import Submission.Sharp.CyclicCache
import Submission.Sharp.CyclicStripe

set_option autoImplicit false

/-! # Binary spectator axes -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
open Sharp.Uniform
open Finset
open DigitArith

def H (w : ℕ) : IdxMat := axisKron (fun _ => 2) (fun _ => powMat (knot 2)) w

theorem H_bit (i j : ℕ) :
    ∑ b ∈ range 2, knot 2 ^ (i%2*b) * knot 2 ^ (b*(j%2)) =
      if i%2 = j%2 then 2 else 0 := by
  have a : i%2=0 ∨ i%2=1 := by omega
  have b : j%2=0 ∨ j%2=1 := by omega
  rcases a with a|a <;> rcases b with b|b <;> norm_num [sum_range_succ,knot_two,a,b]

theorem H_square (w i j : ℕ) (p : i < 2^w) (q : j < 2^w) :
    ∑ k ∈ range (2^w), H w i k * H w k j = if i=j then ((2^w:ℕ):ℂ) else 0 := by
  induction w generalizing i j with
  | zero =>
    have : i = j := by simp at p q; omega
    simp [H,axisKron,this]
  | succ w ih =>
    rw [pow_succ] at p q ⊢
    rw [sum_blocks]
    have e (k : ℕ) :
        ∑ b ∈ range 2, H (w+1) i (k*2+b) * H (w+1) (k*2+b) j =
          H w (i/2) k * H w k (j/2) * (if i%2=j%2 then 2 else 0) := by
      rw [← H_bit,mul_sum]
      refine sum_congr rfl ?_
      intro b hb
      have t := mem_range.mp hb
      simp only [H,axisKron,powMat,div_join t,mod_join t]
      ring
    simp_rw [e]
    rw [← sum_mul,ih _ _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr p)
      ((Nat.div_lt_iff_lt_mul (by decide)).mpr q)]
    by_cases t : i = j
    · simp [t]
    by_cases l : i/2=j/2
    · have v : i%2≠j%2 := by omega
      simp [v,t]
    simp [l,t]

def binary (w : ℕ) : Shape := ⟨w,fun _ => 2,fun _ _ => le_rfl⟩

@[simp] theorem binary_N (w : ℕ) : (binary w).N = 2^w := by
  simp [binary,Shape.N,Shape.extent_prod]

theorem tensor_binary (w : ℕ) (x : Line) (i : ℕ) :
    tensor (binary w).r (binary w).l x i = ∑ k ∈ range (2^w), H w i k * x k := by
  unfold tensor idxApply
  rw [RAM.range_sum,← binary_N w]
  rfl

theorem binary_cancel (w : ℕ) (x : Line) (i : ℕ) (hi : i < 2^w) :
    ((2^w:ℕ):ℂ)⁻¹ * tensor (binary w).r (binary w).l
      (fun j => ∑ k ∈ range (2^w), H w j k * x k) i = x i := by
  rw [tensor_binary]
  simp_rw [mul_sum]
  rw [sum_comm]
  have t (k : ℕ) (hk : k ∈ range (2^w)) :
      ∑ j ∈ range (2^w), ((2^w:ℕ):ℂ)⁻¹ * (H w i j * (H w j k * x k)) =
        if i = k then x k else 0 := by
    rw [← mul_sum]
    simp_rw [← mul_assoc]
    rw [← sum_mul,H_square w i k hi (mem_range.mp hk)]
    split <;> simp
  rw [sum_congr rfl t]
  simp [hi]

namespace Shape

def prepend (s : Shape) (w : ℕ) : Shape where
  l := w+s.l
  r i := if i < w then 2 else s.r (i-w)
  good i hi := by
    dsimp only
    split
    · exact le_rfl
    exact s.good _ (by omega)
variable (s : Shape) (w : ℕ)

theorem tail : shiftedAxes (s.prepend w).r w = s.r := by
  funext i
  simp [shiftedAxes,prepend]

theorem binary_prefix (k : ℕ) (hk : k ≤ w) :
    extent (s.prepend w).r k = 2^k ∧
      axisKron (s.prepend w).r (fun i => powMat (knot ((s.prepend w).r i))) k = H k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have g : (s.prepend w).r k = 2 := ite_eq_left hk
    obtain ⟨l,t⟩ := ih (le_trans (Nat.le_succ _) hk)
    refine ⟨by rw [extent,g,l,pow_succ],?_⟩
    funext a b
    rw [axisKron,t,g]
    rfl

@[simp] theorem prepend_N : (s.prepend w).N = 2^w * s.N := by
  change extent _ (w+s.l) = _
  rw [extent_append,s.tail,(s.binary_prefix w w le_rfl).1]

def flatten (v : ℕ → Line) : Line := fun j => v (j/s.N) (j%s.N)

theorem prepend_eval (v : ℕ → Line) (i : ℕ) (a : Fin s.N) :
    tensor (s.prepend w).r (s.prepend w).l (s.flatten v) (i*s.N+a) =
      ∑ j ∈ range (2^w), H w i j * tensor s.r s.l (v j) a := by
  unfold tensor idxApply
  rw [RAM.range_sum,show extent _ (s.prepend w).l = _ from s.prepend_N w,sum_blocks]
  refine sum_congr rfl ?_
  intro j _
  rw [RAM.range_sum,mul_sum]
  refine sum_congr rfl ?_
  intro b hb
  have t := mem_range.mp hb
  change axisKron _ _ (w+s.l) _ _ * _ = _
  rw [axisKron_split,s.tail,(s.binary_prefix w w le_rfl).2]
  have f : (fun k => powMat (knot ((s.prepend w).r (w+k)))) =
      fun k => powMat (knot (s.r k)) := by
    funext k
    rw [show (s.prepend w).r (w+k) = s.r k from congrFun (s.tail w) k]
  simp only [f,flatten,div_join t,mod_join t,div_join a.isLt,mod_join a.isLt,mul_assoc]
end Shape
end
end Sharp.Cyclic

/-! # Feeding sorted Fourier factors to the small-order algorithm -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
open Sharp.Uniform
open Finset
variable {ι κ : Type} {b c : Bench false ι} {q : Bench false κ} {f : κ → ι}
  {j N₀ : ℕ} {W M : ι → ℕ} {s : ι → Shape} {cl : Paint}

def fare (n : ℕ) := n * (n.log2.sqrt+1)

theorem fare_mono : Monotone fare := fun _ _ h =>
  Nat.mul_le_mul h (Nat.add_le_add_right (Nat.sqrt_le_sqrt (by
    simp only [Nat.log2_eq_log_two]; exact Nat.log_mono_right h)) _)

theorem fare_ge (n : ℕ) : n ≤ fare n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem logs_mono (j : ℕ) : Monotone (logs j) := by
  induction j with
  | zero => exact monotone_id
  | succ j ih =>
    intro a b h
    apply ih
    simp only [Nat.log2_eq_log_two]
    exact Nat.log_mono_right h

structure SmallEngine (j N₀ : ℕ) (c : Bench false ι) (W M : ι → ℕ) : Prop where
  run : Runs j N₀
  width : c.PolyWord W
  cap : c.PolyWord M
  phase : c.Computes sc fun i => knot (2*M i).factorial
  lo : ∀ i, 2 ≤ M i
  hi : ∀ i, M i ≤ logs j (W i)
  large : ∀ i, N₀ ≤ 2^W i
  room : ∀ i, (2*M i).factorial ≤ 2^W i

structure ListSpec (c : Bench false ι) (M : ι → ℕ) (s : ι → Shape) : Prop where
  len : c.PolyWord fun i => (s i).l
  tape : c.Computes (a w) fun i => Tape.tab (s i).l (s i).r
  cap : ∀ i a, a < (s i).l → (s i).r a ≤ M i
  sorted : ∀ i u v, u ≤ v → v < (s i).l → (s i).r u ≤ (s i).r v

namespace SmallEngine
variable (h : SmallEngine j N₀ c W M)

include h

theorem via (e : q.PolyReads c f) : SmallEngine j N₀ q (W ∘ f) (M ∘ f) :=
  ⟨h.run,draw e h.width,draw e h.cap,pull e h.phase,fun _ => h.lo _,fun _ => h.hi _,
    fun _ => h.large _,fun _ => h.room _⟩

theorem binary : ListSpec c M (fun i => Cyclic.binary (W i)) :=
  ⟨h.width,tab (t:=w) h.width (fun _ _ => 2) (Can.wc 2),fun _ _ _ => h.lo _,fun _ _ _ _ _ => le_rfl⟩

theorem prepend (g : Shape.Info c s)
    (k : ∀ i a, a < (s i).l → (s i).r a ≤ M i)
    (d : ∀ i u v, u ≤ v → v < (s i).l → (s i).r u ≤ (s i).r v) :
    ListSpec c M (fun i => (s i).prepend (W i)) := by
  let L i := W i + (s i).l
  have l := h.width.add g.len
  refine ⟨l,tab (t:=w) l (fun i => ((s i).prepend (W i)).r) ?_,?_,?_⟩
  · let e := PolyReads.scan c L
    let P (a : During L) := a.j < W a.i
    have p := Decides.lt (scanIndex l) (draw e h.width)
    refine casesM p ?_ ?_
    · exact (Can.wc 2).congr fun i => (ite_eq_left i.property).symm
    let u := restricted (c.scan L) (fun j => ¬P j)
    let t (i : {j // ¬P j}) : Fin (s i.val.i).l := ⟨i.val.j-W i.val.i,by
      have a : W i.val.i ≤ i.val.j := Nat.le_of_not_lt i.property
      have b := i.val.hj
      unfold L at b
      omega⟩
    have r := g.get (u.next e) t (draw u ((scanIndex l).sub (draw e h.width)))
    exact r.dry.congr fun i => (ite_eq_right i.property).symm
  · intro i a ha
    simp only [Shape.prepend] at ha ⊢
    split
    · exact h.lo i
    · exact k _ _ (by omega)
  intro i a v hav hv
  simp only [Shape.prepend] at hv ⊢
  split <;> split
  · exact le_rfl
  · exact (s i).good _ (by omega)
  · omega
  · exact d i _ _ (by omega) (by omega)

theorem invoke (e : b.FreeReads c id) (g : ListSpec c M s)
    (p : ∀ i, 2^W i ≤ (s i).N) (v : ι → Line)
    (n : Small b.size fun i => (s i).N)
    (a : b.Now (Ty.a (Ty.c cl)) fun i => Tape.tab (s i).N (v i)) :
    Cost b c.size (fun i => fare (s i).N) (Ty.a (Ty.c cl)) fun i =>
      Tape.tab (s i).N (tensor (s i).r (s i).l (v i)) := by
  let r (i : ι) : Request j N₀ :=
    ⟨(s i).l,(s i).r,M i,v i,fun u hu => ⟨(s i).good _ hu,g.cap i u hu⟩,g.sorted i,
      le_trans (h.large i) (p i),h.lo i,le_trans (h.hi i) (logs_mono j
        ((Nat.le_log2 (s i).good.extent_pos.ne').mpr (p i))),le_trans (h.room i) (p i)⟩
  refine Cost.prepare e (g.len.dry.pair (h.cap.dry.pair (g.tape.pair h.phase))) ?_
  intro q u d
  have f : q.Now (inputTy cl) (fun i => (r i).input cl) :=
    d.fst.pair (d.snd.fst.pair (d.snd.snd.fst.pair (d.snd.snd.snd.pair (a.transfer u))))
  exact Cost.ofMoves (Can.then_do f.anyCost (((h.run cl).reindex r).ambient (n.trans u.covers)))
end SmallEngine
end
end Sharp.Cyclic

/-! # Correcting the binary spectator transform -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
open Sharp.Uniform
open Finset
variable {ι κ : Type} {b c : Bench false ι} {q : Bench false κ} {j N₀ : ℕ} {W M : ι → ℕ}
    {s : ι → Shape} {cl : Paint}

def spectators (w : ℕ) (x : Line) : Line :=
  fun i => ∑ k ∈ range (2^w), H w i k * x k

namespace SmallEngine
variable (h : SmallEngine j N₀ c W M)

include h

theorem sized (e : b.FreeReads c id) (g : ListSpec c M s) {L : ι → ℕ}
    (eq : ∀ i, (s i).N = L i) (p : ∀ i, 2^W i ≤ L i) (v : ι → Line)
    (n : Small b.size L)
    (a : b.Now (Ty.a (Ty.c cl)) fun i => Tape.tab (L i) (v i)) :
    Cost b c.size (fun i => fare (L i)) (Ty.a (Ty.c cl)) fun i =>
      Tape.tab (L i) (tensor (s i).r (s i).l (v i)) := by
  cases (funext eq : (fun i => (s i).N) = L)
  exact h.invoke e g p v n a

theorem scale : c.Computes sc (fun i => ((2^W i : ℕ):ℂ)⁻¹) := by
  have a : c.Computes sc fun _ => ((2:ℂ)⁻¹) :=
    ((constNat 2).inv (fun _ => by change ((2:ℕ):ℂ) ≠ 0; norm_num)).congr fun _ => by
      change ((2:ℕ):ℂ)⁻¹ = (2:ℂ)⁻¹; norm_num
  exact (powScalar a h.width).congr fun _ => by simp

theorem correct (e : b.FreeReads c id)
    (n : b.FreeWord fun i => 2^W i) (v : ι → Line)
    (a : b.Now (Ty.a (Ty.c cl)) fun i => Tape.tab (2^W i) (spectators (W i) (v i))) :
    Cost b c.size (fun i => fare (2^W i)) (Ty.a (Ty.c cl)) fun i =>
      Tape.tab (2^W i) (v i) := by
  refine (h.sized e h.binary (fun i => binary_N (W i)) (fun _ => le_rfl)
    (fun i => spectators (W i) (v i)) n.small a).hold ?_
  intro q u out
  refine Cost.prepare (u.next e) h.scale ?_
  intro d g k
  refine (Cost.ofMoves (arrayNow (t:=Ty.c cl) (n.transfer (g.next u)) v ?_)).mono
    (fun _ => fare_ge _)
  have y := scanNow (t:=Ty.c cl) (out.transfer g)
  exact ((k.transfer (FreeReads.scan _ _)).mul y).congr fun p =>
    binary_cancel _ (v p.i) _ p.hj

theorem act (e : b.FreeReads c id) (g : Shape.Info c s)
    (k : ∀ i a, a < (s i).l → (s i).r a ≤ M i)
    (d : ∀ i u v, u ≤ v → v < (s i).l → (s i).r u ≤ (s i).r v)
    (n : b.FreeWord fun i => 2^W i) (v : ι → ℕ → Line)
    (a : b.Now (Ty.a (Ty.c cl)) fun i => Tape.tab (2^W i*(s i).N) ((s i).flatten (v i))) :
    Cost b c.size (fun i => fare (2^W i*(s i).N)) (Ty.a (Ty.c cl)) fun i =>
      let t := (s i).prepend (W i)
      Tape.tab (2^W i*(s i).N) (tensor t.r t.l ((s i).flatten (v i))) :=
  h.sized e (h.prepend g k d) (fun i => (s i).prepend_N (W i))
    (fun i => Nat.le_mul_of_pos_right _ (s i).good.extent_pos) _
    (n.small.mul (g.cap.trans e.covers)) a
end SmallEngine
end
end Sharp.Cyclic

/-! # Gathering and weighting one block in linear time -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
open Sharp.Uniform
open Finset
variable {ι κ : Type} {b c : Bench false ι} {q : Bench false κ} {f : κ → ι} {j : ℕ}
    {W M : ι → ℕ} {s : ι → Shape} {cl : Paint}

variable {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {x : Space c X} {P : ∀ i, Panel (X i)} {v : ∀ i, X i → Line}

def stream (x : Space c X) (W : ι → ℕ) (v : ∀ i, X i → Line) :=
  book x (fun i u => Tape.tab (2^W i) (v i u))

namespace Model
variable (h : Model x M P) {k : ∀ i, (P i).Key}

theorem shapeInfo (t : c.PolyWord fun i => h.keys.rank i (k i)) :
    Shape.Info c (fun i => (P i).shape (k i)) :=
  h.info.via (h.keys.select (PolyReads.along c id) k t)

def source (k : ∀ i, (P i).Key) (i : ι) (a : Fin ((P i).shape (k i)).N) : ℕ × ℂ :=
  (x.rank i ((P i).src ((h.good i).label (k i) a)),(P i).coeff ((h.good i).label (k i) a))

theorem source_code (t : c.PolyWord fun i => h.keys.rank i (k i)) :
    c.Computes (a (p w sc)) (book (Space.fin (h.shapeInfo (k:=k) t).total) (h.source k)) := by
  let y := Space.fin (h.shapeInfo (k:=k) t).total
  have z := (h.via y.base).label (k:=fun i => k i.1) (a:=Sigma.snd)
    (draw y.base t) y.token
  let u (i : Σ i, Fin ((P i).shape (k i)).N) := (h.good i.1).label (k i.1) i.2
  exact book_code (t:=p w sc) (x:=y) (v:=h.source k)
    ((h.src.get y.base u z).dry.pair (h.coeff.get y.base u z))

def gathered (k : ∀ i, (P i).Key) (v : ∀ i, X i → Line) (i : ι) (j : ℕ) :=
  line ((h.good i).data (fun u => v i u j) (k i))

theorem gather (e : b.FreeReads c id) (t : c.PolyWord fun i => h.keys.rank i (k i))
    (n : b.FreeWord fun i => 2^W i)
    (a : b.Now (Ty.a (Ty.a (Ty.c cl))) (stream x W v)) :
    Cost b c.size (fun i => 2^W i*((P i).shape (k i)).N) (Ty.a (Ty.c cl))
      fun i => Tape.tab (2^W i*((P i).shape (k i)).N)
        (((P i).shape (k i)).flatten (h.gathered k v i)) := by
  let s i := (P i).shape (k i)
  let g := h.shapeInfo (k:=k) t
  let y := Space.fin g.total
  refine Cost.prepare e (h.source_code t) ?_
  intro q u cache
  refine Cost.word (u.next e) g.total ?_
  intro d a' len
  let L i := 2^W i*(s i).N
  have l : d.FreeWord L := (n.transfer (a'.next u)).mul len
  refine Cost.ofMoves (arrayNow (t:=Ty.c cl) l
    (fun i => (s i).flatten (h.gathered k v i)) ?_)
  let r := FreeReads.scan d L
  let id' (j : During L) : Fin (s j.i).N :=
    ⟨j.j%(s j.i).N,Nat.mod_lt _ (s j.i).good.extent_pos⟩
  let channel (j : During L) := j.j/(s j.i).N
  have valid (j : During L) : channel j < 2^W j.i :=
    (Nat.div_lt_iff_lt_mul (s j.i).good.extent_pos).mpr j.hj
  have index := (scanIndex l).residue (len.transfer r)
  have code := book_at (t:=p w sc) (x:=y) (v:=h.source k) (u:=id') (f:=During.i)
    ((cache.transfer a').transfer r) index.toMoves
  let src (j : During L) := (P j.i).src ((h.good j.i).label (k j.i) (id' j))
  have row := book_at (t:=Ty.a (Ty.c cl)) (x:=x) (v:=fun i z => Tape.tab (2^W i) (v i z))
    (u:=src) (f:=During.i) ((a.transfer (a'.next u)).transfer r) code.fst
  have datum := Can.pick (t:=Ty.c cl) (n:=fun j : During L => 2^W j.i)
    (fun j => v j.i (src j)) row ((scanIndex l).div (len.transfer r)).toMoves valid
  refine (code.snd.mul datum).congr ?_
  intro j
  exact (line_at ((h.good j.i).data (fun z => v j.i z (channel j)) (k j.i)) (id' j)).symm
end Model
end
end Sharp.Cyclic

/-! # Summing the exact work of unequal-size Fourier blocks -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
set_option maxHeartbeats 95000
set_option maxRecDepth 1300
open Sharp.Uniform
open Finset
variable {ι : Type} {b c : Bench false ι} {j N₀ : ℕ} {W M : ι → ℕ} {cl : Paint}

variable {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {x : Space c X} {P : ∀ i, Panel (X i)} {v : ∀ i, X i → Line}

theorem fare_sum {X : Type} [Fintype X] (v : X → ℕ) :
    ∑ x, fare (v x) ≤ fare (∑ x, v x) := by
  unfold fare
  rw [sum_mul]
  refine sum_le_sum fun x h => Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.sqrt_le_sqrt ?_) _)
  simp only [Nat.log2_eq_log_two]
  exact Nat.log_mono_right (single_le_sum (fun _ _ => Nat.zero_le _) h)

namespace Model
variable (h : Model x M P)

def result (W : ι → ℕ) (v : ∀ i, X i → Line) (i : ι) (k : (P i).Key) : Line :=
  let t := (P i).shape k
  let y := t.prepend (W i)
  tensor y.r y.l (t.flatten fun j => line ((h.good i).data (fun u => v i u j) k))

def output (W : ι → ℕ) (v : ∀ i, X i → Line) (i : ι) (k : (P i).Key) :=
  Tape.tab (2^W i*((P i).shape k).N) (h.result W v i k)

theorem run (leaf : SmallEngine j N₀ c W M) (e : b.FreeReads c id) {k : ∀ i, (P i).Key}
    (t : c.PolyWord fun i => h.keys.rank i (k i)) (n : b.FreeWord fun i => 2^W i)
    (a : b.Now (Ty.a (Ty.a (Ty.c cl))) (stream x W v)) :
    Cost b c.size (fun i => fare (2^W i*((P i).shape (k i)).N)) (Ty.a (Ty.c cl))
      fun i => h.output W v i (k i) := by
  refine ((h.gather e t n a).mono (fun _ => fare_ge _)).hold ?_
  intro d t' z
  exact leaf.act (t'.next e) (h.shapeInfo t)
    (fun i => (h.good i).shape_cap (k i)) (fun _ _ _ hw he => Digits.sorted _ hw he)
    (n.transfer t') (h.gathered k v) z

theorem blocks_cost (leaf : SmallEngine j N₀ c W M) (e : b.FreeReads c id)
    (n : b.FreeWord fun i => 2^W i)
    (a : b.Now (Ty.a (Ty.a (Ty.c cl))) (stream x W v)) :
    Cost b c.size (fun i => fare (2^W i*x.n i)) (Ty.a (Ty.a (Ty.c cl)))
      (book h.keys (h.output W v)) := by
  let pay (i : Σ i, (P i).Key) := fare (2^W i.1*((P i.1).shape i.2).N)
  refine (cost_book (x:=h.keys) (W:=pay) (v:=h.output W v) (t:=Ty.a (Ty.c cl)) e ?_).mono ?_
  · let r := scan_base b h.keys
    let base := h.keys.base
    let z := h.via base
    have t : h.keys.scan.PolyWord (fun i => z.keys.rank i i.2) := h.keys.token
    have y : (scan b h.keys).Now (Ty.a (Ty.a (Ty.c cl)))
        (stream (x.via base) (W ∘ Sigma.fst) (fun i => v i.1)) := a.transfer r
    have c' := leaf.via base
    have o := z.run (k:=fun i => i.2) (v:=fun i => v i.1) (cl:=cl)
      (b:=scan b h.keys) (W:=W ∘ Sigma.fst) c' (scan_setup e h.keys) t (n.transfer r) y
    exact o
  intro i
  have p := fare_sum (fun k : (P i).Key => 2^W i * ((P i).shape k).N)
  rw [← mul_sum,(h.good i).total,x.card] at p
  exact p
end Model
end
end Sharp.Cyclic

/-! # Recovering the output rows and composing complete schedules -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
set_option maxHeartbeats 155000
set_option maxRecDepth 4000
open Sharp.Uniform
open Finset
variable {ι κ : Type} {b c : Bench false ι} {q : Bench false κ} {f : κ → ι}
  {j N₀ : ℕ} {W M : ι → ℕ} {s : ι → Shape} {cl : Paint}
variable {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {x : Space c X} {P : ∀ i, Panel (X i)} {v : ∀ i, X i → Line}

def acted (A : ∀ i, Matrix (X i) (X i) ℂ) (v : ∀ i, X i → Line)
    (i : ι) (a : X i) : Line := fun j => (A i).mulVec (fun z => v i z j) a

namespace Model
variable (h : Model x M P)

theorem result_at (W : ι → ℕ) (v : ∀ i, X i → Line) (i : ι) (a : X i) (j : ℕ) :
    h.result W v i ((h.good i).key a)
      (j*((P i).shape ((h.good i).key a)).N+(h.good i).index a) =
    spectators (W i) (acted (fun i => (P i).mat) v i a) j := by
  rw [result,Shape.prepend_eval]
  refine sum_congr rfl ?_
  intro k _
  unfold acted
  rw [(h.good i).eval]

theorem unpack (leaf : SmallEngine j N₀ c W M) (e : b.FreeReads c id)
    (n : b.FreeWord fun i => 2^W i)
    (a : b.Now (Ty.a (Ty.a (Ty.c cl))) (book h.keys (h.output W v)))
    {u : ∀ i, X i} (t : c.PolyWord fun i => x.rank i (u i)) :
    Cost b c.size (fun i => fare (2^W i)) (Ty.a (Ty.c cl)) fun i =>
      Tape.tab (2^W i) (acted (fun i => (P i).mat) v i (u i)) := by
  let k i := (h.good i).key (u i)
  let N i := ((P i).shape (k i)).N
  have code := h.toKey.get (PolyReads.along c id) u t
  refine Cost.word e code ?_
  intro b' p k'
  refine Cost.word (p.next e) (h.index (u:=u) t) ?_
  intro b'' r loc
  refine Cost.word (r.next (p.next e)) (h.shapeInfo (k:=k) code).total ?_
  intro d z len
  let y i := acted (fun i => (P i).mat) v i (u i)
  let f := z.next (r.next p)
  have l := n.transfer f
  have out := book_pick (t:=Ty.a (Ty.c cl)) (x:=h.keys) (u:=k) (v:=h.output W v)
    (a.transfer f) (k'.transfer (z.next r)).toMoves
  have raw : d.Moves (fun i => 2^W i) (Ty.a (Ty.c cl))
      (fun i => Tape.tab (2^W i) (spectators (W i) (y i))) := by
    refine arrayNow l _ ?_
    let g := FreeReads.scan d (fun i => 2^W i)
    have addr := ((scanIndex l).mul (len.transfer g)).add (loc.transfer (g.next z))
    have o := Can.pick (t:=Ty.c cl) (n:=fun j : During (fun i => 2^W i) => 2^W j.i*N j.i)
      (fun j => h.result W v j.i (k j.i)) (out.transfer g) addr.toMoves
      (fun j => DigitArith.lt_join j.hj ((h.good j.i).index (u j.i)).isLt)
    exact o.congr fun j => h.result_at W v j.i (u j.i) j.j
  refine ((Cost.ofMoves raw).mono fun _ => fare_ge _).hold ?_
  intro d' q s
  exact leaf.correct (q.next (f.next e)) (l.transfer q) y s
include h in
theorem cost (leaf : SmallEngine j N₀ c W M) (e : b.FreeReads c id)
    (n : b.FreeWord fun i => 2^W i)
    (a : b.Now (Ty.a (Ty.a (Ty.c cl))) (stream x W v)) :
    Cost b c.size (fun i => fare (2^W i*x.n i)) (Ty.a (Ty.a (Ty.c cl)))
      (stream x W (acted (fun i => (P i).mat) v)) := by
  refine (h.blocks_cost leaf e n a).hold ?_
  intro d z out
  let pay (i : Σ i, X i) := fare (2^W i.1)
  refine (cost_book (t:=Ty.a (Ty.c cl)) (x:=x) (W:=pay)
    (v:=fun i u => Tape.tab (2^W i) (acted (fun i => (P i).mat) v i u)) (z.next e) ?_).mono ?_
  · let g := scan_base d x
    have o := (h.via x.base).unpack (v:=fun i => v i.1) (u:=Sigma.snd) (cl:=cl)
      (b:=scan d x) (W:=W ∘ Sigma.fst)
      (leaf.via x.base) (scan_setup (z.next e) x) ((n.transfer z).transfer g)
      (out.transfer g) x.token
    exact o
  intro i
  have q := fare_sum (fun _ : X i => 2^W i)
  rw [sum_const,card_univ,x.card,smul_eq_mul,Nat.mul_comm (x.n i)] at q
  simpa only [pay,sum_const,card_univ,x.card,smul_eq_mul,Nat.mul_comm] using q
end Model
end
end Sharp.Cyclic

/-! # Executing a bounded schedule on large spectator batches -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
open Sharp.Uniform
open Finset
variable {ι κ : Type} {b c : Bench false ι} {q : Bench false κ} {j N₀ : ℕ} {W M : ι → ℕ}
    {cl : Paint}

variable {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {x : Space c X}
    {v : ∀ i, X i → Line}

variable {n : ℕ} {A : ∀ i, Matrix (X i) (X i) ℂ}
  {T : ∀ i, (X i → ℂ) → X i → ℂ}

theorem Flow.cost (h : Flow x M n A) (leaf : SmallEngine j N₀ c W M)
    (e : b.FreeReads c id) (p : b.FreeWord fun i => 2^W i)
    (a : b.Now (Ty.a (Ty.a (Ty.c cl))) (stream x W v)) :
    Cost b c.size (fun i => fare (2^W i*x.n i)) (Ty.a (Ty.a (Ty.c cl)))
      (stream x W (acted A v)) := by
  induction n generalizing A with
  | zero =>
    have z : acted A v = v := by
      funext i u k
      rw [acted,h i,Matrix.one_mulVec]
    rw [z]
    exact Cost.ofNow a
  | succ n ih =>
    obtain ⟨B,L,t,g,w,q⟩ := h
    have z : acted A v = acted (fun i => (L i).mat) (acted B v) := by
      funext i u k
      rw [acted,q i,← Matrix.mulVec_mulVec]
      rfl
    rw [z]
    refine (ih t).hold ?_
    intro d r a'
    have m : Model x M L := ⟨g,w⟩
    exact m.cost (v:=acted B v) leaf (r.next e) (p.transfer r) a'

theorem Acts.cost (h : Acts x M n T) (leaf : SmallEngine j N₀ c W M)
    (e : b.FreeReads c id) (p : b.FreeWord fun i => 2^W i)
    (a : b.Now (Ty.a (Ty.a (Ty.c cl))) (stream x W v)) :
    Cost b c.size (fun i => fare (2^W i*x.n i)) (Ty.a (Ty.a (Ty.c cl)))
      (stream x W (fun i u k => T i (fun z => v i z k) u)) := by
  obtain ⟨A,g,t⟩ := h
  have z : acted A v = (fun i u k => T i (fun z => v i z k) u) := by
    funext i u k
    rw [acted,t]
  rw [← z]
  exact g.cost leaf e p a
end
end Sharp.Cyclic

/-! # Linear-time packing and unpacking of batches -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
open Sharp.Uniform
open Finset
variable {ι κ : Type} {b c : Bench false ι} {q : Bench false κ} {f : κ → ι} {j : ℕ} {W : ι → ℕ}
    {cl : Paint}

variable {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {x : Space c X}
    {v : ∀ i, X i → Line}

variable {N : ι → ℕ} {y : ι → Line}

def padded (n : ℕ) (u : Line) : Line := fun i => (Tape.tab n u).look i 0

def batch (x : Space c X) (N : ι → ℕ) (y : ι → Line) (i : ι) (a : X i) (p : ℕ) :=
  padded (N i) (y i) (p*x.n i+x.rank i a)
omit [∀ i, DecidableEq (X i)] in
theorem pack (e : b.FreeReads c id) (l : b.FreeWord fun i => 2^W i)
    (a : b.Now (Ty.a (Ty.c cl)) fun i => Tape.tab (N i) (y i)) :
    Cost b c.size (fun i => fare (2^W i*x.n i)) (Ty.a (Ty.a (Ty.c cl)))
      (stream x W (batch x N y)) := by
  refine Cost.word e x.size ?_
  intro q t width
  let pay (j : Σ i, X i) := 2^W j.1
  refine (cost_book (W:=pay) (t:=Ty.a (Ty.c cl)) (x:=x)
    (v:=fun i u => Tape.tab (2^W i) (batch x N y i u)) (t.next e) ?_).mono ?_
  · let r := scan_base q x
    have n := l.transfer (r.next t)
    refine Cost.ofMoves (arrayNow (t:=Ty.c cl) n (fun i => batch x N y i.1 i.2) ?_)
    let k := FreeReads.scan (scan q x) pay
    have j := (scanIndex n).mul (width.transfer (k.next r))
    have o := j.add ((scan_token (t.next e) x).transfer k)
    exact (a.transfer (k.next (r.next t))).look o.toMoves
  intro i
  simp only [pay,sum_const,card_univ,x.card,smul_eq_mul]
  rw [Nat.mul_comm]
  exact fare_ge _
omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem extract (l : b.FreeWord N)
    (a : b.Now (Ty.a (Ty.a (Ty.c cl))) (stream x W v))
    (u : ∀ j : During N, X j.i)
    (k : (b.scan N).FreeWord fun j => x.rank j.i (u j))
    (p : During N → ℕ) (z : (b.scan N).FreeWord p) (small : ∀ j, p j < 2^W j.i)
    (eq : ∀ j, v j.i (u j) (p j) = y j.i j.j) :
    b.Moves N (Ty.a (Ty.c cl)) fun i => Tape.tab (N i) (y i) := by
  refine arrayNow (t:=Ty.c cl) l y ?_
  have o := book_at (x:=x) (t:=Ty.a (Ty.c cl)) (v:=fun i u => Tape.tab (2^W i) (v i u))
    (f:=During.i) (u:=u) (a.transfer (FreeReads.scan b N)) k.toMoves
  exact (Can.pick (t:=Ty.c cl) (n:=fun j : During N => 2^W j.i)
    (fun j => v j.i (u j)) o z.toMoves small).congr eq
end
end Sharp.Cyclic
