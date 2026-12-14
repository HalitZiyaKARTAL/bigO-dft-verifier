import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Submission.CostCalculus
import Submission.WeightedAdjacencyClosed

section

namespace Pro8.MixedLifts
open Finset OAI.PowerSaving OAI.PowerSaving.RAM Ty Pro8.JointSelector
noncomputable section
set_option maxHeartbeats 1800000
universe u v w

def Executes {ι : Type u} {r : Port} (mode : Bool) (cl : Paint) (bank : Bank r ι)
    (N : ι → ℕ) {hdr : Ty} (head : ι → hdr.T) (a : ι → Op) (work fee : ι → ℕ) :=
  Act mode cl (bank.comap (Prod.fst : ι × Line → ι)) (fun t => N t.1)
    (hdr := hdr) (fun t => head t.1) Prod.snd (fun t => a t.1 t.2)
    (fun t => work t.1) (fun t => fee t.1)

variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {N U V F G : ι → ℕ} {hdr : Ty} {head : ι → hdr.T} {A B C : ι → Op}

local notation "Run" => Executes mode cl bank N (hdr := hdr) head

theorem Executes.atInput (ha : Run A U F) (x : ι × Line → Line) :
    Act mode cl (bank.comap (Prod.fst : ι × Line → ι)) (fun t => N t.1)
      (hdr := hdr) (fun t => head t.1) x (fun t => A t.1 (x t))
      (fun t => U t.1) (fun t => F t.1) :=
  Able.reindex ha fun t : ι × Line => (t.1,x t)

theorem paired (hw : Small bank.B N) (ha : Run A U F) (hb : Run B V G)
    (eq : ∀ i, A i * B i + B i * A i = C i + C i) :
    Run C (fun i => 2*(U i+V i)+N i) (fun i => 2*(F i+G i)) := by
  let K := bank.comap (Prod.fst : ι × Line → ι)
  let src (t : ι × Line) := (head t.1,Tape.tab (N t.1) t.2)
  have result := anticommutatorAble (s := p hdr (ary cl)) (u := src)
    (A := fun t => A t.1) (B := fun t => B t.1) (C := fun t => C t.1)
    (bank := K) (hdr := hdr) (hdr' := hdr) (v := fun t => head t.1) (w' := fun t => head t.1)
    (x := Prod.snd) (hw.reindex Prod.fst) Can.first Can.first Can.second (fun t => eq t.1)
    hb (ha.atInput fun t => B t.1 t.2) ha (hb.atInput fun t => A t.1 t.2)
  exact result.mono (fun _ => by dsimp; omega) fun _ => by dsimp; omega


variable {I : ι → Type v} {J : ι → Type w} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {g : ∀ i, I i → Op} {h x : ∀ i, J i → Op} {s : ∀ i, J i → I i}




end
end Pro8.MixedLifts

end

section

namespace Pro9.B10.Sparse
open Finset
noncomputable section
set_option maxHeartbeats 460000

variable {W B : ℕ} {R : Type*} [CommRing R] (g : Wire W B)

def gate (S : Finset (Fin W)) (i : Fin W) (j : Fin 8) : Bool := decide (pivot g S i j)

def push (q : Fin W → Fin 8 → Bool) (x : Fin W → R) (b : Fin B) :=
  ∑ e ∈ fiber g univ b, if q e.1 e.2 then x e.1 else 0

def pull (q : Fin W → Fin 8 → Bool) (y : Fin B → R) (i : Fin W) :=
  ∑ j : Fin 8, if q i j then y (g i j) else 0

abbrev check := push (R:=R) g (fun _ _ => true)
abbrev scatter := pull (R:=R) g (fun _ _ => true)

theorem pair (q : Fin W → Fin 8 → Bool) (x : Fin W → R) (y : Fin B → R) :
    push g q x ⬝ᵥ y = x ⬝ᵥ pull g q y := by
  unfold dotProduct push pull
  simp only [sum_mul,mul_sum]
  have h := sum_fiberwise (rows (univ : Finset (Fin W))) (dest g)
    (fun e => (if q e.1 e.2 then x e.1 else 0)*y (dest g e))
  rw [sum_product] at h
  apply Eq.trans _ (h.trans _)
  · apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro e he
    rw [(mem_filter.mp he).2]
  · apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp [dest,ite_mul,mul_ite]

theorem check_pair (x : Fin W → R) (y : Fin B → R) :
    check g x ⬝ᵥ y=x ⬝ᵥ scatter g y := pair g _ x y

theorem check_sub (x y : Fin W → R) : check g (x-y)=check g x-check g y := by
  funext b
  simp [check,push,sum_sub_distrib]

def decode (S : Finset (Fin W)) (u : Fin B → R) : ℕ → Fin W → R
  | 0 => 0
  | t+1 =>
    let p := decode S u t
    p + pull g (gate g (pending g S t)) (u - check g p)

def reverse (S : Finset (Fin W)) (n : ℕ) (v : Fin W → R) : ℕ → Fin B → R
  | 0 => 0
  | t+1 =>
    let q := reverse S n v t
    q + push g (gate g (pending g S (n-(t+1)))) (v - scatter g q)

theorem hit {S : Finset (Fin W)} (x : Fin W → R) (supp : ∀ i∉S,x i=0)
    {i : Fin W} {j : Fin 8} (sel : pivot g S i j) :
    pull g (gate g S) (check g x) i=x i := by
  unfold pull
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · simp only [gate,decide_eq_true_eq,ite_eq_left sel,check,push,ite_true]
    rw [sum_eq_single_of_mem (i,j)
      (show (i,j)∈fiber g univ (g i j) from mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,rfl⟩)]
    · intro e he ne
      exact supp _ (fun h => ne (pivot_only g sel (mem_product.mpr ⟨h,mem_univ _⟩)
        (mem_filter.mp he).2))
  · intro k _ h
    simp only [gate,decide_eq_true_eq,ite_eq_right (fun p => h (pivot_unique g p sel))]

theorem progress (S : Finset (Fin W)) (x : Fin W → R) (supp : ∀ i∉S,x i=0)
    (t : ℕ) (i : Fin W) (out : i∉pending g S t) :
    decode g S (check g x) t i = x i := by
  induction t generalizing i with
  | zero => exact (supp i out).symm
  | succ t ih =>
    rw [decode]
    let T := pending g S t
    let p := decode g S (check g x) t
    change p i + pull g (gate g T) (check g x-check g p) i=x i
    by_cases hi : i∈T
    · obtain ⟨j,hj⟩ := pivot_exists g hi out
      have support : ∀ k∉T,(x-p) k=0 := fun k hk => sub_eq_zero.mpr (ih k hk).symm
      rw [←check_sub, hit g (x-p) support hj, Pi.sub_apply,add_sub_cancel]
    · have none (j : Fin 8) : ¬pivot g T i j := fun e => hi e.1
      simp only [pull,gate,decide_eq_true_eq,none,ite_false,sum_const_zero,add_zero]
      exact ih i hi

theorem decode_exact {S : Finset (Fin W)} (hex : Expands g) {a : ℕ} (size : W=2^a)
    (hs : 65536*S.card≤W) (x : Fin W → R) (supp : ∀ i∉S,x i=0) :
    decode g S (check g x) (3*(a+1))=x := by
  funext i
  exact progress g S x supp _ _ (by rw [terminal g hex size S hs];simp)

private def potential (u : Fin B → R) (v p : Fin W → R) (q : Fin B → R) :=
  p ⬝ᵥ v + (u-check g p) ⬝ᵥ q

private theorem handoff (u : Fin B → R) (v p : Fin W → R) (q : Fin B → R)
    (h : Fin W → Fin 8 → Bool) :
    potential g u v (p+pull g h (u-check g p)) q =
      potential g u v p (q+push g h (v-scatter g q)) := by
  unfold potential
  rw [add_dotProduct,sub_dotProduct,check_pair,add_dotProduct,dotProduct_add,
    dotProduct_comm _ (push g h _),pair,sub_dotProduct,sub_dotProduct,check_pair,
    dotProduct_comm v (pull g h _),dotProduct_comm (scatter g q) (pull g h _)]
  ring

theorem adjoint (S : Finset (Fin W)) (u : Fin B → R) (v : Fin W → R) (n : ℕ) :
    decode g S u n ⬝ᵥ v = u ⬝ᵥ reverse g S n v n := by
  have h (i j : ℕ) (eq : i+j=n) :
      potential g u v (decode g S u i) (reverse g S n v j) = u ⬝ᵥ reverse g S n v n := by
    induction i generalizing j with
    | zero =>
      have e : j=n := by omega
      have z : check g (0 : Fin W → R)=0 := by
        funext b
        simp [check,push]
      simp only [e,decode,potential,z,zero_dotProduct,zero_add,sub_zero]
    | succ i ih =>
      have next := ih (j+1) (by omega)
      rw [reverse,show n-(j+1)=i by omega] at next
      rw [decode]
      exact (handoff g u v _ _ _).trans next
  simpa only [reverse,potential,dotProduct_zero,add_zero] using h n 0 (by omega)

theorem reverse_exact {S : Finset (Fin W)} (hex : Expands g) {a : ℕ} (size : W=2^a)
    (hs : 65536*S.card≤W) (v : Fin W → R) (i : Fin W) (hi : i∈S) :
    scatter g (reverse g S (3*(a+1)) v (3*(a+1))) i=v i := by
  have support : ∀ j∉S,(Pi.single i 1 : Fin W → R) j=0 :=
    fun j hj => by rw [Pi.single_apply,ite_eq_right (show j≠i from fun e => hj (e.symm ▸ hi))]
  have e := adjoint g S (check g (Pi.single i 1)) v (3*(a+1))
  rw [decode_exact g hex size hs _ support, check_pair, single_dotProduct,
    single_dotProduct,one_mul,one_mul] at e
  exact e.symm

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 460000
universe u
variable {mode : Bool} {ι : Type u} {b : Bench mode ι} {n : ι → ℕ} {t : Ty}

def shelf {α : Type} {n : ℕ} (x : Fin n → α) : Tape α := ⟨n,x⟩

theorem look_shelf {α : Type} {n : ℕ} (x : Fin n → α) (j : Fin n) (a : α) :
    (shelf x).look j.val a = x j := by
  simp [shelf,Tape.look,j.isLt]

theorem shelf_tab {n : ℕ} (x : Fin n → T t) :
    Tape.tab n (fun j => if h : j<n then x ⟨j,h⟩ else t.blank) = shelf x := by
  unfold Tape.tab shelf
  congr 1
  funext j
  simp only [dite_eq_left j.isLt]

theorem makeShelf (hn : b.PolyWord n) (x : ∀ i, Fin (n i) → T t)
    (step : (b.scan n).Computes t (fun d => x d.i (ix d))) :
    b.Computes (a t) (fun i => shelf (x i)) := by
  let y (i : ι) (j : ℕ) := if h : j<n i then x i ⟨j,h⟩ else t.blank
  have cell : (b.scan n).Computes t (fun d => y d.i d.j) :=
    step.cong (fun _ => rfl) (fun d => by simp only [y,dite_eq_left d.hj,ix])
  exact (tab hn (t:=t) y cell).cong (fun _ => rfl) (fun _ => shelf_tab _)

theorem readShelf {x : ∀ i, Fin (n i) → T t}
    (h : b.Computes (a t) (fun i => shelf (x i))) (j : ∀ i, Fin (n i))
    (hj : b.PolyWord (fun i => (j i).val)) :
    b.Computes t (fun i => x i (j i)) :=
  (h.look hj.dry).cong (fun _ => rfl) (fun i => look_shelf _ (j i) _)

section ranks
variable {N : ℕ} (S : Finset (Fin N))

def lower (j : ℕ) := S.filter fun i => i.val < j

theorem lower_strict (x : S) {j : ℕ} (h : x.val.val < j) :
    (lower S x.val.val).card < (lower S j).card := by
  apply card_lt_card
  constructor
  · intro y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,lt_trans (mem_filter.mp hy).2 h⟩
  · intro sub
    exact (lt_irrefl _) (mem_filter.mp (sub (mem_filter.mpr ⟨x.property,h⟩))).2

def rank (x : S) : Fin S.card :=
  ⟨(lower S x.val.val).card, (lower_strict S x x.val.isLt).trans_le (card_filter_le _ _)⟩

def sorted : Fin S.card ≃ S :=
  (Equiv.ofBijective (rank S) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by simp⟩
    intro x y eq
    have same := congrArg Fin.val eq
    change (lower S x.val.val).card = (lower S y.val.val).card at same
    rcases lt_trichotomy x.val.val y.val.val with h|h|h
    · exact False.elim ((lower_strict S x h).ne same)
    · exact Subtype.ext (Fin.ext h)
    · exact False.elim ((lower_strict S y h).ne same.symm))).symm

def atKey (j : Fin S.card) := (sorted S j).val

theorem atKey_eq (j : Fin S.card) :
    Nat.findGreatest (fun u => (lower S u).card ≤ j.val) N = (atKey S j).val := by
  have r : rank S (sorted S j) = j := (sorted S).symm_apply_apply j
  have h : (lower S (atKey S j).val).card = j.val := congrArg Fin.val r
  refine Nat.findGreatest_eq_iff.mpr ⟨(atKey S j).isLt.le,fun _ => h.le,?_⟩
  intro u hu _
  exact (h ▸ lower_strict S (sorted S j) hu : j.val < (lower S u).card).not_ge

theorem atKey_sum {R : Type*} [AddCommMonoid R] (v : Fin N → R) :
    ∑ j, v (atKey S j) = ∑ j∈S, v j := by
  rw [←sum_attach S v]
  exact Equiv.sum_comp (sorted S) (fun i => v i.val)

end ranks

theorem ReadSet.lowerSet {S : ∀ i, Finset (Fin (n i))} {r : ι → ℕ}
    (hs : ReadSet b S) (hr : b.PolyWord r) : ReadSet b (fun i => lower (S i) (r i)) := by
  constructor
  intro κ c f e j hj
  exact ((hs.mem e j hj).both (Decides.lt hj (draw e hr))).of_iff fun _ => mem_filter

theorem ReadSet.entry {S : ∀ i, Finset (Fin (n i))}
    (hs : ReadSet b S) (hn : b.PolyWord n) (j : ∀ i, Fin (S i).card)
    (hj : b.PolyWord (fun i => (j i).val)) :
    b.PolyWord (fun i => (atKey (S i) (j i)).val) := by
  have e := PolyReads.scan b n
  have sub := (hs.transfer e).lowerSet ((scanIndex hn).add (.wc 1))
  have check := Decides.le (sub.count (draw e hn)) (draw e hj)
  exact (lastP hn (fun i u => (lower (S i) u).card ≤ (j i).val) check).congr
    (fun _ => atKey_eq _ _)

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 550000
universe u

section cells
variable {W B : ℕ} (g : Wire W B) (S : Finset (Fin W)) (r : Fin B)
abbrev unpackEdge (e : Fin (W*8)) : Edge W := finProdFinEquiv.symm e

def cell := univ.filter fun e : Fin (W*8) =>
  (unpackEdge e).1 ∈ S ∧ dest g (unpackEdge e) = r

theorem cell_iff (e : Fin (W*8)) :
    e ∈ cell g S r ↔ unpackEdge e ∈ fiber g S r := by
  simp [cell,fiber,rows]

theorem cell_card : (cell g S r).card = (fiber g S r).card := by
  exact card_bij (fun e _ => unpackEdge e)
    (fun e h => (cell_iff g S r e).1 h)
    (fun _ _ _ _ h => finProdFinEquiv.symm.injective h) (fun e h =>
      ⟨finProdFinEquiv e,(cell_iff _ _ _ _).2 (by simpa [unpackEdge]),by simp [unpackEdge]⟩)

theorem cell_sum {R : Type*} [AddCommMonoid R] (v : Edge W → R) :
    ∑ j, v (unpackEdge (atKey (cell g S r) j)) = ∑ e∈fiber g S r,v e :=
  (atKey_sum (cell g S r) (fun e => v (unpackEdge e))).trans
    (sum_equiv finProdFinEquiv.symm (cell_iff g S r) (fun _ _ => rfl))

theorem visits :
    ∑ b : Fin B, (cell g univ b).card = W*8 := by
  have visit : Set.MapsTo (fun e : Fin (W*8) => dest g (unpackEdge e))
      ↑(univ : Finset (Fin (W*8))) ↑(univ : Finset (Fin B)) := fun _ _ => mem_univ _
  simpa [cell] using (card_eq_sum_card_fiberwise visit).symm

def outTable := shelf fun i : Fin W => shelf fun j : Fin 8 => (g i j).val
def inTable := shelf fun b : Fin B =>
  shelf fun j : Fin (cell g univ b).card => (atKey (cell g univ b) j).val

end cells

variable {mode : Bool} {ι : Type u} {b : Bench mode ι}
  {W B : ι → ℕ} {g : ∀ i, Wire (W i) (B i)} {S : ∀ i, Finset (Fin (W i))}
  {r : ∀ i, Fin (B i)}

theorem readAll (b : Bench mode ι) (W : ι → ℕ) :
    ReadSet b (fun i => (univ : Finset (Fin (W i)))) := by
  constructor
  intro κ c f e j hj
  exact (Decides.eq hj hj).of_iff fun _ => by simp

theorem ReadWire.readCell (hg : ReadWire b g) (hs : ReadSet b S)
    (hr : b.PolyWord (fun i => (r i).val)) :
    ReadSet b (fun i => cell (g i) (S i) (r i)) := by
  constructor
  intro κ c f e j hj
  let x (k : κ) := unpackEdge (j k)
  have hi : c.PolyWord (fun k => (x k).1.val) := hj.div (.wc 8)
  have hl : c.PolyWord (fun k => (x k).2.val) := hj.residue (.wc 8)
  have row := hs.mem e (fun k => (x k).1) hi
  have address := hg.val e (fun k => (x k).1) (fun k => (x k).2) hi hl
  exact (row.both (Decides.eq address (draw e hr))).of_iff
    fun _ => by simp [cell,Fin.ext_iff,dest,x]

theorem ReadWire.degrees (hg : ReadWire b g) (hs : ReadSet b S)
    (hr : b.PolyWord (fun i => (r i).val)) :
    b.PolyWord (fun i => (fiber (g i) (S i) (r i)).card) :=
  ((hg.readCell (r:=r) hs hr).count (hg.width.mul (.wc 8))).congr (fun _ => cell_card _ _ _)

theorem ReadWire.forward (hg : ReadWire b g) :
    b.Computes (a (a w)) (fun i => outTable (g i)) := by
  refine makeShelf (t:=a w) hg.width (fun i j => shelf fun l => (g i j l).val) ?_
  have e := PolyReads.scan b W
  have row := scanIndex hg.width
  have eight : (b.scan W).PolyWord (fun _ => 8) := .wc 8
  have e' := PolyReads.scan (b.scan W) (fun _ => 8)
  refine makeShelf (t:=w) eight (fun i j => (g i.i (ix i) j).val) ?_
  exact (hg.val (e'.next e) (fun d => ix d.i) ix (draw e' row) (scanIndex eight)).dry

theorem ReadWire.backward (hg : ReadWire b g) :
    b.Computes (a (a w)) (fun i => inTable (g i)) := by
  refine makeShelf (t:=a w) hg.buckets
    (fun i r => shelf fun j => (atKey (cell (g i) univ r) j).val) ?_
  have e := PolyReads.scan b B
  have sub := (hg.transfer e).readCell (r:=ix) (readAll _ _) (scanIndex hg.buckets)
  have nw := (draw e hg.width).mul (.wc 8)
  have len := sub.count nw
  let n (d : During B) := (cell (g d.i) univ (ix d)).card
  have e' := PolyReads.scan (b.scan B) n
  refine makeShelf (t:=w) len (fun d j => (atKey (cell (g d.i) univ (ix d)) j).val) ?_
  exact ((sub.transfer e').entry (draw e' nw) ix (scanIndex len)).dry

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 700000
universe u

def memberTable {W : ℕ} (S : Finset (Fin W)) :=
  shelf fun i => if i ∈ S then (1:ℕ) else 0

def flags {W : ℕ} (q : Fin W → Fin 8 → Bool) :=
  shelf fun i => shelf fun j => if q i j then (1:ℕ) else 0

def plan {W B : ℕ} (g : Wire W B) (S : Finset (Fin W)) (n : ℕ) :=
  shelf fun t : Fin n => flags (gate g (pending g S t.val))

variable {mode : Bool} {ι : Type u} {b : Bench mode ι}
  {W B n : ι → ℕ} {g : ∀ i, Wire (W i) (B i)} {S : ∀ i, Finset (Fin (W i))}
  {r : ∀ i, Fin (W i)} {l : ι → Fin 8}

theorem ReadSet.write (hs : ReadSet b S) (hw : b.PolyWord W) :
    b.Computes (a w) (fun i => memberTable (S i)) := by
  refine makeShelf (t:=w) hw (fun i j => if j ∈ S i then 1 else 0) ?_
  exact (iteN (hs.mem (.scan b W) ix (scanIndex hw)) (.wc 1) (.wc 0)).dry

theorem readMembers (h : b.Computes (a w) (fun i => memberTable (S i))) :
    ReadSet b S := by
  constructor
  intro κ c f e j hj
  have m := readShelf (t:=w) (n:=fun k => W (f k))
    (x:=fun k r => if r ∈ S (f k) then 1 else 0) (Bench.pull e h) j hj
  have word : c.PolyWord (fun k => if j k ∈ S (f k) then 1 else 0) :=
    ⟨m,(Small.const _ 1).mono fun _ => by split <;> decide⟩
  exact (Decides.eq word (.wc 1)).of_iff fun _ => by simp

theorem ReadWire.picked (hg : ReadWire b g) (hs : ReadSet b S)
    (hr : b.PolyWord (fun i => (r i).val)) :
    ReadSet b (fun i => picks (g i) (S i) (r i)) := by
  constructor
  intro κ c f e j hj
  have address := hg.val e (fun k => r (f k)) j (draw e hr) hj
  have degree := (hg.transfer e).degrees (r:=fun k => g (f k) (r (f k)) (j k))
    (hs.transfer e) address
  exact (Decides.eq degree (.wc 1)).of_iff fun _ => by simp [picks]

theorem ReadWire.remaining (hg : ReadWire b g) (hs : ReadSet b S) :
    ReadSet b (fun i => peel (g i) (S i)) := by
  constructor
  intro κ c f e j hj
  have ps := (hg.transfer e).picked (r:=j) (hs.transfer e) hj
  have empty := Decides.eq (ps.count (.wc 8)) (.wc 0)
  exact ((hs.mem e j hj).both empty).of_iff fun _ => by simp [peel]

theorem ReadWire.level (hg : ReadWire b g) (hs : ReadSet b S) (hn : b.PolyWord n) :
    ReadSet b (fun i => pending (g i) (S i) (n i)) := by
  let x (i : ι) (j : ℕ) := memberTable (pending (g i) (S i) j)
  apply readMembers
  refine loop (t:=a w) hn x (hs.write hg.width) ?_
  have e := PolyReads.climbs (t:=a w) b n x
  have old : ReadSet (b.climbs n (a w) x)
      (fun d => pending (g d.i) (S d.i) d.j) :=
    readMembers (PolyMoves.token (t:=a w) b n b.size x)
  exact ((hg.transfer e).remaining old).write (draw e hg.width)

theorem ReadWire.selected (hg : ReadWire b g) (hs : ReadSet b S)
    (hr : b.PolyWord (fun i => (r i).val)) (hl : b.PolyWord (fun i => (l i).val)) :
    b.Decides (fun i => pivot (g i) (S i) (r i) (l i)) := by
  have e := PolyReads.along b id
  have row := hs.mem e r hr
  have ps := hg.picked (r:=r) hs hr
  have yes := ps.mem e l hl
  have eight : b.PolyWord (fun _ => 8) := .wc 8
  have before := ps.lowerSet hl
  have first := Decides.eq (before.count eight) (.wc 0)
  refine (row.both (yes.both first)).of_iff ?_
  intro i
  simp only [pivot,id_eq,lower,card_eq_zero]
  have aux : (∀ k∈picks (g i) (S i) (r i),l i≤k) ↔
      (picks (g i) (S i) (r i)).filter (fun j => j.val < (l i).val) = ∅ := by
    rw [filter_eq_empty_iff]
    simp only [not_lt,Fin.le_def]
  rw [aux]

theorem ReadWire.flags (hg : ReadWire b g) (hs : ReadSet b S) :
    b.Computes (a (a w)) (fun i => Sparse.flags (gate (g i) (S i))) := by
  refine makeShelf (t:=a w) hg.width
    (fun i j => shelf fun l => if gate (g i) (S i) j l then 1 else 0) ?_
  have e := PolyReads.scan b W
  have eight : (b.scan W).PolyWord (fun _ => 8) := .wc 8
  have e' := PolyReads.scan (b.scan W) (fun _ => 8)
  have both := e'.next e
  refine makeShelf (t:=w) eight
    (fun d l => if gate (g d.i) (S d.i) (ix d) l then 1 else 0) ?_
  have hp := (hg.transfer both).selected (r:=fun d : During (fun _ : During W => 8) => ix d.i) (l:=ix)
    (hs.transfer both) (draw e' (scanIndex hg.width)) (scanIndex eight)
  exact ((iteN hp (.wc 1) (.wc 0)).congr fun _ => by simp [gate]).dry

theorem ReadWire.schedule (hg : ReadWire b g) (hs : ReadSet b S) (hn : b.PolyWord n) :
    b.Computes (a (a (a w))) (fun i => plan (g i) (S i) (n i)) := by
  refine makeShelf (t:=a (a w)) hn
    (fun i t => Sparse.flags (gate (g i) (pending (g i) (S i) t.val))) ?_
  have e := PolyReads.scan b n
  have hw := hg.transfer e
  exact hw.flags (hw.level (hs.transfer e) (scanIndex hn))

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section

abbrev grid := a (a w)
abbrev scheduleTy := a grid
abbrev bookTy := p w (p w (p w (p grid (p grid (a scheduleTy)))))

def rounds (d : ℕ) := 3*(d+3+1)
def pages (d : ℕ) :=
  shelf fun k : Fin (2^Wd d) => plan (graph d) (mask (Wd d) k.val) (rounds d)
def book (d : ℕ) : T bookTy :=
  (Wd d,2^d,rounds d,outTable (graph d),inTable (graph d),pages d)

theorem rounds_paid (mode : Bool) : (boot mode).PolyWord rounds :=
  (WordIn.wc 3).mul (((boot_size mode).1.add (.wc 3)).add (.wc 1))

theorem pages_paid (mode : Bool) : (boot mode).Computes (a scheduleTy) pages := by
  have hw := (boot_size mode).2.2
  have count := hw.twoPow hw.small cap_mask
  have e := PolyReads.scan (boot mode) (fun d => 2^Wd d)
  refine makeShelf (t:=scheduleTy) count
    (fun d k => plan (graph d) (mask (Wd d) k.val) (rounds d)) ?_
  have set := readMask (W:=fun k => Wd k.i) (scanIndex count)
    ((cap_mask.reindex During.i).trans e.size)
  exact ((boot_graph mode).transfer e).schedule set (draw e (rounds_paid mode))

theorem book_paid (mode : Bool) : (boot mode).Computes bookTy book := by
  have hg := boot_graph mode
  exact hg.width.dry.pair (hg.buckets.dry.pair ((rounds_paid mode).dry.pair
    (hg.forward.pair (hg.backward.pair (pages_paid mode)))))



end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 500000
universe u

abbrev Now {mode : Bool} {ι : Type u} (b : Bench mode ι) (t : Ty) :=
  b.Moves (fun _ => 0) t
abbrev vec (cl : Paint) := a (c cl)

variable {mode : Bool} {ι κ : Type u} {b : Bench mode ι} {z : Bench mode κ}
  {n W : ι → ℕ} {t : Ty} {cl : Paint} {f : κ → ι}

theorem atNow {x : ∀ i, Fin (n i) → T t}
    (h : Now b (a t) (fun i => shelf (x i))) (j : ∀ i, Fin (n i))
    (hj : b.FreeWord (fun i => (j i).val)) :
    Now b t (fun i => x i (j i)) :=
  (Can.look h hj.toMoves).congr (fun i => look_shelf _ (j i) _)

theorem arrayFin (hn : b.FreeWord n) (x : ∀ i, Fin (n i) → T t)
    (cost : ∀ i, Fin (n i) → ℕ)
    (step : (b.scan n).Moves (fun d => cost d.i (ix d)) t (fun d => x d.i (ix d))) :
    b.Moves (fun i => n i + ∑ j, cost i j) (a t) (fun i => shelf (x i)) := by
  let y (i : ι) (j : ℕ) := if h : j<n i then x i ⟨j,h⟩ else t.blank
  let u (i : ι) (j : ℕ) := if h : j<n i then cost i ⟨j,h⟩ else 0
  have cell : (b.scan n).Moves (fun d => u d.i d.j) t (fun d => y d.i d.j) :=
    (Can.congr step fun d => by simp only [y,dite_eq_left d.hj,ix]).mono
      (fun d => by simp only [u,dite_eq_left d.hj,ix,le_refl])
  exact ((arrayM (u:=u) (t:=t) hn y cell).congr (fun _ => shelf_tab _)).mono
    (fun i => by rw [sum_fin_eq_sum_range])

theorem fastArray (hn : b.FreeWord n) (x : ∀ i, Fin (n i) → T t)
    (step : Now (b.scan n) t (fun d => x d.i (ix d))) :
    b.Moves n (a t) (fun i => shelf (x i)) :=
  (arrayFin hn x (fun _ _ => 0) step).mono (by simp)

theorem accum (hn : b.FreeWord n) (x : ∀ i, Fin (n i) → ℂ)
    (step : Now (b.scan n) (c cl) (fun d => x d.i (ix d))) :
    b.Moves n (c cl) (fun i => ∑ j,x i j) := by
  let y (i : ι) (j : ℕ) := if h : j<n i then x i ⟨j,h⟩ else 0
  let acc (i : ι) (k : ℕ) := ∑ j∈range k,y i j
  have zero : Now b (c cl) (fun i => acc i 0) := Can.zero.congr fun _ => by simp [acc]
  have e : (b.climbs n (c cl) acc).FreeReads (b.scan n) id :=
    ⟨Can.pair Can.first Can.second.fst,Small.self _⟩
  have next : Now (b.climbs n (c cl) acc) (c cl) (fun d => acc d.i (d.j+1)) :=
    (Can.add (tokenNow (t:=c cl) b n acc) (step.transfer e)).congr fun d => by
      simp only [acc,sum_range_succ,y,dite_eq_left d.hj,id_eq,ix]
  exact ((repeatM (t:=c cl) (u:=fun _ _ => 0) hn acc zero next).congr
    (fun i => (sum_fin_eq_sum_range (x i)).symm)).mono (by simp)

theorem gateNow {q : ι → Bool} {x : ι → ℂ}
    (hq : Now b w (fun i => if q i then 1 else 0)) (hx : Now b (c cl) x) :
    Now b (c cl) (fun i => if q i then x i else 0) :=
  (Can.branch hq Can.zero hx).congr fun i => by cases q i <;> simp

theorem combine {x y : ∀ i, Fin (n i) → ℂ} (hn : b.FreeWord n)
    (hx : Now b (vec cl) (fun i => shelf (x i)))
    (hy : Now b (vec cl) (fun i => shelf (y i))) (neg : Bool) :
    b.Moves n (vec cl) (fun i => shelf (if neg then x i - y i else x i + y i)) := by
  have e := FreeReads.scan b n
  have j := scanIndex hn
  have xx := atNow (t:=c cl) (x:=fun d : During n => x d.i) (hx.transfer e) ix j
  have yy := atNow (t:=c cl) (x:=fun d : During n => y d.i) (hy.transfer e) ix j
  cases neg
  · exact fastArray (t:=c cl) hn (fun i => x i + y i) (Can.add xx yy)
  · exact fastArray (t:=c cl) hn (fun i => x i - y i) (Can.sub xx yy)

theorem pairAdd {x y : ∀ i, Fin (n i) → ℂ} (hn : b.FreeWord n)
    (hx : b.Moves W (vec cl) (fun i => shelf (x i)))
    (hy : b.Moves W (vec cl) (fun i => shelf (y i))) (neg : Bool) (le : ∀ i,n i ≤ W i) :
    b.Moves W (vec cl) (fun i => shelf (if neg then x i - y i else x i + y i)) := by
  let m := b.extend (p (vec cl) (vec cl)) fun i => (shelf (x i),shelf (y i))
  have e : m.FreeReads b id := FreeReads.extend (t:=p (vec cl) (vec cl)) b _
  have x0 : Now m (vec cl) (fun i => shelf (x i)) := Can.second.fst
  have y0 : Now m (vec cl) (fun i => shelf (y i)) := Can.second.snd
  exact Can.bind (Can.pair hx hy) (Can.mono (combine (hn.transfer e) x0 y0 neg) le)

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 620000
universe u
variable {mode : Bool} {ι κ : Type u} {b : Bench mode ι} {z : Bench mode κ}
  {f : κ → ι} {W B : ι → ℕ}

structure Loaded (b : Bench mode ι) {W B : ι → ℕ} (g : ∀ i, Wire (W i) (B i)) : Prop where
  width : b.FreeWord W
  buckets : b.FreeWord B
  fits : ∀ i, B i ≤ W i
  out : Now b grid (fun i => outTable (g i))
  back : Now b grid (fun i => inTable (g i))

structure Tests (b : Bench mode ι) {W : ι → ℕ} (q : ∀ i, Fin (W i) → Fin 8 → Bool) : Prop where
  get : ∀ {κ : Type u} {c : Bench mode κ} {f : κ → ι},
    c.FreeReads b f → ∀ (j : ∀ k, Fin (W (f k))) (l : κ → Fin 8),
    c.FreeWord (fun k => (j k).val) → c.FreeWord (fun k => (l k).val) →
    Now c w (fun k => if q (f k) (j k) (l k) then 1 else 0)

variable {g : ∀ i, Wire (W i) (B i)} {q : ∀ i, Fin (W i) → Fin 8 → Bool}

theorem Loaded.up (hg : Loaded b g) (e : z.FreeReads b f) :
    Loaded z (fun k => g (f k)) :=
  ⟨hg.width.transfer e,hg.buckets.transfer e,fun k => hg.fits (f k),
    hg.out.transfer e,hg.back.transfer e⟩

theorem Tests.up (hq : Tests b q) (e : z.FreeReads b f) :
    Tests z (fun k => q (f k)) := ⟨fun h => hq.get (h.next e)⟩

theorem Tests.all (b : Bench mode ι) (W : ι → ℕ) :
    Tests b (fun i (_ : Fin (W i)) (_ : Fin 8) => true) :=
  ⟨fun _ _ _ _ _ => Can.wc 1⟩

theorem Tests.read (h : Now b grid (fun i => flags (q i))) : Tests b q := by
  constructor
  intro κ z f e j l hj hl
  have row := atNow (t:=a w)
    (x:=fun k : κ => fun r => shelf fun t => if q (f k) r t then 1 else 0) (h.transfer e) j hj
  exact atNow (t:=w) (x:=fun k : κ => fun t => if q (f k) (j k) t then 1 else 0)
    row l hl

theorem Loaded.lookup (hg : Loaded b g) (j : ∀ i, Fin (W i)) (l : ι → Fin 8)
    (hj : b.FreeWord (fun i => (j i).val)) (hl : b.FreeWord (fun i => (l i).val)) :
    b.FreeWord (fun i => (g i (j i) (l i)).val) := by
  have row := atNow (t:=a w) (x:=fun i : ι => fun r => shelf fun t => (g i r t).val)
    hg.out j hj
  have dest := atNow (t:=w) (x:=fun i : ι => fun t => (g i (j i) t).val) row l hl
  exact ⟨dest.toPoly _,hg.buckets.small.mono fun i => (g i (j i) (l i)).isLt.le⟩

def degree {W B : ℕ} (g : Wire W B) (r : Fin B) := (cell g univ r).card

theorem degree_le {W B : ℕ} (g : Wire W B) (r : Fin B) :
    degree g r ≤ W*8 := (card_le_univ _).trans (by simp)

variable {r : ∀ i, Fin (B i)}

theorem Loaded.list (hg : Loaded b g) (hr : b.FreeWord (fun i => (r i).val)) :
    Now b (a w) (fun i => shelf fun j => (atKey (cell (g i) univ (r i)) j).val) :=
  atNow (t:=a w)
    (x:=fun i : ι => fun y => shelf fun j => (atKey (cell (g i) univ y) j).val)
    hg.back r hr

theorem Loaded.length (hg : Loaded b g) (hr : b.FreeWord (fun i => (r i).val)) :
    b.FreeWord (fun i => degree (g i) (r i)) := by
  have hs := (hg.width.small.mul (Small.const _ 8)).mono (fun i => degree_le (g i) (r i))
  exact ⟨(Can.len (hg.list (r:=r) hr) hs).toPoly _,hs⟩

theorem Loaded.entry (hg : Loaded b g) (hr : b.FreeWord (fun i => (r i).val))
    (j : ∀ i, Fin (degree (g i) (r i))) (hj : b.FreeWord (fun i => (j i).val)) :
    b.FreeWord (fun i => (atKey (cell (g i) univ (r i)) (j i)).val) := by
  have read := atNow (t:=w)
    (x:=fun i : ι => fun t => (atKey (cell (g i) univ (r i)) t).val)
    (hg.list (r:=r) hr) j hj
  exact ⟨read.toPoly _,(hg.width.small.mul (Small.const _ 8)).mono fun i =>
    (atKey (cell (g i) univ (r i)) (j i)).isLt.le⟩

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 650000
universe u
variable {mode : Bool} {cl : Paint} {ι : Type u} {b : Bench mode ι}
  {W B : ι → ℕ} {g : ∀ i, Wire (W i) (B i)} {q : ∀ i, Fin (W i) → Fin 8 → Bool}
  {x : ∀ i, Fin (W i) → ℂ} {y : ∀ i, Fin (B i) → ℂ}

theorem Loaded.rowPush (hg : Loaded b g) (hq : Tests b q)
    (hx : Now b (vec cl) (fun i => shelf (x i)))
    (r : ∀ i, Fin (B i)) (hr : b.FreeWord (fun i => (r i).val)) :
    b.Moves (fun i => degree (g i) (r i)) (c cl)
      (fun i => push (g i) (q i) (x i) (r i)) := by
  let n (i : ι) := degree (g i) (r i)
  let v (i : ι) (e : Edge (W i)) := if q i e.1 e.2 then x i e.1 else 0
  let key (i : ι) (j : Fin (n i)) := unpackEdge (atKey (cell (g i) univ (r i)) j)
  have hn := hg.length (r:=r) hr
  refine Can.congr (accum (cl:=cl) hn (fun i j => v i (key i j)) ?_)
    (fun i => cell_sum (g i) univ (r i) (v i))
  have e := FreeReads.scan b n
  have entry := (hg.up e).entry (r:=fun d : During n => r d.i) (hr.transfer e) ix (scanIndex hn)
  let j (d : During n) := (key d.i (ix d)).1
  let l (d : During n) := (key d.i (ix d)).2
  have hj : (b.scan n).FreeWord (fun d => (j d).val) := entry.div (.wc 8)
  have hl : (b.scan n).FreeWord (fun d => (l d).val) := entry.residue (.wc 8)
  exact gateNow (hq.get e j l hj hl) (atNow (t:=c cl) (x:=fun d : During n => x d.i)
    (hx.transfer e) j hj)

theorem Loaded.rowPull (hg : Loaded b g) (hq : Tests b q)
    (hy : Now b (vec cl) (fun i => shelf (y i)))
    (j : ∀ i, Fin (W i)) (hj : b.FreeWord (fun i => (j i).val)) :
    b.Moves (fun _ => 8) (c cl) (fun i => pull (g i) (q i) (y i) (j i)) := by
  have eight : b.FreeWord (fun _ => 8) := .wc 8
  have e := FreeReads.scan b (fun _ => 8)
  have hl := scanIndex eight
  refine accum eight (fun i l => if q i (j i) l then y i (g i (j i) l) else 0) ?_
  have index := (hg.up e).lookup (fun d => j d.i) ix (hj.transfer e) hl
  exact gateNow (hq.get e (fun d => j d.i) ix (hj.transfer e) hl)
    (atNow (t:=c cl) (x:=fun d : During (fun _ : ι => 8) => y d.i)
      (hy.transfer e) (fun d => g d.i (j d.i) (ix d)) index)

theorem Loaded.pushM (hg : Loaded b g) (hq : Tests b q)
    (hx : Now b (vec cl) (fun i => shelf (x i))) :
    b.Moves W (vec cl) (fun i => shelf (push (g i) (q i) (x i))) := by
  have e := FreeReads.scan b B
  have cell := (hg.up e).rowPush (hq.up e) (hx.transfer e) ix (scanIndex hg.buckets)
  refine Can.weaken (arrayFin (t:=c cl) hg.buckets (fun i => push (g i) (q i) (x i))
    (fun i => degree (g i)) cell) ⟨9,?_⟩
  intro i
  simp only [degree,visits]
  have := hg.fits i
  omega

theorem Loaded.pullM (hg : Loaded b g) (hq : Tests b q)
    (hy : Now b (vec cl) (fun i => shelf (y i))) :
    b.Moves W (vec cl) (fun i => shelf (pull (g i) (q i) (y i))) := by
  have e := FreeReads.scan b W
  have cell := (hg.up e).rowPull (hq.up e) (hy.transfer e) ix (scanIndex hg.width)
  refine Can.weaken (arrayFin (t:=c cl) hg.width (fun i => pull (g i) (q i) (y i))
    (fun _ _ => 8) cell) ⟨9,?_⟩
  intro i
  simp only [sum_const,card_fin,smul_eq_mul]
  omega

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 680000
universe u
variable {mode : Bool} {cl : Paint} {ι : Type u} {b : Bench mode ι}
  {W B n : ι → ℕ} {g : ∀ i, Wire (W i) (B i)} {q : ∀ i, Fin (W i) → Fin 8 → Bool}
  {x : ∀ i, Fin (W i) → ℂ} {y : ∀ i, Fin (B i) → ℂ}
  {S : ∀ i, Finset (Fin (W i))}

theorem Loaded.pushAfter (hg : Loaded b g) (hq : Tests b q)
    (hx : b.Moves W (vec cl) (fun i => shelf (x i))) :
    b.Moves W (vec cl) (fun i => shelf (push (g i) (q i) (x i))) := by
  have e := FreeReads.extend (t:=vec cl) b (fun i => shelf (x i))
  exact Can.bind hx ((hg.up e).pushM (x:=x) (cl:=cl) (hq.up e) Can.second)

theorem Loaded.pullAfter (hg : Loaded b g) (hq : Tests b q)
    (hy : b.Moves W (vec cl) (fun i => shelf (y i))) :
    b.Moves W (vec cl) (fun i => shelf (pull (g i) (q i) (y i))) := by
  have e := FreeReads.extend (t:=vec cl) b (fun i => shelf (y i))
  exact Can.bind hy ((hg.up e).pullM (y:=y) (cl:=cl) (hq.up e) Can.second)

theorem Loaded.plus (hg : Loaded b g) (hq : Tests b q)
    (hx : Now b (vec cl) (fun i => shelf (x i)))
    (hy : Now b (vec cl) (fun i => shelf (y i))) :
    b.Moves W (vec cl) (fun i =>
      shelf (x i + pull (g i) (q i) (y i - check (g i) (x i)))) := by
  have v := hg.pushM (Tests.all b W) hx
  have diff := pairAdd hg.buckets (Can.anyCost hy) v true hg.fits
  exact pairAdd hg.width (Can.anyCost hx) (hg.pullAfter hq diff) false (fun _ => le_rfl)

theorem Loaded.minus (hg : Loaded b g) (hq : Tests b q)
    (hx : Now b (vec cl) (fun i => shelf (x i)))
    (hy : Now b (vec cl) (fun i => shelf (y i))) :
    b.Moves W (vec cl) (fun i =>
      shelf (y i + push (g i) (q i) (x i - scatter (g i) (y i)))) := by
  have v := hg.pullM (Tests.all b W) hy
  have diff := pairAdd hg.width (Can.anyCost hx) v true (fun _ => le_rfl)
  exact pairAdd hg.buckets (Can.anyCost hy) (hg.pushAfter hq diff) false hg.fits

def work (W n : ℕ) := (W+1)*(n+1)

theorem iterate (hn : b.FreeWord n) (v : ∀ i, ℕ → Fin (B i) → ℂ)
    (zero : b.Moves W (vec cl) (fun i => shelf (v i 0)))
    (step : (b.climbs n (vec cl) (fun i t => shelf (v i t))).Moves
      (fun d => W d.i) (vec cl) (fun d => shelf (v d.i (d.j+1)))) :
    b.Moves (fun i => work (W i) (n i)) (vec cl) (fun i => shelf (v i (n i))) := by
  refine Can.mono (Can.loop (t:=vec cl) (uB:=fun i _ => W i) (v:=fun i t => shelf (v i t))
    hn.toMoves zero step hn.small) ?_
  intro i
  simp only [sum_const,card_range,smul_eq_mul,work]
  nlinarith

theorem zeroPayload (cl : Paint) (hn : b.FreeWord n) :
    b.Moves n (vec cl) (fun i => shelf (0 : Fin (n i) → ℂ)) :=
  fastArray (t:=c cl) hn (fun i => (0 : Fin (n i) → ℂ)) Can.zero

theorem selectPlan (hp : Now b scheduleTy (fun i => plan (g i) (S i) (n i)))
    (t : ∀ i, Fin (n i)) (ht : b.FreeWord (fun i => (t i).val)) :
    Tests b (fun i => gate (g i) (pending (g i) (S i) (t i).val)) :=
  Tests.read (atNow (t:=grid)
    (x:=fun i : ι => fun j : Fin (n i) => flags (gate (g i) (pending (g i) (S i) j.val)))
    hp t ht)

theorem Loaded.decodeM (hg : Loaded b g)
    (hy : Now b (vec cl) (fun i => shelf (y i))) (hn : b.FreeWord n)
    (hp : Now b scheduleTy (fun i => plan (g i) (S i) (n i))) :
    b.Moves (fun i => work (W i) (n i)) (vec cl)
      (fun i => shelf (decode (g i) (S i) (y i) (n i))) := by
  let v (i : ι) := decode (g i) (S i) (y i)
  let state (i : ι) (t : ℕ) := shelf (v i t)
  refine iterate hn v (zeroPayload cl hg.width) ?_
  have e := FreeReads.climbs (t:=vec cl) b n state
  have flags := selectPlan (hp.transfer e) ix (climbIndex hn (t:=vec cl) state)
  exact (hg.up e).plus flags
    (x:=fun d : During n => v d.i d.j) (tokenNow (t:=vec cl) b n state) (hy.transfer e)

theorem Loaded.reverseM (hg : Loaded b g)
    (hx : Now b (vec cl) (fun i => shelf (x i))) (hn : b.FreeWord n)
    (hp : Now b scheduleTy (fun i => plan (g i) (S i) (n i))) :
    b.Moves (fun i => work (W i) (n i)) (vec cl)
      (fun i => shelf (reverse (g i) (S i) (n i) (x i) (n i))) := by
  let v (i : ι) := reverse (g i) (S i) (n i) (x i)
  let state (i : ι) (t : ℕ) := shelf (v i t)
  refine iterate hn v ((zeroPayload cl hg.buckets).mono hg.fits) ?_
  have e := FreeReads.climbs (t:=vec cl) b n state
  have t := (hn.transfer e).sub ((climbIndex hn (t:=vec cl) state).add (.wc 1))
  let k (d : During n) : Fin (n d.i) := ⟨n d.i-(d.j+1),by have := d.hj;omega⟩
  have flags := selectPlan (hp.transfer e) k t
  exact (hg.up e).minus flags (hx.transfer e)
    (y:=fun d : During n => v d.i d.j) (tokenNow (t:=vec cl) b n state)

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 720000
universe u

def middle (d : ℕ) (S : Finset (Fin (Wd d))) (h : Fin (Wd d) → ℂ)
    (u : Fin (2^d) → ℂ) :=
  reverse (graph d) S (rounds d) (h * decode (graph d) S u (rounds d)) (rounds d)

theorem recover (d : ℕ) (S : Finset (Fin (Wd d))) (hs : 65536*S.card ≤ Wd d)
    (h x : Fin (Wd d) → ℂ) (hx : ∀ i∉S,x i=0) (i : Fin (Wd d)) (hi : i∈S) :
    scatter (graph d) (middle d S h (check (graph d) x)) i = h i*x i := by
  have exactX := decode_exact (graph d) (graph_valid d) (width_pow d) hs x hx
  unfold middle rounds
  rw [exactX]
  exact reverse_exact (graph d) (graph_valid d) (width_pow d) hs (h*x) i hi

theorem repair (d : ℕ) (S : Finset (Fin (Wd d))) (hs : 65536*S.card ≤ Wd d)
    (P L R H x : Fin (Wd d) → ℂ) (z : ℂ) (hL : ∀ i∉S,L i=0) (hR : ∀ i∉S,R i=0)
    (point : ∀ i,P i + L i * H i * R i = z) :
    P*x + L*scatter (graph d) (middle d S H (check (graph d) (R*x))) = z • x := by
  funext i
  have hp := point i
  simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  by_cases hi : i∈S
  · rw [recover d S hs H (R*x) (fun j hj => by simp [hR j hj]) i hi,Pi.mul_apply,←hp]
    ring
  · simp only [hL i hi,zero_mul,add_zero] at hp ⊢
    rw [hp]

variable {mode : Bool} {cl : Paint} {ι : Type u} {b : Bench mode ι}
  {d : ι → ℕ}
  {S : ∀ i, Finset (Fin (Wd (d i)))}
  {h x : ∀ i, Fin (Wd (d i)) → ℂ}
  {y : ∀ i, Fin (2^(d i)) → ℂ}

def charge (d : ℕ) := work (Wd d) (rounds d)

theorem width_le_charge (d : ℕ) : Wd d ≤ charge d := by
  unfold charge work
  exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

structure Ready (b : Bench mode ι) (d : ι → ℕ) : Prop where
  loaded : Loaded b (fun i => graph (d i))
  count : b.FreeWord (fun i => rounds (d i))
  all : Now b (a scheduleTy) (fun i => pages (d i))

theorem readBook (h : Now b bookTy (fun i => book (d i)))
    (hw : Small b.size (fun i => Wd (d i))) : Ready b d := by
  have fit (i : ι) : 2^d i ≤ Wd (d i) := by unfold Wd;omega
  have r : Small b.size (fun i => rounds (d i)) :=
    ((Small.const _ 3).mul (hw.add (Small.const _ 1))).mono fun i =>
      Nat.mul_le_mul_left 3 (Nat.add_le_add_right
        (by rw [width_pow]; exact Nat.lt_two_pow_self.le) 1)
  refine ⟨⟨⟨(Can.fst h).toPoly _,hw⟩,⟨(Can.fst (Can.snd h)).toPoly _,hw.mono fit⟩,fit,?_,?_⟩,
    ⟨(Can.fst (Can.snd (Can.snd h))).toPoly _,r⟩,?_⟩
  · exact Can.fst (Can.snd (Can.snd (Can.snd h)))
  · exact Can.fst (Can.snd (Can.snd (Can.snd (Can.snd h))))
  · exact Can.snd (Can.snd (Can.snd (Can.snd (Can.snd h))))

theorem Ready.select (u : Ready b d)
    (key : ∀ i, Fin (2^Wd (d i))) (hk : b.FreeWord (fun i => (key i).val)) :
    Now b scheduleTy
      (fun i => plan (graph (d i)) (mask (Wd (d i)) (key i).val) (rounds (d i))) :=
  atNow (t:=scheduleTy) (x:=fun i : ι => fun k : Fin (2^Wd (d i)) =>
    plan (graph (d i)) (mask (Wd (d i)) k.val) (rounds (d i))) u.all key hk

theorem diagonal {n : ι → ℕ} {h x : ∀ i, Fin (n i) → ℂ} (hn : b.FreeWord n)
    (hh : Now b (vec .scalar) (fun i => shelf (h i)))
    (hx : Now b (vec cl) (fun i => shelf (x i))) :
    b.Moves n (vec cl) (fun i => shelf (h i*x i)) := by
  have e := FreeReads.scan b n
  have j := scanIndex hn
  exact fastArray (t:=c cl) hn (fun i => h i*x i)
    (Can.mul (atNow (t:=sc) (x:=fun i : During n => h i.i) (hh.transfer e) ix j)
      (atNow (t:=c cl) (x:=fun i : During n => x i.i) (hx.transfer e) ix j))

theorem Ready.central (u : Ready b d)
    (hp : Now b scheduleTy (fun i => plan (graph (d i)) (S i) (rounds (d i))))
    (hh : Now b (a sc) (fun i => shelf (h i)))
    (hy : Now b (vec cl) (fun i => shelf (y i))) :
    b.Moves (fun i => charge (d i)) (vec cl)
      (fun i => shelf (middle (d i) (S i) (h i) (y i))) := by
  let x (i : ι) := decode (graph (d i)) (S i) (y i) (rounds (d i))
  have run := u.loaded.decodeM hy u.count hp
  have e := FreeReads.extend (t:=vec cl) b (fun i => shelf (x i))
  have diag := diagonal (x:=x) (cl:=cl) (u.loaded.width.transfer e) (hh.transfer e) Can.second
  have values := Can.bind run (Can.mono diag (fun i => width_le_charge (d i)))
  have e' := FreeReads.extend (t:=vec cl) b (fun i => shelf (h i*x i))
  exact Can.bind values ((u.loaded.up e').reverseM (x:=fun i => h i*x i)
    (cl:=cl) Can.second (u.count.transfer e') (hp.transfer e'))

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector Pro8.MixedLifts
noncomputable section
set_option maxHeartbeats 780000
universe u

abbrev Tile (V W : ℕ) := Fin V → Fin W → ℂ
abbrev tileTy (cl : Paint) := a (vec cl)

def tile {V W : ℕ} (x : Tile V W) := shelf fun j => shelf (x j)
abbrev address {W V : ℕ} (i : Fin W) (j : Fin V) := finProdFinEquiv (i,j)
def columns (V W : ℕ) (x : Line) : Tile V W := fun j i => x (address i j).val
def flatten {V W : ℕ} (x : Tile V W) : Line := fun n =>
  if h : n<W*V then x (Fin.modNat ⟨n,h⟩) (Fin.divNat ⟨n,h⟩) else 0

theorem flat_at {V W : ℕ} (x : Tile V W) (i : Fin W) (j : Fin V) :
    flatten x (address i j).val = x j i := by
  rw [flatten,dite_eq_left (address i j).isLt]
  change x (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1 = _
  rw [Equiv.symm_apply_apply]

variable {mode : Bool} {cl : Paint} {ι κ : Type u} {b : Bench mode ι}
  {z : Bench mode κ} {f : κ → ι}
  {V W B d : ι → ℕ} {x : ∀ i, Tile (V i) (W i)}

theorem addressM (hv : b.FreeWord V)
    (r : ∀ i, Fin (W i)) (j : ∀ i, Fin (V i))
    (hr : b.FreeWord (fun i => (r i).val)) (hj : b.FreeWord (fun i => (j i).val)) :
    b.FreeWord (fun i => (address (r i) (j i)).val) := hj.add (hv.mul hr)

theorem readTile (hx : Now b (tileTy cl) (fun i => tile (x i)))
    (j : ∀ i, Fin (V i)) (hj : b.FreeWord (fun i => (j i).val)) :
    Now b (vec cl) (fun i => shelf (x i (j i))) :=
  atNow (t:=vec cl) (x:=fun i : ι => fun k => shelf (x i k)) hx j hj

theorem readCell (hx : Now b (tileTy cl) (fun i => tile (x i)))
    (j : ∀ i, Fin (V i)) (r : ∀ i, Fin (W i))
    (hj : b.FreeWord (fun i => (j i).val)) (hr : b.FreeWord (fun i => (r i).val)) :
    Now b (c cl) (fun i => x i (j i) (r i)) :=
  atNow (t:=c cl) (x:=fun i : ι => x i (j i)) (readTile hx j hj) r hr

theorem tileColumns (hv : b.FreeWord V) (x : ∀ i, Tile (V i) (W i))
    (cost : ι → ℕ)
    (each : (b.scan V).Moves (fun d => cost d.i) (vec cl)
      (fun d => shelf (x d.i (ix d)))) :
    b.Moves (fun i => V i * (cost i + 1)) (tileTy cl) (fun i => tile (x i)) := by
  refine Can.mono (arrayFin (t:=vec cl) hv (fun i j => shelf (x i j))
    (fun i _ => cost i) each) ?_
  intro i
  simp only [sum_const,card_fin,smul_eq_mul,Nat.mul_succ]
  omega

theorem readLine {v : ι → Line} (hv : b.FreeWord V) (hw : b.FreeWord W)
    (hx : Now b (vec cl) (fun i => Tape.tab (W i*V i) (v i))) :
    b.Moves (fun i => V i*(W i+1)) (tileTy cl)
      (fun i => tile (columns (V i) (W i) (v i))) := by
  have e := FreeReads.scan b V
  have n := hw.transfer e
  have e' := FreeReads.scan (b.scan V) (fun d => W d.i)
  let D := During (fun d : During V => W d.i)
  have addr := addressM (hv.transfer (e'.next e)) ix (fun d => ix d.i)
    (scanIndex n) ((scanIndex hv).transfer e')
  refine tileColumns (cl:=cl) hv (fun i => columns (V i) (W i) (v i)) W ?_
  refine fastArray (t:=c cl) n (fun d => columns (V d.i) (W d.i) (v d.i) (ix d)) ?_
  exact Can.pick (t:=c cl) (n:=fun d : D => W d.i.i * V d.i.i) (fun d : D => v d.i.i)
    (hx.transfer (e'.next e)) addr.toMoves (fun d => (address (ix d) (ix d.i)).isLt)

theorem writeLine (hv : b.FreeWord V) (hw : b.FreeWord W)
    (hx : Now b (tileTy cl) (fun i => tile (x i))) :
    b.Moves (fun i => W i*V i) (vec cl)
      (fun i => Tape.tab (W i*V i) (flatten (x i))) := by
  let n i := W i*V i
  have e := FreeReads.scan b n
  have addr := scanIndex (hw.mul hv)
  have rd := readCell (hx.transfer e) (fun d => (ix d).modNat) (fun d => (ix d).divNat)
    (addr.residue (hv.transfer e)) (addr.div (hv.transfer e))
  exact arrayNow (t:=c cl) (hw.mul hv) (fun i => flatten (x i))
    (rd.congr fun d => by simp only [flatten,dite_eq_left (show d.j < W d.i * V d.i from d.hj),ix])

theorem Ready.up (u : Ready b d) (e : z.FreeReads b f) : Ready z (fun k => d (f k)) :=
  ⟨u.loaded.up e,u.count.transfer e,u.all.transfer e⟩

theorem Ready.gather (u : Ready b d) (hv : b.FreeWord V)
    {x : ∀ i, Tile (V i) (Wd (d i))}
    (hx : Now b (tileTy cl) (fun i => tile (x i))) :
    b.Moves (fun i => V i*(Wd (d i)+1)) (tileTy cl)
      (fun i => tile fun j => check (graph (d i)) (x i j)) := by
  have e := FreeReads.scan b V
  refine tileColumns (cl:=cl) hv (fun i j => check (graph (d i)) (x i j))
    (fun i => Wd (d i)) ?_
  exact (u.loaded.up e).pushM (Tests.all _ _) (readTile (hx.transfer e) ix (scanIndex hv))

theorem Ready.distribute (u : Ready b d) (hv : b.FreeWord V)
    {y : ∀ i, Tile (V i) (2^d i)}
    (hy : Now b (tileTy cl) (fun i => tile (y i))) :
    b.Moves (fun i => V i*(Wd (d i)+1)) (tileTy cl)
      (fun i => tile fun j => scatter (graph (d i)) (y i j)) := by
  have e := FreeReads.scan b V
  refine tileColumns (cl:=cl) hv (fun i j => scatter (graph (d i)) (y i j))
    (fun i => Wd (d i)) ?_
  exact (u.loaded.up e).pullM (Tests.all _ _) (readTile (hy.transfer e) ix (scanIndex hv))

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector Pro8.MixedLifts
noncomputable section
set_option maxHeartbeats 820000
universe u

section geometry
variable {B R U : ℕ} (A : Op) (x : Tile (R*U) B)

def lane (r : Fin (B*R)) : Line := fun j =>
  if h : j<U then x (address r.modNat ⟨j,h⟩) r.divNat else 0

def acted : Tile (R*U) B := fun j r =>
  A (lane x (address r j.divNat)) j.modNat.val

def childRows :=
  shelf fun r : Fin (B*R) => Tape.tab U (A (lane x r))

theorem lane_at (r : Fin B) (s : Fin R) (j : Fin U) :
    lane x (address r s) j.val = x (address s j) r := by
  rw [lane,dite_eq_left j.isLt]
  change x (address (finProdFinEquiv.symm (finProdFinEquiv (r,s))).2 j)
    (finProdFinEquiv.symm (finProdFinEquiv (r,s))).1 = _
  rw [Equiv.symm_apply_apply]

theorem acted_at (r : Fin B) (s : Fin R) (j : Fin U) :
    acted A x (address s j) r = A (lane x (address r s)) j.val := by
  change A (lane x (address r (finProdFinEquiv.symm (finProdFinEquiv (s,j))).1))
    (finProdFinEquiv.symm (finProdFinEquiv (s,j))).2.val = _
  rw [Equiv.symm_apply_apply]

end geometry

variable {mode : Bool} {cl : Paint} {ι : Type u} {b : Bench mode ι}
  {B R U : ι → ℕ} {x : ∀ i, Tile (R i*U i) (B i)} {A : ι → Op}

theorem laneM (hr : b.FreeWord R) (hu : b.FreeWord U)
    (hx : Now b (tileTy cl) (fun i => tile (x i)))
    (r : ∀ i, Fin (B i * R i)) (hj : b.FreeWord (fun i => (r i).val)) :
    b.Moves U (vec cl) (fun i => Tape.tab (U i) (lane (x i) (r i))) := by
  have e := FreeReads.scan b U
  have addr := addressM (hu.transfer e) (fun d => (r d.i).modNat) ix
    ((hj.residue hr).transfer e) (scanIndex hu)
  have v := readCell (hx.transfer e)
    (fun d => address (r d.i).modNat (ix d)) (fun d => (r d.i).divNat)
    addr ((hj.div hr).transfer e)
  exact arrayNow (t:=c cl) hu (fun i => lane (x i) (r i))
    (v.congr fun d => by simp only [lane,dite_eq_left d.hj,ix])

theorem putRows (hb : b.FreeWord B) (hr : b.FreeWord R) (hu : b.FreeWord U)
    (hx : Now b (tileTy cl) (fun i => childRows (A i) (x i))) :
    b.Moves (fun i => R i*U i*(B i+1)) (tileTy cl)
      (fun i => tile (acted (A i) (x i))) := by
  let V i := R i*U i
  let D := During (fun j : During V => B j.i)
  have hv := hr.mul hu
  have e := FreeReads.scan b V
  have e' := FreeReads.scan (b.scan V) (fun d => B d.i)
  have both := e'.next e
  have j := scanIndex hv
  have r := scanIndex (hb.transfer e)
  let which (d : D) := address (ix d) (ix d.i).divNat
  have addr := addressM (hr.transfer both) ix (fun d => (ix d.i).divNat) r
    ((j.div (hu.transfer e)).transfer e')
  have row := atNow (t:=vec cl)
    (x:=fun d : D => fun s => Tape.tab (U d.i.i) (A d.i.i (lane (x d.i.i) s)))
    (hx.transfer both) which addr
  refine tileColumns (cl:=cl) hv (fun i => acted (A i) (x i)) B ?_
  refine fastArray (t:=c cl) (hb.transfer e) (fun d => acted (A d.i) (x d.i) (ix d)) ?_
  exact Can.pick (t:=c cl) (n:=fun d : D => U d.i.i)
    (fun d : D => A d.i.i (lane (x d.i.i) (which d)))
    row ((j.residue (hu.transfer e)).transfer e').toMoves
    (fun d => (ix d.i).modNat.isLt)

variable {r : Port} {bank : Bank r ι} {hdr s t : Ty} {head : ι → T hdr}
  {src : ι → T s} {opCost fee n : ι → ℕ}

theorem repeated (hn : (antimix mode bank src).FreeWord n)
    (v : ∀ i, Fin (n i) → T t)
    (body : Able mode (bank.comap (During.i (n:=n))) (p s w) t
      (fun d => (src d.i,d.j)) (fun d => v d.i (ix d))
      (fun d => opCost d.i) (fun d => fee d.i)) :
    Able mode bank s (a t) src (fun i => shelf (v i))
      (fun i => n i*(opCost i+1)) (fun i => n i * fee i) := by
  let y (i : ι) (j : ℕ) := if h : j<n i then v i ⟨j,h⟩ else t.blank
  have step := body.cong (fun _ => rfl) (y':=fun d => y d.i d.j)
    (fun d => by simp only [y,dite_eq_left d.hj,ix])
  have run := Able.tab (Wb:=fun i _ => opCost i) (Zb:=fun i _ => fee i)
    (v:=y) (Able.of_can (b:=bank) hn.toMoves) step hn.small
  refine (run.cong (fun _ => rfl) (fun _ => shelf_tab _)).mono ?_ ?_
  · intro i
    simp only [zero_add,sum_const,card_range,smul_eq_mul,Nat.mul_succ]
    omega
  · intro i
    simp

theorem calls (hb : (antimix mode bank src).FreeWord B)
    (hr : (antimix mode bank src).FreeWord R) (hu : (antimix mode bank src).FreeWord U)
    (hx : Now (antimix mode bank src) (tileTy cl) (fun i => tile (x i)))
    (hh : Now (antimix mode bank src) hdr head)
    (child : Executes mode cl bank U (hdr:=hdr) head A opCost fee) :
    Able mode bank s (tileTy cl) src (fun i => childRows (A i) (x i))
      (fun i => B i*R i*(U i+opCost i+1)) (fun i => B i*R i*fee i) := by
  let n i := B i*R i
  let b := antimix mode bank src
  let F := bank.comap (During.i (n:=n))
  have e := FreeReads.scan b n
  have line := laneM (hr.transfer e) (hu.transfer e) (hx.transfer e) ix (scanIndex (hb.mul hr))
  have req := Able.of_can (b:=F) (Can.pair (hh.transfer e).anyCost line)
  have one := Able.reindex child (fun d : During n => (d.i,lane (x d.i) (ix d)))
  refine repeated (s:=s) (src:=src) (t:=vec cl) (n:=n) (opCost:=fun i => U i + opCost i)
    (fee:=fee) (hb.mul hr) (fun i j => Tape.tab (U i) (A i (lane (x i) j))) ?_
  exact (req.comp one).mono (fun _ => le_rfl) (fun _ => by simp)

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector Pro8.MixedLifts
noncomputable section
set_option maxHeartbeats 900000
universe u
variable {mode : Bool} {cl : Paint} {ι : Type u} {r : Port} {bank : Bank r ι}
  {hdr s t u : Ty} {head : ι → T hdr}
  {x : ι → T s} {y : ι → T t} {z : ι → T u} {W V F G : ι → ℕ}

def Pass (mode : Bool) (bank : Bank r ι) {hdr : Ty} (head : ι → T hdr) (s t : Ty)
    (x : ι → T s) (y : ι → T t) (W F : ι → ℕ) :=
  Able mode bank (p hdr s) t (fun i => (head i,x i)) y W F

theorem Pass.next (h : Pass mode bank (hdr:=hdr) head s t x y W F)
    (g : Pass mode bank (hdr:=hdr) head t u y z V G) :
    Pass mode bank (hdr:=hdr) head s u x z (fun i => W i+V i) (fun i => F i+G i) := by
  have saved : Able mode bank (p hdr s) hdr (fun i => (head i,x i)) head
      (fun _ => 0) (fun _ => 0) := Able.first
  exact ((saved.fork h).comp g).mono (fun _ => by simp) (fun _ => by simp)


def rowCharge (B R U cost : ℕ) := B*R*(U+cost+1)+R*U*(B+1)

variable {B R U : ι → ℕ} {A : ι → Op}
  {v : ∀ i, Tile (R i*U i) (B i)}

theorem endpoint (hb : (antimix mode bank head).FreeWord B)
    (hr : (antimix mode bank head).FreeWord R) (hu : (antimix mode bank head).FreeWord U)
    (child : Executes mode cl bank U (hdr:=hdr) head A W F) :
    Pass mode bank (hdr:=hdr) head (tileTy cl) (tileTy cl)
      (fun i => tile (v i)) (fun i => tile (acted (A i) (v i)))
      (fun i => rowCharge (B i) (R i) (U i) (W i)) (fun i => B i*R i*F i) := by
  let b := antimix mode bank head
  have e := FreeReads.extend (t:=tileTy cl) b (fun i => tile (v i))
  have out : Pass mode bank (hdr:=hdr) head (tileTy cl) (tileTy cl)
      (fun i => tile (v i)) (fun i => childRows (A i) (v i))
      (fun i => B i*R i*(U i+W i+1)) (fun i => B i*R i*F i) :=
    calls (s:=p hdr (tileTy cl)) (src:=fun i => (head i,tile (v i))) (x:=v)
      (hb.transfer e) (hr.transfer e) (hu.transfer e) Can.second Can.first child
  have e' := FreeReads.extend (t:=tileTy cl) b (fun i => childRows (A i) (v i))
  have back : Pass mode bank (hdr:=hdr) head (tileTy cl) (tileTy cl)
      (fun i => childRows (A i) (v i)) (fun i => tile (acted (A i) (v i)))
      (fun i => R i*U i*(B i+1)) (fun _ => 0) :=
    Able.of_can (putRows (x:=v) (A:=A) (cl:=cl) (hb.transfer e') (hr.transfer e')
      (hu.transfer e') Can.second)
  exact out.next back

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector Pro8.MixedLifts
noncomputable section
set_option maxHeartbeats 800000
universe u

structure Profile (d : ℕ) where
  key : Fin (2^Wd d)
  weight : Fin (Wd d) → ℂ

namespace Profile
variable {d : ℕ} (p : Profile d)

abbrev ty := Ty.p w (a sc)
def data : T ty := (p.key.val,shelf p.weight)
def support := mask (Wd d) p.key.val
def apply (x : Fin (2^d) → ℂ) := middle d p.support p.weight x

end Profile

def profiles {U d : ℕ} (p : Fin U → Profile d) := shelf fun j => (p j).data

def core {U d R : ℕ} (p : Fin U → Profile d)
    (x : Tile (R*U) (2^d)) : Tile (R*U) (2^d) := fun j => (p j.modNat).apply (x j)

abbrev boardTy := p bookTy (p w (p w (a Profile.ty)))

def board (d R U : ℕ) (p : Fin U → Profile d) : T boardTy :=
  (book d,R,U,profiles p)

variable {mode : Bool} {cl : Paint} {ι κ : Type u} {b : Bench mode ι}
  {z : Bench mode κ} {f : κ → ι} {d R U : ι → ℕ} {P : ∀ i, Fin (U i) → Profile (d i)}

structure Board (b : Bench mode ι) (d R U : ι → ℕ) (P : ∀ i, Fin (U i) → Profile (d i))
    : Prop where
  ready : Ready b d
  spectators : b.FreeWord R
  privateSize : b.FreeWord U
  keys : Small b.size (fun i => 2^Wd (d i))
  table : Now b (a Profile.ty) (fun i => profiles (P i))

theorem readBoard (data : Now b boardTy (fun i => board (d i) (R i) (U i) (P i)))
    (hr : Small b.size R) (hu : Small b.size U)
    (keys : Small b.size (fun i => 2^Wd (d i))) :
    Board b d R U P :=
  ⟨readBook (d:=d) (Can.fst data) (keys.mono fun _ => Nat.lt_two_pow_self.le),
    ⟨(Can.fst (Can.snd data)).toPoly _,hr⟩,⟨(Can.fst (Can.snd (Can.snd data))).toPoly _,hu⟩,
    keys,Can.snd (Can.snd (Can.snd data))⟩

theorem Board.up (c : Board b d R U P) (e : z.FreeReads b f) :
    Board z (fun j => d (f j)) (fun j => R (f j)) (fun j => U (f j))
      (fun j => P (f j)) :=
  ⟨c.ready.up e,c.spectators.transfer e,c.privateSize.transfer e,
    (c.keys.reindex f).trans e.covers,c.table.transfer e⟩

theorem Board.volume (c : Board b d R U P) : b.FreeWord (fun i => R i*U i) :=
  c.spectators.mul c.privateSize

theorem Board.sample (c : Board b d R U P)
    (j : ∀ i, Fin (U i)) (hj : b.FreeWord (fun i => (j i).val))
    {v : ∀ i, Fin (2^d i) → ℂ}
    (hv : Now b (vec cl) (fun i => shelf (v i))) :
    b.Moves (fun i => charge (d i)) (vec cl)
      (fun i => shelf ((P i (j i)).apply (v i))) := by
  have h := atNow (t:=Profile.ty) (x:=fun i : ι => fun k => (P i k).data) c.table j hj
  have hk : b.FreeWord (fun i => (P i (j i)).key.val) :=
    ⟨(Can.fst h).toPoly _,c.keys.mono fun i => (P i (j i)).key.isLt.le⟩
  exact c.ready.central (h:=fun i => (P i (j i)).weight)
    (c.ready.select (fun i => (P i (j i)).key) hk) (Can.snd h) hv

theorem Board.middle (c : Board b d R U P)
    {x : ∀ i, Tile (R i*U i) (2^d i)}
    (hx : Now b (tileTy cl) (fun i => tile (x i))) :
    b.Moves (fun i => R i*U i*(charge (d i)+1)) (tileTy cl)
      (fun i => tile (core (P i) (x i))) := by
  have e := FreeReads.scan b (fun i => R i*U i)
  have j := scanIndex c.volume
  exact tileColumns (cl:=cl) c.volume (fun i => core (P i) (x i)) (fun i => charge (d i))
    ((c.up e).sample (fun t => (ix t).modNat)
      (j.residue (c.privateSize.transfer e)) (readTile (hx.transfer e) ix j))

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open Finset Pro8.JointSelector
noncomputable section
set_option maxHeartbeats 800000

section linear
variable {W B : ℕ} (g : Wire W B) (q : Fin W → Fin 8 → Bool) (S : Finset (Fin W))

theorem push_linear (z : ℂ) (x y : Fin W → ℂ) :
    push g q (z • x+y) = z • push g q x + push g q y := by
  funext r
  simp only [push,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun e _ => by cases q e.1 e.2 <;> simp

theorem pull_linear (z : ℂ) (x y : Fin B → ℂ) :
    pull g q (z • x+y) = z • pull g q x + pull g q y := by
  funext r
  simp only [pull,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun j _ => by cases q r j <;> simp

theorem decode_linear (z : ℂ) (x y : Fin B → ℂ) (n : ℕ) :
    decode g S (z • x+y) n = z • decode g S x n + decode g S y n := by
  induction n with
  | zero => simp [decode]
  | succ n ih =>
    simp only [decode,ih,check,push_linear]
    rw [add_sub_add_comm,←smul_sub,pull_linear,smul_add,add_add_add_comm]

theorem reverse_linear (z : ℂ) (x y : Fin W → ℂ) (n i : ℕ) :
    reverse g S n (z • x+y) i = z • reverse g S n x i + reverse g S n y i := by
  induction i with
  | zero => simp [reverse]
  | succ i ih =>
    simp only [reverse,ih,scatter,pull_linear]
    rw [add_sub_add_comm,←smul_sub,push_linear,smul_add,add_add_add_comm]

end linear

section action
variable {V R U W B d : ℕ} (A : Op) (P : Fin U → Profile d)

theorem acted_linear (z : ℂ) (x y : Tile (R*U) B) :
    acted A (z • x+y) = z • acted A x + acted A y := by
  have h (r : Fin (B*R)) : lane (z • x+y) r = z • lane x r + lane y r := by
    funext j
    by_cases hj : j<U <;> simp [lane,hj]
  funext j r
  simp [acted,h]

theorem core_linear (z : ℂ) (x y : Tile (R*U) (2^d)) :
    core P (z • x+y) = z • core P x + core P y := by
  funext j
  simp only [core,Profile.apply,middle,Pi.add_apply,Pi.smul_apply,decode_linear,
    mul_add,mul_smul_comm,reverse_linear]

def outward (d : ℕ) (x : Tile V (Wd d)) : Tile V (2^d) := fun j => check (graph d) (x j)
def inward (d : ℕ) (x : Tile V (2^d)) : Tile V (Wd d) := fun j => scatter (graph d) (x j)

def passage (R : ℕ) (P : Fin U → Profile d) (A C : Op) (x : Line) : Line :=
  flatten (inward d (acted C (core P (acted A
    (outward d (columns (R*U) (Wd d) x))))))

theorem passage_linear (C : Op) (z : ℂ) (x y : Line) :
    passage R P A C (z • x+y) = z • passage R P A C x + passage R P A C y := by
  have out : outward d (columns (R*U) (Wd d) (z • x+y)) =
      z • outward d (columns (R*U) (Wd d) x) +
        outward d (columns (R*U) (Wd d) y) := by
    funext j
    exact push_linear (graph d) (fun _ _ => true) z (columns (R*U) (Wd d) x j) (columns (R*U) (Wd d) y j)
  have back (u v : Tile (R*U) (2^d)) :
      flatten (inward d (z • u+v)) = z • flatten (inward d u) + flatten (inward d v) := by
    funext n
    by_cases hn : n<Wd d*(R*U) <;> simp [flatten,inward,hn,scatter,pull_linear]
  rw [passage,passage,passage,out,acted_linear,core_linear,acted_linear,back]

def correction (R : ℕ) (P : Fin U → Profile d) (A C : Op) : Op where
  toFun := passage R P A C
  map_add' := fun x y => by simpa using passage_linear (R:=R) A P C 1 x y
  map_smul' := fun z x => by
    have hz : passage R P A C 0 = 0 := by
      simpa using (passage_linear (R:=R) A P C 1 0 0).symm
    simpa [hz] using passage_linear (R:=R) A P C z x 0

end action
end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector Pro8.MixedLifts
noncomputable section
set_option maxHeartbeats 1400000
universe u

def volume (d R U : ℕ) := Wd d*(R*U)
def sweep (d R U : ℕ) := R*U*(Wd d+1)
def ordinary (d R U L T : ℕ) :=
  sweep d R U + sweep d R U + rowCharge (2^d) R U L +
  R*U*(charge d+1) + rowCharge (2^d) R U T + sweep d R U + volume d R U

variable {mode : Bool} {cl : Paint} {ι : Type u} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → T hdr}
  {d R U L T F G : ι → ℕ} {P : ∀ i, Fin (U i) → Profile (d i)}
  {A C : ι → Op}

theorem runLine (h : Board (antimix mode bank head) d R U P)
    (out : Executes mode cl bank U (hdr:=hdr) head A L F)
    (back : Executes mode cl bank U (hdr:=hdr) head C T G) (x : ι → Line) :
    Act mode cl bank (fun i => volume (d i) (R i) (U i))
      (hdr:=hdr) head x (fun i => passage (R i) (P i) (A i) (C i) (x i))
      (fun i => ordinary (d i) (R i) (U i) (L i) (T i))
      (fun i => 2^d i*R i*(F i+G i)) := by
  let b := antimix mode bank head
  let v i := R i*U i
  let n i := Wd (d i)
  let w i := sweep (d i) (R i) (U i)
  let x0 i := Tape.tab (volume (d i) (R i) (U i)) (x i)
  let x1 i := columns (v i) (n i) (x i)
  let x2 i := outward (d i) (x1 i)
  let x3 i := acted (A i) (x2 i)
  let x4 i := core (P i) (x3 i)
  let x5 i := acted (C i) (x4 i)
  let x6 i := inward (d i) (x5 i)
  let x7 i := Tape.tab (volume (d i) (R i) (U i)) (flatten (x6 i))
  have widths := h.ready.loaded
  have e := FreeReads.extend (t:=vec cl) b x0
  have extended (z : ι → Tape (Tape ℂ)) := h.up (FreeReads.extend (t:=tileTy cl) b z)
  have s1 : Pass mode bank (hdr:=hdr) head (vec cl) (tileTy cl) x0
      (fun i => tile (x1 i)) w (fun _ => 0) :=
    Able.of_can (readLine (v:=x) (cl:=cl) (h.volume.transfer e)
      (widths.width.transfer e) Can.second)
  have h2 := extended (fun i => tile (x1 i))
  have s2 : Pass mode bank (hdr:=hdr) head (tileTy cl) (tileTy cl)
      (fun i => tile (x1 i)) (fun i => tile (x2 i)) w (fun _ => 0) :=
    Able.of_can (h2.ready.gather (cl:=cl) (x:=x1) h2.volume Can.second)
  have s3 := endpoint (v:=x2) widths.buckets h.spectators h.privateSize out
  have h4 := extended (fun i => tile (x3 i))
  have s4 : Pass mode bank (hdr:=hdr) head (tileTy cl) (tileTy cl)
      (fun i => tile (x3 i)) (fun i => tile (x4 i))
      (fun i => v i*(charge (d i)+1)) (fun _ => 0) :=
    Able.of_can (h4.middle (cl:=cl) (x:=x3) Can.second)
  have s5 := endpoint (v:=x4) widths.buckets h.spectators h.privateSize back
  have h6 := extended (fun i => tile (x5 i))
  have s6 : Pass mode bank (hdr:=hdr) head (tileTy cl) (tileTy cl)
      (fun i => tile (x5 i)) (fun i => tile (x6 i)) w (fun _ => 0) :=
    Able.of_can (h6.ready.distribute (cl:=cl) (y:=x5) h6.volume Can.second)
  have h7 := extended (fun i => tile (x6 i))
  have s7 : Pass mode bank (hdr:=hdr) head (tileTy cl) (vec cl)
      (fun i => tile (x6 i)) x7 (fun i => volume (d i) (R i) (U i)) (fun _ => 0) :=
    Able.of_can (writeLine (cl:=cl) (x:=x6) h7.volume h7.ready.loaded.width Can.second)
  have all := (((((s1.next s2).next s3).next s4).next s5).next s6).next s7
  exact Able.mono all (fun _ => le_rfl) fun _ => by simp [mul_add]

theorem execute (h : Board (antimix mode bank head) d R U P)
    (out : Executes mode cl bank U (hdr:=hdr) head A L F)
    (back : Executes mode cl bank U (hdr:=hdr) head C T G) :
    Executes mode cl bank (fun i => volume (d i) (R i) (U i))
      (hdr:=hdr) head (fun i => correction (R i) (P i) (A i) (C i))
      (fun i => ordinary (d i) (R i) (U i) (L i) (T i))
      (fun i => 2^d i*R i*(F i+G i)) := by
  let φ := (Prod.fst : ι × Line → ι)
  have e := FreeReads.along (antimix mode bank head) φ
  exact runLine (hdr:=hdr) (head:=fun t => head t.1) (bank:=bank.comap φ) (h.up e)
    (A:=fun t => A t.1) (C:=fun t => C t.1)
    (L:=fun t => L t.1) (T:=fun t => T t.1) (F:=fun t => F t.1) (G:=fun t => G t.1)
    (Able.reindex out (fun t : (ι × Line) × Line => (t.1.1,t.2)))
    (Able.reindex back (fun t : (ι × Line) × Line => (t.1.1,t.2))) Prod.snd

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector Pro8.MixedLifts
noncomputable section
set_option maxHeartbeats 600000

theorem ordinary_bound (d R U L T : ℕ) (hu : 0<U) :
    ordinary d R U L T ≤ 12*(d+4)*volume d R U + 2^d*R*(L+T) := by
  have hb : 0<2^d := Nat.two_pow_pos d
  have one : R ≤ 2^d * R := Nat.le_mul_of_pos_left _ hb
  have a : R*U ≤ 2^d * R * U := Nat.mul_le_mul_right _ one
  have b : 2^d * R ≤ 2^d * R * U := Nat.le_mul_of_pos_right _ hu
  have c := Nat.mul_le_mul_left d a
  unfold ordinary sweep rowCharge charge volume work rounds Wd
  nlinarith [Nat.zero_le (d * 2^d * R * U)]


universe u
variable {mode : Bool} {cl : Paint} {ι : Type u} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → T hdr}
  {d R U L F : ι → ℕ} {P : ∀ i, Fin (U i) → Profile (d i)}
  {A : ι → Op}

theorem equal_rows (h : Board (antimix mode bank head) d R U P)
    (hu : ∀ i,0<U i) (row : Executes mode cl bank U (hdr:=hdr) head A L F) :
    Executes mode cl bank (fun i => volume (d i) (R i) (U i))
      (hdr:=hdr) head (fun i => correction (R i) (P i) (A i) (A i))
      (fun i => 12*(d i+4)*volume (d i) (R i) (U i) + 2*2^d i*R i*L i)
      (fun i => 2*2^d i*R i*F i) := by
  refine Able.mono (execute h row row) ?_ ?_
  · intro i
    exact (ordinary_bound (d i.1) (R i.1) _ (L i.1) (L i.1) (hu i.1)).trans (by
      apply le_of_eq;ring)
  · intro i
    apply le_of_eq
    ring

end
end Pro9.B10.Sparse

end

section


namespace Pro8.Path

open Finset
variable {A : Type*} [NonUnitalRing A]

def ad (x y : A) : A := x * y - y * x

def chain (X : ℕ → A) (Z : A) : ℕ → A
  | 0 => Z
  | k+1 => ad (X k) (chain X Z k)

private theorem vanish {x y z : A} (hy : Commute x y) (hz : Commute x z) :
    ad x (ad y z) = 0 :=
  sub_eq_zero.mpr ((hy.mul_right hz).sub_right (hz.mul_right hy)).eq

variable {X : ℕ → A} {n : ℕ}

private theorem isolate (far : ∀ i j, i+1 < j → j ≤ n → Commute (X j) (X i))
    {k j : ℕ} {Y : A} (hj : k < j) (hn : j ≤ n)
    (quiet : ∀ i, k < i → i ≤ n → Commute (X i) Y) :
    ad (X j) (ad (∑ i ∈ range n, X i) Y) = ad (X j) (ad (X k) Y) := by
  have expand : ad (∑ i ∈ range n, X i) Y = ∑ i ∈ range n, ad (X i) Y := by
    simp only [ad, sum_mul, mul_sum, sum_sub_distrib]
  rw [expand, ad, mul_sum, sum_mul, ← sum_sub_distrib]
  apply sum_eq_single_of_mem k (mem_range.mpr (lt_of_lt_of_le hj hn))
  intro i hi h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact vanish (far i j (Nat.lt_of_le_of_lt h hj) hn) (quiet j hj hn)
  · have e : ad (X i) Y = 0 := sub_eq_zero.mpr (quiet i h (mem_range.mp hi).le).eq
    rw [e, mul_zero, zero_mul, sub_self]

theorem final_commutator (X : ℕ → A) (Z : A) (n : ℕ)
    (start : ∀ j, 0 < j → j ≤ n → Commute (X j) Z)
    (far : ∀ i j, i+1 < j → j ≤ n → Commute (X j) (X i)) :
    ad (X n) ((ad (∑ i ∈ range n, X i))^[n] Z) = chain X Z (n+1) := by
  let Y := fun k => (ad (∑ i ∈ range n, X i))^[k] Z
  suffices ∀ k, k ≤ n → ad (X k) (Y k) = chain X Z (k+1) ∧
      ∀ j, k < j → j ≤ n → Commute (X j) (Y k) from (this n le_rfl).1
  intro k hk
  induction k with
  | zero => exact ⟨rfl, start⟩
  | succ k ih =>
    obtain ⟨step, quiet⟩ := ih (Nat.le_of_succ_le hk)
    have next : Y (k+1) = ad (∑ i ∈ range n, X i) (Y k) :=
      Function.iterate_succ_apply' _ _ _
    rw [next]
    constructor
    · exact (isolate far (Nat.lt_succ_self k) hk quiet).trans (congrArg (ad (X (k+1))) step)
    · intro j hj hn
      have hkj := Nat.lt_trans (Nat.lt_succ_self k) hj
      apply sub_eq_zero.mp
      exact (isolate far hkj hn quiet).trans (vanish (far k j hj hn) (quiet j hkj hn))

private theorem ad_nsmul (x y : A) (q : ℕ) : ad x (q • y) = q • ad x y := by
  change AddMonoidHom.mulLeft x (q • y) - AddMonoidHom.mulRight x (q • y) =
    q • (x * y - y * x)
  rw [map_nsmul, map_nsmul, nsmul_sub]
  rfl

theorem propagate (X V : ℕ → A) (n q : ℕ)
    (start : ∀ j, 0 < j → j ≤ n → Commute (X j) (V 0))
    (far : ∀ i j, i+1 < j → j ≤ n → Commute (X j) (X i))
    (step : ∀ i, i ≤ n → ad (X i) (V i) = q • V (i+1)) :
    ad (X n) ((ad (∑ i ∈ range n, X i))^[n] (V 0)) = q^(n+1) • V (n+1) := by
  rw [final_commutator X (V 0) n start far]
  suffices ∀ k, k ≤ n+1 → chain X (V 0) k = q^k • V k from this _ le_rfl
  intro k hk
  induction k with
  | zero => rw [chain, pow_zero, one_nsmul]
  | succ k ih =>
    rw [chain, ih (Nat.le_of_succ_le hk), ad_nsmul, step k (Nat.le_of_succ_le_succ hk),
      pow_succ', mul_nsmul]

end Pro8.Path


namespace Pro8.Path

open Finset
variable {A I : Type*} [Ring A]

def edges (g : I → A) (s : ℕ → Finset I) (p : I → I) (i : ℕ) : A :=
  ∑ c ∈ s (i+1), g c * g (p c)

theorem tree (g : I → A) (s : ℕ → Finset I) (p : I → I) (n : ℕ)
    (square : ∀ u, g u * g u = 1)
    (anti : ∀ u v, u ≠ v → g u * g v = -(g v * g u))
    (apart : ∀ i j, i < j → Disjoint (s i) (s j))
    (parent : ∀ i c, c ∈ s (i+1) → p c ∈ s i) :
    ad (edges g s p n) ((ad (∑ i ∈ range n, edges g s p i))^[n] (∑ v ∈ s 0, g v)) =
      (2 : ℕ)^(n+1) • ∑ v ∈ s (n+1), g v := by
  have ne {i j v c} (h : i < j) (hv : v ∈ s i) (hc : c ∈ s j) : v ≠ c := by
    rintro rfl
    exact disjoint_left.mp (apart _ _ h) hv hc
  have off {c v : I} (h : v ≠ c) (hp : v ≠ p c) : Commute (g c * g (p c)) (g v) := by
    show g c * g (p c) * g v = g v * (g c * g (p c))
    rw [mul_assoc, anti _ _ hp.symm, mul_neg, ← mul_assoc, anti _ _ h.symm,
      neg_mul, neg_neg, mul_assoc]
  have earlier {i j v} (h : i < j) (hv : v ∈ s i) : Commute (edges g s p j) (g v) := by
    apply Commute.sum_left
    intro c hc
    exact off (ne (Nat.lt_succ_of_lt h) hv hc) (ne h hv (parent j c hc))
  apply propagate (edges g s p) (fun i => ∑ v ∈ s i, g v) n 2
  · exact fun _ h _ => Commute.sum_right _ _ _ (fun _ hv => earlier h hv)
  · intro i j h _
    exact Commute.sum_right _ _ _ fun c hc =>
      (earlier h hc).mul_right (earlier (Nat.lt_of_succ_lt h) (parent i c hc))
  · intro i _
    rw [ad, edges, sum_mul, mul_sum, ← sum_sub_distrib, two_nsmul, ← sum_add_distrib]
    apply sum_congr rfl
    intro c hc
    have pc := parent i c hc
    have diff := fun {v} (hv : v ∈ s i) => ne (Nat.lt_succ_self i) hv hc
    rw [mul_sum, sum_mul, ← sum_sub_distrib]
    rw [sum_eq_single_of_mem (p c) pc (fun v hv h => sub_eq_zero.mpr (off (diff hv) h).eq)]
    rw [mul_assoc, square, mul_one, ← mul_assoc, anti _ _ (diff pc), neg_mul,
      mul_assoc, square, mul_one, sub_neg_eq_add]

end Pro8.Path

end

section

namespace Pro8.Path
open Finset
local notation "Line" => (ℕ → ℂ)
local notation "Op" => Module.End ℂ (ℕ → ℂ)
noncomputable section
set_option maxHeartbeats 1200000

def coeff (n j : ℕ) : ℂ := (-1)^j * (n.choose j : ℂ)

theorem coeff_zero (n : ℕ) : coeff n 0 = 1 := by simp [coeff]
theorem coeff_next (n j : ℕ) :
    coeff (n+1) (j+1) = coeff n (j+1) - coeff n j := by
  unfold coeff
  rw [Nat.choose_succ_succ', Nat.cast_add, pow_succ]
  ring

private theorem balance (n j : ℕ) :
    coeff n (j+1) * ((j:ℂ)+1) = -coeff n j * ((n:ℂ)-j) := by
  induction n generalizing j with
  | zero =>
    cases j <;> simp [coeff, Nat.choose]
  | succ n ih =>
    rw [coeff_next, Nat.cast_succ, sub_mul, ih]
    cases j with
    | zero => simp [coeff_zero]; ring
    | succ j =>
      rw [coeff_next, Nat.cast_succ]
      calc
        _ = -coeff n (j+1) * (n:ℂ) - coeff n (j+1) := by ring
        _ = -coeff n (j+1) * ((n:ℂ)-j) - coeff n (j+1) * ((j:ℂ)+1) := by ring
        _ = _ := by rw [ih]; ring

theorem coeff_step (n j : ℕ) :
    coeff n (j+1) = -coeff n j * ((n:ℂ)-j) * ((j:ℂ)+1)⁻¹ := by
  have h : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [←balance, mul_assoc, mul_inv_cancel₀ h, mul_one]

variable {R : Type*} [Ring R] [Module ℂ R]

def horner (A Z : R) (n k : ℕ) : R :=
  ∑ j ∈ range (k+1), coeff n j • (A^(k-j) * Z * A^j)

theorem horner_zero (A Z : R) (n : ℕ) : horner A Z n 0 = Z := by
  simp [horner, coeff_zero]

variable [SMulCommClass ℂ R R]

theorem horner_succ (A Z : R) (n k : ℕ) :
    horner A Z n (k+1) = A * horner A Z n k + coeff n (k+1) • (Z * A^(k+1)) := by
  rw [horner, sum_range_succ, horner, mul_sum, Nat.sub_self, pow_zero, one_mul]
  congr 1
  apply sum_congr rfl
  intro j hj
  have e : k+1-j = k-j+1 := by have := mem_range.mp hj; omega
  rw [e, pow_succ', mul_smul_comm, mul_assoc A, mul_assoc A]

variable [IsScalarTower ℂ R R]

private theorem raise_degree (A Z : R) (n : ℕ) :
    horner A Z (n+1) (n+1) = ad A (horner A Z n n) := by
  have extra : horner A Z n (n+1) = A * horner A Z n n := by
    rw [horner_succ]
    have h : coeff n (n+1) = 0 := by
      simp [coeff]
    rw [h, zero_smul, add_zero]
  rw [ad, ←extra]
  unfold horner
  rw [sum_range_succ' _ (n+1), sum_range_succ' (fun j =>
    coeff n j • (A^(n+1-j) * Z * A^j)) (n+1), sum_mul,
    coeff_zero, coeff_zero, add_sub_right_comm]
  congr 1
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [coeff_next, sub_smul, Nat.succ_sub_succ_eq_sub, smul_mul_assoc, mul_assoc _ (A^j),
    ←pow_succ]

theorem horner_eq (A Z : R) (n : ℕ) : horner A Z n n = (ad A)^[n] Z := by
  induction n with
  | zero => exact horner_zero A Z 0
  | succ n ih => rw [raise_degree, ih, Function.iterate_succ_apply']

def current (A Z : Op) (x : Line) (n k : ℕ) : Line × Line :=
  ((A^k) x, horner A Z n k x)

theorem current_zero (A Z : Op) (x : Line) (n : ℕ) :
    current A Z x n 0 = (x, Z x) := by
  rw [current, horner_zero, pow_zero, Module.End.one_apply]

theorem current_succ (A Z : Op) (x : Line) (n k : ℕ) :
    current A Z x n (k+1) =
      (A (current A Z x n k).1,
        A (current A Z x n k).2 + coeff n (k+1) • Z (A (current A Z x n k).1)) := by
  simp only [current, horner_succ, pow_succ' A k, Module.End.mul_apply,
    LinearMap.add_apply, LinearMap.smul_apply]

theorem current_end (A Z : Op) (x : Line) (n : ℕ) :
    (current A Z x n n).2 = ((ad A)^[n] Z) x := by
  rw [current, horner_eq]

end
end Pro8.Path

end

section

namespace Pro8.PathPaid
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector Pro8.MixedLifts
noncomputable section
set_option maxHeartbeats 2400000
universe u v

abbrev Pack (cl : Paint) := p sc (p sc (p sc (p (ary cl) (ary cl))))

def state (cl : Paint) (N : ℕ) (A Z : Op) (x : Line) (n k : ℕ) : (Pack cl).T :=
  (Path.coeff n k, (n:ℂ)-k, (k:ℂ)+1,
    Tape.tab N (Path.current A Z x n k).1,
    Tape.tab N (Path.current A Z x n k).2)

theorem scaledAdd {κ : Type v} {m : Bool} {cl : Paint} {b : Bench m κ}
    {N : κ → ℕ} {c : κ → ℂ} {x y : κ → Line}
    (len : Small b.size N)
    (hc : b.Moves (fun _ => 0) sc c)
    (hx : b.Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (N i) (x i)))
    (hy : b.Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (N i) (y i))) :
    b.Moves N (ary cl) (fun i => Tape.tab (N i) (x i + c i • y i)) := by
  have hn : b.FreeWord N := ⟨(Can.len hx len).toPoly _,len⟩
  let E := FreeReads.scan b N
  have j := scanIndex hn
  have a := Can.pick (t := Ty.c cl) (n := fun t : During N => N t.i)
    (fun t => x t.i) (hx.transfer E) j.toMoves fun t => t.hj
  have d := Can.pick (t := Ty.c cl) (n := fun t : During N => N t.i)
    (fun t => y t.i) (hy.transfer E) j.toMoves fun t => t.hj
  exact arrayNow hn _ (a.add ((hc.transfer E).mul d))

theorem runAt {ι : Type u} {κ : Type v} {m : Bool} {cl : Paint} {r : Port}
    {bank : Bank r ι} {N W F : ι → ℕ} {hdr s : Ty}
    {head : ι → hdr.T} {A : ι → Op}
    (h : Executes m cl bank N head A W F) (f : κ → ι)
    {input : κ → s.T} {x : κ → Line}
    (hh : (antimix m (bank.comap f) input).Moves (fun _ => 0) hdr (fun i => head (f i)))
    (hx : (antimix m (bank.comap f) input).Moves (fun _ => 0) (ary cl)
      (fun i => Tape.tab (N (f i)) (x i))) :
    Able m (bank.comap f) s (ary cl) input
      (fun i => Tape.tab (N (f i)) (A (f i) (x i)))
      (fun i => W (f i)) (fun i => F (f i)) :=
  receive hh hx (Able.reindex h (fun i => (f i,x i)))

theorem step {ι : Type u} {κ : Type v} {m : Bool} {cl : Paint} {r : Port}
    {bank : Bank r ι} {N WA WZ FA FZ : ι → ℕ} {hdr : Ty}
    {head : ι → hdr.T} {A Z : ι → Op}
    (len : Small bank.B N)
    (ha : Executes m cl bank N head A WA FA)
    (hz : Executes m cl bank N head Z WZ FZ)
    (f : κ → ι) (x : κ → Line) (n k : κ → ℕ) :
    Able m (bank.comap f) (p hdr (Pack cl)) (Pack cl)
      (fun i => (head (f i),state cl (N (f i)) (A (f i)) (Z (f i)) (x i) (n i) (k i)))
      (fun i => state cl (N (f i)) (A (f i)) (Z (f i)) (x i) (n i) (k i+1))
      (fun i => 2*WA (f i)+WZ (f i)+N (f i))
      (fun i => 2*FA (f i)+FZ (f i)) := by
  let cur i := Path.current (A (f i)) (Z (f i)) (x i) (n i) (k i)
  let b : Bench m κ := ⟨fun i => bank.B (f i),p hdr (Pack cl),
    fun i => (head (f i),state cl (N (f i)) (A (f i)) (Z (f i)) (x i) (n i) (k i))⟩
  have hh : b.Moves (fun _ => 0) hdr (fun i => head (f i)) := Can.first
  have hc : b.Moves (fun _ => 0) sc (fun i => Path.coeff (n i) (k i)) := Can.second.fst
  have hu : b.Moves (fun _ => 0) sc (fun i => (n i:ℂ)-k i) := Can.second.snd.fst
  have hd : b.Moves (fun _ => 0) sc (fun i => (k i:ℂ)+1) := Can.second.snd.snd.fst
  have hv : b.Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (N (f i)) (cur i).1) :=
    Can.second.snd.snd.snd.fst
  have hr : b.Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (N (f i)) (cur i).2) :=
    Can.second.snd.snd.snd.snd
  have hc' : b.Moves (fun _ => 0) sc (fun i => Path.coeff (n i) (k i+1)) :=
    ((hc.neg.mul hu).mul (hd.inv fun i => by exact_mod_cast Nat.succ_ne_zero (k i))).congr
    (fun i => (Path.coeff_step (n i) (k i)).symm)
  have hu' : b.Moves (fun _ => 0) sc (fun i => (n i:ℂ)-(k i+1:ℕ)) :=
    (hu.sub Can.one).congr (fun i => show (n i:ℂ)-k i-1 = (n i:ℂ)-(k i+1:ℕ) by push_cast; ring)
  have hd' : b.Moves (fun _ => 0) sc (fun i => ((k i+1:ℕ):ℂ)+1) :=
    (hd.add Can.one).congr (fun i => show (k i:ℂ)+1+1 = ((k i+1:ℕ):ℂ)+1 by push_cast; ring)
  let av i := Tape.tab (N (f i)) (A (f i) (cur i).1)
  let b₁ := b.extend (ary cl) av
  let E₁ := FreeReads.extend (t := ary cl) b av
  have first := runAt ha f hh hv
  have second := runAt ha f (hh.transfer E₁) (hr.transfer E₁)
  let ar i := Tape.tab (N (f i)) (A (f i) (cur i).2)
  let b₂ := b₁.extend (ary cl) ar
  let E₂ := FreeReads.extend (t := ary cl) b₁ ar
  have third := runAt hz f ((hh.transfer E₁).transfer E₂)
    ((newestMoves (W := fun _ => 0) (t := ary cl) b av).transfer E₂)
  let zav i := Tape.tab (N (f i)) (Z (f i) (A (f i) (cur i).1))
  let b₃ := b₂.extend (ary cl) zav
  let E₃ := FreeReads.extend (t := ary cl) b₂ zav
  have hcoeff : b₃.Moves (fun _ => 0) sc (fun i => Path.coeff (n i) (k i+1)) :=
    ((hc'.transfer E₁).transfer E₂).transfer E₃
  have hup : b₃.Moves (fun _ => 0) sc (fun i => (n i:ℂ)-(k i+1:ℕ)) :=
    ((hu'.transfer E₁).transfer E₂).transfer E₃
  have hden : b₃.Moves (fun _ => 0) sc (fun i => ((k i+1:ℕ):ℂ)+1) :=
    ((hd'.transfer E₁).transfer E₂).transfer E₃
  have hvec : b₃.Moves (fun _ => 0) (ary cl) av :=
    ((newestMoves (W := fun _ => 0) (t := ary cl) b av).transfer E₂).transfer E₃
  have hout := scaledAdd (cl := cl) (b := b₃) (len.reindex f) hcoeff
    ((newestMoves (W := fun _ => 0) (t := ary cl) b₁ ar).transfer E₃)
    (newestMoves (W := fun _ => 0) (t := ary cl) b₂ zav)
  have finish : b₃.Moves (fun i => N (f i)) (Pack cl)
      (fun i => state cl (N (f i)) (A (f i)) (Z (f i)) (x i) (n i) (k i+1)) := by
    refine (hcoeff.anyCost.pair (hup.anyCost.pair (hden.anyCost.pair
      (hvec.anyCost.pair hout)))).congr ?_
    intro i
    simp only [state,Path.current_succ,cur,av]
  exact (first.save (second.save (third.save (Able.of_can finish)))).mono
    (fun _ => by omega) (fun _ => by omega)

theorem together {ι : Type u} {m : Bool} {cl : Paint} {r : Port}
    {bank : Bank r ι} {N n WA WZ FA FZ : ι → ℕ} {hdr : Ty}
    {head : ι → hdr.T} {A Z : ι → Op}
    (len : Small bank.B N)
    (degree : (Bench.mk bank.B hdr head : Bench m ι).FreeWord n)
    (ha : Executes m cl bank N head A WA FA)
    (hz : Executes m cl bank N head Z WZ FZ) :
    Able m (bank.comap (Prod.fst : ι × Line → ι)) (p hdr (ary cl)) (p (ary cl) (ary cl))
      (fun t => (head t.1,Tape.tab (N t.1) t.2))
      (fun t => (Tape.tab (N t.1) (Z t.1 t.2),
        Tape.tab (N t.1) (((Path.ad (A t.1))^[n t.1] (Z t.1)) t.2)))
      (fun t => 2*n t.1*WA t.1+(n t.1+1)*WZ t.1+n t.1*(N t.1+2))
      (fun t => 2*n t.1*FA t.1+(n t.1+1)*FZ t.1) := by
  let K := bank.comap (Prod.fst : ι × Line → ι)
  let src (i : ι × Line) := (head i.1,Tape.tab (N i.1) i.2)
  let b : Bench m (ι × Line) := ⟨K.B,p hdr (ary cl),src⟩
  let E : b.FreeReads (Bench.mk bank.B hdr head : Bench m ι) Prod.fst :=
    ⟨Can.first,Small.self _⟩
  have hn : b.FreeWord (fun i => n i.1) := degree.transfer E
  let v (i : ι × Line) (k : ℕ) : (p (ary cl) (Pack cl)).T :=
    (Tape.tab (N i.1) (Z i.1 i.2), state cl (N i.1) (A i.1) (Z i.1) i.2 (n i.1) k)
  have start : Able m K (p hdr (ary cl)) (p (ary cl) (Pack cl)) src (fun i => v i 0)
      (fun i => n i.1+WZ i.1) (fun i => FZ i.1) := by
    have prep := (Able.of_can hn.numeralM).fork hz
    have finish : Can m K.B (p (p hdr (ary cl)) (p sc (ary cl))) (p (ary cl) (Pack cl))
        (fun i : ι × Line => (src i,((n i.1:ℂ),Tape.tab (N i.1) (Z i.1 i.2))))
        (fun i => v i 0) (fun _ => 0) := by
      refine (Can.second.snd.pair (Can.one.pair (Can.second.fst.pair (Can.one.pair
        (Can.first.snd.pair Can.second.snd))))).congr ?_
      intro i
      simp only [v,state,Path.coeff_zero,Path.current_zero,Nat.cast_zero,sub_zero,zero_add,src]
    exact (prep.save (Able.of_can finish)).mono (fun _ => by simp) (fun _ => by simp)
  have body : Able m (K.comap (During.i (n := fun i : ι × Line => n i.1)))
      (p (p hdr (ary cl)) (p w (p (ary cl) (Pack cl)))) (p (ary cl) (Pack cl))
      (fun d => (src d.i,d.j,v d.i d.j)) (fun d => v d.i (d.j+1))
      (fun d => 2*WA d.i.1+WZ d.i.1+N d.i.1)
      (fun d => 2*FA d.i.1+FZ d.i.1) := by
    have reshape : Can m (fun d : During (fun i : ι × Line => n i.1) => bank.B d.i.1)
        (p (p hdr (ary cl)) (p w (p (ary cl) (Pack cl)))) (p hdr (Pack cl))
        (fun d => (src d.i,d.j,v d.i d.j))
        (fun d => (head d.i.1,(v d.i d.j).2)) (fun _ => 0) :=
      Can.first.fst.pair Can.second.snd.snd
    have keep : Can m (fun d : During (fun i : ι × Line => n i.1) => bank.B d.i.1)
        (p (p hdr (ary cl)) (p w (p (ary cl) (Pack cl)))) (ary cl)
        (fun d => (src d.i,d.j,v d.i d.j)) (fun d => (v d.i d.j).1) (fun _ => 0) :=
      Can.second.snd.fst
    exact ((Able.of_can keep).fork ((Able.of_can reshape).comp
      (step len ha hz (fun d : During (fun i : ι × Line => n i.1) => d.i.1)
        (fun d => d.i.2) (fun d => n d.i.1) During.j))).mono
      (fun _ => by simp) (fun _ => by simp)
  have all := Able.loop (v := v) (Wb := fun i _ => 2*WA i.1+WZ i.1+N i.1)
    (Zb := fun i _ => 2*FA i.1+FZ i.1) (Able.of_can hn.toMoves) start body hn.small
  have select : Can m K.B (p (ary cl) (Pack cl)) (p (ary cl) (ary cl))
      (fun i => v i (n i.1))
      (fun i => ((v i (n i.1)).1, (v i (n i.1)).2.2.2.2.2)) (fun _ => 0) :=
    Can.first.pair Can.second.snd.snd.snd.snd
  have result := all.comp (Able.of_can select)
  refine (result.cong (fun _ => rfl) (fun i => ?_)).mono (fun i => ?_) (fun i => ?_)
  · exact Prod.ext rfl (congrArg (Tape.tab (N i.1)) (Path.current_end (A i.1) (Z i.1) i.2 (n i.1)))
  · simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]
    exact le_of_eq (by ring)
  · simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]
    exact le_of_eq (by ring)

theorem execute {ι : Type u} {m : Bool} {cl : Paint} {r : Port}
    {bank : Bank r ι} {N n WA WZ FA FZ : ι → ℕ} {hdr : Ty}
    {head : ι → hdr.T} {A Z : ι → Op}
    (len : Small bank.B N)
    (degree : (Bench.mk bank.B hdr head : Bench m ι).FreeWord n)
    (ha : Executes m cl bank N head A WA FA)
    (hz : Executes m cl bank N head Z WZ FZ) :
    Executes m cl bank N head (fun i => (Path.ad (A i))^[n i] (Z i))
      (fun i => 2*n i*WA i+(n i+1)*WZ i+n i*(N i+2))
      (fun i => 2*n i*FA i+(n i+1)*FZ i) := by
  exact (together len degree ha hz).snd

end
end Pro8.PathPaid

end

section

namespace Pro8
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector
open Pro8.MixedLifts (Executes)
noncomputable section
set_option maxHeartbeats 2300000
universe u
variable {mode : Bool} {cl : Paint} {ι : Type u} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.T} {W P : ι → ℕ}

theorem MixedLifts.Executes.header {hdr' : Ty} {head' : ι → hdr'.T}
    {N U : ι → ℕ} {a : ι → Op}
    (run : Executes mode cl bank N (hdr := hdr') head' a W P)
    (make : (antimix mode bank head).Moves U hdr' head') :
    Executes mode cl bank N (hdr := hdr) head a (fun i => U i + W i) P := by
  let φ (t : ι × Line) := t.1
  let K := bank.comap φ
  let src (t : ι × Line) := (head t.1,Tape.tab (N t.1) t.2)
  let b := antimix (s := p hdr (ary cl)) mode K src
  have E : b.FreeReads (antimix mode bank head) φ := ⟨Can.first,Small.self _⟩
  have data : b.Moves (fun t => U t.1) (ary cl) (fun t => Tape.tab (N t.1) t.2) := Can.second
  exact ((Able.of_can (b := K) ((make.transfer E).pair data)).comp run).mono
    (fun _ => le_rfl) fun _ => by simp


namespace CodedOrbit
variable {N : ι → ℕ} {f g : ι → Op} {U V F G : ι → ℕ}
local notation "Run" => Executes mode cl bank N (hdr := hdr) head

theorem compose (left : Run f U F) (right : Run g V G) :
    Run (fun i => f i * g i) (fun i => V i+U i) (fun i => G i+F i) := by
  let src (t : ι × JointSelector.Line) := (head t.1,Tape.tab (N t.1) t.2)
  exact twice (s := p hdr (ary cl)) (u := src) (hdr := hdr) (hdr' := hdr)
    (v := fun t => head t.1) (w' := fun t => head t.1)
    (bank := bank.comap Prod.fst) (x := Prod.snd) (N := fun t => N t.1)
    Can.first Can.first Can.second right (left.atInput fun t => g t.1 t.2)

end CodedOrbit
end
end Pro8

end

section
namespace Pro8.JordanProduct
open Pro8.JointSelector
noncomputable section
theorem restore (k : ℕ) (v : Pro8.JointSelector.Line) :
    ((2 : ℂ)⁻¹)^k • ((2 : ℕ)^k • v) = v := by
  rw [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, Nat.cast_ofNat,
    smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), one_smul]
end
end Pro8.JordanProduct
namespace Pro8.JordanTape
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open Pro8.JointSelector
noncomputable section
universe u
abbrev TapeTy (cl : Paint) := a (c cl)
variable {ι : Type u} {B N D : ι → ℕ} {mode : Bool} {cl : Paint}
theorem powerHalf (hd : Small B D) :
    Can mode B w sc D (fun i => ((2 : ℂ)⁻¹)^(D i)) D := by
  have h := Can.loop (m := mode) (B := B) (s := w) (t := sc) (x := D) (n := D)
    (v := fun _ j => ((2 : ℂ)⁻¹)^j) (W := fun _ => 0) (W' := fun _ => 0) (uB := fun _ _ => 0)
    Can.id (Can.one.congr fun _ => (pow_zero _).symm)
    ((Can.mul (Can.snd Can.second) (Can.inv (Can.one.add Can.one) (by intro; norm_num))).congr
      fun _ => by rw [one_add_one_eq_two, pow_succ]) hd
  exact h.mono fun _ => by simp
theorem scale (hN : Small B N) (z : ι → ℂ) (u : ι → Pro8.JointSelector.Line) :
    Can mode B (p sc (TapeTy cl)) (TapeTy cl)
      (fun i => (z i, Tape.tab (N i) (u i)))
      (fun i => Tape.tab (N i) (z i • u i)) N := by
  let input : ι → (p sc (TapeTy cl)).T := fun i => (z i, Tape.tab (N i) (u i))
  have count : Can mode B (p sc (TapeTy cl)) w input N (fun _ => 0) :=
    Can.second.len hN
  have src : Can mode (fun d : During N => B d.i) (p (p sc (TapeTy cl)) w) (p sc (TapeTy cl))
      (fun d => (input d.i, d.j)) (fun d => input d.i) (fun _ => 0) := Can.first
  have idx : Can mode (fun d : During N => B d.i) (p (p sc (TapeTy cl)) w) w
      (fun d => (input d.i, d.j)) (fun d => d.j) (fun _ => 0) := Can.second
  have body := Can.pick (t := c cl) (n := fun d : During N => N d.i)
    (fun d : During N => u d.i) src.snd idx (fun d => d.hj)
  exact (Can.tab (t := c cl) (v := fun i => z i • u i) (uB := fun _ _ => 0)
    count (src.fst.mul body) hN).mono (W' := N) fun _ => by simp

end
end Pro8.JordanTape

end

section



namespace Pro8.JordanPath
open Finset Pro8.JordanWigner Pro8.WeightedAdjacency
noncomputable section

variable (a : ℕ) (s : ℕ → Finset ℕ) (p : ℕ → ℕ)

theorem edge_commute {A : Type*} [Ring A] {c b v : A}
    (hc : c * v = -(v * c)) (hb : b * v = -(v * b)) :
    Commute (c * b) v := by
  show c * b * v = v * (c * b)
  rw [mul_assoc, hb, mul_neg, ← mul_assoc, hc, neg_mul, neg_neg, mul_assoc]

theorem edge_move {A : Type*} [Ring A] {c b : A}
    (h : b * c = -(c * b)) (sq : b * b = 1) :
    Path.ad (c * b) b = 2 • c := by
  rw [Path.ad, mul_assoc, sq, mul_one, ← mul_assoc, h, neg_mul, mul_assoc, sq,
    mul_one, sub_neg_eq_add, two_nsmul]






end
end Pro8.JordanPath


namespace Pro8.JordanProduct
open Finset Pro8.JordanWigner Pro8.JordanPath
noncomputable section
universe u
variable {I : Type u} {m a n : ℕ}

def bit (q : I ≃ Fin m) (n d : ℕ) (i : I) := m*(n+1-d) + (q i).val
def sign (q : I ≃ Fin m) (a n d : ℕ) (i : I) := generator a (bit q n d i)
def last (q : I ≃ Fin m) (a : ℕ) (i : I) := generator a (q i).val

theorem terminal (q : I ≃ Fin m) (a n : ℕ) :
    sign q a n (n+1) = last q a := by
  funext i
  simp [sign, bit, last]

theorem address (q : I ≃ Fin m) (a n d : ℕ) (i : I) :
    a + bit q n d i < a + m*(n+2) := by
  apply Nat.add_lt_add_left
  have h := Nat.add_lt_add_left (q i).isLt (m*(n+1-d))
  rw [← Nat.mul_succ] at h
  exact h.trans_le (Nat.mul_le_mul_left _ (by omega))

theorem different (q : I ≃ Fin m) {d e : ℕ} (i j : I) (h : d < e) (he : e ≤ n+1) :
    bit q n e i < bit q n d j := by
  have l := Nat.add_lt_add_left (q i).isLt (m*(n+1-e))
  rw [← Nat.mul_succ] at l
  exact l.trans_le ((Nat.mul_le_mul_left m (show n+1-e+1 ≤ n+1-d by omega)).trans
    (Nat.le_add_right _ _))

theorem side (q : I ≃ Fin m) (n d : ℕ) {i j : I} (h : i ≠ j) :
    bit q n d i ≠ bit q n d j :=
  fun e => h (q.injective (Fin.ext (Nat.add_left_cancel e)))

structure Chart (q : I ≃ Fin m) (a n : ℕ) where
  factor : ℕ → I → Op
  weight : I → Op
  ff : ∀ d e i j, d < e → e ≤ n → Commute (factor d i) (factor e j)
  fw : ∀ d i j, d ≤ n → Commute (factor d i) (weight j)
  tf : ∀ d e i j, d ≤ n+1 → e ≤ n → Commute (sign q a n d i) (factor e j)
  tw : ∀ d i j, d ≤ n+1 → Commute (sign q a n d i) (weight j)

variable {q : I ≃ Fin m} (c : Chart q a n)

def word : ℕ → I → Op
  | 0, i => c.weight i
  | d+1, i => c.factor d i * word d i

theorem word_comm {x : Op} (d : ℕ) (i : I)
    (h : Commute x (c.weight i)) (f : ∀ e, e < d → Commute x (c.factor e i)) :
    Commute x (word c d i) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    exact (f d (Nat.lt_succ_self d)).mul_right (ih fun e he => f e (Nat.lt_succ_of_lt he))

def link (d : ℕ) (i : I) :=
  sign q a n (d+1) i * sign q a n d i * c.factor d i

private theorem earlier {d e : ℕ} (i j : I) (h : e < d) (hd : d ≤ n) :
    Commute (link c d i) (sign q a n e j) :=
  (edge_commute
    (skew a _ _ (different q i j (Nat.lt_succ_of_lt h) (Nat.succ_le_succ hd)).ne)
    (skew a _ _ (different q i j h (Nat.le_succ_of_le hd)).ne)).mul_left
      (c.tf e d j i (by omega) hd).symm

private theorem ad_mul {A : Type*} [Ring A] {p x g y : A}
    (xg : Commute x g) (yp : Commute y p) (xy : Commute x y) :
    Path.ad (p*x) (g*y) = Path.ad p g * (x*y) := by
  rw [Path.ad, JointSelector.exchange _ _ xg, JointSelector.exchange _ _ yp,
    ← xy.eq, Path.ad, sub_mul]

private theorem split_link {d : ℕ} (i j : I) (hd : d ≤ n) :
    Path.ad (link c d i) (sign q a n d j * word c d j) =
      Path.ad (sign q a n (d+1) i * sign q a n d i) (sign q a n d j) *
        (c.factor d i * word c d j) := by
  have w (e : ℕ) (he : e ≤ n+1) : Commute (sign q a n e i) (word c d j) :=
    word_comm c d j (c.tw e i j he) (fun r hr => c.tf e r i j he (by omega))
  exact ad_mul (c.tf d d j i (by omega) hd).symm
    ((w (d+1) (by omega)).mul_left (w d (by omega))).symm
    (word_comm c d j (c.fw d i j hd) (fun r hr => (c.ff r d j i hr hd).symm))

variable [Fintype I]

def stage (d : ℕ) := ∑ i, link c d i
def layer (d : ℕ) := ∑ i, sign q a n d i * word c d i

theorem step (d : ℕ) (hd : d ≤ n) :
    Path.ad (stage c d) (layer c d) = 2 • layer c (d+1) := by
  rw [Path.ad, stage, layer, layer, sum_mul, mul_sum, ← sum_sub_distrib,
    two_nsmul, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum, sum_mul, ← sum_sub_distrib, sum_eq_single_of_mem i hi]
  · change Path.ad _ _ = _
    rw [split_link c i i hd]
    unfold sign
    rw [edge_move
      (skew a _ _ (different q i i (Nat.lt_succ_self d) (Nat.succ_le_succ hd)).ne') (square a _),
      two_nsmul, add_mul, word]
  · intro j _ h
    change Path.ad _ _ = 0
    have off := edge_commute
      (skew a _ _ (different q i j (Nat.lt_succ_self d) (Nat.succ_le_succ hd)).ne)
      (skew a _ _ (side q n d h.symm))
    rw [split_link c i j hd, Path.ad]
    unfold sign
    rw [sub_eq_zero.mpr off.eq, zero_mul]

def collect : Op :=
  Path.ad (stage c n) ((Path.ad (∑ d ∈ range n, stage c d))^[n] (layer c 0))

theorem transport :
    collect c = (2 : ℕ)^(n+1) • ∑ i, last q a i * word c (n+1) i := by
  suffices collect c = (2 : ℕ)^(n+1) • layer c (n+1) by
    rwa [layer, terminal] at this
  apply Path.propagate (stage c) (layer c) n 2 _ _ (step c)
  · intro d h hd
    refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
    exact (earlier c i j h hd).mul_right
      (((c.tw (d+1) i j (by omega)).mul_left (c.tw d i j (by omega))).mul_left (c.fw d i j hd))
  · intro e d h hd
    refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
    have he : e < d := by omega
    exact ((earlier c i j h hd).mul_right (earlier c i j he hd)).mul_right
      (((c.tf (d+1) e i j (by omega) (by omega)).mul_left
        (c.tf d e i j (by omega) (by omega))).mul_left (c.ff e d j i he hd).symm)

def supply (q : I ≃ Fin m) (a : ℕ) (J : I → Op) :=
  ∑ i, last q a i * J i

theorem correction (J : I → Op)
    (jt : ∀ i j, Commute (last q a i) (J j))
    (jw : ∀ i j, Commute (J i) (c.weight j))
    (jf : ∀ d i j, d ≤ n → Commute (J i) (c.factor d j)) :
    collect c * supply q a J + supply q a J * collect c =
      (2 : ℕ)^(n+2) • ∑ i, word c (n+1) i * J i := by
  have tw (i j : I) : Commute (last q a i) (word c (n+1) j) := by
    rw [← terminal q a n]
    exact word_comm c _ j (c.tw _ i j le_rfl)
      (fun d hd => c.tf _ d i j le_rfl (Nat.le_of_lt_succ hd))
  have wj (i j : I) : Commute (word c (n+1) i) (J j) :=
    (word_comm c _ i (jw j i) (fun d hd => jf d j i (Nat.le_of_lt_succ hd))).symm
  have h := JointSelector.matched (last q a) (word c (n+1)) J
    (fun i => square _ _) (fun i j hij => skew _ _ _ (fun e => hij (q.injective (Fin.ext e))))
    tw jt wj
  rw [transport, supply, smul_mul_assoc, mul_smul_comm, ← smul_add, h,
    pow_succ' (2 : ℕ) (n+1), mul_nsmul, two_nsmul]

theorem strip :
    collect c * (∑ i, last q a i) + (∑ i, last q a i) * collect c =
      (2 : ℕ)^(n+2) • ∑ i, word c (n+1) i := by
  simpa only [supply, mul_one] using correction c (fun _ => 1)
    (fun _ _ => Commute.one_right _) (fun _ _ => Commute.one_left _)
    (fun _ _ _ _ => Commute.one_left _)

end
end Pro8.JordanProduct


namespace Pro8.JordanProduct
open Finset Pro8.JordanWigner
noncomputable section
universe u
variable {I : Type u} {m a n : ℕ} {q : I ≃ Fin m}

section
variable {R : Type*} [Ring R]

private theorem odd_mul {x y z : R} (h : x*y = -(y*x)) (g : Commute x z) :
    x * (y*z) = -(y*z*x) := by
  rw [← mul_assoc, h, neg_mul, mul_assoc, g.eq, mul_assoc]

private theorem odd_pair {x y z : R} (h : x*y = -(y*x)) (g : x*z = -(z*x)) :
    Commute x (y*z) := by
  show x * (y*z) = y*z*x
  rw [← mul_assoc, h, neg_mul, mul_assoc, g, mul_neg, neg_neg, mul_assoc]

private theorem odd_iter (d : ℕ) {x y z : R} (h : Commute x y) (g : x*z = -(z*x)) :
    x * ((Path.ad y)^[d] z) = -(((Path.ad y)^[d] z) * x) := by
  induction d with
  | zero => exact g
  | succ d ih =>
    let u := (Path.ad y)^[d] z
    change x * u = -(u*x) at ih
    rw [Function.iterate_succ_apply']
    change x * (y*u-u*y) = -((y*u-u*y)*x)
    rw [mul_sub, sub_mul, ← mul_assoc x y, ← mul_assoc x u, h.eq, ih, mul_assoc y x,
      ih, mul_neg, neg_mul, mul_assoc u x, h.eq, mul_assoc y u, mul_assoc u y]
    abel

private theorem push {e d y : R} (h : e*y = -(y*e)) :
    Path.ad d y * e + e * Path.ad d y = Path.ad e d * y + y * Path.ad e d := by
  simp only [Path.ad, sub_mul, mul_sub, mul_assoc]
  rw [← mul_assoc e y d, h, neg_mul, mul_assoc, mul_neg]
  abel

variable [Fintype I]

private theorem odd_sum (e : I → R) (x : R) (h : ∀ i, e i * x = -(x * e i)) :
    (∑ i, e i) * x = -(x * ∑ i, e i) := by
  rw [sum_mul, mul_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => h i

private theorem release (e t : I → R)
    (sq : ∀ i, e i * e i = 1) (sk : ∀ i j, i ≠ j → e i * e j = -(e j * e i))
    (anti : ∀ i j, e i * t j = -(t j * e i)) :
    Path.ad (∑ i, e i) (∑ i, e i * t i) = 2 • ∑ i, t i := by
  rw [Path.ad, mul_sum, sum_mul (f := fun i => e i * t i), ← sum_sub_distrib,
    two_nsmul, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_mul, mul_sum, ← sum_sub_distrib, sum_eq_single_of_mem i hi]
  · rw [← mul_assoc, sq, one_mul, anti, neg_mul, mul_assoc, sq, mul_one, sub_neg_eq_add]
  · intro j _ h
    rw [← mul_assoc, sk j i h, neg_mul, mul_assoc, anti j i, mul_neg, neg_neg, mul_assoc, sub_self]

end

variable (c : Chart q a n)

private theorem last_odd {d : ℕ} (i j : I) (hd : d ≤ n) :
    last q a i * sign q a n d j = -(sign q a n d j * last q a i) := by
  rw [← terminal q a n]
  exact skew _ _ _ (different q i j (Nat.lt_succ_of_le hd) le_rfl).ne

private theorem last_factor {d : ℕ} (i j : I) (hd : d ≤ n) :
    Commute (last q a i) (c.factor d j) := by
  rw [← terminal q a n]
  exact c.tf _ _ i j le_rfl hd

variable [Fintype I]

def bulk := (Path.ad (∑ d ∈ range n, stage c d))^[n] (layer c 0)

def finish := ∑ i, sign q a n n i * c.factor n i

private theorem bulk_odd :
    (∑ i, last q a i) * bulk c = -(bulk c * ∑ i, last q a i) := by
  refine odd_sum _ _ fun i => odd_iter n ?_ ?_
  · refine Commute.sum_right _ _ _ fun d hd => Commute.sum_right _ _ _ fun j _ => ?_
    have h := mem_range.mp hd
    exact (odd_pair (last_odd i j h) (last_odd i j h.le)).mul_right (last_factor c i j h.le)
  · rw [layer, mul_sum, sum_mul, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => odd_mul (last_odd i j (Nat.zero_le n)) ?_
    rw [← terminal q a n]
    exact c.tw _ i j le_rfl

private theorem finish_eq :
    Path.ad (∑ i, last q a i) (stage c n) = 2 • finish c := by
  simp only [stage, link, terminal, mul_assoc, finish]
  exact release _ _ (fun i => square _ _)
    (fun i j h => skew _ _ _ (fun e => h (q.injective (Fin.ext e))))
    (fun i j => odd_mul (last_odd i j le_rfl) (last_factor c i j le_rfl))

theorem charge :
    finish c * bulk c + bulk c * finish c = (2 : ℕ)^(n+1) • ∑ i, word c (n+1) i := by
  have h := (push (d := stage c n) (bulk_odd c)).symm.trans (strip c)
  rw [finish_eq, smul_mul_assoc, mul_smul_comm, ← smul_add,
    pow_succ (2 : ℕ) (n+1), mul_nsmul] at h
  apply LinearMap.ext
  intro f
  funext x
  have z := congrArg (eval f x) h
  rw [map_nsmul, map_nsmul] at z
  exact (nsmul_right_inj (by decide : (2 : ℕ) ≠ 0)).mp z

end
end Pro8.JordanProduct

end

section

namespace Pro8.JordanTape
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open Pro8.JordanProduct Pro8.WeightedAdjacency Pro8.JordanWigner
noncomputable section
set_option maxHeartbeats 2400000
universe u v
variable {ι : Type u} {κ : Type v} {r : Port} {mode : Bool} {cl : Paint}
variable {header : Ty} {h : ι → header.T} {b : Bank r ι}
variable {N D W Z U V : ι → ℕ} {X M : ι → Op}

abbrev Acts (mode : Bool) (cl : Paint) (b : Bank r ι) {header : Ty} (h : ι → header.T)
    (N : ι → ℕ) (X : ι → Op) (W Z : ι → ℕ) : Prop :=
  MixedLifts.Executes mode cl b N h X W Z

theorem Acts.reindex (a : Acts mode cl b h N X W Z) (f : κ → ι) :
    Acts mode cl (b.comap f) (fun i => h (f i)) (fun i => N (f i)) (fun i => X (f i))
      (fun i => W (f i)) (fun i => Z (f i)) :=
  Able.reindex a (fun i : κ × Line => (f i.1,i.2))

theorem Acts.fed (a : Acts mode cl b h N X W Z) {s : Ty} {x : ι → s.T} (v : ι → Line)
    (aux : Can mode b.B s header x h (fun _ => 0))
    (val : Can mode b.B s (TapeTy cl) x (fun i => Tape.tab (N i) (v i)) (fun _ => 0)) :
    Able mode b s (TapeTy cl) x (fun i => Tape.tab (N i) (X i (v i))) W Z := by
  have a' : Able mode b (p header (TapeTy cl)) (TapeTy cl)
      (fun i => (h i, Tape.tab (N i) (v i))) (fun i => Tape.tab (N i) (X i (v i))) W Z :=
    Able.reindex a (fun i => (i, v i))
  exact ((Able.of_can (aux.pair val)).comp a').mono (fun _ => by simp) (fun _ => by simp)

theorem Acts.enlarge (hx : Acts mode cl b h N X W Z) (D : ι → ℕ) :
    Acts mode cl b (header := p w header) (fun i => (D i,h i)) N X W Z := by
  let f : ι × Line → ι := Prod.fst
  exact (hx.reindex f).fed Prod.snd (Can.snd Can.first) Can.second

def scanWork (d n w u : ℕ) := 2*d + u + d*(2*w + u + n)
def scanFee (d z v : ℕ) := 2*d*z + (d+1)*v

theorem scanActs (hx : Acts mode cl b h N X W Z) (hm : Acts mode cl b h N M U V)
    (hn : Small b.B N) (hd : Small b.B D) :
    Acts mode cl b (header := p w header) (fun i => (D i,h i)) N
      (fun i => (Path.ad (X i))^[D i] (M i))
      (fun i => scanWork (D i) (N i) (W i) (U i))
      (fun i => scanFee (D i) (Z i) (V i)) := by
  have read : (Bench.mk b.B (p w header) (fun i => (D i,h i)) : Bench mode ι).FreeWord D :=
    ⟨Can.first.toPoly _,hd⟩
  have run := PathPaid.execute hn read (hx.enlarge D) (hm.enlarge D)
  exact run.mono (fun i => le_of_eq (by dsimp [scanWork]; ring))
    (fun i => le_of_eq (by dsimp [scanFee]))

abbrev Blend (cl : Paint) := p sc (p (TapeTy cl) (TapeTy cl))

theorem axpy {B : ι → ℕ} (hN : Small B N) (z : ι → ℂ) (u v : ι → Line) :
    Can mode B (Blend cl) (TapeTy cl)
      (fun i => (z i, Tape.tab (N i) (u i), Tape.tab (N i) (v i)))
      (fun i => Tape.tab (N i) (u i + z i • v i)) N :=
  PathPaid.scaledAdd (b := Bench.mk B (Blend cl)
    (fun i => (z i, Tape.tab (N i) (u i), Tape.tab (N i) (v i))))
    hN Can.first Can.second.fst Can.second.snd

theorem Acts.after (hx : Acts mode cl b h N X W Z) (hm : Acts mode cl b h N M U V) :
    Acts mode cl b h N (fun i => X i * M i) (fun i => U i + W i) (fun i => V i + Z i) :=
  CodedOrbit.compose hx hm

def mix (neg : Bool) (A B : Op) : Op := if neg then A - B else A + B

theorem Acts.mix (hx : Acts mode cl b h N X W Z) (hm : Acts mode cl b h N M U V)
    (hn : Small b.B N) (neg : Bool) :
    Acts mode cl b h N (fun i => JordanTape.mix neg (X i) (M i))
      (fun i => W i + U i + N i) (fun i => Z i + V i) := by
  let f : ι × Line → ι := Prod.fst
  let sign : ℂ := if neg then -1 else 1
  have factor : Can mode (b.comap f).B (p header (TapeTy cl)) sc
      (fun i => (h i.1, Tape.tab (N i.1) i.2)) (fun _ => sign) (fun _ => 0) := by
    unfold sign
    cases neg
    · exact Can.one
    · exact Can.one.neg
  have act := ((Able.of_can (b := b.comap f) factor).fork (Able.fork hx hm)).comp
    (Able.of_can (axpy (cl := cl) (mode := mode) (hn.reindex f) (fun _ => sign)
      (fun i => X i.1 i.2) (fun i => M i.1 i.2)))
  refine (act.mono (W' := fun i => W i.1 + U i.1 + N i.1) (Z' := fun i => Z i.1 + V i.1)
    (fun _ => by simp [f]) (fun _ => by simp)).cong (fun _ => rfl) ?_
  intro i
  cases neg <;> simp [JordanTape.mix, sign, f, sub_eq_add_neg]

theorem Acts.unscale
    (hx : Acts mode cl b (header := p w header) (fun i => (D i,h i)) N X W Z)
    (hn : Small b.B N) (hd : Small b.B D) (extra : ℕ)
    (eq : ∀ i, X i = (2 : ℕ)^(D i + extra) • M i) :
    Acts mode cl b (header := p w header) (fun i => (D i,h i)) N M
      (fun i => W i + (D i + extra) + N i) Z := by
  let f : ι × Line → ι := Prod.fst
  have size := (hd.add (Small.const b.B extra)).reindex f
  have height : Can mode (b.comap f).B (p (p w header) (TapeTy cl)) w
      (fun i => ((D i.1,h i.1), Tape.tab (N i.1) i.2))
      (fun i => D i.1) (fun _ => 0) := Can.first.fst
  have factor := (height.wadd (Can.wc extra) size).pipe (powerHalf size)
  have act := ((Able.of_can (b := b.comap f) factor).fork hx).comp
    (Able.of_can (scale (cl := cl) (mode := mode) (hn.reindex f)
      (fun i => ((2 : ℂ)⁻¹)^(D i.1 + extra)) (fun i => X i.1 i.2)))
  refine (act.mono (W' := fun i => W i.1 + (D i.1 + extra) + N i.1)
    (Z' := fun i => Z i.1) (fun i => by simp [f]; omega) (fun _ => by simp)).cong
    (fun _ => rfl) ?_
  intro i
  rw [eq]
  change Tape.tab _ (((2 : ℂ)⁻¹)^(D i.1 + extra) •
    ((2 : ℕ)^(D i.1 + extra) • M i.1 i.2)) = _
  rw [restore]

end
end Pro8.JordanTape

namespace Pro8.JordanTape
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open Pro8.JordanProduct Pro8.WeightedAdjacency Pro8.JordanWigner
open Finset
noncomputable section
set_option maxHeartbeats 2600000

universe u
variable {ι : Type u} {r : Port} {mode : Bool} {cl : Paint}
variable {header : Ty} {h : ι → header.T} {b : Bank r ι}
variable {N D W Z U V K L P Q : ι → ℕ} {X M H : ι → Op}

def pairWork (d n x z f : ℕ) := 2 * scanWork d n x z + 2*f + n
def pairFee (d x z f : ℕ) := 4*d*x + 2*(d+1)*z + 2*f

theorem pairActs (hx : Acts mode cl b h N X W Z) (hm : Acts mode cl b h N M U V)
    (hf : Acts mode cl b h N H K L) (hn : Small b.B N) (hd : Small b.B D) (neg : Bool) :
    Acts mode cl b (header := p w header) (fun i => (D i,h i)) N
      (fun i => mix neg (H i * (Path.ad (X i))^[D i] (M i))
        ((Path.ad (X i))^[D i] (M i) * H i))
      (fun i => pairWork (D i) (N i) (W i) (U i) (K i))
      (fun i => pairFee (D i) (Z i) (V i) (L i)) := by
  have y := scanActs hx hm hn hd
  have t := hf.enlarge D
  have run := (t.after y).mix (y.after t) hn neg
  exact Able.mono run (fun i => le_of_eq (by unfold pairWork; ring))
    (fun i => le_of_eq (by unfold pairFee scanFee; ring))

structure PathData where
  labels : Type
  finite : Fintype labels
  count : ℕ
  offset : ℕ
  depth : ℕ
  order : labels ≃ Fin count
  chart : Chart order offset depth

attribute [instance] PathData.finite

namespace PathData
variable (t : PathData)

def earlier := ∑ d ∈ range t.depth, stage t.chart d
def marker := layer t.chart 0
def output := ∑ i, word t.chart (t.depth+1) i

end PathData

variable (t : ι → PathData)

theorem chargeProgram
    (hx : Acts mode cl b h N (fun i => (t i).earlier) W Z)
    (hm : Acts mode cl b h N (fun i => (t i).marker) U V)
    (hf : Acts mode cl b h N (fun i => finish (t i).chart) K L)
    (hn : Small b.B N) (hd : Small b.B (fun i => (t i).depth)) :
    Acts mode cl b (header := p w header) (fun i => ((t i).depth,h i)) N
      (fun i => (t i).output)
      (fun i => pairWork (t i).depth (N i) (W i) (U i) (K i) + ((t i).depth+1) + N i)
      (fun i => pairFee (t i).depth (Z i) (V i) (L i)) :=
  (pairActs hx hm hf hn hd false).unscale hn hd 1 (fun i => charge (t i).chart)


end
end Pro8.JordanTape


end

section

namespace Pro8.JordanTape
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open Pro8.JordanProduct Pro8.WeightedAdjacency Pro8.JordanWigner
noncomputable section
set_option maxHeartbeats 1800000

variable {ι : Type} {r : Port} {mode : Bool} {cl : Paint}
variable {header aux : Ty} {h : ι → header.T} {u : ι → aux.T}
variable {b : Bank r ι} {B N W Z K : ι → ℕ} {X : ι → Op}

theorem Acts.prepare (a : Acts mode cl b h N X W Z)
    (hu : Can mode b.B aux header u h K) :
    Acts mode cl b u N X (fun i => K i + W i) Z :=
  MixedLifts.Executes.header a hu



end
end Pro8.JordanTape

namespace Pro8.JordanTape
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open OAI.PowerSaving.EngineRecursion
open Pro8.JordanProduct Pro8.WeightedAdjacency Pro8.JordanWigner
noncomputable section
set_option maxHeartbeats 2200000

variable {α ι : Type} {header : Ty} {mode : Bool} {cl : Paint}

def bill (p : α → ℕ) (l : Multiset α) := (l.map p).sum





structure Family (α : Type) (header : Ty) where
  data : α → header.T
  width : α → ℕ
  op : α → Op
  bound : α → ℕ
  requests : α → Multiset α

namespace Family
variable (F : Family α header)

def enc (cl : Paint) (j : α × Line) : (p header (TapeTy cl)).T :=
  (F.data j.1, Tape.tab (F.width j.1) j.2)

def res (cl : Paint) (j : α × Line) : (TapeTy cl).T :=
  Tape.tab (F.width j.1) (F.op j.1 j.2)

def permitted (j k : α × Line) : Prop := k.1 ∈ F.requests j.1

abbrev Frame (cl : Paint) := Desc (F.enc cl) (F.res cl) Prod.fst F.permitted

def bank (cl : Paint) : Bank (some (p header (TapeTy cl), TapeTy cl)) (F.Frame cl) :=
  descBank (fun j => F.bound j.1)


theorem close (work rank cost fuel : α → ℕ)
    (step : Acts mode cl (F.bank cl) (fun d => F.data d.job.1)
      (fun d => F.width d.job.1) (fun d => F.op d.job.1)
      (fun d => work d.job.1) (fun d => bill d.price (F.requests d.job.1)))
    (down : ∀ i j, j ∈ F.requests i → rank j < rank i ∧ F.bound j ≤ F.bound i)
    (pay : ∀ i, work i + 1 + bill cost (F.requests i) ≤ cost i)
    (get : Can mode F.bound header w F.data fuel cost)
    (enough : ∀ i, rank i < fuel i)
    (small : Small F.bound fuel) :
    Acts mode cl (Bank.closed F.bound) F.data F.width F.op cost (fun _ => 0) := by
  let take : {j : α × Line // True} → α := fun j => j.val.1
  have start : Can mode (fun j => F.bound (take j)) (p header (TapeTy cl)) header
      (fun j => F.enc cl j.val) (fun j => F.data (take j)) (fun _ => 0) := Can.first
  have run := closed_of_body (mode := mode) (enc := F.enc cl) (res := F.res cl)
    Prod.fst F.permitted F.requests (fun _ => True) (fun j => F.bound j.1)
    (fun j => work j.1) (fun j => fuel j.1) rank cost
    (Able.reindex step (fun d : {d : F.Frame cl // True} => (d.val,d.val.job.2)))
    (fun j _ k h => ⟨trivial,down j.1 k.1 h⟩) (fun j _ => pay j.1)
    ((start.pipe (get.reindex take)).mono (fun i => by simp [take]))
    (fun j _ => enough j.1) (small.reindex take) (fun j : α × Line => j) (fun _ => trivial)
  exact run

end Family
end
end Pro8.JordanTape

namespace Pro8.JordanTape
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open Pro8.JordanProduct Pro8.WeightedAdjacency Pro8.JordanWigner
noncomputable section
set_option maxHeartbeats 2000000
variable {ι : Type} {r : Port} {mode : Bool} {cl : Paint}
variable {header : Ty} {h : ι → header.T} {b : Bank r ι}
variable {N N' W W' Z Z' D K : ι → ℕ} {X X' : ι → Op}


theorem Acts.cast (a : Acts mode cl b h N X W Z)
    (width : ∀ i, N i = N' i) (op : ∀ i, X i = X' i)
    (work : ∀ i, W i ≤ W' i) (fee : ∀ i, Z i ≤ Z' i) :
    Acts mode cl b h N' X' W' Z' := by
  cases funext width
  cases funext op
  exact Able.mono a (fun i => work i.1) (fun i => fee i.1)


theorem Acts.ifz (get : Can mode b.B header w h D K)
    (z : Acts mode cl (b.comap (fun i : {i // D i = 0} => i.val))
      (fun i => h i.val) (fun i => N i.val) (fun i => X i.val)
      (fun i => W i.val) (fun i => Z i.val))
    (nz : Acts mode cl (b.comap (fun i : {i // D i ≠ 0} => i.val))
      (fun i => h i.val) (fun i => N i.val) (fun i => X i.val)
      (fun i => W i.val) (fun i => Z i.val)) :
    Acts mode cl b h N X (fun i => K i + W i) Z := by
  let f : ι × Line → ι := Prod.fst
  have input : Can mode (b.comap f).B (p header (TapeTy cl)) header
      (fun i => (h i.1,Tape.tab (N i.1) i.2)) (fun i => h i.1) (fun _ => 0) := Can.first
  have test := Able.of_can (b := b.comap f) (input.pipe (get.reindex f))
  have run := Able.ifz (n := fun i : ι × Line => D i.1)
    (W := fun i : ι × Line => W i.1) (Z := fun i : ι × Line => Z i.1)
    (y := fun i : ι × Line => Tape.tab (N i.1) (X i.1 i.2)) (t := TapeTy cl) test
    (Able.reindex z (fun i : {i : ι × Line // D i.1 = 0} => (⟨i.val.1,i.property⟩,i.val.2)))
    (Able.reindex nz (fun i : {i : ι × Line // D i.1 ≠ 0} => (⟨i.val.1,i.property⟩,i.val.2)))
  exact run.mono (fun _ => by simp [f]) (fun _ => by simp)

end
end Pro8.JordanTape

end

section

namespace Pro8.Tree
open Finset Pro8.JointSelector
open Pro8.JordanWigner (gamma)
noncomputable section
set_option maxHeartbeats 1500000

def width (h : ℕ) := 2^(h+1)
def offset (h r : ℕ) := width h - width r
def parent (r i : ℕ) := 2^r - 1 - i/2
def bit (h b r i : ℕ) := 2*2^h*b + (offset h r+i)

structure Vertex (h : ℕ) where
  b : ℕ
  r : ℕ
  i : ℕ
  level : r ≤ h
  fit : i < 2^r
  deriving DecidableEq

variable {h r t i : ℕ}

theorem upper (hr : r≤h) (hi : i<2^r) : offset h r+i < width h := by
  have a : width r ≤ width h :=
    Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hr)
  have b : width r = 2^r*2 := pow_succ ..
  unfold offset
  omega

theorem before (hr : r<t) (ht : t≤h) (hi : i<2^t) : offset h t+i < offset h r := by
  have a : width t ≤ width h :=
    Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ ht)
  have b : width t = 2^t*2 := pow_succ ..
  have c : width r ≤ 2^t := Nat.pow_le_pow_right (by decide) hr
  unfold offset
  omega

def Vertex.pos (v : Vertex h) := bit h v.b v.r v.i

theorem Vertex.quotient (v : Vertex h) : v.pos / width h = v.b := by
  have eq : 2*2^h = width h := pow_succ' _ _ |>.symm
  rw [pos, bit, eq, add_comm, Nat.add_mul_div_left _ _ (show 0 < width h from Nat.two_pow_pos _),
    Nat.div_eq_of_lt (upper v.level v.fit), zero_add]

theorem Vertex.unique : Function.Injective (pos (h := h)) := by
  intro u v eq
  have b : u.b=v.b := by rw [←u.quotient, eq, v.quotient]
  have a : offset h u.r + u.i = offset h v.r + v.i := by
    rw [pos, pos, bit, bit, b] at eq
    exact Nat.add_left_cancel eq
  have c : u.r=v.r := by
    rcases lt_trichotomy u.r v.r with l|l|l
    · have := before l v.level v.fit; omega
    · exact l
    · have := before l u.level u.fit; omega
  rw [c] at a
  have d := Nat.add_left_cancel a
  cases u; cases v
  simp_all only

def Vertex.up (v : Vertex h) : Vertex h :=
  ⟨v.b,v.r-1,parent (v.r-1) v.i,(Nat.sub_le _ _).trans v.level,
    by unfold parent; have := Nat.two_pow_pos (v.r-1); omega⟩

def place (m : ℕ) (hr : r≤h) : Fin m × Fin (2^r) ↪ Vertex h where
  toFun z := ⟨z.1,r,z.2,hr,z.2.isLt⟩
  inj' := fun _ _ e =>
    Prod.ext (Fin.ext (congrArg Vertex.b e)) (Fin.ext (congrArg Vertex.i e))

def layer (m h r : ℕ) : Finset (Vertex h) :=
  if hr : r≤h then univ.map (place m hr) else ∅

theorem member {m : ℕ} (v : Vertex h) : v ∈ layer m h r ↔ v.r=r ∧ v.b<m := by
  unfold layer
  split
  next hr =>
    rw [mem_map]
    constructor
    · rintro ⟨z,_,rfl⟩
      exact ⟨rfl,z.1.isLt⟩
    · rintro ⟨rfl,b⟩
      exact ⟨(⟨v.b,b⟩,⟨v.i,v.fit⟩),mem_univ _,rfl⟩
  next hr =>
    have := v.level
    simp only [notMem_empty, false_iff]
    omega

def op (v : Vertex h) := gamma v.pos
def line (m h r : ℕ) := ∑ v ∈ layer m h r, op v
def stage (m h r : ℕ) := Path.edges op (layer m h) Vertex.up r

theorem tree (m n : ℕ) :
    Path.ad (stage m (n+1) n)
      ((Path.ad (∑ i ∈ range n, stage m (n+1) i))^[n] (line m (n+1) 0)) =
      (2:ℕ)^(n+1) • line m (n+1) (n+1) := by
  apply Path.tree op (layer m (n+1)) Vertex.up n
  · exact fun _ => JordanWigner.square ..
  · exact fun _ _ h => JordanWigner.skew _ _ _ (fun e => h (Vertex.unique e))
  · intro i j h
    refine disjoint_left.mpr fun v hi hj => ?_
    exact h.ne ((member v |>.mp hi).1.symm.trans (member v |>.mp hj).1)
  · intro i v hv
    obtain ⟨a,b⟩ := (member v).mp hv
    exact (member _).mpr ⟨by simp [Vertex.up,a],b⟩

theorem line_eq (m : ℕ) (hr : r ≤ h) :
    line m h r = ∑ b ∈ range m, ∑ i ∈ range (2^r), gamma (bit h b r i) := by
  rw [line, layer, dite_eq_left hr, sum_map, Fintype.sum_prod_type,
    ←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro b _
  rw [←Fin.sum_univ_eq_sum_range]
  rfl



def edge (h b r i : ℕ) :=
  gamma (bit h b (r+1) i) * gamma (bit h b r (parent r i))

theorem stage_eq (m : ℕ) (hr : r<h) :
    stage m h r = ∑ b ∈ range m, ∑ i ∈ range (2^(r+1)), edge h b r i := by
  rw [stage, Path.edges, layer, dite_eq_left (show r+1 ≤ h from hr), sum_map, Fintype.sum_prod_type,
    ←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro b _
  rw [←Fin.sum_univ_eq_sum_range]
  rfl

end
end Pro8.Tree

end

section

namespace Pro8.Match
open Finset Pro8.JointSelector Pro8.ChargedChart
open Pro8.JordanWigner (gamma)
open Pro8.WeightedAdjacency (signed)
open Pro8.CliffordCNOT (signs)
noncomputable section
set_option maxHeartbeats 1500000

def turn (p q x : ℕ) := WeightedAdjacency.flip (WeightedAdjacency.flip x p) q

def pair (p q : ℕ) : Op where
  toFun f x := f (turn p q x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sign (p q x : ℕ) := signed x p * signed x q

def countBits (x n : ℕ) := ∑ i ∈ range n, if x.testBit i then 1 else 0

def flag (p q x : ℕ) := (countBits x p + countBits x q) % 2

def compatible (p q a b : ℕ) : Prop := q<a ∨ b<p ∨ (p<a ∧ b<q) ∨ (a<p ∧ q<b)

private theorem parity (n : ℕ) : (-1:ℂ)^(n%2) = (-1:ℂ)^n := by
  conv => rhs; rw [←Nat.mod_add_div n 2, pow_add, pow_mul]
  norm_num

theorem signed_flag (p q x : ℕ) : (-1:ℂ)^(flag p q x) = sign p q x := by
  rw [flag, parity, pow_add]
  rfl

private theorem binary (p q x : ℕ) : flag p q x = 0 ∨ flag p q x = 1 := by
  unfold flag
  omega

theorem flipped {p q : ℕ} (h : p<q) (x : ℕ) :
    sign p q (turn p q x) = -sign p q x := by
  simp [sign, turn, signs, h, h.not_gt]

theorem same {p q a b : ℕ} (h : p<q) (k : a<b) (sep : compatible p q a b) (x : ℕ) :
    flag a b (turn p q x) = flag a b x := by
  have e : sign a b (turn p q x) = sign a b x := by
    unfold compatible at sep
    simp only [sign, turn, signs]
    split_ifs <;> first | omega | ring
  rw [←signed_flag, ←signed_flag] at e
  rcases binary a b (turn p q x) with d|d <;>
    rcases binary a b x with f|f <;> rw [d,f] at e ⊢ <;> norm_num at e

def phase (n : ℕ) : ℂ := (-1)^(n/2)

private theorem phase_unit (n : ℕ) : phase n * phase n = 1 := by
  rw [←sq, phase, ←pow_mul, Nat.mul_comm, pow_mul]
  norm_num

private theorem phase_neg (n : ℕ) : phase (n+2) * phase n = -1 := by
  have h : phase (n+2) = -phase n := by
    rw [phase, phase, show (n+2)/2=n/2+1 by omega, pow_succ, mul_neg_one]
  rw [h, neg_mul, phase_unit]

variable {I : Type*} (s : Finset I) (p q : I → ℕ)

def count (x : ℕ) := ∑ i ∈ s, flag (p i) (q i) x

def left (x : ℕ) := -phase (count s p q x + 1)
def right (x : ℕ) := phase (count s p q x)

variable (lt : ∀ i ∈ s, p i < q i)
  (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → compatible (p i) (q i) (p j) (q j))

include lt sep in
theorem factor {i : I} (hi : i ∈ s) (x : ℕ) :
    left s p q x * right s p q (turn (p i) (q i) x) = -sign (p i) (q i) x := by
  classical
  let y := turn (p i) (q i) x
  have split (z : ℕ) : count s p q z = count (s.erase i) p q z + flag (p i) (q i) z :=
    (sum_erase_add _ _ hi).symm
  have rest : count (s.erase i) p q y = count (s.erase i) p q x := by
    apply sum_congr rfl
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    exact same (lt i hi) (lt j hj) (sep i hi j hj hne.symm) x
  have e : sign (p i) (q i) y = -sign (p i) (q i) x := flipped (lt i hi) x
  rw [←signed_flag, ←signed_flag] at e
  change -phase (count s p q x + 1) * phase (count s p q y) = _
  rw [split x, split y, rest, ←signed_flag, neg_mul]
  rcases binary (p i) (q i) x with d|d <;>
    rcases binary (p i) (q i) y with f|f <;> rw [d,f] at e ⊢ <;>
      norm_num at e <;> norm_num [phase_unit,phase_neg]

def bare (w : I → ℂ) := ∑ i ∈ s, w i • pair (p i) (q i)

def edges (w : I → ℂ) := ∑ i ∈ s, w i • (gamma (p i) * gamma (q i))

include lt sep in
theorem matching (w : I → ℂ) :
    edges s p q w = diag (left s p q) * bare s p q w * diag (right s p q) := by
  rw [edges, bare, mul_sum, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_smul_comm, smul_mul_assoc]
  apply congrArg (fun A : Op => w i • A)
  apply LinearMap.ext
  intro f
  funext x
  change signed (x/2^0) (p i) *
      (signed (WeightedAdjacency.flip x (0+p i)/2^0) (q i) *
        f (WeightedAdjacency.flip (WeightedAdjacency.flip x (0+p i)) (0+q i))) =
      left s p q x * (right s p q (turn (p i) (q i) x) * f (turn (p i) (q i) x))
  rw [pow_zero, Nat.div_one, zero_add, Nat.div_one, zero_add, signs,
    ite_eq_left (lt i hi), ←mul_assoc, ←mul_assoc, factor s p q lt sep hi x, mul_neg]
  rfl

end
end Pro8.Match

end

section

namespace Pro8.PathPaid
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector Pro8.MixedLifts
noncomputable section
set_option maxHeartbeats 950000
universe u
variable {mode : Bool} {cl : Paint} {ι : Type u} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.T} {N n U V W F G J : ι → ℕ} {A B Z : ι → Op}
local notation "Run" => Executes mode cl bank N (hdr := hdr) head

theorem mix (neg : Bool) (len : Small bank.B N) (a : Run A U F) (b : Run B V G) :
    Run (fun i => if neg then A i - B i else A i + B i)
      (fun i => U i+V i+N i) (fun i => F i+G i) := by
  let K := bank.comap (Prod.fst : ι × Line → ι)
  let out (t : ι × Line) :=
    (Tape.tab (N t.1) (A t.1 t.2),Tape.tab (N t.1) (B t.1 t.2))
  let d := antimix mode K (s := p (ary cl) (ary cl)) out
  have scale : d.Moves (fun _ => 0) sc (fun _ => if neg then (-1:ℂ) else 1) := by
    cases neg
    · exact Can.one
    · exact Can.one.neg
  have sum := scaledAdd (cl := cl) (x := fun t => A t.1 t.2)
    (y := fun t => B t.1 t.2) (len.reindex Prod.fst) scale Can.first Can.second
  have go := (Able.fork a b).comp (Able.of_can (b := K) sum)
  refine (go.cong (fun _ => rfl) (fun t => ?_)).mono (fun _ => le_rfl) (fun _ => by simp)
  cases neg <;> simp [sub_eq_add_neg]

theorem plus (len : Small bank.B N) (a : Run A U F) (b : Run B V G) :
    Run (fun i => A i + B i) (fun i => U i+V i+N i) (fun i => F i+G i) :=
  mix false len a b

theorem final (len : Small bank.B N) (degree : (antimix mode bank head).FreeWord n)
    (a : Run A U F) (z : Run Z V G) (b : Run B W J) :
    Run (fun i => Path.ad (B i) ((Path.ad (A i))^[n i] (Z i)))
      (fun i => 4*n i*U i + 2*(n i+1)*V i + 2*W i + 2*n i*(N i+2) + N i)
      (fun i => 4*n i*F i + 2*(n i+1)*G i + 2*J i) := by
  have h := execute len degree a z
  exact Able.mono (mix true len (CodedOrbit.compose b h) (CodedOrbit.compose h b))
    (fun _ => le_of_eq (by dsimp only; ring)) (fun _ => le_of_eq (by dsimp only; ring))

theorem retain (len : Small bank.B N) (degree : (antimix mode bank head).FreeWord n)
    (a : Run A U F) (z : Run Z V G) :
    Run (fun i => Z i - (2:ℂ)⁻¹ • (Path.ad (A i))^[n i] (Z i))
      (fun i => 2*n i*U i+(n i+1)*V i+n i*(N i+2)+N i)
      (fun i => 2*n i*F i+(n i+1)*G i) := by
  let K := bank.comap (Prod.fst : ι × Line → ι)
  let v (t : ι × Line) := Tape.tab (N t.1) (Z t.1 t.2)
  let w (t : ι × Line) := Tape.tab (N t.1) (((Path.ad (A t.1))^[n t.1] (Z t.1)) t.2)
  let d := antimix mode K (s := p (ary cl) (ary cl)) (fun t => (v t,w t))
  have half : d.Moves (fun _ => 0) sc (fun _ => ((1:ℂ)+1)⁻¹) :=
    (Can.one.add Can.one).inv (fun _ => by norm_num)
  have minus : d.Moves (fun _ => 0) sc (fun _ => -(2:ℂ)⁻¹) :=
    half.neg.congr (fun _ => by rw [one_add_one_eq_two])
  have finish := scaledAdd (cl := cl) (x := fun t => Z t.1 t.2)
    (y := fun t => ((Path.ad (A t.1))^[n t.1] (Z t.1)) t.2)
    (len.reindex Prod.fst) minus Can.first Can.second
  have run := (together len degree a z).comp (Able.of_can (b := K) finish)
  refine (run.cong (fun _ => rfl) (fun t => ?_)).mono (fun _ => le_rfl) (fun _ => by simp)
  simp only [neg_smul, sub_eq_add_neg, LinearMap.add_apply,
    LinearMap.neg_apply, LinearMap.smul_apply]

set_option maxHeartbeats 85000 in
theorem second (len : Small bank.B N) (a : Run A U F) (z : Run Z V G) :
    Run (fun i => Z i - (2:ℂ)⁻¹ • (Path.ad (A i))^[2] (Z i))
      (fun i => 4*U i+3*V i+3*N i+4) (fun i => 4*F i+3*G i) :=
  Able.mono (retain (n := fun _ => 2) len (WordIn.wc 2) a z) (fun _ => by dsimp; omega)
    (fun _ => by dsimp; omega)

end
end Pro8.PathPaid

end

section

namespace Pro8.Path
open Finset
local notation "Line" => (ℕ → ℂ)
local notation "Op" => Module.End ℂ (ℕ → ℂ)
noncomputable section
variable {R I : Type*} [Ring R] (s : Finset I) (T D : I → R)

theorem isolate_blocks (away : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Commute (T i) (D j)) :
    ad (∑ i ∈ s, T i) (∑ i ∈ s, D i) = ∑ i ∈ s, ad (T i) (D i) := by
  rw [ad, sum_mul, mul_sum, ←sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum, sum_mul, ←sum_sub_distrib]
  exact sum_eq_single_of_mem i hi fun j hj h => sub_eq_zero.mpr (away i hi j hj h.symm).eq

theorem pencil (unit : ∀ i ∈ s, T i * T i = 1)
    (apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Commute (T i) (T j))
    (away : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Commute (T i) (D j)) :
    (ad (∑ i ∈ s, T i))^[2] (∑ i ∈ s, D i) =
      (2:ℕ) • ((∑ i ∈ s, D i) - ∑ i ∈ s, T i * D i * T i) := by
  have e : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Commute (T i) (ad (T j) (D j)) := by
    intro i hi j hj ne
    have h := apart i hi j hj ne
    have k := away i hi j hj ne
    exact (h.mul_right k).sub_right (k.mul_right h)
  rw [Function.iterate_succ_apply, Function.iterate_one,
    isolate_blocks s T D away, isolate_blocks s T _ e, ←sum_sub_distrib, two_nsmul,
    ←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  simp only [ad, mul_sub, sub_mul, ←mul_assoc, unit i hi, one_mul]
  rw [mul_assoc (D i), unit i hi, mul_one]
  abel

theorem pencil_value (s : Finset I) (T D : I → Op)
    (unit : ∀ i ∈ s, T i * T i = 1)
    (apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Commute (T i) (T j))
    (away : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Commute (T i) (D j))
    (x : Line) :
    (∑ i ∈ s, T i * D i * T i) x =
      (∑ i ∈ s, D i) x - (2:ℂ)⁻¹ • (current (∑ i ∈ s, T i) (∑ i ∈ s, D i) x 2 2).2 := by
  rw [current_end, pencil s T D unit apart away, two_nsmul, LinearMap.add_apply,
    ←two_smul ℂ, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0), LinearMap.sub_apply, sub_sub_cancel]

end
end Pro8.Path

end

section

namespace Pro8.Tree
open Finset

def length (e L : ℕ) := (2^(e+2*L) - 2^e)/3
def row (e t : ℕ) := e + 2*((Nat.log 2 (3*t+2^e) - e)/2)
def index (e t : ℕ) := t - (2^(row e t)-2^e)/3
def low (h e side t : ℕ) := 2^(h+1) - 2^(row e t+2) + (2*index e t+side)
def high (h e t : ℕ) := 2^(h+1) - 2^(row e t+1) + (2^(row e t)-1-index e t)

theorem length_zero (e : ℕ) : length e 0 = 0 := by simp [length]

theorem length_step (e L : ℕ) :
    length e (L+1) = length e L + 2^(e+2*L) := by
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) (show e ≤ e+2*L by omega)
  unfold length
  rw [show e+2*(L+1)=e+2*L+2 by omega, pow_add]
  rw [show (2:ℕ)^2 = 4 by decide]
  omega

theorem length_eq (e L : ℕ) : 3*length e L + 2^e = 2^(e+2*L) := by
  induction L with
  | zero => simp [length_zero]
  | succ L ih =>
    rw [length_step, show e+2*(L+1)=e+2*L+2 by omega, pow_add (2:ℕ) (e+2*L)]
    rw [show (2:ℕ)^2 = 4 by decide]
    omega

theorem row_eq (e L t : ℕ) (ht : t < 2^(e+2*L)) :
    row e (length e L + t) = e+2*L := by
  let a := 3*(length e L+t)+2^e
  have v : a = 2^(e+2*L)+3*t := by dsimp [a]; have := length_eq e L; omega
  have b : e+2*L ≤ Nat.log 2 a :=
    Nat.le_log_of_pow_le (by decide) (by omega)
  have c : Nat.log 2 a < e+2*L+2 := by
    apply Nat.log_lt_of_lt_pow (by omega : a ≠ 0)
    rw [pow_add (2:ℕ) (e+2*L)]
    rw [show (2:ℕ)^2 = 4 by decide]
    omega
  change e+2*((Nat.log 2 a-e)/2) = _
  omega

theorem index_eq (e L t : ℕ) (ht : t < 2^(e+2*L)) :
    index e (length e L + t) = t := by
  rw [index, row_eq e L t ht]
  exact Nat.add_sub_cancel_left _ _

theorem sum_rows {R : Type*} [AddCommMonoid R] (e L : ℕ) (F : ℕ → ℕ → R) :
    (∑ t ∈ range (length e L), F (row e t) (index e t)) =
      ∑ r ∈ range L, ∑ t ∈ range (2^(e+2*r)), F (e+2*r) t := by
  induction L with
  | zero => simp [length_zero]
  | succ L ih =>
    rw [length_step, sum_range_add, ih, sum_range_succ]
    congr 1
    apply sum_congr rfl
    intro t ht
    rw [row_eq e L t (mem_range.mp ht), index_eq e L t (mem_range.mp ht)]

variable {h e L t u side : ℕ}

theorem decode (ht : t < length e L) :
    ∃ r < L, row e t = e+2*r ∧ index e t < 2^(row e t) ∧ t = length e r + index e t := by
  induction L with
  | zero => rw [length_zero] at ht; omega
  | succ L ih =>
    rw [length_step] at ht
    by_cases a : t < length e L
    · obtain ⟨r,hr,b⟩ := ih a
      exact ⟨r,by omega,b⟩
    · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt a)
      have hv : v < 2^(e+2*L) := by omega
      exact ⟨L,by omega,by rw [row_eq e L v hv,index_eq e L v hv]; exact ⟨rfl,hv,rfl⟩⟩

theorem length_le (fit : e+2*L ≤ h+1) : length e L ≤ 2*2^h := by
  have a := Nat.pow_le_pow_right (by decide : 0<2) fit
  rw [pow_succ (2:ℕ) h] at a
  have hp := Nat.two_pow_pos e
  have := length_eq e L
  omega

theorem endpoints (fit : e+2*L ≤ h+1) (bit : side<2) (ht : t < length e L) :
    low h e side t < high h e t ∧ high h e t < 2*2^h := by
  obtain ⟨r,hr,he,hj,_⟩ := decode ht
  have a := Nat.pow_le_pow_right (by decide : 0<2) (show row e t + 2 ≤ h+1 by omega)
  have b : (2:ℕ)^(row e t+2) = 2^(row e t)*4 := by rw [pow_add]; rfl
  have c := pow_succ (2:ℕ) (row e t)
  have d := pow_succ (2:ℕ) h
  unfold low high
  omega

private theorem earlier (fit : e+2*L ≤ h+1) (ht : t < length e L)
    (hu : u < length e L) (lt : row e t < row e u) (side : ℕ) :
    high h e u < low h e side t := by
  obtain ⟨i,_,he,_,_⟩ := decode ht
  obtain ⟨j,hj,hf,hb,_⟩ := decode hu
  have a := Nat.pow_le_pow_right (by decide : 0<2) (show row e t+2 ≤ row e u by omega)
  have b := Nat.pow_le_pow_right (by decide : 0<2) (show row e u+1 ≤ h+1 by omega)
  have c := pow_succ (2:ℕ) (row e u)
  unfold low high
  omega

theorem separated (fit : e+2*L ≤ h+1) (ht : t < length e L)
    (hu : u < length e L) (ne : t ≠ u) (side : ℕ) :
    high h e t < low h e side u ∨ high h e u < low h e side t ∨
    (low h e side t < low h e side u ∧ high h e u < high h e t) ∨
    (low h e side u < low h e side t ∧ high h e t < high h e u) := by
  rcases lt_trichotomy (row e t) (row e u) with a|a|a
  · exact Or.inr (Or.inl (earlier fit ht hu a side))
  · obtain ⟨i,_,hi,ht',hti⟩ := decode ht
    obtain ⟨j,_,hj,hu',huj⟩ := decode hu
    have eq : i=j := by omega
    subst j
    unfold low high
    rw [a] at ht' ⊢
    omega
  · exact Or.inl (earlier fit hu ht a side)

end Pro8.Tree

end

section

namespace Pro8.PathPaid
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector
noncomputable section
universe u

theorem linearJoin {ι : Type u} {mode : Bool} {cl : Paint} {b : Bench mode ι}
    {N : ι → ℕ} {a c : ι → ℂ} {x y : ι → Line}
    (len : Small b.size N)
    (ha : b.Moves (fun _ => 0) sc a) (hc : b.Moves (fun _ => 0) sc c)
    (hx : b.Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (N i) (x i)))
    (hy : b.Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (N i) (y i))) :
    b.Moves N (ary cl) (fun i => Tape.tab (N i) (a i • x i + c i • y i)) := by
  have hn : b.FreeWord N := ⟨(Can.len hx len).toPoly _,len⟩
  let E := FreeReads.scan b N
  have j := scanIndex hn
  have l := Can.pick (t := Ty.c cl) (n := fun t : During N => N t.i)
    (fun t => x t.i) (hx.transfer E) j.toMoves fun t => t.hj
  have r := Can.pick (t := Ty.c cl) (n := fun t : During N => N t.i)
    (fun t => y t.i) (hy.transfer E) j.toMoves fun t => t.hj
  exact arrayNow hn _ (((ha.transfer E).mul l).add ((hc.transfer E).mul r))

end
end Pro8.PathPaid

end

section

namespace Pro9.B10.Sparse
open Finset Pro8.JointSelector
noncomputable section

def newton (L : ℕ) (T : Op) : ℕ → Op
  | 0 => 1
  | j+1 => ((j : ℂ)+1)⁻¹ •
      (T * newton L T j + (2*(j : ℂ)+1-L) • newton L T j)

def sumOp (L : ℕ) (T : Op) (j : ℕ) : Op := ∑ t ∈ range j, newton L T t
def predictOp (L : ℕ) (T : Op) : Op := sumOp L T L
def residueOp (L : ℕ) (T : Op) : Op := newton L T L

def correctedOp (L : ℕ) (T R : Op) (c : ℂ) : Op :=
  predictOp L T + c • (residueOp L T * R * residueOp L T)

theorem sumOp_zero (L : ℕ) (T : Op) : sumOp L T 0 = 0 := by simp [sumOp]

theorem sumOp_succ (L : ℕ) (T : Op) (j : ℕ) :
    sumOp L T (j+1) = sumOp L T j + newton L T j := by
  simp only [sumOp, sum_range_succ]

theorem newton_apply (L : ℕ) (T : Op) (j : ℕ) (x : Line) :
    newton L T (j+1) x =
      ((j : ℂ)+1)⁻¹ • (T (newton L T j x) +
        (2*(j : ℂ)+1-L) • newton L T j x) := rfl

theorem sumOp_apply (L : ℕ) (T : Op) (j : ℕ) (x : Line) :
    sumOp L T (j+1) x = sumOp L T j x + newton L T j x := by
  rw [sumOp_succ]
  rfl

end
end Pro9.B10.Sparse

end

section

namespace Pro9.B10.Sparse.Paid
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector Pro8.MixedLifts Pro8.PathPaid
noncomputable section
set_option maxHeartbeats 2400000
universe u v

abbrev Pack (cl : Paint) := p sc (p sc (p (ary cl) (ary cl)))

def state (cl : Paint) (N : ℕ) (T : Op) (x : Line) (L j : ℕ) : (Pack cl).T :=
  (2*(j : ℂ)+1-L,(j : ℂ)+1,
    Tape.tab N (newton L T j x), Tape.tab N (sumOp L T j x))

theorem step {ι : Type u} {κ : Type v} {mode : Bool} {cl : Paint} {r : Port}
    {bank : Bank r ι} {N U F : ι → ℕ} {hdr : Ty}
    {head : ι → hdr.T} {T : ι → Op}
    (len : Small bank.B N) (ht : Executes mode cl bank N head T U F)
    (f : κ → ι) (x : κ → Line) (L j : κ → ℕ) :
    Able mode (bank.comap f) (p hdr (Pack cl)) (Pack cl)
      (fun i => (head (f i),state cl (N (f i)) (T (f i)) (x i) (L i) (j i)))
      (fun i => state cl (N (f i)) (T (f i)) (x i) (L i) (j i+1))
      (fun i => U (f i)+2*N (f i)) (fun i => F (f i)) := by
  let b : Bench mode κ := ⟨fun i => bank.B (f i),p hdr (Pack cl),
    fun i => (head (f i),state cl (N (f i)) (T (f i)) (x i) (L i) (j i))⟩
  let cur i := newton (L i) (T (f i)) (j i) (x i)
  let acc i := sumOp (L i) (T (f i)) (j i) (x i)
  have hh : b.Moves (fun _ => 0) hdr (fun i => head (f i)) := Can.first
  have ha : b.Moves (fun _ => 0) sc (fun i => 2*(j i : ℂ)+1-L i) := Can.second.fst
  have hd : b.Moves (fun _ => 0) sc (fun i => (j i : ℂ)+1) := Can.second.snd.fst
  have hv : b.Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (N (f i)) (cur i)) :=
    Can.second.snd.snd.fst
  have hp : b.Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (N (f i)) (acc i)) :=
    Can.second.snd.snd.snd
  have inv : b.Moves (fun _ => 0) sc (fun i => ((j i : ℂ)+1)⁻¹) :=
    hd.inv (fun i => by exact_mod_cast Nat.succ_ne_zero (j i))
  have coeff : b.Moves (fun _ => 0) sc
      (fun i => ((j i : ℂ)+1)⁻¹*(2*(j i : ℂ)+1-L i)) := inv.mul ha
  have ha' : b.Moves (fun _ => 0) sc (fun i => 2*((j i+1 : ℕ):ℂ)+1-L i) :=
    (ha.add (Can.one.add Can.one)).congr fun i => by push_cast; ring
  have hd' : b.Moves (fun _ => 0) sc (fun i => ((j i+1 : ℕ):ℂ)+1) :=
    (hd.add Can.one).congr fun i => by push_cast; ring
  let tx i := Tape.tab (N (f i)) (T (f i) (cur i))
  let c := b.extend (ary cl) tx
  let E := FreeReads.extend (t := ary cl) b tx
  have run := runAt ht f hh hv
  have next := linearJoin (cl := cl) (b := c) (len.reindex f)
    (inv.transfer E) (coeff.transfer E)
    (newestMoves (W := fun _ => 0) (t := ary cl) b tx) (hv.transfer E)
  have sums := linearJoin (cl := cl) (b := c) (len.reindex f)
    Can.one Can.one (hp.transfer E) (hv.transfer E)
  have vecs := next.fork sums
  have finish : c.Moves (fun i => 2*N (f i)) (Pack cl)
      (fun i => state cl (N (f i)) (T (f i)) (x i) (L i) (j i+1)) := by
    refine ((ha'.transfer E).anyCost.pair ((hd'.transfer E).anyCost.pair
      (vecs.mono fun i => by omega))).congr ?_
    intro i
    simp only [state,newton_apply,sumOp_apply,cur,acc,smul_add,smul_smul,one_smul,id_eq]
  exact (run.save (Able.of_can finish)).mono (fun _ => by omega) (fun _ => by simp)

def work (L N U : ℕ) := L*U+(2*L+1)*N+2*L

theorem together {ι : Type u} {mode : Bool} {cl : Paint} {r : Port}
    {bank : Bank r ι} {N L U F : ι → ℕ} {hdr : Ty}
    {head : ι → hdr.T} {T : ι → Op}
    (len : Small bank.B N)
    (degree : (Bench.mk bank.B hdr head : Bench mode ι).FreeWord L)
    (ht : Executes mode cl bank N head T U F) :
    Able mode (bank.comap (Prod.fst : ι × Line → ι))
      (p hdr (ary cl)) (p (ary cl) (ary cl))
      (fun i => (head i.1,Tape.tab (N i.1) i.2))
      (fun i => (Tape.tab (N i.1) (residueOp (L i.1) (T i.1) i.2),
        Tape.tab (N i.1) (predictOp (L i.1) (T i.1) i.2)))
      (fun i => work (L i.1) (N i.1) (U i.1)) (fun i => L i.1*F i.1) := by
  let K := bank.comap (Prod.fst : ι × Line → ι)
  let src (i : ι × Line) := (head i.1,Tape.tab (N i.1) i.2)
  let b : Bench mode (ι × Line) := ⟨K.B,p hdr (ary cl),src⟩
  let E : b.FreeReads (Bench.mk bank.B hdr head : Bench mode ι) Prod.fst :=
    ⟨Can.first,Small.self _⟩
  have hL : b.FreeWord (fun i => L i.1) := degree.transfer E
  have hx : b.Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (N i.1) i.2) := Can.second
  have hN : b.FreeWord (fun i => N i.1) := ⟨(hx.len (len.reindex Prod.fst)).toPoly _,len.reindex Prod.fst⟩
  have zero : b.Moves (fun i => N i.1) (ary cl)
      (fun i => Tape.tab (N i.1) (0 : Line)) := arrayNow hN _ Can.zero
  let v (i : ι × Line) (j : ℕ) := state cl (N i.1) (T i.1) i.2 (L i.1) j
  have start : Able mode K (p hdr (ary cl)) (Pack cl) src (fun i => v i 0)
      (fun i => L i.1+N i.1) (fun _ => 0) := by
    have prep := (Able.of_can (b := K) hL.numeralM).fork (Able.of_can zero)
    have finish : Can mode K.B (p (p hdr (ary cl)) (p sc (ary cl))) (Pack cl)
        (fun i : ι × Line => (src i,((L i.1:ℂ),Tape.tab (N i.1) (0 : Line))))
        (fun i => v i 0) (fun _ => 0) := by
      refine ((Can.one.sub Can.second.fst).pair (Can.one.pair
        (Can.first.snd.pair Can.second.snd))).congr ?_
      intro i
      simp only [v,state,newton,sumOp_zero,LinearMap.zero_apply,Nat.cast_zero,
        mul_zero,zero_add,Module.End.one_apply,src]
    exact (prep.save (Able.of_can finish)).mono (fun _ => by simp) (fun _ => by simp)
  have body : Able mode (K.comap (During.i (n := fun i : ι × Line => L i.1)))
      (p (p hdr (ary cl)) (p w (Pack cl))) (Pack cl)
      (fun d => (src d.i,d.j,v d.i d.j)) (fun d => v d.i (d.j+1))
      (fun d => U d.i.1+2*N d.i.1) (fun d => F d.i.1) := by
    have reshape : Can mode (fun d : During (fun i : ι × Line => L i.1) => bank.B d.i.1)
        (p (p hdr (ary cl)) (p w (Pack cl))) (p hdr (Pack cl))
        (fun d => (src d.i,d.j,v d.i d.j))
        (fun d => (head d.i.1,v d.i d.j)) (fun _ => 0) :=
      Can.first.fst.pair Can.second.snd
    exact ((Able.of_can reshape).comp
      (step len ht (fun d : During (fun i : ι × Line => L i.1) => d.i.1)
        (fun d => d.i.2) (fun d => L d.i.1) During.j)).mono
      (fun _ => by simp) (fun _ => by simp)
  have all := Able.loop (v := v) (Wb := fun i _ => U i.1+2*N i.1)
    (Zb := fun i _ => F i.1) (Able.of_can hL.toMoves) start body hL.small
  have result := all.snd.snd
  exact result.mono (fun i => by
    simp only [work,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]
    exact le_of_eq (by ring)) (fun i => by
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id,zero_add]
    exact le_rfl)

theorem residue {ι : Type u} {mode : Bool} {cl : Paint} {r : Port}
    {bank : Bank r ι} {N L U F : ι → ℕ} {hdr : Ty}
    {head : ι → hdr.T} {T : ι → Op}
    (len : Small bank.B N)
    (degree : (Bench.mk bank.B hdr head : Bench mode ι).FreeWord L)
    (ht : Executes mode cl bank N head T U F) :
    Executes mode cl bank N head (fun i => residueOp (L i) (T i))
      (fun i => work (L i) (N i) (U i)) (fun i => L i*F i) :=
  (together len degree ht).fst

theorem corrected {ι : Type u} {mode : Bool} {cl : Paint} {r : Port}
    {bank : Bank r ι} {N L U F V G C : ι → ℕ} {hdr : Ty}
    {head : ι → hdr.T} {T R : ι → Op} {scale : ι → ℂ}
    (len : Small bank.B N)
    (degree : (Bench.mk bank.B hdr head : Bench mode ι).FreeWord L)
    (factor : (Bench.mk bank.B hdr head : Bench mode ι).Moves C sc scale)
    (ht : Executes mode cl bank N head T U F)
    (repair : Executes mode cl bank N head R V G) :
    Executes mode cl bank N head (fun i => correctedOp (L i) (T i) (R i) (scale i))
      (fun i => 2*work (L i) (N i) (U i)+V i+C i+N i)
      (fun i => 2*L i*F i+G i) := by
  let K := bank.comap (Prod.fst : ι × Line → ι)
  let src (i : ι × Line) := (head i.1,Tape.tab (N i.1) i.2)
  let b : Bench mode (ι × Line) := ⟨K.B,p hdr (ary cl),src⟩
  let E : b.FreeReads (Bench.mk bank.B hdr head : Bench mode ι) Prod.fst :=
    ⟨Can.first,Small.self _⟩
  let q (i : ι × Line) := residueOp (L i.1) (T i.1) i.2
  let pval (i : ι × Line) := predictOp (L i.1) (T i.1) i.2
  let saved (i : ι × Line) := (scale i.1,Tape.tab (N i.1) (q i),Tape.tab (N i.1) (pval i))
  let a := b.extend (p sc (p (ary cl) (ary cl))) saved
  have first := (Able.of_can (b := K) (factor.transfer E)).fork (together len degree ht)
  have hh : a.Moves (fun _ => 0) hdr (fun i => head i.1) := Can.first.fst
  have hq : a.Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (N i.1) (q i)) :=
    Can.second.snd.fst
  have hp : a.Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (N i.1) (pval i)) :=
    Can.second.snd.snd
  have hc : a.Moves (fun _ => 0) sc (fun i => scale i.1) := Can.second.fst
  have middle := runAt repair Prod.fst hh hq
  let rq (i : ι × Line) := Tape.tab (N i.1) (R i.1 (q i))
  let a₂ := a.extend (ary cl) rq
  let E₂ := FreeReads.extend (t := ary cl) a rq
  have again := runAt (residue len degree ht) Prod.fst (hh.transfer E₂)
    (newestMoves (W := fun _ => 0) (t := ary cl) a rq)
  let qrq (i : ι × Line) := Tape.tab (N i.1) (residueOp (L i.1) (T i.1) (R i.1 (q i)))
  let a₃ := a₂.extend (ary cl) qrq
  let E₃ := FreeReads.extend (t := ary cl) a₂ qrq
  have join := linearJoin (cl := cl) (b := a₃) (len.reindex Prod.fst) Can.one
    ((hc.transfer E₂).transfer E₃) ((hp.transfer E₂).transfer E₃)
    (newestMoves (W := fun _ => 0) (t := ary cl) a₂ qrq)
  have result := first.save (middle.save (again.save (Able.of_can join)))
  refine (result.cong (fun _ => rfl) ?_).mono (fun i => ?_) (fun i => ?_)
  · intro i
    simp only [id_eq,one_smul]
    rfl
  · exact le_of_eq (by ring)
  · exact le_of_eq (by ring)

end
end Pro9.B10.Sparse.Paid

end

section


namespace Pro9.B10.JointRate
open Filter Asymptotics Real
noncomputable section






theorem polynomial_volume (C : ℝ) (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, C*(k:ℝ)^d ≤ (2:ℝ)^k := by
  have hb : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := max C 1
  have hK : 0<K := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_right _ _)
  have ht : Tendsto (fun k : ℕ => Real.log 2*(k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hb
  have small := (Real.isLittleO_pow_exp_atTop (n:=d)).bound
    (show 0<(Real.log 2)^d/K by positivity)
  filter_upwards [ht.eventually small] with k hk
  have hp : 0≤Real.log 2*(k:ℝ) := by positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hp _),Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at hk
  rw [mul_pow] at hk
  have he : Real.exp (Real.log 2*(k:ℝ)) = (2:ℝ)^k := by
    rw [mul_comm,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [he] at hk
  have hmain : K*(k:ℝ)^d ≤ (2:ℝ)^k := by
    have h := mul_le_mul_of_nonneg_left hk hK.le
    have hdiv : K*((Real.log 2)^d/K) = (Real.log 2)^d := by field_simp
    rw [←mul_assoc K _ ((2:ℝ)^k),hdiv] at h
    exact le_of_mul_le_mul_left (by nlinarith only [h]) (pow_pos hb d)
  exact (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)).trans hmain





end
end Pro9.B10.JointRate

end
