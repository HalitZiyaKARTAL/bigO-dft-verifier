import Submission.Sharp.CRowArray
import Submission.Sharp.UniformSharedTop
import Submission.Sharp.UniformColor
import Submission.Sharp.PBulk
import Submission.Sharp.PSequence

set_option autoImplicit false

set_option maxRecDepth 8000
set_option synthInstance.maxSize 2600

/-! # Ordered slots for a private binary control register -/
namespace Sharp.Uniform.Zed.Panel
open OAI.PowerSaving RAM Ty Bench
open Finset
open scoped Kronecker
open Sharp.Abel (cx Tone)
open Sharp.Abel.RowBatch (Assignment Bits Plane chart tone label payload which cut)
open Sharp.Abel.Switch (W pair pol)
open Sharp.Abel.Shared (Request Pair)
noncomputable section
set_option maxHeartbeats 360000
variable {m q n : ℕ} {X J C : Type} [Fintype X] [DecidableEq X] [AddCommGroup X]
  [Fintype J] [Fintype C] [DecidableEq C] (T : Tone X)
  {a : Finset (Fin m)}

def mark (u : Fin m) (b : Bool) : Pair (chart T m) T where
  x ξ := pol b (ξ u).1
  y ξ := (ξ u).2
  px z := Abel.Switch.phase_site (T:=pair T) u (u:=fun x => T.χ (pol b x.1) z)
    (Abel.Switch.character_x T b z)
  py z := Abel.Switch.phase_site (T:=pair T) u (u:=fun x => T.χ x.2 z)
    (Abel.Switch.character_y T z)

def place (e : a ≃ Fin n) (s : Assignment a) (i : ℕ) : Pair (chart T m) T :=
  if h : i < n then
    let u := e.symm ⟨i,h⟩
    mark T u.val (s u)
  else Pair.blank _ _

theorem place_all (e : a ≃ Fin n) (s : Assignment a) (h : n ≤ q) (ξ : Plane m X) :
    (∏ i : Fin q, (place T e s i.val).value ξ) = tone T s ξ := by
  let v i := (place T e s i).value ξ
  change (∏ i : Fin q, v i.val) = _
  rw [Fin.prod_univ_eq_prod_range,←prod_subset (range_mono h) (by
    intro j _ ne
    simp only [v,place,dite_eq_right (show ¬ j < n from mt mem_range.mpr ne),Pair.value_blank]),
    ←Fin.prod_univ_eq_prod_range,tone,←prod_attach a]
  refine Fintype.prod_equiv e.symm _ (fun j : a => Abel.Switch.sign T (which s j) (ξ j)) ?_
  intro j
  simp [v,place,mark,Pair.value,Abel.Switch.sign,which,j.isLt]

abbrev Labels (A : J → Finset (Fin m)) := Σ j, Assignment (A j)

def ask (q : ℕ) (P : J → Matrix C C ℚ) (sp : ∀ j, Sharp.Sparse (P j) 1)
    (A : J → Finset (Fin m)) {N : J → ℕ} (e : ∀ j, A j ≃ Fin (N j)) :
    Request (Labels A) (chart T m) (C × Bits m) T q (fun _ => 0) where
  P j := cx (P j.1) ⊗ₖ label j.2
  sparse j := (Abel.cx_sparse (sp j.1)).kron (Abel.RowBatch.label_thin j.2)
  comm _ _ := Commute.zero_right _
  x j u := (place T (e j.1) j.2 u.val).x
  y j u := (place T (e j.1) j.2 u.val).y
  px j u := (place T (e j.1) j.2 u.val).px
  py j u := (place T (e j.1) j.2 u.val).py
variable {T} {P : J → Matrix C C ℚ} {sp : ∀ j, Sharp.Sparse (P j) 1}
    {A : J → Finset (Fin m)} {N : J → ℕ} {e : ∀ j, A j ≃ Fin (N j)}

omit [Fintype J] in
theorem ask_K (h : ∀ j, N j ≤ q) (t : Labels A) :
    (ask T q P sp A e).K t = payload T t.2 := by
  have v : (ask T q P sp A e).sign t = tone T t.2 :=
    funext fun ξ => place_all T (e t.1) t.2 (h _) ξ
  rw [Request.K,v,Abel.RowBatch.tone_chart]

theorem ask_target (h : ∀ j, N j ≤ q) :
    ((ask T q P sp A e).target).submatrix (cut C X m) (cut C X m) =
      ∑ j, cx (P j) ⊗ₖ Abel.RowBatch.stamped (A j) (W T) := by
  unfold Request.target
  simp_rw [ask_K h]
  ext ⟨i,u⟩ ⟨k,v⟩
  let b := fun j => (u j).1
  let d := fun j => (v j).1
  let x := fun j => (u j).2
  let y := fun j => (v j).2
  change (∑ t : Labels A, (cx (P t.1) ⊗ₖ label t.2) ⊗ₖ payload T t.2)
      ((i,b),x) ((k,d),y) =
    (∑ j, cx (P j) ⊗ₖ Abel.RowBatch.stamped (A j) (W T))
      (i,Abel.RowBatch.pairAt b x) (k,Abel.RowBatch.pairAt d y)
  rw [Fintype.sum_sigma]
  simp only [Matrix.sum_apply,Matrix.kronecker_apply,Abel.RowBatch.expand_bits,mul_sum,mul_assoc]
end
end Sharp.Uniform.Zed.Panel

/-! # Generating the translation corresponding to one character -/
namespace Sharp.Uniform.Zed.Panel
open OAI.PowerSaving RAM Ty Bench
open Finset

open Sharp.Abel (Tone)
open Sharp.Abel.RowBatch (Plane)
open Sharp.Abel.Switch (pair pol)

noncomputable section
set_option maxHeartbeats 360000
open Sharp.Abel.Slide (spectrum)
variable {m : ℕ} {X : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] (T : Tone X)
    {a : Finset (Fin m)}

theorem scalar_shift (z x y : X) :
    (spectrum T).scalar (fun u => T.χ u z) x y = if x - z = y then 1 else 0 := by
  rw [Abel.Spectrum.scalar_apply]
  change (∑ i, (Fintype.card X:ℂ)⁻¹ * T.χ (-x) i * T.χ i z * T.χ i y) = _
  have eq (i : X) : (Fintype.card X:ℂ)⁻¹ * T.χ (-x) i * T.χ i z * T.χ i y =
      (Fintype.card X:ℂ)⁻¹ * T.χ (-x+(z+y)) i := by
    rw [T.add,T.add,T.swap z,T.swap y]; ring
  simp_rw [eq]
  rw [←mul_sum,T.orth]
  have e : -x+(z+y) = 0 ↔ x-z = y := by
    rw [neg_add_eq_zero,add_comm z]
    exact (sub_eq_iff_eq_add).symm
  simp [e,mul_ite]

def spike {Y : Type} [Zero Y] (l : Fin m) (z : Y) : Fin m → Y :=
  fun u => if u = l then z else 0

theorem site_chi (l : Fin m) (z : X) (v : Fin m → X) :
    (T.power (Fin m)).χ v (spike l z) = T.χ (v l) z := by
  rw [Tone.power_χ,prod_eq_single_of_mem l (mem_univ _)]
  · simp [spike]
  intro j _ ne
  rw [spike,ite_eq_right ne,T.swap,T.zero]

theorem left_chi (l : Fin m) (u : Bool) (z : X) (ξ : Plane m X) :
    ((pair T).power (Fin m)).χ ξ (spike l (pol u z,0)) =
      T.χ ((mark T l u).x ξ) z := by
  rw [site_chi]
  change T.χ (ξ l).1 (pol u z) * T.χ (ξ l).2 0 = T.χ (pol u (ξ l).1) z
  rw [Abel.Switch.pol_move,T.swap (ξ l).2,T.zero,mul_one]

theorem right_chi (l : Fin m) (u : Bool) (z : X) (ξ : Plane m X) :
    ((pair T).power (Fin m)).χ ξ (spike l (0,z)) =
      T.χ ((mark T l u).y ξ) z := by
  rw [site_chi]
  change T.χ (ξ l).1 0 * T.χ (ξ l).2 z = T.χ (ξ l).2 z
  rw [T.swap (ξ l).1,T.zero,one_mul]
section
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {m : ι → ℕ} {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] {x : Space b X} {T : ∀ i, Tone (X i)} {h : b.PolyWord m}

theorem translation (g : GroupOps x) {u : ∀ i, X i}
    (v : b.PolyWord fun i => x.rank i (u i)) :
    Carrier x (fun i => spectrum (T i)) (fun i a => (T i).χ a (u i)) := by
  refine ⟨fun i a => a-u i,?_,fun i a d => scalar_shift _ _ _ _⟩
  constructor
  intro κ c f e a k
  exact (g.via e).sub k (draw e v)
omit [(i : ι) → Fintype (X i)] [(i : ι) → DecidableEq (X i)] in
theorem spike_word (g : GroupOps x) {u : ∀ i, X i} {l : ∀ i, Fin (m i)}
    {cap : Small b.size fun i => x.n i ^ m i}
    (v : b.PolyWord fun i => x.rank i (u i))
    (r : b.PolyWord fun i => (l i).val) :
    b.PolyWord fun i => ((Space.fin h).arr x cap).rank i (spike (l i) (u i)) := by
  let y := Space.fin h
  apply Space.write
  refine (iteN (Space.eq (x:=y.via y.base) (u:=Sigma.snd) (u':=fun i => l i.1)
    y.token (draw y.base r)) (draw y.base v) (draw y.base g.zero)).congr ?_
  intro i
  simp [spike,apply_ite (x.rank i.1)]
omit [(i : ι) → Fintype (X i)] [(i : ι) → DecidableEq (X i)] in
theorem pol_word (g : GroupOps x) {u : ∀ i, X i} {a : ι → Bool} (p : Color b a)
    (v : b.PolyWord fun i => x.rank i (u i)) :
    b.PolyWord fun i => x.rank i (pol (a i) (u i)) := by
  refine (iteN (p.read true) (g.neg v) v).congr ?_
  intro i
  simp [pol,apply_ite (x.rank i)]
end
end
end Sharp.Uniform.Zed.Panel

/-! # Uniform programs for the selected slot and for padding -/
namespace Sharp.Uniform.Zed.Panel
open OAI.PowerSaving RAM Ty Bench
open Finset

open Sharp.Abel (Tone)
open Sharp.Abel.RowBatch (Assignment chart)
open Sharp.Abel.Switch (pair pol)

noncomputable section
set_option maxHeartbeats 360000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {m : ι → ℕ} {X J C : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] [∀ i, Fintype (J i)] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    {x : Space b X} {j : Space b J} {z : Space b C} {T : ∀ i, Tone (X i)} {h : b.PolyWord m}

abbrev plane (h : b.PolyWord m) (x : Space b X)
    (cap : Small b.size (fun i => (x.n i * x.n i)^m i)) :=
  (Space.fin h).arr (x.prod x) cap
variable {cap : Small b.size (fun i => (x.n i * x.n i)^m i)}

theorem mark_trace (g : GroupOps x) {l : ∀ i, Fin (m i)} {a : ι → Bool}
    (r : b.PolyWord fun i => (l i).val) (p : Color b a) :
    Trace (plane h x cap) x (S:=fun i => chart (T i) (m i)) (G:=T)
      (fun i => mark (T i) (l i) (a i)) := by
  have f := (g.prod g).power (Space.fin h) cap
  constructor <;> constructor <;> intro κ c t e z w
  · have u := g.via e
    have v := Space.pair (x:=x.via e) (y:=x.via e) (u:=fun j => pol (a (t j)) (z j)) (v:=fun _ => 0)
      (pol_word u (p.via e) w) u.zero
    have r' := spike_word (h:=draw e h) (cap:=(cap.reindex _).trans e.size)
      (l:=fun j => l (t j)) (u.prod u) v (draw e r)
    exact (translation (T:=fun j => (pair (T (t j))).power (Fin (m (t j))))
      (f.via e) r').congr fun _ _ => left_chi ..
  · have u := g.via e
    have v := Space.pair (x:=x.via e) (y:=x.via e) (u:=fun _ => 0) (v:=z) u.zero w
    have r' := spike_word (h:=draw e h) (cap:=(cap.reindex _).trans e.size)
      (l:=fun j => l (t j)) (u.prod u) v (draw e r)
    exact (translation (T:=fun j => (pair (T (t j))).power (Fin (m (t j))))
      (f.via e) r').congr fun j _ => right_chi _ _ (a (t j)) _ _
variable {A : ∀ i, Finset (Fin (m i))} (M : Mask (Space.fin h) A)

abbrev words (small : Small b.size fun i => 2^M.points.n i) :=
  M.points.arr (Space.fixed Bool) small

theorem place_trace (g : GroupOps x) {s : ∀ i, Assignment (A i)}
    {small : Small b.size fun i => 2^M.points.n i}
    (v : b.PolyWord fun i => (words M small).rank i (s i))
    {u : ι → ℕ} (p : b.PolyWord u) :
    Trace (plane h x cap) x (S:=fun i => chart (T i) (m i)) (G:=T)
      (fun i => place (T i) (M.points.id i) (s i) (u i)) := by
  let D i := u i < M.points.n i
  apply Trace.cases (Decides.lt p M.points.size)
  · let e := restricted b D
    let y (i : Subtype D) : Fin (M.points.n i.val) := ⟨u i.val,i.property⟩
    let a (i : Subtype D) := (M.points.id i.val).symm (y i)
    have ha := Space.decode (s:=M.points.via e) (u:=y) (draw e p)
    have r := (Pred.forget M).get e a ha
    have z := Space.read (x:=M.points.via e) (y:=Space.fixed Bool)
      (cap:=(small.reindex _).trans e.size) (u:=a) (v:=fun i => s i.val) (draw e v) ha
    refine (mark_trace (h:=draw e h) (T:=fun i => T i.val)
      (cap:=(cap.reindex _).trans e.size) (g.via e) (l:=fun i => (a i).val) r
      (Color.ofFixed (u:=fun i => s i.val (a i)) z)).congr ?_
    intro i
    rw [place,dite_eq_left i.property]
  · refine Trace.blank.congr fun i => ?_
    rw [place,dite_eq_right i.property]
end
end Sharp.Uniform.Zed.Panel

/-! # Deriving a sparse one-entry control from a mask and its private bits -/
namespace Sharp.Uniform.Zed.Panel
open OAI.PowerSaving RAM Ty Bench
open Finset

open Sharp.Abel.RowBatch (Assignment Bits label which)

noncomputable section
set_option maxHeartbeats 360000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {m : ι → ℕ} {X J C : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] [∀ i, Fintype (J i)] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    {x : Space b X} {j : Space b J} {z : Space b C} {h : b.PolyWord m}

abbrev flags (h : b.PolyWord m) (big : Small b.size fun i => 2^m i) :=
  (Space.fin h).arr (Space.fixed Bool) big
variable {A : ∀ i, Finset (Fin (m i))} (M : Mask (Space.fin h) A)
    {s : ∀ i, Assignment (A i)}
    {small : Small b.size fun i => 2^M.points.n i}
    (v : b.PolyWord fun i => (words M small).rank i (s i))

include v in
theorem which_color {u : ∀ i, Fin (m i)} (r : b.PolyWord fun i => (u i).val) :
    Color b (fun i => which (s i) (u i)) := by
  let D i := u i ∈ A i
  apply Color.ofFixed
  apply casesN (M.mem (u:=u) r)
  · let e := restricted b D
    let t (i : Subtype D) : (A i.val : Type) := ⟨u i.val,i.property⟩
    have a := Pred.lift (M.via e) (u:=t) (draw e r)
    refine (Space.read (x:=M.points.via e) (y:=Space.fixed Bool)
      (cap:=(small.reindex _).trans e.size) (u:=t) (v:=fun i => s i.val) (draw e v) a).congr ?_
    intro i
    rw [which,dite_eq_left i.property]
    rfl
  · refine (WordIn.wc ((Fintype.equivFin Bool) false).val).congr ?_
    intro i
    rw [which,dite_eq_right i.property]
    rfl

def gate (e p l r : Bool) : ℂ :=
  (if e then Abel.RowBatch.select p else 1 : Abel.Sq Bool) l r

theorem gate_bound (e p l r : Bool) : Trit (gate e p l r) := by
  cases e <;> simp [gate,Abel.RowBatch.select,Matrix.one_apply] <;>
    split <;> simp [Trit]

theorem gate_eval {m : ℕ} {A : Finset (Fin m)} (s : Assignment A) (u v : Bits m) :
    (∏ j, gate (decide (j ∈ A)) (which s j) (u j) (v j)) = label s u v := by
  simp [gate,label,Abel.tensor_apply]
include v in
theorem label_money {big : Small b.size fun i => 2^m i}
    {u t : ∀ i, Bits (m i)} (a : b.PolyWord fun i => (flags h big).rank i (u i))
    (d : b.PolyWord fun i => (flags h big).rank i (t i)) :
    Money b (fun i => label (s i) (u i) (t i)) := by
  let y := Space.fin h
  have read {f : ∀ i, Bits (m i)} (g : b.PolyWord fun i => (flags h big).rank i (f i)) :
      Color y.scan fun i => f i.1 i.2 :=
    Color.ofFixed (Space.read (x:=y.via y.base) (y:=Space.fixed Bool)
      (cap:=(big.reindex _).trans y.base.size) (u:=Sigma.snd) (v:=fun i => f i.1)
      (draw y.base g) y.token)
  have e := Color.bool ((M.via y.base).mem (u:=Sigma.snd) y.token)
  have p := which_color (h:=draw y.base h) (M.via y.base)
    (small:=(small.reindex _).trans y.base.size) (s:=fun i => s i.1) (draw y.base v)
    (u:=Sigma.snd) y.token
  let V (i : ι) (j : Fin (m i)) := gate (decide (j ∈ A i)) (which (s i) j) (u i j) (t i j)
  have z : Color y.scan fun j => V j.1 j.2 :=
    (e.pair (p.pair ((read a).pair (read d)))).map fun z => gate z.1 z.2.1 z.2.2.1 z.2.2.2
  exact (Money.prod (u:=V) y (z.money fun _ => gate_bound ..)
    (fun _ _ => gate_bound ..)).congr fun _ => gate_eval ..
include v in
theorem label_entry {big : Small b.size fun i => 2^m i} :
    Entry (flags h big) (flags h big) (fun i => label (s i)) := by
  constructor
  intro κ c f e u t a d
  exact label_money (h:=draw e h) (M.via e) (small:=(small.reindex _).trans e.size)
    (s:=fun k => s (f k)) (draw e v) (big:=(big.reindex _).trans e.size) (u:=u) (t:=t) a d
end
end Sharp.Uniform.Zed.Panel

/-! # Enumerating all masks with their branch labels in the setup budget -/
namespace Sharp.Uniform.Zed.Panel
open OAI.PowerSaving RAM Ty Bench
open Finset

open Sharp.Abel (Tone)
open Sharp.Abel.RowBatch (Assignment chart)

noncomputable section
set_option maxHeartbeats 360000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {m q : ι → ℕ} {X J C : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] [∀ i, Fintype (J i)] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    {x : Space b X} {j : Space b J} {z : Space b C} {T : ∀ i, Tone (X i)} {h : b.PolyWord m}

variable {A : ∀ i, J i → Finset (Fin (m i))}
  {P : Uniform.Matrices J C}
  (M : Mask ((Space.fin h).via j.base) (fun i => A i.1 i.2))
  (small : Small j.scan.size (fun i => 2^M.points.n i))

abbrev choices : Bundle j (fun i u => Assignment (A i u)) :=
  Bundle.ofScan j (words (h:=draw j.base h) M small)

theorem labels_le {L : ι → ℕ} (le : ∀ i u, (A i u).card ≤ L i)
    (few : ∀ i, j.n i ≤ 2^L i) (qle : ∀ i, L i+L i ≤ q i) (i : ι) :
    (choices M small).sig.n i ≤ 2^q i := by
  rw [←(choices M small).sig.card,Fintype.card_sigma]
  have l (u : J i) : Fintype.card (Assignment (A i u)) ≤ 2^L i := by
    simp only [Assignment,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
    exact Nat.pow_le_pow_right (by decide) (le i u)
  apply (sum_le_sum (s:=univ) (fun u _ => l u)).trans
  rw [sum_const,card_univ,smul_eq_mul,j.card]
  apply (Nat.mul_le_mul_right _ (few i)).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (qle i)
variable (p : Uniform.Lines j z P)

def orders (q : ι → ℕ) (T : ∀ i, Tone (X i)) (i : ι) :=
  ask (T i) (q i) (P i) (p.sparse i) (A i)
    (N:=fun t => M.points.n ⟨i,t⟩) (fun t => M.points.id ⟨i,t⟩)
omit [(i : ι) → Fintype (J i)] in
theorem order_lines {big : Small b.size fun i => 2^m i} :
    Lines (choices M small).sig (z.prod (flags h big)) (fun i => (orders M p q T i).P) := by
  let a := choices M small
  let u := a.sig
  have w := Bundle.fst (p:=Sigma.snd) (d:=a.via u.base) u.token
  have v := Bundle.snd (p:=Sigma.snd) (d:=a.via u.base) u.token
  let e := j.select u.base (fun i => i.2.1) w
  have first := Entry.cast (p.coeff.via e)
  have second := label_entry (h:=draw u.base h) (M.via e)
    (big:=(big.reindex _).trans u.base.size) (small:=(small.reindex _).trans e.size)
    (s:=fun i => i.2.2) v
  exact ⟨first.kron second,fun i => (orders M p q T i).sparse⟩
omit [(i : ι) → Fintype (J i)] in
theorem order_guided {cap : Small b.size (fun i => (x.n i * x.n i)^m i)}
    (g : GroupOps x) :
    Guided ((plane h x cap).via (choices M small).sig.base)
      (x.via (choices M small).sig.base)
      (q:=fun i => q i.1) (S:=fun i => chart (T i.1) (m i.1))
      (G:=fun i => T i.1) (fun i => (orders M p q T i.1).slots i.2) := by
  constructor
  intro κ c f e y k
  let a := choices M small
  let u := a.sig
  let r := e.next u.base
  have w := Bundle.fst (d:=a.via r) (p:=fun i => (f i).2) (draw e u.token)
  have v := Bundle.snd (d:=a.via r) (p:=fun i => (f i).2) (draw e u.token)
  let d := j.select r (fun i => (f i).2.1) w
  exact place_trace (h:=draw r h) (M.via d) (T:=fun i => T (f i).1)
    (cap:=(cap.reindex _).trans r.size) (g.via r) (s:=fun i => (f i).2.2)
    (small:=(small.reindex _).trans d.size) v (u:=fun i => (y i).val) k
end
end Sharp.Uniform.Zed.Panel

/-! # Private-bit input and output spaces for the final dephasing -/
namespace Sharp.Uniform.Zed.Panel
open OAI.PowerSaving RAM Ty Bench
open Sharp.Abel (Tone)
open Sharp.Abel.Switch (W)
noncomputable section
set_option maxHeartbeats 300000

abbrev switchOp {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X] (T : Tone X) : Token where
  X := Abel.Switch.Wire X
  A := W T
  square := Abel.Switch.square T

abbrev switchSheet {ι : Type} {mode : Bool} {b : Bench mode ι} {X : ι → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {m : ι → ℕ} (h : b.PolyWord m) (x : Space b X) (T : ∀ i, Tone (X i))
    (cap : Small b.size fun i => (2*(x.n i*x.n i))^m i) :
    Sheet (Space.fin h) (fun i => switchOp (T i)) :=
  ⟨(Space.fixed Bool).prod (x.prod x),cap⟩

def Peel : Prop :=
  ∀ {ι : Type} {b : Bench false ι} {D T U : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
    [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    {s : Space b D} {G : ∀ i, Tone (D i)} {t : Space b T} {y : Space b U}
    {m n R : ι → ℕ} {h : b.PolyWord m} {w : b.PolyWord n}
    {cap : Small b.size fun i => s.n i ^ n i}
    {large : Small b.size fun i => (2*(s.n i^n i * s.n i^n i))^m i},
    Basis s G →
    (∀ i, 0 < m i) → (∀ i, 0 < n i) →
    (∀ i, t.n i*2^m i ≤ y.n i) →
    Copies (switchSheet h ((Space.fin w).arr s cap)
      (fun i => (G i).power (Fin (n i))) large).page t (fun _ => 0)
      (fun i => Abel.RowBatch.power (m i) (W ((G i).power (Fin (n i))))) R →
    Fourier s G y (fun i => 2*m i*n i) (fun i => 2*(R i+4))
end
end Sharp.Uniform.Zed.Panel

/-! # Moving the private bits into the sparse control -/
namespace Sharp.Uniform.Zed.Panel
open OAI.PowerSaving RAM Ty Bench
open Finset

open Sharp.Abel (Tone)

noncomputable section
set_option maxHeartbeats 360000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {f : κ → ι} {m q : ι → ℕ}
    {X J C : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (J i)] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] {x : Space b X}
    {j : Space b J} {z : Space b C} {T : ∀ i, Tone (X i)} {h : b.PolyWord m}

variable {large : Small b.size fun i => (2*(x.n i*x.n i))^m i}
    {cap : Small b.size (fun i => (x.n i * x.n i)^m i)}
    {big : Small b.size fun i => 2^m i}

omit [(i : ι) → Fintype (C i)] [(i : ι) → DecidableEq (C i)] in
theorem split_reg :
    Func (z.prod (switchSheet h x T large).page)
      ((z.prod (flags h big)).prod (plane h x cap))
      (fun i => Abel.RowBatch.cut (C i) (X i) (m i)) := by
  let d := x.prod x
  let u : Space b (fun _ => Bool) := Space.fixed Bool
  have l := (Func.fst u d).collected (s:=Space.fin h) (large:=large) (cap:=big)
  have r := (Func.snd u d).collected (s:=Space.fin h) (large:=large) (cap:=cap)
  exact ((Func.id z).prod (l.pair r)).comp (Func.assoc z (flags h big) (plane h x cap)).inv
omit [(i : ι) → Fintype (C i)] [(i : ι) → DecidableEq (C i)] in
theorem split_count (big : Small b.size fun i => 2^m i)
    (cap : Small b.size (fun i => (x.n i * x.n i)^m i))
    (T : ∀ i, Tone (X i)) (large : Small b.size fun i => (2*(x.n i*x.n i))^m i)
    (z : Space b C) (i : ι) :
    (z.prod (flags h big)).n i * (plane h x cap).n i =
      z.n i * (switchSheet h x T large).page.n i := by
  change z.n i * 2^m i * (x.n i*x.n i)^m i = z.n i * (2*(x.n i*x.n i))^m i
  rw [mul_pow 2,mul_assoc]
variable {U : ι → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    {y : Space b U} {d R : ι → ℕ}
    {A : ∀ i, J i → Finset (Fin (m i))}
    {P : Uniform.Matrices J C}
    (M : Mask ((Space.fin h).via j.base) (fun i => A i.1 i.2))
    (p : Uniform.Lines j z P)

theorem order_run (few : ∀ i u, (A i u).card ≤ q i)
    (paid : Copies ((z.prod (flags h big)).prod (plane h x cap)) y d
      (fun i => (orders M p q T i).target) R) :
    Copies (z.prod (switchSheet h x T large).page) y d
      (flatSum P A (fun i => switchOp (T i))) R := by
  have f := split_reg (z:=z) (h:=h) (x:=x) (T:=T) (large:=large) (cap:=cap) (big:=big)
  refine (paid.perm (E:=fun i => Abel.RowBatch.cut (C i) (X i) (m i)) f).congr ?_
  intro i
  exact ask_target (q:=q i) (T:=T i) (P:=P i) (sp:=p.sparse i) (A:=A i)
    (N:=fun u => M.points.n ⟨i,u⟩) (e:=fun u => M.points.id ⟨i,u⟩)
    (fun u => (M.count ⟨i,u⟩).le.trans (few i u))
omit [(i : ι) → Fintype (J i)] in
theorem mask_small (big : Small b.size fun i => 2^m i) :
    Small j.scan.size (fun i => 2^M.points.n i) := by
  refine (big.reindex Sigma.fst).mono fun i => Nat.pow_le_pow_right (by decide) ?_
  rw [M.count]
  exact (card_le_univ _).trans (Fintype.card_fin _).le
end
end Sharp.Uniform.Zed.Panel
