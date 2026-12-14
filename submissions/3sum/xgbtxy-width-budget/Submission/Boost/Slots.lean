/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Routing

noncomputable section
open scoped Classical
open Finset
namespace Boost
namespace Slots

abbrev Digit (l : ℕ) := Fin (2^(819548*l))

def decode (l n j : ℕ) : Fin (capacity l n j) ≃ Fin n × (Fin j → Digit l) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _)
    ((finCongr (show (2^(819548*l))^j = Fintype.card (Digit l)^j by simp [Digit])).trans
      (Radix.all j)))

variable {l : ℕ} {D : Domain} (C : Cover l D)

include C in
theorem nonempty : D.tgt.Nonempty := by
  obtain ⟨μ, _, _, _, _, z, hz, _⟩ := C.full 0 0
  exact ⟨z, C.sub μ hz⟩

def fiber (μ : Fin C.maps) (v : ZMod C.p) : Finset D.W :=
  (C.allowed μ).filter (fun z => C.target μ z = v)

def pick (s : Finset D.W) (u : Digit l) : D.W :=
  if h : u.val < s.card then (s.equivFin.symm ⟨u.val,h⟩).val else (nonempty C).choose

theorem pick_mem {s : Finset D.W} {u : Digit l} (hu : u.val < s.card) : pick C s u ∈ s := by
  rw [pick, dif_pos hu]
  exact (s.equivFin.symm _).property

theorem pick_inj {s : Finset D.W} {u v : Digit l} (hu : u.val < s.card) (hv : v.val < s.card)
    (he : pick C s u = pick C s v) : u = v := by
  rw [pick, dif_pos hu, pick, dif_pos hv] at he
  exact Fin.ext (congrArg (@Fin.val s.card) (s.equivFin.symm.injective (Subtype.ext he)))

theorem pick_surj {s : Finset D.W} (hs : s.card ≤ 2^(819548*l)) {z : D.W} (hz : z ∈ s) :
    ∃ u : Digit l, u.val < s.card ∧ pick C s u = z := by
  let k := s.equivFin ⟨z,hz⟩
  refine ⟨k.castLE hs, k.isLt, ?_⟩
  rw [pick, dif_pos (show (k.castLE hs).val < s.card from k.isLt)]
  exact congrArg Subtype.val (s.equivFin.symm_apply_apply ⟨z,hz⟩)

theorem pick_tgt (μ : Fin C.maps) (v : ZMod C.p) (u : Digit l) :
    pick C (fiber C μ v) u ∈ D.tgt := by
  by_cases hu : u.val < (fiber C μ v).card
  · exact C.sub μ (mem_filter.mp (pick_mem C hu)).1
  · rw [pick, dif_neg hu]
    exact (nonempty C).choose_spec

abbrev Index (C : Cover l D) (n j : ℕ) := Sequence C j × Fin n × (Fin j → Digit l)

section Enumerate
variable {n d j : ℕ} (T : Trial n d) (G : Rows C.p j d)

def cell (w : Index C n j) (i : Fin j) := fiber C (w.1 i) (hash G (T.U w.2.1) i)

def req (w : Index C n j) : Request C n j :=
  (w.1, w.2.1, fun i => pick C (cell C T G w i) (w.2.2 i))

def valid (w : Index C n j) : Prop :=
  w.2.1 ∈ T.Us ∧ ∀ i, (w.2.2 i).val < (cell C T G w i).card

theorem mem {w : Index C n j} (h : valid C T G w) : req C T G w ∈ requests C T G :=
  mem_requests.mpr ⟨h.1, fun i => mem_filter.mp (pick_mem C (h.2 i))⟩

theorem inj {w x : Index C n j} (hw : valid C T G w) (hx : valid C T G x)
    (he : req C T G w = req C T G x) : w = x := by
  rcases w with ⟨μ,c,u⟩
  rcases x with ⟨ν,b,v⟩
  obtain ⟨rfl,he⟩ := Prod.mk.inj he
  obtain ⟨rfl,he⟩ := Prod.mk.inj he
  have huv : u = v := funext fun i => pick_inj C (hw.2 i) (hx.2 i) (congrFun he i)
  rw [huv]

theorem surj {q : Request C n j} (hq : q ∈ requests C T G) :
    ∃ w, valid C T G w ∧ req C T G w = q := by
  obtain ⟨hc,hz⟩ := mem_requests.mp hq
  have h (i : Fin j) := pick_surj C (C.fibers (q.1 i) (hash G (T.U q.2.1) i))
    (mem_filter.mpr (hz i))
  choose u hu he using h
  exact ⟨(q.1,q.2.1,u), ⟨hc,hu⟩, Prod.ext rfl (Prod.ext rfl (funext he))⟩

def query (μ : Sequence C j) (a : Fin (capacity l n j)) : Request C n j :=
  req C T G (μ, decode l n j a)

def live (μ : Sequence C j) (a : Fin (capacity l n j)) : Prop :=
  valid C T G (μ, decode l n j a)

theorem total (f : Request C n j → ℤ) :
    (∑ μ : Sequence C j, ∑ a, if live C T G μ a then f (query C T G μ a) else 0) =
      ∑ b ∈ requests C T G, f b := by
  let cost (w : Index C n j) := if valid C T G w then f (req C T G w) else 0
  trans ∑ w, cost w
  · rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun μ _ => (decode l n j).sum_comp (fun x => cost (μ,x))
  · unfold cost
    rw [← sum_filter]
    refine sum_bij (fun w _ => req C T G w) (fun _ hw => mem C T G (mem_filter.mp hw).2)
      (fun _ hw _ hx => inj C T G (mem_filter.mp hw).2 (mem_filter.mp hx).2) ?_ (fun _ _ => rfl)
    intro q hq
    obtain ⟨w,hw,he⟩ := surj C T G hq
    exact ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩, he⟩

end Enumerate

variable {I : Type} {n d j : I → ℕ} {e : I → Val}

theorem forall_fast (sj : Short n j) (fj : FastN n e j) (P : ∀ i, Fin (j i) → Prop)
    (body : FastP (n ∘ Sigma.fst) (ext e j) (fun z => P z.1 z.2)) :
    FastP n e (fun i => ∀ k, P i k) := by
  let hit (i : I) (k : Fin (j i)) : ℤ := if P i k then 1 else 0
  let count (i : I) := ∑ k, hit i k
  have fc : FastZ n e count := (Can.sum sj.poly fj hit body).fast sj.slow
  have eqn (i : I) : count i = ((univ.filter (P i)).card : ℤ) := by simp [count, hit]
  have pc : Poly n (fun i => (count i).natAbs) := by
    apply sj.poly.mono
    intro i
    rw [eqn, Int.natAbs_natCast]
    simpa using card_le_univ (univ.filter (P i))
  have iff (i : I) : count i = (j i : ℤ) ↔ ∀ k, P i k := by
    rw [eqn, Int.ofNat_inj]
    simpa using (card_filter_eq_iff (s := univ) (p := P i))
  simpa only [iff] using fc.eq fj.cast pc sj.poly

theorem digit_fast {A : Type} [Fintype A] {x : ∀ i, Fin (j i) → A}
    (sj : Short n j) (fx : FastV n e x) :
    FastF (n ∘ Sigma.fst) (ext e j) (fun z => x z.1 z.2) :=
  FastV.get (v := fun z : Idx j => x z.1) (Fast.extend fx j)
    (fun z => z.2) FastN.idx (sj.poly.comp Sigma.fst)

theorem decode_fast (sj : Short n j) (fj : FastN n e j)
    (a : ∀ i, Fin (capacity l (n i) (j i))) (fa : FastN n e (fun i => (a i).val)) :
    FastN n e (fun i => (decode l (n i) (j i) (a i)).1.val) ∧
    FastV n e (fun i => (decode l (n i) (j i) (a i)).2) := by
  have pp := sj.pow (2^(819548*l))
  have fp := (FastN.const (2^(819548*l))).pow fj sj.slow
  have pa : Poly n (fun i => (a i).val) := ((Poly.self n).mul pp).mono fun i => (a i).isLt.le
  let k (i : I) : Fin (Fintype.card (Digit l)^j i) :=
    (finCongr (show (2^(819548*l))^(j i) = Fintype.card (Digit l)^j i by simp [Digit]))
      (a i).modNat
  exact ⟨fa.div fp pa pp, Radix.all_fast sj fj (k := k) (fa.mod fp pa pp)⟩

theorem fast (T : ∀ i, Trial (n i) (d i)) (G : ∀ i, Rows C.p (j i) (d i))
    [NeZero C.p] (μ : ∀ i, Sequence C (j i)) (a : ∀ i, Fin (capacity l (n i) (j i)))
    (ht : Ready n d e T) (hg : MatrixOK n d e j G) (fμ : FastV n e μ)
    (fa : FastN n e (fun i => (a i).val)) :
    FastV n e (fun i => (query C (T i) (G i) (μ i) (a i)).2.2) ∧
    FastN n e (fun i => (query C (T i) (G i) (μ i) (a i)).2.1.val) ∧
    FastP n e (fun i => live C (T i) (G i) (μ i) (a i)) := by
  obtain ⟨fc,fu⟩ := decode_fast hg.short hg.len a fa
  let w (i : I) : Index C (n i) (j i) := (μ i, decode l (n i) (j i) (a i))
  let addr (i : I) : Idx n := ⟨i,(w i).2.1⟩
  have fe : Fast n e (ext e n ∘ addr) := Fast.pair .id fc
  have fm : FastP n e (fun i => (w i).2.1 ∈ (T i).Us) :=
    Fast.comp fe (Fast.pull ht.target.mask addr)
  have fh : FastV n e (fun i => hash (G i) ((T i).U (w i).2.1)) :=
    Fast.comp fe (Fast.pull (ht.target.hash_fast ht.short ht.width hg) addr)
  have ff := (digit_fast hg.short fμ).zip (digit_fast hg.short fh) (fiber C)
  have fd := ff.zip (digit_fast hg.short fu) Prod.mk
  refine ⟨FastV.tab hg.len hg.short.slow _ (fd.map fun x => pick C x.1 x.2), fc, fm.and ?_⟩
  exact forall_fast hg.short hg.len
    (fun i k => ((w i).2.2 k).val < (cell C (T i) (G i) (w i) k).card)
    (fd.test fun x => x.2.val < x.1.card)

end Slots

theorem route_exists {l : ℕ} {D : Domain} (C : Cover l D) : Nonempty (Route C) := by
  refine ⟨{ q := Slots.query C, live := Slots.live C, seq := ?_, tgt := ?_, mem := ?_,
            total := Slots.total C, fast := Slots.fast C }⟩
  · intros; rfl
  · intro n d j T G μ a i
    exact Slots.pick_tgt C _ _ _
  · intro n d j T G μ a h
    exact Slots.mem C T G h

end Boost

#print axioms Boost.route_exists
