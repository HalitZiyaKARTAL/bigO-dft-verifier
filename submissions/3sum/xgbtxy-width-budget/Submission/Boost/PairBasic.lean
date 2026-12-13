/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Pair

noncomputable section
open scoped Classical
open Finset ThreeSum.TernaryPairedPotential
namespace Boost

variable {n d j p l m : ℕ} {D : Domain}

def Trial.Bounded (T : Trial n d) (g : ℕ) : Prop :=
  (∀ a ∈ T.Ls, ∀ i, (T.L a i).natAbs ≤ g) ∧ (∀ b ∈ T.Rs, ∀ i, (T.R b i).natAbs ≤ g)

def Trial.Tags (T : Trial n d) : Prop :=
  ∃ i j, (∀ a ∈ T.Ls, T.L a i = 1 ∧ T.L a j = 0) ∧
    (∀ b ∈ T.Rs, T.R b i = 0 ∧ T.R b j = 1)

def Trial.Modes (T : Trial n d) (p : ℕ) : Prop :=
  ∀ a ∈ T.Ls, ∀ b ∈ T.Rs, ∀ a' ∈ T.Ls, ∀ b' ∈ T.Rs,
    (∀ i, (T.L a i : ZMod p) + T.R b i = (T.L a' i : ZMod p) + T.R b' i) →
      T.l a + T.r b = T.l a' + T.r b'

theorem hash_add (G : Rows p j d) (v w : Fin d → ℤ) :
    hash G (v+w) = hash G v + hash G w := by
  ext i
  simp [hash, mul_add, sum_add_distrib]

theorem hash_step_init (G : Rows p j d) (row : Fin d → ZMod p) (v : Fin d → ℤ)
    (i : Fin j) : hash (step G row) v i.castSucc = hash G v i := by
  simp [hash, step]

theorem hash_step_last (G : Rows p j d) (row : Fin d → ZMod p) (v : Fin d → ℤ) :
    hash (step G row) v (Fin.last j) = ∑ k, row k * (v k : ZMod p) := by
  simp [hash, step]

theorem mem_clashes {G : Rows p j d} {S : Finset (Fin n)} {V : Fin n → Fin d → ℤ}
    {ab : Fin n × Fin n} : ab ∈ clashes G S V ↔
    (ab.1 ∈ S ∧ ab.2 ∈ S) ∧ V ab.1 ≠ V ab.2 ∧ hash G (V ab.1) = hash G (V ab.2) := by
  simp only [clashes, mem_filter, mem_product]

theorem clean_eq_of_hash_eq {G : Rows p j d} {S : Finset (Fin n)} {V : Fin n → Fin d → ℤ}
    {a b : Fin n} (ha : a ∈ S \ (clashes G S V).image Prod.fst)
    (hb : b ∈ S \ (clashes G S V).image Prod.fst)
    (he : hash G (V a) = hash G (V b)) : V a = V b := by
  obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
  by_contra h
  exact hn (mem_image.mpr ⟨(a,b), mem_clashes.mpr ⟨⟨ha,(mem_sdiff.mp hb).1⟩,h,he⟩, rfl⟩)

theorem removed_le_collisions (T : Trial n d) (G : Rows p j d) :
    ((clashes G T.Ls T.L).image Prod.fst).card +
      ((clashes G T.Rs T.R).image Prod.fst).card ≤ collisions T G :=
  Nat.add_le_add card_image_le card_image_le

theorem collisions_initial (T : Trial n d) (G : Rows p j d) : collisions T G ≤ 2*n^2 := by
  have h (S : Finset (Fin n)) (V : Fin n → Fin d → ℤ) : (clashes G S V).card ≤ n^2 := by
    simpa [sq] using card_le_univ (clashes G S V)
  rw [two_mul]
  exact Nat.add_le_add (h _ _) (h _ _)

variable {C : Cover l D} {T : Trial n d} {G : Rows C.p j d} {q : Request C n j}

theorem mem_requests : q ∈ requests C T G ↔ q.2.1 ∈ T.Us ∧ ∀ i,
    q.2.2 i ∈ C.allowed (q.1 i) ∧ C.target (q.1 i) (q.2.2 i) = hash G (T.U q.2.1) i := by
  simp only [requests,mem_filter,mem_univ,true_and]

theorem mem_records {r : Record D n j} : r ∈ records C T G q ↔
    r.1 ∈ T.Ls ∧ r.2.1 ∈ T.Rs ∧ ∀ i,
    r.2.2.1 i ∈ D.src ∧ r.2.2.2 i ∈ D.src ∧ D.add (r.2.2.1 i) (r.2.2.2 i) (q.2.2 i) ∧
    C.left (q.1 i) (r.2.2.1 i) = hash G (T.L r.1) i ∧
    C.right (q.1 i) (r.2.2.2 i) = hash G (T.R r.2.1) i := by
  simp only [records,mem_filter,mem_univ,true_and]

theorem clean_requests (C : Cover l D) (T : Trial n d) (G : Rows C.p j d) :
    requests C (clean T G) G = requests C T G := rfl

theorem clean_records (C : Cover l D) (T : Trial n d) (G : Rows C.p j d)
    (q : Request C n j) : records C (clean T G) G q ⊆ records C T G q := by
  intro r hr
  obtain ⟨ha,hb,he⟩ := mem_records.mp hr
  exact mem_records.mpr ⟨(mem_sdiff.mp ha).1,(mem_sdiff.mp hb).1,he⟩

theorem record_hash_sum {r : Record D n j} (hq : q ∈ requests C T G)
    (hr : r ∈ records C T G q) :
    hash G (T.L r.1) + hash G (T.R r.2.1) = hash G (T.U q.2.1) := by
  funext i
  obtain ⟨_,_,ha,hl,hr⟩ := (mem_records.mp hr).2.2 i
  rw [Pi.add_apply, ← hl, ← hr, C.hom _ _ _ _ ha]
  exact ((mem_requests.mp hq).2 i).2

theorem solution_covered (C : Cover l D) (T : Trial n d) (G : Rows C.p j d)
    {a b c : Fin n} (ha : a ∈ T.Ls) (hb : b ∈ T.Rs) (hc : c ∈ T.Us)
    (he : T.L a + T.R b = T.U c) : ∃ q ∈ requests C T G, q.2.1 = c ∧
      ∃ r ∈ records C T G q, r.1 = a ∧ r.2.1 = b := by
  have hs (i : Fin j) : ∃ μ, ∃ x y z, x ∈ D.src ∧ y ∈ D.src ∧ z ∈ C.allowed μ ∧
      D.add x y z ∧ C.left μ x = hash G (T.L a) i ∧ C.right μ y = hash G (T.R b) i := by
    obtain ⟨μ,x,hx,y,hy,z,hz,hd,hl,hr⟩ := C.full (hash G (T.L a) i) (hash G (T.R b) i)
    exact ⟨μ,x,y,z,hx,hy,hz,hd,hl,hr⟩
  choose μ x y z h using hs
  refine ⟨(μ,c,z),mem_requests.mpr ⟨hc,?_⟩,rfl,(a,b,x,y),mem_records.mpr ⟨ha,hb,?_⟩,rfl,rfl⟩
  · intro i
    obtain ⟨_,_,hz,hd,hl,hr⟩ := h i
    refine ⟨hz,?_⟩
    change C.target (μ i) (z i) = hash G (T.U c) i
    rw [← he,hash_add,Pi.add_apply,← hl,← hr,C.hom _ _ _ _ hd]
  · intro i
    obtain ⟨hx,hy,_,hd,hl,hr⟩ := h i
    exact ⟨hx,hy,hd,hl,hr⟩

end Boost
