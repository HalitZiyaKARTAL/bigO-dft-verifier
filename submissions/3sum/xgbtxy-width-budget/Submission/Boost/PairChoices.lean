/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.PairBundles

noncomputable section
open scoped Classical
open Finset
namespace Boost.Paired

variable {n d j l m : ℕ} {D : Domain}

abbrev Extension (C : Cover l D) (m : ℕ) := Fin C.maps × D.W × (Fin m → D.W × D.W)

def splits (D : Domain) (z : D.W) : Finset (D.W × D.W) :=
  (D.src ×ˢ D.src).filter fun xy => D.add xy.1 xy.2 z

def extensions (C : Cover l D) (m : ℕ) : Finset (Extension C m) :=
  univ.filter fun c => c.2.1 ∈ C.allowed c.1 ∧ ∀ i, c.2.2 i ∈ splits D c.2.1

theorem extensions_card (C : Cover l D) (m : ℕ) :
    (extensions C m).card ≤ C.maps*2^(2194680*l)*2^(555584*l*m) := by
  let E := Σ μ : Fin C.maps, Σ z : C.allowed μ, Fin m → ↥(splits D z.val)
  let f : E → Extension C m := fun e => (e.1,e.2.1.val,fun i => (e.2.2 i).val)
  have hs : extensions C m ⊆ univ.image f := by
    rintro ⟨μ,z,x⟩ h
    obtain ⟨hz,hx⟩ := (mem_filter.mp h).2
    exact mem_image.mpr ⟨⟨μ,⟨z,hz⟩,fun i => ⟨x i,hx i⟩⟩,mem_univ _,rfl⟩
  apply ((card_le_card hs).trans card_image_le).trans
  rw [card_univ]
  dsimp only [E]
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Fin C.maps, 2^(2194680*l)*2^(555584*l*m) := by
      apply sum_le_sum
      intro μ _
      rw [Fintype.card_sigma]
      calc
        _ ≤ ∑ _ : C.allowed μ, 2^(555584*l*m) := by
          apply sum_le_sum
          intro z _
          rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,pow_mul]
          exact Nat.pow_le_pow_left (C.splits z.val (C.sub μ z.property)) m
        _ ≤ _ := by
          rw [sum_const,card_univ,Fintype.card_coe,smul_eq_mul]
          exact Nat.mul_le_mul_right _ (C.total μ)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_assoc C.maps]

variable {C : Cover l D}

def cut (b : Bundle C n (j+1) m) : Bundle C n j m × Extension C m :=
  (((Fin.init b.1.1,b.1.2.1,Fin.init b.1.2.2),
    fun i => ((b.2 i).1,(b.2 i).2.1,Fin.init (b.2 i).2.2.1,Fin.init (b.2 i).2.2.2)),
    b.1.1 (Fin.last j),b.1.2.2 (Fin.last j),
    fun i => ((b.2 i).2.2.1 (Fin.last j),(b.2 i).2.2.2 (Fin.last j)))

def join (bc : Bundle C n j m × Extension C m) : Bundle C n (j+1) m :=
  ((Fin.snoc bc.1.1.1 bc.2.1,bc.1.1.2.1,Fin.snoc bc.1.1.2.2 bc.2.2.1),
    fun i => ((bc.1.2 i).1,(bc.1.2 i).2.1,
      Fin.snoc (bc.1.2 i).2.2.1 (bc.2.2.2 i).1,Fin.snoc (bc.1.2 i).2.2.2 (bc.2.2.2 i).2))

theorem cut_injective : Function.Injective (cut (C := C) (n := n) (j := j) (m := m)) := by
  apply Function.LeftInverse.injective (g := join)
  intro b
  simp only [join,cut,Fin.snoc_init_self]

def residues (c : Extension C m) : (Fin m ⊕ Fin m) → ZMod C.p :=
  Sum.elim (fun i => C.left c.1 (c.2.2 i).1) (fun i => C.right c.1 (c.2.2 i).2)

theorem cut_mem {T : Trial n d} {G : Rows C.p j d} {row : Fin d → ZMod C.p}
    {b : Bundle C n (j+1) m} (h : b ∈ bundles C T (step G row) m) :
    cut b ∈ bundles C T G m ×ˢ extensions C m ∧
    ∀ s, ∑ k, row k * (endpoints T (cut b).1.2 s k : ZMod C.p) = residues (cut b).2 s := by
  obtain ⟨hq,hr⟩ := mem_bundles.mp h
  obtain ⟨hw,hz⟩ := mem_requests.mp hq
  have he (i) := mem_records.mp (hr i)
  refine ⟨mem_product.mpr ⟨mem_bundles.mpr ⟨mem_requests.mpr ⟨hw,?_⟩,?_⟩,
      mem_filter.mpr ⟨mem_univ _,(hz (Fin.last j)).1,?_⟩⟩,?_⟩
  · intro i
    refine ⟨(hz i.castSucc).1,?_⟩
    exact (hz i.castSucc).2.trans (hash_step_init G row _ i)
  · intro i
    refine mem_records.mpr ⟨(he i).1,(he i).2.1,?_⟩
    intro k
    obtain ⟨hx,hy,hd,hl,hr⟩ := (he i).2.2 k.castSucc
    exact ⟨hx,hy,hd,hl.trans (hash_step_init G row _ k),hr.trans (hash_step_init G row _ k)⟩
  · intro i
    obtain ⟨hx,hy,hd,_⟩ := (he i).2.2 (Fin.last j)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hd⟩
  · intro s
    cases s with
    | inl i =>
      have hl := ((he i).2.2 (Fin.last j)).2.2.2.1
      exact (hl.trans (hash_step_last G row _)).symm
    | inr i =>
      have hr := ((he i).2.2 (Fin.last j)).2.2.2.2
      exact (hr.trans (hash_step_last G row _)).symm

end Boost.Paired
