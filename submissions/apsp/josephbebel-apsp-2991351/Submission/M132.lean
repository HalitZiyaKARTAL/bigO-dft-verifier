import Submission.M112
import Submission.M120
import Submission.M123
import Submission.M131
import Submission.M4
import Submission.M6
import Submission.M66
import Submission.M75
import Submission.M76
import Submission.M78
import Submission.M79
import Submission.M81
import Submission.M83
import Submission.M84

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): the whole body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The body: the flag scan, then (nonzero) products, zero fill, scatter, dims store; or just the
dims store. The dims store is last, so the scatter reads the original cells. -/
def h2q3m7Body2 : Stmt :=
  h2q3m7Z ;; .ite (v 17 =' k 0) (h2q3m7U ;; h2q3m7Main) (.store (v 1 +' v 2) (v 3))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem m7_cost (a b c m cat F : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (hm : 1 ≤ m) :
    40*F+60+4+(40*F+60 + (10+(20*(a*m*c)+10)+(c*(b*(a*(cat*160+20)+10+10)+10+10)+10)+10)) ≤
      400*((a*b*c)*(cat+1)+a*m*c+F+1) := by
  have e : c*(b*(a*(cat*160+20)+10+10)+10+10) = 160*(a*b*c*cat)+20*(a*b*c)+20*(b*c)+20*c := by ring
  have h1 : b*c ≤ a*b*c := by
    have : a*b*c = a*(b*c) := by ring
    rw [this]; exact Nat.le_mul_of_pos_left _ ha
  have h2 : c ≤ a*m*c := by
    have := Nat.mul_le_mul_right c (Nat.mul_le_mul ha hm); simpa using this
  have h3 : (a*b*c)*(cat+1) = a*b*c*cat + a*b*c := by ring
  omega

theorem m7_flag_zero {F : ℕ} {mem : ℕ → ℤ} {dims : Fin F → ℕ} {f : Fin F} {m dp : ℕ}
    (hseg : Seg mem dp (List.ofFn fun f => (dims f : ℤ)))
    (hfl : m = 0 ∨ ∃ g < F, g ≠ f.val ∧ mem (dp+g) = 0) : ∏ g, Function.update dims f m g = 0 := by
  rcases hfl with h | ⟨g, hg, hne, h0⟩
  · exact Finset.prod_eq_zero (Finset.mem_univ f) (by simp [h])
  · have : dims ⟨g, hg⟩ = 0 := by
      have := hseg g (by simpa using hg)
      rw [h0] at this; simp at this; exact_mod_cast this.symm
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨g, hg⟩) ?_
    rw [Function.update_of_ne (fun e => hne (by simpa using congrArg Fin.val e))]; exact this

theorem m7_meets {addr : ℕ} (hP : P[addr]? = some h2q3m7Body2) {F : ℕ} (mem : ℕ → ℤ) (live : Set ℤ)
    (dims : Fin F → ℕ) (z : (Fin F → ℕ) → ℤ) (f : Fin F) (m dp um cat a a' top : ℕ) (hS : Std lim)
    (hm : (m : ℤ) ≤ lim.word) (hseg : Seg mem dp (List.ofFn fun f => (dims f : ℤ)))
    (hdspan : oracleLightDenseSpan live dp F) (hum : H2Q3SIn live 0 top um (dims f*cat))
    (hmap : ∀ i < dims f, ∀ p < cat, mem (um+i*cat+p) < m) (hArr : H2Q3MArr dims z mem a)
    (hin : oracleLightDenseSpan live a (∏ f, dims f) ∧ a+∏ f, dims f ≤ lim.space) (htop : top ≤ a')
    (hs : a'+∏ g, Function.update dims f m g ≤ lim.space)
    (hdis : (a'+∏ g, Function.update dims f m g ≤ a ∨ a+∏ g, dims g ≤ a')) (hdpa : dp+F ≤ a')
    (hW : ∀ k ∈ h2Q3MBox (Function.update dims f m), ∑ i ∈ Finset.range (dims f),
      (h2Q3MCnt mem um cat (k f) i : ℤ)*|z (Function.update k f i)| ≤ lim.word) :
    IMeets lim P addr d [(F : ℤ),(dp : ℤ),(f.val : ℤ),(m : ℤ),(um : ℤ),(cat : ℤ),(a : ℤ),(a' : ℤ)]
      mem live (400*((∏ g, dims g)*(cat+1)+(∏ g, Function.update dims f m g)+F+1))
      (fun _ μ' r' => M7Post live mem dims z f m dp um cat a a' μ' r') := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hfF := f.2
  have hsp : dp+F ≤ lim.space := by omega
  have hdl : ∀ j < F, ((dp+j : ℕ) : ℤ) ∈ live := fun j hj => by
    have := hdspan j (by positivity) (by exact_mod_cast hj); simpa using this
  have hdm : ∀ g < F, mem (dp+g) = ((m7Dn dims g : ℕ) : ℤ) := fun g hg => by
    rw [hseg g (by simpa using hg)]; simp [m7Dn, hg]
  refine IMeets.of_body hP ?_
  unfold h2q3m7Body2
  set σ0 : State := ⟨frame [(F : ℤ),(dp : ℤ),(f.val : ℤ),(m : ℤ),(um : ℤ),(cat : ℤ),(a : ℤ),(a' : ℤ)], mem⟩
    with hσ0
  refine IEnds.thenI (40*F+60) (m7_Z (σ := σ0) (r := live) (F := F) (dp := dp) (f := f.val) (m := m) hS
    (by simp [σ0, frame]) (by simp [σ0, frame]) (by simp [σ0, frame]) (by simp [σ0, frame]) hsp hdl hfF hm)
    (by omega) ?_
  rintro σ1 r1 ⟨hloc, hm1, hr1, h17⟩
  subst hr1
  have hmem1 : σ1.mem = mem := hm1
  have hl : ∀ x, x < 8 → σ1.loc x = σ0.loc x := fun x hx => hloc x (by omega) (by omega)
  have l0 : σ1.loc 0 = F := by rw [hl 0 (by omega)]; simp [σ0, frame]
  have l1 : σ1.loc 1 = dp := by rw [hl 1 (by omega)]; simp [σ0, frame]
  have l2 : σ1.loc 2 = f.val := by rw [hl 2 (by omega)]; simp [σ0, frame]
  have l3 : σ1.loc 3 = m := by rw [hl 3 (by omega)]; simp [σ0, frame]
  have l4 : σ1.loc 4 = um := by rw [hl 4 (by omega)]; simp [σ0, frame]
  have l5 : σ1.loc 5 = cat := by rw [hl 5 (by omega)]; simp [σ0, frame]
  have l6 : σ1.loc 6 = a := by rw [hl 6 (by omega)]; simp [σ0, frame]
  have l7 : σ1.loc 7 = a' := by rw [hl 7 (by omega)]; simp [σ0, frame]
  have h17' : σ1.loc 17 = if (m = 0 ∨ ∃ g < F, g ≠ f.val ∧ mem (dp+g) = 0) then 1 else 0 := by
    rw [h17]
  have hw17 : (1 : ℤ) ≤ lim.word := by omega
  by_cases hfl : (m = 0 ∨ ∃ g < F, g ≠ f.val ∧ mem (dp+g) = 0)
  · rw [if_pos hfl] at h17'
    have hP0 := m7_flag_zero hseg hfl
    have hdf : dp+f.val < lim.space := by omega
    have hdf' : (dp : ℤ)+f.val < lim.space := by exact_mod_cast hdf
    have hdw' : (dp : ℤ)+f.val ≤ lim.word := by have := cS (dp+f.val) (by omega); push_cast at this; exact this
    have hT : ((dp : ℤ)+f.val).toNat = dp+f.val := by omega
    refine IEnds.ite (by m5s [h17', hw17]) (by m5s [h17', hw17]) (fun hc => ?_) (fun hc => ?_)
      (by simp [Cond.cost, Expr.cost]; omega)
    · exfalso; simp [Cond.Holds, Expr.val, h17'] at hc
    · refine IEnds.store (by m5s [l1, l2, hdf', hdw', hw]) (by m5s [l3, hm]) (by m5s [l1, l2, hdf', hw])
        (by m5s [hw]) (by m5s [hw]) (by simp [Cond.cost, Expr.cost]; omega) ?_
      simp only [Expr.val, Op.eval, l1, l2, l3, hT, hmem1]
      refine m7_post hseg hdpa hArr hmap (fun y hy hne => ?_) (by simp)
        (fun o ho => by rw [hP0] at ho; omega) (Set.subset_insert _ _) (fun o ho => by rw [hP0] at ho; omega)
      simp only [Function.update_apply]; rw [if_neg (by omega)]
  · rw [if_neg hfl] at h17'
    push_neg at hfl
    have hm1' : 1 ≤ m := by have := hfl.1; omega
    have hpos : ∀ g : Fin F, g ≠ f → 1 ≤ dims g := fun g hg => by
      have h1 := hfl.2 g.val g.2 (fun e => hg (Fin.ext e))
      have h2 := hdm g.val g.2
      simp only [m7Dn, g.2, dif_pos] at h2
      rw [h2] at h1
      have : dims ⟨g.val, g.2⟩ ≠ 0 := fun e => h1 (by simp [e])
      have := Nat.pos_of_ne_zero this; simp at this ⊢; omega
    have hlo := (m7_pos dims f hpos).1
    have hhi := (m7_pos dims f hpos).2
    refine IEnds.ite (by m5s [h17', hw17]) (by m5s [h17', hw17]) (fun hc => ?_) (fun hc => ?_)
      (by simp [Cond.cost, Expr.cost]; omega)
    · refine (m7_nz hS hm hseg hdspan hum hmap hArr hin htop hs hdis hdpa hW hm1' hpos hmem1
        l0 l1 l2 l3 l4 l5 l6 l7).mono ?_ (fun σ' r' h => h)
      have := m7_cost (m7Lo dims f) (dims f) (m7Hi dims f) m cat F hlo hhi hm1'
      rw [m7_prod_split dims f, m7_prod_upd dims f m]
      simp only [Cond.cost, Expr.cost]
      omega
    · exfalso; apply hc; simp [Cond.Holds, Expr.val, h17']

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The part; the constant is `400`. -/
def h2q3m7Part : H2Q3MPart 1 (fun A _ => A.kpass) (fun _ _ => True) (H2Q3MKpassSpec 400) where
  lib _ := [h2q3m7Body2]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _
    have hA : A.kpass = base := by simpa using hown 0
    have hP : P[A.kpass]? = some h2q3m7Body2 := by
      rw [hA]; simpa using hinst 0 (by simp)
    intro lim d F mem live dims z f m dp um cat a a' top hS _ hm hseg hdspan hum hmap hArr hin htop hs hdis
      hdpa hW
    exact m7_meets hP mem live dims z f m dp um cat a a' top hS hm hseg hdspan hum hmap hArr hin htop hs
      hdis hdpa hW

/-- (M7, M) -/
theorem h2Q3M_m7_kpass_done : stub_pi% @h2Q3M_m7_kpass.stmt := ⟨400, ⟨h2q3m7Part⟩⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kron` (M8): the context and the invariant of a pass
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam

noncomputable section

structure M8Ctx (lim : Limits) {F : ℕ} (mem : ℕ → ℤ) (live : Set ℤ) (din dout um cat : Fin F → ℕ)
    (x : (Fin F → ℕ) → ℤ) (dp tp a₁ a₂ V top : ℕ) : Prop where
  std : Std lim
  seg : Seg mem dp (List.ofFn fun f => (din f : ℤ))
  dsp : oracleLightDenseSpan live dp F
  desc : ∀ f : Fin F, Seg mem (tp+3*f.val) [(um f : ℤ),(cat f : ℤ),(dout f : ℤ)]
  tpin : H2Q3SIn live 0 top tp (3*F)
  umin : ∀ f, H2Q3SIn live 0 top (um f) (din f*cat f)
  map : ∀ f, ∀ i < din f, ∀ p < cat f, mem (um f+i*cat f+p) < dout f
  cnt : ∀ f j, ∀ i < din f, h2Q3MCnt mem (um f) (cat f) j i ≤ 1
  dis1 : tp+3*F ≤ dp ∨ dp+F ≤ tp
  dis2 : ∀ f, um f+din f*cat f ≤ dp ∨ dp+F ≤ um f
  arr : H2Q3MArr din x mem a₁
  vin : ∏ f, din f ≤ V
  vout : ∏ f, dout f ≤ V
  ain : H2Q3SIn live 0 (a₁+V) a₁ V
  top1 : top ≤ a₁
  sep : a₁+V ≤ a₂
  sp : a₂+V ≤ lim.space
  dpt : dp+F ≤ top
  wd : ∑ i ∈ h2Q3MBox din, |x i| ≤ lim.word

/-- After processing the units of `S`. -/
def M8I {lim : Limits} {F : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {din dout um cat : Fin F → ℕ}
    {x : (Fin F → ℕ) → ℤ} {dp tp a₁ a₂ V top : ℕ}
    (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) (S : Finset (Fin F))
    (cur oth : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
  ((cur = a₁ ∧ oth = a₂) ∨ (cur = a₂ ∧ oth = a₁)) ∧
  SameOn (fun y => (y < a₁ ∨ a₂+V ≤ y) ∧ (y < dp ∨ dp+F ≤ y)) mem μ ∧ live ⊆ r ∧
  Seg μ dp (List.ofFn fun f => (h2Q3MDims din dout S f : ℤ)) ∧
  oracleLightDenseSpan r cur ((∏ f, h2Q3MDims din dout S f : ℕ) : ℤ) ∧
  H2Q3MArr (h2Q3MDims din dout S) (h2Q3MKr din (fun f => h2Q3MCnt mem (um f) (cat f)) S x) μ cur ∧
  ∏ f, h2Q3MDims din dout S f ≤ V

theorem m8_span_mono {live r : Set ℤ} {a l l' : ℕ} (h : oracleLightDenseSpan live a l) (hr : live ⊆ r)
    (hl : l' ≤ l) : oracleLightDenseSpan r a l' :=
  fun i h1 h2 => hr (h i h1 (lt_of_lt_of_le h2 (by exact_mod_cast hl)))

section

variable {lim : Limits} {F : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {din dout um cat : Fin F → ℕ}
    {x : (Fin F → ℕ) → ℤ} {dp tp a₁ a₂ V top : ℕ}

theorem m8_init (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) :
    M8I K ∅ a₁ a₂ mem live := by
  have hd : h2Q3MDims din dout ∅ = din := by funext f; simp [h2Q3MDims]
  refine ⟨Or.inl ⟨rfl, rfl⟩, fun _ _ => rfl, subset_rfl, ?_, ?_, ?_, ?_⟩
  · rw [hd]; exact K.seg
  · rw [hd]; exact m8_span_mono K.ain.2.2 subset_rfl K.vin
  · rw [hd]; intro k hk
    rw [m8_Kr_empty din _ x hk]; exact K.arr k hk
  · rw [hd]; exact K.vin

theorem m8_um_addr (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) (f : Fin F)
    {i p : ℕ} (hi : i < din f) (hp : p < cat f) :
    (um f+i*cat f+p < a₁ ∨ a₂+V ≤ um f+i*cat f+p) ∧
      (um f+i*cat f+p < dp ∨ dp+F ≤ um f+i*cat f+p) := by
  have h1 : i*cat f+p < din f*cat f := by
    have := Nat.mul_le_mul_right (cat f) (show i+1 ≤ din f from hi)
    nlinarith
  have h2 := (K.umin f).2.1
  have h3 := K.dis2 f
  have h4 := K.top1
  refine ⟨Or.inl (by omega), ?_⟩
  rcases h3 with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem m8_cnt_eq (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) {μ : ℕ → ℤ}
    (hs : SameOn (fun y => (y < a₁ ∨ a₂+V ≤ y) ∧ (y < dp ∨ dp+F ≤ y)) mem μ) (f : Fin F)
    {i : ℕ} (hi : i < din f) (j : ℕ) :
    h2Q3MCnt μ (um f) (cat f) j i = h2Q3MCnt mem (um f) (cat f) j i := by
  unfold h2Q3MCnt
  congr 1
  refine List.filter_congr fun p hp => ?_
  have hp' := List.mem_range.mp hp
  rw [hs _ (m8_um_addr K f hi hp')]

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kron` (M8): one `kpass` call keeps the invariant
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam

noncomputable section

section

variable {lim : Limits} {F : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {din dout um cat : Fin F → ℕ}
    {x : (Fin F → ℕ) → ℤ} {dp tp a₁ a₂ V top : ℕ}

theorem m8_step_sem {c7 : ℕ} {A : H2Q3MAddr} {P : Program} {d : ℕ} (hK : H2Q3MKpassSpec c7 A P)
    (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) (hpos : ∀ f, 1 ≤ dout f)
    (hd : d+3 ≤ lim.depth)
    {S : Finset (Fin F)} {f : Fin F} (hf : f ∉ S) {cur oth : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hI : M8I K S cur oth μ r)
    (hv : ∏ g, Function.update (h2Q3MDims din dout S) f (dout f) g ≤ V) :
    IMeets lim P A.kpass (d+1) [(F : ℤ),(dp : ℤ),(f.val : ℤ),(dout f : ℤ),(um f : ℤ),(cat f : ℤ),
        (cur : ℤ),(oth : ℤ)] μ r
      (c7*((∏ g, h2Q3MDims din dout S g)*(cat f+1)+
        (∏ g, Function.update (h2Q3MDims din dout S) f (dout f) g)+F+1))
      (fun _ μ' r' => M8I K (insert f S) oth cur μ' r') := by
  obtain ⟨hco, hsame, hlr, hseg, hspan, harr, hvol⟩ := hI
  have hw := K.std.space_le
  have hdf : h2Q3MDims din dout S f = din f := by simp [h2Q3MDims, hf]
  have hsep := K.sep
  have hsp := K.sp
  have htop := K.top1
  have hvo := K.vout
  have hm : ((dout f : ℕ) : ℤ) ≤ lim.word := by
    have h1 : dout f ≤ ∏ g, dout g :=
      Finset.single_le_prod' (fun g _ => hpos g) (Finset.mem_univ f)
    exact le_trans (by exact_mod_cast (by omega : dout f ≤ lim.space)) hw
  have hb : top ≤ oth ∧ cur+V ≤ lim.space ∧ oth+V ≤ lim.space ∧ (oth+V ≤ cur ∨ cur+V ≤ oth) ∧
      a₁ ≤ oth ∧ oth ≤ a₂ := by
    rcases hco with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have key := hK lim (d+1) F μ r (h2Q3MDims din dout S)
    (h2Q3MKr din (fun g => h2Q3MCnt mem (um g) (cat g)) S x) f (dout f) dp (um f) (cat f) cur oth top
    K.std (by omega) hm hseg (m8_span_mono K.dsp hlr le_rfl)
    (by rw [hdf]; unfold H2Q3SIn; exact ⟨(K.umin f).1, (K.umin f).2.1,
      m8_span_mono (K.umin f).2.2 hlr le_rfl⟩)
    (by
      intro i hi p hp
      rw [hdf] at hi
      rw [hsame _ (m8_um_addr K f hi hp)]; exact K.map f i hi p hp)
    harr ⟨by push_cast at hspan; exact hspan, by omega⟩ hb.1 (by omega)
    (by
      rcases hb.2.2.2.1 with h | h
      · left; omega
      · right; omega)
    (by have := K.dpt; omega)
    (by
      intro k hk
      rw [hdf]
      calc ∑ i ∈ range (din f), (h2Q3MCnt μ (um f) (cat f) (k f) i : ℤ) *
            |h2Q3MKr din (fun g => h2Q3MCnt mem (um g) (cat g)) S x (Function.update k f i)|
          = ∑ i ∈ range (din f), (h2Q3MCnt mem (um f) (cat f) (k f) i : ℤ) *
            |h2Q3MKr din (fun g => h2Q3MCnt mem (um g) (cat g)) S x (Function.update k f i)| :=
            Finset.sum_congr rfl fun i hi => by
              rw [m8_cnt_eq K hsame f (Finset.mem_range.mp hi)]
        _ ≤ ∑ i ∈ h2Q3MBox din, |x i| :=
            m8_wordbd din (fun g => h2Q3MCnt mem (um g) (cat g)) K.cnt x hf k
        _ ≤ lim.word := K.wd)
  refine key.mono le_rfl ?_
  rintro _ μ' r' ⟨hsm, hrr, hsg, hsp', harr'⟩
  have hdi := m8_dims_insert din dout hf
  refine ⟨?_, fun y hy => ?_, hlr.trans hrr, ?_, ?_, ?_, ?_⟩
  · rcases hco with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  · rw [hsm y ⟨?_, hy.2⟩]; exact hsame y hy
    rcases hy.1 with h | h
    · left; omega
    · right; omega
  · rw [hdi]; exact hsg
  · rw [hdi]; exact hsp'.2.2
  · rw [hdi]
    have e : h2Q3MKr din (fun g => h2Q3MCnt mem (um g) (cat g)) (insert f S) x =
        fun k => ∑ i ∈ range (din f), (h2Q3MCnt μ (um f) (cat f) (k f) i : ℤ) *
          h2Q3MKr din (fun g => h2Q3MCnt mem (um g) (cat g)) S x (Function.update k f i) := by
      funext k
      rw [m8_Kr_step din _ x hf k]
      exact Finset.sum_congr rfl fun i hi => by
        rw [m8_cnt_eq K hsame f (Finset.mem_range.mp hi)]
    rw [e]; rw [hdf] at harr'; exact harr'
  · rw [hdi]; exact hv

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kron` (M8): the code and the cell reads
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The descriptor address `tp + 3g`. -/
def m8Tpg : Expr := v 2 +' (k 3 *' v 8)

/-- One unit by `kpass`, then swap the buffers. -/
def m8Step (pk : ℕ) : Stmt :=
  .call pk [v 0, v 1, v 8, M (m8Tpg +' k 2), M (m8Tpg +' k 0), M (m8Tpg +' k 1), v 6, v 7] 10 ;;
  .set 9 (v 6) ;; .set 6 (v 7) ;; .set 7 (v 9)

/-- The test `dims[g] < dout[g]`. -/
def m8Cond : Cond := M (v 1 +' v 8) <' M (m8Tpg +' k 2)

/-- One round of a pass: with `flip`, process the units that pass the test. -/
def m8Round (pk : ℕ) (flip : Bool) : Stmt :=
  .ite m8Cond (if flip then m8Step pk else .skip) (if flip then .skip else m8Step pk)

def m8Zero : Stmt :=
  .set 11 (k 0) ;; Stmt.for 8 (v 0) (.ite (M (m8Tpg +' k 2) =' k 0) (.set 11 (k 1)) .skip)

def h2q3m8Body (pk : ℕ) : Stmt :=
  m8Zero ;; .ite (v 11 =' k 1) (.set 0 (v 3))
    (.set 6 (v 3) ;; .set 7 (v 4) ;; Stmt.for 8 (v 0) (m8Round pk false) ;;
      Stmt.for 8 (v 0) (m8Round pk true) ;; .set 0 (v 6))

/-- The descriptor entries of unit `g`: `um`, `cat`, `dout`. -/
def m8Dsc {F : ℕ} (um cat dout : Fin F → ℕ) (g : Fin F) : ℕ → ℕ
  | 0 => um g
  | 1 => cat g
  | _ => dout g

section

variable {lim : Limits} {F : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {din dout um cat : Fin F → ℕ}
    {x : (Fin F → ℕ) → ℤ} {dp tp a₁ a₂ V top : ℕ}

theorem m8_tp_addr (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) {t : ℕ}
    (ht : t < 3*F) : (tp+t < a₁ ∨ a₂+V ≤ tp+t) ∧ (tp+t < dp ∨ dp+F ≤ tp+t) := by
  have h1 := K.tpin.2.1
  have h2 := K.top1
  refine ⟨Or.inl (by omega), ?_⟩
  rcases K.dis1 with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- The cell `tp+3g+e` as an expression. -/
theorem m8_cell (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) {μ : ℕ → ℤ} {r : Set ℤ}
    (hs : SameOn (fun y => (y < a₁ ∨ a₂+V ≤ y) ∧ (y < dp ∨ dp+F ≤ y)) mem μ) (hlr : live ⊆ r)
    {σ : State} (hm : σ.mem = μ) (l2 : σ.loc 2 = tp) {g : Fin F} (l8 : σ.loc 8 = g.val) {e : ℕ}
    (he : e < 3) :
    IPR lim σ r (M (m8Tpg +' k e)) ((m8Dsc um cat dout g e : ℕ) : ℤ) := by
  have hw := K.std.const_le
  have hsw := K.std.space_le
  have hg := g.2
  have hlt : tp+3*g.val+e < tp+3*F := by omega
  have h3 := K.tpin.2.1
  have h4 := K.top1
  have h5 := K.sep
  have h6 := K.sp
  have hsp : tp+3*g.val+e < lim.space := by omega
  have cS : ∀ n : ℕ, n ≤ lim.space → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn) hsw
  have ha : IPR lim σ r (m8Tpg +' k e) ((tp+3*g.val+e : ℕ) : ℤ) := by
    have h1 : IPR lim σ r (k 3 *' v 8) ((3*g.val : ℕ) : ℤ) :=
      IPR.mulN (IPR.const (n := 3) (by omega)) (IPR.var l8) (cS _ (by omega))
    have h2 : IPR lim σ r m8Tpg ((tp+3*g.val : ℕ) : ℤ) :=
      IPR.addN (IPR.var l2) h1 (cS _ (by omega))
    exact IPR.addN h2 (IPR.const (n := e) (by omega)) (cS _ (by omega))
  have hv : μ (tp+3*g.val+e) = (m8Dsc um cat dout g e : ℕ) := by
    have e1 := hs (tp+3*g.val+e) (by
      have := m8_tp_addr K (t := 3*g.val+e) (by omega)
      simpa [add_assoc] using this)
    rw [e1]
    have := K.desc g e (by simp; omega)
    interval_cases e <;> simpa [m8Dsc] using this
  refine IPR.load ha hsp (by rw [hm]; exact hv) ?_
  have := K.tpin.2.2 (3*g.val+e) (by positivity) (by exact_mod_cast (by omega : 3*g.val+e < 3*F))
  have := hlr this
  convert this using 1; push_cast; ring

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kron` (M8): the code of one step (`kpass`, then swap)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {F : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {din dout um cat : Fin F → ℕ}
    {x : (Fin F → ℕ) → ℤ} {dp tp a₁ a₂ V top : ℕ} {P : Program} {d : ℕ}

theorem m8_step_ends {c7 : ℕ} {A : H2Q3MAddr} (hK : H2Q3MKpassSpec c7 A P)
    (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) (hpos : ∀ f, 1 ≤ dout f)
    (hd : d+3 ≤ lim.depth)
    {S : Finset (Fin F)} {g : Fin F} (hf : g ∉ S) {cur oth : ℕ} {σ : State} {r : Set ℤ}
    (hI : M8I K S cur oth σ.mem r)
    (hv : ∏ h, Function.update (h2Q3MDims din dout S) g (dout g) h ≤ V)
    (l0 : σ.loc 0 = F) (l1 : σ.loc 1 = dp) (l2 : σ.loc 2 = tp) (l6 : σ.loc 6 = cur)
    (l7 : σ.loc 7 = oth) (l8 : σ.loc 8 = g.val) :
    IEnds lim P d (m8Step A.kpass) σ r
      (60+c7*((∏ h, h2Q3MDims din dout S h)*(cat g+1)+
        (∏ h, Function.update (h2Q3MDims din dout S) g (dout g) h)+F+1))
      (fun σ' r' => (∀ y, y ≠ 6 → y ≠ 7 → y ≠ 9 → y ≠ 10 → σ'.loc y = σ.loc y) ∧
        ∃ cur' oth' : ℕ, σ'.loc 6 = cur' ∧ σ'.loc 7 = oth' ∧ M8I K (insert g S) cur' oth' σ'.mem r') := by
  have hp := m8_step_sem hK K hpos hd hf hI hv
  obtain ⟨hco, hsame, hlr, -⟩ := hI
  have hw := K.std.const_le
  have hsw := K.std.space_le
  have cS : ∀ n : ℕ, n ≤ lim.space → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn) hsw
  have hcell : ∀ e, e < 3 → IPR lim σ r (M (m8Tpg +' k e)) ((m8Dsc um cat dout g e : ℕ) : ℤ) :=
    fun e he => m8_cell K hsame hlr rfl l2 l8 he
  have hargs : List.Forall₂ (IPR lim σ r) [v 0, v 1, v 8, M (m8Tpg +' k 2), M (m8Tpg +' k 0),
      M (m8Tpg +' k 1), v 6, v 7] [(F : ℤ),(dp : ℤ),(g.val : ℤ),(dout g : ℤ),(um g : ℤ),(cat g : ℤ),
        (cur : ℤ),(oth : ℤ)] :=
    .cons (IPR.var l0) (.cons (IPR.var l1) (.cons (IPR.var l8) (.cons (hcell 2 (by norm_num))
      (.cons (hcell 0 (by norm_num)) (.cons (hcell 1 (by norm_num))
        (.cons (IPR.var l6) (.cons (IPR.var l7) .nil)))))))
  unfold m8Step
  refine IEnds.callI hp hargs (by omega) (by simp [m8Tpg, Expr.cost] <;> omega) ?_
  intro ret μ' r' hR σ' h10 hl hm'
  have e6 : σ'.loc 6 = cur := by rw [hl 6 (by omega), l6]
  have e7 : σ'.loc 7 = oth := by rw [hl 7 (by omega), l7]
  refine IEnds.setI (IPR.var e6) (by simp [m8Tpg, Expr.cost] <;> omega) ?_
  intro σ2 h9 hl2 hm2
  refine IEnds.setI (z := (oth : ℤ)) (IPR.var (by rw [hl2 7 (by omega), e7])) (by simp [m8Tpg, Expr.cost] <;> omega) ?_
  intro σ3 h6 hl3 hm3
  refine IEnds.setL (IPR.var (by rw [hl3 9 (by omega), h9])) (by simp [m8Tpg, Expr.cost] <;> omega) ?_
  intro σ4 h7 hl4 hm4
  refine ⟨fun y h6' h7' h9' h10' => ?_, oth, cur, ?_, h7, ?_⟩
  · rw [hl4 y h7', hl3 y h6', hl2 y h9', hl y h10']
  · rw [hl4 6 (by omega), h6]
  · rw [hm4, hm3, hm2, hm']; exact hR

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kron` (M8): one round of a pass
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {F : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {din dout um cat : Fin F → ℕ}
    {x : (Fin F → ℕ) → ℤ} {dp tp a₁ a₂ V top : ℕ} {P : Program} {d : ℕ}

/-- The cell `dp+g` as an expression. -/
theorem m8_dimcell (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) {S : Finset (Fin F)}
    {cur oth : ℕ} {σ : State} {r : Set ℤ} (hI : M8I K S cur oth σ.mem r) (l1 : σ.loc 1 = dp)
    {g : Fin F} (l8 : σ.loc 8 = g.val) :
    IPR lim σ r (M (v 1 +' v 8)) ((h2Q3MDims din dout S g : ℕ) : ℤ) := by
  obtain ⟨hco, hsame, hlr, hseg, -⟩ := hI
  have hsw := K.std.space_le
  have hg := g.2
  have h1 := K.dpt
  have h2 := K.top1
  have h3 := K.sep
  have h4 := K.sp
  have ha : IPR lim σ r (v 1 +' v 8) ((dp+g.val : ℕ) : ℤ) :=
    IPR.addN (IPR.var l1) (IPR.var l8) (le_trans (by exact_mod_cast (by omega : dp+g.val ≤ lim.space)) hsw)
  refine IPR.load ha (by omega) (by simpa using hseg g.val (by simpa using hg)) ?_
  have := hlr (K.dsp g.val (by positivity) (by exact_mod_cast hg))
  exact_mod_cast this

theorem m8_round {c7 : ℕ} {A : H2Q3MAddr} (hK : H2Q3MKpassSpec c7 A P)
    (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) (hpos : ∀ f, 1 ≤ dout f)
    (hd : d+3 ≤ lim.depth)
    {flip : Bool} {S S' : Finset (Fin F)} {g : Fin F} {cur oth : ℕ} {σ : State} {r : Set ℤ}
    (pr : Prop) (hpr : pr ↔ ((flip = true) ↔ h2Q3MDims din dout S g < dout g))
    (hS' : (pr → g ∉ S ∧ S' = insert g S ∧
        ∏ h, Function.update (h2Q3MDims din dout S) g (dout g) h ≤ V) ∧ (¬ pr → S' = S))
    (hI : M8I K S cur oth σ.mem r)
    (l0 : σ.loc 0 = F) (l1 : σ.loc 1 = dp) (l2 : σ.loc 2 = tp) (l6 : σ.loc 6 = cur)
    (l7 : σ.loc 7 = oth) (l8 : σ.loc 8 = g.val) :
    IEnds lim P d (m8Round A.kpass flip) σ r (100+c7*(V*(cat g+1)+V+F+1))
      (fun σ' r' => (∀ y, y ≠ 6 → y ≠ 7 → y ≠ 9 → y ≠ 10 → σ'.loc y = σ.loc y) ∧
        ∃ cur' oth' : ℕ, σ'.loc 6 = cur' ∧ σ'.loc 7 = oth' ∧ M8I K S' cur' oth' σ'.mem r') := by
  classical
  have hI' := hI
  obtain ⟨hco, hsame, hlr, -⟩ := hI
  have hc : ICR lim σ r m8Cond
      (((h2Q3MDims din dout S g : ℕ) : ℤ) < ((m8Dsc um cat dout g 2 : ℕ) : ℤ)) :=
    ICR.lt (m8_dimcell K hI' l1 l8) (m8_cell K hsame hlr rfl l2 l8 (e := 2) (by norm_num))
  have hcost : m8Cond.cost + 1 ≤ 20 := by simp [m8Cond, m8Tpg, Cond.cost, Expr.cost]
  have hskip : ¬ pr → IEnds lim P d .skip σ r (100+c7*(V*(cat g+1)+V+F+1)-(m8Cond.cost+1))
      (fun σ' r' => (∀ y, y ≠ 6 → y ≠ 7 → y ≠ 9 → y ≠ 10 → σ'.loc y = σ.loc y) ∧
        ∃ cur' oth' : ℕ, σ'.loc 6 = cur' ∧ σ'.loc 7 = oth' ∧ M8I K S' cur' oth' σ'.mem r') := by
    intro hn
    refine IEnds.skip ⟨fun _ _ _ _ _ => rfl, cur, oth, l6, l7, ?_⟩
    rw [hS'.2 hn]; exact hI'
  have hstep : pr → IEnds lim P d (m8Step A.kpass) σ r
      (100+c7*(V*(cat g+1)+V+F+1)-(m8Cond.cost+1))
      (fun σ' r' => (∀ y, y ≠ 6 → y ≠ 7 → y ≠ 9 → y ≠ 10 → σ'.loc y = σ.loc y) ∧
        ∃ cur' oth' : ℕ, σ'.loc 6 = cur' ∧ σ'.loc 7 = oth' ∧ M8I K S' cur' oth' σ'.mem r') := by
    intro hp
    obtain ⟨hg, hS2, hv⟩ := hS'.1 hp
    subst hS2
    refine (m8_step_ends hK K hpos hd hg hI' hv l0 l1 l2 l6 l7 l8).mono ?_ (fun _ _ h => h)
    have h1 := K.vin
    have h2 : (∏ h, h2Q3MDims din dout S h) ≤ V := hI'.2.2.2.2.2.2
    have : c7*((∏ h, h2Q3MDims din dout S h)*(cat g+1)+
        (∏ h, Function.update (h2Q3MDims din dout S) g (dout g) h)+F+1) ≤
        c7*(V*(cat g+1)+V+F+1) :=
      Nat.mul_le_mul_left _ (by
        have := Nat.mul_le_mul_right (cat g+1) h2
        omega)
    omega
  refine IEnds.iteL hc (fun ht => ?_) (fun ht => ?_) (by omega)
  · cases flip
    · simp only [Bool.false_eq_true, if_false]
      exact hskip (by rw [hpr]; simp [m8Dsc] at ht; simp [ht])
    · simp only [if_true]
      exact hstep (by rw [hpr]; simp [m8Dsc] at ht; simp [ht])
  · cases flip
    · simp only [Bool.false_eq_true, if_false]
      exact hstep (by rw [hpr]; simp [m8Dsc] at ht; simp [ht])
    · simp only [if_true]
      exact hskip (by rw [hpr]; simp [m8Dsc] at ht; simp [ht])

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kron` (M8): the processed sets of a pass and the volume bound
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Finset

noncomputable section

section

open Classical

variable {F : ℕ}

/-- The units that a pass processes: those with `(flip = true) ↔ dims < dout`. -/
def m8Sel (din dout : Fin F → ℕ) (S0 : Finset (Fin F)) (flip : Bool) (g : Fin F) : Prop :=
  (flip = true) ↔ h2Q3MDims din dout S0 g < dout g

/-- `S0` and the selected units below `j`. -/
def m8Sj (Sel : Fin F → Prop) (S0 : Finset (Fin F)) (j : ℕ) : Finset (Fin F) :=
  S0 ∪ Finset.univ.filter (fun g => g.val < j ∧ Sel g)

theorem m8Sj_zero (Sel : Fin F → Prop) (S0 : Finset (Fin F)) : m8Sj Sel S0 0 = S0 := by
  ext g; simp [m8Sj]

theorem m8Sj_succ (Sel : Fin F → Prop) (S0 : Finset (Fin F)) (g : Fin F) :
    m8Sj Sel S0 (g.val+1) = if Sel g then insert g (m8Sj Sel S0 g.val) else m8Sj Sel S0 g.val := by
  ext h
  by_cases hg : Sel g
  · rw [if_pos hg]; simp only [m8Sj, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert]
    constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inr (Or.inl h1)
      · by_cases e : h = g
        · exact Or.inl e
        · exact Or.inr (Or.inr ⟨by
            have : h.val ≠ g.val := fun x => e (Fin.ext x)
            omega, h2⟩)
    · rintro (e | h1 | ⟨h1, h2⟩)
      · subst e; exact Or.inr ⟨by omega, hg⟩
      · exact Or.inl h1
      · exact Or.inr ⟨by omega, h2⟩
  · rw [if_neg hg]; simp only [m8Sj, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · refine Or.inr ⟨?_, h2⟩
        have : h ≠ g := fun e => hg (e ▸ h2)
        have : h.val ≠ g.val := fun x => this (Fin.ext x)
        omega
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨by omega, h2⟩

theorem m8_prod_le (f w : Fin F → ℕ) (h : ∀ g, f g ≤ w g) : ∏ g, f g ≤ ∏ g, w g :=
  Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun g _ => h g

/-- Pointwise bound on the dims of every intermediate set of a pass. -/
theorem m8_dims_le (din dout : Fin F → ℕ) (Sel : Fin F → Prop) (S0 : Finset (Fin F))
    (w : Fin F → ℕ) (hw0 : ∀ g, h2Q3MDims din dout S0 g ≤ w g) (hw1 : ∀ g, Sel g → dout g ≤ w g)
    (j : ℕ) (g : Fin F) : h2Q3MDims din dout (m8Sj Sel S0 j) g ≤ w g := by
  by_cases h0 : g ∈ S0
  · have := hw0 g
    simpa [h2Q3MDims, m8Sj, h0] using this
  · by_cases h1 : g.val < j ∧ Sel g
    · have := hw1 g h1.2
      simpa [h2Q3MDims, m8Sj, h0, h1] using this
    · have := hw0 g
      have hn : g ∉ m8Sj Sel S0 j := by simp [m8Sj, h0, h1]
      simpa [h2Q3MDims, h0, hn] using this

theorem m8_dims_ge_eq (din dout : Fin F → ℕ) (Sel : Fin F → Prop) (S0 : Finset (Fin F))
    (j : ℕ) (g : Fin F) (hj : j ≤ g.val) :
    h2Q3MDims din dout (m8Sj Sel S0 j) g = h2Q3MDims din dout S0 g := by
  have : g ∈ m8Sj Sel S0 j ↔ g ∈ S0 := by simp [m8Sj]; intro h; omega
  simp only [h2Q3MDims]
  by_cases h : g ∈ S0
  · rw [if_pos h, if_pos (this.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (this.mp h'))]

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kron` (M8): one pass over the units
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section Sum

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.m8whileSum {σ : State} {r : Set ℤ} {c : Cond} {s : Stmt} {Q : State → Set ℤ → Prop}
    (I : ℕ → State → Set ℤ → Prop) (n : ℕ) (b : ℕ → ℕ) (hI : I 0 σ r)
    (hs : ∀ i σ r, i < n → I i σ r → c.Safe lim σ ∧ c.Holds σ ∧
      OracleNativeConditionReads σ r c ∧ IEnds lim P d s σ r (b i) (I (i+1)))
    (hn : ∀ σ r, I n σ r → c.Safe lim σ ∧ ¬ c.Holds σ ∧ OracleNativeConditionReads σ r c ∧
      Q σ r) :
    IEnds lim P d (.while c s) σ r (∑ i ∈ Finset.range n, (c.cost+1+b i)+(c.cost+1)) Q := by
  have aux : ∀ j i σ r, i+j = n → I i σ r →
      IEnds lim P d (.while c s) σ r (∑ m ∈ Finset.Ico i n, (c.cost+1+b m)+(c.cost+1)) Q := by
    intro j
    induction j with
    | zero =>
      intro i σ r hij hi
      obtain rfl : i = n := by omega
      obtain ⟨h1, h2, h3, h4⟩ := hn σ r hi
      exact ⟨σ, _, r, .whileFalse h1 h2 h3, by simp, h4⟩
    | succ j ih =>
      intro i σ r hij hi
      obtain ⟨h1, h2, h3, σ', k₁, r', he₁, hk₁, hi'⟩ := hs i σ r (by omega) hi
      obtain ⟨σ'', k₂, r'', he₂, hk₂, hq⟩ := ih (i+1) σ' r' (by omega) hi'
      refine ⟨σ'', _, r'', .whileTrue h1 h2 h3 he₁ he₂, ?_, hq⟩
      rw [Finset.sum_eq_sum_Ico_succ_bot (show i < n by omega)]
      omega
  rw [Finset.range_eq_Ico]
  exact aux n 0 σ r (by omega) hI

/-- Counting loops whose round `j` takes at most `b j` steps. -/
theorem IEnds.m8forSum {σ : State} {r : Set ℤ} {i : ℕ} {hi : Expr} {body : Stmt} {T : ℕ}
    {Q : State → Set ℤ → Prop}
    (I : ℕ → State → Set ℤ → Prop) (n : ℕ) (b : ℕ → ℕ)
    (start : I 0 { σ with loc := Function.update σ.loc i 0 } r)
    (round : ∀ (j : ℕ) (σ : State) (r : Set ℤ), j < n → σ.loc i = j → I j σ r →
      IEnds lim P d body σ r (b j) fun σ' r' =>
        σ'.loc i = j ∧ I (j+1) { σ' with loc := Function.update σ'.loc i ((j : ℤ)+1) } r')
    (done : ∀ σ r, σ.loc i = (n : ℤ) → I n σ r → Q σ r)
    (bound : ∀ (j : ℕ) (σ : State) (r : Set ℤ), j ≤ n → σ.loc i = j → I j σ r →
      hi.Safe lim σ ∧ hi.val σ = n ∧ OracleNativeExpressionReads σ r hi)
    (hn : (n : ℤ) ≤ lim.word)
    (hT : ∑ j ∈ Finset.range n, (hi.cost+b j+7)+hi.cost+5 ≤ T) :
    IEnds lim P d (Stmt.for i hi body) σ r T Q := by
  have h0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg n) hn
  refine IEnds.seq 2 (IEnds.set (e := k 0) (by simpa using h0) trivial (by simp) (Q := fun σ' r' =>
    σ' = { σ with loc := Function.update σ.loc i 0 } ∧ r' = r) ⟨by simp [Expr.val], rfl⟩) ?_ (by omega)
  rintro σ₀ r₀ ⟨rfl, rfl⟩
  have hW := IEnds.m8whileSum (lim := lim) (P := P) (d := d) (c := v i <' hi)
    (s := body ;; .set i (v i +' k 1)) (Q := Q)
    (fun j σ r => σ.loc i = j ∧ I j σ r) n (fun j => b j+4) ⟨by simp, start⟩ ?_ ?_
  · refine hW.mono ?_ (fun _ _ h => h)
    simp only [Cond.cost, Expr.cost]
    have : ∑ j ∈ Finset.range n, (1+hi.cost+1+1+(b j+4)) = ∑ j ∈ Finset.range n, (hi.cost+b j+7) :=
      Finset.sum_congr rfl (fun j _ => by ring)
    omega
  · rintro j σ r hj ⟨hc, hI⟩
    obtain ⟨hs, hv, hrd⟩ := bound j σ r hj.le hc hI
    refine ⟨⟨trivial, hs⟩, ?_, ⟨trivial, hrd⟩, ?_⟩
    · change σ.loc i < hi.val σ
      rw [hc, hv]
      exact_mod_cast hj
    · refine IEnds.seq (b j) ((round j σ r hj hc hI).mono le_rfl (fun _ _ h => h)) ?_ (by omega)
      rintro σ' r' ⟨hc', hI'⟩
      have hval : (v i +' k 1).val σ' = (j : ℤ)+1 := by simp [Expr.val, Op.eval, hc']
      have hj' : (j : ℤ)+1 ≤ n := by exact_mod_cast hj
      refine IEnds.set ⟨trivial, ?_, ?_⟩ ⟨trivial, trivial⟩ (by simp [Expr.cost]) ⟨?_, ?_⟩
      · change ((1 : ℕ) : ℤ) ≤ lim.word
        push_cast
        omega
      · change |(v i +' k 1).val σ'| ≤ lim.word
        rw [hval, abs_of_nonneg (by omega)]
        omega
      · simp [hc']
      · rw [hval]
        exact_mod_cast hI'
  · rintro σ r ⟨hc, hI⟩
    obtain ⟨hs, hv, hrd⟩ := bound n σ r le_rfl hc hI
    refine ⟨⟨trivial, hs⟩, ?_, ⟨trivial, hrd⟩, done σ r hc hI⟩
    change ¬ σ.loc i < hi.val σ
    rw [hc, hv]
    exact lt_irrefl _


end Sum

/-- `cat j` (`0` out of range). -/
def m8CatN {F : ℕ} (cat : Fin F → ℕ) (j : ℕ) : ℕ := if h : j < F then cat ⟨j, h⟩ else 0

section

variable {lim : Limits} {F : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {din dout um cat : Fin F → ℕ}
    {x : (Fin F → ℕ) → ℤ} {dp tp a₁ a₂ V top : ℕ} {P : Program} {d : ℕ}

theorem m8_pass {c7 : ℕ} {A : H2Q3MAddr} (hK : H2Q3MKpassSpec c7 A P)
    (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) (hpos : ∀ f, 1 ≤ dout f)
    (hd : d+3 ≤ lim.depth)
    (flip : Bool) (S0 : Finset (Fin F)) (w : Fin F → ℕ)
    (hS0 : ∀ g ∈ S0, ¬ m8Sel din dout S0 flip g)
    (hw0 : ∀ g, h2Q3MDims din dout S0 g ≤ w g) (hw1 : ∀ g, m8Sel din dout S0 flip g → dout g ≤ w g)
    (hwV : ∏ g, w g ≤ V) {σ : State} {r : Set ℤ} {cur oth : ℕ}
    (l0 : σ.loc 0 = F) (l1 : σ.loc 1 = dp) (l2 : σ.loc 2 = tp) (l6 : σ.loc 6 = cur)
    (l7 : σ.loc 7 = oth) (hI : M8I K S0 cur oth σ.mem r) :
    IEnds lim P d (Stmt.for 8 (v 0) (m8Round A.kpass flip)) σ r
      (∑ j ∈ range F, (1+(100+c7*(V*(m8CatN cat j+1)+V+F+1))+7)+1+5)
      (fun σ' r' => (∀ y, y ≠ 6 → y ≠ 7 → y ≠ 8 → y ≠ 9 → y ≠ 10 → σ'.loc y = σ.loc y) ∧
        ∃ cur' oth' : ℕ, σ'.loc 6 = cur' ∧ σ'.loc 7 = oth' ∧
          M8I K (m8Sj (m8Sel din dout S0 flip) S0 F) cur' oth' σ'.mem r') := by
  have hFw : (F : ℤ) ≤ lim.word := by
    have := K.dpt; have := K.top1; have := K.sep; have := K.sp
    exact le_trans (by exact_mod_cast (by omega : F ≤ lim.space)) K.std.space_le
  refine IEnds.m8forSum (i := 8) (hi := v 0)
    (fun j σ1 r1 => (∀ y, y ≠ 6 → y ≠ 7 → y ≠ 8 → y ≠ 9 → y ≠ 10 → σ1.loc y = σ.loc y) ∧
      ∃ cur' oth' : ℕ, σ1.loc 6 = cur' ∧ σ1.loc 7 = oth' ∧
        M8I K (m8Sj (m8Sel din dout S0 flip) S0 j) cur' oth' σ1.mem r1) F
    (fun j => 100+c7*(V*(m8CatN cat j+1)+V+F+1)) ?_ ?_ ?_ ?_ hFw (by simp [Expr.cost])
  · refine ⟨fun y h6 h7 h8 _ _ => by simp [Function.update_apply, h8], cur, oth, ?_, ?_, ?_⟩
    · simpa using l6
    · simpa using l7
    · rw [m8Sj_zero]; exact hI
  · rintro j σ1 r1 hj hl8 ⟨hloc, cur1, oth1, h6, h7, hI1⟩
    have e0 : σ1.loc 0 = F := by rw [hloc 0 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l0
    have e1 : σ1.loc 1 = dp := by rw [hloc 1 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l1
    have e2 : σ1.loc 2 = tp := by rw [hloc 2 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l2
    set g : Fin F := ⟨j, hj⟩ with hg
    have hcat : m8CatN cat j = cat g := by simp [m8CatN, hj, g]
    have hdim := m8_dims_ge_eq din dout (m8Sel din dout S0 flip) S0 j g (le_refl _)
    have hsucc := m8Sj_succ (m8Sel din dout S0 flip) S0 g
    have hgj : g.val = j := rfl
    rw [hgj] at hsucc
    refine (m8_round hK K hpos hd (pr := m8Sel din dout S0 flip g)
      (S := m8Sj (m8Sel din dout S0 flip) S0 j) (S' := m8Sj (m8Sel din dout S0 flip) S0 (j+1)) (g := g)
      (by rw [hdim]; rfl) ⟨fun hs => ⟨?_, ?_, ?_⟩, fun hn => ?_⟩ hI1 e0 e1 e2 h6 h7 hl8).mono
      (by rw [hcat]) ?_
    · intro hm
      rcases Finset.mem_union.mp hm with h | h
      · exact hS0 g h hs
      · simp [hgj] at h
    · rw [hsucc, if_pos hs]
    · refine (m8_prod_le _ w fun h => ?_).trans hwV
      by_cases e : h = g
      · subst e; simp; exact hw1 _ hs
      · rw [Function.update_of_ne e]
        exact m8_dims_le din dout _ S0 w hw0 hw1 j h
    · rw [hsucc, if_neg hn]
    · rintro σ' r' ⟨hl, cur', oth', h6', h7', hI'⟩
      refine ⟨by rw [hl 8 (by omega) (by omega) (by omega) (by omega)]; exact hl8, ?_⟩
      refine ⟨fun y h6 h7 h8 h9 h10 => ?_, cur', oth', by simpa using h6', by simpa using h7', hI'⟩
      simp only [Function.update_apply, if_neg h8]
      rw [hl y h6 h7 h9 h10, hloc y h6 h7 h8 h9 h10]
  · rintro σ1 r1 hl8 ⟨hloc, hr⟩
    exact ⟨hloc, hr⟩
  · rintro j σ1 r1 hj hl8 ⟨hloc, cur1, oth1, h6, h7, hI1⟩
    refine ⟨trivial, ?_, trivial⟩
    have : σ1.loc 0 = F := by
      rw [hloc 0 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l0
    simpa [Expr.val] using this

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kron` (M8): the zero scan (`z := 1` iff some `dout = 0`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

open Classical

variable {lim : Limits} {F : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {din dout um cat : Fin F → ℕ}
    {x : (Fin F → ℕ) → ℤ} {dp tp a₁ a₂ V top : ℕ} {P : Program} {d : ℕ}

theorem m8_zero (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) {σ : State}
    (hm : σ.mem = mem) (l0 : σ.loc 0 = F) (l2 : σ.loc 2 = tp) :
    IEnds lim P d m8Zero σ live (38*F+20)
      (fun σ' r' => r' = live ∧ σ'.mem = σ.mem ∧ (∀ y, y ≠ 8 → y ≠ 11 → σ'.loc y = σ.loc y) ∧
        σ'.loc 11 = if ∃ g, dout g = 0 then 1 else 0) := by
  have hw := K.std.const_le
  have hFw : (F : ℤ) ≤ lim.word := by
    have := K.dpt; have := K.top1; have := K.sep; have := K.sp
    exact le_trans (by exact_mod_cast (by omega : F ≤ lim.space)) K.std.space_le
  unfold m8Zero
  refine IEnds.setI (z := 0) (IPR.const (n := 0) (by omega)) (by simp [Expr.cost]) ?_
  intro σ2 h11 hl2 hm2
  refine (IEnds.for (i := 8) (hi := v 0) (body := .ite (M (m8Tpg +' k 2) =' k 0) (.set 11 (k 1)) .skip)
    (T := 38*F+20-((k 0).cost+1))
    (fun j σ1 r1 => r1 = live ∧ σ1.mem = σ.mem ∧ (∀ y, y ≠ 8 → y ≠ 11 → σ1.loc y = σ.loc y) ∧
      σ1.loc 11 = if ∃ g : Fin F, g.val < j ∧ dout g = 0 then 1 else 0) F 30 ?_ ?_ ?_ ?_ hFw ?_)
  · refine ⟨rfl, hm2, fun y h8 h11' => ?_, ?_⟩
    · simp [Function.update_apply, h8, hl2 y h11', ]
    · simp [Function.update_apply, h11]
  · rintro j σ1 r1 hj hl8 ⟨hr, hm1, hloc, h111⟩
    have e2 : σ1.loc 2 = tp := by rw [hloc 2 (by omega) (by omega)]; exact l2
    set g : Fin F := ⟨j, hj⟩ with hg
    have hc := ICR.eq (m8_cell K (μ := σ1.mem) (r := r1) (by rw [hm1, hm]; exact fun _ _ => rfl)
      (by rw [hr]) rfl e2 (g := g) hl8 (e := 2) (by norm_num)) (IPR.const (n := 0) (by omega) : IPR lim σ1 r1 (k 0) 0)
    refine IEnds.iteL hc (fun ht => ?_) (fun ht => ?_) (by simp [m8Tpg, Cond.cost, Expr.cost])
    · have hz : dout g = 0 := by simpa [m8Dsc] using ht
      refine IEnds.setL (IPR.const (n := 1) (by omega)) (by simp [m8Tpg, Cond.cost, Expr.cost]) ?_
      intro σ' h1 hl' hm'
      refine ⟨by rw [hl' 8 (by omega)]; exact hl8, hr, by rw [hm', hm1], fun y h8 h11' => ?_, ?_⟩
      · simp [Function.update_apply, h8, hl' y (by omega), hloc y h8 h11']
      · have : ∃ g' : Fin F, g'.val < j+1 ∧ dout g' = 0 := ⟨g, by simp [hg], hz⟩
        simp only [Function.update_apply, if_true, h1, if_pos this]; simp
    · have hz : dout g ≠ 0 := by simpa [m8Dsc] using ht
      refine IEnds.skip ⟨hl8, hr, hm1, fun y h8 h11' => ?_, ?_⟩
      · simp [Function.update_apply, h8, hloc y h8 h11']
      · simp only [Function.update_apply, if_neg (by omega : (11:ℕ) ≠ 8)]
        rw [h111]
        have : (∃ g' : Fin F, g'.val < j+1 ∧ dout g' = 0) ↔ ∃ g' : Fin F, g'.val < j ∧ dout g' = 0 := by
          constructor
          · rintro ⟨g', h1, h2⟩
            refine ⟨g', ?_, h2⟩
            by_contra hh
            have : g' = g := Fin.ext (by simp [hg]; omega)
            subst this; exact hz h2
          · rintro ⟨g', h1, h2⟩; exact ⟨g', by omega, h2⟩
        simp only [this]
  · rintro σ1 r1 hl8 ⟨hr, hm1, hloc, h111⟩
    refine ⟨hr, hm1, hloc, ?_⟩
    rw [h111]
    simp only [Fin.is_lt, true_and]
  · rintro j σ1 r1 hj hl8 ⟨hr, hm1, hloc, h111⟩
    refine ⟨trivial, ?_, trivial⟩
    have : σ1.loc 0 = F := by rw [hloc 0 (by omega) (by omega)]; exact l0
    simpa [Expr.val] using this
  · simp [Expr.cost]; omega

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kron` (M8): the two passes' sets and the budget
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Finset

noncomputable section

section

variable {F : ℕ} (din dout : Fin F → ℕ)

/-- Pass 1 processes the units with `dout ≤ din`. -/
def m8S1 : Finset (Fin F) := m8Sj (m8Sel din dout ∅ false) ∅ F

theorem m8_mem_S1 (g : Fin F) : g ∈ m8S1 din dout ↔ dout g ≤ din g := by
  simp [m8S1, m8Sj, m8Sel, h2Q3MDims]

theorem m8_dims_S1 (g : Fin F) :
    h2Q3MDims din dout (m8S1 din dout) g = if dout g ≤ din g then dout g else din g := by
  simp [h2Q3MDims, m8_mem_S1]

theorem m8_dims_S1_le (g : Fin F) : h2Q3MDims din dout (m8S1 din dout) g ≤ dout g := by
  rw [m8_dims_S1]; split_ifs with h <;> omega

theorem m8_S2_univ : m8Sj (m8Sel din dout (m8S1 din dout) true) (m8S1 din dout) F = Finset.univ := by
  ext g
  simp only [m8Sj, m8Sel, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, iff_true, true_and]
  by_cases h : g ∈ m8S1 din dout
  · exact Or.inl h
  · right
    refine ⟨g.2, ?_⟩
    have h' := (m8_mem_S1 din dout g).not.mp h
    simp only [h2Q3MDims, h, if_false]
    simp; omega

theorem m8_dims_univ : h2Q3MDims din dout Finset.univ = dout := by
  funext g; simp [h2Q3MDims]

theorem m8_sum_catN (cat : Fin F → ℕ) (c7 V : ℕ) :
    ∑ j ∈ range F, (1+(100+c7*(V*(m8CatN cat j+1)+V+F+1))+7) =
      108*F + c7*(V*(∑ g, cat g)+2*V*F+F*F+F) := by
  rw [Finset.sum_range]
  have : ∀ g : Fin F, m8CatN cat g.val = cat g := fun g => by simp [m8CatN, g.2]
  simp only [this]
  have e : ∀ g : Fin F, 1+(100+c7*(V*(cat g+1)+V+F+1))+7 = 108 + (c7*V*cat g + c7*(2*V+F+1)) :=
    fun g => by ring
  rw [Finset.sum_congr rfl (fun g _ => e g), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem m8_budget (c7 F V S : ℕ) (hV : 1 ≤ V) :
    38*F+20+4+2+2+(2*(108*F + c7*(V*S+2*V*F+F*F+F)+6))+2 ≤
      (4*c7+400)*((S+F+1)*V+(F+1)^2) := by
  nlinarith [Nat.zero_le (c7*V*S), Nat.zero_le (c7*V*F), Nat.zero_le (c7*F*F), Nat.zero_le (c7*F),
    Nat.zero_le (c7*V), Nat.zero_le (S*V), Nat.zero_le (F*V), Nat.zero_le (F*F),
    Nat.mul_le_mul_left F hV, Nat.mul_le_mul_left c7 hV]

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kron` (M8): the whole body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {F : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {din dout um cat : Fin F → ℕ}
    {x : (Fin F → ℕ) → ℤ} {dp tp a₁ a₂ V top : ℕ} {P : Program} {d : ℕ}

/-- The postcondition of the spec, from the invariant of the full set. -/
def M8Post (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) (ret : ℤ) (μ : ℕ → ℤ)
    (r : Set ℤ) : Prop :=
  (ret = a₁ ∨ ret = a₂) ∧
    SameOn (fun y => (y < a₁ ∨ a₂+V ≤ y) ∧ (y < dp ∨ dp+F ≤ y)) mem μ ∧ live ⊆ r ∧
    H2Q3SIn r 0 (a₂+V) ret.toNat (∏ f, dout f) ∧
    H2Q3MArr dout (h2Q3MKr din (fun f => h2Q3MCnt mem (um f) (cat f)) Finset.univ x) μ ret.toNat

theorem m8_post (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) {cur oth : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} (hI : M8I K Finset.univ cur oth μ r) : M8Post K (cur : ℤ) μ r := by
  obtain ⟨hco, hsame, hlr, hseg, hspan, harr, hvol⟩ := hI
  rw [m8_dims_univ] at hseg hspan harr hvol
  have h1 := K.sep
  have h2 := K.vout
  refine ⟨?_, hsame, hlr, ?_, by rw [Int.toNat_natCast]; exact harr⟩
  · rcases hco with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  · rw [Int.toNat_natCast]
    refine ⟨Nat.zero_le _, ?_, hspan⟩
    rcases hco with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

theorem m8_meets_zero (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top)
    (hz : ∃ g, dout g = 0) (r : Set ℤ) (hr : live ⊆ r) : M8Post K (a₁ : ℤ) mem r := by
  obtain ⟨g, hg⟩ := hz
  have h0 : ∏ f, dout f = 0 := Finset.prod_eq_zero (Finset.mem_univ g) hg
  have h1 := K.sep
  refine ⟨Or.inl rfl, fun _ _ => rfl, hr, ?_, ?_⟩
  · rw [Int.toNat_natCast, h0]
    exact ⟨Nat.zero_le _, by omega, fun i h1 h2 => absurd h2 (by simp; omega)⟩
  · intro k hk
    exfalso
    have := Fintype.mem_piFinset.mp hk g
    simp [hg] at this

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kron` (M8): the body meets the spec
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {F : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {din dout um cat : Fin F → ℕ}
    {x : (Fin F → ℕ) → ℤ} {dp tp a₁ a₂ V top : ℕ} {P : Program} {d : ℕ}

theorem m8_meets {c7 : ℕ} {A : H2Q3MAddr} (hK : H2Q3MKpassSpec c7 A P) {addr : ℕ}
    (hP : P[addr]? = some (h2q3m8Body A.kpass))
    (K : M8Ctx lim mem live din dout um cat x dp tp a₁ a₂ V top) (hd : d+3 ≤ lim.depth)
    (hV1 : 1 ≤ V) :
    IMeets lim P addr d [(F : ℤ),(dp : ℤ),(tp : ℤ),(a₁ : ℤ),(a₂ : ℤ),(V : ℤ)] mem live
      ((4*c7+400)*((∑ f, cat f+F+1)*V+(F+1)^2))
      (fun ret μ' r' => M8Post K ret μ' r') := by
  obtain ⟨T, hT⟩ : ∃ T, T = (4*c7+400)*((∑ f, cat f+F+1)*V+(F+1)^2) := ⟨_, rfl⟩
  rw [← hT]
  obtain ⟨Tp, hTp⟩ : ∃ Tp, Tp = ∑ j ∈ range F, (1+(100+c7*(V*(m8CatN cat j+1)+V+F+1))+7)+1+5 :=
    ⟨_, rfl⟩
  have hbud : 38*F+20+4+2+2+Tp+Tp+2 ≤ T := by
    have h1 := m8_budget c7 F V (∑ f, cat f) hV1
    have h2 := m8_sum_catN cat c7 V
    rw [hT, hTp, h2]; omega
  have hw := K.std.const_le
  have hsw := K.std.space_le
  have hF : F ≤ lim.space := by
    have := K.dpt; have := K.top1; have := K.sep; have := K.sp; omega
  have cS : ∀ n : ℕ, n ≤ lim.space → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn) hsw
  refine IMeets.of_body hP ?_
  unfold h2q3m8Body
  set σ0 : State := ⟨frame [(F : ℤ),(dp : ℤ),(tp : ℤ),(a₁ : ℤ),(a₂ : ℤ),(V : ℤ)], mem⟩ with hσ0
  have l0 : σ0.loc 0 = F := by simp [σ0, frame]
  have l1 : σ0.loc 1 = dp := by simp [σ0, frame]
  have l2 : σ0.loc 2 = tp := by simp [σ0, frame]
  have l3 : σ0.loc 3 = a₁ := by simp [σ0, frame]
  have l4 : σ0.loc 4 = a₂ := by simp [σ0, frame]
  refine IEnds.thenI (38*F+20) (m8_zero K (P := P) (d := d) (σ := σ0) rfl l0 l2) (by omega) ?_
  rintro σ1 r1 ⟨hr, hm1, hloc, h11⟩
  have e0 : σ1.loc 0 = F := by rw [hloc 0 (by omega) (by omega)]; exact l0
  have e1 : σ1.loc 1 = dp := by rw [hloc 1 (by omega) (by omega)]; exact l1
  have e2 : σ1.loc 2 = tp := by rw [hloc 2 (by omega) (by omega)]; exact l2
  have e3 : σ1.loc 3 = a₁ := by rw [hloc 3 (by omega) (by omega)]; exact l3
  have e4 : σ1.loc 4 = a₂ := by rw [hloc 4 (by omega) (by omega)]; exact l4
  have hm1' : σ1.mem = mem := hm1
  have hlr : live ⊆ r1 := by rw [hr]
  by_cases hz : ∃ g, dout g = 0
  · rw [if_pos hz] at h11
    refine IEnds.iteL (t := (1 : ℤ) = 1) (ICR.eq (IPR.var h11) (IPR.const (n := 1) (by omega)))
      (fun _ => ?_) (fun hn => absurd rfl hn) (by simp [Cond.cost, Expr.cost]; omega)
    refine IEnds.setL (IPR.var e3) (by simp [Expr.cost]; omega) ?_
    intro σ' h0 hl hm
    rw [show σ'.mem = mem from by rw [hm, hm1']]
    rw [h0]
    exact m8_meets_zero K hz r1 hlr
  · rw [if_neg hz] at h11
    push_neg at hz
    have hpos : ∀ g, 1 ≤ dout g := fun g => Nat.pos_of_ne_zero (hz g)
    refine IEnds.iteL (t := (0 : ℤ) = 1) (ICR.eq (IPR.var h11) (IPR.const (n := 1) (by omega)))
      (fun h => absurd h (by norm_num)) (fun _ => ?_) (by simp [Cond.cost, Expr.cost]; omega)
    refine IEnds.setI (IPR.var e3) (by simp [Expr.cost]; omega) ?_
    intro σ2 h6 hl2 hm2
    refine IEnds.setI (IPR.var (by rw [hl2 4 (by omega), e4])) (by simp [Expr.cost]; omega) ?_
    intro σ3 h7 hl3 hm3
    have hmem3 : σ3.mem = mem := by rw [hm3, hm2, hm1']
    have hI0 : M8I K ∅ a₁ a₂ σ3.mem r1 := by
      rw [hmem3, hr]; exact m8_init K
    have f0 : σ3.loc 0 = F := by rw [hl3 0 (by omega), hl2 0 (by omega), e0]
    have f1 : σ3.loc 1 = dp := by rw [hl3 1 (by omega), hl2 1 (by omega), e1]
    have f2 : σ3.loc 2 = tp := by rw [hl3 2 (by omega), hl2 2 (by omega), e2]
    have f6 : σ3.loc 6 = a₁ := by rw [hl3 6 (by omega), h6]
    refine IEnds.thenI Tp (hTp ▸ m8_pass hK K hpos hd false ∅ din (by simp) (fun g => by simp [h2Q3MDims])
      (fun g h => by simp [m8Sel, h2Q3MDims] at h; omega) K.vin f0 f1 f2 f6 h7 hI0) (by simp only [Cond.cost, Expr.cost]; omega) ?_
    rintro σ4 r4 ⟨hl4, cur1, oth1, h6', h7', hI4⟩
    have g0 : σ4.loc 0 = F := by rw [hl4 0 (by omega) (by omega) (by omega) (by omega) (by omega), f0]
    have g1 : σ4.loc 1 = dp := by rw [hl4 1 (by omega) (by omega) (by omega) (by omega) (by omega), f1]
    have g2 : σ4.loc 2 = tp := by rw [hl4 2 (by omega) (by omega) (by omega) (by omega) (by omega), f2]
    refine IEnds.thenI Tp (hTp ▸ m8_pass hK K hpos hd true (m8S1 din dout) dout
      (fun g hg h => by
        have := h.mp rfl
        simp [h2Q3MDims, hg] at this)
      (m8_dims_S1_le din dout) (fun _ _ => le_rfl) K.vout g0 g1 g2 h6' h7' hI4) (by simp only [Cond.cost, Expr.cost]; omega) ?_
    rintro σ5 r5 ⟨hl5, cur2, oth2, h6'', h7'', hI5⟩
    rw [m8_S2_univ] at hI5
    refine IEnds.setL (IPR.var h6'') (by simp only [Cond.cost, Expr.cost]; omega) ?_
    intro σ6 h0 hl6 hm6
    rw [h0]
    have := m8_post K hI5
    rw [show σ6.mem = σ5.mem from hm6]
    exact this

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kron` (M8): the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The part; the constant is `4*c7+400`. -/
def h2q3m8Part (c7 : ℕ) : H2Q3MPart 1 (fun A _ => A.kron) (fun A P => H2Q3MKpassSpec c7 A P)
    (H2Q3MKronSpec (4*c7+400)) where
  lib A := [h2q3m8Body A.kpass]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst hK
    have hA : A.kron = base := by simpa using hown 0
    have hP : P[A.kron]? = some (h2q3m8Body A.kpass) := by
      rw [hA]; simpa using hinst 0 (by simp)
    intro lim d F mem live din dout um cat x dp tp a₁ a₂ V top hS hd hdin hseg hdsp hdesc htp hum
      hmap hcnt hdis1 hdis2 hdis3 harr hV hin htop hsep hsp hdpt hX
    have hV1 : 1 ≤ V := by
      have h1 : 0 < ∏ f, din f := Finset.prod_pos (fun f _ => hdin f)
      have h2 : ∏ f, din f ≤ V := le_trans (le_max_left _ _) hV
      omega
    exact m8_meets hK hP ⟨hS, hseg, hdsp, hdesc, htp, hum, hmap, hcnt, hdis1, hdis2, harr,
      le_trans (le_max_left _ _) hV, le_trans (le_max_right _ _) hV, hin, htop, hsep, hsp, hdpt, hX⟩
      hd hV1

/-- (M8, M) -/
theorem h2Q3M_m8_kron_done : stub_pi% @h2Q3M_m8_kron.stmt :=
  fun c7 => ⟨4*c7+400, ⟨h2q3m8Part c7⟩⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `glob` (M1): the code and the loads
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The loads. Registers: `2 rd, 3 dsc, 4 geo, 5 pol, 30 sites, 7 F, 8 T, 10 L, 11 nmax,
9 partTab, 13 unitTab, 12 NC, 16 polTab, 15 cat, 17 anchor, 14 nTab`. -/
def h2q3m1Load : Stmt :=
  .set 2 (M (v 0 +' k 1)) ;; .set 3 (M (v 2 +' k 2)) ;; .set 4 (M (v 2 +' k 3)) ;;
  .set 5 (M (v 0 +' k 5)) ;; .set 30 (M (v 3 +' k 0)) ;; .set 7 (M (v 4 +' k 0)) ;;
  .set 8 (M (v 4 +' k 1)) ;; .set 10 (M (v 4 +' k 2)) ;; .set 11 (M (v 4 +' k 3)) ;;
  .set 9 (M (v 4 +' k 4)) ;; .set 13 (M (v 4 +' k 6)) ;; .set 12 (M (v 5 +' k 0)) ;;
  .set 16 (M (v 5 +' k 1)) ;; .set 15 (M (v 0 +' k 2)) ;; .set 17 (M (v 3 +' k 4)) ;;
  .set 14 (v 1 +' k 10) ;; .skip

/-- The counting round of row `τ = v 18`: unit of site `i = v 6`, count it. -/
def h2q3m1Cnt : Stmt :=
  .set 19 (M ((v 9 +' (v 18 *' v 30)) +' v 6)) ;;
  .store (v 4 +' v 19) (M (v 4 +' v 19) +' k 1)

/-- One `τ`: zero the `F` counters at `nTab + τF`, then count the `sites` rows. -/
def h2q3m1Tau : Stmt :=
  .set 4 (v 14 +' (v 18 *' v 7)) ;; .set 5 (v 7) ;;
  Stmt.for 6 (v 5) h2q3m6Zero ;; Stmt.for 6 (v 30) h2q3m1Cnt

def h2q3m1Body : Stmt :=
  h2q3m1Load ;; h2q3s7cStores 1 0 [8,7,10,11,12,13,14,15,16,17] ;;
  Stmt.for 18 (v 8) h2q3m1Tau

/-- What the loads read. -/
structure H2q3m1D (lim : Limits) (μ : ℕ → ℤ) (r : Set ℤ)
    (r0 g rd dsc geo pol sites F T L nmax partTab unitTab NC cat polTab anchor : ℕ) : Prop where
  sp : g+10+T*F ≤ lim.space
  hT : T ≤ lim.space
  hF : F ≤ lim.space
  hs : sites ≤ lim.space
  b0 : r0+6 ≤ g
  bd : rd+4 ≤ g
  bs : dsc+9 ≤ g
  bg : geo+7 ≤ g
  bp : pol+3 ≤ g
  m1 : μ (r0+1) = rd
  m2 : μ (r0+2) = cat
  m5 : μ (r0+5) = pol
  d2 : μ (rd+2) = dsc
  d3 : μ (rd+3) = geo
  s0 : μ dsc = sites
  s4 : μ (dsc+4) = anchor
  g0 : μ geo = F
  g1 : μ (geo+1) = T
  g2 : μ (geo+2) = L
  g3 : μ (geo+3) = nmax
  g4 : μ (geo+4) = partTab
  g6 : μ (geo+6) = unitTab
  p0 : μ pol = NC
  p1 : μ (pol+1) = polTab
  l1 : ((r0+1 : ℕ) : ℤ) ∈ r
  l2 : ((r0+2 : ℕ) : ℤ) ∈ r
  l5 : ((r0+5 : ℕ) : ℤ) ∈ r
  ld2 : ((rd+2 : ℕ) : ℤ) ∈ r
  ld3 : ((rd+3 : ℕ) : ℤ) ∈ r
  ls0 : (dsc : ℤ) ∈ r
  ls4 : ((dsc+4 : ℕ) : ℤ) ∈ r
  lg : ∀ i, i < 7 → ((geo+i : ℕ) : ℤ) ∈ r
  lp0 : (pol : ℤ) ∈ r
  lp1 : ((pol+1 : ℕ) : ℤ) ∈ r

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `x := M[v y + c] ; s`. -/
theorem h2q3m1_ld {σ : State} {r : Set ℤ} {T x y c a : ℕ} {w : ℤ} {s : Stmt}
    {Q : State → Set ℤ → Prop} (hS : Std lim) (hy : σ.loc y = a) (hz : a+c < lim.space)
    (hm : σ.mem (a+c) = w) (hl : ((a+c : ℕ) : ℤ) ∈ r) (hT : 5 ≤ T)
    (h : IEnds lim P d s { σ with loc := Function.update σ.loc x w } r (T-5) Q) :
    IEnds lim P d (.set x (M (v y +' k c)) ;; s) σ r T Q := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have he : IPR lim σ r (M (v y +' k c)) w :=
    IPR.load (IPR.addN (IPR.var hy) (IPR.const (n := c) (cS _ (by omega))) (cS _ (by omega)))
      hz hm hl
  exact IEnds.setThenP5 w he.1 he.2.1 he.2.2 (by simp [Expr.cost]; omega)
    (by simpa [Expr.cost] using h)

/-- `x := v y + c ; s`. -/
theorem h2q3m1_add {σ : State} {r : Set ℤ} {T x y c a : ℕ} {s : Stmt}
    {Q : State → Set ℤ → Prop} (hS : Std lim) (hy : σ.loc y = a) (hz : a+c ≤ lim.space)
    (hT : 4 ≤ T)
    (h : IEnds lim P d s { σ with loc := Function.update σ.loc x ((a+c : ℕ) : ℤ) } r (T-4) Q) :
    IEnds lim P d (.set x (v y +' k c) ;; s) σ r T Q := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have he : IPR lim σ r (v y +' k c) ((a+c : ℕ) : ℤ) :=
    IPR.addN (IPR.var hy) (IPR.const (n := c) (cS _ (by omega))) (cS _ hz)
  exact IEnds.setThenP5 _ he.1 he.2.1 he.2.2 (by simp [Expr.cost]; omega)
    (by simpa [Expr.cost] using h)

theorem h2q3m1_load {r0 g rd dsc geo pol sites F T L nmax partTab unitTab NC cat polTab anchor : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} (hS : Std lim)
    (D : H2q3m1D lim μ r r0 g rd dsc geo pol sites F T L nmax partTab unitTab NC cat polTab anchor)
    {Q : State → Set ℤ → Prop}
    (hQ : ∀ σ' : State, σ'.mem = μ → σ'.loc 0 = r0 → σ'.loc 1 = g → σ'.loc 7 = F → σ'.loc 8 = T →
      σ'.loc 9 = partTab → σ'.loc 30 = sites → σ'.loc 10 = L → σ'.loc 11 = nmax →
      σ'.loc 12 = NC → σ'.loc 13 = unitTab → σ'.loc 14 = ((g+10 : ℕ) : ℤ) → σ'.loc 15 = cat →
      σ'.loc 16 = polTab → σ'.loc 17 = anchor → Q σ' r) :
    IEnds lim P d h2q3m1Load ⟨frame [(r0 : ℤ),(g : ℤ)], μ⟩ r 100 Q := by
  have := D.sp
  have := D.hT
  have := D.b0; have := D.bd; have := D.bs; have := D.bg; have := D.bp
  unfold h2q3m1Load
  have L1 := D.lg 0 (by norm_num); have L2 := D.lg 1 (by norm_num)
  have L3 := D.lg 2 (by norm_num); have L4 := D.lg 3 (by norm_num)
  have L5 := D.lg 4 (by norm_num); have L7 := D.lg 6 (by norm_num)
  simp only [Nat.add_zero] at L1
  refine h2q3m1_ld (a := r0) hS (by simp [frame]) (by omega) D.m1 D.l1 (by omega) ?_
  refine h2q3m1_ld (a := rd) hS (by simp [frame, Function.update_apply]) (by omega) D.d2 D.ld2 (by omega) ?_
  refine h2q3m1_ld (a := rd) hS (by simp [frame, Function.update_apply]) (by omega) D.d3 D.ld3 (by omega) ?_
  refine h2q3m1_ld (a := r0) hS (by simp [frame, Function.update_apply]) (by omega) D.m5 D.l5 (by omega) ?_
  refine h2q3m1_ld (a := dsc) hS (by simp [frame, Function.update_apply]) (by omega) (by simpa using D.s0)
    (by simpa using D.ls0) (by omega) ?_
  refine h2q3m1_ld (a := geo) hS (by simp [frame, Function.update_apply]) (by omega) (by simpa using D.g0)
    (by simpa using L1) (by omega) ?_
  refine h2q3m1_ld (a := geo) hS (by simp [frame, Function.update_apply]) (by omega) D.g1 L2 (by omega) ?_
  refine h2q3m1_ld (a := geo) hS (by simp [frame, Function.update_apply]) (by omega) D.g2 L3 (by omega) ?_
  refine h2q3m1_ld (a := geo) hS (by simp [frame, Function.update_apply]) (by omega) D.g3 L4 (by omega) ?_
  refine h2q3m1_ld (a := geo) hS (by simp [frame, Function.update_apply]) (by omega) D.g4 L5 (by omega) ?_
  refine h2q3m1_ld (a := geo) hS (by simp [frame, Function.update_apply]) (by omega) D.g6 L7 (by omega) ?_
  refine h2q3m1_ld (a := pol) hS (by simp [frame, Function.update_apply]) (by omega) (by simpa using D.p0)
    (by simpa using D.lp0) (by omega) ?_
  refine h2q3m1_ld (a := pol) hS (by simp [frame, Function.update_apply]) (by omega) D.p1 D.lp1 (by omega) ?_
  refine h2q3m1_ld (a := r0) hS (by simp [frame, Function.update_apply]) (by omega) D.m2 D.l2 (by omega) ?_
  refine h2q3m1_ld (a := dsc) hS (by simp [frame, Function.update_apply]) (by omega) D.s4 D.ls4 (by omega) ?_
  refine h2q3m1_add (a := g) hS (by simp [frame, Function.update_apply]) (by omega) (by omega) ?_
  refine IEnds.skip (hQ _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
    simp [frame, Function.update_apply]

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `pack`: the code and its run
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- Frame `[b, r, fr]`. Writes the record `[fr+6, rd, ng, grp', rOff, aOff]` at `fr` and returns
`fr`. Registers `3 r₀, 4 grp', 5 rd, 6 ng, 7 rOff, 8 aOff, 9 fr'`. -/
def h2q3mpBody : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 2)) ;; .set 5 (M (v 3 +' k 1)) ;;
  .set 6 (M (v 3 +' k 7)) ;; .set 7 (M (v 3 +' k 9)) ;; .set 8 (M (v 3 +' k 10)) ;;
  .set 9 (v 2 +' k 6) ;; h2q3s7cStores 2 0 [9,5,6,4,7,8] ;; .set 0 (v 2)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3mp_run {b r fr r0 grp rd ng rOff aOff : ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    (hS : Std lim) (hsp : fr+6 ≤ lim.space) (hrf : r+3 ≤ fr) (h0 : r0+11 ≤ fr)
    (m1 : mem (r+1) = r0) (m2 : mem (r+2) = grp) (l1 : ((r+1 : ℕ) : ℤ) ∈ live)
    (l2 : ((r+2 : ℕ) : ℤ) ∈ live)
    (n1 : mem (r0+1) = rd) (n7 : mem (r0+7) = ng) (n9 : mem (r0+9) = rOff)
    (n10 : mem (r0+10) = aOff) (k1 : ((r0+1 : ℕ) : ℤ) ∈ live) (k7 : ((r0+7 : ℕ) : ℤ) ∈ live)
    (k9 : ((r0+9 : ℕ) : ℤ) ∈ live) (k10 : ((r0+10 : ℕ) : ℤ) ∈ live) :
    IEnds lim P d h2q3mpBody ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩ live 200 fun σ' r' =>
      σ'.loc 0 = fr ∧ live ⊆ r' ∧
      Seg σ'.mem fr [((fr+6 : ℕ) : ℤ),(rd : ℤ),(ng : ℤ),(grp : ℤ),(rOff : ℤ),(aOff : ℤ)] ∧
      (∀ i < 6, ((fr+i : ℕ) : ℤ) ∈ r') ∧ ∀ z, (z < fr ∨ fr+6 ≤ z) → σ'.mem z = mem z := by
  have hw := hS.const_le
  unfold h2q3mpBody
  refine h2q3m1_ld (a := r) hS (by simp [frame]) (by omega) m1 l1 (by omega) ?_
  refine h2q3m1_ld (a := r) hS (by simp [frame, Function.update_apply]) (by omega) m2 l2
    (by omega) ?_
  refine h2q3m1_ld (a := r0) hS (by simp [frame, Function.update_apply]) (by omega) n1 k1
    (by omega) ?_
  refine h2q3m1_ld (a := r0) hS (by simp [frame, Function.update_apply]) (by omega) n7 k7
    (by omega) ?_
  refine h2q3m1_ld (a := r0) hS (by simp [frame, Function.update_apply]) (by omega) n9 k9
    (by omega) ?_
  refine h2q3m1_ld (a := r0) hS (by simp [frame, Function.update_apply]) (by omega) n10 k10
    (by omega) ?_
  refine h2q3m1_add (a := fr) hS (by simp [frame, Function.update_apply]) (by omega) (by omega) ?_
  refine IEnds.thenI 37 (h2q3s7c_stores hS 2 [9,5,6,4,7,8] 0 _ live fr ?_ ?_) (by omega) ?_
  · simp [frame, Function.update_apply]
  · simp; omega
  rintro σ2 r2 ⟨hl2, hr2, hc2, ho2⟩
  have hv : IPR lim σ2 r2 (v 2) (fr : ℤ) := IPR.var (by rw [hl2]; simp [frame, Function.update_apply])
  refine IEnds.setL hv (by simp [Expr.cost]) fun σ3 s0 sl sm => ?_
  refine ⟨s0, hr2, ?_, ?_, ?_⟩
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rw [sm]
    have := (hc2 i (by simpa using hi)).1
    rw [Nat.add_zero] at this
    rw [this]
    interval_cases i <;> simp [hl2, frame, Function.update_apply]
  · intro i hi
    have := (hc2 i (by simpa using hi)).2
    rwa [Nat.add_zero] at this
  · intro z hz
    rw [sm, ho2 z (by simpa using hz)]

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `pack`: frame of the dictionary record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

theorem h2q3mp_dictedNat_frame {ps : PlanStage} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {lim : Limits}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {rd frd : ℕ} (h : H2ADictedNat ps D G lim hn source plan b hb mem live rd frd)
    (hSame : ∀ z < frd, mem' z = mem z) (hLive : live ⊆ live') :
    H2ADictedNat ps D G lim hn source plan b hb mem' live' rd frd := by
  obtain ⟨ra, fra, dsc, geo, e, s1, s2, s3, s4, s5, s6, s7⟩ := h
  refine ⟨ra, fra, dsc, geo, e, s1.congr fun i hi => hSame _ (by simp at hi; omega),
    h2q3_dense_mono hLive s2, s3, s4, H2ADictAt.frame s5 (fun z hz => hSame z (by omega)) hLive,
    H2ADictNat.frame s6 (fun z hz => hSame z (by omega)) hLive,
    H2MGeomAt.frame s7 (fun z hz => hSame z (by omega)) hLive⟩

theorem h2q3mp_dicted_frame {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ}
    {G : H2MGeom D hc F T} {lim : Limits} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp}
    {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {rd frd : ℕ}
    (h : H2ADictedAt' C Q ps D hc G lim hn source plan b hb mem live rd frd)
    (hSame : ∀ z < frd, mem' z = mem z) (hLive : live ⊆ live') :
    H2ADictedAt' C Q ps D hc G lim hn source plan b hb mem' live' rd frd := by
  obtain ⟨hF, hNat, hCap, hCell, hReg⟩ := h
  exact ⟨hF, h2q3mp_dictedNat_frame hNat hSame hLive, hCap,
    hCell.frame (fun z hz => hSame z (by
      obtain ⟨ra, fra, dsc, geo, e, -, -, -, h4, -⟩ := hNat
      omega)), hReg⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `pack`: the postcondition from the fill's record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

theorem h2q3mp_tag_lt (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (hreq : ∀ z, D.request z < D.tags) (entC : ∀ τ, (G.fam τ).Cls → ℕ)
    (g : Fin (h2Q3Owner C G sel smp hreq entC).groups) :
    (h2Q3Owner C G sel smp hreq entC).tag g < D.tags :=
  ((Fintype.equivFin _).symm g).2.isLt

theorem h2q3mp_post (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem mem' : ℕ → ℤ) (live live' : Set ℤ) (r fr : ℕ) (o : H2Q3MObj C x hp) (grp' : ℕ)
    (valPtr : Fin o.ng → ℕ) (hRec : o.Rec Q Nb M ε ps lim hn source plan b hb mem live)
    (hf0 : o.fr₀ ≤ r) (hrfr : r+3 ≤ fr) (hGrpIn : H2Q3SIn live 0 r grp' (4*o.ng))
    (hvol : (∑ s, o.O.keys (o.gs s)*o.D.cols) ≤ polyBound h2Q3VolK h2Q3VolK [x.n])
    (hper : ∀ s, Seg mem (grp'+4*s.val) [(o.O.tag (o.gs s) : ℤ),(o.O.entry (o.gs s) : ℤ),
        (o.O.keys (o.gs s) : ℤ),(valPtr s : ℤ)] ∧
      H2Q3SIn live 0 r (valPtr s) (o.O.keys (o.gs s)*o.D.cols) ∧
      ∀ (k : o.O.K (o.gs s)) (c : Fin o.D.cols),
        mem (valPtr s+(o.slot (o.gs s) k).val*o.D.cols+c.val) =
          alignedCompressedOwnerValue o.O.copied o.O.key
            (fun β => mem (o.D.cell (o.O.tag (o.gs s)) (o.D.rank β).val c.val)) (o.gs s) k)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live')
    (hSeg' : Seg mem' fr [((fr+6 : ℕ) : ℤ),(o.rd : ℤ),(o.ng : ℤ),(grp' : ℤ),(o.rOff : ℤ),
      (o.aOff : ℤ)]) (hSpan' : oracleLightDenseSpan live' fr 6) :
    H2Q3OMarg C Q Nb M ε ps lim x hp hn source plan b hb mem' live' fr (fr+6) := by
  obtain ⟨hSeg0, hDense0, hr0fr, hBase, hPolAt, hPolGood, -, hSmpGood, hRoutes, -⟩ := hRec
  obtain ⟨hfrd, hDA, -, -, -⟩ := hBase
  obtain ⟨hinj, -, -, hrO1, hrO2, haO1, haO2, -, hroute, hanc, hcover, -, hsum, hsk⟩ := hRoutes
  have hDA1 := hDA
  obtain ⟨-, -, -, hCell, -⟩ := hDA1
  have hcl : ∀ t i c, t < o.D.tags → i < o.D.count → c < o.D.cols → o.D.cell t i c < o.rd := by
    intro t i c ht hi hc
    have h1 := hCell.1
    unfold H2ADict.cell
    have e1 : o.D.cols*i+c < o.D.cols*o.D.count := by nlinarith
    have e2 : (t+1)*(o.D.cols*o.D.count) ≤ o.D.tags*(o.D.cols*o.D.count) :=
      Nat.mul_le_mul_right _ ht
    nlinarith
  have hDA0 := hDA
  obtain ⟨-, hNat, -, -, -⟩ := hDA0
  obtain ⟨ra, fra, dsc, geo, e, -, -, hfra, hrdfr, -⟩ := hNat
  refine ⟨o.rd, o.frd, o.ng, grp', o.rOff, o.aOff, o.D, o.hc, o.F, o.T, o.G, o.sel, o.entC,
    o.smp, o.hreq, hSeg', hSpan', by omega, le_rfl,
    h2q3mp_dicted_frame hDA (fun z hz => hSame z (by omega)) hLive, hPolGood, hSmpGood,
    o.gs, o.slot, valPtr, o.rl, o.sk, o.rPtr, o.aPtr, ?_⟩
  change H2MTabsAt' o.hc o.O o.gs o.slot valPtr o.rl o.sk o.rPtr o.aPtr mem' live' grp' o.rOff
    o.aOff fr
  obtain ⟨hgi1, hgi2, hgi3⟩ := hGrpIn
  refine ⟨hinj, by omega, h2q3_dense_mono hLive hgi3, by omega, h2q3_dense_mono hLive hrO2,
    by omega, h2q3_dense_mono hLive haO2, fun s => ?_, fun z => ?_, fun z => ?_, hcover, hsum, hsk,
    hvol, fun s => h2Q3Owner_keys_pos C o.G o.sel o.smp o.hreq o.entC (o.gs s),
    h2Q3Owner_query C o.G o.sel o.smp o.hreq o.entC, fun s k c => ?_⟩
  · obtain ⟨p1, ⟨q1, q2, q3⟩, p3⟩ := hper s
    have := s.isLt
    have hcell : ∀ k : o.O.K (o.gs s), ∀ c : Fin o.D.cols,
        valPtr s+(o.slot (o.gs s) k).val*o.D.cols+c.val < valPtr s+o.O.keys (o.gs s)*o.D.cols := by
      intro k c
      have : (o.slot (o.gs s) k).val*o.D.cols+c.val < o.O.keys (o.gs s)*o.D.cols :=
        h2q3_idx_lt (o.slot (o.gs s) k).isLt c.isLt
      omega
    refine ⟨p1.congr fun i hi => hSame _ (by simp at hi; omega), by omega,
      h2q3_dense_mono hLive q3, fun k c => ?_⟩
    rw [hSame _ (by have := hcell k c; omega), p3 k c]
    congr 1
    funext β
    exact (hSame _ (lt_of_lt_of_le (hcl _ _ _ (h2q3mp_tag_lt C o.G o.sel o.smp o.hreq o.entC
      (o.gs s)) (o.D.rank β).isLt c.isLt) (by omega))).symm
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hroute z
    have := z.isLt
    exact ⟨a1.congr fun i hi => hSame _ (by simp at hi; omega),
      a2.congr fun i hi => hSame _ (by simp at hi; omega), by omega,
      h2q3_dense_mono hLive a4, a5, a6⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hanc z
    have := z.isLt
    refine ⟨a1.congr fun i hi => hSame _ (by simp at hi; omega), by omega,
      h2q3_dense_mono hLive a3, a4, a5, fun t => ?_⟩
    obtain ⟨kp, c1, c2, c3, c4, c5⟩ := a6 t
    have := t.isLt
    refine ⟨kp, by rw [hSame (o.aPtr z+2*t.val) (by omega)]; exact c1,
      by rw [hSame (o.aPtr z+2*t.val+1) (by omega)]; exact c2,
      c3.congr fun i hi => hSame _ (by simp at hi; simp only [List.get_eq_getElem] at c4; omega), by omega, h2q3_dense_mono hLive c5⟩
  · obtain ⟨-, q2, -⟩ := hper s
    have := s.isLt
    have hk : k.val*o.D.cols+c.val < o.O.keys (o.gs s)*o.D.cols := h2q3_idx_lt k.isLt c.isLt
    rw [hSame (valPtr s+k.val*o.D.cols+c.val) (by have := q2.2.1; omega)]
    obtain ⟨-, -, p3⟩ := hper s
    have hv := p3 ((o.slot (o.gs s)).symm k) c
    rw [Equiv.apply_symm_apply] at hv
    rw [hv]
    have key := H2ADictCellCap.compressed hCell o.O.copied o.O.key (o.gs s)
      ((o.slot (o.gs s)).symm k) (t := o.O.tag (o.gs s)) (c := c.val)
      (h2q3mp_tag_lt C o.G o.sel o.smp o.hreq o.entC (o.gs s)) c.isLt
    exact key

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `glob` (M1): the counting loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The number of the first `j` sites of row `τ` that are in unit `f`. -/
def h2q3m1Cnt_ (μ : ℕ → ℤ) (partTab sites τ j f : ℕ) : ℕ :=
  ((List.range j).filter fun i => μ (partTab+τ*sites+i) = (f : ℤ)).length

theorem h2q3m1Cnt_succ (μ : ℕ → ℤ) (partTab sites τ j f : ℕ) :
    h2q3m1Cnt_ μ partTab sites τ (j+1) f =
      h2q3m1Cnt_ μ partTab sites τ j f + if μ (partTab+τ*sites+j) = (f : ℤ) then 1 else 0 := by
  unfold h2q3m1Cnt_
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : μ (partTab+τ*sites+j) = (f : ℤ) <;> simp [h]

theorem h2q3m1Cnt_congr {μ μ' : ℕ → ℤ} (partTab sites τ j f : ℕ)
    (h : ∀ i < j, μ' (partTab+τ*sites+i) = μ (partTab+τ*sites+i)) :
    h2q3m1Cnt_ μ' partTab sites τ j f = h2q3m1Cnt_ μ partTab sites τ j f := by
  unfold h2q3m1Cnt_
  congr 1
  refine List.filter_congr fun i hi => ?_
  rw [h i (List.mem_range.mp hi)]

theorem h2q3m1Cnt_le (μ : ℕ → ℤ) (partTab sites τ j f : ℕ) :
    h2q3m1Cnt_ μ partTab sites τ j f ≤ j := by
  unfold h2q3m1Cnt_
  exact (List.length_filter_le _ _).trans (by simp)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3m1_cnt {σ : State} {r : Set ℤ} {base F partTab τ sites : ℕ} (hS : Std lim)
    (l4 : σ.loc 4 = base) (l9 : σ.loc 9 = partTab) (l18 : σ.loc 18 = τ)
    (l30 : σ.loc 30 = sites)
    (hrow : ∀ i < sites, partTab+τ*sites+i < lim.space ∧ ((partTab+τ*sites+i : ℕ) : ℤ) ∈ r ∧
      ∃ f < F, σ.mem (partTab+τ*sites+i) = (f : ℤ))
    (hcell : ∀ f < F, σ.mem (base+f) = 0 ∧ ((base+f : ℕ) : ℤ) ∈ r)
    (hdisj : ∀ i < sites, partTab+τ*sites+i < base ∨ base+F ≤ partTab+τ*sites+i)
    (hsp : base+F ≤ lim.space) (hsites : sites+1 ≤ lim.space) :
    IEnds lim P d (Stmt.for 6 (v 30) h2q3m1Cnt) σ r (80*sites+20) fun σ' r' =>
      (∀ x, x ≠ 6 → x ≠ 19 → σ'.loc x = σ.loc x) ∧ r ⊆ r' ∧
      (∀ f < F, σ'.mem (base+f) = (h2q3m1Cnt_ σ.mem partTab sites τ sites f : ℤ) ∧
        ((base+f : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < base ∨ base+F ≤ z) → σ'.mem z = σ.mem z := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 6 → x ≠ 19 → σ1.loc x = σ.loc x) ∧ r ⊆ r1 ∧
      (∀ f < F, σ1.mem (base+f) = (h2q3m1Cnt_ σ.mem partTab sites τ j f : ℤ) ∧
        ((base+f : ℕ) : ℤ) ∈ r1) ∧
      ∀ z, (z < base ∨ base+F ≤ z) → σ1.mem z = σ.mem z) sites 70 ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x h6 _ => by simp [Function.update_apply, h6], subset_rfl, fun f hf => ?_,
      fun z _ => rfl⟩
    simpa [h2q3m1Cnt_] using hcell f hf
  · rintro j σ1 r1 hj hl6 ⟨hloc, hr, hk, hout⟩
    have a4 : σ1.loc 4 = base := by rw [hloc 4 (by omega) (by omega)]; exact l4
    have a9 : σ1.loc 9 = partTab := by rw [hloc 9 (by omega) (by omega)]; exact l9
    have a18 : σ1.loc 18 = τ := by rw [hloc 18 (by omega) (by omega)]; exact l18
    have a30 : σ1.loc 30 = sites := by rw [hloc 30 (by omega) (by omega)]; exact l30
    obtain ⟨hr1, hr2, f0, hf0, hrv⟩ := hrow j hj
    have hts : τ*sites < lim.space := by omega
    have mrow : σ1.mem (partTab+τ*sites+j) = σ.mem (partTab+τ*sites+j) :=
      hout _ (hdisj j hj)
    have ha : IPR lim σ1 r1 ((v 9 +' (v 18 *' v 30)) +' v 6) ((partTab+τ*sites+j : ℕ) : ℤ) :=
      IPR.addN (IPR.addN (IPR.var a9) (IPR.mulN (IPR.var a18) (IPR.var a30) (cS _ hts.le))
        (cS _ (by omega))) (IPR.var hl6) (cS _ (by omega))
    have hld : IPR lim σ1 r1 (M ((v 9 +' (v 18 *' v 30)) +' v 6)) (f0 : ℤ) :=
      IPR.load ha hr1 (by rw [mrow]; exact hrv) (hr hr2)
    unfold h2q3m1Cnt
    refine IEnds.setI hld (by simp [Expr.cost]) fun σ2 s19 sl sm => ?_
    have hm2 : σ2.mem = σ1.mem := sm
    have b4 : σ2.loc 4 = base := by rw [sl 4 (by omega)]; exact a4
    have hxa : IPR lim σ2 r1 (v 4 +' v 19) ((base+f0 : ℕ) : ℤ) :=
      IPR.addN (IPR.var b4) (IPR.var s19) (cS _ (by omega))
    have hcur : σ2.mem (base+f0) = (h2q3m1Cnt_ σ.mem partTab sites τ j f0 : ℤ) := by
      rw [hm2]; exact (hk f0 hf0).1
    have hle := h2q3m1Cnt_le σ.mem partTab sites τ j f0
    have hld2 : IPR lim σ2 r1 (M (v 4 +' v 19)) (h2q3m1Cnt_ σ.mem partTab sites τ j f0 : ℤ) :=
      IPR.load hxa (by omega) hcur (hk f0 hf0).2
    have hsucc := h2q3m1Cnt_succ σ.mem partTab sites τ j f0
    rw [if_pos hrv] at hsucc
    have hnew : IPR lim σ2 r1 (M (v 4 +' v 19) +' k 1)
        (h2q3m1Cnt_ σ.mem partTab sites τ (j+1) f0 : ℤ) := by
      have e1 : (h2q3m1Cnt_ σ.mem partTab sites τ j f0 : ℤ) + ((1 : ℕ) : ℤ) =
          (h2q3m1Cnt_ σ.mem partTab sites τ (j+1) f0 : ℤ) := by rw [hsucc]; push_cast; ring
      refine (IPR.add hld2 (IPR.const (n := 1) (by omega)) ?_).eq e1
      rw [abs_of_nonneg (by positivity)]
      push_cast
      have : ((h2q3m1Cnt_ σ.mem partTab sites τ j f0 : ℕ) : ℤ) + 1 ≤ lim.space := by
        exact_mod_cast (by omega)
      linarith
    refine IEnds.storeL (b := base+f0) hxa hnew (by omega) (by simp [Expr.cost]) ?_
    intro σ4 hl hm hm'
    refine ⟨by simp [hl, sl 6 (by omega), hl6], fun x h6 h19 => ?_, hr.trans (fun z hz => Set.mem_insert_of_mem _ hz),
      fun f hf => ?_, fun z hz => ?_⟩
    · simp [Function.update_apply, h6, hl, sl x h19, hloc x h6 h19]
    · by_cases hff : f = f0
      · rw [hff]; exact ⟨hm, Set.mem_insert _ _⟩
      · have hs2 := h2q3m1Cnt_succ σ.mem partTab sites τ j f
        rw [if_neg (by rw [hrv]; exact_mod_cast Ne.symm hff), add_zero] at hs2
        rw [hm' _ (by omega), hm2, hs2]
        exact ⟨(hk f hf).1, Set.mem_insert_of_mem _ (hk f hf).2⟩
    · rw [hm' z (by omega), hm2]; exact hout z hz
  · intro σ1 r1 hl6 ⟨hloc, hr, hk, hout⟩
    exact ⟨hloc, hr, hk, hout⟩
  · intro j σ1 r1 hj hl6 ⟨hloc, hr, hk, hout⟩
    exact ⟨trivial, by simpa [Expr.val] using (hloc 30 (by omega) (by omega)).trans l30, trivial⟩
  · exact cS _ (by omega)
  · simp [Expr.cost]; nlinarith

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `glob` (M1): the loop over the partition rows
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3m1_tau {σ : State} {r : Set ℤ} {nTab F T partTab sites : ℕ} (hS : Std lim)
    (l7 : σ.loc 7 = F) (l8 : σ.loc 8 = T) (l9 : σ.loc 9 = partTab) (l14 : σ.loc 14 = nTab)
    (l30 : σ.loc 30 = sites)
    (hrow : ∀ τ < T, ∀ i < sites, partTab+τ*sites+i < nTab ∧
      ((partTab+τ*sites+i : ℕ) : ℤ) ∈ r ∧ ∃ f < F, σ.mem (partTab+τ*sites+i) = (f : ℤ))
    (hsp : nTab+T*F ≤ lim.space) (hT : T ≤ lim.space) (hF : F ≤ lim.space)
    (hsites : sites+1 ≤ lim.space) :
    IEnds lim P d (Stmt.for 18 (v 8) h2q3m1Tau) σ r (120*(T*(F+sites+1))+20) fun σ' r' =>
      (∀ x, x ≠ 18 → x ≠ 4 → x ≠ 5 → x ≠ 6 → x ≠ 19 → σ'.loc x = σ.loc x) ∧ r ⊆ r' ∧
      (∀ τ < T, ∀ f < F, σ'.mem (nTab+τ*F+f) = (h2q3m1Cnt_ σ.mem partTab sites τ sites f : ℤ) ∧
        ((nTab+τ*F+f : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < nTab ∨ nTab+T*F ≤ z) → σ'.mem z = σ.mem z := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  refine IEnds.for (fun j σ1 r1 =>
      (∀ x, x ≠ 18 → x ≠ 4 → x ≠ 5 → x ≠ 6 → x ≠ 19 → σ1.loc x = σ.loc x) ∧ r ⊆ r1 ∧
      (∀ τ < j, ∀ f < F, σ1.mem (nTab+τ*F+f) = (h2q3m1Cnt_ σ.mem partTab sites τ sites f : ℤ) ∧
        ((nTab+τ*F+f : ℕ) : ℤ) ∈ r1) ∧
      ∀ z, (z < nTab ∨ nTab+j*F ≤ z) → σ1.mem z = σ.mem z) T (20*F+80*sites+100) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x h18 _ _ _ _ => by simp [Function.update_apply, h18], subset_rfl,
      fun τ hτ => by omega, fun z hz => rfl⟩
  · rintro j σ1 r1 hj hl18 ⟨hloc, hr, hk, hout⟩
    have a7 : σ1.loc 7 = F := by rw [hloc 7 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l7
    have a9 : σ1.loc 9 = partTab := by rw [hloc 9 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l9
    have a14 : σ1.loc 14 = nTab := by rw [hloc 14 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l14
    have a30 : σ1.loc 30 = sites := by rw [hloc 30 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l30
    have hjF : j*F+F ≤ T*F := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
    have hjF' : j*F ≤ T*F := by omega
    have hmul : IPR lim σ1 r1 (v 18 *' v 7) ((j*F : ℕ) : ℤ) :=
      IPR.mulN (IPR.var hl18) (IPR.var a7) (cS _ (by omega))
    have hbase : IPR lim σ1 r1 (v 14 +' (v 18 *' v 7)) ((nTab+j*F : ℕ) : ℤ) :=
      IPR.addN (IPR.var a14) hmul (cS _ (by omega))
    unfold h2q3m1Tau
    refine IEnds.setI hbase (by simp [Expr.cost]) fun σ2 s4 sl2 sm2 => ?_
    have hm2 : σ2.mem = σ1.mem := sm2
    refine IEnds.setI (z := (F : ℤ)) (IPR.var (by rw [sl2 7 (by omega)]; exact a7))
      (by simp [Expr.cost]) fun σ3 s5 sl3 sm3 => ?_
    have hm3 : σ3.mem = σ1.mem := sm3.trans hm2
    have b4 : σ3.loc 4 = nTab+j*F := by rw [sl3 4 (by omega)]; exact s4
    have b9 : σ3.loc 9 = partTab := by rw [sl3 9 (by omega), sl2 9 (by omega)]; exact a9
    have b30 : σ3.loc 30 = sites := by rw [sl3 30 (by omega), sl2 30 (by omega)]; exact a30
    have b18 : σ3.loc 18 = j := by rw [sl3 18 (by omega), sl2 18 (by omega)]; exact hl18
    have b30' := b30
    refine IEnds.thenI (20*F+20)
      (h2q3m6_zero (xa := nTab+j*F) (nin := F) hS b4 s5 (by omega)) (by simp [Expr.cost]; omega) ?_
    rintro σ4 r4 ⟨l4, hr4, hz4, ho4⟩
    have m4 : ∀ z, z < nTab → σ4.mem z = σ.mem z := fun z hz =>
      (ho4 z (Or.inl (by omega))).trans (by rw [hm3]; exact hout z (Or.inl hz))
    have e1 : (j+1)*F = j*F+F := by ring
    have fr3 : ∀ y, y ≠ 4 → y ≠ 5 → σ3.loc y = σ1.loc y := fun y h4 h5 => by
      rw [sl3 y h5, sl2 y h4]
    refine (h2q3m1_cnt (σ := σ4) (r := r4) (base := nTab+j*F) (F := F) (partTab := partTab)
      (τ := j) (sites := sites) hS ?_ ?_ ?_ ?_ ?_ hz4 ?_ (by omega) hsites).mono (by simp [Expr.cost]; omega) ?_
    · rw [l4 4 (by omega)]; exact b4
    · rw [l4 9 (by omega)]; exact b9
    · rw [l4 18 (by omega)]; exact b18
    · rw [l4 30 (by omega)]; exact b30
    · intro i hi
      obtain ⟨h1, h2, f0, hf0, h3⟩ := hrow j hj i hi
      refine ⟨by omega, hr4 (hr h2), f0, hf0, ?_⟩
      rw [m4 _ (by omega)]; exact h3
    · intro i hi
      have := (hrow j hj i hi).1
      left; omega
    · rintro σ5 r5 ⟨l5, hr5, hc5, ho5⟩
      have hd : ∀ z, (z < nTab+j*F ∨ nTab+j*F+F ≤ z) → σ5.mem z = σ1.mem z := fun z hz =>
        (ho5 z hz).trans ((ho4 z hz).trans (by rw [hm3]))
      refine ⟨by simp [l5 18 (by omega) (by omega), l4 18 (by omega), b18], ?_⟩
      refine ⟨fun x h18 h4 h5 h6 h19 => ?_, hr.trans (hr4.trans hr5), fun τ hτ f hf => ?_,
        fun z hz => ?_⟩
      · simp only [Function.update_apply, if_neg h18]
        rw [l5 x h6 h19, l4 x h6, fr3 x h4 h5, hloc x h18 h4 h5 h6 h19]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hτ with hτ | rfl
        · have hlt : nTab+τ*F+f < nTab+j*F := by
            have : (τ+1)*F ≤ j*F := Nat.mul_le_mul_right _ hτ
            nlinarith
          obtain ⟨c1, c2⟩ := hk τ hτ f hf
          exact ⟨by rw [hd _ (Or.inl hlt)]; exact c1, hr5 (hr4 c2)⟩
        · obtain ⟨c1, c2⟩ := hc5 f hf
          have hc : h2q3m1Cnt_ σ4.mem partTab sites τ sites f =
              h2q3m1Cnt_ σ.mem partTab sites τ sites f :=
            h2q3m1Cnt_congr (μ := σ.mem) (μ' := σ4.mem) _ _ _ _ _ fun i hi => by
              have := (hrow _ hj i hi).1
              exact m4 _ (by omega)
          exact ⟨by rw [c1, hc], c2⟩
      · rw [hd z (by omega)]; exact hout z (by omega)
  · intro σ1 r1 hl18 ⟨hloc, hr, hk, hout⟩
    exact ⟨hloc, hr, hk, hout⟩
  · intro j σ1 r1 hj hl18 ⟨hloc, hr, hk, hout⟩
    exact ⟨trivial, by simpa [Expr.val] using (hloc 8 (by omega) (by omega) (by omega) (by omega) (by omega)).trans l8, trivial⟩
  · exact cS _ (by omega)
  · simp [Expr.cost]; nlinarith

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `glob` (M1): the procedure, on abstract data
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3m1_run {addr r0 g rd dsc geo pol sites F T L nmax partTab unitTab NC cat polTab anchor : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} (hP : P[addr]? = some h2q3m1Body) (hS : Std lim)
    (D : H2q3m1D lim μ r r0 g rd dsc geo pol sites F T L nmax partTab unitTab NC cat polTab anchor)
    (hrow : ∀ τ < T, ∀ i < sites, partTab+τ*sites+i < g ∧
      ((partTab+τ*sites+i : ℕ) : ℤ) ∈ r ∧ ∃ f < F, μ (partTab+τ*sites+i) = (f : ℤ))
    (hsites : sites+1 ≤ lim.space) :
    IMeets lim P addr d [(r0 : ℤ),(g : ℤ)] μ r (1000*(T*(F+sites+1)+1))
      (fun _ μ' r' => (∀ z, (z < g ∨ g+(10+T*F) ≤ z) → μ' z = μ z) ∧ r ⊆ r' ∧
        Seg μ' g [(T : ℤ),(F : ℤ),(L : ℤ),(nmax : ℤ),(NC : ℤ),(unitTab : ℤ),((g+10 : ℕ) : ℤ),
          (cat : ℤ),(polTab : ℤ),(anchor : ℤ)] ∧ oracleLightDenseSpan r' g 10 ∧
        ∀ τ < T, ∀ f < F, μ' (g+10+τ*F+f) = (h2q3m1Cnt_ μ partTab sites τ sites f : ℤ) ∧
          ((g+10+τ*F+f : ℕ) : ℤ) ∈ r') := by
  have hw := hS.const_le
  have hsp := D.sp
  refine IMeets.of_body hP ?_
  unfold h2q3m1Body
  refine IEnds.thenI 100 (h2q3m1_load hS D (Q := fun σ' r' => r' = r ∧ σ'.mem = μ ∧
      σ'.loc 0 = r0 ∧ σ'.loc 1 = g ∧ σ'.loc 7 = F ∧ σ'.loc 8 = T ∧ σ'.loc 9 = partTab ∧
      σ'.loc 30 = sites ∧ σ'.loc 10 = L ∧ σ'.loc 11 = nmax ∧ σ'.loc 12 = NC ∧
      σ'.loc 13 = unitTab ∧ σ'.loc 14 = ((g+10 : ℕ) : ℤ) ∧ σ'.loc 15 = cat ∧ σ'.loc 16 = polTab ∧
      σ'.loc 17 = anchor)
    fun σ' m a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 =>
      ⟨rfl, m, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩) (by omega) ?_
  rintro σ1 r1 ⟨rfl, m1, a0, a1, a7, a8, a9, a30, a10, a11, a12, a13, a14, a15, a16, a17⟩
  refine IEnds.thenI 61 (h2q3s7c_stores hS 1 [8,7,10,11,12,13,14,15,16,17] 0 σ1 r1 g a1
    (by simp; omega)) (by omega) ?_
  rintro σ2 r2 ⟨hl2, hr2, hc2, ho2⟩
  have hrow' : ∀ τ < T, ∀ i < sites, partTab+τ*sites+i < g+10 ∧
      ((partTab+τ*sites+i : ℕ) : ℤ) ∈ r2 ∧ ∃ f < F, σ2.mem (partTab+τ*sites+i) = (f : ℤ) := by
    intro τ hτ i hi
    obtain ⟨h1, h2, f0, hf0, h3⟩ := hrow τ hτ i hi
    exact ⟨by omega, hr2 h2, f0, hf0, by rw [ho2 _ (Or.inl h1), m1]; exact h3⟩
  have key := h2q3m1_tau (P := P) (d := d) (σ := σ2) (r := r2) (nTab := g+10) (F := F) (T := T)
    (partTab := partTab) (sites := sites) hS (by rw [hl2]; exact a7) (by rw [hl2]; exact a8)
    (by rw [hl2]; exact a9) (by rw [hl2]; simpa using a14) (by rw [hl2]; exact a30) hrow'
    (by omega) D.hT D.hF hsites
  refine key.mono (by omega) ?_
  rintro σ3 r3 ⟨-, hr3, hc3, ho3⟩
  have hnc : ∀ τ < T, ∀ f < F,
      h2q3m1Cnt_ σ2.mem partTab sites τ sites f = h2q3m1Cnt_ μ partTab sites τ sites f := by
    intro τ hτ f hf
    refine h2q3m1Cnt_congr _ _ _ _ _ fun i hi => ?_
    obtain ⟨h1, -⟩ := hrow τ hτ i hi
    rw [ho2 _ (Or.inl h1), m1]
  refine ⟨fun z hz => ?_, hr2.trans hr3, ?_, ?_, fun τ hτ f hf => ?_⟩
  · rw [ho3 z (by omega), ho2 z (by simp; omega), m1]
  · intro i hi
    have hi' : i < 10 := by simpa using hi
    have e := (hc2 i (by simpa using hi')).1
    rw [Nat.add_zero] at e
    rw [ho3 (g+i) (Or.inl (by omega)), e]
    interval_cases i <;> simp [a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, hl2]
  · exact h2q3m6_span_of fun i hi => hr3 (by
      have := (hc2 i (by simpa using hi)).2
      rwa [Nat.add_zero] at this)
  · obtain ⟨c1, c2⟩ := hc3 τ hτ f hf
    exact ⟨by rw [c1, hnc τ hτ f hf], c2⟩

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `glob` (M1): the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5
  APSP.PriceCertificate

noncomputable section

theorem h2q3m1_seg_get {mem : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg mem a l) (i : ℕ)
    (hi : i < l.length) : mem (a+i) = l[i] := h i hi

set_option maxHeartbeats 1000000 in
theorem h2q3m1_spec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (A : H2Q3MAddr) (P : Program)
    (hP : P[A.glob]? = some h2q3m1Body) : H2Q3MGlobSpec C Q Nb M ε ps 1000 A P := by
  intro lim d x _ hp o mem live g hEnv hS hd hfr hg
  obtain ⟨hn, source, plan, b, hb, hRec⟩ := hEnv
  obtain ⟨hSeg0, hDense0, hr0fr, hBase, hPolAt, -, -, -, -, hNC⟩ := hRec
  obtain ⟨hfrd, hDA, hLn, hCat, -⟩ := hBase
  obtain ⟨hF0, hNat, -, -, -⟩ := hDA
  obtain ⟨ra, fra, dsc, geo, e, hSegR, hDenseR, -, hrdfr, -, hDNat, hGeo⟩ := hNat
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hDSeg, hDDense, hDle, -⟩ := hDNat
  obtain ⟨L', nmax', partTab, pickTab, unitTab, hGSeg, hGDense, hGle, hGfam, hGpart, hGrows,
    hGunit, -, hGp1, hGp2, -, -, hGu1, hGu2⟩ := hGeo
  obtain ⟨polTab, entTab, hPSeg, hPDense, hPle, hPNC, hPt1, hPt2, hPe1, hPe2, hPcls⟩ := hPolAt
  have hT0 : 0 < o.T := (o.G.pick (fun _ => none)).pos
  have hTF : o.T ≤ o.T*o.F := Nat.le_mul_of_pos_right _ hF0
  have hFT : o.F ≤ o.T*o.F := Nat.le_mul_of_pos_left _ hT0
  have hsT : h2QSites x hp ≤ o.T*h2QSites x hp := Nat.le_mul_of_pos_left _ hT0
  obtain ⟨hr11, hr0⟩ : o.r₀+11 ≤ o.fr₀ ∧ o.fr₀ ≤ g := ⟨hr0fr, hfr⟩
  have hSp : ∀ i, i < 11 → ((o.r₀+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hDense0 i hi
  have hSd : ∀ i, i < 4 → ((o.rd+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hDenseR i hi
  have hSs : ∀ i, i < 9 → ((dsc+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hDDense i hi
  have hSg : ∀ i, i < 7 → ((geo+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hGDense i hi
  have hSq : ∀ i, i < 3 → ((o.pol+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hPDense i hi
  have D : H2q3m1D lim mem live o.r₀ g o.rd dsc geo o.pol (h2QSites x hp) o.F o.T L' nmax'
      partTab unitTab o.NC o.cat polTab o.D.anchor :=
    { sp := by omega, hT := by omega, hF := by omega
      hs := by omega
      b0 := by omega, bd := by omega, bs := by omega, bg := by omega, bp := by omega
      m1 := by simpa using h2q3m1_seg_get hSeg0 1 (by simp)
      m2 := by simpa using h2q3m1_seg_get hSeg0 2 (by simp)
      m5 := by simpa using h2q3m1_seg_get hSeg0 5 (by simp)
      d2 := by simpa using h2q3m1_seg_get hSegR 2 (by simp)
      d3 := by simpa using h2q3m1_seg_get hSegR 3 (by simp)
      s0 := by simpa using h2q3m1_seg_get hDSeg 0 (by simp)
      s4 := by simpa using h2q3m1_seg_get hDSeg 4 (by simp)
      g0 := by simpa using h2q3m1_seg_get hGSeg 0 (by simp)
      g1 := by simpa using h2q3m1_seg_get hGSeg 1 (by simp)
      g2 := by simpa using h2q3m1_seg_get hGSeg 2 (by simp)
      g3 := by simpa using h2q3m1_seg_get hGSeg 3 (by simp)
      g4 := by simpa using h2q3m1_seg_get hGSeg 4 (by simp)
      g6 := by simpa using h2q3m1_seg_get hGSeg 6 (by simp)
      p0 := by simpa using h2q3m1_seg_get hPSeg 0 (by simp)
      p1 := by simpa using h2q3m1_seg_get hPSeg 1 (by simp)
      l1 := hSp 1 (by norm_num), l2 := hSp 2 (by norm_num), l5 := hSp 5 (by norm_num)
      ld2 := hSd 2 (by norm_num), ld3 := hSd 3 (by norm_num)
      ls0 := by simpa using hSs 0 (by norm_num), ls4 := hSs 4 (by norm_num)
      lg := hSg
      lp0 := by simpa using hSq 0 (by norm_num), lp1 := hSq 1 (by norm_num) }
  have hrows : ∀ τ < o.T, ∀ i < h2QSites x hp, partTab+τ*h2QSites x hp+i < g ∧
      ((partTab+τ*h2QSites x hp+i : ℕ) : ℤ) ∈ live ∧
      ∃ f < o.F, mem (partTab+τ*h2QSites x hp+i) = (f : ℤ) := by
    intro τ hτ i hi
    have hlt := h2q3_idx_lt hτ hi
    refine ⟨by omega, ?_, ?_⟩
    · have := h2q3m6_span_mem hGp2 (τ*h2QSites x hp+i) hlt
      rwa [← Nat.add_assoc] at this
    · obtain ⟨f, hf⟩ := hGpart ⟨τ, hτ⟩ ⟨i, hi⟩
      exact ⟨f.val, f.isLt, hf⟩
  obtain ⟨body, hbody, hE⟩ := h2q3m1_run (addr := A.glob) (d := d) hP hS D hrows (by omega)
  have hL : L' = o.L := by
    have τ0 := o.G.pick (fun _ => none)
    exact ((hGfam τ0).1).symm.trans (hLn τ0).1
  have hnm : nmax' = o.nmax := by
    have τ0 := o.G.pick (fun _ => none)
    exact ((hGfam τ0).2).symm.trans (hLn τ0).2
  subst hL hnm
  refine ⟨body, hbody, hE.mono (le_of_eq (by rw [show o.F + h2QSites x hp + 1 =
      h2QSites x hp + o.F + 1 by omega])) ?_⟩
  rintro σ' r' ⟨hout, hr, hSeg', hDn, hcnt⟩
  have hSame : ∀ z < g, σ'.mem z = mem z := fun z hz => hout z (Or.inl hz)
  refine ⟨fun z hz => hout z hz, hr, o.L, o.nmax, unitTab, g+10, o.cat, polTab, hSeg',
    ⟨Nat.zero_le _, by omega, hDn⟩, hGfam, hNC, fun τ f => ?_, ⟨Nat.zero_le _, by omega,
      h2q3_dense_mono hr hGu2⟩, fun τ f => ?_, ⟨Nat.zero_le _, by omega, ?_⟩,
    h2q3s7c_catAt_frame hCat (fun z hz => hSame z (by omega)) hr (by omega), fun τ c hv f => ?_,
    ⟨Nat.zero_le _, by omega, h2q3_dense_mono hr hPt2⟩⟩
  · refine (hGunit τ f).congr fun i hi => hSame _ ?_
    have := h2q3_idx_lt τ.isLt f.isLt
    simp at hi
    have : (τ.val*o.F+f.val)*(o.L+2)+(o.L+2) ≤ o.T*o.F*(o.L+2) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  · have e : h2q3m1Cnt_ mem partTab (h2QSites x hp) τ.val (h2QSites x hp) f.val =
        ((o.G.fam τ).U f).n := (hGrows τ f).1
    rw [(hcnt τ.val τ.isLt f.val f.isLt).1, e]
  · refine h2q3m6_span_of fun i hi => ?_
    have h1 := (hcnt (i/o.F) (by
      rw [Nat.div_lt_iff_lt_mul hF0]; exact hi) (i%o.F) (Nat.mod_lt _ hF0)).2
    rwa [show g+10+i/o.F*o.F+i%o.F = g+10+i by
      have := Nat.div_add_mod' i o.F; omega] at h1
  · obtain ⟨e1, e2⟩ := hPcls τ c hv
    have hk : h2Q3ClsCode (o.G.fam τ) c < o.NC :=
      lt_of_lt_of_le (h2q3s7c_clsCode_lt (o.G.fam τ) c) (hPNC τ)
    have i1 := h2q3_idx_lt τ.isLt hk
    refine (e2 f).congr fun i hi => hSame _ ?_
    have := h2q3_idx_lt i1 f.isLt
    simp at hi
    have : ((τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) c)*o.F+f.val)*2+2 ≤ o.T*o.NC*o.F*2 := by omega
    omega

def h2q3m1Part (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) :
    H2Q3MPart 1 (fun A _ => A.glob) (fun _ _ => True) (H2Q3MGlobSpec C Q Nb M ε ps 1000) where
  lib _ := [h2q3m1Body]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _
    have hA : A.glob = base := by simpa using hown 0
    have hP : P[A.glob]? = some h2q3m1Body := by
      rw [hA]; simpa using hinst 0 (by simp)
    exact h2q3m1_spec C Q Nb M ε ps A P hP

/-- (M1, S) -/
theorem h2Q3M_m1_glob_done : stub_pi% @h2Q3M_m1_glob.stmt :=
  fun C Q Nb M ε ps => ⟨1000, ⟨h2q3m1Part C Q Nb M ε ps⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `pack`: the stage
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The pack stage: one constant-size record. -/
def h2q3mpStage (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) :
    H2QStage (H2Q3MVals C Q Nb M ε ps) (H2Q3OMarg C Q Nb M ε ps) where
  lib _ := [h2q3mpBody]
  entry := 0
  K := 200
  N := 0
  g := fun _ => 0
  need _ := ⟨100, 6, 1⟩
  need_poly := ⟨7, 0, fun pars => ⟨by simp [polyBound], by simp [polyBound], by simp [polyBound]⟩⟩
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨o, grp', valPtr, hRec, hf0, hSeg, hSpan, hrfr, hGrpIn, hvol, hper⟩ := hPre
    have hRec0 := hRec
    obtain ⟨hSeg0, hDense0, hr0fr, -⟩ := hRec0
    have hw : (100 : ℤ) ≤ lim.word := by have := hNeed.word; simpa using this
    have hcells : fr+6 ≤ lim.space := hNeed.cells
    have hS : Std lim := ⟨hNeed.space, hw⟩
    have hbody : P[base+0]? = some h2q3mpBody := by
      rw [hInst 0 (by simp)]; simp
    have key := h2q3mp_run (P := P) (d := d) (b := b) (r := r) (fr := fr) (r0 := o.r₀)
      (grp := grp') (rd := o.rd) (ng := o.ng) (rOff := o.rOff) (aOff := o.aOff) (mem := mem)
      (live := live) hS hcells hrfr (by omega)
      (by simpa using h2q3m1_seg_get hSeg 1 (by simp))
      (by simpa using h2q3m1_seg_get hSeg 2 (by simp))
      (h2q3m6_span_mem hSpan 1 (by norm_num)) (h2q3m6_span_mem hSpan 2 (by norm_num))
      (by simpa using h2q3m1_seg_get hSeg0 1 (by simp))
      (by simpa using h2q3m1_seg_get hSeg0 7 (by simp))
      (by simpa using h2q3m1_seg_get hSeg0 9 (by simp))
      (by simpa using h2q3m1_seg_get hSeg0 10 (by simp))
      (h2q3m6_span_mem hDense0 1 (by norm_num)) (h2q3m6_span_mem hDense0 7 (by norm_num))
      (h2q3m6_span_mem hDense0 9 (by norm_num)) (h2q3m6_span_mem hDense0 10 (by norm_num))
    obtain ⟨σ', t, live', hex, ht, hl0, hLive, hSeg', hSp', hout⟩ := key
    have hSame : ∀ z < fr, σ'.mem z = mem z := fun z hz => hout z (Or.inl hz)
    have hSpan' : oracleLightDenseSpan live' fr 6 := h2q3m6_span_of fun i hi => hSp' i hi
    refine ⟨h2q3mpBody, by simpa using hbody, σ', t, live', fr, fr+6, ?_, hex, hl0, le_rfl,
      by omega, le_rfl, ?_, ?_, hSame,
      h2q3mp_post C Q Nb M ε ps lim hn source plan b hb mem σ'.mem live live' r fr o grp' valPtr
        hRec hf0 hrfr hGrpIn hvol hper hSame hLive hSeg' hSpan'⟩
    · unfold h2Clock
      have := Nat.le_mul_of_pos_right 200 (Nat.succ_pos (h2Env (foldedScratchOracleTask.pars x)))
      have h2 : t ≤ 200 := ht
      show t ≤ 200*(h2Env (foldedScratchOracleTask.pars x)+1)+_
      omega
    · simpa using h2q3m1_seg_get hSeg' 0 (by simp)
    · simpa using hSp' 0 (by norm_num)

/-- (pack, native S) -/
theorem frontierH2Q3M_pack_done : stub_pi% @frontierH2Q3M_pack.stmt :=
  fun C Q Nb M ε ps => ⟨h2q3mpStage C Q Nb M ε ps⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` (M10): fixed program and formats of the sub-skeleton

**Library** at `b = A.run`: `b` MAIN, `b+1` COPY' (`h2q3m9Body`, the proved M9 body, with a
disjointness spec instead of `top ≤ vp`), `b+2` RHO, `b+3` NTAB, `b+4` ZERO (the M3 leaves).
All other blocks are **inline** in MAIN: the run is called at depth `d` with only `d+4 ≤ depth`,
and `kron` needs three levels, so `kron`, `copy`, `keyTab` must be called from MAIN's own body.

**Registers of MAIN** (frame `0 r₀, 1 s₀, 2 s₁, 3 us, 4 grp', 5 a, 6 w`):
`7 rd, 8 ra, 9 dsc, 10 geo, 11 count, 12 cols, 13 tags, 14 bank, 15 sites, 16 F, 17 grp, 18 pol,
19 smpT, 20 NC` (HDR); `21 desc₀, 22 τ, 23 code, 24 L, 25 sbt` (CLS); `26 rr, 27 bw, 28 bi, 29 sm,
30 kt₀` (LAY); `31 IN` (DIMS); `32 um₀, 33 sc, 34 OUT, 35 V, 36 a₁, 37 a₂` (SETUP); `38 flag`;
`39` sink; `40–52` DIMS/UNITS temporaries; `56–70` BLOCKS/TAGBLK/COPYS; `71–79` RECS (`72` = end).

**Layout** from `w` (`h2q3mrLay`): `rr` (3 sums), `bw` (`count·F`, then `sites` bases scratch), `bi`
(`count`), `sm` (`8F`: `dp` din-for-kron, `dq` dout, `dz` din copy, `tp` `[um,cat,dout]`, `ktp`
`[kt,5^n]`), `kt₀` (key tables `Σ cat·5^n`; also the NTAB scratch during DIMS), `um₀` (maps
`Σ din·cat`), `sc` (unit scratch `Σ h2Q3MScr`), `a₁`, `a₂` (ping-pong buffers of `V = max(in,out)`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-! ## The program -/

section Code

variable (A : H2Q3MAddr)

/-- HDR: the routes, dictionary, descriptor and geometry records. -/
def h2q3mrHdr : Stmt :=
  .set 7 (M (v 0 +' k 1)) ;; .set 8 (M (v 7 +' k 1)) ;; .set 9 (M (v 7 +' k 2)) ;;
  .set 10 (M (v 7 +' k 3)) ;; .set 11 (M (v 8 +' k 5)) ;; .set 12 (M (v 8 +' k 4)) ;;
  .set 13 (M (v 8 +' k 3)) ;; .set 14 (M (v 8 +' k 2)) ;; .set 15 (M (v 9)) ;;
  .set 16 (M (v 10)) ;; .set 17 (M (v 0 +' k 8)) ;; .set 18 (M (v 0 +' k 5)) ;;
  .set 19 (M (v 0 +' k 6)) ;; .set 20 (M (v 18))

/-- CLS: the class of record `s₀` (its descriptor), `L`, the sample pointers `sbt`. -/
def h2q3mrCls : Stmt :=
  .set 21 (M (v 17 +' k 5 *' v 1 +' k 3)) ;; .set 22 (M (v 21)) ;; .set 23 (M (v 21 +' k 1)) ;;
  .set 24 (M (v 3 +' k 2)) ;; .set 25 (v 19 +' (v 22 *' v 20 +' v 23) *' v 16)

/-- LAY: the fixed part of the layout. -/
def h2q3mrLayS : Stmt :=
  .set 26 (v 6) ;; .set 27 (v 6 +' k 4) ;; .set 28 (v 27 +' v 11 *' v 16 +' v 15) ;;
  .set 29 (v 28 +' v 11) ;; .set 30 (v 29 +' k 8 *' v 16)

/-- DIMS: per unit `din` (`RHO`, `NTAB`, as M3's `PA`), `cat`, `5^n`; the sums `K, M, Sc` at `rr`;
`IN = Π din` (`0` if some `din = 0`). -/
def h2q3mrDims : Stmt :=
  .set 48 (k 0) ;; .set 49 (k 0) ;; .set 50 (k 0) ;; .set 51 (k 1) ;; .set 52 (k 0) ;;
  .set 41 (v 3) ;;
  Stmt.for 40 (v 16) (
    .set 42 (M (v 41)) ;; .set 43 (M (v 41 +' k 5)) ;;
    .call (A.run+2) [v 41] 44 ;;
    .call (A.run+3) [v 30, v 42] 39 ;;
    .set 45 (k 0) ;;
    .ite (.lt (v 44) (v 42 +' k 1)) (.set 45 (M (v 30 +' v 42 *' (v 42 +' k 2) +' v 44 +' k 1))) .skip ;;
    .set 46 (k 1) ;; Stmt.for 47 (v 42) (.set 46 (v 46 *' k 5)) ;;
    .store (v 29 +' v 40) (v 45) ;; .store (v 29 +' k 2 *' v 16 +' v 40) (v 45) ;;
    .store (v 29 +' k 3 *' v 16 +' k 3 *' v 40 +' k 1) (v 43) ;;
    .store (v 29 +' k 6 *' v 16 +' k 2 *' v 40 +' k 1) (v 46) ;;
    .set 48 (v 48 +' v 43 *' v 46) ;; .set 49 (v 49 +' v 45 *' v 43) ;;
    .set 50 (v 50 +' ((v 42 +' k 2) *' (v 42 +' k 2) +' k 4 *' (v 42 +' v 24 +' k 4) +' k 16)) ;;
    .ite (.lt (v 45) (k 1)) (.set 52 (k 1)) (.ite (.lt (k 0) (v 52)) .skip (.set 51 (v 51 *' v 45))) ;;
    .set 41 (v 41 +' (k 14 +' k 3 *' v 24))) ;;
  .store (v 26) (v 48) ;; .store (v 26 +' k 1) (v 49) ;; .store (v 26 +' k 2) (v 50) ;;
  .ite (.lt (k 0) (v 52)) (.set 31 (k 0)) (.set 31 (v 51))

/-- UNITS: per unit `keyTab` (returns `dout`) and `umap`; the tables `dq`, `tp`, `ktp`;
`OUT = Π dout` (`0` if some `dout = 0`). -/
def h2q3mrUnits : Stmt :=
  .set 41 (v 3) ;; .set 42 (v 30) ;; .set 43 (v 32) ;; .set 45 (k 1) ;; .set 46 (k 0) ;;
  Stmt.for 40 (v 16) (
    .set 47 (M (v 29 +' k 3 *' v 16 +' k 3 *' v 40 +' k 1)) ;;
    .set 48 (M (v 29 +' k 6 *' v 16 +' k 2 *' v 40 +' k 1)) ;;
    .set 49 (M (v 29 +' v 40)) ;; .set 50 (M (v 25 +' v 40)) ;;
    .call A.keyTab [v 41, v 50, v 42, v 33] 44 ;;
    .store (v 29 +' v 16 +' v 40) (v 44) ;;
    .store (v 29 +' k 3 *' v 16 +' k 3 *' v 40) (v 43) ;;
    .store (v 29 +' k 3 *' v 16 +' k 3 *' v 40 +' k 2) (v 44) ;;
    .store (v 29 +' k 6 *' v 16 +' k 2 *' v 40) (v 42) ;;
    .call A.umap [v 41, v 42, v 43, v 33] 39 ;;
    .ite (.lt (v 44) (k 1)) (.set 46 (k 1)) .skip ;;
    .set 42 (v 42 +' v 47 *' v 48) ;; .set 43 (v 43 +' v 49 *' v 47) ;;
    .set 41 (v 41 +' (k 14 +' k 3 *' v 24))) ;;
  .ite (.lt (k 0) (v 46)) (.set 34 (k 0))
    (.set 34 (k 1) ;; Stmt.for 40 (v 16) (.set 34 (v 34 *' M (v 29 +' v 16 +' v 40))))

/-- SETUP: `bases`, `bidx`, UNITS, `V`, the buffers (zeroed, so live). -/
def h2q3mrSetup : Stmt :=
  .call A.bases [v 0, v 22, v 27] 39 ;;
  .set 32 (v 30 +' M (v 26)) ;; .set 33 (v 32 +' M (v 26 +' k 1)) ;;
  .call A.bidx [v 3, v 16, v 27, v 28, v 11, v 33] 39 ;;
  h2q3mrUnits A ;;
  .set 35 (v 31) ;; .ite (.lt (v 31) (v 34)) (.set 35 (v 34)) .skip ;;
  .set 36 (v 33 +' M (v 26 +' k 2)) ;; .set 37 (v 36 +' v 35) ;;
  .call (A.run+4) [v 36, v 35 +' v 35] 39

/-- COPYS: `copy'` for the records `[s, e)` (`56`, `59`) at column `cc` (`61`) from `ya` (`63`),
value pointers from `v` (`57`). -/
def h2q3mrCopys : Stmt :=
  .set 66 (v 57) ;;
  Stmt.for 65 (v 59 -' v 56) (
    .set 67 (v 17 +' k 5 *' (v 56 +' v 65)) ;;
    .set 68 (M (v 67 +' k 3)) ;; .set 69 (M (v 67 +' k 4)) ;; .set 70 (M (v 67 +' k 2)) ;;
    .call (A.run+1) [v 16, v 68, v 69, v 70, v 29 +' k 6 *' v 16, v 63, v 29 +' v 16, v 66, v 12, v 61] 39 ;;
    .set 66 (v 66 +' v 70 *' v 12))

/-- TAGBLK: the tag `t` (`58`) of the block `[s, e)`: per column `agg`, reset `dp`, `kron`, COPYS;
then `v += Σ keys·cols`. -/
def h2q3mrTagblk : Stmt :=
  .set 62 (v 14 +' v 58 *' (v 12 *' v 11)) ;;
  Stmt.for 61 (v 12) (
    .call A.agg [v 28, v 11, v 62 +' v 61, v 12, v 36, v 31] 39 ;;
    Stmt.for 64 (v 16) (.store (v 29 +' v 64) (M (v 29 +' k 2 *' v 16 +' v 64))) ;;
    .call A.kron [v 16, v 29, v 29 +' k 3 *' v 16, v 36, v 37, v 35] 63 ;;
    h2q3mrCopys A) ;;
  Stmt.for 64 (v 59 -' v 56) (.set 57 (v 57 +' M (v 17 +' k 5 *' (v 56 +' v 64) +' k 2) *' v 12))

/-- BLOCKS: the maximal blocks of equal tag of `[s₀, s₁)` (records are tag-sorted within a class). -/
def h2q3mrBlocks : Stmt :=
  .set 56 (v 1) ;; .set 57 (v 5) ;;
  .while (.lt (v 56) (v 2)) (
    .set 58 (M (v 17 +' k 5 *' v 56)) ;; .set 59 (v 56 +' k 1) ;; .set 60 (k 1) ;;
    .while (.lt (k 0) (v 60))
      (.ite (.lt (v 59) (v 2))
        (.ite (.eq (M (v 17 +' k 5 *' v 59)) (v 58)) (.set 59 (v 59 +' k 1)) (.set 60 (k 0)))
        (.set 60 (k 0))) ;;
    h2q3mrTagblk A ;; .set 56 (v 59))

/-- FILL: after HDR, under `s₀ < s₁` and `0 < cols`. Flag `38`: `0` values written, `1` zero fill. -/
def h2q3mrFill : Stmt :=
  h2q3mrCls ;; h2q3mrLayS ;; h2q3mrDims A ;;
  .ite (.lt (k 0) (v 31)) (h2q3mrSetup A ;; h2q3mrBlocks A ;; .set 38 (k 0)) (.set 38 (k 1))

/-- PRE: HDR, then FILL or flag `0`. -/
def h2q3mrPre : Stmt :=
  h2q3mrHdr ;;
  .ite (.lt (v 1) (v 2)) (.ite (.lt (k 0) (v 12)) (h2q3mrFill A) (.set 38 (k 0))) (.set 38 (k 0))

/-- RECS: the group records `[tag, entry, keys, valPtr]` at `grp'+4s`, the value pointers from `a`;
zero fill if the flag is `1`. End in `72`. -/
def h2q3mrRecs : Stmt :=
  .set 72 (v 5) ;;
  Stmt.for 73 (v 2 -' v 1) (
    .set 74 (v 1 +' v 73) ;; .set 75 (v 17 +' k 5 *' v 74) ;; .set 76 (M (v 75 +' k 2)) ;;
    .set 77 (v 76 *' v 12) ;; .set 78 (v 4 +' k 4 *' v 74) ;;
    .store (v 78) (M (v 75)) ;; .store (v 78 +' k 1) (M (v 75 +' k 1)) ;;
    .store (v 78 +' k 2) (v 76) ;; .store (v 78 +' k 3) (v 72) ;;
    .ite (.lt (k 0) (v 38)) (Stmt.for 79 (v 77) (.store (v 72 +' v 79) (k 0))) .skip ;;
    .set 72 (v 72 +' v 77))

/-- MAIN. -/
def h2q3mrMain : Stmt := h2q3mrPre A ;; h2q3mrRecs ;; .set 0 (v 72)

/-- The run library at `A.run`. -/
def h2q3mrLib : Program :=
  [h2q3mrMain A, h2q3m9Body, h2q3m3Rho, h2q3m3Ntab (A.run+4), h2q3m3Zero]

end Code

/-! ## Mathematical objects of a run -/

section Math

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)

/-- The records of the run. -/
def h2q3mrIn (s₀ s₁ : ℕ) : Finset (Fin o.ng) := Finset.univ.filter fun s => s₀ ≤ s.val ∧ s.val < s₁

/-- Value cells of the records of `[s₀, s₁)`. -/
def h2q3mrTot (s₀ s₁ : ℕ) : ℕ := ∑ s ∈ h2q3mrIn o s₀ s₁, o.O.keys (o.gs s)*o.D.cols

/-- The value pointer of record `s` (prefix sums from `a`). -/
def h2q3mrVP (s₀ a : ℕ) (s : Fin o.ng) : ℕ := a+h2q3mrTot o s₀ s.val

/-- The clock of `H2Q3MRunSpec` (without `c`). -/
def h2q3mrBudget (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (s₀ s₁ : ℕ) : ℕ :=
  (o.L+2)^3*h2Q3MClassW C o.G o.sel o.smp τ cl*(o.D.tags*o.D.cols)+
    ∑ s ∈ h2q3mrIn o s₀ s₁, ((o.F+1)*o.O.keys (o.gs s)*o.D.cols+1)+1+
      ∑ f, h2Q3SUW ((o.G.fam τ).U f)

/-- The list-length part of `keyTab`'s clock (gap G3, fixed: it is at most `3·Σ_f h2Q3SUW`, the last
term of `h2q3mrBudget`; `pre` pays for it inside its clock, from the sample length caps). -/
def h2q3mrKT (τ : Fin o.T) (cl : (o.G.fam τ).Cls) : ℕ :=
  ∑ f, (((o.G.fam τ).U f).n+1)*(o.L+2)*
    (∑ p : ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).Pre, (o.smp τ cl f p).length)*
    2^((o.G.fam τ).U f).n

open Classical in
/-- The padded input of tag `t`, column `cc` (`agg` over the bank). -/
def h2q3mrX (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (mem : ℕ → ℤ) (t cc : ℕ) :
    (Fin o.F → ℕ) → ℤ := fun i =>
  ∑ β ∈ Finset.univ.filter (fun β => h2Q3MBIdx (o.G.fam τ) cl (o.G.bw τ β) =
      (h2Q3MRad (h2Q3MDin (o.G.fam τ) cl) i : ℤ)), mem (o.D.cell t (o.D.rank β).val cc)

open Classical in
/-- The value `copy` writes for record `s`, slot `tt`, column `cc`, in mathematical form: the
Kronecker output of the record's tag at the slot indices of the slot words (`0` for a `-1`
component or a word without a slot). -/
def h2q3mrCV (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (mem : ℕ → ℤ) (s : Fin o.ng) (tt cc : ℕ) : ℤ :=
  if ∀ f : Fin o.F, 0 ≤ mem (o.keyPtr s+tt*(2*o.F)+2*f.val) then
    if ∀ f : Fin o.F, ((mem (o.descPtr s+2+2*f.val)).toNat, (mem (o.keyPtr s+tt*(2*o.F)+2*f.val)).toNat) ∈
        h2Q3MSlots ((o.G.fam τ).U f) ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f)
          ((o.G.fam τ).clsρ cl f) (o.smp τ cl f) then
      h2Q3MKr (h2Q3MDin (o.G.fam τ) cl) (h2Q3MMats (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl)
        Finset.univ (h2q3mrX o τ cl mem (o.O.tag (o.gs s)) cc)
        (fun f => (h2Q3MSlots ((o.G.fam τ).U f) ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f)
          ((o.G.fam τ).clsρ cl f) (o.smp τ cl f)).idxOf
          ((mem (o.descPtr s+2+2*f.val)).toNat, (mem (o.keyPtr s+tt*(2*o.F)+2*f.val)).toNat))
    else 0
  else 0

/-- **Gap G1** (`H2Q3ODescOK`): every nonnegative slot word of a group is the raw-key word pair of a
key fitting the descriptor's word `ω_f`. -/
def H2Q3MRSlotsFit (mem : ℕ → ℤ) (s : Fin o.ng) : Prop :=
  ∃ (τ : Fin o.T) (c : (o.G.fam τ).Cls) (p : ∀ f, ((o.G.fam τ).uact (selPolicy C (o.sel τ)) c f).Pre)
    (ω : ∀ f, Word ((o.G.fam τ).U f).n),
    Seg mem (o.descPtr s) ([(τ.val : ℤ),(h2Q3ClsCode (o.G.fam τ) c : ℤ)] ++
      (List.finRange o.F).flatMap fun f => [((p f).val : ℤ),(h2Q3WordCode (ω f) : ℤ)]) ∧
    ∀ t < o.O.keys (o.gs s), ∀ f : Fin o.F, 0 ≤ mem (o.keyPtr s+t*(2*o.F)+2*f.val) →
      ∃ κ, ((o.G.fam τ).uact (selPolicy C (o.sel τ)) c f).KeyFits ((o.G.fam τ).clsρ c f) (p f) (ω f) κ ∧
        Seg mem (o.keyPtr s+t*(2*o.F)+2*f.val) (h2Q3RawKeyWords ((o.G.fam τ).U f) κ)

/-- **Gaps G1, G2** (`H2Q3ORoutesAt'`): slot words fit, and records of one class are sorted by tag. -/
def H2Q3MROwnFix (mem : ℕ → ℤ) : Prop :=
  (∀ s, H2Q3MRSlotsFit o mem s) ∧
  ∀ s s' : Fin o.ng, s ≤ s' → mem (o.descPtr s) = mem (o.descPtr s') →
    mem (o.descPtr s+1) = mem (o.descPtr s'+1) → o.O.tag (o.gs s) ≤ o.O.tag (o.gs s')

/-- The class of the run: every record of `[s₀, s₁)` has the descriptor class `(τ, cl)`. -/
def H2Q3MRCls (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (mem : ℕ → ℤ) (s₀ s₁ : ℕ) : Prop :=
  (o.G.fam τ).ValidCls o.D.anchor cl ∧ s₀ ≤ s₁ ∧ s₁ ≤ o.ng ∧
  ∀ s : Fin o.ng, s₀ ≤ s.val → s.val < s₁ → mem (o.descPtr s) = (τ.val : ℤ) ∧
    mem (o.descPtr s+1) = (h2Q3ClsCode (o.G.fam τ) cl : ℤ)

end Math

/-! ## Contracts of PRE and RECS (the composition reads only these) -/

section Contracts

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The frame of MAIN. -/
def h2q3mrFrame {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)
    (s₀ s₁ us grp' a w : ℕ) : List ℤ :=
  [(o.r₀ : ℤ),(s₀ : ℤ),(s₁ : ℤ),(us : ℤ),(grp' : ℤ),(a : ℤ),(w : ℤ)]

/-- After PRE: the frame registers, the flag in `38`, memory changed only in `[a, w+Ws)`;
flag `0`: the values of every record (`h2q3mrCV`, live); flag `1`: `0 < cols`, records exist, and
some padded dimension is `0`. -/
def H2Q3MRPrePost (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (mem : ℕ → ℤ)
    (live : Set ℤ) (s₀ s₁ us grp' a w : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  (∀ i < 7, σ.loc i = (h2q3mrFrame o s₀ s₁ us grp' a w).getD i 0) ∧
  (σ.loc 38 = 0 ∨ σ.loc 38 = 1) ∧ σ.loc 12 = (o.D.cols : ℤ) ∧ σ.loc 17 = (o.grp : ℤ) ∧
  SameOn (fun y => y < a ∨ w+h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count ≤ y)
    mem σ.mem ∧ live ⊆ r ∧
  (σ.loc 38 = 0 → ∀ s ∈ h2q3mrIn o s₀ s₁, ∀ tt < o.O.keys (o.gs s), ∀ cc < o.D.cols,
    σ.mem (h2q3mrVP o s₀ a s+tt*o.D.cols+cc) = h2q3mrCV o τ cl mem s tt cc ∧
    ((h2q3mrVP o s₀ a s+tt*o.D.cols+cc : ℕ) : ℤ) ∈ r) ∧
  (σ.loc 38 = 1 → 0 < o.D.cols ∧ s₀ < s₁ ∧ ∏ f, h2Q3MDin (o.G.fam τ) cl f = 0)

/-- After RECS: the end in `72`, the records, the zero fill under flag `1`. -/
def H2Q3MRRecsPost (o : H2Q3MObj C x hp) (μ : ℕ → ℤ) (live : Set ℤ) (s₀ s₁ grp' a fl : ℕ)
    (σ : State) (r : Set ℤ) : Prop :=
  σ.loc 72 = ((a+h2q3mrTot o s₀ s₁ : ℕ) : ℤ) ∧
  SameOn (fun y => (fl = 0 ∨ y < a ∨ a+h2q3mrTot o s₀ s₁ ≤ y) ∧
    ∀ s ∈ h2q3mrIn o s₀ s₁, y < grp'+4*s.val ∨ grp'+4*s.val+4 ≤ y) μ σ.mem ∧ live ⊆ r ∧
  ∀ s ∈ h2q3mrIn o s₀ s₁,
    Seg σ.mem (grp'+4*s.val) [(o.O.tag (o.gs s) : ℤ),(o.O.entry (o.gs s) : ℤ),
      (o.O.keys (o.gs s) : ℤ),(h2q3mrVP o s₀ a s : ℤ)] ∧ oracleLightDenseSpan r (grp'+4*s.val) 4 ∧
    (fl = 1 → ∀ i < o.O.keys (o.gs s)*o.D.cols, σ.mem (h2q3mrVP o s₀ a s+i) = 0 ∧
      ((h2q3mrVP o s₀ a s+i : ℕ) : ℤ) ∈ r)

end Contracts

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
The program is fixed.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section Stubs

variable (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)

set_option linter.unusedVariables false in
/-- (S) The environment only reads memory below `fr₀` (and is monotone in the live set). -/
def h2Q3MR_env_frame.stmt (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3MObj C x hp) (mem μ : ℕ → ℤ) (live r : Set ℤ)
    (h : H2Q3MEnv C Q Nb M ε ps lim o mem live) (hμ : ∀ y < o.fr₀, μ y = mem y) (hr : live ⊆ r) (_ :
    H2Q3MEnv C Q Nb M ε ps lim o μ r) :
    Prop := True

set_option linter.unusedVariables false in
/-- (L, split as in the plan) **PRE**: HDR, then (records and columns) FILL = CLS, LAY, DIMS,
SETUP (bases, bidx, UNITS, buffers), BLOCKS (TAGBLK, COPYS); otherwise flag `0`. -/
def h2Q3MR_pre.stmt (c2 c3 c4 c5 c6 c8 : ℕ) (_ : ∃ c : ℕ, ∀ (A : H2Q3MAddr) (P : Program),
    Installed P A.run (h2q3mrLib A) →
    H2Q3MBasesSpec C Q Nb M ε ps c2 A P → H2Q3MBidxSpec c3 A P → H2Q3MKeyTabSpec c4 A P →
    H2Q3MUmapSpec c5 A P → H2Q3MAggSpec c6 A P → H2Q3MKronSpec c8 A P →
    ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)
      (mem : ℕ → ℤ) (live : Set ℤ) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (s₀ s₁ us top grp' a w : ℕ),
      H2Q3MEnv C Q Nb M ε ps lim o mem live → Std lim → d+4 ≤ lim.depth →
      H2Q3MRCls o τ cl mem s₀ s₁ →
      H2Q3MUnits (o.G.fam τ) (selPolicy C (o.sel τ)) cl mem live us top →
      o.fr₀ ≤ grp' → grp'+4*o.ng ≤ top → top ≤ a → a+h2q3mrTot o s₀ s₁ ≤ w →
      w+h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count ≤ lim.space →
      (((5^(h2QSites x hp+1) : ℕ) : ℤ) ≤ lim.word) → H2Q3MBankWord o.D mem lim →
      ((h2Q3SUnitWord (h2QSites x hp) o.L : ℕ) : ℤ) ≤ lim.word → H2Q3MROwnFix o mem →
      IEnds lim P d (h2q3mrPre A) ⟨frame (h2q3mrFrame o s₀ s₁ us grp' a w), mem⟩ live
        (c*h2q3mrBudget o τ cl s₀ s₁)
        (H2Q3MRPrePost o τ cl mem live s₀ s₁ us grp' a w)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M) **RECS**: the group records and the value pointers; zero fill under flag `1`. -/
def h2Q3MR_recs.stmt (_ : ∃ c : ℕ, ∀ (lim : Limits) (P : Program) (d : ℕ) {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} (o : H2Q3MObj C x hp) (μ : ℕ → ℤ) (r : Set ℤ) (σ : State)
    (s₀ s₁ us grp' a w fl : ℕ),
    H2Q3MEnv C Q Nb M ε ps lim o μ r → Std lim → s₀ ≤ s₁ → s₁ ≤ o.ng → o.fr₀ ≤ grp' →
    grp'+4*o.ng ≤ a → a+h2q3mrTot o s₀ s₁ ≤ lim.space → (fl = 0 ∨ fl = 1) → σ.mem = μ →
    (∀ i < 7, σ.loc i = (h2q3mrFrame o s₀ s₁ us grp' a w).getD i 0) → σ.loc 38 = (fl : ℤ) →
    σ.loc 12 = (o.D.cols : ℤ) → σ.loc 17 = (o.grp : ℤ) →
    IEnds lim P d h2q3mrRecs σ r
      (c*(∑ s ∈ h2q3mrIn o s₀ s₁, (o.O.keys (o.gs s)*o.D.cols+1)+1))
      (H2Q3MRRecsPost o μ r s₀ s₁ grp' a fl)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (S) **COPY'**: the proved M9 body with `ktp`, `dp` disjoint from the values (instead of
`ktp+2F, dp+F ≤ top ≤ vp`, which no run layout meets: the tables live above `w`). Copy of
`m9_meets` with the disjunctions in `HC`. -/
def h2Q3MR_copyD.stmt (_ : ∀ {lim : Limits} {P : Program} {d addr : ℕ} (_ : P[addr]? = some h2q3m9Body)
    (F : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (kt pw dout : Fin F → ℕ)
    (desc kp keys ktp ya dp vp cols cl : ℕ), Std lim →
    (∀ f : Fin F, Seg mem (ktp+2*f.val) [(kt f : ℤ),(pw f : ℤ)]) →
    Seg mem dp (List.ofFn fun f => (dout f : ℤ)) →
    (ktp+2*F ≤ vp ∨ vp+keys*cols ≤ ktp) → (dp+F ≤ vp ∨ vp+keys*cols ≤ dp) →
    ktp+2*F ≤ lim.space → dp+F ≤ lim.space → cl < cols → vp+keys*cols ≤ lim.space →
    oracleLightDenseSpan live ktp (2*F) → oracleLightDenseSpan live dp F →
    oracleLightDenseSpan live desc (2+2*F) → desc+(2+2*F) ≤ lim.space →
    (∀ f : Fin F, 0 ≤ mem (desc+2+2*f.val)) →
    oracleLightDenseSpan live kp (keys*(2*F)) → kp+keys*(2*F) ≤ lim.space →
    oracleLightDenseSpan live ya (∏ f, dout f) → ya+∏ f, dout f ≤ lim.space →
    (∀ i < ∏ f, dout f, |mem (ya+i)| ≤ lim.word) →
    (∀ t < keys, ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) →
      ((kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat : ℕ) : ℤ) ∈ live ∧
      kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat < lim.space ∧
      (0 ≤ mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat) →
        (mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat)).toNat <
          dout f)) →
    (kp+keys*(2*F) ≤ vp ∨ vp+keys*cols ≤ kp) → (desc+(2+2*F) ≤ vp ∨ vp+keys*cols ≤ desc) →
    (ya+∏ f, dout f ≤ vp ∨ vp+keys*cols ≤ ya) →
    (∀ t < keys, ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) →
      (kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat < vp ∨
        vp+keys*cols ≤ kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat)) →
    IMeets lim P addr d [(F : ℤ),(desc : ℤ),(kp : ℤ),(keys : ℤ),(ktp : ℤ),(ya : ℤ),(dp : ℤ),
        (vp : ℤ),(cols : ℤ),(cl : ℤ)] mem live (400*((keys+1)*(F+1)))
      (fun _ μ' r' => SameOn (fun y => y < vp ∨ vp+keys*cols ≤ y ∨
          ∀ t < keys, y ≠ vp+t*cols+cl) mem μ' ∧ live ⊆ r' ∧
        (∀ t < keys, ((vp+t*cols+cl : ℕ) : ℤ) ∈ r') ∧
        ∀ t < keys, μ' (vp+t*cols+cl) = h2Q3MCopyVal mem desc kp kt pw dout ya t)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M) **The value bridge**: `copy`'s Kronecker value of a key slot is the owner value
(`h2Q3M_value`, `H2Q3ODescOK`, `H2Q3MRSlotsFit`), read in any memory that agrees below `fr₀`. -/
def h2Q3MR_value.stmt (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3MObj C x hp) (mem μ : ℕ → ℤ) (live : Set ℤ) (τ : Fin o.T) (cl : (o.G.fam τ).Cls)
    (s₀ s₁ : ℕ) (hE : H2Q3MEnv C Q Nb M ε ps lim o mem live) (hC : H2Q3MRCls o τ cl mem s₀ s₁)
    (hfix : H2Q3MROwnFix o mem) (hμ : ∀ y < o.fr₀, μ y = mem y) (s : Fin o.ng)
    (hs : s ∈ h2q3mrIn o s₀ s₁) (k : o.O.K (o.gs s)) (cc : Fin o.D.cols) (_ :
    h2q3mrCV o τ cl mem s (o.slot (o.gs s) k).val cc.val =
      alignedCompressedOwnerValue o.O.copied o.O.key
        (fun β => μ (o.D.cell (o.O.tag (o.gs s)) (o.D.rank β).val cc.val)) (o.gs s) k) :
    Prop := True

set_option linter.unusedVariables false in
/-- (S) **The value bridge, empty profile**: if some padded dimension is `0`, no base is copied by a
group of the class (`h2Q3M_value` with `val = 1`: the Kronecker box is empty). -/
def h2Q3MR_value_zero.stmt (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ) (τ : Fin o.T) (cl : (o.G.fam τ).Cls)
    (s₀ s₁ : ℕ) (hE : H2Q3MEnv C Q Nb M ε ps lim o mem live) (hC : H2Q3MRCls o τ cl mem s₀ s₁)
    (h0 : ∏ f, h2Q3MDin (o.G.fam τ) cl f = 0) (s : Fin o.ng) (hs : s ∈ h2q3mrIn o s₀ s₁)
    (k : o.O.K (o.gs s)) (val : o.D.Base → ℤ) (_ :
    alignedCompressedOwnerValue o.O.copied o.O.key val (o.gs s) k = 0) :
    Prop := True

/-- **Gaps G1+G2** from `H2Q3ODescOK` (slot-fit conjunct) and `H2Q3ORoutesAt'` (order `(τ, code, tag)`). -/
theorem h2Q3MR_gap_owner (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb M ε ps lim o mem live) : H2Q3MROwnFix o mem := by
  obtain ⟨hn, source, plan, b, hb, hRec⟩ := hE
  obtain ⟨-, -, -, -, -, -, -, -, hR, -⟩ := hRec
  obtain ⟨-, -, -, -, -, -, -, hrec, -, -, -, hord, -, -⟩ := hR
  refine ⟨fun s => ?_, fun s s' hss h0 h1 => ?_⟩
  · obtain ⟨τ, c, -, p, ω, hdseg, -, -, -, -, -, hfit⟩ := (hrec s).2.2.2.2.2
    exact ⟨τ, c, p, ω, hdseg, hfit⟩
  · rcases hord s s' hss with h | ⟨-, h' | ⟨-, h''⟩⟩
    · omega
    · omega
    · exact h''

end Stubs

/-! ## The composition -/

section Comp

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)

theorem h2q3mr_tot_mono (s₀ t t' : ℕ) (h : t ≤ t') : h2q3mrTot o s₀ t ≤ h2q3mrTot o s₀ t' :=
  Finset.sum_le_sum_of_subset (fun s hs => by
    simp only [h2q3mrIn, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; omega)

theorem h2q3mr_tot_step (s₀ : ℕ) (s : Fin o.ng) (hs : s₀ ≤ s.val) :
    h2q3mrTot o s₀ s.val+o.O.keys (o.gs s)*o.D.cols = h2q3mrTot o s₀ (s.val+1) := by
  unfold h2q3mrTot
  have : h2q3mrIn o s₀ (s.val+1) = insert s (h2q3mrIn o s₀ s.val) := by
    ext s'; simp only [h2q3mrIn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h; by_cases e : s' = s
      · exact Or.inl e
      · exact Or.inr ⟨h.1, by have := Fin.val_ne_of_ne e; omega⟩
    · rintro (rfl | h) <;> omega
  rw [this, Finset.sum_insert (by simp [h2q3mrIn]), add_comm]

theorem h2q3mr_vp_end (s₀ s₁ a : ℕ) (s : Fin o.ng) (hs : s ∈ h2q3mrIn o s₀ s₁) :
    h2q3mrVP o s₀ a s+o.O.keys (o.gs s)*o.D.cols ≤ a+h2q3mrTot o s₀ s₁ := by
  simp only [h2q3mrIn, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  have := h2q3mr_tot_step o s₀ s hs.1
  have := h2q3mr_tot_mono o s₀ (s.val+1) s₁ (by omega)
  unfold h2q3mrVP; omega

theorem h2q3mr_vp_lt (s₀ a : ℕ) (s s' : Fin o.ng) (hs : s₀ ≤ s.val) (h : s < s') :
    h2q3mrVP o s₀ a s+o.O.keys (o.gs s)*o.D.cols ≤ h2q3mrVP o s₀ a s' := by
  have := h2q3mr_tot_step o s₀ s hs
  have := h2q3mr_tot_mono o s₀ (s.val+1) s'.val (by exact h)
  unfold h2q3mrVP; omega

theorem h2q3mr_recs_le (s₀ s₁ : ℕ) :
    ∑ s ∈ h2q3mrIn o s₀ s₁, (o.O.keys (o.gs s)*o.D.cols+1) ≤
      ∑ s ∈ h2q3mrIn o s₀ s₁, ((o.F+1)*o.O.keys (o.gs s)*o.D.cols+1) :=
  Finset.sum_le_sum fun s _ => by nlinarith [Nat.zero_le (o.F*o.O.keys (o.gs s)*o.D.cols)]

end Comp


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

variable (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)

theorem h2Q3MR_copyD_done : stub_pi% @h2Q3MR_copyD.stmt := by
  intro lim P d addr hP F mem live kt pw dout desc kp keys ktp ya dp vp cols cl hS
  exact h2q3mr_copyD_meets hP F mem live kt pw dout desc kp keys ktp ya dp vp cols cl hS

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg run: the environment persists (`h2Q3MR_env_frame`)

The routes record `H2Q3ORoutesAt'` (incl. `H2Q3ODescOK`) only reads memory below `fr = r₀ ≤ fr₀`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3mr_descOK_frame (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {sel : Sel C G}
    {smp : SmpAll C G sel} {O : H2MOwner D} {g : Fin O.groups} {slot : O.K g ≃ Fin (O.keys g)}
    {mem mem' : ℕ → ℤ} {descPtr keyPtr fr : ℕ}
    (h : H2Q3ODescOK C G sel smp O g slot mem descPtr keyPtr)
    (hd : descPtr+(2+2*F) ≤ fr) (hk : keyPtr+O.keys g*(2*F) ≤ fr)
    (hSame : ∀ z < fr, mem' z = mem z) :
    H2Q3ODescOK C G sel smp O g slot mem' descPtr keyPtr := by
  obtain ⟨τ, c, hv, p, ω, hseg, hs, h1, h2, h3, h4, h5⟩ := h
  have bnd : ∀ t i, t < O.keys g → i < 2*F → keyPtr+t*(2*F)+i < fr := fun t i ht hi => by
    have : (t+1)*(2*F) ≤ O.keys g*(2*F) := Nat.mul_le_mul_right _ ht
    nlinarith
  refine ⟨τ, c, hv, p, ω, ?_, hs, h1, h2, ?_, ?_, ?_⟩
  · refine hseg.congr fun i hi => hSame _ ?_
    simp [List.length_flatMap] at hi
    omega
  · intro t t' he
    exact h3 t t' fun i hi => by
      rw [← hSame _ (bnd t i t.isLt hi), ← hSame _ (bnd t' i t'.isLt hi)]; exact he i hi
  · intro β hβ
    have := h4 β hβ
    refine this.congr fun i hi => hSame _ ?_
    have hl : ((List.finRange F).flatMap fun f => h2Q3RawKeyWords ((G.fam τ).U f)
        (((G.fam τ).uact (selPolicy C (sel τ)) c f).rawKey (p f) (G.bw τ β f))).length = 2*F := by
      simp [List.length_flatMap, h2Q3RawKeyWords]; ring
    have hi' : i < 2*F := by
      rw [← hl]; exact hi
    exact bnd (slot (O.key g β)).val i (slot (O.key g β)).isLt hi'
  · intro t ht f hf
    obtain ⟨κ, hκ, hκs⟩ := h5 t ht f (by rw [← hSame _ (bnd t (2*f.val) ht (by omega))]; exact hf)
    refine ⟨κ, hκ, hκs.congr fun i hi => hSame _ ?_⟩
    simp [h2Q3RawKeyWords] at hi
    have := bnd t (2*f.val+1) ht (by omega)
    have := bnd t (2*f.val) ht (by omega)
    omega

theorem h2q3mr_routes_frame {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {sel : Sel C G}
    {smp : SmpAll C G sel} {O : H2MOwner D} {ng : ℕ} {gs : Fin ng → Fin O.groups}
    {slot : ∀ g, O.K g ≃ Fin (O.keys g)} {descPtr keyPtr : Fin ng → ℕ}
    {rl : Fin (h2QReqs x hp) → List (Fin ng)} {sk : Fin (h2QReqs x hp) → Fin ng → List ℕ}
    {rPtr aPtr : Fin (h2QReqs x hp) → ℕ} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {grp rOff aOff fr : ℕ}
    (h : H2Q3ORoutesAt' C hc G sel smp O gs slot descPtr keyPtr rl sk rPtr aPtr mem live grp rOff
      aOff fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    H2Q3ORoutesAt' C hc G sel smp O gs slot descPtr keyPtr rl sk rPtr aPtr mem' live' grp rOff
      aOff fr := by
  unfold H2Q3ORoutesAt' at h ⊢
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩ := h
  have dm := fun {a n : ℕ} (hh : oracleLightDenseSpan live a n) => h2q3_dense_mono hLive hh
  refine ⟨r1, r2, dm r3, r4, dm r5, r6, dm r7, fun s => ?_, fun z => ?_, fun z => ?_, r11, ?_,
    r13, r14⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := r8 s
    have hs := s.isLt
    exact ⟨a1.congr fun i hi => hSame _ (by simp at hi; omega), a2, dm a3, a4, dm a5,
      h2q3mr_descOK_frame C a6 a2 a4 hSame⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := r9 z
    have hz := z.isLt
    exact ⟨a1.congr fun i hi => hSame _ (by simp at hi; omega),
      a2.congr fun i hi => hSame _ (by simp at hi; omega), a3, dm a4, a5, a6⟩
  · obtain ⟨a1, a2, a3, a4, a5, a7⟩ := r10 z
    have hz := z.isLt
    refine ⟨a1.congr fun i hi => hSame _ (by simp at hi; omega), a2, dm a3, a4, a5, fun t => ?_⟩
    obtain ⟨kp, b1, b2, b3, b4, b5⟩ := a7 t
    have ht := t.isLt
    refine ⟨kp, ?_, ?_, b3.congr fun i hi => hSame _ (by simp at hi b4; omega), b4, dm b5⟩
    · rw [hSame _ (by omega)]; exact b1
    · rw [hSame _ (by omega)]; exact b2
  · intro s s' hss
    have := r12 s s' hss
    have e := fun (u : Fin ng) (k : ℕ) (hk : k < 2) => hSame (descPtr u + k)
      (by have := (r8 u).2.1; have := u.isLt; omega)
    simp only [hSame _ (by have := (r8 s).2.1; omega : descPtr s < fr),
      hSame _ (by have := (r8 s).2.1; omega : descPtr s+1 < fr),
      hSame _ (by have := (r8 s').2.1; omega : descPtr s' < fr),
      hSame _ (by have := (r8 s').2.1; omega : descPtr s'+1 < fr)]
    exact this

variable (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)

theorem h2Q3MR_env_frame_done : stub_pi% @h2Q3MR_env_frame.stmt := by
  intro C Q Nb M ε ps lim x _ hp o mem μ live r h hμ hr
  obtain ⟨hn, source, plan, b, hb, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := h
  have hNC : ∀ τ, h2Q3NC (o.G.fam τ) ≤ o.NC := by
    obtain ⟨polTab, entTab, -, -, -, p4, -⟩ := r5
    exact p4
  refine ⟨hn, source, plan, b, hb, r1.congr fun i hi => hμ _ (by simp at hi; omega),
    h2q3_dense_mono hr r2, r3,
    h2q3s7c_base_frame r4 (fun z hz => hμ z (by omega)) hr le_rfl,
    h2q3s7c_polAt_frame C r5 (fun z hz => hμ z (by omega)) hr le_rfl, r6,
    h2q3ngk_smpAt_frame C hNC r7 (fun z hz => hμ z (by omega)) hr, r8,
    h2q3mr_routes_frame r9 (fun z hz => hμ z (by omega)) hr, r10⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg run: decoding a record's descriptor (`h2q3mr_decode`)

`h2Q3ClsCode` is injective (mixed radix `nmax+1`), so a record of the class `(τ, cl)` (by
`H2Q3MRCls`) has its descriptor `(τ, cl, p, ω)`, with the `H2Q3ODescOK` facts for `(τ, cl)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3mr_radix_inj (B : ℕ) (g g' : ℕ → ℕ) : ∀ m, (∀ j < m, g j < B) → (∀ j < m, g' j < B) →
    ∑ j ∈ Finset.range m, g j * B^j = ∑ j ∈ Finset.range m, g' j * B^j → ∀ j < m, g j = g' j := by
  intro m
  induction m with
  | zero => intro _ _ _ j hj; omega
  | succ m ih =>
    intro h h' he j hj
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at he
    have l1 := h2q3s7c_radix_lt B g m (fun j hj => h j (by omega))
    have l2 := h2q3s7c_radix_lt B g' m (fun j hj => h' j (by omega))
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (h 0 (by omega))
    have hp : 0 < B^m := pow_pos hB m
    have e1 := congrArg (· % B^m) he
    simp only [Nat.add_mul_mod_self_right] at e1
    have hm1 : (∑ j ∈ Finset.range m, g j * B^j + g m * B^m) % B^m =
        ∑ j ∈ Finset.range m, g j * B^j := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l1]
    have hm2 : (∑ j ∈ Finset.range m, g' j * B^j + g' m * B^m) % B^m =
        ∑ j ∈ Finset.range m, g' j * B^j := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l2]
    have hs : ∑ j ∈ Finset.range m, g j * B^j = ∑ j ∈ Finset.range m, g' j * B^j := by
      rw [← hm1, ← hm2, he]
    have hgm : g m = g' m := by
      have : g m * B^m = g' m * B^m := by omega
      exact Nat.eq_of_mul_eq_mul_right hp this
    by_cases hjm : j < m
    · exact ih (fun j hj => h j (by omega)) (fun j hj => h' j (by omega)) hs j hjm
    · have : j = m := by omega
      subst this; exact hgm

theorem h2q3mr_clsCode_inj {F : ℕ} (fam : UnitFam F) {c c' : fam.Cls}
    (h : h2Q3ClsCode fam c = h2Q3ClsCode fam c') : c = c' := by
  have hsum : ∀ c : fam.Cls, h2Q3ClsCode fam c = ∑ j ∈ Finset.range (F*(fam.L+1)),
      (if hj : j < F*(fam.L+1) then
        (c ⟨j/(fam.L+1), by rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hj⟩
          ⟨j%(fam.L+1), Nat.mod_lt _ (by omega)⟩).val else 0) * (fam.nmax+1)^j := by
    intro c
    unfold h2Q3ClsCode
    rw [← Fin.sum_univ_eq_sum_range (fun j => (if hj : j < F*(fam.L+1) then
        (c ⟨j/(fam.L+1), by rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hj⟩
          ⟨j%(fam.L+1), Nat.mod_lt _ (by omega)⟩).val else 0) * (fam.nmax+1)^j) (F*(fam.L+1))]
    rw [← Fintype.sum_prod_type' (fun (f : Fin F) (d : Fin (fam.L+1)) =>
      (c f d).val*(fam.nmax+1)^(f.val*(fam.L+1)+d.val))]
    refine Fintype.sum_equiv (finProdFinEquiv (m := F) (n := (fam.L+1))).symm _ _ ?_ |>.symm
    intro x
    have hx := x.isLt
    simp only [dif_pos hx, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]
    rw [Nat.div_add_mod']
    rfl
  rw [hsum c, hsum c'] at h
  have := h2q3mr_radix_inj (fam.nmax+1) _ _ _
    (fun j hj => by simp only [dif_pos hj]; exact (c _ _).isLt)
    (fun j hj => by simp only [dif_pos hj]; exact (c' _ _).isLt) h
  funext f d
  have hj : f.val*(fam.L+1)+d.val < F*(fam.L+1) := by
    have := f.isLt; have := d.isLt; nlinarith
  have e := this _ hj
  simp only [dif_pos hj] at e
  have e1 : (f.val*(fam.L+1)+d.val)/(fam.L+1) = f.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt d.isLt]; simp
  have e2 : (f.val*(fam.L+1)+d.val)%(fam.L+1) = d.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt d.isLt
  have e3 : (⟨(f.val*(fam.L+1)+d.val)/(fam.L+1), by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hj⟩ : Fin F) = f := Fin.ext e1
  have e4 : (⟨(f.val*(fam.L+1)+d.val)%(fam.L+1), Nat.mod_lt _ (by omega)⟩ : Fin (fam.L+1)) = d :=
    Fin.ext e2
  rw [e3, e4] at e
  exact Fin.ext e

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The `H2Q3ODescOK` facts of record `s`, at the class `(τ, cl)`. -/
def H2Q3MRDesc (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (mem : ℕ → ℤ)
    (s : Fin o.ng) : Prop :=
  ∃ (p : ∀ f, ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).Pre)
    (ω : ∀ f, Mix.Word ((o.G.fam τ).U f).n),
    Seg mem (o.descPtr s) ([(τ.val : ℤ),(h2Q3ClsCode (o.G.fam τ) cl : ℤ)] ++
      (List.finRange o.F).flatMap fun f => [((p f).val : ℤ),(h2Q3WordCode (ω f) : ℤ)]) ∧
    (∀ f, ω f ∈ o.smp τ cl f (p f)) ∧
    (∀ β, o.O.copied (o.gs s) β ↔ ∀ f, ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).KeyFits
      ((o.G.fam τ).clsρ cl f) (p f) (ω f)
      (((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).rawKey (p f) (o.G.bw τ β f))) ∧
    (∀ β β', o.O.copied (o.gs s) β → o.O.copied (o.gs s) β' →
      (o.O.key (o.gs s) β = o.O.key (o.gs s) β' ↔
      ∀ f, ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).rawKey (p f) (o.G.bw τ β f) =
        ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).rawKey (p f) (o.G.bw τ β' f))) ∧
    (∀ t t' : Fin (o.O.keys (o.gs s)),
      (∀ i < 2*o.F, mem (o.keyPtr s+t.val*(2*o.F)+i) = mem (o.keyPtr s+t'.val*(2*o.F)+i)) →
      t = t') ∧
    (∀ β, o.O.copied (o.gs s) β →
      Seg mem (o.keyPtr s+(o.slot (o.gs s) (o.O.key (o.gs s) β)).val*(2*o.F))
      ((List.finRange o.F).flatMap fun f => h2Q3RawKeyWords ((o.G.fam τ).U f)
        (((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).rawKey (p f) (o.G.bw τ β f)))) ∧
    ∀ t < o.O.keys (o.gs s), ∀ f : Fin o.F, 0 ≤ mem (o.keyPtr s+t*(2*o.F)+2*f.val) →
      ∃ κ, ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).KeyFits ((o.G.fam τ).clsρ cl f) (p f)
        (ω f) κ ∧ Seg mem (o.keyPtr s+t*(2*o.F)+2*f.val) (h2Q3RawKeyWords ((o.G.fam τ).U f) κ)

variable (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)

theorem h2q3mr_decode {lim : Limits} (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (s₀ s₁ : ℕ)
    (hE : H2Q3MEnv C Q Nb M ε ps lim o mem live) (hC : H2Q3MRCls o τ cl mem s₀ s₁)
    (s : Fin o.ng) (hs : s₀ ≤ s.val) (hs' : s.val < s₁) : H2Q3MRDesc o τ cl mem s := by
  obtain ⟨hn, source, plan, b, hb, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := hE
  unfold H2Q3ORoutesAt' at r9
  obtain ⟨-, -, -, -, -, -, -, r9, -⟩ := r9
  obtain ⟨-, -, -, -, -, a6⟩ := r9 s
  obtain ⟨τ', c', hv, p, ω, hseg, h1, h2, h3, h4, h5, h6⟩ := a6
  obtain ⟨-, -, -, hcls⟩ := hC
  obtain ⟨e0, e1⟩ := hcls s hs hs'
  have g0 := hseg 0 (by simp)
  have g1 := hseg 1 (by simp)
  simp at g0 g1
  have hτ : τ' = τ := Fin.ext (by have := g0.symm.trans e0; exact_mod_cast this)
  subst hτ
  have hc : c' = cl := h2q3mr_clsCode_inj _ (by have := g1.symm.trans e1; exact_mod_cast this)
  subst hc
  exact ⟨p, ω, hseg, h1, h2, h3, h4, h5, h6⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg run: helpers of the value bridge

* `h2q3mr_seg_flat`: a segment holding a `flatMap` of pairs, read per unit;
* `h2q3mr_cell_lt`: the bank cells of a group's tag lie below `fr₀` (so `μ = mem` there).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3mr_seg_flat {F : ℕ} {L : Fin F → List ℤ} (hL : ∀ f, (L f).length = 2) {mem : ℕ → ℤ}
    {a : ℕ} (h : Seg mem a ((List.finRange F).flatMap L)) (f : Fin F) (j : ℕ) (hj : j < 2) :
    mem (a+2*f.val+j) = (L f).getD j 0 := by
  have e := h2Q3S_getElem?_flatMap_blocks (List.finRange F) L 2 (fun x _ => hL x) f.val j
    (by simp) hj
  have hlen : f.val*2+j < ((List.finRange F).flatMap L).length := by
    rw [List.length_flatMap]
    have : ((List.finRange F).map fun f => (L f).length) = List.replicate F 2 := by
      apply List.ext_getElem <;> simp [hL]
    rw [this]; simp; have := f.isLt; omega
  have h1 := h (f.val*2+j) hlen
  rw [List.getElem?_eq_getElem hlen] at e
  have e2 : (List.finRange F)[f.val]'(by simp) = f := by simp
  rw [e2] at e
  have hjl : j < (L f).length := by rw [hL]; exact hj
  rw [List.getElem?_eq_getElem hjl] at e
  have e3 : ((List.finRange F).flatMap L)[f.val*2+j] = (L f)[j] := Option.some.inj e
  rw [List.getD_eq_getElem _ _ hjl, ← e3, ← h1]
  congr 1; ring

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
variable (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)

theorem h2q3mr_tag_lt (o : H2Q3MObj C x hp) (g : Fin o.ng) : o.O.tag (o.gs g) < o.D.tags := by
  show (((Fintype.equivFin _).symm (o.gs g) : (ownerSys C o.G o.sel o.smp o.hreq).G).2.val) < _
  exact Fin.isLt _

theorem h2q3mr_cell_lt {lim : Limits} (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb M ε ps lim o mem live) (g : Fin o.ng) (β : o.D.Base) (cc : ℕ)
    (hcc : cc < o.D.cols) :
    o.D.cell (o.O.tag (o.gs g)) (o.D.rank β).val cc < o.fr₀ := by
  obtain ⟨hn, source, plan, b, hb, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := hE
  obtain ⟨hfr, hD, -⟩ := r4
  obtain ⟨-, ⟨ra, fra, dsc, geo, e, -, -, hfra, hr4, -⟩, -, hcap, -⟩ := hD
  have ht := h2q3mr_tag_lt o g
  have hi := (o.D.rank β).isLt
  have h1 := hcap.1
  have e2 : (o.O.tag (o.gs g)+1)*(o.D.cols*o.D.count) ≤ o.D.tags*(o.D.cols*o.D.count) :=
    Nat.mul_le_mul_right _ ht
  have e1 : o.D.cols*(o.D.rank β).val+cc < o.D.cols*o.D.count := by nlinarith
  unfold H2ADict.cell
  nlinarith

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Q3M_value`: the mixed radix is injective on the box
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q3mm_rad_eq {F : ℕ} (dims i : Fin F → ℕ) (D I : ℕ → ℕ) (hD : ∀ f : Fin F, D f.val = dims f)
    (hI : ∀ f : Fin F, I f.val = i f) :
    h2Q3MRad dims i = ∑ f ∈ Finset.range F, I f*∏ g ∈ Finset.range f, D g := by
  unfold h2Q3MRad
  rw [← Fin.sum_univ_eq_sum_range (fun f => I f*∏ g ∈ Finset.range f, D g) F]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [hI]
  congr 1
  refine Finset.prod_nbij (fun x : Fin F => x.val) ?_ ?_ ?_ ?_
  · intro x hx; simpa using hx
  · intro x _ y _ h; exact Fin.ext h
  · intro g hg
    have hg' : g < f.val := by simpa using hg
    exact ⟨⟨g, by omega⟩, by rw [Finset.mem_coe, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by exact hg'⟩, rfl⟩
  · intro x _; exact (hD x).symm

theorem h2q3mm_nat_inj (D I I' : ℕ → ℕ) : ∀ e, (∀ g, g < e → I g < D g) → (∀ g, g < e → I' g < D g) →
    ∑ g ∈ Finset.range e, I g * ∏ g' ∈ Finset.range g, D g' =
      ∑ g ∈ Finset.range e, I' g * ∏ g' ∈ Finset.range g, D g' → ∀ g, g < e → I g = I' g := by
  intro e
  induction e with
  | zero => intro _ _ _ g hg; omega
  | succ e ih =>
    intro h1 h2 h g hg
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at h
    have hl := h2q3m7_mixed_lt D I 0 e (Nat.zero_le _) (fun g _ hg => h1 g (by omega))
    have hl' := h2q3m7_mixed_lt D I' 0 e (Nat.zero_le _) (fun g _ hg => h2 g (by omega))
    rw [← Finset.range_eq_Ico] at hl hl'
    simp only [← Finset.range_eq_Ico] at hl hl'
    set P := ∏ g' ∈ Finset.range e, D g' with hP
    have hPpos : 0 < P := by
      rw [hP]; exact Finset.prod_pos fun g hg =>
        lt_of_le_of_lt (Nat.zero_le _) (h1 g (by simpa using Finset.mem_range.mp hg |>.trans (Nat.lt_succ_self _)))
    set a := ∑ g ∈ Finset.range e, I g * ∏ g' ∈ Finset.range g, D g'
    set a' := ∑ g ∈ Finset.range e, I' g * ∏ g' ∈ Finset.range g, D g'
    have hd : I e = I' e := by
      have e1 : (a + I e * P) / P = I e := by
        rw [mul_comm, Nat.add_mul_div_left _ _ hPpos, Nat.div_eq_of_lt hl]; simp
      have e2 : (a' + I' e * P) / P = I' e := by
        rw [mul_comm, Nat.add_mul_div_left _ _ hPpos, Nat.div_eq_of_lt hl']; simp
      rw [← e1, ← e2, h]
    rw [hd] at h
    have ha : a = a' := by omega
    by_cases hge : g < e
    · exact ih (fun g hg => h1 g (by omega)) (fun g hg => h2 g (by omega)) ha g hge
    · have : g = e := by omega
      subst this; exact hd

theorem h2q3mm_rad_inj {F : ℕ} (dims i i' : Fin F → ℕ) (hi : ∀ f, i f < dims f)
    (hi' : ∀ f, i' f < dims f) (h : h2Q3MRad dims i = h2Q3MRad dims i') : i = i' := by
  classical
  let D : ℕ → ℕ := fun n => if hn : n < F then dims ⟨n, hn⟩ else 0
  let I : ℕ → ℕ := fun n => if hn : n < F then i ⟨n, hn⟩ else 0
  let I' : ℕ → ℕ := fun n => if hn : n < F then i' ⟨n, hn⟩ else 0
  have hD : ∀ f : Fin F, D f.val = dims f := fun f => by simp [D]
  have e1 := h2q3mm_rad_eq dims i D I hD (fun f => by simp [I])
  have e2 := h2q3mm_rad_eq dims i' D I' hD (fun f => by simp [I'])
  rw [e1, e2] at h
  funext f
  have := h2q3mm_nat_inj D I I' F
    (fun g hg => by simp only [I, D, hg, dif_pos]; exact hi _)
    (fun g hg => by simp only [I', D, hg, dif_pos]; exact hi' _) h f.val f.2
  simpa [I, I'] using this

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, the record sort: memory holding a list of records
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

theorem h2q3s_seg_append {μ : ℕ → ℤ} {a : ℕ} {A B : List ℤ} :
    Seg μ a (A ++ B) ↔ Seg μ a A ∧ Seg μ (a + A.length) B := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by simp; omega)
      rw [this, List.getElem_append_left hi]
    · have := h (A.length + i) (by simp; omega)
      rw [show a + A.length + i = a + (A.length + i) by omega, this,
        List.getElem_append_right (by omega)]
      congr 1; omega
  · rintro ⟨h1, h2⟩ i hi
    by_cases hA : i < A.length
    · rw [List.getElem_append_left hA]; exact h1 i hA
    · have hB : i - A.length < B.length := by simp at hi; omega
      rw [List.getElem_append_right (by omega)]
      have := h2 (i - A.length) hB
      rw [show a + A.length + (i - A.length) = a + i by omega] at this
      exact this

theorem h2q3s_seg_congr {μ μ' : ℕ → ℤ} {a : ℕ} {A : List ℤ} (h : Seg μ a A)
    (hc : ∀ i < A.length, μ' (a + i) = μ (a + i)) : Seg μ' a A := fun i hi => by
  rw [hc i hi]; exact h i hi

/-- The records `L` at `a`, record `i` at `a+i·w`. -/
def h2q3sRows (μ : ℕ → ℤ) (a w : ℕ) (L : List (List ℤ)) : Prop :=
  ∀ (i : ℕ) (hi : i < L.length), Seg μ (a + i*w) L[i]

theorem h2q3sRows_nil (μ : ℕ → ℤ) (a w : ℕ) : h2q3sRows μ a w [] := fun i hi => by simp at hi

theorem h2q3sRows_cons {μ : ℕ → ℤ} {a w : ℕ} {r : List ℤ} {L : List (List ℤ)} :
    h2q3sRows μ a w (r :: L) ↔ Seg μ a r ∧ h2q3sRows μ (a + w) w L := by
  constructor
  · intro h
    refine ⟨by have := h 0 (by simp); simpa using this, fun i hi => ?_⟩
    have := h (i+1) (by simp; omega)
    simpa [Nat.succ_mul, show a + (i * w + w) = a + w + i * w by ring] using this
  · rintro ⟨h1, h2⟩ i hi
    cases i with
    | zero => simpa using h1
    | succ i =>
      have := h2 i (by simpa using hi)
      simpa [Nat.succ_mul, show a + (i * w + w) = a + w + i * w by ring] using this

theorem h2q3s_rows_iff {μ : ℕ → ℤ} {w : ℕ} : ∀ {L : List (List ℤ)} {a : ℕ},
    (∀ row ∈ L, row.length = w) → (Seg μ a L.flatten ↔ h2q3sRows μ a w L)
  | [], a, _ => by
    simp only [List.flatten_nil]
    exact ⟨fun _ => h2q3sRows_nil _ _ _, fun _ i hi => by simp at hi⟩
  | r :: L, a, h => by
    have hr : r.length = w := h r (by simp)
    have ih := h2q3s_rows_iff (μ := μ) (a := a + w) (L := L)
      (fun row hrow => h row (List.mem_cons_of_mem _ hrow))
    rw [h2q3sRows_cons, List.flatten_cons, h2q3s_seg_append, hr, ih]

theorem h2q3sRows_append_one {μ : ℕ → ℤ} {a w : ℕ} {L : List (List ℤ)} {x : List ℤ}
    (h : h2q3sRows μ a w L) (hx : Seg μ (a + L.length*w) x) : h2q3sRows μ a w (L ++ [x]) := by
  intro i hi
  by_cases hL : i < L.length
  · simp only [List.getElem_append_left hL]; exact h i hL
  · have : i = L.length := by simp at hi; omega
    subst this
    simpa using hx

theorem h2q3sRows_congr {μ μ' : ℕ → ℤ} {a w : ℕ} {L : List (List ℤ)} (h : h2q3sRows μ a w L)
    (hl : ∀ row ∈ L, row.length = w) (hc : ∀ z, a ≤ z → z < a + L.length*w → μ' z = μ z) :
    h2q3sRows μ' a w L := by
  intro i hi
  refine h2q3s_seg_congr (h i hi) fun j hj => hc _ (by omega) ?_
  have hjw : j < w := by have := hl L[i] (List.getElem_mem hi); omega
  have : (i+1)*w ≤ L.length*w := Nat.mul_le_mul_right _ hi
  nlinarith


/-- Reading record `i` of an unchanged region. -/
theorem h2q3sRows_read {μ μ' : ℕ → ℤ} {a w : ℕ} {L : List (List ℤ)} {i : ℕ} {x : List ℤ}
    (h : h2q3sRows μ a w L) (hl : ∀ row ∈ L, row.length = w) (hi : L[i]? = some x)
    (hc : ∀ z, a ≤ z → z < a + L.length*w → μ' z = μ z) : Seg μ' (a + i*w) x := by
  have hi' : i < L.length := by
    by_contra hh; rw [List.getElem?_eq_none (by omega)] at hi; simp at hi
  rw [List.getElem?_eq_getElem hi'] at hi
  obtain rfl := Option.some.inj hi
  refine h2q3s_seg_congr (h i hi') fun j hj => hc _ (by omega) ?_
  have hjw : j < w := by have := hl L[i] (List.getElem_mem hi'); omega
  have : (i+1)*w ≤ L.length*w := Nat.mul_le_mul_right _ hi'
  nlinarith

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, the record sort: the start of a block, the decision, the take
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam H2q3s5

noncomputable section

/-- `x := min(u, b)`. -/
def h2q3sMin (x u b : ℕ) : Stmt :=
  .set x (v b) ;; .ite (v u <' v b) (.set x (v u)) .skip

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s_min {σ : State} {r : Set ℤ} {x u b U B : ℕ} (hS : Std lim)
    (hu : σ.loc u = U) (hb : σ.loc b = B) (hxu : x ≠ u) (hxb : x ≠ b) :
    IEnds lim P d (h2q3sMin x u b) σ r 20 fun σ' r' =>
      σ'.loc x = ((min U B : ℕ) : ℤ) ∧ (∀ q, q ≠ x → σ'.loc q = σ.loc q) ∧ σ'.mem = σ.mem ∧ r' = r := by
  unfold h2q3sMin
  refine IEnds.setI (IPR.var hb) (by simp [Expr.cost]) fun σ1 s1 sl1 sm1 => ?_
  have g : σ1.loc u = U := by rw [sl1 u (Ne.symm hxu)]; exact hu
  have hc : ICR lim σ1 r (v u <' v b) ((U : ℤ) < (B : ℤ)) :=
    ICR.lt (IPR.var g) (IPR.var (by rw [sl1 b (Ne.symm hxb)]; exact hb))
  refine IEnds.iteL hc (fun ht => ?_) (fun ht => ?_) (by simp [Cond.cost])
  · refine IEnds.setL (IPR.var g) (by simp [Expr.cost]) fun σ2 s2 sl2 sm2 => ?_
    refine ⟨by rw [s2, min_eq_left (by exact_mod_cast ht.le)], fun q hq => ?_, ?_, rfl⟩
    · rw [sl2 q hq, sl1 q hq]
    · rw [sm2, sm1]
  · refine IEnds.skip ⟨?_, fun q hq => ?_, sm1, rfl⟩
    · rw [s1, min_eq_right (by exact_mod_cast (not_lt.mp ht))]
    · rw [sl1 q hq]


/-- Start a block at output record `t = v 6`: `v 7 := min (m-t) s`, `v 8 := min s (m-t-v 7)`,
`v 10` and `v 11` the addresses of the two runs. -/
def h2q3sStart : Stmt :=
  .set 9 (v 0 -' v 6) ;; (h2q3sMin 7 9 4 ;; (.set 9 (v 9 -' v 7) ;; (h2q3sMin 8 9 4 ;;
    (.set 10 (v 2 +' (v 6 *' v 1)) ;; .set 11 (v 10 +' (v 7 *' v 1))))))

theorem h2q3s_start {σ : State} {r : Set ℤ} {m w a s t : ℕ} (hS : Std lim)
    (l0 : σ.loc 0 = m) (l1 : σ.loc 1 = w) (l2 : σ.loc 2 = a) (l4 : σ.loc 4 = s)
    (l6 : σ.loc 6 = t) (ht : t ≤ m) (hw : 0 < w) (hbd : a + m*w ≤ lim.space) :
    IEnds lim P d h2q3sStart σ r 100 fun σ' r' =>
      σ'.loc 7 = ((min (m-t) s : ℕ) : ℤ) ∧ σ'.loc 8 = ((min (m-t-min (m-t) s) s : ℕ) : ℤ) ∧
      σ'.loc 10 = ((a + t*w : ℕ) : ℤ) ∧ σ'.loc 11 = ((a + (t + min (m-t) s)*w : ℕ) : ℤ) ∧
      (∀ q, q ≠ 7 → q ≠ 8 → q ≠ 9 → q ≠ 10 → q ≠ 11 → σ'.loc q = σ.loc q) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have hw100 := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hmw : m ≤ m*w := Nat.le_mul_of_pos_right _ hw
  have htw : t*w ≤ m*w := Nat.mul_le_mul_right _ ht
  unfold h2q3sStart
  refine IEnds.setI (IPR.subN (IPR.var l0) (IPR.var l6) ht (cS m (by omega))) (by simp [Expr.cost])
    fun σ1 s1 sl1 sm1 => ?_
  have a4 : σ1.loc 4 = s := by rw [sl1 4 (by omega)]; exact l4
  refine IEnds.thenI 20 (h2q3s_min (P := P) (d := d) (r := r) hS s1 a4 (by omega) (by omega))
    (by simp [Expr.cost]) ?_
  rintro σ2 r2 ⟨s2, sl2, sm2, hr2⟩
  subst hr2
  have b9 : σ2.loc 9 = ((m-t : ℕ) : ℤ) := by rw [sl2 9 (by omega)]; exact s1
  have b7 := s2
  refine IEnds.setI (IPR.subN (IPR.var b9) (IPR.var b7) (min_le_left _ _) (cS (m-t) (by omega)))
    (by simp [Expr.cost]) fun σ3 s3 sl3 sm3 => ?_
  have c4 : σ3.loc 4 = s := by rw [sl3 4 (by omega), sl2 4 (by omega)]; exact a4
  refine IEnds.thenI 20 (h2q3s_min (P := P) (d := d) (r := r2) hS s3 c4 (by omega) (by omega))
    (by simp [Expr.cost]) ?_
  rintro σ4 r4 ⟨s4, sl4, sm4, hr4⟩
  subst hr4
  have d2 : σ4.loc 2 = a := by rw [sl4 2 (by omega), sl3 2 (by omega), sl2 2 (by omega), sl1 2 (by omega)]; exact l2
  have d1 : σ4.loc 1 = w := by rw [sl4 1 (by omega), sl3 1 (by omega), sl2 1 (by omega), sl1 1 (by omega)]; exact l1
  have d6 : σ4.loc 6 = t := by rw [sl4 6 (by omega), sl3 6 (by omega), sl2 6 (by omega), sl1 6 (by omega)]; exact l6
  have d7 : σ4.loc 7 = ((min (m-t) s : ℕ) : ℤ) := by rw [sl4 7 (by omega), sl3 7 (by omega)]; exact s2
  have hnl : min (m-t) s ≤ m - t := min_le_left _ _
  have e10 : IPR lim σ4 r4 (v 2 +' (v 6 *' v 1)) ((a + t*w : ℕ) : ℤ) :=
    IPR.addN (IPR.var d2) (IPR.mulN (IPR.var d6) (IPR.var d1) (cS _ (by omega))) (cS _ (by omega))
  refine IEnds.setI e10 (by simp [Expr.cost]) fun σ5 s5 sl5 sm5 => ?_
  have f10 : σ5.loc 10 = ((a + t*w : ℕ) : ℤ) := s5
  have f7 : σ5.loc 7 = ((min (m-t) s : ℕ) : ℤ) := by rw [sl5 7 (by omega)]; exact d7
  have f1 : σ5.loc 1 = w := by rw [sl5 1 (by omega)]; exact d1
  have hm2 : (min (m-t) s) * w ≤ (m - t) * w := Nat.mul_le_mul_right _ hnl
  have hm3 : t*w + (m-t)*w = m*w := by rw [← Nat.add_mul]; congr 1; omega
  have e11 : IPR lim σ5 r4 (v 10 +' (v 7 *' v 1)) ((a + t*w + min (m-t) s * w : ℕ) : ℤ) :=
    IPR.addN (IPR.var f10) (IPR.mulN (IPR.var f7) (IPR.var f1) (cS _ (by omega))) (cS _ (by omega))
  refine IEnds.setL e11 (by simp [Expr.cost]) fun σ6 s6 sl6 sm6 => ?_
  refine ⟨?_, ?_, ?_, ?_, fun q h7 h8 h9 h10 h11 => ?_, ?_, rfl⟩
  · rw [sl6 7 (by omega), sl5 7 (by omega)]; exact d7
  · rw [sl6 8 (by omega), sl5 8 (by omega)]; exact s4
  · rw [sl6 10 (by omega)]; exact s5
  · rw [s6]; congr 1; ring_nf
  · rw [sl6 q h11, sl5 q h10, sl4 q h8, sl3 q h9, sl2 q h7, sl1 q h9]
  · rw [sm6, sm5, sm4, sm3, sm2, sm1]

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, the record sort: the phases of one output record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam H2q3s5

noncomputable section

/-- The fixed data of a pass. -/
structure H2q3sEnv (lim : Limits) (m w a ws s : ℕ) (cs : List (List (List ℤ))) (μ0 : ℕ → ℤ)
    (r0 : Set ℤ) : Prop where
  std : Std lim
  wpos : 0 < w
  good : h2q3sGood s cs
  rowlen : ∀ row ∈ cs.flatten, row.length = w
  len : cs.flatten.length = m
  rows : h2q3sRows μ0 a w cs.flatten
  live : ∀ j < m*w, ((a+j : ℕ) : ℤ) ∈ r0
  hab : a + m*w ≤ ws
  hsp : ws + m*w ≤ lim.space

/-- The registers between two output records. -/
def h2q3sReg (m w a ws s : ℕ) (k5 : ℤ) (ln rn : List (List ℤ)) (iL iR : ℕ) (σ : State) : Prop :=
  σ.loc 0 = m ∧ σ.loc 1 = w ∧ σ.loc 2 = a ∧ σ.loc 3 = ws ∧ σ.loc 4 = s ∧
  σ.loc 7 = ln.length ∧ σ.loc 8 = rn.length ∧ σ.loc 10 = ((a + iL*w : ℕ) : ℤ) ∧
  σ.loc 11 = ((a + iR*w : ℕ) : ℤ) ∧ σ.loc 5 = k5

/-- The memory and the live set after `t` output records `out`. -/
def h2q3sMemI (w a ws : ℕ) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (t : ℕ) (out : List (List ℤ)) (σ : State)
    (r : Set ℤ) : Prop :=
  h2q3sRows σ.mem ws w out ∧ (∀ z, (z < ws ∨ ws + t*w ≤ z) → σ.mem z = μ0 z) ∧ r0 ⊆ r ∧
    ∀ j < t*w, ((ws+j : ℕ) : ℤ) ∈ r

/-- Start a block if the current one is finished. -/
def h2q3sPhaseA : Stmt :=
  .ite (v 7 =' k 0) (.ite (v 8 =' k 0) h2q3sStart .skip) .skip

section

variable {lim : Limits} {P : Program} {d : ℕ} {m w a ws s : ℕ} {k5 : ℤ} {cs : List (List (List ℤ))}
  {μ0 : ℕ → ℤ} {r0 : Set ℤ}

theorem h2q3s_phaseA (E : H2q3sEnv lim m w a ws s cs μ0 r0) {t : ℕ} {out ln rn : List (List ℤ)}
    {rest : List (List (List ℤ))} {iL iR : ℕ} {σ : State} {r : Set ℤ}
    (hAbs : h2q3sAbs cs t out ln rn rest iL iR) (hReg : h2q3sReg m w a ws s k5 ln rn iL iR σ)
    (hMem : h2q3sMemI w a ws μ0 r0 t out σ r) (l6 : σ.loc 6 = t) (ht : t < m) :
    IEnds lim P d h2q3sPhaseA σ r 110 fun σ' r' => σ'.loc 6 = t ∧
      ∃ ln' rn' rest' iL' iR', h2q3sAbs cs t out ln' rn' rest' iL' iR' ∧ (ln' ≠ [] ∨ rn' ≠ []) ∧
        h2q3sReg m w a ws s k5 ln' rn' iL' iR' σ' ∧ h2q3sMemI w a ws μ0 r0 t out σ' r' := by
  have hw100 := E.std.const_le
  obtain ⟨g0, g1, g2, g3, g4, g7, g8, g10, g11, g5⟩ := hReg
  unfold h2q3sPhaseA
  have hc7 : ICR lim σ r (v 7 =' k 0) (σ.loc 7 = ((0 : ℕ) : ℤ)) :=
    ICR.eq (IPR.var rfl) (IPR.const (n := 0) (by omega))
  refine IEnds.iteL hc7 (fun h7 => ?_) (fun h7 => ?_) (by simp [Cond.cost, Expr.cost])
  · have hln : ln = [] := List.length_eq_zero_iff.mp (by rw [g7] at h7; exact_mod_cast h7)
    subst hln
    have hc8 : ICR lim σ r (v 8 =' k 0) (σ.loc 8 = ((0 : ℕ) : ℤ)) :=
      ICR.eq (IPR.var rfl) (IPR.const (n := 0) (by omega))
    refine IEnds.iteL hc8 (fun h8 => ?_) (fun h8 => ?_) (by simp [Cond.cost, Expr.cost])
    · have hrn : rn = [] := List.length_eq_zero_iff.mp (by rw [g8] at h8; exact_mod_cast h8)
      subst hrn
      obtain ⟨ln', rn', rest', hAbs', hl1, hl2, hl3⟩ := h2q3sAbs_start E.good hAbs (by rw [E.len]; exact ht)
      rw [E.len] at hl1 hl2
      have e1 : ln'.length = min (m-t) s := by rw [hl1, min_comm]
      have e2 : rn'.length = min (m-t-min (m-t) s) s := by rw [hl2, e1, min_comm]
      have hst := h2q3s_start (P := P) (d := d) (r := r) E.std g0 g1 g2 g4 l6 ht.le E.wpos
        (by have := E.hab; have := E.hsp; omega)
      refine hst.mono (by simp [Cond.cost, Expr.cost] <;> omega) ?_
      rintro σ' r' ⟨s7, s8, s10, s11, sq, sm, hr⟩
      subst hr
      refine ⟨by rw [sq 6 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l6,
        ln', rn', rest', t, t + ln'.length, hAbs', Or.inl (List.ne_nil_of_length_pos hl3), ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [sq 0 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g0
        · rw [sq 1 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g1
        · rw [sq 2 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g2
        · rw [sq 3 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g3
        · rw [sq 4 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g4
        · rw [s7, e1]
        · rw [s8, e2]
        · exact s10
        · rw [s11, e1]
        · rw [sq 5 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g5
      · obtain ⟨m1, m2, m3, m4⟩ := hMem
        exact ⟨by rw [sm]; exact m1, fun z hz => by rw [sm]; exact m2 z hz, m3, m4⟩
    · have hrn : rn ≠ [] := fun h => h8 (by rw [g8, h]; simp)
      refine IEnds.skip ⟨l6, [], rn, rest, iL, iR, hAbs, Or.inr hrn, ⟨g0, g1, g2, g3, g4, g7, g8, g10, g11, g5⟩, hMem⟩
  · have hln : ln ≠ [] := fun h => h7 (by rw [g7, h]; simp)
    exact IEnds.skip ⟨l6, ln, rn, rest, iL, iR, hAbs, Or.inl hln, ⟨g0, g1, g2, g3, g4, g7, g8, g10, g11, g5⟩, hMem⟩

/-- Decide the next record: `v 12 := 1` (left) or `0` (right). -/
def h2q3sPhaseB : Stmt :=
  .ite (v 7 =' k 0) (.set 12 (k 0)) (.ite (v 8 =' k 0) (.set 12 (k 1)) h2q3sCmp)

/-- The decision is the merge's. -/
def h2q3sTakeOk (ln rn : List (List ℤ)) (f : ℤ) : Prop :=
  (f = 1 ∧ ∃ x ln', ln = x :: ln' ∧ (rn = [] ∨ ∃ y rn', rn = y :: rn' ∧ x ≤ y)) ∨
  (f = 0 ∧ ∃ y rn', rn = y :: rn' ∧ (ln = [] ∨ ∃ x ln', ln = x :: ln' ∧ ¬ x ≤ y))

theorem h2q3s_memI_mono {w a ws t out σ σ' r r'} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (h : h2q3sMemI w a ws μ0 r0 t out σ r) (hm : σ'.mem = σ.mem) (hr : r ⊆ r') :
    h2q3sMemI w a ws μ0 r0 t out σ' r' := by
  obtain ⟨m1, m2, m3, m4⟩ := h
  exact ⟨by rw [hm]; exact m1, fun z hz => by rw [hm]; exact m2 z hz, m3.trans hr,
    fun j hj => hr (m4 j hj)⟩

theorem h2q3s_phaseB (E : H2q3sEnv lim m w a ws s cs μ0 r0) {t : ℕ} {out ln rn : List (List ℤ)}
    {rest : List (List (List ℤ))} {iL iR : ℕ} {σ : State} {r : Set ℤ}
    (hAbs : h2q3sAbs cs t out ln rn rest iL iR) (hReg : h2q3sReg m w a ws s k5 ln rn iL iR σ)
    (hMem : h2q3sMemI w a ws μ0 r0 t out σ r) (l6 : σ.loc 6 = t) (ht : t < m)
    (hne : ln ≠ [] ∨ rn ≠ []) :
    IEnds lim P d h2q3sPhaseB σ r (60*w+100) fun σ' r' => σ'.loc 6 = t ∧
      h2q3sTakeOk ln rn (σ'.loc 12) ∧ h2q3sReg m w a ws s k5 ln rn iL iR σ' ∧
        h2q3sMemI w a ws μ0 r0 t out σ' r' := by
  have hw100 := E.std.const_le
  have hsw := E.std.space_le
  obtain ⟨g0, g1, g2, g3, g4, g7, g8, g10, g11, g5⟩ := hReg
  unfold h2q3sPhaseB
  have hc7 : ICR lim σ r (v 7 =' k 0) (σ.loc 7 = ((0 : ℕ) : ℤ)) :=
    ICR.eq (IPR.var rfl) (IPR.const (n := 0) (by omega))
  refine IEnds.iteL hc7 (fun h7 => ?_) (fun h7 => ?_) (by simp [Cond.cost, Expr.cost] <;> omega)
  · have hln : ln = [] := List.length_eq_zero_iff.mp (by rw [g7] at h7; exact_mod_cast h7)
    subst hln
    have hrn : rn ≠ [] := by simpa using hne
    obtain ⟨y, rn', rfl⟩ := List.exists_cons_of_ne_nil hrn
    refine IEnds.setL (IPR.const (n := 0) (by omega)) (by simp [Expr.cost] <;> omega)
      fun σ' s' sl sm => ?_
    refine ⟨by rw [sl 6 (by omega)]; exact l6, Or.inr ⟨by simpa using s', y, rn', rfl, Or.inl rfl⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h2q3s_memI_mono hMem sm (subset_rfl)⟩
    all_goals first
      | (rw [sl _ (by omega)]; assumption)
      | skip
  · have hln : ln ≠ [] := fun h => h7 (by rw [g7, h]; simp)
    obtain ⟨x, ln', rfl⟩ := List.exists_cons_of_ne_nil hln
    have hc8 : ICR lim σ r (v 8 =' k 0) (σ.loc 8 = ((0 : ℕ) : ℤ)) :=
      ICR.eq (IPR.var rfl) (IPR.const (n := 0) (by omega))
    refine IEnds.iteL hc8 (fun h8 => ?_) (fun h8 => ?_) (by simp [Cond.cost, Expr.cost] <;> omega)
    · have hrn : rn = [] := List.length_eq_zero_iff.mp (by rw [g8] at h8; exact_mod_cast h8)
      subst hrn
      refine IEnds.setL (IPR.const (n := 1) (by omega)) (by simp [Expr.cost] <;> omega)
        fun σ' s' sl sm => ?_
      refine ⟨by rw [sl 6 (by omega)]; exact l6, Or.inl ⟨by simpa using s', x, ln', rfl, Or.inl rfl⟩,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h2q3s_memI_mono hMem sm (subset_rfl)⟩
      all_goals first
        | (rw [sl _ (by omega)]; assumption)
        | skip
    · have hrn : rn ≠ [] := fun h => h8 (by rw [g8, h]; simp)
      obtain ⟨y, rn', rfl⟩ := List.exists_cons_of_ne_nil hrn
      have hlen := E.len
      have hxL := h2q3sAbs_headL hAbs
      have hyR := h2q3sAbs_headR hAbs
      have hiL : iL < m := by
        by_contra hh; rw [List.getElem?_eq_none (by omega)] at hxL; simp at hxL
      have hiR : iR < m := by
        by_contra hh; rw [List.getElem?_eq_none (by omega)] at hyR; simp at hyR
      obtain ⟨m1, m2, m3, m4⟩ := hMem
      have hcm : ∀ z, a ≤ z → z < a + cs.flatten.length*w → σ.mem z = μ0 z := fun z _ hz =>
        m2 z (Or.inl (by have := E.len; have := E.hab; rw [E.len] at hz; omega))
      have sx : Seg σ.mem (a + iL*w) x := h2q3sRows_read E.rows E.rowlen hxL hcm
      have sy : Seg σ.mem (a + iR*w) y := h2q3sRows_read E.rows E.rowlen hyR hcm
      have hxl : x.length = w := E.rowlen x (List.mem_of_getElem? hxL)
      have hyl : y.length = w := E.rowlen y (List.mem_of_getElem? hyR)
      have hlive : ∀ i, i < m → ∀ j < w, a + i*w + j < lim.space ∧
          ((a + i*w + j : ℕ) : ℤ) ∈ r := fun i hi j hj => by
        have h1 : (i+1)*w ≤ m*w := Nat.mul_le_mul_right _ hi
        have := E.hab; have := E.hsp
        refine ⟨by nlinarith, m3 ?_⟩
        have := E.live (i*w + j) (by nlinarith)
        rwa [← Nat.add_assoc] at this
      have hww : (w : ℤ) ≤ lim.word := by
        have : w ≤ m*w := Nat.le_mul_of_pos_left _ (by omega)
        have := E.hab; have := E.hsp
        have : w ≤ lim.space := by omega
        exact le_trans (by exact_mod_cast this) hsw
      have hcmp := h2q3s_cmp (P := P) (d := d) (σ := σ) (r := r) (x := x) (y := y) E.std g1 g10 g11 hww
        hxl hyl sx sy (hlive iL hiL) (hlive iR hiR)
      refine hcmp.mono (by simp [Cond.cost, Expr.cost] <;> omega) ?_
      rintro σ' r' ⟨hloc, hf, hm, hr⟩
      refine ⟨by rw [hloc 6 (by omega) (by omega) (by omega) (by omega)]; exact l6, ?_,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h2q3s_memI_mono ⟨m1, m2, m3, m4⟩ hm hr⟩
      · by_cases hxy : x ≤ y
        · rw [hf, if_pos hxy]
          exact Or.inl ⟨rfl, x, ln', rfl, Or.inr ⟨y, rn', rfl, hxy⟩⟩
        · rw [hf, if_neg hxy]
          exact Or.inr ⟨rfl, y, rn', rfl, Or.inr ⟨x, ln', rfl, hxy⟩⟩
      all_goals first
        | (rw [hloc _ (by omega) (by omega) (by omega) (by omega)]; assumption)
        | skip

/-- Copy the chosen record to the output (`v 13` is its address). -/
def h2q3sOTail : Stmt :=
  .set 14 (v 3 +' (v 6 *' v 1)) ;; h2q3sCopy 13 14 1 15

theorem h2q3s_tail {σ : State} {r : Set ℤ} {w ws t src : ℕ} (hS : Std lim)
    (l1 : σ.loc 1 = w) (l3 : σ.loc 3 = ws) (l6 : σ.loc 6 = t) (l13 : σ.loc 13 = src)
    (hsrc : ∀ j < w, src + j < lim.space ∧ ((src + j : ℕ) : ℤ) ∈ r)
    (hdis : src + w ≤ ws + t*w ∨ ws + t*w + w ≤ src) (hsp : ws + (t+1)*w ≤ lim.space) :
    IEnds lim P d h2q3sOTail σ r (40*w+60) fun σ' r' =>
      (∀ q, q ≠ 14 → q ≠ 15 → σ'.loc q = σ.loc q) ∧
      (∀ j < w, σ'.mem (ws + t*w + j) = σ.mem (src + j)) ∧
      (∀ z, (z < ws + t*w ∨ ws + t*w + w ≤ z) → σ'.mem z = σ.mem z) ∧
      r ⊆ r' ∧ ∀ j < w, ((ws + t*w + j : ℕ) : ℤ) ∈ r' := by
  have hw100 := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hsp' : ws + t*w + w ≤ lim.space := by nlinarith
  have htw : t*w ≤ lim.space := by nlinarith
  unfold h2q3sOTail
  have e14 : IPR lim σ r (v 3 +' (v 6 *' v 1)) ((ws + t*w : ℕ) : ℤ) :=
    IPR.addN (IPR.var l3) (IPR.mulN (IPR.var l6) (IPR.var l1) (cS _ htw)) (cS _ (by omega))
  refine IEnds.setI e14 (by simp [Expr.cost]) fun σ1 s1 sl1 sm1 => ?_
  have h13 : σ1.loc 13 = src := by rw [sl1 13 (by omega)]; exact l13
  have h1 : σ1.loc 1 = w := by rw [sl1 1 (by omega)]; exact l1
  have hcp := h2q3s_copy (P := P) (d := d) (σ := σ1) (r := r) (sr := 13) (dr := 14) (nr := 1) (jr := 15)
    (S := src) (D := ws + t*w) (n := w) hS h13 s1 h1 (by omega) (by omega) (by omega)
    (fun j hj => hsrc j hj) hdis hsp'
  refine hcp.mono (by simp [Expr.cost] <;> omega) ?_
  rintro σ' r' ⟨hloc, hm, hout, hr, hl⟩
  refine ⟨fun q h14 h15 => ?_, fun j hj => ?_, fun z hz => ?_, hr, hl⟩
  · rw [hloc q h15, sl1 q h14]
  · rw [hm j hj, sm1]
  · rw [hout z hz, sm1]

/-- A pass is between two output records. -/
def h2q3sPassI (m w a ws s : ℕ) (k5 : ℤ) (cs : List (List (List ℤ))) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (t : ℕ)
    (σ : State) (r : Set ℤ) : Prop :=
  ∃ out ln rn rest iL iR, h2q3sAbs cs t out ln rn rest iL iR ∧
    h2q3sReg m w a ws s k5 ln rn iL iR σ ∧ h2q3sMemI w a ws μ0 r0 t out σ r

theorem h2q3s_memI_step (E : H2q3sEnv lim m w a ws s cs μ0 r0) {t : ℕ} {out : List (List ℤ)}
    {x : List ℤ} {ix : ℕ} {σ σ' : State} {r r' : Set ℤ}
    (hMem : h2q3sMemI w a ws μ0 r0 t out σ r) (hout : out.length = t)
    (hol : ∀ row ∈ out, row.length = w) (hx : cs.flatten[ix]? = some x)
    (hc1 : ∀ j < w, σ'.mem (ws + t*w + j) = σ.mem (a + ix*w + j))
    (hc2 : ∀ z, (z < ws + t*w ∨ ws + t*w + w ≤ z) → σ'.mem z = σ.mem z)
    (hr : r ⊆ r') (hl : ∀ j < w, ((ws + t*w + j : ℕ) : ℤ) ∈ r') :
    h2q3sMemI w a ws μ0 r0 (t+1) (out ++ [x]) σ' r' := by
  obtain ⟨m1, m2, m3, m4⟩ := hMem
  have hcm : ∀ z, a ≤ z → z < a + cs.flatten.length*w → σ.mem z = μ0 z := fun z _ hz =>
    m2 z (Or.inl (by have := E.hab; rw [E.len] at hz; omega))
  have sx : Seg σ.mem (a + ix*w) x := h2q3sRows_read E.rows E.rowlen hx hcm
  have hxl : x.length = w := E.rowlen x (List.mem_of_getElem? hx)
  have hsucc : (t+1)*w = t*w + w := Nat.succ_mul t w
  refine ⟨?_, fun z hz => ?_, m3.trans hr, fun j hj => ?_⟩
  · refine h2q3sRows_append_one (h2q3sRows_congr m1 hol fun z hz1 hz2 => ?_) ?_
    · rw [hout] at hz2
      exact hc2 z (Or.inl (by omega))
    · intro j hj
      rw [hout]
      have hjw : j < w := by omega
      rw [hc1 j hjw]
      have := sx j hj
      rw [show a + ix*w + j = a + ix*w + j from rfl] at this
      exact this
  · rw [hsucc] at hz
    rw [hc2 z (by omega)]
    exact m2 z (by omega)
  · rw [hsucc] at hj
    by_cases hjt : j < t*w
    · exact hr (m4 j hjt)
    · have := hl (j - t*w) (by omega)
      rwa [show ws + t*w + (j - t*w) = ws + j by omega] at this

/-- Take the record and copy it. -/
def h2q3sPhaseC : Stmt :=
  .ite (v 12 =' k 1)
    (.set 13 (v 10) ;; .set 10 (v 10 +' v 1) ;; .set 7 (v 7 -' k 1))
    (.set 13 (v 11) ;; .set 11 (v 11 +' v 1) ;; .set 8 (v 8 -' k 1)) ;;
  h2q3sOTail

set_option maxHeartbeats 1000000 in
theorem h2q3s_phaseC_left (E : H2q3sEnv lim m w a ws s cs μ0 r0) {t : ℕ} {out : List (List ℤ)}
    {x : List ℤ} {ln' rn : List (List ℤ)} {rest : List (List (List ℤ))} {iL iR : ℕ} {σ : State}
    {r : Set ℤ} (hAbs : h2q3sAbs cs t out (x :: ln') rn rest iL iR)
    (hReg : h2q3sReg m w a ws s k5 (x :: ln') rn iL iR σ) (hMem : h2q3sMemI w a ws μ0 r0 t out σ r)
    (l6 : σ.loc 6 = t) (ht : t < m) (hf : σ.loc 12 = 1)
    (hle : rn = [] ∨ ∃ y rn', rn = y :: rn' ∧ x ≤ y) :
    IEnds lim P d h2q3sPhaseC σ r (40*w+100) fun σ' r' => σ'.loc 6 = t ∧
      h2q3sPassI m w a ws s k5 cs μ0 r0 (t+1) σ' r' := by
  have hw100 := E.std.const_le
  have hsw := E.std.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hlen := E.len
  have hxL := h2q3sAbs_headL hAbs
  have hiL : iL < m := by
    by_contra hh; rw [List.getElem?_eq_none (by omega)] at hxL; simp at hxL
  have hab := E.hab
  have hsp := E.hsp
  have hmw : (iL+1)*w ≤ m*w := Nat.mul_le_mul_right _ hiL
  have hmm : m ≤ m*w := Nat.le_mul_of_pos_right _ E.wpos
  have hlA := h2q3sAbs_len hAbs
  have htw : (t+1)*w ≤ m*w := Nat.mul_le_mul_right _ ht
  obtain ⟨g0, g1, g2, g3, g4, g7, g8, g10, g11, g5⟩ := hReg
  obtain ⟨hAbs', -⟩ := h2q3sAbs_left hAbs hle
  have hlive : ∀ j < w, a + iL*w + j < lim.space ∧ ((a + iL*w + j : ℕ) : ℤ) ∈ r := fun j hj => by
    refine ⟨by nlinarith, hMem.2.2.1 ?_⟩
    have := E.live (iL*w + j) (by nlinarith)
    rwa [← Nat.add_assoc] at this
  unfold h2q3sPhaseC
  have hc : ICR lim σ r (v 12 =' k 1) (σ.loc 12 = ((1 : ℕ) : ℤ)) :=
    ICR.eq (IPR.var rfl) (IPR.const (n := 1) (by omega))
  refine IEnds.iteI (Q₁ := fun σ' r' => σ'.loc 13 = ((a + iL*w : ℕ) : ℤ) ∧
      σ'.loc 10 = ((a + (iL+1)*w : ℕ) : ℤ) ∧ σ'.loc 7 = ((ln'.length : ℕ) : ℤ) ∧
      (∀ q, q ≠ 13 → q ≠ 10 → q ≠ 7 → σ'.loc q = σ.loc q) ∧ σ'.mem = σ.mem ∧ r' = r)
    30 hc (fun _ => ?_) (fun hn => absurd (by simpa using hf) hn)
    (by simp [Cond.cost, Expr.cost]) ?_
  · refine IEnds.setI (IPR.var g10) (by simp [Expr.cost]) fun σ1 s1 sl1 sm1 => ?_
    have h10 : σ1.loc 10 = ((a + iL*w : ℕ) : ℤ) := by rw [sl1 10 (by omega)]; exact g10
    have h1 : σ1.loc 1 = w := by rw [sl1 1 (by omega)]; exact g1
    have e2 : IPR lim σ1 r (v 10 +' v 1) ((a + iL*w + w : ℕ) : ℤ) :=
      IPR.addN (IPR.var h10) (IPR.var h1) (cS _ (by nlinarith))
    refine IEnds.setI e2 (by simp [Expr.cost]) fun σ2 s2 sl2 sm2 => ?_
    have h7 : σ2.loc 7 = ((x :: ln').length : ℕ) := by rw [sl2 7 (by omega), sl1 7 (by omega)]; exact g7
    have e3 : IPR lim σ2 r (v 7 -' k 1) (((x :: ln').length - 1 : ℕ) : ℤ) :=
      IPR.subN (IPR.var h7) (IPR.const (n := 1) (by omega)) (by simp) (cS _ (by simp only [List.length_cons] at hlA ⊢; omega))
    refine IEnds.setL e3 (by simp [Expr.cost]) fun σ3 s3 sl3 sm3 => ?_
    refine ⟨by rw [sl3 13 (by omega), sl2 13 (by omega)]; exact s1, ?_, by simpa using s3,
      fun q h13 h10' h7' => ?_, by rw [sm3, sm2, sm1], rfl⟩
    · rw [sl3 10 (by omega), s2]; congr 1; ring
    · rw [sl3 q h7', sl2 q h10', sl1 q h13]
  · rintro σ' r' ⟨c13, c10, c7, cq, cm, rfl⟩
    have tl := h2q3s_tail (P := P) (d := d) (σ := σ') (r := r') (src := a + iL*w) (w := w) (ws := ws)
      (t := t) E.std (by rw [cq 1 (by omega) (by omega) (by omega)]; exact g1)
      (by rw [cq 3 (by omega) (by omega) (by omega)]; exact g3)
      (by rw [cq 6 (by omega) (by omega) (by omega)]; exact l6) c13
      (fun j hj => by obtain ⟨h1, h2⟩ := hlive j hj; exact ⟨h1, h2⟩)
      (Or.inl (by nlinarith)) (by nlinarith)
    refine tl.mono (by simp [Cond.cost, Expr.cost] <;> omega) ?_
    rintro σ'' r'' ⟨hloc, hm, hout, hr, hl⟩
    have hmem' : ∀ j < w, σ''.mem (ws + t*w + j) = σ.mem (a + iL*w + j) := fun j hj => by
      rw [hm j hj, cm]
    refine ⟨by rw [hloc 6 (by omega) (by omega), cq 6 (by omega) (by omega) (by omega)]; exact l6,
      out ++ [x], ln', rn, rest, iL+1, iR, hAbs', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hloc 0 (by omega) (by omega), cq 0 (by omega) (by omega) (by omega)]; exact g0
    · rw [hloc 1 (by omega) (by omega), cq 1 (by omega) (by omega) (by omega)]; exact g1
    · rw [hloc 2 (by omega) (by omega), cq 2 (by omega) (by omega) (by omega)]; exact g2
    · rw [hloc 3 (by omega) (by omega), cq 3 (by omega) (by omega) (by omega)]; exact g3
    · rw [hloc 4 (by omega) (by omega), cq 4 (by omega) (by omega) (by omega)]; exact g4
    · rw [hloc 7 (by omega) (by omega)]; exact c7
    · rw [hloc 8 (by omega) (by omega), cq 8 (by omega) (by omega) (by omega)]; exact g8
    · rw [hloc 10 (by omega) (by omega)]; exact c10
    · rw [hloc 11 (by omega) (by omega), cq 11 (by omega) (by omega) (by omega)]; exact g11
    · rw [hloc 5 (by omega) (by omega), cq 5 (by omega) (by omega) (by omega)]; exact g5
    · refine h2q3s_memI_step E (σ := σ) hMem (by obtain ⟨-, -, ho, -⟩ := hAbs; exact ho)
        (fun row hrow => E.rowlen row (h2q3sAbs_out_mem hAbs row hrow)) hxL hmem'
        (fun z hz => by rw [hout z hz, cm]) hr hl

set_option maxHeartbeats 1000000 in
theorem h2q3s_phaseC_right (E : H2q3sEnv lim m w a ws s cs μ0 r0) {t : ℕ} {out : List (List ℤ)}
    {y : List ℤ} {ln rn' : List (List ℤ)} {rest : List (List (List ℤ))} {iL iR : ℕ} {σ : State}
    {r : Set ℤ} (hAbs : h2q3sAbs cs t out ln (y :: rn') rest iL iR)
    (hReg : h2q3sReg m w a ws s k5 ln (y :: rn') iL iR σ) (hMem : h2q3sMemI w a ws μ0 r0 t out σ r)
    (l6 : σ.loc 6 = t) (ht : t < m) (hf : σ.loc 12 = 0)
    (hle : ln = [] ∨ ∃ x ln', ln = x :: ln' ∧ ¬ x ≤ y) :
    IEnds lim P d h2q3sPhaseC σ r (40*w+100) fun σ' r' => σ'.loc 6 = t ∧
      h2q3sPassI m w a ws s k5 cs μ0 r0 (t+1) σ' r' := by
  have hw100 := E.std.const_le
  have hsw := E.std.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hlen := E.len
  have hyR := h2q3sAbs_headR hAbs
  have hiR : iR < m := by
    by_contra hh; rw [List.getElem?_eq_none (by omega)] at hyR; simp at hyR
  have hab := E.hab
  have hsp := E.hsp
  have hmw : (iR+1)*w ≤ m*w := Nat.mul_le_mul_right _ hiR
  have hmm : m ≤ m*w := Nat.le_mul_of_pos_right _ E.wpos
  have hlA := h2q3sAbs_len hAbs
  have htw : (t+1)*w ≤ m*w := Nat.mul_le_mul_right _ ht
  obtain ⟨g0, g1, g2, g3, g4, g7, g8, g10, g11, g5⟩ := hReg
  obtain ⟨hAbs', -⟩ := h2q3sAbs_right hAbs hle
  have hlive : ∀ j < w, a + iR*w + j < lim.space ∧ ((a + iR*w + j : ℕ) : ℤ) ∈ r := fun j hj => by
    refine ⟨by nlinarith, hMem.2.2.1 ?_⟩
    have := E.live (iR*w + j) (by nlinarith)
    rwa [← Nat.add_assoc] at this
  unfold h2q3sPhaseC
  have hc : ICR lim σ r (v 12 =' k 1) (σ.loc 12 = ((1 : ℕ) : ℤ)) :=
    ICR.eq (IPR.var rfl) (IPR.const (n := 1) (by omega))
  refine IEnds.iteI (Q₁ := fun σ' r' => σ'.loc 13 = ((a + iR*w : ℕ) : ℤ) ∧
      σ'.loc 11 = ((a + (iR+1)*w : ℕ) : ℤ) ∧ σ'.loc 8 = ((rn'.length : ℕ) : ℤ) ∧
      (∀ q, q ≠ 13 → q ≠ 11 → q ≠ 8 → σ'.loc q = σ.loc q) ∧ σ'.mem = σ.mem ∧ r' = r)
    30 hc (fun ht => absurd (by simpa using ht) (by rw [hf]; norm_num)) (fun _ => ?_)
    (by simp [Cond.cost, Expr.cost]) ?_
  · refine IEnds.setI (IPR.var g11) (by simp [Expr.cost]) fun σ1 s1 sl1 sm1 => ?_
    have h10 : σ1.loc 11 = ((a + iR*w : ℕ) : ℤ) := by rw [sl1 11 (by omega)]; exact g11
    have h1 : σ1.loc 1 = w := by rw [sl1 1 (by omega)]; exact g1
    have e2 : IPR lim σ1 r (v 11 +' v 1) ((a + iR*w + w : ℕ) : ℤ) :=
      IPR.addN (IPR.var h10) (IPR.var h1) (cS _ (by nlinarith))
    refine IEnds.setI e2 (by simp [Expr.cost]) fun σ2 s2 sl2 sm2 => ?_
    have h7 : σ2.loc 8 = ((y :: rn').length : ℕ) := by rw [sl2 8 (by omega), sl1 8 (by omega)]; exact g8
    have e3 : IPR lim σ2 r (v 8 -' k 1) (((y :: rn').length - 1 : ℕ) : ℤ) :=
      IPR.subN (IPR.var h7) (IPR.const (n := 1) (by omega)) (by simp) (cS _ (by simp only [List.length_cons] at hlA ⊢; omega))
    refine IEnds.setL e3 (by simp [Expr.cost]) fun σ3 s3 sl3 sm3 => ?_
    refine ⟨by rw [sl3 13 (by omega), sl2 13 (by omega)]; exact s1, ?_, by simpa using s3,
      fun q h13 h10' h7' => ?_, by rw [sm3, sm2, sm1], rfl⟩
    · rw [sl3 11 (by omega), s2]; congr 1; ring
    · rw [sl3 q h7', sl2 q h10', sl1 q h13]
  · rintro σ' r' ⟨c13, c10, c7, cq, cm, rfl⟩
    have tl := h2q3s_tail (P := P) (d := d) (σ := σ') (r := r') (src := a + iR*w) (w := w) (ws := ws)
      (t := t) E.std (by rw [cq 1 (by omega) (by omega) (by omega)]; exact g1)
      (by rw [cq 3 (by omega) (by omega) (by omega)]; exact g3)
      (by rw [cq 6 (by omega) (by omega) (by omega)]; exact l6) c13
      (fun j hj => by obtain ⟨h1, h2⟩ := hlive j hj; exact ⟨h1, h2⟩)
      (Or.inl (by nlinarith)) (by nlinarith)
    refine tl.mono (by simp [Cond.cost, Expr.cost] <;> omega) ?_
    rintro σ'' r'' ⟨hloc, hm, hout, hr, hl⟩
    have hmem' : ∀ j < w, σ''.mem (ws + t*w + j) = σ.mem (a + iR*w + j) := fun j hj => by
      rw [hm j hj, cm]
    refine ⟨by rw [hloc 6 (by omega) (by omega), cq 6 (by omega) (by omega) (by omega)]; exact l6,
      out ++ [y], ln, rn', rest, iL, iR+1, hAbs', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hloc 0 (by omega) (by omega), cq 0 (by omega) (by omega) (by omega)]; exact g0
    · rw [hloc 1 (by omega) (by omega), cq 1 (by omega) (by omega) (by omega)]; exact g1
    · rw [hloc 2 (by omega) (by omega), cq 2 (by omega) (by omega) (by omega)]; exact g2
    · rw [hloc 3 (by omega) (by omega), cq 3 (by omega) (by omega) (by omega)]; exact g3
    · rw [hloc 4 (by omega) (by omega), cq 4 (by omega) (by omega) (by omega)]; exact g4
    · rw [hloc 7 (by omega) (by omega), cq 7 (by omega) (by omega) (by omega)]; exact g7
    · rw [hloc 8 (by omega) (by omega)]; exact c7
    · rw [hloc 10 (by omega) (by omega), cq 10 (by omega) (by omega) (by omega)]; exact g10
    · rw [hloc 11 (by omega) (by omega)]; exact c10
    · rw [hloc 5 (by omega) (by omega), cq 5 (by omega) (by omega) (by omega)]; exact g5
    · refine h2q3s_memI_step E (σ := σ) hMem (by obtain ⟨-, -, ho, -⟩ := hAbs; exact ho)
        (fun row hrow => E.rowlen row (h2q3sAbs_out_mem hAbs row hrow)) hyR hmem'
        (fun z hz => by rw [hout z hz, cm]) hr hl

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, the record sort: one merge pass
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam H2q3s5

noncomputable section

/-- One output record of a pass. -/
def h2q3sIter : Stmt := h2q3sPhaseA ;; (h2q3sPhaseB ;; h2q3sPhaseC)

section

variable {lim : Limits} {P : Program} {d : ℕ} {m w a ws s : ℕ} {k5 : ℤ} {cs : List (List (List ℤ))}
  {μ0 : ℕ → ℤ} {r0 : Set ℤ}

theorem h2q3s_iter (E : H2q3sEnv lim m w a ws s cs μ0 r0) {t : ℕ} {σ : State} {r : Set ℤ}
    (hI : h2q3sPassI m w a ws s k5 cs μ0 r0 t σ r) (l6 : σ.loc 6 = t) (ht : t < m) :
    IEnds lim P d h2q3sIter σ r (100*w+400) fun σ' r' => σ'.loc 6 = t ∧
      h2q3sPassI m w a ws s k5 cs μ0 r0 (t+1) σ' r' := by
  obtain ⟨out, ln, rn, rest, iL, iR, hAbs, hReg, hMem⟩ := hI
  unfold h2q3sIter
  refine IEnds.thenI 110 (h2q3s_phaseA (P := P) (d := d) E hAbs hReg hMem l6 ht) (by omega) ?_
  rintro σ1 r1 ⟨l6', ln', rn', rest', iL', iR', hAbs', hne, hReg', hMem'⟩
  refine IEnds.thenI (60*w+100) (h2q3s_phaseB (P := P) (d := d) E hAbs' hReg' hMem' l6' ht hne)
    (by omega) ?_
  rintro σ2 r2 ⟨l6'', hTake, hReg'', hMem''⟩
  rcases hTake with ⟨hf, x, ln'', rfl, hle⟩ | ⟨hf, y, rn'', rfl, hle⟩
  · exact (h2q3s_phaseC_left (P := P) (d := d) E hAbs' hReg'' hMem'' l6'' ht hf hle).mono
      (by omega) (fun _ _ h => h)
  · exact (h2q3s_phaseC_right (P := P) (d := d) E hAbs' hReg'' hMem'' l6'' ht hf hle).mono
      (by omega) (fun _ _ h => h)

theorem h2q3sPassI_update {t : ℕ} {σ : State} {r : Set ℤ} {v : ℤ}
    (h : h2q3sPassI m w a ws s k5 cs μ0 r0 t σ r) :
    h2q3sPassI m w a ws s k5 cs μ0 r0 t { σ with loc := Function.update σ.loc 6 v } r := by
  obtain ⟨out, ln, rn, rest, iL, iR, hAbs, ⟨g0, g1, g2, g3, g4, g7, g8, g10, g11, g5⟩, hMem⟩ := h
  refine ⟨out, ln, rn, rest, iL, iR, hAbs, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hMem⟩
  all_goals first
    | (simp only [Function.update_apply]; rw [if_neg (by omega)]; assumption)
    | skip

theorem h2q3s_loop (E : H2q3sEnv lim m w a ws s cs μ0 r0) {σ : State} {r : Set ℤ}
    (hI0 : h2q3sPassI m w a ws s k5 cs μ0 r0 0 { σ with loc := Function.update σ.loc 6 0 } r) :
    IEnds lim P d (Stmt.for 6 (v 0) h2q3sIter) σ r (m*(100*w+408)+6) fun σ' r' =>
      h2q3sPassI m w a ws s k5 cs μ0 r0 m σ' r' := by
  have hsw := E.std.space_le
  have hmm : m ≤ m*w := Nat.le_mul_of_pos_right _ E.wpos
  have hmw : (m : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by have := E.hab; have := E.hsp; omega : m ≤ lim.space)) hsw
  refine IEnds.for (h2q3sPassI m w a ws s k5 cs μ0 r0) m (100*w+400) hI0 ?_ ?_ ?_ hmw ?_
  · intro j σ1 r1 hj hl hI
    refine (h2q3s_iter (P := P) (d := d) E hI hl hj).mono (by omega) ?_
    rintro σ' r' ⟨h6, hI'⟩
    exact ⟨h6, h2q3sPassI_update hI'⟩
  · intro σ1 r1 hl hI
    exact hI
  · intro j σ1 r1 hj hl hI
    obtain ⟨out, ln, rn, rest, iL, iR, hAbs, ⟨g0, -⟩, hMem⟩ := hI
    exact ⟨trivial, by simpa [Expr.val] using g0, trivial⟩
  · simp [Expr.cost]; nlinarith


theorem h2q3s_flat_len {w : ℕ} : ∀ {L : List (List ℤ)}, (∀ row ∈ L, row.length = w) →
    L.flatten.length = L.length * w
  | [], _ => by simp
  | r :: L, h => by
    have := h2q3s_flat_len (w := w) (L := L) (fun row hr => h row (List.mem_cons_of_mem _ hr))
    rw [List.flatten_cons, List.length_append, this, h r (by simp), List.length_cons, Nat.succ_mul]
    ring

/-- One merge pass: runs of `s` into runs of `2s`, through the scratch. -/
def h2q3sPass : Stmt :=
  .set 7 (k 0) ;; (.set 8 (k 0) ;; (.set 10 (v 2) ;; (.set 11 (v 2) ;;
    (Stmt.for 6 (v 0) h2q3sIter ;; (.set 13 (v 3) ;; (.set 14 (v 2) ;;
      (.set 16 (v 0 *' v 1) ;; h2q3sCopy 13 14 16 15)))))))

set_option maxHeartbeats 1000000 in
theorem h2q3s_pass (E : H2q3sEnv lim m w a ws s cs μ0 r0) {σ : State} {r : Set ℤ}
    (l0 : σ.loc 0 = m) (l1 : σ.loc 1 = w) (l2 : σ.loc 2 = a) (l3 : σ.loc 3 = ws)
    (l4 : σ.loc 4 = s) (l5 : σ.loc 5 = k5) (hm : σ.mem = μ0) (hr : r0 ⊆ r) :
    IEnds lim P d h2q3sPass σ r (m*(140*w+408)+100) fun σ' r' =>
      σ'.loc 0 = m ∧ σ'.loc 1 = w ∧ σ'.loc 2 = a ∧ σ'.loc 3 = ws ∧ σ'.loc 4 = s ∧ σ'.loc 5 = k5 ∧
      Seg σ'.mem a (h2q3sPM cs).flatten.flatten ∧
      (∀ z, (z < a ∨ a + m*w ≤ z) → (z < ws ∨ ws + m*w ≤ z) → σ'.mem z = μ0 z) ∧ r0 ⊆ r' ∧
      ∀ j < m*w, ((a + j : ℕ) : ℤ) ∈ r' := by
  have hw100 := E.std.const_le
  have hsw := E.std.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hab := E.hab
  have hsp := E.hsp
  have hlen := E.len
  have hmm : m ≤ m*w := Nat.le_mul_of_pos_right _ E.wpos
  unfold h2q3sPass
  refine IEnds.setI (IPR.const (n := 0) (by omega)) (by simp [Expr.cost]) fun σ1 s1 sl1 sm1 => ?_
  refine IEnds.setI (IPR.const (n := 0) (by omega)) (by simp [Expr.cost]) fun σ2 s2 sl2 sm2 => ?_
  refine IEnds.setI (IPR.var (x := 2) (z := (a : ℤ)) (by rw [sl2 2 (by omega), sl1 2 (by omega)]; exact l2))
    (by simp [Expr.cost]) fun σ3 s3 sl3 sm3 => ?_
  refine IEnds.setI (IPR.var (x := 2) (z := (a : ℤ)) (by rw [sl3 2 (by omega), sl2 2 (by omega), sl1 2 (by omega)]; exact l2))
    (by simp [Expr.cost]) fun σ4 s4 sl4 sm4 => ?_
  have g : ∀ q, q ≠ 7 → q ≠ 8 → q ≠ 10 → q ≠ 11 → σ4.loc q = σ.loc q := fun q a b c e => by
    rw [sl4 q e, sl3 q c, sl2 q b, sl1 q a]
  have m4 : σ4.mem = μ0 := by rw [sm4, sm3, sm2, sm1, hm]
  have hU : ∀ q, q ≠ 6 → ({ σ4 with loc := Function.update σ4.loc 6 0 } : State).loc q = σ4.loc q :=
    fun q h => by simp [Function.update_apply, h]
  have e140 : m*(140*w+408) = m*(100*w+408) + 40*(m*w) := by ring
  refine IEnds.thenI (Q₁ := h2q3sPassI m w a ws s k5 cs μ0 r0 m) (m*(100*w+408)+6) ?_
    (by simp [Expr.cost] <;> omega) ?_
  · refine h2q3s_loop (P := P) (d := d) E ?_
    refine ⟨[], [], [], cs, 0, 0, h2q3sAbs_init cs, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      h2q3sRows_nil _ _ _, fun z _ => ?_, hr, fun j hj => by simp at hj⟩
    · rw [hU 0 (by omega), g 0 (by omega) (by omega) (by omega) (by omega)]; exact l0
    · rw [hU 1 (by omega), g 1 (by omega) (by omega) (by omega) (by omega)]; exact l1
    · rw [hU 2 (by omega), g 2 (by omega) (by omega) (by omega) (by omega)]; exact l2
    · rw [hU 3 (by omega), g 3 (by omega) (by omega) (by omega) (by omega)]; exact l3
    · rw [hU 4 (by omega), g 4 (by omega) (by omega) (by omega) (by omega)]; exact l4
    · rw [hU 7 (by omega), sl4 7 (by omega), sl3 7 (by omega), sl2 7 (by omega)]; simpa using s1
    · rw [hU 8 (by omega), sl4 8 (by omega), sl3 8 (by omega)]; simpa using s2
    · rw [hU 10 (by omega), sl4 10 (by omega)]; simpa using s3
    · rw [hU 11 (by omega)]; simpa using s4
    · rw [hU 5 (by omega), g 5 (by omega) (by omega) (by omega) (by omega)]; exact l5
    · show σ4.mem z = μ0 z
      rw [m4]
  · rintro σ5 r5 ⟨out, ln, rn, rest, iL, iR, hAbs, ⟨g0, g1, g2, g3, g4, g7, g8, g10, g11, g5⟩, hMem⟩
    have hAbs' : h2q3sAbs cs cs.flatten.length out ln rn rest iL iR := by rw [hlen]; exact hAbs
    have hout := h2q3sAbs_final hAbs'
    have hol : ∀ row ∈ out, row.length = w := fun row hrow => E.rowlen row (h2q3sAbs_out_mem hAbs row hrow)
    obtain ⟨m1, m2, m3, m4⟩ := hMem
    have hol' : out.length = m := by obtain ⟨-, -, ho, -⟩ := hAbs; exact ho
    have hsegOut : Seg σ5.mem ws out.flatten := (h2q3s_rows_iff hol).mpr m1
    have hflen : out.flatten.length = m*w := by rw [h2q3s_flat_len hol, hol']
    refine IEnds.setI (IPR.var g3) (by simp [Expr.cost] <;> omega) fun σ6 s6 sl6 sm6 => ?_
    have g2' : σ6.loc 2 = a := by rw [sl6 2 (by omega)]; exact g2
    refine IEnds.setI (IPR.var g2') (by simp [Expr.cost] <;> omega) fun σ7 s7 sl7 sm7 => ?_
    have h7_0 : σ7.loc 0 = m := by rw [sl7 0 (by omega), sl6 0 (by omega)]; exact g0
    have h7_1 : σ7.loc 1 = w := by rw [sl7 1 (by omega), sl6 1 (by omega)]; exact g1
    have e16 : IPR lim σ7 r5 (v 0 *' v 1) ((m*w : ℕ) : ℤ) :=
      IPR.mulN (IPR.var h7_0) (IPR.var h7_1) (cS _ (by omega))
    refine IEnds.setI e16 (by simp [Expr.cost] <;> omega) fun σ8 s8 sl8 sm8 => ?_
    have h13 : σ8.loc 13 = ws := by rw [sl8 13 (by omega), sl7 13 (by omega)]; exact s6
    have h14 : σ8.loc 14 = a := by rw [sl8 14 (by omega)]; exact s7
    have hcp := h2q3s_copy (P := P) (d := d) (σ := σ8) (r := r5) (sr := 13) (dr := 14) (nr := 16)
      (jr := 15) (S := ws) (D := a) (n := m*w) E.std h13 h14 s8 (by omega) (by omega) (by omega)
      (fun j hj => ⟨by omega, m4 j hj⟩) (Or.inr hab) (by omega)
    refine hcp.mono (by simp [Expr.cost] <;> omega) ?_
    rintro σ' r' ⟨hloc, hm, hfr, hr', hl⟩
    have e8 : σ8.mem = σ5.mem := by rw [sm8, sm7, sm6]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hloc 0 (by omega), sl8 0 (by omega), sl7 0 (by omega), sl6 0 (by omega)]; exact g0
    · rw [hloc 1 (by omega), sl8 1 (by omega), sl7 1 (by omega), sl6 1 (by omega)]; exact g1
    · rw [hloc 2 (by omega), sl8 2 (by omega), sl7 2 (by omega), sl6 2 (by omega)]; exact g2
    · rw [hloc 3 (by omega), sl8 3 (by omega), sl7 3 (by omega), sl6 3 (by omega)]; exact g3
    · rw [hloc 4 (by omega), sl8 4 (by omega), sl7 4 (by omega), sl6 4 (by omega)]; exact g4
    · rw [hloc 5 (by omega), sl8 5 (by omega), sl7 5 (by omega), sl6 5 (by omega)]; exact g5
    · rw [← hout]
      intro i hi
      rw [hflen] at hi
      rw [hm i hi, e8]
      exact hsegOut i (by rw [hflen]; exact hi)
    · intro z hz1 hz2
      rw [hfr z (by omega), e8, m2 z (by omega)]
    · exact m3.trans hr'
    · exact hl

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, the record sort: the passes
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam H2q3s5

noncomputable section

theorem h2q3s_sumbound (m X : ℕ) :
    ∑ j ∈ Finset.range m, (38 + (if 2^j < m then X else 0)) ≤ 38*m + (Nat.log 2 m + 1)*X := by
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h : ∑ j ∈ Finset.range m, (if 2^j < m then X else 0) =
      ((Finset.range m).filter (fun j => 2^j < m)).card * X := by
    rw [← Finset.sum_filter]; simp
  rw [h]
  have hc : ((Finset.range m).filter (fun j => 2^j < m)).card ≤ Nat.log 2 m + 1 := by
    have : (Finset.range m).filter (fun j => 2^j < m) ⊆ Finset.range (Nat.log 2 m + 1) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hj.2.le
      omega
    simpa using Finset.card_le_card this
  have := Nat.mul_le_mul_right X hc
  omega

theorem h2q3s_flat_singletons (rows : List (List ℤ)) : (rows.map fun r => [r]).flatten = rows := by
  induction rows with
  | nil => rfl
  | cons r t ih => simp [ih]

/-- The sort: doubling run width `v 4` until it reaches `m` (at most `m` rounds, idle ones are
cheap). -/
def h2q3sSortBody : Stmt :=
  .set 4 (k 1) ;; Stmt.for 5 (v 0)
    (.ite (v 4 <' v 0) (h2q3sPass ;; .set 4 (v 4 +' v 4)) .skip)

/-- The invariant of the passes loop after `j` rounds. -/
def h2q3sDrvI (m w a ws : ℕ) (rows : List (List ℤ)) (μ : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ)
    (σ : State) (r : Set ℤ) : Prop :=
  ∃ (s : ℕ) (cs : List (List (List ℤ))), σ.loc 0 = m ∧ σ.loc 1 = w ∧ σ.loc 2 = a ∧ σ.loc 3 = ws ∧
    σ.loc 4 = s ∧ h2q3sGood s cs ∧ cs.flatten.Perm rows ∧ 1 ≤ s ∧ s ≤ 2*m+1 ∧ min (2^j) m ≤ s ∧
    Seg σ.mem a cs.flatten.flatten ∧
    (∀ z, (z < a ∨ a + m*w ≤ z) → (z < ws ∨ ws + m*w ≤ z) → σ.mem z = μ z) ∧ r0 ⊆ r ∧
    ∀ i < m*w, ((a + i : ℕ) : ℤ) ∈ r


section

variable {lim : Limits} {P : Program} {d : ℕ} {m w a ws : ℕ} {rows : List (List ℤ)} {μ : ℕ → ℤ}
  {r0 : Set ℤ}

theorem h2q3sDrvI_update {j : ℕ} {σ : State} {r : Set ℤ} {v : ℤ}
    (h : h2q3sDrvI m w a ws rows μ r0 j σ r) :
    h2q3sDrvI m w a ws rows μ r0 j { σ with loc := Function.update σ.loc 5 v } r := by
  obtain ⟨s, cs, g0, g1, g2, g3, g4, hg, hp, hs1, hs2, hmin, hseg, hfr, hr0, hl⟩ := h
  refine ⟨s, cs, ?_, ?_, ?_, ?_, ?_, hg, hp, hs1, hs2, hmin, hseg, hfr, hr0, hl⟩
  all_goals first
    | (simp only [Function.update_apply]; rw [if_neg (by omega)]; assumption)
    | skip

set_option maxHeartbeats 2000000 in
theorem h2q3s_drv_round (hS : Std lim) (hw : 0 < w) (hlen : rows.length = m)
    (hrl : ∀ row ∈ rows, row.length = w) (hab : a + m*w ≤ ws) (hsp : ws + m*w ≤ lim.space)
    {j : ℕ} {σ : State} {r : Set ℤ} (hI : h2q3sDrvI m w a ws rows μ r0 j σ r)
    (l5 : σ.loc 5 = j) :
    IEnds lim P d (.ite (v 4 <' v 0) (h2q3sPass ;; .set 4 (v 4 +' v 4)) .skip) σ r
      (30 + (if 2^j < m then m*(140*w+408)+120 else 0)) fun σ' r' =>
        σ'.loc 5 = j ∧ h2q3sDrvI m w a ws rows μ r0 (j+1) σ' r' := by
  have hw100 := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hmm : m ≤ m*w := Nat.le_mul_of_pos_right _ hw
  obtain ⟨s, cs, g0, g1, g2, g3, g4, hg, hp, hs1, hs2, hmin, hseg, hfr, hr0, hl⟩ := hI
  have hc : ICR lim σ r (v 4 <' v 0) ((s : ℤ) < (m : ℤ)) := ICR.lt (IPR.var g4) (IPR.var g0)
  refine IEnds.iteL hc (fun ht => ?_) (fun ht => ?_) (by simp [Cond.cost, Expr.cost] <;> omega)
  · have hsm : s < m := by exact_mod_cast ht
    have h2j : 2^j < m := by
      have : min (2^j) m ≤ s := hmin
      omega
    rw [if_pos h2j]
    have hcl : ∀ row ∈ cs.flatten, row.length = w := fun row hrow => hrl row (hp.mem_iff.mp hrow)
    have hflen : cs.flatten.length = m := by rw [hp.length_eq, hlen]
    have E : H2q3sEnv lim m w a ws s cs σ.mem r := ⟨hS, hw, hg, hcl, hflen,
      (h2q3s_rows_iff hcl).mp hseg, fun i hi => hl i hi, hab, hsp⟩
    refine IEnds.thenI (m*(140*w+408)+100) (h2q3s_pass (P := P) (d := d) (k5 := (j : ℤ)) E g0 g1 g2 g3 g4
      l5 rfl subset_rfl) (by simp [Cond.cost, Expr.cost] <;> omega) ?_
    rintro σ1 r1 ⟨q0, q1, q2, q3, q4, q5, hseg1, hfr1, hr1, hl1⟩
    have e2s : s + s ≤ lim.space := by omega
    refine IEnds.setL (IPR.addN (IPR.var q4) (IPR.var q4) (cS _ e2s)) (by simp [Expr.cost] <;> omega)
      fun σ2 s2 sl2 sm2 => ?_
    refine ⟨by rw [sl2 5 (by omega)]; exact q5, s + s, h2q3sPM cs, ?_, ?_, ?_, ?_, s2,
      h2q3sGood_pm s cs hg |> fun h => by simpa [two_mul] using h, ?_, by omega, by omega, ?_, ?_,
      ?_, ?_, ?_⟩
    · rw [sl2 0 (by omega)]; exact q0
    · rw [sl2 1 (by omega)]; exact q1
    · rw [sl2 2 (by omega)]; exact q2
    · rw [sl2 3 (by omega)]; exact q3
    · exact (h2q3sPM_perm cs).trans hp
    · have : min (2^j) m ≤ s := hmin
      have h3 : 2^j ≤ s := by omega
      have : 2^(j+1) = 2*2^j := by ring
      omega
    · show Seg σ2.mem a (h2q3sPM cs).flatten.flatten
      rw [sm2]; exact hseg1
    · intro z hz1 hz2
      show σ2.mem z = μ z
      rw [sm2, hfr1 z hz1 hz2, hfr z hz1 hz2]
    · exact hr0.trans hr1
    · exact hl1
  · have hsm : m ≤ s := by
      have : ¬ (s : ℤ) < m := ht
      omega
    refine IEnds.skip ⟨l5, s, cs, g0, g1, g2, g3, g4, hg, hp, hs1, hs2, ?_, hseg, hfr, hr0, hl⟩
    exact le_trans (min_le_right _ _) hsm

end


theorem h2q3s_cost_arith (m w u : ℕ) (hu : 1 ≤ u) :
    38*m + u*(m*(140*w+408)+120) + 20 ≤ 500*((m+1)*u*(w+1)) := by
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  nlinarith [Nat.zero_le (v*m*w), Nat.zero_le (v*m), Nat.zero_le (v*w), Nat.zero_le v,
    Nat.zero_le (m*w), Nat.zero_le (m), Nat.zero_le w]


section

variable {lim : Limits} {P : Program} {d : ℕ} {m w a ws : ℕ} {rows : List (List ℤ)} {μ : ℕ → ℤ}
  {r0 : Set ℤ}

set_option maxHeartbeats 4000000 in
theorem h2q3s_sort_body (hS : Std lim) (hw : 0 < w) (hlen : rows.length = m)
    (hrl : ∀ row ∈ rows, row.length = w) (hseg : Seg μ a rows.flatten)
    (hdense : oracleLightDenseSpan r0 a (m*w)) (hab : a + m*w ≤ ws) (hsp : ws + m*w ≤ lim.space)
    (hmw : ((m*w : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3sSortBody ⟨frame [(m : ℤ), (w : ℤ), (a : ℤ), (ws : ℤ)], μ⟩ r0
      (500*((m+1)*(Nat.log 2 m+1)*(w+1))) fun σ' r' =>
        SameOn (fun y => (y < a ∨ a + m*w ≤ y) ∧ (y < ws ∨ ws + m*w ≤ y)) μ σ'.mem ∧ r0 ⊆ r' ∧
          oracleLightDenseSpan r' a (m*w) ∧ Seg σ'.mem a (h2Q3NSorted rows).flatten := by
  have hw100 := hS.const_le
  have hsw := hS.space_le
  have hmm : m ≤ m*w := Nat.le_mul_of_pos_right _ hw
  have hmw' : (m : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hmm) hmw
  have f0 : (⟨frame [(m : ℤ), (w : ℤ), (a : ℤ), (ws : ℤ)], μ⟩ : State).loc 0 = m := by simp [frame]
  have f1 : (⟨frame [(m : ℤ), (w : ℤ), (a : ℤ), (ws : ℤ)], μ⟩ : State).loc 1 = w := by simp [frame]
  have f2 : (⟨frame [(m : ℤ), (w : ℤ), (a : ℤ), (ws : ℤ)], μ⟩ : State).loc 2 = a := by simp [frame]
  have f3 : (⟨frame [(m : ℤ), (w : ℤ), (a : ℤ), (ws : ℤ)], μ⟩ : State).loc 3 = ws := by simp [frame]
  have hlive : ∀ i < m*w, ((a + i : ℕ) : ℤ) ∈ r0 := fun i hi => by
    have := hdense i (by positivity) (by exact_mod_cast hi)
    simpa using this
  have hA : 1 ≤ (m+1)*(Nat.log 2 m+1)*(w+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold h2q3sSortBody
  refine IEnds.setI (IPR.const (n := 1) (by omega)) (by simp [Expr.cost]; omega)
    fun σ1 s1 sl1 sm1 => ?_
  have m1 : σ1.mem = μ := sm1
  refine IEnds.forVar (lim := lim) (P := P) (d := d) (i := 5) (hi := v 0)
    (I := h2q3sDrvI m w a ws rows μ r0) m (fun j => 30 + (if 2^j < m then m*(140*w+408)+120 else 0))
    ?_ ?_ ?_ ?_ hmw' ?_
  · refine ⟨1, rows.map (fun r => [r]), ?_, ?_, ?_, ?_, ?_, h2q3sGood_init rows, ?_, le_rfl,
      by omega, ?_, ?_, ?_, subset_rfl, hlive⟩
    · simp only [Function.update_apply]; rw [if_neg (by omega), sl1 0 (by omega)]; exact f0
    · simp only [Function.update_apply]; rw [if_neg (by omega), sl1 1 (by omega)]; exact f1
    · simp only [Function.update_apply]; rw [if_neg (by omega), sl1 2 (by omega)]; exact f2
    · simp only [Function.update_apply]; rw [if_neg (by omega), sl1 3 (by omega)]; exact f3
    · simp only [Function.update_apply]; rw [if_neg (by omega)]; simpa using s1
    · rw [h2q3s_flat_singletons]
    · simp
    · show Seg σ1.mem a _
      rw [m1, h2q3s_flat_singletons]; exact hseg
    · intro z _ _
      show σ1.mem z = μ z
      rw [m1]
  · intro j σ r hj hl hI
    refine (h2q3s_drv_round (P := P) (d := d) hS hw hlen hrl hab hsp hI hl).mono le_rfl ?_
    rintro σ' r' ⟨h5, hI'⟩
    exact ⟨h5, h2q3sDrvI_update hI'⟩
  · intro σ r hl hI
    obtain ⟨s, cs, g0, g1, g2, g3, g4, hg, hp, hs1, hs2, hmin, hseg', hfr, hr0, hl'⟩ := hI
    have hflen : cs.flatten.length = m := by rw [hp.length_eq, hlen]
    have hms : m ≤ s := by
      have := Nat.lt_two_pow_self (n := m)
      have : min (2^m) m ≤ s := hmin
      omega
    have hsorted := h2q3sGood_final hg (by omega)
    have heq : cs.flatten = h2Q3NSorted rows := h2q3s_sorted_eq hp hsorted
    refine ⟨fun b hb => hfr b hb.1 hb.2, hr0, fun i hi0 hi1 => ?_, heq ▸ hseg'⟩
    have := hl' i.toNat (by omega)
    have e : ((a + i.toNat : ℕ) : ℤ) = (a : ℤ) + i := by omega
    rwa [e] at this
  · intro j σ r hj hl hI
    obtain ⟨s, cs, g0, -⟩ := hI
    exact ⟨trivial, by simpa [Expr.val] using g0, trivial⟩
  · have h1 := h2q3s_sumbound m (m*(140*w+408)+120)
    have h2 := h2q3s_cost_arith m w (Nat.log 2 m + 1) (by omega)
    have e : ∑ j ∈ Finset.range m, ((v 0).cost + (30 + (if 2^j < m then m*(140*w+408)+120 else 0)) + 7) =
        ∑ j ∈ Finset.range m, (38 + (if 2^j < m then m*(140*w+408)+120 else 0)) :=
      Finset.sum_congr rfl fun j _ => by simp [Expr.cost]; ring
    rw [e]
    simp only [Expr.cost]
    omega

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, the record sort leaf `h2q3nlib_sort`

Bottom-up merge sort of `m` records of width `w` at `a`, through the scratch at `ws`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5
  APSP.PriceCertificate

noncomputable section

theorem h2q3s_sort_spec (P : Program) (p : ℕ) (hP : P[p]? = some h2q3sSortBody) :
    H2Q3NSortSpec 500 p P := by
  intro lim d m w a ws rows μ r hS hd hw hlen hrl hseg hdense hab hsp hmw
  refine IMeets.of_body hP ?_
  refine (h2q3s_sort_body (P := P) (d := d) hS hw hlen hrl hseg hdense hab hsp hmw).mono le_rfl ?_
  intro σ' r' h
  exact h

def h2q3sSortLeaf : H2Q3NLeaf (H2Q3NSortSpec 500) where
  lib := [h2q3sSortBody]
  ent := 0
  spec P base hI := by
    have hP : P[base+0]? = some h2q3sSortBody := by simpa using hI 0 (by simp)
    exact h2q3s_sort_spec P (base+0) hP

/-- (leaf, M) The record sort. -/
theorem h2q3nlib_sort_done : stub_pi% @h2q3nlib_sort.stmt :=
  ⟨500, ⟨h2q3sSortLeaf⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, cost: the item count is at most the incidence count
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3ngkc_link {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (k : H2Q3NIObj C x hp)
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    ∃ hreq : ∀ z, k.o.D.request z < k.o.D.tags,
      ∀ z, (k.ie z).length ≤
        ((h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).route z).card := by
  classical
  obtain ⟨hRo, -, -, -, -, -, htab, -⟩ := hRec
  obtain ⟨hreq, hsmp⟩ := h2q3nmr_ho_facts C Q Nb M ε ps lim hn source plan b hb mem live k.o hRo
  refine ⟨hreq, fun z => ?_⟩
  set S := ownerSys C k.o.G k.o.sel k.o.smp hreq with hS
  have hex : ∀ e, h2Q3NRte k.o z e →
      ∃ g ∈ S.route z, h2q3nmrDesc C k.o.G k.o.sel k.o.smp hreq g = e := by
    intro e he
    obtain ⟨c, hv, p, ω, hed, hf⟩ := he
    have hω : ∀ f, ω f ∈ (k.o.smp (k.o.tau z) c f (p f)).toFinset :=
      fun f => List.mem_toFinset.2 (hf f).2.1
    refine ⟨h2q3nmrMk C k.o.G k.o.sel k.o.smp hreq (k.o.tau z) c hv
      (h2q3nmrU C k.o.G k.o.sel k.o.smp (k.o.tau z) c p ω hω) ⟨k.o.D.request z, hreq z⟩, ?_, ?_⟩
    · exact (h2q3nmr_route_mk C k.o.G k.o.sel k.o.smp hreq z _ _ _ _ _).2
        ⟨rfl, rfl, fun f => ⟨p f, ω f, hω f, rfl, (hf f).1, (hf f).2.2⟩⟩
    · rw [h2q3nmr_desc_mk]; exact hed.symm
  have hnd : (k.ie z).Nodup := (htab z).2.2.2.2.1
  have hmem := (htab z).2.2.2.2.2
  by_cases h0 : (k.ie z).length = 0
  · rw [h0]; exact Nat.zero_le _
  obtain ⟨e0, he0⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero h0)
  haveI : Nonempty S.G := ⟨(hex e0 ((hmem e0).1 he0)).choose⟩
  choose! f hf using hex
  calc (k.ie z).length = (k.ie z).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (S.route z).card := by
        refine Finset.card_le_card_of_injOn f (fun e he => ?_) (fun e he e' he' h => ?_)
        · exact (hf e ((hmem e).1 (List.mem_toFinset.1 he))).1
        · have h1 := (hf e ((hmem e).1 (List.mem_toFinset.1 he))).2
          have h2 := (hf e' ((hmem e').1 (List.mem_toFinset.1 he'))).2
          rw [← h1, ← h2, h]
    _ = _ := (Finset.card_map _).symm

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, cost: a log factor on the incidence count fits the envelope
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

set_option maxHeartbeats 1600000 in
/-- `X·(log n+1) ≤ K·(env+1)` for `X ≤ rowC·n^{incidence exponent}`. -/
theorem h2q3ngkc_env (M : H2MMenu) : ∃ K : ℕ, ∀ (x : OracleInst) [NeZero x.p],
    h2Regular 0 (foldedScratchOracleTask.pars x) → ∀ X : ℕ,
    (X : ℝ) ≤ M.rowC*(x.n : ℝ)^(savedHighSparseIncidenceExponent
      (h2Phase (foldedScratchOracleTask.pars x)) M.rate) →
    ((X*(Nat.log 2 x.n+1) : ℕ) : ℝ) ≤ K*((h2Env (foldedScratchOracleTask.pars x) : ℝ)+1) := by
  set ε : ℝ := h2EnvSlack with hεd
  have hε0 : 0 < ε := by norm_num [ε, h2EnvSlack]
  set A : ℝ := 2/ε+1 with hA
  have hA1 : 0 ≤ A := by positivity
  refine ⟨⌈M.rowC*A⌉₊, fun x _ hReg X hX => ?_⟩
  obtain ⟨hN,hs,hp2,hpb⟩ := hReg
  set pars := foldedScratchOracleTask.pars x with hpars
  have hnx : parN pars = x.n := rfl
  set n := parN pars with hn
  set p := parP pars with hpdef
  have hb0 : fullFoldWitnessBlockExponent+1/10^14 ≤ 1 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have hbpos : 0 < fullFoldWitnessBlockExponent+1/10^14 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have hn1 : 1 ≤ n := by
    by_contra h
    have h0 : n = 0 := by omega
    have : (p : ℝ) ≤ 0 := by
      have := hpb
      rw [h0, Nat.cast_zero, Real.zero_rpow hbpos.ne'] at this
      exact_mod_cast this
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hpn : p ≤ n := by
    have h1 : (p : ℝ) ≤ n := hpb.trans (by
      calc (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) ≤ (n : ℝ)^(1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hnR hb0
        _ = n := Real.rpow_one _)
    exact_mod_cast h1
  have hn1R : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hφ : 0 ≤ h2Phase pars := by
    unfold h2Phase
    exact Real.logb_nonneg hn1R (by exact_mod_cast (show 1 ≤ p by omega))
  set φ := h2Phase pars with hφdef
  have hb : 0 ≤ fullFoldWitnessBlockExponent := by unfold fullFoldWitnessBlockExponent; positivity
  have hrate : M.rate ≤ savedHighSparseReadBudget+1/10^10 := M.hRate
  have hE1 : savedHighSparseIncidenceExponent φ M.rate ≤
      savedHighSparseIncidenceExponent φ (savedHighSparseReadBudget+1/10^10) := by
    unfold savedHighSparseIncidenceExponent
    nlinarith [mul_le_mul_of_nonneg_left hrate (add_nonneg hb hφ)]
  have hE2 : savedHighSparseIncidenceExponent φ (savedHighSparseReadBudget+1/10^10) ≤
      savedHighSparsePerTrialReadExponent φ := by
    have h1 := savedHighSparseIncidenceExponent_le_read φ savedHighSparseReadBudget 0 hφ le_rfl
      (by norm_num)
    simp only [savedHighSparseIncidenceExponent, savedHighSparsePerTrialReadExponent,
      savedHighSparseReadBudget, savedFullFoldPhaseSavings] at *
    norm_num [fullFoldWitnessBlockExponent, fullFoldWitnessPrimeRounds] at *
    nlinarith
  have hEnv : (n : ℝ)^(savedHighSparsePerTrialReadExponent φ+h2EnvSlack) ≤ (h2Env pars : ℝ) := by
    refine le_trans ?_ (h2Env_ceil_le _)
    refine le_trans ?_ (Nat.le_ceil _)
    have : (0 : ℝ) ≤ (parN pars : ℝ)^(savedHighProductPerTrialStartupExponent φ+h2EnvSlack) := by
      positivity
    linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hL : ((Nat.log 2 n : ℕ) : ℝ)+1 ≤ A*(n : ℝ)^ε := c6_natLog_succ_le_rpow hn1 hε0
  have hP : (n : ℝ)^(savedHighSparseIncidenceExponent φ M.rate)*(n : ℝ)^ε ≤ (h2Env pars : ℝ) := by
    rw [← Real.rpow_add hn0]
    exact (Real.rpow_le_rpow_of_exponent_le hnR (by
      have := hE1.trans hE2
      linarith)).trans hEnv
  have hRC := M.hRowC
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hpos : (0 : ℝ) ≤ (n : ℝ)^(savedHighSparseIncidenceExponent φ M.rate) := by positivity
  have hmain : ((X*(Nat.log 2 n+1) : ℕ) : ℝ) ≤ (M.rowC*A)*(h2Env pars : ℝ) := by
    push_cast
    calc (X : ℝ)*((Nat.log 2 n : ℝ)+1) ≤ (M.rowC*(n : ℝ)^(savedHighSparseIncidenceExponent φ M.rate))*
          (A*(n : ℝ)^ε) := mul_le_mul hX hL (by positivity) (by positivity)
      _ = (M.rowC*A)*((n : ℝ)^(savedHighSparseIncidenceExponent φ M.rate)*(n : ℝ)^ε) := by ring
      _ ≤ (M.rowC*A)*(h2Env pars : ℝ) :=
          mul_le_mul_of_nonneg_left hP (mul_nonneg hRC.le hA1)
  have hC : M.rowC*A ≤ (⌈M.rowC*A⌉₊ : ℝ) := Nat.le_ceil _
  have h0 : (0 : ℝ) ≤ (h2Env pars : ℝ) := by positivity
  have hnn : (0 : ℝ) ≤ M.rowC*A := mul_nonneg hRC.le hA1
  calc _ ≤ _ := hmain
    _ ≤ (⌈M.rowC*A⌉₊ : ℝ)*(h2Env pars : ℝ) := mul_le_mul_of_nonneg_right hC h0
    _ ≤ _ := by nlinarith [(Nat.cast_nonneg ⌈M.rowC*A⌉₊ : (0:ℝ) ≤ _)]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `owners` / `incid`: formats and procedure specifications

The incid stage (`H2Q3OSmp → H2Q3NInc`) writes, per request `z`, its route descriptors
(`h2Q3NRte`, duplicate-free, width `3+2F`).

| part | procedure | calls | size |
|---|---|---|---|
| leaf | `oglob`, `cdig`, `qunit`, `prod` | – | (lib) |
| samples | `consts`, `valid`/`ctx` (`H2Q3SClassSpec`) | – | (samples P3b, P7a) |
| I1 | `iroute(u, qa, sl, len, p, ws, out)`: the routed sampled words of one unit, duplicate-free, as items `[p, code ω]` | – | M |
| I2 | `ireq(r₀, g, z, ws, out)`: the route descriptors of request `z` | `cdig, valid, ctx, qunit, iroute, prod` | L |
| I3 | `driver` | `oglob, ireq` | M |

**I2 `ireq`.** `τ = pick (query z)` (from the geometry, `H2MGeomAt`), per unit `qunit`. For every
code `< NC`: `cdig`, `valid`; for a valid class, per unit `ctx`, the prefix `p_f` at depth `j_f`
(`pre` table, `H2Q3OShellAt`; `-1`: the class has no route), the sample list of `(τ, code, f, p_f)`
(`H2Q3OSmpAt`), `iroute`; then `prod` with the header `[τ, code, tag]` (`tag = request z`). The
descriptors of different codes differ in their second word, and within a code the product of
duplicate-free item lists is duplicate-free.

**I3 driver** (samples record at `r₀`, frontier `fr₀`). From `fr₀`: the globals, `incOff`
(`2·reqs`), the workspace, the descriptors of every request in turn, finally the record
`[fr', r₀, incOff]` (3 cells, above every table).

**Duplicates.** The sample lists may repeat a word, so `iroute` keeps the first occurrence only,
with a mark table of `5^n` cells indexed by word code (cleared on entry): linear time
`(|S|+5^n+1)·poly`, not quadratic. A quadratic scan would not fit the regular-set clock
(`Λ² ≤ C·n^{3.7·10^{-13}}` exceeds the envelope slack `n^{2.5·10^{-13}}` over the requests, see
`h2q3ninc_cost`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- `H2Q3OSmp` is `H2Q3NObj.Rec` for some objects. -/
theorem h2q3ninc_smp_iff {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} :
    H2Q3OSmp C Q Nb M ε ps lim x hp hn source plan b hb mem live r fr ↔
      ∃ o : H2Q3NObj C x hp, o.r₀ = r ∧ o.fr₀ = fr ∧
        o.Rec Q Nb M ε ps lim hn source plan b hb mem live := by
  constructor
  · rintro ⟨rd,frd,cat,sh,pre,pol,smpT,L,nmax,NC,D,hc,F,T,G,sel,entC,smp,h⟩
    exact ⟨⟨D,hc,F,T,G,sel,entC,smp,L,nmax,NC,rd,frd,cat,sh,pre,pol,smpT,r,fr⟩,rfl,rfl,h⟩
  · rintro ⟨o,rfl,rfl,h⟩
    exact ⟨o.rd,o.frd,o.cat,o.sh,o.pre,o.pol,o.smpT,o.L,o.nmax,o.NC,o.D,o.hc,o.F,o.T,o.G,o.sel,
      o.entC,o.smp,h⟩

/-! ## Sizes and work -/

/-- The route count of request `z`. -/
def h2Q3NRCnt {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (z : Fin (h2QReqs x hp)) : ℕ :=
  {e | h2Q3NRte o z e}.ncard

open Classical in
/-- The scanned sample-list length of unit `f` for request `z` and class code `code`: the list of
the query's prefix if the class is valid and the prefix exists, else `0`. -/
def h2Q3NLam {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (z : Fin (h2QReqs x hp)) (code : ℕ) (f : Fin o.F) : ℕ :=
  if (o.G.fam (o.tau z)).ValidCls o.D.anchor (h2Q3ClsOf (o.G.fam (o.tau z)) code) then
    match (o.act (o.tau z) (h2Q3ClsOf (o.G.fam (o.tau z)) code) f).prefixIdx
      (o.G.qword (o.tau z) (o.D.query z) f) with
    | none => 0
    | some p => (o.smp (o.tau z) (h2Q3ClsOf (o.G.fam (o.tau z)) code) f p).length
  else 0

/-- The work of request `z`. -/
def h2Q3NIReqW {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (z : Fin (h2QReqs x hp)) : ℕ :=
  (∑ code ∈ Finset.range o.NC, ((o.F+1)*((o.F+1)*(o.L+2)*(o.nmax+2)+(h2QSites x hp+o.L+2)^3) +
    ∑ f, (h2Q3NLam o z code f+5^((o.G.fam (o.tau z)).U f).n+1)*(h2QSites x hp+1)*(o.L+2))) +
  h2Q3NRCnt o z*(3+2*o.F)+(o.F+1)*(h2QSites x hp+1)*(o.nmax+2)+1

/-- The per-request workspace: digits, the unit context and its scratch, the unit query data,
the item lists (`≤ 5^{n}+25^{n}` items of width 2 per unit), the mark table of `iroute`
(`5^{sites}`), the item table. -/
def h2Q3NIWs {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp) : ℕ :=
  o.F*(o.L+1)+h2Q3SCtxW o.L+(h2QSites x hp+o.L+8)+o.F*(2*h2QSites x hp)+
    o.F*(2*(5^h2QSites x hp+25^h2QSites x hp))+5^h2QSites x hp+2*o.F+16

/-- The incid work. -/
def h2Q3NIncWork {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) : ℕ :=
  ∑ z, h2Q3NIReqW o z+o.T*(h2QSites x hp+o.F+1)+h2QReqs x hp+1

/-- The incid cells. -/
def h2Q3NIncCells {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) : ℕ :=
  (10+o.T*o.F)+2*h2QReqs x hp+h2Q3NIWs o+∑ z, h2Q3NRCnt o z*(3+2*o.F)+16

/-! ## Linking -/

/-- Entry addresses of the incid procedures. -/
structure H2Q3NIAddr where
  consts : ℕ
  valid : ℕ
  ctx : ℕ
  oglob : ℕ
  cdig : ℕ
  qunit : ℕ
  prod : ℕ
  iroute : ℕ
  ireq : ℕ
  driver : ℕ

/-- The samples addresses of the incid library (only `consts`, `valid`, `ctx` are linked). -/
def H2Q3NIAddr.toS (A : H2Q3NIAddr) : H2Q3SAddr where
  rank := 0
  wiTab := 0
  shaped := 0
  inc := 0
  elig := 0
  keyFits := 0
  route := 0
  covHat := 0
  capHat := 0
  consts := A.consts
  sets := 0
  greedy := 0
  complete := 0
  valid := A.valid
  ctx := A.ctx
  unitRun := 0
  driver := 0

/-- A relocatable part of the incid library. -/
structure H2Q3NIPart (m : ℕ) (own : H2Q3NIAddr → Fin m → ℕ)
    (Need Give : H2Q3NIAddr → Program → Prop) where
  lib : H2Q3NIAddr → Program
  len : ℕ
  hlen : ∀ A, (lib A).length = len
  ent : Fin m → ℕ
  spec : ∀ (A : H2Q3NIAddr) (P : Program) (base : ℕ), (∀ i, own A i = base+ent i) →
    Installed P base (lib A) → Need A P → Give A P

/-- A samples part as an incid part. -/
def H2Q3SPart.toNI {m : ℕ} {own : H2Q3SAddr → Fin m → ℕ} {Need Give : H2Q3SAddr → Program → Prop}
    (X : H2Q3SPart m own Need Give) : H2Q3NIPart m (fun A => own A.toS) (fun A => Need A.toS)
      (fun A => Give A.toS) where
  lib A := X.lib A.toS
  len := X.len
  hlen A := X.hlen A.toS
  ent := X.ent
  spec A P base h hI hN := X.spec A.toS P base h hI hN

/-- A shared leaf as an incid part. -/
def H2Q3NLeaf.toNI {Give : ℕ → Program → Prop} (X : H2Q3NLeaf Give) (sel : H2Q3NIAddr → ℕ) :
    H2Q3NIPart 1 (fun A _ => sel A) (fun _ _ => True) (fun A P => Give (sel A) P) where
  lib _ := X.lib
  len := X.lib.length
  hlen _ := rfl
  ent _ := X.ent
  spec A P base h hI _ := by
    have := h 0
    rw [this]
    exact X.spec P base hI

/-! ## Specifications -/

/-- (I1) `iroute(u, qa, sl, len, p, ws, out)`: with the unit context of `(A, ρ)` at `u`, the unit
query data of `q` at `qa` (`p` its prefix), and the sampled word codes of `S` at `sl`: writes the
items `[p, code ω]` of a duplicate-free list of exactly the routed words of `S` at `out`, returns
its length. The mark table `[ws, ws+5^sites)` (indexed by word code, cleared on entry) finds
repeated words in linear time. -/
def H2Q3NIrouteSpec (c : ℕ) (A : H2Q3NIAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : Ac.Pre)
    (q : Word U.n) (S : List (Word U.n)) (μ : ℕ → ℤ) (r : Set ℤ)
    (u top qa qtop sl ws out sites : ℕ),
    H2Q3SCtxAt U Ac ρ μ r u top → H2Q3SBnd U Ac ρ → H2Q3NQAt U q μ r qa qtop →
    Ac.prefixIdx q = some p → Seg μ sl (S.map fun ω => (h2Q3WordCode ω : ℤ)) →
    oracleLightDenseSpan r sl S.length → top ≤ ws → qtop ≤ ws → sl+S.length ≤ ws →
    ws+5^sites ≤ out → U.n ≤ sites → out+2*S.length ≤ lim.space → Std lim → d+2 ≤ lim.depth →
    ((h2Q3SUnitWord sites U.L : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.iroute d
      [(u : ℤ),(qa : ℤ),(sl : ℤ),(S.length : ℤ),(p.val : ℤ),(ws : ℤ),(out : ℤ)] μ r
      (c*((S.length+5^U.n+1)*(U.n+1)*(U.L+2)))
      (fun ret μ' r' => ∃ l : List (Word U.n), ret = (l.length : ℤ) ∧ l.Nodup ∧
        (∀ ω, ω ∈ l ↔ ω ∈ S ∧ Ac.RouteOK ρ p q ω) ∧
        SameOn (fun y => (y < ws ∨ ws+5^sites ≤ y) ∧ (y < out ∨ out+2*l.length ≤ y)) μ μ' ∧
        r ⊆ r' ∧ oracleLightDenseSpan r' out (2*l.length) ∧
        Seg μ' out (l.flatMap fun ω => [(p.val : ℤ),(h2Q3WordCode ω : ℤ)]))

/-- (I2) `ireq(r₀, g, z, ws, out)`: the route descriptors of request `z` at `out`, the workspace
at `ws`; returns their number. -/
def H2Q3NIreqSpec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (c : ℕ) (A : H2Q3NIAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) (g ws out : ℕ) (z : Fin (h2QReqs x hp)),
    H2Q3NEnv C Q Nb M ε ps lim o mem live →
    H2Q3SGlobAt C o.G o.sel o.NC mem live g (g+(10+o.T*o.F)) →
    o.fr₀ ≤ g → g+(10+o.T*o.F) ≤ ws → ws+h2Q3NIWs o ≤ out →
    out+h2Q3NRCnt o z*(3+2*o.F) ≤ lim.space → Std lim → d+6 ≤ lim.depth →
    ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) o.L : ℕ) : ℤ) ≤ lim.word →
    ((((x.n+h2QSites x hp+2)^2 : ℕ) : ℤ) ≤ lim.word) →
    IMeets lim P A.ireq d [(o.r₀ : ℤ),(g : ℤ),(z.val : ℤ),(ws : ℤ),(out : ℤ)] mem live
      (c*h2Q3NIReqW o z)
      (fun ret μ' r' => ∃ l : List (List ℤ), ret = (l.length : ℤ) ∧ l.length = h2Q3NRCnt o z ∧
        l.Nodup ∧ (∀ e, e ∈ l ↔ h2Q3NRte o z e) ∧ (∀ e ∈ l, e.length = 3+2*o.F) ∧
        SameOn (fun y => (y < ws ∨ ws+h2Q3NIWs o ≤ y) ∧
          (y < out ∨ out+h2Q3NRCnt o z*(3+2*o.F) ≤ y)) mem μ' ∧ live ⊆ r' ∧
        oracleLightDenseSpan r' out (l.length*(3+2*o.F)) ∧ Seg μ' out l.flatten)

/-- (I3) **The stage body** at `driver`. Cells below `fr₀` are unchanged. -/
def H2Q3NIDriverSpec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (c : ℕ) (A : H2Q3NIAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3NObj C x hp),
    o.Rec Q Nb M ε ps lim hn source plan b hb mem live → Std lim → d+8 ≤ lim.depth →
    o.fr₀+h2Q3NIncCells o ≤ lim.space →
    (0 < o.T → ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) o.L : ℕ) : ℤ) ≤ lim.word) →
    ((((x.n+h2QSites x hp+2)^2 : ℕ) : ℤ) ≤ lim.word) →
    ∃ body, P[A.driver]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' : ℕ),
        t ≤ c*(h2Q3NIncWork o+1) ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(b : ℤ),(o.r₀ : ℤ),(o.fr₀ : ℤ)],mem⟩ out t
          live live' ∧
        out.loc 0 = (r' : ℤ) ∧ o.fr₀ ≤ r' ∧ r'+3 ≤ o.fr₀+h2Q3NIncCells o ∧
        out.mem r' = ((r'+3 : ℕ) : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < o.fr₀, out.mem z = mem z) ∧
        H2Q3NInc C Q Nb M ε ps lim x hp hn source plan b hb out.mem live' r' (r'+3)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
| part | size | notes |
|---|---|---|
| `h2q3ninc_i1_iroute` | M | clear the mark table; per sampled word: decode (comparison with `5^i`), `RouteOK` (erased mask = query shells `< j`, `pshell_eq`; descent; counts per visible shell), skip if marked, else mark and emit |
| `h2q3ninc_i2_ireq` | L | module doc of the Fmt; `h2Q3ClsOf`/`h2Q3ClsCode` round trip for valid classes; `prod` rows are `h2Q3NDescW`; distinctness across codes; `l.length = h2Q3NRCnt` from `Nodup` and the membership |
| `h2q3ninc_i3_driver` | M | loop over the requests; `incOff` table; frames; `Σ|ie z| ≤ polyBound 64 32 [n]` from `h2Q3N_routeCount` |
| `h2q3ninc_cost` | L | math: regular-set work (see its doc) |
| `h2q3ninc_caps` | M | math: every-input caps |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

set_option linter.unusedVariables false in
/-- (I1, M) -/
def h2q3ninc_i1_iroute.stmt (_ : ∃ c : ℕ,
    Nonempty (H2Q3NIPart 1 (fun A _ => A.iroute) (fun _ _ => True) (H2Q3NIrouteSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (I2, L) -/
def h2q3ninc_i2_ireq.stmt (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (c7a cd cq cp c1 : ℕ) (_ : ∃ c : ℕ,
    Nonempty (H2Q3NIPart 1 (fun A _ => A.ireq)
      (fun A P => H2Q3SClassSpec C c7a A.toS P ∧ H2Q3NCdigL C cd A.cdig P ∧
        H2Q3NQunitL C Q Nb M ε ps cq A.qunit P ∧ H2Q3NProdL cp A.prod P ∧ H2Q3NIrouteSpec c1 A P)
      (H2Q3NIreqSpec C Q Nb M ε ps c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (I3, M) -/
def h2q3ninc_i3_driver.stmt (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (cg c2 : ℕ) (_ : ∃ c : ℕ,
    Nonempty (H2Q3NIPart 1 (fun A _ => A.driver)
      (fun A P => H2Q3NOglobL C Q Nb M ε ps cg A.oglob P ∧ H2Q3NIreqSpec C Q Nb M ε ps c2 A P)
      (H2Q3NIDriverSpec C Q Nb M ε ps c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (cost, math L) **The incid work fits the clock on the regular set.** The work is charged to
the requests through the read slack of the envelope; no route or anchor per request and no
`0 < cols` is needed.
* Requests: `reqs·n^{δ} ≤ C·(h2Env+1)` for every `δ < h2EnvSlack = 2.5·10^{-13}` (fixed), by the
  proof of `h2Width_main`: `reqs ≤ 2·n^{3-blockExp}·25(log n+1)`,
  `3-blockExp ≤` the read exponent (`savedHighSparseRowsExponent_le_read`), and
  `h2Env ≥ n^{read+h2EnvSlack}`; that proof spends only `n^{10^{-14}}` on the log factor.
* Per request: `h2Q3NIReqW o z ≤ C·NC·F·(Λ+5^{n_f}+1)·(sites+1)^c + RCnt z·(2F+3)`. On the regular
  set `F = Q.F`, `L`, are constants, `NC ≤ (nmax+1)^{F(L+1)}` and `(sites+1)^c` are
  polylogarithmic (`≤ C·n^{10^{-14}}`), and `Λ+5^{n_f} ≤ 3·25^{n_f} ≤ C·Dm^{0.073ε}` (`n_f ≤
  |c|(2·mid/F+1)+2` by `UnitMatches`, `hFε`), with `Dm ≤ 4·(s·p) ≤ 4·n^{1/4}` (`h2Q3K_guard`) and
  `ε ≤ 10^{-11}`: `≤ C·n^{1.9·10^{-13}}`, inside the slack.
* `Σ_z RCnt z·(2F+3) ≤ (2F+3)·Σ_z |route z|` of the explicit owner, `≤ C·(h2Env+1)` by
  `h2Q3CR_incEnv` (inventory from `hH.1`).
(A quadratic duplicate scan, `Λ² ≤ C·n^{3.7·10^{-13}}`, would not fit: hence the mark table.) -/
def h2q3ninc_cost.stmt (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (hH : H2Q3NHyp C Q M ε) (_ : ∃ K₁ N : ℕ,
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3NObj C x hp), o.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Regular N (foldedScratchOracleTask.pars x) →
      h2Q3NIncWork o ≤ K₁*(h2Env (foldedScratchOracleTask.pars x)+1)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (caps, math M) **Every-input caps.** `Λ ≤ 5^{n_f}+25^{n_f}` (`H2Q3OSmpGood`, every input),
`T·NC ≤ n+sites+1`, `F ≤ sites`, `L+1 ≤ |sizes|` (`H2MGeoCap`), `sites = O(log n)`
(`h2Q3K_guard`), `Σ_z RCnt z ≤ polyBound 64 32 [n]` (`h2Q3N_routeCount`), `nmax ≤ n+sites`. -/
def h2q3ninc_caps.stmt (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (_ : ∃ s k : ℕ,
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3NObj C x hp), o.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Q3NIncWork o ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3NIncCells o ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      (0 < o.T → h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) o.L ≤
        polyBound s k (foldedScratchOracleTask.pars x)) ∧
      (x.n+h2QSites x hp+2)^2 ≤ polyBound s k (foldedScratchOracleTask.pars x)) :
    Prop := True

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `owners` / `incid`: the kit, the stage and the composition

* `H2Q3NIKit.driver_spec`: the linked library meets the driver specification;
* `h2q3nincStage`: the stage `H2Q3OSmp → H2Q3NInc`;
* `frontierH2Q3N_incid_done : type_of% @frontierH2Q3N_incid`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- All incid parts with their constants. -/
structure H2Q3NIKit (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) where
  c3b : ℕ
  c7a : ℕ
  cg : ℕ
  cd : ℕ
  cq : ℕ
  cp : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  X3b : H2Q3NIPart 1 (fun A _ => A.consts) (fun _ _ => True) (fun A P => H2Q3SConstSpec c3b A.toS P)
  X7a : H2Q3NIPart 2 (fun A => ![A.valid, A.ctx]) (fun A P => H2Q3SConstSpec c3b A.toS P)
    (fun A P => H2Q3SClassSpec C c7a A.toS P)
  Xg : H2Q3NIPart 1 (fun A _ => A.oglob) (fun _ _ => True)
    (fun A P => H2Q3NOglobL C Q Nb M ε ps cg A.oglob P)
  Xc : H2Q3NIPart 1 (fun A _ => A.cdig) (fun _ _ => True) (fun A P => H2Q3NCdigL C cd A.cdig P)
  Xq : H2Q3NIPart 1 (fun A _ => A.qunit) (fun _ _ => True)
    (fun A P => H2Q3NQunitL C Q Nb M ε ps cq A.qunit P)
  Xp : H2Q3NIPart 1 (fun A _ => A.prod) (fun _ _ => True) (fun A P => H2Q3NProdL cp A.prod P)
  X1 : H2Q3NIPart 1 (fun A _ => A.iroute) (fun _ _ => True) (H2Q3NIrouteSpec c1)
  X2 : H2Q3NIPart 1 (fun A _ => A.ireq)
    (fun A P => H2Q3SClassSpec C c7a A.toS P ∧ H2Q3NCdigL C cd A.cdig P ∧
      H2Q3NQunitL C Q Nb M ε ps cq A.qunit P ∧ H2Q3NProdL cp A.prod P ∧ H2Q3NIrouteSpec c1 A P)
    (H2Q3NIreqSpec C Q Nb M ε ps c2)
  X3 : H2Q3NIPart 1 (fun A _ => A.driver)
    (fun A P => H2Q3NOglobL C Q Nb M ε ps cg A.oglob P ∧ H2Q3NIreqSpec C Q Nb M ε ps c2 A P)
    (H2Q3NIDriverSpec C Q Nb M ε ps c3)


namespace H2Q3NIKit

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  (K : H2Q3NIKit C Q Nb M ε ps)

/-- Slot offsets of the nine libraries. -/
def o2 : ℕ := K.X3b.len
def o3 : ℕ := K.o2+K.X7a.len
def o4 : ℕ := K.o3+K.Xg.len
def o5 : ℕ := K.o4+K.Xc.len
def o6 : ℕ := K.o5+K.Xq.len
def o7 : ℕ := K.o6+K.Xp.len
def o8 : ℕ := K.o7+K.X1.len
def o9 : ℕ := K.o8+K.X2.len

/-- The address record of the library at `base`. -/
def addr (base : ℕ) : H2Q3NIAddr where
  consts := base+K.X3b.ent 0
  valid := base+K.o2+K.X7a.ent 0
  ctx := base+K.o2+K.X7a.ent 1
  oglob := base+K.o3+K.Xg.ent 0
  cdig := base+K.o4+K.Xc.ent 0
  qunit := base+K.o5+K.Xq.ent 0
  prod := base+K.o6+K.Xp.ent 0
  iroute := base+K.o7+K.X1.ent 0
  ireq := base+K.o8+K.X2.ent 0
  driver := base+K.o9+K.X3.ent 0

/-- The linked library at `base`. -/
def lib (base : ℕ) : Program :=
  K.X3b.lib (K.addr base) ++ (K.X7a.lib (K.addr base) ++ (K.Xg.lib (K.addr base) ++
    (K.Xc.lib (K.addr base) ++ (K.Xq.lib (K.addr base) ++ (K.Xp.lib (K.addr base) ++
    (K.X1.lib (K.addr base) ++ (K.X2.lib (K.addr base) ++ K.X3.lib (K.addr base))))))))

/-- The linked library meets the driver specification. -/
theorem driver_spec {P : Program} {base : ℕ} (h : Installed P base (K.lib base)) :
    H2Q3NIDriverSpec C Q Nb M ε ps K.c3 (K.addr base) P := by
  set A := K.addr base with hA
  unfold lib at h
  obtain ⟨h3b, h⟩ := h2Q3S_installed_append h
  obtain ⟨h7a, h⟩ := h2Q3S_installed_append h
  obtain ⟨hg, h⟩ := h2Q3S_installed_append h
  obtain ⟨hc, h⟩ := h2Q3S_installed_append h
  obtain ⟨hq, h⟩ := h2Q3S_installed_append h
  obtain ⟨hpp, h⟩ := h2Q3S_installed_append h
  obtain ⟨h1, h⟩ := h2Q3S_installed_append h
  obtain ⟨h2, h3⟩ := h2Q3S_installed_append h
  simp only [K.X3b.hlen, K.X7a.hlen, K.Xg.hlen, K.Xc.hlen, K.Xq.hlen, K.Xp.hlen, K.X1.hlen,
    K.X2.hlen] at h7a hg hc hq hpp h1 h2 h3
  have g3b : H2Q3SConstSpec K.c3b A.toS P := K.X3b.spec A P base (fun i => by fin_cases i; rfl)
    h3b trivial
  have g7a : H2Q3SClassSpec C K.c7a A.toS P := K.X7a.spec A P (base+K.o2)
    (fun i => by fin_cases i <;> rfl) (h2Q3S_installed_eq (by simp only [o2]) h7a) g3b
  have gg : H2Q3NOglobL C Q Nb M ε ps K.cg A.oglob P := K.Xg.spec A P (base+K.o3)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o2, o3]; omega) hg) trivial
  have gc : H2Q3NCdigL C K.cd A.cdig P := K.Xc.spec A P (base+K.o4)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o2, o3, o4]; omega) hc) trivial
  have gq : H2Q3NQunitL C Q Nb M ε ps K.cq A.qunit P := K.Xq.spec A P (base+K.o5)
    (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5]; omega) hq) trivial
  have gp : H2Q3NProdL K.cp A.prod P := K.Xp.spec A P (base+K.o6)
    (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6]; omega) hpp) trivial
  have g1 : H2Q3NIrouteSpec K.c1 A P := K.X1.spec A P (base+K.o7)
    (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7]; omega) h1) trivial
  have g2 : H2Q3NIreqSpec C Q Nb M ε ps K.c2 A P := K.X2.spec A P (base+K.o8)
    (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7, o8]; omega) h2)
    ⟨g7a, gc, gq, gp, g1⟩
  exact K.X3.spec A P (base+K.o9) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7, o8, o9]; omega) h3) ⟨gg, g2⟩

end H2Q3NIKit

/-! ## The incid stage -/

set_option maxHeartbeats 4000000 in
def h2q3nincStage (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (K : H2Q3NIKit C Q Nb M ε ps) (K₁ N s k : ℕ)
    (hcost : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3NObj C x hp), o.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Regular N (foldedScratchOracleTask.pars x) →
      h2Q3NIncWork o ≤ K₁*(h2Env (foldedScratchOracleTask.pars x)+1))
    (hcap : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3NObj C x hp), o.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Q3NIncWork o ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3NIncCells o ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      (0 < o.T → h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) o.L ≤
        polyBound s k (foldedScratchOracleTask.pars x)) ∧
      (x.n+h2QSites x hp+2)^2 ≤ polyBound s k (foldedScratchOracleTask.pars x)) :
    H2QStage (H2Q3OSmp C Q Nb M ε ps) (H2Q3NInc C Q Nb M ε ps) where
  lib := K.lib
  entry := K.o9+K.X3.ent 0
  K := K.c3*(K₁+1)
  N := N
  g pars := K.c3*(polyBound s k pars+1)
  need pars := ⟨polyBound (s+7) k pars, polyBound (s+7) k pars, 8⟩
  need_poly := ⟨s+7, k, fun pars => ⟨le_rfl, le_rfl, by
    show 8 ≤ polyBound (s+7) k pars
    have := h2Q3S_polyBound_ge (s+7) k pars
    have h7 : 2^7 ≤ 2^(s+7) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega⟩⟩
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨o, rfl, rfl, hRec⟩ := h2q3ninc_smp_iff.mp hPre
    obtain ⟨hWk, hCl, hOW, hNS⟩ := hcap lim x hp hn source plan b hb mem live o hRec
    have hW := hNeed.word
    have hC := hNeed.cells
    have hSp := hNeed.space
    have hD := hNeed.depth
    simp only at hW hC hD
    set pars := foldedScratchOracleTask.pars x with hpars
    have hle := h2Q3S_polyBound_le s k pars
    have h2s := h2Q3S_polyBound_ge (s+7) k pars
    have h27 : 2^7 ≤ 2^(s+7) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hstd : Std lim := ⟨hSp, by
      have : ((100 : ℕ) : ℤ) ≤ ((polyBound (s+7) k pars : ℕ) : ℤ) := by exact_mod_cast (by omega)
      push_cast at this
      linarith⟩
    have hwd : ∀ n : ℕ, n ≤ polyBound s k pars → (n : ℤ) ≤ lim.word := by
      intro n hn'
      have : (n : ℤ) ≤ ((polyBound (s+7) k pars : ℕ) : ℤ) := by exact_mod_cast hn'.trans hle
      linarith
    obtain ⟨body,hbody,out,t,live',r',ht,hexec,hret,hfr,hcells,hrec,hlive,hkeep,hVals⟩ :=
      K.driver_spec hInst lim d x hp hn source plan b hb mem live o hRec hstd (by omega)
        (by have := hCl.trans hle; omega) (fun hT => hwd _ (hOW hT)) (hwd _ hNS)
    have hc2 := hCl.trans hle
    refine ⟨body, ?_, out, t, live', r', r'+3, ?_, hexec, hret, hfr, by omega,
      (show r'+3 ≤ o.fr₀+polyBound (s+7) k pars by omega), hrec, hlive, hkeep, hVals⟩
    · simpa [H2Q3NIKit.addr, Nat.add_assoc] using hbody
    · unfold h2Clock
      split_ifs with hRg
      · have hWk' : h2Q3NIncWork o ≤ K₁*(h2Env pars+1) :=
          hcost lim x hp hn source plan b hb mem live o hRec hRg
        have h2 := Nat.mul_le_mul_left K.c3 (Nat.add_le_add_right hWk' 1)
        rw [Nat.add_zero]
        have h4 : K.c3*(K₁*(h2Env pars+1)+1) ≤ K.c3*(K₁+1)*(h2Env pars+1) := by
          rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left; nlinarith
        omega
      · beta_reduce
        have h2 := Nat.mul_le_mul_left K.c3 (Nat.add_le_add_right hWk 1)
        have h3 := Nat.le_add_left (K.c3*(polyBound s k pars+1)) (K.c3*(K₁+1)*(h2Env pars+1))
        omega


end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a (`wiTab`): bit lemmas for masks of sets of positions
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open APSPResearch.Mix

noncomputable section

/-- The mask of a set of naturals. -/
def h2q3s2aMsk (S : Finset ℕ) : ℕ := ∑ i ∈ S, 2^i

theorem h2q3s2a_msk_lt {m : ℕ} {S : Finset ℕ} (h : S ⊆ Finset.range m) : h2q3s2aMsk S < 2^m := by
  induction m generalizing S with
  | zero =>
    have : S = ∅ := Finset.subset_empty.mp (by simpa using h)
    subst this; simp [h2q3s2aMsk]
  | succ m ih =>
    have hS : S = insert m (S.erase m) ∨ S = S.erase m := by
      by_cases hm : m ∈ S
      · exact Or.inl (Finset.insert_erase hm).symm
      · exact Or.inr (Finset.erase_eq_of_notMem hm).symm
    have h' : S.erase m ⊆ Finset.range m := by
      intro i hi
      have := h (Finset.mem_of_mem_erase hi)
      have hne := Finset.ne_of_mem_erase hi
      simp at this ⊢; omega
    have := ih h'
    rcases hS with hS | hS
    · rw [hS, h2q3s2aMsk, Finset.sum_insert (Finset.notMem_erase m S)]
      unfold h2q3s2aMsk at this; rw [pow_succ]; omega
    · rw [hS]; rw [pow_succ]; omega

/-- Splitting off the top position. -/
theorem h2q3s2a_msk_split {m : ℕ} {S : Finset ℕ} (h : S ⊆ Finset.range (m+1)) :
    h2q3s2aMsk S = h2q3s2aMsk (S.erase m) + (if m ∈ S then 2^m else 0) ∧
      S.erase m ⊆ Finset.range m := by
  have h' : S.erase m ⊆ Finset.range m := by
    intro i hi
    have := h (Finset.mem_of_mem_erase hi)
    have hne := Finset.ne_of_mem_erase hi
    simp at this ⊢; omega
  refine ⟨?_, h'⟩
  by_cases hm : m ∈ S
  · rw [if_pos hm]
    conv_lhs => rw [← Finset.insert_erase hm]
    rw [h2q3s2aMsk, Finset.sum_insert (Finset.notMem_erase m S)]
    unfold h2q3s2aMsk; ring
  · rw [if_neg hm, Finset.erase_eq_of_notMem hm]; simp

theorem h2q3s2a_msk_bit {m : ℕ} {S : Finset ℕ} (h : S ⊆ Finset.range m) (i : ℕ) :
    (h2q3s2aMsk S / 2^i) % 2 = if i ∈ S then 1 else 0 := by
  induction m generalizing S with
  | zero =>
    have : S = ∅ := Finset.subset_empty.mp (by simpa using h)
    subst this; simp [h2q3s2aMsk]
  | succ m ih =>
    obtain ⟨hsp, h'⟩ := h2q3s2a_msk_split h
    have hlt := h2q3s2a_msk_lt h'
    have ih' := ih h'
    rw [hsp]
    set a := h2q3s2aMsk (S.erase m) with ha
    rcases lt_trichotomy i m with hi | hi | hi
    · have e : (if m ∈ S then 2^m else 0) = 2^(i+1) * (if m ∈ S then 2^(m-i-1) else 0) := by
        split_ifs
        · rw [← pow_add]; congr 1; omega
        · simp
      rw [e]
      have e2 : 2^(i+1) * (if m ∈ S then 2^(m-i-1) else 0) =
          2^i * (2 * (if m ∈ S then 2^(m-i-1) else 0)) := by ring
      rw [e2, Nat.add_mul_div_left _ _ (by positivity)]
      have e3 : (a / 2^i + 2 * (if m ∈ S then 2^(m-i-1) else 0)) % 2 = (a/2^i) % 2 := by
        omega
      rw [e3, ih']
      have : i ∈ S.erase m ↔ i ∈ S := by simp; omega
      simp only [this]
    · subst hi
      by_cases hm : i ∈ S
      · rw [if_pos hm, if_pos hm, Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hlt]
      · rw [if_neg hm, if_neg hm, add_zero, Nat.div_eq_of_lt hlt]
    · have hi' : i ∉ S := fun hmem => by
        have := h hmem; simp at this; omega
      rw [if_neg hi']
      have hl : a + (if m ∈ S then 2^m else 0) < 2^i := by
        have : 2^(m+1) ≤ 2^i := Nat.pow_le_pow_right (by norm_num) hi
        rw [pow_succ] at this
        split_ifs <;> omega
      rw [Nat.div_eq_of_lt hl]

theorem h2q3s2a_mask_eq {n : ℕ} (s : Finset (Fin n)) :
    h2Q3Mask s = h2q3s2aMsk (s.map Fin.valEmbedding) := by
  unfold h2Q3Mask h2q3s2aMsk
  rw [Finset.sum_map]; rfl

theorem h2q3s2a_map_sub {n : ℕ} (s : Finset (Fin n)) : s.map Fin.valEmbedding ⊆ Finset.range n := by
  intro i hi
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
  simp

theorem h2q3s2a_mask_lt {n : ℕ} (s : Finset (Fin n)) : h2Q3Mask s < 2^n := by
  rw [h2q3s2a_mask_eq]; exact h2q3s2a_msk_lt (h2q3s2a_map_sub s)

theorem h2q3s2a_mask_bit {n : ℕ} (s : Finset (Fin n)) (i : ℕ) (hi : i < n) :
    (h2Q3Mask s / 2^i) % 2 = if (⟨i, hi⟩ : Fin n) ∈ s then 1 else 0 := by
  rw [h2q3s2a_mask_eq, h2q3s2a_msk_bit (h2q3s2a_map_sub s)]
  have : i ∈ s.map Fin.valEmbedding ↔ (⟨i, hi⟩ : Fin n) ∈ s := by
    simp only [Finset.mem_map, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩; simpa using ha
    · intro h; exact ⟨_, h, rfl⟩
  simp only [this]

theorem h2q3s2a_subset_iff {n : ℕ} (s t : Finset (Fin n)) :
    s ⊆ t ↔ ∀ i, i < n → (h2Q3Mask s / 2^i) % 2 ≤ (h2Q3Mask t / 2^i) % 2 := by
  constructor
  · intro h i hi
    rw [h2q3s2a_mask_bit s i hi, h2q3s2a_mask_bit t i hi]
    by_cases h1 : (⟨i, hi⟩ : Fin n) ∈ s
    · rw [if_pos h1, if_pos (h h1)]
    · rw [if_neg h1]; exact Nat.zero_le _
  · intro h x hx
    have := h x.val x.isLt
    rw [h2q3s2a_mask_bit s x.val x.isLt, h2q3s2a_mask_bit t x.val x.isLt] at this
    rw [if_pos (by simpa using hx)] at this
    by_contra hn
    rw [if_neg (by simpa using hn)] at this
    omega

theorem h2q3s2a_mask_inj {n : ℕ} {s t : Finset (Fin n)} (h : h2Q3Mask s = h2Q3Mask t) : s = t :=
  Finset.Subset.antisymm ((h2q3s2a_subset_iff s t).2 fun i _ => by rw [h])
    ((h2q3s2a_subset_iff t s).2 fun i _ => by rw [h])

theorem h2q3s2a_mask_sdiff {n : ℕ} {s t : Finset (Fin n)} (h : s ⊆ t) :
    h2Q3Mask (t \ s) + h2Q3Mask s = h2Q3Mask t := by
  unfold h2Q3Mask
  exact Finset.sum_sdiff h

theorem h2q3s2a_mask_empty (n : ℕ) : h2Q3Mask (∅ : Finset (Fin n)) = 0 := by simp [h2Q3Mask]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a (`wiTab`): the private-mask recursion
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open APSPResearch.Mix

noncomputable section

/-- The private mask of a code, digit by digit. -/
def h2q3s2aQ : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, c => (if c % 5 = 0 then 1 else 0) + 2 * h2q3s2aQ n (c/5)

theorem h2q3s2a_letter_le (l : Ltr) : h2QLetter l ≤ 4 := by
  rcases l with _ | ⟨_ | _, _ | _⟩ <;> simp [h2QLetter]

theorem h2q3s2a_letter_zero (l : Ltr) : h2QLetter l = 0 ↔ l = none := by
  rcases l with _ | ⟨_ | _, _ | _⟩ <;> simp [h2QLetter]

theorem h2q3s2a_code_lt : ∀ {n : ℕ} (w : Word n), h2Q3WordCode w < 5^n
  | 0, w => by simp [h2Q3WordCode]
  | n+1, w => by
    have h := h2q3s2a_code_lt (Fin.tail w)
    have e : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
    rw [e, h2Q3S_code_cons, pow_succ]
    have := h2q3s2a_letter_le (w 0)
    omega

theorem h2q3s2a_mask_priv_cons {n : ℕ} (l : Ltr) (w : Word n) :
    h2Q3Mask (privSet (Fin.cons l w : Word (n+1))) =
      (if l = none then 1 else 0) + 2 * h2Q3Mask (privSet w) := by
  unfold h2Q3Mask privSet
  rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, pow_succ]
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem h2q3s2a_Q_code : ∀ {n : ℕ} (w : Word n),
    h2q3s2aQ n (h2Q3WordCode w) = h2Q3Mask (privSet w)
  | 0, w => by
    have : privSet w = ∅ := by ext i; exact i.elim0
    simp [h2q3s2aQ, this, h2Q3Mask]
  | n+1, w => by
    have e : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
    rw [e, h2Q3S_code_cons, h2q3s2a_mask_priv_cons, h2q3s2aQ]
    have hl := h2q3s2a_letter_le (w 0)
    have h1 : (h2QLetter (w 0) + 5 * h2Q3WordCode (Fin.tail w)) % 5 = h2QLetter (w 0) % 5 := by omega
    have h2 : (h2QLetter (w 0) + 5 * h2Q3WordCode (Fin.tail w)) / 5 = h2Q3WordCode (Fin.tail w) := by
      omega
    rw [h1, h2, h2q3s2a_Q_code (Fin.tail w)]
    have : h2QLetter (w 0) % 5 = 0 ↔ w 0 = none := by
      rw [← h2q3s2a_letter_zero]; omega
    simp only [this]

theorem h2q3s2a_Q_lt : ∀ (n c : ℕ), h2q3s2aQ n c < 2^n
  | 0, c => by simp [h2q3s2aQ]
  | n+1, c => by
    have := h2q3s2a_Q_lt n (c/5)
    simp only [h2q3s2aQ, pow_succ]
    split_ifs <;> omega

/-- The recursion that pass 1 runs: `Q(c) = [c%5=0] + 2 Q(c/5) - 2^n` (with the top zero digit). -/
theorem h2q3s2a_Q_rec : ∀ (n c : ℕ), c < 5^n →
    h2q3s2aQ n c + 2^n = (if c % 5 = 0 then 1 else 0) + 2 * h2q3s2aQ n (c/5)
  | 0, c, hc => by
    have : c = 0 := by simpa using hc
    subst this; simp [h2q3s2aQ]
  | n+1, c, hc => by
    have hc' : c/5 < 5^n := by rw [pow_succ] at hc; omega
    have ih := h2q3s2a_Q_rec n (c/5) hc'
    simp only [h2q3s2aQ] at ih ⊢
    rw [pow_succ]
    omega

theorem h2q3s2a_Q_zero (n : ℕ) : h2q3s2aQ n 0 + 1 = 2^n := by
  induction n with
  | zero => simp [h2q3s2aQ]
  | succ n ih => simp only [h2q3s2aQ]; rw [pow_succ]; simpa using by omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P4 (`sets`): pure lemmas, memory transports
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q3s4_letter_le (l : Ltr) : h2QLetter l ≤ 4 := by
  rcases l with _ | ⟨_ | _, _ | _⟩ <;> simp [h2QLetter]

theorem h2q3s4_code_lt : ∀ {n : ℕ} (w : Word n), h2Q3WordCode w < 5^n
  | 0, w => by simp [h2Q3WordCode]
  | n+1, w => by
    have h := h2q3s4_code_lt (Fin.tail w)
    have e : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
    rw [e, h2Q3S_code_cons, pow_succ]
    have := h2q3s4_letter_le (w 0)
    omega

/-- The `k`-th word. -/
def h2q3s4Wd (n k : ℕ) : Word n := (allWords n).getD k fun _ => none

theorem h2q3s4_allWords_eq (n : ℕ) : allWords n = (List.range (5^n)).map (h2q3s4Wd n) := by
  apply List.ext_getElem
  · simp [length_allWords]
  · intro i h1 h2
    simp [h2q3s4Wd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

theorem h2q3s4_rank_eq (n k : ℕ) : h2Q3RankCode n k = h2Q3WordCode (h2q3s4Wd n k) := rfl



theorem h2q3s4_seg_trans {μ μ' : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg μ a l)
    (hμ : ∀ i < l.length, μ' (a+i) = μ (a+i)) : Seg μ' a l := fun i hi => by
  rw [hμ i hi]; exact h i hi

theorem h2q3s4_span_mono {r r' : Set ℤ} {a l : ℤ} (h : oracleLightDenseSpan r a l) (hr : r ⊆ r') :
    oracleLightDenseSpan r' a l := fun i h1 h2 => hr (h i h1 h2)

theorem h2q3s4_in_mono {r r' : Set ℤ} {lo hi a l : ℕ} (h : H2Q3SIn r lo hi a l) (hr : r ⊆ r') :
    H2Q3SIn r' lo hi a l := ⟨h.1, h.2.1, h2q3s4_span_mono h.2.2 hr⟩

theorem h2q3s4_ctxWords_length (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ)
    (a b c d e : ℕ) : (h2Q3SCtxWords U A ρ a b c d e).length = h2Q3SCtxW U.L := by
  simp [h2Q3SCtxWords, h2Q3SCtxW]; ring

theorem h2q3s4_hist_length {n : ℕ} (L : ℕ) (h : Hist n) : (h2Q3HistWords L h).length = L+2 := by
  simp [h2Q3HistWords]

theorem h2q3s4_cat_length {n : ℕ} (L : ℕ) (l : List (Hist n)) :
    (l.flatMap (h2Q3HistWords L)).length = (L+2)*l.length := by
  induction l with
  | nil => simp
  | cons h t ih =>
    rw [List.flatMap_cons, List.length_append, ih, h2q3s4_hist_length]
    simp [Nat.mul_succ]; ring

theorem h2q3s4_ctx_trans {U : UnitSpec} {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {μ μ' : ℕ → ℤ}
    {r r' : Set ℤ} {u top : ℕ} (h : H2Q3SCtxAt U Ac ρ μ r u top) (hμ : ∀ z < top, μ' z = μ z)
    (hr : r ⊆ r') : H2Q3SCtxAt U Ac ρ μ' r' u top := by
  obtain ⟨catJ, catL, s1, i1, s2, i2, dj, s3, i3, dl⟩ := h
  refine ⟨catJ, catL, ?_, h2q3s4_in_mono i1 hr, ?_, h2q3s4_in_mono i2 hr, dj, ?_,
    h2q3s4_in_mono i3 hr, dl⟩
  · refine h2q3s4_seg_trans s1 fun i hi => hμ _ ?_
    rw [h2q3s4_ctxWords_length] at hi; have := i1.2.1; omega
  · refine h2q3s4_seg_trans s2 fun i hi => hμ _ ?_
    rw [h2q3s4_cat_length] at hi; have := i2.2.1; omega
  · refine h2q3s4_seg_trans s3 fun i hi => hμ _ ?_
    rw [h2q3s4_cat_length] at hi; have := i3.2.1; omega

theorem h2q3s4_wi_trans {U : UnitSpec} {Ac : UnitAct U} {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {wi : ℕ}
    (h : H2Q3SWiAt U Ac μ r wi) (hμ : ∀ z < wi+5^U.n*(U.L+3), μ' z = μ z) (hr : r ⊆ r') :
    H2Q3SWiAt U Ac μ' r' wi := by
  intro q
  obtain ⟨h1, h2⟩ := h q
  have hq := h2q3s4_code_lt q
  have hlen : (h2Q3SWiWords U Ac q).length = U.L+3 := by simp [h2Q3SWiWords]
  refine ⟨h2q3s4_seg_trans h1 fun i hi => hμ _ ?_, h2q3s4_span_mono h2 hr⟩
  rw [hlen] at hi
  have : (h2Q3WordCode q+1)*(U.L+3) ≤ 5^U.n*(U.L+3) := Nat.mul_le_mul_right _ hq
  nlinarith

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a: catalog words, levels, truncations, first-match scans
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

open Classical

noncomputable section

/-- Word `k` of the fixed-width words of a history. -/
def h2q3s2aHw {n : ℕ} (L : ℕ) (h : Hist n) (k : ℕ) : ℤ := (h2Q3HistWords L h).getD k 0

theorem h2q3s2a_hw_zero {n : ℕ} (L : ℕ) (h : Hist n) : h2q3s2aHw L h 0 = (h2Q3Mask h.1 : ℤ) := by
  simp [h2q3s2aHw, h2Q3HistWords]

theorem h2q3s2a_hw_succ {n : ℕ} (L : ℕ) (h : Hist n) (k : ℕ) (hk : k < L+1) :
    h2q3s2aHw L h (k+1) = (h2Q3Mask (h.2.getD k ∅) : ℤ) := by
  simp [h2q3s2aHw, h2Q3HistWords, List.getD_eq_getElem?_getD, hk]

theorem h2q3s2a_hw_level {n : ℕ} (L : ℕ) (p : Hist n) (ℓ : ℕ) (hl : ℓ ≤ L) :
    h2q3s2aHw L p (L-ℓ) = (h2Q3Mask (histLevel L p ℓ) : ℤ) := by
  by_cases h : ℓ = L
  · subst h; simp [h2q3s2a_hw_zero, histLevel]
  · have e : L - ℓ = (L-1-ℓ)+1 := by omega
    rw [e, h2q3s2a_hw_succ L p _ (by omega)]
    simp [histLevel, h]

theorem h2q3s2a_cat_get {n : ℕ} (L : ℕ) (mem : ℕ → ℤ) (c : ℕ) (l : List (Hist n))
    (h : Seg mem c (l.flatMap (h2Q3HistWords L))) (i : ℕ) (hi : i < l.length) (k : ℕ)
    (hk : k < L+2) : mem (c + i*(L+2) + k) = h2q3s2aHw L l[i] k := by
  have hl : ∀ x ∈ l, (h2Q3HistWords L x).length = L+2 := fun x _ => by simp [h2Q3HistWords]
  have hg := h2Q3S_getElem?_flatMap_blocks l (h2Q3HistWords L) (L+2) hl i k hi hk
  have hlen : i*(L+2)+k < (l.flatMap (h2Q3HistWords L)).length := by
    by_contra hh
    rw [List.getElem?_eq_none (by omega)] at hg
    have : (h2Q3HistWords L l[i])[k]? ≠ none := by
      rw [Ne, List.getElem?_eq_none_iff]; simp [h2Q3HistWords]; omega
    exact this hg.symm
  have := h (i*(L+2)+k) hlen
  rw [← add_assoc] at this
  rw [this]
  have hg' : (l.flatMap (h2Q3HistWords L))[i*(L+2)+k] = (h2Q3HistWords L l[i])[k]'(by simp [h2Q3HistWords]; omega) := by
    have := Option.some.inj ((List.getElem?_eq_getElem hlen).symm.trans (hg.trans (List.getElem?_eq_getElem (by simp [h2Q3HistWords]; omega))))
    exact this
  rw [hg']
  simp [h2q3s2aHw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < (h2Q3HistWords L l[i]).length by simp [h2Q3HistWords]; omega)]

theorem h2q3s2a_getD_drop {α : Type*} (l : List α) (m t : ℕ) (d : α) :
    (l.drop m).getD t d = l.getD (m+t) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- A truncated history equals a history of the shorter catalog iff the words agree. -/
theorem h2q3s2a_trunc_iff {n : ℕ} (L j : ℕ) (hj : j ≤ L) (p h' : Hist n) (hp : p.2.length = L)
    (hh : h'.2.length = j) :
    histTrunc L j p = h' ↔ ∀ k, k ≤ j → h2q3s2aHw L h' k = h2q3s2aHw L p (L-j+k) := by
  have hdl : (p.2.drop (L-j)).length = j := by simp [hp]; omega
  constructor
  · rintro rfl k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [histTrunc]
      rw [h2q3s2a_hw_zero, add_zero, h2q3s2a_hw_level L p j hj]
    · obtain ⟨t, rfl⟩ : ∃ t, k = t+1 := ⟨k-1, by omega⟩
      simp only [histTrunc]
      rw [h2q3s2a_hw_succ L _ t (by omega), show L-j+(t+1) = (L-j+t)+1 by omega,
        h2q3s2a_hw_succ L p _ (by omega), h2q3s2a_getD_drop]
  · intro h
    have h0 := h 0 (by omega)
    rw [h2q3s2a_hw_zero, add_zero, h2q3s2a_hw_level L p j hj] at h0
    have h0' : h2Q3Mask h'.1 = h2Q3Mask (histLevel L p j) := by exact_mod_cast h0
    apply Prod.ext
    · exact (h2q3s2a_mask_inj h0').symm
    · apply List.ext_getElem (by simp only [histTrunc]; rw [hdl, hh])
      intro t h1 h2
      have ht := h (t+1) (by omega)
      rw [h2q3s2a_hw_succ L _ t (by omega), show L-j+(t+1) = (L-j+t)+1 by omega,
        h2q3s2a_hw_succ L p _ (by omega)] at ht
      have ht' : h2Q3Mask (h'.2.getD t ∅) = h2Q3Mask (p.2.getD (L-j+t) ∅) := by exact_mod_cast ht
      have := h2q3s2a_mask_inj ht'
      have e1 : h'.2.getD t ∅ = h'.2[t] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
      have h1' : t < (p.2.drop (L-j)).length := by simpa [histTrunc] using h1
      have e2 : (p.2.drop (L-j))[t] = p.2.getD (L-j+t) ∅ := by
        rw [← h2q3s2a_getD_drop]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1']
      simp only [histTrunc]
      rw [e2, ← e1, this]

/-- First index with a property. -/
def h2q3s2aFirst (N : ℕ) (p : ℕ → Prop) (idx : ℕ) : Prop :=
  (idx = N ∧ ∀ i, i < N → ¬ p i) ∨ (idx < N ∧ p idx ∧ ∀ i, i < idx → ¬ p i)

def h2q3s2aScan (N : ℕ) (p : ℕ → Prop) (j idx : ℕ) : Prop :=
  (idx = N ∧ ∀ i, i < j → ¬ p i) ∨ (idx < j ∧ p idx ∧ ∀ i, i < idx → ¬ p i)

theorem h2q3s2aScan_zero (N : ℕ) (p : ℕ → Prop) : h2q3s2aScan N p 0 N :=
  Or.inl ⟨rfl, fun i hi => absurd hi (by omega)⟩


theorem h2q3s2aScan_step (N : ℕ) (p : ℕ → Prop) (j idx : ℕ) (hj : j < N)
    (h : h2q3s2aScan N p j idx) :
    h2q3s2aScan N p (j+1) (if p j ∧ idx = N then j else idx) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · by_cases hp : p j
    · rw [if_pos ⟨hp, h1⟩]
      exact Or.inr ⟨by omega, hp, h2⟩
    · rw [if_neg (fun h => hp h.1)]
      refine Or.inl ⟨h1, fun i hi => ?_⟩
      by_cases hij : i = j
      · subst hij; exact hp
      · exact h2 i (by omega)
  · rw [if_neg (fun h => by omega)]
    exact Or.inr ⟨by omega, h2, h3⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a (`wiTab`): the program

Registers: `0 u, 1 wi, 2 n, 3 L, 4 j, 5 catJ, 6 NJ, 7 catL, 8 NL, 9 W = 5^n, 10 P2 = 2^n,
11 LW = L+3, 12 LL = L+2`; loop counters `13 c, 14 i, 15 jj, 16 k, 17 d, 18 m`; `19 e` (the entry),
`20 ea` (entry of `c/5`), `21 b = c%5`, `22 Q`, `23 idx`, `24 z` (the catalog-`L` entry), `25 pj`,
`26 eqf`, `27 rx, 28 ry, 29 H, 30 f` (subset test), `31 t, 32 zo`.

Pass 1 puts the private mask `Q(c)` in cell 0 of every entry; pass 2 replaces the entry by its words.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

def h2q3s2aLoad : Stmt :=
  .set 2 (M (v 0)) ;; .set 3 (M (v 0 +' k 2)) ;; .set 4 (M (v 0 +' k 3)) ;;
  .set 5 (M (v 0 +' k 4)) ;; .set 6 (M (v 0 +' k 5)) ;; .set 7 (M (v 0 +' k 6)) ;;
  .set 8 (M (v 0 +' k 7))

def h2q3s2aPows : Stmt :=
  .set 9 (k 1) ;; Stmt.for 13 (v 2) (.set 9 (v 9 *' k 5)) ;;
  .set 10 (k 1) ;; Stmt.for 13 (v 2) (.set 10 (v 10 +' v 10)) ;;
  .set 11 (v 3 +' k 3) ;; .set 12 (v 3 +' k 2)

def h2q3s2aP1Round : Stmt :=
  .set 31 (k 0) ;; .ite (v 21 =' k 0) (.set 31 (k 1)) .skip ;;
  .store (v 19) ((v 31 +' (k 2 *' M (v 20))) -' v 10) ;;
  .set 19 (v 19 +' v 11) ;; .set 21 (v 21 +' k 1) ;;
  .ite (v 21 =' k 5) (.set 21 (k 0) ;; .set 20 (v 20 +' v 11)) .skip

def h2q3s2aPass1 : Stmt :=
  .store (v 1) (v 10 -' k 1) ;; .set 20 (v 1) ;; .set 19 (v 1) ;; .set 21 (k 0) ;;
  Stmt.for 13 (v 9) h2q3s2aP1Round

def h2q3s2aSubRound : Stmt :=
  .set 27 (v 27 +' v 27) ;; .set 28 (v 28 +' v 28) ;;
  .ite (v 27 <' v 29) (.ite (v 28 <' v 29) .skip (.set 28 (v 28 -' v 29)))
    (.set 27 (v 27 -' v 29) ;; .ite (v 28 <' v 29) (.set 30 (k 0)) (.set 28 (v 28 -' v 29)))

def h2q3s2aFindRound : Stmt :=
  .set 24 (v 7 +' (v 14 *' v 12)) ;; .set 27 (M (v 24)) ;; .set 28 (v 22) ;; .set 29 (v 10) ;;
  .set 30 (k 1) ;; Stmt.for 18 (v 2) h2q3s2aSubRound ;;
  .ite (v 30 =' k 1) (.ite (v 23 =' v 8) (.set 23 (v 14)) .skip) .skip

def h2q3s2aNoPath : Stmt :=
  .store (v 19) (k 0 -' k 1) ;; .store (v 19 +' k 1) (k 0) ;;
  Stmt.for 17 (v 3 +' k 1) (.store ((v 19 +' k 2) +' v 17) (k 0))

def h2q3s2aShellRound : Stmt :=
  .store ((v 19 +' k 2) +' v 17) (M (v 24 +' ((v 3 -' v 17) -' k 1)) -' M (v 24 +' (v 3 -' v 17)))

def h2q3s2aPrefCmp : Stmt :=
  .ite (M (v 31 +' v 16) =' M (v 32 +' v 16)) .skip (.set 26 (k 0))

def h2q3s2aPrefRound : Stmt :=
  .set 26 (k 1) ;; .set 31 (v 5 +' (v 15 *' v 12)) ;; .set 32 (v 24 +' (v 3 -' v 4)) ;;
  Stmt.for 16 (v 4 +' k 1) h2q3s2aPrefCmp ;;
  .ite (v 26 =' k 1) (.ite (v 25 =' v 6) (.set 25 (v 15)) .skip) .skip

def h2q3s2aHasPath : Stmt :=
  .set 24 (v 7 +' (v 23 *' v 12)) ;;
  .store (v 19 +' k 1) (k 1) ;;
  Stmt.for 17 (v 3) h2q3s2aShellRound ;;
  .store ((v 19 +' k 2) +' v 3) (v 22 -' M (v 24)) ;;
  .set 25 (v 6) ;; Stmt.for 15 (v 6) h2q3s2aPrefRound ;;
  .ite (v 25 =' v 6) (.store (v 19) (k 0 -' k 1)) (.store (v 19) (v 25))

def h2q3s2aRound2 : Stmt :=
  .set 22 (M (v 19)) ;; .set 23 (v 8) ;; Stmt.for 14 (v 8) h2q3s2aFindRound ;;
  .ite (v 23 =' v 8) h2q3s2aNoPath h2q3s2aHasPath ;; .set 19 (v 19 +' v 11)

def h2q3s2aBody : Stmt :=
  h2q3s2aLoad ;; h2q3s2aPows ;; h2q3s2aPass1 ;; .set 19 (v 1) ;;
  Stmt.for 13 (v 9) h2q3s2aRound2

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a: the top-down subset test
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

open Classical

noncomputable section

/-- The bits of `x` at positions `n-k … n-1` are below those of `y`. -/
def h2q3s2aSubP (n k x y : ℕ) : Prop :=
  ∀ i, n - k ≤ i → i < n → (x/2^i) % 2 ≤ (y/2^i) % 2

theorem h2q3s2a_subP_zero (n x y : ℕ) : h2q3s2aSubP n 0 x y := fun i h1 h2 => by omega

theorem h2q3s2a_subP_succ (n k x y : ℕ) (hk : k < n) :
    h2q3s2aSubP n (k+1) x y ↔ h2q3s2aSubP n k x y ∧ (x/2^(n-k-1)) % 2 ≤ (y/2^(n-k-1)) % 2 := by
  constructor
  · intro h
    exact ⟨fun i h1 h2 => h i (by omega) h2, h _ (by omega) (by omega)⟩
  · rintro ⟨h1, h2⟩ i hi hin
    by_cases hc : i = n-k-1
    · subst hc; exact h2
    · exact h1 i (by omega) hin

/-- One round of the test, in arithmetic. -/
theorem h2q3s2a_sub_arith (x m k : ℕ) :
    let t := (x % 2^(m+1))*2^k
    let b := (x/2^m) % 2
    (2*t < 2^(m+1+k) ↔ b = 0) ∧ b < 2 ∧ 2*t = (x % 2^m)*2^(k+1) + b*2^(m+1+k) ∧
      (x % 2^m)*2^(k+1) < 2^(m+1+k) := by
  intro t b
  have hp : 0 < 2^m := by positivity
  have h1 : x % 2^(m+1) = x % 2^m + 2^m * b := Nat.mod_pow_succ
  have hb : b < 2 := Nat.mod_lt _ (by norm_num)
  have h2 : 2*t = (x % 2^m)*2^(k+1) + b*2^(m+1+k) := by
    show 2*((x % 2^(m+1))*2^k) = _
    rw [h1]
    have : (2:ℕ)^(m+1+k) = 2^m * 2^(k+1) := by ring
    rw [this]; ring
  have h3 : (x % 2^m)*2^(k+1) < 2^(m+1+k) := by
    have : (2:ℕ)^(m+1+k) = 2^m * 2^(k+1) := by ring
    rw [this]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hp) (by positivity)
  refine ⟨?_, hb, h2, h3⟩
  rw [h2]
  have hp2 : 0 < 2^(m+1+k) := by positivity
  interval_cases hbv : b <;> simp <;> omega

theorem h2q3s2a_sub_facts (x m k : ℕ) :
    2*((x % 2^(m+1))*2^k) < 2^(m+1+k+1) ∧
    ((x/2^m) % 2 = 0 → 2*((x % 2^(m+1))*2^k) < 2^(m+1+k) ∧
      2*((x % 2^(m+1))*2^k) = (x % 2^m)*2^(k+1)) ∧
    ((x/2^m) % 2 = 1 → 2^(m+1+k) ≤ 2*((x % 2^(m+1))*2^k) ∧
      2*((x % 2^(m+1))*2^k) - 2^(m+1+k) = (x % 2^m)*2^(k+1)) := by
  obtain ⟨A1, A2, A3, A4⟩ := h2q3s2a_sub_arith x m k
  generalize (x/2^m) % 2 = b at *
  generalize 2*((x % 2^(m+1))*2^k) = t at *
  have hp : (2:ℕ)^(m+1+k+1) = 2*2^(m+1+k) := by ring
  rw [hp]
  interval_cases b <;> simp at A1 A3 ⊢ <;> omega

/-- The loop invariant of the subset test after `k` rounds. -/
def h2q3s2aSubI (σ : State) (r : Set ℤ) (n x y k : ℕ) (σ' : State) (r' : Set ℤ) : Prop :=
  σ'.loc 2 = n ∧ σ'.loc 29 = ((2^n : ℕ) : ℤ) ∧
    σ'.loc 27 = (((x % 2^(n-k))*2^k : ℕ) : ℤ) ∧ σ'.loc 28 = (((y % 2^(n-k))*2^k : ℕ) : ℤ) ∧
    σ'.loc 30 = (if h2q3s2aSubP n k x y then 1 else 0) ∧
    (∀ z, z ≠ 18 → z ≠ 27 → z ≠ 28 → z ≠ 30 → σ'.loc z = σ.loc z) ∧
    σ'.mem = σ.mem ∧ r' = r

theorem h2q3s2aSubI_post {σ σ'' : State} {r : Set ℤ} {n x y k m : ℕ} (hk : n = k+1+m)
    (b2 : σ''.loc 2 = n) (b29 : σ''.loc 29 = ((2^n : ℕ) : ℤ)) (b18 : σ''.loc 18 = k)
    (b27 : σ''.loc 27 = (((x % 2^m)*2^(k+1) : ℕ) : ℤ))
    (b28 : σ''.loc 28 = (((y % 2^m)*2^(k+1) : ℕ) : ℤ))
    (b30 : σ''.loc 30 = (if h2q3s2aSubP n (k+1) x y then 1 else 0))
    (bf : ∀ z, z ≠ 18 → z ≠ 27 → z ≠ 28 → z ≠ 30 → σ''.loc z = σ.loc z)
    (bm : σ''.mem = σ.mem) :
    σ''.loc 18 = k ∧ h2q3s2aSubI σ r n x y (k+1)
      { σ'' with loc := Function.update σ''.loc 18 ((k : ℤ)+1) } r := by
  have hnk' : n - (k+1) = m := by omega
  refine ⟨b18, ?_, ?_, ?_, ?_, ?_, fun z h1 h2 h3 h4 => ?_, bm, rfl⟩
  · simpa [Function.update_apply] using b2
  · simpa [Function.update_apply] using b29
  · simp only [hnk', Function.update_apply]; simpa using b27
  · simp only [hnk', Function.update_apply]; simpa using b28
  · simpa [Function.update_apply] using b30
  · simp only [Function.update_apply, h1, if_false]; exact bf z h1 h2 h3 h4

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s2aSub_round {σ σ' : State} {r r' : Set ℤ} {n x y k : ℕ}
    (hw : (((2^(n+1) : ℕ)) : ℤ) ≤ lim.word) (hk : k < n) (h18 : σ'.loc 18 = k)
    (hI : h2q3s2aSubI σ r n x y k σ' r') :
    IEnds lim P d h2q3s2aSubRound σ' r' 40 fun σ'' r'' => σ''.loc 18 = k ∧
      h2q3s2aSubI σ r n x y (k+1) { σ'' with loc := Function.update σ''.loc 18 ((k : ℤ)+1) } r'' := by
  obtain ⟨a2, a29, a27, a28, a30, af, am, rfl⟩ := hI
  obtain ⟨m, hm⟩ : ∃ m, n = k + 1 + m := ⟨n - k - 1, by omega⟩
  have hnk : n - k = m + 1 := by omega
  rw [hnk] at a27 a28
  obtain ⟨X1, X2, X3⟩ := h2q3s2a_sub_facts x m k
  obtain ⟨Y1, Y2, Y3⟩ := h2q3s2a_sub_facts y m k
  have hH : 2^n = 2^(m+1+k) := by rw [hm]; ring_nf
  have hH1 : 2^(n+1) = 2^(m+1+k+1) := by rw [hm]; ring_nf
  have cw : ∀ t : ℕ, t < 2^(n+1) → (t : ℤ) ≤ lim.word := fun t ht =>
    le_trans (by exact_mod_cast ht.le) hw
  have hsub := h2q3s2a_subP_succ n k x y hk
  have hmn : n - k - 1 = m := by omega
  rw [hmn] at hsub
  set T := (x % 2^(m+1))*2^k with hT
  set T' := (y % 2^(m+1))*2^k with hT'
  unfold h2q3s2aSubRound
  refine IEnds.setI (IPR.addN (IPR.var a27) (IPR.var a27) (cw _ (by rw [hH1]; omega)))
    (by simp [Expr.cost]) fun σ1 b27 o1 m1 => ?_
  have c28 : σ1.loc 28 = ((T' : ℕ) : ℤ) := by rw [o1 28 (by decide)]; exact a28
  refine IEnds.setI (IPR.addN (IPR.var c28) (IPR.var c28) (cw _ (by rw [hH1]; omega)))
    (by simp [Expr.cost]) fun σ2 b28 o2 m2 => ?_
  have c27 : σ2.loc 27 = (((T+T : ℕ)) : ℤ) := by rw [o2 27 (by decide)]; exact b27
  have c29 : σ2.loc 29 = ((2^n : ℕ) : ℤ) := by rw [o2 29 (by decide), o1 29 (by decide)]; exact a29
  have c18 : σ2.loc 18 = k := by rw [o2 18 (by decide), o1 18 (by decide)]; exact h18
  have c2 : σ2.loc 2 = n := by rw [o2 2 (by decide), o1 2 (by decide)]; exact a2
  have c30 : σ2.loc 30 = (if h2q3s2aSubP n k x y then 1 else 0) := by
    rw [o2 30 (by decide), o1 30 (by decide)]; exact a30
  have cf : ∀ z, z ≠ 18 → z ≠ 27 → z ≠ 28 → z ≠ 30 → σ2.loc z = σ.loc z := fun z h1 h2 h3 h4 => by
    rw [o2 z h3, o1 z h2]; exact af z h1 h2 h3 h4
  have cm : σ2.mem = σ.mem := by rw [m2, m1, am]
  have hc29 : IPR lim σ2 r' (v 29) ((2^n : ℕ) : ℤ) := IPR.var c29
  have hp27 : IPR lim σ2 r' (v 27) (((T+T : ℕ)) : ℤ) := IPR.var c27
  have hp28 : IPR lim σ2 r' (v 28) (((T'+T' : ℕ)) : ℤ) := IPR.var b28
  have hwn : ((2^n : ℕ) : ℤ) ≤ lim.word := cw _ (by rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega)
  have hbx_cases : ((x/2^m) % 2 = 0 ∧ T+T < 2^n) ∨ ((x/2^m) % 2 = 1 ∧ 2^n ≤ T+T) := by
    rcases Nat.lt_or_ge ((x/2^m) % 2) 1 with h | h
    · left; have h0 : (x/2^m) % 2 = 0 := by omega
      exact ⟨h0, by rw [hH]; have := (X2 h0).1; omega⟩
    · right; have h1 : (x/2^m) % 2 = 1 := by have := Nat.mod_lt (x/2^m) (show 0 < 2 by norm_num); omega
      exact ⟨h1, by rw [hH]; have := (X3 h1).1; omega⟩
  have hby_cases : ((y/2^m) % 2 = 0 ∧ T'+T' < 2^n) ∨ ((y/2^m) % 2 = 1 ∧ 2^n ≤ T'+T') := by
    rcases Nat.lt_or_ge ((y/2^m) % 2) 1 with h | h
    · left; have h0 : (y/2^m) % 2 = 0 := by omega
      exact ⟨h0, by rw [hH]; have := (Y2 h0).1; omega⟩
    · right; have h1 : (y/2^m) % 2 = 1 := by have := Nat.mod_lt (y/2^m) (show 0 < 2 by norm_num); omega
      exact ⟨h1, by rw [hH]; have := (Y3 h1).1; omega⟩
  refine IEnds.iteL (ICR.lt hp27 hc29) (fun h27 => ?_) (fun h27 => ?_) (by simp [Expr.cost])
  · have h27' : T+T < 2^n := by exact_mod_cast h27
    have hbx : (x/2^m) % 2 = 0 := by
      rcases hbx_cases with h | h
      · exact h.1
      · omega
    obtain ⟨X4, X5⟩ := X2 hbx
    refine IEnds.iteL (ICR.lt hp28 hc29) (fun h28 => ?_) (fun h28 => ?_) (by simp [Expr.cost])
    · have h28' : T'+T' < 2^n := by exact_mod_cast h28
      have hby : (y/2^m) % 2 = 0 := by
        rcases hby_cases with h | h
        · exact h.1
        · omega
      obtain ⟨Y4, Y5⟩ := Y2 hby
      refine IEnds.skip (h2q3s2aSubI_post (σ := σ) (m := m) hm c2 c29 c18 ?_ ?_ ?_ cf cm)
      · rw [c27]; congr 1; omega
      · rw [b28]; congr 1; omega
      · rw [c30]
        have : (x/2^m) % 2 ≤ (y/2^m) % 2 := by omega
        simp only [hsub, this, and_true]
    · have h28' : 2^n ≤ T'+T' := by
        have := not_lt.mp h28; exact_mod_cast this
      have hby : (y/2^m) % 2 = 1 := by
        rcases hby_cases with h | h
        · omega
        · exact h.1
      obtain ⟨Y4, Y5⟩ := Y3 hby
      refine IEnds.setL (IPR.subN hp28 hc29 h28' (cw _ (by rw [hH1]; omega))) (by simp [Expr.cost])
        fun σ3 d28 o3 m3 => h2q3s2aSubI_post (σ := σ) (m := m) hm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [o3 2 (by decide)]; exact c2
      · rw [o3 29 (by decide)]; exact c29
      · rw [o3 18 (by decide)]; exact c18
      · rw [o3 27 (by decide), c27]; congr 1; omega
      · rw [d28]; congr 1; rw [hH]; omega
      · rw [o3 30 (by decide), c30]
        have : (x/2^m) % 2 ≤ (y/2^m) % 2 := by omega
        simp only [hsub, this, and_true]
      · intro z h1 h2 h3 h4; rw [o3 z h3]; exact cf z h1 h2 h3 h4
      · rw [m3]; exact cm
  · have h27' : 2^n ≤ T+T := by
      have := not_lt.mp h27; exact_mod_cast this
    have hbx : (x/2^m) % 2 = 1 := by
      rcases hbx_cases with h | h
      · omega
      · exact h.1
    obtain ⟨X4, X5⟩ := X3 hbx
    refine IEnds.setI (IPR.subN hp27 hc29 h27' (cw _ (by rw [hH1]; omega))) (by simp [Expr.cost])
      fun σ3 d27 o3 m3 => ?_
    have e28 : σ3.loc 28 = (((T'+T' : ℕ)) : ℤ) := by rw [o3 28 (by decide)]; exact b28
    have e29 : σ3.loc 29 = ((2^n : ℕ) : ℤ) := by rw [o3 29 (by decide)]; exact c29
    have e18 : σ3.loc 18 = k := by rw [o3 18 (by decide)]; exact c18
    have e2 : σ3.loc 2 = n := by rw [o3 2 (by decide)]; exact c2
    have e30 : σ3.loc 30 = (if h2q3s2aSubP n k x y then 1 else 0) := by
      rw [o3 30 (by decide)]; exact c30
    have ef : ∀ z, z ≠ 18 → z ≠ 27 → z ≠ 28 → z ≠ 30 → σ3.loc z = σ.loc z := fun z h1 h2 h3 h4 => by
      rw [o3 z h2]; exact cf z h1 h2 h3 h4
    have em : σ3.mem = σ.mem := by rw [m3]; exact cm
    have hd27 : σ3.loc 27 = (((x % 2^m)*2^(k+1) : ℕ) : ℤ) := by
      rw [d27]; congr 1; rw [hH]; omega
    have hq28 : IPR lim σ3 r' (v 28) (((T'+T' : ℕ)) : ℤ) := IPR.var e28
    have hq29 : IPR lim σ3 r' (v 29) ((2^n : ℕ) : ℤ) := IPR.var e29
    refine IEnds.iteL (ICR.lt hq28 hq29) (fun h28 => ?_) (fun h28 => ?_) (by simp [Expr.cost])
    · have h28' : T'+T' < 2^n := by exact_mod_cast h28
      have hby : (y/2^m) % 2 = 0 := by
        rcases hby_cases with h | h
        · exact h.1
        · omega
      obtain ⟨Y4, Y5⟩ := Y2 hby
      refine IEnds.setL (IPR.const (n := 0) (by omega)) (by simp [Expr.cost])
        fun σ4 d30 o4 m4 => h2q3s2aSubI_post (σ := σ) (m := m) hm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [o4 2 (by decide)]; exact e2
      · rw [o4 29 (by decide)]; exact e29
      · rw [o4 18 (by decide)]; exact e18
      · rw [o4 27 (by decide)]; exact hd27
      · rw [o4 28 (by decide), e28]; congr 1; omega
      · rw [d30]
        have : ¬ ((x/2^m) % 2 ≤ (y/2^m) % 2) := by omega
        simp only [hsub, this, and_false, if_false]; simp
      · intro z h1 h2 h3 h4; rw [o4 z h4]; exact ef z h1 h2 h3 h4
      · rw [m4]; exact em
    · have h28' : 2^n ≤ T'+T' := by
        have := not_lt.mp h28; exact_mod_cast this
      have hby : (y/2^m) % 2 = 1 := by
        rcases hby_cases with h | h
        · omega
        · exact h.1
      obtain ⟨Y4, Y5⟩ := Y3 hby
      refine IEnds.setL (IPR.subN hq28 hq29 h28' (cw _ (by rw [hH1]; omega))) (by simp [Expr.cost])
        fun σ4 d28 o4 m4 => h2q3s2aSubI_post (σ := σ) (m := m) hm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [o4 2 (by decide)]; exact e2
      · rw [o4 29 (by decide)]; exact e29
      · rw [o4 18 (by decide)]; exact e18
      · rw [o4 27 (by decide)]; exact hd27
      · rw [d28]; congr 1; rw [hH]; omega
      · rw [o4 30 (by decide), e30]
        have : (x/2^m) % 2 ≤ (y/2^m) % 2 := by omega
        simp only [hsub, this, and_true]
      · intro z h1 h2 h3 h4; rw [o4 z h3]; exact ef z h1 h2 h3 h4
      · rw [m4]; exact em

theorem h2q3s2aSub_iends {σ : State} {r : Set ℤ} {n x y : ℕ} (hS : Std lim)
    (hxy : x < 2^n ∧ y < 2^n) (hw : (((2^(n+1) : ℕ)) : ℤ) ≤ lim.word) (hn : (n : ℤ) ≤ lim.word)
    (l2 : σ.loc 2 = n) (l27 : σ.loc 27 = x) (l28 : σ.loc 28 = y)
    (l29 : σ.loc 29 = ((2^n : ℕ) : ℤ)) (l30 : σ.loc 30 = 1) :
    IEnds lim P d (Stmt.for 18 (v 2) h2q3s2aSubRound) σ r (60*n+6) fun σ' r' =>
      σ'.loc 30 = (if ∀ i, i < n → (x/2^i) % 2 ≤ (y/2^i) % 2 then 1 else 0) ∧
      (∀ z, z ≠ 18 → z ≠ 27 → z ≠ 28 → z ≠ 30 → σ'.loc z = σ.loc z) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  refine IEnds.for (i := 18) (hi := v 2) (fun k σ' r' => h2q3s2aSubI σ r n x y k σ' r') n 40
    ⟨by simpa using l2, by simpa using l29, by simpa [Nat.mod_eq_of_lt hxy.1] using l27,
      by simpa [Nat.mod_eq_of_lt hxy.2] using l28,
      by simp [h2q3s2a_subP_zero, l30], fun z h1 h2 h3 h4 => by simp [Function.update_apply, h1],
      rfl, rfl⟩ ?_ ?_ ?_ hn (by simp [Expr.cost]; omega)
  · rintro k σ' r' hk hc hI
    exact (h2q3s2aSub_round hw hk hc hI).mono le_rfl fun σ'' r'' h => h
  · rintro σ' r' hc ⟨a2, a29, a27, a28, a30, af, am, rfl⟩
    refine ⟨?_, af, am, rfl⟩
    rw [a30]
    have : h2q3s2aSubP n n x y ↔ ∀ i, i < n → (x/2^i) % 2 ≤ (y/2^i) % 2 := by
      unfold h2q3s2aSubP; constructor
      · intro h i hi; exact h i (by omega) hi
      · intro h i h1 hi; exact h i hi
    simp only [this]
  · rintro j σ' r' - - ⟨a2, -⟩
    exact ⟨trivial, by simpa [Expr.val] using a2, reads_reg rfl⟩

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a: the scan of catalog `L` for the first history inside the private set
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

open Classical

noncomputable section

/-- The predicate: the mask of entry `i` lies bitwise inside `Q`. -/
def h2q3s2aFp (n Q : ℕ) (ms : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ b, b < n → (ms i / 2^b) % 2 ≤ (Q / 2^b) % 2

/-- Invariant of the scan after `i` entries. -/
def h2q3s2aFindI (n catL N LL Q : ℕ) (ms : ℕ → ℕ) (σ0 : State) (i : ℕ) (σ : State) : Prop :=
  σ.loc 2 = n ∧ σ.loc 7 = catL ∧ σ.loc 8 = N ∧ σ.loc 10 = ((2^n : ℕ) : ℤ) ∧ σ.loc 12 = LL ∧
  σ.loc 22 = Q ∧ (∃ idx : ℕ, σ.loc 23 = idx ∧ h2q3s2aScan N (h2q3s2aFp n Q ms) i idx) ∧
  σ.mem = σ0.mem ∧
  ∀ y, y ≠ 14 → y ≠ 18 → y ≠ 23 → y ≠ 24 → y ≠ 27 → y ≠ 28 → y ≠ 29 → y ≠ 30 →
    σ.loc y = σ0.loc y

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s2aFind_round {σ0 σ : State} {r : Set ℤ} {n catL N LL Q i : ℕ} {ms : ℕ → ℕ}
    (hS : Std lim) (hw : (((2^(n+1) : ℕ)) : ℤ) ≤ lim.word) (hn : (n : ℤ) ≤ lim.word)
    (hQ : Q < 2^n) (hi : i < N)
    (hcat : ∀ i, i < N → catL + i*LL < lim.space)
    (hms : ∀ i, i < N → ms i < 2^n)
    (hmem : ∀ i, i < N → σ0.mem (catL + i*LL) = ms i)
    (hlive : ∀ i, i < N → ((catL + i*LL : ℕ) : ℤ) ∈ r)
    (h14 : σ.loc 14 = i) (hI : h2q3s2aFindI n catL N LL Q ms σ0 i σ) :
    IEnds lim P d h2q3s2aFindRound σ r (60*n+60) fun σ' r' =>
      σ'.loc 14 = i ∧ h2q3s2aFindI n catL N LL Q ms σ0 (i+1) σ' ∧ r' = r := by
  have h100 := hS.const_le
  obtain ⟨a2, a7, a8, a10, a12, a22, ⟨idx, a23, hsc⟩, am, af⟩ := hI
  have hcs := hcat i hi
  have hiLL : i*LL ≤ catL + i*LL := Nat.le_add_left _ _
  have cwS : ∀ t : ℕ, t ≤ lim.space → (t : ℤ) ≤ lim.word := fun t ht =>
    le_trans (Nat.cast_le.mpr ht) hS.space_le
  have hpos : 1 ≤ 2^n := Nat.one_le_two_pow
  unfold h2q3s2aFindRound
  have hmul : IPR lim σ r (v 14 *' v 12) ((i*LL : ℕ) : ℤ) :=
    IPR.mulN (IPR.var h14) (IPR.var a12) (cwS _ (by omega))
  refine IEnds.setI (IPR.addN (IPR.var a7) hmul (cwS _ (by omega))) (by simp [Expr.cost])
    fun σ1 b24 o1 m1 => ?_
  have c24 : σ1.loc 24 = ((catL + i*LL : ℕ) : ℤ) := b24
  have hld : IPR lim σ1 r (M (v 24)) ((ms i : ℕ) : ℤ) :=
    IPR.load (IPR.var c24) hcs (by rw [m1, am]; exact hmem i hi) (hlive i hi)
  refine IEnds.setI hld (by simp [Expr.cost]) fun σ2 b27 o2 m2 => ?_
  have c22 : σ2.loc 22 = Q := by rw [o2 22 (by decide), o1 22 (by decide)]; exact a22
  refine IEnds.setI (IPR.var c22) (by simp [Expr.cost]) fun σ3 b28 o3 m3 => ?_
  have c10 : σ3.loc 10 = ((2^n : ℕ) : ℤ) := by
    rw [o3 10 (by decide), o2 10 (by decide), o1 10 (by decide)]; exact a10
  refine IEnds.setI (IPR.var c10) (by simp [Expr.cost]) fun σ4 b29 o4 m4 => ?_
  refine IEnds.setI (IPR.const (n := 1) (by omega)) (by simp [Expr.cost]) fun σ5 b30 o5 m5 => ?_
  have chain : ∀ y, y ≠ 24 → y ≠ 27 → y ≠ 28 → y ≠ 29 → y ≠ 30 → σ5.loc y = σ.loc y :=
    fun y h1 h2 h3 h4 h5 => by rw [o5 y h5, o4 y h4, o3 y h3, o2 y h2, o1 y h1]
  have cm : σ5.mem = σ.mem := by rw [m5, m4, m3, m2, m1]
  have l27 : σ5.loc 27 = ((ms i : ℕ) : ℤ) := by rw [o5 27 (by decide), o4 27 (by decide), o3 27 (by decide)]; exact b27
  have l28 : σ5.loc 28 = ((Q : ℕ) : ℤ) := by rw [o5 28 (by decide), o4 28 (by decide)]; exact b28
  have l29 : σ5.loc 29 = ((2^n : ℕ) : ℤ) := by rw [o5 29 (by decide)]; exact b29
  have l2 : σ5.loc 2 = n := by rw [chain 2 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a2
  refine IEnds.thenI (60*n+6) (h2q3s2aSub_iends (n := n) (x := ms i) (y := Q) hS ⟨hms i hi, hQ⟩ hw hn
    l2 l27 l28 l29 b30) (by simp [Expr.cost]) ?_
  rintro σ6 r6 ⟨e30, ef, em, hr6⟩
  subst r6
  have fr : ∀ y, y ≠ 18 → y ≠ 24 → y ≠ 27 → y ≠ 28 → y ≠ 29 → y ≠ 30 → σ6.loc y = σ.loc y :=
    fun y h1 h2 h3 h4 h5 h6 => by rw [ef y h1 h3 h4 h6, chain y h2 h3 h4 h5 h6]
  have g14 : σ6.loc 14 = i := by rw [fr 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h14
  have g2 : σ6.loc 2 = n := by rw [fr 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a2
  have g7 : σ6.loc 7 = catL := by rw [fr 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a7
  have g8 : σ6.loc 8 = N := by rw [fr 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a8
  have g10 : σ6.loc 10 = ((2^n : ℕ) : ℤ) := by rw [fr 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a10
  have g12 : σ6.loc 12 = LL := by rw [fr 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a12
  have g22 : σ6.loc 22 = Q := by rw [fr 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a22
  have g23 : σ6.loc 23 = (idx : ℤ) := by rw [fr 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a23
  have gm : σ6.mem = σ0.mem := by rw [em, cm, am]
  have mk : ∀ (σ'' : State) (idx' : ℕ), σ''.loc 14 = i → σ''.loc 2 = n → σ''.loc 7 = catL →
      σ''.loc 8 = N → σ''.loc 10 = ((2^n : ℕ) : ℤ) → σ''.loc 12 = LL → σ''.loc 22 = Q →
      σ''.loc 23 = (idx' : ℤ) → idx' = (if h2q3s2aFp n Q ms i ∧ idx = N then i else idx) →
      σ''.mem = σ0.mem → (∀ y, y ≠ 23 → σ''.loc y = σ6.loc y) →
      σ''.loc 14 = i ∧ h2q3s2aFindI n catL N LL Q ms σ0 (i+1) σ'' ∧ r = r := by
    intro σ'' idx' q14 q2 q7 q8 q10 q12 q22 q23 qi qm qf
    refine ⟨q14, ⟨q2, q7, q8, q10, q12, q22, ⟨idx', q23, ?_⟩, qm, fun y h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩, rfl⟩
    · rw [qi]; exact h2q3s2aScan_step N _ i idx hi hsc
    · rw [qf y h3, ef y h2 h5 h6 h8, chain y h4 h5 h6 h7 h8]; exact af y h1 h2 h3 h4 h5 h6 h7 h8
  have hf : IPR lim σ6 r (v 30) ((if ∀ b, b < n → (ms i / 2^b) % 2 ≤ (Q / 2^b) % 2 then 1 else 0 : ℤ)) :=
    IPR.var e30
  have hc1 : ICR lim σ6 r (v 30 =' k 1) (h2q3s2aFp n Q ms i) := by
    have := ICR.eq hf (IPR.const (n := 1) (by omega) : IPR lim σ6 r (k 1) ((1 : ℕ) : ℤ))
    refine ⟨this.1, ?_, this.2.2⟩
    rw [this.2.1]
    unfold h2q3s2aFp
    by_cases hh : ∀ b, b < n → (ms i / 2^b) % 2 ≤ (Q / 2^b) % 2 <;> simp [hh]
  refine IEnds.iteL hc1 (fun hp => ?_) (fun hp => ?_) (by simp [Expr.cost])
  · have hc2 : ICR lim σ6 r (v 23 =' v 8) (idx = N) := by
      have := ICR.eq (IPR.var g23 : IPR lim σ6 r (v 23) ((idx : ℕ) : ℤ)) (IPR.var g8 : IPR lim σ6 r (v 8) ((N : ℕ) : ℤ))
      refine ⟨this.1, ?_, this.2.2⟩
      rw [this.2.1]; exact_mod_cast Iff.rfl
    refine IEnds.iteL hc2 (fun he => ?_) (fun he => ?_) (by simp [Expr.cost])
    · refine IEnds.setL (IPR.var (by rw [g14]) : IPR lim σ6 r (v 14) ((i : ℕ) : ℤ)) (by simp [Expr.cost])
        fun σ7 k1 k2 k3 => mk σ7 i ?_ ?_ ?_ ?_ ?_ ?_ ?_ k1 ?_ ?_ k2
      · rw [k2 14 (by decide)]; exact g14
      · rw [k2 2 (by decide)]; exact g2
      · rw [k2 7 (by decide)]; exact g7
      · rw [k2 8 (by decide)]; exact g8
      · rw [k2 10 (by decide)]; exact g10
      · rw [k2 12 (by decide)]; exact g12
      · rw [k2 22 (by decide)]; exact g22
      · rw [if_pos ⟨hp, he⟩]
      · rw [k3, gm]
    · refine IEnds.skip (mk σ6 idx g14 g2 g7 g8 g10 g12 g22 g23 ?_ gm (fun _ _ => rfl))
      rw [if_neg (fun h => he h.2)]
  · refine IEnds.skip (mk σ6 idx g14 g2 g7 g8 g10 g12 g22 g23 ?_ gm (fun _ _ => rfl))
    rw [if_neg (fun h => hp h.1)]

theorem h2q3s2aFindI_upd {n catL N LL Q : ℕ} {ms : ℕ → ℕ} {σ0 σ : State} {i : ℕ}
    (h : h2q3s2aFindI n catL N LL Q ms σ0 i σ) (z : ℤ) :
    h2q3s2aFindI n catL N LL Q ms σ0 i { σ with loc := Function.update σ.loc 14 z } := by
  obtain ⟨a2, a7, a8, a10, a12, a22, ⟨idx, a23, hsc⟩, am, af⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨idx, ?_, hsc⟩, am, fun y h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
  all_goals simp only [Function.update_apply]
  · rw [if_neg (by decide)]; exact a2
  · rw [if_neg (by decide)]; exact a7
  · rw [if_neg (by decide)]; exact a8
  · rw [if_neg (by decide)]; exact a10
  · rw [if_neg (by decide)]; exact a12
  · rw [if_neg (by decide)]; exact a22
  · rw [if_neg (by decide)]; exact a23
  · rw [if_neg h1]; exact af y h1 h2 h3 h4 h5 h6 h7 h8

theorem h2q3s2aFind_loop {σ : State} {r : Set ℤ} {n catL N LL Q : ℕ} {ms : ℕ → ℕ}
    (hS : Std lim) (hw : (((2^(n+1) : ℕ)) : ℤ) ≤ lim.word) (hn : (n : ℤ) ≤ lim.word)
    (hQ : Q < 2^n) (hN : (N : ℤ) ≤ lim.word)
    (hcat : ∀ i, i < N → catL + i*LL < lim.space)
    (hms : ∀ i, i < N → ms i < 2^n)
    (hmem : ∀ i, i < N → σ.mem (catL + i*LL) = ms i)
    (hlive : ∀ i, i < N → ((catL + i*LL : ℕ) : ℤ) ∈ r)
    (a2 : σ.loc 2 = n) (a7 : σ.loc 7 = catL) (a8 : σ.loc 8 = N)
    (a10 : σ.loc 10 = ((2^n : ℕ) : ℤ)) (a12 : σ.loc 12 = LL) (a22 : σ.loc 22 = Q)
    (a23 : σ.loc 23 = N) :
    IEnds lim P d (Stmt.for 14 (v 8) h2q3s2aFindRound) σ r (N*(60*n+68)+6) fun σ' r' =>
      (∃ idx : ℕ, σ'.loc 23 = idx ∧ h2q3s2aFirst N (h2q3s2aFp n Q ms) idx) ∧
      (∀ y, y ≠ 14 → y ≠ 18 → y ≠ 23 → y ≠ 24 → y ≠ 27 → y ≠ 28 → y ≠ 29 → y ≠ 30 →
        σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  refine IEnds.for (i := 14) (hi := v 8)
    (fun i σ' r' => h2q3s2aFindI n catL N LL Q ms σ i σ' ∧ r' = r) N (60*n+60)
    ⟨⟨by simpa using a2, by simpa using a7, by simpa using a8, by simpa using a10,
      by simpa using a12, by simpa using a22, ⟨N, by simpa using a23, h2q3s2aScan_zero _ _⟩, rfl,
      fun y h1 h2 h3 h4 h5 h6 h7 h8 => by simp [Function.update_apply, h1]⟩, rfl⟩ ?_ ?_ ?_ hN
    (le_of_eq (by simp only [Expr.cost]; ring))
  · rintro i σ' r' hi h14 ⟨hI, rfl⟩
    refine (h2q3s2aFind_round hS hw hn hQ hi hcat hms ?_ hlive h14 hI).mono le_rfl
      fun σ'' r'' ⟨e14, h, hr⟩ => ⟨e14, ⟨h2q3s2aFindI_upd h _, hr⟩⟩
    exact hmem
  · rintro σ' r' hc ⟨hI, rfl⟩
    obtain ⟨a2, a7, a8, a10, a12, a22, ⟨idx, a23, hsc⟩, am, af⟩ := hI
    exact ⟨⟨idx, a23, hsc⟩, fun y h1 h2 h3 h4 h5 h6 h7 h8 => af y h1 h2 h3 h4 h5 h6 h7 h8, am, rfl⟩
  · rintro j σ' r' - - ⟨hI, -⟩
    exact ⟨trivial, by simpa [Expr.val] using hI.2.2.1, reads_reg rfl⟩

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a: the shell masks and the no-path fill
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

open Classical

noncomputable section

/-- Invariant of the shell loop after `d` shells. -/
def h2q3s2aShellI (L e z : ℕ) (σ0 : State) (r0 : Set ℤ) (t : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  σ.loc 3 = L ∧ σ.loc 19 = e ∧ σ.loc 24 = z ∧
  (∀ d', d' < t → σ.mem (e+2+d') = σ0.mem (z+(L-d'-1)) - σ0.mem (z+(L-d')) ∧
    ((e+2+d' : ℕ) : ℤ) ∈ r) ∧
  (∀ y, (y < e+2 ∨ e+2+t ≤ y) → σ.mem y = σ0.mem y) ∧ r0 ⊆ r ∧
  (∀ y, y ≠ 17 → σ.loc y = σ0.loc y)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s2aShell_round {σ0 σ : State} {r0 r : Set ℤ} {L e z t : ℕ}
    (hS : Std lim) (ht : t < L) (hze : z + L < e) (hsp : e + 2 + L ≤ lim.space)
    (hv : ∀ k, k ≤ L → 0 ≤ σ0.mem (z+k) ∧ σ0.mem (z+k) ≤ lim.word)
    (hlive : ∀ k, k ≤ L → ((z+k : ℕ) : ℤ) ∈ r0)
    (h17 : σ.loc 17 = t) (hI : h2q3s2aShellI L e z σ0 r0 t σ r) :
    IEnds lim P d h2q3s2aShellRound σ r 40 fun σ' r' =>
      σ'.loc 17 = t ∧ h2q3s2aShellI L e z σ0 r0 (t+1) σ' r' := by
  have h100 := hS.const_le
  obtain ⟨a3, a19, a24, aq, af, ar0, afr⟩ := hI
  have cwS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (Nat.cast_le.mpr hx) hS.space_le
  have hzL : z + L < lim.space := by omega
  have hs1 : IPR lim σ r (v 3 -' v 17) ((L - t : ℕ) : ℤ) :=
    IPR.subN (IPR.var a3) (IPR.var h17) ht.le (cwS _ (by omega))
  have hs2 : IPR lim σ r ((v 3 -' v 17) -' k 1) ((L - t - 1 : ℕ) : ℤ) :=
    IPR.subN hs1 (IPR.const (n := 1) (by omega)) (by omega) (cwS _ (by omega))
  have hl1 : IPR lim σ r (M (v 24 +' ((v 3 -' v 17) -' k 1)))
      (σ0.mem (z + (L - t - 1))) :=
    IPR.load (IPR.addN (IPR.var a24) hs2 (cwS _ (by omega))) (by omega)
      (by rw [af _ (Or.inl (by omega))]) (ar0 (hlive _ (by omega)))
  have hl2 : IPR lim σ r (M (v 24 +' (v 3 -' v 17))) (σ0.mem (z + (L - t))) :=
    IPR.load (IPR.addN (IPR.var a24) hs1 (cwS _ (by omega))) (by omega)
      (by rw [af _ (Or.inl (by omega))]) (ar0 (hlive _ (by omega)))
  have hv1 := hv (L - t - 1) (by omega)
  have hv2 := hv (L - t) (by omega)
  have hval := IPR.sub hl1 hl2 (by rw [abs_le]; constructor <;> linarith [hv1.1, hv1.2, hv2.1, hv2.2])
  have hadr : IPR lim σ r ((v 19 +' k 2) +' v 17) ((e + 2 + t : ℕ) : ℤ) :=
    IPR.addN (IPR.addN (IPR.var a19) (IPR.const (n := 2) (by omega)) (cwS _ (by omega)))
      (IPR.var h17) (cwS _ (by omega))
  unfold h2q3s2aShellRound
  refine IEnds.storeL hadr hval (by omega) (by simp [Expr.cost])
    fun σ' g1 g2 g3 => ⟨by rw [g1]; exact h17, by rw [g1]; exact a3, by rw [g1]; exact a19,
      by rw [g1]; exact a24, fun d' hd' => ?_, fun y hy => ?_, ?_, fun y hy => by rw [g1]; exact afr y hy⟩
  · by_cases hdd : d' = t
    · subst hdd; exact ⟨g2, Set.mem_insert _ _⟩
    · obtain ⟨q1, q2⟩ := aq d' (by omega)
      exact ⟨by rw [g3 _ (by omega)]; exact q1, Set.mem_insert_of_mem _ q2⟩
  · rw [g3 y (by omega)]; exact af y (by omega)
  · exact ar0.trans (Set.subset_insert _ _)

theorem h2q3s2aShell_loop {σ : State} {r : Set ℤ} {L e z : ℕ}
    (hS : Std lim) (hze : z + L < e) (hsp : e + 2 + L ≤ lim.space)
    (hv : ∀ k, k ≤ L → 0 ≤ σ.mem (z+k) ∧ σ.mem (z+k) ≤ lim.word)
    (hlive : ∀ k, k ≤ L → ((z+k : ℕ) : ℤ) ∈ r)
    (a3 : σ.loc 3 = L) (a19 : σ.loc 19 = e) (a24 : σ.loc 24 = z) :
    IEnds lim P d (Stmt.for 17 (v 3) h2q3s2aShellRound) σ r (48*L+6) fun σ' r' =>
      (∀ t, t < L → σ'.mem (e+2+t) = σ.mem (z+(L-t-1)) - σ.mem (z+(L-t)) ∧
        ((e+2+t : ℕ) : ℤ) ∈ r') ∧
      (∀ y, (y < e+2 ∨ e+2+L ≤ y) → σ'.mem y = σ.mem y) ∧ r ⊆ r' ∧
      (∀ y, y ≠ 17 → σ'.loc y = σ.loc y) := by
  have hL : (L : ℤ) ≤ lim.word := le_trans (Nat.cast_le.mpr (by omega)) hS.space_le
  refine IEnds.for (i := 17) (hi := v 3) (fun t σ' r' => h2q3s2aShellI L e z σ r t σ' r') L 40
    ⟨by simpa using a3, by simpa using a19, by simpa using a24, fun d' hd' => absurd hd' (by omega),
      fun y _ => rfl, le_rfl, fun y hy => by simp [Function.update_apply, hy]⟩ ?_ ?_ ?_ hL
    (le_of_eq (by simp only [Expr.cost]; ring))
  · rintro t σ' r' ht h17 hI
    refine (h2q3s2aShell_round hS ht hze hsp hv hlive h17 hI).mono le_rfl
      fun σ'' r'' ⟨e17, h⟩ => ⟨e17, ?_⟩
    obtain ⟨b3, b19, b24, bq, bf, br, bfr⟩ := h
    refine ⟨?_, ?_, ?_, bq, bf, br, ?_⟩
    all_goals simp only [Function.update_apply]
    · rw [if_neg (by decide)]; exact b3
    · rw [if_neg (by decide)]; exact b19
    · rw [if_neg (by decide)]; exact b24
    · intro y hy; rw [if_neg hy]; exact bfr y hy
  · rintro σ' r' - ⟨b3, b19, b24, bq, bf, br, bfr⟩
    exact ⟨bq, bf, br, bfr⟩
  · rintro t σ' r' - - ⟨b3, -⟩
    exact ⟨trivial, by simpa [Expr.val] using b3, reads_reg rfl⟩

/-- The zero fill loop after `t` words. -/
def h2q3s2aFillI (L e : ℕ) (σ0 : State) (r0 : Set ℤ) (t : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  σ.loc 3 = L ∧ σ.loc 19 = e ∧
  (∀ t', t' < t → σ.mem (e+2+t') = 0 ∧ ((e+2+t' : ℕ) : ℤ) ∈ r) ∧
  (∀ y, (y < e+2 ∨ e+2+t ≤ y) → σ.mem y = σ0.mem y) ∧ r0 ⊆ r ∧
  (∀ y, y ≠ 17 → σ.loc y = σ0.loc y)

theorem h2q3s2aFill_loop {σ : State} {r : Set ℤ} {L e : ℕ}
    (hS : Std lim) (hsp : e + 2 + L < lim.space)
    (a3 : σ.loc 3 = L) (a19 : σ.loc 19 = e) :
    IEnds lim P d (Stmt.for 17 (v 3 +' k 1) (.store ((v 19 +' k 2) +' v 17) (k 0))) σ r (24*L+40)
      fun σ' r' =>
      (∀ t, t < L+1 → σ'.mem (e+2+t) = 0 ∧ ((e+2+t : ℕ) : ℤ) ∈ r') ∧
      (∀ y, (y < e+2 ∨ e+2+L+1 ≤ y) → σ'.mem y = σ.mem y) ∧ r ⊆ r' ∧
      (∀ y, y ≠ 17 → σ'.loc y = σ.loc y) := by
  have h100 := hS.const_le
  have cwS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (Nat.cast_le.mpr hx) hS.space_le
  refine IEnds.for (i := 17) (hi := v 3 +' k 1) (fun t σ' r' => h2q3s2aFillI L e σ r t σ' r') (L+1) 12
    ⟨by simpa using a3, by simpa using a19, fun d' hd' => absurd hd' (by omega),
      fun y _ => rfl, le_rfl, fun y hy => by simp [Function.update_apply, hy]⟩ ?_ ?_ ?_
    (by exact_mod_cast cwS (L+1) (by omega)) (by simp [Expr.cost]; omega)
  · rintro t σ' r' ht h17 ⟨b3, b19, bq, bf, br, bfr⟩
    have hadr : IPR lim σ' r' ((v 19 +' k 2) +' v 17) ((e + 2 + t : ℕ) : ℤ) :=
      IPR.addN (IPR.addN (IPR.var b19) (IPR.const (n := 2) (by omega)) (cwS _ (by omega)))
        (IPR.var h17) (cwS _ (by omega))
    refine IEnds.storeL hadr (IPR.const (n := 0) (by omega)) (by omega) (by simp [Expr.cost])
      fun σ'' g1 g2 g3 => ⟨by rw [g1]; exact h17, ?_⟩
    refine ⟨?_, ?_, fun d' hd' => ?_, fun y hy => ?_,
      br.trans (Set.subset_insert _ _), fun y hy => ?_⟩
    · simp only [Function.update_apply]; rw [if_neg (by decide), g1]; exact b3
    · simp only [Function.update_apply]; rw [if_neg (by decide), g1]; exact b19
    · by_cases hdd : d' = t
      · subst hdd; exact ⟨g2, Set.mem_insert _ _⟩
      · obtain ⟨q1, q2⟩ := bq d' (by omega)
        exact ⟨by rw [g3 _ (by omega)]; exact q1, Set.mem_insert_of_mem _ q2⟩
    · rw [g3 y (by omega)]; exact bf y (by omega)
    · simp only [Function.update_apply]; rw [if_neg hy, g1]; exact bfr y hy
  · rintro σ' r' - ⟨b3, b19, bq, bf, br, bfr⟩
    exact ⟨bq, bf, br, bfr⟩
  · rintro t σ' r' - - ⟨b3, -⟩
    have := IPR.addN (IPR.var b3 : IPR lim σ' r' (v 3) (L : ℕ)) (IPR.const (n := 1) (by omega)) (cwS (L+1) (by omega))
    exact ⟨this.1, by simpa using this.2.1, this.2.2⟩

/-- The fill of the entry of a word without a path: `[-1, 0, 0 …]`. -/
theorem h2q3s2aNoPath_iends {σ : State} {r : Set ℤ} {L e : ℕ}
    (hS : Std lim) (hsp : e + 2 + L < lim.space)
    (a3 : σ.loc 3 = L) (a19 : σ.loc 19 = e) :
    IEnds lim P d h2q3s2aNoPath σ r (24*L+80) fun σ' r' =>
      σ'.mem e = -1 ∧ σ'.mem (e+1) = 0 ∧ (∀ t, t < L+1 → σ'.mem (e+2+t) = 0) ∧
      (∀ y, (y < e ∨ e+2+L < y) → σ'.mem y = σ.mem y) ∧ r ⊆ r' ∧
      (∀ y, y < L+3 → ((e+y : ℕ) : ℤ) ∈ r') ∧ (∀ y, y ≠ 17 → σ'.loc y = σ.loc y) := by
  have h100 := hS.const_le
  have cwS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (Nat.cast_le.mpr hx) hS.space_le
  unfold h2q3s2aNoPath
  have hval : IPR lim σ r (k 0 -' k 1) (-1 : ℤ) := by
    have := IPR.sub (IPR.const (n := 0) (by omega) : IPR lim σ r (k 0) ((0:ℕ):ℤ))
      (IPR.const (n := 1) (by omega) : IPR lim σ r (k 1) ((1:ℕ):ℤ)) (by norm_num; omega)
    refine this.eq ?_; norm_num
  refine IEnds.storeI (b := e) (IPR.var a19) hval (by omega) (by simp [Expr.cost])
    fun σ1 g1 g2 g3 => ?_
  have c19 : σ1.loc 19 = e := by rw [g1]; exact a19
  have c3 : σ1.loc 3 = L := by rw [g1]; exact a3
  refine IEnds.storeI (b := e+1) (IPR.addN (IPR.var c19) (IPR.const (n := 1) (by omega)) (cwS _ (by omega)))
    (IPR.const (n := 0) (by omega)) (by omega) (by simp [Expr.cost]) fun σ2 h1 h2 h3 => ?_
  have d19 : σ2.loc 19 = e := by rw [h1]; exact c19
  have d3 : σ2.loc 3 = L := by rw [h1]; exact c3
  refine (h2q3s2aFill_loop hS hsp d3 d19).mono (by simp only [Expr.cost]; omega) ?_
  rintro σ3 r3 ⟨fq, ff, fr, fl⟩
  have m1 : σ3.mem e = -1 := by
    rw [ff e (Or.inl (by omega)), h3 e (by omega), g2]
  have m2 : σ3.mem (e+1) = 0 := by
    rw [ff (e+1) (Or.inl (by omega)), h2]; simp
  refine ⟨m1, m2, fun t ht => (fq t ht).1, fun y hy => ?_, ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rw [ff y (by omega), h3 y (by omega), g3 y (by omega)]
  · exact (Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans fr)
  · rcases Nat.lt_or_ge y 2 with h | h
    · interval_cases y
      · exact fr (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · exact fr (Set.mem_insert _ _)
    · have := (fq (y-2) (by omega)).2
      rwa [show e+2+(y-2) = e+y by omega] at this
  · rw [fl y hy, h1, g1]

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a: the scan of catalog `j` for the truncated history
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

open Classical

noncomputable section

/-- The comparison loop after `t` words. -/
def h2q3s2aCmpI (j pa pb : ℕ) (σ0 : State) (t : ℕ) (σ : State) : Prop :=
  σ.loc 4 = j ∧ σ.loc 31 = pa ∧ σ.loc 32 = pb ∧
  σ.loc 26 = (if ∀ k, k < t → σ0.mem (pa+k) = σ0.mem (pb+k) then 1 else 0) ∧
  σ.mem = σ0.mem ∧ ∀ y, y ≠ 16 → y ≠ 26 → σ.loc y = σ0.loc y

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s2aCmp_round {σ0 σ : State} {r : Set ℤ} {j pa pb t : ℕ}
    (hS : Std lim) (ht : t < j+1) (hpa : pa + j < lim.space) (hpb : pb + j < lim.space)
    (hlive : ∀ k, k ≤ j → ((pa+k : ℕ) : ℤ) ∈ r ∧ ((pb+k : ℕ) : ℤ) ∈ r)
    (h16 : σ.loc 16 = t) (hI : h2q3s2aCmpI j pa pb σ0 t σ) :
    IEnds lim P d h2q3s2aPrefCmp σ r 20 fun σ' r' =>
      σ'.loc 16 = t ∧ h2q3s2aCmpI j pa pb σ0 (t+1)
        { σ' with loc := Function.update σ'.loc 16 ((t : ℤ)+1) } ∧ r' = r := by
  have h100 := hS.const_le
  obtain ⟨a4, a31, a32, a26, am, af⟩ := hI
  have cwS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (Nat.cast_le.mpr hx) hS.space_le
  have hA : IPR lim σ r (M (v 31 +' v 16)) (σ0.mem (pa+t)) :=
    IPR.load (IPR.addN (IPR.var a31) (IPR.var h16) (cwS _ (by omega))) (by omega)
      (by rw [am]) (hlive t (by omega)).1
  have hB : IPR lim σ r (M (v 32 +' v 16)) (σ0.mem (pb+t)) :=
    IPR.load (IPR.addN (IPR.var a32) (IPR.var h16) (cwS _ (by omega))) (by omega)
      (by rw [am]) (hlive t (by omega)).2
  have hc := ICR.eq hA hB
  have post : ∀ σ'' : State, σ''.loc 16 = t → σ''.loc 4 = j → σ''.loc 31 = pa → σ''.loc 32 = pb →
      σ''.loc 26 = (if ∀ k, k < t+1 → σ0.mem (pa+k) = σ0.mem (pb+k) then 1 else 0) →
      σ''.mem = σ0.mem → (∀ y, y ≠ 16 → y ≠ 26 → σ''.loc y = σ0.loc y) →
      σ''.loc 16 = t ∧ h2q3s2aCmpI j pa pb σ0 (t+1)
        { σ'' with loc := Function.update σ''.loc 16 ((t : ℤ)+1) } ∧ r = r := by
    intro σ'' q16 q4 q31 q32 q26 qm qf
    refine ⟨q16, ⟨?_, ?_, ?_, ?_, qm, fun y h1 h2 => ?_⟩, rfl⟩
    all_goals simp only [Function.update_apply]
    · rw [if_neg (by decide)]; exact q4
    · rw [if_neg (by decide)]; exact q31
    · rw [if_neg (by decide)]; exact q32
    · rw [if_neg (by decide)]; exact q26
    · rw [if_neg h1]; exact qf y h1 h2
  unfold h2q3s2aPrefCmp
  refine IEnds.iteL hc (fun he => ?_) (fun he => ?_) (by simp [Expr.cost])
  · refine IEnds.skip (post σ h16 a4 a31 a32 ?_ am af)
    rw [a26]
    have iff : (∀ k, k < t+1 → σ0.mem (pa+k) = σ0.mem (pb+k)) ↔
        (∀ k, k < t → σ0.mem (pa+k) = σ0.mem (pb+k)) :=
      ⟨fun h k hk => h k (by omega), fun h k hk => by
        by_cases hkt : k = t
        · subst hkt; exact he
        · exact h k (by omega)⟩
    simp only [iff]
  · refine IEnds.setL (IPR.const (n := 0) (by omega)) (by simp [Expr.cost])
      fun σ' g1 g2 g3 => post σ' ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [g2 16 (by decide)]; exact h16
    · rw [g2 4 (by decide)]; exact a4
    · rw [g2 31 (by decide)]; exact a31
    · rw [g2 32 (by decide)]; exact a32
    · rw [g1, if_neg (fun h => he (h t (by omega)))]; rfl
    · rw [g3]; exact am
    · intro y h1 h2; rw [g2 y h2]; exact af y h1 h2

theorem h2q3s2aCmp_loop {σ : State} {r : Set ℤ} {j pa pb : ℕ}
    (hS : Std lim) (hpa : pa + j < lim.space) (hpb : pb + j < lim.space)
    (hlive : ∀ k, k ≤ j → ((pa+k : ℕ) : ℤ) ∈ r ∧ ((pb+k : ℕ) : ℤ) ∈ r)
    (a4 : σ.loc 4 = j) (a31 : σ.loc 31 = pa) (a32 : σ.loc 32 = pb) (a26 : σ.loc 26 = 1) :
    IEnds lim P d (Stmt.for 16 (v 4 +' k 1) h2q3s2aPrefCmp) σ r (30*(j+1)+8) fun σ' r' =>
      σ'.loc 26 = (if ∀ k, k < j+1 → σ.mem (pa+k) = σ.mem (pb+k) then 1 else 0) ∧
      (∀ y, y ≠ 16 → y ≠ 26 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have cwS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (Nat.cast_le.mpr hx) hS.space_le
  refine IEnds.for (i := 16) (hi := v 4 +' k 1)
    (fun t σ' r' => h2q3s2aCmpI j pa pb σ t σ' ∧ r' = r) (j+1) 20
    ⟨⟨by simpa using a4, by simpa using a31, by simpa using a32, by simpa using a26, rfl,
      fun y h1 h2 => by simp [Function.update_apply, h1]⟩, rfl⟩ ?_ ?_ ?_
    (by exact_mod_cast cwS (j+1) (by omega)) (le_of_eq (by simp only [Expr.cost]; ring))
  · rintro t σ' r' ht h16 ⟨hI, rfl⟩
    exact (h2q3s2aCmp_round hS ht hpa hpb hlive h16 hI).mono le_rfl
      fun σ'' r'' ⟨e16, h, hr⟩ => ⟨e16, h, hr⟩
  · rintro σ' r' - ⟨⟨b4, b31, b32, b26, bm, bf⟩, rfl⟩
    exact ⟨b26, bf, bm, rfl⟩
  · rintro t σ' r' - - ⟨⟨b4, -⟩, -⟩
    have := IPR.addN (IPR.var b4 : IPR lim σ' r' (v 4) (j : ℕ)) (IPR.const (n := 1) (by omega)) (cwS (j+1) (by omega))
    exact ⟨this.1, by simpa using this.2.1, this.2.2⟩

/-- The predicate: the entry `jj` of catalog `j` agrees with the truncated words at `zo`. -/
def h2q3s2aPp (mem : ℕ → ℤ) (catJ LL j zo : ℕ) (jj : ℕ) : Prop :=
  ∀ k, k < j+1 → mem (catJ + jj*LL + k) = mem (zo + k)

/-- Invariant of the prefix scan after `jj` entries. -/
def h2q3s2aPrefI (L j catJ LL N z : ℕ) (σ0 : State) (jj : ℕ) (σ : State) : Prop :=
  σ.loc 3 = L ∧ σ.loc 4 = j ∧ σ.loc 5 = catJ ∧ σ.loc 6 = N ∧ σ.loc 12 = LL ∧ σ.loc 24 = z ∧
  (∃ idx : ℕ, σ.loc 25 = idx ∧
    h2q3s2aScan N (h2q3s2aPp σ0.mem catJ LL j (z + (L-j))) jj idx) ∧
  σ.mem = σ0.mem ∧ ∀ y, y ≠ 15 → y ≠ 16 → y ≠ 25 → y ≠ 26 → y ≠ 31 → y ≠ 32 → σ.loc y = σ0.loc y

theorem h2q3s2aPref_round {σ0 σ : State} {r : Set ℤ} {L j catJ LL N z jj : ℕ}
    (hS : Std lim) (hjL : j ≤ L) (hjj : jj < N)
    (hpa : ∀ i, i < N → catJ + i*LL + j < lim.space) (hpb : z + (L-j) + j < lim.space)
    (hlive : ∀ i, i < N → ∀ k, k ≤ j →
      ((catJ + i*LL + k : ℕ) : ℤ) ∈ r ∧ ((z + (L-j) + k : ℕ) : ℤ) ∈ r)
    (h15 : σ.loc 15 = jj) (hI : h2q3s2aPrefI L j catJ LL N z σ0 jj σ) :
    IEnds lim P d h2q3s2aPrefRound σ r (30*L+80) fun σ' r' =>
      σ'.loc 15 = jj ∧ h2q3s2aPrefI L j catJ LL N z σ0 (jj+1) σ' ∧ r' = r := by
  have h100 := hS.const_le
  obtain ⟨a3, a4, a5, a6, a12, a24, ⟨idx, a25, hsc⟩, am, af⟩ := hI
  have cwS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (Nat.cast_le.mpr hx) hS.space_le
  have hpaj := hpa jj hjj
  unfold h2q3s2aPrefRound
  refine IEnds.setI (IPR.const (n := 1) (by omega)) (by simp [Expr.cost]) fun σ1 b26 o1 m1 => ?_
  have hmul : IPR lim σ1 r (v 15 *' v 12) ((jj*LL : ℕ) : ℤ) :=
    IPR.mulN (IPR.var (by rw [o1 15 (by decide)]; exact h15)) (IPR.var (by rw [o1 12 (by decide)]; exact a12))
      (cwS _ (by omega))
  refine IEnds.setI (IPR.addN (IPR.var (by rw [o1 5 (by decide)]; exact a5)) hmul
    (cwS _ (by omega))) (by simp [Expr.cost]) fun σ2 b31 o2 m2 => ?_
  have c3 : σ2.loc 3 = L := by rw [o2 3 (by decide), o1 3 (by decide)]; exact a3
  have c4 : σ2.loc 4 = j := by rw [o2 4 (by decide), o1 4 (by decide)]; exact a4
  have c24 : σ2.loc 24 = z := by rw [o2 24 (by decide), o1 24 (by decide)]; exact a24
  have hsub : IPR lim σ2 r (v 3 -' v 4) ((L - j : ℕ) : ℤ) :=
    IPR.subN (IPR.var c3) (IPR.var c4) hjL (cwS _ (by omega))
  refine IEnds.setI (IPR.addN (IPR.var c24) hsub (cwS _ (by omega))) (by simp [Expr.cost])
    fun σ3 b32 o3 m3 => ?_
  have c26 : σ3.loc 26 = 1 := by rw [o3 26 (by decide), o2 26 (by decide)]; exact b26
  have c31 : σ3.loc 31 = ((catJ + jj*LL : ℕ) : ℤ) := by rw [o3 31 (by decide)]; exact b31
  have c4' : σ3.loc 4 = j := by rw [o3 4 (by decide)]; exact c4
  have cm : σ3.mem = σ.mem := by rw [m3, m2, m1]
  refine IEnds.thenI (30*(j+1)+8) (h2q3s2aCmp_loop (j := j) (pa := catJ + jj*LL) (pb := z + (L-j))
    hS (hpa jj hjj) hpb (hlive jj hjj) c4' c31 b32 c26) (by simp only [Expr.cost]; omega) ?_
  rintro σ4 r4 ⟨e26, ef, em, hr4⟩
  subst r4
  have fr : ∀ y, y ≠ 16 → y ≠ 26 → y ≠ 31 → y ≠ 32 → σ4.loc y = σ.loc y :=
    fun y h1 h2 h3 h4 => by rw [ef y h1 h2, o3 y h4, o2 y h3, o1 y h2]
  have gm : σ4.mem = σ0.mem := by rw [em, cm, am]
  have hpp : (∀ k, k < j+1 → σ3.mem (catJ + jj*LL + k) = σ3.mem (z + (L-j) + k)) ↔
      h2q3s2aPp σ0.mem catJ LL j (z + (L-j)) jj := by
    rw [cm, am]; rfl
  have g15 : σ4.loc 15 = jj := by rw [fr 15 (by decide) (by decide) (by decide) (by decide)]; exact h15
  have g3 : σ4.loc 3 = L := by rw [fr 3 (by decide) (by decide) (by decide) (by decide)]; exact a3
  have g4 : σ4.loc 4 = j := by rw [fr 4 (by decide) (by decide) (by decide) (by decide)]; exact a4
  have g5 : σ4.loc 5 = catJ := by rw [fr 5 (by decide) (by decide) (by decide) (by decide)]; exact a5
  have g6 : σ4.loc 6 = N := by rw [fr 6 (by decide) (by decide) (by decide) (by decide)]; exact a6
  have g12 : σ4.loc 12 = LL := by rw [fr 12 (by decide) (by decide) (by decide) (by decide)]; exact a12
  have g24 : σ4.loc 24 = z := by rw [fr 24 (by decide) (by decide) (by decide) (by decide)]; exact a24
  have g25 : σ4.loc 25 = (idx : ℤ) := by rw [fr 25 (by decide) (by decide) (by decide) (by decide)]; exact a25
  have mk : ∀ (σ'' : State) (idx' : ℕ), σ''.loc 15 = jj → σ''.loc 3 = L → σ''.loc 4 = j →
      σ''.loc 5 = catJ → σ''.loc 6 = N → σ''.loc 12 = LL → σ''.loc 24 = z →
      σ''.loc 25 = (idx' : ℤ) →
      idx' = (if h2q3s2aPp σ0.mem catJ LL j (z + (L-j)) jj ∧ idx = N then jj else idx) →
      σ''.mem = σ0.mem → (∀ y, y ≠ 25 → σ''.loc y = σ4.loc y) →
      σ''.loc 15 = jj ∧ h2q3s2aPrefI L j catJ LL N z σ0 (jj+1) σ'' ∧ r = r := by
    intro σ'' idx' q15 q3 q4 q5 q6 q12 q24 q25 qi qm qf
    refine ⟨q15, ⟨q3, q4, q5, q6, q12, q24, ⟨idx', q25, ?_⟩, qm, fun y h1 h2 h3 h4 h5 h6 => ?_⟩, rfl⟩
    · rw [qi]; exact h2q3s2aScan_step N _ jj idx hjj hsc
    · rw [qf y h3, fr y h2 h4 h5 h6]; exact af y h1 h2 h3 h4 h5 h6
  have hf : IPR lim σ4 r (v 26) (if ∀ k, k < j+1 → σ3.mem (catJ + jj*LL + k) = σ3.mem (z + (L-j) + k) then 1 else 0 : ℤ) :=
    IPR.var e26
  have hc1 : ICR lim σ4 r (v 26 =' k 1) (h2q3s2aPp σ0.mem catJ LL j (z + (L-j)) jj) := by
    have := ICR.eq hf (IPR.const (n := 1) (by omega) : IPR lim σ4 r (k 1) ((1 : ℕ) : ℤ))
    refine ⟨this.1, ?_, this.2.2⟩
    rw [this.2.1, ← hpp]
    by_cases hh : ∀ k, k < j+1 → σ3.mem (catJ + jj*LL + k) = σ3.mem (z + (L-j) + k) <;> simp [hh]
  refine IEnds.iteL hc1 (fun hp => ?_) (fun hp => ?_) (by simp [Expr.cost] <;> omega)
  · have hc2 : ICR lim σ4 r (v 25 =' v 6) (idx = N) := by
      have := ICR.eq (IPR.var g25 : IPR lim σ4 r (v 25) ((idx : ℕ) : ℤ)) (IPR.var g6 : IPR lim σ4 r (v 6) ((N : ℕ) : ℤ))
      refine ⟨this.1, ?_, this.2.2⟩
      rw [this.2.1]; exact_mod_cast Iff.rfl
    refine IEnds.iteL hc2 (fun he => ?_) (fun he => ?_) (by simp [Expr.cost] <;> omega)
    · refine IEnds.setL (IPR.var g15 : IPR lim σ4 r (v 15) ((jj : ℕ) : ℤ)) (by simp [Expr.cost] <;> omega)
        fun σ7 k1 k2 k3 => mk σ7 jj ?_ ?_ ?_ ?_ ?_ ?_ ?_ k1 ?_ ?_ k2
      · rw [k2 15 (by decide)]; exact g15
      · rw [k2 3 (by decide)]; exact g3
      · rw [k2 4 (by decide)]; exact g4
      · rw [k2 5 (by decide)]; exact g5
      · rw [k2 6 (by decide)]; exact g6
      · rw [k2 12 (by decide)]; exact g12
      · rw [k2 24 (by decide)]; exact g24
      · rw [if_pos ⟨hp, he⟩]
      · rw [k3, gm]
    · refine IEnds.skip (mk σ4 idx g15 g3 g4 g5 g6 g12 g24 g25 ?_ gm (fun _ _ => rfl))
      rw [if_neg (fun h => he h.2)]
  · refine IEnds.skip (mk σ4 idx g15 g3 g4 g5 g6 g12 g24 g25 ?_ gm (fun _ _ => rfl))
    rw [if_neg (fun h => hp h.1)]

theorem h2q3s2aPrefI_upd {L j catJ LL N z : ℕ} {σ0 σ : State} {jj : ℕ}
    (h : h2q3s2aPrefI L j catJ LL N z σ0 jj σ) (x : ℤ) :
    h2q3s2aPrefI L j catJ LL N z σ0 jj { σ with loc := Function.update σ.loc 15 x } := by
  obtain ⟨a3, a4, a5, a6, a12, a24, ⟨idx, a25, hsc⟩, am, af⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨idx, ?_, hsc⟩, am, fun y h1 h2 h3 h4 h5 h6 => ?_⟩
  all_goals simp only [Function.update_apply]
  · rw [if_neg (by decide)]; exact a3
  · rw [if_neg (by decide)]; exact a4
  · rw [if_neg (by decide)]; exact a5
  · rw [if_neg (by decide)]; exact a6
  · rw [if_neg (by decide)]; exact a12
  · rw [if_neg (by decide)]; exact a24
  · rw [if_neg (by decide)]; exact a25
  · rw [if_neg h1]; exact af y h1 h2 h3 h4 h5 h6

theorem h2q3s2aPref_loop {σ : State} {r : Set ℤ} {L j catJ LL N z : ℕ}
    (hS : Std lim) (hjL : j ≤ L) (hN : (N : ℤ) ≤ lim.word)
    (hpa : ∀ i, i < N → catJ + i*LL + j < lim.space) (hpb : z + (L-j) + j < lim.space)
    (hlive : ∀ i, i < N → ∀ k, k ≤ j →
      ((catJ + i*LL + k : ℕ) : ℤ) ∈ r ∧ ((z + (L-j) + k : ℕ) : ℤ) ∈ r)
    (a3 : σ.loc 3 = L) (a4 : σ.loc 4 = j) (a5 : σ.loc 5 = catJ) (a6 : σ.loc 6 = N)
    (a12 : σ.loc 12 = LL) (a24 : σ.loc 24 = z) (a25 : σ.loc 25 = N) :
    IEnds lim P d (Stmt.for 15 (v 6) h2q3s2aPrefRound) σ r (N*(30*L+88)+6) fun σ' r' =>
      (∃ idx : ℕ, σ'.loc 25 = idx ∧
        h2q3s2aFirst N (h2q3s2aPp σ.mem catJ LL j (z + (L-j))) idx) ∧
      σ'.mem = σ.mem ∧ r' = r ∧
      (∀ y, y ≠ 15 → y ≠ 16 → y ≠ 25 → y ≠ 26 → y ≠ 31 → y ≠ 32 → σ'.loc y = σ.loc y) := by
  refine IEnds.for (i := 15) (hi := v 6)
    (fun jj σ' r' => h2q3s2aPrefI L j catJ LL N z σ jj σ' ∧ r' = r) N (30*L+80)
    ⟨⟨by simpa using a3, by simpa using a4, by simpa using a5, by simpa using a6,
      by simpa using a12, by simpa using a24, ⟨N, by simpa using a25, h2q3s2aScan_zero _ _⟩, rfl,
      fun y h1 h2 h3 h4 h5 h6 => by simp [Function.update_apply, h1]⟩, rfl⟩ ?_ ?_ ?_ hN
    (le_of_eq (by simp only [Expr.cost]; ring))
  · rintro jj σ' r' hjj h15 ⟨hI, rfl⟩
    exact (h2q3s2aPref_round hS hjL hjj hpa hpb hlive h15 hI).mono le_rfl
      fun σ'' r'' ⟨e15, h, hr⟩ => ⟨e15, ⟨h2q3s2aPrefI_upd h _, hr⟩⟩
  · rintro σ' r' - ⟨⟨a3, a4, a5, a6, a12, a24, ⟨idx, a25, hsc⟩, am, af⟩, rfl⟩
    exact ⟨⟨idx, a25, hsc⟩, am, rfl, af⟩
  · rintro t σ' r' - - ⟨hI, -⟩
    exact ⟨trivial, by simpa [Expr.val] using hI.2.2.2.1, reads_reg rfl⟩

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a: the entry of a word with a path (numeric level)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

open Classical

noncomputable section

theorem h2q3s2aFirst_congr {N : ℕ} {p p' : ℕ → Prop} (h : ∀ i, i < N → (p i ↔ p' i)) {idx : ℕ}
    (hf : h2q3s2aFirst N p idx) : h2q3s2aFirst N p' idx := by
  rcases hf with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, fun i hi hp => h2 i hi ((h i hi).2 hp)⟩
  · exact Or.inr ⟨h1, (h idx h1).1 h2, fun i hi hp => h3 i hi ((h i (by omega)).2 hp)⟩

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The postcondition of the entry of a word with a path. -/
def h2q3s2aHasPost (lim : Limits) (L j catJ LL NJ z e q : ℕ) (σ : State) (r : Set ℤ)
    (σ' : State) (r' : Set ℤ) : Prop :=
  (∃ pj : ℕ, h2q3s2aFirst NJ (h2q3s2aPp σ.mem catJ LL j (z+(L-j))) pj ∧
    σ'.mem e = (if pj = NJ then -1 else (pj : ℤ))) ∧
  σ'.mem (e+1) = 1 ∧ (∀ t, t < L → σ'.mem (e+2+t) = σ.mem (z+(L-t-1)) - σ.mem (z+(L-t))) ∧
  σ'.mem (e+2+L) = (q : ℤ) - σ.mem z ∧ (∀ y, (y < e ∨ e+L+3 ≤ y) → σ'.mem y = σ.mem y) ∧
  r ⊆ r' ∧ (∀ y, y < L+3 → ((e+y : ℕ) : ℤ) ∈ r') ∧
  (∀ y, y ≠ 15 → y ≠ 16 → y ≠ 17 → y ≠ 24 → y ≠ 25 → y ≠ 26 → y ≠ 31 → y ≠ 32 →
    σ'.loc y = σ.loc y)

theorem h2q3s2aHas_iends {σ : State} {r : Set ℤ} {L j catJ catL LL NJ idx z e q : ℕ}
    (hS : Std lim) (hjL : j ≤ L) (hNJ : (NJ : ℤ) ≤ lim.word)
    (hz : z = catL + idx*LL) (hze : z + L < e) (hsp : e + 2 + L < lim.space)
    (hpa : ∀ i, i < NJ → catJ + i*LL + j < lim.space)
    (hpe : ∀ i, i < NJ → catJ + i*LL + j < e)
    (hv : ∀ k, k ≤ L → 0 ≤ σ.mem (z+k) ∧ σ.mem (z+k) ≤ lim.word)
    (hq : (q : ℤ) ≤ lim.word)
    (hlive : ∀ k, k ≤ L → ((z+k : ℕ) : ℤ) ∈ r)
    (hlivej : ∀ i, i < NJ → ∀ k, k ≤ j → ((catJ + i*LL + k : ℕ) : ℤ) ∈ r)
    (hzs : z + L < lim.space) (hidx : idx*LL ≤ z)
    (a3 : σ.loc 3 = L) (a4 : σ.loc 4 = j) (a5 : σ.loc 5 = catJ) (a6 : σ.loc 6 = NJ)
    (a7 : σ.loc 7 = catL) (a12 : σ.loc 12 = LL) (a19 : σ.loc 19 = e) (a22 : σ.loc 22 = q)
    (a23 : σ.loc 23 = idx) :
    IEnds lim P d h2q3s2aHasPath σ r (NJ*(30*L+88) + 48*L + 100)
      (h2q3s2aHasPost lim L j catJ LL NJ z e q σ r) := by
  have h100 := hS.const_le
  have cwS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (Nat.cast_le.mpr hx) hS.space_le
  have hidx' : idx*LL ≤ z := by omega
  have hmul : IPR lim σ r (v 23 *' v 12) ((idx*LL : ℕ) : ℤ) :=
    IPR.mulN (IPR.var a23) (IPR.var a12) (cwS _ (by omega))
  unfold h2q3s2aHasPath
  -- z
  have hzI : IPR lim σ r (v 7 +' (v 23 *' v 12)) ((z : ℕ) : ℤ) := by
    rw [hz]; exact IPR.addN (IPR.var a7) hmul (cwS _ (by omega))
  refine IEnds.setI hzI (by simp [Expr.cost])
    fun σ1 b24 o1 m1 => ?_
  have c19 : σ1.loc 19 = e := by rw [o1 19 (by decide)]; exact a19
  -- the flag
  refine IEnds.storeI (b := e+1) (IPR.addN (IPR.var c19) (IPR.const (n := 1) (by omega)) (cwS _ (by omega)))
    (IPR.const (n := 1) (by omega)) (by omega) (by simp [Expr.cost]) fun σ2 g1 g2 g3 => ?_
  have hm2 : ∀ y, y ≠ e+1 → σ2.mem y = σ.mem y := fun y hy => by rw [g3 y hy, m1]
  have d3 : σ2.loc 3 = L := by rw [g1, o1 3 (by decide)]; exact a3
  have d19 : σ2.loc 19 = e := by rw [g1]; exact c19
  have d24 : σ2.loc 24 = z := by rw [g1]; exact b24
  -- the shells
  refine IEnds.thenI (48*L+6) (h2q3s2aShell_loop (r := insert ((e+1 : ℕ) : ℤ) r) (σ := σ2) (L := L) (e := e) (z := z) hS hze (by omega)
    (fun k hk => by rw [hm2 _ (by omega)]; exact hv k hk)
    (fun k hk => Set.mem_insert_of_mem _ (hlive k hk)) d3 d19 d24) (by simp only [Expr.cost]; omega) ?_
  rintro σ3 r3 ⟨sq, sf, sr, sfr⟩
  have e3 : σ3.loc 3 = L := by rw [sfr 3 (by decide)]; exact d3
  have e19 : σ3.loc 19 = e := by rw [sfr 19 (by decide)]; exact d19
  have e24 : σ3.loc 24 = z := by rw [sfr 24 (by decide)]; exact d24
  have e22 : σ3.loc 22 = q := by rw [sfr 22 (by decide), g1, o1 22 (by decide)]; exact a22
  have hzm : σ3.mem z = σ.mem z := by rw [sf z (Or.inl (by omega)), hm2 z (by omega)]
  have hzr : ((z : ℕ) : ℤ) ∈ r3 := sr (Set.mem_insert_of_mem _ (hlive 0 (by omega)))
  have hvz : 0 ≤ σ.mem z ∧ σ.mem z ≤ lim.word := by simpa using hv 0 (by omega)
  have hval : IPR lim σ3 r3 (v 22 -' M (v 24)) (((q : ℕ) : ℤ) - σ.mem z) := by
    refine IPR.sub (IPR.var e22) (IPR.load (IPR.var e24) (by omega) hzm (by simpa using hzr)) ?_
    rw [abs_le]
    have := hq
    constructor <;> linarith [hvz.1, hvz.2]
  have hadr : IPR lim σ3 r3 ((v 19 +' k 2) +' v 3) ((e + 2 + L : ℕ) : ℤ) :=
    IPR.addN (IPR.addN (IPR.var e19) (IPR.const (n := 2) (by omega)) (cwS _ (by omega)))
      (IPR.var e3) (cwS _ (by omega))
  refine IEnds.storeI (b := e+2+L) hadr hval (by omega) (by simp only [Expr.cost]; omega)
    fun σ4 h1 h2 h3 => ?_
  have f19 : σ4.loc 19 = e := by rw [h1]; exact e19
  have f6 : σ4.loc 6 = NJ := by rw [h1, sfr 6 (by decide), g1, o1 6 (by decide)]; exact a6
  refine IEnds.setI (IPR.var f6) (by simp [Expr.cost] <;> omega) fun σ5 i1 i2 i3 => ?_
  have ch5 : ∀ y, y ≠ 17 → y ≠ 24 → y ≠ 25 → σ5.loc y = σ.loc y := fun y h17 h24 h25 => by
    rw [i2 y h25, h1, sfr y h17, g1, o1 y h24]
  have k3 : σ5.loc 3 = L := by rw [ch5 3 (by decide) (by decide) (by decide)]; exact a3
  have k4 : σ5.loc 4 = j := by rw [ch5 4 (by decide) (by decide) (by decide)]; exact a4
  have k5 : σ5.loc 5 = catJ := by rw [ch5 5 (by decide) (by decide) (by decide)]; exact a5
  have k6 : σ5.loc 6 = NJ := by rw [ch5 6 (by decide) (by decide) (by decide)]; exact a6
  have k12 : σ5.loc 12 = LL := by rw [ch5 12 (by decide) (by decide) (by decide)]; exact a12
  have k24 : σ5.loc 24 = z := by rw [i2 24 (by decide), h1, sfr 24 (by decide)]; exact d24
  have k19 : σ5.loc 19 = e := by rw [ch5 19 (by decide) (by decide) (by decide)]; exact a19
  have k25 : σ5.loc 25 = NJ := i1
  have hr34 : r3 ⊆ insert ((e+2+L : ℕ) : ℤ) r3 := Set.subset_insert _ _
  have hrr : r ⊆ insert ((e+2+L : ℕ) : ℤ) r3 := fun x hx =>
    Set.mem_insert_of_mem _ (sr (Set.mem_insert_of_mem _ hx))
  refine IEnds.thenI (NJ*(30*L+88)+6) (h2q3s2aPref_loop (r := insert ((e+2+L : ℕ) : ℤ) r3)
    (σ := σ5) (L := L) (j := j) (catJ := catJ) (LL := LL) (N := NJ) (z := z) hS hjL hNJ hpa (by omega)
    (fun i hi k hk => ⟨hrr (hlivej i hi k hk), hrr (by
      have := hlive (L-j+k) (by omega)
      rwa [← add_assoc] at this)⟩)
    k3 k4 k5 k6 k12 k24 k25) (by simp only [Expr.cost]; omega) ?_
  rintro σ6 r6 ⟨⟨pj, h25, hpj⟩, em6, hr6, fr6⟩
  subst r6
  have hmσ5 : ∀ y, y < e → σ5.mem y = σ.mem y := fun y hy => by
    rw [i3, h3 y (by omega), sf y (Or.inl (by omega)), hm2 y (by omega)]
  have hpj' : h2q3s2aFirst NJ (h2q3s2aPp σ.mem catJ LL j (z+(L-j))) pj := by
    refine h2q3s2aFirst_congr (fun i hi => ?_) hpj
    unfold h2q3s2aPp
    have hh := hpe i hi
    constructor
    · intro h k hk
      have := h k hk
      rw [hmσ5 _ (by omega), hmσ5 _ (by omega)] at this; exact this
    · intro h k hk
      rw [hmσ5 _ (by omega), hmσ5 _ (by omega)]; exact h k hk
  have fin : ∀ (σ7 : State) (r7 : Set ℤ), σ7.mem e = (if pj = NJ then -1 else (pj : ℤ)) →
      (∀ y, y ≠ e → σ7.mem y = σ6.mem y) → r7 = insert ((e : ℕ) : ℤ) (insert ((e+2+L : ℕ) : ℤ) r3) →
      (∀ y, σ7.loc y = σ6.loc y) →
      h2q3s2aHasPost lim L j catJ LL NJ z e q σ r σ7 r7 := by
    intro σ7 r7 m7 m7o hr7 l7
    have mo : ∀ y, y ≠ e → σ7.mem y = σ4.mem y := fun y hy => by rw [m7o y hy, em6, i3]
    refine ⟨⟨pj, hpj', m7⟩, ?_, fun t ht => ?_, ?_, fun y hy => ?_, ?_, fun y hy => ?_, fun y h15 h16 h17 h24 h25 h26 h31 h32 => ?_⟩
    · rw [mo _ (by omega), h3 _ (by omega), sf _ (Or.inl (by omega)), g2]; simp
    · rw [mo _ (by omega), h3 _ (by omega), (sq t ht).1, hm2 _ (by omega), hm2 _ (by omega)]
    · rw [mo _ (by omega), h2]
    · rw [mo _ (by omega), h3 _ (by omega), sf _ (by omega), hm2 _ (by omega)]
    · rw [hr7]; exact fun x hx => Set.mem_insert_of_mem _ (hrr hx)
    · rw [hr7]
      rcases Nat.lt_or_ge y 2 with hy2 | hy2
      · interval_cases y
        · simp
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (sr (Set.mem_insert _ _)))
      · by_cases hyL : y = L+2
        · subst hyL; rw [show e + (L+2) = e+2+L by omega]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · have := (sq (y-2) (by omega)).2
          rw [show e+2+(y-2) = e+y by omega] at this
          exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ this)
    · rw [l7, fr6 y h15 h16 h25 h26 h31 h32, ch5 y h17 h24 h25]
  have h25' : σ6.loc 25 = pj := h25
  have h6' : σ6.loc 6 = NJ := by rw [fr6 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact k6
  have h19' : σ6.loc 19 = e := by rw [fr6 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact k19
  have hc : ICR lim σ6 (insert ((e+2+L : ℕ) : ℤ) r3) (v 25 =' v 6) (pj = NJ) := by
    have := ICR.eq (IPR.var h25' : IPR lim σ6 (insert ((e+2+L : ℕ) : ℤ) r3) (v 25) ((pj : ℕ) : ℤ)) (IPR.var h6' : IPR lim σ6 (insert ((e+2+L : ℕ) : ℤ) r3) (v 6) ((NJ : ℕ) : ℤ))
    refine ⟨this.1, ?_, this.2.2⟩
    rw [this.2.1]; exact_mod_cast Iff.rfl
  have hs6 : e < lim.space := by omega
  refine IEnds.iteL hc (fun hh => ?_) (fun hh => ?_) (by simp [Expr.cost] <;> omega)
  · refine IEnds.storeL (b := e) (IPR.var h19') (z := -1) ?_ hs6 (by simp [Expr.cost] <;> omega)
      fun σ7 g1' g2' g3' => fin σ7 _ ?_ ?_ rfl ?_
    · have := IPR.sub (IPR.const (n := 0) (by omega) : IPR lim σ6 (insert ((e+2+L : ℕ) : ℤ) r3) (k 0) ((0:ℕ):ℤ))
        (IPR.const (n := 1) (by omega) : IPR lim σ6 (insert ((e+2+L : ℕ) : ℤ) r3) (k 1) ((1:ℕ):ℤ)) (by norm_num; omega)
      exact this.eq (by norm_num)
    · rw [g2', if_pos hh]
    · intro y hy; exact g3' y hy
    · intro y; rw [g1']
  · refine IEnds.storeL (b := e) (IPR.var h19') (z := (pj : ℤ)) (IPR.var h25') hs6
      (by simp [Expr.cost] <;> omega) fun σ7 g1' g2' g3' => fin σ7 _ ?_ ?_ rfl ?_
    · rw [g2', if_neg hh]
    · intro y hy; exact g3' y hy
    · intro y; rw [g1']


end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a: the semantics of the entry of a word
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

open Classical

noncomputable section

theorem h2q3s2a_hw_bound {n : ℕ} (L : ℕ) (h : Hist n) (k : ℕ) :
    0 ≤ h2q3s2aHw L h k ∧ h2q3s2aHw L h k < 2^n := by
  unfold h2q3s2aHw h2Q3HistWords
  rw [List.getD_eq_getElem?_getD]
  rcases k with _ | k
  · simp only [List.getElem?_cons_zero, Option.getD_some]
    exact ⟨by positivity, by exact_mod_cast h2q3s2a_mask_lt _⟩
  · simp only [List.getElem?_cons_succ, List.getElem?_map]
    by_cases hk : k < (List.range (L+1)).length
    · rw [List.getElem?_eq_getElem hk]
      simp only [Option.map_some, Option.getD_some]
      exact ⟨by positivity, by exact_mod_cast h2q3s2a_mask_lt _⟩
    · rw [List.getElem?_eq_none (by omega)]
      simp only [Option.map_none, Option.getD_none]
      exact ⟨le_rfl, by positivity⟩

theorem h2q3s2a_code_surj : ∀ (n c : ℕ), c < 5^n → ∃ q : Word n, h2Q3WordCode q = c
  | 0, c, hc => ⟨Fin.elim0, by simp at hc; simp [h2Q3WordCode, hc]⟩
  | n+1, c, hc => by
    have hc' : c/5 < 5^n := by rw [pow_succ] at hc; omega
    obtain ⟨w, hw⟩ := h2q3s2a_code_surj n (c/5) hc'
    have hl : ∃ l : Ltr, h2QLetter l = c % 5 := by
      have : c % 5 < 5 := Nat.mod_lt _ (by norm_num)
      interval_cases hh : c % 5
      · exact ⟨none, rfl⟩
      · exact ⟨some (false, false), rfl⟩
      · exact ⟨some (true, false), rfl⟩
      · exact ⟨some (false, true), rfl⟩
      · exact ⟨some (true, true), rfl⟩
    obtain ⟨l, hl⟩ := hl
    refine ⟨Fin.cons l w, ?_⟩
    rw [h2Q3S_code_cons, hw, hl]; omega

theorem h2q3s2a_seg_words {mem : ℕ → ℤ} {e L : ℕ} {a b : ℤ} {f : Fin (L+1) → ℤ}
    (h0 : mem e = a) (h1 : mem (e+1) = b) (h2 : ∀ t : Fin (L+1), mem (e+2+t.val) = f t) :
    Seg mem e (a :: b :: List.ofFn f) := by
  intro i hi
  rcases i with _ | _ | i
  · simpa using h0
  · simpa using h1
  · simp only [List.length_cons, List.length_ofFn] at hi
    have := h2 ⟨i, by omega⟩
    simp only [List.getElem_cons_succ, List.getElem_ofFn]
    rw [← this]; congr 1; simp; omega

theorem h2q3s2a_histLevel_top {n : ℕ} (L : ℕ) (p : Hist n) : histLevel L p L = p.1 := by
  simp [histLevel]

theorem h2q3s2a_fp_iff {n : ℕ} (s t : Finset (Fin n)) :
    (∀ b, b < n → (h2Q3Mask s / 2^b) % 2 ≤ (h2Q3Mask t / 2^b) % 2) ↔ s ⊆ t :=
  (h2q3s2a_subset_iff s t).symm

/-- The catalog words at `catL`, `catJ`, readable and live. -/
def h2q3s2aCatD (U : UnitSpec) (A : UnitAct U) (catL catJ top : ℕ) (mem : ℕ → ℤ) (r : Set ℤ) : Prop :=
  (∀ i (hi : i < (U.catalog U.L).length), ∀ k, k < U.L+2 →
    mem (catL + i*(U.L+2) + k) = h2q3s2aHw U.L (U.catalog U.L)[i] k ∧
    ((catL + i*(U.L+2) + k : ℕ) : ℤ) ∈ r) ∧
  (∀ i (hi : i < (U.catalog A.j).length), ∀ k, k < U.L+2 →
    mem (catJ + i*(U.L+2) + k) = h2q3s2aHw U.L (U.catalog A.j)[i] k ∧
    ((catJ + i*(U.L+2) + k : ℕ) : ℤ) ∈ r) ∧
  catL + (U.L+2)*(U.catalog U.L).length ≤ top ∧ catJ + (U.L+2)*(U.catalog A.j).length ≤ top

theorem h2q3s2a_cell_lt {LL N i k c top : ℕ} (hi : i < N) (hk : k < LL) (h : c + LL*N ≤ top) :
    c + i*LL + k < top := by
  have : (i+1)*LL ≤ N*LL := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at this
  rw [Nat.mul_comm LL N] at h
  omega

theorem h2q3s2aCatD_mono {U : UnitSpec} {A : UnitAct U} {catL catJ top : ℕ} {mem mem' : ℕ → ℤ}
    {r r' : Set ℤ} (h : h2q3s2aCatD U A catL catJ top mem r) (hm : ∀ y, y < top → mem' y = mem y)
    (hr : r ⊆ r') : h2q3s2aCatD U A catL catJ top mem' r' := by
  obtain ⟨hL, hJ, tL, tJ⟩ := h
  refine ⟨fun i hi k hk => ?_, fun i hi k hk => ?_, tL, tJ⟩
  · obtain ⟨a, b⟩ := hL i hi k hk
    exact ⟨by rw [hm _ (h2q3s2a_cell_lt hi hk tL), a], hr b⟩
  · obtain ⟨a, b⟩ := hJ i hi k hk
    exact ⟨by rw [hm _ (h2q3s2a_cell_lt hi hk tJ), a], hr b⟩

/-- The masks of the entries of catalog `L`. -/
def h2q3s2aMs (U : UnitSpec) (i : ℕ) : ℕ :=
  if h : i < (U.catalog U.L).length then h2Q3Mask ((U.catalog U.L)[i]).1 else 0

theorem h2q3s2a_fullPath_of_first (U : UnitSpec) (q : Word U.n) (idx : ℕ)
    (hF : h2q3s2aFirst (U.catalog U.L).length
      (h2q3s2aFp U.n (h2Q3Mask (privSet q)) (h2q3s2aMs U)) idx) :
    (idx = (U.catalog U.L).length → U.fullPath q = none) ∧
    (∀ h : idx < (U.catalog U.L).length, U.fullPath q = some (U.catalog U.L)[idx]) := by
  have hp : ∀ i (hi : i < (U.catalog U.L).length),
      h2q3s2aFp U.n (h2Q3Mask (privSet q)) (h2q3s2aMs U) i ↔ ((U.catalog U.L)[i]).1 ⊆ privSet q := by
    intro i hi
    unfold h2q3s2aFp h2q3s2aMs
    rw [dif_pos hi]
    exact h2q3s2a_fp_iff _ _
  unfold UnitSpec.fullPath findMaskHistory
  rcases hF with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · refine ⟨fun _ => ?_, fun h => absurd h (by omega)⟩
    rw [List.find?_eq_none]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := h2 i hi
    rw [hp i hi] at this
    simpa using this
  · refine ⟨fun h => absurd h (by omega), fun h => ?_⟩
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simpa using (hp idx h).1 h2, idx, h, rfl, fun j hj => ?_⟩
    have := h3 j hj
    rw [hp j (by omega)] at this
    simpa using this

theorem h2q3s2a_pre_len (U : UnitSpec) (t : ℕ) (ht : t ≤ U.L) :
    ∀ p ∈ U.catalog t, p.2.length = t := fun p hp =>
  ((U.catalog_spec t ((U.hmono ht).trans U.hsize)).2 p hp).2.1

theorem h2q3s2a_prefix_of_first (U : UnitSpec) (A : UnitAct U) (q : Word U.n) (idx : ℕ)
    (hidx : idx < (U.catalog U.L).length) (hfp : U.fullPath q = some (U.catalog U.L)[idx])
    (mem : ℕ → ℤ) (catJ z pj : ℕ)
    (hJ : ∀ i (hi : i < (U.catalog A.j).length), ∀ k, k < U.L+2 →
      mem (catJ + i*(U.L+2) + k) = h2q3s2aHw U.L (U.catalog A.j)[i] k)
    (hz : ∀ k, k ≤ U.L → mem (z + k) = h2q3s2aHw U.L (U.catalog U.L)[idx] k)
    (hF : h2q3s2aFirst (U.catalog A.j).length
      (h2q3s2aPp mem catJ (U.L+2) A.j (z + (U.L - A.j))) pj) :
    (match A.prefixIdx q with | none => (-1 : ℤ) | some p => (p.val : ℤ)) =
      (if pj = (U.catalog A.j).length then -1 else (pj : ℤ)) := by
  have hmemL : (U.catalog U.L)[idx] ∈ U.catalog U.L := List.getElem_mem hidx
  have hlenL := h2q3s2a_pre_len U U.L le_rfl _ hmemL
  have hT : ∀ i (hi : i < (U.catalog A.j).length),
      h2q3s2aPp mem catJ (U.L+2) A.j (z + (U.L - A.j)) i ↔
        histTrunc U.L A.j (U.catalog U.L)[idx] = (U.catalog A.j)[i] := by
    intro i hi
    rw [h2q3s2a_trunc_iff U.L A.j A.hj _ _ hlenL
      (h2q3s2a_pre_len U A.j A.hj _ (List.getElem_mem hi))]
    unfold h2q3s2aPp
    constructor
    · intro h k hk
      have := h k (by omega)
      rw [hJ i hi k (by have := A.hj; omega), show z + (U.L - A.j) + k = z + (U.L - A.j + k) by ring,
        hz _ (by have := A.hj; omega)] at this
      exact this
    · intro h k hk
      rw [hJ i hi k (by have := A.hj; omega), show z + (U.L - A.j) + k = z + (U.L - A.j + k) by ring,
        hz _ (by have := A.hj; omega)]
      exact h k (by omega)
  have hpi : A.prefixIdx q = (U.catalog A.j).finIdxOf? (histTrunc U.L A.j (U.catalog U.L)[idx]) := by
    unfold UnitAct.prefixIdx; rw [hfp, Option.bind_some]
  rw [hpi]
  rcases hF with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · have : (U.catalog A.j).finIdxOf? (histTrunc U.L A.j (U.catalog U.L)[idx]) = none := by
      rw [List.finIdxOf?_eq_none_iff]
      intro hmem
      obtain ⟨i, hi, he⟩ := List.getElem_of_mem hmem
      exact h2 i hi ((hT i hi).2 he.symm)
    rw [this, if_pos h1]
  · have : (U.catalog A.j).finIdxOf? (histTrunc U.L A.j (U.catalog U.L)[idx]) = some ⟨pj, h1⟩ := by
      rw [List.finIdxOf?_eq_some_iff]
      refine ⟨((hT pj h1).1 h2).symm, fun i hi he => ?_⟩
      exact h3 i.val hi ((hT i.val i.isLt).2 he.symm)
    rw [this, if_neg (by omega)]

theorem h2q3s2a_entry_some (U : UnitSpec) (A : UnitAct U) (q : Word U.n) (idx : ℕ)
    (hidx : idx < (U.catalog U.L).length) (hfp : U.fullPath q = some (U.catalog U.L)[idx])
    (m0 mem : ℕ → ℤ) (catJ z pj e : ℕ)
    (hJ : ∀ i (hi : i < (U.catalog A.j).length), ∀ k, k < U.L+2 →
      m0 (catJ + i*(U.L+2) + k) = h2q3s2aHw U.L (U.catalog A.j)[i] k)
    (hz : ∀ k, k ≤ U.L → m0 (z + k) = h2q3s2aHw U.L (U.catalog U.L)[idx] k)
    (hF : h2q3s2aFirst (U.catalog A.j).length
      (h2q3s2aPp m0 catJ (U.L+2) A.j (z + (U.L - A.j))) pj)
    (hq : (h2Q3Mask (privSet q) : ℤ) = Q)
    (e0 : mem e = (if pj = (U.catalog A.j).length then -1 else (pj : ℤ)))
    (e1 : mem (e+1) = 1)
    (e2 : ∀ t, t < U.L → mem (e+2+t) = m0 (z+(U.L-t-1)) - m0 (z+(U.L-t)))
    (e3 : mem (e+2+U.L) = Q - m0 z) :
    Seg mem e (h2Q3SWiWords U A q) := by
  have hmem : (U.catalog U.L)[idx] ∈ U.catalog U.L := List.getElem_mem hidx
  obtain ⟨hmemC, hsub⟩ := U.fullPath_spec hfp
  have hlev : ∀ ℓ, ℓ ≤ U.L → m0 (z + (U.L - ℓ)) = (h2Q3Mask (histLevel U.L (U.catalog U.L)[idx] ℓ) : ℤ) :=
    fun ℓ hℓ => by rw [hz _ (by omega), h2q3s2a_hw_level _ _ _ hℓ]
  unfold h2Q3SWiWords
  refine h2q3s2a_seg_words ?_ ?_ ?_
  · exact e0.trans (h2q3s2a_prefix_of_first U A q idx hidx hfp m0 catJ z pj hJ hz hF).symm
  · rw [e1, hfp]; simp
  · intro t
    rcases Nat.lt_or_ge t.val U.L with ht | ht
    · rw [e2 t ht, show U.L - t.val - 1 = U.L - (t.val+1) by omega, hlev (t.val+1) (by omega),
        hlev t.val (by omega), U.shell_eq hfp, if_pos ht]
      have hm := h2q3s2a_mask_sdiff (U.histLevel_mono U.hsize hmemC (Nat.le_succ t.val) (by omega) :
        histLevel U.L (U.catalog U.L)[idx] t.val ⊆ histLevel U.L (U.catalog U.L)[idx] (t.val+1))
      rw [← hm]; push_cast; ring
    · have htL : t.val = U.L := by omega
      rw [htL, e3, ← hq]
      have h0 := hlev U.L le_rfl
      rw [Nat.sub_self, add_zero, h2q3s2a_histLevel_top] at h0
      have : (⟨U.L, by omega⟩ : Fin (U.L+1)) = t := by ext; simp [htL]
      rw [← this, U.shell_eq hfp, if_neg (by simp), h2q3s2a_histLevel_top, h0]
      have hm := h2q3s2a_mask_sdiff (show (U.catalog U.L)[idx].1 ⊆ privSet q from hsub)
      rw [← hm]; push_cast; ring

theorem h2q3s2a_entry_none (U : UnitSpec) (A : UnitAct U) (q : Word U.n)
    (hfp : U.fullPath q = none) (mem : ℕ → ℤ) (e : ℕ)
    (e0 : mem e = -1) (e1 : mem (e+1) = 0) (e2 : ∀ t, t < U.L+1 → mem (e+2+t) = 0) :
    Seg mem e (h2Q3SWiWords U A q) := by
  unfold h2Q3SWiWords
  refine h2q3s2a_seg_words ?_ ?_ ?_
  · rw [e0]; unfold UnitAct.prefixIdx; rw [hfp]; rfl
  · rw [e1, hfp]; simp
  · intro t
    rw [e2 t.val t.isLt]
    unfold UnitSpec.shell; rw [hfp]
    simp [h2q3s2a_mask_empty]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a: the entry of one word
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate H2q3s5

open Classical

noncomputable section

/-- The clock of one entry. -/
def h2q3s2aTE (n L NL NJ : ℕ) : ℕ := NL*(60*n+68) + NJ*(30*L+88) + 72*L + 250

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s2aEntry_iends (U : UnitSpec) (A : UnitAct U) {σ : State} {r : Set ℤ}
    {catL catJ top e c : ℕ} (q : Word U.n) (hq : h2Q3WordCode q = c)
    (hS : Std lim) (hw : (((2^(U.n+1) : ℕ)) : ℤ) ≤ lim.word)
    (hn : (U.n : ℤ) ≤ lim.word)
    (hD : h2q3s2aCatD U A catL catJ top σ.mem r) (htop : top ≤ e)
    (hsp : e + U.L + 3 ≤ lim.space)
    (hQe : σ.mem e = ((h2q3s2aQ U.n c : ℕ) : ℤ)) (hQl : (e : ℤ) ∈ r)
    (a2 : σ.loc 2 = U.n) (a3 : σ.loc 3 = U.L) (a4 : σ.loc 4 = A.j)
    (a5 : σ.loc 5 = catJ) (a6 : σ.loc 6 = (U.catalog A.j).length)
    (a7 : σ.loc 7 = catL) (a8 : σ.loc 8 = (U.catalog U.L).length)
    (a10 : σ.loc 10 = ((2^U.n : ℕ) : ℤ)) (a11 : σ.loc 11 = ((U.L + 3 : ℕ) : ℤ))
    (a12 : σ.loc 12 = ((U.L + 2 : ℕ) : ℤ)) (a19 : σ.loc 19 = e) :
    IEnds lim P d h2q3s2aRound2 σ r (h2q3s2aTE U.n U.L (U.catalog U.L).length (U.catalog A.j).length)
      fun σ' r' =>
        Seg σ'.mem e (h2Q3SWiWords U A q) ∧ (∀ y, y < U.L+3 → ((e+y : ℕ) : ℤ) ∈ r') ∧
        (∀ y, (y < e ∨ e+U.L+3 ≤ y) → σ'.mem y = σ.mem y) ∧ r ⊆ r' ∧
        σ'.loc 19 = ((e + (U.L+3) : ℕ) : ℤ) ∧
        (∀ y, y ≠ 14 → y ≠ 15 → y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 19 → y ≠ 22 → y ≠ 23 → y ≠ 24 →
          y ≠ 25 → y ≠ 26 → y ≠ 27 → y ≠ 28 → y ≠ 29 → y ≠ 30 → y ≠ 31 → y ≠ 32 →
          σ'.loc y = σ.loc y) := by
  have h100 := hS.const_le
  have cwS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (Nat.cast_le.mpr hx) hS.space_le
  have hQcode : h2q3s2aQ U.n c = h2Q3Mask (privSet q) := by rw [← hq]; exact h2q3s2a_Q_code q
  have hQlt : h2q3s2aQ U.n c < 2^U.n := h2q3s2a_Q_lt _ _
  obtain ⟨hDL, hDJ, tL, tJ⟩ := id hD
  have hcL : ∀ i, i < (U.catalog U.L).length → ∀ k, k < U.L+2 → catL + i*(U.L+2) + k < e :=
    fun i hi k hk => lt_of_lt_of_le (h2q3s2a_cell_lt hi hk tL) htop
  have hcJ : ∀ i, i < (U.catalog A.j).length → ∀ k, k < U.L+2 → catJ + i*(U.L+2) + k < e :=
    fun i hi k hk => lt_of_lt_of_le (h2q3s2a_cell_lt hi hk tJ) htop
  have hNLs : (U.catalog U.L).length ≤ e := by
    have : (U.catalog U.L).length ≤ (U.L+2)*(U.catalog U.L).length := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hNJs : (U.catalog A.j).length ≤ e := by
    have : (U.catalog A.j).length ≤ (U.L+2)*(U.catalog A.j).length := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hjL := A.hj
  unfold h2q3s2aRound2
  refine IEnds.setI (IPR.load (IPR.var a19) (by omega) hQe hQl) (by simp [Expr.cost, h2q3s2aTE])
    fun σ1 b22 o1 m1 => ?_
  have c8 : σ1.loc 8 = ((U.catalog U.L).length : ℕ) := by rw [o1 8 (by decide)]; exact a8
  refine IEnds.setI (IPR.var c8) (by simp [Expr.cost, h2q3s2aTE]) fun σ2 b23 o2 m2 => ?_
  have g : ∀ y, y ≠ 22 → y ≠ 23 → σ2.loc y = σ.loc y := fun y h1 h2 => by rw [o2 y h2, o1 y h1]
  have gm : σ2.mem = σ.mem := by rw [m2, m1]
  have d22 : σ2.loc 22 = ((h2q3s2aQ U.n c : ℕ) : ℤ) := by rw [o2 22 (by decide)]; exact b22
  refine IEnds.thenI ((U.catalog U.L).length*(60*U.n+68)+6)
    (h2q3s2aFind_loop (σ := σ2) (r := r) (n := U.n) (catL := catL) (N := (U.catalog U.L).length)
      (LL := U.L+2) (Q := h2q3s2aQ U.n c) (ms := h2q3s2aMs U) hS hw hn hQlt
      (cwS _ (by omega)) (fun i hi => by have := hcL i hi 0 (by omega); omega)
      (fun i hi => by unfold h2q3s2aMs; rw [dif_pos hi]; exact_mod_cast h2q3s2a_mask_lt _)
      (fun i hi => by
        obtain ⟨h1, -⟩ := hDL i hi 0 (by omega)
        rw [gm]; unfold h2q3s2aMs; rw [dif_pos hi]
        simpa [h2q3s2a_hw_zero] using h1)
      (fun i hi => by simpa using (hDL i hi 0 (by omega)).2)
      (by rw [g 2 (by decide) (by decide)]; exact a2) (by rw [g 7 (by decide) (by decide)]; exact a7)
      (by rw [g 8 (by decide) (by decide)]; exact a8) (by rw [g 10 (by decide) (by decide)]; exact a10) (by rw [g 12 (by decide) (by decide)]; exact a12)
      d22 b23)
    (by simp [Expr.cost, h2q3s2aTE]; omega) ?_
  rintro σ3 r3 ⟨⟨idx, a23', hF⟩, ef, em, hr3⟩
  subst r3
  have hm3 : σ3.mem = σ.mem := by rw [em, gm]
  have g3 : ∀ y, y ≠ 14 → y ≠ 18 → y ≠ 22 → y ≠ 23 → y ≠ 24 → y ≠ 27 → y ≠ 28 → y ≠ 29 → y ≠ 30 →
      σ3.loc y = σ.loc y := fun y h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
    rw [ef y h1 h2 h4 h5 h6 h7 h8 h9, g y h3 h4]
  have b3 : σ3.loc 3 = U.L := by rw [g3 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a3
  have b4 : σ3.loc 4 = A.j := by rw [g3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a4
  have b5 : σ3.loc 5 = catJ := by rw [g3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a5
  have b6 : σ3.loc 6 = (U.catalog A.j).length := by rw [g3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a6
  have b7 : σ3.loc 7 = catL := by rw [g3 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a7
  have b8 : σ3.loc 8 = (U.catalog U.L).length := by rw [g3 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a8
  have b11 : σ3.loc 11 = ((U.L+3 : ℕ) : ℤ) := by rw [g3 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a11
  have b12 : σ3.loc 12 = ((U.L+2 : ℕ) : ℤ) := by rw [g3 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a12
  have b19 : σ3.loc 19 = e := by rw [g3 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a19
  have b22 : σ3.loc 22 = ((h2q3s2aQ U.n c : ℕ) : ℤ) := by rw [ef 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact d22
  rw [hQcode] at hF
  obtain ⟨hFn, hFs⟩ := h2q3s2a_fullPath_of_first U q idx hF
  have hpr : IPR lim σ3 r (v 23) ((idx : ℕ) : ℤ) := IPR.var a23'
  have hc : ICR lim σ3 r (v 23 =' v 8) (idx = (U.catalog U.L).length) := by
    have := ICR.eq hpr (IPR.var b8 : IPR lim σ3 r (v 8) (((U.catalog U.L).length : ℕ) : ℤ))
    refine ⟨this.1, ?_, this.2.2⟩
    rw [this.2.1]; exact_mod_cast Iff.rfl
  have hwn : ((2^U.n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)) hw
  refine IEnds.iteI (Q₁ := fun σ' r' =>
      Seg σ'.mem e (h2Q3SWiWords U A q) ∧ (∀ y, y < U.L+3 → ((e+y : ℕ) : ℤ) ∈ r') ∧
      (∀ y, (y < e ∨ e+U.L+3 ≤ y) → σ'.mem y = σ.mem y) ∧ r ⊆ r' ∧ σ'.loc 19 = e ∧
      (∀ y, y ≠ 14 → y ≠ 15 → y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 22 → y ≠ 23 → y ≠ 24 →
          y ≠ 25 → y ≠ 26 → y ≠ 27 → y ≠ 28 → y ≠ 29 → y ≠ 30 → y ≠ 31 → y ≠ 32 →
          σ'.loc y = σ.loc y))
    ((U.catalog A.j).length*(30*U.L+88) + 48*U.L + 100) hc (fun hh => ?_) (fun hh => ?_)
    (by simp [Expr.cost, h2q3s2aTE]; omega) ?_
  · have hfp := hFn hh
    have hsp' : e + 2 + U.L < lim.space := by omega
    refine (h2q3s2aNoPath_iends (σ := σ3) (r := r) (L := U.L) (e := e) hS hsp' b3 b19).mono (by omega) ?_
    rintro σ' r' ⟨n0, n1, n2, n3, n4, n5, n6⟩
    refine ⟨h2q3s2a_entry_none U A q hfp σ'.mem e n0 n1 n2, n5, fun y hy => ?_, n4, ?_, fun y h14 h15 h16 h17 h18 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 => ?_⟩
    · rw [n3 y (by omega), hm3]
    · rw [n6 19 (by decide), b19]
    · rw [n6 y h17, g3 y h14 h18 h22 h23 h24 h27 h28 h29 h30]
  · have hlt : idx < (U.catalog U.L).length := by
      rcases hF with ⟨h1, -⟩ | ⟨h1, -, -⟩ <;> omega
    have hfp := hFs hlt
    have hwb : ∀ (h : Hist U.n) k, 0 ≤ h2q3s2aHw U.L h k ∧ h2q3s2aHw U.L h k ≤ lim.word := fun h k => by
      have := h2q3s2a_hw_bound (n := U.n) U.L h k
      exact ⟨this.1, le_trans (by exact_mod_cast this.2.le) hwn⟩
    have hz0 : ∀ k, k ≤ U.L → σ3.mem (catL + idx*(U.L+2) + k) = h2q3s2aHw U.L (U.catalog U.L)[idx] k :=
      fun k hk => by rw [hm3]; exact (hDL idx hlt k (by omega)).1
    have hzb := hcL idx hlt U.L (by omega)
    refine (h2q3s2aHas_iends (σ := σ3) (r := r) (L := U.L) (j := A.j) (catJ := catJ) (catL := catL)
      (LL := U.L+2) (NJ := (U.catalog A.j).length) (idx := idx) (z := catL + idx*(U.L+2)) (e := e)
      (q := h2q3s2aQ U.n c) hS hjL (cwS _ (by omega)) rfl (by omega) (by omega)
      (fun i hi => by have := hcJ i hi A.j (by omega); omega) (fun i hi => hcJ i hi A.j (by omega))
      (fun k hk => by rw [hz0 k hk]; exact hwb _ _) (le_trans (by exact_mod_cast hQlt.le) hwn)
      (fun k hk => by have := (hDL idx hlt k (by omega)).2; simpa [add_assoc] using this)
      (fun i hi k hk => (hDJ i hi k (by omega)).2) (by omega) (by omega) b3 b4 b5 b6 b7 b12 b19 b22 a23')
      |>.mono (by omega) ?_
    rintro σ' r' ⟨⟨pj, hpF, e0⟩, e1, e2, e3, e4, e5, e6, e7⟩
    refine ⟨?_, e6, fun y hy => by rw [e4 y (by omega), hm3], e5, by rw [e7 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), b19], fun y h14 h15 h16 h17 h18 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 => ?_⟩
    · refine h2q3s2a_entry_some U A q idx hlt hfp σ3.mem σ'.mem catJ (catL + idx*(U.L+2)) pj e
        (fun i hi k hk => by rw [hm3]; exact (hDJ i hi k hk).1) hz0 hpF
        (by rw [hQcode]) e0 e1 e2 e3
    · rw [e7 y h15 h16 h17 h24 h25 h26 h31 h32, g3 y h14 h18 h22 h23 h24 h27 h28 h29 h30]
  · rintro σ' r' ⟨q1, q2, q3, q4, q5, q6⟩
    have b11' : σ'.loc 11 = ((U.L+3 : ℕ) : ℤ) := by
      rw [q6 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact a11
    refine IEnds.setL (IPR.addN (IPR.var q5) (IPR.var b11') (cwS (e + (U.L+3)) (by omega))) (by simp [Expr.cost, h2q3s2aTE]; omega)
      fun σ'' b o m => ⟨by rw [m]; exact q1, q2, fun y hy => by rw [m]; exact q3 y hy, q4, b, fun y h14 h15 h16 h17 h18 h19 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 => ?_⟩
    rw [o y h19, q6 y h14 h15 h16 h17 h18 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32]

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a: pass 2 (the entries)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate H2q3s5

open Classical

noncomputable section

theorem h2q3s2a_letter_inj (a b : Ltr) (h : h2QLetter a = h2QLetter b) : a = b := by
  rcases a with _ | ⟨_ | _, _ | _⟩ <;> rcases b with _ | ⟨_ | _, _ | _⟩ <;> simp [h2QLetter] at h ⊢

theorem h2q3s2a_code_inj : ∀ {n : ℕ} (a b : Word n), h2Q3WordCode a = h2Q3WordCode b → a = b
  | 0, a, b, _ => funext fun i => Fin.elim0 i
  | n+1, a, b, h => by
    rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, h2Q3S_code_cons, h2Q3S_code_cons] at h
    have h1 := h2q3s2a_letter_le (a 0)
    have h2 := h2q3s2a_letter_le (b 0)
    have e1 : h2QLetter (a 0) = h2QLetter (b 0) := by omega
    have e2 : h2Q3WordCode (Fin.tail a) = h2Q3WordCode (Fin.tail b) := by omega
    rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, h2q3s2a_letter_inj _ _ e1,
      h2q3s2a_code_inj _ _ e2]

theorem h2q3s2a_words_len (U : UnitSpec) (A : UnitAct U) (q : Word U.n) :
    (h2Q3SWiWords U A q).length = U.L + 3 := by
  simp [h2Q3SWiWords]

theorem h2q3s2a_span {r : Set ℤ} {e L : ℕ} (h : ∀ y, y < L+3 → ((e+y : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r (e : ℤ) ((L+3 : ℕ) : ℤ) := by
  intro i h0 h1
  have := h i.toNat (by omega)
  rw [show ((e + i.toNat : ℕ) : ℤ) = (e : ℤ) + i by omega] at this
  exact this


theorem h2q3s2a_seg_frame {mem mem' : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg mem a l)
    (hm : ∀ i, i < l.length → mem' (a+i) = mem (a+i)) : Seg mem' a l := by
  intro i hi
  rw [hm i hi]; exact h i hi

/-- The invariant of pass 2 before entry `c`. -/
def h2q3s2aP2I (U : UnitSpec) (A : UnitAct U) (wi : ℕ) (σ1 : State) (r1 : Set ℤ) (c : ℕ)
    (σ : State) (r : Set ℤ) : Prop :=
  σ.loc 19 = ((wi + c*(U.L+3) : ℕ) : ℤ) ∧ σ.loc 9 = ((5^U.n : ℕ) : ℤ) ∧
  (∀ y, y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 19 → y ≠ 22 → y ≠ 23 →
    y ≠ 24 → y ≠ 25 → y ≠ 26 → y ≠ 27 → y ≠ 28 → y ≠ 29 → y ≠ 30 → y ≠ 31 → y ≠ 32 →
    σ.loc y = σ1.loc y) ∧
  (∀ q : Word U.n, h2Q3WordCode q < c →
    Seg σ.mem (wi + h2Q3WordCode q*(U.L+3)) (h2Q3SWiWords U A q) ∧
    ∀ y, y < U.L+3 → ((wi + h2Q3WordCode q*(U.L+3) + y : ℕ) : ℤ) ∈ r) ∧
  (∀ c', c ≤ c' → c' < 5^U.n → σ.mem (wi + c'*(U.L+3)) = ((h2q3s2aQ U.n c' : ℕ) : ℤ) ∧
    ((wi + c'*(U.L+3) : ℕ) : ℤ) ∈ r) ∧
  (∀ z, (z < wi ∨ wi + 5^U.n*(U.L+3) ≤ z) → σ.mem z = σ1.mem z) ∧ r1 ⊆ r

theorem h2q3s2aP2I_upd {U : UnitSpec} {A : UnitAct U} {wi c : ℕ} {σ1 σ : State} {r1 r : Set ℤ}
    (h : h2q3s2aP2I U A wi σ1 r1 c σ r) (z : ℤ) :
    h2q3s2aP2I U A wi σ1 r1 c { σ with loc := Function.update σ.loc 13 z } r := by
  obtain ⟨a19, a9, af, aw, aq, ao, ar⟩ := h
  refine ⟨?_, ?_, fun y h13 => ?_, aw, aq, ao, ar⟩
  · simp only [Function.update_apply]; rw [if_neg (by decide)]; exact a19
  · simp only [Function.update_apply]; rw [if_neg (by decide)]; exact a9
  · simp only [Function.update_apply]; rw [if_neg h13]; exact af y h13

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s2aP2_round (U : UnitSpec) (A : UnitAct U) {σ1 σ : State} {r1 r : Set ℤ}
    {catL catJ top wi c : ℕ}
    (hS : Std lim) (hw : (((2^(U.n+1) : ℕ)) : ℤ) ≤ lim.word) (hn : (U.n : ℤ) ≤ lim.word)
    (hD1 : h2q3s2aCatD U A catL catJ top σ1.mem r1) (htop : top ≤ wi)
    (hsp : wi + 5^U.n*(U.L+3) ≤ lim.space) (hc : c < 5^U.n)
    (b2 : σ1.loc 2 = U.n) (b3 : σ1.loc 3 = U.L) (b4 : σ1.loc 4 = A.j)
    (b5 : σ1.loc 5 = catJ) (b6 : σ1.loc 6 = (U.catalog A.j).length)
    (b7 : σ1.loc 7 = catL) (b8 : σ1.loc 8 = (U.catalog U.L).length)
    (b10 : σ1.loc 10 = ((2^U.n : ℕ) : ℤ)) (b11 : σ1.loc 11 = ((U.L + 3 : ℕ) : ℤ))
    (b12 : σ1.loc 12 = ((U.L + 2 : ℕ) : ℤ))
    (hI : h2q3s2aP2I U A wi σ1 r1 c σ r) :
    IEnds lim P d h2q3s2aRound2 σ r
      (h2q3s2aTE U.n U.L (U.catalog U.L).length (U.catalog A.j).length) fun σ' r' =>
      σ'.loc 13 = σ.loc 13 ∧ h2q3s2aP2I U A wi σ1 r1 (c+1) σ' r' := by
  have hI0 := hI
  obtain ⟨i19, i9, ifr, iw, iq, io, ir⟩ := hI
  obtain ⟨q, hq⟩ := h2q3s2a_code_surj U.n c hc
  have hcl : c*(U.L+3) + (U.L+3) ≤ 5^U.n*(U.L+3) := by
    have := Nat.mul_le_mul_right (U.L+3) (show c+1 ≤ 5^U.n from hc)
    rw [Nat.succ_mul] at this; exact this
  have hmt : ∀ y, y < top → σ.mem y = σ1.mem y := fun y hy => io y (Or.inl (by omega))
  have hD : h2q3s2aCatD U A catL catJ top σ.mem r :=
    h2q3s2aCatD_mono hD1 hmt ir
  have hrg : ∀ y, y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 19 → y ≠ 22 → y ≠ 23 →
      y ≠ 24 → y ≠ 25 → y ≠ 26 → y ≠ 27 → y ≠ 28 → y ≠ 29 → y ≠ 30 → y ≠ 31 → y ≠ 32 →
      σ.loc y = σ1.loc y := ifr
  have a2 : σ.loc 2 = U.n := by rw [hrg 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact b2
  have a3 : σ.loc 3 = U.L := by rw [hrg 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact b3
  have a4 : σ.loc 4 = A.j := by rw [hrg 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact b4
  have a5 : σ.loc 5 = catJ := by rw [hrg 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact b5
  have a6 : σ.loc 6 = (U.catalog A.j).length := by rw [hrg 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact b6
  have a7 : σ.loc 7 = catL := by rw [hrg 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact b7
  have a8 : σ.loc 8 = (U.catalog U.L).length := by rw [hrg 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact b8
  have a10 : σ.loc 10 = ((2^U.n : ℕ) : ℤ) := by rw [hrg 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact b10
  have a11 : σ.loc 11 = ((U.L + 3 : ℕ) : ℤ) := by rw [hrg 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact b11
  have a12 : σ.loc 12 = ((U.L + 2 : ℕ) : ℤ) := by rw [hrg 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact b12
  obtain ⟨hQe, hQl⟩ := iq c le_rfl hc
  refine (h2q3s2aEntry_iends U A (σ := σ) (r := r) (catL := catL) (catJ := catJ) (top := top)
    (e := wi + c*(U.L+3)) (c := c) q hq hS hw hn hD (by omega) (by omega) hQe hQl a2 a3 a4 a5 a6 a7 a8
    a10 a11 a12 i19).mono le_rfl ?_
  rintro σ' r' ⟨hseg, hlive, hout, hr, h19', hf⟩
  have hf' := hf
  have hl : ∀ cc : ℕ, cc < c → ∀ i, i < U.L+3 → wi + cc*(U.L+3) + i < wi + c*(U.L+3) := by
    intro cc hcc i hi
    have := Nat.mul_le_mul_right (U.L+3) (show cc+1 ≤ c from hcc)
    rw [Nat.succ_mul] at this; omega
  refine ⟨hf 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ?_, ?_, ?_, fun q' hq' => ?_, fun c' hc1 hc2 => ?_, fun z hz => ?_, ir.trans hr⟩
  · rw [h19']; congr 1; ring
  · rw [hf 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact i9
  · intro y y13 y14 y15 y16 y17 y18 y19 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32
    rw [hf' y y14 y15 y16 y17 y18 y19 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32]
    exact ifr y y13 y14 y15 y16 y17 y18 y19 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32
  · by_cases hcq : h2Q3WordCode q' = c
    · have : q' = q := h2q3s2a_code_inj _ _ (hcq.trans hq.symm)
      subst this
      rw [hcq]
      exact ⟨hseg, fun y hy => by simpa [add_assoc] using hlive y hy⟩
    · obtain ⟨s1, s2⟩ := iw q' (by omega)
      refine ⟨h2q3s2a_seg_frame s1 (fun i hi => ?_), fun y hy => hr (s2 y hy)⟩
      rw [h2q3s2a_words_len] at hi
      exact hout _ (Or.inl (hl _ (by omega) i hi))
  · rcases Nat.lt_or_ge c c' with h | h
    · obtain ⟨m1, m2⟩ := iq c' (by omega) hc2
      have hge : c*(U.L+3) + (U.L+3) ≤ c'*(U.L+3) := by
        have := Nat.mul_le_mul_right (U.L+3) (show c+1 ≤ c' from h)
        rw [Nat.succ_mul] at this; exact this
      exact ⟨by rw [hout _ (Or.inr (by omega))]; exact m1, hr m2⟩
    · omega
  · have hz' : z < wi + c*(U.L+3) ∨ wi + c*(U.L+3) + (U.L+3) ≤ z := by
      rcases hz with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    rw [hout z (by rcases hz' with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])]
    exact io z hz

end

theorem h2q3s2aP2_loop (U : UnitSpec) (A : UnitAct U) {σ1 σ : State} {r1 r : Set ℤ}
    {catL catJ top wi : ℕ}
    (hS : Std lim) (hw : (((2^(U.n+1) : ℕ)) : ℤ) ≤ lim.word) (hn : (U.n : ℤ) ≤ lim.word)
    (hD1 : h2q3s2aCatD U A catL catJ top σ1.mem r1) (htop : top ≤ wi)
    (hsp : wi + 5^U.n*(U.L+3) ≤ lim.space)
    (b2 : σ1.loc 2 = U.n) (b3 : σ1.loc 3 = U.L) (b4 : σ1.loc 4 = A.j)
    (b5 : σ1.loc 5 = catJ) (b6 : σ1.loc 6 = (U.catalog A.j).length)
    (b7 : σ1.loc 7 = catL) (b8 : σ1.loc 8 = (U.catalog U.L).length)
    (b10 : σ1.loc 10 = ((2^U.n : ℕ) : ℤ)) (b11 : σ1.loc 11 = ((U.L + 3 : ℕ) : ℤ))
    (b12 : σ1.loc 12 = ((U.L + 2 : ℕ) : ℤ))
    (hI : h2q3s2aP2I U A wi σ1 r1 0 σ r) :
    IEnds lim P d (Stmt.for 13 (v 9) h2q3s2aRound2) σ r
      (5^U.n*(h2q3s2aTE U.n U.L (U.catalog U.L).length (U.catalog A.j).length + 8) + 6)
      fun σ' r' => h2q3s2aP2I U A wi σ1 r1 (5^U.n) σ' r' := by
  have hW : 5^U.n ≤ lim.space := by
    have : 5^U.n ≤ 5^U.n*(U.L+3) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  refine IEnds.for (i := 13) (hi := v 9) (fun c σ' r' => h2q3s2aP2I U A wi σ1 r1 c σ' r')
    (5^U.n) (h2q3s2aTE U.n U.L (U.catalog U.L).length (U.catalog A.j).length)
    (h2q3s2aP2I_upd hI 0) ?_ ?_ ?_ (le_trans (Nat.cast_le.mpr hW) hS.space_le)
    (le_of_eq (by simp [Expr.cost]; ring))
  · rintro c σ' r' hc h13 hI'
    exact (h2q3s2aP2_round U A hS hw hn hD1 htop hsp hc b2 b3 b4 b5 b6 b7 b8 b10 b11 b12 hI').mono le_rfl
      fun σ'' _ ⟨e13, h⟩ => ⟨by rw [e13]; exact h13, h2q3s2aP2I_upd h _⟩
  · rintro σ' r' - h; exact h
  · rintro c σ' r' - - hI'
    exact ⟨trivial, by simpa [Expr.val] using hI'.2.1, reads_reg rfl⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I1 `iroute`: the word loop of the main procedure (model and invariant)

Per word: its code `c`, the mark cell `ws+c`, the route test; emit `[p, c]` at `out+2k` if routed
and unmarked, else the two stores are redirected to the mark cell; then the mark is set.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

open Classical in
/-- The first occurrences of the routed words, after `t` words. -/
def nikAcc {n : ℕ} (S : List (Word n)) (Rk : Word n → Prop) : ℕ → List (Word n)
  | 0 => []
  | t+1 => match S[t]? with
    | none => nikAcc S Rk t
    | some ω => if ω ∈ S.take t then nikAcc S Rk t
        else if Rk ω then nikAcc S Rk t ++ [ω] else nikAcc S Rk t

/-- The items `[p, code ω]`. -/
def nikItems {n : ℕ} (p : ℕ) (l : List (Word n)) : List ℤ :=
  l.flatMap fun ω => [(p : ℤ), (h2Q3WordCode ω : ℤ)]

open Classical in
/-- The memory after `t` words. -/
def nikWMem {n : ℕ} (μ : ℕ → ℤ) (S : List (Word n)) (Rk : Word n → Prop) (ws out p : ℕ) (t : ℕ) :
    ℕ → ℤ := fun z =>
  if ws ≤ z ∧ z < ws+5^n then (if z-ws ∈ (S.take t).map h2Q3WordCode then 1 else 0)
  else if out ≤ z ∧ z < out+2*(nikAcc S Rk t).length then (nikItems p (nikAcc S Rk t)).getD (z-out) 0
  else μ z

theorem nikAcc_nodup {n : ℕ} (S : List (Word n)) (Rk : Word n → Prop) :
    ∀ t, (nikAcc S Rk t).Nodup ∧ ∀ ω, ω ∈ nikAcc S Rk t → ω ∈ S.take t ∧ Rk ω
  | 0 => by simp [nikAcc]
  | t+1 => by
    obtain ⟨h1, h2⟩ := nikAcc_nodup S Rk t
    simp only [nikAcc]
    cases hS : S[t]? with
    | none =>
      simp only
      refine ⟨h1, fun ω hω => ?_⟩
      obtain ⟨a, b⟩ := h2 ω hω
      have : S.take (t+1) = S.take t := by
        rw [List.take_of_length_le]; rw [List.take_of_length_le]
        all_goals simp_all [List.getElem?_eq_none_iff]; try omega
      exact ⟨this ▸ a, b⟩
    | some ω0 =>
      simp only
      have htk : S.take (t+1) = S.take t ++ [ω0] := by
        rw [List.take_succ, hS]; rfl
      by_cases hm : ω0 ∈ S.take t
      · simp only [hm, if_true]
        refine ⟨h1, fun ω hω => ?_⟩
        obtain ⟨a, b⟩ := h2 ω hω
        exact ⟨by rw [htk]; simp [a], b⟩
      · simp only [hm, if_false]
        by_cases hR : Rk ω0
        · simp only [hR, if_true]
          refine ⟨?_, fun ω hω => ?_⟩
          · rw [List.nodup_append]
            refine ⟨h1, by simp, ?_⟩
            intro a ha b hb
            simp at hb; subst hb
            intro hab; subst hab
            exact hm (h2 _ ha).1
          · rw [List.mem_append] at hω
            rcases hω with hω | hω
            · obtain ⟨a, b⟩ := h2 ω hω
              exact ⟨by rw [htk]; simp [a], b⟩
            · simp at hω; subst hω
              exact ⟨by rw [htk]; simp, hR⟩
        · simp only [hR, if_false]
          refine ⟨h1, fun ω hω => ?_⟩
          obtain ⟨a, b⟩ := h2 ω hω
          exact ⟨by rw [htk]; simp [a], b⟩

theorem nikAcc_complete {n : ℕ} (S : List (Word n)) (Rk : Word n → Prop) :
    ∀ t ω, ω ∈ S.take t → Rk ω → ω ∈ nikAcc S Rk t
  | 0, ω, h, _ => by simp at h
  | t+1, ω, h, hR => by
    simp only [nikAcc]
    cases hS : S[t]? with
    | none =>
      have : S.take (t+1) = S.take t := by
        rw [List.take_of_length_le]; rw [List.take_of_length_le]
        all_goals simp_all [List.getElem?_eq_none_iff]; try omega
      exact nikAcc_complete S Rk t ω (this ▸ h) hR
    | some ω0 =>
      simp only
      have htk : S.take (t+1) = S.take t ++ [ω0] := by
        rw [List.take_add_one, hS]; rfl
      rw [htk] at h
      by_cases hm : ω0 ∈ S.take t
      · simp only [hm, ite_true]
        rcases List.mem_append.mp h with h | h
        · exact nikAcc_complete S Rk t ω h hR
        · simp at h; subst h; exact nikAcc_complete S Rk t ω hm hR
      · simp only [hm, ite_false]
        rcases List.mem_append.mp h with h | h
        · have := nikAcc_complete S Rk t ω h hR
          by_cases hR0 : Rk ω0 <;> simp [hR0, this]
        · simp at h; subst h; simp [hR]

theorem nikItems_append {n : ℕ} (p : ℕ) (l : List (Word n)) (ω : Word n) :
    nikItems p (l ++ [ω]) = nikItems p l ++ [(p : ℤ), (h2Q3WordCode ω : ℤ)] := by
  simp [nikItems]

theorem nikItems_length {n : ℕ} (p : ℕ) (l : List (Word n)) : (nikItems p l).length = 2*l.length := by
  induction l with
  | nil => simp [nikItems]
  | cons a l ih => simp [nikItems] at ih ⊢; omega

open Classical in
theorem nikW_step_emit {n : ℕ} (μ : ℕ → ℤ) (S : List (Word n)) (Rk : Word n → Prop) (ws out p j : ℕ)
    (ω : Word n) (hS : S[j]? = some ω)
    (hnm : h2Q3WordCode ω ∉ (S.take j).map h2Q3WordCode) (hR : Rk ω)
    (hdis : ws+5^n ≤ out) :
    Function.update (Function.update (Function.update (nikWMem μ S Rk ws out p j)
        (out+2*(nikAcc S Rk j).length) (p : ℤ))
        (out+2*(nikAcc S Rk j).length+1) (h2Q3WordCode ω : ℤ))
        (ws+h2Q3WordCode ω) 1 = nikWMem μ S Rk ws out p (j+1) := by
  have hlt := h2Q3S_code_lt ω
  have hmem : ω ∉ S.take j := fun h => hnm (List.mem_map_of_mem h)
  have hacc : nikAcc S Rk (j+1) = nikAcc S Rk j ++ [ω] := by
    simp [nikAcc, hS, hmem, hR]
  have htk : S.take (j+1) = S.take j ++ [ω] := by rw [List.take_add_one, hS]; rfl
  have hlen := nikItems_length p (nikAcc S Rk j)
  funext z
  simp only [nikWMem, hacc, htk, nikItems_append, List.map_append, List.mem_append,
    List.length_append, List.length_singleton, Function.update_apply]
  by_cases h1 : z = ws + h2Q3WordCode ω
  · subst h1
    have : ws ≤ ws + h2Q3WordCode ω ∧ ws + h2Q3WordCode ω < ws + 5^n := by omega
    simp [this]
  · by_cases h2 : z = out + 2 * (nikAcc S Rk j).length + 1
    · subst h2
      have : ¬ (ws ≤ out + 2 * (nikAcc S Rk j).length + 1 ∧ out + 2 * (nikAcc S Rk j).length + 1 < ws + 5^n) := by omega
      have h3 : out ≤ out + 2 * (nikAcc S Rk j).length + 1 ∧ out + 2 * (nikAcc S Rk j).length + 1 < out + 2 * ((nikAcc S Rk j).length + 1) := by omega
      simp only [if_neg h1, if_pos rfl, this, h3, if_false, and_self, if_true]
      rw [List.getD_append_right _ _ _ _ (by omega)]
      have e : out + 2 * (nikAcc S Rk j).length + 1 - out - 2 * (nikAcc S Rk j).length = 1 := by omega
      simp [hlen, e]
    · by_cases h3 : z = out + 2 * (nikAcc S Rk j).length
      · subst h3
        have : ¬ (ws ≤ out + 2 * (nikAcc S Rk j).length ∧ out + 2 * (nikAcc S Rk j).length < ws + 5^n) := by omega
        have h4 : out ≤ out + 2 * (nikAcc S Rk j).length ∧ out + 2 * (nikAcc S Rk j).length < out + 2 * ((nikAcc S Rk j).length + 1) := by omega
        simp only [if_neg h1, if_neg h2, if_pos rfl, this, h4, if_false, and_self, if_true]
        rw [List.getD_append_right _ _ _ _ (by omega)]
        have e : out + 2 * (nikAcc S Rk j).length - out - 2 * (nikAcc S Rk j).length = 0 := by omega
        simp [hlen, e]
      · simp only [if_neg h1, if_neg h2, if_neg h3]
        by_cases ht : ws ≤ z ∧ z < ws + 5^n
        · have hc : z - ws ∈ List.map h2Q3WordCode [ω] ↔ False := by simp; omega
          simp only [if_pos ht, hc, or_false]
        · by_cases ho : out ≤ z ∧ z < out + 2 * (nikAcc S Rk j).length
          · have ho' : out ≤ z ∧ z < out + 2 * ((nikAcc S Rk j).length + 1) := by omega
            simp only [if_neg ht, if_pos ho, if_pos ho']
            rw [List.getD_append _ _ _ _ (by omega)]
          · have ho' : ¬ (out ≤ z ∧ z < out + 2 * ((nikAcc S Rk j).length + 1)) := by omega
            simp only [if_neg ht, if_neg ho, if_neg ho']

open Classical in
theorem nikW_step_skip {n : ℕ} (μ : ℕ → ℤ) (S : List (Word n)) (Rk : Word n → Prop) (ws out p j : ℕ)
    (ω : Word n) (hS : S[j]? = some ω) (hskip : ω ∈ S.take j ∨ ¬ Rk ω) (a b : ℤ) :
    Function.update (Function.update (Function.update (nikWMem μ S Rk ws out p j)
        (ws+h2Q3WordCode ω) a) (ws+h2Q3WordCode ω) b) (ws+h2Q3WordCode ω) 1 =
      nikWMem μ S Rk ws out p (j+1) := by
  have hlt := h2Q3S_code_lt ω
  have hacc : nikAcc S Rk (j+1) = nikAcc S Rk j := by
    by_cases hm : ω ∈ S.take j
    · simp [nikAcc, hS, hm]
    · have hR : ¬ Rk ω := hskip.resolve_left hm
      simp [nikAcc, hS, hm, hR]
  have htk : S.take (j+1) = S.take j ++ [ω] := by rw [List.take_add_one, hS]; rfl
  simp only [Function.update_idem]
  funext z
  simp only [nikWMem, hacc, htk, List.map_append, List.mem_append, Function.update_apply]
  by_cases h1 : z = ws + h2Q3WordCode ω
  · subst h1
    have : ws ≤ ws + h2Q3WordCode ω ∧ ws + h2Q3WordCode ω < ws + 5^n := by omega
    simp [this]
  · simp only [if_neg h1]
    by_cases ht : ws ≤ z ∧ z < ws + 5^n
    · have hc : z - ws ∈ List.map h2Q3WordCode [ω] ↔ False := by simp; omega
      simp only [if_pos ht, hc, or_false]
    · simp only [if_neg ht]

open Classical in
theorem nikW_step_skip1 {n : ℕ} (μ : ℕ → ℤ) (S : List (Word n)) (Rk : Word n → Prop) (ws out p j : ℕ)
    (ω : Word n) (hS : S[j]? = some ω) (hskip : ω ∈ S.take j ∨ ¬ Rk ω) :
    Function.update (nikWMem μ S Rk ws out p j) (ws+h2Q3WordCode ω) 1 =
      nikWMem μ S Rk ws out p (j+1) := by
  have := nikW_step_skip μ S Rk ws out p j ω hS hskip 0 0
  simpa [Function.update_idem] using this

open Classical in
theorem nikAcc_skip {n : ℕ} (S : List (Word n)) (Rk : Word n → Prop) (j : ℕ) (ω : Word n)
    (hS : S[j]? = some ω) (hskip : ω ∈ S.take j ∨ ¬ Rk ω) : nikAcc S Rk (j+1) = nikAcc S Rk j := by
  by_cases hm : ω ∈ S.take j
  · simp [nikAcc, hS, hm]
  · have hR : ¬ Rk ω := hskip.resolve_left hm
    simp [nikAcc, hS, hm, hR]

open Classical in
theorem nikAcc_emit {n : ℕ} (S : List (Word n)) (Rk : Word n → Prop) (j : ℕ) (ω : Word n)
    (hS : S[j]? = some ω) (hm : ω ∉ S.take j) (hR : Rk ω) :
    nikAcc S Rk (j+1) = nikAcc S Rk j ++ [ω] := by
  simp [nikAcc, hS, hm, hR]

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2b: the `route` predicate
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- `route(u, wi, p, q, ω)`: addresses of `cnt0`, `cnt1` and `shell0`. -/
def h2q3sRouteBody (c0 c1 s0 : ℕ) : Stmt :=
  .set 5 (M (v 0)) ;; .set 6 (M (v 0 +' k 2)) ;; .set 7 (M (v 0 +' k 4)) ;;
  .set 8 (M (v 7 +' v 2 *' (v 6 +' k 2))) ;; .set 9 (M (v 0 +' k 3)) ;;
  .call c0 [v 4, k 0, v 8, k 0, v 5] 10 ;;
  .call c1 [v 3, v 4, k 0, k 0, v 5] 11 ;;
  .call s0 [v 0, v 1, v 3, v 4, k 0, k 0, v 9, k 1, k 1] 12 ;;
  .set 13 (k 0) ;;
  h2q3sAndEq [(10, 13), (11, 13), (12, 13)]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3sBad_zero_iff {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (q ω : Word U.n)
    (dd : ℕ) (hd : dd < U.L+1) :
    h2q3sBad h2q3sG0 (h2Q3WordCode ω) 0 0 U.n A.j 1 1
        (h2q3sExt ρ) (h2q3sExt A.w) (h2q3sExt (fun d => h2Q3Mask (U.shell q d))) dd = 0 ↔
      (A.j ≤ dd → resolvedIn (U.shell q ⟨dd, hd⟩) ω = ρ ⟨dd, hd⟩ + A.w ⟨dd, hd⟩) := by
  unfold h2q3sBad
  simp only [h2q3sExt, hd, dite_true, one_mul]
  rw [h2q3sK0]
  unfold resolvedIn
  generalize ((U.shell q ⟨dd, hd⟩).filter (fun i => ω i ≠ none)).card = c
  generalize ρ ⟨dd, hd⟩ + A.w ⟨dd, hd⟩ = e
  by_cases hj : A.j ≤ dd <;> by_cases he : c = e <;> simp [hj, he]

/-- The route predicate as three counts. -/
theorem h2q3sRoute_iff {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre)
    (q ω : Word U.n) :
    (h2q3sS h2q3sG0 (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased p)) 0 U.n = 0 ∧
      h2q3sS h2q3sG1 (h2Q3WordCode q) (h2Q3WordCode ω) 0 0 U.n = 0 ∧
      ∑ dd ∈ Finset.range (U.L+1), h2q3sBad h2q3sG0 (h2Q3WordCode ω) 0 0 U.n A.j 1 1
        (h2q3sExt ρ) (h2q3sExt A.w) (h2q3sExt (fun d => h2Q3Mask (U.shell q d))) dd = 0) ↔
    A.RouteOK ρ p q ω := by
  rw [h2q3sK0, h2q3sK1, h2q3sBadSum_zero_iff]
  unfold UnitAct.RouteOK MixDescends
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h i hi; by_contra hn; exact h hi hn
    · intro h i hi hn; exact hn (h i hi)
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h i l hq
      by_contra hn
      refine h (Finset.mem_univ i) ⟨by simp [hq], ?_⟩
      intro heq; apply hn; rw [heq, hq]
    · intro h i _ ⟨h1, h2⟩
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp h1
      exact h2 (by rw [h i l hl, hl])
  · constructor
    · intro h d hd
      exact (h2q3sBad_zero_iff A ρ q ω d.val d.2).mp (h d.val d.2) hd
    · intro h dd hdd
      exact (h2q3sBad_zero_iff A ρ q ω dd hdd).mpr (fun hj => h ⟨dd, hdd⟩ hj)

theorem h2q3sRoute_imeets {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} {u top wi rAddr c0 c1 s0 : ℕ}
    (hU : H2Q3SUnitLim U lim d 2) (hC : H2Q3SCtxAt U A ρ μ r u top)
    (hW : H2Q3SWiAt U A μ r wi) (htop : top ≤ wi) (hwi : wi + 5^U.n*(U.L+3) ≤ lim.space)
    (hb : ∀ d : Fin (U.L+1), ρ d ≤ U.n ∧ A.w d ≤ U.n)
    (hR : P[rAddr]? = some (h2q3sRouteBody c0 c1 s0))
    (h0 : P[c0]? = some (h2q3sCntBody h2q3sT0)) (h1 : P[c1]? = some (h2q3sCntBody h2q3sT1))
    (hs0 : P[s0]? = some (h2q3sShellBody c0)) (p : A.Pre) (q ω : Word U.n) :
    IMeets lim P rAddr d [(u : ℤ), (wi : ℤ), (p.val : ℤ), h2Q3SC q, h2Q3SC ω] μ r
      (5000*((U.n+1)*(U.L+2)))
      (fun ret μ' r' => ret = (if A.RouteOK ρ p q ω then 1 else 0) ∧ μ' = μ ∧ r ⊆ r') := by
  obtain ⟨hS, hdep, hword⟩ := hU
  obtain ⟨w5, w2, wn, wbig, wn1, wL, w4⟩ := h2q3s_limFacts hword
  have h100 := hS.const_le
  have hsp := hS.space_le
  obtain ⟨catJ, mn, mh, mL, mj, mcat, hspan, htopc, hcell, hcat⟩ := h2q3sCtx_facts hC
  have hdata := h2q3sShellData_mk q hb hC hW
  obtain ⟨pm, pr, ptop⟩ := hcat p
  have hcq : h2Q3WordCode q < 5^U.n := h2Q3S_code_lt q
  have hE : wi + h2Q3WordCode q*(U.L+3) + U.L + 3 ≤ lim.space := by
    have : (h2Q3WordCode q + 1)*(U.L+3) ≤ 5^U.n*(U.L+3) := Nat.mul_le_mul_right _ hcq
    nlinarith
  have hCW : h2Q3SCtxW U.L = 11 + 3*(U.L+1) := rfl
  have hu : u + 12 + U.L + U.L + 1 < lim.space := by omega
  have hZ : 2 ≤ (U.n+1)*(U.L+2) := by nlinarith
  have hnZ : U.n + 1 ≤ (U.n+1)*(U.L+2) := Nat.le_mul_of_pos_right _ (by omega)
  have e3 : 1000*(U.n+1)*(U.L+2) = 1000*((U.n+1)*(U.L+2)) := by ring
  have rspan : ∀ a, a < 11 + 3*(U.L+1) → ((u+a : ℕ) : ℤ) ∈ r := hspan
  have hn0 : (0 : ℕ) < 5^U.n := by positivity
  have hn02 : (0 : ℕ) < 2^U.n := by positivity
  have hcnt0 : ∀ d', H2q3sCntAt lim P c0 h2q3sG0 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm0 hS) w5 w2 wn1 h0
  have hcnt1 : ∀ d', H2q3sCntAt lim P c1 h2q3sG1 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm1 hS) w5 w2 wn1 h1
  have hcq' : h2Q3WordCode ω < 5^U.n := h2Q3S_code_lt ω
  have hmE : h2Q3Mask (A.erased p) < 2^U.n := h2Q3S_mask_lt _
  generalize (U.n+1)*(U.L+2) = Z at hZ hnZ e3 ⊢
  refine IMeets.of_body hR ?_
  unfold h2q3sRouteBody
  -- loads
  refine IEnds.setLdP2b (σ := ⟨frame [(u : ℤ), (wi : ℤ), (p.val : ℤ), h2Q3SC q, h2Q3SC ω], μ⟩) u rfl
    (by simp [Expr.Safe]) (by simp [Expr.val, frame]) (by omega) (by simpa using rspan 0 (by omega))
    (by simp [Expr.cost] <;> omega) ?_
  intro σ1 a5 k1 m1
  have a5' : σ1.loc 5 = U.n := by rw [a5]; exact mn
  have b0 : σ1.loc 0 = u := by rw [k1 0 (by norm_num)]; simp [frame]
  refine IEnds.setLdP2b (u+2) rfl (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, b0] <;> omega)
    (by simp [Expr.val, Op.eval, b0]) (by omega) (by simpa using rspan 2 (by omega))
    (by simp [Expr.cost] <;> omega) ?_
  intro σ2 a6 k2 m2
  have a6' : σ2.loc 6 = U.L := by rw [a6, m1]; exact mL
  have c0' : σ2.loc 0 = u := by rw [k2 0 (by norm_num), b0]
  refine IEnds.setLdP2b (u+4) rfl (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, c0'] <;> omega)
    (by simp [Expr.val, Op.eval, c0']) (by omega) (by simpa using rspan 4 (by omega))
    (by simp [Expr.cost] <;> omega) ?_
  intro σ3 a7 k3 m3
  have a7' : σ3.loc 7 = catJ := by rw [a7, m2, m1]; exact mcat
  have d2 : σ3.loc 2 = p.val := by
    rw [k3 2 (by norm_num), k2 2 (by norm_num), k1 2 (by norm_num)]; simp [frame]
  have d6 : σ3.loc 6 = U.L := by rw [k3 6 (by norm_num), a6']
  have hq : (p.val : ℤ) * ((U.L : ℤ) + 2) = ((p.val*(U.L+2) : ℕ) : ℤ) := by push_cast; ring
  refine IEnds.setLdP2b (catJ + p.val*(U.L+2)) rfl ?_ ?_ (by omega) pr (by simp [Expr.cost] <;> omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, a7', d2, d6, hq]
    refine ⟨trivial, ⟨trivial, ⟨trivial, ?_, ?_⟩, ?_⟩, ?_⟩ <;> (try rw [abs_le]) <;>
      push_cast <;> omega
  · simp only [Expr.val, Op.eval, a7', d2, d6, hq]; push_cast; ring
  intro σ4 a8 k4 m4
  have a8' : σ4.loc 8 = ((h2Q3Mask (A.erased p) : ℕ) : ℤ) := by
    rw [a8, m3, m2, m1]; exact pm
  have e0 : σ4.loc 0 = u := by rw [k4 0 (by norm_num), k3 0 (by norm_num), c0']
  refine IEnds.setLdP2b (u+3) rfl (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, e0] <;> omega)
    (by simp [Expr.val, Op.eval, e0]) (by omega) (by simpa using rspan 3 (by omega))
    (by simp [Expr.cost] <;> omega) ?_
  intro σ5 a9 k5 m5
  have mm5 : σ5.mem = μ := by rw [m5, m4, m3, m2, m1]
  have a9' : σ5.loc 9 = A.j := by rw [a9, m4, m3, m2, m1]; exact mj
  have f1 : σ5.loc 1 = wi := by
    rw [k5 1 (by norm_num), k4 1 (by norm_num), k3 1 (by norm_num), k2 1 (by norm_num),
      k1 1 (by norm_num)]; simp [frame]
  have f3 : σ5.loc 3 = h2Q3WordCode q := by
    rw [k5 3 (by norm_num), k4 3 (by norm_num), k3 3 (by norm_num), k2 3 (by norm_num),
      k1 3 (by norm_num)]; simp [frame]
  have f4 : σ5.loc 4 = h2Q3WordCode ω := by
    rw [k5 4 (by norm_num), k4 4 (by norm_num), k3 4 (by norm_num), k2 4 (by norm_num),
      k1 4 (by norm_num)]; simp [frame]
  have f0 : σ5.loc 0 = u := by rw [k5 0 (by norm_num), e0]
  have f5 : σ5.loc 5 = U.n := by
    rw [k5 5 (by norm_num), k4 5 (by norm_num), k3 5 (by norm_num), k2 5 (by norm_num), a5']
  have f8 : σ5.loc 8 = ((h2Q3Mask (A.erased p) : ℕ) : ℤ) := by rw [k5 8 (by norm_num), a8']
  have hcw : ((h2Q3WordCode ω : ℕ) : ℤ) ≤ lim.word := by
    have : h2Q3WordCode ω ≤ 5^(U.n+1) := by
      have : 5^U.n ≤ 5^(U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact le_trans (by exact_mod_cast this) w5
  have hcwq : ((h2Q3WordCode q : ℕ) : ℤ) ≤ lim.word := by
    have : h2Q3WordCode q ≤ 5^(U.n+1) := by
      have : 5^U.n ≤ 5^(U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact le_trans (by exact_mod_cast this) w5
  have hmw : ((h2Q3Mask (A.erased p) : ℕ) : ℤ) ≤ lim.word := by
    have : h2Q3Mask (A.erased p) ≤ 2^(U.n+1) := by
      have : 2^U.n ≤ 2^(U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact le_trans (by exact_mod_cast this) w2
  have hlw : (0 : ℤ) ≤ lim.word := by omega
  -- call 1
  have hc1 := hcnt0 (d+1) μ r (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased p)) 0 hcq' hn0 hmE hn02
  refine IEnds.callSP2b (x := 10) (by rw [mm5]; exact hc1) ?_ ?_ ?_ (by omega) ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      simp [Expr.Safe, Expr.val, f4, f8, f5, abs_le] <;> omega
  · simp [Expr.val, f4, f8, f5]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl
  · simp [Expr.cost]; omega
  rintro ret μ' r' ⟨hret6, hμ6, hr6⟩
  subst μ' r'
  intro σ6 g10' k6 m6
  have g10 := g10'.trans hret6
  have mm6 : σ6.mem = μ := m6
  have h3 : σ6.loc 3 = h2Q3WordCode q := by rw [k6 3 (by norm_num), f3]
  have h4 : σ6.loc 4 = h2Q3WordCode ω := by rw [k6 4 (by norm_num), f4]
  have h5 : σ6.loc 5 = U.n := by rw [k6 5 (by norm_num), f5]
  have h0 : σ6.loc 0 = u := by rw [k6 0 (by norm_num), f0]
  have h1 : σ6.loc 1 = wi := by rw [k6 1 (by norm_num), f1]
  have h9 : σ6.loc 9 = A.j := by rw [k6 9 (by norm_num), a9']
  -- call 2
  have hc2 := hcnt1 (d+1) μ r (h2Q3WordCode q) (h2Q3WordCode ω) 0 0 (h2Q3S_code_lt q) hcq' hn02 hn02
  refine IEnds.callSP2b (x := 11) (by rw [mm6]; exact hc2) ?_ ?_ ?_ (by omega) ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      simp [Expr.Safe, Expr.val, h3, h4, h5, abs_le] <;> omega
  · simp [Expr.val, h3, h4, h5]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl
  · simp [Expr.cost]; omega
  rintro ret μ' r' ⟨hret7, hμ7, hr7⟩
  subst μ' r'
  intro σ7 g11' k7 m7
  have g11 := g11'.trans hret7
  have mm7 : σ7.mem = μ := m7
  have i3 : σ7.loc 3 = h2Q3WordCode q := by rw [k7 3 (by norm_num), h3]
  have i4 : σ7.loc 4 = h2Q3WordCode ω := by rw [k7 4 (by norm_num), h4]
  have i0 : σ7.loc 0 = u := by rw [k7 0 (by norm_num), h0]
  have i1 : σ7.loc 1 = wi := by rw [k7 1 (by norm_num), h1]
  have i9 : σ7.loc 9 = A.j := by rw [k7 9 (by norm_num), h9]
  have i10 : σ7.loc 10 = ((h2q3sS h2q3sG0 (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased p)) 0 U.n : ℕ) : ℤ) := by
    rw [k7 10 (by norm_num), g10]
  -- call 3
  have hjw : (A.j : ℤ) ≤ lim.word := by
    have := A.hj
    push_cast at wL
    omega
  have hc3 := h2q3sShell_imeets (addr := s0) (cnt := c0) (gf := h2q3sG0) (u := u) (wi := wi)
    (qc := h2Q3WordCode q) (E := wi + h2Q3WordCode q*(U.L+3)) (X := h2Q3WordCode ω) (Y := 0)
    (M2 := 0) (lo := A.j) (a1 := 1) (a2 := 1) (n := U.n) (L := U.L) (d := d+1) hS hs0
    (hcnt0 (d+1+1)) (by omega) hcq' hn0 hn02 le_rfl le_rfl wn rfl (by omega) hu
    (h2q3sShellData_mk q hb hC hW) mn mL (by simpa using rspan 0 (by omega))
    (by simpa using rspan 2 (by omega))
  refine IEnds.callSP2b (x := 12) (by rw [mm7]; exact hc3) ?_ ?_ ?_ (by omega) ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Expr.Safe, Expr.val, i0, i1, i3, i4, i9, abs_le] <;> omega
  · simp [Expr.val, i0, i1, i3, i4, i9]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl
  · simp [Expr.cost]; omega
  rintro ret μ' r' ⟨hret8, hμ8, hr8⟩
  subst μ' r'
  intro σ8 g12' k8 m8
  have g12 := g12'.trans hret8
  have mm8 : σ8.mem = μ := m8
  have j10 : σ8.loc 10 = ((h2q3sS h2q3sG0 (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased p)) 0 U.n : ℕ) : ℤ) := by
    rw [k8 10 (by norm_num), i10]
  have j11 : σ8.loc 11 = ((h2q3sS h2q3sG1 (h2Q3WordCode q) (h2Q3WordCode ω) 0 0 U.n : ℕ) : ℤ) := by
    rw [k8 11 (by norm_num), g11]
  refine IEnds.setSP2b 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]; omega) ?_
  intro σ9 g13 k9 m9
  refine (h2q3sAndEq_iends hS [(10, 13), (11, 13), (12, 13)] (σ := σ9) (r := r)).mono
    (by simp [Expr.cost]; omega) ?_
  rintro σ' r' ⟨h0', -, hm, rfl⟩
  refine ⟨?_, ?_, subset_rfl⟩
  · rw [h0']
    have e10 : σ9.loc 10 = σ8.loc 10 := k9 10 (by norm_num)
    have e11 : σ9.loc 11 = σ8.loc 11 := k9 11 (by norm_num)
    have e12 : σ9.loc 12 = ((∑ dd ∈ Finset.range (U.L+1), h2q3sBad h2q3sG0 (h2Q3WordCode ω) 0 0
        U.n A.j 1 1 (h2q3sExt ρ) (h2q3sExt A.w) (h2q3sExt (fun d => h2Q3Mask (U.shell q d))) dd : ℕ) : ℤ) := by
      rw [k9 12 (by norm_num), g12]
    have hiff := h2q3sRoute_iff A ρ p q ω
    by_cases hok : A.RouteOK ρ p q ω
    · have := hiff.mpr hok
      rw [if_pos hok, if_pos]
      intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl <;> simp [g13, e10, e11, e12, j10, j11, this.1, this.2.1, this.2.2]
    · rw [if_neg hok, if_neg]
      intro hall
      apply hok; apply hiff.mp
      have a := hall (10, 13) (by simp)
      have b := hall (11, 13) (by simp)
      have c := hall (12, 13) (by simp)
      simp only [g13, e10, e11, e12, j10, j11] at a b c
      exact ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast c⟩
  · rw [hm, m9, m8]

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates
-/

end
