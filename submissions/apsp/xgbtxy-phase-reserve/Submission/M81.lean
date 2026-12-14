import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Submission.M112
import Submission.M4
import Submission.M6
import Submission.M70
import Submission.M73
import Submission.M75
import Submission.M76
import Submission.M78
import Submission.M79
import Submission.M82
import Submission.M84

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw bands: the setup of the band source (part Src)

Reads `n, s, p` from the pass context, computes `M, k, c = clog₄ p` and the powers
`side = 2^c`, `S = 2^M`, `2^k`, the table sizes, the guarded start `j₀`, `ss`, `inner`, and the
sign data `mu, off, neg`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- The setup code. Locals: `8 stop, 9 n, 10 s, 11 p, 12 M, 13 T, 14 k, 15 c, 16 side, 17 S, 18 S²,
19 2^k, 21 W, 22 size, 23 band, 24 j₀, 25 ss, 26 inner, 27 mu, 28 off, 29 neg, 35 rt+1`. -/
def l2wbvSrcSetupA (pClog pCeil : ℕ) : Stmt :=
  .set 8 (M (v 0 +' k 10)) ;;
  .set 9 (M (v 8)) ;; .set 10 (M (v 8 +' k 5)) ;; .set 11 (M (v 8 +' k 6)) ;;
  .call pClog [v 10, v 11] 12 ;; .call pCeil [v 12] 13 ;; .set 14 (v 13 -' v 12) ;;
  .call pClog [k 1, v 11] 15 ;; .skip

def l2wbvSrcSetupB : Stmt :=
  .set 16 (k 1) ;; Stmt.for 50 (v 15) (.set 16 (v 16 *' k 2)) ;;
  .set 17 (k 1) ;; Stmt.for 50 (v 12) (.set 17 (v 17 *' k 2)) ;;
  .set 18 (v 17 *' v 17) ;;
  .set 19 (k 1) ;; Stmt.for 50 (v 14) (.set 19 (v 19 *' k 2)) ;;
  .set 21 (v 19 *' v 19 *' v 2) ;;
  .set 22 (v 21 *' v 18) ;;
  .ite (v 3 =' k 1) (.set 23 (v 5)) (.set 23 (v 4))

def l2wbvSrcSetupC : Stmt :=
  .ite (.lt (v 15) (v 14 +' k 1))
    (.ite (.lt (v 23) (v 9 *' v 16))
      (.set 25 (k 1) ;; Stmt.for 50 (v 14 +' v 14 -' v 15) (.set 25 (v 25 *' k 2)) ;;
        .set 24 (v 23 *' v 2 *' v 25))
      (.set 24 (v 9)))
    (.set 24 (v 9)) ;;
  .ite (.lt (v 6) (v 9))
    (.set 25 (v 6 *' v 10) ;;
      .ite (.lt (v 25) (v 9))
        (.ite (.lt (v 10) (v 9 -' v 25)) (.set 26 (v 10)) (.set 26 (v 9 -' v 25)))
        (.set 26 (k 0)))
    (.set 25 (k 0) ;; .set 26 (k 0))

def l2wbvSrcSetupD : Stmt :=
  .ite (v 3 =' k 1)
    (.set 27 (v 16) ;; .set 28 (v 9 *' v 9) ;; .set 29 (k 1))
    (.set 27 (k 1) ;; .set 28 (k 0) ;; .set 29 (k 0)) ;;
  .set 35 (v 1 +' k 1)

def l2wbvSrcSetup (pClog pCeil : ℕ) : Stmt :=
  l2wbvSrcSetupA pClog pCeil ;; l2wbvSrcSetupB ;; l2wbvSrcSetupC ;; l2wbvSrcSetupD

macro "lc" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp (disch := omega) only [$ts,*])

/-- Facts after phase A. -/
def SrcF1 (lay rt B : ℕ) (w : ℤ) (bL bR slab g n s p M kk c : ℕ) (mem : ℕ → ℤ) (σ : State) : Prop :=
  σ.mem = mem ∧ σ.loc 0 = (lay : ℤ) ∧ σ.loc 1 = (rt : ℤ) ∧ σ.loc 2 = (B : ℤ) ∧ σ.loc 3 = w ∧
  σ.loc 4 = (bL : ℤ) ∧ σ.loc 5 = (bR : ℤ) ∧ σ.loc 6 = (slab : ℤ) ∧ σ.loc 7 = (g : ℤ) ∧
  σ.loc 9 = (n : ℤ) ∧ σ.loc 10 = (s : ℤ) ∧ σ.loc 11 = (p : ℤ) ∧ σ.loc 12 = (M : ℤ) ∧
  σ.loc 14 = (kk : ℤ) ∧ σ.loc 15 = (c : ℤ)

/-- Facts after phase B. -/
def SrcF2 (B bL bR : ℕ) (w : ℤ) (M kk c : ℕ) (σ : State) : Prop :=
  σ.loc 16 = ((2^c : ℕ) : ℤ) ∧
  σ.loc 17 = ((2^M : ℕ) : ℤ) ∧ σ.loc 18 = ((2^M*2^M : ℕ) : ℤ) ∧ σ.loc 19 = ((2^kk : ℕ) : ℤ) ∧
  σ.loc 21 = ((2^kk*2^kk*B : ℕ) : ℤ) ∧ σ.loc 22 = ((2^kk*2^kk*B*(2^M*2^M) : ℕ) : ℤ) ∧
  σ.loc 23 = (((if w = 1 then bR else bL : ℕ)) : ℤ)

set_option maxHeartbeats 64000000 in
theorem l2wbv_src_phaseA {lim : Limits} {P : Program} {d pClog pCeil : ℕ}
    (hC : P[pClog]? = some pcClog4Body) (hCe : P[pCeil]? = some pcCeilBody) (hd : d < lim.depth)
    {mem : ℕ → ℤ} {live : Set ℤ} (lay rt B : ℕ) (w : ℤ) (bL bR slab g stop n s p M kk W0 : ℕ)
    (hMd : M = Nat.clog 4 (s*p)) (hT : ∀ j, j < M+kk ↔ 1000*j < 10107*M)
    (hstop : mem (lay+10) = (stop : ℤ)) (hl10 : ((lay+10 : ℕ) : ℤ) ∈ live)
    (c0 : mem stop = (n : ℤ)) (c5 : mem (stop+5) = (s : ℤ)) (c6 : mem (stop+6) = (p : ℤ))
    (lc0 : ((stop : ℕ) : ℤ) ∈ live) (lc5 : ((stop+5 : ℕ) : ℤ) ∈ live) (lc6 : ((stop+6 : ℕ) : ℤ) ∈ live)
    (hsp1 : lay+10 < lim.space) (hsp2 : stop+6 < lim.space) (hp : 0 < p)
    (hWn : ∀ z : ℕ, z ≤ W0 → (z : ℤ) ≤ lim.word)
    (hW0 : 20000 ≤ W0) (hnW : n ≤ W0) (hsW : s ≤ W0) (hpW : p ≤ W0) (hlayW : lay+10 ≤ W0)
    (hstopW : stop+6 ≤ W0) (hpowM : 4^M ≤ W0) (hpowc : 4^(Nat.clog 4 p) ≤ W0)
    (hrtW : rt+1 ≤ W0)
    (hs1 : 1 ≤ s) (hck : Nat.clog 4 p ≤ kk) (hbT : 1000*(M+kk)+1000 ≤ W0) (hbN : 10107*M ≤ W0) :
    IEnds lim P d (l2wbvSrcSetupA pClog pCeil)
      ⟨frame [(lay : ℤ),(rt : ℤ),(B : ℤ),w,(bL : ℤ),(bR : ℤ),(slab : ℤ),(g : ℤ)],mem⟩ live (3000+100*(M+kk))
      (fun σ r' => live ⊆ r' ∧ SrcF1 lay rt B w bL bR slab g n s p M kk (Nat.clog 4 p) mem σ) := by
  unfold l2wbvSrcSetupA
  set σ0 : State := ⟨frame [(lay : ℤ),(rt : ℤ),(B : ℤ),w,(bL : ℤ),(bR : ℤ),(slab : ℤ),(g : ℤ)],mem⟩ with hσ0
  have f0 : σ0.loc 0 = (lay : ℤ) := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = (rt : ℤ) := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = (B : ℤ) := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = w := by simp [hσ0,frame]
  have f4 : σ0.loc 4 = (bL : ℤ) := by simp [hσ0,frame]
  have f5 : σ0.loc 5 = (bR : ℤ) := by simp [hσ0,frame]
  have f6 : σ0.loc 6 = (slab : ℤ) := by simp [hσ0,frame]
  have f7 : σ0.loc 7 = (g : ℤ) := by simp [hσ0,frame]
  have hW : ∀ z : ℕ, z ≤ 20000 → (z : ℤ) ≤ lim.word := fun z hz => hWn z (by omega)
  have hcl : Nat.clog 4 (s*p) = M := hMd.symm
  have hcl1 : Nat.clog 4 (1*p) = Nat.clog 4 p := by rw [one_mul]
  -- `8 := stop`
  refine IEnds.setG (x := 8) (ESR.load (w := (stop : ℤ)) (ESR.addN (ESR.var f0) (ESR.const (n := 10) (hW _ (by omega)))
    (hWn _ (by omega))) hsp1 hstop hl10) (by simp [Expr.cost] <;> omega) fun σ1 a1 o1 n1 => ?_
  -- `9 := n`
  refine IEnds.setG (x := 9) (ESR.load (w := (n : ℤ)) (ESR.var a1) (by omega) (by rw [n1]; exact c0) lc0)
    (by simp [Expr.cost] <;> omega) fun σ2 a2 o2 n2 => ?_
  have e8 : σ2.loc 8 = (stop : ℤ) := by lc [o2, a1]
  -- `10 := s`, `11 := p`
  refine IEnds.setG (x := 10) (ESR.load (w := (s : ℤ)) (ESR.addN (ESR.var e8) (ESR.const (n := 5) (hW _ (by omega)))
    (hWn _ (by omega))) (by omega) (by rw [n2,n1]; exact c5) lc5) (by simp [Expr.cost] <;> omega) fun σ3 a3 o3 n3 => ?_
  have e8' : σ3.loc 8 = (stop : ℤ) := by lc [o3, o2, a1]
  refine IEnds.setG (x := 11) (ESR.load (w := (p : ℤ)) (ESR.addN (ESR.var e8') (ESR.const (n := 6) (hW _ (by omega)))
    (hWn _ (by omega))) (by omega) (by rw [n3,n2,n1]; exact c6) lc6) (by simp [Expr.cost] <;> omega) fun σ4 a4 o4 n4 => ?_
  have m4 : σ4.mem = mem := by rw [n4,n3,n2,n1]
  have l10 : σ4.loc 10 = (s : ℤ) := by lc [o4, a3]
  have l11 : σ4.loc 11 = (p : ℤ) := a4
  -- `12 := M`
  have hspW : 4^M ≤ W0 := hpowM
  have hclog := l2_clog_imeets (lim := lim) (P := P) (d := d+1) (μ := σ4.mem) (r := live) (s := s)
    (q := p) (B := W0) hC (hWn _ le_rfl) (by rw [← hMd]; exact hpowM) (by omega)
  refine IEnds.callG (x := 12) hclog (.cons (ESR.var l10) (.cons (ESR.var l11) .nil)) hd
    (by simp [Expr.cost] <;> omega) fun ret μ' r1 ⟨c1,c2,c3⟩ σ5 a5 o5 n5 => ?_
  have a5' : σ5.loc 12 = (M : ℤ) := by rw [a5,c1,hMd]
  have m5 : σ5.mem = mem := by rw [n5,c2,m4]
  -- `13 := T`
  have hceil := l2wbk_ceil_imeets (lim := lim) (P := P) (d := d+1) (μ := σ5.mem) (r := r1) (M := M)
    (T := M+kk) (B := W0) hCe (hWn _ le_rfl) hT hbT hbN (by omega)
  refine IEnds.callG (x := 13) hceil (.cons (ESR.var a5') .nil) hd
    (by simp [Expr.cost] <;> omega) fun ret' μ'' r2 ⟨g1,g2,g3⟩ σ6 a6 o6 n6 => ?_
  have a6' : σ6.loc 13 = ((M+kk : ℕ) : ℤ) := by rw [a6,g1]
  have m6 : σ6.mem = mem := by rw [n6,g2,m5]
  -- `14 := k`
  have l12 : σ6.loc 12 = (M : ℤ) := by lc [o6, a5']
  refine IEnds.setG (x := 14) ((ESR.subN (ESR.var a6') (ESR.var l12) (by omega) (hWn _ (by omega))).l2wbrTo
    (z' := (kk : ℤ)) (by rw [Nat.add_sub_cancel_left])) (by simp [Expr.cost] <;> omega) fun σ7 a7 o7 n7 => ?_
  have m7 : σ7.mem = mem := by rw [n7,m6]
  -- `15 := c`
  have l11' : σ7.loc 11 = (p : ℤ) := by lc [o7, o6, o5, l11]
  have hclog1 := l2_clog_imeets (lim := lim) (P := P) (d := d+1) (μ := σ7.mem) (r := r2) (s := 1)
    (q := p) (B := W0) hC (hWn _ le_rfl) (by rw [one_mul]; exact hpowc) (by omega)
  refine IEnds.callG (x := 15) hclog1 (.cons (ESR.const (n := 1) (hW _ (by omega))) (.cons (ESR.var l11') .nil)) hd
    (by simp [Expr.cost, one_mul] <;> omega) fun ret'' μ3 r3 ⟨h1,h2,h3⟩ σ8 a8 o8 n8 => ?_
  refine IEnds.skip ?_
  have a8' : σ8.loc 15 = ((Nat.clog 4 p : ℕ) : ℤ) := by rw [a8,h1,one_mul]
  have m8 : σ8.mem = mem := by rw [n8,h2,m7]
  have hA : ∀ y, y < 8 → σ8.loc y = σ0.loc y := fun y hy => by lc [o8,o7,o6,o5,o4,o3,o2,o1]
  refine ⟨(c3.trans' (Set.Subset.refl _)).trans ?_,m8,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,a8'⟩
  · exact g3.trans h3
  · exact (hA 0 (by omega)).trans f0
  · exact (hA 1 (by omega)).trans f1
  · exact (hA 2 (by omega)).trans f2
  · exact (hA 3 (by omega)).trans f3
  · exact (hA 4 (by omega)).trans f4
  · exact (hA 5 (by omega)).trans f5
  · exact (hA 6 (by omega)).trans f6
  · exact (hA 7 (by omega)).trans f7
  · rw [show σ8.loc 9 = σ2.loc 9 by lc [o8,o7,o6,o5,o4,o3]]; exact a2
  · rw [show σ8.loc 10 = σ4.loc 10 by lc [o8,o7,o6,o5]]; exact l10
  · rw [show σ8.loc 11 = σ4.loc 11 by lc [o8,o7,o6,o5]]; exact l11
  · rw [show σ8.loc 12 = σ5.loc 12 by lc [o8,o7,o6]]; exact a5'
  · rw [show σ8.loc 14 = σ7.loc 14 by lc [o8]]; exact a7

set_option maxHeartbeats 64000000 in
theorem l2wbv_src_phaseB {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ}
    {B bL bR c M kk : ℕ} {w : ℤ}
    (h2 : σ.loc 2 = (B : ℤ)) (h3 : σ.loc 3 = w) (h4 : σ.loc 4 = (bL : ℤ)) (h5 : σ.loc 5 = (bR : ℤ))
    (h12 : σ.loc 12 = (M : ℤ)) (h14 : σ.loc 14 = (kk : ℤ)) (h15 : σ.loc 15 = (c : ℤ))
    (hw2c : ((2^c : ℕ) : ℤ) ≤ lim.word) (hw2M : ((2^M : ℕ) : ℤ) ≤ lim.word)
    (hw2k : ((2^kk : ℕ) : ℤ) ≤ lim.word)
    (hwB : (B : ℤ) ≤ lim.word) (hwM2 : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (hwk2 : ((2^kk*2^kk : ℕ) : ℤ) ≤ lim.word) (hwk2B : ((2^kk*2^kk*B : ℕ) : ℤ) ≤ lim.word)
    (hwS : ((2^kk*2^kk*B*(2^M*2^M) : ℕ) : ℤ) ≤ lim.word)
    (hwt : ((c+M+kk : ℕ) : ℤ) ≤ lim.word) (hw2 : (2 : ℤ) ≤ lim.word) :
    IEnds lim P d l2wbvSrcSetupB σ r (12*(c+M+kk)+200) (fun σ' r' => r' = r ∧
      SrcF2 B bL bR w M kk c σ' ∧ σ'.mem = σ.mem ∧ ∀ y, y < 16 → σ'.loc y = σ.loc y) := by
  have hW1 : (1 : ℤ) ≤ lim.word := by omega
  unfold l2wbvSrcSetupB
  refine IEnds.setG (x := 16) (ESR.const (n := 1) hW1 : ESR lim σ r (k 1) 1) (by simp [Expr.cost] <;> omega)
    fun σ1 a1 o1 n1 => ?_
  have e15 : σ1.loc 15 = (c : ℤ) := by rw [o1 15 (by omega)]; exact h15
  refine IEnds.seq _ (l2wbr_pow_iends (lim := lim) (P := P) (d := d) (r := r) (i := 50) (a := 16) (c := 2)
    (t := c) (hi := v 15) (by norm_num) (by norm_num) (by rw [a1]; simp)
    (fun τ hm ho => ESR.var (lim := lim) (r := r) ((ho 15 (by omega) (by omega)).trans e15 |>.trans rfl))
    hw2c (by exact_mod_cast le_trans (by omega) hwt)) ?_ (by simp [Expr.cost] <;> omega)
  rintro σ2 r2 ⟨b16,b50,bo2,bm2,hr2⟩
  subst r2
  have c1 : ∀ y, y < 16 → σ2.loc y = σ.loc y := fun y hy => by
    rw [bo2 y (by omega) (by omega), o1 y (by omega)]
  -- 17
  refine IEnds.setG (x := 17) (ESR.const (n := 1) hW1 : ESR lim σ2 r (k 1) 1) (by simp [Expr.cost] <;> omega)
    fun σ3 a3 o3 n3 => ?_
  have e12 : σ3.loc 12 = (M : ℤ) := by rw [o3 12 (by omega), c1 12 (by omega)]; exact h12
  refine IEnds.seq _ (l2wbr_pow_iends (lim := lim) (P := P) (d := d) (r := r) (i := 50) (a := 17) (c := 2)
    (t := M) (hi := v 12) (by norm_num) (by norm_num) (by rw [a3]; simp)
    (fun τ hm ho => ESR.var (lim := lim) (r := r) ((ho 12 (by omega) (by omega)).trans e12))
    hw2M (by exact_mod_cast le_trans (by omega) hwt)) ?_ (by simp [Expr.cost] <;> omega)
  rintro σ4 r4 ⟨b17,b50',bo4,bm4,hr4⟩
  subst r4
  have c2 : ∀ y, y < 16 → σ4.loc y = σ.loc y := fun y hy => by
    rw [bo4 y (by omega) (by omega)]
    rw [o3 y (by omega), c1 y hy]
  have f16 : σ4.loc 16 = ((2^c : ℕ) : ℤ) := by rw [bo4 16 (by omega) (by omega), o3 16 (by omega)]; exact b16
  -- 18
  have e17 : σ4.loc 17 = ((2^M : ℕ) : ℤ) := b17
  refine IEnds.setG (x := 18) (ESR.mulN (ESR.var e17) (ESR.var e17) hwM2) (by simp [Expr.cost] <;> omega)
    fun σ5 a5 o5 n5 => ?_
  -- 19
  refine IEnds.setG (x := 19) (ESR.const (n := 1) hW1 : ESR lim σ5 r (k 1) 1) (by simp [Expr.cost] <;> omega)
    fun σ6 a6 o6 n6 => ?_
  have e14 : σ6.loc 14 = (kk : ℤ) := by
    rw [o6 14 (by omega), o5 14 (by omega), bo4 14 (by omega) (by omega), o3 14 (by omega), c1 14 (by omega)]; exact h14
  refine IEnds.seq _ (l2wbr_pow_iends (lim := lim) (P := P) (d := d) (r := r) (i := 50) (a := 19) (c := 2)
    (t := kk) (hi := v 14) (by norm_num) (by norm_num) (by rw [a6]; simp)
    (fun τ hm ho => ESR.var (lim := lim) (r := r) ((ho 14 (by omega) (by omega)).trans e14))
    hw2k (by exact_mod_cast le_trans (by omega) hwt)) ?_ (by simp [Expr.cost] <;> omega)
  rintro σ7 r7 ⟨b19,b50'',bo7,bm7,hr7⟩
  subst r7
  have f17 : σ7.loc 17 = ((2^M : ℕ) : ℤ) := by rw [bo7 17 (by omega) (by omega), o6 17 (by omega), o5 17 (by omega)]; exact e17
  have f18 : σ7.loc 18 = ((2^M*2^M : ℕ) : ℤ) := by rw [bo7 18 (by omega) (by omega), o6 18 (by omega)]; exact a5
  have f16' : σ7.loc 16 = ((2^c : ℕ) : ℤ) := by rw [bo7 16 (by omega) (by omega), o6 16 (by omega), o5 16 (by omega)]; exact f16
  have f2 : σ7.loc 2 = (B : ℤ) := by
    rw [bo7 2 (by omega) (by omega), o6 2 (by omega), o5 2 (by omega), bo4 2 (by omega) (by omega),
      o3 2 (by omega), c1 2 (by omega)]; exact h2
  have f19 : σ7.loc 19 = ((2^kk : ℕ) : ℤ) := b19
  -- 21
  refine IEnds.setG (x := 21) (ESR.mulN (ESR.mulN (ESR.var f19) (ESR.var f19) hwk2) (ESR.var f2) hwk2B)
    (by simp [Expr.cost] <;> omega) fun σ8 a8 o8 n8 => ?_
  -- 22
  have f18' : σ8.loc 18 = ((2^M*2^M : ℕ) : ℤ) := by rw [o8 18 (by omega)]; exact f18
  refine IEnds.setG (x := 22) (ESR.mulN (ESR.var a8) (ESR.var f18') hwS) (by simp [Expr.cost] <;> omega)
    fun σ9 a9 o9 n9 => ?_
  -- 23
  have g3 : σ9.loc 3 = w := by rw [o9 3 (by omega), o8 3 (by omega), bo7 3 (by omega) (by omega),
    o6 3 (by omega), o5 3 (by omega), bo4 3 (by omega) (by omega), o3 3 (by omega), c1 3 (by omega)]; exact h3
  have g4 : σ9.loc 4 = (bL : ℤ) := by rw [o9 4 (by omega), o8 4 (by omega), bo7 4 (by omega) (by omega),
    o6 4 (by omega), o5 4 (by omega), bo4 4 (by omega) (by omega), o3 4 (by omega), c1 4 (by omega)]; exact h4
  have g5 : σ9.loc 5 = (bR : ℤ) := by rw [o9 5 (by omega), o8 5 (by omega), bo7 5 (by omega) (by omega),
    o6 5 (by omega), o5 5 (by omega), bo4 5 (by omega) (by omega), o3 5 (by omega), c1 5 (by omega)]; exact h5
  have hE1 : ESR lim σ9 r (v 3) w := ESR.var g3
  have hE2 : ESR lim σ9 r (k 1) 1 := ESR.const (n := 1) hW1
  have cs : Cond.Safe lim σ9 (v 3 =' k 1) := ⟨hE1.1,hE2.1⟩
  have chs : Cond.Holds σ9 (v 3 =' k 1) ↔ w = 1 := by simp only [Cond.Holds,hE1.2.1,hE2.2.1]
  have cr : OracleNativeConditionReads σ9 r (v 3 =' k 1) := ⟨hE1.2.2,hE2.2.2⟩
  have hfin : ∀ σ'' : State, σ''.mem = σ.mem →
      σ''.loc 16 = ((2^c : ℕ) : ℤ) → σ''.loc 17 = ((2^M : ℕ) : ℤ) → σ''.loc 18 = ((2^M*2^M : ℕ) : ℤ) →
      σ''.loc 19 = ((2^kk : ℕ) : ℤ) → σ''.loc 21 = ((2^kk*2^kk*B : ℕ) : ℤ) →
      σ''.loc 22 = ((2^kk*2^kk*B*(2^M*2^M) : ℕ) : ℤ) → σ''.loc 23 = (((if w = 1 then bR else bL : ℕ)) : ℤ) →
      (∀ y, y < 16 → σ''.loc y = σ.loc y) → 
      (fun σ' r' => r' = r ∧ SrcF2 B bL bR w M kk c σ' ∧ σ'.mem = σ.mem ∧
        ∀ y, y < 16 → σ'.loc y = σ.loc y) σ'' r :=
    fun σ'' hm l16 l17 l18 l19 l21 l22 l23 hy => ⟨rfl,⟨l16,l17,l18,l19,l21,l22,l23⟩,hm,hy⟩
  have m9 : σ9.mem = σ.mem := by rw [n9,n8,bm7,n6,n5,bm4,n3,bm2,n1]
  have y9 : ∀ y, y < 16 → σ9.loc y = σ.loc y := fun y hy => by
    rw [o9 y (by omega), o8 y (by omega), bo7 y (by omega) (by omega), o6 y (by omega), o5 y (by omega),
      bo4 y (by omega) (by omega), o3 y (by omega), c1 y hy]
  have g16 : σ9.loc 16 = ((2^c : ℕ) : ℤ) := by
    rw [o9 16 (by omega), o8 16 (by omega)]; exact f16'
  have g17 : σ9.loc 17 = ((2^M : ℕ) : ℤ) := by rw [o9 17 (by omega), o8 17 (by omega)]; exact f17
  have g18 : σ9.loc 18 = ((2^M*2^M : ℕ) : ℤ) := by rw [o9 18 (by omega)]; exact f18'
  have g19 : σ9.loc 19 = ((2^kk : ℕ) : ℤ) := by rw [o9 19 (by omega), o8 19 (by omega)]; exact f19
  have g21 : σ9.loc 21 = ((2^kk*2^kk*B : ℕ) : ℤ) := by rw [o9 21 (by omega)]; exact a8
  have hv5 : ESR lim σ9 r (v 5) bR := ESR.var g5
  have hv4 : ESR lim σ9 r (v 4) bL := ESR.var g4
  refine IEnds.ite cs cr (fun h => ?_) (fun h => ?_) (by simp [Cond.cost, Expr.cost] <;> omega)
  · have hw1 : w = 1 := chs.1 h
    refine IEnds.set hv5.1 hv5.2.2 (by simp [Expr.cost] <;> omega) (hfin _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simpa using m9
    · simpa using g16
    · simpa using g17
    · simpa using g18
    · simpa using g19
    · simpa using g21
    · simpa using a9
    · show Function.update σ9.loc 23 (Expr.val σ9 (v 5)) 23 = _
      rw [Function.update_self, hv5.2.1, if_pos hw1]
    · intro y hy; simp [Function.update_apply, show y ≠ 23 by omega, y9 y hy]
  · have hw1 : ¬ w = 1 := fun h' => h (chs.2 h')
    refine IEnds.set hv4.1 hv4.2.2 (by simp [Expr.cost] <;> omega) (hfin _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simpa using m9
    · simpa using g16
    · simpa using g17
    · simpa using g18
    · simpa using g19
    · simpa using g21
    · simpa using a9
    · show Function.update σ9.loc 23 (Expr.val σ9 (v 4)) 23 = _
      rw [Function.update_self, hv4.2.1, if_neg hw1]
    · intro y hy; simp [Function.update_apply, show y ≠ 23 by omega, y9 y hy]

theorem l2wbvSrcLt {lim : Limits} {σ : State} {r : Set ℤ} {a b : Expr} {za zb : ℤ}
    (ha : ESR lim σ r a za) (hb : ESR lim σ r b zb) :
    Cond.Safe lim σ (Cond.lt a b) ∧ (Cond.Holds σ (Cond.lt a b) ↔ za < zb) ∧
      OracleNativeConditionReads σ r (Cond.lt a b) :=
  ⟨⟨ha.1,hb.1⟩,by simp only [Cond.Holds,ha.2.1,hb.2.1],⟨ha.2.2,hb.2.2⟩⟩

/-- Facts after phase C. -/
def SrcF3 (B n s slab band c kk : ℕ) (σ : State) : Prop :=
  σ.loc 24 = ((srcJ0 n (2^c) c kk B band : ℕ) : ℤ) ∧ σ.loc 25 = ((srcSS n s slab : ℕ) : ℤ) ∧
  σ.loc 26 = ((srcInner n s slab : ℕ) : ℤ)

set_option maxHeartbeats 64000000 in
theorem l2wbv_src_phaseC {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ}
    {B n s slab band c kk : ℕ}
    (h2 : σ.loc 2 = (B : ℤ)) (h6 : σ.loc 6 = (slab : ℤ)) (h9 : σ.loc 9 = (n : ℤ))
    (h10 : σ.loc 10 = (s : ℤ)) (h14 : σ.loc 14 = (kk : ℤ)) (h15 : σ.loc 15 = (c : ℤ))
    (h16 : σ.loc 16 = ((2^c : ℕ) : ℤ)) (h23 : σ.loc 23 = (band : ℤ))
    (hwn : (n : ℤ) ≤ lim.word) (hws : (s : ℤ) ≤ lim.word) (hwk : ((kk+kk : ℕ) : ℤ) ≤ lim.word)
    (hwnc : ((n*2^c : ℕ) : ℤ) ≤ lim.word) (hwk1 : ((kk+1 : ℕ) : ℤ) ≤ lim.word)
    (hwB : (B : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word)
    (hwp : c ≤ kk → ((2^(kk+kk-c) : ℕ) : ℤ) ≤ lim.word)
    (hwj : c ≤ kk → band < n*2^c → ((band*B*2^(kk+kk-c) : ℕ) : ℤ) ≤ lim.word)
    (hwbB : c ≤ kk → band < n*2^c → ((band*B : ℕ) : ℤ) ≤ lim.word)
    (hwss : slab < n → ((slab*s : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d l2wbvSrcSetupC σ r (40*kk+400) (fun σ' r' => r' = r ∧
      SrcF3 B n s slab band c kk σ' ∧ σ'.mem = σ.mem ∧
      ∀ y, y ≠ 24 → y ≠ 25 → y ≠ 26 → y ≠ 50 → σ'.loc y = σ.loc y) := by
  unfold l2wbvSrcSetupC
  have hv14 : ESR lim σ r (v 14) kk := ESR.var h14
  have hv15 : ESR lim σ r (v 15) c := ESR.var h15
  have hv9 : ESR lim σ r (v 9) n := ESR.var h9
  have hv23 : ESR lim σ r (v 23) band := ESR.var h23
  have hv16 : ESR lim σ r (v 16) ((2^c : ℕ) : ℤ) := ESR.var h16
  have hk1 : ESR lim σ r (k 1) 1 := ESR.const (n := 1) (by omega)
  have hv14a : ESR lim σ r (v 14 +' k 1) ((kk+1 : ℕ) : ℤ) := ESR.addN (za := kk) (zb := 1) hv14 hk1 hwk1
  obtain ⟨cs1,ch1,cr1⟩ := l2wbvSrcLt hv15 hv14a
  have hmain : IEnds lim P d (.ite (.lt (v 15) (v 14 +' k 1))
    (.ite (.lt (v 23) (v 9 *' v 16))
      (.set 25 (k 1) ;; Stmt.for 50 (v 14 +' v 14 -' v 15) (.set 25 (v 25 *' k 2)) ;;
        .set 24 (v 23 *' v 2 *' v 25))
      (.set 24 (v 9)))
    (.set 24 (v 9))) σ r (34*kk+300) (fun σ' r' => r' = r ∧
      σ'.loc 24 = ((srcJ0 n (2^c) c kk B band : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧
      ∀ y, y ≠ 24 → y ≠ 25 → y ≠ 50 → σ'.loc y = σ.loc y) := by
    refine IEnds.ite cs1 cr1 (fun h => ?_) (fun h => ?_) (by simp [Cond.cost, Expr.cost] <;> omega)
    · have hcc : c ≤ kk := by have := ch1.1 h; omega
      have hm : ESR lim σ r (v 9 *' v 16) ((n*2^c : ℕ) : ℤ) := ESR.mulN (za := n) (zb := 2^c) hv9 hv16 hwnc
      obtain ⟨cs2,ch2,cr2⟩ := l2wbvSrcLt hv23 hm
      refine IEnds.ite cs2 cr2 (fun h2' => ?_) (fun h2' => ?_) (by simp [Cond.cost, Expr.cost] <;> omega)
      · have hb : band < n*2^c := by have := ch2.1 h2'; exact_mod_cast this
        refine IEnds.setG (x := 25) hk1 (by simp [Expr.cost] <;> omega) fun σ1 a1 o1 n1 => ?_
        have e14 : σ1.loc 14 = (kk : ℤ) := by rw [o1 14 (by omega)]; exact h14
        have e15 : σ1.loc 15 = (c : ℤ) := by rw [o1 15 (by omega)]; exact h15
        have hsub : ((kk+kk-c : ℕ) : ℤ) = (kk : ℤ) + kk - c := by omega
        refine IEnds.seq _ (l2wbr_pow_iends (lim := lim) (P := P) (d := d) (r := r) (i := 50) (a := 25) (c := 2)
          (t := kk+kk-c) (hi := v 14 +' v 14 -' v 15) (by norm_num) (by norm_num) (by simp [a1])
          (fun τ hm ho => ?_) (hwp hcc) (by omega)) ?_ ?_
        · have t14 : τ.loc 14 = (kk : ℤ) := by rw [ho 14 (by omega) (by omega)]; exact e14
          have t15 : τ.loc 15 = (c : ℤ) := by rw [ho 15 (by omega) (by omega)]; exact e15
          have := ESR.subN (lim := lim) (σ := τ) (r := r) (ESR.addN (ESR.var t14) (ESR.var t14) hwk)
            (ESR.var t15) (by omega) hwk
          exact this
        · rintro σ2 r2 ⟨b25,b50,bo2,bm2,hr2⟩
          subst r2
          have t23 : σ2.loc 23 = (band : ℤ) := by rw [bo2 23 (by omega) (by omega), o1 23 (by omega)]; exact h23
          have t2 : σ2.loc 2 = (B : ℤ) := by rw [bo2 2 (by omega) (by omega), o1 2 (by omega)]; exact h2
          have hE := ESR.mulN (lim := lim) (σ := σ2) (r := r) (ESR.mulN (ESR.var t23) (ESR.var t2) (hwbB hcc hb))
            (ESR.var b25) (hwj hcc hb)
          refine IEnds.set hE.1 hE.2.2 (by simp [Expr.cost] <;> omega) ⟨rfl,?_,?_,?_⟩
          · show Function.update σ2.loc 24 (Expr.val σ2 _) 24 = _
            rw [Function.update_self, hE.2.1, srcJ0, if_pos ⟨hcc,hb⟩]
            have h2k : 2*kk = kk+kk := by omega
            rw [h2k]; push_cast; ring
          · simpa using (show σ2.mem = σ.mem by rw [bm2, n1])
          · intro y h24 h25 h50
            show Function.update σ2.loc 24 _ y = _
            rw [Function.update_of_ne h24, bo2 y h25 h50, o1 y h25]
        · simp [Expr.cost] <;> omega
      · refine IEnds.set hv9.1 hv9.2.2 (by simp [Expr.cost] <;> omega) ⟨rfl,?_,rfl,?_⟩
        · show Function.update σ.loc 24 (Expr.val σ (v 9)) 24 = _
          rw [Function.update_self, hv9.2.1, srcJ0, if_neg (fun hh => h2' (by have := hh.2; exact_mod_cast ch2.2 (by exact_mod_cast this)))]
        · intro y h24 h25 h50
          show Function.update σ.loc 24 _ y = _
          rw [Function.update_of_ne h24]
    · have hcc : ¬ (c ≤ kk) := fun hc => h (ch1.2 (by omega))
      refine IEnds.set hv9.1 hv9.2.2 (by simp [Expr.cost] <;> omega) ⟨rfl,?_,rfl,?_⟩
      · show Function.update σ.loc 24 (Expr.val σ (v 9)) 24 = _
        rw [Function.update_self, hv9.2.1, srcJ0, if_neg (fun hh => hcc hh.1)]
      · intro y h24 h25 h50
        show Function.update σ.loc 24 _ y = _
        rw [Function.update_of_ne h24]
  refine IEnds.seq _ hmain ?_ (by omega)
  rintro σ1 r1 ⟨hr1,j1,m1,fr1⟩
  subst r1
  have t6 : σ1.loc 6 = (slab : ℤ) := by rw [fr1 6 (by omega) (by omega) (by omega)]; exact h6
  have t9 : σ1.loc 9 = (n : ℤ) := by rw [fr1 9 (by omega) (by omega) (by omega)]; exact h9
  have t10 : σ1.loc 10 = (s : ℤ) := by rw [fr1 10 (by omega) (by omega) (by omega)]; exact h10
  have hfin2 : ∀ σ'' : State, σ''.mem = σ.mem → σ''.loc 24 = ((srcJ0 n (2^c) c kk B band : ℕ) : ℤ) →
      σ''.loc 25 = ((srcSS n s slab : ℕ) : ℤ) → σ''.loc 26 = ((srcInner n s slab : ℕ) : ℤ) →
      (∀ y, y ≠ 24 → y ≠ 25 → y ≠ 26 → y ≠ 50 → σ''.loc y = σ1.loc y) →
      (fun σ' r' => r' = r ∧ SrcF3 B n s slab band c kk σ' ∧ σ'.mem = σ.mem ∧
      ∀ y, y ≠ 24 → y ≠ 25 → y ≠ 26 → y ≠ 50 → σ'.loc y = σ.loc y) σ'' r :=
    fun σ'' hm l24 l25 l26 hy => ⟨rfl,⟨l24,l25,l26⟩,hm,fun y a b c' d => (hy y a b c' d).trans (fr1 y a b d)⟩
  have hv6 : ESR lim σ1 r (v 6) slab := ESR.var t6
  have hv9' : ESR lim σ1 r (v 9) n := ESR.var t9
  have hv10 : ESR lim σ1 r (v 10) s := ESR.var t10
  obtain ⟨cs3,ch3,cr3⟩ := l2wbvSrcLt hv6 hv9'
  refine IEnds.ite cs3 cr3 (fun h => ?_) (fun h => ?_) (by simp [Cond.cost, Expr.cost] <;> omega)
  · have hsl : slab < n := by have := ch3.1 h; exact_mod_cast this
    have hE := ESR.mulN (lim := lim) (σ := σ1) (r := r) hv6 hv10 (hwss hsl)
    refine IEnds.setG (x := 25) hE (by simp [Expr.cost] <;> omega) fun σ2 a2 o2 n2 => ?_
    have t9' : σ2.loc 9 = (n : ℤ) := by rw [o2 9 (by omega)]; exact t9
    have t10' : σ2.loc 10 = (s : ℤ) := by rw [o2 10 (by omega)]; exact t10
    have hv25 : ESR lim σ2 r (v 25) ((slab*s : ℕ) : ℤ) := ESR.var a2
    have hv9'' : ESR lim σ2 r (v 9) n := ESR.var t9'
    have hv10' : ESR lim σ2 r (v 10) s := ESR.var t10'
    have m2 : σ2.mem = σ.mem := by rw [n2, m1]
    have l24 : σ2.loc 24 = ((srcJ0 n (2^c) c kk B band : ℕ) : ℤ) := by rw [o2 24 (by omega)]; exact j1
    have hy2 : ∀ y, y ≠ 24 → y ≠ 25 → y ≠ 26 → y ≠ 50 → σ2.loc y = σ1.loc y := fun y a b c' d => o2 y b
    obtain ⟨cs4,ch4,cr4⟩ := l2wbvSrcLt hv25 hv9''
    refine IEnds.ite cs4 cr4 (fun h4 => ?_) (fun h4 => ?_) (by simp [Cond.cost, Expr.cost] <;> omega)
    · have hlt : slab*s < n := by have := ch4.1 h4; exact_mod_cast this
      have hsub := ESR.subN (lim := lim) (σ := σ2) (r := r) hv9'' hv25 (by omega) hwn
      obtain ⟨cs5,ch5,cr5⟩ := l2wbvSrcLt hv10' hsub
      have hS : srcSS n s slab = slab*s := by simp [srcSS, hsl]
      have hI : srcInner n s slab = min s (n-slab*s) := by simp [srcInner, hsl, hlt]
      refine IEnds.ite cs5 cr5 (fun h5 => ?_) (fun h5 => ?_) (by simp [Cond.cost, Expr.cost] <;> omega)
      · have h5' : s < n - slab*s := by have := ch5.1 h5; omega
        refine IEnds.set hv10'.1 hv10'.2.2 (by simp [Expr.cost] <;> omega)
          (hfin2 _ ?_ ?_ ?_ ?_ ?_)
        · simpa using m2
        · simpa using l24
        · simpa [hS] using a2
        · show Function.update σ2.loc 26 (Expr.val σ2 (v 10)) 26 = _
          rw [Function.update_self, hv10'.2.1, hI]; simp; omega
        · intro y a b c' d
          show Function.update σ2.loc 26 _ y = _
          rw [Function.update_of_ne c']; exact hy2 y a b c' d
      · have h5' : ¬ s < n - slab*s := fun hh => h5 (ch5.2 (by omega))
        refine IEnds.set hsub.1 hsub.2.2 (by simp [Expr.cost] <;> omega)
          (hfin2 _ ?_ ?_ ?_ ?_ ?_)
        · simpa using m2
        · simpa using l24
        · simpa [hS] using a2
        · show Function.update σ2.loc 26 (Expr.val σ2 _) 26 = _
          rw [Function.update_self, hsub.2.1, hI]; simp; omega
        · intro y a b c' d
          show Function.update σ2.loc 26 _ y = _
          rw [Function.update_of_ne c']; exact hy2 y a b c' d
    · have hge : ¬ slab*s < n := fun hh => h4 (ch4.2 (by exact_mod_cast hh))
      have hk0 : ESR lim σ2 r (k 0) 0 := ESR.const (n := 0) (by omega)
      have hS : srcSS n s slab = slab*s := by simp [srcSS, hsl]
      have hI : srcInner n s slab = 0 := by simp [srcInner, hge]
      refine IEnds.set hk0.1 hk0.2.2 (by simp [Expr.cost] <;> omega) (hfin2 _ ?_ ?_ ?_ ?_ ?_)
      · simpa using m2
      · simpa using l24
      · simpa [hS] using a2
      · show Function.update σ2.loc 26 (Expr.val σ2 (k 0)) 26 = _
        rw [Function.update_self, hk0.2.1, hI]; simp
      · intro y a b c' d
        show Function.update σ2.loc 26 _ y = _
        rw [Function.update_of_ne c']; exact hy2 y a b c' d
  · have hsl : ¬ slab < n := fun hh => h (ch3.2 (by exact_mod_cast hh))
    have hk0 : ESR lim σ1 r (k 0) 0 := ESR.const (n := 0) (by omega)
    have hS : srcSS n s slab = 0 := by simp [srcSS, hsl]
    have hI : srcInner n s slab = 0 := by simp [srcInner, hsl]
    refine IEnds.setG (x := 25) hk0 (by simp [Expr.cost] <;> omega) fun σ2 a2 o2 n2 => ?_
    have hk0' : ESR lim σ2 r (k 0) 0 := ESR.const (n := 0) (by omega)
    refine IEnds.set hk0'.1 hk0'.2.2 (by simp [Expr.cost] <;> omega) (hfin2 _ ?_ ?_ ?_ ?_ ?_)
    · simp [n2, m1]
    · show Function.update σ2.loc 26 (Expr.val σ2 (k 0)) 24 = _
      rw [Function.update_of_ne (by omega), o2 24 (by omega)]; exact j1
    · show Function.update σ2.loc 26 (Expr.val σ2 (k 0)) 25 = _
      rw [Function.update_of_ne (by omega), hS]; simpa using a2
    · show Function.update σ2.loc 26 (Expr.val σ2 (k 0)) 26 = _
      rw [Function.update_self, hk0'.2.1, hI]; simp
    · intro y a b c' d
      show Function.update σ2.loc 26 _ y = _
      rw [Function.update_of_ne c', o2 y b]

/-- Facts after phase D. -/
def SrcF4 (rt n c : ℕ) (w : ℤ) (σ : State) : Prop :=
  σ.loc 27 = (((if w = 1 then 2^c else 1 : ℕ)) : ℤ) ∧
  σ.loc 28 = (((if w = 1 then n*n else 0 : ℕ)) : ℤ) ∧
  σ.loc 29 = (((if w = 1 then 1 else 0 : ℕ)) : ℤ) ∧ σ.loc 35 = ((rt+1 : ℕ) : ℤ)

set_option maxHeartbeats 64000000 in
theorem l2wbv_src_phaseD {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ}
    {rt n c : ℕ} {w : ℤ}
    (h1 : σ.loc 1 = (rt : ℤ)) (h3 : σ.loc 3 = w) (h9 : σ.loc 9 = (n : ℤ))
    (h16 : σ.loc 16 = ((2^c : ℕ) : ℤ)) (hwnn : ((n*n : ℕ) : ℤ) ≤ lim.word)
    (hwrt : ((rt+1 : ℕ) : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word) :
    IEnds lim P d l2wbvSrcSetupD σ r 100 (fun σ' r' => r' = r ∧ SrcF4 rt n c w σ' ∧ σ'.mem = σ.mem ∧
      ∀ y, y ≠ 27 → y ≠ 28 → y ≠ 29 → y ≠ 35 → σ'.loc y = σ.loc y) := by
  unfold l2wbvSrcSetupD
  have hv3 : ESR lim σ r (v 3) w := ESR.var h3
  have hk1 : ESR lim σ r (k 1) 1 := ESR.const (n := 1) hw1
  have cs : Cond.Safe lim σ (v 3 =' k 1) := ⟨hv3.1,hk1.1⟩
  have chs : Cond.Holds σ (v 3 =' k 1) ↔ w = 1 := by simp only [Cond.Holds,hv3.2.1,hk1.2.1]
  have cr : OracleNativeConditionReads σ r (v 3 =' k 1) := ⟨hv3.2.2,hk1.2.2⟩
  have hv16 : ESR lim σ r (v 16) ((2^c : ℕ) : ℤ) := ESR.var h16
  have hv9 : ESR lim σ r (v 9) n := ESR.var h9
  have hk0 : ESR lim σ r (k 0) 0 := ESR.const (n := 0) (by omega)
  have hnn : ESR lim σ r (v 9 *' v 9) ((n*n : ℕ) : ℤ) := ESR.mulN (za := n) (zb := n) hv9 hv9 hwnn
  refine IEnds.seq _ (IEnds.ite (T := 90) cs cr (fun h => ?_) (fun h => ?_) (by simp [Cond.cost, Expr.cost]))
    (Q₁ := fun σ' r' => r' = r ∧ σ'.mem = σ.mem ∧ σ'.loc 27 = (((if w = 1 then 2^c else 1 : ℕ)) : ℤ) ∧
      σ'.loc 28 = (((if w = 1 then n*n else 0 : ℕ)) : ℤ) ∧
      σ'.loc 29 = (((if w = 1 then 1 else 0 : ℕ)) : ℤ) ∧
      ∀ y, y ≠ 27 → y ≠ 28 → y ≠ 29 → σ'.loc y = σ.loc y) ?_ (by omega)
  · have hw : w = 1 := chs.1 h
    refine IEnds.setG (x := 27) hv16 (by simp [Expr.cost] <;> omega) fun σ1 a1 o1 n1 => ?_
    have hn' : ESR lim σ1 r (v 9 *' v 9) ((n*n : ℕ) : ℤ) := ESR.mulN (za := n) (zb := n)
      (ESR.var (by rw [o1 9 (by omega)]; exact h9)) (ESR.var (by rw [o1 9 (by omega)]; exact h9)) hwnn
    refine IEnds.setG (x := 28) hn' (by simp [Expr.cost] <;> omega) fun σ2 a2 o2 n2 => ?_
    have hk1' : ESR lim σ2 r (k 1) 1 := ESR.const (n := 1) hw1
    refine IEnds.set hk1'.1 hk1'.2.2 (by simp [Expr.cost] <;> omega) ⟨rfl,?_,?_,?_,?_,?_⟩
    · simp [n2, n1]
    · show Function.update σ2.loc 29 (Expr.val σ2 (k 1)) 27 = _
      rw [Function.update_of_ne (by omega), o2 27 (by omega), a1]; simp [hw]
    · show Function.update σ2.loc 29 (Expr.val σ2 (k 1)) 28 = _
      rw [Function.update_of_ne (by omega), a2]; simp [hw]
    · show Function.update σ2.loc 29 (Expr.val σ2 (k 1)) 29 = _
      rw [Function.update_self]; simp [hw, Expr.val]
    · intro y a b c'
      show Function.update σ2.loc 29 (Expr.val σ2 (k 1)) y = _
      rw [Function.update_of_ne c', o2 y b, o1 y a]
  · have hw : ¬ w = 1 := fun h' => h (chs.2 h')
    refine IEnds.setG (x := 27) hk1 (by simp [Expr.cost] <;> omega) fun σ1 a1 o1 n1 => ?_
    have hk0' : ESR lim σ1 r (k 0) 0 := ESR.const (n := 0) (by omega)
    refine IEnds.setG (x := 28) hk0' (by simp [Expr.cost] <;> omega) fun σ2 a2 o2 n2 => ?_
    have hk0'' : ESR lim σ2 r (k 0) 0 := ESR.const (n := 0) (by omega)
    refine IEnds.set hk0''.1 hk0''.2.2 (by simp [Expr.cost] <;> omega) ⟨rfl,?_,?_,?_,?_,?_⟩
    · simp [n2, n1]
    · show Function.update σ2.loc 29 (Expr.val σ2 (k 0)) 27 = _
      rw [Function.update_of_ne (by omega), o2 27 (by omega), a1]; simp [hw]
    · show Function.update σ2.loc 29 (Expr.val σ2 (k 0)) 28 = _
      rw [Function.update_of_ne (by omega), a2]; simp [hw]
    · show Function.update σ2.loc 29 (Expr.val σ2 (k 0)) 29 = _
      rw [Function.update_self]; simp [hw, Expr.val]
    · intro y a b c'
      show Function.update σ2.loc 29 (Expr.val σ2 (k 0)) y = _
      rw [Function.update_of_ne c', o2 y b, o1 y a]
  · rintro σ1 r1 ⟨hr1,m1,l27,l28,l29,fr1⟩
    subst r1
    have hv1 : ESR lim σ1 r (v 1) rt := ESR.var (by rw [fr1 1 (by omega) (by omega) (by omega)]; exact h1)
    have hk1' : ESR lim σ1 r (k 1) 1 := ESR.const (n := 1) hw1
    have hE := ESR.addN (lim := lim) (σ := σ1) (r := r) (za := rt) (zb := 1) hv1 hk1' hwrt
    refine IEnds.set hE.1 hE.2.2 (by simp [Expr.cost] <;> omega) ⟨rfl,⟨?_,?_,?_,?_⟩,?_,?_⟩
    · show Function.update σ1.loc 35 (Expr.val σ1 (v 1 +' k 1)) 27 = _
      rw [Function.update_of_ne (by omega)]; exact l27
    · show Function.update σ1.loc 35 (Expr.val σ1 (v 1 +' k 1)) 28 = _
      rw [Function.update_of_ne (by omega)]; exact l28
    · show Function.update σ1.loc 35 (Expr.val σ1 (v 1 +' k 1)) 29 = _
      rw [Function.update_of_ne (by omega)]; exact l29
    · show Function.update σ1.loc 35 (Expr.val σ1 _) 35 = _
      rw [Function.update_self, hE.2.1]
    · exact m1
    · intro y a b c' d
      show Function.update σ1.loc 35 (Expr.val σ1 (v 1 +' k 1)) y = _
      rw [Function.update_of_ne d]; exact fr1 y a b c'

/-- Everything the setup leaves behind. -/
def SrcPost (lay rt B : ℕ) (w : ℤ) (bL bR slab g n s p M kk : ℕ) (mem : ℕ → ℤ) (σ : State) : Prop :=
  σ.mem = mem ∧ σ.loc 0 = (lay : ℤ) ∧ σ.loc 1 = (rt : ℤ) ∧ σ.loc 2 = (B : ℤ) ∧ σ.loc 3 = w ∧
  σ.loc 4 = (bL : ℤ) ∧ σ.loc 5 = (bR : ℤ) ∧ σ.loc 6 = (slab : ℤ) ∧ σ.loc 7 = (g : ℤ) ∧
  σ.loc 9 = (n : ℤ) ∧ σ.loc 10 = (s : ℤ) ∧ σ.loc 11 = (p : ℤ) ∧ σ.loc 12 = (M : ℤ) ∧
  σ.loc 14 = (kk : ℤ) ∧ σ.loc 16 = ((2^(Nat.clog 4 p) : ℕ) : ℤ) ∧
  σ.loc 17 = ((2^M : ℕ) : ℤ) ∧ σ.loc 18 = ((2^M*2^M : ℕ) : ℤ) ∧
  σ.loc 21 = ((2^kk*2^kk*B : ℕ) : ℤ) ∧ σ.loc 22 = ((2^kk*2^kk*B*(2^M*2^M) : ℕ) : ℤ) ∧
  σ.loc 24 = ((srcJ0 n (2^(Nat.clog 4 p)) (Nat.clog 4 p) kk B (if w = 1 then bR else bL) : ℕ) : ℤ) ∧
  σ.loc 25 = ((srcSS n s slab : ℕ) : ℤ) ∧ σ.loc 26 = ((srcInner n s slab : ℕ) : ℤ) ∧
  σ.loc 27 = (((if w = 1 then 2^(Nat.clog 4 p) else 1 : ℕ)) : ℤ) ∧
  σ.loc 28 = (((if w = 1 then n*n else 0 : ℕ)) : ℤ) ∧
  σ.loc 29 = (((if w = 1 then 1 else 0 : ℕ)) : ℤ) ∧ σ.loc 35 = ((rt+1 : ℕ) : ℤ)

set_option maxHeartbeats 64000000 in
theorem l2wbv_src_setup {lim : Limits} {P : Program} {d pClog pCeil : ℕ}
    (hC : P[pClog]? = some pcClog4Body) (hCe : P[pCeil]? = some pcCeilBody) (hd : d < lim.depth)
    {mem : ℕ → ℤ} {live : Set ℤ} (lay rt B : ℕ) (w : ℤ) (bL bR slab g stop n s p M kk W0 : ℕ)
    (hMd : M = Nat.clog 4 (s*p)) (hT : ∀ j, j < M+kk ↔ 1000*j < 10107*M)
    (hstop : mem (lay+10) = (stop : ℤ)) (hl10 : ((lay+10 : ℕ) : ℤ) ∈ live)
    (c0 : mem stop = (n : ℤ)) (c5 : mem (stop+5) = (s : ℤ)) (c6 : mem (stop+6) = (p : ℤ))
    (lc0 : ((stop : ℕ) : ℤ) ∈ live) (lc5 : ((stop+5 : ℕ) : ℤ) ∈ live) (lc6 : ((stop+6 : ℕ) : ℤ) ∈ live)
    (hsp1 : lay+10 < lim.space) (hsp2 : stop+6 < lim.space) (hp : 0 < p) (hB1 : 1 ≤ B)
    (hWn : ∀ z : ℕ, z ≤ W0 → (z : ℤ) ≤ lim.word)
    (hW0 : 20000 ≤ W0) (hnW : n ≤ W0) (hsW : s ≤ W0) (hpW : p ≤ W0) (hlayW : lay+10 ≤ W0)
    (hstopW : stop+6 ≤ W0) (hsize : 2^kk*2^kk*B*(2^M*2^M) ≤ W0) (hpowc : 4^(Nat.clog 4 p) ≤ W0)
    (hn4 : n*(2^kk*2^kk*B) ≤ W0) (hnn : n*n ≤ W0) (hsn : s ≤ n)
    (hrtW : rt+1 ≤ W0)
    (hs1 : 1 ≤ s) (hck : Nat.clog 4 p ≤ kk) (hbig : 1000*(M+kk)+10107*M+21000 ≤ W0) :
    IEnds lim P d (l2wbvSrcSetup pClog pCeil)
      ⟨frame [(lay : ℤ),(rt : ℤ),(B : ℤ),w,(bL : ℤ),(bR : ℤ),(slab : ℤ),(g : ℤ)],mem⟩ live
      (4000+300*(M+kk))
      (fun σ r' => live ⊆ r' ∧ SrcPost lay rt B w bL bR slab g n s p M kk mem σ) := by
  have e4 : ∀ m : ℕ, 4^m = 2^m*2^m := fun m => by rw [← mul_pow]; norm_num
  have p2 : ∀ m : ℕ, 1 ≤ 2^m := fun m => Nat.one_le_two_pow
  have hk2 : 2^kk*2^kk*B ≤ W0 := le_trans (Nat.le_mul_of_pos_right _ (p2 M |> fun h => Nat.mul_pos h h |> fun h => h)) hsize
  have hk22 : 2^kk*2^kk ≤ W0 := le_trans (Nat.le_mul_of_pos_right _ hB1) hk2
  have hkW : 2^kk ≤ W0 := le_trans (Nat.le_mul_of_pos_right _ (p2 kk)) hk22
  have hM2 : 2^M*2^M ≤ W0 := le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (p2 kk) (p2 kk)) hB1)) hsize
  have hMW : 2^M ≤ W0 := le_trans (Nat.le_mul_of_pos_right _ (p2 M)) hM2
  have hcW : 2^(Nat.clog 4 p) ≤ W0 := le_trans (Nat.pow_le_pow_right (by norm_num) hck) hkW
  have hBW : B ≤ W0 := le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (p2 kk) (p2 kk))) hk2
  have hnc : n*2^(Nat.clog 4 p) ≤ W0 := le_trans (Nat.mul_le_mul_left _ (le_trans
    (Nat.pow_le_pow_right (by norm_num) hck) (le_trans (Nat.le_mul_of_pos_right _ (p2 kk))
    (Nat.le_mul_of_pos_right _ hB1)))) hn4
  have hpowM : 4^M ≤ W0 := by rw [e4]; exact hM2
  unfold l2wbvSrcSetup
  refine IEnds.seq _ (l2wbv_src_phaseA hC hCe hd lay rt B w bL bR slab g stop n s p M kk W0 hMd hT hstop hl10
    c0 c5 c6 lc0 lc5 lc6 hsp1 hsp2 hp hWn hW0 hnW hsW hpW hlayW hstopW hpowM hpowc hrtW hs1 hck
    (by omega) (by omega)) ?_ (by omega)
  rintro σa ra ⟨hra,aM,a0,a1,a2,a3,a4,a5,a6,a7,a9,a10,a11,a12,a14,a15⟩
  have hckk : Nat.clog 4 p + M + kk ≤ W0 := by omega
  refine IEnds.seq _ (l2wbv_src_phaseB (lim := lim) (P := P) (d := d) (σ := σa) (r := ra) (B := B) (bL := bL)
    (bR := bR) (c := Nat.clog 4 p) (M := M) (kk := kk) (w := w) a2 a3 a4 a5 a12 a14 a15
    (hWn _ hcW) (hWn _ hMW) (hWn _ hkW) (hWn _ hBW) (hWn _ hM2) (hWn _ hk22) (hWn _ hk2) (hWn _ hsize)
    (hWn _ hckk) (hWn 2 (by omega))) ?_ (by omega)
  rintro σb rb ⟨hrb,bF2,bM,bfr⟩
  subst rb
  obtain ⟨b16,b17,b18,b19,b21,b22,b23⟩ := bF2
  have bk : ∀ y, y < 16 → σb.loc y = σa.loc y := bfr
  have key : ∀ band : ℕ, Nat.clog 4 p ≤ kk → band < n*2^(Nat.clog 4 p) →
      band*B*2^(kk+kk-Nat.clog 4 p) ≤ W0 := fun band hc hb => by
    have hpe : 2^(Nat.clog 4 p)*2^(kk+kk-Nat.clog 4 p) = 2^kk*2^kk := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc band*B*2^(kk+kk-Nat.clog 4 p) ≤ (n*2^(Nat.clog 4 p))*B*2^(kk+kk-Nat.clog 4 p) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb.le)
      _ = n*(2^kk*2^kk*B) := by
          rw [show n*2^(Nat.clog 4 p)*B*2^(kk+kk-Nat.clog 4 p) =
            n*B*(2^(Nat.clog 4 p)*2^(kk+kk-Nat.clog 4 p)) by ring, hpe]; ring
      _ ≤ W0 := hn4
  have h2e : ∀ e : ℕ, e ≤ kk+kk → 2^e ≤ W0 := fun e he =>
    le_trans (Nat.pow_le_pow_right (by norm_num) he) (by rw [pow_add]; exact hk22)
  refine IEnds.seq _ (l2wbv_src_phaseC (lim := lim) (P := P) (d := d) (σ := σb) (r := ra) (B := B) (n := n)
    (s := s) (slab := slab) (band := if w = 1 then bR else bL) (c := Nat.clog 4 p) (kk := kk)
    (by rw [bk 2 (by omega)]; exact a2) (by rw [bk 6 (by omega)]; exact a6)
    (by rw [bk 9 (by omega)]; exact a9) (by rw [bk 10 (by omega)]; exact a10)
    (by rw [bk 14 (by omega)]; exact a14) (by rw [bk 15 (by omega)]; exact a15) b16 b23
    (hWn _ hnW) (hWn _ hsW) (hWn _ (by omega)) (hWn _ hnc) (hWn _ (by omega)) (hWn _ hBW)
    (hWn 1 (by omega)) (fun hc => hWn _ (h2e _ (by omega)))
    (fun hc hb => hWn _ (key _ hc hb))
    (fun hc hb => hWn _ (le_trans (Nat.le_mul_of_pos_right _ (p2 _)) (key _ hc hb)))
    (fun hl => hWn _ (le_trans (Nat.mul_le_mul (le_of_lt hl) hsn) hnn))) ?_ (by omega)
  rintro σc rc ⟨hrc,cF3,cM,cfr⟩
  subst rc
  obtain ⟨c24,c25,c26⟩ := cF3
  have cb : ∀ y, y < 16 → σc.loc y = σa.loc y := fun y hy => by
    rw [cfr y (by omega) (by omega) (by omega) (by omega), bk y hy]
  have hnn' : ((n*n : ℕ) : ℤ) ≤ lim.word := hWn _ hnn
  refine (l2wbv_src_phaseD (lim := lim) (P := P) (d := d) (σ := σc) (r := ra) (rt := rt) (n := n)
    (c := Nat.clog 4 p) (w := w) (by rw [cb 1 (by omega)]; exact a1) (by rw [cb 3 (by omega)]; exact a3)
    (by rw [cb 9 (by omega)]; exact a9)
    (by rw [cfr 16 (by omega) (by omega) (by omega) (by omega)]; exact b16) hnn' (hWn _ hrtW) (hWn 1 (by omega))).mono (by omega) ?_
  rintro σd rd ⟨hrd,dF4,dM,dfr⟩
  subst rd
  obtain ⟨d27,d28,d29,d35⟩ := dF4
  have dc : ∀ y, y ≠ 24 → y ≠ 25 → y ≠ 26 → y ≠ 27 → y ≠ 28 → y ≠ 29 → y ≠ 35 → y ≠ 50 →
      σd.loc y = σc.loc y := fun y h1 h2 h3 h4 h5 h6 h7 h8 => dfr y h4 h5 h6 h7
  have dk : ∀ y, y < 16 → σd.loc y = σa.loc y := fun y hy => by
    rw [dfr y (by omega) (by omega) (by omega) (by omega), cb y hy]
  have dm : σd.mem = mem := by rw [dM, cM, bM, aM]
  have dcb : ∀ y, 16 ≤ y → y ≠ 24 → y ≠ 25 → y ≠ 26 → y ≠ 27 → y ≠ 28 → y ≠ 29 → y ≠ 35 → y ≠ 50 →
      σd.loc y = σb.loc y := fun y h0 h1 h2 h3 h4 h5 h6 h7 h8 => by
    rw [dc y h1 h2 h3 h4 h5 h6 h7 h8, cfr y h1 h2 h3 h8]
  exact ⟨hra,dm,(dk 0 (by omega)).trans a0,(dk 1 (by omega)).trans a1,(dk 2 (by omega)).trans a2,
    (dk 3 (by omega)).trans a3,(dk 4 (by omega)).trans a4,(dk 5 (by omega)).trans a5,
    (dk 6 (by omega)).trans a6,(dk 7 (by omega)).trans a7,(dk 9 (by omega)).trans a9,
    (dk 10 (by omega)).trans a10,(dk 11 (by omega)).trans a11,(dk 12 (by omega)).trans a12,
    (dk 14 (by omega)).trans a14,
    (dcb 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans b16,
    (dcb 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans b17,
    (dcb 18 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans b18,
    (dcb 21 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans b21,
    (dcb 22 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans b22,
    (dfr 24 (by omega) (by omega) (by omega) (by omega)).trans c24,
    (dfr 25 (by omega) (by omega) (by omega) (by omega)).trans c25,
    (dfr 26 (by omega) (by omega) (by omega) (by omega)).trans c26,
    d27,d28,d29,d35⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw bands: the band source driver (part Src)

Setup, the three header words, then the odometer loop over the `W = B·4^k` ranks, one block of
`4^M` words per rank.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-- Header: `M`, `k` at `g, g+1`, the table start `g+2` holding the end, and the loop state. -/
def l2wbvSrcHead : Stmt :=
  .store (v 7) (v 12) ;; .store (v 7 +' k 1) (v 14) ;;
  .set 30 (v 7 +' k 2) ;; .set 31 (v 30 +' k 1) ;; .set 32 (v 31 +' v 22) ;;
  .store (v 30) (v 32) ;;
  .set 33 (v 24) ;; .set 34 (k 0) ;; .set 36 (v 31)

/-- Advance the odometer and the block address. -/
def l2wbvSrcAdv : Stmt :=
  .set 36 (v 36 +' v 18) ;; .set 34 (v 34 +' k 1) ;;
  .ite (.eq (v 34) (v 16)) (.set 34 (k 0) ;; .set 33 (v 33 +' k 1)) .skip

/-- The driver. -/
def l2wbvSrcDriver (pClog pCeil pBlk : ℕ) : Stmt :=
  l2wbvSrcSetup pClog pCeil ;; l2wbvSrcHead ;;
  Stmt.for 37 (v 21) (
    .call pBlk [v 33,v 34,v 36,v 9,v 11,v 27,v 25,v 26,v 35,v 28,v 29,v 17] 38 ;; l2wbvSrcAdv) ;;
  .set 0 (v 30)

/-- The library: driver, `clog₄`, `ceil`, division, leaf, block. -/
def l2wbvSrcLib (base : ℕ) : Program :=
  [l2wbvSrcDriver (base+1) (base+2) (base+5),pcClog4Body,pcCeilBody,l2wbvDivBody,
    l2wbvLeafBody (base+3),l2wbvBlockBody (base+4)]

theorem l2wbvSrcLib_installed {P : Program} {base : ℕ} (h : Installed P base (l2wbvSrcLib base)) :
    P[base+0]? = some (l2wbvSrcDriver (base+1) (base+2) (base+5)) ∧
    P[base+1]? = some pcClog4Body ∧ P[base+2]? = some pcCeilBody ∧ P[base+3]? = some l2wbvDivBody ∧
    P[base+4]? = some (l2wbvLeafBody (base+3)) ∧ P[base+5]? = some (l2wbvBlockBody (base+4)) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [h 0 (by simp [l2wbvSrcLib])]; simp [l2wbvSrcLib]
  · rw [h 1 (by simp [l2wbvSrcLib])]; simp [l2wbvSrcLib]
  · rw [h 2 (by simp [l2wbvSrcLib])]; simp [l2wbvSrcLib]
  · rw [h 3 (by simp [l2wbvSrcLib])]; simp [l2wbvSrcLib]
  · rw [h 4 (by simp [l2wbvSrcLib])]; simp [l2wbvSrcLib]
  · rw [h 5 (by simp [l2wbvSrcLib])]; simp [l2wbvSrcLib]

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
/-- The advance step. -/
theorem l2wbv_src_adv {σ : State} {r : Set ℤ} {a S2 col side j : ℕ}
    (h36 : σ.loc 36 = (a : ℤ)) (h18 : σ.loc 18 = (S2 : ℤ)) (h34 : σ.loc 34 = (col : ℤ))
    (h16 : σ.loc 16 = (side : ℤ)) (h33 : σ.loc 33 = (j : ℤ))
    (hwa : ((a+S2 : ℕ) : ℤ) ≤ lim.word) (hws : (side : ℤ) ≤ lim.word) (hwj : ((j+1 : ℕ) : ℤ) ≤ lim.word)
    (hw1 : ((col+1 : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d l2wbvSrcAdv σ r 100 fun σ' r' => r' = r ∧ σ'.mem = σ.mem ∧
      σ'.loc 36 = ((a+S2 : ℕ) : ℤ) ∧
      (col+1 = side → σ'.loc 34 = 0 ∧ σ'.loc 33 = ((j+1 : ℕ) : ℤ)) ∧
      (col+1 ≠ side → σ'.loc 34 = ((col+1 : ℕ) : ℤ) ∧ σ'.loc 33 = (j : ℤ)) ∧
      ∀ y, y ≠ 33 → y ≠ 34 → y ≠ 36 → σ'.loc y = σ.loc y := by
  unfold l2wbvSrcAdv
  have hw1' : (1 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (Nat.le_add_left 1 col)) hw1
  refine IEnds.setG (x := 36) (ESR.addN (ESR.var h36) (ESR.var h18) hwa) (by simp [Expr.cost] <;> omega)
    fun σ1 a1 o1 n1 => ?_
  have e34 : σ1.loc 34 = (col : ℤ) := by rw [o1 34 (by omega)]; exact h34
  have e16 : σ1.loc 16 = (side : ℤ) := by rw [o1 16 (by omega)]; exact h16
  have e33 : σ1.loc 33 = (j : ℤ) := by rw [o1 33 (by omega)]; exact h33
  refine IEnds.setG (x := 34) (ESR.addN (ESR.var e34) (ESR.const (n := 1) hw1') hw1)
    (by simp [Expr.cost] <;> omega) fun σ2 a2 o2 n2 => ?_
  have e16' : σ2.loc 16 = (side : ℤ) := by rw [o2 16 (by omega)]; exact e16
  have e33' : σ2.loc 33 = (j : ℤ) := by rw [o2 33 (by omega)]; exact e33
  have hE1 : ESR lim σ2 r (v 34) ((col+1 : ℕ) : ℤ) := ESR.var a2
  have hE2 : ESR lim σ2 r (v 16) side := ESR.var e16'
  have cs : Cond.Safe lim σ2 (.eq (v 34) (v 16)) := ⟨hE1.1,hE2.1⟩
  have chs : Cond.Holds σ2 (.eq (v 34) (v 16)) ↔ col+1 = side := by
    simp only [Cond.Holds,hE1.2.1,hE2.2.1]; exact_mod_cast Iff.rfl
  have cr : OracleNativeConditionReads σ2 r (.eq (v 34) (v 16)) := ⟨hE1.2.2,hE2.2.2⟩
  have m2 : σ2.mem = σ.mem := by rw [n2,n1]
  have f36 : σ2.loc 36 = ((a+S2 : ℕ) : ℤ) := by rw [o2 36 (by omega)]; exact a1
  have hfr : ∀ y, y ≠ 33 → y ≠ 34 → y ≠ 36 → σ2.loc y = σ.loc y := fun y h1 h2 h3 => by
    rw [o2 y h2, o1 y h3]
  refine IEnds.ite cs cr (fun h => ?_) (fun h => ?_) (by simp [Cond.cost, Expr.cost] <;> omega)
  · have hc := chs.1 h
    have hk0 : ESR lim σ2 r (k 0) 0 := ESR.const (n := 0) (by omega)
    refine IEnds.setG (x := 34) hk0 (by simp [Expr.cost] <;> omega) fun σ3 a3 o3 n3 => ?_
    have e33'' : σ3.loc 33 = (j : ℤ) := by rw [o3 33 (by omega)]; exact e33'
    have hE33 : ESR lim σ3 r (v 33 +' k 1) ((j+1 : ℕ) : ℤ) :=
      ESR.addN (ESR.var e33'') (ESR.const (n := 1) hw1') hwj
    refine IEnds.set hE33.1 hE33.2.2 (by simp [Expr.cost] <;> omega)
      ⟨rfl,?_,?_,?_,?_,?_⟩
    · simp [n3, m2]
    · show Function.update σ3.loc 33 (Expr.val σ3 (v 33 +' k 1)) 36 = _
      rw [Function.update_of_ne (by omega), o3 36 (by omega)]; exact f36
    · intro _
      refine ⟨?_,?_⟩
      · show Function.update σ3.loc 33 (Expr.val σ3 (v 33 +' k 1)) 34 = _
        rw [Function.update_of_ne (by omega)]; simpa using a3
      · show Function.update σ3.loc 33 (Expr.val σ3 (v 33 +' k 1)) 33 = _
        rw [Function.update_self]; simp [Expr.val, e33'']
    · intro hne; exact absurd hc hne
    · intro y h1 h2 h3
      show Function.update σ3.loc 33 (Expr.val σ3 (v 33 +' k 1)) y = _
      rw [Function.update_of_ne h1, o3 y h2, hfr y h1 h2 h3]
  · have hne : col+1 ≠ side := fun h' => h (chs.2 h')
    refine IEnds.skip ⟨rfl,m2,f36,?_,?_,hfr⟩
    · intro h'; exact absurd h' hne
    · intro _; exact ⟨a2,e33'⟩

set_option maxHeartbeats 16000000 in
/-- The header step. -/
theorem l2wbv_src_head {σ : State} {r : Set ℤ} {g M kk size j0 : ℕ}
    (h7 : σ.loc 7 = (g : ℤ)) (h12 : σ.loc 12 = (M : ℤ)) (h14 : σ.loc 14 = (kk : ℤ))
    (h22 : σ.loc 22 = (size : ℤ)) (h24 : σ.loc 24 = (j0 : ℤ)) (hg : g+2 < lim.space)
    (hw : ((g+3+size : ℕ) : ℤ) ≤ lim.word) (hw2 : (2 : ℤ) ≤ lim.word) :
    IEnds lim P d l2wbvSrcHead σ r 200 fun σ' r' =>
      r' = insert ((g+2 : ℕ) : ℤ) (insert ((g+1 : ℕ) : ℤ) (insert (g : ℤ) r)) ∧
      σ'.mem g = (M : ℤ) ∧ σ'.mem (g+1) = (kk : ℤ) ∧ σ'.mem (g+2) = ((g+3+size : ℕ) : ℤ) ∧
      (∀ z, z ≠ g → z ≠ g+1 → z ≠ g+2 → σ'.mem z = σ.mem z) ∧
      σ'.loc 30 = ((g+2 : ℕ) : ℤ) ∧ σ'.loc 31 = ((g+3 : ℕ) : ℤ) ∧ σ'.loc 33 = (j0 : ℤ) ∧
      σ'.loc 34 = 0 ∧ σ'.loc 36 = ((g+3 : ℕ) : ℤ) ∧
      ∀ y, y ≠ 30 → y ≠ 31 → y ≠ 32 → y ≠ 33 → y ≠ 34 → y ≠ 36 → σ'.loc y = σ.loc y := by
  unfold l2wbvSrcHead
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  have hg1 : ((g+1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : g+1 ≤ g+3+size)) hw
  have hg2 : ((g+2 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : g+2 ≤ g+3+size)) hw
  have hg3 : ((g+3 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : g+3 ≤ g+3+size)) hw
  -- store M at g
  refine IEnds.storeG (b := g) (z := (M : ℤ)) (ESR.var h7) (ESR.var h12) (by omega)
    (by simp [Expr.cost] <;> omega) fun σ1 l1 m1 o1 => ?_
  have s7 : σ1.loc 7 = (g : ℤ) := by rw [l1]; exact h7
  have s14 : σ1.loc 14 = (kk : ℤ) := by rw [l1]; exact h14
  refine IEnds.storeG (b := g+1) (z := (kk : ℤ)) (ESR.addN (ESR.var s7) (ESR.const (n := 1) hw1) hg1)
    (ESR.var s14) (by omega) (by simp [Expr.cost] <;> omega) fun σ2 l2 m2 o2 => ?_
  have t7 : σ2.loc 7 = (g : ℤ) := by rw [l2]; exact s7
  have t22 : σ2.loc 22 = (size : ℤ) := by rw [l2,l1]; exact h22
  refine IEnds.setG (x := 30) (ESR.addN (ESR.var t7) (ESR.const (n := 2) hw2) hg2) (by simp [Expr.cost] <;> omega)
    fun σ3 a3 o3 n3 => ?_
  refine IEnds.setG (x := 31) (ESR.addN (ESR.var a3) (ESR.const (n := 1) hw1) hg3) (by simp [Expr.cost] <;> omega)
    fun σ4 a4 o4 n4 => ?_
  have u22 : σ4.loc 22 = (size : ℤ) := by rw [o4 22 (by omega), o3 22 (by omega)]; exact t22
  refine IEnds.setG (x := 32) (ESR.addN (ESR.var a4) (ESR.var u22) hw) (by simp [Expr.cost] <;> omega)
    fun σ5 a5 o5 n5 => ?_
  have v30 : σ5.loc 30 = ((g+2 : ℕ) : ℤ) := by rw [o5 30 (by omega), o4 30 (by omega)]; exact a3
  refine IEnds.storeG (b := g+2) (z := ((g+3+size : ℕ) : ℤ)) (ESR.var v30) (ESR.var a5) (by omega)
    (by simp [Expr.cost] <;> omega) fun σ6 l6 m6 o6 => ?_
  have w24 : σ6.loc 24 = (j0 : ℤ) := by
    rw [l6, o5 24 (by omega), o4 24 (by omega), o3 24 (by omega), l2, l1]; exact h24
  have w31 : σ6.loc 31 = ((g+3 : ℕ) : ℤ) := by rw [l6, o5 31 (by omega)]; exact a4
  refine IEnds.setG (x := 33) (ESR.var w24) (by simp [Expr.cost] <;> omega) fun σ7 a7 o7 n7 => ?_
  refine IEnds.setG (x := 34) (ESR.const (n := 0) (by omega)) (by simp [Expr.cost] <;> omega)
    fun σ8 a8 o8 n8 => ?_
  have w31' : σ8.loc 31 = ((g+3 : ℕ) : ℤ) := by rw [o8 31 (by omega), o7 31 (by omega)]; exact w31
  have hmem : σ8.mem = σ6.mem := by rw [n8, n7]
  have hm52 : σ5.mem = σ2.mem := by rw [n5, n4, n3]
  have hv31 : ESR lim σ8 (insert ((g+2 : ℕ) : ℤ) (insert ((g+1 : ℕ) : ℤ) (insert (g : ℤ) r))) (v 31) ((g+3 : ℕ) : ℤ) := ESR.var w31'
  refine IEnds.set hv31.1 hv31.2.2 (by simp [Expr.cost] <;> omega)
    ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · show σ8.mem g = _
    rw [hmem, o6 g (by omega), hm52, o2 g (by omega), m1]
  · show σ8.mem (g+1) = _
    rw [hmem, o6 (g+1) (by omega), hm52, m2]
  · show σ8.mem (g+2) = _
    rw [hmem, m6]
  · intro z h1 h2 h3
    show σ8.mem z = _
    rw [hmem, o6 z h3, hm52, o2 z h2, o1 z h1]
  · show Function.update σ8.loc 36 (Expr.val σ8 (v 31)) 30 = _
    rw [Function.update_of_ne (by omega), o8 30 (by omega), o7 30 (by omega), l6, o5 30 (by omega), o4 30 (by omega)]
    exact a3
  · show Function.update σ8.loc 36 (Expr.val σ8 (v 31)) 31 = _
    rw [Function.update_of_ne (by omega)]; exact w31'
  · show Function.update σ8.loc 36 (Expr.val σ8 (v 31)) 33 = _
    rw [Function.update_of_ne (by omega), o8 33 (by omega), a7]
  · show Function.update σ8.loc 36 (Expr.val σ8 (v 31)) 34 = _
    rw [Function.update_of_ne (by omega)]; simpa using a8
  · show Function.update σ8.loc 36 (Expr.val σ8 (v 31)) 36 = _
    rw [Function.update_self]; exact w31'
  · intro y h30 h31 h32 h33 h34 h36
    show Function.update σ8.loc 36 (Expr.val σ8 (v 31)) y = _
    rw [Function.update_of_ne h36, o8 y h34, o7 y h33, l6, o5 y h32, o4 y h31, o3 y h30, l2, l1]

theorem src_addr_lt (S m : ℕ) (hS : 0 < S) (hm : m < S*S) : m/S + S*(m%S) < S*S := by
  have h1 : m/S < S := by rw [Nat.div_lt_iff_lt_mul hS]; exact hm
  have h2 : m%S < S := Nat.mod_lt _ hS
  nlinarith

set_option maxHeartbeats 64000000 in
/-- The block loop. -/
theorem l2wbv_src_loop {pBlk pLeaf pDiv : ℕ}
    (hB : P[pBlk]? = some (l2wbvBlockBody pLeaf)) (hL : P[pLeaf]? = some (l2wbvLeafBody pDiv))
    (hD : P[pDiv]? = some l2wbvDivBody) (hd : d+3 < lim.depth)
    {σ : State} {r : Set ℤ} {mem0 : ℕ → ℤ}
    (n p kk ss inner rt1 S W j0 g : ℕ) (right : Bool) (mu off neg side : ℕ)
    (l9 : σ.loc 9 = (n : ℤ)) (l11 : σ.loc 11 = (p : ℤ)) (l16 : σ.loc 16 = (side : ℤ))
    (l17 : σ.loc 17 = (S : ℤ)) (l18 : σ.loc 18 = ((S*S : ℕ) : ℤ)) (l21 : σ.loc 21 = (W : ℤ))
    (l25 : σ.loc 25 = (ss : ℤ)) (l26 : σ.loc 26 = (inner : ℤ)) (l27 : σ.loc 27 = (mu : ℤ))
    (l28 : σ.loc 28 = (off : ℤ)) (l29 : σ.loc 29 = (neg : ℤ)) (l35 : σ.loc 35 = (rt1 : ℤ))
    (l33 : σ.loc 33 = (j0 : ℤ)) (l34 : σ.loc 34 = 0) (l36 : σ.loc 36 = ((g+3 : ℕ) : ℤ))
    (hmem0 : ∀ z, (z < g ∨ g+3 ≤ z) → σ.mem z = mem0 z)
    (hp : 0 < p) (hmu : mu = if right then side else 1) (hoff : off = if right then n*n else 0)
    (hneg : neg = if right then 1 else 0) (hsq : side*side < 4*p) (hside : 0 < side)
    (hmuS : mu ≤ side) (hssn : inner = 0 ∨ ss+inner ≤ n) (hS : 0 < S)
    (hSp : g+3+W*(S*S) ≤ lim.space) (hRlt : rt1+2*(n*n) ≤ g)
    (hWw : ((g+3+W*(S*S)+6*p+16 : ℕ) : ℤ) ≤ lim.word) (hsp : (lim.space : ℤ) ≤ lim.word)
    (hsideW : (side : ℤ) ≤ lim.word) (hjW : ((j0+W+1 : ℕ) : ℤ) ≤ lim.word)
    (hRlive : ∀ i < 2*(n*n), ((rt1+i : ℕ) : ℤ) ∈ r)
    (hRres : ∀ i < 2*(n*n), ∃ Rn : ℕ, mem0 (rt1+i) = (Rn : ℤ) ∧ Rn < p) :
    IEnds lim P d (Stmt.for 37 (v 21) (
      .call pBlk [v 33,v 34,v 36,v 9,v 11,v 27,v 25,v 26,v 35,v 28,v 29,v 17] 38 ;; l2wbvSrcAdv))
      σ r (850*(W*(S*S))+20) fun σ' r' => r ⊆ r' ∧
        (∀ z, (z < g ∨ g+3+W*(S*S) ≤ z) → σ'.mem z = mem0 z) ∧
        (∀ z, g ≤ z → z < g+3 → σ'.mem z = σ.mem z) ∧
        (∀ t < W, ∀ m < S*S, ((g+3+t*(S*S)+m/S+S*(m%S) : ℕ) : ℤ) ∈ r' ∧
          σ'.mem (g+3+t*(S*S)+m/S+S*(m%S)) = srcV n p side ss inner (fun i => mem0 (rt1+i)) right j0 side t m) ∧
        ∀ y, y ≠ 33 → y ≠ 34 → y ≠ 36 → y ≠ 37 → y ≠ 38 → σ'.loc y = σ.loc y := by
  have hSS : 1 ≤ S*S := Nat.mul_pos hS hS
  have hWsp : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsp
  have hWW : ∀ z : ℕ, z ≤ g+3+W*(S*S)+6*p+16 → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hWw
  -- the invariant
  let I : ℕ → State → Set ℤ → Prop := fun t σ' r' => r ⊆ r' ∧ σ'.loc 9 = (n : ℤ) ∧ σ'.loc 11 = (p : ℤ) ∧
    σ'.loc 16 = (side : ℤ) ∧ σ'.loc 17 = (S : ℤ) ∧ σ'.loc 18 = ((S*S : ℕ) : ℤ) ∧ σ'.loc 21 = (W : ℤ) ∧
    σ'.loc 25 = (ss : ℤ) ∧ σ'.loc 26 = (inner : ℤ) ∧ σ'.loc 27 = (mu : ℤ) ∧ σ'.loc 28 = (off : ℤ) ∧
    σ'.loc 29 = (neg : ℤ) ∧ σ'.loc 35 = (rt1 : ℤ) ∧
    σ'.loc 33 = ((j0+t/side : ℕ) : ℤ) ∧ σ'.loc 34 = ((t%side : ℕ) : ℤ) ∧
    σ'.loc 36 = ((g+3+t*(S*S) : ℕ) : ℤ) ∧
    (∀ z, (z < g ∨ g+3+t*(S*S) ≤ z) → σ'.mem z = mem0 z) ∧
    (∀ z, g ≤ z → z < g+3 → σ'.mem z = σ.mem z) ∧
    (∀ t' < t, ∀ m < S*S, ((g+3+t'*(S*S)+m/S+S*(m%S) : ℕ) : ℤ) ∈ r' ∧
      σ'.mem (g+3+t'*(S*S)+m/S+S*(m%S)) = srcV n p side ss inner (fun i => mem0 (rt1+i)) right j0 side t' m) ∧
    ∀ y, y ≠ 33 → y ≠ 34 → y ≠ 36 → y ≠ 37 → y ≠ 38 → σ'.loc y = σ.loc y
  have hstart : I 0 { σ with loc := Function.update σ.loc 37 0 } r := by
    refine ⟨subset_rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa using l9
    · simpa using l11
    · simpa using l16
    · simpa using l17
    · simpa using l18
    · simpa using l21
    · simpa using l25
    · simpa using l26
    · simpa using l27
    · simpa using l28
    · simpa using l29
    · simpa using l35
    · simpa using l33
    · simpa using l34
    · simpa using l36
    · intro z hz; exact hmem0 z (by simpa using hz)
    · intro z _ _; rfl
    · intro t' ht'; exact absurd ht' (Nat.not_lt_zero _)
    · intro y _ _ _ h37 _; simp [Function.update_of_ne h37]
  have hWS : W ≤ W*(S*S) := Nat.le_mul_of_pos_right _ hSS
  refine IEnds.for (i := 37) (hi := v 21) I W (640*(S*S)+200) hstart ?round ?done ?bound
    (hWsp W (by omega)) ?hT
  case hT =>
    have : W*((v 21).cost+(640*(S*S)+200)+7) = 640*(W*(S*S))+208*W := by simp [Expr.cost]; ring
    rw [this]; simp [Expr.cost]; omega
  case bound =>
    intro t σ' r' ht hloc hI
    exact ESR.var (lim := lim) (r := r') hI.2.2.2.2.2.2.1
  case done =>
    intro σ' r' hloc hI
    obtain ⟨hr0,i9,i11,i16,i17,i18,i21,i25,i26,i27,i28,i29,i35,i33,i34,i36,iout,ihead,idone,ifr⟩ := hI
    exact ⟨hr0,iout,ihead,fun t ht => idone t ht,ifr⟩
  case round =>
    intro t σ' r' ht hloc hI
    obtain ⟨hr0,i9,i11,i16,i17,i18,i21,i25,i26,i27,i28,i29,i35,i33,i34,i36,iout,ihead,idone,ifr⟩ := hI
    have hSSt : (t+1)*(S*S) ≤ W*(S*S) := Nat.mul_le_mul_right _ ht
    have hcol : t%side < side := Nat.mod_lt _ hside
    let D : BlkD := ⟨right,n,p,mu,ss,inner,rt1,off,neg,S,g+3+t*(S*S),j0+t/side,t%side,side,
      fun i => mem0 (rt1+i)⟩
    have K : BlkOK lim D σ'.mem r' := by
      refine ⟨hp,hmu,hoff,hneg,?_,?_,hS,?_,hRlt.trans (by show g ≤ g+3+t*(S*S); omega),?_,?_⟩
      · show mu*(t%side) < 4*p
        calc mu*(t%side) ≤ side*(t%side) := Nat.mul_le_mul_right _ hmuS
          _ < side*side := Nat.mul_lt_mul_of_pos_left hcol hside
          _ < 4*p := hsq
      · intro _ tt htt
        rcases hssn with h | h
        · exfalso; have : tt < inner := htt; omega
        · exact h
      · show g+3+t*(S*S)+S*S ≤ lim.space
        have h := hSSt; rw [Nat.add_mul, Nat.one_mul] at h; clear * - h hSp; omega
      · show ((g+3+t*(S*S)+S*S+6*p+16 : ℕ) : ℤ) ≤ lim.word
        refine le_trans (by exact_mod_cast (by have h := hSSt; rw [Nat.add_mul, Nat.one_mul] at h; clear * - h; omega : g+3+t*(S*S)+S*S+6*p+16 ≤ g+3+W*(S*S)+6*p+16)) hWw
      · intro i hi
        have hi' : i < 2*(n*n) := hi
        refine ⟨hr0 (hRlive i hi'),?_,?_⟩
        · show σ'.mem (rt1+i) = mem0 (rt1+i)
          exact iout _ (Or.inl (by omega))
        · obtain ⟨Rn,h1,h2⟩ := hRres i hi'
          exact ⟨Rn,h1,h2⟩
    have hmain := l2wbv_block_imeets (lim := lim) (P := P) (d := d+1) hB hL hD (by omega) K
    refine IEnds.callG (x := 38) hmain
      (.cons (ESR.var i33) (.cons (ESR.var i34) (.cons (ESR.var i36) (.cons (ESR.var i9)
        (.cons (ESR.var i11) (.cons (ESR.var i27) (.cons (ESR.var i25) (.cons (ESR.var i26)
        (.cons (ESR.var i35) (.cons (ESR.var i28) (.cons (ESR.var i29) (.cons (ESR.var i17) .nil))))))))))))
      (by omega) (by simp [Expr.cost, D]; omega)
      fun ret μ' r'' ⟨hret,hsub,hfr,hcells⟩ σ2 a2 o2 n2 => ?_
    have e1 : (t+1)*(S*S) = t*(S*S)+S*S := by ring
    have s36 : σ2.loc 36 = ((g+3+t*(S*S) : ℕ) : ℤ) := by rw [o2 36 (by omega)]; exact i36
    have s18 : σ2.loc 18 = ((S*S : ℕ) : ℤ) := by rw [o2 18 (by omega)]; exact i18
    have s34 : σ2.loc 34 = ((t%side : ℕ) : ℤ) := by rw [o2 34 (by omega)]; exact i34
    have s16 : σ2.loc 16 = (side : ℤ) := by rw [o2 16 (by omega)]; exact i16
    have s33 : σ2.loc 33 = ((j0+t/side : ℕ) : ℤ) := by rw [o2 33 (by omega)]; exact i33
    have hadv := l2wbv_src_adv (lim := lim) (P := P) (d := d) (σ := σ2) (r := r'') (a := g+3+t*(S*S))
      (S2 := S*S) (col := t%side) (side := side) (j := j0+t/side) s36 s18 s34 s16 s33
      (hWsp _ (by omega)) hsideW
      (le_trans (by exact_mod_cast (by have := Nat.div_le_self t side; omega : j0+t/side+1 ≤ j0+W+1)) hjW)
      (le_trans (by exact_mod_cast hcol) hsideW)
    refine hadv.mono (by simp [Expr.cost, D]; omega) ?_
    rintro σ3 r3 ⟨hr3,hm3,h36',hc1,hc2,hfr3⟩
    subst hr3
    have hmem3 : σ3.mem = μ' := by rw [hm3, n2]
    have f37 : σ3.loc 37 = (t : ℤ) := by
      rw [hfr3 37 (by omega) (by omega) (by omega), o2 37 (by omega)]; exact hloc
    have fr : ∀ y, y ≠ 33 → y ≠ 34 → y ≠ 36 → y ≠ 38 → σ3.loc y = σ'.loc y := fun y a b c' d' => by
      rw [hfr3 y a b c', o2 y d']
    have U : ∀ y, y ≠ 37 → ({ σ3 with loc := Function.update σ3.loc 37 ((t : ℤ)+1) } : State).loc y =
        σ3.loc y := fun y hy => Function.update_of_ne hy _ _
    refine ⟨f37,?_⟩
    obtain ⟨ho1,ho2⟩ := blk_odo t side hside
    have hAT : ∀ z, (z < g ∨ g+3+(t+1)*(S*S) ≤ z) → (z < g+3+t*(S*S) ∨ g+3+t*(S*S)+S*S ≤ z) := fun z hz => by
      rcases hz with hz | hz
      · left; omega
      · right; omega
    refine ⟨hr0.trans hsub,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [U 9 (by omega), fr 9 (by omega) (by omega) (by omega) (by omega)]; exact i9
    · rw [U 11 (by omega), fr 11 (by omega) (by omega) (by omega) (by omega)]; exact i11
    · rw [U 16 (by omega), fr 16 (by omega) (by omega) (by omega) (by omega)]; exact i16
    · rw [U 17 (by omega), fr 17 (by omega) (by omega) (by omega) (by omega)]; exact i17
    · rw [U 18 (by omega), fr 18 (by omega) (by omega) (by omega) (by omega)]; exact i18
    · rw [U 21 (by omega), fr 21 (by omega) (by omega) (by omega) (by omega)]; exact i21
    · rw [U 25 (by omega), fr 25 (by omega) (by omega) (by omega) (by omega)]; exact i25
    · rw [U 26 (by omega), fr 26 (by omega) (by omega) (by omega) (by omega)]; exact i26
    · rw [U 27 (by omega), fr 27 (by omega) (by omega) (by omega) (by omega)]; exact i27
    · rw [U 28 (by omega), fr 28 (by omega) (by omega) (by omega) (by omega)]; exact i28
    · rw [U 29 (by omega), fr 29 (by omega) (by omega) (by omega) (by omega)]; exact i29
    · rw [U 35 (by omega), fr 35 (by omega) (by omega) (by omega) (by omega)]; exact i35
    · rw [U 33 (by omega)]
      by_cases hc : t%side+1 = side
      · rw [(hc1 hc).2, (ho1 hc).1]; push_cast; ring
      · rw [(hc2 hc).2, (ho2 hc).1]
    · rw [U 34 (by omega)]
      by_cases hc : t%side+1 = side
      · rw [(hc1 hc).1, (ho1 hc).2]; simp
      · rw [(hc2 hc).1, (ho2 hc).2]
    · rw [U 36 (by omega), h36', e1]; push_cast; ring
    · intro z hz
      show σ3.mem z = _
      rw [hmem3, hfr z (hAT z hz)]; exact iout z (by omega)
    · intro z h1 h2
      show σ3.mem z = _
      rw [hmem3, hfr z (Or.inl (show z < g+3+t*(S*S) by omega))]; exact ihead z h1 h2
    · intro t' ht' m hm
      show _ ∧ σ3.mem _ = _
      by_cases hte : t' = t
      · subst hte
        obtain ⟨hc1',hc2'⟩ := hcells m hm
        rw [hmem3]
        exact ⟨hc1',hc2'⟩
      · have ht'' : t'+1 ≤ t := by omega
        have hlt := src_addr_lt S m hS hm
        have hle : (t'+1)*(S*S) ≤ t*(S*S) := Nat.mul_le_mul_right _ ht''
        have e2 : (t'+1)*(S*S) = t'*(S*S)+S*S := by ring
        obtain ⟨h1,h2⟩ := idone t' (by omega) m hm
        refine ⟨hsub h1,?_⟩
        rw [hmem3, hfr _ (Or.inl (show g+3+t'*(S*S)+m/S+S*(m%S) < g+3+t*(S*S) by omega))]; exact h2
    · intro y h33 h34 h36 h37 h38
      rw [U y h37, fr y h33 h34 h36 h38]; exact ifr y h33 h34 h36 h37 h38
theorem srcJ0_le (n c kk B band W0 : ℕ) (hck : c ≤ kk) (hn : n ≤ W0)
    (hn4 : n*(2^kk*2^kk*B) ≤ W0) : srcJ0 n (2^c) c kk B band ≤ W0 := by
  unfold srcJ0
  split_ifs with h
  · obtain ⟨-,hb⟩ := h
    have hpe : 2^c*2^(2*kk-c) = 2^kk*2^kk := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc band*(B*2^(2*kk-c)) ≤ (n*2^c)*(B*2^(2*kk-c)) := Nat.mul_le_mul_right _ hb.le
      _ = n*(2^kk*2^kk*B) := by
          rw [show n*2^c*(B*2^(2*kk-c)) = n*B*(2^c*2^(2*kk-c)) by ring, hpe]; ring
      _ ≤ W0 := hn4
  · exact hn

set_option maxHeartbeats 64000000 in
/-- The driver. -/
theorem l2wbv_src_run {pClog pCeil pBlk pLeaf pDiv : ℕ}
    (hC : P[pClog]? = some pcClog4Body) (hCe : P[pCeil]? = some pcCeilBody)
    (hB : P[pBlk]? = some (l2wbvBlockBody pLeaf)) (hL : P[pLeaf]? = some (l2wbvLeafBody pDiv))
    (hD : P[pDiv]? = some l2wbvDivBody) (hd : d+3 < lim.depth)
    {mem : ℕ → ℤ} {live : Set ℤ} (lay rt B : ℕ) (w : ℤ) (bL bR slab g stop n s p M kk W0 : ℕ)
    (hMd : M = Nat.clog 4 (s*p)) (hT : ∀ j, j < M+kk ↔ 1000*j < 10107*M)
    (hstop : mem (lay+10) = (stop : ℤ)) (hl10 : ((lay+10 : ℕ) : ℤ) ∈ live)
    (c0 : mem stop = (n : ℤ)) (c5 : mem (stop+5) = (s : ℤ)) (c6 : mem (stop+6) = (p : ℤ))
    (lc0 : ((stop : ℕ) : ℤ) ∈ live) (lc5 : ((stop+5 : ℕ) : ℤ) ∈ live) (lc6 : ((stop+6 : ℕ) : ℤ) ∈ live)
    (hsp1 : lay+10 < lim.space) (hsp2 : stop+6 < lim.space) (hp : 0 < p) (hB1 : 1 ≤ B)
    (hWn : ∀ z : ℕ, z ≤ W0 → (z : ℤ) ≤ lim.word)
    (hW0 : 20000 ≤ W0) (hnW : n ≤ W0) (hsW : s ≤ W0) (hpW : p ≤ W0) (hlayW : lay+10 ≤ W0)
    (hstopW : stop+6 ≤ W0) (hsize : 2^kk*2^kk*B*(2^M*2^M) ≤ W0) (hpowc : 4^(Nat.clog 4 p) ≤ W0)
    (hn4 : n*(2^kk*2^kk*B) ≤ W0) (hnn : n*n ≤ W0) (hsn : s ≤ n)
    (hrtW : rt+1 ≤ W0)
    (hs1 : 1 ≤ s) (hck : Nat.clog 4 p ≤ kk) (hbig : 1000*(M+kk)+10107*M+21000 ≤ W0)
    (hjW : n*(2^kk*2^kk*B)+n+(2^kk*2^kk*B)+1 ≤ W0)
    (hsq : 2^(Nat.clog 4 p)*2^(Nat.clog 4 p) < 4*p)
    (hRlt : rt+1+2*(n*n) ≤ g) (hRlive : ∀ i < 2*(n*n), ((rt+1+i : ℕ) : ℤ) ∈ live)
    (hRres : ∀ i < 2*(n*n), ∃ Rn : ℕ, mem (rt+1+i) = (Rn : ℤ) ∧ Rn < p)
    (hg : g+3+2^kk*2^kk*B*(2^M*2^M)+6*p+16 ≤ lim.space) (hsp : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d (l2wbvSrcDriver pClog pCeil pBlk)
      ⟨frame [(lay : ℤ),(rt : ℤ),(B : ℤ),w,(bL : ℤ),(bR : ℤ),(slab : ℤ),(g : ℤ)],mem⟩ live
      (5000+300*(M+kk)+850*(2^kk*2^kk*B*(2^M*2^M)))
      fun σ' r' => σ'.loc 0 = ((g+2 : ℕ) : ℤ) ∧ live ⊆ r' ∧
        (∀ z, (z < g ∨ g+3+2^kk*2^kk*B*(2^M*2^M) ≤ z) → σ'.mem z = mem z) ∧
        σ'.mem g = (M : ℤ) ∧ σ'.mem (g+1) = (kk : ℤ) ∧
        σ'.mem (g+2) = ((g+3+2^kk*2^kk*B*(2^M*2^M) : ℕ) : ℤ) ∧
        (g : ℤ) ∈ r' ∧ ((g+1 : ℕ) : ℤ) ∈ r' ∧ ((g+2 : ℕ) : ℤ) ∈ r' ∧
        ∀ t < 2^kk*2^kk*B, ∀ m < 2^M*2^M,
          ((g+3+t*(2^M*2^M)+m/2^M+2^M*(m%2^M) : ℕ) : ℤ) ∈ r' ∧
          σ'.mem (g+3+t*(2^M*2^M)+m/2^M+2^M*(m%2^M)) =
            srcV n p (2^(Nat.clog 4 p)) (srcSS n s slab) (srcInner n s slab)
              (fun i => mem (rt+1+i)) (decide (w = 1))
              (srcJ0 n (2^(Nat.clog 4 p)) (Nat.clog 4 p) kk B (if w = 1 then bR else bL))
              (2^(Nat.clog 4 p)) t m := by
  unfold l2wbvSrcDriver
  refine IEnds.seq _ (l2wbv_src_setup (lim := lim) (P := P) (d := d) (pClog := pClog) (pCeil := pCeil)
    hC hCe (by omega) lay rt B w bL bR slab g stop n s p M kk W0 hMd hT hstop hl10 c0 c5 c6 lc0 lc5 lc6
    hsp1 hsp2 hp hB1 hWn hW0 hnW hsW hpW hlayW hstopW hsize hpowc hn4 hnn hsn hrtW hs1 hck hbig)
    ?_ (by omega)
  rintro σ1 r1 ⟨hlr1,m1,a0,a1,a2,a3,a4,a5,a6,a7,a9,a10,a11,a12,a14,a16,a17,a18,a21,a22,a24,a25,a26,
    a27,a28,a29,a35⟩
  have hWsp : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsp
  have hS : 0 < 2^M := Nat.two_pow_pos M
  have hside : 0 < 2^(Nat.clog 4 p) := Nat.two_pow_pos _
  refine IEnds.seq _ (l2wbv_src_head (lim := lim) (P := P) (d := d) (σ := σ1) (r := r1) (g := g) (M := M)
    (kk := kk) (size := 2^kk*2^kk*B*(2^M*2^M))
    (j0 := srcJ0 n (2^(Nat.clog 4 p)) (Nat.clog 4 p) kk B (if w = 1 then bR else bL))
    a7 a12 a14 a22 a24 (by omega) (hWsp _ (by omega)) (hWn 2 (by omega))) ?_ (by omega)
  rintro σ2 r2 ⟨hr2,mg,mg1,mg2,mfr,f30,f31,f33,f34,f36,hfr2⟩
  subst hr2
  have hfr2' : ∀ y, y < 30 → σ2.loc y = σ1.loc y := fun y hy => hfr2 y (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have hj0 : srcJ0 n (2^(Nat.clog 4 p)) (Nat.clog 4 p) kk B (if w = 1 then bR else bL) ≤
      n*(2^kk*2^kk*B)+n := srcJ0_le n _ kk B _ _ hck (by omega) (by omega)
  have hssn : srcInner n s slab = 0 ∨ srcSS n s slab+srcInner n s slab ≤ n := by
    unfold srcInner srcSS
    by_cases h : slab < n ∧ slab*s < n
    · right; simp only [if_pos h, if_pos h.1]; omega
    · left; simp [h]
  refine IEnds.seq _ (l2wbv_src_loop (lim := lim) (P := P) (d := d) hB hL hD hd (σ := σ2) (mem0 := mem)
    n p kk (srcSS n s slab) (srcInner n s slab) (rt+1) (2^M) (2^kk*2^kk*B)
    (srcJ0 n (2^(Nat.clog 4 p)) (Nat.clog 4 p) kk B (if w = 1 then bR else bL)) g (decide (w = 1))
    (if w = 1 then 2^(Nat.clog 4 p) else 1) (if w = 1 then n*n else 0) (if w = 1 then 1 else 0)
    (2^(Nat.clog 4 p))
    ((hfr2' 9 (by omega)).trans a9) ((hfr2' 11 (by omega)).trans a11) ((hfr2' 16 (by omega)).trans a16)
    ((hfr2' 17 (by omega)).trans a17) ((hfr2' 18 (by omega)).trans a18) ((hfr2' 21 (by omega)).trans a21)
    ((hfr2' 25 (by omega)).trans a25) ((hfr2' 26 (by omega)).trans a26) ((hfr2' 27 (by omega)).trans a27)
    ((hfr2' 28 (by omega)).trans a28) ((hfr2' 29 (by omega)).trans a29) ((hfr2 35 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans a35)
    f33 f34 f36
    (fun z hz => by rw [mfr z (by omega) (by omega) (by omega), m1])
    hp (by simp) (by simp) (by simp) hsq hside
    (by split_ifs <;> first | exact le_rfl | exact Nat.one_le_two_pow) hssn hS (by omega) hRlt
    (le_trans (by exact_mod_cast (by omega : g+3+2^kk*2^kk*B*(2^M*2^M)+6*p+16 ≤ lim.space)) hsp) hsp
    (hWn _ (le_trans (Nat.pow_le_pow_right (by norm_num) hck) (le_trans (Nat.le_mul_of_pos_right _
      (Nat.one_le_two_pow)) (le_trans (Nat.le_mul_of_pos_right _ hB1) (le_trans (Nat.le_mul_of_pos_right _
      (Nat.mul_pos hS hS)) hsize)))))
    (hWn _ (by omega))
    (fun i hi => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (hlr1 (hRlive i hi)))))
    hRres) ?_ (by omega)
  rintro σ3 r3 ⟨hl,hout,hhead,hcells,hfr3⟩
  have f30' : σ3.loc 30 = ((g+2 : ℕ) : ℤ) := by
    rw [hfr3 30 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact f30
  have hr13 : live ⊆ r3 := hlr1.trans (((Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans
    (Set.subset_insert _ _))).trans hl)
  have hv30 : ESR lim σ3 r3 (v 30) ((g+2 : ℕ) : ℤ) := ESR.var f30'
  refine IEnds.set hv30.1 hv30.2.2 (by simp [Expr.cost]; omega)
    ⟨?_,hr13,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · show Function.update σ3.loc 0 (Expr.val σ3 (v 30)) 0 = _
    rw [Function.update_self]; exact f30'
  · intro z hz; exact hout z hz
  · rw [show g = g from rfl]; exact (hhead g le_rfl (by omega)).trans mg
  · exact (hhead (g+1) (by omega) (by omega)).trans mg1
  · exact (hhead (g+2) (by omega) (by omega)).trans mg2
  · exact hl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  · exact hl (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  · exact hl (Set.mem_insert _ _)
  · exact hcells

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw bands: the band source (part Src)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

set_option maxHeartbeats 64000000 in
theorem l2wbv_src_spec (ps : PlanStage) (base : ℕ) (P : Program)
    (hInst : Installed P base (l2wbvSrcLib base)) (lim : Limits) (d : ℕ) (x : OracleInst)
    [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost)
    (mem : ℕ → ℤ) (live : Set ℤ) (rt f₁ e₁ g : ℕ) (w : ℤ) (bL bR slab : ℕ)
    (hLaid : L2LaidAt ps lim x hp source plan gh mem live gh.lay) (hlay : gh.lay+11 ≤ g)
    (hRes : L2WBVResAt x source mem live rt f₁ e₁) (he : e₁ ≤ g)
    (hDep : d+4 ≤ lim.depth) (hSp : g+l2wbvSrcScratch (foldedScratchOracleTask.pars x) ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hWd : (l2wbvSrcWord (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word) :
    IMeets lim P (base+0) d
      [(gh.lay : ℤ),(rt : ℤ),(pcB x hp : ℤ),w,(bL : ℤ),(bR : ℤ),(slab : ℤ),(g : ℤ)]
      mem live (7000*l2wbvRootLine x hp)
      fun ret μ' live' => ∃ bt f : ℕ, ret = (bt : ℤ) ∧ g ≤ bt ∧ bt ≤ f ∧
        f ≤ g+l2wbvSrcScratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z, (z < g ∨ f ≤ z) → μ' z = mem z) ∧
        L2WBVSrcTabAt x hp
          (l2wbvSrcVal x hp (fun c => mem (rt+1+c)) slab (decide (w = 1)) (if w = 1 then bR else bL))
          1 μ' live' bt f ∧ L2WBVMetaAt x hp μ' live' bt := by
  obtain ⟨hb0,hb1,hb2,hb3,hb4,hb5⟩ := l2wbvSrcLib_installed hInst
  obtain ⟨hIn,hCtx,hCtxL,hStopLay,hLayL,hdr,ragged,lengths,h1,h2,h9,h10,-⟩ := hLaid
  have hpre := hIn.1.pre
  have hs1 : 1 ≤ x.s := hpre.2.1
  have hsn : x.s ≤ x.n := hpre.2.2.1
  have cx : ∀ i (hi : i < 14), mem (gh.stop+i) = (passContext x hp gh.fr₀ gh.stop)[i]'(by
      simpa [passContext,slabArgVals,foldedScratchOracleTask] using hi) := fun i hi => hCtx i _
  have c0 : mem gh.stop = (x.n : ℤ) := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using cx 0 (by norm_num)
  have c5 : mem (gh.stop+5) = (x.s : ℤ) := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using cx 5 (by norm_num)
  have c6 : mem (gh.stop+6) = (x.p : ℤ) := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using cx 6 (by norm_num)
  have lc : ∀ i < 14, ((gh.stop+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hCtxL i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have lc0 : ((gh.stop : ℕ) : ℤ) ∈ live := by simpa using lc 0 (by norm_num)
  have l10 : ((gh.lay+10 : ℕ) : ℤ) ∈ live := by
    have := hLayL 10 (by norm_num) (by norm_num); push_cast; exact this
  have hstop : mem (gh.lay+10) = (gh.stop : ℤ) := h10
  -- sizes
  have hL12 : mid x hp+outer x hp ≤ 12^(mid x hp+outer x hp) := (Nat.lt_pow_self (by norm_num)).le
  have hRL : l2wbvRootLine x hp = 12^(mid x hp+outer x hp)*(2*(mid x hp+outer x hp)+1) := rfl
  have hBle := l2wbv_pcB_le x hp
  have hB1 := l2wbv_pcB_pos x hp
  have hsz8 := src_size_le (mid x hp) (outer x hp) (pcB x hp) hBle
  have h816 : 8^(mid x hp+outer x hp) ≤ 16^(mid x hp+outer x hp) := Nat.pow_le_pow_left (by norm_num) _
  have h812 : 8^(mid x hp+outer x hp) ≤ 12^(mid x hp+outer x hp) := Nat.pow_le_pow_left (by norm_num) _
  have hF1 : 1 ≤ 16^(mid x hp+outer x hp) := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨wn,wp,wnn,wF,wnF,wjn,wp4⟩ := src_word_le x.n x.p (16^(mid x hp+outer x hp)) hF1
  have hk10 : outer x hp ≤ 10*mid x hp := l2wbrOut_le (foldedScratchOracleTask.pars x)
  have hck := l2wbv_side_dvd x hp hs1
  have hsq := src_sq_lt x.p hp
  have hclogM : mid x hp = Nat.clog 4 (x.s*x.p) := rfl
  obtain ⟨hTiff,hT11,hMT⟩ := pcCeil_facts (mid x hp) _ (pcW_eq x hp)
  have hT : ∀ j, j < mid x hp+outer x hp ↔ 1000*j < 10107*mid x hp := hTiff
  have hWd' : ((2*(x.n+1)^2*(x.p+1)^2*16^(mid x hp+outer x hp)+21000+
      11107*(mid x hp+outer x hp) : ℕ) : ℤ) ≤ lim.word := hWd
  have hSc : l2wbvSrcScratch (foldedScratchOracleTask.pars x) = 3+16^(mid x hp+outer x hp)+6*x.p+16 := rfl
  have hSp' : g+(3+16^(mid x hp+outer x hp)+6*x.p+16) ≤ lim.space := hSp
  have hmaxle : ((max (2*(x.n+1)^2*(x.p+1)^2*16^(mid x hp+outer x hp)+21000+
      11107*(mid x hp+outer x hp)) lim.space : ℕ) : ℤ) ≤ lim.word := by
    rw [Nat.cast_max]; exact max_le hWd' hsw
  have hWn : ∀ z : ℕ, z ≤ max (2*(x.n+1)^2*(x.p+1)^2*16^(mid x hp+outer x hp)+21000+
      11107*(mid x hp+outer x hp)) lim.space → (z : ℤ) ≤ lim.word :=
    fun z hz => le_trans (by exact_mod_cast hz) hmaxle
  have hWa := le_max_left (2*(x.n+1)^2*(x.p+1)^2*16^(mid x hp+outer x hp)+21000+
      11107*(mid x hp+outer x hp)) lim.space
  have hWb := le_max_right (2*(x.n+1)^2*(x.p+1)^2*16^(mid x hp+outer x hp)+21000+
      11107*(mid x hp+outer x hp)) lim.space
  generalize max (2*(x.n+1)^2*(x.p+1)^2*16^(mid x hp+outer x hp)+21000+
      11107*(mid x hp+outer x hp)) lim.space = W0 at hWn hWa hWb
  have hsize : 2^outer x hp*2^outer x hp*pcB x hp*(2^mid x hp*2^mid x hp) ≤ 16^(mid x hp+outer x hp) :=
    hsz8.trans h816
  have hWd1 : 2^outer x hp*2^outer x hp*pcB x hp ≤ 16^(mid x hp+outer x hp) :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))) hsize
  obtain ⟨hResA,hResB,hResC,hResD,hResE⟩ := hRes
  have hRlt : rt+1+2*(x.n*x.n) ≤ g := by omega
  have hRlive : ∀ i < 2*(x.n*x.n), ((rt+1+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hResD (1+i) (by omega) (by push_cast; omega)
    have e : (rt : ℤ)+(1+(i : ℤ)) = ((rt+1+i : ℕ) : ℤ) := by push_cast; ring
    rw [e] at this; exact this
  have hRres : ∀ i < 2*(x.n*x.n), ∃ Rn : ℕ, mem (rt+1+i) = (Rn : ℤ) ∧ Rn < x.p := fun i hi => by
    have hpz : (0 : ℤ) < x.p := by exact_mod_cast hp
    have key : ∀ v : ℤ, ∃ Rn : ℕ, v % (x.p : ℤ) = (Rn : ℤ) ∧ Rn < x.p := fun v =>
      ⟨(v % (x.p : ℤ)).toNat, (Int.toNat_of_nonneg (Int.emod_nonneg _ hpz.ne')).symm,
        by have := Int.emod_lt_of_pos v hpz; omega⟩
    rcases Nat.lt_or_ge i (x.n*x.n) with hlt | hge
    · have hn : 0 < x.n := by
        rcases Nat.eq_zero_or_pos x.n with h0 | h0
        · rw [h0] at hlt; simp at hlt
        · exact h0
      have ha : i/x.n < x.n := by rw [Nat.div_lt_iff_lt_mul hn]; exact hlt
      have hb : i%x.n < x.n := Nat.mod_lt _ hn
      have := (hResE (i/x.n) ha (i%x.n) hb).1
      rw [Nat.div_add_mod'] at this
      obtain ⟨Rn,r1,r2⟩ := key (source (x.bc+i/x.n*x.n+i%x.n))
      exact ⟨Rn,this.trans r1,r2⟩
    · have hn : 0 < x.n := by
        rcases Nat.eq_zero_or_pos x.n with h0 | h0
        · rw [h0] at hi; simp at hi
        · exact h0
      have hj : i-x.n*x.n < x.n*x.n := by omega
      have ha : (i-x.n*x.n)/x.n < x.n := by rw [Nat.div_lt_iff_lt_mul hn]; exact hj
      have hb : (i-x.n*x.n)%x.n < x.n := Nat.mod_lt _ hn
      have := (hResE ((i-x.n*x.n)/x.n) ha ((i-x.n*x.n)%x.n) hb).2
      rw [Nat.div_add_mod', show rt+1+x.n*x.n+(i-x.n*x.n) = rt+1+i by omega] at this
      obtain ⟨Rn,r1,r2⟩ := key (source (x.ac+(i-x.n*x.n)/x.n*x.n+(i-x.n*x.n)%x.n))
      exact ⟨Rn,this.trans r1,r2⟩
  have hRL1 := l2wbvRootLine_pos x hp
  have hRLge : 12^(mid x hp+outer x hp) ≤ l2wbvRootLine x hp := by
    rw [hRL]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hjW : x.n*(2^outer x hp*2^outer x hp*pcB x hp)+x.n+(2^outer x hp*2^outer x hp*pcB x hp)+1 ≤ W0 := by
    have h1 : (x.n+1)*(2^outer x hp*2^outer x hp*pcB x hp+1) ≤ (x.n+1)*(16^(mid x hp+outer x hp)+1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hT : 1 ≤ 16^(mid x hp+outer x hp) := Nat.one_le_pow _ _ (by norm_num)
    have hP : 1 ≤ (x.p+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hA : (x.n+1)*16^(mid x hp+outer x hp) ≤ (x.n+1)^2*(x.p+1)^2*16^(mid x hp+outer x hp) :=
      calc (x.n+1)*16^(mid x hp+outer x hp) ≤ (x.n+1)*(x.n+1)*16^(mid x hp+outer x hp) :=
            Nat.mul_le_mul_right _ (Nat.le_mul_self _)
        _ = (x.n+1)^2*1*16^(mid x hp+outer x hp) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hP)
    have hB : x.n+1 ≤ (x.n+1)*16^(mid x hp+outer x hp) := Nat.le_mul_of_pos_right _ hT
    have e1 : (x.n+1)*(16^(mid x hp+outer x hp)+1) = (x.n+1)*16^(mid x hp+outer x hp)+(x.n+1) := by ring
    have e2 : 2*(x.n+1)^2*(x.p+1)^2*16^(mid x hp+outer x hp) = 2*((x.n+1)^2*(x.p+1)^2*16^(mid x hp+outer x hp)) := by ring
    have e3 : x.n*(2^outer x hp*2^outer x hp*pcB x hp)+x.n+(2^outer x hp*2^outer x hp*pcB x hp)+1 = (x.n+1)*(2^outer x hp*2^outer x hp*pcB x hp+1) := by ring
    rw [e1] at h1; rw [e2] at hWa; rw [e3]
    clear * - h1 hWa hA hB; omega
  have hrun := l2wbv_src_run (lim := lim) (P := P) (d := d) (pClog := base+1) (pCeil := base+2)
    (pBlk := base+5) (pLeaf := base+4) (pDiv := base+3) hb1 hb2 hb5 hb4 hb3 (by omega)
    (mem := mem) (live := live)
    gh.lay rt (pcB x hp) w bL bR slab g gh.stop x.n x.s x.p (mid x hp) (outer x hp) W0 hclogM hT hstop l10
    c0 c5 c6 lc0 (lc 5 (by norm_num)) (lc 6 (by norm_num)) (by omega) (by omega) hp hB1 hWn
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (le_trans (l2wbr_clog_le x.p) (by omega))
    (le_trans (Nat.mul_le_mul_left _ hWd1) (by omega)) (by omega) hsn (by omega)
    hs1 hck (by omega) hjW hsq hRlt hRlive hRres (by omega) hsw
  refine IMeets.of_body hb0 ?_
  refine hrun.mono (by omega) ?_
  rintro σ' r' ⟨hret,hlive,hout,hM,hk1,hhdr,hg0,hg1,hg2,hcells⟩
  obtain ⟨hT1,hT2⟩ := src_assemble x hp hs1 mem σ'.mem live r' rt g slab bL bR w hM hk1 hhdr hg0 hg1 hg2
    hcells
  exact ⟨g+2,g+3+2^outer x hp*2^outer x hp*pcB x hp*(2^mid x hp*2^mid x hp),hret,by omega,by omega,
    by rw [hSc]; omega,hlive,hout,hT1,hT2⟩

/-- Part Src. -/
def l2wbvBandSrc (ps : PlanStage) : L2WBVBandSrc ps where
  lib := l2wbvSrcLib
  entry := 0
  C := 7000
  depth := 4
  scratch := l2wbvSrcScratch
  scratch_poly := l2wbvSrcScratch_poly
  word := l2wbvSrcWord
  word_poly := l2wbvSrcWord_poly
  spec := fun base P hInst lim d x _ hp source plan gh mem live rt f₁ e₁ g w bL bR slab hLaid hlay
      hRes he hDep hSp hsw hWd =>
    l2wbv_src_spec ps base P hInst lim d x hp source plan gh mem live rt f₁ e₁ g w bL bR slab hLaid hlay
      hRes he hDep hSp hsw hWd



end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bSrc`, the math

* `h2q3k1ab_word_le`: the word bound of `l2wbv_src_run` fits under `h2Q3KW`.
* `h2q3k1ab_rtab`: the L2 source table (`L2WBVSrcTabAt`) is the rank-ordered band table
  (`H2Q3K1a2RTabAt`) of the physical band. The middle order of `l2wbv_src_run`
  (`m/2^M + 2^M·(m%2^M)`) is `h2q3k1a2RIdx` (`h.1 + 2^M·h.2`), and the rows of `h2Q3Mat`
  (`bc = 1`, `ac = 2`) are those of `L2WBVResAt`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

private theorem wl_w1 (N : ℕ) : (2^48*(4*N)^12)*(2^48*(4*N)^12) = 2^144*N^24 := by ring
private theorem wl_w2 (N : ℕ) : 2*N^2*N^2 = 2*N^4 := by ring
private theorem wl_w3 (N : ℕ) : 2*N^4*(2^144*N^24) = 2*2^144*N^28 := by ring
private theorem wl_w4 (N : ℕ) :
    2*2^144*N^28+40000*(2^144*N^28) = (2*2^144+40000*2^144)*N^28 := by ring

theorem h2q3k1ab_word_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hs : 1 ≤ x.s)
    (hsp : (x.s*x.p)^4 ≤ x.n) :
    2*(x.n+1)^2*(x.p+1)^2*16^(mid x hp+outer x hp)+21000+11107*(mid x hp+outer x hp) ≤
      h2Q3KW x := by
  have h2 := h2Q3S_two_sites x hp
  have hsp1 : 1 ≤ x.s*x.p := Nat.mul_pos hs hp
  have h4 : x.s*x.p ≤ x.n := le_trans (Nat.le_self_pow (by norm_num) _) hsp
  have hQ : (x.s+1)*(x.p+1) ≤ 4*(x.n+1) := by nlinarith
  have hpn : x.p ≤ x.n := le_trans (Nat.le_mul_of_pos_left _ hs) h4
  set L := mid x hp+outer x hp with hL
  set N := x.n+1 with hN
  have hA : 2^(L+L) ≤ 2^48*(4*N)^12 := by
    refine h2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQ _))
  set A := 2^(L+L) with hAd
  have hA1 : 1 ≤ A := Nat.one_le_two_pow
  have hL1 : L ≤ A := by
    have : L < 2^L := Nat.lt_two_pow_self
    have h3 : 2^L ≤ 2^(L+L) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h16 : 16^L = A*A := by
    rw [hAd, ← pow_add, show (16:ℕ) = 2^4 by norm_num, ← pow_mul]; congr 1; ring
  have hpN : (x.p+1)^2 ≤ N^2 := Nat.pow_le_pow_left (by omega) _
  have hN1 : 1 ≤ N := by omega
  have hN4 : 2*N^2*(x.p+1)^2 ≤ 2*N^4 := by
    calc 2*N^2*(x.p+1)^2 ≤ 2*N^2*N^2 := Nat.mul_le_mul_left _ hpN
      _ = 2*N^4 := wl_w2 N
  have hAA : A*A ≤ (2^48*(4*N)^12)*(2^48*(4*N)^12) := Nat.mul_le_mul hA hA
  have hAAN : (2^48*(4*N)^12)*(2^48*(4*N)^12) = 2^144*N^24 := wl_w1 N
  have hAL : A*A ≤ 2^144*N^24 := hAA.trans (le_of_eq hAAN)
  have hN4N : N^4 ≤ N^28 := Nat.pow_le_pow_right hN1 (by norm_num)
  have hAAge : 1 ≤ A*A := Nat.mul_pos hA1 hA1
  have step1 : 2*N^2*(x.p+1)^2*16^L ≤ 2*N^4*(2^144*N^24) := by
    rw [h16]; exact Nat.mul_le_mul hN4 hAL
  have step2 : 21000+11107*L ≤ 40000*(2^144*N^28) := by
    have h5 : 21000+11107*L ≤ 40000*(A*A) := by nlinarith
    refine h5.trans (Nat.mul_le_mul_left _ ?_)
    calc A*A ≤ 2^144*N^24 := hAL
      _ ≤ 2^144*N^28 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by norm_num))
  have e1 : 2*N^4*(2^144*N^24) = 2*2^144*N^28 := wl_w3 N
  have hW : h2Q3KW x = 2^4096*N^4096 := by
    unfold h2Q3KW; rw [h2q3kw_W_eq]
  rw [hW]
  obtain ⟨K, hK⟩ : ∃ K, K = 2^4096 := ⟨_, rfl⟩
  rw [← hK]
  have hKc : 2*2^144+40000*2^144 ≤ K := by
    rw [hK]
    exact le_trans (by norm_num : 2*2^144+40000*2^144 ≤ 2^160)
      (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have hc : 2*2^144*N^28+40000*(2^144*N^28) ≤ K*N^28 := by
    have := Nat.mul_le_mul_right (N^28) hKc
    refine le_trans (le_of_eq (wl_w4 N)) this
  have hN28 : K*N^28 ≤ K*N^4096 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by norm_num))
  calc 2*(x.n+1)^2*(x.p+1)^2*16^L+21000+11107*L
      = 2*N^2*(x.p+1)^2*16^L+(21000+11107*L) := by rw [add_assoc]
    _ ≤ 2*N^4*(2^144*N^24)+40000*(2^144*N^28) := Nat.add_le_add step1 step2
    _ ≤ _ := by rw [e1]; exact hc.trans hN28

theorem h2q3k1ab_sorted_len (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    (h2q3k1a2Sorted (mid x hp) (outer x hp)).length = pcB x hp :=
  l2wSorted_length x hp

theorem h2q3k1ab_rtab (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hs : 1 ≤ x.s)
    (source R : ℕ → ℤ)
    (hR : ∀ a < x.n, ∀ b < x.n, R (a*x.n+b) = source (x.bc+a*x.n+b)%(x.p : ℤ) ∧
      R (x.n*x.n+(a*x.n+b)) = source (x.ac+a*x.n+b)%(x.p : ℤ))
    (slab band g f : ℕ) (right : Bool) (μ' : ℕ → ℤ) (r' : Set ℤ)
    (hT : L2WBVSrcTabAt x hp (l2wbvSrcVal x hp R slab right band) 1 μ' r' (g+2) f) :
    H2Q3K1a2RTabAt μ' r' (mid x hp) (outer x hp)
      (h2q3k1a2Sorted (mid x hp) (outer x hp)).length
      (h2q3k1a2Phys hp source slab band right) 1 (g+3) := by
  obtain ⟨hf, hmem, hspan, hbd, hval⟩ := hT
  have hsz : l2wbvBandSize x hp =
      (h2q3k1a2Sorted (mid x hp) (outer x hp)).length*4^(mid x hp+outer x hp) := by
    unfold l2wbvBandSize
    rw [h2q3k1ab_sorted_len, pow_add]; ring
  refine ⟨fun Q hQ ρ hρ nb a h => ?_, fun t ht => ?_, ?_⟩
  · have hρB : ρ < pcB x hp := by
      rw [← h2q3k1ab_sorted_len]; exact (List.getElem?_eq_some_iff.mp hρ).1
    have hρ' : (l2wSorted x hp)[ρ]? = some (selectorPhysicalGoodMask Q) := by
      rw [h2q3k1lg_mask_eq]; exact hρ
    have e1 := l2wbv_bandSrc_eq (hp := hp) source R hR slab right band Q hQ ρ hρ' nb a h
    have e2 := hval ρ hρB nb a h
    have eidx : g+3+h2q3k1a2RIdx ρ nb a h = g+2+1+l2wbvBandIdx ρ nb a h := by
      unfold h2q3k1a2RIdx l2wbvBandIdx; simp only [h2q3k1ab_bits_eq]; try ring
    rw [eidx, e2, ← e1]
    rfl
  · have := hbd t (by rw [hsz]; exact ht)
    rw [show g+3+t = g+2+1+t by ring]; exact this
  · intro i h0 hi
    have := hspan (i+1) (by omega) (by
      rw [hsz]; push_cast at hi ⊢; omega)
    rw [show ((g+3 : ℕ) : ℤ)+i = ((g+2 : ℕ) : ℤ)+(i+1) by push_cast; ring]
    exact this

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bSrc`, the record facts

From `H2Q3K1a2Pre`: the chain `r₀+1 = rw`, `rw+1 = r₁`, `r₁+1 = ctx`, `r₁+2 = red`, the pass
context cells `n, s, p` at `ctx, ctx+5, ctx+6`, and the reduced rows `bc`, `ac` at `red+n²`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

theorem h2q3k1ab_src_facts {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
    {o : H2Q3KObj x hp} {oc : ℕ}
    (h : H2Q3K1a2Pre Q ps lim hn source plan b hb mem₀ mem live₀ live o oc) :
    ∃ rw r1 ctx red : ℕ,
      mem (o.r₀+1) = rw ∧ ((o.r₀+1 : ℕ) : ℤ) ∈ live ∧
      mem (rw+1) = r1 ∧ ((rw+1 : ℕ) : ℤ) ∈ live ∧
      mem (r1+1) = ctx ∧ ((r1+1 : ℕ) : ℤ) ∈ live ∧
      mem (r1+2) = red ∧ ((r1+2 : ℕ) : ℤ) ∈ live ∧
      mem ctx = x.n ∧ mem (ctx+5) = x.s ∧ mem (ctx+6) = x.p ∧
      ((ctx : ℕ) : ℤ) ∈ live ∧ ((ctx+5 : ℕ) : ℤ) ∈ live ∧ ((ctx+6 : ℕ) : ℤ) ∈ live ∧
      red+3*(x.n*x.n) ≤ oc ∧
      (∀ i < 2*(x.n*x.n), ((red+x.n*x.n+i : ℕ) : ℤ) ∈ live) ∧
      (∀ a < x.n, ∀ c < x.n, mem (red+x.n*x.n+(a*x.n+c)) = source (x.bc+a*x.n+c)%(x.p : ℤ) ∧
        mem (red+x.n*x.n+(x.n*x.n+(a*x.n+c))) = source (x.ac+a*x.n+c)%(x.p : ℤ)) ∧
      1 ≤ x.s ∧ x.p ≤ x.n ∧ (x.s*x.p)^4 ≤ x.n ∧ o.r₀+10 ≤ oc ∧
      rw+5 ≤ oc ∧ r1+3 ≤ oc ∧ ctx+14 ≤ oc := by
  obtain ⟨hRec, hStd, hfr, hsp, hW, hbel, hlv⟩ := h
  obtain ⟨hs1, hpn, hsp4⟩ := h2q3kw_of_rec hRec
  obtain ⟨hSeg, hSp, hfrw, hr09, hWords, -⟩ := hRec
  obtain ⟨hSegW, hSpW, hfr₁, hrw5, hRed, -⟩ := hWords
  obtain ⟨ctx, red, hSegR, hSpR, hc14, hr3, hCtxOk, hRedAt⟩ := hRed
  obtain ⟨fr0, st, hStage, hHi, hstop, hCtxSeg, hCtxSp, hInit⟩ := hCtxOk
  obtain ⟨hr1, hr2, hr3'⟩ := hRedAt
  have b1 : o.r₀+10 ≤ oc := by omega
  have cx : ∀ i (hi : i < 14), mem₀ (ctx+i) = (passContext x hp fr0 st)[i]'(by
      simpa [passContext,slabArgVals,foldedScratchOracleTask] using hi) := fun i hi => hCtxSeg i _
  have lv : ∀ z : ℕ, z < oc → ∀ w : ℤ, w ∈ live₀ → w = (z : ℤ) → w ∈ live := fun z _ w hw he => by
    exact hlv hw
  have lc : ∀ i < 14, ((ctx+i : ℕ) : ℤ) ∈ live₀ := fun i hi => by
    have := hCtxSp i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have m1 : mem₀ (o.r₀+1) = o.rw := by simpa using hSeg 1 (by simp)
  have m2 : mem₀ (o.rw+1) = o.r₁ := by simpa using hSegW 1 (by simp)
  have m3 : mem₀ (o.r₁+1) = ctx := by simpa using hSegR 1 (by simp)
  have m4 : mem₀ (o.r₁+2) = red := by simpa using hSegR 2 (by simp)
  have l1 : ((o.r₀+1 : ℕ) : ℤ) ∈ live₀ := by
    have := hSp 1 (by norm_num) (by norm_num); simpa using this
  have l2 : ((o.rw+1 : ℕ) : ℤ) ∈ live₀ := by
    have := hSpW 1 (by norm_num) (by norm_num); simpa using this
  have l3 : ((o.r₁+1 : ℕ) : ℤ) ∈ live₀ := by
    have := hSpR 1 (by norm_num) (by norm_num); simpa using this
  have l4 : ((o.r₁+2 : ℕ) : ℤ) ∈ live₀ := by
    have := hSpR 2 (by norm_num) (by norm_num); simpa using this
  refine ⟨o.rw, o.r₁, ctx, red, ?_, hlv l1, ?_, hlv l2, ?_, hlv l3, ?_, hlv l4, ?_, ?_, ?_,
    hlv (by simpa using lc 0 (by norm_num)), hlv (lc 5 (by norm_num)), hlv (lc 6 (by norm_num)),
    ?_, ?_, ?_, hs1, hpn, hsp4, b1, by omega, by omega, by omega⟩
  · rw [hbel _ (by omega)]; exact m1
  · rw [hbel _ (by omega)]; exact m2
  · rw [hbel _ (by omega)]; exact m3
  · rw [hbel _ (by omega)]; exact m4
  · have := cx 0 (by norm_num)
    simp [passContext,slabArgVals,foldedScratchOracleTask] at this
    rw [hbel _ (by omega)]; simpa using this
  · have := cx 5 (by norm_num)
    simp [passContext,slabArgVals,foldedScratchOracleTask] at this
    rw [hbel _ (by omega)]; exact this
  · have := cx 6 (by norm_num)
    simp [passContext,slabArgVals,foldedScratchOracleTask] at this
    rw [hbel _ (by omega)]; exact this
  · omega
  · intro i hi
    exact hlv (by
      have hh : ((x.n*x.n+i : ℕ) : ℤ) < 3*((x.n : ℤ)*x.n) := by
        exact_mod_cast (show x.n*x.n+i < 3*(x.n*x.n) by omega)
      have := hr2 ((x.n*x.n+i : ℕ) : ℤ) (by positivity) hh
      have e : (red : ℤ)+((x.n*x.n+i : ℕ) : ℤ) = ((red+x.n*x.n+i : ℕ) : ℤ) := by push_cast; ring
      rw [e] at this; exact this)
  · intro a ha c hc
    have h1 := hr3' ⟨1, by norm_num⟩ ⟨a, ha⟩ ⟨c, hc⟩
    have h2 := hr3' ⟨2, by norm_num⟩ ⟨a, ha⟩ ⟨c, hc⟩
    simp only [h2Q3Mat] at h1 h2
    have hac : a*x.n+c < x.n*x.n := by nlinarith
    refine ⟨?_, ?_⟩
    · rw [hbel _ (by omega)]
      have : red+x.n*x.n+(a*x.n+c) = red+1*(x.n*x.n)+a*x.n+c := by ring
      rw [this]; simpa using h1
    · rw [hbel _ (by omega)]
      have : red+x.n*x.n+(x.n*x.n+(a*x.n+c)) = red+2*(x.n*x.n)+a*x.n+c := by ring
      rw [this]; simpa using h2

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bSrc`, the driver run

`h2q3k1ab_run` is `l2wbv_src_run` (the L2 band source driver) with the fake layout `lay = g`
(`mem (g+10) = ctx`, so that `stop = ctx` and `n, s, p` are at `ctx, ctx+5, ctx+6`), the residues at
`rt+1 = red+n²`, and the output turned into `H2Q3K1a2RTabAt`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

theorem h2q3k1ab_p_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hs : 1 ≤ x.s) :
    x.p ≤ 4^(mid x hp) := by
  have := Nat.le_pow_clog (b := 4) (by norm_num) (x.s*x.p)
  exact le_trans (Nat.le_mul_of_pos_left _ hs) this

set_option maxHeartbeats 64000000 in
theorem h2q3k1ab_run {lim : Limits} {P : Program} {d base : ℕ}
    (hInst : Installed P base (l2wbvSrcLib base)) (hd : d+3 < lim.depth)
    {x : OracleInst} [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (hs1 : 1 ≤ x.s)
    (hsn : x.s ≤ x.n) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hWd : ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word) (hsp4 : (x.s*x.p)^4 ≤ x.n)
    (source : ℕ → ℤ) {mem : ℕ → ℤ} {live : Set ℤ} (rt g ctx slab band : ℕ) (w : ℤ)
    (hstop : mem (g+10) = (ctx : ℤ)) (l10 : ((g+10 : ℕ) : ℤ) ∈ live)
    (c0 : mem ctx = (x.n : ℤ)) (c5 : mem (ctx+5) = (x.s : ℤ)) (c6 : mem (ctx+6) = (x.p : ℤ))
    (lc0 : ((ctx : ℕ) : ℤ) ∈ live) (lc5 : ((ctx+5 : ℕ) : ℤ) ∈ live)
    (lc6 : ((ctx+6 : ℕ) : ℤ) ∈ live) (hsp1 : g+10 < lim.space) (hsp2 : ctx+6 < lim.space)
    (hRlt : rt+1+2*(x.n*x.n) ≤ g) (hRlive : ∀ i < 2*(x.n*x.n), ((rt+1+i : ℕ) : ℤ) ∈ live)
    (hRv : ∀ a < x.n, ∀ c < x.n, mem (rt+1+(a*x.n+c)) = source (x.bc+a*x.n+c)%(x.p : ℤ) ∧
      mem (rt+1+(x.n*x.n+(a*x.n+c))) = source (x.ac+a*x.n+c)%(x.p : ℤ))
    (hg : g+3+2^outer x hp*2^outer x hp*pcB x hp*(2^mid x hp*2^mid x hp)+6*x.p+16 ≤ lim.space) :
    IEnds lim P d (l2wbvSrcDriver (base+1) (base+2) (base+5))
      ⟨frame [(g : ℤ),(rt : ℤ),(pcB x hp : ℤ),w,(band : ℤ),(band : ℤ),(slab : ℤ),(g : ℤ)],mem⟩ live
      (5000+300*(mid x hp+outer x hp)+850*(2^outer x hp*2^outer x hp*pcB x hp*(2^mid x hp*2^mid x hp)))
      fun σ' r' => σ'.loc 0 = ((g+2 : ℕ) : ℤ) ∧ live ⊆ r' ∧
        (∀ z, (z < g ∨ g+3+2^outer x hp*2^outer x hp*pcB x hp*(2^mid x hp*2^mid x hp) ≤ z) →
          σ'.mem z = mem z) ∧
        (w = 1 ∨ w = 0 → H2Q3K1a2RTabAt σ'.mem r' (mid x hp) (outer x hp)
          (h2q3k1a2Sorted (mid x hp) (outer x hp)).length
          (h2q3k1a2Phys hp source slab band (decide (w = 1))) 1 (g+3)) := by
  obtain ⟨hb0,hb1,hb2,hb3,hb4,hb5⟩ := l2wbvSrcLib_installed hInst
  have hL12 : mid x hp+outer x hp ≤ 12^(mid x hp+outer x hp) := (Nat.lt_pow_self (by norm_num)).le
  have hBle := l2wbv_pcB_le x hp
  have hB1 := l2wbv_pcB_pos x hp
  have hsz8 := src_size_le (mid x hp) (outer x hp) (pcB x hp) hBle
  have h816 : 8^(mid x hp+outer x hp) ≤ 16^(mid x hp+outer x hp) := Nat.pow_le_pow_left (by norm_num) _
  have hF1 : 1 ≤ 16^(mid x hp+outer x hp) := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨wn,wp,wnn,wF,wnF,wjn,wp4⟩ := src_word_le x.n x.p (16^(mid x hp+outer x hp)) hF1
  have hck := l2wbv_side_dvd x hp hs1
  have hsq := src_sq_lt x.p hp
  have hclogM : mid x hp = Nat.clog 4 (x.s*x.p) := rfl
  obtain ⟨hTiff,hT11,hMT⟩ := pcCeil_facts (mid x hp) _ (pcW_eq x hp)
  have hT : ∀ j, j < mid x hp+outer x hp ↔ 1000*j < 10107*mid x hp := hTiff
  have hWd' : ((2*(x.n+1)^2*(x.p+1)^2*16^(mid x hp+outer x hp)+21000+
      11107*(mid x hp+outer x hp) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast h2q3k1ab_word_le x hp hs1 hsp4) hWd
  have hp4 := h2q3k1ab_p_le x hp hs1
  have hpn : x.p ≤ x.n := le_trans (Nat.le_mul_of_pos_left _ hs1) (le_trans
    (Nat.le_self_pow (by norm_num) _) hsp4)
  have hmaxle : ((max (2*(x.n+1)^2*(x.p+1)^2*16^(mid x hp+outer x hp)+21000+
      11107*(mid x hp+outer x hp)) lim.space : ℕ) : ℤ) ≤ lim.word := by
    rw [Nat.cast_max]; exact max_le hWd' hsw
  have hWn : ∀ z : ℕ, z ≤ max (2*(x.n+1)^2*(x.p+1)^2*16^(mid x hp+outer x hp)+21000+
      11107*(mid x hp+outer x hp)) lim.space → (z : ℤ) ≤ lim.word :=
    fun z hz => le_trans (by exact_mod_cast hz) hmaxle
  have hWa := le_max_left (2*(x.n+1)^2*(x.p+1)^2*16^(mid x hp+outer x hp)+21000+
      11107*(mid x hp+outer x hp)) lim.space
  have hWb := le_max_right (2*(x.n+1)^2*(x.p+1)^2*16^(mid x hp+outer x hp)+21000+
      11107*(mid x hp+outer x hp)) lim.space
  generalize max (2*(x.n+1)^2*(x.p+1)^2*16^(mid x hp+outer x hp)+21000+
      11107*(mid x hp+outer x hp)) lim.space = W0 at hWn hWa hWb
  have hsize : 2^outer x hp*2^outer x hp*pcB x hp*(2^mid x hp*2^mid x hp) ≤ 16^(mid x hp+outer x hp) :=
    hsz8.trans h816
  have hWd1 : 2^outer x hp*2^outer x hp*pcB x hp ≤ 16^(mid x hp+outer x hp) :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))) hsize
  have hRres : ∀ i < 2*(x.n*x.n), ∃ Rn : ℕ, mem (rt+1+i) = (Rn : ℤ) ∧ Rn < x.p := fun i hi => by
    have hpz : (0 : ℤ) < x.p := by exact_mod_cast hp
    have key : ∀ v : ℤ, ∃ Rn : ℕ, v % (x.p : ℤ) = (Rn : ℤ) ∧ Rn < x.p := fun v =>
      ⟨(v % (x.p : ℤ)).toNat, (Int.toNat_of_nonneg (Int.emod_nonneg _ hpz.ne')).symm,
        by have := Int.emod_lt_of_pos v hpz; omega⟩
    rcases Nat.lt_or_ge i (x.n*x.n) with hlt | hge
    · have ha : i/x.n < x.n := by rw [Nat.div_lt_iff_lt_mul hn]; exact hlt
      have hb : i%x.n < x.n := Nat.mod_lt _ hn
      have := (hRv (i/x.n) ha (i%x.n) hb).1
      rw [Nat.div_add_mod'] at this
      obtain ⟨Rn,r1,r2⟩ := key (source (x.bc+i/x.n*x.n+i%x.n))
      exact ⟨Rn,this.trans r1,r2⟩
    · have hj : i-x.n*x.n < x.n*x.n := by omega
      have ha : (i-x.n*x.n)/x.n < x.n := by rw [Nat.div_lt_iff_lt_mul hn]; exact hj
      have hb : (i-x.n*x.n)%x.n < x.n := Nat.mod_lt _ hn
      have := (hRv ((i-x.n*x.n)/x.n) ha ((i-x.n*x.n)%x.n) hb).2
      rw [Nat.div_add_mod', show rt+1+(x.n*x.n+(i-x.n*x.n)) = rt+1+i by omega] at this
      obtain ⟨Rn,r1,r2⟩ := key (source (x.ac+(i-x.n*x.n)/x.n*x.n+(i-x.n*x.n)%x.n))
      exact ⟨Rn,this.trans r1,r2⟩
  have hjW : x.n*(2^outer x hp*2^outer x hp*pcB x hp)+x.n+(2^outer x hp*2^outer x hp*pcB x hp)+1 ≤ W0 := by
    have h1 : (x.n+1)*(2^outer x hp*2^outer x hp*pcB x hp+1) ≤ (x.n+1)*(16^(mid x hp+outer x hp)+1) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have hrun := l2wbv_src_run (lim := lim) (P := P) (d := d) (pClog := base+1) (pCeil := base+2)
    (pBlk := base+5) (pLeaf := base+4) (pDiv := base+3) hb1 hb2 hb5 hb4 hb3 hd
    (mem := mem) (live := live)
    g rt (pcB x hp) w band band slab g ctx x.n x.s x.p (mid x hp) (outer x hp) W0 hclogM hT hstop l10
    c0 c5 c6 lc0 lc5 lc6 hsp1 hsp2 hp hB1 hWn
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (le_trans (l2wbr_clog_le x.p) (by omega))
    (le_trans (Nat.mul_le_mul_left _ hWd1) (by omega)) (by omega) hsn (by omega)
    hs1 hck (by omega) hjW hsq hRlt hRlive hRres (by omega) hsw
  refine hrun.mono le_rfl ?_
  rintro σ' r' ⟨hret,hlive,hout,hM,hk1,hhdr,hg0,hg1,hg2,hcells⟩
  refine ⟨hret,hlive,hout,fun hw => ?_⟩
  obtain ⟨hT1,hT2⟩ := src_assemble x hp hs1 mem σ'.mem live r' rt g slab band band w hM hk1 hhdr hg0 hg1 hg2
    hcells
  have hwd : (if w = 1 then band else band) = band := by simp
  rw [hwd] at hT1
  have hR : ∀ a < x.n, ∀ c < x.n, (fun c => mem (rt+1+c)) (a*x.n+c) = source (x.bc+a*x.n+c)%(x.p : ℤ) ∧
      (fun c => mem (rt+1+c)) (x.n*x.n+(a*x.n+c)) = source (x.ac+a*x.n+c)%(x.p : ℤ) := fun a ha c hc => by
    have := hRv a ha c hc
    refine ⟨this.1, ?_⟩
    simpa [show rt+1+(x.n*x.n+(a*x.n+c)) = rt+1+(x.n*x.n+(a*x.n+c)) from rfl] using this.2
  exact h2q3k1ab_rtab x hp hs1 source (fun c => mem (rt+1+c)) hR slab band g _ (decide (w = 1)) σ'.mem r' hT1

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bSrc`

Shim over the L2 band source driver `l2wbvSrcDriver` (`l2wbv_src_run`). Locals
`0 r₀, 1 side, 2 slab, 3 bandNo, 4 B, 5 g`. It follows `r₀+1 → rw → r₁ → (ctx, red)`, reads `n` from
`ctx`, stores `ctx` at `g+10` (the fake layout `lay = g`, `mem (lay+10) = stop = ctx`), and calls the
driver with `rt = red+n²-1` (the residues of `bc, ac` are at `rt+1`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

def h2q3k1abSrcBody (b : ℕ) : Stmt :=
  .set 6 (M (v 0 +' k 1)) ;; .set 7 (M (v 6 +' k 1)) ;; .set 8 (M (v 7 +' k 1)) ;;
  .set 9 (M (v 7 +' k 2)) ;; .set 10 (M (v 8)) ;; .set 11 ((v 9 +' (v 10 *' v 10)) -' k 1) ;;
  .store (v 5 +' k 10) (v 8) ;;
  .call (b+1) [v 5, v 11, v 4, v 1, v 3, v 3, v 2, v 5] 12 ;; .skip

def h2q3k1abSrcLib (b : ℕ) : Program := h2q3k1abSrcBody b :: l2wbvSrcLib (b+1)

theorem h2q3k1abSrcLib_installed {P : Program} {b : ℕ} (h : Installed P b (h2q3k1abSrcLib b)) :
    P[b]? = some (h2q3k1abSrcBody b) ∧ Installed P (b+1) (l2wbvSrcLib (b+1)) := by
  refine ⟨?_, fun i hi => ?_⟩
  · have := h 0 (by simp [h2q3k1abSrcLib]); simpa [h2q3k1abSrcLib] using this
  · have := h (i+1) (by simp [h2q3k1abSrcLib]; omega)
    rw [show b+1+i = b+(i+1) by omega]; simpa [h2q3k1abSrcLib] using this

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bSrc`, the shim proof and `_done`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

set_option maxHeartbeats 16000000 in
theorem h2q3k1ab_src_spec (Q : H2MDictReq) (ps : PlanStage) (A : H2Q3K1a2Addr) (P : Program)
    (hInst : Installed P A.a2 (h2q3k1abSrcLib A.a2)) : H2Q3K1a2SrcSpec Q ps 10000 A P := by
  intro lim d x _ hp hn source plan b hb mem₀ mem live₀ live o oc right z slab bandNo g hPre hd
    hslab hband hWk hSrc
  obtain ⟨hb0, hInst'⟩ := h2q3k1abSrcLib_installed hInst
  have hcnt : 12^(mid x hp+outer x hp) ≤ o.D.count := h2Q3KT_twelve_le_done hPre.1
  obtain ⟨rw, r1, ctx, red, m1, l1, m2, l2, m3, l3, m4, l4, c0, c5, c6, lc0, lc5, lc6, hredoc,
    hRlive, hRv, hs1, hpn, hsp4, hr0, hrw5, hr13, hc14⟩ := h2q3k1ab_src_facts hPre
  obtain ⟨hRec, ⟨hsw, h100⟩, hfr, hsp, hW, hbel, hlv⟩ := hPre
  have hsn : x.s ≤ x.n := le_trans (Nat.le_mul_of_pos_right _ hp) (le_trans
    (Nat.le_self_pow (by norm_num) _) hsp4)
  have hWk' : oc ≤ g := le_trans (by unfold h2q3k1aWk h2q3k1aTab h2q3k1aTb h2q3k1aLc; omega) hWk
  have hSL : g+h2q3k1a2SrcLen (mid x hp) (outer x hp)
      (h2q3k1a2Sorted (mid x hp) (outer x hp)).length ≤ lim.space := le_trans hSrc hsp
  have hB : (h2q3k1a2Sorted (mid x hp) (outer x hp)).length = pcB x hp := h2q3k1ab_sorted_len x hp
  have e4 : ∀ m : ℕ, (4:ℕ)^m = 2^m*2^m := fun m => by rw [← mul_pow]; norm_num
  have hsz : 2^outer x hp*2^outer x hp*pcB x hp*(2^mid x hp*2^mid x hp) =
      pcB x hp*4^(mid x hp+outer x hp) := by rw [pow_add, e4, e4]; ring
  have hp4 := h2q3k1ab_p_le x hp hs1
  have hSLd : h2q3k1a2SrcLen (mid x hp) (outer x hp) (pcB x hp) =
      3+2*(pcB x hp*4^(mid x hp+outer x hp))+8*4^(mid x hp)+64 := rfl
  rw [hB] at hSL
  rw [hSLd] at hSL
  have hsz8 := src_size_le (mid x hp) (outer x hp) (pcB x hp) (l2wbv_pcB_le x hp)
  have h812 : 8^(mid x hp+outer x hp) ≤ 12^(mid x hp+outer x hp) := Nat.pow_le_pow_left (by norm_num) _
  have hL12 : mid x hp+outer x hp ≤ 12^(mid x hp+outer x hp) := (Nat.lt_pow_self (by norm_num)).le
  have hnn : 1 ≤ x.n*x.n := Nat.mul_pos hn hn
  have wb : ∀ w : ℕ, w ≤ lim.space → (w : ℤ) ≤ lim.word := fun w hw =>
    le_trans (by exact_mod_cast hw) hsw
  have h100' : ∀ w : ℕ, w ≤ 100 → (w : ℤ) ≤ lim.word := fun w hw =>
    le_trans (by exact_mod_cast hw) h100
  have hcs : oc+h2Q3KColWs o.D ≤ lim.space := hsp
  have hco : oc+1 ≤ lim.space := by
    have : 0 < h2Q3KColWs o.D := by
      unfold h2Q3KColWs
      exact Nat.lt_of_lt_of_le (Nat.mul_pos (by norm_num : 0 < 4096) (Nat.pow_pos (Nat.succ_pos _))) (Nat.le_add_left _ _)
    omega
  have hBz : (((h2q3k1a2Sorted (mid x hp) (outer x hp)).length : ℕ) : ℤ) = (pcB x hp : ℤ) := by
    rw [hB]
  rw [hBz]
  have hTbig : 5000+300*(mid x hp+outer x hp)+850*(pcB x hp*4^(mid x hp+outer x hp))+500 ≤
      10000*((o.D.count+1)*(h2QSites x hp+1)^4) := by
    have h1 : o.D.count+1 ≤ (o.D.count+1)*(h2QSites x hp+1)^4 :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [hsz] at hsz8
    omega
  generalize 10000*((o.D.count+1)*(h2QSites x hp+1)^4) = T at hTbig ⊢
  refine IMeets.of_body hb0 ?_
  unfold h2q3k1abSrcBody
  set σ0 : State := ⟨frame [(o.r₀ : ℤ),(if right then 1 else 0),(slab : ℤ),(bandNo : ℤ),
    (pcB x hp : ℤ),(g : ℤ)],mem⟩ with hσ0
  have f0 : σ0.loc 0 = (o.r₀ : ℤ) := by simp [σ0, frame]
  have f1 : σ0.loc 1 = (if right then 1 else 0) := by simp [σ0, frame]
  have f2 : σ0.loc 2 = (slab : ℤ) := by simp [σ0, frame]
  have f3 : σ0.loc 3 = (bandNo : ℤ) := by simp [σ0, frame]
  have f4 : σ0.loc 4 = (pcB x hp : ℤ) := by simp [σ0, frame]
  have f5 : σ0.loc 5 = (g : ℤ) := by simp [σ0, frame]
  have c1 : (1 : ℕ) ≤ 100 := by norm_num
  have c2 : (2 : ℕ) ≤ 100 := by norm_num
  have c10 : (10 : ℕ) ≤ 100 := by norm_num
  refine IEnds.setG (x := 6) (ESR.load (w := (rw : ℤ)) (ESR.addN (ESR.var f0) (ESR.const (n := 1) (h100' 1 c1))
    (wb _ (by omega))) (by omega) m1 l1) (by simp only [Expr.cost]; omega) fun σ1 a1 o1 n1 => ?_
  refine IEnds.setG (x := 7) (ESR.load (w := (r1 : ℤ)) (ESR.addN (ESR.var a1) (ESR.const (n := 1) (h100' 1 c1))
    (wb _ (by omega))) (by omega) (by rw [n1]; try exact m2) l2)
    (by simp only [Expr.cost]; omega) fun σ2 a2 o2 n2 => ?_
  have mm2 : σ2.mem = mem := by rw [n2, n1]
  have hc13 : ((1 : ℕ) : ℤ) ≤ lim.word := h100' 1 c1
  have hc23 : ((2 : ℕ) : ℤ) ≤ lim.word := h100' 2 c2
  refine IEnds.setG (x := 8) (ESR.load (w := (ctx : ℤ)) (ESR.addN (ESR.var a2) (ESR.const (n := 1) hc13)
    (wb _ (by omega))) (by omega) (by rw [mm2]; exact m3) l3)
    (by simp only [Expr.cost]; omega) fun σ3 a3 o3 n3 => ?_
  have l73 : σ3.loc 7 = (r1 : ℤ) := (o3 7 (by omega)).trans a2
  have mm3 : σ3.mem = mem := by rw [n3, mm2]
  refine IEnds.setG (x := 9) (ESR.load (w := (red : ℤ)) (ESR.addN (ESR.var l73) (ESR.const (n := 2) hc23)
    (wb _ (by omega))) (by omega) (by rw [mm3]; exact m4) l4)
    (by simp only [Expr.cost]; omega) fun σ4 a4 o4 n4 => ?_
  have l84 : σ4.loc 8 = (ctx : ℤ) := (o4 8 (by omega)).trans a3
  have mm4 : σ4.mem = mem := by rw [n4, mm3]
  refine IEnds.setG (x := 10) (ESR.load (w := (x.n : ℤ)) (ESR.var l84) (by omega) (by rw [mm4]; exact c0) lc0)
    (by simp only [Expr.cost]; omega) fun σ5 a5 o5 n5 => ?_
  have l95 : σ5.loc 9 = (red : ℤ) := (o5 9 (by omega)).trans a4
  have mm5 : σ5.mem = mem := by rw [n5, mm4]
  refine IEnds.setG (x := 11) (ESR.subN (ESR.addN (ESR.var l95) (ESR.mulN (ESR.var a5) (ESR.var a5)
    (wb _ (by omega))) (wb _ (by omega))) (ESR.const (n := 1) hc13) (by omega) (wb _ (by omega)))
    (by simp only [Expr.cost]; omega) fun σ6 a6 o6 n6 => ?_
  have l56 : ∀ y < 6, σ6.loc y = σ0.loc y := fun y hy =>
    (o6 y (by omega)).trans ((o5 y (by omega)).trans ((o4 y (by omega)).trans
      ((o3 y (by omega)).trans ((o2 y (by omega)).trans ((o1 y (by omega)).trans rfl)))))
  have l86 : σ6.loc 8 = (ctx : ℤ) := (o6 8 (by omega)).trans ((o5 8 (by omega)).trans l84)
  have mm6 : σ6.mem = mem := by rw [n6, mm5]
  have hg5 : σ6.loc 5 = (g : ℤ) := (l56 5 (by omega)).trans f5
  have hg10 : g+10 < lim.space := by
    have : 64 ≤ h2q3k1a2SrcLen (mid x hp) (outer x hp) (pcB x hp) := by rw [hSLd]; omega
    omega
  refine IEnds.storeG (b := g+10) (ESR.addN (ESR.var hg5) (ESR.const (n := 10) (h100' 10 c10))
    (wb _ (by omega))) (ESR.var l86) hg10
    (by simp only [Expr.cost]; omega) fun σ7 a7 b7 o7 => ?_
  have hl7 : ∀ i, σ7.loc i = σ6.loc i := fun i => congrFun a7 i
  have mem7 : ∀ y, y < g → σ7.mem y = mem y := fun y hy => by
    rw [o7 y (by omega), mm6]
  have hrt : red+x.n*x.n-1+1 = red+x.n*x.n := by omega
  have hwv : (if right then (1 : ℤ) else 0) = 1 ∨ (if right then (1 : ℤ) else 0) = 0 := by
    cases right <;> simp
  have hwd : decide ((if right then (1 : ℤ) else 0) = 1) = right := by cases right <;> simp
  obtain ⟨hb1, -⟩ := l2wbvSrcLib_installed hInst'
  have hrun := h2q3k1ab_run (lim := lim) (P := P) (d := d+1) (base := A.a2+1) hInst' (by omega)
    hp hn hs1 hsn hsw (le_trans (by exact_mod_cast hW) le_rfl) hsp4 source
    (mem := σ7.mem) (live := insert (((g+10 : ℕ)) : ℤ) live) (red+x.n*x.n-1) g ctx slab bandNo
    (if right then 1 else 0)
    (by rw [b7]) (Set.mem_insert _ _) (by rw [mem7 _ (by omega), c0]) (by rw [mem7 _ (by omega), c5])
    (by rw [mem7 _ (by omega), c6]) (Set.mem_insert_of_mem _ lc0) (Set.mem_insert_of_mem _ lc5)
    (Set.mem_insert_of_mem _ lc6) hg10 (by omega) (by omega)
    (fun i hi => by
      rw [hrt]; exact Set.mem_insert_of_mem _ (hRlive i hi))
    (fun a ha c hc => by
      have := hRv a ha c hc
      rw [hrt]
      have hac : a*x.n+c < x.n*x.n := by
        have := Nat.mul_le_mul_right x.n (Nat.succ_le_of_lt ha); rw [Nat.succ_mul] at this; omega
      rw [mem7 _ (by clear * - hac hredoc hWk'; omega), mem7 _ (by clear * - hac hredoc hWk'; omega)]
      exact this)
    (by rw [hsz]; omega)
  have hIM := IMeets.of_body (lim := lim) (P := P) (d := d+1) (p := A.a2+1)
    (R := fun _ μ' r' => (∀ w, (w < g ∨ g+3+2^outer x hp*2^outer x hp*pcB x hp*(2^mid x hp*2^mid x hp) ≤ w) →
        μ' w = σ7.mem w) ∧ insert (((g+10 : ℕ)) : ℤ) live ⊆ r' ∧
      ((if right then (1 : ℤ) else 0) = 1 ∨ (if right then (1 : ℤ) else 0) = 0 →
        H2Q3K1a2RTabAt μ' r' (mid x hp) (outer x hp)
          (h2q3k1a2Sorted (mid x hp) (outer x hp)).length
          (h2q3k1a2Phys hp source slab bandNo (decide ((if right then (1 : ℤ) else 0) = 1))) 1 (g+3)))
    hb1 (hrun.mono le_rfl fun σ' r' h => ⟨h.2.2.1, h.2.1, h.2.2.2⟩)
  have h5 : σ7.loc 5 = (g : ℤ) := (hl7 5).trans hg5
  have h11 : σ7.loc 11 = ((red+x.n*x.n-1 : ℕ) : ℤ) := (hl7 11).trans a6
  have h4 : σ7.loc 4 = (pcB x hp : ℤ) := (hl7 4).trans ((l56 4 (by omega)).trans f4)
  have h1 : σ7.loc 1 = (if right then 1 else 0) := (hl7 1).trans ((l56 1 (by omega)).trans f1)
  have h3 : σ7.loc 3 = (bandNo : ℤ) := (hl7 3).trans ((l56 3 (by omega)).trans f3)
  have h2 : σ7.loc 2 = (slab : ℤ) := (hl7 2).trans ((l56 2 (by omega)).trans f2)
  refine IEnds.callG (p := A.a2+1) (x := 12) (hIM)
    (List.Forall₂.cons (ESR.var h5) (List.Forall₂.cons (ESR.var h11) (List.Forall₂.cons (ESR.var h4)
      (List.Forall₂.cons (ESR.var h1) (List.Forall₂.cons (ESR.var h3) (List.Forall₂.cons (ESR.var h3)
      (List.Forall₂.cons (ESR.var h2) (List.Forall₂.cons (ESR.var h5) List.Forall₂.nil))))))))
    (by omega) (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega) ?_
  intro ret μ' r' hR σ' _ _ hm
  refine IEnds.skip ?_
  obtain ⟨hF, hL, hT⟩ := hR
  refine ⟨fun y hy => ?_, fun w hw => hL (Set.mem_insert_of_mem _ hw), ?_⟩
  · have hy' : y < g ∨ g+3+2^outer x hp*2^outer x hp*pcB x hp*(2^mid x hp*2^mid x hp) ≤ y := by
      unfold Outside at hy; rw [hB, hSLd] at hy; rw [hsz]; omega
    rw [hm, hF y hy']
    have : y ≠ g+10 := by unfold Outside at hy; rw [hB, hSLd] at hy; omega
    rw [o7 y this, mm6]
  · have := hT hwv
    rw [hwd] at this
    rw [hm]; exact this

theorem h2q3k1ab_bSrc_done : stub_pi% @h2Q3K1a2_bSrc.stmt :=
  fun Q ps => ⟨10000, ⟨fun A => h2q3k1abSrcLib A.a2, 7, fun _ => rfl, ![0],
    fun A P b hown hinst _ => by
      have hb : A.a2 = b := by simpa using hown 0
      subst hb
      exact h2q3k1ab_src_spec Q ps A P hinst⟩⟩


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bGate`, the plan facts

The route `r₀ → rw → r₁ → ctx → fb` and the stored plan, from `H2Q3K1a2Pre`: everything lies below
`oc`. Exactly the cells of `L2GLay` (the layout facts read by the L2 gate driver) apart from the
fake layout header.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section

/-- The plan cells below `oc`. -/
structure H2G1Rec (ps : PlanStage) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (plan : Plan x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) (r₀ oc : ℕ) where
  rw : ℕ
  r1 : ℕ
  ctx : ℕ
  fb : ℕ
  stop : ℕ
  lp : ℕ
  rpp : ℕ
  rc : ℕ
  rp : ℕ
  hrw : mem (r₀+1) = rw ∧ ((r₀+1 : ℕ) : ℤ) ∈ live
  hr1 : mem (rw+1) = r1 ∧ ((rw+1 : ℕ) : ℤ) ∈ live
  hctx : mem (r1+1) = ctx ∧ ((r1+1 : ℕ) : ℤ) ∈ live
  hfb : mem (ctx+12) = fb ∧ ((ctx+12 : ℕ) : ℤ) ∈ live
  hmid : mem (r₀+7) = (mid x hp : ℤ) ∧ ((r₀+7 : ℕ) : ℤ) ∈ live
  hrc : mem (fb+4) = rc ∧ ((fb+4 : ℕ) : ℤ) ∈ live
  hrp : mem (fb+5) = rp ∧ ((fb+5 : ℕ) : ℤ) ∈ live
  hlp : mem (fb+2) = lp ∧ ((fb+2 : ℕ) : ℤ) ∈ live
  hrpp : mem (fb+3) = rpp ∧ ((fb+3 : ℕ) : ℤ) ∈ live
  hreg : plan.regions = Finset.range rc
  hrcC : rc ≤ ps.pairC
  hmask : ∀ q < rc, mem (rp+3*q) = ((siteMask (plan.sites q) : ℕ) : ℤ) ∧ ((rp+3*q : ℕ) : ℤ) ∈ live
  hcL : ∀ q < rc, mem (rp+3*q+1) = ((plan.capL q : ℕ) : ℤ) ∧ ((rp+3*q+1 : ℕ) : ℤ) ∈ live
  hcR : ∀ q < rc, mem (rp+3*q+2) = ((plan.capR q : ℕ) : ℤ) ∧ ((rp+3*q+2 : ℕ) : ℤ) ∈ live
  hSL : ∀ t < plan.shiftsL.length, mem (lp+t) = ((shiftRank (mid x hp) (plan.shiftsL.getD t 0) : ℕ) : ℤ) ∧
    ((lp+t : ℕ) : ℤ) ∈ live
  hSR : ∀ t < plan.shiftsR.length, mem (rpp+t) = ((shiftRank (mid x hp) (plan.shiftsR.getD t 0) : ℕ) : ℤ) ∧
    ((rpp+t : ℕ) : ℤ) ∈ live
  b3 : fb+6 ≤ stop
  b4 : lp+plan.shiftsL.length ≤ stop
  b5 : rpp+plan.shiftsR.length ≤ stop
  b6 : rp+3*rc ≤ stop
  b7 : ctx+14 ≤ oc
  b8 : stop ≤ ctx
  b9 : r₀+10 ≤ oc ∧ rw+2 ≤ oc ∧ r1+2 ≤ oc
  b10 : plan.shiftsL.length ≤ 2^mid x hp ∧ plan.shiftsR.length ≤ 2^mid x hp

theorem h2q3k1ag_facts {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
    {o : H2Q3KObj x hp} {oc : ℕ}
    (h : H2Q3K1a2Pre Q ps lim hn source plan b hb mem₀ mem live₀ live o oc) :
    Nonempty (H2G1Rec ps plan mem live o.r₀ oc) := by
  obtain ⟨hRec, hStd, hfr, hsp, hW, hbel, hlv⟩ := h
  have hrf := h2q3k1bl_rec_facts hRec
  obtain ⟨hSeg, hSp, hfrw, hr09, hWords, hRep, hStat⟩ := hRec
  obtain ⟨hSegW, hSpW, hfr₁, hrw5, hRed, hDN, -⟩ := hWords
  obtain ⟨ctx, red, hSegR, hSpR, hc14, hr3, hCtx, -⟩ := hRed
  obtain ⟨fr0, stop, hPI⟩ := hCtx
  obtain ⟨hSI, -, hstopctx, hSegC, hSpC, -⟩ := hPI
  obtain ⟨-, hPS, hPG, -⟩ := hSI
  obtain ⟨lp, rpp, rc, rp, hSegP, hL1, hR1, hreg, hSegReg, p1, p2, p3, p4, hSpP⟩ := hPS
  have hfbv : mem₀ (ctx+12) = ((freeBase x hp fr0 : ℕ) : ℤ) := by
    have := hSegC 12 (by simp [passContext, slabArgVals, foldedScratchOracleTask])
    simpa [passContext, slabArgVals, foldedScratchOracleTask] using this
  have hpc : plan.regions.card ≤ ps.pairC := hPG.2.2.2.2.2.1
  have hrcle : rc ≤ ps.pairC := by rw [hreg, Finset.card_range] at hpc; exact hpc
  have tr : ∀ z < oc, ∀ v : ℤ, mem₀ z = v → ((z : ℕ) : ℤ) ∈ live₀ → mem z = v ∧ ((z : ℕ) : ℤ) ∈ live :=
    fun z hz v h1 h2 => ⟨by rw [hbel z hz]; exact h1, hlv h2⟩
  have hlz : ∀ z, freeBase x hp fr0 ≤ z → z < stop → ((z : ℕ) : ℤ) ∈ live₀ := fun z h1 h2 => by
    have := hSpP ((z - freeBase x hp fr0 : ℕ) : ℤ) (by positivity) (by omega)
    rwa [show (freeBase x hp fr0 : ℤ) + ((z - freeBase x hp fr0 : ℕ) : ℤ) = ((z : ℕ) : ℤ) by
      push_cast [Nat.cast_sub h1]; ring] at this
  have bo : ctx+14 ≤ oc := by omega
  have sg : ∀ i, (hi : i < 6) → mem₀ (freeBase x hp fr0 + i) =
      (([plan.shiftsL.length,plan.shiftsR.length,lp,rpp,rc,rp] : List ℕ).getD i 0 : ℕ) := by
    intro i hi
    have := hSegP i (by simpa using hi)
    rw [this]; interval_cases i <;> simp
  have hsc : ∀ i < 6, ((freeBase x hp fr0 + i : ℕ) : ℤ) ∈ live₀ := fun i hi => hlz _ (by omega) (by omega)
  refine ⟨⟨o.rw, o.r₁, ctx, freeBase x hp fr0, stop, lp, rpp, rc, rp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hreg, hrcle, ?_, ?_, ?_, ?_, ?_, by omega, by omega, by omega, by omega, bo, hstopctx, by omega, hPG.1, hPG.2.1⟩⟩
  · exact tr _ (by omega) _ hrf.1 (by simpa using hSp 1 (by norm_num) (by norm_num))
  · refine tr _ (by omega) _ (by simpa using hSegW 1 (by simp)) ?_
    simpa using hSpW 1 (by norm_num) (by norm_num)
  · refine tr _ (by omega) _ (by simpa using hSegR 1 (by simp)) ?_
    simpa using hSpR 1 (by norm_num) (by norm_num)
  · exact tr _ (by omega) _ hfbv (by simpa using hSpC 12 (by norm_num) (by norm_num))
  · refine tr _ (by omega) _ (by simpa using hSeg 7 (by simp)) ?_
    simpa using hSp 7 (by norm_num) (by norm_num)
  · exact tr _ (by omega) _ (by simpa using sg 4 (by norm_num)) (hsc 4 (by norm_num))
  · exact tr _ (by omega) _ (by simpa using sg 5 (by norm_num)) (hsc 5 (by norm_num))
  · exact tr _ (by omega) _ (by simpa using sg 2 (by norm_num)) (hsc 2 (by norm_num))
  · exact tr _ (by omega) _ (by simpa using sg 3 (by norm_num)) (hsc 3 (by norm_num))
  · intro q hq
    have := hSegReg q (by simpa [hreg] using hq) 0 (by simp)
    exact tr _ (by omega) _ (by simpa using this) (hlz _ (by omega) (by omega))
  · intro q hq
    have := hSegReg q (by simpa [hreg] using hq) 1 (by simp)
    exact tr _ (by omega) _ (by simpa using this) (hlz _ (by omega) (by omega))
  · intro q hq
    have := hSegReg q (by simpa [hreg] using hq) 2 (by simp)
    exact tr _ (by omega) _ (by simpa using this) (hlz _ (by omega) (by omega))
  · intro t ht
    have := hL1 ⟨t,ht⟩
    exact tr _ (by omega) _ (by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht] using this)
      (hlz _ (by omega) (by omega))
  · intro t ht
    have := hR1 ⟨t,ht⟩
    exact tr _ (by omega) _ (by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht] using this)
      (hlz _ (by omega) (by omega))

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bGate`, the L2 top driver on a given layout record

A copy of `l2gCore` taking the layout facts `L2GLay` directly
instead of an `L2LaidAt`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open scoped Matrix BigOperators

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

set_option maxHeartbeats 16000000 in
theorem h2q3k1ag_core {ps : PlanStage} {lim : Limits} {d : ℕ} {P : Program} {base : ℕ}
    (hI : Installed P base (l2gLib base)) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {source : ℕ → ℤ} {plan : Plan x hp} {lay : ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    {g1 sc top g : ℕ} {w : ℤ} {i j : ℕ}
    (L : L2GLay ps lim x hp plan mem live lay) (hg : lay+11 ≤ g)
    (hG1 : L2WGamma1At x hp mem live g1 top) (hSo : L2WSortedAt x hp mem live sc top) (htop : top ≤ g)
    (hi : w ≠ 1 → i < plan.shiftsL.length) (hj : w = 1 → j < plan.shiftsR.length)
    (hd : d+2 < lim.depth) (Sc : ℕ)
    (hSc : l2gGt g (mid x hp) (pcW x hp) ps.pairC+1+pcB x hp*2^mid x hp ≤ g+Sc)
    (hsp : g+Sc ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw : ((2^(pcW x hp+1) : ℕ) : ℤ) ≤ lim.word) (hw4 : (4 : ℤ) ≤ lim.word)
    (hw2 : ((10107*mid x hp+20000 : ℕ) : ℤ) ≤ lim.word) (hrcw : (L.rc : ℤ) ≤ lim.word) :
    ∃ rc ≤ ps.pairC, IMeets lim P base d
      [(lay : ℤ),(g1 : ℤ),(sc : ℤ),(pcB x hp : ℤ),w,(i : ℤ),(j : ℤ),(g : ℤ)]
      mem live (l2gTopTime (mid x hp) (pcW x hp) rc (if w = 1 then j else i) (pcB x hp))
      fun ret μ' live' => ∃ gt f : ℕ, ret = (gt : ℤ) ∧ g ≤ gt ∧ f = gt+1+pcB x hp*2^mid x hp ∧ f ≤ g+Sc ∧ live ⊆ live' ∧
        (∀ z, (z < g ∨ f ≤ z) → μ' z = mem z) ∧
        L2WBVGateTabAt x hp plan (decide (w = 1)) (if w = 1 then j else i) μ' live' gt f := by
  obtain ⟨hP,hOut,hT,hGt,hI4,hO,hS,hX,hB,hPw,hDiv⟩ := l2gLib_get hI
  refine ⟨L.rc,L.hrcC,?_⟩
  have hM := L.b1
  obtain ⟨side,hside⟩ : ∃ s : Bool, s = decide (w = 1) := ⟨_,rfl⟩
  rw [← hside]
  obtain ⟨ti,hti⟩ : ∃ t : ℕ, t = if w = 1 then j else i := ⟨_,rfl⟩
  rw [← hti]
  obtain ⟨S,hSd⟩ : ∃ S : ℕ → ℕ, ∀ t, S t = shiftRank (mid x hp)
    ((if side then plan.shiftsR else plan.shiftsL).getD t 0) := ⟨_,fun _ => rfl⟩
  obtain ⟨fcap,hfcap⟩ : ∃ f : ℕ → ℕ, ∀ q, f q = (if side then plan.capR else plan.capL) q := ⟨_,fun _ => rfl⟩
  obtain ⟨fsc,hfsc⟩ : ∃ f : ℕ → ℕ, ∀ t, f t = (l2wSorted x hp)[t]?.getD 0 := ⟨_,fun _ => rfl⟩
  obtain ⟨mask,hmaskd⟩ : ∃ f : ℕ → ℕ, ∀ q, f q = siteMask (plan.sites q) := ⟨_,fun _ => rfl⟩
  have hti_lt : ti < (if side then plan.shiftsR else plan.shiftsL).length := by
    by_cases hw1 : w = 1
    · have e1 : side = true := by rw [hside]; simp [hw1]
      have e2 : ti = j := by rw [hti]; simp [hw1]
      rw [e1,e2]; simpa using hj hw1
    · have e1 : side = false := by rw [hside]; simp [hw1]
      have e2 : ti = i := by rw [hti]; simp [hw1]
      rw [e1,e2]; simpa using hi hw1
  obtain ⟨sp,co,hsel,hSp,hcapf,hl5,hco⟩ : ∃ sp co : ℕ,
      ((w = 1 ∧ sp = L.rpp ∧ ti = j ∧ co = 2) ∨ (w ≠ 1 ∧ sp = L.lp ∧ ti = i ∧ co = 1)) ∧
      GRd mem live sp (ti+1) (fun t => ((S t : ℕ) : ℤ)) ∧
      (∀ q < L.rc, mem (L.rp+3*q+co) = ((fcap q : ℕ) : ℤ) ∧ ((L.rp+3*q+co : ℕ) : ℤ) ∈ live) ∧
      sp+(ti+1) ≤ L.stop ∧ co ≤ 2 := by
    by_cases hw1 : w = 1
    · have e1 : side = true := by rw [hside]; simp [hw1]
      have e2 : ti = j := by rw [hti]; simp [hw1]
      refine ⟨L.rpp,2,Or.inl ⟨hw1,rfl,e2,rfl⟩,?_,?_,?_,le_rfl.trans (by norm_num)⟩
      · intro t ht
        have := L.hSR t (by omega)
        simp only [e1,if_true,hSd]
        exact this
      · intro q hq
        have := L.hcR q hq
        simp only [e1,if_true,hfcap]
        exact this
      · have := L.b5; omega
    · have e1 : side = false := by rw [hside]; simp [hw1]
      have e2 : ti = i := by rw [hti]; simp [hw1]
      refine ⟨L.lp,1,Or.inr ⟨hw1,rfl,e2,rfl⟩,?_,?_,?_,by norm_num⟩
      · intro t ht
        have := L.hSL t (by omega)
        simp only [e1,Bool.false_eq_true,if_false,hSd]
        exact this
      · intro q hq
        have := L.hcL q hq
        simp only [e1,Bool.false_eq_true,if_false,hfcap]
        exact this
      · have := L.b4; omega
  have hspace : l2gGt g (mid x hp) (pcW x hp) L.rc+1+pcB x hp*2^mid x hp ≤ lim.space := by
    have h1 : L.rc*pcW x hp ≤ ps.pairC*pcW x hp := Nat.mul_le_mul_right _ L.hrcC
    unfold l2gGt at hSc ⊢
    omega
  have hg1 : ∀ t, l2gFg x hp t ≤ 1 := l2gFg_le x hp
  have htop := l2gTop_imeets (lim := lim) (P := P) (d := d) (p := base) hP hOut hB hT hS hO hI4 hGt hX hPw hDiv hd
    (μ := mem) (r := live) (lay := lay) (g1 := g1) (sc := sc) (B := pcB x hp) (g := g) (w := w) (i := i) (j := j)
    (M := mid x hp) (W := pcW x hp) (rc := L.rc) (stop := L.stop) (fb := L.fb) (hdr := L.hdr) (rp := L.rp)
    (lp := L.lp) (rpp := L.rpp) (sp := sp) (ti := ti) (co := co) (mask := mask) (capL := fun _ => 0)
    (capR := fun _ => 0) (fcap := fcap) (SL := fun _ => 0) (SR := fun _ => 0) (S := S) (fsc := fsc)
    (fg := l2gFg x hp) L.hstop L.hfb L.hhdr L.hsites L.hrc L.hrp L.hlp L.hrpp
    (fun q hq => by rw [hmaskd]; exact L.hmask q hq) (fun q => by rw [hmaskd]; exact l2g_siteMask_lt x hp _)
    (fun q hq => by have := hcapf q hq; exact this) hsel hSp (fun t => by rw [hSd]; exact l2g_shiftRank_lt _ _)
    ?hsc ?hsc2 ?hg hg1 hrcw (Nat.le_add_right _ _)
    (l2g_pcW_eq x hp) (by omega) (by have := hSo.2.2.1; omega) (by have := hG1.2.1; omega)
    (by have := L.b6; omega) (by omega) (by omega) (by have := L.b2; omega) (by have := L.b3; omega) (by have := L.b6; omega)
    hspace hsw hw hw4 hw2
  case hsc =>
    intro t ht
    have := hSo.2.1 t ht
    refine ⟨by show mem (sc+t) = ((fsc t : ℕ) : ℤ); rw [hfsc]; exact this,?_⟩
    have h2 := hSo.2.2.2
    simpa using h2 t (by positivity) (by exact_mod_cast ht)
  case hsc2 => intro t; rw [hfsc]; exact l2g_sorted_lt x hp t
  case hg =>
    intro t ht
    have hW0 : 0 < pcW x hp := by
      rcases Nat.eq_zero_or_pos (pcW x hp) with h0|h0
      · rw [h0] at ht; simp at ht
      · exact h0
    have hi' : t/pcW x hp < mid x hp := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ht)
    have hq' : t%pcW x hp < pcW x hp := Nat.mod_lt _ hW0
    have e : (t/pcW x hp)*pcW x hp + t%pcW x hp = t := by rw [Nat.mul_comm]; exact Nat.div_add_mod t _
    have h1 := hG1.1 ⟨t/pcW x hp,hi'⟩ ⟨t%pcW x hp,hq'⟩
    have h2 := l2gFg_eq x hp ⟨t/pcW x hp,hi'⟩ ⟨t%pcW x hp,hq'⟩
    rw [e] at h2
    refine ⟨?_,?_⟩
    · show mem (g1+t) = ((l2gFg x hp t : ℕ) : ℤ)
      rw [h2]
      have h1' := h1
      simp only [Nat.add_assoc, e] at h1'
      simpa using h1'
    · have h3 := l2g_span (a := g1) (n := mid x hp*pcW x hp) hG1.2.2 ht
      exact h3
  refine htop.mono le_rfl ?_
  rintro ret μ' r' ⟨hret,hgate,hmgt,hgtl,hfr,hsub⟩
  have hf : l2gGt g (mid x hp) (pcW x hp) L.rc+1+pcB x hp*2^mid x hp ≤ g+Sc := by
    have h1 : L.rc*pcW x hp ≤ ps.pairC*pcW x hp := Nat.mul_le_mul_right _ L.hrcC
    unfold l2gGt at hSc ⊢
    omega
  have hg0 : g ≤ l2gGt g (mid x hp) (pcW x hp) L.rc := by have := Nat.two_pow_pos (mid x hp); unfold l2gGt; omega
  have hidx : ∀ n < pcB x hp*2^mid x hp, ∃ ρ < pcB x hp, ∃ h < 2^mid x hp, n = ρ*2^mid x hp+h := by
    intro n hn
    have hpos : 0 < 2^mid x hp := Nat.two_pow_pos _
    refine ⟨n/2^mid x hp,Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hn),n%2^mid x hp,Nat.mod_lt _ hpos,?_⟩
    rw [Nat.mul_comm]; exact (Nat.div_add_mod n _).symm
  refine ⟨l2gGt g (mid x hp) (pcW x hp) L.rc,l2gGt g (mid x hp) (pcW x hp) L.rc+1+pcB x hp*2^mid x hp,hret,hg0,rfl,hf,hsub,hfr,le_rfl,hmgt,?_,?_,?_⟩
  · intro z hz0 hz1
    lift z to ℕ using hz0
    have hz1' : z < 1 + pcB x hp*2^mid x hp := by exact_mod_cast hz1
    rcases z with _ | n
    · simpa using hgtl
    · obtain ⟨ρ,hρ,h,hh,hn⟩ := hidx n (by omega)
      have := (hgate ρ hρ h hh).2
      have e : ((l2gGt g (mid x hp) (pcW x hp) L.rc : ℕ) : ℤ) + ((n+1 : ℕ) : ℤ) =
          ((l2gGt g (mid x hp) (pcW x hp) L.rc+1+ρ*2^mid x hp+h : ℕ) : ℤ) := by
        rw [hn]; push_cast; ring
      rw [e]; exact this
  · intro c hc
    obtain ⟨ρ,hρ,h,hh,hn⟩ := hidx c hc
    have := (hgate ρ hρ h hh).1
    rw [hn, show l2gGt g (mid x hp) (pcW x hp) L.rc+1+(ρ*2^mid x hp+h) = l2gGt g (mid x hp) (pcW x hp) L.rc+1+ρ*2^mid x hp+h by omega, this]
    unfold l2gGateVal
    split_ifs <;> simp
  · intro Q hQ ρ hρ hsorted h
    have hh := (hgate ρ hρ (l2wbvWI h) (walshWordIndex _ h).isLt).1
    rw [show l2gGt g (mid x hp) (pcW x hp) L.rc+1+(ρ*2^mid x hp+l2wbvWI h) = l2gGt g (mid x hp) (pcW x hp) L.rc+1+ρ*2^mid x hp+l2wbvWI h by omega, hh]
    rw [l2gTable_math x hp plan side ti L.rc L.hreg hti_lt fsc hfsc (l2gFg x hp) (l2gFg_eq x hp) fcap
      (fun r _ => hfcap r) mask hmaskd S hSd Q hQ ρ hsorted h]
    split_ifs <;> simp

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bGate`, the driver code

Locals `0 r₀, 1 side, 2 ti, 3 lc, 4 sc, 5 out`, then `6 rw, 7 r₁, 8 ctx, 10 mid, 11 B, 12 loop,
13 g, 14 gt, 15 count, 16 out+17, 17 gt+1`. A fake L2 layout header: `hdr = out` (`out+3 = 2·mid`), `lay = out+6`
(`lay+1 = hdr`, `lay+10 = ctx`); the masks are copied to `out+17…`, `g = out+17+B`, `l2gTop` runs,
and the table at `gt+1…` is copied down to `out`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

def h2q3k1agStA : Stmt :=
  .set 6 (M (v 0 +' k 1)) ;; .set 7 (M (v 6 +' k 1)) ;; .set 8 (M (v 7 +' k 1)) ;;
  .set 10 (M (v 0 +' k 7)) ;; .set 11 (M (v 4 -' k 1)) ;; .set 16 (v 5 +' k 17) ;;
  .store (v 5 +' k 3) (k 2 *' v 10) ;; .store (v 5 +' k 7) (v 5) ;; .store (v 5 +' k 16) (v 8)

def h2q3k1agFor1 : Stmt := .for 12 (v 11) (.store (v 16 +' v 12) (M (v 4 +' v 12)))

def h2q3k1agStC (b : ℕ) : Stmt :=
  .set 13 (v 16 +' v 11) ;;
  .call (b+1) [v 5 +' k 6, v 3, v 16, v 11, v 1, v 2, v 2, v 13] 14 ;;
  .set 15 ((M (v 14) -' v 14) -' k 1) ;; .set 17 (v 14 +' k 1)

def h2q3k1agFor2 : Stmt := .for 12 (v 15) (.store (v 5 +' v 12) (M (v 17 +' v 12)))

def h2q3k1agBody (b : ℕ) : Stmt :=
  h2q3k1agStA ;; h2q3k1agFor1 ;; h2q3k1agStC b ;; h2q3k1agFor2

def h2q3k1agLib (b : ℕ) : Program := h2q3k1agBody b :: l2gLib (b+1)

theorem h2q3k1agLib_installed {P : Program} {b : ℕ} (h : Installed P b (h2q3k1agLib b)) :
    P[b]? = some (h2q3k1agBody b) ∧ Installed P (b+1) (l2gLib (b+1)) := by
  refine ⟨?_, fun i hi => ?_⟩
  · have := h 0 (by simp [h2q3k1agLib]); simpa [h2q3k1agLib] using this
  · have := h (i+1) (by simp [h2q3k1agLib]; omega)
    rw [show b+1+i = b+(i+1) by omega]; simpa [h2q3k1agLib] using this

theorem h2q3k1ag_fit (M L B pc rc : ℕ) (hL : (M = 0 ∧ L = 0) ∨ (1 ≤ M ∧ M < L)) (hB : B ≤ 2^L)
    (hrc : rc ≤ pc) :
    (out17 : ℕ) → out17 = 17+B →
    out17+((L+1)+L+L+M+M+M+rc*L+2^M)+1+B*2^M ≤ B*2^L+2^L+(pc+8)*(L+2)+64 := by
  intro o17 ho
  have h1 : rc*L ≤ pc*L := Nat.mul_le_mul_right _ hrc
  have e : (pc+8)*(L+2) = pc*L+2*pc+8*L+16 := by ring
  rcases hL with ⟨rfl, rfl⟩ | ⟨h1M, hML⟩
  · simp at hB ⊢
    subst ho
    omega
  · have hp : 2^M*2 ≤ 2^L := by
      calc 2^M*2 = 2^(M+1) := by ring
        _ ≤ 2^L := Nat.pow_le_pow_right (by norm_num) hML
    have hq : B+B*2^M ≤ B*2^L := by nlinarith [Nat.zero_le B, Nat.one_le_two_pow (n := M)]
    have hm : 2^M ≤ 2^L := Nat.pow_le_pow_right (by norm_num) hML.le
    subst ho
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
# H2 / Q3, bank F1a band: `h2Q3K1a2_bGate`, the ascending copy loop
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- `for 12 (v N) (mem[v D + i] := mem[v S + i])`, ascending, destination at or below the source
(or disjoint). -/
theorem h2q3k1ag_copy {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T D S N d0 s0 n : ℕ}
    (hD : σ.loc D = d0) (hS : σ.loc S = s0) (hN : σ.loc N = n)
    (h12D : D ≠ 12) (h12S : S ≠ 12) (h12N : N ≠ 12)
    (hdis : d0 ≤ s0 ∨ s0+n ≤ d0) (hsp1 : d0+n ≤ lim.space) (hsp2 : s0+n ≤ lim.space)
    (hlive : ∀ i < n, ((s0+i : ℕ) : ℤ) ∈ r) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hT : n*25+10 ≤ T) :
    IEnds lim P d (Stmt.for 12 (v N) (.store (v D +' v 12) (M (v S +' v 12)))) σ r T
      (fun σ' r' => (∀ y, (y < d0 ∨ d0+n ≤ y) → σ'.mem y = σ.mem y) ∧
        (∀ i < n, σ'.mem (d0+i) = σ.mem (s0+i)) ∧ r ⊆ r' ∧ (∀ i < n, ((d0+i : ℕ) : ℤ) ∈ r') ∧
        (∀ y, y ≠ 12 → σ'.loc y = σ.loc y)) := by
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  refine IEnds.forVar (I := fun j σ' r' => (∀ y, y ≠ 12 → σ'.loc y = σ.loc y) ∧
      (∀ y, (y < d0 ∨ d0+j ≤ y) → σ'.mem y = σ.mem y) ∧ (∀ i < j, σ'.mem (d0+i) = σ.mem (s0+i)) ∧
      r ⊆ r' ∧ (∀ i < j, ((d0+i : ℕ) : ℤ) ∈ r')) n (fun _ => 17) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun y hy => by simp [Function.update_apply, hy], fun y _ => rfl,
      fun i hi => absurd hi (by omega), subset_rfl, fun i hi => absurd hi (by omega)⟩
  · rintro j σ2 r2 hj h12 ⟨i1, i2, i3, i4, i5⟩
    have e1 : σ2.loc D = d0 := by rw [i1 D h12D]; exact hD
    have e2 : σ2.loc S = s0 := by rw [i1 S h12S]; exact hS
    have hsrc : σ2.mem (s0+j) = σ.mem (s0+j) := by
      apply i2; rcases hdis with h | h <;> omega
    refine IEnds.l2vsStoreL (b := d0+j) (z := σ.mem (s0+j)) (ESR.addN (ESR.var e1) (ESR.var h12)
        (hW _ (by omega))) ?_ (by omega) (by simp only [Expr.cost]; omega) ?_
    · exact ESR.load (ESR.addN (ESR.var e2) (ESR.var h12) (hW _ (by omega))) (by omega) hsrc
        (i4 (hlive j hj))
    · intro σ' hl hm hy
      refine ⟨by rw [hl]; exact h12, ?_⟩
      show (∀ y, y ≠ 12 → (Function.update σ'.loc 12 ((j : ℤ)+1)) y = σ.loc y) ∧ _
      refine ⟨fun y hy' => by rw [Function.update_of_ne hy', hl]; exact i1 y hy', ?_, ?_, ?_, ?_⟩
      · intro y hyy
        have : y ≠ d0+j := by omega
        show σ'.mem y = _
        rw [hy y this]; exact i2 y (by omega)
      · intro i hi
        show σ'.mem (d0+i) = _
        by_cases hij : i = j
        · subst hij; rw [hm]
        · rw [hy _ (by omega)]; exact i3 i (by omega)
      · exact i4.trans (Set.subset_insert _ _)
      · intro i hi
        by_cases hij : i = j
        · subst hij; exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (i5 i (by omega))
  · rintro σ' r' _ ⟨i1, i2, i3, i4, i5⟩
    exact ⟨fun y hy => i2 y (by omega), i3, i4, i5, i1⟩
  · rintro j σ' r' hj hl ⟨i1, -⟩
    exact ESR.var (by rw [i1 N h12N]; exact hN)
  · exact hW _ (by omega)
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bGate`, the fake layout record
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The `L2GLay` of the fake layout `lay = out+6` (header `hdr = out`, `lay+10 = ctx`). -/
def h2q3k1ag_lay {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {plan : Plan x hp} {mem μ1 : ℕ → ℤ} {live r1 : Set ℤ} {r₀ oc out : ℕ}
    (F : H2G1Rec ps plan mem live r₀ oc) (hoc : oc ≤ out) (hag : ∀ y < oc, μ1 y = mem y)
    (hsub : live ⊆ r1)
    (c3 : μ1 (out+3) = ((2*mid x hp : ℕ) : ℤ) ∧ ((out+3 : ℕ) : ℤ) ∈ r1)
    (c7 : μ1 (out+7) = (out : ℤ) ∧ ((out+7 : ℕ) : ℤ) ∈ r1)
    (c16 : μ1 (out+16) = (F.ctx : ℤ) ∧ ((out+16 : ℕ) : ℤ) ∈ r1) :
    L2GLay ps lim x hp plan μ1 r1 (out+6) :=
  have tr : ∀ z < oc, ∀ v : ℤ, mem z = v ∧ ((z : ℕ) : ℤ) ∈ live → μ1 z = v ∧ ((z : ℕ) : ℤ) ∈ r1 :=
    fun z hz v h => ⟨by rw [hag z hz]; exact h.1, hsub h.2⟩
  have b3 := F.b3
  have b4 := F.b4
  have b5 := F.b5
  have b6 := F.b6
  have b7 := F.b7
  have b8 := F.b8
  { stop := F.ctx, fb := F.fb, hdr := out, lp := F.lp, rpp := F.rpp, rc := F.rc, rp := F.rp
    hstop := c16
    hfb := tr _ (by omega) _ F.hfb
    hhdr := c7
    hsites := c3
    hrc := tr _ (by omega) _ F.hrc
    hrp := tr _ (by omega) _ F.hrp
    hlp := tr _ (by omega) _ F.hlp
    hrpp := tr _ (by omega) _ F.hrpp
    hreg := F.hreg
    hrcC := F.hrcC
    hmask := fun q hq => tr _ (by omega) _ (F.hmask q hq)
    hcL := fun q hq => tr _ (by omega) _ (F.hcL q hq)
    hcR := fun q hq => tr _ (by omega) _ (F.hcR q hq)
    hSL := fun t ht => tr _ (by omega) _ (F.hSL t ht)
    hSR := fun t ht => tr _ (by omega) _ (F.hSR t ht)
    b1 := by omega
    b2 := by omega
    b3 := by omega
    b4 := by omega
    b5 := by omega
    b6 := by omega }

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bGate`, the prologue `stA`

Reads `rw, r₁, ctx, mid, B`, and writes the fake header cells `out+3 = 2·mid`, `out+7 = out`,
`out+16 = ctx`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

set_option maxHeartbeats 8000000 in
theorem h2q3k1ag_partA {lim : Limits} {P : Program} {d : ℕ} {ps : PlanStage} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp} {mem : ℕ → ℤ} {live : Set ℤ} {r₀ oc : ℕ}
    (F : H2G1Rec ps plan mem live r₀ oc) {ti lc sc out B T : ℕ} {sv : ℤ}
    (hoc : oc ≤ out) (hsp : out+17 ≤ lim.space) (hsc : sc ≤ lim.space)
    (hocs : oc ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (h2m : ((2*mid x hp : ℕ) : ℤ) ≤ lim.word) (hsc1 : 1 ≤ sc)
    (hBm : mem (sc-1) = (B : ℤ)) (hBl : ((sc-1 : ℕ) : ℤ) ∈ live) (hT : 200 ≤ T) :
    IEnds lim P d h2q3k1agStA ⟨frame [(r₀ : ℤ), sv, (ti : ℤ), (lc : ℤ), (sc : ℤ), (out : ℤ)], mem⟩ live T
      (fun σ' r' => σ'.loc 1 = sv ∧ σ'.loc 2 = ti ∧ σ'.loc 3 = lc ∧ σ'.loc 4 = sc ∧ σ'.loc 5 = out ∧
        σ'.loc 11 = B ∧ σ'.loc 16 = ((out+17 : ℕ) : ℤ) ∧
        (∀ y, y ≠ out+3 → y ≠ out+7 → y ≠ out+16 → σ'.mem y = mem y) ∧
        σ'.mem (out+3) = ((2*mid x hp : ℕ) : ℤ) ∧ σ'.mem (out+7) = (out : ℤ) ∧
        σ'.mem (out+16) = (F.ctx : ℤ) ∧ live ⊆ r' ∧ ((out+3 : ℕ) : ℤ) ∈ r' ∧ ((out+7 : ℕ) : ℤ) ∈ r' ∧
        ((out+16 : ℕ) : ℤ) ∈ r') := by
  have wb : ∀ w : ℕ, w ≤ lim.space → (w : ℤ) ≤ lim.word := fun w hw => le_trans (by exact_mod_cast hw) hsw
  have h1 : ∀ w : ℕ, w ≤ 100 → (w : ℤ) ≤ lim.word := fun w hw => le_trans (by exact_mod_cast hw) h100
  obtain ⟨hb9a, hb9b, hb9c⟩ := F.b9
  set σ0 : State := ⟨frame [(r₀ : ℤ), sv, (ti : ℤ), (lc : ℤ), (sc : ℤ), (out : ℤ)], mem⟩ with hσ0
  have f0 : σ0.loc 0 = (r₀ : ℤ) := by simp [σ0, frame]
  have f1 : σ0.loc 1 = sv := by simp [σ0, frame]
  have f2 : σ0.loc 2 = (ti : ℤ) := by simp [σ0, frame]
  have f3 : σ0.loc 3 = (lc : ℤ) := by simp [σ0, frame]
  have f4 : σ0.loc 4 = (sc : ℤ) := by simp [σ0, frame]
  have f5 : σ0.loc 5 = (out : ℤ) := by simp [σ0, frame]
  have c1 : ((1 : ℕ) : ℤ) ≤ lim.word := h1 1 (by norm_num)
  have c7 : ((7 : ℕ) : ℤ) ≤ lim.word := h1 7 (by norm_num)
  have c17 : ((17 : ℕ) : ℤ) ≤ lim.word := h1 17 (by norm_num)
  have c3 : ((3 : ℕ) : ℤ) ≤ lim.word := h1 3 (by norm_num)
  have c2 : ((2 : ℕ) : ℤ) ≤ lim.word := h1 2 (by norm_num)
  have c16 : ((16 : ℕ) : ℤ) ≤ lim.word := h1 16 (by norm_num)
  unfold h2q3k1agStA
  refine IEnds.setG (x := 6) (ESR.load (w := (F.rw : ℤ)) (ESR.addN (ESR.var f0) (ESR.const (n := 1) c1)
    (wb _ (by omega))) (by omega) F.hrw.1 F.hrw.2) (by simp only [Expr.cost]; omega) fun σ1 a1 o1 n1 => ?_
  have m1 : σ1.mem = mem := n1
  refine IEnds.setG (x := 7) (ESR.load (w := (F.r1 : ℤ)) (ESR.addN (ESR.var a1) (ESR.const (n := 1) c1)
    (wb _ (by omega))) (by omega) (by rw [m1]; exact F.hr1.1) F.hr1.2) (by simp only [Expr.cost]; omega)
    fun σ2 a2 o2 n2 => ?_
  have m2 : σ2.mem = mem := n2.trans m1
  refine IEnds.setG (x := 8) (ESR.load (w := (F.ctx : ℤ)) (ESR.addN (ESR.var a2) (ESR.const (n := 1) c1)
    (wb _ (by omega))) (by omega) (by rw [m2]; exact F.hctx.1) F.hctx.2) (by simp only [Expr.cost]; omega)
    fun σ3 a3 o3 n3 => ?_
  have m3 : σ3.mem = mem := n3.trans m2
  have g0 : σ3.loc 0 = (r₀ : ℤ) := (o3 0 (by omega)).trans ((o2 0 (by omega)).trans ((o1 0 (by omega)).trans f0))
  refine IEnds.setG (x := 10) (ESR.load (w := (mid x hp : ℤ)) (ESR.addN (ESR.var g0) (ESR.const (n := 7) c7)
    (wb _ (by omega))) (by omega) (by rw [m3]; exact F.hmid.1) F.hmid.2) (by simp only [Expr.cost]; omega)
    fun σ4 a4 o4 n4 => ?_
  have m4 : σ4.mem = mem := n4.trans m3
  have g4 : σ4.loc 4 = (sc : ℤ) := (o4 4 (by omega)).trans ((o3 4 (by omega)).trans ((o2 4 (by omega)).trans
    ((o1 4 (by omega)).trans f4)))
  refine IEnds.setG (x := 11) (ESR.load (w := (B : ℤ)) (ESR.subN (ESR.var g4) (ESR.const (n := 1) c1) hsc1
    (wb _ (by omega))) (by omega) (by rw [m4]; exact hBm) (by exact hBl)) (by simp only [Expr.cost]; omega)
    fun σ5 a5 o5 n5 => ?_
  have m5 : σ5.mem = mem := n5.trans m4
  have g5 : σ5.loc 5 = (out : ℤ) := (o5 5 (by omega)).trans ((o4 5 (by omega)).trans ((o3 5 (by omega)).trans
    ((o2 5 (by omega)).trans ((o1 5 (by omega)).trans f5))))
  refine IEnds.setG (x := 16) (ESR.addN (ESR.var g5) (ESR.const (n := 17) c17) (wb _ (by omega)))
    (by simp only [Expr.cost]; omega) fun σ6 a6 o6 n6 => ?_
  have m6 : σ6.mem = mem := n6.trans m5
  have k6 : ∀ y, y ≠ 6 → y ≠ 7 → y ≠ 8 → y ≠ 10 → y ≠ 11 → y ≠ 16 → σ6.loc y = σ0.loc y := fun y h6 h7 h8 h10 h11 h16 =>
    (o6 y h16).trans ((o5 y h11).trans ((o4 y h10).trans ((o3 y h8).trans ((o2 y h7).trans (o1 y h6)))))
  have g8 : σ6.loc 8 = (F.ctx : ℤ) := (o6 8 (by omega)).trans ((o5 8 (by omega)).trans ((o4 8 (by omega)).trans a3))
  have g10 : σ6.loc 10 = (mid x hp : ℤ) := (o6 10 (by omega)).trans ((o5 10 (by omega)).trans a4)
  have g11 : σ6.loc 11 = (B : ℤ) := (o6 11 (by omega)).trans a5
  have gg5 : σ6.loc 5 = (out : ℤ) := (k6 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans f5
  have gg1 : σ6.loc 1 = sv := (k6 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans f1
  have gg2 : σ6.loc 2 = (ti : ℤ) := (k6 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans f2
  have gg3 : σ6.loc 3 = (lc : ℤ) := (k6 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans f3
  have gg4 : σ6.loc 4 = (sc : ℤ) := (k6 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans f4
  refine IEnds.storeG (b := out+3) (z := ((2*mid x hp : ℕ) : ℤ))
    (ESR.addN (ESR.var gg5) (ESR.const (n := 3) c3) (wb _ (by omega)))
    (ESR.mulN (ESR.const (n := 2) c2) (ESR.var g10) (by exact h2m)) (by omega)
    (by simp only [Expr.cost]; omega) fun σ7 l7 mm7 y7 => ?_
  refine IEnds.storeG (b := out+7) (z := (out : ℤ))
    (ESR.addN (ESR.var (by rw [l7]; exact gg5)) (ESR.const (n := 7) c7) (wb _ (by omega)))
    (ESR.var (by rw [l7]; exact gg5)) (by omega)
    (by simp only [Expr.cost]; omega) fun σ8 l8 mm8 y8 => ?_
  refine IEnds.l2vsStoreL (b := out+16) (z := (F.ctx : ℤ))
    (ESR.addN (ESR.var (by rw [l8, l7]; exact gg5)) (ESR.const (n := 16) c16) (wb _ (by omega)))
    (ESR.var (by rw [l8, l7]; exact g8)) (by omega)
    (by simp only [Expr.cost]; omega) fun σ9 l9 mm9 y9 => ?_
  have lf : ∀ y, σ9.loc y = σ6.loc y := fun y => by rw [l9, l8, l7]
  refine ⟨by rw [lf]; exact gg1, by rw [lf]; exact gg2, by rw [lf]; exact gg3, by rw [lf]; exact gg4,
    by rw [lf]; exact gg5, by rw [lf]; exact g11, by rw [lf]; exact a6, ?_, ?_, ?_, mm9, ?_, ?_, ?_, ?_⟩
  · intro y h3 h7 h16
    rw [y9 y h16, y8 y h7, y7 y h3, m6]
  · rw [y9 _ (by omega), y8 _ (by omega), mm7]
  · rw [y9 _ (by omega), mm8]
  · exact (Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _))
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · exact Set.mem_insert _ _

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bGate`, the middle `stC` (the `l2gTop` call)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

set_option maxHeartbeats 8000000 in
theorem h2q3k1ag_partC {lim : Limits} {P : Program} {d b : ℕ} {σ : State} {r : Set ℤ}
    {out lc ti B n T Tc Z : ℕ} {sv : ℤ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop}
    {Tab : (ℕ → ℤ) → Set ℤ → ℕ → Prop}
    (l1 : σ.loc 1 = sv) (l2 : σ.loc 2 = ti) (l3 : σ.loc 3 = lc) (l5 : σ.loc 5 = out)
    (l11 : σ.loc 11 = B) (l16 : σ.loc 16 = ((out+17 : ℕ) : ℤ))
    (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word) (hs : out+17+B ≤ lim.space) (hZ : Z ≤ lim.space)
    (hcore : IMeets lim P (b+1) (d+1) [((out+6 : ℕ) : ℤ), (lc : ℤ), ((out+17 : ℕ) : ℤ), (B : ℤ), sv,
      (ti : ℤ), (ti : ℤ), ((out+17+B : ℕ) : ℤ)] σ.mem r Tc R)
    (hd : d < lim.depth)
    (hR : ∀ ret μ' r', R ret μ' r' → ∃ gt : ℕ, ret = (gt : ℤ) ∧ out+17+B ≤ gt ∧ gt+1+n ≤ Z ∧
      μ' gt = ((gt+1+n : ℕ) : ℤ) ∧ ((gt : ℕ) : ℤ) ∈ r' ∧ r ⊆ r' ∧
      (∀ c < n, ((gt+1+c : ℕ) : ℤ) ∈ r') ∧ (∀ z, (z < out+17+B ∨ gt+1+n ≤ z) → μ' z = σ.mem z) ∧
      Tab μ' r' gt)
    (hT : Tc + 500 ≤ T) :
    IEnds lim P d (h2q3k1agStC b) σ r T
      (fun σ' r' => ∃ gt : ℕ, σ'.loc 5 = out ∧ σ'.loc 15 = n ∧ σ'.loc 17 = ((gt+1 : ℕ) : ℤ) ∧
        out+17+B ≤ gt ∧ gt+1+n ≤ Z ∧ r ⊆ r' ∧ (∀ c < n, ((gt+1+c : ℕ) : ℤ) ∈ r') ∧
        (∀ z, (z < out+17+B ∨ gt+1+n ≤ z) → σ'.mem z = σ.mem z) ∧ Tab σ'.mem r' gt) := by
  have wb : ∀ w : ℕ, w ≤ lim.space → (w : ℤ) ≤ lim.word := fun w hw => le_trans (by exact_mod_cast hw) hsw
  have h1 : ∀ w : ℕ, w ≤ 100 → (w : ℤ) ≤ lim.word := fun w hw => le_trans (by exact_mod_cast hw) h100
  have hs1 : out+17 ≤ lim.space := by omega
  unfold h2q3k1agStC
  refine IEnds.l2gSetS (z := ((out+17+B : ℕ) : ℤ)) (ESR.addN (za := out+17) (zb := B) (ESR.var l16) (ESR.var l11)
    (wb _ (by omega))) (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega) ?_
  have hu : ∀ y, y ≠ 13 → (⟨Function.update σ.loc 13 ((out+17+B : ℕ) : ℤ), σ.mem⟩ : State).loc y = σ.loc y :=
    fun y hy => by simp [Function.update_apply, hy]
  refine IEnds.l2gCallS (x := 14) (vals := [((out+6 : ℕ) : ℤ), (lc : ℤ), ((out+17 : ℕ) : ℤ), (B : ℤ), sv,
      (ti : ℤ), (ti : ℤ), ((out+17+B : ℕ) : ℤ)]) (T' := Tc) (R := R) hcore ?_ hd ?_ ?_
  · refine .cons (ESR.addN (za := out) (zb := 6) (ESR.var (by rw [hu 5 (by omega)]; exact l5))
      (ESR.const (n := 6) (h1 6 (by norm_num))) (wb _ (by omega))) ?_
    refine .cons (ESR.var (by rw [hu 3 (by omega)]; exact l3)) ?_
    refine .cons (ESR.var (by rw [hu 16 (by omega)]; exact l16)) ?_
    refine .cons (ESR.var (by rw [hu 11 (by omega)]; exact l11)) ?_
    refine .cons (ESR.var (by rw [hu 1 (by omega)]; exact l1)) ?_
    refine .cons (ESR.var (by rw [hu 2 (by omega)]; exact l2)) ?_
    refine .cons (ESR.var (by rw [hu 2 (by omega)]; exact l2)) ?_
    exact .cons (ESR.var (by simp)) .nil
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega
  · intro ret μ' r' hRR
    obtain ⟨gt, hret, hg, hsp, hm, hl, hrr, hcl, hfr, htab⟩ := hR ret μ' r' hRR
    subst hret
    refine IEnds.l2gSetS (z := (n : ℤ)) (ESR.l2gTo (ESR.subN (za := gt+1+n-gt) (zb := 1)
      (ESR.subN (za := gt+1+n) (zb := gt) (ESR.load (w := ((gt+1+n : ℕ) : ℤ)) (ESR.var (by simp)) (by omega)
        hm hl) (ESR.var (by simp)) (by omega) (wb _ (by omega))) (ESR.const (n := 1) (h1 1 (by norm_num)))
      (by omega) (wb _ (by omega))) (by congr 1; omega)) (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega) ?_
    refine IEnds.l2gSetL (z := ((gt+1 : ℕ) : ℤ)) (ESR.addN (za := gt) (zb := 1) (ESR.var (by simp))
      (ESR.const (n := 1) (h1 1 (by norm_num))) (wb _ (by omega))) (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega) ?_
    refine ⟨gt, by simp [Function.update_apply, hu 5 (by omega), l5], by simp, by simp, hg, hsp, hrr, hcl, hfr, htab⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bGate`, word bounds and the time bound
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

theorem h2q3k1ag_words {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {oc : ℕ}
    {D : H2ADict x hp} (hs1 : 1 ≤ x.s) (hsp4 : (x.s*x.p)^4 ≤ x.n)
    (hW : ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word)
    (h100 : (100 : ℤ) ≤ lim.word) (hsp : oc+h2Q3KColWs D ≤ lim.space) :
    ((2^(pcW x hp+1) : ℕ) : ℤ) ≤ lim.word ∧ ((10107*mid x hp+20000 : ℕ) : ℤ) ≤ lim.word ∧
      (4 : ℤ) ≤ lim.word ∧ ((2*mid x hp : ℕ) : ℤ) ≤ lim.word := by
  have hpow := h2q3kw_pow_le_W x hp hs1 hsp4
  have hS : h2QSites x hp = 2*(mid x hp+outer x hp) := by simp only [h2QSites]; omega
  have hCW : 4096*(h2QSites x hp+8)^2 ≤ h2Q3KColWs D := by unfold h2Q3KColWs; omega
  have hsq : 16*h2QSites x hp+64 ≤ (h2QSites x hp+8)^2 := by nlinarith
  have hsp' : 4096*(16*h2QSites x hp+64) ≤ lim.space := by omega
  have hM : mid x hp ≤ h2QSites x hp := by omega
  have hpw : pcW x hp = mid x hp + outer x hp := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ hW
    have : 2^(pcW x hp+1) ≤ 2^(7*h2QSites x hp+5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this.trans hpow
  · exact le_trans (by exact_mod_cast (by omega : 10107*mid x hp+20000 ≤ lim.space)) hsw
  · exact le_trans (by norm_num) h100
  · exact le_trans (by exact_mod_cast (by omega : 2*mid x hp ≤ lim.space)) hsw

theorem h2q3k1ag_time (pc B n q E cnt S4 Tc : ℕ) (hTc : Tc ≤ 6000*(1+pc)*(q*E)) (hB : B ≤ q)
    (hn : n ≤ q) (hq : 1 ≤ q) (hE : 1 ≤ E) (hcnt : q ≤ cnt) (hS4 : E ≤ S4) :
    200 + (B*25+10) + (Tc+500) + (n*25+10) ≤ 7000*(1+pc)*((cnt+1)*S4) := by
  have hZ : 1 ≤ q*E := Nat.mul_pos hq hE
  have hX : q*E ≤ (cnt+1)*S4 := Nat.mul_le_mul (by omega) hS4
  have h1 : q ≤ q*E := Nat.le_mul_of_pos_right _ hE
  have h2 : q*E ≤ (1+pc)*(q*E) := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : (1+pc)*(q*E) ≤ (1+pc)*((cnt+1)*S4) := Nat.mul_le_mul_left _ hX
  have e1 : 6000*(1+pc)*(q*E) = 6000*((1+pc)*(q*E)) := by ring
  have e2 : 7000*(1+pc)*((cnt+1)*S4) = 7000*((1+pc)*((cnt+1)*S4)) := by ring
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
# H2 / Q3, bank F1a band: `h2Q3K1a2_bGate`, the `l2gTop` call with its clock
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

theorem h2q3k1ag_mid {ps : PlanStage} {lim : Limits} {d : ℕ} {P : Program} {bA : ℕ}
    (hI : Installed P (bA+1) (l2gLib (bA+1))) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {plan : Plan x hp} {μ1 : ℕ → ℤ} {r1 : Set ℤ} {lc out Sc : ℕ} {right : Bool} {ti : ℕ}
    (L : L2GLay ps lim x hp plan μ1 r1 (out+6))
    (hG1 : L2WGamma1At x hp μ1 r1 lc (out+17+pcB x hp))
    (hSo : L2WSortedAt x hp μ1 r1 (out+17) (out+17+pcB x hp))
    (hti : ti < (if right then plan.shiftsR else plan.shiftsL).length)
    (hlen : plan.shiftsL.length ≤ 2^mid x hp ∧ plan.shiftsR.length ≤ 2^mid x hp)
    (hd : d+3 < lim.depth)
    (hSc : l2gGt (out+17+pcB x hp) (mid x hp) (pcW x hp) ps.pairC+1+pcB x hp*2^mid x hp ≤
      out+17+pcB x hp+Sc)
    (hsp : out+17+pcB x hp+Sc ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw : ((2^(pcW x hp+1) : ℕ) : ℤ) ≤ lim.word) (hw4 : (4 : ℤ) ≤ lim.word)
    (hw2 : ((10107*mid x hp+20000 : ℕ) : ℤ) ≤ lim.word) (hrcw : (L.rc : ℤ) ≤ lim.word) :
    ∃ (R : ℤ → (ℕ → ℤ) → Set ℤ → Prop) (Tc : ℕ),
      Tc ≤ 6000*(1+ps.pairC)*(12^pcW x hp*(2*pcW x hp+1)) ∧
      IMeets lim P (bA+1) (d+1) [((out+6 : ℕ) : ℤ), (lc : ℤ), ((out+17 : ℕ) : ℤ), (pcB x hp : ℤ),
        (if right then 1 else 0), (ti : ℤ), (ti : ℤ), ((out+17+pcB x hp : ℕ) : ℤ)] μ1 r1 Tc R ∧
      ∀ ret μ' r', R ret μ' r' → ∃ gt : ℕ, ret = (gt : ℤ) ∧ out+17+pcB x hp ≤ gt ∧
        gt+1+pcB x hp*2^mid x hp ≤ out+17+pcB x hp+Sc ∧ μ' gt = ((gt+1+pcB x hp*2^mid x hp : ℕ) : ℤ) ∧
        ((gt : ℕ) : ℤ) ∈ r' ∧ r1 ⊆ r' ∧ (∀ c < pcB x hp*2^mid x hp, ((gt+1+c : ℕ) : ℤ) ∈ r') ∧
        (∀ z, (z < out+17+pcB x hp ∨ gt+1+pcB x hp*2^mid x hp ≤ z) → μ' z = μ1 z) ∧
        L2WBVGateTabAt x hp plan right ti μ' r' gt (gt+1+pcB x hp*2^mid x hp) := by
  have hwd : decide ((if right then (1 : ℤ) else 0) = 1) = right := by cases right <;> simp
  have hcore := h2q3k1ag_core (d := d+1) (g1 := lc) (sc := out+17) (top := out+17+pcB x hp)
    (g := out+17+pcB x hp) (source := fun _ => 0) (w := if right then 1 else 0) (i := ti) (j := ti) hI L (by omega) hG1 hSo le_rfl
    (fun hne => by
      cases right
      · simpa using hti
      · exact absurd (by simp) hne)
    (fun h1 => by
      cases right
      · simp at h1
      · simpa using hti)
    (by omega) Sc hSc hsp hsw hw hw4 hw2 hrcw
  obtain ⟨rc, hrc, hm⟩ := hcore
  have hM2 := l2g_two_M_le x hp
  have hB := l2wbv_pcB_le x hp
  have htiM : ti ≤ 2^mid x hp := by
    cases right
    · exact (hti.trans_le hlen.1).le
    · exact (hti.trans_le hlen.2).le
  have hif : (if (if right then (1 : ℤ) else 0) = 1 then ti else ti) = ti := by simp
  have hclk := l2g_clock (mid x hp) (pcW x hp) rc ti (pcB x hp) ps.pairC hM2 hrc htiM hB
  refine ⟨_, _, hclk, hm.mono (by rw [hif]) (fun ret μ' r' h => h), ?_⟩
  rintro ret μ' r' ⟨gt, f, hret, hg, hf, hfS, hsub, hfr, htab⟩
  subst hf
  rw [hwd, hif] at htab
  obtain ⟨t1, t2, t3, t4, t5⟩ := htab
  refine ⟨gt, hret, hg, hfS, t2, ?_, hsub, ?_, hfr, ⟨t1, t2, t3, t4, t5⟩⟩
  · simpa using l2g_span (a := gt) (n := 1+pcB x hp*2^mid x hp) (t := 0) t3 (by omega)
  · intro c hc
    have := l2g_span (a := gt) (n := 1+pcB x hp*2^mid x hp) (t := c+1) t3 (by omega)
    simpa [add_assoc, add_comm, add_left_comm] using this

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bGate`, the numeric facts
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

theorem h2q3k1ag_arith (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (pc cnt out : ℕ)
    (hcnt : 12^(mid x hp+outer x hp) ≤ cnt) :
    l2gGt (out+17+pcB x hp) (mid x hp) (pcW x hp) pc+1+pcB x hp*2^mid x hp ≤
      out+h2q3k1a2GateLen (mid x hp+outer x hp) (pcB x hp) pc ∧
    out+17+pcB x hp ≤ out+h2q3k1a2GateLen (mid x hp+outer x hp) (pcB x hp) pc ∧
    pcB x hp*2^mid x hp ≤ h2q3k1a2GateLen (mid x hp+outer x hp) (pcB x hp) pc ∧
    200+(pcB x hp*25+10)+(6000*(1+pc)*(12^pcW x hp*(2*pcW x hp+1))+500)+(pcB x hp*2^mid x hp*25+10) ≤
      7000*(1+pc)*((cnt+1)*(h2QSites x hp+1)^4) := by
  have hpw : pcW x hp = mid x hp+outer x hp := rfl
  have hLM : (mid x hp = 0 ∧ pcW x hp = 0) ∨ (1 ≤ mid x hp ∧ mid x hp < pcW x hp) := by
    have := l2g_pcW_eq x hp
    rcases Nat.eq_zero_or_pos (mid x hp) with h | h
    · left; omega
    · right; omega
  have hB2 : pcB x hp ≤ 2^pcW x hp := l2wbv_pcB_le x hp
  have fit := h2q3k1ag_fit (mid x hp) (pcW x hp) (pcB x hp) pc pc hLM hB2 le_rfl (17+pcB x hp) rfl
  have hGL : h2q3k1a2GateLen (mid x hp+outer x hp) (pcB x hp) pc =
      pcB x hp*2^pcW x hp+2^pcW x hp+(pc+8)*(pcW x hp+2)+64 := rfl
  have hMW : 2^mid x hp ≤ 2^pcW x hp := Nat.pow_le_pow_right (by norm_num) (by have := l2g_two_M_le x hp; omega)
  have hn : pcB x hp*2^mid x hp ≤ pcB x hp*2^pcW x hp := Nat.mul_le_mul_left _ hMW
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold l2gGt; rw [hGL]; omega
  · rw [hGL]; omega
  · rw [hGL]; omega
  · have h4 : 2^pcW x hp*2^pcW x hp ≤ 12^pcW x hp := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) _
    have h2 : 2^pcW x hp ≤ 12^pcW x hp := Nat.pow_le_pow_left (by norm_num) _
    have hq : 1 ≤ 12^pcW x hp := Nat.one_le_pow _ _ (by norm_num)
    have hS : h2QSites x hp = 2*pcW x hp := by simp only [h2QSites]; omega
    have hE : 2*pcW x hp+1 ≤ (h2QSites x hp+1)^4 := by
      rw [hS]; exact Nat.le_self_pow (by norm_num) _
    have hcnt' : 12^pcW x hp ≤ cnt := hcnt
    exact h2q3k1ag_time pc (pcB x hp) (pcB x hp*2^mid x hp) (12^pcW x hp) (2*pcW x hp+1) cnt
      ((h2QSites x hp+1)^4) _ le_rfl (hB2.trans h2) ((hn.trans (Nat.mul_le_mul_left _ le_rfl)).trans
        ((Nat.mul_le_mul hB2 le_rfl).trans h4)) hq (by omega) hcnt' hE
      |>.trans le_rfl

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bGate`, the shim proof
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

theorem h2q3k1ag_sorted_eq (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    l2wSorted x hp = h2q3k1a2Sorted (mid x hp) (outer x hp) := rfl

set_option maxHeartbeats 16000000 in
theorem h2q3k1ag_spec (Q : H2MDictReq) (ps : PlanStage) (A : H2Q3K1a2Addr) (P : Program)
    (hInst : Installed P A.a4 (h2q3k1agLib A.a4)) :
    H2Q3K1a2GateSpec Q ps (7000*(1+ps.pairC)) A P := by
  intro lim d x _ hp hn source plan b hb mem₀ mem live₀ live o oc right ti sc out hPre hd hG hSo hSspan h1sc
    hscsp hBm hBl hti hWk hGl hdis
  obtain ⟨hb0, hI'⟩ := h2q3k1agLib_installed hInst
  obtain ⟨F⟩ := h2q3k1ag_facts hPre
  have hPre' := hPre
  obtain ⟨hRec, ⟨hsw, h100⟩, hfr, hsp, hW, hbel, hlv⟩ := hPre'
  obtain ⟨hs1, hpn, hsp4⟩ := h2q3kw_of_rec hRec
  have hcnt := h2Q3KT_twelve_le_done hRec
  obtain ⟨hw, hw2, hw4, h2m⟩ := h2q3k1ag_words hs1 hsp4 hW hsw h100 hsp
  have hBs := h2q3k1ab_sorted_len x hp
  rw [hBs] at hSo hSspan hscsp hBm hGl hdis ⊢
  obtain ⟨ar1, ar2, ar3, ar4⟩ := h2q3k1ag_arith x hp ps.pairC o.D.count out hcnt
  have hpw : pcW x hp = mid x hp+outer x hp := rfl
  have hS : h2QSites x hp = 2*pcW x hp := by simp only [h2QSites]; omega
  have hWk' : oc ≤ out ∧ h2q3k1aLc oc (h2QSites x hp)+h2QSites x hp*h2QSites x hp ≤ out := by
    have hl : oc ≤ h2q3k1aLc oc (h2QSites x hp) := Nat.le_add_right _ _
    unfold h2q3k1aWk h2q3k1aTab h2q3k1aTb at hWk; omega
  obtain ⟨hoc, hlcS⟩ := hWk'
  have hGLd : out+h2q3k1a2GateLen (mid x hp+outer x hp) (pcB x hp) ps.pairC ≤ lim.space := by
    omega
  have hwd : decide ((if right then (1 : ℤ) else 0) = 1) = right := by cases right <;> simp
  refine IMeets.of_body hb0 ?_
  unfold h2q3k1agBody
  have hTT := ar4
  generalize 7000*(1+ps.pairC)*((o.D.count+1)*(h2QSites x hp+1)^4) = T at hTT ⊢
  have hdis1 : out+17 ≤ sc ∨ sc+pcB x hp ≤ out+17 := by omega
  have hscn : ∀ i < pcB x hp, sc+i ≠ out+3 ∧ sc+i ≠ out+7 ∧ sc+i ≠ out+16 := fun i hi => by omega
  refine IEnds.seq 200 (h2q3k1ag_partA F (sv := if right then 1 else 0) (ti := ti)
    (lc := h2q3k1aLc oc (h2QSites x hp)) (sc := sc) (out := out) (B := pcB x hp) (T := 200) hoc (by omega)
    (by omega) (by omega) hsw h100 h2m h1sc hBm hBl (by omega)) ?_ (by omega)
  rintro σA rA ⟨a1, a2, a3, a4, a5, a11, a16, afr, a_3, a_7, a_16, aL, aI3, aI7, aI16⟩
  refine IEnds.seq (pcB x hp*25+10) (by
    unfold h2q3k1agFor1
    exact h2q3k1ag_copy (lim := lim) (P := P) (d := d) (σ := σA) (r := rA) (T := pcB x hp*25+10)
      (D := 16) (S := 4) (N := 11) (d0 := out+17) (s0 := sc) (n := pcB x hp) a16 a4 a11 (by norm_num)
      (by norm_num) (by norm_num) hdis1 (by omega) hscsp (fun i hi => aL (l2g_span hSspan hi)) hsw le_rfl)
    ?_ (by omega)
  rintro σ1 r1 ⟨f1, f2, f3, f4, f5⟩
  have hμ : ∀ y, y < out → σ1.mem y = mem y := fun y hy => by
    rw [f1 y (Or.inl (by omega)), afr y (by omega) (by omega) (by omega)]
  have hsub1 : live ⊆ r1 := aL.trans f3
  have c3 : σ1.mem (out+3) = ((2*mid x hp : ℕ) : ℤ) ∧ ((out+3 : ℕ) : ℤ) ∈ r1 :=
    ⟨by rw [f1 _ (Or.inl (by omega))]; exact a_3, f3 aI3⟩
  have c7 : σ1.mem (out+7) = (out : ℤ) ∧ ((out+7 : ℕ) : ℤ) ∈ r1 :=
    ⟨by rw [f1 _ (Or.inl (by omega))]; exact a_7, f3 aI7⟩
  have c16 : σ1.mem (out+16) = (F.ctx : ℤ) ∧ ((out+16 : ℕ) : ℤ) ∈ r1 :=
    ⟨by rw [f1 _ (Or.inl (by omega))]; exact a_16, f3 aI16⟩
  let L := h2q3k1ag_lay (lim := lim) F hoc (fun y hy => hμ y (by omega)) hsub1 c3 c7 c16
  have hMW : mid x hp*pcW x hp ≤ h2QSites x hp*h2QSites x hp := by
    rw [hS]; have : mid x hp ≤ pcW x hp := by omega
    have h1 : mid x hp*pcW x hp ≤ pcW x hp*pcW x hp := Nat.mul_le_mul_right _ this
    have e : 2*pcW x hp*(2*pcW x hp) = 4*(pcW x hp*pcW x hp) := by ring
    omega
  have hG1 : L2WGamma1At x hp σ1.mem r1 (h2q3k1aLc oc (h2QSites x hp)) (out+17+pcB x hp) := by
    refine ⟨fun i q => ?_, by omega, fun i hi1 hi2 => ?_⟩
    · have hlt : i.val*pcW x hp+q.val < mid x hp*pcW x hp := by
        exact (by calc i.val*pcW x hp+q.val < i.val*pcW x hp+pcW x hp := by omega
          _ = (i.val+1)*pcW x hp := by ring
          _ ≤ mid x hp*pcW x hp := Nat.mul_le_mul_right _ i.isLt)
      rw [hμ _ (by omega)]; exact hG.1 i q
    · have hle : ((mid x hp*pcW x hp : ℕ) : ℤ) ≤ (((mid x hp+outer x hp)*(mid x hp+outer x hp) : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_le_mul (by omega) (by omega)
      exact f3 (aL (hG.2.2 i hi1 (lt_of_lt_of_le hi2 hle)))
  have hSo' : L2WSortedAt x hp σ1.mem r1 (out+17) (out+17+pcB x hp) := by
    refine ⟨l2wSorted_length x hp, fun j hj => ?_, le_rfl, fun i hi1 hi2 => ?_⟩
    · rw [f2 j hj, afr _ (hscn j hj).1 (hscn j hj).2.1 (hscn j hj).2.2]
      exact hSo j hj
    · lift i to ℕ using hi1
      simpa using f4 i (by exact_mod_cast hi2)
  have hrcw : (L.rc : ℤ) ≤ lim.word := by
    have h1 := F.b6; have h2 := F.b7; have h3 := F.b8
    exact le_trans (by exact_mod_cast (show F.rc ≤ lim.space by omega)) hsw
  obtain ⟨R, Tc, hTc, hcore, hRR⟩ := h2q3k1ag_mid (d := d) (P := P) (bA := A.a4) (lc := h2q3k1aLc oc (h2QSites x hp))
    (out := out) (Sc := out+h2q3k1a2GateLen (mid x hp+outer x hp) (pcB x hp) ps.pairC-(out+17+pcB x hp))
    (right := right) (ti := ti) hI' L hG1 hSo' hti F.b10 (by omega) (by omega) (by omega) hsw hw hw4 hw2 hrcw
  refine IEnds.seq (Tc+500) (h2q3k1ag_partC (Tab := fun μ r gt => L2WBVGateTabAt x hp plan right ti μ r gt
    (gt+1+pcB x hp*2^mid x hp)) (n := pcB x hp*2^mid x hp) (T := Tc+500) (Tc := Tc)
    (Z := out+h2q3k1a2GateLen (mid x hp+outer x hp) (pcB x hp) ps.pairC) (lc := h2q3k1aLc oc (h2QSites x hp))
    (sv := if right then 1 else 0) (out := out) (ti := ti) (B := pcB x hp) ((f5 1 (by norm_num)).trans a1)
    ((f5 2 (by norm_num)).trans a2) ((f5 3 (by norm_num)).trans a3) ((f5 5 (by norm_num)).trans a5)
    ((f5 11 (by norm_num)).trans a11) ((f5 16 (by norm_num)).trans a16) hsw h100 (by omega) hGLd
    (by simpa using hcore) (by omega) (fun ret μ' r' h => by
      obtain ⟨gt, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hRR ret μ' r' h
      exact ⟨gt, h1, h2, by omega, h4, h5, h6, h7, h8, h9⟩) le_rfl) ?_ (by omega)
  rintro σ2 r2 ⟨gt, e5, e15, e17, hgt, hsp3, hr2, hcl, hfr2, htab⟩
  refine IEnds.mono (by
    unfold h2q3k1agFor2
    exact h2q3k1ag_copy (lim := lim) (P := P) (d := d) (σ := σ2) (r := r2) (T := pcB x hp*2^mid x hp*25+10)
      (D := 5) (S := 17) (N := 15) (d0 := out) (s0 := gt+1) (n := pcB x hp*2^mid x hp) e5 e17 e15
      (by norm_num) (by norm_num) (by norm_num) (Or.inl (by omega)) (by omega) (by omega) hcl hsw le_rfl)
    (by omega) ?_
  rintro σ' r' ⟨g1, g2, g3, g4, g5⟩
  refine ⟨fun y hy => ?_, ?_, ?_, ?_⟩
  · unfold Outside at hy
    rcases hy with hy | hy
    · rw [g1 y (Or.inl hy), hfr2 y (Or.inl (by omega)), hμ y hy]
    · rw [g1 y (Or.inr (by omega)), hfr2 y (Or.inr (by omega)), f1 y (Or.inr (by omega)),
        afr y (by omega) (by omega) (by omega)]
  · exact (hsub1.trans hr2).trans g3
  · intro Qb hQb ρ hρ h
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hρ
    have hρB : ρ < pcB x hp := by rwa [hBs] at hlt
    have hbits : h2q3k1aBits h < 2^mid x hp := by
      rw [h2q3k1ab_bits_eq]; exact (walshWordIndex _ h).isLt
    have hidx : ρ*2^mid x hp+h2q3k1aBits h < pcB x hp*2^mid x hp := by
      have := Nat.mul_le_mul_right (2^mid x hp) (show ρ+1 ≤ pcB x hp by omega)
      rw [Nat.add_mul] at this; omega
    have hs : (l2wSorted x hp)[ρ]? = some (selectorPhysicalGoodMask Qb) := by
      rw [h2q3k1ag_sorted_eq, hρ]; exact congrArg some (h2q3k1ab_mask_wwi Qb.1).symm
    have e1 := htab.2.2.2.2 Qb hQb ρ hρB hs h
    rw [show out+ρ*2^mid x hp+h2q3k1aBits h = out+(ρ*2^mid x hp+h2q3k1aBits h) by omega,
      g2 _ hidx, h2q3k1ab_bits_eq h]
    rw [h2q3k1ab_bits_eq h] at hidx
    rw [show gt+1+(ρ*2^mid x hp+(walshWordIndex (mid x hp) h).val) =
      gt+1+(ρ*2^mid x hp+l2wbvWI h) from rfl, e1]
    rfl
  · intro i hi1 hi2
    lift i to ℕ using hi1
    simpa using g4 i (by exact_mod_cast hi2)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bGate`, `_done`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false

noncomputable section

theorem h2q3k1ab_bGate_done : stub_pi% @h2Q3K1a2_bGate.stmt :=
  fun Q ps => ⟨7000*(1+ps.pairC), ⟨fun A => h2q3k1agLib A.a4, 12, fun _ => rfl, ![0],
    fun A P b hown hinst _ => by
      have hb : A.a4 = b := by simpa using hown 0
      subst hb
      exact h2q3k1ag_spec Q ps A P hinst⟩⟩


end

end Frontier
end APSPResearch

end

section

/-!
# Assembly aliases
-/

namespace APSPResearch
namespace Frontier

theorem h2Q3K1a2_bCat_done : stub_pi% @h2Q3K1a2_bCat.stmt := @h2q3k1ab_bCat_done
theorem h2Q3K1a2_bSrc_done : stub_pi% @h2Q3K1a2_bSrc.stmt := @h2q3k1ab_bSrc_done
theorem h2Q3K1a2_bFwht_done : stub_pi% @h2Q3K1a2_bFwht.stmt := @h2q3k1ab_bFwht_done
theorem h2Q3K1a2_bGate_done : stub_pi% @h2Q3K1a2_bGate.stmt := @h2q3k1ab_bGate_done
theorem h2Q3K1a2_lTab_done : stub_pi% @h2Q3K1a2_lTab.stmt := @h2q3k1al_lTab_done
theorem h2Q3K1a2_lPass_done : stub_pi% @h2Q3K1a2_lPass.stmt := @h2q3k1al_lPass_done
theorem h2Q3K1a2_lGood_done : stub_pi% @h2Q3K1a2_lGood.stmt := @h2q3k1al_lGood_done
theorem h2Q3K1a2_lTop_done : stub_pi% @h2Q3K1a2_lTop.stmt := @h2q3k1al_lTop_done


end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bidx` (M3): `RHO`, the none count `m = h - Σρ` of a unit context
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Frame `[u, d, acc, L+1, t, h, n, res]`; returns `h - Σρ` if `Σρ ≤ h`, else `n+1`. -/
def h2q3m3RhoPre : List Sm :=
  [.ld 4 (v 0 +' k 2), .set 3 (v 4 +' k 1), .set 2 (k 0), .ld 5 (v 0 +' k 1), .ld 6 (v 0)]
def h2q3m3RhoBody : List Sm :=
  [.ld 4 ((v 0 +' k 11) +' v 1), .set 2 (v 2 +' v 4), .cset (.lt (v 5 +' k 1) (v 2)) 2 (v 5 +' k 1)]
def h2q3m3RhoPost : List Sm :=
  [.set 7 (v 6 +' k 1), .cset (.lt (v 2) (v 5 +' k 1)) 7 (v 5 -' v 2), .set 0 (v 7)]
def h2q3m3Rho : Stmt :=
  smStmt h2q3m3RhoPre ;; (Stmt.for 1 (v 3) (smStmt h2q3m3RhoBody) ;; smStmt h2q3m3RhoPost)

/-- The value. -/
def m3rhoVal (n h s : ℕ) : ℕ := if s < h+1 then h-s else n+1

/-- Hypotheses on the context cells. -/
structure M3RhoCtx (μ : ℕ → ℤ) (r0 : Set ℤ) (u n h L : ℕ) (ρv : ℕ → ℕ) : Prop where
  n_ : μ u = n
  h_ : μ (u+1) = h
  L_ : μ (u+2) = L
  ρ_ : ∀ d ≤ L, μ (u+11+d) = ρv d
  live : ∀ z : ℕ, u ≤ z → z < u+11+(L+1) → (z : ℤ) ∈ r0

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem m3rho_pre {u n h L : ℕ} {ρv : ℕ → ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} (hc : M3RhoCtx μ r0 u n h L ρv) :
    let s1 := smRun E h2q3m3RhoPre (m3init [u] μ r0)
    s1.ρ 0 = u ∧ s1.ρ 2 = 0 ∧ s1.ρ 3 = L+1 ∧ s1.ρ 5 = h ∧ s1.ρ 6 = n ∧ s1.μ = μ ∧ s1.r = r0 := by
  intro s1
  simp only [s1, smRun, h2q3m3RhoPre, Sm.step, m3init, slEv, Function.update_apply]
  simp [hc.n_, hc.h_, hc.L_]

theorem m3rho_iter {u n h L : ℕ} {ρv : ℕ → ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} (hc : M3RhoCtx μ r0 u n h L ρv) :
    ∀ j ≤ L+1, (smIter E h2q3m3RhoBody 1 (smRun E h2q3m3RhoPre (m3init [u] μ r0)) j).ρ 0 = u ∧
      (smIter E h2q3m3RhoBody 1 (smRun E h2q3m3RhoPre (m3init [u] μ r0)) j).ρ 1 = j ∧
      (smIter E h2q3m3RhoBody 1 (smRun E h2q3m3RhoPre (m3init [u] μ r0)) j).ρ 2 = min (∑ d ∈ Finset.range j, ρv d) (h+1) ∧
      (smIter E h2q3m3RhoBody 1 (smRun E h2q3m3RhoPre (m3init [u] μ r0)) j).ρ 3 = L+1 ∧
      (smIter E h2q3m3RhoBody 1 (smRun E h2q3m3RhoPre (m3init [u] μ r0)) j).ρ 5 = h ∧
      (smIter E h2q3m3RhoBody 1 (smRun E h2q3m3RhoPre (m3init [u] μ r0)) j).ρ 6 = n ∧
      (smIter E h2q3m3RhoBody 1 (smRun E h2q3m3RhoPre (m3init [u] μ r0)) j).μ = μ ∧
      (smIter E h2q3m3RhoBody 1 (smRun E h2q3m3RhoPre (m3init [u] μ r0)) j).r = r0 := by
  obtain ⟨p0, p2, p3, p5, p6, pm, pr⟩ := m3rho_pre E hc
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter]
    generalize smRun E h2q3m3RhoPre (m3init [u] μ r0) = s1 at *
    simp [Function.update_apply, p0, p2, p3, p5, p6, pm, pr]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h5, h6, hm, hr⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E h2q3m3RhoBody 1 (smRun E h2q3m3RhoPre (m3init [u] μ r0)) j = s at *
    have hv : (μ (u+11+j)).toNat = ρv j := by
      rw [hc.ρ_ j (by omega)]; exact Int.toNat_natCast _
    simp only [smRun, h2q3m3RhoBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, h5, h6, hm, hr]
    simp only [Sm.step_cset', Cn.b, show (0:ℕ) ≠ 4 by omega, show (1:ℕ) ≠ 4 by omega, show (2:ℕ) ≠ 4 by omega,
      show (3:ℕ) ≠ 4 by omega, show (5:ℕ) ≠ 4 by omega, show (6:ℕ) ≠ 4 by omega, ite_false,
      show (u + 11 + j) = u + 11 + j from rfl]
    simp only [Nat.reduceEqDiff, reduceIte, hv, Finset.sum_range_succ, Function.update_apply, decide_eq_true_eq, ite_true, ite_false]
    simp only [Cn.b, slEv, Function.update_apply, Nat.reduceEqDiff, reduceIte, decide_eq_true_eq]
    split_ifs with hcc <;> simp [slEv, Function.update_apply, h0, h1, h3, h5, h6, hm, hr] <;> omega

theorem m3rho_post (s : SlSt) (n h : ℕ) (h5 : s.ρ 5 = h) (h6 : s.ρ 6 = n) :
    (smRun E h2q3m3RhoPost s).ρ 0 = m3rhoVal n h (s.ρ 2) ∧ (smRun E h2q3m3RhoPost s).μ = s.μ ∧
      (smRun E h2q3m3RhoPost s).r = s.r := by
  simp only [smRun, h2q3m3RhoPost, Sm.step, slEv, Cn.b, m3rhoVal]
  refine ⟨?_, ?_, ?_⟩
  · by_cases hlt : s.ρ 2 < h+1
    · simp [Function.update_apply, h5, h6, hlt]
    · simp [Function.update_apply, h5, h6, hlt]
  · simp
  · simp

theorem m3rhoVal_min (n h s : ℕ) : m3rhoVal n h (min s (h+1)) = m3rhoVal n h s := by
  unfold m3rhoVal; split_ifs <;> omega

theorem h2q3m3Rho_cost (L : ℕ) (s0 : SlSt) :
    m3cost E h2q3m3RhoPre h2q3m3RhoBody h2q3m3RhoPost 1 (v 3) (L+1) s0 ≤ 40*(L+1)+70 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, Cn.cost, h2q3m3RhoPre, h2q3m3RhoBody, h2q3m3RhoPost, Finset.sum_const]
  omega

theorem h2q3m3Rho_imeets (E : SmEnv) {p : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3m3Rho)
    {u n h L : ℕ} {ρv : ℕ → ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} (hc : M3RhoCtx μ r0 u n h L ρv)
    (hsp : u+11+(L+1) ≤ lim.space) (hsB : lim.space ≤ B) (hn1 : n+1 ≤ B) (hh : h+1 ≤ B)
    (hρ : ∀ d ≤ L, ρv d ≤ n) (hh2 : h+1+n ≤ B) (hL : ((L+1 : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(u : ℤ)] μ r0 (40*(L+1)+70)
      fun ret μ' r' => ret = ((m3rhoVal n h (∑ d ∈ Finset.range (L+1), ρv d) : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := m3rho_iter E hc
  obtain ⟨p0, p2, p3, p5, p6, pm, pr⟩ := m3rho_pre E hc
  refine (m3proc3_imeets (d := d) E hB h2q3m3RhoPre h2q3m3RhoPost h2q3m3RhoBody 1 (v 3) (L+1) [u] μ r0 hp
    ?_ ?_ ?_ ?_ ?_ hL).mono (h2q3m3Rho_cost E L _) ?_
  · simp only [smOk, h2q3m3RhoPre, Sm.ok, Sm.step, slRok, slEv, m3init, and_true]
    simp only [List.getD_cons_zero, Function.update_apply, hc.n_, hc.h_, hc.L_]
    norm_num
    have l2 := hc.live (u+2) (by omega) (by omega)
    have l1 := hc.live (u+1) (by omega) (by omega)
    have l0 := hc.live u (by omega) (by omega)
    push_cast at l2 l1
    rw [hc.h_, hc.n_]
    and_intros <;> first | exact l2 | exact l1 | exact l0 | omega | positivity
  · simp [h2q3m3RhoBody, Sm.dest]
  · intro j hj
    obtain ⟨h0, h1, h2, h3, h5, h6, hm, hr⟩ := hit j hj
    simp [slRok, slEv, h3]
  · intro j hj
    obtain ⟨h0, h1, h2, h3, h5, h6, hm, hr⟩ := hit j (by omega)
    generalize smIter E h2q3m3RhoBody 1 (smRun E h2q3m3RhoPre (m3init [u] μ r0)) j = s at h0 h1 h2 h3 h5 h6 hm hr ⊢
    have hρj := hρ j (by omega)
    have hmin : min (∑ d ∈ Finset.range j, ρv d) (h+1) ≤ h+1 := min_le_right _ _
    have l := hc.live (u+11+j) (by omega) (by omega)
    have hv : (μ (u+11+j)).toNat = ρv j := by
      rw [hc.ρ_ j (by omega)]; exact Int.toNat_natCast _
    simp only [smOk, h2q3m3RhoBody, Sm.ok, Sm.step, Sm.step_cset', slRok, slEv, Cn.ok, Cn.b, h0, h1, h2, h5, hm, hr,
      and_true, Function.update_apply]
    norm_num
    rw [hv]
    push_cast at l ⊢
    have hnn : 0 ≤ μ (u+11+j) := by rw [hc.ρ_ j (by omega)]; positivity
    and_intros <;> first | exact l | exact hnn | omega
  · obtain ⟨h0, h1, h2, h3, h5, h6, hm, hr⟩ := hit (L+1) le_rfl
    generalize smIter E h2q3m3RhoBody 1 (smRun E h2q3m3RhoPre (m3init [u] μ r0)) (L+1) = s at h0 h1 h2 h3 h5 h6 hm hr ⊢
    simp only [smOk, h2q3m3RhoPost, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, h0, h1, h2, h3, h5, h6, hm, hr,
      and_true, Function.update_apply]
    norm_num
    refine ⟨by omega, by omega, fun h' => ⟨h', by omega⟩⟩
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, h1', h2', h3', h5, h6, hm, hr⟩ := hit (L+1) le_rfl
    obtain ⟨q1, q2, q3⟩ := m3rho_post E (smIter E h2q3m3RhoBody 1 (smRun E h2q3m3RhoPre (m3init [u] μ r0)) (L+1)) n h h5 h6
    simp only [m3fin] at h1 h2 h3
    rw [q1, h2', m3rhoVal_min] at h1
    rw [q2, hm] at h2
    rw [q3, hr] at h3
    exact ⟨h1, h2, h3⟩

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
# H2 / Q3, marg `bidx` (M3): the power table `ptab[j] = 5^j`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- `mem[ptab..ptab+n] := 5^0..5^n`. Frame `[ptab, n, j, t]`. -/
def h2q3m3PowPre : List Sm := [.st (v 0) (k 1)]
def h2q3m3PowBody : List Sm :=
  [.ld 3 (v 0 +' v 2), .st (v 0 +' v 2 +' k 1) (k 5 *' v 3)]
def h2q3m3Pow : Stmt :=
  smStmt h2q3m3PowPre ;; (Stmt.for 2 (v 1) (smStmt h2q3m3PowBody) ;; smStmt [])

/-- The memory after `j` rounds. -/
def m3powMem (μ : ℕ → ℤ) (ptab j : ℕ) : ℕ → ℤ :=
  fun z => if ptab ≤ z ∧ z ≤ ptab+j then ((5^(z-ptab) : ℕ) : ℤ) else μ z

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem m3powMem_zero (μ : ℕ → ℤ) (ptab : ℕ) :
    Function.update μ ptab 1 = m3powMem μ ptab 0 := by
  funext z
  by_cases hz : z = ptab
  · subst hz; simp [m3powMem]
  · have : ¬ (ptab ≤ z ∧ z ≤ ptab+0) := by omega
    simp only [m3powMem, hz, this, ite_false, Function.update_of_ne hz]

theorem m3pow_iter (ptab n : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ n, (smIter E h2q3m3PowBody 2 (smRun E h2q3m3PowPre (m3init [ptab, n] μ r0)) j).ρ 0 = ptab ∧
      (smIter E h2q3m3PowBody 2 (smRun E h2q3m3PowPre (m3init [ptab, n] μ r0)) j).ρ 1 = n ∧
      (smIter E h2q3m3PowBody 2 (smRun E h2q3m3PowPre (m3init [ptab, n] μ r0)) j).ρ 2 = j ∧
      (smIter E h2q3m3PowBody 2 (smRun E h2q3m3PowPre (m3init [ptab, n] μ r0)) j).μ = m3powMem μ ptab j ∧
      r0 ⊆ (smIter E h2q3m3PowBody 2 (smRun E h2q3m3PowPre (m3init [ptab, n] μ r0)) j).r ∧
      m3cells ptab (j+1) ⊆ (smIter E h2q3m3PowBody 2 (smRun E h2q3m3PowPre (m3init [ptab, n] μ r0)) j).r := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter, smRun, h2q3m3PowPre, Sm.step, m3init, slEv]
    refine ⟨by simp, by simp, by simp, ?_, ?_, ?_⟩
    · simpa using m3powMem_zero μ ptab
    · intro z hz; exact Set.mem_insert_of_mem _ hz
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      have : z = (ptab : ℤ) := by omega
      subst this; exact Set.mem_insert _ _
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, hm, hr, hc⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E h2q3m3PowBody 2 (smRun E h2q3m3PowPre (m3init [ptab, n] μ r0)) j = s at *
    have hmj : s.μ (ptab+j) = ((5^j : ℕ) : ℤ) := by
      rw [hm]; simp [m3powMem]
    simp only [smRun, h2q3m3PowBody, Sm.step, slEv, Function.update_apply, h0, h1, h2]
    simp only [show (0:ℕ) ≠ 3 by omega, show (1:ℕ) ≠ 3 by omega, show (2:ℕ) ≠ 3 by omega,
      ite_false, show (3:ℕ) = 3 from rfl, ite_true]
    refine ⟨by simp, by simp, trivial, ?_, ?_, ?_⟩
    · have e5 : (s.μ (ptab+j)).toNat = 5^j := by rw [hmj]; exact Int.toNat_natCast _
      rw [e5]
      funext z
      by_cases hz : z = ptab+j+1
      · subst hz
        have e6 : ptab+j+1-ptab = j+1 := by omega
        have e7 : ptab ≤ ptab+j+1 := by omega
        simp [m3powMem, e6, pow_succ, e7, mul_comm]
      · rw [Function.update_of_ne hz, hm]
        by_cases h3 : ptab ≤ z ∧ z ≤ ptab+j+1
        · have : z ≤ ptab+j := by omega
          simp only [m3powMem]; rw [if_pos ⟨h3.1, this⟩, if_pos ⟨h3.1, by omega⟩]
        · have : ¬ (ptab ≤ z ∧ z ≤ ptab+j) := by omega
          simp only [m3powMem]; rw [if_neg this, if_neg (by omega)]
    · intro z hz; exact Set.mem_insert_of_mem _ (hr hz)
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      by_cases h : z = ((ptab+j+1 : ℕ) : ℤ)
      · subst h; exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ (hc ?_)
        simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega

theorem h2q3m3Pow_cost (s0 : SlSt) (n : ℕ) :
    m3cost E h2q3m3PowPre h2q3m3PowBody [] 2 (v 1) n s0 = 22*n+9 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, h2q3m3PowBody, h2q3m3PowPre, Finset.sum_const]
  ring

theorem h2q3m3Pow_imeets (E : SmEnv) {p : ℕ} {B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3m3Pow)
    (ptab n : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hsp : ptab+n+1 ≤ lim.space) (hw : 5^n ≤ B) (hsB : lim.space ≤ B) (hB5 : 5 ≤ B)
    (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d [(ptab : ℤ),(n : ℤ)] μ r0 (22*n+9)
      fun ret μ' r' => ret = (ptab : ℤ) ∧ μ' = m3powMem μ ptab n ∧ r0 ⊆ r' ∧
        m3cells ptab (n+1) ⊆ r' := by
  have hit := m3pow_iter E ptab n μ r0
  have hB1 : 1 ≤ B := by omega
  refine (m3proc3_imeets (d := d) E hB h2q3m3PowPre [] h2q3m3PowBody 2 (v 1) n [ptab, n] μ r0 hp
    ?_ ?_ ?_ ?_ ?_ hn).mono (by rw [h2q3m3Pow_cost]) ?_
  · simp only [smOk, h2q3m3PowPre, Sm.ok, slRok, slEv, m3init, and_true]
    simp [slRok]; omega
  · simp [h2q3m3PowBody, Sm.dest]
  · intro j hj
    exact ⟨trivial, by simp only [slEv]; exact (hit j hj).2.1⟩
  · intro j hj
    obtain ⟨h0, h1, h2, hm, hr, hc⟩ := hit j hj.le
    generalize smIter E h2q3m3PowBody 2 (smRun E h2q3m3PowPre (m3init [ptab, n] μ r0)) j = s at h0 h1 h2 hm hr hc ⊢
    simp only [smOk, h2q3m3PowBody, Sm.ok, Sm.step, slRok, slEv, h0, h1, h2, and_true, Function.update_apply]
    have e5 : (s.μ (ptab+j)).toNat = 5^j := by
      rw [hm]; simp only [m3powMem]; rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]; exact Int.toNat_natCast _
    have hpj : 5^(j+1) ≤ B := le_trans (Nat.pow_le_pow_right (by omega) hj) hw
    have hv : 0 ≤ s.μ (ptab+j) := by rw [hm]; simp only [m3powMem]; rw [if_pos ⟨by omega, by omega⟩]; positivity
    simp only [e5, show (0:ℕ) ≠ 3 by omega, show (2:ℕ) ≠ 3 by omega, if_false, ite_false, if_true]
    refine ⟨⟨⟨trivial, trivial, by omega⟩, by omega, ?_, hv⟩, ⟨⟨trivial, trivial, by omega⟩, hB1, by omega⟩,
      ⟨hB5, trivial, by rw [pow_succ] at hpj; omega⟩, by omega⟩
    exact hc ⟨by push_cast; omega, by push_cast; omega⟩
  · trivial
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, -, -, hm, hr, hc⟩ := hit n le_rfl
    simp only [m3fin, smRun] at h1 h2 h3
    exact ⟨by rw [h1, h0], by rw [h2, hm], hr.trans h3, hc.trans h3⟩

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
# H2 / Q3, marg `bidx` (M3): the `N'` table procedure, the loop invariant

Frame `[ntab, n, j, t3, t4, res]`. Pre: zero `(n+1)(n+2)+1` cells (a call), seed `cell[1] := 1`.
Loop `j < n(n+2)`: `cell[j+n+3] := cell[j] + 4 cell[j+1]`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def m3ntSize (n : ℕ) : ℕ := (n+1)*(n+2)+1

def h2q3m3NtabPre (pz : ℕ) : List Sm :=
  [.call pz [v 0, ((v 1 +' k 1) *' (v 1 +' k 2)) +' k 1] 5, .st (v 0 +' k 1) (k 1)]
def h2q3m3NtabBody : List Sm :=
  [.ld 3 (v 0 +' v 2), .ld 4 ((v 0 +' v 2) +' k 1),
   .st ((v 0 +' v 2) +' (v 1 +' k 3)) (v 3 +' (k 4 *' v 4))]
def h2q3m3NtabHi : Expr := v 1 *' (v 1 +' k 2)
def h2q3m3Ntab (pz : ℕ) : Stmt :=
  smStmt (h2q3m3NtabPre pz) ;; (Stmt.for 2 h2q3m3NtabHi (smStmt h2q3m3NtabBody) ;; smStmt [])

/-- The calls of the pre block: the zeroing procedure. -/
def m3EZ : SmEnv where
  O := fun _ args _ => args.headD 0
  Mf := fun _ args μ => m3zeroMem μ (args.headD 0) (args.getD 1 0)
  Rf := fun _ args r => r ∪ m3cells (args.headD 0) (args.getD 1 0)
  Tc := fun _ args => 13*(args.getD 1 0)+6

/-- The memory after `j` rounds. -/
def m3ntMem (μ : ℕ → ℤ) (ntab n j : ℕ) : ℕ → ℤ := fun z =>
  if ntab ≤ z ∧ z < ntab+m3ntSize n then
    (if z-ntab ≤ j+(n+2) then ((m3T n (z-ntab) : ℕ) : ℤ) else 0) else μ z

def m3ntFinal (μ : ℕ → ℤ) (ntab n : ℕ) : ℕ → ℤ := m3ntMem μ ntab n (n*(n+2))

section

variable (pz : ℕ)

theorem m3nt_pre (ntab n : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    let s1 := smRun m3EZ (h2q3m3NtabPre pz) (m3init [ntab, n] μ r0)
    s1.ρ 0 = ntab ∧ s1.ρ 1 = n ∧ s1.μ = m3ntMem μ ntab n 0 ∧ r0 ⊆ s1.r ∧ m3cells ntab (m3ntSize n) ⊆ s1.r := by
  intro s1
  simp only [s1, smRun, h2q3m3NtabPre, Sm.step, m3EZ, m3init, slEv, List.map, List.headD, List.getD_cons_succ,
    List.getD_cons_zero]
  refine ⟨by simp [Function.update_apply], by simp [Function.update_apply], ?_, ?_, ?_⟩
  · have e : Function.update (fun x => [ntab, n].getD x 0) 5 ntab 0 = ntab := by
      simp [Function.update_apply]
    rw [e]
    have hsz : (n+1)*(n+2)+1 = m3ntSize n := rfl
    have hsz2 : n+2 ≤ m3ntSize n := by rw [← hsz]; nlinarith
    rw [hsz]
    funext z
    by_cases hz : z = ntab+1
    · subst hz
      simp only [Function.update_self, m3ntMem, if_pos (And.intro (by omega : ntab ≤ ntab+1) (by omega : ntab+1 < ntab+m3ntSize n)),
        m3T_small n 1 (by omega), Nat.add_sub_cancel_left]
      simp
    · rw [Function.update_of_ne hz]
      simp only [m3zeroMem, m3ntMem]
      by_cases h3 : ntab ≤ z ∧ z < ntab+m3ntSize n
      · rw [if_pos h3, if_pos h3]
        have hz1 : z - ntab ≠ 1 := by omega
        by_cases h4 : z - ntab ≤ 0+(n+2)
        · rw [if_pos h4, m3T_small n _ (by omega), if_neg hz1]; simp
        · rw [if_neg h4]
      · rw [if_neg h3, if_neg h3]
  · intro z hz; exact Set.mem_insert_of_mem _ (Or.inl hz)
  · intro z hz
    by_cases h : z = ((ntab+1 : ℕ) : ℤ)
    · subst h; exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ (Or.inr ?_)
      exact hz

theorem m3nt_iter (ntab n : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ n*(n+2),
      (smIter m3EZ h2q3m3NtabBody 2 (smRun m3EZ (h2q3m3NtabPre pz) (m3init [ntab, n] μ r0)) j).ρ 0 = ntab ∧
      (smIter m3EZ h2q3m3NtabBody 2 (smRun m3EZ (h2q3m3NtabPre pz) (m3init [ntab, n] μ r0)) j).ρ 1 = n ∧
      (smIter m3EZ h2q3m3NtabBody 2 (smRun m3EZ (h2q3m3NtabPre pz) (m3init [ntab, n] μ r0)) j).ρ 2 = j ∧
      (smIter m3EZ h2q3m3NtabBody 2 (smRun m3EZ (h2q3m3NtabPre pz) (m3init [ntab, n] μ r0)) j).μ = m3ntMem μ ntab n j ∧
      r0 ⊆ (smIter m3EZ h2q3m3NtabBody 2 (smRun m3EZ (h2q3m3NtabPre pz) (m3init [ntab, n] μ r0)) j).r ∧
      m3cells ntab (m3ntSize n) ⊆ (smIter m3EZ h2q3m3NtabBody 2 (smRun m3EZ (h2q3m3NtabPre pz) (m3init [ntab, n] μ r0)) j).r := by
  obtain ⟨p0, p1, pm, pr, pc⟩ := m3nt_pre pz ntab n μ r0
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter]
    generalize smRun m3EZ (h2q3m3NtabPre pz) (m3init [ntab, n] μ r0) = s1 at *
    exact ⟨by simpa using p0, by simpa using p1, by simp, pm, pr, pc⟩
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, hm, hr, hc⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter m3EZ h2q3m3NtabBody 2 (smRun m3EZ (h2q3m3NtabPre pz) (m3init [ntab, n] μ r0)) j = s at *
    have hsz : m3ntSize n = (n+1)*(n+2)+1 := rfl
    have hW : (n+1)*(n+2) = n*(n+2)+(n+2) := by ring
    have c1 : (s.μ (ntab+j)).toNat = m3T n j := by
      rw [hm]; simp only [m3ntMem]
      rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left, if_pos (by omega)]
      exact Int.toNat_natCast _
    have c2 : (s.μ (ntab+j+1)).toNat = m3T n (j+1) := by
      rw [hm]; simp only [m3ntMem]
      rw [if_pos ⟨by omega, by omega⟩, show ntab+j+1-ntab = j+1 by omega, if_pos (by omega)]
      exact Int.toNat_natCast _
    simp only [smRun, h2q3m3NtabBody, Sm.step, slEv, Function.update_apply, h0, h1, h2]
    simp only [show (0:ℕ) ≠ 3 by omega, show (2:ℕ) ≠ 3 by omega, show (1:ℕ) ≠ 3 by omega,
      show (0:ℕ) ≠ 4 by omega, show (2:ℕ) ≠ 4 by omega, show (1:ℕ) ≠ 4 by omega,
      show (3:ℕ) ≠ 4 by omega, ite_false, ite_true, if_true]
    rw [c1, c2]
    have hrec : m3T n (j+(n+3)) = m3T n j + 4*m3T n (j+1) := by
      have e1 : j+(n+3)-(n+2)-1 = j := by omega
      have e2 : j+(n+3)-(n+2) = j+1 := by omega
      rw [m3T_rec n _ (by omega), e1, e2]
    refine ⟨by simp, by simp, trivial, ?_, fun z hz => Set.mem_insert_of_mem _ (hr hz),
      fun z hz => ?_⟩
    · funext z
      by_cases hz : z = ntab+j+(n+3)
      · subst hz
        have hin : ntab ≤ ntab+j+(n+3) ∧ ntab+j+(n+3) < ntab+m3ntSize n := by
          constructor <;> (try rw [hsz]) <;> nlinarith
        simp only [Function.update_self, m3ntMem, if_pos hin,
          show ntab+j+(n+3)-ntab = j+(n+3) by omega, if_pos (show j+(n+3) ≤ j+1+(n+2) by omega), hrec]
      · rw [Function.update_of_ne hz, hm]
        simp only [m3ntMem]
        by_cases h3 : ntab ≤ z ∧ z < ntab+m3ntSize n
        · rw [if_pos h3, if_pos h3]
          by_cases h4 : z-ntab ≤ j+(n+2)
          · rw [if_pos h4, if_pos (by omega)]
          · rw [if_neg h4, if_neg (by omega)]
        · rw [if_neg h3, if_neg h3]
    · by_cases h : z = ((ntab+j+(n+3) : ℕ) : ℤ)
      · subst h; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hc hz)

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
# H2 / Q3, marg `bidx` (M3): the `N'` table procedure `NTAB`, its `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} (pz : ℕ)

theorem h2q3m3Ntab_cost (ntab n : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    m3cost m3EZ (h2q3m3NtabPre pz) h2q3m3NtabBody [] 2 h2q3m3NtabHi (n*(n+2)) (m3init [ntab, n] μ r0) ≤
      60*((n+1)*(n+2))+100 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, h2q3m3NtabBody, h2q3m3NtabPre, h2q3m3NtabHi, Finset.sum_const, m3EZ, slEv, m3init]
  nlinarith

theorem m3ntMem_get (μ : ℕ → ℤ) (ntab n j i : ℕ) (h1 : i ≤ j+(n+2)) (h2 : i < m3ntSize n) :
    m3ntMem μ ntab n j (ntab+i) = ((m3T n i : ℕ) : ℤ) := by
  simp only [m3ntMem]
  rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left, if_pos h1]

theorem m3ntFinal_get (μ : ℕ → ℤ) (ntab n r c : ℕ) (hr : r ≤ n) (hc : c < n+2) :
    m3ntFinal μ ntab n (ntab+(r*(n+2)+c)) = ((m3Nq r c : ℕ) : ℤ) := by
  have h1 : r*(n+2) ≤ n*(n+2) := Nat.mul_le_mul_right _ hr
  have h2 : m3ntSize n = (n+1)*(n+2)+1 := rfl
  have h3 : (n+1)*(n+2) = n*(n+2)+(n+2) := by ring
  rw [m3ntFinal, m3ntMem_get μ ntab n _ _ (by omega) (by omega), m3T_eq n r (by omega) c hc]

theorem h2q3m3Ntab_imeets {p B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some (h2q3m3Ntab pz))
    (hpz : P[pz]? = some h2q3m3Zero) (hd : d < lim.depth)
    (ntab n : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hsp : ntab+m3ntSize n ≤ lim.space) (hsB : lim.space ≤ B) (hw : 4*5^n ≤ B)
    (hn : ((n*(n+2) : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(ntab : ℤ),(n : ℤ)] μ r0 (60*((n+1)*(n+2))+100)
      fun ret μ' r' => ret = (ntab : ℤ) ∧ μ' = m3ntFinal μ ntab n ∧ r0 ⊆ r' ∧
        m3cells ntab (m3ntSize n) ⊆ r' := by
  have hit := m3nt_iter pz ntab n μ r0
  have hsz : m3ntSize n = (n+1)*(n+2)+1 := rfl
  have hW : (n+1)*(n+2) = n*(n+2)+(n+2) := by ring
  have hZ : (n+1)*(n+2) + 1 ≤ B := by omega
  have h5 : 1 ≤ 5^n := Nat.one_le_pow _ _ (by omega)
  refine (m3proc3_imeets (d := d) m3EZ hB (h2q3m3NtabPre pz) [] h2q3m3NtabBody 2 h2q3m3NtabHi
    (n*(n+2)) [ntab, n] μ r0 hp ?_ ?_ ?_ ?_ ?_ hn).mono (h2q3m3Ntab_cost pz ntab n μ r0) ?_
  · simp only [smOk, h2q3m3NtabPre, Sm.ok, Sm.step, m3EZ, slRok, slEv, m3init, and_true]
    have ev : List.map (slEv fun x => [ntab, n].getD x 0) [v 0,
        Expr.op Op.add (Expr.op Op.mul (Expr.op Op.add (v 1) (k 1)) (Expr.op Op.add (v 1) (k 2))) (k 1)] =
        [ntab, (n+1)*(n+2)+1] := by simp [slEv]
    rw [ev]
    simp only [List.headD_cons, List.getD_cons_succ, List.getD_cons_zero]
    have e5 : Function.update (fun x => [ntab, n].getD x 0) 5 ntab 0 = ntab := by
      simp [Function.update_apply]
    rw [e5]
    refine ⟨⟨?_, hd, Set.subset_union_left, fun r1 hr1 => ?_⟩, ⟨trivial, by omega, by omega⟩, by omega, by omega⟩
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · trivial
      · have g1 : [ntab, n].getD 1 0 = n := rfl
        simp only [slRok, slEv, g1]
        and_intros <;> first | trivial | omega
    · refine (h2q3m3Zero_imeets m3EZ (d := d + 1) hB hpz ntab ((n+1)*(n+2)+1) μ r1 (by omega) hsB (by omega)).mono
        le_rfl ?_
      rintro ret μ' r' ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, Set.union_subset (hr1.trans h3) h4⟩
  · simp [h2q3m3NtabBody, Sm.dest]
  · intro j hj
    obtain ⟨h0, h1, h2, hm, hr, hc⟩ := hit j (by omega)
    generalize smIter m3EZ h2q3m3NtabBody 2 (smRun m3EZ (h2q3m3NtabPre pz) (m3init [ntab, n] μ r0)) j = s at h0 h1 h2 hm hr hc ⊢
    simp only [h2q3m3NtabHi, slRok, slEv, h1]
    refine ⟨⟨trivial, ⟨trivial, by omega, by omega⟩, by nlinarith⟩, trivial⟩
  · intro j hj
    obtain ⟨h0, h1, h2, hm, hr, hc⟩ := hit j (by omega)
    generalize smIter m3EZ h2q3m3NtabBody 2 (smRun m3EZ (h2q3m3NtabPre pz) (m3init [ntab, n] μ r0)) j = s at h0 h1 h2 hm hr hc ⊢
    have g1 : s.μ (ntab+j) = ((m3T n j : ℕ) : ℤ) := by
      rw [hm]; exact m3ntMem_get μ ntab n j j (by omega) (by omega)
    have g2 : s.μ (ntab+j+1) = ((m3T n (j+1) : ℕ) : ℤ) := by
      rw [hm]; exact m3ntMem_get μ ntab n j (j+1) (by omega) (by omega)
    have t1 := m3T_le n j (by omega)
    have t2 := m3T_le n (j+1) (by omega)
    have t3 := m3T_le n (j+(n+3)) (by omega)
    have hrec : m3T n (j+(n+3)) = m3T n j + 4*m3T n (j+1) := by
      have e1 : j+(n+3)-(n+2)-1 = j := by omega
      have e2 : j+(n+3)-(n+2) = j+1 := by omega
      rw [m3T_rec n _ (by omega), e1, e2]
    simp only [smOk, h2q3m3NtabBody, Sm.ok, Sm.step, slRok, slEv, h0, h1, h2, and_true, Function.update_apply,
      g1, g2, Int.toNat_natCast]
    simp only [show (0:ℕ) ≠ 3 by omega, show (2:ℕ) ≠ 3 by omega, show (1:ℕ) ≠ 3 by omega,
      show (0:ℕ) ≠ 4 by omega, show (2:ℕ) ≠ 4 by omega, show (1:ℕ) ≠ 4 by omega,
      show (3:ℕ) ≠ 4 by omega, ite_false, ite_true, if_true]
    simp only [g2, Int.toNat_natCast]
    have h5' : 5^n ≤ 4*5^n := by omega
    and_intros <;> try first | trivial | omega | positivity
    · exact hc ⟨by push_cast; omega, by rw [hsz]; push_cast; nlinarith⟩
    · exact hc ⟨by push_cast; omega, by rw [hsz]; push_cast; nlinarith⟩
  · trivial
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, -, -, hm, hr, hc⟩ := hit (n*(n+2)) le_rfl
    simp only [m3fin, smRun] at h1 h2 h3
    exact ⟨by rw [h1, h0], by rw [h2, hm]; rfl, hr.trans h3, hc.trans h3⟩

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
# H2 / Q3, marg `bidx` (M3): `PA`, the units loop building the tables (definitions)

Inline in MAIN. Registers: `6` = allpos, `20` = `u`, `21` = `wsf`, `22` = loop var, `23` = n, `24` = L,
`25..27` call results (`27` = m), `28` = Din, `29` = loaded cell.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def m3metaE : Expr := (v 21 +' ((v 23 +' k 2) *' (v 23 +' k 2))) +' (v 23 +' k 1)

def h2q3m3PaBody (pn pw pr : ℕ) : List Sm :=
  [.ld 23 (v 20), .ld 24 (v 20 +' k 2),
   .call pn [v 21, v 23] 25,
   .call pw [v 21 +' ((v 23 +' k 2) *' (v 23 +' k 2)), v 23] 26,
   .call pr [v 20] 27,
   .ld 29 (v 21 +' ((v 23 *' (v 23 +' k 2)) +' (v 27 +' k 1))),
   .set 28 (k 0), .cset (.lt (v 27) (v 23 +' k 1)) 28 (v 29),
   .st m3metaE (v 27), .st (m3metaE +' k 1) (v 28),
   .cset (.lt (v 28) (k 1)) 6 (k 0),
   .set 20 (v 20 +' (k 14 +' (k 3 *' v 24))),
   .set 21 (v 21 +' (((v 23 +' k 2) *' (v 23 +' k 2)) +' ((k 4 *' ((v 23 +' v 24) +' k 4)) +' k 16)))]

def h2q3m3PaPre : List Sm := [.set 6 (k 1), .set 20 (v 0), .set 21 (v 5)]

/-- The memory sum of the context's `ρ`. -/
def m3rhoSum (μ : ℕ → ℤ) (u : ℕ) : ℕ := ∑ d ∈ Finset.range ((μ (u+2)).toNat+1), (μ (u+11+d)).toNat

/-- The calls of PA (`Lc` = the common `L`, for the cost). -/
def m3EPa (pn pw pr Lc : ℕ) : SmEnv where
  O := fun p args μ => if p = pr then m3rhoVal (μ (args.getD 0 0)).toNat (μ (args.getD 0 0+1)).toNat
      (m3rhoSum μ (args.getD 0 0)) else args.getD 0 0
  Mf := fun p args μ => if p = pn then m3ntFinal μ (args.getD 0 0) (args.getD 1 0)
    else if p = pw then m3powMem μ (args.getD 0 0) (args.getD 1 0) else μ
  Rf := fun p args r => if p = pn then r ∪ m3cells (args.getD 0 0) (m3ntSize (args.getD 1 0))
    else if p = pw then r ∪ m3cells (args.getD 0 0) (args.getD 1 0+1) else r
  Tc := fun p args => if p = pn then 60*((args.getD 1 0+1)*(args.getD 1 0+2))+100
    else if p = pw then 22*(args.getD 1 0)+9 else 40*(Lc+1)+70

/-- One unit's tables, meta cells. -/
def m3unitMem (μ : ℕ → ℤ) (ntab n m D : ℕ) : ℕ → ℤ :=
  Function.update (Function.update (m3powMem (m3ntFinal μ ntab n) (ntab+(n+2)*(n+2)) n)
    (ntab+(n+2)*(n+2)+(n+1)) ((m : ℕ) : ℤ)) (ntab+(n+2)*(n+2)+(n+1)+1) ((D : ℕ) : ℤ)

/-- Per unit values from the initial memory. -/
structure PaP where
  μ0 : ℕ → ℤ
  us : ℕ
  ws : ℕ
  L : ℕ

def PaP.nf (R : PaP) (f : ℕ) : ℕ := (R.μ0 (R.us+f*m3ctxW R.L)).toNat
def PaP.hf (R : PaP) (f : ℕ) : ℕ := (R.μ0 (R.us+f*m3ctxW R.L+1)).toNat
def PaP.mf (R : PaP) (f : ℕ) : ℕ := m3rhoVal (R.nf f) (R.hf f) (m3rhoSum R.μ0 (R.us+f*m3ctxW R.L))
def PaP.Df (R : PaP) (f : ℕ) : ℕ := if R.mf f ≤ R.nf f then m3Nq (R.nf f) (R.mf f+1) else 0
def PaP.mem (R : PaP) : ℕ → (ℕ → ℤ)
  | 0 => R.μ0
  | j+1 => m3unitMem (R.mem j) (m3wsOf R.nf R.L R.ws j) (R.nf j) (R.mf j) (R.Df j)

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bidx` (M3): `PA`, the memory after `j` units
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem m3sq (n : ℕ) : (n+1)*(n+2) = n*(n+2)+(n+2) := by ring

theorem m3unit_out (μ : ℕ → ℤ) (ntab n m D L z : ℕ) (h : z < ntab ∨ ntab+m3scr n L ≤ z) :
    m3unitMem μ ntab n m D z = μ z := by
  have hs : m3scr n L = (n+2)*(n+2)+(4*(n+L+4)+16) := by unfold m3scr; ring
  have := m3sq n
  have h4 : (n+2)*(n+2) = n*(n+2)+2*(n+2) := by ring
  simp only [m3unitMem]
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  simp only [m3powMem, m3ntFinal, m3ntMem, m3ntSize]
  have hP : ¬ (ntab+(n+2)*(n+2) ≤ z ∧ z ≤ ntab+(n+2)*(n+2)+n) := by omega
  have hA : ¬ (ntab ≤ z ∧ z < ntab+((n+1)*(n+2)+1)) := by omega
  simp only [hP, hA, if_false]

theorem m3unit_tab (μ : ℕ → ℤ) (ntab n m D r c : ℕ) (hr : r ≤ n) (hc : c < n+2) :
    m3unitMem μ ntab n m D (ntab+(r*(n+2)+c)) = ((m3Nq r c : ℕ) : ℤ) := by
  have h1 : r*(n+2) ≤ n*(n+2) := Nat.mul_le_mul_right _ hr
  have := m3sq n
  have h3 : (n+1)*(n+2) = n*(n+2)+(n+2) := by ring
  have h4 : (n+2)*(n+2) = n*(n+2)+2*(n+2) := by ring
  simp only [m3unitMem]
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  simp only [m3powMem]
  rw [if_neg (by omega)]
  exact m3ntFinal_get μ ntab n r c hr hc

theorem m3unit_pow (μ : ℕ → ℤ) (ntab n m D j : ℕ) (hj : j ≤ n) :
    m3unitMem μ ntab n m D (ntab+(n+2)*(n+2)+j) = ((5^j : ℕ) : ℤ) := by
  simp only [m3unitMem]
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  simp only [m3powMem]
  rw [if_pos (by omega)]
  simp

theorem m3unit_m (μ : ℕ → ℤ) (ntab n m D : ℕ) :
    m3unitMem μ ntab n m D (ntab+(n+2)*(n+2)+(n+1)) = ((m : ℕ) : ℤ) := by
  simp only [m3unitMem]
  rw [Function.update_of_ne (by omega), Function.update_self]

theorem m3unit_D (μ : ℕ → ℤ) (ntab n m D : ℕ) :
    m3unitMem μ ntab n m D (ntab+(n+2)*(n+2)+(n+1)+1) = ((D : ℕ) : ℤ) := by
  simp only [m3unitMem, Function.update_self]

theorem m3wsOf_mono (nf : ℕ → ℕ) (L ws : ℕ) {i j : ℕ} (h : i ≤ j) : m3wsOf nf L ws i ≤ m3wsOf nf L ws j := by
  unfold m3wsOf
  exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_mono h)) _

theorem PaP.mem_out (R : PaP) : ∀ j z, (z < R.ws ∨ m3wsOf R.nf R.L R.ws j ≤ z) → R.mem j z = R.μ0 z
  | 0, z, h => rfl
  | j+1, z, h => by
    simp only [PaP.mem]
    have := m3wsOf_succ R.nf R.L R.ws j
    have := m3wsOf_ge R.nf R.L R.ws j
    rw [m3unit_out _ _ _ _ _ R.L z (by omega)]
    exact PaP.mem_out R j z (by omega)

theorem PaP.mem_stable (R : PaP) (f : ℕ) : ∀ j, f+1 ≤ j → ∀ z, m3wsOf R.nf R.L R.ws f ≤ z →
    z < m3wsOf R.nf R.L R.ws (f+1) → R.mem j z = R.mem (f+1) z := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intros; rfl
  | succ j hj ih =>
    intro z h1 h2
    have := m3wsOf_mono R.nf R.L R.ws hj
    simp only [PaP.mem]
    rw [m3unit_out _ _ _ _ _ R.L z (by omega)]
    exact ih z h1 h2

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bidx` (M3): `PA`, invariant and the per-unit values
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Hypotheses on the contexts of the first `N` units. -/
structure M3PaCtx (R : PaP) (r0 : Set ℤ) (N : ℕ) : Prop where
  nn_n : ∀ f < N, 0 ≤ R.μ0 (R.us+f*m3ctxW R.L)
  nn_h : ∀ f < N, 0 ≤ R.μ0 (R.us+f*m3ctxW R.L+1)
  L_ : ∀ f < N, R.μ0 (R.us+f*m3ctxW R.L+2) = R.L
  nn_ρ : ∀ f < N, ∀ d ≤ R.L, 0 ≤ R.μ0 (R.us+f*m3ctxW R.L+11+d)
  live : ∀ f < N, ∀ z : ℕ, R.us+f*m3ctxW R.L ≤ z → z < R.us+f*m3ctxW R.L+11+(R.L+1) → (z : ℤ) ∈ r0
  hn : ∀ f < N, R.hf f ≤ R.nf f
  ρn : ∀ f < N, ∀ d ≤ R.L, (R.μ0 (R.us+f*m3ctxW R.L+11+d)).toNat ≤ R.nf f
  dus : 0 < N → R.us+N*m3ctxW R.L ≤ R.ws

/-- Liveness of unit `f`'s tables and meta cells. -/
def m3paLive (R : PaP) (f : ℕ) (r : Set ℤ) : Prop :=
  m3cells (m3wsOf R.nf R.L R.ws f) (m3ntSize (R.nf f)) ⊆ r ∧
  m3cells (m3wsOf R.nf R.L R.ws f+(R.nf f+2)*(R.nf f+2)) (R.nf f+1) ⊆ r ∧
  ((m3wsOf R.nf R.L R.ws f+(R.nf f+2)*(R.nf f+2)+(R.nf f+1) : ℕ) : ℤ) ∈ r ∧
  ((m3wsOf R.nf R.L R.ws f+(R.nf f+2)*(R.nf f+2)+(R.nf f+1)+1 : ℕ) : ℤ) ∈ r

theorem m3paLive.mono {R : PaP} {f : ℕ} {r r' : Set ℤ} (h : m3paLive R f r) (hr : r ⊆ r') : m3paLive R f r' :=
  ⟨h.1.trans hr, h.2.1.trans hr, hr h.2.2.1, hr h.2.2.2⟩

def M3PaInv (R : PaP) (r0 : Set ℤ) (F bw T cnt j : ℕ) (s : SlSt) : Prop :=
  s.ρ 0 = R.us ∧ s.ρ 1 = F ∧ s.ρ 2 = bw ∧ s.ρ 3 = T ∧ s.ρ 4 = cnt ∧ s.ρ 5 = R.ws ∧
    s.ρ 6 = (if ∀ f < j, 1 ≤ R.Df f then 1 else 0) ∧ s.ρ 20 = R.us+j*m3ctxW R.L ∧
    s.ρ 21 = m3wsOf R.nf R.L R.ws j ∧ s.ρ 22 = j ∧ s.μ = R.mem j ∧ r0 ⊆ s.r ∧ (∀ f < j, m3paLive R f s.r)

section

variable {R : PaP} {r0 : Set ℤ} {N : ℕ}

theorem PaP.mem_ctx (hc : M3PaCtx R r0 N) (j : ℕ) (hj : j < N) (z : ℕ)
    (h : z < R.us+j*m3ctxW R.L+m3ctxW R.L) : R.mem j z = R.μ0 z := by
  have := hc.dus (by omega); have : (j+1)*m3ctxW R.L ≤ N*m3ctxW R.L := Nat.mul_le_mul_right _ hj
  have : (j+1)*m3ctxW R.L = j*m3ctxW R.L+m3ctxW R.L := by ring
  exact R.mem_out j z (Or.inl (by omega))

/-- Memory after the two table calls. -/
def m3pa2 (M : ℕ → ℤ) (ntab n : ℕ) : ℕ → ℤ := m3powMem (m3ntFinal M ntab n) (ntab+(n+2)*(n+2)) n

theorem m3pa2_out (M : ℕ → ℤ) (ntab n z : ℕ) (h : z < ntab) : m3pa2 M ntab n z = M z := by
  have := m3sq n
  simp only [m3pa2, m3powMem, m3ntFinal, m3ntMem, m3ntSize]
  have hP : ¬ (ntab+(n+2)*(n+2) ≤ z ∧ z ≤ ntab+(n+2)*(n+2)+n) := by omega
  have hA : ¬ (ntab ≤ z ∧ z < ntab+((n+1)*(n+2)+1)) := by omega
  simp only [hP, hA, if_false]

theorem m3unit_eq (M : ℕ → ℤ) (ntab n m D : ℕ) :
    m3unitMem M ntab n m D = Function.update (Function.update (m3pa2 M ntab n)
      (ntab+(n+2)*(n+2)+(n+1)) ((m : ℕ) : ℤ)) (ntab+(n+2)*(n+2)+(n+1)+1) ((D : ℕ) : ℤ) := rfl

theorem m3pa2_tab (M : ℕ → ℤ) (ntab n r c : ℕ) (hr : r ≤ n) (hc : c < n+2) :
    m3pa2 M ntab n (ntab+(r*(n+2)+c)) = ((m3Nq r c : ℕ) : ℤ) := by
  have h1 : r*(n+2) ≤ n*(n+2) := Nat.mul_le_mul_right _ hr
  have := m3sq n
  have h4 : (n+2)*(n+2) = n*(n+2)+2*(n+2) := by ring
  simp only [m3pa2, m3powMem]
  rw [if_neg (by omega)]
  exact m3ntFinal_get M ntab n r c hr hc

theorem m3pa2_last (M : ℕ → ℤ) (ntab n : ℕ) :
    m3pa2 M ntab n (ntab+(n*(n+2)+(n+2))) = ((m3T n ((n+1)*(n+2)) : ℕ) : ℤ) := by
  have := m3sq n
  have h4 : (n+2)*(n+2) = n*(n+2)+2*(n+2) := by ring
  simp only [m3pa2, m3powMem]
  rw [if_neg (by omega)]
  have := m3ntMem_get M ntab n (n*(n+2)) ((n+1)*(n+2)) (by omega) (by unfold m3ntSize; omega)
  simpa [m3ntFinal, show n*(n+2)+(n+2) = (n+1)*(n+2) by ring] using this

theorem m3pa_hz (hc : M3PaCtx R r0 N) (j : ℕ) (hj : j < N) :
    ∀ z < R.ws, m3pa2 (R.mem j) (m3wsOf R.nf R.L R.ws j) (R.nf j) z = R.μ0 z := by
  intro z hz
  rw [m3pa2_out _ _ _ _ (by have := m3wsOf_ge R.nf R.L R.ws j; omega), R.mem_out j z (Or.inl hz)]

theorem m3pa_rho_val (hc : M3PaCtx R r0 N) (j : ℕ) (hj : j < N) :
    let μ2 := m3pa2 (R.mem j) (m3wsOf R.nf R.L R.ws j) (R.nf j)
    m3rhoVal (μ2 (R.us+j*m3ctxW R.L)).toNat (μ2 (R.us+j*m3ctxW R.L+1)).toNat
      (m3rhoSum μ2 (R.us+j*m3ctxW R.L)) = R.mf j := by
  intro μ2
  have hz := m3pa_hz hc j hj
  have hd := hc.dus (by omega)
  have : (j+1)*m3ctxW R.L ≤ N*m3ctxW R.L := Nat.mul_le_mul_right _ hj
  have : (j+1)*m3ctxW R.L = j*m3ctxW R.L+m3ctxW R.L := by ring
  have hW : m3ctxW R.L = 14+3*R.L := rfl
  have hL := hc.L_ j hj
  have e0 : (μ2 (R.us+j*m3ctxW R.L)).toNat = R.nf j := by
    show (m3pa2 _ _ _ _).toNat = _; rw [hz _ (by omega)]; rfl
  have e1 : (μ2 (R.us+j*m3ctxW R.L+1)).toNat = R.hf j := by
    show (m3pa2 _ _ _ _).toNat = _; rw [hz _ (by omega)]; rfl
  have e2 : (μ2 (R.us+j*m3ctxW R.L+2)).toNat = R.L := by
    show (m3pa2 _ _ _ _).toNat = _; rw [hz _ (by omega), hL]; simp
  have e3 : m3rhoSum μ2 (R.us+j*m3ctxW R.L) = m3rhoSum R.μ0 (R.us+j*m3ctxW R.L) := by
    unfold m3rhoSum
    rw [e2]
    have : (R.μ0 (R.us+j*m3ctxW R.L+2)).toNat = R.L := by rw [hL]; simp
    rw [this]
    refine Finset.sum_congr rfl fun d hd' => ?_
    show (m3pa2 _ _ _ _).toNat = _
    rw [hz _ (by simp at hd'; omega)]
  rw [e0, e1, e3]; rfl

theorem m3pa_din_val (hc : M3PaCtx R r0 N) (j : ℕ) (hj : j < N) :
    (if R.mf j < R.nf j+1 then (m3pa2 (R.mem j) (m3wsOf R.nf R.L R.ws j) (R.nf j)
      (m3wsOf R.nf R.L R.ws j+(R.nf j*(R.nf j+2)+(R.mf j+1)))).toNat else 0) = R.Df j := by
  unfold PaP.Df
  by_cases h : R.mf j ≤ R.nf j
  · rw [if_pos (by omega), if_pos h, m3pa2_tab _ _ _ _ _ (le_refl _) (by omega), Int.toNat_natCast]
  · rw [if_neg (by omega), if_neg h]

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
# H2 / Q3, marg `bidx` (M3): `PA`, one unit's step
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section


variable {R : PaP} {r0 : Set ℤ} {N : ℕ} (pn pw pr Lc : ℕ)

theorem m3pa_step (hnw : pw ≠ pn) (hrn : pr ≠ pn) (hrw : pr ≠ pw) (hc : M3PaCtx R r0 N) {F bw T cnt : ℕ}
    (j : ℕ) (hj : j < N) (s : SlSt) (hs : M3PaInv R r0 F bw T cnt j s) :
    M3PaInv R r0 F bw T cnt (j+1)
      { smRun (m3EPa pn pw pr Lc) (h2q3m3PaBody pn pw pr) s with
        ρ := Function.update (smRun (m3EPa pn pw pr Lc) (h2q3m3PaBody pn pw pr) s).ρ 22 (j+1) } := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h20, h21, h22, hm, hr, hlv⟩ := hs
  have hn : R.mem j (R.us+j*m3ctxW R.L) = ((R.nf j : ℕ) : ℤ) := by
    rw [R.mem_ctx hc j hj _ (by unfold m3ctxW; omega)]
    exact (Int.toNat_of_nonneg (hc.nn_n j hj)).symm
  have hL : R.mem j (R.us+j*m3ctxW R.L+2) = ((R.L : ℕ) : ℤ) := by
    rw [R.mem_ctx hc j hj _ (by unfold m3ctxW; omega)]; exact hc.L_ j hj
  have hrho := m3pa_rho_val hc j hj
  simp only [m3pa2] at hrho
  have hdin := m3pa_din_val hc j hj
  simp only [m3pa2] at hdin
  have e1 : R.us+j*m3ctxW R.L+(14+3*R.L) = R.us+(j+1)*m3ctxW R.L := by unfold m3ctxW; ring
  have e2 : m3wsOf R.nf R.L R.ws j+((R.nf j+2)*(R.nf j+2)+(4*(R.nf j+R.L+4)+16)) = m3wsOf R.nf R.L R.ws (j+1) := by
    rw [m3wsOf_succ]; unfold m3scr; ring
  simp only [h2q3m3PaBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', Sm.step_call', Sm.step_st', m3EPa,
    slEv, m3metaE, Cn.b, List.map, Function.update_apply, h0, h1, h2, h3, h4, h5, h6, h20, h21, h22, hm, hn, hL,
    Int.toNat_natCast, hnw, hrn, hrw, Ne.symm hnw, Ne.symm hrn, Ne.symm hrw]
  simp only [Nat.reduceEqDiff, reduceIte, List.getD_cons_succ, List.getD_cons_zero, ite_true, ite_false, hn, hL,
    Int.toNat_natCast, hrho, hdin, decide_eq_true_eq]
  refine ⟨by simp [h0], by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5], ?_, ?_, ?_, by simp, ?_, ?_, ?_⟩
  · simp only [Function.update_self, Function.update_apply, Nat.reduceEqDiff, reduceIte]
    have := Nat.forall_lt_succ_right (p := fun f => 1 ≤ R.Df f) (n := j)
    simp only [this]
    split_ifs <;> simp_all
  · simp [e1]
  · simp [e2]
  · simp only [PaP.mem, m3unit_eq, m3pa2]
  · intro z hz
    have := hr hz
    simp only [Set.mem_insert_iff, Set.mem_union]
    tauto
  · intro f hf
    rcases Nat.lt_succ_iff_lt_or_eq.mp hf with hf | rfl
    · refine (hlv f hf).mono ?_
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_union]
      tauto
    · refine ⟨fun z hz => ?_, fun z hz => ?_, ?_, ?_⟩ <;>
        simp only [Set.mem_insert_iff, Set.mem_union] <;> tauto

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
# H2 / Q3, marg `bidx` (M3): `PA`, the side conditions of one unit
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Numeric hypotheses of the units loop. -/
structure M3PaNum (R : PaP) (B N space : ℕ) : Prop where
  hspace : m3wsOf R.nf R.L R.ws N ≤ space
  hsB : space ≤ B
  h100 : 100 ≤ B
  hw : ∀ f < N, 5^(R.nf f+1) ≤ B

theorem m3_two_n (n : ℕ) : 2*n+1 ≤ 5^(n+1) := by
  have h : n < 5^n := Nat.lt_pow_self (by omega)
  rw [pow_succ]; omega

section

variable {lim : Limits} {P : Program} {d B : ℕ} {R : PaP} {r0 : Set ℤ} {N : ℕ} (pn pw pr pz Lc : ℕ)

set_option maxHeartbeats 1600000 in
theorem m3pa_bodyok (hB : (B : ℤ) ≤ lim.word) (hnw : pw ≠ pn) (hrn : pr ≠ pn) (hrw : pr ≠ pw)
    (hc : M3PaCtx R r0 N) (hn : M3PaNum R B N lim.space) (hd1 : d+1 < lim.depth) (hd : d < lim.depth)
    (hpn : P[pn]? = some (h2q3m3Ntab pz)) (hpz : P[pz]? = some h2q3m3Zero) (hpw : P[pw]? = some h2q3m3Pow)
    (hpr : P[pr]? = some h2q3m3Rho) (hLc : Lc = R.L) {F bw T cnt : ℕ}
    (j : ℕ) (hj : j < N) (s : SlSt) (hs : M3PaInv R r0 F bw T cnt j s) :
    smOk (m3EPa pn pw pr Lc) lim P d B (h2q3m3PaBody pn pw pr) s := by
  subst hLc
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h20, h21, h22, hm, hr, hlv⟩ := hs
  have hW : R.us+j*m3ctxW R.L+m3ctxW R.L ≤ R.ws := by
    have := hc.dus (by omega); have : (j+1)*m3ctxW R.L ≤ N*m3ctxW R.L := Nat.mul_le_mul_right _ hj
    have : (j+1)*m3ctxW R.L = j*m3ctxW R.L+m3ctxW R.L := by ring
    omega
  have hWd : m3ctxW R.L = 14+3*R.L := rfl
  have hw5 := m3wsOf_ge R.nf R.L R.ws j
  have hws1 := m3wsOf_succ R.nf R.L R.ws j
  have hwN : m3wsOf R.nf R.L R.ws (j+1) ≤ m3wsOf R.nf R.L R.ws N := m3wsOf_mono R.nf R.L R.ws hj
  have hscr : m3scr (R.nf j) R.L = (R.nf j+2)*(R.nf j+2)+(4*(R.nf j+R.L+4)+16) := by unfold m3scr; ring
  have hq := m3sq (R.nf j)
  have hq4 : (R.nf j+2)*(R.nf j+2) = R.nf j*(R.nf j+2)+2*(R.nf j+2) := by ring
  have hspc := hn.hspace
  have hsB := hn.hsB
  have h100 := hn.h100
  have hnB := hn.hw j hj
  have hpow := m3_two_n (R.nf j)
  have hn' : R.mem j (R.us+j*m3ctxW R.L) = ((R.nf j : ℕ) : ℤ) := by
    rw [R.mem_ctx hc j hj _ (by omega)]
    exact (Int.toNat_of_nonneg (hc.nn_n j hj)).symm
  have hL : R.mem j (R.us+j*m3ctxW R.L+2) = ((R.L : ℕ) : ℤ) := by
    rw [R.mem_ctx hc j hj _ (by omega)]; exact hc.L_ j hj
  have hrho := m3pa_rho_val hc j hj
  simp only [m3pa2] at hrho
  have hdin := m3pa_din_val hc j hj
  simp only [m3pa2] at hdin
  have hlast := m3pa2_last (R.mem j) (m3wsOf R.nf R.L R.ws j) (R.nf j)
  simp only [m3pa2] at hlast
  simp only [h2q3m3PaBody, smOk, Sm.ok, Sm.step_set', Sm.step_ld', Sm.step_cset', Sm.step_call', Sm.step_st', m3EPa,
    slRok, slEv, m3metaE, Cn.ok, Cn.b, List.map, Function.update_apply, h0, h1, h2, h3, h4, h5, h6, h20, h21,
    h22, hm, hn', hL, Int.toNat_natCast, hnw, hrn, hrw, Ne.symm hnw, Ne.symm hrn, Ne.symm hrw]
  simp only [Nat.reduceEqDiff, reduceIte, List.getD_cons_succ, List.getD_cons_zero, ite_true, ite_false, hn', hL,
    Int.toNat_natCast, hrho, hdin, decide_eq_true_eq]
  have hmf : R.mf j ≤ R.nf j+1 := by
    unfold PaP.mf m3rhoVal; have := hc.hn j hj; unfold PaP.nf PaP.hf at *; split_ifs <;> omega
  have lu := fun z (h1 : R.us+j*m3ctxW R.L ≤ z) (h2 : z < R.us+j*m3ctxW R.L+11+(R.L+1)) => hr (hc.live j hj z h1 h2)
  have lu0 := lu (R.us+j*m3ctxW R.L) le_rfl (by omega)
  have lu2 := lu (R.us+j*m3ctxW R.L+2) (by omega) (by omega)
  have hnn : 0 ≤ m3powMem (m3ntFinal (R.mem j) (m3wsOf R.nf R.L R.ws j) (R.nf j))
      (m3wsOf R.nf R.L R.ws j+(R.nf j+2)*(R.nf j+2)) (R.nf j)
      (m3wsOf R.nf R.L R.ws j+(R.nf j*(R.nf j+2)+(R.mf j+1))) := by
    by_cases hmn : R.mf j ≤ R.nf j
    · have := m3pa2_tab (R.mem j) (m3wsOf R.nf R.L R.ws j) (R.nf j) (R.nf j) (R.mf j+1) le_rfl (by omega)
      simp only [m3pa2] at this; rw [this]; positivity
    · rw [show R.mf j+1 = R.nf j+2 by omega]; rw [hlast]; positivity
  have hmem : ∀ z, m3wsOf R.nf R.L R.ws j ≤ z → z < m3wsOf R.nf R.L R.ws j+m3ntSize (R.nf j) →
      ((z : ℕ) : ℤ) ∈ s.r ∪ m3cells (m3wsOf R.nf R.L R.ws j) (m3ntSize (R.nf j)) ∪
        m3cells (m3wsOf R.nf R.L R.ws j+(R.nf j+2)*(R.nf j+2)) (R.nf j+1) := by
    intro z h1 h2
    left; right; simp only [m3cells, Set.mem_ofPred_eq]; push_cast; omega
  have hsz : m3ntSize (R.nf j) = (R.nf j+1)*(R.nf j+2)+1 := rfl
  have hr1' : ∀ r1 : Set ℤ, s.r ∪ m3cells (m3wsOf R.nf R.L R.ws j) (m3ntSize (R.nf j)) ∪
      m3cells (m3wsOf R.nf R.L R.ws j+(R.nf j+2)*(R.nf j+2)) (R.nf j+1) ⊆ r1 → r0 ⊆ r1 := fun r1 h =>
    hr.trans ((Set.subset_union_left.trans Set.subset_union_left).trans h)
  have hL0 : (R.μ0 (R.us+j*m3ctxW R.L+2)).toNat = R.L := by rw [hc.L_ j hj]; simp
  have hmfeq : m3rhoVal (R.nf j) (R.hf j) (∑ d ∈ Finset.range (R.L+1), (R.μ0 (R.us+j*m3ctxW R.L+11+d)).toNat) =
      R.mf j := by
    unfold PaP.mf m3rhoSum; rw [hL0]
  have hz' : ∀ z < R.ws, m3powMem (m3ntFinal (R.mem j) (m3wsOf R.nf R.L R.ws j) (R.nf j))
      (m3wsOf R.nf R.L R.ws j+(R.nf j+2)*(R.nf j+2)) (R.nf j) z = R.μ0 z := m3pa_hz hc j hj
  have hhn := hc.hn j hj
  have hp5 : 5^(R.nf j+1) = 5*5^(R.nf j) := by ring
  and_intros
  all_goals first | trivial | omega | exact hd | exact Set.Subset.rfl | exact hr lu0 | exact hr lu2 | exact lu0 | exact lu2 | exact hnn | (simp only [Int.natCast_nonneg]) | skip
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> trivial
  · exact Set.subset_union_left
  · intro r1 hr1
    refine (h2q3m3Ntab_imeets (P := P) (lim := lim) (d := d+1) pz hB hpn hpz hd1 (m3wsOf R.nf R.L R.ws j) (R.nf j)
      (R.mem j) r1 (by omega) hsB (by omega) (le_trans (by exact_mod_cast (by omega : R.nf j*(R.nf j+2) ≤ B)) hB)).mono le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, Set.union_subset (hr1.trans h3) h4⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp only [slRok, slEv, Function.update_apply, Nat.reduceEqDiff, reduceIte] <;>
      and_intros <;> first | trivial | omega
  · exact Set.subset_union_left
  · intro r1 hr1
    refine (h2q3m3Pow_imeets (m3EPa pn pw pr R.L) (P := P) (lim := lim) (d := d+1) hB hpw
      (m3wsOf R.nf R.L R.ws j+(R.nf j+2)*(R.nf j+2)) (R.nf j) _ r1 (by omega) (by omega) hsB (by omega)
      (le_trans (by exact_mod_cast (by omega : R.nf j ≤ B)) hB)).mono le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, Set.union_subset (hr1.trans h3) h4⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl; trivial
  · intro r1 hr1
    have hc' : M3RhoCtx (m3powMem (m3ntFinal (R.mem j) (m3wsOf R.nf R.L R.ws j) (R.nf j))
        (m3wsOf R.nf R.L R.ws j+(R.nf j+2)*(R.nf j+2)) (R.nf j)) r1 (R.us+j*m3ctxW R.L) (R.nf j) (R.hf j) R.L
        (fun d => (R.μ0 (R.us+j*m3ctxW R.L+11+d)).toNat) :=
      ⟨by rw [hz' _ (by omega)]; exact (Int.toNat_of_nonneg (hc.nn_n j hj)).symm,
       by rw [hz' _ (by omega)]; exact (Int.toNat_of_nonneg (hc.nn_h j hj)).symm,
       by rw [hz' _ (by omega)]; exact hc.L_ j hj,
       fun d hd' => by rw [hz' _ (by omega)]; exact (Int.toNat_of_nonneg (hc.nn_ρ j hj d hd')).symm,
       fun z h1 h2 => hr1' r1 hr1 (hc.live j hj z h1 (by omega))⟩
    refine (h2q3m3Rho_imeets (m3EPa pn pw pr R.L) (P := P) (lim := lim) (d := d+1) hB hpr hc' (by omega) hsB
      (by omega) (by omega) (fun d hd' => hc.ρn j hj d hd') (by omega)
      (le_trans (by exact_mod_cast (by omega : R.L+1 ≤ B)) hB)).mono le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨by rw [h1, hmfeq], h2, hr1.trans h3⟩
  · exact hmem _ (by omega) (by omega)
  · intro _; trivial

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
# H2 / Q3, marg `bidx` (M3): `PA`, the loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ} {R : PaP} {r0 : Set ℤ} {N : ℕ} (pn pw pr pz Lc : ℕ)

theorem m3pa_iter (hnw : pw ≠ pn) (hrn : pr ≠ pn) (hrw : pr ≠ pw) (hc : M3PaCtx R r0 N) {F bw T cnt : ℕ}
    (hN : N ≤ N) (s0 : SlSt) (h0 : s0.ρ 0 = R.us) (h1 : s0.ρ 1 = F) (h2 : s0.ρ 2 = bw) (h3 : s0.ρ 3 = T)
    (h4 : s0.ρ 4 = cnt) (h5 : s0.ρ 5 = R.ws) (hm : s0.μ = R.μ0) (hr : r0 ⊆ s0.r) :
    ∀ j ≤ N, M3PaInv R r0 F bw T cnt j
      (smIter (m3EPa pn pw pr Lc) (h2q3m3PaBody pn pw pr) 22 (smRun (m3EPa pn pw pr Lc) h2q3m3PaPre s0) j) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter, smRun, M3PaInv, h2q3m3PaPre, Sm.step_set', slEv, Function.update_apply]
    refine ⟨by simp [h0], by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5], by simp,
      by simp [h0], by simp [h5, m3wsOf], by simp, by simpa [PaP.mem] using hm, hr, fun f hf => absurd hf (by omega)⟩
  | succ j ih =>
    intro hj
    exact m3pa_step pn pw pr Lc hnw hrn hrw hc j (by omega) _ (ih (by omega))

theorem m3pa_for_iends (hB : (B : ℤ) ≤ lim.word) (hnw : pw ≠ pn) (hrn : pr ≠ pn) (hrw : pr ≠ pw)
    (hc : M3PaCtx R r0 N) (hn : M3PaNum R B N lim.space) (hd1 : d+1 < lim.depth) (hd : d < lim.depth)
    (hpn : P[pn]? = some (h2q3m3Ntab pz)) (hpz : P[pz]? = some h2q3m3Zero) (hpw : P[pw]? = some h2q3m3Pow)
    (hpr : P[pr]? = some h2q3m3Rho) (hLc : Lc = R.L) {bw T cnt : ℕ}
    (s0 : SlSt) (h0 : s0.ρ 0 = R.us) (h1 : s0.ρ 1 = N) (h2 : s0.ρ 2 = bw) (h3 : s0.ρ 3 = T)
    (h4 : s0.ρ 4 = cnt) (h5 : s0.ρ 5 = R.ws) (hm : s0.μ = R.μ0) (hr : r0 ⊆ s0.r) (r1 : Set ℤ)
    (hr1 : (smRun (m3EPa pn pw pr Lc) h2q3m3PaPre s0).r ⊆ r1) (hNB : N ≤ B) :
    IEnds lim P d (Stmt.for 22 (v 1) (smStmt (h2q3m3PaBody pn pw pr)))
      (smRun (m3EPa pn pw pr Lc) h2q3m3PaPre s0).σ r1
      (∑ j ∈ Finset.range N, ((v 1).cost+smCost (m3EPa pn pw pr Lc) (h2q3m3PaBody pn pw pr)
          (smIter (m3EPa pn pw pr Lc) (h2q3m3PaBody pn pw pr) 22 (smRun (m3EPa pn pw pr Lc) h2q3m3PaPre s0) j)+7)+
        (v 1).cost+5)
      fun σ' r' => σ' = (smIter (m3EPa pn pw pr Lc) (h2q3m3PaBody pn pw pr) 22
          (smRun (m3EPa pn pw pr Lc) h2q3m3PaPre s0) N).σ ∧
        (smIter (m3EPa pn pw pr Lc) (h2q3m3PaBody pn pw pr) 22 (smRun (m3EPa pn pw pr Lc) h2q3m3PaPre s0) N).r ⊆ r' := by
  have hit := m3pa_iter pn pw pr Lc hnw hrn hrw hc (F := N) (bw := bw) (T := T) (cnt := cnt) le_rfl s0 h0 h1 h2 h3 h4 h5 hm hr
  refine smFor_iends (m3EPa pn pw pr Lc) hB 22 (v 1) N (h2q3m3PaBody pn pw pr) _ r1 hr1 ?_ ?_ ?_ ?_
  · intro x hx; simp only [h2q3m3PaBody, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Sm.dest, m3metaE]
  · intro j hj
    obtain ⟨g0, g1, -⟩ := hit j hj
    simp [slRok, slEv, g1]
  · intro j hj
    exact m3pa_bodyok pn pw pr pz Lc hB hnw hrn hrw hc hn hd1 hd hpn hpz hpw hpr hLc j hj _ (hit j hj.le)
  · exact le_trans (by exact_mod_cast hNB) hB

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
# H2 / Q3, marg `bidx` (M3): `PINIT` (`T[r] := v` for `r < count`) and `CONV` (`T[r] := T[r] - 1`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Frame `[T, count, v, r]`. -/
def h2q3m3InitBody : List Sm := [.st (v 0 +' v 3) (v 2)]
def h2q3m3Init : Stmt :=
  smStmt [] ;; (Stmt.for 3 (v 1) (smStmt h2q3m3InitBody) ;; smStmt [])

def m3initMem (μ : ℕ → ℤ) (T val j : ℕ) : ℕ → ℤ :=
  fun z => if T ≤ z ∧ z < T+j then (val : ℤ) else μ z

section

variable {lim : Limits} {P : Program} {d : ℕ} (E : SmEnv)

theorem m3init_iter (T count val : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ count, (smIter E h2q3m3InitBody 3 (smRun E [] (m3init [T, count, val] μ r0)) j).ρ 0 = T ∧
      (smIter E h2q3m3InitBody 3 (smRun E [] (m3init [T, count, val] μ r0)) j).ρ 1 = count ∧
      (smIter E h2q3m3InitBody 3 (smRun E [] (m3init [T, count, val] μ r0)) j).ρ 2 = val ∧
      (smIter E h2q3m3InitBody 3 (smRun E [] (m3init [T, count, val] μ r0)) j).ρ 3 = j ∧
      (smIter E h2q3m3InitBody 3 (smRun E [] (m3init [T, count, val] μ r0)) j).μ = m3initMem μ T val j ∧
      r0 ⊆ (smIter E h2q3m3InitBody 3 (smRun E [] (m3init [T, count, val] μ r0)) j).r ∧
      m3cells T j ⊆ (smIter E h2q3m3InitBody 3 (smRun E [] (m3init [T, count, val] μ r0)) j).r := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter, smRun, m3init]
    refine ⟨by simp, by simp, by simp, by simp, ?_, Set.Subset.refl _, ?_⟩
    · funext z; simp [m3initMem]
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      omega
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, hm, hr, hc⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E h2q3m3InitBody 3 (smRun E [] (m3init [T, count, val] μ r0)) j = s at *
    simp only [smRun, h2q3m3InitBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3]
    refine ⟨by simp, by simp, by simp, by simp, ?_, fun z hz => Set.mem_insert_of_mem _ (hr hz), ?_⟩
    · funext z
      by_cases hz : z = T+j
      · subst hz; simp [m3initMem]
      · rw [Function.update_of_ne hz, hm]
        simp only [m3initMem]
        by_cases h3 : T ≤ z ∧ z < T+(j+1)
        · rw [if_pos ⟨h3.1, by omega⟩, if_pos h3]
        · rw [if_neg (by omega), if_neg h3]
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      by_cases h : z = ((T+j : ℕ) : ℤ)
      · subst h; exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ (hc ?_)
        simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega

theorem h2q3m3Init_cost (s0 : SlSt) (n : ℕ) :
    m3cost E [] h2q3m3InitBody [] 3 (v 1) n s0 = 13*n+6 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, h2q3m3InitBody, Finset.sum_const]
  ring

theorem h2q3m3Init_imeets (E : SmEnv) {p B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3m3Init)
    (T count val : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hsp : T+count ≤ lim.space) (hsB : lim.space ≤ B)
    (hval : val ≤ B) (hn : (count : ℤ) ≤ lim.word) :
    IMeets lim P p d [(T : ℤ),(count : ℤ),(val : ℤ)] μ r0 (13*count+6)
      fun ret μ' r' => ret = (T : ℤ) ∧ μ' = m3initMem μ T val count ∧ r0 ⊆ r' ∧ m3cells T count ⊆ r' := by
  have hit := m3init_iter E T count val μ r0
  refine (m3proc3_imeets (d := d) E hB [] [] h2q3m3InitBody 3 (v 1) count [T, count, val] μ r0 hp
    ?_ ?_ ?_ ?_ ?_ hn).mono (by rw [h2q3m3Init_cost]) ?_
  · trivial
  · simp [h2q3m3InitBody, Sm.dest]
  · intro j hj
    exact ⟨trivial, by simp only [slEv]; exact (hit j hj).2.1⟩
  · intro j hj
    obtain ⟨h0, h1, h2, h3, hm, hr, hc⟩ := hit j hj.le
    generalize smIter E h2q3m3InitBody 3 (smRun E [] (m3init [T, count, val] μ r0)) j = s at h0 h1 h2 h3 hm hr hc ⊢
    simp only [smOk, h2q3m3InitBody, Sm.ok, Sm.step, slRok, slEv, h0, h1, h2, h3, and_true]
    exact ⟨⟨trivial, trivial, by omega⟩, trivial, by omega⟩
  · trivial
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, -, -, -, hm, hr, hc⟩ := hit count le_rfl
    simp only [m3fin, smRun] at h1 h2 h3 h0 hm hr hc
    exact ⟨by rw [h1, h0], by rw [h2, hm], hr.trans h3, hc.trans h3⟩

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
# H2 / Q3, marg `bidx` (M3): `CONV`, `T[r] := T[r] - 1` (in `ℤ`) for `r < count`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Frame `[T, count, r, t]`. -/
def h2q3m3ConvBody : List Sm := [.ld 3 (v 0 +' v 2), .stm1 (v 0 +' v 2) (v 3)]
def h2q3m3Conv : Stmt :=
  smStmt [] ;; (Stmt.for 2 (v 1) (smStmt h2q3m3ConvBody) ;; smStmt [])

def m3convMem (μ : ℕ → ℤ) (T j : ℕ) : ℕ → ℤ :=
  fun z => if T ≤ z ∧ z < T+j then ((μ z).toNat : ℤ) - 1 else μ z

section

variable {lim : Limits} {P : Program} {d : ℕ} (E : SmEnv)

theorem m3conv_iter (T count : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ count, (smIter E h2q3m3ConvBody 2 (smRun E [] (m3init [T, count] μ r0)) j).ρ 0 = T ∧
      (smIter E h2q3m3ConvBody 2 (smRun E [] (m3init [T, count] μ r0)) j).ρ 1 = count ∧
      (smIter E h2q3m3ConvBody 2 (smRun E [] (m3init [T, count] μ r0)) j).ρ 2 = j ∧
      (smIter E h2q3m3ConvBody 2 (smRun E [] (m3init [T, count] μ r0)) j).μ = m3convMem μ T j ∧
      r0 ⊆ (smIter E h2q3m3ConvBody 2 (smRun E [] (m3init [T, count] μ r0)) j).r ∧
      m3cells T j ⊆ (smIter E h2q3m3ConvBody 2 (smRun E [] (m3init [T, count] μ r0)) j).r := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter, smRun, m3init]
    refine ⟨by simp, by simp, by simp, ?_, Set.Subset.refl _, ?_⟩
    · funext z; simp [m3convMem]
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      omega
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, hm, hr, hc⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E h2q3m3ConvBody 2 (smRun E [] (m3init [T, count] μ r0)) j = s at *
    have hv : s.μ (T+j) = μ (T+j) := by
      rw [hm]; simp only [m3convMem]; rw [if_neg (by omega)]
    simp only [smRun, h2q3m3ConvBody, Sm.step, slEv, Function.update_apply, h0, h1, h2]
    simp only [show (0:ℕ) ≠ 3 by omega, show (1:ℕ) ≠ 3 by omega, show (2:ℕ) ≠ 3 by omega, ite_false, ite_true,
      if_true, hv]
    refine ⟨by simp, by simp, by simp, ?_, fun z hz => Set.mem_insert_of_mem _ (hr hz), ?_⟩
    · funext z
      by_cases hz : z = T+j
      · subst hz; simp [m3convMem]
      · rw [Function.update_of_ne hz, hm]
        simp only [m3convMem]
        by_cases h3 : T ≤ z ∧ z < T+(j+1)
        · rw [if_pos ⟨h3.1, by omega⟩, if_pos h3]
        · rw [if_neg (by omega), if_neg h3]
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      by_cases h : z = ((T+j : ℕ) : ℤ)
      · subst h; exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ (hc ?_)
        simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega

theorem h2q3m3Conv_cost (s0 : SlSt) (n : ℕ) :
    m3cost E [] h2q3m3ConvBody [] 2 (v 1) n s0 = 20*n+6 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, h2q3m3ConvBody, Finset.sum_const]
  ring

theorem h2q3m3Conv_imeets (E : SmEnv) {p B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3m3Conv)
    (T count : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hsp : T+count ≤ lim.space) (hsB : lim.space ≤ B)
    (hn : (count : ℤ) ≤ lim.word) (hlive : ∀ r < count, ((T+r : ℕ) : ℤ) ∈ r0)
    (hnn : ∀ r < count, 0 ≤ μ (T+r)) (hle : ∀ r < count, (μ (T+r)).toNat ≤ B) :
    IMeets lim P p d [(T : ℤ),(count : ℤ)] μ r0 (20*count+6)
      fun ret μ' r' => ret = (T : ℤ) ∧ μ' = m3convMem μ T count ∧ r0 ⊆ r' ∧ m3cells T count ⊆ r' := by
  have hit := m3conv_iter E T count μ r0
  refine (m3proc3_imeets (d := d) E hB [] [] h2q3m3ConvBody 2 (v 1) count [T, count] μ r0 hp
    ?_ ?_ ?_ ?_ ?_ hn).mono (by rw [h2q3m3Conv_cost]) ?_
  · trivial
  · simp [h2q3m3ConvBody, Sm.dest]
  · intro j hj
    exact ⟨trivial, by simp only [slEv]; exact (hit j hj).2.1⟩
  · intro j hj
    obtain ⟨h0, h1, h2, hm, hr, hc⟩ := hit j hj.le
    generalize smIter E h2q3m3ConvBody 2 (smRun E [] (m3init [T, count] μ r0)) j = s at h0 h1 h2 hm hr hc ⊢
    have hv : s.μ (T+j) = μ (T+j) := by
      rw [hm]; simp only [m3convMem]; rw [if_neg (by omega)]
    simp only [smOk, h2q3m3ConvBody, Sm.ok, Sm.step, slRok, slEv, h0, h1, h2, and_true, Function.update_apply,
      show (0:ℕ) ≠ 3 by omega, show (2:ℕ) ≠ 3 by omega, ite_false, ite_true, if_true, hv]
    have l := hlive j hj
    have hl := hle j hj
    have hnj := hnn j hj
    and_intros <;> first | omega | trivial | exact hr l | exact hnj
  · trivial
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, -, -, hm, hr, hc⟩ := hit count le_rfl
    simp only [m3fin, smRun] at h1 h2 h3 h0 hm hr hc
    exact ⟨by rw [h1, h0], by rw [h2, hm], hr.trans h3, hc.trans h3⟩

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
# H2 / Q3, marg `bidx` (M3): `MAIN`, the straight-line composition

Frame `[us, F, bw, T, count, ws]`: `pre_A ; for_A(PA) ; call PINIT ; set 8 1 ; for_B(PB) ; call CONV`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The calls `PINIT` and `CONV`. -/
def m3EIC (pi pc : ℕ) : SmEnv where
  O := fun _ args _ => args.getD 0 0
  Mf := fun p args μ => if p = pi then m3initMem μ (args.getD 0 0) (args.getD 2 0) (args.getD 1 0)
    else if p = pc then m3convMem μ (args.getD 0 0) (args.getD 1 0) else μ
  Rf := fun _ args r => r ∪ m3cells (args.getD 0 0) (args.getD 1 0)
  Tc := fun p args => if p = pi then 13*(args.getD 1 0)+6 else 20*(args.getD 1 0)+6

def h2q3m3PbPre : List Sm := [.set 8 (k 1)]
def h2q3m3Mid : List Sm := [.call 0 [] 30]

/-- `MAIN` with the callee addresses. -/
def h2q3m3Main (pn pw pr pp pi pc : ℕ) : Stmt :=
  smStmt h2q3m3PaPre ;; (Stmt.for 22 (v 1) (smStmt (h2q3m3PaBody pn pw pr)) ;;
    (smStmt [.call pi [v 3, v 4, v 6] 30] ;; (smStmt h2q3m3PbPre ;;
      (Stmt.for 7 (v 1 *' v 6) (smStmt (h2q3m3PbBody pp)) ;; smStmt [.call pc [v 3, v 4] 31]))))

section

variable {lim : Limits} {P : Program} {d B : ℕ}

/-- The chain of segments. -/
theorem m3main_chain (hB : (B : ℤ) ≤ lim.word) (EA EI EP : SmEnv) (pi pc : ℕ) (pa : List Sm) (hiA : Expr)
    (cA nA : ℕ) (bodyA : List Sm) (iA : ℕ) (iB : ℕ) (hiB : Expr) (cB nB : ℕ) (bodyB : List Sm) (c1 c2 : List Sm)
    (s0 : SlSt) (r0 : Set ℤ) (hr0 : s0.r ⊆ r0)
    (hpre : smOk EA lim P d B pa s0)
    (hforA : ∀ r1, (smRun EA pa s0).r ⊆ r1 → IEnds lim P d (Stmt.for iA hiA (smStmt bodyA))
      (smRun EA pa s0).σ r1 cA fun σ' r' => σ' = (smIter EA bodyA iA (smRun EA pa s0) nA).σ ∧
        (smIter EA bodyA iA (smRun EA pa s0) nA).r ⊆ r')
    (hmid : smOk EI lim P d B c1 (smIter EA bodyA iA (smRun EA pa s0) nA))
    (hpbp : smOk EP lim P d B [.set 8 (k 1)] (smRun EI c1 (smIter EA bodyA iA (smRun EA pa s0) nA)))
    (hforB : ∀ r1, (smRun EP [.set 8 (k 1)] (smRun EI c1 (smIter EA bodyA iA (smRun EA pa s0) nA))).r ⊆ r1 →
      IEnds lim P d (Stmt.for iB hiB (smStmt bodyB))
      (smRun EP [.set 8 (k 1)] (smRun EI c1 (smIter EA bodyA iA (smRun EA pa s0) nA))).σ r1 cB
      fun σ' r' => σ' = (smIter EP bodyB iB (smRun EP [.set 8 (k 1)]
          (smRun EI c1 (smIter EA bodyA iA (smRun EA pa s0) nA))) nB).σ ∧
        (smIter EP bodyB iB (smRun EP [.set 8 (k 1)]
          (smRun EI c1 (smIter EA bodyA iA (smRun EA pa s0) nA))) nB).r ⊆ r')
    (hpost : smOk EI lim P d B c2 (smIter EP bodyB iB (smRun EP [.set 8 (k 1)]
          (smRun EI c1 (smIter EA bodyA iA (smRun EA pa s0) nA))) nB)) :
    IEnds lim P d (smStmt pa ;; (Stmt.for iA hiA (smStmt bodyA) ;; (smStmt c1 ;; (smStmt [.set 8 (k 1)] ;;
        (Stmt.for iB hiB (smStmt bodyB) ;; smStmt c2))))) s0.σ r0
      (smCost EA pa s0 + (cA + (smCost EI c1 (smIter EA bodyA iA (smRun EA pa s0) nA) +
        (smCost EP [.set 8 (k 1)] (smRun EI c1 (smIter EA bodyA iA (smRun EA pa s0) nA)) + (cB +
        smCost EI c2 (smIter EP bodyB iB (smRun EP [.set 8 (k 1)]
          (smRun EI c1 (smIter EA bodyA iA (smRun EA pa s0) nA))) nB))))))
      fun σ' r' => σ' = (smRun EI c2 (smIter EP bodyB iB (smRun EP [.set 8 (k 1)]
          (smRun EI c1 (smIter EA bodyA iA (smRun EA pa s0) nA))) nB)).σ ∧
        (smRun EI c2 (smIter EP bodyB iB (smRun EP [.set 8 (k 1)]
          (smRun EI c1 (smIter EA bodyA iA (smRun EA pa s0) nA))) nB)).r ⊆ r' := by
  refine IEnds.seq _ (smIEnds EA hB pa s0 r0 hr0 hpre) ?_ (by omega)
  rintro σ1 r1 ⟨rfl, hr1⟩
  refine IEnds.seq _ (hforA r1 hr1) ?_ (by omega)
  rintro σ2 r2 ⟨rfl, hr2⟩
  refine IEnds.seq _ (smIEnds EI hB c1 _ r2 hr2 hmid) ?_ (by omega)
  rintro σ3 r3 ⟨rfl, hr3⟩
  refine IEnds.seq _ (smIEnds EP hB _ _ r3 hr3 hpbp) ?_ (by omega)
  rintro σ4 r4 ⟨rfl, hr4⟩
  refine IEnds.seq _ (hforB r4 hr4) ?_ (by omega)
  rintro σ5 r5 ⟨rfl, hr5⟩
  refine (smIEnds EI hB c2 _ r5 hr5 hpost).mono (by omega) ?_
  exact fun _ _ h => h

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
# H2 / Q3, marg `bidx` (M3): from the memory after `PA` and `PINIT` to the `PB` context
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The `PB` data after `PA` and `PINIT`. -/
def PaP.pb (R : PaP) (T a bw F cnt : ℕ) : PbP where
  μ := m3initMem (R.mem F) T a cnt
  bw := bw
  F := F
  count := cnt
  nf := R.nf
  mf := R.mf
  Df := R.Df

theorem PaP.mem_unit (R : PaP) (F f : ℕ) (hf : f < F) (z : ℕ) (h1 : m3wsOf R.nf R.L R.ws f ≤ z)
    (h2 : z < m3wsOf R.nf R.L R.ws (f+1)) :
    R.mem F z = m3unitMem (R.mem f) (m3wsOf R.nf R.L R.ws f) (R.nf f) (R.mf f) (R.Df f) z := by
  rw [R.mem_stable f F hf z h1 h2]; rfl

theorem m3initMem_out (μ : ℕ → ℤ) (T val j z : ℕ) (h : z < T ∨ T+j ≤ z) : m3initMem μ T val j z = μ z := by
  simp only [m3initMem]; rw [if_neg (by omega)]

theorem m3initMem_in (μ : ℕ → ℤ) (T val j z : ℕ) (h : T ≤ z) (h2 : z < T+j) : m3initMem μ T val j z = val := by
  simp only [m3initMem]; rw [if_pos ⟨h, h2⟩]

theorem m3g_cells_mem (z a l : ℕ) : ((z : ℕ) : ℤ) ∈ m3cells a l ↔ a ≤ z ∧ z < a+l := by
  simp only [m3cells, Set.mem_ofPred_eq]; constructor <;> intro h <;> omega

theorem m3ctx_le (L f F : ℕ) (h : f < F) : f*m3ctxW L+(14+3*L) ≤ F*m3ctxW L := by
  calc f*m3ctxW L+(14+3*L) = (f+1)*m3ctxW L := by unfold m3ctxW; ring
    _ ≤ F*m3ctxW L := Nat.mul_le_mul_right _ h

section

variable {R : PaP} {r0 : Set ℤ} {F : ℕ}

theorem m3pb_ctx (hc : M3PaCtx R r0 F) {s2r : Set ℤ} (hr0 : r0 ⊆ s2r) (hlv : ∀ f < F, m3paLive R f s2r)
    (T a bw cnt N : ℕ) (hN : N ≤ F) (ha : a ≤ 1)
    (hcode : bw+cnt*F ≤ T) (hus : 0 < F → R.us+F*m3ctxW R.L ≤ T) (hT : T+cnt ≤ R.ws)
    (hcodes : ∀ f < N, ∀ r < cnt, 0 ≤ R.μ0 (bw+r*F+f) ∧ (R.μ0 (bw+r*F+f)).toNat < 5^(R.nf f))
    (hlc : ∀ f < N, ∀ r < cnt, ((bw+r*F+f : ℕ) : ℤ) ∈ r0) :
    M3PbCtx (R.pb T a bw F cnt) (s2r ∪ m3cells T cnt) R.us T R.ws R.L N where
  n_ := fun f hf => by
    have := m3ctx_le R.L f F (by omega)
    have := hc.dus (by omega)
    dsimp only [PaP.pb]
    show m3initMem (R.mem F) T a cnt _ = _
    refine (m3initMem_out _ _ _ _ _ (Or.inl (by omega))).trans ((R.mem_out F _ (Or.inl (by omega))).trans ?_)
    exact (Int.toNat_of_nonneg (hc.nn_n f (by omega))).symm
  L_ := fun f hf => by
    have := m3ctx_le R.L f F (by omega)
    have := hc.dus (by omega)
    dsimp only [PaP.pb]
    show m3initMem (R.mem F) T a cnt _ = _
    refine (m3initMem_out _ _ _ _ _ (Or.inl (by omega))).trans ((R.mem_out F _ (Or.inl (by omega))).trans ?_)
    exact hc.L_ f (by omega)
  m_ := fun f hf => by
    dsimp only [PaP.pb]
    show m3initMem (R.mem F) T a cnt _ = _
    have := m3wsOf_ge R.nf R.L R.ws f
    have := m3wsOf_succ R.nf R.L R.ws f
    have hs : m3scr (R.nf f) R.L = (R.nf f+2)*(R.nf f+2)+(4*(R.nf f+R.L+4)+16) := by unfold m3scr; ring
    refine (m3initMem_out _ _ _ _ _ (Or.inr (by omega))).trans ((PaP.mem_unit R F f (by omega) _ (by omega) (by omega)).trans ?_)
    exact m3unit_m _ _ _ _ _
  D_ := fun f hf => by
    dsimp only [PaP.pb]
    show m3initMem (R.mem F) T a cnt _ = _
    have := m3wsOf_ge R.nf R.L R.ws f
    have := m3wsOf_succ R.nf R.L R.ws f
    have hs : m3scr (R.nf f) R.L = (R.nf f+2)*(R.nf f+2)+(4*(R.nf f+R.L+4)+16) := by unfold m3scr; ring
    refine (m3initMem_out _ _ _ _ _ (Or.inr (by omega))).trans ((PaP.mem_unit R F f (by omega) _ (by omega) (by omega)).trans ?_)
    exact m3unit_D _ _ _ _ _
  pow_ := fun f hf j hj => by
    change j < R.nf f at hj
    dsimp only [PaP.pb]
    show m3initMem (R.mem F) T a cnt _ = _
    have := m3wsOf_ge R.nf R.L R.ws f
    have := m3wsOf_succ R.nf R.L R.ws f
    have hs : m3scr (R.nf f) R.L = (R.nf f+2)*(R.nf f+2)+(4*(R.nf f+R.L+4)+16) := by unfold m3scr; ring
    refine (m3initMem_out _ _ _ _ _ (Or.inr (by omega))).trans ((PaP.mem_unit R F f (by omega) _ (by omega) (by omega)).trans ?_)
    exact m3unit_pow _ _ _ _ _ _ hj.le
  tab_ := fun f hf r hr c hc' => by
    change r < R.nf f at hr
    change c < R.nf f+2 at hc'
    dsimp only [PaP.pb]
    show m3initMem (R.mem F) T a cnt _ = _
    have := m3wsOf_ge R.nf R.L R.ws f
    have := m3wsOf_succ R.nf R.L R.ws f
    have hs : m3scr (R.nf f) R.L = (R.nf f+2)*(R.nf f+2)+(4*(R.nf f+R.L+4)+16) := by unfold m3scr; ring
    have := m3idx_lt (R.nf f) r c hr hc'
    have hq := m3sq (R.nf f)
    have h4 : (R.nf f+2)*(R.nf f+2) = R.nf f*(R.nf f+2)+2*(R.nf f+2) := by ring
    unfold m3ntSize at *
    refine (m3initMem_out _ _ _ _ _ (Or.inr (by omega))).trans ((PaP.mem_unit R F f (by omega) _ (by omega) (by omega)).trans ?_)
    exact m3unit_tab _ _ _ _ _ _ _ hr.le hc'
  live_u := fun f hf => by
    have := m3ctx_le R.L f F (by omega)
    have hd := hc.dus (by omega)
    have hW : m3ctxW R.L = 14+3*R.L := rfl
    have l1 := hc.live f (by omega) (R.us+f*m3ctxW R.L) le_rfl (by omega)
    have l2 := hc.live f (by omega) (R.us+f*m3ctxW R.L+2) (by omega) (by omega)
    exact ⟨Or.inl (hr0 l1), Or.inl (hr0 l2)⟩
  live_m := fun f hf => ⟨Or.inl (hlv f (by omega)).2.2.1, Or.inl (hlv f (by omega)).2.2.2⟩
  live_pow := fun f hf j hj => by
    dsimp only [PaP.pb]
    change j < R.nf f at hj
    exact Or.inl ((hlv f (by omega)).2.1 ((m3g_cells_mem _ _ _).mpr ⟨by omega, by omega⟩))
  live_tab := fun f hf r hr c hc' => by
    dsimp only [PaP.pb]
    change r < R.nf f at hr
    change c < R.nf f+2 at hc'
    have := m3idx_lt (R.nf f) r c hr hc'
    exact Or.inl ((hlv f (by omega)).1 ((m3g_cells_mem _ _ _).mpr ⟨by omega, by unfold m3ntSize; omega⟩))
  live_code := fun f hf r (hr : r < cnt) => Or.inl (hr0.trans (le_refl _) (hlc f hf r hr))
  live_T := fun z hz => Or.inr hz
  codes := fun f hf r hr => by
    change r < cnt at hr
    dsimp only [PaP.pb]
    have h1 : (r+1)*F ≤ cnt*F := Nat.mul_le_mul_right _ (by omega)
    have h2 : (r+1)*F = r*F+F := by ring
    show 0 ≤ m3initMem (R.mem F) T a cnt _ ∧ (m3initMem (R.mem F) T a cnt _).toNat < _
    have e : m3initMem (R.mem F) T a cnt (bw+r*F+f) = R.μ0 (bw+r*F+f) :=
      (m3initMem_out _ _ _ _ _ (Or.inl (by omega))).trans (R.mem_out F _ (Or.inl (by have := hc.dus (by omega); omega)))
    rw [e]
    exact hcodes f hf r hr
  nonneg := fun r hr => by
    change r < cnt at hr
    show 0 ≤ m3initMem (R.mem F) T a cnt _
    rw [m3initMem_in _ _ _ _ _ (by omega) (by omega)]; positivity
  T1 := fun r hr => by
    change r < cnt at hr
    show (m3initMem (R.mem F) T a cnt _).toNat ≤ 1
    rw [m3initMem_in _ _ _ _ _ (by omega) (by omega)]; simpa using ha
  dcode := hcode
  dus := fun h0 => by have := Nat.mul_le_mul_right (m3ctxW R.L) hN; have := hus (by omega); omega
  dT := hT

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
# H2 / Q3, marg `bidx` (M3): numeric helpers for `MAIN`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem m3scr_ge (n L : ℕ) : 16 ≤ m3scr n L := by unfold m3scr; omega

theorem m3wsOf_ge_card (nf : ℕ → ℕ) (L ws j : ℕ) : j ≤ m3wsOf nf L ws j := by
  induction j with
  | zero => simp [m3wsOf]
  | succ j ih => rw [m3wsOf_succ]; have := m3scr_ge (nf j) L; omega

/-- The flag `allpos`. -/
def m3a (R : PaP) (F : ℕ) : ℕ := if ∀ f < F, 1 ≤ R.Df f then 1 else 0

theorem m3a_le (R : PaP) (F : ℕ) : m3a R F ≤ 1 := by unfold m3a; split_ifs <;> omega

theorem m3prod_le (R : PaP) (F : ℕ) (h : ∀ f < F, 1 ≤ R.Df f) (j : ℕ) (hj : j ≤ F) :
    ∏ g ∈ Finset.range j, R.Df g ≤ ∏ g ∈ Finset.range F, R.Df g := by
  apply Finset.prod_le_prod_of_subset_of_one_le'
  · exact Finset.range_mono hj
  · intro g hg _; exact h g (by simpa using hg)

theorem m3DS (R : PaP) (F B : ℕ) (h : ∀ f < F, 1 ≤ R.Df f) (hp : ∏ g ∈ Finset.range F, R.Df g ≤ B) :
    ∀ f < F, R.Df f*(∏ g ∈ Finset.range f, R.Df g) ≤ B := by
  intro f hf
  have := m3prod_le R F h (f+1) hf
  rw [Finset.prod_range_succ, Nat.mul_comm] at this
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
# H2 / Q3, marg `bidx` (M3): the states of `MAIN` and their facts
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable (pn pw pr pp pi pc Lc : ℕ)

def m3S1 (s0 : SlSt) : SlSt := smRun (m3EPa pn pw pr Lc) h2q3m3PaPre s0
def m3S2 (F : ℕ) (s0 : SlSt) : SlSt :=
  smIter (m3EPa pn pw pr Lc) (h2q3m3PaBody pn pw pr) 22 (m3S1 pn pw pr Lc s0) F
def m3S3 (F : ℕ) (s0 : SlSt) : SlSt :=
  smRun (m3EIC pi pc) [.call pi [v 3, v 4, v 6] 30] (m3S2 pn pw pr Lc F s0)
def m3S4 (F : ℕ) (s0 : SlSt) : SlSt := smRun (m3EPass pp) h2q3m3PbPre (m3S3 pn pw pr pi pc Lc F s0)
def m3S5 (F N : ℕ) (s0 : SlSt) : SlSt :=
  smIter (m3EPass pp) (h2q3m3PbBody pp) 7 (m3S4 pn pw pr pp pi pc Lc F s0) N
def m3S6 (F N : ℕ) (s0 : SlSt) : SlSt :=
  smRun (m3EIC pi pc) [.call pc [v 3, v 4] 31] (m3S5 pn pw pr pp pi pc Lc F N s0)

variable {pn pw pr pp pi pc Lc}

theorem m3S3_ρ (F : ℕ) (s0 : SlSt) (i : ℕ) (hi : i ≠ 30) :
    (m3S3 pn pw pr pi pc Lc F s0).ρ i = (m3S2 pn pw pr Lc F s0).ρ i := by
  simp [m3S3, smRun, Sm.step_call', Function.update_apply, hi]

theorem m3S3_μ (F : ℕ) (s0 : SlSt) {a T cnt : ℕ} (h3 : (m3S2 pn pw pr Lc F s0).ρ 3 = T)
    (h4 : (m3S2 pn pw pr Lc F s0).ρ 4 = cnt) (h6 : (m3S2 pn pw pr Lc F s0).ρ 6 = a) :
    (m3S3 pn pw pr pi pc Lc F s0).μ = m3initMem (m3S2 pn pw pr Lc F s0).μ T a cnt ∧
    (m3S3 pn pw pr pi pc Lc F s0).r = (m3S2 pn pw pr Lc F s0).r ∪ m3cells T cnt := by
  simp [m3S3, smRun, Sm.step_call', m3EIC, slEv, h3, h4, h6]




theorem m3S6_μ (F N : ℕ) (s0 : SlSt) {T cnt : ℕ} (h3 : (m3S5 pn pw pr pp pi pc Lc F N s0).ρ 3 = T)
    (h4 : (m3S5 pn pw pr pp pi pc Lc F N s0).ρ 4 = cnt) (hne : pc ≠ pi) :
    (m3S6 pn pw pr pp pi pc Lc F N s0).μ = m3convMem (m3S5 pn pw pr pp pi pc Lc F N s0).μ T cnt ∧
    (m3S6 pn pw pr pp pi pc Lc F N s0).r = (m3S5 pn pw pr pp pi pc Lc F N s0).r ∪ m3cells T cnt := by
  simp [m3S6, smRun, Sm.step_call', m3EIC, slEv, h3, h4, hne]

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
# H2 / Q3, marg `bidx` (M3): the facts about the states of `MAIN`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Non-program hypotheses of `MAIN`. -/
structure M3MainHyp (lim : Limits) (B : ℕ) (R : PaP) (r0 : Set ℤ) (F bw T cnt : ℕ) : Prop where
  hc : M3PaCtx R r0 F
  hn : M3PaNum R B F lim.space
  hcode : bw+cnt*F ≤ T
  hus : 0 < F → R.us+F*m3ctxW R.L ≤ T
  hT : T+cnt ≤ R.ws
  hcodes : ∀ f < F, ∀ r < cnt, 0 ≤ R.μ0 (bw+r*F+f) ∧ (R.μ0 (bw+r*F+f)).toNat < 5^(R.nf f)
  hlc : ∀ f < F, ∀ r < cnt, ((bw+r*F+f : ℕ) : ℤ) ∈ r0
  hval : ∀ f < F, ∀ r < cnt, m3decVal (R.nf f) (R.mf f) (R.μ0 (bw+r*F+f)).toNat ≤ R.Df f
  hprod : ∏ g ∈ Finset.range F, R.Df g ≤ B

/-- The program hypotheses. -/
structure M3Progs (P : Program) (pn pw pr pz pp pd pi pc : ℕ) : Prop where
  hpn : P[pn]? = some (h2q3m3Ntab pz)
  hpz : P[pz]? = some h2q3m3Zero
  hpw : P[pw]? = some h2q3m3Pow
  hpr : P[pr]? = some h2q3m3Rho
  hpp : P[pp]? = some (h2q3m3Pass pd)
  hpd : P[pd]? = some h2q3m3Dec
  hpi : P[pi]? = some h2q3m3Init
  hpc : P[pc]? = some h2q3m3Conv
  hnw : pw ≠ pn
  hrn : pr ≠ pn
  hrw : pr ≠ pw
  hci : pc ≠ pi

/-- The initial state. -/
def m3s0 (R : PaP) (r0 : Set ℤ) (F bw T cnt : ℕ) : SlSt := m3init [R.us, F, bw, T, cnt, R.ws] R.μ0 r0

theorem m3s0_ρ (R : PaP) (r0 : Set ℤ) (F bw T cnt : ℕ) :
    (m3s0 R r0 F bw T cnt).ρ 0 = R.us ∧ (m3s0 R r0 F bw T cnt).ρ 1 = F ∧ (m3s0 R r0 F bw T cnt).ρ 2 = bw ∧
    (m3s0 R r0 F bw T cnt).ρ 3 = T ∧ (m3s0 R r0 F bw T cnt).ρ 4 = cnt ∧ (m3s0 R r0 F bw T cnt).ρ 5 = R.ws ∧
    (m3s0 R r0 F bw T cnt).μ = R.μ0 ∧ (m3s0 R r0 F bw T cnt).r = r0 := by
  simp [m3s0, m3init]

section

variable {lim : Limits} {B : ℕ} {R : PaP} {r0 : Set ℤ} {F bw T cnt : ℕ} (pn pw pr pp pi pc Lc : ℕ)

theorem m3S2_inv (H : M3MainHyp lim B R r0 F bw T cnt) (hnw : pw ≠ pn) (hrn : pr ≠ pn) (hrw : pr ≠ pw) :
    M3PaInv R r0 F bw T cnt F (m3S2 pn pw pr Lc F (m3s0 R r0 F bw T cnt)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, hm, hr⟩ := m3s0_ρ R r0 F bw T cnt
  exact m3pa_iter pn pw pr Lc hnw hrn hrw H.hc le_rfl _ h0 h1 h2 h3 h4 h5 (by rw [hm]) (by rw [hr]) F le_rfl

/-- The state after `PINIT`. -/
theorem m3S3_facts (H : M3MainHyp lim B R r0 F bw T cnt) (hnw : pw ≠ pn) (hrn : pr ≠ pn) (hrw : pr ≠ pw) :
    let s3 := m3S3 pn pw pr pi pc Lc F (m3s0 R r0 F bw T cnt)
    s3.ρ 0 = R.us ∧ s3.ρ 1 = F ∧ s3.ρ 2 = bw ∧ s3.ρ 3 = T ∧ s3.ρ 4 = cnt ∧ s3.ρ 5 = R.ws ∧
      s3.ρ 6 = m3a R F ∧ s3.μ = (R.pb T (m3a R F) bw F cnt).μ ∧
      s3.r = (m3S2 pn pw pr Lc F (m3s0 R r0 F bw T cnt)).r ∪ m3cells T cnt ∧
      r0 ⊆ (m3S2 pn pw pr Lc F (m3s0 R r0 F bw T cnt)).r ∧
      (∀ f < F, m3paLive R f (m3S2 pn pw pr Lc F (m3s0 R r0 F bw T cnt)).r) := by
  intro s3
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h20, h21, h22, hm, hr, hlv⟩ := m3S2_inv pn pw pr Lc H hnw hrn hrw
  have h6' : (m3S2 pn pw pr Lc F (m3s0 R r0 F bw T cnt)).ρ 6 = m3a R F := by rw [h6]; rfl
  obtain ⟨e1, e2⟩ := m3S3_μ (pi := pi) (pc := pc) F (m3s0 R r0 F bw T cnt) h3 h4 h6'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, e2, hr, hlv⟩
  · rw [m3S3_ρ F _ 0 (by omega)]; exact h0
  · rw [m3S3_ρ F _ 1 (by omega)]; exact h1
  · rw [m3S3_ρ F _ 2 (by omega)]; exact h2
  · rw [m3S3_ρ F _ 3 (by omega)]; exact h3
  · rw [m3S3_ρ F _ 4 (by omega)]; exact h4
  · rw [m3S3_ρ F _ 5 (by omega)]; exact h5
  · rw [m3S3_ρ F _ 6 (by omega)]; exact h6'
  · rw [e1, hm]; rfl

theorem PbP.mem_zero_pb (R : PaP) (T a bw F cnt : ℕ) :
    (R.pb T a bw F cnt).mem T 0 = (R.pb T a bw F cnt).μ := by
  funext z
  simp only [PbP.mem, PbP.tv]
  split_ifs with h
  · have e : (R.pb T a bw F cnt).μ (T+(z-T)) = ((a : ℕ) : ℤ) := by
      show m3initMem _ T a cnt _ = _
      rw [m3initMem_in _ _ _ _ _ (by omega) (by simp only [PaP.pb] at h; omega)]
    have e2 : (R.pb T a bw F cnt).μ z = ((a : ℕ) : ℤ) := by
      show m3initMem _ T a cnt _ = _
      rw [m3initMem_in _ _ _ _ _ h.1 (by simp only [PaP.pb] at h; omega)]
    rw [e, e2]; simp
  · rfl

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
# H2 / Q3, marg `bidx` (M3): `MAIN`'s segments
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section


section

variable {lim : Limits} {P : Program} {d B : ℕ} {R : PaP} {r0 : Set ℤ} {F bw T cnt : ℕ}
  {pn pw pr pz pp pd pi pc Lc : ℕ}

theorem m3main_mid (hB : (B : ℤ) ≤ lim.word) (H : M3MainHyp lim B R r0 F bw T cnt)
    (G : M3Progs P pn pw pr pz pp pd pi pc) (hd1 : d+1 < lim.depth) (hd : d < lim.depth) :
    smOk (m3EIC pi pc) lim P d B [.call pi [v 3, v 4, v 6] 30]
      (m3S2 pn pw pr Lc F (m3s0 R r0 F bw T cnt)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h20, h21, h22, hm, hr, hlv⟩ := m3S2_inv pn pw pr Lc H G.hnw G.hrn G.hrw
  have hsp := H.hn.hspace
  have hsB := H.hn.hsB
  have h100 := H.hn.h100
  have hT := H.hT
  have hw5 := m3wsOf_ge R.nf R.L R.ws F
  have hwF := m3wsOf_ge_card R.nf R.L R.ws F
  have ha : m3a R F ≤ 1 := m3a_le R F
  have hcl : cnt ≤ B := by omega
  simp only [smOk, Sm.ok, m3EIC, slRok, slEv, List.map, h3, h4, h6]
  simp only [List.getD_cons_succ, List.getD_cons_zero, ite_true]
  refine ⟨⟨?_, hd, ?_, ?_⟩, trivial⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> trivial
  · exact Set.subset_union_left
  · intro r1 hr1
    have h6' : (m3S2 pn pw pr Lc F (m3s0 R r0 F bw T cnt)).ρ 6 = m3a R F := by rw [h6]; rfl
    refine (h2q3m3Init_imeets (m3EIC pi pc) (P := P) (lim := lim) (d := d+1) hB G.hpi T cnt (m3a R F) _ r1
      (by omega) hsB (by omega) (le_trans (by exact_mod_cast hcl) hB)).mono le_rfl ?_
    rintro ret μ' r' ⟨e1, e2, e3, e4⟩
    exact ⟨e1, by rw [e2]; rfl, Set.union_subset (hr1.trans e3) e4⟩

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
# H2 / Q3, marg `bidx` (M3): `MAIN`'s `PB` loop and `CONV` call
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ} {R : PaP} {r0 : Set ℤ} {F bw T cnt : ℕ}
  {pn pw pr pz pp pd pi pc Lc : ℕ}

theorem pb_code (H : M3MainHyp lim B R r0 F bw T cnt) (a : ℕ) (f : ℕ) (hf : f < F) (r : ℕ) (hr : r < cnt) :
    (R.pb T a bw F cnt).μ (bw+r*F+f) = R.μ0 (bw+r*F+f) := by
  have h1 : (r+1)*F ≤ cnt*F := Nat.mul_le_mul_right _ (by omega)
  have h2 : (r+1)*F = r*F+F := by ring
  have := H.hcode
  have := H.hT
  show m3initMem _ _ _ _ _ = _
  exact (m3initMem_out _ _ _ _ _ (Or.inl (by omega))).trans (R.mem_out F _ (Or.inl (by
    omega)))

theorem pb_num (H : M3MainHyp lim B R r0 F bw T cnt) (a : ℕ) (ha : a ≤ 1) (hp : 0 < a → ∀ g < F, 1 ≤ R.Df g) :
    M3PbNum (R.pb T a bw F cnt) B R.L R.ws (F*a) lim.space := by
  have hs := H.hn
  have hFa : F*a ≤ F := by nlinarith
  have hFw := m3wsOf_ge_card R.nf R.L R.ws F
  have hmono : m3wsOf R.nf R.L R.ws (F*a) ≤ m3wsOf R.nf R.L R.ws F := m3wsOf_mono R.nf R.L R.ws hFa
  have hap : ∀ f < F*a, 0 < a := fun f hf => by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at hf
    · exact h
  refine ⟨le_trans hmono hs.hspace, hs.hsB, hs.h100, fun f hf => hs.hw f (by omega), ?_,
    fun f hf => hp (hap f hf) f (by omega), ?_, hFa, (show F ≤ B by have := hs.hspace; have := hs.hsB; omega)⟩
  · intro f hf r hr
    have e : (R.pb T a bw F cnt).val f r = m3decVal (R.nf f) (R.mf f) (R.μ0 (bw+r*F+f)).toNat := by
      simp only [PbP.val, PaP.pb]; exact congrArg (fun x => m3decVal (R.nf f) (R.mf f) x.toNat) (pb_code H a f (by omega) r hr)
    rw [e]; exact H.hval f (by omega) r hr
  · intro f hf
    exact m3DS R F B (hp (hap f hf)) H.hprod f (by omega)

theorem m3main_forB (hB : (B : ℤ) ≤ lim.word) (H : M3MainHyp lim B R r0 F bw T cnt)
    (G : M3Progs P pn pw pr pz pp pd pi pc) (hd1 : d+1 < lim.depth) (hd : d < lim.depth)
    (hall : 0 < m3a R F → ∀ g < F, 1 ≤ R.Df g) (hLc : True)
    (r1 : Set ℤ) (hr1 : (smRun (m3EPass pp) [.set 8 (k 1)] (m3S3 pn pw pr pi pc Lc F (m3s0 R r0 F bw T cnt))).r ⊆ r1) :
    IEnds lim P d (Stmt.for 7 (v 1 *' v 6) (smStmt (h2q3m3PbBody pp)))
      (smRun (m3EPass pp) [.set 8 (k 1)] (m3S3 pn pw pr pi pc Lc F (m3s0 R r0 F bw T cnt))).σ r1
      (∑ j ∈ Finset.range (F*m3a R F), ((v 1 *' v 6).cost+smCost (m3EPass pp) (h2q3m3PbBody pp)
          (smIter (m3EPass pp) (h2q3m3PbBody pp) 7 (smRun (m3EPass pp) [.set 8 (k 1)]
            (m3S3 pn pw pr pi pc Lc F (m3s0 R r0 F bw T cnt))) j)+7)+(v 1 *' v 6).cost+5)
      fun σ' r' => σ' = (smIter (m3EPass pp) (h2q3m3PbBody pp) 7 (smRun (m3EPass pp) [.set 8 (k 1)]
            (m3S3 pn pw pr pi pc Lc F (m3s0 R r0 F bw T cnt))) (F*m3a R F)).σ ∧
        (smIter (m3EPass pp) (h2q3m3PbBody pp) 7 (smRun (m3EPass pp) [.set 8 (k 1)]
            (m3S3 pn pw pr pi pc Lc F (m3s0 R r0 F bw T cnt))) (F*m3a R F)).r ⊆ r' := by
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, fm, fr, fr0, fl⟩ := m3S3_facts pn pw pr pi pc Lc H G.hnw G.hrn G.hrw
  have hFa : F*m3a R F ≤ F := by have := m3a_le R F; nlinarith
  have hnum := pb_num H (m3a R F) (m3a_le R F) hall
  have hctx := m3pb_ctx H.hc fr0 fl T (m3a R F) bw cnt (F*m3a R F) hFa (m3a_le R F)
    H.hcode H.hus H.hT (fun f hf => H.hcodes f (by omega)) (fun f hf => H.hlc f (by omega))
  refine m3pb_for_iends pp pd hB hctx hnum hd1 G.hpp G.hpd hd rfl (m3a_le R F) _ f0 f1 f2 f3 f4 f5 f6 ?_ ?_ r1 hr1
    (by have h : F ≤ B := hnum.hFB; show F*m3a R F ≤ B; omega)
  · rw [fm]; exact (PbP.mem_zero_pb R T (m3a R F) bw F cnt).symm
  · rw [fr]

theorem m3main_S5 (H : M3MainHyp lim B R r0 F bw T cnt)
    (G : M3Progs P pn pw pr pz pp pd pi pc) (hall : 0 < m3a R F → ∀ g < F, 1 ≤ R.Df g) :
    let s5 := m3S5 pn pw pr pp pi pc Lc F (F*m3a R F) (m3s0 R r0 F bw T cnt)
    s5.ρ 3 = T ∧ s5.ρ 4 = cnt ∧ s5.μ = (R.pb T (m3a R F) bw F cnt).mem T (F*m3a R F) ∧
      m3cells T cnt ⊆ s5.r ∧ r0 ⊆ s5.r ∧ ∀ r < cnt, 0 ≤ s5.μ (T+r) ∧ (s5.μ (T+r)).toNat ≤ B := by
  intro s5
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, fm, fr, fr0, fl⟩ := m3S3_facts pn pw pr pi pc Lc H G.hnw G.hrn G.hrw
  have hFa : F*m3a R F ≤ F := by have := m3a_le R F; nlinarith
  have hnum := pb_num H (m3a R F) (m3a_le R F) hall
  have hctx := m3pb_ctx H.hc fr0 fl T (m3a R F) bw cnt (F*m3a R F) hFa (m3a_le R F)
    H.hcode H.hus H.hT (fun f hf => H.hcodes f (by omega)) (fun f hf => H.hlc f (by omega))
  have hit := m3pb_iter (pp := pp) hctx hnum.hN (s0 := m3S3 pn pw pr pi pc Lc F (m3s0 R r0 F bw T cnt)) f0 f1 f2 f3 f4 f5 f6
    (by rw [fm]; exact (PbP.mem_zero_pb R T (m3a R F) bw F cnt).symm) (by rw [fr])
    (F*m3a R F) le_rfl
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, gm, gr⟩ := hit
  have gm' : s5.μ = (R.pb T (m3a R F) bw F cnt).mem T (F*m3a R F) := gm
  have hQ : ∀ r < cnt, s5.μ (T+r) = (((R.pb T (m3a R F) bw F cnt).tv T (F*m3a R F) r : ℕ) : ℤ) := by
    intro r hr
    rw [gm']; simp only [PbP.mem]; rw [if_pos (by simp only [PaP.pb]; omega)]
    congr 3; omega
  refine ⟨g3, g4, gm', Set.subset_union_right.trans gr, fr0.trans (Set.subset_union_left.trans gr), fun r hr => ?_⟩
  rw [hQ r hr, Int.toNat_natCast]
  refine ⟨by positivity, ?_⟩
  have h1 := PbP.tv_le (P := R.pb T (m3a R F) bw F cnt) (T := T) (N := F*m3a R F)
    (fun r hr => hctx.T1 r hr) (fun f hf => hnum.hDpos f hf) (fun f hf r hr => hnum.hval f hf r hr)
    (F*m3a R F) le_rfl r hr
  refine h1.trans ?_
  show ∏ g ∈ Finset.range (F*m3a R F), R.Df g ≤ B
  by_cases ha : m3a R F = 0
  · rw [ha]; simp; have := H.hn.h100; omega
  · exact (m3prod_le R F (hall (by omega)) _ hFa).trans H.hprod

theorem m3main_post (hB : (B : ℤ) ≤ lim.word) (H : M3MainHyp lim B R r0 F bw T cnt)
    (G : M3Progs P pn pw pr pz pp pd pi pc) (hd : d < lim.depth) (hd1 : d+1 < lim.depth)
    (hall : 0 < m3a R F → ∀ g < F, 1 ≤ R.Df g) :
    smOk (m3EIC pi pc) lim P d B [.call pc [v 3, v 4] 31]
      (m3S5 pn pw pr pp pi pc Lc F (F*m3a R F) (m3s0 R r0 F bw T cnt)) := by
  obtain ⟨e3, e4, em, er, er0, ev⟩ := m3main_S5 (Lc := Lc) (pp := pp) H G hall
  have hsp := H.hn.hspace
  have hsB := H.hn.hsB
  have h100 := H.hn.h100
  have hT := H.hT
  have hw5 := m3wsOf_ge R.nf R.L R.ws F
  have hwF := m3wsOf_ge_card R.nf R.L R.ws F
  have hcl : cnt ≤ B := by omega
  simp only [smOk, Sm.ok, m3EIC, slRok, slEv, List.map, e3, e4]
  simp only [List.getD_cons_succ, List.getD_cons_zero, ite_true]
  refine ⟨⟨?_, hd, ?_, ?_⟩, trivial⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> trivial
  · exact Set.subset_union_left
  · intro r1 hr1
    refine (h2q3m3Conv_imeets (m3EIC pi pc) (P := P) (lim := lim) (d := d+1) hB G.hpc T cnt _ r1
      (by omega) hsB (le_trans (by exact_mod_cast hcl) hB) (fun r hr => hr1 (er (by
        exact (m3g_cells_mem (T+r) T cnt).mpr ⟨by omega, by omega⟩))) (fun r hr => (ev r hr).1) (fun r hr => (ev r hr).2)).mono (by simp [G.hci]) ?_
    rintro ret μ' r' ⟨e1, e2, e3', e4'⟩
    exact ⟨e1, by rw [e2]; simp [G.hci], Set.union_subset (hr1.trans e3') e4'⟩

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
# H2 / Q3, marg `bidx` (M3): the `IEnds` of `MAIN`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ} {R : PaP} {r0 : Set ℤ} {F bw T cnt : ℕ}
  {pn pw pr pz pp pd pi pc : ℕ}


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
# H2 / Q3, marg `bidx` (M3): the cost of `MAIN`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {pn pw pr pp Lc : ℕ}

theorem m3pa_bodycost (hnw : pw ≠ pn) (hrn : pr ≠ pn) (hrw : pr ≠ pw) {R : PaP} (j : ℕ) (s : SlSt)
    (h20 : s.ρ 20 = R.us+j*m3ctxW R.L) (h21 : s.ρ 21 = m3wsOf R.nf R.L R.ws j) (hm : s.μ = R.mem j)
    (hnm : R.mem j (R.us+j*m3ctxW R.L) = R.nf j) (hLm : R.mem j (R.us+j*m3ctxW R.L+2) = R.L) :
    smCost (m3EPa pn pw pr Lc) (h2q3m3PaBody pn pw pr) s ≤ 60*((R.nf j+1)*(R.nf j+2))+22*R.nf j+40*(Lc+1)+500 := by
  simp only [h2q3m3PaBody, smCost, Sm.cost, Sm.step_set', Sm.step_ld', Sm.step_call', m3EPa, slEv, Expr.cost, Cn.cost, m3metaE,
    List.map, Function.update_apply, h20, h21, hm, hnm, hLm, Int.toNat_natCast,
    List.sum_cons, List.sum_nil]
  simp only [Nat.reduceEqDiff, reduceIte, List.getD_cons_succ, List.getD_cons_zero, ite_true, ite_false, hnw, hrn, hrw, hnw.symm, hrn.symm, hrw.symm, if_false]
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
# H2 / Q3, marg `bidx` (M3): the cost of the `PA` loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The size sums of the family. -/
def m3S (nf : ℕ → ℕ) (F : ℕ) : ℕ := ∑ j ∈ Finset.range F, (nf j+2)
def m3Q (nf : ℕ → ℕ) (F : ℕ) : ℕ := ∑ j ∈ Finset.range F, (nf j+2)^2

section

variable {lim : Limits} {R : PaP} {r0 : Set ℤ} {F bw T cnt : ℕ} {pn pw pr Lc : ℕ}

theorem m3paloop_cost (hnw : pw ≠ pn) (hrn : pr ≠ pn) (hrw : pr ≠ pw) (hc : M3PaCtx R r0 F)
    (hLc : Lc = R.L) (s0 : SlSt) (h0 : s0.ρ 0 = R.us) (h1 : s0.ρ 1 = F) (h2 : s0.ρ 2 = bw) (h3 : s0.ρ 3 = T)
    (h4 : s0.ρ 4 = cnt) (h5 : s0.ρ 5 = R.ws) (hm : s0.μ = R.μ0) (hr : r0 ⊆ s0.r) :
    (∑ j ∈ Finset.range F, ((v 1).cost+smCost (m3EPa pn pw pr Lc) (h2q3m3PaBody pn pw pr)
          (smIter (m3EPa pn pw pr Lc) (h2q3m3PaBody pn pw pr) 22
            (smRun (m3EPa pn pw pr Lc) h2q3m3PaPre s0) j)+7)+(v 1).cost+5) ≤
      60*m3Q R.nf F+22*m3S R.nf F+560*(F*(R.L+1))+10 := by
  have hit := m3pa_iter pn pw pr Lc hnw hrn hrw hc (F := F) (bw := bw) (T := T) (cnt := cnt) le_rfl s0 h0 h1 h2 h3 h4 h5 hm hr
  have hj : ∀ j ∈ Finset.range F, ((v 1).cost+smCost (m3EPa pn pw pr Lc) (h2q3m3PaBody pn pw pr)
          (smIter (m3EPa pn pw pr Lc) (h2q3m3PaBody pn pw pr) 22
            (smRun (m3EPa pn pw pr Lc) h2q3m3PaPre s0) j)+7) ≤
      60*(R.nf j+2)^2+22*(R.nf j+2)+560*(R.L+1) := by
    intro j hjF
    have hjF := Finset.mem_range.mp hjF
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g20, g21, g22, gm, gr, gl⟩ := hit j hjF.le
    have e1 : R.mem j (R.us+j*m3ctxW R.L) = R.nf j := by
      rw [PaP.mem_ctx hc j hjF _ (by unfold m3ctxW; omega)]
      exact (Int.toNat_of_nonneg (hc.nn_n j hjF)).symm
    have e2 : R.mem j (R.us+j*m3ctxW R.L+2) = R.L := by
      rw [PaP.mem_ctx hc j hjF _ (by unfold m3ctxW; omega)]
      exact hc.L_ j hjF
    have := m3pa_bodycost (Lc := Lc) hnw hrn hrw (R := R) j _ g20 g21 gm e1 e2
    simp only [Expr.cost]
    have h4' : (R.nf j+2)^2 = (R.nf j+1)*(R.nf j+2)+(R.nf j+2) := by ring
    subst hLc
    omega
  calc _ ≤ (∑ j ∈ Finset.range F, (60*(R.nf j+2)^2+22*(R.nf j+2)+560*(R.L+1))) + 10 := by
        have := Finset.sum_le_sum hj
        simp only [Expr.cost] at this ⊢
        omega
    _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, m3Q, m3S, Finset.sum_const, Finset.card_range, smul_eq_mul]
        ring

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
# H2 / Q3, marg `bidx` (M3): the cost of the `PB` loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {Q : PbP} {r0 : Set ℤ} {us T ws L N a : ℕ} {pp : ℕ}

theorem m3pbloop_cost (hc : M3PbCtx Q r0 us T ws L N) (hN : N ≤ Q.F)
    (s0 : SlSt) (h0 : s0.ρ 0 = us) (h1 : s0.ρ 1 = Q.F) (h2 : s0.ρ 2 = Q.bw) (h3 : s0.ρ 3 = T)
    (h4 : s0.ρ 4 = Q.count) (h5 : s0.ρ 5 = ws) (h6 : s0.ρ 6 = a) (hm : s0.μ = Q.mem T 0) (hr : r0 ⊆ s0.r) :
    (∑ j ∈ Finset.range N, ((v 1 *' v 6).cost+smCost (m3EPass pp) (h2q3m3PbBody pp)
          (smIter (m3EPass pp) (h2q3m3PbBody pp) 7 (smRun (m3EPass pp) [.set 8 (k 1)] s0) j)+7)+
        (v 1 *' v 6).cost+5) ≤
      300*(Q.count+1)*(∑ j ∈ Finset.range N, (Q.nf j+2))+10 := by
  have hit := m3pb_iter (pp := pp) hc hN (s0 := s0) h0 h1 h2 h3 h4 h5 h6 hm hr
  have hj : ∀ j ∈ Finset.range N, ((v 1 *' v 6).cost+smCost (m3EPass pp) (h2q3m3PbBody pp)
          (smIter (m3EPass pp) (h2q3m3PbBody pp) 7 (smRun (m3EPass pp) [.set 8 (k 1)] s0) j)+7) ≤
      300*(Q.count+1)*(Q.nf j+2) := by
    intro j hjN
    have hjN := Finset.mem_range.mp hjN
    have gi := hit j hjN.le
    have gm := gi.2.2.2.2.2.2.2.2.2.1
    have e1 : Q.mem T j (us+j*m3ctxW L) = Q.nf j := by
      rw [PbP.mem_out _ _ _ _ (Or.inl (by have := hc.dus (by omega); have := m3ctx_le L j N hjN; omega))]
      exact hc.n_ j hjN
    have e2 : Q.mem T j (us+j*m3ctxW L+2) = L := by
      rw [PbP.mem_out _ _ _ _ (Or.inl (by have := hc.dus (by omega); have := m3ctx_le L j N hjN; omega))]
      exact hc.L_ j hjN
    have := m3pb_bodycost (pp := pp) (N := N) j _ gi (fun z => by rw [gm]) e2 e1
    simp only [Expr.cost]
    have e : 300*(Q.count+1)*(Q.nf j+2) = 300*(Q.count*Q.nf j)+600*Q.count+300*Q.nf j+600 := by ring
    have e2 : Q.count*(150*Q.nf j+140) = 150*(Q.count*Q.nf j)+140*Q.count := by ring
    omega
  calc _ ≤ (∑ j ∈ Finset.range N, 300*(Q.count+1)*(Q.nf j+2)) + 10 := by
        have := Finset.sum_le_sum hj
        simp only [Expr.cost] at this ⊢
        omega
    _ = _ := by rw [← Finset.mul_sum]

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
# H2 / Q3, marg `bidx` (M3): the cost of `MAIN`, assembled
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {R : PaP} {r0 : Set ℤ} {F bw T cnt : ℕ} {pn pw pr pp pi pc Lc : ℕ}

theorem m3pre_cost (s0 : SlSt) : smCost (m3EPa pn pw pr Lc) h2q3m3PaPre s0 ≤ 20 := by
  simp only [h2q3m3PaPre, smCost, Sm.cost, Sm.step_set', Expr.cost, List.sum_cons, List.sum_nil]
  omega

theorem m3setpb_cost (s0 : SlSt) : smCost (m3EPass pp) [.set 8 (k 1)] s0 ≤ 10 := by
  simp only [smCost, Sm.cost, Sm.step_set', Expr.cost]
  omega

theorem m3call1_cost (hci : pc ≠ pi) (s : SlSt) (h3 : s.ρ 3 = T) (h4 : s.ρ 4 = cnt) :
    smCost (m3EIC pi pc) [.call pi [v 3, v 4, v 6] 30] s ≤ 13*cnt+30 := by
  simp only [smCost, Sm.cost, Sm.step_call', m3EIC, slEv, Expr.cost, List.map, h3, h4, List.sum_cons, List.sum_nil]
  simp only [List.getD_cons_succ, List.getD_cons_zero, ite_true]
  omega

theorem m3call2_cost (hci : pc ≠ pi) (s : SlSt) (h3 : s.ρ 3 = T) (h4 : s.ρ 4 = cnt) :
    smCost (m3EIC pi pc) [.call pc [v 3, v 4] 31] s ≤ 20*cnt+30 := by
  simp only [smCost, Sm.cost, Sm.step_call', m3EIC, slEv, Expr.cost, List.map, h3, h4, List.sum_cons, List.sum_nil]
  simp only [List.getD_cons_succ, List.getD_cons_zero, ite_true, hci, if_false]
  omega

variable {P : Program} {d B : ℕ} {pz pd : ℕ}

theorem m3main_ends_cost (hB : (B : ℤ) ≤ lim.word) (H : M3MainHyp lim B R r0 F bw T cnt)
    (G : M3Progs P pn pw pr pz pp pd pi pc) (hd1 : d+1 < lim.depth) (hd : d < lim.depth)
    (hall : 0 < m3a R F → ∀ g < F, 1 ≤ R.Df g) :
    IEnds lim P d (h2q3m3Main pn pw pr pp pi pc) (m3s0 R r0 F bw T cnt).σ r0
      (1000*((cnt+1)*(m3S R.nf F+1)+m3Q R.nf F+F*(R.L+1)))
      fun σ' r' => σ' = (smRun (m3EIC pi pc) [.call pc [v 3, v 4] 31]
        (m3S5 pn pw pr pp pi pc R.L F (F*m3a R F) (m3s0 R r0 F bw T cnt))).σ ∧
        (smRun (m3EIC pi pc) [.call pc [v 3, v 4] 31]
        (m3S5 pn pw pr pp pi pc R.L F (F*m3a R F) (m3s0 R r0 F bw T cnt))).r ⊆ r' := by
  obtain ⟨h0, h1, h2, h3, h4, h5, hm, hr⟩ := m3s0_ρ R r0 F bw T cnt
  have hsp := H.hn.hspace
  have hsB := H.hn.hsB
  have h100 := H.hn.h100
  have hFB : F ≤ B := by have := m3wsOf_ge_card R.nf R.L R.ws F; omega
  refine IEnds.mono (m3main_chain hB (m3EPa pn pw pr R.L) (m3EIC pi pc) (m3EPass pp) pi pc h2q3m3PaPre (v 1) ?cA F
    (h2q3m3PaBody pn pw pr) 22 7 (v 1 *' v 6) ?cB (F*m3a R F) (h2q3m3PbBody pp)
    [.call pi [v 3, v 4, v 6] 30] [.call pc [v 3, v 4] 31] _ r0 (by rw [hr]) ?hpre ?hforA ?hmid ?hpbp ?hforB ?hpost)
    ?cle (fun _ _ h => h)
  case hpre =>
    simp only [smOk, Sm.ok, h2q3m3PaPre, slRok, slEv, smRun, Sm.step_set']
    exact ⟨by omega, trivial, trivial, trivial⟩
  case hforA =>
    intro r1 hr1
    exact m3pa_for_iends pn pw pr pz R.L hB G.hnw G.hrn G.hrw H.hc H.hn hd1 hd G.hpn G.hpz G.hpw G.hpr rfl _ h0 h1 h2 h3 h4 h5
      (by rw [hm]) (by rw [hr]) r1 hr1 hFB
  case hmid => exact m3main_mid hB H G hd1 hd
  case hpbp =>
    simp only [smOk, Sm.ok, slRok, slEv, smRun]
    exact ⟨by omega, trivial⟩
  case hforB =>
    intro r1 hr1
    exact m3main_forB hB H G hd1 hd hall trivial r1 hr1
  case hpost => exact m3main_post hB H G hd hd1 hall
  case cle =>
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g20, g21, g22, gm, gr, gl⟩ := m3S2_inv pn pw pr R.L H G.hnw G.hrn G.hrw
    have hA := m3paloop_cost G.hnw G.hrn G.hrw H.hc rfl _ h0 h1 h2 h3 h4 h5 (by rw [hm]) (by rw [hr])
    obtain ⟨f0, f1, f2, f3, f4, f5, f6, fm, fr, fr0, fl⟩ := m3S3_facts pn pw pr pi pc R.L H G.hnw G.hrn G.hrw
    have hFa : F*m3a R F ≤ F := by simpa using Nat.mul_le_mul_left F (m3a_le R F)
    have hctx := m3pb_ctx H.hc fr0 fl T (m3a R F) bw cnt (F*m3a R F) hFa (m3a_le R F)
      H.hcode H.hus H.hT (fun f hf => H.hcodes f (by omega)) (fun f hf => H.hlc f (by omega))
    have hnum := pb_num H (m3a R F) (m3a_le R F) hall
    have hBc := m3pbloop_cost (pp := pp) hctx hnum.hN _ f0 f1 f2 f3 f4 f5 f6
      (by rw [fm]; exact (PbP.mem_zero_pb R T (m3a R F) bw F cnt).symm) (by rw [fr])
    obtain ⟨e3, e4, -, -, -, -⟩ := m3main_S5 (Lc := R.L) (pp := pp) H G hall
    have c1 := m3call1_cost (T := T) (cnt := cnt) G.hci (m3S2 pn pw pr R.L F (m3s0 R r0 F bw T cnt)) g3 g4
    have c2 := m3call2_cost (T := T) (cnt := cnt) G.hci (m3S5 pn pw pr pp pi pc R.L F (F*m3a R F) (m3s0 R r0 F bw T cnt)) e3 e4
    have c0 := m3pre_cost (pn := pn) (pw := pw) (pr := pr) (Lc := R.L) (m3s0 R r0 F bw T cnt)
    have cs := m3setpb_cost (pp := pp) (smRun (m3EIC pi pc) [.call pi [v 3, v 4, v 6] 30] (m3S2 pn pw pr R.L F (m3s0 R r0 F bw T cnt)))
    have hS : ∑ j ∈ Finset.range (F*m3a R F), (R.nf j+2) ≤ m3S R.nf F :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hFa)
    have hP : (R.pb T (m3a R F) bw F cnt).nf = R.nf := rfl
    have hC : (R.pb T (m3a R F) bw F cnt).count = cnt := rfl
    rw [hP, hC] at hBc
    have hm1 : 300*(cnt+1)*(∑ j ∈ Finset.range (F*m3a R F), (R.nf j+2)) ≤ 300*(cnt+1)*m3S R.nf F :=
      Nat.mul_le_mul_left _ hS
    have e1 : (cnt+1)*(m3S R.nf F+1) = cnt*m3S R.nf F+m3S R.nf F+cnt+1 := by ring
    have e2 : 300*(cnt+1)*m3S R.nf F = 300*(cnt*m3S R.nf F)+300*m3S R.nf F := by ring
    have e3 : 560*(F*(R.L+1)) = 560*(F*(R.L+1)) := rfl
    simp only [m3S1, m3S2, m3S3, m3S4, m3S5, h2q3m3PbPre] at c1 c2 cs hBc hA ⊢
    have := Nat.zero_le (cnt*m3S R.nf F)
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
# H2 / Q3, marg `bidx` (M3): `MAIN` as an `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ} {R : PaP} {r0 : Set ℤ} {F bw T cnt : ℕ}
  {pm pn pw pr pz pp pd pi pc : ℕ}

theorem m3main_imeets (hB : (B : ℤ) ≤ lim.word) (H : M3MainHyp lim B R r0 F bw T cnt)
    (G : M3Progs P pn pw pr pz pp pd pi pc) (hd1 : d+1 < lim.depth) (hd : d < lim.depth)
    (hall : 0 < m3a R F → ∀ g < F, 1 ≤ R.Df g) (hpm : P[pm]? = some (h2q3m3Main pn pw pr pp pi pc)) :
    IMeets lim P pm d [(R.us : ℤ),(F : ℤ),(bw : ℤ),(T : ℤ),(cnt : ℤ),(R.ws : ℤ)] R.μ0 r0
      (1000*((cnt+1)*(m3S R.nf F+1)+m3Q R.nf F+F*(R.L+1)))
      fun _ μ' r' => μ' = m3convMem ((R.pb T (m3a R F) bw F cnt).mem T (F*m3a R F)) T cnt ∧
        r0 ⊆ r' ∧ m3cells T cnt ⊆ r' := by
  refine IMeets.of_body hpm ?_
  have h := m3main_ends_cost hB H G hd1 hd hall
  have hσ : (m3s0 R r0 F bw T cnt).σ = ⟨frame [(R.us : ℤ),(F : ℤ),(bw : ℤ),(T : ℤ),(cnt : ℤ),(R.ws : ℤ)], R.μ0⟩ := by
    rw [m3s0, m3init_σ]; rfl
  rw [hσ] at h
  refine h.mono le_rfl ?_
  rintro σ' r' ⟨rfl, hr⟩
  obtain ⟨e3, e4, em, er, er0, ev⟩ := m3main_S5 (Lc := R.L) (pp := pp) H G hall
  obtain ⟨hμ, hr6⟩ := m3S6_μ (pn := pn) (pw := pw) (pr := pr) (pp := pp) (pi := pi) (pc := pc) (Lc := R.L) F (F*m3a R F)
    (m3s0 R r0 F bw T cnt) e3 e4 G.hci
  refine ⟨?_, ?_, ?_⟩
  · show (m3S6 pn pw pr pp pi pc R.L F (F*m3a R F) (m3s0 R r0 F bw T cnt)).μ = _
    rw [hμ, em]
  · exact fun z hz => hr (show z ∈ (m3S6 pn pw pr pp pi pc R.L F (F*m3a R F) (m3s0 R r0 F bw T cnt)).r by rw [hr6]; exact Or.inl (er0 hz))
  · exact fun z hz => hr (show z ∈ (m3S6 pn pw pr pp pi pc R.L F (F*m3a R F) (m3s0 R r0 F bw T cnt)).r by rw [hr6]; exact Or.inr hz)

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
# H2 / Q3, marg `bidx` (M3): the per-unit link to `h2Q3MProf`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable (U : UnitSpec) (ρ : Fin (U.L+1) → ℕ)

theorem m3cnt_le {n : ℕ} (w : Word n) : h2q3m3cnt w ≤ n := by
  unfold h2q3m3cnt privSet
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := by simp

theorem m3unit_Df (hh : U.h ≤ U.n) :
    (if m3rhoVal U.n U.h (∑ d, ρ d) ≤ U.n then m3Nq U.n (m3rhoVal U.n U.h (∑ d, ρ d)+1) else 0) =
      (h2Q3MProf U ρ).length := by
  rw [h2q3m3_prof_link]
  by_cases h : ∑ d, ρ d ≤ U.h
  · have e : m3rhoVal U.n U.h (∑ d, ρ d) = U.h-∑ d, ρ d := by unfold m3rhoVal; rw [if_pos (by omega)]
    rw [e, if_pos h, if_pos (by omega), h2q3m3prof_length]
    simp [m3Nq]
  · have e : m3rhoVal U.n U.h (∑ d, ρ d) = U.n+1 := by unfold m3rhoVal; rw [if_neg (by omega)]
    rw [e, if_neg h, if_neg (by omega)]; rfl

theorem m3unit_val (w : Word U.n) :
    m3decVal U.n (m3rhoVal U.n U.h (∑ d, ρ d)) (h2Q3WordCode w) =
      if w ∈ h2Q3MProf U ρ then h2q3m3rk U.n w+1 else 0 := by
  rw [m3decVal_word]
  by_cases h : ∑ d, ρ d ≤ U.h
  · have e : m3rhoVal U.n U.h (∑ d, ρ d) = U.h-∑ d, ρ d := by unfold m3rhoVal; rw [if_pos (by omega)]
    rw [e, h2q3m3_prof_link, if_pos h]
    simp only [h2q3m3prof, List.mem_filter, decide_eq_true_eq, mem_allWords, true_and]
  · have e : m3rhoVal U.n U.h (∑ d, ρ d) = U.n+1 := by unfold m3rhoVal; rw [if_neg (by omega)]
    have := m3cnt_le w
    rw [e, h2q3m3_prof_link, if_neg h, if_neg (by omega)]; simp

theorem m3unit_rank (w : Word U.n) (hw : w ∈ h2Q3MProf U ρ) :
    (h2Q3MProf U ρ).idxOf w = h2q3m3rk U.n w ∧ h2q3m3rk U.n w < (h2Q3MProf U ρ).length := by
  have hl := List.idxOf_lt_length_iff.mpr hw
  have : h2Q3MProf U ρ = h2q3m3prof U.n (h2q3m3cnt w) := by
    rw [h2q3m3_prof_link] at hw ⊢
    by_cases h : ∑ d, ρ d ≤ U.h
    · rw [if_pos h] at hw ⊢
      simp only [h2q3m3prof, List.mem_filter, decide_eq_true_eq] at hw
      rw [hw.2]
    · rw [if_neg h] at hw; simp at hw
  rw [this] at hl ⊢
  have := h2q3m3_idxOf U.n w
  exact ⟨this, by rw [← this]; exact hl⟩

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
# H2 / Q3, marg `bidx` (M3): the closed form of the row accumulators
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem PbP.tv_closed (Q : PbP) (T r : ℕ) (h0 : Q.tv T 0 r = 1) (j : ℕ) :
    Q.tv T j r = if ∀ f < j, 0 < Q.val f r then 1+∑ f ∈ Finset.range j, (Q.val f r-1)*Q.stride f else 0 := by
  induction j with
  | zero => simp [h0]
  | succ j ih =>
    simp only [PbP.tv]
    rw [ih]
    by_cases h : ∀ f < j, 0 < Q.val f r
    · rw [if_pos h]
      by_cases hv : 0 < Q.val j r
      · rw [if_pos ⟨by omega, hv⟩, if_pos (fun f hf => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hf with h' | h'
          · exact h f h'
          · subst h'; exact hv), Finset.sum_range_succ]
        ring
      · rw [if_neg (fun h' => hv h'.2), if_neg (fun h' => hv (h' j (by omega)))]
    · rw [if_neg h, if_neg (by omega), if_neg (fun h' => h (fun f hf => h' f (by omega)))]

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bidx` (M3): reading a unit context
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {u top : ℕ}

/-- What `PA`/`PB` read of a unit context. -/
structure M3UnitRd (U : UnitSpec) (ρ : Fin (U.L+1) → ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (u top : ℕ) : Prop where
  n_ : mem u = U.n
  h_ : mem (u+1) = U.h
  L_ : mem (u+2) = U.L
  ρ_ : ∀ d : Fin (U.L+1), mem (u+11+d.val) = ρ d
  live_ : ∀ z : ℕ, u ≤ z → z < u+h2Q3SCtxW U.L → (z : ℤ) ∈ live
  top_ : u+h2Q3SCtxW U.L ≤ top

theorem m3unit_rd (h : H2Q3SCtxAt U A ρ mem live u top) : M3UnitRd U ρ mem live u top := by
  obtain ⟨catJ, catL, hseg, hin, -⟩ := h
  have hg : ∀ i w, (h2Q3SCtxWords U A ρ catJ catL (A.rateK ρ) (A.tK ρ) (A.tR ρ))[i]? = some w → mem (u+i) = w :=
    fun i w hi => by
      obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.mp hi
      rw [hseg i hl, e]
  refine ⟨?_, ?_, ?_, fun d => ?_, fun z h1 h2 => ?_, hin.2.1⟩
  · simpa using hg 0 _ (by simp [h2Q3SCtxWords])
  · simpa using hg 1 _ (by simp [h2Q3SCtxWords])
  · simpa using hg 2 _ (by simp [h2Q3SCtxWords])
  · have := hg (11+d.val) (ρ d : ℤ) (by
      simp only [h2Q3SCtxWords]
      have hd := d.isLt
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
        List.getElem?_append_right (by simp)]
      simp only [List.length_cons, List.length_nil]
      rw [show 11+d.val-(0+1+1+1+1+1+1+1+1+1+1+1) = d.val by omega, List.getElem?_ofFn]
      simp; omega)
    rw [← add_assoc] at this; simpa using this
  · have := hin.2.2 ((z : ℤ)-u) (by omega) (by omega)
    simpa using this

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
# H2 / Q3, marg `bidx` (M3): the per-unit values of `PaP`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {U : UnitSpec} {ρ : Fin (U.L+1) → ℕ} {live : Set ℤ} {u top : ℕ} {R : PaP} {f : ℕ}

theorem m3rd_nf (rd : M3UnitRd U ρ R.μ0 live u top) (hu : u = R.us+f*m3ctxW R.L) : R.nf f = U.n := by
  subst hu; unfold PaP.nf; rw [rd.n_]; simp

theorem m3rd_hf (rd : M3UnitRd U ρ R.μ0 live u top) (hu : u = R.us+f*m3ctxW R.L) : R.hf f = U.h := by
  subst hu; unfold PaP.hf; rw [rd.h_]; simp

theorem m3rd_sum (rd : M3UnitRd U ρ R.μ0 live u top) (hu : u = R.us+f*m3ctxW R.L) :
    m3rhoSum R.μ0 (R.us+f*m3ctxW R.L) = ∑ d, ρ d := by
  subst hu
  unfold m3rhoSum
  rw [rd.L_]
  simp only [Int.toNat_natCast]
  rw [← Fin.sum_univ_eq_sum_range (fun d => (R.μ0 (R.us+f*m3ctxW R.L+11+d)).toNat) (U.L+1)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [rd.ρ_ d]; simp

theorem m3rd_mf (rd : M3UnitRd U ρ R.μ0 live u top) (hu : u = R.us+f*m3ctxW R.L) :
    R.mf f = m3rhoVal U.n U.h (∑ d, ρ d) := by
  unfold PaP.mf
  rw [m3rd_nf rd hu, m3rd_hf rd hu, m3rd_sum rd hu]

theorem m3rd_Df (rd : M3UnitRd U ρ R.μ0 live u top) (hu : u = R.us+f*m3ctxW R.L) :
    R.Df f = (h2Q3MProf U ρ).length := by
  unfold PaP.Df
  rw [m3rd_nf rd hu, m3rd_mf rd hu]
  exact m3unit_Df U ρ U.hh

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
# H2 / Q3, marg `bidx` (M3): the family-level `PaP` and its context
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem m3ctxW_eq (L : ℕ) : h2Q3SCtxW L = m3ctxW L := by unfold h2Q3SCtxW m3ctxW; ring

section

variable {F : ℕ} (fam : Mix.UnitFam F) (pol : fam.Policy) (cl : fam.Cls) (mem : ℕ → ℤ) (live : Set ℤ) (us top ws : ℕ)

/-- The `PaP` of the family. -/
def m3R : PaP := ⟨mem, us, ws, fam.L⟩

variable {fam pol cl mem live us top ws}

theorem m3fam_rd (hU : H2Q3MUnits fam pol cl mem live us top) (f : ℕ) (hf : f < F) :
    M3UnitRd (fam.U ⟨f, hf⟩) (fam.clsρ cl ⟨f, hf⟩) mem live (us+f*m3ctxW fam.L) top := by
  have := m3unit_rd (hU ⟨f, hf⟩).1
  rw [m3ctxW_eq] at this
  exact this

theorem m3fam_nf (hU : H2Q3MUnits fam pol cl mem live us top) (f : ℕ) (hf : f < F) :
    (m3R fam mem us ws).nf f = (fam.U ⟨f, hf⟩).n := m3rd_nf (m3fam_rd hU f hf) rfl

theorem m3fam_Df (hU : H2Q3MUnits fam pol cl mem live us top) (f : ℕ) (hf : f < F) :
    (m3R fam mem us ws).Df f = h2Q3MDin fam cl ⟨f, hf⟩ := m3rd_Df (m3fam_rd hU f hf) rfl

theorem m3fam_ctx (hU : H2Q3MUnits fam pol cl mem live us top) (htop : top ≤ ws) :
    M3PaCtx (m3R fam mem us ws) live F where
  nn_n := fun f hf => by
    have := (m3fam_rd hU f hf).n_; show 0 ≤ mem (us+f*m3ctxW fam.L); rw [this]; positivity
  nn_h := fun f hf => by
    have := (m3fam_rd hU f hf).h_; show 0 ≤ mem (us+f*m3ctxW fam.L+1); rw [this]; positivity
  L_ := fun f hf => by
    have := (m3fam_rd hU f hf).L_
    show mem (us+f*m3ctxW fam.L+2) = ((fam.L : ℕ) : ℤ)
    rw [this, fam.hL]
  nn_ρ := fun f hf d hd => by
    have := (m3fam_rd hU f hf).ρ_ ⟨d, by have : (m3R fam mem us ws).L = fam.L := rfl; rw [fam.hL]; omega⟩
    show 0 ≤ mem (us+f*m3ctxW fam.L+11+d); rw [this]; positivity
  live := fun f hf z h1 h2 => by
    have hLL : (fam.U ⟨f, hf⟩).L = fam.L := fam.hL _
    have := (m3fam_rd hU f hf).live_ z h1 (by
      change z < us+f*m3ctxW fam.L+11+(fam.L+1) at h2
      rw [hLL]; unfold h2Q3SCtxW; omega)
    exact this
  hn := fun f hf => by
    rw [m3rd_hf (m3fam_rd hU f hf) rfl, m3rd_nf (m3fam_rd hU f hf) rfl]; exact (fam.U ⟨f, hf⟩).hh
  ρn := fun f hf d hd => by
    have hLL : (fam.U ⟨f, hf⟩).L = fam.L := fam.hL _
    have hd' : d < (fam.U ⟨f, hf⟩).L+1 := by rw [hLL]; exact Nat.lt_succ_of_le hd
    have e := (m3fam_rd hU f hf).ρ_ ⟨d, hd'⟩
    have b := ((hU ⟨f, hf⟩).2 ⟨d, hd'⟩).1
    show (mem (us+f*m3ctxW fam.L+11+d)).toNat ≤ (m3R fam mem us ws).nf f
    rw [m3fam_nf hU f hf]
    simp only [e, Int.toNat_natCast]; exact b
  dus := fun h0 => by
    have hF : F-1 < F := by omega
    have := (m3fam_rd hU (F-1) hF).top_
    have hLL : (fam.U ⟨F-1, hF⟩).L = fam.L := fam.hL _
    rw [hLL, m3ctxW_eq] at this
    have e : F*m3ctxW fam.L = (F-1)*m3ctxW fam.L+m3ctxW fam.L := by
      rw [← Nat.succ_mul]; congr 1; omega
    show us+F*m3ctxW fam.L ≤ ws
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
# H2 / Q3, marg `bidx` (M3): the hypotheses of `MAIN` from the spec's
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {F : ℕ} {fam : Mix.UnitFam F} {pol : fam.Policy} {cl : fam.Cls} {mem : ℕ → ℤ} {live : Set ℤ}
  {us top ws bw bi count : ℕ}

theorem m3fam_top (hU : H2Q3MUnits fam pol cl mem live us top) (h0 : 0 < F) :
    us+F*m3ctxW fam.L ≤ top := by
  have hF : F-1 < F := by omega
  have := (m3fam_rd hU (F-1) hF).top_
  have hLL : (fam.U ⟨F-1, hF⟩).L = fam.L := fam.hL _
  rw [hLL, m3ctxW_eq] at this
  have e : F*m3ctxW fam.L = (F-1)*m3ctxW fam.L+m3ctxW fam.L := by
    rw [← Nat.succ_mul]; congr 1; omega
  omega

theorem m3wsOf_fam (hU : H2Q3MUnits fam pol cl mem live us top) (ws : ℕ) :
    m3wsOf (m3R fam mem us ws).nf fam.L ws F = ws+∑ f : Fin F, h2Q3MScr (fam.U f).n fam.L := by
  unfold m3wsOf
  rw [← Fin.sum_univ_eq_sum_range (fun g => m3scr ((m3R fam mem us ws).nf g) fam.L) F]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [m3fam_nf hU f.val f.isLt]; rfl

theorem m3fam_hyp {lim : Limits} (W : Fin count → fam.UW) (std : Std lim)
    (hU : H2Q3MUnits fam pol cl mem live us top)
    (hcd : ∀ (r : Fin count) (f : Fin F), mem (bw+r.val*F+f.val) = (h2Q3WordCode (W r f) : ℤ))
    (hbw : H2Q3SIn live 0 top bw (count*F)) (htop : top ≤ bi) (hbi : bi+count ≤ ws)
    (hws : ws+(∑ f, h2Q3MScr (fam.U f).n fam.L) ≤ lim.space)
    (h5 : ∀ f, ((5^((fam.U f).n+1) : ℕ) : ℤ) ≤ lim.word)
    (hpr : (((∏ f, h2Q3MDin fam cl f : ℕ) : ℤ) ≤ lim.word)) :
    M3MainHyp lim lim.word.toNat (m3R fam mem us ws) live F bw bi count := by
  have hB0 : ((lim.word.toNat : ℕ) : ℤ) = lim.word := Int.toNat_of_nonneg (by have := std.const_le; omega)
  have hle : ∀ x : ℕ, (x : ℤ) ≤ lim.word → x ≤ lim.word.toNat := fun x hx => by omega
  have hcodeN : ∀ f (hf : f < F) (r : ℕ) (hr : r < count),
      mem (bw+r*F+f) = (h2Q3WordCode (W ⟨r, hr⟩ ⟨f, hf⟩) : ℤ) := fun f hf r hr => hcd ⟨r, hr⟩ ⟨f, hf⟩
  have hctx := m3fam_ctx hU (by omega : top ≤ ws)
  refine ⟨hctx, ⟨?_, ?_, ?_, ?_⟩, ?_, fun h0 => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show m3wsOf (m3R fam mem us ws).nf (m3R fam mem us ws).L ws F ≤ lim.space
    rw [show (m3R fam mem us ws).L = fam.L from rfl, m3wsOf_fam hU]; omega
  · have := std.space_le; omega
  · have := std.const_le; omega
  · intro f hf
    rw [m3fam_nf hU f hf]; exact hle _ (h5 ⟨f, hf⟩)
  · have := hbw.2.1; omega
  · have := m3fam_top hU h0; have hh : (m3R fam mem us ws).L = fam.L := rfl
    show us+F*m3ctxW fam.L ≤ bi; omega
  · show bi+count ≤ ws; exact hbi
  · intro f hf r hr
    have := hcodeN f hf r hr
    show 0 ≤ mem _ ∧ (mem _).toNat < 5^((m3R fam mem us ws).nf f)
    rw [this, m3fam_nf hU f hf]
    exact ⟨by positivity, by simpa using h2q3m3_code_lt _⟩
  · intro f hf r hr
    have := hbw.2.2 ((r*F+f : ℕ) : ℤ) (by positivity) (by
      have : r*F+f < count*F := by
        calc r*F+f < r*F+F := by omega
          _ = (r+1)*F := by ring
          _ ≤ count*F := Nat.mul_le_mul_right _ hr
      exact_mod_cast this)
    simpa [add_assoc] using this
  · intro f hf r hr
    have rd := m3fam_rd hU f hf
    show m3decVal ((m3R fam mem us ws).nf f) ((m3R fam mem us ws).mf f) (mem (bw+r*F+f)).toNat ≤ (m3R fam mem us ws).Df f
    rw [hcodeN f hf r hr, Int.toNat_natCast, m3fam_nf hU f hf, m3rd_mf rd rfl, m3rd_Df rd rfl, m3unit_val]
    split_ifs with h
    · have := (m3unit_rank (fam.U ⟨f, hf⟩) (fam.clsρ cl ⟨f, hf⟩) _ h).2; omega
    · omega
  · show ∏ g ∈ Finset.range F, (m3R fam mem us ws).Df g ≤ lim.word.toNat
    rw [← Fin.prod_univ_eq_prod_range (fun g => (m3R fam mem us ws).Df g) F]
    have : ∏ f : Fin F, (m3R fam mem us ws).Df f.val = ∏ f, h2Q3MDin fam cl f :=
      Finset.prod_congr rfl fun f _ => m3fam_Df hU f.val f.isLt
    rw [this]; exact hle _ hpr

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
# H2 / Q3, marg `bidx` (M3): the value of a row
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem m3rad_eq {F : ℕ} (dims i : Fin F → ℕ) (D I : ℕ → ℕ) (hD : ∀ f : Fin F, D f.val = dims f)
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

section

variable {F : ℕ} {fam : Mix.UnitFam F} {pol : fam.Policy} {cl : fam.Cls} {mem : ℕ → ℤ} {live : Set ℤ}
  {us top ws bw bi count : ℕ} {lim : Limits} {B : ℕ}

theorem m3row_val (W : Fin count → fam.UW) (hU : H2Q3MUnits fam pol cl mem live us top)
    (hcd : ∀ (r : Fin count) (f : Fin F), mem (bw+r.val*F+f.val) = (h2Q3WordCode (W r f) : ℤ))
    (H : M3MainHyp lim B (m3R fam mem us ws) live F bw bi count) (r : Fin count) :
    (((m3R fam mem us ws).pb bi (m3a (m3R fam mem us ws) F) bw F count).tv bi
        (F*m3a (m3R fam mem us ws) F) r.val : ℤ) - 1 = h2Q3MBIdx fam cl (W r) := by
  set R := m3R fam mem us ws with hR
  set Q := R.pb bi (m3a R F) bw F count with hQ
  have hv : ∀ (f : ℕ) (hf : f < F), Q.val f r.val =
      if W r ⟨f, hf⟩ ∈ h2Q3MProf (fam.U ⟨f, hf⟩) (fam.clsρ cl ⟨f, hf⟩) then h2q3m3rk (fam.U ⟨f, hf⟩).n (W r ⟨f, hf⟩)+1 else 0 := by
    intro f hf
    have rd := m3fam_rd hU f hf
    have e : Q.val f r.val = m3decVal (R.nf f) (R.mf f) (R.μ0 (bw+r.val*F+f)).toNat := by
      simp only [PbP.val, hQ, PaP.pb]
      exact congrArg (fun x => m3decVal (R.nf f) (R.mf f) x.toNat) (pb_code H _ f hf r.val r.isLt)
    rw [e]
    show m3decVal (R.nf f) (R.mf f) (mem (bw+r.val*F+f)).toNat = _
    rw [hcd r ⟨f, hf⟩, Int.toNat_natCast, m3rd_nf rd rfl, m3rd_mf rd rfl, m3unit_val]
  have hDf : ∀ (f : ℕ) (hf : f < F), R.Df f = h2Q3MDin fam cl ⟨f, hf⟩ := fun f hf => m3fam_Df hU f hf
  have hst : ∀ j, Q.stride j = ∏ g ∈ Finset.range j, R.Df g := fun j => rfl
  have hrk : ∀ (f : ℕ) (hf : f < F), W r ⟨f, hf⟩ ∈ h2Q3MProf (fam.U ⟨f, hf⟩) (fam.clsρ cl ⟨f, hf⟩) →
      Q.val f r.val-1 = (h2Q3MProf (fam.U ⟨f, hf⟩) (fam.clsρ cl ⟨f, hf⟩)).idxOf (W r ⟨f, hf⟩) := by
    intro f hf h
    rw [hv f hf, if_pos h, (m3unit_rank _ _ _ h).1]; rfl
  by_cases hall : ∀ g < F, 1 ≤ R.Df g
  · have ha : m3a R F = 1 := by unfold m3a; rw [if_pos hall]
    rw [ha, Nat.mul_one]
    have h0 : Q.tv bi 0 r.val = 1 := by
      show (m3initMem (R.mem F) bi (m3a R F) count (bi+r.val)).toNat = 1
      rw [m3initMem_in _ _ _ _ _ (by omega) (by have := r.isLt; omega), ha]; rfl
    rw [PbP.tv_closed Q bi r.val h0 F]
    unfold h2Q3MBIdx
    by_cases hm : ∀ f, W r f ∈ h2Q3MProf (fam.U f) (fam.clsρ cl f)
    · rw [if_pos (fun f hf => by rw [hv f hf, if_pos (hm ⟨f, hf⟩)]; omega), if_pos hm]
      rw [m3rad_eq (h2Q3MDin fam cl) _ R.Df (fun g => Q.val g r.val-1) (fun f => hDf f.val f.isLt)
        (fun f => hrk f.val f.isLt (hm f))]
      simp only [hst]
      push_cast; ring
    · rw [if_neg hm]
      obtain ⟨f, hf⟩ := not_forall.mp hm
      rw [if_neg (fun h => by have := h f.val f.isLt; rw [hv f.val f.isLt, if_neg hf] at this; omega)]
      simp
  · have ha : m3a R F = 0 := by unfold m3a; rw [if_neg hall]
    rw [ha, Nat.mul_zero]
    have h0 : Q.tv bi 0 r.val = 0 := by
      show (m3initMem (R.mem F) bi (m3a R F) count (bi+r.val)).toNat = 0
      rw [m3initMem_in _ _ _ _ _ (by omega) (by have := r.isLt; omega), ha]; rfl
    show (((Q.tv bi 0 r.val : ℕ) : ℤ)) - 1 = _
    rw [h0]
    unfold h2Q3MBIdx
    obtain ⟨g, hg, hg1⟩ : ∃ g, g < F ∧ ¬ 1 ≤ R.Df g := by
      by_contra hc
      exact hall (fun g hg => by by_contra h; exact hc ⟨g, hg, h⟩)
    have hnm : ¬ ∀ f, W r f ∈ h2Q3MProf (fam.U f) (fam.clsρ cl f) := by
      intro hm
      have := hm ⟨g, hg⟩
      have hl : (h2Q3MProf (fam.U ⟨g, hg⟩) (fam.clsρ cl ⟨g, hg⟩)).length = 0 := by
        have := hDf g hg; unfold h2Q3MDin at this; omega
      rw [List.length_eq_zero_iff] at hl; rw [hl] at this; simp at this
    rw [if_neg hnm]; simp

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
# H2 / Q3, marg `bidx` (M3): `MAIN` meets the spec's postcondition
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {F : ℕ} {fam : Mix.UnitFam F} {pol : fam.Policy} {cl : fam.Cls} {mem : ℕ → ℤ} {live : Set ℤ}
  {us top ws bw bi count : ℕ} {lim : Limits} {P : Program} {d : ℕ} {pm pn pw pr pz pp pd pi pc : ℕ}

theorem m3_sums (hU : H2Q3MUnits fam pol cl mem live us top) :
    m3S (m3R fam mem us ws).nf F = ∑ f : Fin F, ((fam.U f).n+2) ∧
    m3Q (m3R fam mem us ws).nf F = ∑ f : Fin F, ((fam.U f).n+2)^2 := by
  constructor
  · unfold m3S
    rw [← Fin.sum_univ_eq_sum_range (fun g => ((m3R fam mem us ws).nf g+2)) F]
    exact Finset.sum_congr rfl fun f _ => by rw [m3fam_nf hU f.val f.isLt]
  · unfold m3Q
    rw [← Fin.sum_univ_eq_sum_range (fun g => ((m3R fam mem us ws).nf g+2)^2) F]
    exact Finset.sum_congr rfl fun f _ => by rw [m3fam_nf hU f.val f.isLt]

theorem m3bidx_imeets (W : Fin count → fam.UW) (std : Std lim) (hd2 : d+2 ≤ lim.depth)
    (hU : H2Q3MUnits fam pol cl mem live us top)
    (hcd : ∀ (r : Fin count) (f : Fin F), mem (bw+r.val*F+f.val) = (h2Q3WordCode (W r f) : ℤ))
    (hbw : H2Q3SIn live 0 top bw (count*F)) (htop : top ≤ bi) (hbi : bi+count ≤ ws)
    (hws : ws+(∑ f, h2Q3MScr (fam.U f).n fam.L) ≤ lim.space)
    (h5 : ∀ f, ((5^((fam.U f).n+1) : ℕ) : ℤ) ≤ lim.word)
    (hpr : (((∏ f, h2Q3MDin fam cl f : ℕ) : ℤ) ≤ lim.word))
    (G : M3Progs P pn pw pr pz pp pd pi pc) (hpm : P[pm]? = some (h2q3m3Main pn pw pr pp pi pc)) :
    IMeets lim P pm d [(us : ℤ),(F : ℤ),(bw : ℤ),(bi : ℤ),(count : ℤ),(ws : ℤ)] mem live
      (1000*((count+1)*(∑ f, ((fam.U f).n+2)+1)+∑ f, ((fam.U f).n+2)^2+F*(fam.L+1)))
      (fun _ μ' r' => SameOn (fun y => (y < bi ∨ bi+count ≤ y) ∧
          (y < ws ∨ ws+(∑ f, h2Q3MScr (fam.U f).n fam.L) ≤ y)) mem μ' ∧ live ⊆ r' ∧
        H2Q3SIn r' 0 (bi+count) bi count ∧
        ∀ r : Fin count, μ' (bi+r.val) = h2Q3MBIdx fam cl (W r)) := by
  have H := m3fam_hyp W std hU hcd hbw htop hbi hws h5 hpr
  have hB0 : ((lim.word.toNat : ℕ) : ℤ) = lim.word := Int.toNat_of_nonneg (by have := std.const_le; omega)
  have hall : 0 < m3a (m3R fam mem us ws) F → ∀ g < F, 1 ≤ (m3R fam mem us ws).Df g := fun h g hg => by
    by_cases hc : ∀ f < F, 1 ≤ (m3R fam mem us ws).Df f
    · exact hc g hg
    · exfalso; unfold m3a at h; rw [if_neg hc] at h; exact absurd h (lt_irrefl 0)
  have hm := m3main_imeets (d := d) (le_of_eq hB0) H G (by omega) (by omega) hall hpm
  obtain ⟨hs1, hs2⟩ := m3_sums (ws := ws) hU
  rw [hs1, hs2] at hm
  refine hm.mono le_rfl ?_
  rintro ret μ' r' ⟨hμ, hr0, hcl⟩
  have hwo := m3wsOf_fam (ws := ws) hU
  refine ⟨?_, hr0, ⟨Nat.zero_le _, le_rfl, ?_⟩, ?_⟩
  · intro y ⟨hy1, hy2⟩
    rw [hμ]
    simp only [m3convMem]
    rw [if_neg (by omega)]
    show (((m3R fam mem us ws).pb bi (m3a (m3R fam mem us ws) F) bw F count).mem bi (F*m3a (m3R fam mem us ws) F)) y = mem y
    rw [PbP.mem_out _ _ _ _ (by show y < bi ∨ bi+count ≤ y; omega)]
    show m3initMem ((m3R fam mem us ws).mem F) bi _ count y = mem y
    rw [m3initMem_out _ _ _ _ _ (by omega)]
    exact PaP.mem_out (m3R fam mem us ws) F y (by show y < ws ∨ m3wsOf (m3R fam mem us ws).nf fam.L ws F ≤ y; rw [hwo]; omega)
  · intro i h0 h1
    have := hcl (show ((bi : ℤ)+i) ∈ m3cells bi count from ⟨by omega, by omega⟩)
    exact this
  · intro r
    rw [hμ]
    simp only [m3convMem]
    rw [if_pos ⟨by omega, by have := r.isLt; omega⟩]
    have e := m3row_val W hU hcd H r
    rw [← e]
    simp only [PbP.mem]
    rw [if_pos (show bi ≤ bi+r.val ∧ bi+r.val < bi+((m3R fam mem us ws).pb bi (m3a (m3R fam mem us ws) F) bw F count).count from ⟨by omega, by have := r.isLt; show _ < bi+count; omega⟩)]
    simp only [Int.toNat_natCast, Nat.add_sub_cancel_left]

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
# H2 / Q3, marg `bidx` (M3): the part and `h2Q3M_m3_bidx_done`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The procedure with its callees at `b+1..b+8`; the constant is `1000`. -/
def h2q3m3Part : H2Q3MPart 1 (fun A _ => A.bidx) (fun _ _ => True) (H2Q3MBidxSpec 1000) where
  lib A := [h2q3m3Main (A.bidx+1) (A.bidx+3) (A.bidx+4) (A.bidx+5) (A.bidx+7) (A.bidx+8),
    h2q3m3Ntab (A.bidx+2), h2q3m3Zero, h2q3m3Pow, h2q3m3Rho, h2q3m3Pass (A.bidx+6), h2q3m3Dec,
    h2q3m3Init, h2q3m3Conv]
  len := 9
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _
    have hA : A.bidx = base := by simpa using hown 0
    subst hA
    intro lim d F fam pol cl mem live us top bw bi count ws W std hd hU hcd hbw htop hbi hws h5 hpr
    have G : M3Progs P (A.bidx+1) (A.bidx+3) (A.bidx+4) (A.bidx+2) (A.bidx+5) (A.bidx+6) (A.bidx+7) (A.bidx+8) :=
      { hpn := by simpa using hinst 1 (by simp)
        hpz := by simpa using hinst 2 (by simp)
        hpw := by simpa using hinst 3 (by simp)
        hpr := by simpa using hinst 4 (by simp)
        hpp := by simpa using hinst 5 (by simp)
        hpd := by simpa using hinst 6 (by simp)
        hpi := by simpa using hinst 7 (by simp)
        hpc := by simpa using hinst 8 (by simp)
        hnw := by omega
        hrn := by omega
        hrw := by omega
        hci := by omega }
    have hP : P[A.bidx]? = some (h2q3m3Main (A.bidx+1) (A.bidx+3) (A.bidx+4) (A.bidx+5) (A.bidx+7) (A.bidx+8)) := by
      simpa using hinst 0 (by simp)
    exact m3bidx_imeets W std hd hU hcd hbw htop hbi hws h5 hpr G hP

/-- (M3, M) -/
theorem h2Q3M_m3_bidx_done : stub_pi% @h2Q3M_m3_bidx.stmt := ⟨1000, ⟨h2q3m3Part⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3: proof of `h2Q3O_margCost`

`h2Q3O_margCost_done : type_of% @h2Q3O_margCost`.

1. `h2Q3_work_le` (instance level): the marg work is at most
   `T·NC·(Ψ+2)·W·(tags·cols·count) + ((Ψ+1)·W+F+1)·(Σ_g keys)·cols`, where `W` bounds the
   overhead `h2Q3MargW = (sites+2)·Σ_f 5^{n_f}` (`h2Q3_margW_le`: `W = 26(m+1)·F·2^{3(|c|+2)}·
   Dm^{3|c|/F}`). Here `Ψ` bounds the prefix
   counts and `NC` the class counts. It uses `h2Q3MargIn ≤ baseCount ≤ count` and
   `tags·Σ out ≤ Σ keys`.
2. `Ψ = F·(22(m+1))^ℓ·2^{|c|+2}·Dm^{|c|/F}` with `m = mid` (`catalog_length_le_done`,
   `UnitMatches`, `Sized`). `T ≤ (24(m+1))^F` and `NC ≤ (23(m+1))^{ℓF}`. For large `m` these
   give `T·NC·(Ψ+2)·W ≤ Dm^{ε/8}` and `(Ψ+1)·W+F+1 ≤ Dm^{σ_e}`, by `hFε` and `hFσ`
   (split `ε/16` polylog + `ε/16` for `Dm^{4|c|/F}`, and `σ−σ/16` + `σ/16`).
3. `mixSlack_groupedCost_le` turns the bank term (pack, `η = ε/4`) and each entry's key term
   (inventory, `U+B ≤ U+B+Z(W−b−1) ≤ startup`) into `h2Env`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

open Classical in
/-- (instance level) The marg work against the bank volume and the key volume. -/
theorem h2Q3_work_le (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (hreq : ∀ z, D.request z < D.tags) (entC : ∀ τ, (G.fam τ).Cls → ℕ)
    (hSized : G.Sized) (Ψ NC : ℝ) (hΨ0 : 0 ≤ Ψ)
    (hΨ : ∀ τ c, (h2Q3MargCat (G.fam τ) (selPolicy C (sel τ)) c : ℝ) ≤ Ψ)
    (hNC : ∀ τ, (Fintype.card (G.fam τ).Cls : ℝ) ≤ NC) (W : ℝ)
    (hW0 : 0 ≤ W) (hW : ∀ τ, (h2Q3MargW (G.fam τ) (h2QSites x hp) : ℝ) ≤ W) :
    (h2Q3MargWork C G sel smp (h2Q3Owner C G sel smp hreq entC) : ℝ) ≤
      T*NC*((Ψ+2)*W)*((D.tags : ℝ)*D.cols*D.count) +
        ((Ψ+1)*W+F+1)*((∑ g, ((h2Q3Owner C G sel smp hreq entC).keys g : ℝ))*D.cols) := by
  set O := h2Q3Owner C G sel smp hreq entC with hO
  have hOut := h2Q3_out_le_keys C G sel smp hreq entC
  rw [← hO] at hOut
  set filt : ∀ τ, Finset (G.fam τ).Cls :=
    fun τ => Finset.univ.filter (fun c => (G.fam τ).ValidCls D.anchor c) with hfilt
  set out : ∀ τ, (G.fam τ).Cls → ℕ :=
    fun τ c => h2Q3MargOut (G.fam τ) (selPolicy C (sel τ)) (smp τ) c with hout
  set So : ℝ := ∑ τ, ∑ c ∈ filt τ, (out τ c : ℝ) with hSo
  have hOutR : So*D.tags ≤ ∑ g, (O.keys g : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr hOut
    push_cast at this
    exact this
  have hk0 : (0 : ℝ) ≤ D.count := Nat.cast_nonneg _
  have hTerm : ∀ τ, ∀ c ∈ filt τ,
      (((h2Q3MargCat (G.fam τ) (selPolicy C (sel τ)) c+1)*
        max (h2Q3MargIn (G.fam τ) c) (out τ c)+D.count : ℕ) : ℝ) ≤
      (Ψ+2)*D.count+(Ψ+1)*(out τ c : ℝ) := by
    intro τ c hc
    have hv := (Finset.mem_filter.mp hc).2
    have h1 : (h2Q3MargIn (G.fam τ) c : ℝ) ≤ D.count := by
      exact_mod_cast (h2Q3MargIn_le_baseCount _ _ c hv).trans (hSized.2.2.1 τ)
    have h2 := hΨ τ c
    have ho : (0 : ℝ) ≤ out τ c := Nat.cast_nonneg _
    have ha : (0 : ℝ) ≤ h2Q3MargCat (G.fam τ) (selPolicy C (sel τ)) c := Nat.cast_nonneg _
    have hmax : ((max (h2Q3MargIn (G.fam τ) c) (out τ c) : ℕ) : ℝ) ≤ D.count+out τ c := by
      rw [Nat.cast_max]
      exact max_le (by linarith) (by linarith)
    have hm0 : (0 : ℝ) ≤ ((max (h2Q3MargIn (G.fam τ) c) (out τ c) : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast
    push_cast at hmax hm0
    nlinarith
  have hS1 : ((∑ τ, ∑ c ∈ filt τ, ((h2Q3MargCat (G.fam τ) (selPolicy C (sel τ)) c+1)*
        max (h2Q3MargIn (G.fam τ) c) (out τ c)+D.count) : ℕ) : ℝ) ≤
      T*NC*(Ψ+2)*D.count+(Ψ+1)*So := by
    push_cast
    have hsum : ∀ τ, (∑ c ∈ filt τ, (((h2Q3MargCat (G.fam τ) (selPolicy C (sel τ)) c : ℝ)+1)*
        (max (h2Q3MargIn (G.fam τ) c : ℝ) (out τ c : ℝ))+D.count)) ≤
        NC*(Ψ+2)*D.count+(Ψ+1)*∑ c ∈ filt τ, (out τ c : ℝ) := by
      intro τ
      have h := Finset.sum_le_sum fun c hc => by
        have := hTerm τ c hc
        push_cast at this
        exact this
      refine h.trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      have hcard : ((filt τ).card : ℝ) ≤ NC :=
        (by exact_mod_cast (Finset.card_filter_le _ _) :
          ((filt τ).card : ℝ) ≤ (Finset.univ : Finset (G.fam τ).Cls).card).trans
          (by rw [Finset.card_univ]; exact hNC τ)
      have : (0 : ℝ) ≤ (Ψ+2)*D.count := by positivity
      nlinarith
    refine (Finset.sum_le_sum fun τ _ => hsum τ).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    rw [hSo]
    nlinarith
  have hS1W : ((∑ τ, ∑ c ∈ filt τ, ((h2Q3MargCat (G.fam τ) (selPolicy C (sel τ)) c+1)*
        max (h2Q3MargIn (G.fam τ) c) (out τ c)+D.count)*h2Q3MargW (G.fam τ) (h2QSites x hp) : ℕ) : ℝ) ≤
      W*((∑ τ, ∑ c ∈ filt τ, ((h2Q3MargCat (G.fam τ) (selPolicy C (sel τ)) c+1)*
        max (h2Q3MargIn (G.fam τ) c) (out τ c)+D.count) : ℕ) : ℝ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hW τ) (by positivity)
  simp only [hfilt, hout] at hS1 hS1W
  simp only [hSo, hfilt, hout] at hOutR
  have hTC : (0 : ℝ) ≤ (D.tags : ℝ)*D.cols := by positivity
  have hcols : (0 : ℝ) ≤ D.cols := Nat.cast_nonneg _
  set A : ℝ := ((∑ τ, ∑ c ∈ Finset.univ.filter (fun c => (G.fam τ).ValidCls D.anchor c),
      ((h2Q3MargCat (G.fam τ) (selPolicy C (sel τ)) c+1)*
      max (h2Q3MargIn (G.fam τ) c) (h2Q3MargOut (G.fam τ) (selPolicy C (sel τ)) (smp τ) c)+D.count)
        : ℕ) : ℝ) with hA
  set AW : ℝ := ((∑ τ, ∑ c ∈ Finset.univ.filter (fun c => (G.fam τ).ValidCls D.anchor c),
      ((h2Q3MargCat (G.fam τ) (selPolicy C (sel τ)) c+1)*
      max (h2Q3MargIn (G.fam τ) c) (h2Q3MargOut (G.fam τ) (selPolicy C (sel τ)) (smp τ) c)+D.count)*
        h2Q3MargW (G.fam τ) (h2QSites x hp) : ℕ) : ℝ) with hAW
  set Sout : ℝ := ∑ τ, ∑ c ∈ Finset.univ.filter (fun c => (G.fam τ).ValidCls D.anchor c),
      (h2Q3MargOut (G.fam τ) (selPolicy C (sel τ)) (smp τ) c : ℝ) with hSout
  have hOutR' : Sout*D.tags ≤ ∑ g, (O.keys g : ℝ) := hOutR
  have hS1' : A ≤ T*NC*(Ψ+2)*D.count+(Ψ+1)*Sout := hS1
  have hAWle : AW ≤ T*NC*((Ψ+2)*W)*D.count+(Ψ+1)*W*Sout := by
    have := mul_le_mul_of_nonneg_left hS1' hW0
    calc AW ≤ W*A := hS1W
      _ ≤ W*(T*NC*(Ψ+2)*D.count+(Ψ+1)*Sout) := this
      _ = _ := by ring
  have key : ((h2Q3MargWork C G sel smp O : ℕ) : ℝ) =
      AW*((D.tags : ℝ)*D.cols)+((F : ℝ)+1)*(∑ g, (O.keys g : ℝ))*D.cols := by
    unfold h2Q3MargWork
    rw [hAW]
    push_cast
    ring
  rw [key]
  have e1 := mul_le_mul_of_nonneg_right hAWle hTC
  have hPW : 0 ≤ (Ψ+1)*W := mul_nonneg (by linarith) hW0
  have e2 : (Ψ+1)*W*Sout*((D.tags : ℝ)*D.cols) ≤ (Ψ+1)*W*((∑ g, (O.keys g : ℝ))*D.cols) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hOutR' hcols) hPW
    calc (Ψ+1)*W*Sout*((D.tags : ℝ)*D.cols) = (Ψ+1)*W*(Sout*D.tags*D.cols) := by ring
      _ ≤ _ := this
  calc AW*((D.tags : ℝ)*D.cols)+((F : ℝ)+1)*(∑ g, (O.keys g : ℝ))*D.cols
      ≤ (T*NC*((Ψ+2)*W)*D.count+(Ψ+1)*W*Sout)*((D.tags : ℝ)*D.cols)+
          ((F : ℝ)+1)*(∑ g, (O.keys g : ℝ))*D.cols := by linarith
    _ = T*NC*((Ψ+2)*W)*((D.tags : ℝ)*D.cols*D.count)+(Ψ+1)*W*Sout*((D.tags : ℝ)*D.cols)+
          ((F : ℝ)+1)*(∑ g, (O.keys g : ℝ))*D.cols := by ring
    _ ≤ T*NC*((Ψ+2)*W)*((D.tags : ℝ)*D.cols*D.count)+(Ψ+1)*W*((∑ g, (O.keys g : ℝ))*D.cols)+
          ((F : ℝ)+1)*(∑ g, (O.keys g : ℝ))*D.cols := by linarith
    _ = _ := by ring

/-- The two budgets are nonnegative (as in `menu_budgets_nonneg`). -/
theorem h2Q3_budgets_nonneg :
    0 ≤ savedHighProductStartupBudget ∧ 0 ≤ savedHighSparseReadBudget := by
  refine ⟨?_, ?_⟩
  · unfold savedHighProductStartupBudget
    exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ _)
  · unfold savedHighSparseReadBudget
    exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ _)

/-- Conversion of one priced volume to the envelope (`mixSlack_groupedCost_le` with `A = 1`,
no row term). -/
theorem h2Q3_conv {x : OracleInst} [NeZero x.p] (hp : 0 < x.p) (hn2 : 2 ≤ x.n)
    (hS : x.s = fullFoldWitnessBlock x.n) (cost Cs' y δ st : ℝ) (hCs' : 0 < Cs') (hy : 0 ≤ y)
    (hδ : 0 ≤ δ) (hcap : δ+y ≤ 1/10^10) (hst : 0 ≤ st+δ) (hstB : st ≤ savedHighProductStartupBudget)
    (hcost : cost ≤ Cs'*((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)*x.p*
      ((2 : ℝ)^(2*mid x hp : ℕ))^(y-savedHighProductPrimeGain)*((2 : ℝ)^(2*mid x hp : ℕ))^(st+δ)) :
    cost ≤ (2*Cs'+128)*(h2Env (foldedScratchOracleTask.pars x) : ℝ) := by
  set pars := foldedScratchOracleTask.pars x with hpars
  have hn1 : 1 ≤ x.n := by omega
  have hnR : (1 : ℝ) ≤ x.n := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) < x.n := by exact_mod_cast (show 1 < x.n by omega)
  have hpR : (0 : ℝ) < x.p := by exact_mod_cast hp
  have ePN : parN pars = x.n := rfl
  have ePP : parP pars = x.p := rfl
  have hPhase : 0 ≤ h2Phase pars := by
    unfold h2Phase
    rw [ePN, ePP]
    exact Real.logb_nonneg hn1R (by exact_mod_cast (show 1 ≤ x.p by omega))
  have hP : (x.p : ℝ) ≤ 1*(x.n : ℝ)^(h2Phase pars) := by
    unfold h2Phase
    rw [ePN, ePP, one_mul, Real.rpow_logb (by linarith) (by linarith) hpR]
  have hS0 : 0 < x.s := by rw [hS]; exact (fullFoldWitnessBlock_bounds hn1).2.2.1
  have hreq : (0 : ℝ) < ((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ) := by
    have : 0 < walshNativeBlockCount x.n x.s := by
      unfold walshNativeBlockCount
      exact Nat.div_pos (by omega) hS0
    exact_mod_cast Nat.mul_pos (Nat.mul_pos this (by omega)) (by omega)
  have hD : (0 : ℝ) < (2 : ℝ)^(2*mid x hp : ℕ) := by positivity
  have hUs : 0 < Cs'*((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)*x.p*
      ((2 : ℝ)^(2*mid x hp : ℕ))^(y-savedHighProductPrimeGain) := by
    have := Real.rpow_pos_of_pos hD (y-savedHighProductPrimeGain)
    positivity
  have hB := h2Q3_budgets_nonneg
  have h := mixSlack_groupedCost_le (cost := cost) hp 0 (h2Phase pars) 1 st 0 δ y 0 Cs' _ 0 1 hn1 hS
    hPhase le_rfl hP hCs'.le zero_le_one hy le_rfl (by linarith) hUs hst (by linarith) hstB hB.2
    le_rfl (by simp only [Real.rpow_zero, mul_one]; positivity) (by simpa using hcost)
  have hSl : (0 : ℝ) ≤ h2EnvSlack := by unfold h2EnvSlack; norm_num
  have e1 : (x.n : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars)) ≤
      (x.n : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars)+h2EnvSlack) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
  have e2 : (x.n : ℝ)^(savedHighSparsePerTrialReadExponent (h2Phase pars)) ≤
      (x.n : ℝ)^(savedHighSparsePerTrialReadExponent (h2Phase pars)+h2EnvSlack) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
  have hEnv := (Nat.le_ceil _).trans (h2Env_ceil_le pars)
  rw [ePN] at hEnv
  have p1 : (0 : ℝ) ≤ (x.n : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars)) := by
    positivity
  have p2 : (0 : ℝ) ≤ (x.n : ℝ)^(savedHighSparsePerTrialReadExponent (h2Phase pars)) := by
    positivity
  nlinarith

/-- `Dm^t = 2^{2m·t}`. -/
theorem h2Q3_Dm_rpow (m : ℕ) (t : ℝ) :
    ((2 : ℝ)^(2*m : ℕ))^t = (2 : ℝ)^(2*(m : ℝ)*t) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  push_cast
  ring_nf

/-- Prefix counts: `cat ≤ F·(22(m+1))^ℓ·2^{|c|+2}·2^{2m·|c|/F}`. -/
theorem h2Q3_cat_le (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (hSized : G.Sized)
    (hUM : ∀ τ, UnitMatches C (G.fam τ) D.anchor) (τ : Fin T) (pol : (G.fam τ).Policy)
    (c : (G.fam τ).Cls) :
    (h2Q3MargCat (G.fam τ) pol c : ℝ) ≤
      F*(22*((mid x hp : ℝ)+1))^C.g.sizes.length*(2 : ℝ)^(|(C.g.c : ℝ)|+2)*
        (2 : ℝ)^(2*(mid x hp : ℝ)*(|(C.g.c : ℝ)|/F)) := by
  obtain ⟨hLen,-,-,hN,hH⟩ := hUM τ
  set m : ℝ := (mid x hp : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  set cc : ℝ := |(C.g.c : ℝ)| with hcc
  have hcc0 : 0 ≤ cc := abs_nonneg _
  have hmass : ((G.fam τ).mass : ℝ) = 2*m := by
    rw [hSized.2.1 τ]
    push_cast
    ring
  have hnmax : ((G.fam τ).nmax : ℝ) ≤ 22*m+2 := by
    have := hSized.2.2.2 τ
    have h2 : ((G.fam τ).nmax : ℝ) ≤ 11*((G.fam τ).mass : ℝ)+2 := by exact_mod_cast this
    rw [hmass] at h2
    linarith
  have hunit : ∀ f : Fin F,
      (Fintype.card ((G.fam τ).uact pol c f).Pre : ℝ) ≤
        (22*(m+1))^C.g.sizes.length*(2 : ℝ)^(cc+2)*(2 : ℝ)^(2*m*(cc/F)) := by
    intro f
    have hFpos : (0 : ℝ) < F := by exact_mod_cast (Nat.zero_lt_of_lt f.isLt)
    have h1 := h2Q3_pre_card_le ((G.fam τ).uact pol c f)
    set U := (G.fam τ).U f with hU
    have hL : U.L+1 = C.g.sizes.length := by rw [hU, (G.fam τ).hL f]; exact hLen
    have hn : (U.n : ℝ) ≤ 22*m+2 := by
      have : U.n ≤ (G.fam τ).nmax := (G.fam τ).hn f
      have : (U.n : ℝ) ≤ (G.fam τ).nmax := by exact_mod_cast this
      linarith
    have hbase : ((U.n : ℝ)+2)^U.L ≤ (22*(m+1))^C.g.sizes.length := by
      calc ((U.n : ℝ)+2)^U.L ≤ (22*(m+1))^U.L :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ (22*(m+1))^C.g.sizes.length :=
            pow_le_pow_right₀ (by nlinarith) (by omega)
    have hh : (U.h : ℝ) ≤ 2*m/F+1 := by
      have hs : ∑ _f' : Fin F, (U.h : ℝ) ≤ ∑ f' : Fin F, ((((G.fam τ).U f').h : ℝ)+1) :=
        Finset.sum_le_sum fun f' _ => by exact_mod_cast hH f f'
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hs
      have hm' : ∑ f' : Fin F, (((G.fam τ).U f').h : ℝ) = 2*m := by
        rw [← hmass]
        unfold Mix.UnitFam.mass
        push_cast
        rfl
      rw [hm'] at hs
      rw [div_add_one hFpos.ne', le_div_iff₀ hFpos]
      linarith
    have hnc : (U.n : ℝ) ≤ cc+2+2*m*(cc/F) :=
      umfix_n_upper (U.n : ℝ) (C.g.c : ℝ) ((G.fam τ).mass : ℝ) m F hFpos (by positivity) hmass (hN f)
    have hpow : (2 : ℝ)^U.n ≤ (2 : ℝ)^(cc+2)*(2 : ℝ)^(2*m*(cc/F)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc (Fintype.card ((G.fam τ).uact pol c f).Pre : ℝ) ≤ ((U.n : ℝ)+2)^U.L*2^U.n := h1
      _ ≤ (22*(m+1))^C.g.sizes.length*((2 : ℝ)^(cc+2)*(2 : ℝ)^(2*m*(cc/F))) :=
          mul_le_mul hbase hpow (by positivity) (by positivity)
      _ = _ := by ring
  unfold h2Q3MargCat
  push_cast
  refine (Finset.sum_le_sum fun f _ => hunit f).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf
  rfl

/-- Class counts: `#Cls ≤ (23(m+1))^{ℓF}`. -/
theorem h2Q3_ncls_le (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (hSized : G.Sized)
    (hUM : ∀ τ, UnitMatches C (G.fam τ) D.anchor) (τ : Fin T) :
    (Fintype.card (G.fam τ).Cls : ℝ) ≤ (23*((mid x hp : ℝ)+1))^(C.g.sizes.length*F) := by
  have hLen := (hUM τ).1
  have hmass : ((G.fam τ).mass : ℝ) = 2*(mid x hp : ℝ) := by
    rw [hSized.2.1 τ]
    push_cast
    ring
  have hnmax : ((G.fam τ).nmax : ℝ)+1 ≤ 23*((mid x hp : ℝ)+1) := by
    have h2 : ((G.fam τ).nmax : ℝ) ≤ 11*((G.fam τ).mass : ℝ)+2 := by exact_mod_cast hSized.2.2.2 τ
    rw [hmass] at h2
    have : (0 : ℝ) ≤ mid x hp := Nat.cast_nonneg _
    linarith
  simp only [Mix.UnitFam.Cls, Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [← pow_mul, ← hLen, mul_comm]
  exact pow_le_pow_left₀ (by positivity) hnmax _

/-- Partitions: `T ≤ (24(m+1))^F`. -/
theorem h2Q3_T_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (hSized : G.Sized)
    (hI : @Fintype.card D.I D.fin ≤ h2QSites x hp) :
    (T : ℝ) ≤ (24*((mid x hp : ℝ)+1))^F := by
  have h1 := hSized.1
  have hs := h2Q3_sites_le x hp
  have hm : (0 : ℝ) ≤ mid x hp := Nat.cast_nonneg _
  have hI' : (@Fintype.card D.I D.fin : ℝ) ≤ 24*((mid x hp : ℝ)+1) :=
    (by exact_mod_cast hI : (@Fintype.card D.I D.fin : ℝ) ≤ h2QSites x hp).trans hs
  have hmax : (max 1 (@Fintype.card D.I D.fin : ℝ)) ≤ 24*((mid x hp : ℝ)+1) :=
    max_le (by linarith) hI'
  refine h1.trans ?_
  calc (max 1 (@Fintype.card D.I D.fin : ℝ))^(F-1) ≤ (24*((mid x hp : ℝ)+1))^(F-1) :=
        pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hmax _
    _ ≤ (24*((mid x hp : ℝ)+1))^F := pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)

/-- Overhead factor: `(sites+2)·Σ_f 5^{n_f} ≤ 26(m+1)·F·2^{3(|c|+2)}·2^{2m·3|c|/F}`. -/
theorem h2Q3_margW_le (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (hSized : G.Sized)
    (hUM : ∀ τ, UnitMatches C (G.fam τ) D.anchor) (τ : Fin T) :
    (h2Q3MargW (G.fam τ) (h2QSites x hp) : ℝ) ≤
      26*((mid x hp : ℝ)+1)*F*(2 : ℝ)^(3*(|(C.g.c : ℝ)|+2))*
        (2 : ℝ)^(2*(mid x hp : ℝ)*(3*(|(C.g.c : ℝ)|/F))) := by
  obtain ⟨-,-,-,hN,hH⟩ := hUM τ
  set m : ℝ := (mid x hp : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  set cc : ℝ := |(C.g.c : ℝ)| with hcc
  have hcc0 : 0 ≤ cc := abs_nonneg _
  have hmass : ((G.fam τ).mass : ℝ) = 2*m := by
    rw [hSized.2.1 τ]
    push_cast
    ring
  have hunit : ∀ f : Fin F, (5 : ℝ)^((G.fam τ).U f).n ≤
      (2 : ℝ)^(3*(cc+2))*(2 : ℝ)^(2*m*(3*(cc/F))) := by
    intro f
    have hFpos : (0 : ℝ) < F := by exact_mod_cast (Nat.zero_lt_of_lt f.isLt)
    set U := (G.fam τ).U f with hU
    have hh : (U.h : ℝ) ≤ 2*m/F+1 := by
      have hs : ∑ _f' : Fin F, (U.h : ℝ) ≤ ∑ f' : Fin F, ((((G.fam τ).U f').h : ℝ)+1) :=
        Finset.sum_le_sum fun f' _ => by exact_mod_cast hH f f'
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hs
      have hm' : ∑ f' : Fin F, (((G.fam τ).U f').h : ℝ) = 2*m := by
        rw [← hmass]
        unfold Mix.UnitFam.mass
        push_cast
        rfl
      rw [hm'] at hs
      rw [div_add_one hFpos.ne', le_div_iff₀ hFpos]
      linarith
    have hnc : (U.n : ℝ) ≤ cc+2+2*m*(cc/F) :=
      umfix_n_upper (U.n : ℝ) (C.g.c : ℝ) ((G.fam τ).mass : ℝ) m F hFpos (by positivity) hmass (hN f)
    have h58 : (5 : ℝ)^U.n ≤ (2 : ℝ)^(3*(U.n : ℝ)) := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
      have e : (2 : ℝ)^(3 : ℝ) = 8 := by norm_num
      rw [e]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    refine h58.trans ?_
    rw [← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hsites : ((h2QSites x hp : ℕ) : ℝ)+2 ≤ 26*(m+1) := by
    have := h2Q3_sites_le x hp
    linarith
  unfold h2Q3MargW
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sum]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  have hsum : ∑ f : Fin F, (5 : ℝ)^((G.fam τ).U f).n ≤
      F*((2 : ℝ)^(3*(cc+2))*(2 : ℝ)^(2*m*(3*(cc/F)))) := by
    refine (Finset.sum_le_sum fun f _ => hunit f).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hs0 : (0 : ℝ) ≤ ∑ f : Fin F, (5 : ℝ)^((G.fam τ).U f).n := by positivity
  calc (((h2QSites x hp : ℕ) : ℝ)+2)*∑ f : Fin F, (5 : ℝ)^((G.fam τ).U f).n
      ≤ (26*(m+1))*(F*((2 : ℝ)^(3*(cc+2))*(2 : ℝ)^(2*m*(3*(cc/F))))) :=
        mul_le_mul hsites hsum hs0 (by positivity)
    _ = _ := by ring

/-- `h2Q3O_margCost`. -/
theorem h2Q3O_margCost_done : stub_pi% @h2Q3O_margCost.stmt := by
  intro C Cp Cs M F Nh ε hCost hε hε1 hFε hFσ
  unfold h2Q3MargConst at hFε hFσ
  set cc : ℝ := |(C.g.c : ℝ)| with hcc
  set ℓ : ℕ := C.g.sizes.length with hℓ
  have hcc0 : 0 ≤ cc := abs_nonneg _
  have hFpos : (0 : ℝ) < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · rw [h] at hFε
      simp only [CharP.cast_eq_zero, mul_zero] at hFε
      linarith
    · exact_mod_cast h
  have hcF : ∀ t : ℝ, 64*(cc+1) ≤ t*F → cc/F ≤ t/64 := by
    intro t ht
    rw [div_le_iff₀ hFpos]
    nlinarith
  set B2 : ℝ := (F : ℝ)*22^ℓ*(2 : ℝ)^(cc+2) with hB2
  have hB20 : 0 ≤ B2 := by positivity
  set V : ℝ := 26*(F : ℝ)*(2 : ℝ)^(3*(cc+2)) with hV
  have hV0 : 0 ≤ V := by positivity
  set K1 : ℝ := (24 : ℝ)^F*(23 : ℝ)^(ℓ*F)*(B2+2)*V with hK1
  set K2 : ℝ := (B2+1)*V+F+1 with hK2
  obtain ⟨M1,hM1⟩ := h2Q3_poly_le_two_pow K1 (F+ℓ*F+ℓ+1) (s := 2*(ε/8-ε/16)) (by linarith)
  have hσ : ∀ π : Fin M.entries.length,
      0 < 2*((M.entries.get π).σ-(M.entries.get π).σ/16) :=
    fun π => by have := (M.entries.get π).hσ; linarith
  choose Mσ hMσ using fun π => h2Q3_poly_le_two_pow K2 (ℓ+1) (hσ π)
  obtain ⟨N1,hN1⟩ := h2Q3_mid_large (max M1 (Finset.univ.sup Mσ))
  set KMr : ℝ := (2*(|Cs|+1)+128)+
    ∑ π : Fin M.entries.length, (2*(|(M.entries.get π).base.Cs|+1)+128) with hKMr
  refine ⟨⌈KMr⌉₊,max N1 2,?_⟩
  intro x _ hp D hc hI T G hSized hNh hUM hPack sel hPol smp hSmp entC hDom hreq hReg
  set pars := foldedScratchOracleTask.pars x with hpars
  have hRegM : h2Regular M.N pars := h2Regular_mono (le_max_left _ _) hReg
  obtain ⟨hNn,hSblk,-,-⟩ := hReg
  have hS : x.s = fullFoldWitnessBlock x.n := hSblk
  have hNn' : max M.N (max N1 2) ≤ x.n := hNn
  have hnN1 : N1 ≤ x.n := by omega
  have hn2 : 2 ≤ x.n := by omega
  have hmM := hN1 x hp hnN1 hS
  set m : ℕ := mid x hp with hm
  set Dm : ℝ := (2 : ℝ)^(2*m : ℕ) with hDm
  have hDm1 : 1 ≤ Dm := one_le_pow₀ (by norm_num)
  set O := h2Q3Owner C G sel smp hreq entC with hO
  have hInv := hCost D hc G hSized hNh hUM hPack sel hPol smp hSmp entC hDom hreq hRegM
  obtain ⟨hEnt,hPer,-⟩ := hInv
  obtain ⟨-,hcolsU,-,-,hBank,-⟩ := hPack
  set reqs : ℝ := ((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ) with hreqs
  have hreqs0 : 0 ≤ reqs := Nat.cast_nonneg _
  have hp0 : (0 : ℝ) ≤ x.p := Nat.cast_nonneg _
  -- the instance-level bound
  set a : ℝ := (m : ℝ)+1 with ha
  have ha1 : 1 ≤ a := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg _; linarith
  set E : ℝ := (2 : ℝ)^(2*(m : ℝ)*(cc/F)) with hE
  have hE1 : 1 ≤ E := Real.one_le_rpow (by norm_num) (by positivity)
  set Ψ : ℝ := F*(22*a)^ℓ*(2 : ℝ)^(cc+2)*E with hΨ
  have hΨ0 : 0 ≤ Ψ := by positivity
  have hcat : ∀ τ c, (h2Q3MargCat (G.fam τ) (selPolicy C (sel τ)) c : ℝ) ≤ Ψ :=
    fun τ c => h2Q3_cat_le C G hSized hUM τ _ c
  set E3 : ℝ := (2 : ℝ)^(2*(m : ℝ)*(3*(cc/F))) with hE3
  have hE31 : 1 ≤ E3 := Real.one_le_rpow (by norm_num) (by positivity)
  set W : ℝ := 26*a*F*(2 : ℝ)^(3*(cc+2))*E3 with hWdef
  have hW0 : 0 ≤ W := by positivity
  have hWV : W = V*a*E3 := by rw [hWdef, hV]; ring
  have hW := h2Q3_work_le C G sel smp hreq entC hSized Ψ _ hΨ0 hcat
    (h2Q3_ncls_le C G hSized hUM) W hW0 (fun τ => h2Q3_margW_le C G hSized hUM τ)
  have hEE : E*E3 = (2 : ℝ)^(2*(m : ℝ)*(4*(cc/F))) := by
    rw [hE, hE3, ← Real.rpow_add (by norm_num)]
    ring_nf
  have hEE1 : 1 ≤ E*E3 := one_le_mul_of_one_le_of_one_le hE1 hE31
  have hT := h2Q3_T_le G hSized hI
  rw [← hO] at hW
  -- absorption
  have hΨa : Ψ ≤ B2*a^ℓ*E := by
    rw [hΨ, hB2, mul_pow]
    ring_nf
    rfl
  have hA1 : (T : ℝ)*(23*a)^(ℓ*F)*((Ψ+2)*W) ≤ Dm^(ε/8) := by
    have hK : K1*a^(F+ℓ*F+ℓ+1) ≤ (2 : ℝ)^(2*(ε/8-ε/16)*(m : ℝ)) :=
      hM1 m (le_trans (le_max_left _ _) hmM)
    have hEε : E*E3 ≤ (2 : ℝ)^(2*(m : ℝ)*(ε/16)) := by
      rw [hEE]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have := hcF ε hFε
      linarith
    have hstep : (T : ℝ)*(23*a)^(ℓ*F)*((Ψ+2)*W) ≤ K1*a^(F+ℓ*F+ℓ+1)*(E*E3) := by
      have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
      have h1 : Ψ+2 ≤ (B2+2)*a^ℓ*E := by
        have h1' : 1 ≤ a^ℓ*E := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha1) hE1
        have e : (B2+2)*a^ℓ*E = B2*a^ℓ*E+2*(a^ℓ*E) := by ring
        rw [e]
        linarith
      calc (T : ℝ)*(23*a)^(ℓ*F)*((Ψ+2)*W)
          ≤ (24*a)^F*(23*a)^(ℓ*F)*(((B2+2)*a^ℓ*E)*W) := by
            gcongr
        _ = K1*a^(F+ℓ*F+ℓ+1)*(E*E3) := by
            rw [hWV, hK1, mul_pow, mul_pow, pow_add, pow_add, pow_add]
            ring
    have e : Dm^(ε/8) = (2 : ℝ)^(2*(ε/8-ε/16)*(m : ℝ))*(2 : ℝ)^(2*(m : ℝ)*(ε/16)) := by
      rw [hDm, h2Q3_Dm_rpow, ← Real.rpow_add (by norm_num)]
      ring_nf
    rw [e]
    refine hstep.trans (mul_le_mul hK hEε (by positivity) (by positivity))
  have hA2 : ∀ π : Fin M.entries.length, (Ψ+1)*W+F+1 ≤ Dm^((M.entries.get π).σ) := by
    intro π
    have hm2 : Mσ π ≤ m :=
      le_trans (Finset.le_sup (Finset.mem_univ π)) (le_trans (le_max_right _ _) hmM)
    have hK := hMσ π m hm2
    have hEσ : E*E3 ≤ (2 : ℝ)^(2*(m : ℝ)*((M.entries.get π).σ/16)) := by
      rw [hEE]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have := hcF _ (hFσ _ (List.get_mem M.entries π))
      linarith
    have hstep : (Ψ+1)*W+F+1 ≤ K2*a^(ℓ+1)*(E*E3) := by
      have hP : 1 ≤ a^(ℓ+1)*(E*E3) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha1) hEE1
      have h1 : Ψ+1 ≤ (B2+1)*a^ℓ*E := by
        have h1' : 1 ≤ a^ℓ*E := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha1) hE1
        have e : (B2+1)*a^ℓ*E = B2*a^ℓ*E+(a^ℓ*E) := by ring
        rw [e]
        linarith
      have h2 : (Ψ+1)*W ≤ ((B2+1)*a^ℓ*E)*W := mul_le_mul_of_nonneg_right h1 hW0
      have e2 : ((B2+1)*a^ℓ*E)*W = (B2+1)*V*(a^(ℓ+1)*(E*E3)) := by rw [hWV, pow_succ]; ring
      have hF1 : (0 : ℝ) ≤ F+1 := by positivity
      have h3 := mul_le_mul_of_nonneg_left hP hF1
      have e : K2*a^(ℓ+1)*(E*E3) = (B2+1)*V*(a^(ℓ+1)*(E*E3))+((F : ℝ)+1)*(a^(ℓ+1)*(E*E3)) := by
        rw [hK2]; ring
      rw [e]
      linarith
    have e : Dm^((M.entries.get π).σ) =
        (2 : ℝ)^(2*((M.entries.get π).σ-(M.entries.get π).σ/16)*(m : ℝ))*
          (2 : ℝ)^(2*(m : ℝ)*((M.entries.get π).σ/16)) := by
      rw [hDm, h2Q3_Dm_rpow, ← Real.rpow_add (by norm_num)]
      ring_nf
    rw [e]
    refine hstep.trans (mul_le_mul hK hEσ (by positivity) (by positivity))
  have hDm0 : 0 < Dm := by positivity
  -- the bank term
  have hbank0 : (0 : ℝ) ≤ (D.tags : ℝ)*D.cols*D.count := by positivity
  have hC1 : (T : ℝ)*(23*a)^(ℓ*F)*((Ψ+2)*W)*((D.tags : ℝ)*D.cols*D.count) ≤
      (2*(|Cs|+1)+128)*(h2Env pars : ℝ) := by
    refine h2Q3_conv hp hn2 hS _ (|Cs|+1) (ε/2) (ε/8) 0 (by positivity) (by linarith)
      (by linarith) (by linarith) (by linarith) h2Q3_budgets_nonneg.1 ?_
    have h1 : Dm^(ε/4-savedHighProductPrimeGain) ≤ Dm^(ε/2-savedHighProductPrimeGain) :=
      Real.rpow_le_rpow_of_exponent_le hDm1 (by linarith)
    have h2 : Cs ≤ |Cs|+1 := by linarith [le_abs_self Cs]
    have hX : 0 ≤ reqs*x.p*Dm^(ε/4-savedHighProductPrimeGain) := by positivity
    have hB' : (D.tags : ℝ)*D.cols*D.count ≤
        (|Cs|+1)*(reqs*x.p*Dm^(ε/2-savedHighProductPrimeGain)) := by
      calc (D.tags : ℝ)*D.cols*D.count ≤ Cs*reqs*x.p*Dm^(ε/4-savedHighProductPrimeGain) := hBank
        _ = Cs*(reqs*x.p*Dm^(ε/4-savedHighProductPrimeGain)) := by ring
        _ ≤ (|Cs|+1)*(reqs*x.p*Dm^(ε/4-savedHighProductPrimeGain)) :=
            mul_le_mul_of_nonneg_right h2 hX
        _ ≤ (|Cs|+1)*(reqs*x.p*Dm^(ε/2-savedHighProductPrimeGain)) := by gcongr
    calc (T : ℝ)*(23*a)^(ℓ*F)*((Ψ+2)*W)*((D.tags : ℝ)*D.cols*D.count)
        ≤ Dm^(ε/8)*((D.tags : ℝ)*D.cols*D.count) := mul_le_mul_of_nonneg_right hA1 hbank0
      _ ≤ Dm^(ε/8)*((|Cs|+1)*(reqs*x.p*Dm^(ε/2-savedHighProductPrimeGain))) :=
          mul_le_mul_of_nonneg_left hB' (by positivity)
      _ = (|Cs|+1)*reqs*x.p*Dm^(ε/2-savedHighProductPrimeGain)*Dm^(0+ε/8) := by
          rw [zero_add]
          ring
  -- the key terms, per menu entry
  have hC2 : ∀ π : Fin M.entries.length,
      ((Ψ+1)*W+F+1)*((∑ g ∈ Finset.univ.filter (fun g => O.entry g = π.val), (O.keys g : ℝ))*D.cols) ≤
        (2*(|(M.entries.get π).base.Cs|+1)+128)*(h2Env pars : ℝ) := by
    intro π
    obtain ⟨-,hKeys,-,-,-⟩ := hPer π
    have hUe : (M.entries.get π).base.U = M.U := M.hU _ (List.get_mem _ _)
    have he := (M.entries.get π).hσ
    have hcap := (M.entries.get π).hcap
    have hδ := (M.entries.get π).base.hδ
    have hZ := (M.entries.get π).base.hZ
    have hs := (M.entries.get π).base.hs
    refine h2Q3_conv hp hn2 hS _ (|(M.entries.get π).base.Cs|+1) (2*(M.entries.get π).σ)
      (M.entries.get π).base.δ
      ((M.entries.get π).base.U+(M.entries.get π).base.B+
        (M.entries.get π).base.Z*((M.entries.get π).base.W-(M.entries.get π).base.b-1))
      (by positivity) (by linarith) hδ.le (by linarith) (M.entries.get π).base.hStartPos
      (M.entries.get π).base.hStart ?_
    set σ := (M.entries.get π).σ
    set Ce := (M.entries.get π).base.Cs
    set Bx := (M.entries.get π).base.B
    set Ux := (M.entries.get π).base.U
    set Sk := ∑ g ∈ Finset.univ.filter (fun g => O.entry g = π.val), (O.keys g : ℝ)
    have hSk0 : 0 ≤ Sk := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hX : 0 ≤ reqs*x.p*Dm^(σ-savedHighProductPrimeGain)*Dm^Bx := by positivity
    have hSk' : Sk ≤ (|Ce|+1)*(reqs*x.p*Dm^(σ-savedHighProductPrimeGain)*Dm^Bx) := by
      calc Sk ≤ Ce*reqs*x.p*Dm^(σ-savedHighProductPrimeGain)*Dm^Bx := hKeys
        _ = Ce*(reqs*x.p*Dm^(σ-savedHighProductPrimeGain)*Dm^Bx) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [le_abs_self Ce]) hX
    have hcols : (D.cols : ℝ) ≤ Dm^Ux := by rw [hUe]; exact hcolsU
    have hcols0 : (0 : ℝ) ≤ D.cols := Nat.cast_nonneg _
    have hexp : Ux+Bx ≤ Ux+Bx+(M.entries.get π).base.Z*((M.entries.get π).base.W-
        (M.entries.get π).base.b-1)+(M.entries.get π).base.δ := by
      have := mul_nonneg hZ hs
      linarith
    calc ((Ψ+1)*W+F+1)*(Sk*D.cols) ≤ Dm^σ*(Sk*D.cols) :=
          mul_le_mul_of_nonneg_right (hA2 π) (mul_nonneg hSk0 hcols0)
      _ ≤ Dm^σ*(((|Ce|+1)*(reqs*x.p*Dm^(σ-savedHighProductPrimeGain)*Dm^Bx))*Dm^Ux) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hSk' hcols hcols0 (by positivity)) (by positivity)
      _ = (|Ce|+1)*reqs*x.p*Dm^(2*σ-savedHighProductPrimeGain)*Dm^(Ux+Bx) := by
          rw [Real.rpow_add hDm0, show 2*σ-savedHighProductPrimeGain =
            σ+(σ-savedHighProductPrimeGain) by ring, Real.rpow_add hDm0]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hDm1 hexp)
          (by positivity)
  -- assembly
  have hsplit : (∑ g, (O.keys g : ℝ)) = ∑ π : Fin M.entries.length,
      ∑ g ∈ Finset.univ.filter (fun g => O.entry g = π.val), (O.keys g : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range M.entries.length)
      (g := O.entry) (fun g _ => Finset.mem_range.mpr (hEnt g)), Finset.sum_range]
  have hW' : (h2Q3MargWork C G sel smp O : ℝ) ≤
      (T : ℝ)*(23*a)^(ℓ*F)*((Ψ+2)*W)*((D.tags : ℝ)*D.cols*D.count)+
        ((Ψ+1)*W+F+1)*((∑ g, (O.keys g : ℝ))*D.cols) := hW
  have hsum2 : ((Ψ+1)*W+F+1)*((∑ g, (O.keys g : ℝ))*D.cols) ≤
      ∑ π : Fin M.entries.length, (2*(|(M.entries.get π).base.Cs|+1)+128)*(h2Env pars : ℝ) := by
    rw [hsplit, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun π _ => hC2 π
  have hEnv0 : (0 : ℝ) ≤ h2Env pars := Nat.cast_nonneg _
  have hKMrE : KMr*(h2Env pars : ℝ) = (2*(|Cs|+1)+128)*(h2Env pars : ℝ)+
      ∑ π : Fin M.entries.length, (2*(|(M.entries.get π).base.Cs|+1)+128)*(h2Env pars : ℝ) := by
    rw [hKMr, add_mul, Finset.sum_mul]
  have hKMr0 : 0 ≤ KMr := by
    rw [hKMr]
    have : 0 ≤ ∑ π : Fin M.entries.length, (2*(|(M.entries.get π).base.Cs|+1)+128) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have : 0 ≤ |Cs| := abs_nonneg _
    linarith
  have h1 := hW'.trans (add_le_add hC1 hsum2)
  rw [← hKMrE] at h1
  have hc1 : KMr ≤ (⌈KMr⌉₊ : ℝ) := Nat.le_ceil KMr
  have h2 : KMr*(h2Env pars : ℝ) ≤ (⌈KMr⌉₊ : ℝ)*((h2Env pars : ℝ)+1) :=
    (mul_le_mul_of_nonneg_right hc1 hEnv0).trans
      (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have h3 : ((⌈KMr⌉₊*(h2Env pars+1) : ℕ) : ℝ) = (⌈KMr⌉₊ : ℝ)*((h2Env pars : ℝ)+1) := by
    push_cast
    ring
  exact (Nat.cast_le (α := ℝ)).mp ((h1.trans h2).trans (le_of_eq h3.symm))

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2q3nsel_cost`: the regular-set facts of a keys record and the inventory
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nsc_inv_aux {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    (hH : H2Q3NHyp C Q M ε) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (hF : F = Q.F) (hS : G.Sized)
    (hNh : ∀ τ f, Q.Nh ≤ ((G.fam τ).U f).h) (hUM : ∀ τ, UnitMatches C (G.fam τ) D.anchor)
    (hPack : H2MDictPack Q.U Q.Cp Q.Cs Q.η D) (sel : Sel C G) (entC : ∀ τ, (G.fam τ).Cls → ℕ)
    (smp : SmpAll C G sel) (hPol : H2Q3OPolGood C Nb M ε G sel entC)
    (hSmp : H2Q3OSmpGood C Nb G sel smp) (hregNb : h2Regular Nb (foldedScratchOracleTask.pars x))
    (hreq : ∀ z, D.request z < D.tags) :
    H2MInventory M (h2Q3Owner C G sel smp hreq entC) := by
  subst hF
  obtain ⟨hOC, hU, hη, -, -, -⟩ := hH
  rw [hU, hη] at hPack
  exact hOC D hc G hS hNh hUM hPack sel (fun τ c hv => ((hPol hregNb τ c hv).1))
    smp (fun τ => hSmp.2.2 hregNb τ) entC (fun τ c hv => (hPol hregNb τ c hv).2) hreq

theorem h2q3nsc_facts {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (hH : H2Q3NHyp C Q M ε) (k : H2Q3NKObj C x hp)
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live)
    (hreg : h2Regular (max Q.N (max Nb M.N)) (foldedScratchOracleTask.pars x)) :
    k.o.F = Q.F ∧ k.o.G.Sized ∧ (∀ τ f, Q.Nh ≤ ((k.o.G.fam τ).U f).h) ∧
    (∀ τ, UnitMatches C (k.o.G.fam τ) k.o.D.anchor) ∧ 0 < k.o.D.cols ∧
    @Fintype.card k.o.D.I k.o.D.fin ≤ h2QSites x hp ∧
    (∀ hreq : ∀ z, k.o.D.request z < k.o.D.tags,
      H2MInventory M (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC)) := by
  have hregQ : h2Regular Q.N (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (le_max_left _ _) hreg
  have hregNb : h2Regular Nb (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (le_trans (le_max_left _ _) (le_max_right _ _)) hreg
  obtain ⟨ho, -⟩ := hRec
  obtain ⟨-, -, -, hB, -, hPol, -, hSmp, -⟩ := ho
  obtain ⟨-, hD, -, -⟩ := hB
  obtain ⟨-, hNat, -, -, hReg⟩ := hD
  obtain ⟨hF, hS, hNh, hUM, hPack⟩ := hReg hregQ
  refine ⟨hF, hS, hNh, hUM, ?_, ?_, fun hreq => ?_⟩
  · obtain ⟨hcolsU, -⟩ := hPack
    have hpos : (0 : ℝ) < ((2 : ℝ)^(2*mid x hp : ℕ))^Q.U := by positivity
    have : (0 : ℝ) < k.o.D.cols := by linarith
    exact_mod_cast this
  · obtain ⟨ra, fra, dsc, geo, e, -⟩ := hNat
    have := @Fintype.card_congr _ _ k.o.D.fin _ e
    simp only [Fintype.card_fin] at this
    omega
  · exact h2q3nsc_inv_aux hH k.o.G hF hS hNh hUM hPack k.o.sel k.o.entC k.o.smp hPol hSmp hregNb hreq

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2q3nsel_cost`: the coefficient `CtxW+ScanW+1` is `Dm^{δ}` times a power of `sites+1`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nsc_ctx_le (F L nmax S ℓ : ℕ) (hF : F+1 ≤ S+1) (hL : L+2 ≤ ℓ+1)
    (hn : nmax+2 ≤ 11*(S+1)) :
    (F+1)*((F+1)*(L+2)*(nmax+2)+(S+L+2)^3) ≤ 12*(ℓ+1)^3*(S+1)^4 := by
  set a := ℓ+1 with ha
  set y := S+1 with hy
  have ha1 : 1 ≤ a := by omega
  have hy1 : 1 ≤ y := by omega
  have h1 : (F+1)*(L+2)*(nmax+2) ≤ y*a*(11*y) := Nat.mul_le_mul (Nat.mul_le_mul hF hL) hn
  have h2 : S+L+2 ≤ a*y := by
    have : S+L+2 ≤ S+a := by omega
    refine this.trans ?_
    nlinarith
  have h3 : (S+L+2)^3 ≤ (a*y)^3 := Nat.pow_le_pow_left h2 3
  have h4 : (F+1)*((F+1)*(L+2)*(nmax+2)+(S+L+2)^3) ≤ y*(y*a*(11*y)+(a*y)^3) :=
    Nat.mul_le_mul hF (Nat.add_le_add h1 h3)
  refine h4.trans ?_
  have e1 : a ≤ a^3 := by nlinarith [Nat.mul_le_mul ha1 ha1]
  have e2 : y^3 ≤ y^4 := Nat.pow_le_pow_right hy1 (by norm_num)
  have e3 : y*(y*a*(11*y)) = 11*(a*y^3) := by ring
  have e4 : y*((a*y)^3) = a^3*y^4 := by ring
  have e5 : a*y^3 ≤ a^3*y^4 := Nat.mul_le_mul e1 e2
  calc y*(y*a*(11*y)+(a*y)^3) = 11*(a*y^3)+a^3*y^4 := by rw [mul_add, e3, e4]
    _ ≤ 11*(a^3*y^4)+a^3*y^4 := by omega
    _ = 12*a^3*y^4 := by ring

theorem h2q3nsc_unit {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (hSized : G.Sized)
    (hUM : ∀ τ, UnitMatches C (G.fam τ) D.anchor) {ε : ℝ} (hε1 : ε ≤ 1/10^11)
    (hFε : h2Q3MargConst C ≤ ε*F) (τ : Fin T) (f : Fin F) :
    (25 : ℝ)^((G.fam τ).U f).n ≤
      (26*((mid x hp : ℝ)+1)*F*(2 : ℝ)^(3*(|(C.g.c : ℝ)|+2)))^2*
        ((2 : ℝ)^(2*mid x hp : ℕ))^((1 : ℝ)/(5*10^11)) := by
  have hW := h2Q3_margW_le C G hSized hUM τ
  set m : ℝ := (mid x hp : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  set cc : ℝ := |(C.g.c : ℝ)| with hcc
  have hcc0 : 0 ≤ cc := abs_nonneg _
  unfold h2Q3MargW at hW
  have hFpos : (0 : ℝ) < F := by exact_mod_cast f.pos
  have h5 : (5 : ℝ)^((G.fam τ).U f).n ≤
      26*(m+1)*F*(2 : ℝ)^(3*(cc+2))*(2 : ℝ)^(2*m*(3*(cc/F))) := by
    have hs : (5 : ℝ)^((G.fam τ).U f).n ≤ ∑ f' : Fin F, (5 : ℝ)^((G.fam τ).U f').n :=
      Finset.single_le_sum (f := fun f' => (5 : ℝ)^((G.fam τ).U f').n)
        (fun _ _ => by positivity) (Finset.mem_univ f)
    have hS2 : (1 : ℝ) ≤ ((h2QSites x hp : ℕ) : ℝ)+2 := by
      have : (0 : ℝ) ≤ ((h2QSites x hp : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hs0 : (0 : ℝ) ≤ ∑ f' : Fin F, (5 : ℝ)^((G.fam τ).U f').n := by positivity
    refine hs.trans (le_trans ?_ hW)
    push_cast
    nlinarith
  have h25 : (25 : ℝ)^((G.fam τ).U f).n = ((5 : ℝ)^((G.fam τ).U f).n)^2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h25]
  have hb0 : (0 : ℝ) ≤ (5 : ℝ)^((G.fam τ).U f).n := by positivity
  have h6 := pow_le_pow_left₀ hb0 h5 2
  refine h6.trans ?_
  have hcF : cc/F ≤ ε/64 := by
    rw [div_le_iff₀ hFpos]
    unfold h2Q3MargConst at hFε
    nlinarith
  have hexp : (2 : ℝ)^(2*m*(3*(cc/F)))*(2 : ℝ)^(2*m*(3*(cc/F))) ≤
      ((2 : ℝ)^(2*mid x hp : ℕ))^((1 : ℝ)/(5*10^11)) := by
    rw [← Real.rpow_add (by norm_num), h2Q3_Dm_rpow]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : 2*m*(3*(cc/F))+2*m*(3*(cc/F)) = 2*m*(6*(cc/F)) := by ring
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : (6 : ℝ)*(cc/F) ≤ 6*(ε/64) := by linarith
    have h7 : 6*(ε/64) ≤ 1/(5*10^11) := by
      have : ε ≤ 1/10^11 := hε1
      norm_num at this ⊢
      linarith
    linarith
  calc _ = (26*(m+1)*F*(2 : ℝ)^(3*(cc+2)))^2*((2 : ℝ)^(2*m*(3*(cc/F)))*(2 : ℝ)^(2*m*(3*(cc/F)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

theorem h2q3nsc_unit' {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (hSized : G.Sized)
    (hUM : ∀ τ, UnitMatches C (G.fam τ) D.anchor) {ε : ℝ} (hε1 : ε ≤ 1/10^11)
    (hFε : h2Q3MargConst C ≤ ε*F) (Y : ℝ) (hm1 : (mid x hp : ℝ)+1 ≤ Y) (hFY : (F : ℝ) ≤ Y)
    (τ : Fin T) (f : Fin F) :
    (25 : ℝ)^((G.fam τ).U f).n ≤
      676*((2 : ℝ)^(3*(|(C.g.c : ℝ)|+2)))^2*Y^4*
        ((2 : ℝ)^(2*mid x hp : ℕ))^((1 : ℝ)/(5*10^11)) := by
  have h := h2q3nsc_unit G hSized hUM hε1 hFε τ f
  refine h.trans ?_
  have hE0 : (0 : ℝ) ≤ (2 : ℝ)^(3*(|(C.g.c : ℝ)|+2)) := by positivity
  have hY0 : 0 ≤ Y := by
    have : (0 : ℝ) ≤ mid x hp := Nat.cast_nonneg _
    linarith
  have h1 : 26*((mid x hp : ℝ)+1)*F*(2 : ℝ)^(3*(|(C.g.c : ℝ)|+2)) ≤
      26*Y*Y*(2 : ℝ)^(3*(|(C.g.c : ℝ)|+2)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hm1 (by norm_num)) hFY
      (by positivity) (mul_nonneg (by norm_num) hY0)) hE0
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  have hD0 : (0 : ℝ) ≤ ((2 : ℝ)^(2*mid x hp : ℕ))^((1 : ℝ)/(5*10^11)) := by positivity
  calc _ ≤ (26*Y*Y*(2 : ℝ)^(3*(|(C.g.c : ℝ)|+2)))^2*
        ((2 : ℝ)^(2*mid x hp : ℕ))^((1 : ℝ)/(5*10^11)) :=
        mul_le_mul_of_nonneg_right h2 hD0
    _ = _ := by ring

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2q3nsel_cost`: the coefficient bound
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The constant of the coefficient bound. -/
def h2q3nscB1 (C : MixCert) : ℝ :=
  12*((C.g.sizes.length : ℝ)+1)^3+
    3*(676*((2 : ℝ)^(3*(|(C.g.c : ℝ)|+2)))^2)*((C.g.sizes.length : ℝ)+1)+1

theorem h2q3nsc_two_m_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    2*mid x hp ≤ h2QSites x hp := by
  unfold h2QSites; omega

theorem h2q3nsc_scan_bound {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) (hT0 : 0 < o.T) (X Y a : ℝ) (hY : 0 ≤ Y) (ha : 0 ≤ a) (hX : 0 ≤ X)
    (hunit : ∀ τ f, (25 : ℝ)^((o.G.fam τ).U f).n ≤ X)
    (hnY : ∀ τ f, (((o.G.fam τ).U f).n : ℝ)+1 ≤ Y) (hLa : (o.L : ℝ)+2 ≤ a) (hFY : (o.F : ℝ) ≤ Y) :
    ((h2Q3NScanW o : ℕ) : ℝ) ≤ Y*(3*X*Y*a) := by
  unfold h2Q3NScanW
  obtain ⟨τ, -, hτ⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin o.T))
    ⟨⟨0, hT0⟩, Finset.mem_univ _⟩
    (fun τ : Fin o.T => ∑ f, (5^((o.G.fam τ).U f).n+5^((o.G.fam τ).U f).n*
      5^((o.G.fam τ).U f).n+1)*(((o.G.fam τ).U f).n+1)*(o.L+2))
  rw [hτ]
  push_cast
  have hterm : ∀ f : Fin o.F, ((5 : ℝ)^((o.G.fam τ).U f).n+(5 : ℝ)^((o.G.fam τ).U f).n*
      (5 : ℝ)^((o.G.fam τ).U f).n+1)*((((o.G.fam τ).U f).n : ℝ)+1)*((o.L : ℝ)+2) ≤
      3*X*Y*a := by
    intro f
    have h25 : (25 : ℝ)^((o.G.fam τ).U f).n =
        (5 : ℝ)^((o.G.fam τ).U f).n*(5 : ℝ)^((o.G.fam τ).U f).n := by
      rw [← mul_pow]; norm_num
    have hp5 : (5 : ℝ)^((o.G.fam τ).U f).n ≤ (25 : ℝ)^((o.G.fam τ).U f).n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h1 : (1 : ℝ) ≤ (25 : ℝ)^((o.G.fam τ).U f).n := one_le_pow₀ (by norm_num)
    have hb1 : ((5 : ℝ)^((o.G.fam τ).U f).n+(5 : ℝ)^((o.G.fam τ).U f).n*
        (5 : ℝ)^((o.G.fam τ).U f).n+1) ≤ 3*X := by
      rw [← h25]
      have := hunit τ f
      linarith
    have hpos : (0 : ℝ) ≤ 3*X := by linarith
    have hn0 : (0 : ℝ) ≤ (((o.G.fam τ).U f).n : ℝ)+1 := by positivity
    exact mul_le_mul (mul_le_mul hb1 (hnY τ f) hn0 hpos) hLa (by linarith) (mul_nonneg hpos hY)
  calc _ ≤ ∑ _f : Fin o.F, 3*X*Y*a := Finset.sum_le_sum fun f _ => hterm f
    _ = (o.F : ℝ)*(3*X*Y*a) := by simp
    _ ≤ Y*(3*X*Y*a) := mul_le_mul_of_nonneg_right hFY (by positivity)

theorem h2q3nsc_ctx_bound {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) (ℓ : ℕ) (hFS : o.F ≤ h2QSites x hp) (hL : o.L+1 ≤ ℓ)
    (hnmax : o.nmax+2 ≤ 11*(h2QSites x hp+1)) :
    ((h2Q3NCtxW o : ℕ) : ℝ) ≤ 12*((ℓ : ℝ)+1)^3*((h2QSites x hp : ℝ)+1)^4 := by
  have := h2q3nsc_ctx_le o.F o.L o.nmax (h2QSites x hp) ℓ (by omega) (by omega) hnmax
  have h' : ((h2Q3NCtxW o : ℕ) : ℝ) ≤ ((12*(ℓ+1)^3*(h2QSites x hp+1)^4 : ℕ) : ℝ) := by
    exact_mod_cast (by unfold h2Q3NCtxW; exact this)
  rw [show ((12*(ℓ+1)^3*(h2QSites x hp+1)^4 : ℕ) : ℝ) =
    12*((ℓ : ℝ)+1)^3*((h2QSites x hp : ℝ)+1)^4 by push_cast; ring] at h'
  exact h'

theorem h2q3nsc_assemble (ctx scan : ℝ) (Y a Xc Dm : ℝ) (hY1 : 1 ≤ Y) (ha1 : 1 ≤ a)
    (hXc0 : 0 ≤ Xc) (hDm1 : 1 ≤ Dm) (hctx : ctx ≤ 12*a^3*Y^4)
    (hscan : scan ≤ Y*(3*(Xc*Y^4*Dm)*Y*a)) :
    ctx+scan+1 ≤ (12*a^3+3*Xc*a+1)*Y^6*Dm := by
  have hY6 : Y^4 ≤ Y^6*Dm := by
    calc Y^4 ≤ Y^6 := pow_le_pow_right₀ hY1 (by norm_num)
      _ = Y^6*1 := (mul_one _).symm
      _ ≤ Y^6*Dm := mul_le_mul_of_nonneg_left hDm1 (by positivity)
  have hY61 : 1 ≤ Y^6*Dm := by
    have : 1 ≤ Y^6 := one_le_pow₀ hY1
    nlinarith
  have hctx' : ctx ≤ 12*a^3*(Y^6*Dm) :=
    hctx.trans (mul_le_mul_of_nonneg_left hY6 (by positivity))
  have e : Y*(3*(Xc*Y^4*Dm)*Y*a) = 3*Xc*a*(Y^6*Dm) := by ring
  rw [e] at hscan
  have : (12*a^3+3*Xc*a+1)*Y^6*Dm = 12*a^3*(Y^6*Dm)+3*Xc*a*(Y^6*Dm)+(Y^6*Dm) := by ring
  rw [this]
  linarith

set_option maxHeartbeats 1600000 in
theorem h2q3nsc_coef {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (hH : H2Q3NHyp C Q M ε) (k : H2Q3NKObj C x hp)
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live)
    (hreg : h2Regular (max Q.N (max Nb M.N)) (foldedScratchOracleTask.pars x)) :
    ((h2Q3NCtxW k.o+h2Q3NScanW k.o+1 : ℕ) : ℝ) ≤
      h2q3nscB1 C*((h2QSites x hp : ℝ)+1)^6*
        ((2 : ℝ)^(2*mid x hp : ℕ))^((1 : ℝ)/(5*10^11)) := by
  obtain ⟨hFQ, hSz, hNh, hUM, hcols, hcard, hInv⟩ := h2q3nsc_facts hH k hRec hreg
  have hat := h2q3nsm_atoms k hRec
  dsimp only at hat
  obtain ⟨hF0, hFS, hT0, hL, hT1, hnm, hnS, hng, hP, hrows, hkeys⟩ := hat
  obtain ⟨-, hε0, hε1, hFε⟩ := hH.2.2
  rw [← hFQ] at hFε
  have hm2 := h2q3nsc_two_m_le x hp
  have hY1 : (1 : ℝ) ≤ (h2QSites x hp : ℝ)+1 := by
    have : (0 : ℝ) ≤ (h2QSites x hp : ℝ) := Nat.cast_nonneg _
    linarith
  have ha1 : (1 : ℝ) ≤ (C.g.sizes.length : ℝ)+1 := by
    have : (0 : ℝ) ≤ (C.g.sizes.length : ℝ) := Nat.cast_nonneg _
    linarith
  have hDm1 : (1 : ℝ) ≤ ((2 : ℝ)^(2*mid x hp : ℕ))^((1 : ℝ)/(5*10^11)) :=
    Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)
  have hτ0 : Fin k.o.T := ⟨0, hT0⟩
  obtain ⟨-, -, -, -, hLn⟩ := h2q3nsm_base_facts k.o hRec.1
  have hnmax : k.o.nmax+2 ≤ 11*(h2QSites x hp+1) := by
    have h1 := hSz.2.2.2 hτ0
    have h2 := hSz.2.1 hτ0
    rw [h2] at h1
    have := (hLn hτ0).2
    omega
  have hctx := h2q3nsc_ctx_bound k.o C.g.sizes.length hFS hL hnmax
  have hm1 : ((mid x hp : ℝ)+1) ≤ (h2QSites x hp : ℝ)+1 := by
    have : (mid x hp : ℝ) ≤ h2QSites x hp := by exact_mod_cast (by omega : mid x hp ≤ h2QSites x hp)
    linarith
  have hFY : (k.o.F : ℝ) ≤ (h2QSites x hp : ℝ)+1 := by
    have : (k.o.F : ℝ) ≤ h2QSites x hp := by exact_mod_cast hFS
    linarith
  have hunit : ∀ τ f, (25 : ℝ)^((k.o.G.fam τ).U f).n ≤
      (676*((2 : ℝ)^(3*(|(C.g.c : ℝ)|+2)))^2)*((h2QSites x hp : ℝ)+1)^4*
        ((2 : ℝ)^(2*mid x hp : ℕ))^((1 : ℝ)/(5*10^11)) := fun τ f => by
    have := h2q3nsc_unit' k.o.G hSz hUM hε1 hFε _ hm1 hFY τ f
    exact this
  have hXc0 : (0 : ℝ) ≤ 676*((2 : ℝ)^(3*(|(C.g.c : ℝ)|+2)))^2 := by positivity
  have hscan := h2q3nsc_scan_bound k.o hT0
    ((676*((2 : ℝ)^(3*(|(C.g.c : ℝ)|+2)))^2)*((h2QSites x hp : ℝ)+1)^4*
        ((2 : ℝ)^(2*mid x hp : ℕ))^((1 : ℝ)/(5*10^11)))
    ((h2QSites x hp : ℝ)+1) ((C.g.sizes.length : ℝ)+1) (by linarith) (by linarith)
    (mul_nonneg (mul_nonneg hXc0 (pow_nonneg (by linarith) _)) (by linarith)) hunit
    (fun τ f => by
      have : (((k.o.G.fam τ).U f).n : ℝ) ≤ h2QSites x hp := by exact_mod_cast hnS τ f
      linarith)
    (by have : (k.o.L : ℝ)+1 ≤ C.g.sizes.length := by exact_mod_cast hL
        linarith) hFY
  have := h2q3nsc_assemble _ _ _ _ _ _ hY1 ha1 hXc0 hDm1 hctx hscan
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
  unfold h2q3nscB1
  exact this

theorem h2q3nscB1_nonneg (C : MixCert) : 0 ≤ h2q3nscB1 C := by
  unfold h2q3nscB1; positivity

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Q3M_cost`: the regular-set facts of a marg object
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- Every-input facts of the base: geometry cap, nonempty partitions, layer sizes. -/
theorem h2q3mmF0_base_facts {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (o : H2Q3MObj C x hp)
    (h : o.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    0 < o.F ∧ H2MGeoCap C o.G ∧ 0 < o.T ∧
    (∀ τ, (o.G.fam τ).L = o.L ∧ (o.G.fam τ).nmax = o.nmax) := by
  obtain ⟨-, -, -, hB, -⟩ := h
  obtain ⟨-, hD, hLn, -⟩ := hB
  obtain ⟨hF, -, hCap, -, -⟩ := hD
  refine ⟨hF, hCap, ?_, hLn⟩
  by_contra hT
  have hT0 : o.T = 0 := Nat.eq_zero_of_not_pos hT
  have := o.G.pick (fun _ => none)
  rw [hT0] at this
  exact this.elim0

/-- Regular-set facts of a marg object. -/
theorem h2q3mm_facts {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (o : H2Q3MObj C x hp)
    (hRec : o.Rec Q Nb M ε ps lim hn source plan b hb mem live)
    (hQ : h2Regular Q.N (foldedScratchOracleTask.pars x)) :
    o.F = Q.F ∧ o.G.Sized ∧ (∀ τ f, Q.Nh ≤ ((o.G.fam τ).U f).h) ∧
    (∀ τ, UnitMatches C (o.G.fam τ) o.D.anchor) ∧ H2MDictPack Q.U Q.Cp Q.Cs Q.η o.D ∧
    @Fintype.card o.D.I o.D.fin ≤ h2QSites x hp ∧ 0 < o.D.cols ∧ 0 < o.T ∧
    o.L+1 ≤ C.g.sizes.length ∧ o.nmax+2 ≤ 11*(h2QSites x hp+1) := by
  obtain ⟨hF0, hcap, hT, hLn⟩ := h2q3mmF0_base_facts o hRec
  obtain ⟨-, -, -, hB, -⟩ := hRec
  obtain ⟨-, hD, -, -⟩ := hB
  obtain ⟨-, hNat, -, -, hReg⟩ := hD
  obtain ⟨hF, hSz, hNh, hUM, hPack⟩ := hReg hQ
  have hcard : @Fintype.card o.D.I o.D.fin ≤ h2QSites x hp := by
    obtain ⟨ra, fra, dsc, geo, e, -⟩ := hNat
    have := @Fintype.card_congr _ _ o.D.fin _ e
    simp only [Fintype.card_fin] at this
    omega
  have hcols : 0 < o.D.cols := by
    obtain ⟨hcolsU, -⟩ := hPack
    have hpos : (0 : ℝ) < ((2 : ℝ)^(2*mid x hp : ℕ))^Q.U := by positivity
    have : (0 : ℝ) < o.D.cols := by linarith
    exact_mod_cast this
  have hτ0 : Fin o.T := ⟨0, hT⟩
  have hm2 := h2q3nsc_two_m_le x hp
  have hL : o.L+1 ≤ C.g.sizes.length := by
    have := (hcap.2 hτ0).1
    rwa [(hLn hτ0).1] at this
  have hnmax : o.nmax+2 ≤ 11*(h2QSites x hp+1) := by
    have h1 := hSz.2.2.2 hτ0
    have h2 := hSz.2.1 hτ0
    rw [h2, (hLn hτ0).2] at h1
    omega
  exact ⟨hF, hSz, hNh, hUM, hPack, hcard, hcols, hT, hL, hnmax⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Q3M_cost`: the extra terms of the fill work are polynomial in the site count
-/

namespace APSPResearch
namespace Frontier

noncomputable section

theorem h2q3mm_rest (T NC F L ℓ nmax m S : ℕ) (hT : (T : ℝ) ≤ (24*((m : ℝ)+1))^F) (hm : m ≤ S)
    (hF : F ≤ S) (hL : L+1 ≤ ℓ) (hn : nmax+2 ≤ 11*(S+1)) (hNC : NC = (nmax+1)^(F*(L+1))) :
    ((T*NC*(F*(L+1)+1)+T*(S+F+1)+1 : ℕ) : ℝ) ≤
      (24^F*11^(F*ℓ)*(ℓ+1)+2*24^F+1)*((S : ℝ)+1)^(F+F*ℓ+1) := by
  set Y : ℝ := (S : ℝ)+1 with hY
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have hY1 : 1 ≤ Y := by linarith
  have hmY : (m : ℝ)+1 ≤ Y := by
    have : (m : ℝ) ≤ S := by exact_mod_cast hm
    linarith
  have hFY : (F : ℝ) ≤ S := by exact_mod_cast hF
  have hT' : (T : ℝ) ≤ 24^F*Y^F := by
    refine hT.trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hnY : ((nmax : ℝ)+1) ≤ 11*Y := by
    have : (nmax : ℝ)+2 ≤ 11*((S : ℝ)+1) := by exact_mod_cast hn
    linarith
  have hNC' : (NC : ℝ) ≤ 11^(F*ℓ)*Y^(F*ℓ) := by
    rw [hNC]; push_cast
    calc ((nmax : ℝ)+1)^(F*(L+1)) ≤ (11*Y)^(F*(L+1)) :=
          pow_le_pow_left₀ (by positivity) hnY _
      _ ≤ (11*Y)^(F*ℓ) := pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left _ hL)
      _ = _ := mul_pow _ _ _
  have hℓ : (L : ℝ)+1 ≤ ℓ := by exact_mod_cast hL
  have hc : ((F : ℝ)*(L+1)+1) ≤ (ℓ+1)*Y := by
    have h1 : (F : ℝ)*(L+1) ≤ S*ℓ := mul_le_mul hFY hℓ (by positivity) hS0
    have h2 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
    nlinarith
  have hYp : ∀ k : ℕ, k ≤ F+F*ℓ+1 → Y^k ≤ Y^(F+F*ℓ+1) := fun k hk =>
    pow_le_pow_right₀ hY1 hk
  have hTn : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hNn : (0 : ℝ) ≤ NC := Nat.cast_nonneg _
  have t1 : (T : ℝ)*NC*(F*(L+1)+1) ≤ (24^F*Y^F)*(11^(F*ℓ)*Y^(F*ℓ))*((ℓ+1)*Y) :=
    mul_le_mul (mul_le_mul hT' hNC' hNn (by positivity)) hc (by positivity) (by positivity)
  have t1' : (24^F*Y^F)*(11^(F*ℓ)*Y^(F*ℓ))*((ℓ+1)*Y) =
      24^F*11^(F*ℓ)*(ℓ+1)*Y^(F+F*ℓ+1) := by ring
  have t2 : (T : ℝ)*(S+F+1) ≤ 24^F*Y^F*(2*Y) := by
    refine mul_le_mul hT' (by linarith) (by positivity) (by positivity)
  have t2' : (24 : ℝ)^F*Y^F*(2*Y) = 2*24^F*Y^(F+1) := by ring
  have y2 := hYp (F+1) (by omega)
  have y3 := hYp 0 (by omega)
  simp only [pow_zero] at y3
  push_cast
  have k1 : (0 : ℝ) ≤ 24^F*11^(F*ℓ)*(ℓ+1) := by positivity
  have k2 : (0 : ℝ) ≤ 2*24^F := by positivity
  calc (T : ℝ)*NC*(F*(L+1)+1)+T*(S+F+1)+1
      ≤ 24^F*11^(F*ℓ)*(ℓ+1)*Y^(F+F*ℓ+1)+2*24^F*Y^(F+1)+1 := by
        rw [← t1', ← t2']; linarith
    _ ≤ 24^F*11^(F*ℓ)*(ℓ+1)*Y^(F+F*ℓ+1)+2*24^F*Y^(F+F*ℓ+1)+Y^(F+F*ℓ+1) := by
        have := mul_le_mul_of_nonneg_left y2 k2
        linarith
    _ = _ := by ring

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill: `h2Q3K_fillCost`
-/

set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3km_b_le : fullFoldWitnessBlockExponent ≤ 1/20 := by
  unfold fullFoldWitnessBlockExponent; norm_num

theorem h2q3km_len_eq (x : OracleInst) :
    x.len = walshNativeBlockCount x.n x.s*x.n*x.n := by
  unfold OracleInst.len walshNativeBlockCount; ring

/-- `Q^12 ≤ 6^12·n^2` on regular instances. -/
theorem h2q3km_Q12 (x : OracleInst) (hn : 2 ≤ x.n) (hS : x.s = fullFoldWitnessBlock x.n)
    (hP : (x.p : ℝ) ≤ (x.n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14)) :
    (((x.s+1)*(x.p+1) : ℕ) : ℝ)^12 ≤ 6^12*(x.n : ℝ)^2 := by
  have hn1 : 1 ≤ x.n := by omega
  have hnR : (1 : ℝ) ≤ x.n := by exact_mod_cast hn1
  set b := fullFoldWitnessBlockExponent with hb
  have hb0 : 0 ≤ b := by rw [hb]; unfold fullFoldWitnessBlockExponent; norm_num
  have hs := (fullFoldWitnessBlock_bounds hn1).2.1
  rw [← hS] at hs
  have h1 : (1 : ℝ) ≤ (x.n : ℝ)^b := Real.one_le_rpow hnR hb0
  have h2 : (1 : ℝ) ≤ (x.n : ℝ)^(b+1/10^14) := Real.one_le_rpow hnR (by positivity)
  have hpp : (1 : ℝ) ≤ x.p ∨ (x.p : ℝ) = 0 := by
    rcases Nat.eq_zero_or_pos x.p with h | h
    · right; simp [h]
    · left; exact_mod_cast h
  have hQ : (((x.s+1)*(x.p+1) : ℕ) : ℝ) ≤ 6*(x.n : ℝ)^(2*b+1/10^14) := by
    push_cast
    have e : (x.n : ℝ)^(2*b+1/10^14) = (x.n : ℝ)^b*(x.n : ℝ)^(b+1/10^14) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    rw [e]
    have hsp : (x.p : ℝ)+1 ≤ 2*(x.n : ℝ)^(b+1/10^14) := by
      rcases hpp with h | h
      · linarith
      · rw [h]; linarith
    have hs1 : (x.s : ℝ)+1 ≤ 3*(x.n : ℝ)^b := by linarith
    calc ((x.s : ℝ)+1)*((x.p : ℝ)+1) ≤ (3*(x.n : ℝ)^b)*(2*(x.n : ℝ)^(b+1/10^14)) :=
          mul_le_mul hs1 hsp (by positivity) (by positivity)
      _ = 6*((x.n : ℝ)^b*(x.n : ℝ)^(b+1/10^14)) := by ring
  have hbb := h2q3km_b_le
  calc (((x.s+1)*(x.p+1) : ℕ) : ℝ)^12 ≤ (6*(x.n : ℝ)^(2*b+1/10^14))^12 :=
        pow_le_pow_left₀ (by positivity) hQ _
    _ = 6^12*(x.n : ℝ)^(12*(2*b+1/10^14)) := by
        rw [mul_pow, ← Real.rpow_natCast ((x.n : ℝ)^(2*b+1/10^14)) 12, ← Real.rpow_mul (by linarith)]
        push_cast; ring_nf
    _ ≤ 6^12*(x.n : ℝ)^(2:ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hnR (by rw [hb] at *; linarith)
    _ = 6^12*(x.n : ℝ)^2 := by rw [Real.rpow_two]

/-- On `s = fullFoldWitnessBlock n`, `log₂ n ≤ 46·mid` (`n^b ≤ s·p ≤ 4^mid`, `b ≈ 0.0446`). -/
theorem h2q3km_log_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn1 : 1 ≤ x.n)
    (hS : x.s = fullFoldWitnessBlock x.n) : Nat.log 2 x.n ≤ 46*mid x hp := by
  have hb : fullFoldWitnessBlockExponent = 4460277595135337/100000000000000000 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have h1 : 2^(Nat.log 2 x.n) ≤ x.n := Nat.pow_log_le_self 2 (by omega)
  have h2 := (fullFoldWitnessBlock_bounds hn1).1
  rw [← hS] at h2
  have h3 : x.s ≤ x.s*x.p := Nat.le_mul_of_pos_right _ hp
  have h4 : x.s*x.p ≤ 4^(mid x hp) := Nat.le_pow_clog (by norm_num) _
  have h5 : (x.s : ℝ) ≤ (4 : ℝ)^(mid x hp) := by exact_mod_cast h3.trans h4
  set k := Nat.log 2 x.n with hk
  have h6 : (((2:ℝ)^k : ℝ))^fullFoldWitnessBlockExponent ≤ (x.n : ℝ)^fullFoldWitnessBlockExponent :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast h1) (by rw [hb]; norm_num)
  have h7 : (((2:ℝ)^k : ℝ))^fullFoldWitnessBlockExponent = (2:ℝ)^((k : ℝ)*fullFoldWitnessBlockExponent) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have h8 : (4 : ℝ)^(mid x hp) = (2:ℝ)^((2*mid x hp : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, pow_mul]; norm_num
  have h9 : (2:ℝ)^((k : ℝ)*fullFoldWitnessBlockExponent) ≤ (2:ℝ)^((2*mid x hp : ℕ) : ℝ) := by
    rw [← h7, ← h8]; exact h6.trans (h2.trans h5)
  have h10 := (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp h9
  rw [hb] at h10
  push_cast at h10
  have : (k : ℝ) ≤ 46*(mid x hp : ℝ) := by nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k), (Nat.cast_nonneg (mid x hp) : (0:ℝ) ≤ mid x hp)]
  exact_mod_cast this

/-- The fill work against the bank volume. -/
theorem h2q3km_fw_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (ht : 1 ≤ D.tags) (hc : 1 ≤ D.cols) (hk : 1 ≤ D.count)
    (hlog : Nat.log 2 x.n+1 ≤ 46*(h2QSites x hp+1)) :
    h2Q3KFillWork D ≤ 97*(h2QSites x hp+1)^4*(D.tags*D.cols*D.count) := by
  unfold h2Q3KFillWork h2Q3KY
  set V := (h2QSites x hp+1)^4 with hV
  have hS1 : h2QSites x hp+1 ≤ V := by
    rw [hV]; calc h2QSites x hp+1 = (h2QSites x hp+1)^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hV1 : 1 ≤ V := by omega
  have htc : 1 ≤ D.tags*D.cols := Nat.mul_pos ht hc
  set tc := D.tags*D.cols with htcd
  have h1 : (tc+1)*((D.count+1)*V) ≤ (2*tc)*((2*D.count)*V) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) le_rfl)
  have h3 : (tc+1)*(Nat.log 2 x.n+1) ≤ (2*tc)*(46*V) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : D.tags*(D.cols*D.count) ≤ V*(tc*D.count) := by
    rw [htcd, ← Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hV1
  have h4 : (2*tc)*(46*V) ≤ (92*V)*(tc*D.count) := by
    have : 1 ≤ D.count := hk
    calc (2*tc)*(46*V) = (92*V)*tc := by ring
      _ ≤ (92*V)*(tc*D.count) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hk)
  have e : (tc+1)*((D.count+1)*V+(Nat.log 2 x.n+1)) = (tc+1)*((D.count+1)*V)+(tc+1)*(Nat.log 2 x.n+1) := by ring
  rw [e]
  calc _ ≤ (2*tc)*((2*D.count)*V) + (92*V)*(tc*D.count) + V*(tc*D.count) :=
        by omega
    _ = 97*V*(tc*D.count) := by ring
  
open Classical in
theorem h2q3km_fillCost (Q : H2MDictReq) (hη : 0 < Q.η) (hηM : Q.η ≤ h2MEtaMax) :
    ∃ K N₀ : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp),
      h2Regular (max N₀ Q.N) (foldedScratchOracleTask.pars x) →
      H2MDictPack Q.U Q.Cp Q.Cs Q.η D → @Fintype.card D.I D.fin = h2QSites x hp →
      h2Q3KFillWork D+2^h2QSites x hp*(h2QSites x hp+1)^2+h2QReqs x hp ≤
        K*(h2Env (foldedScratchOracleTask.pars x)+1) := by
  set δ : ℝ := 1/10^11 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  obtain ⟨M₀, hM₀⟩ := h2Q3_poly_le_two_pow (97*25^4) 4 (s := 2*δ) (by positivity)
  obtain ⟨N₁, hN₁⟩ := h2Q3_mid_large M₀
  set Cc : ℝ := 1+2^48*6^12 with hCc
  have hCc1 : 1 ≤ Cc := by rw [hCc]; have : (0:ℝ) ≤ 2^48*6^12 := by positivity
                           linarith
  refine ⟨⌈Cc*(2*max Q.Cs 0+128)⌉₊, max N₁ 2, ?_⟩
  intro x _ hp D hreg hpack hI
  have hB := h2Q3_budgets_nonneg
  set pars := foldedScratchOracleTask.pars x with hpars
  have ePN : parN pars = x.n := rfl
  have ePP : parP pars = x.p := rfl
  have ePS : parS pars = x.s := rfl
  obtain ⟨hN, hS, hp2, hP⟩ := hreg
  rw [ePN] at hN hS hP
  rw [ePS] at hS
  rw [ePP] at hp2 hP
  have hn2 : 2 ≤ x.n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hnN1 : N₁ ≤ x.n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hn1 : 1 ≤ x.n := by omega
  have hnR : (1 : ℝ) ≤ x.n := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) < x.n := by exact_mod_cast (show 1 < x.n by omega)
  have hpR : (0 : ℝ) < x.p := by exact_mod_cast hp
  have hm : M₀ ≤ mid x hp := hN₁ x hp hnN1 hS
  have hPhase : 0 ≤ h2Phase pars := by
    unfold h2Phase
    rw [ePN, ePP]
    exact Real.logb_nonneg hn1R (by exact_mod_cast (show 1 ≤ x.p by omega))
  have hPh : (x.p : ℝ) ≤ 1*(x.n : ℝ)^(h2Phase pars) := by
    unfold h2Phase
    rw [ePN, ePP, one_mul, Real.rpow_logb (by linarith) (by linarith) hpR]
  have hS0 : 0 < x.s := by rw [hS]; exact (fullFoldWitnessBlock_bounds hn1).2.2.1
  have hbc : 0 < walshNativeBlockCount x.n x.s := by
    unfold walshNativeBlockCount
    exact Nat.div_pos (by omega) hS0
  have hlen : x.len = walshNativeBlockCount x.n x.s*x.n*x.n := h2q3km_len_eq x
  have hlen1 : 1 ≤ x.len := by
    rw [hlen]; exact Nat.mul_pos (Nat.mul_pos hbc (by omega)) (by omega)
  have hreqR : ((x.n : ℝ))^2 ≤ ((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ) := by
    have : x.n*x.n ≤ walshNativeBlockCount x.n x.s*x.n*x.n := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hbc
    rw [sq]; exact_mod_cast this
  -- pack facts
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := hpack
  set Dm : ℝ := (2 : ℝ)^(2*mid x hp : ℕ) with hDm
  have hDm1 : (1 : ℝ) ≤ Dm := by rw [hDm]; exact one_le_pow₀ (by norm_num)
  have hcols : 1 ≤ D.cols := by
    have : (0 : ℝ) < D.cols := lt_of_lt_of_le (by positivity) hc1
    exact_mod_cast this
  have htags : 1 ≤ D.tags := by
    have hz : 0 < x.len*runs x hp := Nat.mul_pos hlen1 (by unfold runs; omega)
    have := hc6 ⟨0, hz⟩
    omega
  have hcount := h2q3kc_count_pos D
  set reqs : ℝ := ((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ) with hreqs
  have hreqpos : 0 < reqs := lt_of_lt_of_le (by positivity) hreqR
  set Us : ℝ := Q.Cs*reqs*x.p*Dm^(Q.η-savedHighProductPrimeGain) with hUs
  have hUsge : (1 : ℝ) ≤ Us := by
    refine le_trans ?_ hc5
    have h1 : (1 : ℝ) ≤ D.tags := by exact_mod_cast htags
    have h2 : (1 : ℝ) ≤ D.cols := by exact_mod_cast hcols
    have h3 : (1 : ℝ) ≤ D.count := by exact_mod_cast hcount
    calc (1 : ℝ) = 1*1*1 := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul h1 h2 zero_le_one (by linarith)) h3 zero_le_one (by positivity)
  have hCspos : 0 < Q.Cs := by
    have hDpow : 0 < Dm^(Q.η-savedHighProductPrimeGain) := Real.rpow_pos_of_pos (by linarith) _
    by_contra hneg
    push_neg at hneg
    have : Us ≤ 0 := by
      rw [hUs]
      have : 0 ≤ reqs*x.p*Dm^(Q.η-savedHighProductPrimeGain) := by positivity
      nlinarith
    linarith
  -- polylog absorption
  set Dδ : ℝ := Dm^δ with hDδ
  have hDδ' : Dδ = (2 : ℝ)^((2*δ)*(mid x hp : ℕ)) := by
    rw [hDδ, hDm, h2Q3_Dm_rpow]; congr 1; ring
  have hpoly := hM₀ (mid x hp) hm
  rw [← hDδ'] at hpoly
  have hSites := h2Q3_sites_le x hp
  set u : ℝ := (h2QSites x hp : ℝ)+1 with hu
  have hlogD : Nat.log 2 x.n+1 ≤ 46*(h2QSites x hp+1) := by
    have h1 := h2q3km_log_le x hp hn1 hS
    have h2 : mid x hp ≤ h2QSites x hp := by unfold h2QSites; omega
    omega
  have hu1 : 1 ≤ u := by rw [hu]; have : (0 : ℝ) ≤ h2QSites x hp := Nat.cast_nonneg _
                         linarith
  have hu25 : u ≤ 25*((mid x hp : ℝ)+1) := by rw [hu]; nlinarith [(Nat.cast_nonneg (mid x hp) : (0 : ℝ) ≤ mid x hp)]
  have hu4 : 97*u^4 ≤ Dδ := by
    refine le_trans ?_ hpoly
    calc 97*u^4 ≤ 97*(25*((mid x hp : ℝ)+1))^4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hu25 _) (by norm_num)
      _ = 97*25^4*((mid x hp : ℝ)+1)^4 := by ring
  have hu2 : u^2 ≤ Dδ := by
    have : u^2 ≤ u^4 := pow_le_pow_right₀ hu1 (by norm_num)
    nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ u) 4]
  have hu0 : u ≤ Dδ := by
    have : u ≤ u^4 := by
      calc u = u^1 := (pow_one u).symm
        _ ≤ u^4 := pow_le_pow_right₀ hu1 (by norm_num)
    nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ u) 4]
  have hDδ1 : 0 < Dδ := Real.rpow_pos_of_pos (by linarith) _
  -- the three pieces
  have hFW : ((h2Q3KFillWork D : ℕ) : ℝ) ≤ Dδ*Us := by
    have h1 := h2q3km_fw_le D htags hcols hcount hlogD
    have h2 : ((h2Q3KFillWork D : ℕ) : ℝ) ≤ 97*u^4*((D.tags : ℝ)*D.cols*D.count) := by
      have := (Nat.cast_le (α := ℝ)).mpr h1
      rw [hu]; exact_mod_cast this
    calc _ ≤ 97*u^4*((D.tags : ℝ)*D.cols*D.count) := h2
      _ ≤ Dδ*Us := mul_le_mul hu4 hc5 (by positivity) hDδ1.le
  have hQ12 := h2q3km_Q12 x hn2 hS hP
  have hP2 : (2 : ℝ)^(h2QSites x hp) ≤ 2^48*(((x.s+1)*(x.p+1) : ℕ) : ℝ)^12 := by
    have := h2Q3S_two_sites x hp
    have h := (Nat.cast_le (α := ℝ)).mpr this
    exact_mod_cast h
  have hPW : ((2^h2QSites x hp*(h2QSites x hp+1)^2 : ℕ) : ℝ) ≤ (2^48*6^12)*reqs*Dδ := by
    have e : ((2^h2QSites x hp*(h2QSites x hp+1)^2 : ℕ) : ℝ) = (2 : ℝ)^(h2QSites x hp)*u^2 := by
      simp only [hu, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [e]
    calc (2 : ℝ)^(h2QSites x hp)*u^2 ≤ (2^48*(((x.s+1)*(x.p+1) : ℕ) : ℝ)^12)*Dδ :=
          mul_le_mul hP2 hu2 (by positivity) (by positivity)
      _ ≤ (2^48*(6^12*(x.n : ℝ)^2))*Dδ := by
          refine mul_le_mul_of_nonneg_right ?_ hDδ1.le
          exact mul_le_mul_of_nonneg_left hQ12 (by positivity)
      _ ≤ (2^48*6^12)*reqs*Dδ := by
          have : (2^48*(6^12*(x.n : ℝ)^2)) ≤ (2^48*6^12)*reqs := by
            calc _ = (2^48*6^12)*((x.n : ℝ)^2) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hreqR (by positivity)
          exact mul_le_mul_of_nonneg_right this hDδ1.le
  have hRQ : ((h2QReqs x hp : ℕ) : ℝ) ≤ reqs*Dδ := by
    have hr : ((runs x hp : ℕ) : ℝ) = u := by
      rw [hu]; unfold runs; push_cast; ring
    have hl : (x.len : ℝ) = reqs := by rw [hreqs, ← hlen]
    calc ((h2QReqs x hp : ℕ) : ℝ) = (x.len : ℝ)*((runs x hp : ℕ) : ℝ) := Nat.cast_mul _ _
      _ = reqs*u := by rw [hl, hr]
      _ ≤ reqs*Dδ := mul_le_mul_of_nonneg_left hu0 hreqpos.le
  set cost : ℝ := ((h2Q3KFillWork D+2^h2QSites x hp*(h2QSites x hp+1)^2+h2QReqs x hp : ℕ) : ℝ) with hcost
  have hcostle : cost ≤ Cc*(Us*Dm^(0+δ)+reqs*Dm^(0+δ)) := by
    rw [zero_add, ← hDδ]
    have : cost ≤ Dδ*Us+(2^48*6^12)*reqs*Dδ+reqs*Dδ := by
      rw [hcost]; push_cast at hFW hPW hRQ ⊢
      linarith
    refine this.trans ?_
    have hr0 : 0 ≤ reqs*Dδ := by positivity
    have hU0 : 0 ≤ Us*Dδ := by positivity
    rw [hCc]; nlinarith
  have hCsδ : 0 ≤ (0:ℝ)+δ := by linarith
  have hmix := mixSlack_groupedCost_le (cost := cost) (x := x) hp 0 (h2Phase pars) 1 0 0 δ Q.η 0
    Q.Cs Us reqs Cc hn1 hS hPhase le_rfl hPh hCspos.le (by linarith) (by linarith) le_rfl
    (by rw [hδ]; have := hηM; unfold h2MEtaMax at this; norm_num at this ⊢; linarith)
    (by linarith) hCsδ hCsδ hB.1 hB.2 le_rfl (by simpa [hreqs] using (le_refl reqs)) (by simpa using hcostle)
  have hSl : (0 : ℝ) ≤ h2EnvSlack := by unfold h2EnvSlack; norm_num
  have e1 : (x.n : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars)) ≤
      (x.n : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars)+h2EnvSlack) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
  have e2 : (x.n : ℝ)^(savedHighSparsePerTrialReadExponent (h2Phase pars)) ≤
      (x.n : ℝ)^(savedHighSparsePerTrialReadExponent (h2Phase pars)+h2EnvSlack) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
  have hEnv := (Nat.le_ceil _).trans (h2Env_ceil_le pars)
  rw [ePN] at hEnv
  have p1 : (0 : ℝ) ≤ (x.n : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars)) := by
    positivity
  have p2 : (0 : ℝ) ≤ (x.n : ℝ)^(savedHighSparsePerTrialReadExponent (h2Phase pars)) := by
    positivity
  have hmx : Q.Cs = max Q.Cs 0 := (max_eq_left hCspos.le).symm
  have hE0 : (0 : ℝ) ≤ (h2Env pars : ℝ) := Nat.cast_nonneg _
  have hfin : cost ≤ Cc*(2*max Q.Cs 0+128)*((h2Env pars : ℝ)+1) := by
    refine hmix.trans ?_
    rw [← hmx]
    have hA : (2*Q.Cs*1*(x.n : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars))+
        2*(8*1)^2*(x.n : ℝ)^(savedHighSparsePerTrialReadExponent (h2Phase pars))) ≤
        (2*Q.Cs+128)*((h2Env pars : ℝ)+1) := by nlinarith
    calc _ ≤ Cc*((2*Q.Cs+128)*((h2Env pars : ℝ)+1)) := mul_le_mul_of_nonneg_left hA (by linarith)
      _ = _ := by ring
  have hK : Cc*(2*max Q.Cs 0+128) ≤ (⌈Cc*(2*max Q.Cs 0+128)⌉₊ : ℝ) := Nat.le_ceil _
  have : cost ≤ ((⌈Cc*(2*max Q.Cs 0+128)⌉₊ : ℕ) : ℝ)*((h2Env pars : ℝ)+1) :=
    hfin.trans (mul_le_mul_of_nonneg_right hK (by linarith))
  rw [hcost] at this
  exact_mod_cast this

theorem h2Q3K_fillCost_done : stub_pi% @h2Q3K_fillCost.stmt := @h2q3km_fillCost

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2q3nsel_cost`: polylog factors on the request count fit the envelope
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option maxHeartbeats 1600000 in
/-- `reqs·(sites+1)^c·(log reqs+1) ≤ K·(env+1)` on the regular set. -/
theorem h2q3nsc_absorb (c : ℕ) : ∃ K N : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p),
    h2Regular N (foldedScratchOracleTask.pars x) →
    ((h2QReqs x hp : ℕ) : ℝ)*(((h2QSites x hp : ℝ)+1)^c*(((Nat.log 2 (h2QReqs x hp) : ℕ) : ℝ)+1)) ≤
      K*((h2Env (foldedScratchOracleTask.pars x) : ℝ)+1) := by
  set k : ℕ := c+2 with hk
  have hk0 : (0 : ℝ) < k := by positivity
  set ε : ℝ := 1/10^14 with hεd
  have hε0 : 0 < ε := by norm_num [ε]
  set A : ℝ := 2/(ε/k)+1 with hA
  have hA1 : 1 ≤ A := by
    have : 0 ≤ 2/(ε/k) := by positivity
    linarith
  refine ⟨⌈11*50^(c+1)*2*A^k⌉₊, 2, fun x _ hp hReg => ?_⟩
  obtain ⟨hN,hs,hp2,hpb⟩ := hReg
  set pars := foldedScratchOracleTask.pars x with hpars
  set n := parN pars with hn
  set s := parS pars with hsdef
  set p := parP pars with hpdef
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hnx : n = x.n := rfl
  have hsx : s = x.s := rfl
  have hpx : p = x.p := rfl
  obtain ⟨_,_,hs1,hsn⟩ := fullFoldWitnessBlock_bounds hn1
  rw [← hs] at hs1 hsn
  have hb0 : fullFoldWitnessBlockExponent+1/10^14 ≤ 1 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have hpn : p ≤ n := by
    have h1 : (p : ℝ) ≤ n := hpb.trans (by
      calc (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) ≤ (n : ℝ)^(1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hnR hb0
        _ = n := Real.rpow_one _)
    exact_mod_cast h1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hφ : 0 ≤ h2Phase pars := by
    unfold h2Phase
    exact Real.logb_nonneg hn1R (by exact_mod_cast (show 1 ≤ p by omega))
  set φ := h2Phase pars with hφdef
  set ℓ := Nat.log 2 n with hℓ
  have hMl : h2Mid pars ≤ ℓ+1 := by
    change Nat.clog 4 (s*p) ≤ ℓ+1
    have hsp : 1 ≤ s*p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hM4 := c6_four_pow_clog_le _ hsp
    have h1 : n < 2^(ℓ+1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : n*n < 4^(ℓ+1) := by
      calc n*n < 2^(ℓ+1)*2^(ℓ+1) := Nat.mul_lt_mul'' h1 h1
        _ = 4^(ℓ+1) := by rw [← mul_pow]; norm_num
    have h3 : 4^(Nat.clog 4 (s*p)) < 4^(ℓ+2) := by
      calc 4^(Nat.clog 4 (s*p)) ≤ 4*(s*p) := hM4
        _ ≤ 4*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hsn hpn)
        _ < 4*4^(ℓ+1) := by omega
        _ = 4^(ℓ+2) := by ring
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp h3
    omega
  have hmid : mid x hp = h2Mid pars := rfl
  have hSites := h2Q3_sites_le x hp
  -- Y = sites+1 ≤ 50·(ℓ+1)
  have hYn : h2QSites x hp+1 ≤ 50*(ℓ+1) := by
    have h1 : ((h2QSites x hp : ℕ) : ℝ) ≤ 24*((mid x hp : ℝ)+1) := hSites
    have h2 : (mid x hp : ℝ) ≤ ℓ+1 := by rw [hmid]; exact_mod_cast hMl
    have : ((h2QSites x hp : ℕ) : ℝ) ≤ 24*((ℓ : ℝ)+2) := by linarith
    have h3 : h2QSites x hp ≤ 24*(ℓ+2) := by exact_mod_cast this
    omega
  have hlen : x.len = walshNativeBlockCount x.n x.s*x.n*x.n := h2q3km_len_eq x
  have hS : x.s = fullFoldWitnessBlock x.n := hs
  have hQ : (x.len : ℝ) ≤ 2*(n : ℝ)^(3-fullFoldWitnessBlockExponent) := by
    have h := selectorWitnessBlockMajorRequests_le hn1
    rw [hlen, hS]
    exact_mod_cast h
  have hQ3 : x.len ≤ 2*n^3 := by
    have h1 : (n : ℝ)^(3-fullFoldWitnessBlockExponent) ≤ (n : ℝ)^3 := by
      have : (n : ℝ)^(3-fullFoldWitnessBlockExponent) ≤ (n : ℝ)^((3 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hnR (by
          have : 0 ≤ fullFoldWitnessBlockExponent := by unfold fullFoldWitnessBlockExponent; norm_num
          push_cast; linarith)
      rwa [Real.rpow_natCast] at this
    have : (x.len : ℝ) ≤ 2*(n : ℝ)^3 := hQ.trans (by linarith)
    exact_mod_cast this
  have hR : h2QReqs x hp = x.len*(h2QSites x hp+1) := by
    unfold h2QReqs h2QSites runs
    congr 1
    omega
  have hR0 : h2QReqs x hp ≠ 0 := by
    rw [hR]
    have : 0 < x.len := by
      rw [hlen]
      unfold walshNativeBlockCount
      exact Nat.mul_pos (Nat.mul_pos (Nat.div_pos (by omega) (by omega)) (by omega)) (by omega)
    positivity
  have hlogR : Nat.log 2 (h2QReqs x hp) < 4*ℓ+11 := by
    refine Nat.log_lt_of_lt_pow hR0 ?_
    have h1 : n < 2^(ℓ+1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h1' : n^3 < 2^(3*ℓ+3) := by
      calc n^3 < (2^(ℓ+1))^3 := Nat.pow_lt_pow_left h1 (by norm_num)
        _ = 2^(3*ℓ+3) := by rw [← pow_mul]; ring_nf
    have h2 : 50*(ℓ+1) < 2^(ℓ+7) := by
      have := Nat.lt_two_pow_self (n := ℓ+1)
      have e : 2^(ℓ+7) = 64*2^(ℓ+1) := by ring
      omega
    calc h2QReqs x hp = x.len*(h2QSites x hp+1) := hR
      _ ≤ (2*n^3)*(50*(ℓ+1)) := Nat.mul_le_mul hQ3 hYn
      _ < (2*2^(3*ℓ+3))*2^(ℓ+7) :=
          Nat.mul_lt_mul'' (Nat.mul_lt_mul_of_pos_left h1' (by norm_num)) h2
      _ = 2^(4*ℓ+11) := by ring
  have hlogR' : ((Nat.log 2 (h2QReqs x hp) : ℕ) : ℝ)+1 ≤ 11*((ℓ : ℝ)+1) := by
    have : Nat.log 2 (h2QReqs x hp)+1 ≤ 11*(ℓ+1) := by omega
    exact_mod_cast this
  -- the envelope
  have hrows := savedHighSparseRowsExponent_le_read φ hφ
  have hEnv : (n : ℝ)^(savedHighSparsePerTrialReadExponent φ+h2EnvSlack) ≤ (h2Env pars : ℝ) := by
    refine le_trans ?_ (h2Env_ceil_le _)
    refine le_trans ?_ (Nat.le_ceil _)
    have : (0 : ℝ) ≤ (parN pars : ℝ)^(savedHighProductPerTrialStartupExponent φ+h2EnvSlack) := by
      positivity
    linarith
  have hExp : (n : ℝ)^(3-fullFoldWitnessBlockExponent)*(n : ℝ)^ε ≤
      (n : ℝ)^(savedHighSparsePerTrialReadExponent φ+h2EnvSlack) := by
    rw [← Real.rpow_add hn0]
    apply Real.rpow_le_rpow_of_exponent_le hnR
    simp only [hεd,h2EnvSlack]; norm_num; linarith
  -- λ^k ≤ A^k n^ε
  have hL : (ℓ : ℝ)+1 ≤ A*(n : ℝ)^(ε/k) := c6_natLog_succ_le_rpow hn1 (by positivity)
  have hLk : ((ℓ : ℝ)+1)^k ≤ A^k*(n : ℝ)^ε := by
    calc ((ℓ : ℝ)+1)^k ≤ (A*(n : ℝ)^(ε/k))^k := pow_le_pow_left₀ (by positivity) hL _
      _ = A^k*((n : ℝ)^(ε/k))^k := mul_pow _ _ _
      _ = A^k*(n : ℝ)^ε := by
          have : ((n : ℝ)^(ε/k))^k = (n : ℝ)^ε := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
            congr 1
            field_simp
          rw [this]
  have hY : ((h2QSites x hp : ℝ)+1) ≤ 50*((ℓ : ℝ)+1) := by exact_mod_cast hYn
  have hl1 : (1 : ℝ) ≤ (ℓ : ℝ)+1 := by linarith [(Nat.cast_nonneg ℓ : (0:ℝ) ≤ ℓ)]
  have hY0 : (0 : ℝ) ≤ (h2QSites x hp : ℝ)+1 := by positivity
  have hRc : ((h2QReqs x hp : ℕ) : ℝ) = (x.len : ℝ)*((h2QSites x hp : ℝ)+1) := by
    rw [hR]; push_cast; ring
  have hmain : ((h2QReqs x hp : ℕ) : ℝ)*(((h2QSites x hp : ℝ)+1)^c*(((Nat.log 2 (h2QReqs x hp) : ℕ) : ℝ)+1)) ≤
      (11*50^(c+1)*2*A^k)*((h2Env pars : ℝ)) := by
    have e1 : ((h2QReqs x hp : ℕ) : ℝ)*(((h2QSites x hp : ℝ)+1)^c*(((Nat.log 2 (h2QReqs x hp) : ℕ) : ℝ)+1)) =
        (x.len : ℝ)*(((h2QSites x hp : ℝ)+1)^(c+1)*(((Nat.log 2 (h2QReqs x hp) : ℕ) : ℝ)+1)) := by
      rw [hRc]; ring
    rw [e1]
    have h2 : ((h2QSites x hp : ℝ)+1)^(c+1) ≤ (50*((ℓ : ℝ)+1))^(c+1) := pow_le_pow_left₀ hY0 hY _
    have h3 : (x.len : ℝ)*(((h2QSites x hp : ℝ)+1)^(c+1)*(((Nat.log 2 (h2QReqs x hp) : ℕ) : ℝ)+1)) ≤
        (x.len : ℝ)*((50*((ℓ : ℝ)+1))^(c+1)*(11*((ℓ : ℝ)+1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h2 hlogR' (by positivity) (by positivity)) (by positivity)
    have e2 : (x.len : ℝ)*((50*((ℓ : ℝ)+1))^(c+1)*(11*((ℓ : ℝ)+1))) =
        (11*50^(c+1))*((x.len : ℝ)*((ℓ : ℝ)+1)^k) := by
      rw [hk, mul_pow]; ring
    have h4 : (x.len : ℝ)*((ℓ : ℝ)+1)^k ≤ (2*(n : ℝ)^(3-fullFoldWitnessBlockExponent))*(A^k*(n : ℝ)^ε) :=
      mul_le_mul hQ hLk (by positivity) (by positivity)
    have h5 : (2*(n : ℝ)^(3-fullFoldWitnessBlockExponent))*(A^k*(n : ℝ)^ε) =
        (2*A^k)*((n : ℝ)^(3-fullFoldWitnessBlockExponent)*(n : ℝ)^ε) := by ring
    have h6 : (2*A^k)*((n : ℝ)^(3-fullFoldWitnessBlockExponent)*(n : ℝ)^ε) ≤ (2*A^k)*(h2Env pars : ℝ) :=
      mul_le_mul_of_nonneg_left (hExp.trans hEnv) (by positivity)
    calc _ ≤ _ := h3
      _ = _ := e2
      _ ≤ (11*50^(c+1))*((2*A^k)*(h2Env pars : ℝ)) :=
          mul_le_mul_of_nonneg_left (h4.trans (h5.le.trans h6)) (by positivity)
      _ = _ := by ring
  have h0 : (0 : ℝ) ≤ (h2Env pars : ℝ) := by positivity
  have hc1 : 11*50^(c+1)*2*A^k ≤ (⌈11*50^(c+1)*2*A^k⌉₊ : ℝ) := Nat.le_ceil _
  have hKp : (0 : ℝ) ≤ 11*50^(c+1)*2*A^k := by positivity
  refine hmain.trans ?_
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
# Samples math: tight unit work bound for the cost theorem

For a unit with `n ≤ N` sites and `L+1 ≤ ℓ` (`ℓ ≥ 1`), one term of the work sum is at most
`(F+1)(ℓ+1) + (N+ℓ+1)^3 + 2ℓ(ℓ+1)(N+2)^{ℓ+1}·1250^N`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- The tight term bound. -/
def h2Q3SCostTerm (F ℓ N : ℕ) : ℕ :=
  (F+1)*(ℓ+1) + (N+ℓ+1)^3 + 2*ℓ*(ℓ+1)*(N+2)^(ℓ+2)*1250^N

theorem h2Q3S_term_tight (U : UnitSpec) (F ℓ N : ℕ) (hn : U.n ≤ N) (hL : U.L+1 ≤ ℓ) :
    (F+1)*(U.L+2) + (U.n+U.L+2)^3 + h2Q3SUW U ≤ h2Q3SCostTerm F ℓ N := by
  have hℓ : 1 ≤ ℓ := by omega
  have c1 := h2Q3S_catS_le U
  have a1 : (U.n+2)^U.L ≤ (N+2)^ℓ := (Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))
  have a2 : 2^U.n ≤ 2^N := Nat.pow_le_pow_right (by omega) hn
  have a3 : 625^U.n ≤ 625^N := Nat.pow_le_pow_right (by omega) hn
  have hcat : h2Q3SCatS U ≤ ℓ*((N+2)^ℓ*2^N) :=
    c1.trans (Nat.mul_le_mul (by omega) (Nat.mul_le_mul a1 a2))
  have hpos : 1 ≤ ℓ*((N+2)^ℓ*2^N) := Nat.mul_pos (by omega) (Nat.mul_pos (by positivity)
    (by positivity))
  have hUW : h2Q3SUW U ≤ 2*ℓ*(ℓ+1)*(N+2)^(ℓ+2)*1250^N := by
    unfold h2Q3SUW
    have b1 : h2Q3SCatS U+1 ≤ 2*(ℓ*((N+2)^ℓ*2^N)) := by omega
    have b2 : (U.n+1)^2 ≤ (N+2)^2 := Nat.pow_le_pow_left (by omega) 2
    have b3 : U.L+2 ≤ ℓ+1 := by omega
    calc (h2Q3SCatS U+1)*(U.n+1)^2*(U.L+2)*625^U.n
        ≤ (2*(ℓ*((N+2)^ℓ*2^N)))*(N+2)^2*(ℓ+1)*625^N :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b1 b2) b3) a3
      _ = 2*ℓ*(ℓ+1)*(N+2)^(ℓ+2)*(2^N*625^N) := by ring
      _ = _ := by rw [← mul_pow]; norm_num
  have h2 : (F+1)*(U.L+2) ≤ (F+1)*(ℓ+1) := Nat.mul_le_mul_left _ (by omega)
  have h3 : (U.n+U.L+2)^3 ≤ (N+ℓ+1)^3 := Nat.pow_le_pow_left (by omega) _
  unfold h2Q3SCostTerm
  omega

theorem h2Q3S_work_tight {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (NC ℓ N : ℕ)
    (hn : ∀ τ f, ((G.fam τ).U f).n ≤ N) (hL : ∀ τ, (G.fam τ).L+1 ≤ ℓ) :
    h2Q3SmpWork G NC ≤ (T+1)*(h2QSites x hp+1)*(F+1) + NC*(T*F*h2Q3SCostTerm F ℓ N) := by
  unfold h2Q3SmpWork
  refine Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _
  calc _ ≤ ∑ _τ : Fin T, F*h2Q3SCostTerm F ℓ N := by
        refine Finset.sum_le_sum fun τ _ => ?_
        calc _ ≤ ∑ _f : Fin F, h2Q3SCostTerm F ℓ N := Finset.sum_le_sum fun f _ => by
              have hLf : ((G.fam τ).U f).L+1 ≤ ℓ := by rw [(G.fam τ).hL f]; exact hL τ
              exact h2Q3S_term_tight _ F ℓ N (hn τ f) hLf
          _ = _ := by simp
    _ = _ := by simp; ring

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Q3O_owned`, proved (`h2Q3O_owned_proof`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam


end Frontier
end APSPResearch


end
